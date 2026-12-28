import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2733710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 57349) (lf 57349)) (lf 53330676293661) (lf 11806208975238779502624) (lf 13208364209916567371814)) (node (node (lf 1155085) (lf 10469269532) (lf 1155085) (lf 1155085)) (lf 2617548809) (lf 6241787981) (lf 1085498367919390896)) (node (node (lf 117108525670547) (lf 12080144436) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783057) (lf 9003002018649834406036) (lf 68726792364093)) (node (node (lf 10404369013426501148690) (lf 14362116182) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1531963) (lf 139103322218653) (lf 3195179))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (lf 15100813469) (lf 811075) (lf 7047274597)) (node (node (lf 9961448981879765196806) (lf 10603487262) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 1925293) (lf 1695823) (lf 2007219)) (node (node (lf 30238650327047) (lf 123157516910646) (lf 30238650327047) (lf 30238650327047)) (lf 12550840499) (lf 999917878962176150) (lf 16779165918)) (node (node (lf 51131384569869) (lf 1925220) (lf 51131384569869) (lf 51131384569869)) (lf 68723570860061) (lf 12913153249393756454942) (lf 3408183))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 1859747) (lf 56630687948871) (lf 1941739)) (node (node (lf 82209907429036952849055752) (lf 12080021539) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906250925) (lf 14966972559) (lf 16712114389)) (node (node (lf 118208171532435) (lf 16107700288) (lf 118208171532435) (lf 118208171532435)) (lf 6936804533563976614036) (lf 6376104027) (lf 3178765)) (node (node (lf 6936696433977169445004) (lf 138555109113976) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 103916399665309) (lf 8265145767599913156766) (lf 3506497))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (lf 3691372583) (lf 1477237857751449608) (lf 1648378493627121710)) (node (node (lf 10403094675) (lf 819235) (lf 10403094675) (lf 10403094675)) (lf 91277957943850287122137102) (lf 1080987069898670284) (lf 1121530463204868280)) (node (node (lf 14563844233) (lf 1966147) (lf 14563844233) (lf 14563844233)) (lf 101167352135846) (lf 68725987057741) (lf 3440925)) (node (lf 122606218076311) (lf 9298023808194401632412) (lf 8302034753247350751392) (lf 3490127)))) (node (node (node (node (lf 155655) (lf 3375461) (lf 155655) (lf 155655)) (lf 10805829789) (lf 1441187618913386528) (lf 131407277777095)) (node (node (lf 9887797121271134814221) (lf 105563585773596) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1333122667527847972) (lf 7315628109) (lf 958547)) (node (node (lf 14295474325) (lf 123157382692916) (lf 14295474325) (lf 14295474325)) (lf 132504104607917) (lf 1761367) (lf 14020088513050138345532)) (node (node (lf 102814874558611) (lf 16107880534) (lf 102814874558611) (lf 102814874558611)) (lf 12685107379) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3309935) (lf 1409359877) (lf 1409359877)) (lf 12953329809) (lf 1859779) (lf 8121032805)) (node (node (lf 113810124972175) (lf 105563719991326) (lf 113810124972175) (lf 113810124972175)) (lf 1417261) (lf 6375989319) (lf 1859795)) (node (node (lf 10256632915856606773254) (lf 16107618358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 6863008549520194945170) (lf 123709622509781) (lf 3227907)) (node (node (lf 85837127663781805736280076) (lf 15435915366) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738221912093) (lf 123710025162959) (lf 3359035))) (node (node (node (lf 13221798021) (lf 3277179) (lf 13221798021) (lf 13221798021)) (lf 3557072901) (lf 118211393151111) (lf 1941613)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12684992653) (lf 6510223439) (lf 16443416757)) (node (node (lf 10805764245) (lf 1736899) (lf 10805764245) (lf 10805764245)) (lf 9002857884217955877012) (lf 104576584825608357357961242) (lf 3457297)) (node (lf 1302559) (lf 106115557138589) (lf 53332689952801) (lf 3293509))) (node (node (node (lf 13355901063) (lf 13087408144) (lf 13355901063) (lf 13355901063)) (lf 6912532487) (lf 745539) (lf 16175194287)) (node (node (lf 14161240211) (lf 876579) (lf 14161240211) (lf 14161240211)) (lf 16040452263) (lf 6107619411) (lf 8389615675)) (node (node (lf 14564139145) (lf 16912449603) (lf 14564139145) (lf 14564139145)) (lf 100617260679318) (lf 12839492372788972978204) (lf 3522847)) (node (lf 999887088878043286) (lf 35738356244511) (lf 1013430876934635680) (lf 3473751)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539301) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10805829777) (lf 106115490054304) (lf 1071984270166999238)) (node (node (lf 112710479126669) (lf 117658213859356) (lf 112710479126669) (lf 112710479126669)) (lf 368675) (lf 15906513101) (lf 1007667)) (node (node (lf 99516339626117) (lf 16107601972) (lf 99516339626117) (lf 99516339626117)) (lf 1080961229026328720) (lf 1540282755446358038) (lf 1139548161054572732)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 16845856923) (lf 1826911) (lf 3260721))) (node (node (node (lf 2483200005) (lf 3391859) (lf 2483200005) (lf 2483200005)) (lf 1335331) (lf 11953940561512599404548) (lf 136905372803303)) (node (node (lf 113811198828687) (lf 117658348077086) (lf 113811198828687) (lf 113811198828687)) (lf 4094009381) (lf 14027448519) (lf 2007157)) (node (node (lf 14429642899) (lf 13087801408) (lf 14429642899) (lf 14429642899)) (lf 11363716799950764785684) (lf 15101272279) (lf 3326211)) (node (node (lf 86322065875085) (lf 1966187) (lf 86322065875085) (lf 86322065875085)) (lf 68723570810925) (lf 123710025097375) (lf 3162431))) (node (node (node (lf 2617319431) (lf 3441021) (lf 2617319431) (lf 2617319431)) (lf 55528894275589) (lf 1035941177349128326) (lf 13429788191944845393964)) (node (node (lf 7674638256168252833928) (lf 1335363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 6510223377) (lf 25233924212)) (node (node (lf 12416458903) (lf 15033983072) (lf 12416458903) (lf 12416458903)) (lf 34638307680279) (lf 14832853147) (lf 3277077)) (node (lf 34636696870935) (lf 139101174472861) (lf 1585320401457348640) (lf 3457353))) (node (node (node (lf 1140924423) (lf 9664495632) (lf 1140924423) (lf 1140924423)) (lf 100617059360903) (lf 1794253) (lf 8855513644349823500462)) (node (node (lf 29139004465157) (lf 1966115) (lf 29139004465157) (lf 29139004465157)) (lf 4362477615) (lf 14698586323) (lf 16980598971)) (node (node (lf 972878684649324680) (lf 1736804) (lf 972878684649324680) (lf 972878684649324680)) (lf 12953526455) (lf 139103053766869) (lf 3326247)) (node (lf 1318945) (lf 34638576148511) (lf 59930162520101) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3506535) (lf 1597573) (lf 1597573)) (lf 123705863954577) (lf 1597507) (lf 1071983720075411622)) (node (node (lf 112711552966797) (lf 10469859356) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318609442) (lf 15906611405) (lf 13651140117477859147826)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 3557187603) (lf 122610110881991) (lf 16779165918)) (node (node (lf 1286173) (lf 136354475212896) (lf 1286173) (lf 1286173)) (lf 35738222026781) (lf 53332690001951) (lf 3473717))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (lf 811043) (lf 5839118407) (lf 893035)) (node (node (lf 1187857) (lf 10604077086) (lf 1187857) (lf 1187857)) (lf 90673421238059478307602444) (lf 14966972615) (lf 8389566565)) (node (node (lf 12282159239) (lf 12885721152) (lf 12282159239) (lf 12282159239)) (lf 103915996995749) (lf 16711885013) (lf 3514795)) (node (node (lf 103914654638229) (lf 16912449643) (lf 103914654638229) (lf 103914654638229)) (lf 95509714830349899919622172) (lf 14967070879) (lf 3375425))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 98967590576290) (lf 5436383241) (lf 1080994218401956012)) (node (node (lf 3422724115) (lf 14362001443) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 132506252353741) (lf 136905641238713)) (node (node (lf 14564139159) (lf 15436636262) (lf 14564139159) (lf 14564139159)) (lf 1396149973036711958) (lf 9224371956933029675162) (lf 3326231)) (node (lf 86441664369572614550798350) (lf 139100905906333) (lf 123710025212121) (lf 3244363))) (node (node (node (lf 139273) (lf 16107307024) (lf 139273) (lf 139273)) (lf 819750800901554310) (lf 1794243) (lf 132507192074417)) (node (node (lf 10537312403) (lf 16912449571) (lf 10537312403) (lf 10537312403)) (lf 3288702993) (lf 14698569875) (lf 68727732019293)) (node (node (lf 17044376608787) (lf 1966292) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184565) (lf 139103322218709) (lf 3457321)) (node (lf 53328528793617) (lf 1581121) (lf 107598678058756990325784612) (lf 3211615))))) (node (node (node (node (node (lf 155653) (lf 3490145) (lf 155653) (lf 155653)) (lf 53330676293649) (lf 1441187619047702576) (lf 13208337187768711561254)) (node (node (lf 15944059559941) (lf 10940022812) (lf 15944059559941) (lf 15944059559941)) (lf 3288653833) (lf 7315529805) (lf 1085498367650955440)) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 9002984002601856041108) (lf 14020088513050675347548)) (node (node (lf 87421711769747) (lf 126458199326806) (lf 87421711769747) (lf 87421711769747)) (lf 4228358203) (lf 139103053717709) (lf 3244331))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (lf 106113677893777) (lf 1614019) (lf 8121032807)) (node (node (lf 9961593105863934074886) (lf 10940039198) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1532079) (lf 5436465223) (lf 2056419)) (node (node (lf 47830836371463) (lf 12214632502) (lf 47830836371463) (lf 47830836371463)) (lf 12148170899) (lf 972895731106496662) (lf 3162371)) (node (node (lf 85835946946058649289785356) (lf 1966180) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 35738221977645) (lf 123710025195735) (lf 3473719))) (node (node (node (lf 13221601413) (lf 3162491) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 56630151012359) (lf 1958123)) (node (node (lf 114910844559501) (lf 12080930868) (lf 114910844559501) (lf 114910844559501)) (lf 12684992677) (lf 16040714383) (lf 16712114357)) (node (node (lf 100615985488007) (lf 136352327729216) (lf 100615985488007) (lf 100615985488007)) (lf 9002857885867424759972) (lf 6241869907) (lf 3293453)) (node (lf 8117288054694580748428) (lf 139100906021045) (lf 1843297) (lf 3522881))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 6912598055) (lf 1477237857751433224) (lf 16175194343)) (node (node (lf 12013707411) (lf 1335396) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 1008921229322190992) (lf 136904768684216)) (node (node (lf 12416458889) (lf 1966275) (lf 12416458889) (lf 12416458889)) (lf 101167352135830) (lf 53332555702301) (lf 3490077)) (node (lf 122606218076303) (lf 9298010295745849426076) (lf 1013431976714764448) (lf 3277139)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (lf 88521357631633) (lf 106115557105825) (lf 131407277777063)) (node (node (lf 86321394720901) (lf 10469531676) (lf 86321394720901) (lf 86321394720901)) (lf 1333122666856742920) (lf 7315496973) (lf 958515)) (node (node (lf 12147925125) (lf 12080414772) (lf 12147925125) (lf 12147925125)) (lf 132503030833297) (lf 52232641470487) (lf 14020088509751603462204)) (node (node (lf 102815008776339) (lf 136353804124246) (lf 102815008776339) (lf 102815008776339)) (lf 12685107355) (lf 9298167940976811344076) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 15100813457) (lf 1613893) (lf 8121032805)) (node (node (lf 113811198713999) (lf 10603749406) (lf 113811198713999) (lf 113811198713999)) (lf 3288703013) (lf 7449731143) (lf 1859763)) (node (node (lf 10256777031044682629126) (lf 136351656640566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1482805) (lf 136903762043093) (lf 3252619)) (node (node (lf 85837127663780156267462668) (lf 16108011622) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 68723839311917) (lf 15101321431) (lf 3178813))) (node (node (node (lf 7231862348606289805445) (lf 3375485) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6778429477) (lf 127007486173319) (lf 68726792429645)) (node (node (lf 7674638247921714299016) (lf 12886237248) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906349229) (lf 53331750412305) (lf 2039929)) (node (node (lf 10134659209) (lf 14362001475) (lf 10134659209) (lf 10134659209)) (lf 9002857885867424645268) (lf 14967087323) (lf 3522833)) (node (lf 34636831121431) (lf 139101174472885) (lf 53332555735073) (lf 3375433))) (node (node (node (lf 13356032135) (lf 14228258832) (lf 13356032135) (lf 13356032135)) (lf 56628540203047) (lf 12175328519692063703106) (lf 16040911055)) (node (node (lf 7748434236364146507923) (lf 1925155) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452239) (lf 5839151123) (lf 13946297033705294348346)) (node (node (lf 828750302433935496) (lf 16913031292) (lf 828750302433935496) (lf 828750302433935496)) (lf 106115288719541) (lf 123709890978005) (lf 3178785)) (node (lf 999887088878043278) (lf 35738356211759) (lf 1859683) (lf 3490135)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 12953329823) (lf 106115489988768) (lf 1071984270166999206)) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (lf 483373) (lf 14832738501) (lf 811091)) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (lf 1466419) (lf 1540278906820018198) (lf 1139548160517701820)) (node (node (lf 981886983952629915) (lf 15033262176) (lf 981886983952629915) (lf 981886983952629915)) (lf 1126003273486450842) (lf 53332690034775) (lf 3375413))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (lf 303139) (lf 117111747289221) (lf 16108036326)) (node (node (lf 927828394321764486) (lf 123155906297886) (lf 927828394321764486) (lf 927828394321764486)) (lf 7315234853) (lf 14966989007) (lf 8389599349)) (node (node (lf 10671546503) (lf 14228652096) (lf 10671546503) (lf 10671546503)) (lf 11363716796102272647188) (lf 16711885015) (lf 3350935)) (node (node (lf 103914386186381) (lf 1966315) (lf 103914386186381) (lf 103914386186381)) (lf 68723570810909) (lf 15101321375) (lf 3211583))) (node (node (node (lf 4764803079) (lf 3506557) (lf 4764803079) (lf 4764803079)) (lf 88255274414894044026257412) (lf 4765294601) (lf 139104396091597)) (node (node (lf 1204243) (lf 1597603) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 132506252353743) (lf 206716307144808)) (node (node (lf 14563942551) (lf 819267) (lf 14563942551) (lf 14563942551)) (lf 30239992635415) (lf 14967070875) (lf 3293461)) (node (lf 52231030431767) (lf 103915996946589) (lf 12986944728738600452128) (lf 3490121))) (node (node (node (lf 73735) (lf 126453501706256) (lf 73735) (lf 73735)) (lf 127005875364007) (lf 1695939) (lf 132507192107241)) (node (node (lf 1243008891726479364) (lf 1966243) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 3288719377) (lf 14295916691) (lf 2056411)) (node (node (lf 972878685320429704) (lf 15436775526) (lf 972878685320429704) (lf 972878685320429704)) (lf 136902151184567) (lf 121510733455517) (lf 3375401)) (node (lf 35736342749213) (lf 34638307647519) (lf 59930162274341) (lf 3178845)))) (node (node (node (node (lf 1204359) (lf 3539303) (lf 1204359) (lf 1204359)) (lf 123708011454623) (lf 565315) (lf 1908841)) (node (node (lf 918828892453707908) (lf 16107405340) (lf 918828892453707908) (lf 918828892453707908)) (lf 1433773) (lf 14832738445) (lf 2056437)) (node (node (lf 30238650327059) (lf 13087719478) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 122609976631447) (lf 2048238)) (node (node (lf 18143888236565) (lf 138553498501216) (lf 18143888236565) (lf 18143888236565)) (lf 68723839311931) (lf 53332689936415) (lf 3506485))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 1351843) (lf 6912860231) (lf 909419)) (node (node (lf 44533509398541) (lf 16107421726) (lf 44533509398541) (lf 44533509398541)) (lf 11879686309) (lf 16040714439) (lf 8389566517)) (node (node (lf 14429642887) (lf 126456722931776) (lf 14429642887) (lf 14429642887)) (lf 103916265447589) (lf 16711950553) (lf 3522821)) (node (node (lf 121508719763613) (lf 16913358972) (lf 121508719763613) (lf 121508719763613)) (lf 106115557187765) (lf 14967038159) (lf 3408193))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (lf 94569074278532) (lf 1477237857751449668) (lf 1135037413930401964)) (node (node (lf 5570207763) (lf 14362632278) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 123709085556881) (lf 136905574121688)) (node (node (lf 12416458901) (lf 876611) (lf 12416458901) (lf 12416458901)) (lf 1396146124410372118) (lf 1810525) (lf 3293467)) (node (lf 86441664369572614550765582) (lf 7084401006900703232156) (lf 123710025212065) (lf 3260747))) (node (node (node (lf 9731907719) (lf 136349106503696) (lf 9731907719) (lf 9731907719)) (lf 1035923583015338118) (lf 1053962173398220994) (lf 1085498367919587536)) (node (node (lf 12147925139) (lf 16912769148) (lf 12147925139) (lf 12147925139)) (lf 35737416605713) (lf 121510599237829) (lf 68727732019261)) (node (node (lf 32437673631771) (lf 16644735096) (lf 32437673631771) (lf 32437673631771)) (lf 16711622837) (lf 123709890928797) (lf 3506473)) (node (lf 53330676293663) (lf 35738356260913) (lf 107598678076773038304034852) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 286725) (lf 286725)) (lf 10625612834976808796176) (lf 1441187619047702560) (lf 13208364209916567142438)) (node (node (lf 24740957921293) (lf 98966515908636) (lf 24740957921293) (lf 24740957921293)) (lf 7046832167) (lf 6241755205) (lf 1007733)) (node (node (lf 10537312389) (lf 14228553780) (lf 10537312389) (lf 10537312389)) (lf 132503030849681) (lf 9003002017000365523092) (lf 14020088513050675347516)) (node (node (lf 102815008792731) (lf 14362173526) (lf 102815008792731) (lf 102815008792731)) (lf 4094124083) (lf 121510330736797) (lf 3260715))) (node (node (node (lf 873787397950718084) (lf 3244399) (lf 873787397950718084) (lf 873787397950718084)) (lf 123705863938193) (lf 1630403) (lf 8121032807)) (node (node (lf 87420906365063) (lf 98966650126366) (lf 87420906365063) (lf 87420906365063)) (lf 1532067) (lf 6376005711) (lf 2056403)) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (lf 12550856883) (lf 999917878962077846) (lf 3187075)) (node (node (lf 85837127537679366701088780) (lf 16643981412) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35738221977629) (lf 15101321435) (lf 3506487))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (lf 3557138469) (lf 56630687883271) (lf 1925347)) (node (node (lf 97317584773257) (lf 12214255651) (lf 97317584773257) (lf 97317584773257)) (lf 11611185293) (lf 8781650092566125265038) (lf 16980549845)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 9002857885867424759956) (lf 6241869851) (lf 3326221)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 53332690051153) (lf 3547567))) (node (node (node (lf 13355835527) (lf 105562780467216) (lf 13355835527) (lf 13355835527)) (lf 3691307015) (lf 630851) (lf 132507192058031)) (node (node (lf 10403111059) (lf 15435874339) (lf 10403111059) (lf 10403111059)) (lf 16040468655) (lf 1080978823360118928) (lf 2056315)) (node (node (lf 14563942537) (lf 16643981379) (lf 14563942537) (lf 14563942537)) (lf 828762948696850582) (lf 68725987057693) (lf 3522845)) (node (lf 122606218043535) (lf 9298023808193998979228) (lf 1013431976714698912) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (lf 106113677910173) (lf 869298094524989600) (lf 128108608413863)) (node (node (lf 112709673787525) (lf 13087506460) (lf 112709673787525) (lf 112709673787525)) (lf 1333122667527847944) (lf 14027432133) (lf 1007715)) (node (node (lf 14295408773) (lf 126455917625396) (lf 14295408773) (lf 14295408773)) (lf 132504104607889) (lf 52232641372183) (lf 1139548161054703836)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 16845873339) (lf 8265136760400524181660) (lf 3522863))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 15101075617) (lf 6778626117) (lf 860261)) (node (node (lf 96217938911367) (lf 13087522846) (lf 96217938911367) (lf 96217938911367)) (lf 4094042157) (lf 7449862223) (lf 1728691)) (node (node (lf 10671546515) (lf 138550679928886) (lf 10671546515) (lf 10671546515)) (lf 11363464594523139899412) (lf 14564384981) (lf 3260675)) (node (node (lf 85837127663781805736230924) (lf 136354877866086) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 68723839311901) (lf 123710025162911) (lf 3277117))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 6778298373) (lf 127008023044231) (lf 68726792429613)) (node (node (lf 7674638256168252850316) (lf 548899) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 6510223437) (lf 206716307144808)) (node (node (lf 12416376981) (lf 14362894422) (lf 12416376981) (lf 12416376981)) (lf 1499191) (lf 14832853203) (lf 3178773)) (node (lf 52229017165847) (lf 106115557073053) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 56628540137479) (lf 1695949) (lf 16040911023)) (node (node (lf 1220629) (lf 1335403) (lf 1220629) (lf 1220629)) (lf 1071953480082833550) (lf 12470404365078690807826) (lf 2072827)) (node (node (lf 972865490509791368) (lf 14363033686) (lf 972865490509791368) (lf 972865490509791368)) (lf 12416639157) (lf 139103322218715) (lf 3227941)) (node (lf 999887088878010510) (lf 35738356211743) (lf 6913040483) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 15100813471) (lf 106115221553312) (lf 1044962122311188646)) (node (node (lf 95118293049477) (lf 10469802012) (lf 95118293049477) (lf 95118293049477)) (lf 385059) (lf 15906480325) (lf 811059)) (node (node (lf 117110136348821) (lf 138550545711156) (lf 117110136348821) (lf 117110136348821)) (lf 3691421747) (lf 1540282755446259734) (lf 1139544861982818492)) (node (node (lf 981886983818403986) (lf 15772418144) (lf 981886983818403986) (lf 981886983818403986)) (lf 1548349) (lf 53332690034719) (lf 3391797))) (node (node (node (lf 4630814725) (lf 3375481) (lf 4630814725) (lf 4630814725)) (lf 319523) (lf 112163408068740) (lf 16644907238)) (node (node (lf 927837190414786694) (lf 10604019742) (lf 927837190414786694) (lf 927837190414786694)) (lf 7315365933) (lf 16040730831) (lf 8121131109)) (node (node (lf 12282224791) (lf 117660629778496) (lf 12282224791) (lf 12282224791)) (lf 93091568025196665124454420) (lf 136904298930389) (lf 3416479)) (node (node (lf 121506572230797) (lf 16643981419) (lf 121506572230797) (lf 121506572230797)) (lf 68723570745373) (lf 14967070935) (lf 3277119))) (node (node (node (lf 2617434119) (lf 3539325) (lf 2617434119) (lf 2617434119)) (lf 99517413499013) (lf 7047094343) (lf 139104396091565)) (node (node (lf 1543675923) (lf 1736739) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 123709085573265) (lf 25233924200)) (node (node (lf 12416376969) (lf 1597540) (lf 12416376969) (lf 12416376969)) (lf 34638307581975) (lf 14698569883) (lf 3211543)) (node (lf 86440483642843358226989070) (lf 139100905971885) (lf 1585320401457250336) (lf 3162443))) (node (node (node (lf 1140924421) (lf 9664552976) (lf 1140924421) (lf 1140924421)) (lf 127005338427527) (lf 1794255) (lf 132507192107185)) (node (node (lf 1243022086335799314) (lf 16643981347) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 35737416622097) (lf 14698602707) (lf 2056379)) (node (node (lf 972878685320413320) (lf 1736811) (lf 972878685320413320) (lf 972878685320413320)) (lf 16711622839) (lf 139103053766813) (lf 3408169)) (node (lf 53328528793629) (lf 11732417495893935505438) (lf 107598678076773038304280644) (lf 3195229)))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1335431) (lf 1335431)) (lf 10805813393) (lf 581699) (lf 66527500755045)) (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 1417379) (lf 15906480269) (lf 2007267)) (node (node (lf 47830836371475) (lf 14228570166) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 122609976533143) (lf 2048222)) (node (node (lf 33537319477275) (lf 15435874404) (lf 33537319477275) (lf 33537319477275)) (lf 33539064504349) (lf 52232909938719) (lf 3522869))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 1368227) (lf 6912925767) (lf 876643)) (node (node (lf 44533509398537) (lf 136350046027806) (lf 44533509398537) (lf 44533509398537)) (lf 12685025453) (lf 13893165199) (lf 7852564533)) (node (node (lf 14429905047) (lf 12885778496) (lf 14429905047) (lf 14429905047)) (lf 134702859493557) (lf 1117015867454570708) (lf 3547567)) (node (node (lf 103914386137229) (lf 16644964472) (lf 103914386137229) (lf 103914386137229)) (lf 106115557187741) (lf 14967038111) (lf 3440961))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 98967120789636) (lf 1477224662940811272) (lf 1957999)) (node (node (lf 1812127763) (lf 15033172003) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 132505178579089) (lf 136905574121656)) (node (node (lf 14563942549) (lf 1925187) (lf 14563942549) (lf 14563942549)) (lf 1396149973036613654) (lf 68725987057755) (lf 3326235)) (node (lf 122606352326811) (lf 9298023808194401697964) (lf 123710025113761) (lf 3293515))) (node (node (node (lf 9731907717) (lf 138548129792016) (lf 9731907717) (lf 9731907717)) (lf 1035927981061849222) (lf 1679437) (lf 1085498367919587504)) (node (node (lf 14295408787) (lf 100067638165556) (lf 14295408787) (lf 14295408787)) (lf 4362477585) (lf 9003002018649834406084) (lf 68727731888189)) (node (node (lf 50029859676187) (lf 16913170556) (lf 50029859676187) (lf 50029859676187)) (lf 16711688377) (lf 139103322218701) (lf 3522857)) (node (lf 35736342732817) (lf 35738356260897) (lf 1892455) (lf 3375457))))) (node (node (node (node (node (lf 548869) (lf 3539297) (lf 548869) (lf 548869)) (lf 10625756950164884652048) (lf 1441187619047604256) (lf 13208364209366475784230)) (node (node (lf 9887797121270329483268) (lf 100066027552796) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288637449) (lf 7315497029) (lf 958563)) (node (node (lf 12147990677) (lf 117659824472116) (lf 12147990677) (lf 12147990677)) (lf 106114751766673) (lf 9003002018649834291348) (lf 14020088513050675216444)) (node (node (lf 120407194837147) (lf 15772336214) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665754) (lf 139103053717661) (lf 3309867))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 1728707) (lf 860263)) (node (node (lf 96217938927759) (lf 100066161770526) (lf 96217938927759) (lf 96217938927759)) (lf 1053944579064430754) (lf 7449747535) (lf 2056371)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 999917328870719638) (lf 3195139)) (node (node (lf 85837127663781805736280084) (lf 16912449636) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723839311925) (lf 123710025195679) (lf 3522871))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (lf 6778363941) (lf 127008023109831) (lf 2056427)) (node (node (lf 6493974569610265067656) (lf 12215148598) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906218149) (lf 1712209) (lf 16980549813)) (node (node (lf 7896026205551422750854) (lf 1736771) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 9002839869819446395028) (lf 6376087579) (lf 3211535)) (node (lf 8117414157133615890572) (lf 106115557138605) (lf 53332690051105) (lf 3227973))) (node (node (node (lf 11208417415) (lf 9664225296) (lf 11208417415) (lf 11208417415)) (lf 6912663591) (lf 647235) (lf 16175194319)) (node (node (lf 12013756563) (lf 15436374118) (lf 12013756563) (lf 12013756563)) (lf 11745419407) (lf 1728595) (lf 8389615707)) (node (node (lf 14564139169) (lf 16644595832) (lf 14564139169) (lf 14564139169)) (lf 101167352037526) (lf 12839366271999406604316) (lf 3490079)) (node (lf 720663361889681550) (lf 35738356244535) (lf 1013431976446263456) (lf 3408215)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (lf 123705863954589) (lf 106115490054320) (lf 131407143297191)) (node (node (lf 95118293082253) (lf 14228357148) (lf 95118293082253) (lf 95118293082253)) (lf 1333122667527831560) (lf 14832771277) (lf 1007699)) (node (node (lf 14295670933) (lf 12080472116) (lf 14295670933) (lf 14295670933)) (lf 1080969475564880044) (lf 1540282755446358086) (lf 1139548161054703804)) (node (node (lf 837756402579759250) (lf 15033204832) (lf 837756402579759250) (lf 837756402579759250)) (lf 12550824091) (lf 9298167940976811278492) (lf 3178801))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (lf 8265006124671624773776) (lf 6778560517) (lf 991337)) (node (node (lf 113810124955783) (lf 14228373534) (lf 113810124955783) (lf 113810124955783)) (lf 7315267629) (lf 100949364644900102929432590) (lf 1126034062429536434)) (node (node (lf 12282159251) (lf 12885450816) (lf 12282159251) (lf 12282159251)) (lf 11363716799950764785700) (lf 136904298930391) (lf 3293443)) (node (node (lf 121506840682651) (lf 138553901154406) (lf 121506840682651) (lf 121506840682651)) (lf 33538661785629) (lf 15101321423) (lf 3326269))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (lf 55528894341157) (lf 963883583311200390) (lf 13429720636300764741676)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 53331750395921) (lf 206716307144808)) (node (node (lf 10805764233) (lf 15033172035) (lf 10805764233) (lf 10805764233)) (lf 34638307680295) (lf 16846135515) (lf 3227925)) (node (lf 52231030448159) (lf 139101174472877) (lf 12986944728738600452128) (lf 3424585))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 1679555) (lf 16040714415)) (node (node (lf 29139004465171) (lf 1925283) (lf 29139004465171) (lf 29139004465171)) (lf 1450033) (lf 14430150867) (lf 16980599003)) (node (node (lf 972878685320429716) (lf 15034122336) (lf 972878685320429716) (lf 972878685320429716)) (lf 136901614297269) (lf 123709890977949) (lf 3227943)) (node (lf 999886538786652302) (lf 35738356146207) (lf 1053968771877191842) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (lf 106113677910161) (lf 869298094524989600) (lf 1071984270166769830)) (node (node (lf 112710479093893) (lf 126454307012636) (lf 112710479093893) (lf 112710479093893)) (lf 483363) (lf 13758931085) (lf 679987)) (node (node (lf 117110136283269) (lf 105565330604086) (lf 117110136283269) (lf 117110136283269)) (lf 3959857203) (lf 12617996332616565440534) (lf 16846282975)) (node (node (lf 981886983952621714) (lf 16107962464) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738222026805) (lf 53332690001999) (lf 3424565))) (node (node (node (lf 78582687194285503361908741) (lf 3408249) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 417827) (lf 1630279) (lf 16644964585)) (node (node (lf 927837191354310790) (lf 126454441230366) (lf 927837191354310790) (lf 927837191354310790)) (lf 7315234829) (lf 14027448463) (lf 8121131061)) (node (node (lf 14429708439) (lf 123158187999296) (lf 14429708439) (lf 14429708439)) (lf 11363716799950764670996) (lf 15101272277) (lf 3482023)) (node (node (lf 121508719730843) (lf 16644923512) (lf 121508719730843) (lf 121508719730843)) (lf 95507501207548606221221916) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 810742502000967812) (lf 5436399625) (lf 132507057627309)) (node (node (lf 1812111379) (lf 1736867) (lf 1812111379) (lf 1812111379)) (lf 3288719375) (lf 132505178595473) (lf 206716307144808)) (node (node (lf 14563860617) (lf 15435874371) (lf 14563860617) (lf 14563860617)) (lf 1396149973036711974) (lf 16846119067) (lf 3277079)) (node (lf 86441664369572614550798358) (lf 139100905971869) (lf 1585320401323032608) (lf 3195211))) (node (node (node (lf 73733) (lf 15771762704) (lf 73733) (lf 73733)) (lf 127005875298439) (lf 1925327) (lf 132507192074449)) (node (node (lf 1243022085866012676) (lf 16644333688) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 4362477613) (lf 14430134419) (lf 2072701)) (node (node (lf 1269787) (lf 1925332) (lf 1269787) (lf 1269787)) (lf 12953526453) (lf 123709890928845) (lf 3424553)) (node (lf 35736342749201) (lf 11732412989545260630046) (lf 107598678076773038304280612) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 1597575) (lf 1597575)) (lf 12953329821) (lf 680003) (lf 7047274597)) (node (node (lf 17043571204103) (lf 138548935098396) (lf 17043571204103) (lf 17043571204103)) (lf 1532077) (lf 8707854109071898083468) (lf 2007251)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 999917878962176198) (lf 1949918)) (node (node (lf 51129505521691) (lf 876644) (lf 51129505521691) (lf 51129505521691)) (lf 68723570860085) (lf 52232641437727) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 5839052807) (lf 1007723)) (node (node (lf 82209907429036952849072136) (lf 138549069316126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879686285) (lf 16040845519) (lf 16980582645)) (node (node (lf 100615985488019) (lf 15772155968) (lf 100615985488019) (lf 100615985488019)) (lf 134702859460773) (lf 1794139) (lf 3383707)) (node (node (lf 121508719730829) (lf 16913399932) (lf 121508719730829) (lf 121508719730829)) (lf 139101174472891) (lf 14966972575) (lf 3473729))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 1368103) (lf 1477237857080344584) (lf 1648378493627318318)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 132506252353681) (lf 136905573990584)) (node (node (lf 12416360585) (lf 1597547) (lf 12416360585) (lf 12416360585)) (lf 100617327796375) (lf 53332555816989) (lf 3391773)) (node (lf 122606352326807) (lf 9298023808194401697948) (lf 1013431976714764496) (lf 3342667))) (node (node (node (lf 79174032212100) (lf 86871887822876) (lf 79174032212100) (lf 79174032212100)) (lf 3288653861) (lf 5436448837) (lf 8892402629997261095088)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 11215908654132681342992) (lf 8117540287063797563540) (lf 68727329366109)) (node (node (lf 10404369013426366930962) (lf 123159664394326) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 1116998273120780468) (lf 123709890863261) (lf 3162411)) (node (lf 53328528777233) (lf 35738356162593) (lf 13208364209916567371846) (lf 3408225))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1012375c63f0dd5 0x143a4e1c1f307da 0x161c44e49c5887a 0x272641d8800938f) (w 0xd061a086a10695 0xd2e088825507a6 0x202a4e5c31f06c5 0x1a6c389480b909e)) (q (w 0xddc1a247138e2a 0x16ec28f47158792 0x273e42b87e4939b 0x1a541ad49d18f96) (w 0x205c3d289d38c06 0x1fa43f587370e72 0x10f431382670a2a 0x275642b879e8e6f))) (q (q (w 0x1ffc4ebc84f1099 0x276e2e8870313b3 0x1c6205ac2eb0169 0x11c21a49dd8d4a) (w 0x13c436284fd0a02 0x71c1c5819693bf 0x1a5c28849e18386 0x141c34f84fe93c7)) (q (w 0x141e352850089ff 0xd624f2c6c50e1a 0x27a609289e7862a 0x1b144f5c6ed0e19) (w 0x27be09b852093db 0x27c60c180ff0381 0x27ce09681330049 0x27aa4fac1250a25)))) (q (q (q (w 0x17b42ff49eb8d7e 0x1d7e427875e93ef 0x14024fcc6ed0e21 0x20ec3b049fb821e) (w 0x213c3dd47618f2e 0x27fe42387d693fb 0xf2c500c6c713f1 0x281642b87fc9407)) (q (w 0x20be39f882f0d31 0x1b6a503c6bf0db5 0x16cc2f14a098d82 0x5b210dc21b1417) (w 0x20ec3cb4a0d842a 0x13bc2de85208f2f 0x241c507c8a5120a 0x205c41687e89423))) (q (q (w 0x28564ea87929427 0x1bb450bc6630e35 0x1f9650287e49433 0xcd60d687610669) (w 0x200a3b0c7e50a1d 0x286e3e08a05900a 0x1b7a50ec9fd0f29 0x16b42904a1f8d7e)) (q (w 0x288e376870e9443 0x21fa4fdc6c913f5 0x1d540944a25843e 0x289e4ea87b88eab) (w 0x223a514c20903cd 0x5aa515c885021e 0x1e7c1ab4a2d8412 0x28be18a83328f3f))))) (q (q (q (q (w 0xcb619b868b0659 0xcde36186bf1229 0x28c6489810f12f5 0x25ea39cc7390ec5) (w 0x24123b1c6bf0d8a 0x25e2519c6c70d8a 0x1f7251ac911021e 0xa6423587870ff6)) (q (w 0x190c33482a6946f 0xd1251cc3bf079e 0x28f60818a3b8646 0x105251fc6b50da1) (w 0x1ccc3c44a418426 0x4240b647898532 0x291610f88fe9487 0x291e3ca884f106d))) (q (q (w 0x292e5178a498da2 0x17e2526c4ef0a01 0x1b1c3884a4f8d2a 0x16f44f74a5187ae) (w 0x294e104816c93df 0x2412525c6b71495 0x28ac52ac1070212 0x1b2418f83449457)) (q (w 0x1d66399875894af 0x9252cc84f0f29 0x1c4a4b3c8f712ce 0x29422c4c5890ca6) (w 0x1b42528c5870dda 0xf5c1a24a5b8d6e 0x297e50e840894bb 0x2986484822d11fd)))) (q (q (q (w 0x298e4b7822d1265 0x29964bf822d1269 0x299e110821f126d 0x29a611082091165) (w 0x20e2535c6490e25 0x29be3de8a6d9076 0x16b42924a718d9e 0x29ce42b88128b5b)) (q (w 0x1ab41b24a759012 0x29e653a860294ef 0x179a3c3c7870531 0x178a53dc2150b66) (w 0x41c0ba4a7d8aa2 0x22b40124a7f843e 0x4ec09888ad9146 0x27cc4584a81826e))) (q (q (w 0x2a0654088db129a 0x22ba541c5650359 0x27ce4a488d713e6 0x8f411f8365118d) (w 0xc7c3638a5c950b 0x2a1e513840494bb 0x21423cbc79710a1 0x1e5c3834a899076)) (q (w 0x2a362b287069517 0x2a3e1ba837b11f9 0x27f620289fd1099 0x2a463ca884f0ee9) (w 0x21aa549c0ed02e1 0x20ec3de4a9585fa 0x1cf43f64a978eee 0x1dfa54cc7a70a2e)))))) (q (q (q (q (q (w 0x21c14c8741108a 0x2a6e545832e8e83 0x2a7635d83b30aca 0x27fe23589ff1045) (w 0x1f3e400883b0f9d 0x2a862ea8a9f88c2 0x1ca2551c6ed0e31 0x2a9600887831066)) (q (w 0x1dda553c3d5054d 0xf0c553483b9076 0x2aa63538720954f 0x175c4ecc9d90e0d) (w 0x2ab618a832e9557 0xd1a557c68d0bed 0xc541ab4ab1863e 0xf141ec82a69567))) (q (q (w 0x17e21ecc1c7078b 0x1ccc3984ab58496 0x1cce19180ea8e63 0x1faa55bc3250d5d) (w 0x2ae63d287eb900a 0xa2251dc0ff1475 0xc941534abb8496 0x92c31685f8957b)) (q (w 0x174450d8404957f 0x1d863b085d09583 0x1c1a561c3950825 0x287420249fd93fa) (w 0x11ea563c331158b 0x1a0c33e84b10cae 0x27642e84ac9884a 0x1a0c160867a93b3)))) (q (q (q (w 0x146434d86da9597 0x1b6a28cc71f0e36 0x196a566c6c10a56 0x9e2567c67b1596) (w 0x12e42274ad185c6 0x142403584250e3e 0x1bd41534ad38c1e 0x2b2c38c82e315ab)) (q (w 0x113c25884b90d06 0x2b4c28c89871312 0x1834035823d084a 0x2ae41ad45198c1e) (w 0x183e40287d28c1b 0x1dee14684610ef6 0x423e9c20d0829 0x1e7a394c72b0e52))) (q (q (w 0xb8c207472b8e7e 0x1a0c248865a8e7f 0x6140f4479f8cfa 0x9cc55e83629573) (w 0xc7c1a14abd847a 0x1dde4e4877695a7 0x1e9a3bec73d0ef9 0x1f3c22e47a78e7a)) (q (w 0x1cf43ce445d8bae 0x1e7655282988e7b 0x2ac24e4c6490e05 0x1f3c2eb4aa586de) (w 0x1176268845c9563 0xd5a3c1c7830531 0x1a342fa4ad78d2a 0x2b6e31689a295b3))))) (q (q (q (q (w 0xa9a3ecc7d908d5 0xf041534add8776 0x24fc4448adf87a6 0x2b8e0c3855895c3) (w 0x962572c6f30b72 0xd12573c33b0586 0xb0c1a24ae9808a 0x1f4641687d095d7)) (q (w 0x2b4a576c08b038d 0x1c8c0084aef86de 0x60c0f447238e4a 0x2bc612589a68e4b) (w 0x1de2579c7bb0811 0x18342894779905a 0x2bd608c85148c1b 0x1c8256ac64715a9))) (q (q (w 0xd7257bc6f30b72 0x1bb438d4af987da 0x2b4611e8ad095f7 0xd6a227c425089d) (w 0x1a5c1ad4afd862a 0x144a580c51315ff 0x18b41454b038d2e 0x2a1c5594b058496)) (q (w 0x2c1e0c181c4950f 0xcc4584c6910e0d 0x1cd43ca884d1617 0x14543f285d48e6b) (w 0x213618580cc8f2b 0x404586c18301d5 0x214c3cd8b0a961f 0x14e448248538d76)))) (q (q (q (w 0x2c4603e80c89617 0x2c4e29c86c10dc1 0x140258ac8570ee5 0x61c0e24b178b0e) (w 0x2c6e17e887c9633 0xcba58ec3ed1565 0x7d44ec4ac5958a 0x148258fc6bb0766)) (q (w 0xe3c3574b2189de 0x200c2eb438f8722 0x10243e0880509a2 0xb9c06347c185fa) (w 0x2c460458b109007 0x1c821eec38b07b9 0xbf42044b238dea 0x2c9e1d98888964b))) (q (q (w 0x2aa609a8aa906c5 0xf9256ec3c715b9 0x9e21efc3df053e 0x14e45044279847a) (w 0x156c0f885e487cb 0x2cae21584fe9653 0x140a596c77d0511 0x4d41b14b2f89de)) (q (w 0x17da599c3751663 0x2cde1998b358d2a 0x19f259cc37d1625 0x2da59dc6830922) (w 0x1b0c4824b3d85ce 0x14d44824b3f8d82 0x1a4c2ff4b418dbe 0xc0456e4b438a26))))))) (q (q (q (q (q (q (w 0x7aa5a2c4150822 0x29c0674b478162 0x5ec0be8a369693 0x1b0429a86de82fb) (w 0x2d3631886dc9697 0xc425a7c66d054d 0x105420882e5057a 0x2d4e2d4851e96a3)) (q (w 0x2ba618f8ae915dd 0x2d5627a85a30a3d 0x2b725abc5ab0e39 0x24124ddc3cb1376) (w 0xf341534b598d82 0x16cc38e43bd877a 0x2d065ac8b4096b7 0xa7c190825b0685))) (q (q (w 0x1a4035836496bb 0x2d86349860296bf 0xd1a5b1c13d06c5 0x2d960858175007a) (w 0x105418183bd0821 0x2da632e860496cf 0x143a5b5c6490e1d 0x20b440b4b6d8fd2)) (q (w 0x2dbe26985e6902f 0x179a542c13d1509 0x204a5b8c4d30b52 0x4e413d4813962a) (w 0xd841b1823d05c6 0x2dce21b8618962b 0x2dd638d860b06c1 0x5ba406c82d1019)))) (q (q (q (w 0x13fa5bbc1730076 0x18c43714b798ab6 0x2df6171841496f7 0x20e25bfc27306c1) (w 0x2a2638388399512 0x2d842894b818d9a 0x2e164e788349707 0x2e1e21e86cd0a2a)) (q (w 0x2e263668b850a21 0xd021c9c1850725 0x7125c5c03b007a 0x1acc4be4b8d830a) (w 0x2e4621e8988971f 0x140a5c9c53712f5 0x1a8c38d4b95821e 0x1aac1a34b978c32))) (q (q (w 0x13bc5ca4b998d3a 0xb9438d4b9b8d92 0x2e7e24885e8973b 0x1492398c7310021) (w 0x1e42314ba18b56 0x2e961ca84109747 0xd825d3c30315b9 0x1a6c38d4b7d96fa)) (q (w 0x2eae31589a29753 0x22ea5d6c27706c9 0x18125d7c929024a 0x29c0f64bb1887a) (w 0x19a4331827a9767 0xf825dac71b06c2 0x197438d4bb78546 0x1c6c17483609773))))) (q (q (q (q (w 0x18025dec6ed1777 0x2bac1a34bbf8bda 0x2f062d5852095d7 0x2f0e00a8013028d) (w 0x21e25e2c65d0e41 0x1f143e14bc785fa 0x2f2617183668f87 0x180a5e5c041038d)) (q (w 0x2f3e21e8bcd8bda 0x2f4618f8bbd154d 0xd825e9cad50e35 0xd345424bd580ce) (w 0x2f5e2bc8500950b 0x2f661e783bf054d 0xf8e14d82a307c5 0x2f6e5ec82e515f5))) (q (q (w 0x10525eec6a70e35 0x27442304bc99792 0x2f7e01f850293a3 0x101a3b4c7c50ed1) (w 0x1b4a5f0c6d114de 0xeb44434be38c5e 0x19a456a4be5925a 0x2cc25f3c71f0e3a)) (q (w 0x4944964b31863e 0x2e9c2084be9917e 0x2b5438e4ba7882a 0x2fb61e5841097d7) (w 0x2fbe45b81251249 0x2fc602082c504b5 0x2cf205ac4c30169 0x8ec5f84b3d80c6)))) (q (q (q (w 0x9f611e827c97e3 0x19c2194c23f0651 0x109422846718c86 0x17be21485ee88a3) (w 0x9ea21ac4230869 0x190432c427b847a 0x196e320865a8cb3 0x95a12dc23b04b5)) (q (w 0x8ec12e42578476 0x96611d825884bb 0x2b9a577c6c315dd 0x1b0c5524ae78476) (w 0x2fce1b589ca954b 0x2e6a598c36d1661 0x41c38a4b9b8a5a 0x194631c86508e2b))) (q (q (w 0x9ba327c6390c9d 0x107c276426f846a 0x10c620d843089db 0x197a330c63b0cc1) (w 0x8cc129465f8c76 0x28be35b8a2e84a7 0x2b8253fc37714fd 0xdbc5744ae19196)) (q (w 0x2c4610e8b1095d3 0x2f3a5cac6c91729 0x1af455f4bcf8c3e 0x2be60928af8957f) (w 0x2d72150c2a11591 0x11e44ef4ac9854a 0x2c7e2b28b1e93bf 0x42397c72f0021)))))) (q (q (q (q (q (w 0x1cb400847278e4e 0xde39d80368023 0xa62396c77f0531 0x1e1414c473b8f02) (w 0xae63c582b88533 0xe1a170c78d05c1 0x1f5423543878f52 0x1e063eb846a8eff)) (q (w 0x11aa3c2c7db08d5 0x1f7c235478b8fba 0x12be3f084ae88d7 0x1522276c7e309d9) (w 0x1fc42a4478d8fde 0x1a6641886988a93 0x1baa3d4c8490dd5 0x215c1c346eb9086))) (q (q (w 0xae642782b8870f 0x1a623c6c84f0f19 0x20b43a44699909e 0x1d9e40287668e93) (w 0x1d92257c805095d 0x1f143a547658f8a 0xde3e280368e97 0x1ec2170c7c505c1)) (q (w 0x211439647b1908a 0x1dfe422877e8e5b 0x1fd2375c8450dd5 0x211c39347c5908e) (w 0x1cee423873a8e4f 0x1d3a3c0c8470f01 0x20cc3b6474f9066 0x1dbe419876e8edb)))) (q (q (q (w 0x1e423e3c8330f8d 0x209c0084791904e 0xa6641382988023 0x1d0a3c2c8270f09) (w 0x1fec3a947438ff6 0x1d6e3fd875a8ea7 0x1cba3e4c7fb0f91 0x1fec3c5472f8ff6)) (q (w 0x1d763db875c8f17 0x1eba3b8c7b70ee1 0x1edc3a247af8f6e 0x11ce23980248e8b) (w 0x92213c4270049 0x233c01244238846 0x1f564af80248f6f 0x9220cc4190049))) (q (q (w 0x10a40124425884a 0x11be23780248853 0x9223cc4790049 0x252401247d792aa) (w 0x1f7649880248fb7 0x923efc96b0049 0x253401247e192c6 0x1fbe48d80248fc7)) (q (w 0x923f8c9590049 0x240c01247f592a2 0x201643480248ff7 0x11ea012c88d0049) (w 0x234c23d40238046 0x6600c847a904f 0x209a00fc01f08f5 0x9042f7447b91de))))) (q (q (q (q (w 0x1ede11887b68bdf 0x10623eac8ed0fa9 0x904214441991a2 0x209e3618ae88853) (w 0x1f6a3ebc8e30fad 0x232c3ee47db91ae 0x1f7e47d87de8fbb 0x1f8a3f0c8f30fc1)) (q (w 0x231c3f747e391b6 0x1fc647387f08fdf 0x1fea3fac8df0fe9 0x217c40247fb9186) (w 0x964418024900b 0x277a416cabd06cd 0x188c5c3483188e2 0x210e1258b369067))) (q (q (w 0x211600f8019084d 0x211e27989dd0cce 0x1002424ca710811 0x213e1f689e9144e) (w 0xcba42bc24b0bf5 0x211242fc24b149e 0x190432988470b5e 0x14044f284f309e2)) (q (w 0x227a320c6c50af2 0x1e72422c3a5074e 0xcc41248319062e 0xf412d4847865a) (w 0x217a434c34715d6 0x217e35e8a591016 0x6400f802312cd 0x4bc211488d936e)))) (q (q (q (w 0x4941ac48c78272 0x16bc00f48cf87da 0xb2c38848d38b4a 0x1a94481c65911df) (w 0x1b1428084ff092a 0x24c62bc891b93ca 0xc543678a470661 0x253621585029293)) (q (w 0x21224a8ca6f0809 0x25443674955874a 0x257e35a897092b3 0x1c724b1c43d1219) (w 0x10fc394496b8dda 0x26de288851509d6 0x16762cf859d0f15 0x270a2cfc315119d))) (q (q (w 0xeb444249df94e2 0x240c3864a27874e 0x1acc35a89a69207 0x16bc26985de949f) (w 0x2af6279842294e3 0x242a574c4ff13f6 0x240a59bc6b50d6e 0x242a5aec4fd092a)) (q (w 0x18a44d34b878c52 0x213e1d2884e97eb 0x270c5fbca6f0da1 0x1fea5fdc3ad17f3) (w 0x10525fec139025e 0x297c1974bdb97b6 0x2ffe215850494bf 0xd0a5edcbdb0821)))))))) (q (q (q (q (q (q (q (w 0x2b241908c01808a 0xd045f881c69593 0x17dc34687029807 0x301635c880b13ae) (w 0x1962558cab108c5 0x1b7a603c499058e 0x1e72604c6c10a56 0xd12605c26304d2)) (q (w 0xa9a564c3211592 0x1f6a183c3070602 0x99c5df4c0d81fe 0x30462ca85d0981f) (w 0x1c621c9c3210725 0xa22609c65d0b22 0x3aa60ac2350466 0xc8c0a0c4f70282))) (q (q (w 0x20f260bc0ff0306 0x1b5e36b8c198ef2 0x223260dc5bd12d5 0x1bc43884c1d8b6a) (w 0x308605281ec983f 0x180a611c0490869 0x12643884c2584ce 0x12642b8888c984f)) (q (w 0x30a63768a230e22 0x6400f80230fb9 0x30b6132835a9857 0x75a617c1e30199) (w 0x1c144dc4c318ed2 0xeda619c6390c7e 0xa643da43b78f56 0x10d23d5c38307ea)))) (q (q (q (w 0x141461ac4970086 0x30de3648115038e 0x1c1a61cc63f0e05 0xe861d08c3b8dd2) (w 0x194261ec5851119 0xabc241877f103a 0x1cb43c74c3f8c72 0xabc328478f85fe)) (q (w 0xc7c1b583449883 0x31162c8896a9887 0x2f9a623c63d0bed 0x31261b5840f078e) (w 0xd5a625c6950c05 0x18e461c4c4d85aa 0x8d4119828a9873 0x3146156870a989f))) (q (q (w 0x104a629c39b1875 0x2b643814c55842e 0x22a262bc64b08fe 0x15c3014c598b7a) (w 0xb641698bbe98b7 0x317e406883c98bb 0x1ad42f686d30bee 0x12a425685fe98c3)) (q (w 0x316e02a8c5a98c7 0x22fa632ca19116d 0x198c3414c678b7a 0x31ae2f685f498d3) (w 0x31b636383cb1445 0x17ea637c66915f5 0x2082638c4850912 0x310631c8c410f12))))) (q (q (q (q (w 0x1c7a639ca191275 0x1b244be4c758cc6 0x31e62f68c5a98ef 0x311a63dc5bd114d) (w 0xab43824c478c72 0x17c44174c7d8c9a 0x2b6438245f18df2 0x2b6626484608df3)) (q (w 0x17ea63fc0490845 0xfa42024c818e02 0x2abc63e4c838736 0xc41454c7d8c9a) (w 0x8c00f87d6990b 0xabc6284c878032 0x322626485d498a3 0x31da645c6630e41))) (q (q (w 0x183c41f4c778d8e 0x26ea647c463191b 0xa3a4ddc3cb11f6 0x16f429346d78dae) (w 0x31fe11d8c7e9923 0x324e2048a6f0da9 0x1c7249fc93f1855 0x1b943904c2b8d4e)) (q (w 0x24a41868862992b 0x32661f78406992f 0x326e28184930b1d 0x16ec64ec6671545) (w 0x32863318618993f 0x20f636988171079 0x332651c4930095 0xda2652c0a909ae)))) (q (q (q (w 0xc242094ca784be 0x193a654c20d17ce 0x1e1a655c78b103e 0x184a656c2f105ee) (w 0x104a657c66504e6 0x2f9a658c30d0446 0x1f8a624cc490612 0x261c0118019003e)) (q (w 0x1ed63da83f6930f 0x175a659c6a30e41 0x19a438d4a9f953e 0x32de31a8b3a996b) (w 0x2f4a65cc8130519 0x117a65dc3090606 0x4546214cbd885e 0x3152621c6c90792))) (q (q (w 0x12ac3014c55861a 0x99c2f68621181e 0x32fe00d80b68957 0x140c660c4930869) (w 0x540818cc38a02 0x163c10580c8998b 0x331e23a80a909ae 0x1b0c569882704b5)) (q (w 0x6421a4ad386de 0x140428184931993 0x3336333871e9997 0x198c38c86a30c25) (w 0x1a8c3084ccf8c62 0x333c33185190e32 0x1e9c40d4ccf8c62 0x15941d689fc99a3)))))) (q (q (q (q (q (w 0x1cae395877293fb 0x22ba54bca970801 0x14ac2804cd38b7a 0x140c6608cd589de) (w 0x335e50d85d09983 0x17b41338cb90c05 0x12ec3904cb98c42 0x138625884e099b3)) (q (w 0x174266dc4cf0bad 0xc0c1534cdd8aca 0x8ec1a14cdf8612 0x13444354ce1847e) (w 0x3396353834699c7 0x25e2673ccdf081d 0x1b9438d4ce99812 0x45408b802499d7))) (q (q (w 0x8c00f87e099db 0x27541ac4cef9366 0x40c2124cf18f72 0x33b60818cec99e7) (w 0x185430882e904f1 0x33de2f786ae99eb 0xa322f7c6450bdd 0x30041a246458eee)) (q (w 0x309e6138a229803 0x2daa67cc11906b9 0x13dc2134b6b872a 0x2b3e3338ace99f7) (w 0x27b267ec091038d 0x33267fc6530b06 0x2b4a680c305014e 0xd12569c36f17a2)))) (q (q (q (w 0x2bba681c11515be 0x2f44569870f058e 0x2b4e1b786c30dda 0x2bbe1bc86c30db9) (w 0x339e1e58ac919cd 0x132422d84a90ba9 0x326617a8c989a0b 0x1ae4216864b0be9)) (q (w 0x342663185d49a0f 0xd5a685c7c9103d 0xd6a686c3eb04d6 0x128c2ff4d0f84da) (w 0x342668484a7894e 0x116a688c8230cc1 0x332689c41d0836 0x175268ac0cf0072))) (q (q (w 0x9b4301459b8b36 0x16d428f44438886 0x2e063478b809a2f 0x200468cca6d0d99) (w 0x14643094d1b8ba2 0xe9c38245198c22 0x347e25d84509a3b 0x3940cb46098c12)) (q (w 0x348e29986de9a43 0x1744692ca05107d 0x34a626885d49a4f 0x34ae12f811906cd) (w 0x140a696c6710e35 0x188c3664d2f8d82 0x34ce2c8850e9a63 0x13fa69ac53b143d))))) (q (q (q (q (w 0x337c20a4d378af2 0x32ea69cc411077e 0x1842284d3b8cc6 0x14c409b8a209a7b) (w 0xd9402f81709443 0x17443f285109a7f 0x350e09e85209a83 0x351635b85651a35)) (q (w 0x2f6420786751445 0x5d26a3cafb0cd2 0x29dc2914d4980fa 0x12e42284a77827a) (w 0x5ca6a6c5211a97 0x353e03d82110266 0x96a188c2e50621 0x1740ba4d518092))) (q (q (w 0x1a3c6a04d5382de 0x96a6abc9d91aab 0x356e1a38d5995d6 0x14126aec08f01a1) (w 0x1b241a24d5f89e2 0x2d865b089c49ac3 0x358e0fd85990ba9 0x3596082807d02d5)) (q (w 0x9e405382e3018d 0x35a627785229acf 0xd846b5c25f179d 0x35be21e85149adb) (w 0x9cc3368bdd06c1 0x35ce033827a9ae3 0x35d61e8858713f1 0x35426bbc2c1081d)))) (q (q (q (w 0xc1c2064d5195d6 0x14a45264217842e 0x273c5398b429af3 0x35ee171827a9687) (w 0x1c4a6bec7cb08c1 0x7840e14d7f8af2 0x13a46a041df83be 0x10226c0c55d0b26)) (q (w 0xd5a6c1c3ab18a2 0x1b426c2c235046e 0x275441a4d87970a 0xc541ac8a5b1b13) (w 0x363629589469b17 0x363e27e80470a01 0xc8c63f4d918d82 0x251a6c9c341068a))) (q (q (w 0x38420c4d958a6a 0x18c461289569b2f 0x108420e861b12c2 0x19a438f4d99902e) (w 0x365e0868d969b37 0x20be41788350da1 0x116a6cec537128d 0x367e20d841d0c5e)) (q (w 0x1b4a6d0c53713f5 0x155c38e4da3906a 0xa643d44da58aa6 0x10241f583e70556) (w 0xe941008405065e 0x1f0c234895b119a 0x17d26d3c3150e7a 0x19244a986b50c52))))))) (q (q (q (q (q (q (w 0x202c6d4c4210836 0x254c35a86d1106e 0x317c2fa4dab8e1a 0xa9c33487189b5b) (w 0x1c44386838b0596 0x154c2ab895d11a2 0x36b43674daf8aa2 0x36be6d789609b5b)) (q (w 0x14826d8c4df0bc9 0xd644a581190a62 0x27d26d9c3ed119e 0x1d024fac41f083a) (w 0x6a46c184090176 0x159410083ad0bae 0x1194003895b119a 0x181c64589568177))) (q (q (w 0x119c20e89610cc2 0x181e3c4882b0842 0xfac4ad88cd1b06 0x275c42087c307ce) (w 0x1b4441a8a73106e 0x137424f47418d66 0x642c2843312c2 0x1c2c04580a90c92)) (q (w 0x1d0410183fd10ce 0x1b4441b89d712ba 0x127e10481ed0d66 0xbec15380a710cd) (w 0x181c4ae88d10552 0x127c2e386fd0812 0x8240c181ed0832 0x1b9405d888b030a)))) (q (q (q (w 0xd441aa85910d32 0x2814289850f0232 0x1d944eb89cf14e6 0x20dc41a883f0f86) (w 0x107435986d11082 0x10844ad88cd083e 0x2ee1f383eb02ee 0x234404580a707b1)) (q (w 0x254a05ac0b512ba 0x127e36883d98d6a 0x144c37ec9cf106a 0x2d40f687418232) (w 0x60c2c384190e3e 0x365c20f841d0412 0x107c20e8740816b 0x2141d481a28e83))) (q (q (w 0x1ea43a6829901ee 0xf6434c8da70dd6 0x1d944e7851306a2 0x127c4208837106a) (w 0x256c466841f083a 0x11a4210800f000e 0x1bae1f383eb02ee 0x256c46682fb0c0d)) (q (w 0x1ea63628daa8c0f 0x25a405a86eb1115 0x1ea2375c9470176 0x36ae4ae80230b06) (w 0x641c585830e21 0x2a46d58419032a 0x1bac433821103da 0x2d43a086ed12ba))))) (q (q (q (q (w 0x251c05d89690d8a 0x25a405a888b0402 0x106205ac9470176 0x60c2c383d715da) (w 0x804101888b10ce 0x164437e850e8177 0x2d620f841d016a 0x1bae37686c50e21)) (q (w 0x6926d5c62b0bf1 0x1d0c3a9808701ee 0x256c4668cad05fa 0xe64232800f000e) (w 0x156c2c3888b074a 0x101c1ca82ad0dd6 0x21043e18765080a 0x2d44a3849f02ee))) (q (q (w 0x1f41bf816a800f 0x60c6c584190232 0x2ec44588671202 0x1c0f882010406) (w 0x251c6cb80b50d96 0x1e48c8da5125e 0x62007c5c91b3d 0x31c06880a909ba)) (q (w 0x2584433807d0116 0x824177895d05fa 0xeb444581830832 0x143c0078be1080a) (w 0x20fc3e189cf0c1e 0x1acc3688841106a 0x107405a800712d2 0x24bc48c8da5083e)))) (q (q (q (w 0x49461887ec800f 0x7ec007c9f50b32 0x5dc00388ab07da 0x1742003c92f1232) (w 0x1b5441f8a050ad2 0xe6c1cc8357050a 0x1d1c3e2873b0636 0xab416b82fd0146)) (q (w 0x1da4202840703b2 0x233423387c30f4e 0x11a4232800b12b6 0x2e0fd83ed02ee) (w 0x25a44a386ed0f51 0x1744368855b0d66 0x7ec00588071082 0x2d61c8871c8147))) (q (q (w 0x13bc29685211a42 0x22ac0518591128e 0x27ba051c92f129e 0x251c05dc4ef0a5a) (w 0x1c4a580a31296 0x1e6d28919129e 0x21043d385ab1b65 0x254c45586290d9e)) (q (w 0x240435883151442 0x13bc6cb8da10a02 0x25c4f040a38a62 0x88410a8190834b) (w 0xa1664686d083b3 0x25a2051c0a3128d 0x27a41d689011402 0xfb43e187a71386)))))) (q (q (q (q (q (w 0xb5c3f6851285af 0x64c455838b024a 0x107411082151116 0xb5e051894b083e) (w 0x119620f841d0a25 0x365c27f803f02d9 0x18bc22f4467928e 0x107424fc06f08d3)) (q (w 0x367423347a98836 0x252c16b84650232 0x2464003892f0146 0xdfc0b744679b4a) (w 0x3844a3853715d2 0x119408c84670832 0x28c4a586cb11a2 0x3694497800705ae))) (q (q (w 0x1c7a051c6fd1232 0x119e33382d78b5e 0x251a3e2c1910046 0x10623f6c9690af2) (w 0x134c4adc0230032 0x2ba64ae848f1443 0x251c2bb857b0f89 0x3674574895d14f6)) (q (w 0x25846d280070146 0x28e35987ec800f 0x1f162f384b703d9 0x219c114849f02d5) (w 0x106c20e8d9f09a2 0xf240ca449f86ee 0x317c2fc47ed8716 0x1ad43158ae98da6)))) (q (q (q (w 0x1fb41a0824312a6 0xddc6cb84210836 0x253c142849e8fdb 0x84c359816f0a6e) (w 0xe2c1e5819312d2 0x39407383450e2a 0x365c36483770fda 0x87c1098190850b)) (q (w 0x106c20e8468893f 0x106c1258daa88d3 0x1b3a38ac6b70842 0x30c640587ed906e) (w 0x1adc31789530e2a 0x36944a382851202 0x17fc4ab4007800e 0x1c7c32e8663050b))) (q (q (w 0x143c31789610b22 0x107c20e852d1296 0x20d453989cf0842 0x367e1e887129b17) (w 0x5ba6c5cd8b128d 0x19ac30c4dab8426 0x36d60c1888a9b67 0x36de210841d1849)) (q (w 0x1b52510c4d91441 0x16cc38f4db9991a 0x199c2df871e9b77 0x36fe40587149b7b) (w 0x44c20c4dc1906e 0x217c41b4dc381c2 0x36d44554dc58d9e 0x309c2df80189b6b))))) (q (q (q (q (w 0xa7c151838b17d6 0x257446881950322 0x25825f5c6ed0d7e 0x161c38883c5196a) (w 0x257446886ed17d6 0x1f9a5f5c4190d7e 0x2404289862d10be 0x5b41bd83950232)) (q (w 0x107c20e8175038e 0x106c55a4dc78836 0x2fac4a34ab58842 0x2fae00389651b4a) (w 0x1fa6e4c73d1021 0x103c2088171018a 0x148a062c37d0a72 0x14ac6e5c5210972))) (q (q (w 0x251a6e7c94b1b9b 0x3940708015018a 0x3746116816e818b 0x372a6e9c52b0a41) (w 0x33544a34d8d9b1a 0x3940748d8c9bab 0x37526c6c95d0046 0x251a6eac6bf01c2)) (q (w 0x36366c68dd50b06 0x1afc6eac4991445 0xd126ebc6bf0e22 0x16fc38e4dd986f6) (w 0x33da6edc3ed1156 0x25744b086db0c62 0x8046da4cf78d7e 0x3a467b4db583f6)))) (q (q (q (w 0x14e44a340e781ce 0x14e42c6871099ef 0x36d400788ab0306 0x376c35f8177129e) (w 0x25746eb802301ce 0x36344a580e71b2a 0x3352062c0c5125e 0x36364a380e78b06)) (q (w 0x3126ebc37d1a45 0xc1c03f40c58dda 0x64c109841502d6 0x257446883d106fa) (w 0x7744b54ddb8716 0x3940708cf702de 0x160c21a85029bbb 0x1bb438689470a72))) (q (q (w 0x37741bd83db0596 0x38400a86bf0306 0x27d26eec38b01d2 0xc5446787a50fd6) (w 0x22ac0c983d71202 0xf5e497838b1bba 0x8a6eec775051d 0x148429184b91b1a)) (q (w 0x376c1eb894b0a66 0x38400a86bf12ba 0x31606280e501d2 0x2faa070c6bf01cd) (w 0x25946d28919018a 0x124c28140c5800e 0x326c28040e78a02 0x14e436086de87af))))))))) (q (q (q (q (q (q (q (q (w 0x1f422e886697d7 0x117620d841d00de 0x1c740f081dd02d9 0xdf4497820108ba) (w 0x3a4213819117d6 0x365c29c83d70d4a 0x25a4468888b0aca 0x219a0eec6c1129e)) (q (w 0x117603e845d0406 0x7860a381e10e39 0x82445583ed001d 0x7840b64c9b83e2) (w 0x370c0bb845d1936 0x1c4b285390832 0x2464277894b0d4a 0x1b041be86de83c3))) (q (q (w 0x254a6c6c53908bb 0x13fc01f80431b8e 0x24bc64d81e10ab6 0x2464277894b1b1a) (w 0x14e420c8dc302ee 0xcba0f0c00712ca 0xe9c1258abf1b92 0xdec4978901062a)) (q (w 0x254c0ba86b906fa 0x140428181af007e 0x108420d853903c2 0x1b0406289691232) (w 0x10646e1800712ca 0x326e22389cc83c3 0x259406281e103b9 0x7864a78da5000e)))) (q (q (q (w 0x36d41f6800f1b9d 0x5dc0b7837d125e 0x6bc01180e901ca 0x22ac29c850101ce) (w 0x370c0f080e90306 0x24644ae86c103ba 0x31400389651b4a 0x189c6db400f929e)) (q (w 0x3a66788404818b 0x17420d7c8d117cd 0xbf420341dd83f6 0x365e3618dd883c3) (w 0x251a6dac65d0bfd 0x2574510400f801e 0x64c14f8be69443 0x28842f38a7b0442))) (q (q (w 0x1b8a6e1c96111a2 0x27a26e3c53b06fa 0x252c1f681251532 0x10742d985ab1156) (w 0x370c54cc591083e 0x373e29d837b1202 0x2594007853b1b85 0x24026e1cda5000e)) (q (w 0x370c36f86c31532 0x14ec6d289191b9e 0x2a660038965001e 0x24bc1be8b4b128d) (w 0x3c00389651532 0x3e31886da800f 0x1b6c54cc6c1128d 0x147c03485209b4b))))) (q (q (q (q (w 0x6542f7838e9b87 0x112400f80e70212 0x370c2918553089a 0x14cc4a386c109de) (w 0x1c00d895d0276 0xfb40fd84068893 0x13bc2958dc29b9f 0x1d9e3b387a49bb3)) (q (w 0x148a3d2c4b3003d 0x333c4b04ddb80ce 0x10746cc8b6c999f 0x333c2c88da5083e) (w 0x2db6224894b1232 0x1462667c20f0bc5 0x2db26ccc71b0d46 0x36544a74b6d99ee))) (q (q (w 0x37862c885de9bbf 0x7a6f1c6e50d31 0x17a42a984b309b2 0x4cc0f64de58bc6) (w 0x16c4057801b03b2 0x15dc2bd801f0322 0x6c4ae8551128e 0x37944b04de7929e)) (q (w 0x34b26f4c95d042a 0x12cc0cb82a30722 0x178c2f48de50aa6 0x2f9c27243918036) (w 0x154c0c785df053e 0x884115847508e2 0x37a41c888d103b2 0x253c00d895d1bce)))) (q (q (q (w 0x63e5b680071bbe 0x32406782bf035d 0x219c4b080a50422 0x134403785911156) (w 0x117c4e289f5098e 0x206430787eb08b6 0x107c20e8627018a 0x11244a580070836)) (q (w 0x63c5b689571232 0xc5435d8330831f 0x219c1088c20835f 0xe463178d1309a2) (w 0x652224c3a50661 0x2c5a2abc6f10aae 0x13bc29686c50212 0x107c18a882e96db))) (q (q (w 0x290c0c8482f8842 0x14840308553093e 0x13bc05d852d0a46 0x64609d801b128e) (w 0x148445585910015 0x4ec36888410176 0x24bc1ec852d09de 0x259400389470322)) (q (w 0xe42005c919031e 0x273c28785910266 0x183c20f841d106a 0x14020c8c6d1107e) (w 0x6421c8c5550aa2 0x1bf44fa419187b2 0x2c4a581911156 0x24640c78965000e)))))) (q (q (q (q (q (w 0xe2c6d781948017 0x1b142bc85570e22 0x2c4a780070036 0x12543d24191928e) (w 0x1a9438685e90bc6 0x4241c885011a6e 0x8844a386c50a6e 0x6442c0800712ba)) (q (w 0x1c420c8c00b129e 0x2bc0f643918d4a 0x127e3528dc287b3 0x75e0eb876706b1) (w 0x178a2abcb9f0e25 0x14c46e14767845a 0x22ac10a85e28f4b 0x1b4441a89cf13ea))) (q (q (w 0x154c4b289690d66 0x1e944a58d9d0aa2 0x2f022aac5530aaa 0x11923d2c4ef0a52) (w 0x4ec4a586d1170a 0xc541984a438232 0x4244808a271a5b 0x5b40768947021e)) (q (w 0x1acc36888410e7a 0x1b4441f860f0f52 0x6c0ec86b31486 0x6444b485551b3a) (w 0x2464003818f12ca 0x11a200dc00b129e 0x18bc0ecc6d3191a 0xecc445455580de)))) (q (q (q (w 0xc5419881090f53 0x3b41bb8901128e 0x252a521c16d02e6 0x36be08c813b08ca) (w 0x273c6d78d8b1485 0x1b4c42088350e7a 0x155411686b30c5e 0x154c53e45558d66)) (q (w 0x29f62bd89469487 0x25a400d8555125d 0x2594005894f0322 0x1e48c8007031e) (w 0x17a2005c01f1441 0x1e426388670456 0x3aa00dc4691a26 0x4c407d832309ee))) (q (q (w 0x6462d585de831f 0x1402234c62b0da5 0x183c00d455589e6 0x1ad431486d3107e) (w 0x22aa00dcd9d12a6 0x854510c92f17f6 0x222c2bc8969045a 0x6c0518a7d128e)) (q (w 0x7c4ad4a7d9232 0x2fde5fb840892b7 0x123c269895d0015 0x252c5b8895a8017) (w 0x2c2f385910a1e 0x273c4a3856b0aee 0x29f44a98469106a 0x367420f895d083a))))) (q (q (q (q (w 0x256a005c01b0146 0x28e2d7801b92ba 0x35d2005c00b12c1 0x1bcc2ac495b8d8a) (w 0x12d438f45598b4a 0x1a943864a7d8966 0x1b14246849109fa 0x362e11685e69aeb)) (q (w 0xdec6d7c6c30dbd 0x18c406289569bbf 0x36963188da49bcb 0x2afa051c5a50145) (w 0x24044a980c514ea 0x255c210841b06f6 0x2c4b289611b4a 0x36bc4804a759232))) (q (q (w 0x31440a880b157e 0x36944ab8a7512a6 0x2464210841b12c2 0x370a062c00b12ca) (w 0x3f420c4a7589ea 0x25946ca80c49b4b 0x1af455a400b8016 0x36561d3832e818b)) (q (w 0x36926f3ca730c05 0x377c4804da5821a 0x379440a880b157e 0x25844a984211232) (w 0x42466a4de58836 0xf944a34de98d82 0x34267bccf71bca 0x2bea6f2c4dd0122)))) (q (q (q (w 0x164438e4deb8cce 0x37be31786d49bdb 0x12ec2588da90cf5 0x27344b08cf712ca) (w 0x1ad436888371016 0x18d26f8ccf712ca 0x254c6f889cd088e 0x6c67b852d09de)) (q (w 0x24ba6f8c5830ae2 0xe54177830d0812 0x1724387868110ce 0x1bb433384c709a2) (w 0x17d428786491a26 0x1f0c40589cf0c1e 0x20dc41a883f0d6a 0x186c36a89531082))) (q (q (w 0x108420d841f083a 0x33dc4b2800b129e 0x131c333867a9be7 0x202c3078da908b6) (w 0x18a43688837107e 0x259420d841d0d6a 0x25846f9895319ee 0x8042024da98d8a)) (q (w 0x37c46d4894a9be7 0x36a62c185710036 0x37c609d81310831 0x1acc6e0cdc10da1) (w 0x36a44b48cf712ca 0x7744974df592a6 0x5d409b83771156 0x37de005894f02da))))))) (q (q (q (q (q (q (w 0x39c6fb803f0869 0x7c429684ef1736 0x107428785d11296 0x43c005894f083e) (w 0xa041ae4df78d92 0x764455892f07da 0x46409b83770bf2 0xfc0b681750c52)) (q (w 0x108420d8953086a 0x20dc40588410f4e 0x33dc4b286b30da2 0x13bc0738b9b1232) (w 0x222a6fcc10f0d92 0x87410882291442 0x33dc4b286b31232 0x288426888669443))) (q (q (w 0x253c6fc81f10bae 0x1b4441f8a050016 0x37e667b89650d66 0x1b941f583550c0d) (w 0xeb438384050812 0x219c445892f0742 0x7c451082090426 0x20dc4eb88410f86)) (q (w 0x27d4455846514e6 0x1acc3688835139e 0x7a448c8cf712ca 0x27d423288ab0232) (w 0x1c6fc86079296 0x20fc5028df70b22 0x1acc3688835139e 0x37e648c8cf712ca)))) (q (q (q (w 0x16446fc852d0c0d 0x37d448086079bee 0x20d441f89cf140a 0x156c48c80070da2) (w 0x25946d489690d66 0x16642e84da999ee 0x147a6fbc1f51beb 0x36a44a34df988a2)) (q (w 0x37ee31789649b53 0x1c3034dfd99ee 0x20fc5028835139e 0x1acc4a389190d9a) (w 0x2122303ccf712ca 0x344c0ec85cb050e 0x253c366883f0c1e 0x33dc4b286b30016))) (q (q (w 0x222c1a483c9125e 0x17c42b287010626 0x17e42fa82430c0e 0x1b3441b88351016) (w 0x1acc210841b083e 0x33dc4b2800b129e 0x251c4a986c9021e 0x25222e5c9691bfa)) (q (w 0x1acc07681090f52 0x24642e58901128e 0x17d667b896512d2 0xfb4068830d125d) (w 0x2ec6f888ab0086 0x4641ac84651296 0x13444338a2102da 0x116c4b0806f098e))))) (q (q (q (q (w 0x106c20e84ff03b2 0x1e9c18a89471b52 0x183c41a89cf1082 0x2c4a786cf107e) (w 0x1acc48c85cb1202 0x17d467b896512d2 0x164451081e88b97 0x143c43388ab0232)) (q (w 0x252c26889f508ca 0x183c2e5852d1a26 0x1b3c41a883f139e 0x1acc003841f083a) (w 0x253c4b48919128e 0x37f467b89650016 0x1c10481e88b97 0x119408c89f51156))) (q (q (w 0x107448c850f0b22 0x84c0f445f5883e 0x17d44458da7125e 0x143c45581190b22) (w 0x20d44e789f508ca 0x1adc41786d11082 0x2464003841f083a 0x2c4a785cb0dee)) (q (w 0x2802005ccf712ca 0x234438f82eb154e 0x7bc6d485cb12ba 0x143c4558591000e) (w 0x246420f841d13ea 0x259437e800b1202 0x33dc4b2874119ee 0x33dc6df8964800f)))) (q (q (q (w 0x198c57d85ca8017 0x255c30e8db688cb 0x2c40a896108ca 0x2e67b89651232) (w 0x1196087852d1499 0x2c48086c7128e 0x252c2e58da912a6 0x13d42904007800e)) (q (w 0x172e3768b568017 0x22aa2facdb908bd 0x34fa303c94f0b32 0x84430346fd8272) (w 0x2e1428946078456 0x1d0620f841d0da6 0x2aa23d4c2dd0cc1 0x16442cc88ab0cc6))) (q (q (w 0x20d4234482f800e 0x255c417850f139e 0x1ad44b0841f083a 0x144c6958bcc905f) (w 0x107c20e89cf14e6 0x18746d1861d000e 0x251a417c6b5105e 0x1afc36e48ab97d6)) (q (w 0x20bc45589649233 0x1adc6e048ab92a6 0xdd4480896512af 0x1c45589f586da) (w 0x27d400348ab92a6 0x35142c2888a9443 0x152c0f889690036 0x140c27f816f0d8a)))))) (q (q (q (q (q (w 0x16445cd89011442 0x13bc29085230972 0x252c2968007027a 0x29364a986291156) (w 0x29346d2806b06cd 0x4f429684ef0a46 0x22ac4a58a21000e 0x3022526c94712a6)) (q (w 0x29344b289531442 0x22ae4a388ab1296 0x253c510c53b0dbd 0x293600383751156) (w 0x31630d80c512a5 0x37ec526ca991499 0x4e46d289469533 0x2aa6003817302ea))) (q (q (w 0x254c35a841b1b89 0xe9c52689651532 0x2aa403781d899ef 0x2a6467b892f045a) (w 0x259435a88ab129e 0x253a0ecc953149a 0x7660ec88ab1b3a 0x24bc1d3862b1b89)) (q (w 0x1c20d81d906e2 0x254c52689650d6a 0x15e436284fc83b3 0x22ac4a789471553) (w 0x6a67bc1d912d2 0x27b42788a710ca6 0x258467b89470af2 0x7644b488ab129e)))) (q (q (q (w 0x766455894f1b3a 0x22ae08786c9068d 0x251c455824315d1 0x240418f836d1532) (w 0x29344b286b503b2 0x1c210841b12a6 0xfc023817083b3 0x17c0308a76808f)) (q (w 0x217c41b86d4949b 0x24044b283a70c56 0xdc41b68375125e 0x1b5253bc0070836) (w 0x2a4c1964a9998be 0x1f3422f873d00de 0x186c062885f1022 0x255c4b285391626))) (q (q (w 0x29dc20d841d0496 0x1b246a888aa818b 0x314480831f021e 0x31653b81d9000e) (w 0x14b44a7882f1295 0x8a403f4a938a6e 0x11c0b8816f149a 0x43c4ab8900808f)) (q (w 0x2a4c00381d9008e 0x28ac52b404794ee 0x1c1d383ad1202 0x8b42084957872a) (w 0x20bc023894a94af 0x295c5f5894f12ca 0x3141ca8957125e 0x28a023c95314ee))))) (q (q (q (q (w 0x1bb44f6871d092a 0x11c4b481d90af2 0x16d4287894a8147 0x164425f84950036) (w 0x10744b5871b0e1a 0x1b1437681d9083e 0x20d44e7804712d2 0x19ac14240c58daa)) (q (w 0x17442c887210cba 0x161c00d888b0402 0x3142ad85830ae2 0x29cc210841d0dda) (w 0x253c41f8a05106a 0x11c4b486d50146 0x28e1b689ca8037 0x2f641538d771445))) (q (q (w 0xd8c1b3832505d2 0x6c497837115f6 0x1b14003895d11a2 0x287a00dc04712d2) (w 0x2594062c3750a72 0x11c4b480070036 0x186c5898dfa8037 0xdd46fd40478036)) (q (w 0x6e003801b008e 0x11e00389f512a5 0x46435a86290e81 0x6c4a9813d1296) (w 0x1e44334285800e 0x183c28a845f0c0e 0x2ad4404880f139e 0x5d4480861b0d7a)))) (q (q (q (w 0x259429c8aa51626 0xfc4a98047050a 0x231c4a58c7f1b4a 0x46409e8139025e) (w 0x106c468841d0036 0x2bea00dc1d9000e 0x6c4a340478cba 0x7662d78c9c8037)) (q (w 0x2b3a12bc2c504ad 0xd6a142c46d09a6 0x8c3ed441b93c6 0x10864bb801f0032) (w 0xa9c56a8adf0725 0x1f6a303c30b060a 0x33ea3a0c0fb0216 0x20be2928521089a))) (q (q (w 0x219e07c81050fb5 0x222e2bf80910385 0x216a497c5351411 0xd624a9c20303f6) (w 0x40c399468b8d16 0x1adc369495789e6 0x25de4f1835892bb 0x26ce4d9801919dd)) (q (w 0x345a4fac5850ae6 0x4cc5294a7789ea 0x2a361d98a8c9527 0x1752552c3b10e0d) (w 0x5ba55ac4d103f2 0x49c6164acf8a7a 0x30b63c3872f15d3 0x317e17584c30ce1)))))))) (q (q (q (q (q (q (q (w 0x365264ec53911a9 0x33be35d8233046e 0x10f45e78a130a29 0x15941d689d899ef) (w 0x344e1b78dae99f7 0x235268bcde70f71 0x180a69fc36f17d6 0x354611c8235087a)) (q (w 0x148a6bbc5391729 0x7cc4ac4d95827a 0x19c1b14d9d875a 0x356a6d2c31f06c2) (w 0xc7c6d287b70206 0x369646a836d0d92 0xd841398ad51769 0x8c457586370c6a))) (q (q (w 0x45c0098d3f063e 0xdb446a86c91b4a 0x369e5ba827a9b4b 0x1012339c67315f5) (w 0x18ac4704da983e6 0x36de35a88e09b5f 0x36be69f8daf11e9 0x19f26dcc10f11a9)) (q (w 0x23c46a888e50cc6 0x1ad42fb864905de 0x28c09e88e111b2 0x202c6d282390466) (w 0x305441a8a73106e 0x23d436a88410efa 0xd1a33ecdaf1a7e 0x36241ad4d3f8d5a)))) (q (q (q (w 0x369611b82350da6 0x6400f80230f6d 0x36be2d9896a8f6f 0x36fe3188d5111c9) (w 0xdec3638c9d0dbd 0x36dc23488e0993b 0x275441a8dee9b6f 0x37163128d509b83)) (q (w 0x29cc4788a1911ca 0x306c46c8def106a 0x37046c283ed1142 0x327447a83771192) (w 0x37126e0c67d118a 0x23646e2c83514e6 0x23d41f688a11836 0x306e33e88c5193a))) (q (q (w 0x1b1c475823119cd 0x306c6f74dc19b82 0x327447a8dc11192 0x37bc6c48d849837) (w 0x231464e88f51836 0x28644724c1b8cfa 0x306e4788c1b193b 0x348a6e0c62511c9)) (q (w 0x1c7a6f3c6c306f6 0x37ee32e8df18b22 0x1c846fec6a50a4d 0x38061bd8bea9bff) (w 0x378c3904e0391aa 0x8e411b85910a16 0x23e470188f50d66 0x193c382450b9836))))) (q (q (q (q (w 0x143c2fc881f0d1e 0x115c22c855d0f16 0x17542e884c9099a 0xffc1fd86630a16) (w 0x313c60a88f111ca 0x8e4119862f1b8a 0x1df447488cd0522 0x273c41b89d71016)) (q (w 0xd6c41f8a05106a 0x21043d38d85046e 0x306c47c86b30da2 0x231470188f5046a) (w 0x1acc36843ff8cfa 0x23d460d88f908af 0x31d447244599c06 0x22844788dc50b66))) (q (q (w 0x116442087a715f2 0x231470188f5046a 0xffe1ff88dd0cfa 0x2352285c6250c01) (w 0x36141f688a10176 0x1acc36888410f4e 0x380c47a8c1b11f2 0xffc46c867d118a)) (q (w 0x5ac114885c87ff 0x313c08c806f00f2 0x8d43d3877d06b6 0xffc4648377046e) (w 0x1b4a1ffc67d118a 0x36e41ff467d8d66 0x23d431784591082 0x13442eb43ff9c06)))) (q (q (q (w 0x207e4ff866088b3 0x186c3158b3911e9 0x23363178da490bb 0x21043d383f51b09) (w 0x23d446681250da2 0xa5c14a8beb119b 0x23761ff88c10d76 0xa5446e837d1199)) (q (w 0xffc46086bb052e 0x1e417f42979192 0xa443178c4f182a 0x1b44420877d052a) (w 0xa461ff88c10d76 0xdc41488beb11e9 0x1ec43c88297118a 0xecc079874d0ea2))) (q (q (w 0x33bc199832f1192 0x2354119800d000a 0xffc46086bb14b2 0x33bc4604005846e) (w 0x186c6df400d87fe 0x1b0429c88f10db6 0x23541ff837f0523 0x1b4a14ac005102a)) (q (w 0x18bc1ff88c10d76 0xa541be88f5052f 0x23d214ac005106e 0x230414a837514b6) (w 0xa56002883707fe 0xa5e0028837052d 0x239217fc6311625 0x1440a8d51169a)))))) (q (q (q (q (q (w 0xa5c47a86c1052a 0x2c4a002c8f111aa 0xa5c47a80050c36 0x1462002c8d5052a) (w 0xe5453542958cc6 0x12741668658852f 0x1e461fd832e859b 0x22023d8c3751a69)) (q (w 0xe541d287110b0e 0x23761f288d4919b 0x2caa474c6a50a09 0x31446a49ff81da) (w 0x2322062c00511f2 0x3b4450816d0426 0x464092806f07f6 0x313c60a8333065e))) (q (q (w 0x1df439e8d8506b6 0x8cc11b82350f4e 0x231430d83ff1182 0x235429c88dd018a) (w 0x206c14888d4818b 0xffc46086bd018a 0x233446040c591c2 0xcba148c6c507fe)) (q (w 0x1bb414888cd9492 0x235400288f90466 0x230406288f50d6e 0x305246ec23707fe) (w 0xe5420982ef10ba 0x8dc3be873d065e 0x84c1ff88c10466 0x187464e88f090bb)))) (q (q (q (w 0x238442e88410da6 0x1447c88dd1192 0x31447a86b711aa 0x49445083ff1182) (w 0x217611b823506b6 0x14dc2bc839117ad 0x187464e43918d8a 0x20d436988f111c2)) (q (w 0x1447c885d13aa 0x230406288f50d6e 0x36dc47a485d87fe 0x351a46ec0c51143) (w 0x1bb414888c906e2 0x235436288eb0462 0xcbc478800511f2 0x8dc46e88410e7a))) (q (q (w 0x31447a86b70466 0x217446283ff1182 0x31625985e8800b 0x198c36e869d0a31) (w 0x18c414a42918c62 0x146636088d4852b 0xa2c2fc84530c05 0x1e645398779101a)) (q (w 0x8e411982350f26 0x8d61ff88c10d7a 0xe940768b171101 0x33bc197833311f2) (w 0x238447286bd046a 0x8dc566861b0c62 0x14641ff88c10466 0x236446a852b09de))))) (q (q (q (q (w 0x1a845b14235800a 0x23543608dd68473 0x1446c82351192 0x1466076894c846b) (w 0x23c242ec37d143d 0x1b1446a4235846a 0x1ede47587b6918b 0x194c386858311a9)) (q (w 0x1bb42dd85b50f6e 0x23c4462800511b2 0x1954389400592d6 0x155e2be85568f6f) (w 0x231611584df0bcd 0x13bc362852917ad 0x236652c87ec91ab 0x2f62002c00511f1))) (q (q (w 0x8d445048dd98de 0x140068a59106e 0x71c61a84fe801b 0x34ec6e08c149143) (w 0xcbc1ca841305de 0x1b44420877d0e7a 0x1adc1198231046e 0xffc460823511ea)) (q (w 0x2332118c00d1192 0x8c410f88810766 0x23d435b8233046e 0x141ff88c1046a) (w 0xcba002c00d1192 0x29cc285400d91b2 0x23c2118c6d1106a 0x1afc5114005800a)))) (q (q (q (w 0x8d63608cd48467 0x1d0211bc4ef1ba5 0x1b2423243ff821e 0x142e30e8bcc88cb) (w 0x31e23a0c61d177d 0x13bc6e648818c3a 0x23262478d749183 0x20c2445c2251115)) (q (w 0x1af442b48318ae2 0x213e0f9884e90af 0x331246cc61d18c1 0x1bb461348e18d92) (w 0x23ae0fb8c9891cb 0x2e9a142c4770509 0x1b14614447786d6 0x23d610089fc91e3))) (q (q (w 0x2e0247cc6c91a05 0x1adc4aa494d8d12 0x210e35e884292ab 0x1be24fec6b317f5) (w 0x1ae462b46f98d72 0x29ae1558c7c9493 0x331a2f8c6ff0be1 0x1acc68d46ff88da)) (q (w 0x2cae3108c0e962f 0x2522470c4f311c1 0x120452449498d6e 0x29ae35c8a6a9493) (w 0x26725a6c6c719cd 0x1b425b1c6250c56 0x1af42fc4b8192be 0x30c45e6c5ed0496))))))) (q (q (q (q (q (q (w 0x127432c4bd78c3a 0x1c4c16681c697f7 0x35462d879c859b 0xccc19782d50706) (w 0x1cf4559835b0512 0x99c18a87a70efa 0xab4197479d800a 0x1df439e879d0512)) (q (w 0xa223cec267062a 0x188462e82df0e56 0x1cba395cb2b04ce 0xd6c0198c5b01aa) (w 0x202c4ea83330bf2 0x1af43ba877314b2 0x17b41a68007062a 0x1413386210496))) (q (q (w 0x1e740148332981f 0xd3400383150e7a 0x204422985f88f3b 0x303c14584538f3a) (w 0x188430186bd0f0e 0xc5439585ed04ce 0x14595863b0496 0x18ec35e84528e57)) (q (w 0x1884301828b1656 0x1982229c5ed04ce 0x9441994825904a 0x305624a8712981f) (w 0x14e460dc37b0dbd 0x106a613c6bf1266 0x17e2614c9d5139e 0x313e35e83331b92)))) (q (q (q (w 0xb54300cad70c01 0x10f42ff4ad785b2 0x2ffa62dc5ed18af 0x273c287845b09ce) (w 0x318641f860f106a 0x1aba4d0c9a1190d 0x14c44624c798dda 0x2cc445f4c7d8b56)) (q (w 0x175a643c915125a 0x168264cc6cd1a4a 0x144a2d0c7810ff2 0x33441ad47f9887a) (w 0x45c6794c9d979e 0x7bc1048194822f 0xc741ad41ef83da 0xaac1294cc5823e))) (q (q (w 0x331e0858d4884a7 0x335609880fb02dd 0x28fc673cc291069 0x1b246ac88aa99df) (w 0x8b40ba4cf3821e 0x134464c4d038a6e 0x2c5e2b28b169a6b 0x159443e4d4983ea)) (q (w 0x323c3664d5190b2 0x35663368720991f 0x260445a81251a81 0x1b3434486b51246) (w 0x35062e8880114da 0x26323f2c7e50a29 0x21fa58bc891162e 0x21626bac85b03fe))))) (q (q (q (q (w 0x35d66ba81f503f2 0x2d3e30c8643169d 0x7c00c80231009 0x3142f1487790ee) (w 0x36162d58526818b 0x369626c857f0bc9 0x210a6dbc5291551 0x2a243684db99016)) (q (w 0x36fe1d587069513 0x1492678ccf10805 0x626e0c05d00c2 0x14126e2c4db09aa) (w 0x17426e6c69d0d52 0x5f26e9c5d50902 0x14423417d800a 0x302e0028c0a908f))) (q (q (w 0x42391c0050e45 0x143934011800a 0x1cc600287308e4f 0x1cba394c0050e51) (w 0x143c3472f800a 0x1e2600287888f0f 0x1cb23c1c0050f05 0x1439d472d800a)) (q (w 0xa6600282988e77 0x28da4dbc005136d 0x146564a37800a 0x1e3e002878e995b) (w 0x1eaa620c0051881 0x1461647ab800a 0x30b62a585c0800b 0x262a6f1c4c9146d)))) (q (q (q (w 0x25b2701c5390a5a 0x14e44bc4e058a66 0x248c30e89249c0f 0x1fde3c287f69c13) (w 0x3812705c72f0f0d 0x2602702c6cb1c06 0x134443e4e0d8496 0x6400f87f49c1f)) (q (w 0x11aa4cac9950046 0xf9c6564e118e62 0x116a709c4050812 0x337270ac4c90872) (w 0x29cc5e74cdd8402 0x124c60a4e17906a 0x38661258332982b 0x386e373864b146d))) (q (q (w 0x387611685310bd1 0x4f470fc37106c5 0x2c82711c6ad1c43 0x1fcc2b34b21827a) (w 0xb0420945678efe 0x1c9c3aa42c18596 0xa6c15183da8eab 0x165c2c987d88fe7)) (q (w 0x389e12f8b729c4b 0xa3a714c25f0c31 0x1ab45ca4e2b8496 0x43c6a983451b26) (w 0x2cb44204e2d8d92 0x30641464b2d947e 0x37c0ba4c198da6 0x99c5594e2f82e6)))))) (q (q (q (q (q (w 0x37642778df89c63 0x191c321871a9c67 0x191e13d83608c87 0xd8a71ac2670519) (w 0xd8271bc3611ae6 0x35ce18f8bf31ae6 0xc541478a91065d 0x2bd271cc6bd0496)) (q (w 0x2bd630c8369086e 0x144234cc4eb0d31 0x156c64c4e3b823e 0x4c407e81709c7b) (w 0x41407c84249c7f 0x33ca07cc21d02da 0x36da720c31f06da 0xfac51b4db789de))) (q (q (w 0xac415a85f69c87 0x391650e84028563 0x302a723c6a106c1 0xcba724c3170632) (w 0x10f45b04e4b8492 0x11140938b8296c3 0x393635a86ce9707 0xd9a625cc4b06ad)) (q (w 0x4dc2924e4f827a 0x148c69e816c9ca3 0x376e0358dda9a7b 0x2d864e78a7316c1) (w 0x2efa729c37517d5 0x5ba72acabb1026 0x335c2044e578212 0x396603d817299af)))) (q (q (q (w 0x2de272dca15065d 0x1af41974b798856 0x1942284e5d8496 0x92c35e8e5a80cb) (w 0x173272fc3151cb7 0x32342304e618aba 0x398e18b832e991b 0x2072732c31b06ad)) (q (w 0x1cbc6564e678e5a 0x91c17b828e9cd3 0xc9c09f8b0e9cd7 0x1114285413f89e6) (w 0x12142eb4b0f84d2 0x1e22736c4cd08c6 0x9943944e6f85ba 0x99c20d4e718f06))) (q (q (w 0x1ba41cf87048837 0x39d6216845a9ce7 0x2a4a73bc03f09fd 0xeb44e14a9380f6) (w 0x39ee17e89549cf3 0x378a73ec07908c1 0x13342eb4de38aba 0x278c4674e7f8ac2)) (q (w 0x28da740c599024a 0x158466d4e838b26 0xbd41f5840699b7 0x3a16093872885eb) (w 0x3a1e201827f1565 0x1b52136c26d1705 0x9fc197495192a2 0x1e9c39e84031566))))) (q (q (q (q (w 0x132c51b4b838f86 0xdc41b34e8991d6 0x17b43ce828a9d17 0x87c72b479d8496) (w 0x1cc03b8e689caf 0x3a3e10181e09d1b 0x36c2748c1270e61 0x198c6dd4e938b66)) (q (w 0x3a5e32687049d2b 0xa2c14782d304dd 0x3a6e02c828a9d33 0x1c121fac7b307e9) (w 0x94c1464e9d8dd2 0xa643d642538516 0x2f9a3d6c2ad0772 0x3a5a654cca9079a))) (q (q (w 0x2cc44594e978756 0x41c1e48c029d3f 0xdb452e4ea186ee 0x3a7c4904a5d820e) (w 0x24a459888ba9d3f 0x3a8610f8ea09d47 0x3212752cbf31259 0xc41474c858052)) (q (w 0xdb44964ea78052 0x854115885a9d53 0x3ab617987829d57 0x3abe12283a30659) (w 0x3ab2036c0a500d9 0xe7c7314ead85f2 0xfa41f787829cc7 0x11ac3b8826e9d63)))) (q (q (q (w 0x1e0a137c439087a 0xc6c1a8835305c2 0xd461bb834085c3 0x1dc61bb89bb0681) (w 0xda4031c06304f5 0x1c7c35386690cc6 0x26ee09a81ed0e3a 0x3a6a759c21510fd)) (q (w 0x13c1454e9b80a6 0x3a6e74d851300aa 0xd8212bc04104ad 0xcb275ac23f047a) (w 0x117a75bc245075e 0x181275cc43f00e6 0xdc41b04ebb84ce 0x3afe09c87de9d7b))) (q (q (w 0x295a760cb311151 0x190c1534a5786ee 0x20b6321882c854f 0xf123cfc6430f3d) (w 0x190c56f43c58c86 0x2b763218adc95bf 0x11da1dec6430779 0x190c5ec44778c86)) (q (w 0x2a9e3218aa697b3 0x2d125e8c64317a1 0x190c00c4b458c86 0xc1e32183068033) (w 0x8a00fc643003d 0x190c46940238c86 0x332e3218cca91a7 0x23e2664c6431991)))))))))) (q (q (q (q (q (q (w 0x190c5a648f98c86 0x351e3218d46969b 0x2b4a66fc64319bd 0x190c5d34ad38c86) (w 0x34e63218d38974f 0x2d9a5edc64317b5 0x190c10b4b678c86 0x181e3218606842f)) (q (w 0x23726e2c6431b89 0x30e44dc46438c86 0x6c06a875491bb 0x3b1609687de9d87) (w 0x224a760cec1122d 0x2422763c21f045a 0x643fd4e9f9d3e 0x221c598887e9d93))) (q (q (w 0x3b361f587869d97 0xeda767cebd0fdd 0x8c3f743b78e5a 0x8c3ef472d8032) (w 0x8c00f87f09da3 0x129422d4ed38032 0x7c7644ed58952 0x27a276cc0231daf)) (q (w 0x3b3a76dc8410f4e 0x8fc00b801d047a 0x30ac1b14ecf8042 0x84c5124c2b826a) (w 0x3b766cd8aa6944b 0x1c2a76fc5ed0bed 0x1a441974ee1874e 0x6400f8ed09dc7)))) (q (q (q (w 0xe5c1d187869da3 0x3b967718706872f 0x144a773c669154d 0x17b42fc4ee9887e) (w 0x3bb632e871e9dd7 0x224a777c1271dd1 0x2162534ca691d66 0x216a759c2090422)) (q (w 0x3bc6759887f043a 0x254276ecedd1401 0xfa451b4ef38736 0x289410488a89deb) (w 0x2f6e7678bda9def 0x3be611682211111 0x2452774c1231dd1 0x12fc2e04ea59d4a))) (q (q (w 0x24fa77dc96b15f6 0x9277ec5b90b7e 0x3bfe00c8023003e 0x24b23c6c6e70f19) (w 0x8ac42c4ebf9d7e 0x7c3964f018442 0x3c0e32485f68e5b 0x3b62392c12d0e49)) (q (w 0x1792782c5a70b62 0x2ae41534f0789a6 0xb1e16382a69e13 0x1fe2240c48108b5) (w 0xad41db4f0b9426 0x4b409989669e1b 0xa9c56a83929e1f 0x116610184588727))))) (q (q (q (q (w 0x2232788c4df0bd1 0x2b7c1a04f138b72 0x284c62d4f15820e 0x15bc2bf80229427) (w 0x3c6633787209e2f 0x223278dc66b1545 0x3c4a78ec5a50b5e 0x28844cb4f138b7e)) (q (w 0x15bc78b8ed69e3f 0x15b42be8ed89daf 0x3c8609687e09e2f 0x226a762c1331d89) (w 0x317c3904f238442 0x10fc7084c5f83da 0x284e50989c49e4b 0x1eaa721c3e71c85))) (q (q (w 0x193a793c35b05b6 0x1ca47584e679cce 0x3cae26c85e89e53 0x70a667c5b3199d) (w 0x11047084f2d830e 0x1aac30c4441888a 0xf9c1f58e0a888b 0x3cbe22786189c23)) (q (w 0x2bea766c3e71d99 0x14ec2f34f318cda 0x3cd61e287109e67 0xa3a79bca7308a5) (w 0x13445d147778eee 0x3cee318899c9e73 0x2044404877d1e6d 0x3cde2f6824b0bee)))) (q (q (q (w 0x25aa79ec6791975 0x12fe376871b097e 0x1cfe1b0873f1c6d 0x210a423ceb7108d) (w 0x104214bc32d052e 0x21721e8c3d1043e 0x2b415348438a76 0x3cfe2a5888c9d6f)) (q (w 0x263a30ac0670c29 0x18ac4714f418c56 0x84c09a8bc89e87 0x3d167988bd89793) (w 0xdac18f8bbd1ae5 0x1f162d887c49ae7 0xa9a7a3c62b1271 0xc145a446558caa))) (q (q (w 0x3d2663783c49693 0x203476fc6211dbd 0x199c79f871c9e97 0x288c388865315f6) (w 0x3c4c4b54f3f8dda 0x3d3e1ba86dc9e9b 0x1bc7a8c25f1609 0x3d561ba86de9ea7)) (q (w 0x240a338c67115f5 0x17525cfc70d173e 0x1cbc1cb4f578996 0x3d662dc8ed2872f) (w 0x240a7adc317146d 0x8842f44f5d8922 0x12fc3384f5f8a76 0x3d767ae870c8ce3)))))) (q (w 0x3d8615383251665 0x2bb27b1c245065d 0x1cc1464aed820a 0x3d9e03d89669ecb) (w 0x2c405682eb1e5d 0xbae35f88e4815b 0x433c10910cd 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,421967749017640905964235237204143015870468),(3,1491011),(5,999919528296767638),(6,36574286156374983303381028),(7,1121530463808970968),(8,1805979735667294212),(12,119860593524869),(13,67),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(27,130868728892618215167950853),(35,2072687),(49,126455515504783),(50,126457663250575),(54,59847953106111429574983815),(81,12282405014),(86,69823804974932690222702735),(90,14899699867),(93,14430150815),(98,1013430876934627488),(112,9335174015816044224660),(115,9002984002601856114836),(116,19647332235249081641074710),(124,534850247008262334054359171206),(139,7859209291242790887558),(159,959367336615452819),(160,7932901679850289528979),(190,2150128559605231334346751075393563),(199,118209647952019),(200,1013430876934693072),(210,4462669916623847844076646281920645),(215,11363757332347545362452),(235,232751467765222564116929134614),(236,139104395993295),(238,12986944728738600329247),(239,67405731727066671241920652),(240,1441187619047473169),(247,67103426606785008493543566),(267,58337607609948269104586897),(269,1013430876934512799),(280,4464634543874539012134),(281,139104932954300),(282,1121517267924459668),(283,1121518367436087446),(284,134704604315831),(297,732948758679150146554211401732),(299,12080947341),(300,12081004709),(301,11544076420),(302,12080947332),(310,108211478896886720403791879),(311,17614096576439003012277370320161398790),(316,100067236438150),(317,126455515504774),(318,126456052375686),(322,1135039612819611855),(328,136905372786872),(330,136905372786914),(331,7221300466436869591622176962019348),(332,1806001728584532012),(336,72846562326915467196104877),(339,102266259734690),(344,107598678058756990325727277),(348,126034501461787381667758092),(352,130305081319584),(355,1067455377946484898),(358,76473413518675958738165908),(363,15973753039),(368,71952497378440464888781446480398573582),(373,139104932700348),(378,11806208971389616259089),(383,1121528813870293176),(387,869296994543485073),(392,1080995314088116368),(404,837769598330101906),(406,1387141674136010772),(410,19275672069133640936976286897315938316),(411,136905640345652),(416,846777897163456660),(421,828761848849604741),(424,869298094323564692),(451,124826092160020613624643610),(455,1099002567986733211),(456,1139534415078588564),(457,56826192026963158104268957),(459,2150098845719558045365482201071620),(464,14020088509750529450013),(475,262462633392378466706752110620),(478,869298643609600157),(482,1139514621251829917),(488,139101174431901),(491,5111771402567281864138860839272596),(492,8191286701821508370567),(494,9298023808193998979227),(495,1135012671898681500),(497,1135011022027219100),(498,16712007893),(506,14462535618802949144606),(511,12147925126),(524,80273342496835),(525,103374595022298938863968278),(528,119860996194508),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(536,1459221259950268420),(538,13691822212),(544,2150190460839210870385628521054212),(545,108202698242201285713911815),(546,1071983718196207782),(548,93091568047714663261249556),(551,117661570228358),(552,126457663250566),(553,108209781791927237838544932),(555,25233956985),(556,1585320401322909713),(558,136903694917825),(562,120960709206197),(563,16175079631),(564,206716307144805),(565,15053020595190753755202),(567,923326993851793540),(569,932334193106534532),(571,8892199938873548357792),(572,986377388634980484),(573,119860593524899),(576,12101532537847171039300),(591,1130525566757953671),(595,13208337187768711651407),(597,1612345298226110519),(599,129661352860747545828704270),(607,2072783),(624,1080987069898653895),(630,1801489334743490578),(639,990910679573102740),(643,9261364524272049627284),(645,13208413748962578186278),(652,9002984002601855000597),(676,126941712488478997090025498),(682,9003002018649833898131),(683,9335065929974206136480),(684,1013430877135978650),(691,262472305979671133941301526556),(708,1139543210634739869),(717,12986944721041146249247),(718,122407650373614628820762655),(719,11437373174605322559519),(720,262472306053458110236139733022),(726,8302007728899599098006),(741,16980386007),(759,1884387),(760,1022576255403432186992226877477),(762,544992734214651912),(768,886458763938104537795170590758),(771,72844459150362295791755409),(772,131407277514886),(774,26297162157928486757777430),(775,3514697),(778,8560329705973257265287),(800,76473450434697501013721236),(801,1139543209829441698),(802,1589827846287966216),(803,8486331036855090659462),(807,1639370194458083372),(808,1639378441399271468),(810,9335137999111840972962),(812,131957301805228),(813,138554371571884),(815,201218077802542),(816,201218077605934),(824,139104328925358),(825,139104396091625),(830,206716575621224),(837,1396180210076278806),(844,126035018222850515277332499),(875,4464634540572312633352),(885,139102986608828),(892,940942028867007175288410374204),(894,7969822202791223001223),(895,5111763974927156791759565879345288),(905,139104060407996),(906,1603347994575921205),(913,1751936540138848260),(914,999887088878067859),(915,1769950938648330244),(916,1787965337157812228),(917,108202661339683947196882988),(918,981897982156128310),(919,1823994134176776196),(920,1842008532686258180),(921,7748447747163028619411),(922,126035128903311657187844116),(923,463922444504588310),(924,3514653),(925,1769972931565568044),(926,3547445),(927,8486371572000918790322),(928,13208413752811003355174),(929,3318029),(930,3350797),(932,3481873),(933,3547409),(935,3252501),(937,3318037),(938,19949268407121976427069444),(940,3350807),(941,3318043),(942,3350811),(943,3416349),(944,29319919527919614859722784),(945,16980549752),(946,3547421),(947,1013431976714764481),(948,3547423),(950,3252517),(951,3252519),(952,7121258459652959666300),(955,1589827846287949832),(956,3481897),(957,3837283093787904884744),(958,3547433),(959,14352044320389790793794),(960,14499618272979467206722),(961,1783483730447679532),(962,14794766178158820032578),(963,1819512527466643500),(964,1842030525603495980),(965,14942340130748496445506),(966,126035128804232467466305562),(967,32038895664264827462058000),(968,762606125446923559083107033124),(970,29319919505397767626555414),(971,3121461),(974,589428548463757270514257525631228429377574),(975,9298244511517264707756),(978,123709488275606),(979,3547447),(980,201218077605927),(981,32038895686789422668677150),(982,307041168638452088749330645020),(983,3350845),(984,139104932864183),(986,14757679017633627095070),(987,1139543211641372845),(992,3579082717203525795857),(993,3547457),(994,8302007724499002450070),(995,3252549),(996,3318085),(999,2892105),(1000,3481929),(1001,869295894964723869),(1002,80273342496875),(1003,80273342496868),(1004,14610298737421724516418),(1005,116558031536260),(1006,864771401797632064),(1007,1134987379439861884),(1008,131951194325124),(1009,963850593599782998),(1010,1589822351347335190),(1013,3514711),(1014,228706539700328),(1015,819735405523927094),(1016,1035908187637710950),(1017,864795044384989340),(1018,1008886589873487968),(1019,12876304794493026664514),(1020,1540287703248683030),(1021,810728206269186100),(1025,53199193175658590463164552),(1026,657604719426961424),(1029,3416421),(1030,3481957),(1033,2941225),(1035,3481959),(1039,33551602609416438540681262),(1042,217710752022574),(1043,1121499673590669445),(1046,1040432681274671254),(1047,69823657410009289765077124),(1048,139102919524565),(1049,4464634540025644245014),(1052,3121529),(1053,3449129),(1054,197370458308712),(1057,139104932864193),(1058,1134992872366907445),(1059,51177630859696522518938014278050021382),(1060,36574286156377732552196128),(1062,72845455256526777146785932),(1063,26296534901074886576562205),(1065,15790975927630359339028),(1067,13134568226422339960885),(1070,139104932790465),(1071,15385052987364913676341),(1075,10537312390),(1076,9002839869819446263945),(1083,981897982155816976),(1088,13208413748962577801223),(1093,8301958157414907936913),(1094,1117012568181407864),(1104,66498890031614532596768916),(1109,959367887847833764),(1110,711649014467035166),(1120,1121514519011123350),(1122,1085491220154351761),(1123,887309742778802308),(1124,1139529467276435661),(1126,4464634516383392481316),(1127,11437373174605322534943),(1129,123710025072775),(1130,1139534415213011092),(1132,544994935452770340),(1134,1711506404651393116),(1136,118761551470739),(1138,139104597156028),(1140,9261364524271848161428),(1141,1441187618040832017),(1143,9335178535360200933549),(1144,9335169511116435325048),(1146,37783433390982034291671069),(1148,64382089111547529435299997),(1153,9335178535360402260172),(1164,139104932921528),(1165,9335133486168378351764),(1175,136904768757973),(1176,9335133488917157421204),(1183,981897982156210240),(1188,4464580473187998277652),(1190,4612231011163079073852),(1192,4464580475937247166496),(1193,711647912471830561),(1194,36573843258872980180303901),(1195,959366236768223379),(1196,36574286156377732686512160),(1197,139102516682909),(1198,206716307046453),(1199,14228070517),(1201,1035926876180766772),(1203,1116972980930379896),(1205,2072798),(1211,103374594981762692249214998),(1219,981902380337037398),(1226,1008926177124515936),(1232,119860593524836),(1241,131956026753228),(1243,119998505593084561080893444),(1245,1085489568269205663),(1249,11806208974138932191261),(1250,1540287703718486098),(1251,9335169515514951041052),(1252,14020592917858611003484),(1253,101167352160406),(1254,972895731106570438),(1255,3383639),(1256,1544791852162007048),(1257,886458763716739087168616841238),(1258,3383607),(1259,3416445),(1260,309521886338924840862301519904),(1261,309521886338974382107604516896),(1262,15973728467),(1263,299616552193046385068060434461),(1264,544759509646406076895413289100),(1265,1540282755446104086),(1266,9335115471769868869780),(1267,1396149973036736534),(1268,11437373172956055117855),(1269,139104932954332),(1270,139104060408021),(1271,118761685926047),(1272,56826191963905616159858828),(1273,116558367064094),(1274,1080985420899664029),(1275,13208364209916567396422),(1276,139104597278908),(1277,990910679573217461),(1278,4612230989720118878237),(1279,990910679572062229),(1280,139102986404021),(1281,139102986444981),(1282,3514721),(1283,139104932921560),(1284,136904768684245),(1285,1013430876934242463),(1286,8302007698110052204680),(1287,7969961812728524210206),(1288,7969804170244596858910),(1289,33249297426095927156465746),(1290,2548021),(1291,16779190503),(1292,16980517095),(1293,2892097),(1294,2629941),(1295,139104932790456),(1296,136905574064312),(1297,139104597409980),(1298,106113676853276),(1299,810733703222796349),(1300,716158662750683278),(1301,9999646748),(1302,6789117977787597226120),(1303,11363739315200122454036),(1304,136349442048052),(1305,16980549684),(1306,16107348020),(1307,262470492037476332793191841836),(1308,9335138000211822485666),(1309,9002857885867424587923),(1310,9002970478057333629075),(1311,25233924197),(1312,106115221553311),(1313,1013430327178428571),(1314,810736454149341236),(1315,3088693),(1316,114861087508177387602452557),(1317,544965795038658580),(1318,7969961814929762754695),(1319,16912425077),(1320,139102516584605),(1321,7969709598505008529544),(1322,10537312308),(1323,123708011675829),(1324,3416373),(1325,25233924149),(1326,139100503318685),(1327,287221736372624968617094840352),(1328,810736450055700532),(1329,116559037857856),(1330,963858837386477632),(1331,88521222914112),(1332,88517128732700),(1333,114861087508177387602190381),(1334,3449209),(1335,3088705),(1336,1085491220020134095),(1337,3383655),(1338,999919528296767623),(1339,120411020517574),(1340,13171443699621292458022),(1341,123709555343519),(1342,1712335),(1343,972883634532098184),(1344,83021986971678),(1345,703187724824897537175839735820),(1346,118209849516195),(1347,19647332235249081842450464),(1348,4612235524110165966908),(1349,11400650854583918886972),(1350,114852565098911131708596253),(1351,136901613240372),(1352,2531625),(1353,7969709598504874287239),(1354,116557896753201),(1355,10957658747848140128288),(1356,23958855784),(1357,309521886338902304169849667620),(1358,37783433305389451108974621),(1359,31435650392705809076453384),(1360,31435650401713008331194376),(1361,16980492510),(1362,114852565098911131373051949),(1363,1139514621721690274),(1364,9335065929974743187652),(1365,309521886338924839761984585760),(1366,11363716799950899028004),(1367,107598936367221066481573924),(1368,31435650392705808942235656),(1369,1396149973036736550),(1370,1585320401456848913),(1371,9224471039422762541239),(1372,8191196629828961018006),(1373,10920940921526195453990),(1374,7859263343234412232836),(1375,1603336999258325045),(1376,29319919527907518889558048),(1377,106114684551229),(1378,287221736446443471758726299680),(1379,287221736446443471758726266900),(1380,1098981675722277045),(1381,1085498367650955437),(1382,136904768676053),(1383,614085967227608363418248200340),(1384,100067437764742),(1385,1139547607204798626),(1386,138000387637410),(1387,886458763716739078921877053478),(1388,12101532540046328512520),(1389,1966185),(1390,869298644079460514),(1391,851279847053607069),(1392,7084401004151520624668),(1393,75566055071195379098968221),(1394,990912328638914717),(1395,12685090981),(1396,1396163716932059143),(1397,9002839869819446468756),(1398,8117414157133615865989),(1399,136904768495797),(1400,138546787033125),(1401,1873533183140954144),(1402,6937173413731375961323562964074583),(1403,15973703839),(1404,11437373174605322436639),(1405,2072814),(1406,1396146124611698710),(1407,1396161517908705302),(1408,103374594950228148538884118),(1409,1540278906014556182),(1410,1333121018595950600),(1411,66497856775239681491239059),(1412,14020088509750529458227),(1413,136903761756212),(1414,63475173286816934754680979),(1415,13208413748962578325511),(1416,936835043887792261),(1417,136904768659640),(1418,1035929081647349937),(1419,5111697105609606635056433543692320),(1420,66499000599473590939918484),(1421,1134986279256596529),(1422,11437274089915827929119),(1423,37783433305411991298629661),(1424,999917878962200759),(1425,15973728443),(1426,1441187618913255441),(1427,7084252354570109820981),(1428,1013431975908450337),(1429,1612349146651205687),(1430,4464580495727516762148),(1431,9002984003701568995476),(1432,12282405023),(1433,136901480038559),(1434,107598678076773038303895588),(1435,12080586869),(1436,136904768659649),(1437,1085498367650930864),(1438,113260906135695),(1439,16712114228),(1440,1121520014622883892),(1441,124825649627337670324174870),(1442,7121271974299998355601),(1443,8191286710067912761498),(1444,72845455265533977341075592),(1445,136904298897592),(1446,9335137974922451001506),(1447,69823804902881143901438114),(1448,8855513621806747746448),(1449,8302007728900404797638),(1450,1013430327178879174),(1451,16779059415),(1452,136905640804404),(1453,16779059359),(1454,5132068673496845808517936842449106),(1455,896317493198864519),(1456,15237479035876493942822),(1457,15436030057),(1458,73752444818694071368548485),(1459,8892199939422029086877),(1460,13208945174268497936422),(1461,1139548161053663293),(1462,139102651064477),(1463,8892344075504450134176),(1464,8892344072205848141984),(1465,1071983720075149383),(1466,9224421502573895671986),(1467,972878685320429701),(1468,972894627433259077),(1469,1121528813870317752),(1470,7121271975400583848096),(1471,1040432681274720431),(1472,25234669689),(1473,1072091135268264128056886992946),(1474,3088727),(1475,98964167532596),(1476,36574286156393677283016726),(1477,846777897163235461),(1478,66497856896837421320347796),(1479,138552693170293),(1480,131955757473863),(1481,136354543116408),(1482,972894631594852533),(1483,130857387475110),(1484,1022418282630906004),(1485,118211795779765),(1486,16778666159),(1487,626473226745220429013029945504),(1488,1013428677844189334),(1489,1477237857751433233),(1490,106115221422141),(1491,8892199939423304171680),(1492,2007278),(1493,16107118697),(1494,8523224525002509566087),(1495,1080963976730959895),(1496,13208364209916567281702),(1497,8191142586633432514705),(1498,75566755885320800119832710),(1499,9298023808193663434908),(1500,2048111),(1501,1126001074194759855),(1502,1139511873076871343),(1503,13208364209916567396390),(1504,1013428677844287638),(1505,963870386419851397),(1506,16779034735),(1507,131951059542065),(1508,869295895434616991),(1509,66497856797758229383905413),(1510,13134550211474074665013),(1511,1612345298226176038),(1512,9334903782793958301858),(1513,130853562056866),(1514,828762948696727687),(1515,4464634540026113851445),(1516,1139516821281816738),(1517,1139516820946157622),(1518,1949875),(1519,73752444949314401467441285),(1520,4464634519132775514144),(1521,25233924212),(1522,9297978754048064987190),(1523,132506050724002),(1524,9297978755151536250903),(1525,16711852216),(1526,1139516820946329760),(1527,8486322015906839584791),(1528,1351821),(1529,106115154485398),(1530,138546787590249),(1531,4464634519132641296416),(1532,36574285980734597969993757),(1533,131957301543053),(1534,824257697989820468),(1535,9003002017000365129797),(1536,9002857885867424759941),(1537,66497856883338167377436820),(1538,126035128867289459990429732),(1539,131957301944485),(1540,136903627808952),(1541,262474420603587145679784525828),(1542,7822234725107067043972),(1543,93091568209844249846513669),(1544,12986944727639021322271),(1545,16778125407),(1546,139101979844796),(1547,968373436358566035),(1548,4464634540572312649736),(1549,136905573990581),(1550,9150589481488167305336),(1551,1139544860908814523),(1552,8191075032088662122631),(1553,13691822245),(1554,13208337187768711561271),(1555,1139547607808778304),(1556,15237433991081509568534),(1557,122058140213407),(1558,8265145769249180598430),(1559,552184128157874140629813043340),(1560,196270946680936),(1561,1711506404651393084),(1562,1613965),(1563,66498779337639292866658461),(1564,1711436585663029340),(1565,14020088509750529458235),(1566,74961555258889419034435704),(1567,37480722203630075017445425),(1568,37480722140567033904218156),(1569,959372835784401053),(1570,2072671),(1571,13134604256868827963428),(1572,8892330548760434614434),(1573,886458763716739087169086742566),(1574,11437229051170506792998),(1575,257522057164172478927826354196),(1576,14020088509750529368109),(1577,14020088509750529499195),(1578,1085473625686139025),(1579,13208364209916567371863),(1580,1004420927289032734),(1581,13208364209916567396439),(1582,13208337187768912715823),(1583,75566719199019674828529814),(1584,62644818754065449564341822666352230470),(1585,13208337187768711766095),(1586,1139543207479918622),(1587,1135029716073283614),(1588,1085495069048963248),(1589,107598678076773038438522948),(1590,139104060186805),(1591,16980517039),(1592,107598678058756989990314020),(1593,1139543209761620032),(1594,16175128798),(1595,16443154556),(1596,1139544861311647922),(1597,1004420926617862174),(1598,132506252402833),(1599,108312969494662),(1600,7220847338972502162500218111107108),(1601,11806479192865621934111),(1602,1333122666856620037),(1603,1134975279442591774),(1604,1585320401457242144),(1605,137455128600798),(1606,1697914239492603912),(1607,4464634540574460379144),(1608,968389381894430870),(1609,4464580475937112850464),(1610,15973728379),(1611,869294795519344656),(1612,36574286156395326885986336),(1613,1040450275608510671),(1614,31133566489222998084861974),(1615,139104395911375),(1616,1085494518957523110),(1617,66800715437450194964250757),(1618,72845418376549429549342860),(1619,100617260548135),(1620,8892330548759025148061),(1621,269902968788186869195566759980),(1622,1819512527936503857),(1623,8892375605650314944687),(1624,1085473625686122641),(1625,15973769438),(1626,16779190447),(1627,9150670558927454314672),(1628,3800484181233130405896),(1629,1085498365033455778),(1630,12101532542244747280389),(1631,927837191354343567),(1632,616567892009077700153914327172),(1633,9002984002601855647876),(1634,1396163716931960851),(1635,7969822201690503389317),(1636,119860593524933),(1637,73752518749803148616515732),(1638,16175055055),(1639,1013430876934234269),(1640,2941239),(1641,122609976639518),(1642,7969961814929628725395),(1643,29319919527907518755242016),(1644,137453853335751),(1645,12987070831176427241489),(1646,12987070831177568362525),(1647,1085473625552068770),(1648,1098981675520925859),(1649,116557897015377),(1650,9261364504478491115668),(1651,13909268417774421852182),(1652,136905305546936),(1653,1949819),(1654,959366236432547868),(1655,36573732709031619284221974),(1656,19647332235249081641205782),(1657,959367887847833732),(1658,8560329705973257519238),(1659,3800484194429417340950),(1660,1396198901773951014),(1661,309521886338924840860489351197),(1662,66498484090639526938181777),(1663,139104395894989),(1664,72845455265533977341075596),(1665,8301994206005149466760),(1666,106397573658627413702639648),(1667,13134644787616005505101),(1668,886471457437845056170932953120),(1669,2990405),(1670,11437445232199360462895),(1671,11437445226701466550279),(1672,215511728767022),(1673,136903694672053),(1674,7674638256168252850309),(1675,11843278126314204741670),(1676,231455318769768),(1677,36574286156395327020302368),(1678,114852565098911132446892085),(1679,131407076188294),(1680,981886983952621719),(1681,136905573982392),(1682,3088737),(1683,1697910392141611040),(1684,1585320401456857105),(1685,101167350997015),(1686,11363716799950899027988),(1687,9187451443338951557268),(1688,206716307144807),(1689,1540353673946349638),(1690,36574286156395326885593105),(1691,9335065929974743072916),(1692,9335137974922450845856),(1693,1085494516742758562),(1694,569517707998579937306322583700),(1695,9002961468658854166676),(1696,4340886313112791804416159038275616),(1697,999917878962176183),(1698,309521583664748079433361129501),(1699,9335151512110216183970),(1700,37783396443450693290024989),(1701,126458804101254),(1702,69521204589670402033369222),(1703,972878685253279879),(1704,9297861653862831333392),(1705,972878685320413319),(1706,37178048044889095121666070),(1707,2535588431865492539136796390588438),(1708,137454457438383),(1709,9002839869819446263940),(1710,62870636653085369849487496),(1711,9003002020299101733012),(1712,7859159753297432559764),(1713,12986944724889504325663),(1714,6789122481387224572037),(1715,450660652856521586483122995334),(1716,972895731307823254),(1717,1612380482732597335),(1718,108205650081585031507910743),(1719,1540287703718486038),(1720,127005942538415),(1721,1139537162515439797),(1722,711654512695975969),(1723,1121513419298078901),(1724,9003024538847128756372),(1725,126455716831366),(1726,1855540226450571272),(1727,1139540463198052540),(1728,4612122917624860639254),(1729,940931148534666665823371108384),(1730,1013428127752831126),(1731,23019331700),(1732,3088695),(1733,1013431976446263489),(1734,16711852225),(1735,9003002018649834406021),(1736,9187469459386929922181),(1737,73751743860435318383739014),(1738,972895731106496695),(1739,1121499673456427156),(1740,136905171468519),(1741,16175055023),(1742,309521584107501446457467330589),(1743,1139540462862344349),(1744,1013430876733325493),(1745,226507516444776),(1746,8892344075503711551645),(1747,619040446360908765324125724806),(1748,11806208975238779363357),(1749,7969862735736350097556),(1750,36574286174413574290292804),(1751,16980385951),(1752,8892344075504718184593),(1753,1040455772629680294),(1754,13208945174268498165830),(1755,1139534415213011140),(1756,126041880375620437686001684),(1757,15973752991),(1758,16174932127),(1759,114852565098911131373150253),(1760,999917878961578119),(1761,999917878962176135),(1762,1013429776952729733),(1763,136904768757953),(1764,2924853),(1765,972895731106570390),(1766,1022438075987951764),(1767,11806353092075787255839),(1768,8302007716804031594644),(1769,1585320401457225760),(1770,1139544860976062652),(1771,136905573982401),(1772,1121518367436087431),(1773,972895731106242695),(1774,1873554622812291080),(1775,16711876789),(1776,1013430876934635615),(1777,20771337609745775726571586984662646828),(1778,72845344589573134576918664),(1779,16711868597),(1780,1121517267924459677),(1781,16980517071),(1782,2048095),(1783,3080313),(1784,1949791),(1785,11806353092076257116189),(1786,12986944727638752886815),(1787,12986944727638752878621),(1788,69521425955105635693084806),(1789,909407),(1790,1130525566690705558),(1791,1071978771534889110),(1792,16711852213),(1793,119311306784854),(1794,16711884886),(1795,16712073433),(1796,1035927977974374454),(1797,262463237744553761983627837444),(1798,117653515968549),(1799,1134986279256858705),(1800,2150098845719631841347876782391300),(1801,122113314174702019414515744),(1802,12101532540046865457220),(1803,1697913691146215462),(1804,11363716822490753155092),(1805,20771682440423528494610438377968091180),(1806,1013430876867526849),(1807,106115154460822),(1808,118210453495986),(1809,118211661537463),(1810,119687567288493311217205314),(1811,1071983720074371111),(1812,1071983720075411495),(1813,10920940921526195453960),(1814,7969952809929598738592),(1815,972878685320405128),(1816,1396172513494884405),(1817,75264118773202451481403598),(1818,10920940922625841299464),(1819,1035929081647349934),(1820,31435797822529465640943624),(1821,12617996332616565317651),(1822,66797616168248837503844384),(1823,7969961830872748548232),(1824,117110270763140),(1825,2150158270771006118245676999958572),(1826,1391648023146627120),(1827,134702523932838),(1828,262474420603564631530274086916),(1829,11363716799950764785669),(1830,206716307046501),(1831,118209849516198),(1832,999917878962077855),(1833,16711852215),(1834,33249297426095924404682790),(1835,7969952812678377611414),(1836,7969822190144960209031),(1837,1400675013476393010),(1838,1387164214594281522),(1839,1400675013476409397),(1840,12987070831177568575568),(1841,11363757363134139375652),(1842,1396149973305188390),(1843,32947139744644019507281964),(1844,262463238002862224959869075460),(1845,10920940921527000735752),(1846,106397573658627413568126984),(1847,15089936610131060293671),(1848,2150098843603716468584701136879620),(1849,14020088509751603191861),(1850,12101532542245418934342),(1851,8117540287059636330629),(1852,11806479192865353490461),(1853,36573843258872979106537489),(1854,1477237857751449617),(1855,1585335794821341216),(1856,103374594995273491332653087),(1857,17614238573116594006839822205619388460),(1858,119989097627488584571437060),(1859,792375319292019495444658167845),(1860,3568263527607189246879915393821370851401130001),(1861,106115154362518),(1862,32038969482771267695296521),(1863,1441205211435089937),(1864,123615875086332472095555588),(1865,8892344074401180016785),(1866,132506655137951),(1867,114852565098911131977130029),(1868,732949363142068962167430905862),(1869,103374078517964625997496327),(1870,14020088509751603200059),(1871,1008859096713429022),(1872,120959232549021),(1873,131953542479902),(1874,9298028290349390544948),(1875,1333122667527708677),(1876,1135008823070654518),(1877,123705862897680),(1878,1783483730447704081),(1879,1387144422915153940),(1880,14610298723676822274079),(1881,88521356574736),(1882,12349530275),(1883,6862963503626974257287),(1884,1477237858221195271),(1885,13208364209916567142455),(1886,106115154460838),(1887,9297839136966555172918),(1888,864790638552858654),(1889,1992383480595245744132),(1890,1134994527406293116),(1891,106113677393948),(1892,65894058146388948185825332),(1893,815237298085150748),(1894,14905446628856175190060),(1895,12953346102),(1896,1135026966690889852),(1897,1035947774888738918),(1898,1477237858758156356),(1899,68010231742057156204273716),(1900,981897982156111924),(1901,13909236878833135034399),(1902,9335137990867785523362),(1903,13134604257418516668452),(1904,114852565071885135562416181),(1905,11363748355934951743524),(1906,940927521757207821935511511076),(1907,9335138000211553984674),(1908,1540278906819698695),(1909,107598678058758090038738980),(1910,1818735),(1911,1540278906819895303),(1912,88512699531280),(1913,37783396443433098956726304),(1914,17614096554156082120668585983056642079),(1915,725165855964643356),(1916,123705863176220),(1917,1139533865658531998),(1918,1004414879975858240),(1919,981897982155915292),(1920,123705862881296),(1921,107603142224867673034735652),(1922,8302039248048468779060),(1923,8892344075504718569632),(1924,549697972062271710891632468118),(1925,1616848896913981462),(1926,269902967459890680502558244892),(1927,1116980128896811128),(1928,8892344074404938121361),(1929,1117015316825890936),(1930,6789217066326187851933),(1931,9335065932723052249140),(1932,137453853335727),(1933,139103724880079),(1934,1117016417612955768),(1935,1121530463741476960),(1936,1080951331877863556),(1937,131956496146460),(1938,2150158273491163044394182490865668),(1939,51509734930558845013025570053903597590),(1940,2150098845719631791801134055735300),(1941,8892344074404938490016),(1942,66499000473372251483439244),(1943,71939609680763667063554182),(1944,16980435119),(1945,1121520017173250208),(1946,76473782561661417111699613),(1947,35062833733975160203436085),(1948,1477237858892283921),(1949,1121528814003601508),(1950,1085495616254386338),(1951,9335169528161214365816),(1952,123153423343712),(1953,10939736169),(1954,1139537712271302818),(1955,105561237299264),(1956,1139543209560785053),(1957,15680254939590434791460),(1958,1139547058858090616),(1959,136905574121655),(1960,1333157305701015560),(1961,1333157308117327925),(1962,136905573990583),(1963,12986944728737727643665),(1964,8486506689886686535782),(1965,2150158270771006118239079124811820),(1966,9335178535360402260177),(1967,1121520017039032477),(1968,9187302803108221173919),(1969,11363716799950764785709),(1970,1333122667527847943),(1971,9150242665829321703544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733710,get4 s2733710 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733710 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bda590c52d1641 0x18845e64ef78332 0x2d1e2df8b46979b 0x3a4a71fc52d1c7d) (w 0x1adc69642198432 0x31061578c409a5b 0x2f5a552c6bb1549 0x1af46074bd78d6a)) (q (w 0x38d63128e34981f 0x1d52719c52b1c65 0x2b7c1c947558036 0x3a4e1138b668727) (w 0x34725edc34d17b5 0x1aec7704d1d8d76 0x2cb63158b2c9dc3 0x2b2220c41d0881))) (q (q (w 0x1acc54440ad85ce 0x9ae1358ad69513 0x3cda56bc6211ca9 0x92c2294e558c42) (w 0x9be21f826e88a7 0x13f424a8d910869 0x316e30f8c5a9e6f 0x39525edc37117b5)) (q (w 0x10741374e558d7a 0x1c4c378865484df 0xf161e286558e22 0x1b82378cf4b0f31) (w 0x285471846e186ea 0x3d2e42e8916942b 0x3da6539877908a5 0xf127b5c6a706d1)))) (q (q (q (w 0x2ecc78443c59b36 0x3c2666886029767 0x3cfc773cee715f5 0x3b7279fc6c711ee) (w 0x2b241634f6d8b66 0x2ef45e883431446 0x61c0f442c786da 0x2ef61b88d388687)) (q (w 0xb1e363831f058d 0x5b269cc5bf1e31 0x154c0e14f1980fa 0x3dc643481709edf) (w 0x169446980231d91 0x18944c848d38b5e 0x242c30e890c9d93 0x2a9c60f82a69ee7))) (q (q (w 0x18744734c1f8d8e 0x198c3094f7591c6 0x242a7bbc23d0482 0x202c14b4f798c5a) (w 0x2c3214bc24b14b2 0x29646dc4b0d89e6 0x367e2c38d9e9b73 0x13fa7bdcf4513f1)) (q (w 0x23bc4f64045808a 0xd92477c6c50dda 0x1d527bec23f047a 0x92474c4f7f9d36) (w 0x22c08981c69d33 0x3e0e05481ec9f03 0x15b62b6857d0841 0x2a40f684b3019d))))) (q (q (q (q (w 0xa6614c87b49f0b 0x1ed62b885831119 0x3bfe2b885831dfd 0x1e1a7c3c49509f9) (w 0x1e1a7c4c3990752 0x10d27c5c39d075e 0xc5c1984f8d891a 0x2c1e0808b069f1f)) (q (w 0xe8c19682ab0811 0x386635e8e189f23 0x28da7c9c54b0841 0x16428a4f9588fa) (w 0x3cd202cc12706b6 0xa3a79ac6c50b0e 0x109c2824f9785fa 0x7c00c8cc90046))) (q (q (w 0x10ac42f4f9988f6 0x3e762158dcc9f37 0x118c230842d1e49 0x107420f850e9e4b) (w 0x107e1228004883b 0x3e7e1a68007062a 0x3d242c44fa1865e 0x3e8e2df8aa28b13)) (q (w 0x3e9623684710b81 0x3b627d3ca1912f1 0x14427d4c5710b06 0x1d340794fab89d2) (w 0x26da079c01b0e46 0x38ea7d6c7290246 0x4343fa4e3b89d6 0x1e41464faf81fa)))) (q (q (q (w 0x941d28d2c9f63 0x2940644fb38fde 0x3ede1bf81749f6b 0x11ec21384231551) (w 0x136400f80190046 0x15e42f480c51062 0x2cd472e4fb98a6e 0x2ffa7ddc24b166b)) (q (w 0x1b1414b885f01da 0x3ef612585f697ff 0x27fe42f89ff0659 0x3bc7dfc0f10e5d) (w 0x2aa621a8aa89f83 0x3e2a548ca910659 0x391472e4f8b9f82 0x4242c382cc9c8b))) (q (q (w 0x3f0618a8e5c859b 0xe541d289c70e21 0x1bc472e49c78d8a 0x269432486bd0496) (w 0x13c463c46f193da 0x351e1b88d469f87 0x2054324880b1dbd 0xdec47f470f8e1e)) (q (w 0x3c46074fc586fa 0x23c625f88f0981f 0x106e4948baf0835 0x1b142b884f109f9) (w 0x3f2609a83669f8f 0x2d827e5c0fd0fc1 0x26ca6fdcebb1bf6 0x3f362b88583097e)))))) (q (q (q (q (q (w 0x114a7e7c2671851 0x1e8e3d18779102e 0x1b4a7e8c8311df5 0x1894673c26719ce) (w 0x339a7e9c599024a 0x166431781250d6e 0xe7439588b499cf 0x397445a4fd5875e)) (q (w 0x20d439e8a731faa 0x339c31286d31082 0x26727eac3150d6e 0x3f5e4d48f8b1c32) (w 0x34b419780f1083d 0x38ec13083f11fae 0x273c61489e915d2 0x210441a87a70e7a))) (q (q (w 0x22dc2cc8b630da6 0x1adc7ea89a917de 0x107e1a68007062a 0x107c44b8fd310fd) (w 0x1c7a20fc95b0d6e 0x28e62dc89f91472 0x1b144fc85711341 0x10f46fd4fd399fe)) (q (w 0x99c369883514e6 0x28e27eac6b70c4a 0x1b147ea8ed30ae2 0x28e620f8dbd19fe) (w 0x36f451c883108f5 0x1c7220fccff083e 0x28e63768cff1dfa 0x107c49d8ce71152)))) (q (q (q (w 0x339e2b88efa883f 0x3f5e3218fd593f2 0x19247ecc24b11b1 0x351c3218a231246) (w 0x3f5a7edc6c51d9e 0x1b142848fdb11ce 0x1cb27ebc41f0b86 0x190c4fc85711a8e)) (q (w 0x1cb66de8cff0d8a 0x8fc1208fc308f5 0x1b147eb8dbd0e5a 0x2f5a20fc41f19fe) (w 0x3bec7e389390856 0x107c49d85c30a12 0x113a20fc41f1472 0x8f412086190972))) (q (q (w 0x3b6c4ae472d803a 0x3f0e0928fce9db7 0x104a7e3c26716c1 0x21ca7e7c40f02ce) (w 0x134442d4fd789a2 0x3f0c26888629fb7 0x16442e78fd71fb6 0xc3433a8d750e3e)) (q (w 0x27e4511855b1f9e 0x256c3628d470c86 0x1b4c41f8a05106a 0x34aa33ac6b70c5e) (w 0x2d8428a895b86e2 0x26ac5c885990836 0x106e4e785091176 0x228c76785991f85))))) (q (q (q (q (w 0x1e9c20d867511ce 0x18bc3698841106a 0x339c7bd441b8d6e 0x142420d8a1911e6) (w 0x3b4a20dc5c30d8a 0x15c4324824b1dbe 0x190c4fc8a231fa6 0x18bc36988371016)) (q (w 0x36f467f86b70d8a 0x15c42c189b28ceb 0x339e2668e749723 0x271434b8e5d1271) (w 0x273c1ca88a90b32 0x210439e894118e6 0x1adc7a386d3106a 0xf6c1c48c789a57))) (q (q (w 0x15c427888ef0bde 0x15c46f5893e9ceb 0x1bb43628d2b0e22 0x284a49fc94119fe) (w 0x197437889a50d2e 0x189c77d8afb0ae2 0x250c4e385c30a12 0x26b445e85990dda)) (q (w 0xfb472d89e88de3 0x2d843c949c7862a 0x396e67f8f4c9a57 0x3f541e588c30c85) (w 0x3d1e36285090b86 0x20d43d389cf12ed 0x18ac4bbc6d31082 0x16e46cd4fc38d6a)))) (q (q (q (w 0xefc4618ed9054e 0xf3e6de83cb079e 0x385e1338e17147d 0x6470b8d730fdd) (w 0x7c7698ed90046 0xf3c4fc8fd30ae2 0x1b1467f8a191b7a 0x24447e68a02879f)) (q (w 0x273c74043cf879e 0x3cfc4894d7393aa 0x3f3e29c885c9e7f 0x90423d84f10d5d) (w 0x14e47e84fd3847e 0x31e27e8c5c30a12 0x39d477d4fd5864a 0x1aba73ac6c51432))) (q (q (w 0x3cd473a4fd78712 0x2bec2b886690e22 0x39d637686c51df6 0x7c15384271fad) (w 0x17bc23d80230032 0x25ac50c8dbd0b72 0x23bc3888c6f0dda 0x31be67f86ed0d8a)) (q (w 0x39743c98a7318ad 0x268432e85ed0c42 0x10a41d286af0626 0x7c77f8ed3084e) (w 0x28e423d80230032 0x1b1450c8dbd15f6 0x15c42c38cff0dda 0x199c7d14a3998de))))))) (q (q (q (q (q (q (w 0x1414071832898df 0x3cdc38640e38d5e 0x46467b43298d8a 0x33de1b0836304be) (w 0x1e3a77fc73d1cb9 0x2dac72e4f3785a6 0x2c125b5c3151caa 0x3c22409cbcf1026)) (q (w 0x1836306835b0d26 0x3c26120829511cd 0x2caa7d1c49509fd 0x103a7ebc35d19a2) (w 0x37ac4ca4fdb99be 0x8b47dc4fdd8ae2 0x215e21588569fbf 0x3f8635286490a0a))) (q (q (w 0x1a9434a8f030e19 0x15e43628bff1cba 0x1c425ffc24b1016 0x2ffc1ca8d7f1fc2) (w 0x15e4362829701da 0x1a9427e42979016 0x20dc39e829697ff 0x37241964f039082)) (q (w 0x323664686d29b93 0x322a006c3150019 0x16944b54fe18b4a 0x1af452c82969fc7) (w 0x3f961158fb8852f 0x3b9a7f3c267179d 0x3f745004ee791be 0x366a773cee719fe)))) (q (q (q (w 0x29c47e94fdd8b7e 0x12542bc86c50c82 0x368469b89e50d4a 0x34de2bc810f0a6e) (w 0x18b4126842f0bf1 0x19565ec86549fa7 0x2f662b885831329 0x1b144f286531f31)) (q (w 0x363c55449e59062 0x315a554c5790d8a 0x3e6632e89c50d26 0x3fa629b822d0bd1) (w 0x3f9a7ddcfbb1345 0x246a7f5c83514e6 0x3fb62bc8537021e 0x15e43628f5d1fd1))) (q (q (w 0x139c3fc4fef8dda 0x3fce29c8f549fe3 0x3f9a1b9c3730dbd 0x210c47f8297102a) (w 0x3fde7ef893a9feb 0x1b144218ff3122d 0x3fd41bc8c269087 0x14d4362800f1fee)) (q (w 0x2e7a1bcc8431696 0x15e4362815b0dda 0x210e29a89311696 0x1a94554437986f2) (w 0x2aa617e884e9263 0x3ee40ad81d913c9 0x279629a8b4b0af2 0x1b147ae88c91261))))) (q (q (q (q (w 0x11ec2134b9f8af2 0x6e43f98670984f 0x6e62bc86c513f2 0x3e4a7faca1912e5) (w 0x25ac25f89f905d6 0x25ec3b188d70c86 0x206c39e8b6a85d7 0x206a7fbcfe71f27)) (q (w 0x284c62d86971dfe 0x16646168aa30cba 0x18b44b78509115e 0x397412f8d2a9427) (w 0x4d4695c31306ce 0x3bfe31683751666 0x3c6a023c04718b5 0x2b4c4824f1b8b5e))) (q (q (w 0x1df4133879c9ff3 0x285650a8b6a8f3b 0x106e20f86750835 0x28641fc899111ce) (w 0xb746318824883f 0x1ca462d8bcf138a 0xcb434b80d90066 0x192451183951cba)) (q (w 0x92c5878bcd0bee 0x210439e87150bda 0x29cc4e788371016 0x36635b86cf106a) (w 0x3644c788e30835 0x286431783f9083e 0x3b9c484441b8d8a 0x107c1e78f46883f)))) (q (q (q (w 0x11c49c43cf8836 0x106e52d883514e6 0x24ec6458efd127d 0x33fc37689370836) (w 0x99c6fd441b879e 0x19d641a8a73087a 0x39d238ac62f01b1 0x2682412c8e30a12)) (q (w 0x20944b585bf0b72 0xf3c67f86c50e2a 0x161c44b47158656 0x39741ca83a50e22) (w 0x37ac76948258d8a 0x20941898c7909e2 0x33fc37686c50bde 0x32b474d872e904b))) (q (q (w 0x1a5c18b83190066 0x311c72e885f065a 0x202c35b862b0496 0x1c5450c8824927f) (w 0x106c52d88410e7a 0x106c50c899c8837 0x3f9c639441b8e2a 0x1ad4366883514e6)) (q (w 0xb1c48b47158c52 0x24e447f88cb0e2a 0x27121e7c41b079e 0x16fc7ac471589d2) (w 0x15c46de8ed2904b 0x239c48688251dba 0x232e6328a1919fe 0x28fc41a8d731c2e)))))) (q (q (q (q (q (w 0x15c42dc8edc98cb 0x35cc45a8dbd1342 0x242c31786d5106a 0x319667f8c6511c6) (w 0x28fc41a8a73008d 0x1a0c3348c1e808f 0x286431a88e7121a 0x1c441ca8bf705de)) (q (w 0x1744263855b11de 0x1b142cc81fb1ac6 0x11c46586ed0d96 0x1ad451f883f140a) (w 0x11e1e7841b083e 0x238c49182c71215 0x107c1e78c65008e 0x311c3ce40478836))) (q (q (w 0x132423543cf8496 0x1eb4753441b899a 0x13343c0441f81e6 0x232e3c58cac8f5b) (w 0x175a60fcf891c25 0x101a632c4cd0ac6 0x307c639c3eb05e2 0x31e603c8f96983f)) (q (w 0x17ec2318c3f051d 0x3ae4397824d00ee 0x2cd2231c78b085a 0x1c444f683950c92) (w 0x17ee376824b0d8a 0x1d0259ac1fb1be9 0x30fe35a8edf04fe 0x37d66b987fd1669)))) (q (q (q (w 0xa9a6fdc25f1ed5 0xe547dd4e75860a 0x20dc40588410e7a 0x24443248bab0daa) (w 0x2502773c9ed166e 0x11c7738efd8796 0x3647a28ed29dcf 0x3664d0847b1db2)) (q (w 0x362769c66f0e3d 0x3c47bf40d9897e 0x1a5c18a831913c6 0x92c72e81f5065a) (w 0x36449c88ff1112 0x1df41ca8c450ba2 0x20d44e788410e7a 0x3bf436a883f140a))) (q (q (w 0x156c2c385710b06 0x11c5d586c51dce 0x288c160865881b3 0xb062e881f10d8a) (w 0xb0232cc2130825 0x1b3441f8a05188a 0x1bac2c1855b166e 0xddc5f642c19756)) (q (w 0x31142ad85d103e2 0xb0436a883f140a 0x3644a08bab0dd6 0x24fc48840d9808e) (w 0x20dc160c9611346 0x20d44e7873d0efa 0x1b5442087c30812 0x1324231493f9756))))) (q (q (q (q (w 0xb1c4948e131c76 0x23cc4d889610dee 0x226c35a855f1346 0x1df42e885d51346) (w 0x20d44e788371016 0x1f0c41f8a050c1e 0x29445d586d51082 0x11c06c8395127e)) (q (w 0x197461f89aa858f 0x27b438f8f310c92 0x164447989a3154e 0x1f0c204893f058e) (w 0x29cc41b880b1082 0x2eac06c86d5106a 0x2442163c395008e 0x1cf459b89a30bf6))) (q (q (w 0x1b5441b880b1082 0x3f9c44b44639756 0x220c1538f311d96 0x29441ea83c3112a) (w 0x1b5441a8a7308c6 0xb1c0fd82011756 0x2a9a163c04701b2 0xb0447989b31da6)) (q (w 0x20dc20485d10b22 0x210439e877d0f86 0x28141ca8835139e 0xb065d586d5107e) (w 0x160c16082011135 0xb1c2ad85870ae2 0x1742160c04701b2 0x1bb4388855b1bda)))) (q (q (q (w 0x1b5441f8a050d8a 0xb3444d42c79756 0xb0416381f10402 0x2f2206cc04701b2) (w 0xdc420a42c186e2 0x2ffc38842c78452 0x338446142cd8d8a 0xf5608785048787)) (q (w 0x11e02380d9132d 0x3eb206cc1191fe1 0x15a22fdc9b7023a 0x170c02345698fee) (w 0x24fe1bb8e2c8fef 0x5aa5d5c29f042d 0x38ec7484bc980f6 0xbc45f04bed883a))) (q (q (w 0x30fe751891097ff 0x31161d482f70811 0x2eae1b88bab1059 0x33862c9855f0ba1) (w 0x3ca6f6c10d1f95 0xbec6494e918062 0x3a1608f8e8485f7 0x3a8e31d8c5b1351)) (q (w 0x2f3c3c082dd1a21 0x10c2688cea318b6 0xb6230845b005a 0x3892692cd250da9) (w 0x1862016c02d0f8e 0x35cc41a4ea38d46 0x298478189389da7 0x2cdc3678fb91fbe)))))))) (q (q (q (q (q (q (q (w 0x1d5627587549dcf 0x11c31787f71dcd 0x21c23fbc0471a6e 0x10d2773c861052e) (w 0xe441668653021a 0xbf442483951afe 0x2cdc36788371dce 0x8ac0f885370af2)) (q (w 0x11c31787f71f72 0x20ca1c8c0471a6e 0x102420181cb039e 0x15e41c884628fef) (w 0x20a43304463808e 0x3fb423148298e5e 0x17a2023c0470722 0x246c7f68f5d0372))) (q (q (w 0x6e62bc86c50dda 0xda21c8c4f115c9 0xe946d441438286 0x1cbc7428d0e88c7) (w 0x2b961f38ecd0f06 0x29cc5a183550c09 0x34de78586029a1f 0xda6bfc2a507b5)) (q (w 0x9dc0a14037849a 0x35606a80f28287 0x281a6d4cb7308bd 0x39544894ee78a72) (w 0x23fa77ec9a5135a 0x2ce449d89391caa 0x3e2a77ec0471dfa 0x2aec70c8e5d05aa)))) (q (q (q (w 0x1df439e80731c62 0x206c409889d0f4e 0x3f9c13383151b3e 0x26b448989430c42) (w 0x6c1f28047134a 0x367e77e86390c92 0x3bf67f98b39122d 0x3c0e70c8f8b1cb9)) (q (w 0x271413482630d2e 0x202439e89cf16c2 0x351a408c6211022 0x26f402388f70d8a) (w 0x367c77e89431256 0x2b126a3c0470d8a 0x1bc26cfc3a50402 0x26f40238cff1e9a))) (q (q (w 0x2664489804707f2 0x1bc66a38ee7008e 0x3f1449d8ff71271 0x14e43768a1f10ba) (w 0x351e37886350d8a 0x1b1429c8f551e95 0x351e37886351a8e 0x3f42773cc6f1fa1)) (q (w 0x3fdc4c74a399472 0x1bb43628a391322 0x24247738ed89dfb 0x14e44188cff1dfa) (w 0xfe437886350c66 0x28e447e4ee79a8e 0x14e47aa8ee71242 0x1bc431a86330d8a))))) (q (q (q (q (w 0x26f2378cd4707f2 0xde449c4a39808e 0x37721bcc0471286 0x92c14b82fd00f2) (w 0xde44f289a510f6 0x3f7c7dc822b0c4e 0x3fbc0dc4297808e 0x6e637882970a6e)) (q (w 0xa5e49789e50c65 0x1bc402381b9135a 0x6e414b89128373 0x3cfa0dcc0470de2) (w 0x38040dc832b008e 0x38040dc42978372 0x17520dcc2971472 0x6e214bc0790eee))) (q (q (w 0x11c4de83799432 0xbf426882968de3 0xde44cb42978406 0x80410188588eef) (w 0x24446dc87ba93cb 0x27945e384091346 0x57c2138efb1f6a 0x3f4086810902b6)) (q (w 0x2fec238839501da 0x1c4448d83290c92 0x27b447789031eba 0x38041bc86c50a12) (w 0x2fac1f2861b0a72 0x1dde3bb86ed0de2 0x246c3bb81091afd 0x1bb47e688ef0e22)))) (q (q (q (w 0x38041bc83f90d8a 0x39723bbc6f10a72 0x8041d28409143a 0x279642f8af29237) (w 0x5d40b7807d1e41 0x28761088d4f1bda 0x1ddc3788fcf1281 0x28e631883e48eef)) (q (w 0x1bc60dc86f10eee 0x1b1429a800f1085 0x26f40dcc6f10372 0xa9a1bcc379008e) (w 0x1bd465786110542 0x34ec38d86a30de6 0x11944ba42a18cc6 0x26c450c88dd0ab6))) (q (q (w 0x26a436a883713ae 0x3ef44cf46f1930a 0x92c54c8c468eef 0x14ac4ba4843933e) (w 0x2bce36089749533 0x15cc5fdcc9b1991 0x311e281850101ce 0x387c657c6a10dbd)) (q (w 0x2bcc00789b09993 0x210a54cc9851532 0x2a644da899f0d6a 0x18ac4da48439352) (w 0x2bce4cf89a91532 0x2bcc42186f1121d 0x2a644da899f0d6a 0x2c844ba46f19352)))))) (q (q (q (q (q (w 0x1c7a54cc5ab1087 0x267a579cdc31a3e 0x3f644cf4d478d6a 0x14a428f4d7f921e) (w 0x35fc4da4ddd89de 0x249c31c837506da 0x97c3a0899e9aff 0x387a773c63b06ce)) (q (w 0x296c4874efb8d42 0x3bf635f86c7136a 0x348c4da8d470da1 0x1afc6914efd9dfa) (w 0x20d45398ee69e17 0x4f478589b51dfa 0x3472773c9271afe 0x11944878a5b1072))) (q (q (w 0x7ec4ed855b12ea 0x2dda41cc63f0c72 0x2c7c3ea8899043e 0x388c193890f1bb6) (w 0x24f470f8bf306ce 0x16442de88b91072 0x4f431f8d471086 0x20e654c89931372)) (q (w 0x15944ba8de91131 0x1ac46914b1f8ab6 0x16f445c81fb13b6 0x2c7c31f86390b22) (w 0x26d4664893d1086 0x264c4dc813d1072 0x14b44ba48399532 0x1bc46bf8ee71072)))) (q (q (q (w 0x24f2378c985124e 0x8c241cc90f1a3a 0x147a118c63d0c76 0xac144463b8d3e) (w 0x210e1308e708057 0x3e8254cc6491a39 0x2c7e18a87a70e7a 0xda2245c48b010d)) (q (w 0x121c3274d47827a 0x1294349850e9aff 0x80c2ea4e23894e 0x1bbe377871c9ce3) (w 0x3b9e49980471269 0x260277ec61d12e1 0x39744b84f0b8c52 0x1e44354f31872a))) (q (q (w 0x39ee0fe8e7a9e7f 0x3d1611f82410d5d 0x1c7277ecefd12e5 0x11c3ed4f478b4a) (w 0x3d360d080c09e97 0x2f6a785cf0b1315 0x1aa430c4f59845a 0x36266c48ab29eff)) (q (w 0x3e26258801f08a1 0x8b42b68b7112f1 0x13644bc4f978a62 0x168c0628e1d0842) (w 0x3e8611685310bc6 0x3e826ebc6bf1bad 0x36da7cbc5791f2e 0x7c011847b0846))))) (q (q (q (q (w 0x36de26d8dc50842 0x3e847dc88c909c9 0x178c06285a31b6e 0x14c41168f971c3a) (w 0x36de2d186ee9193 0x38761d683b50f55 0x1a1638486850e15 0x18421c8c5730721)) (q (w 0x33c2384c66b088e 0x15342c74cf19d9a 0x153636484ff0a06 0x3a4a7cbcfc51225) (w 0xec47b14e9386e2 0x1a8435680e69ec7 0x6dc1c583e09f43 0x3eee2ae846a9f5b))) (q (q (w 0x35e636481151af1 0x34627dec6ad0a3d 0x30c437c4d198d6a 0x1be668c88510d6a) (w 0x1b52428c0bb0fb5 0x10143de8a6d1e86 0x30c621183ed03f6 0xe5461888511159)) (q (w 0x21463f787dd0fc6 0x2754536868b0d9d 0x2aea345c7b90f7a 0x206c3be873d0f22) (w 0x24145e786bd0496 0xd9c4e5831304be 0x1e4609a83751666 0x2b145e783950e1d)))) (q (q (q (w 0xd9c18986a704be 0x4d41ba86bf1666 0x1e447fc824b0d7a 0x344a387c97111ae) (w 0x28ac1a247918a76 0x30c61958395075a 0x25b41ba86c31a45 0x3f2e18f83609a33)) (q (w 0x182c1ff8aeb17a5 0x2f4e18f827704e6 0x2f4c4b98cf712e1 0x22bc2cc8fcb1e9e) (w 0xc7c1ba88d71666 0x34643c8896f0d86 0x1a9c305871a8f23 0x2b541c48b748c17))) (q (q (w 0x105420882bd054e 0xa444bc4b759ae2 0x19cc1194bd386ea 0x3442119c9191e92) (w 0x25f46838d811a12 0x25c430f85ed0466 0x273c40588170ffa 0x7ec28a87e70fd2)) (q (w 0x14ec4b7843d0b32 0x4641ba88d7128e 0x4f44b68135115e 0x34664478bd312e6) (w 0x3d5434d86a11769 0x34645dac13911ae 0x1a8467b4d1986ea 0x16642b28ac09ae3))))))) (q (q (q (q (q (q (w 0x2a5c1474f4f83e6 0x2ed254bc2fd00f2 0x1f9466e4bb586ea 0x14ec4b7843d0b32) (w 0x4645e98973176a 0x4d4457813d12da 0x37ac50947e59a32 0x1bb448c86730e1a)) (q (w 0x1f944be86bf0f62 0x2f4c4b9837512e2 0xe9409e896d026a 0x19ce3c889051a32) (w 0x1f961ba821f16cd 0x1054509c32519bd 0x2ed620883e31c6e 0x298c7aa85991ae1))) (q (q (w 0x1bdc4b88bb502a6 0x2f4c4b9879106ea 0x4d4457813d12da 0x235c33989330fca) (w 0x287c0a98bbc9a33 0x19cc4998d1912fa 0x3102339c37511ae 0x246c56282d507d2)) (q (w 0x2f3476f8313085a 0x20461d2881119ee 0xa5c435821d111e 0x7c438788af0b32) (w 0x25cc1ba8975128e 0x25f43d8896f17a6 0x24144b886bd0496 0x92c40842978f22)))) (q (q (q (w 0x223a408c1fb0d7a 0x251c40882338466 0x24cc4b888d712ea 0x38145e9897305d6) (w 0xdd43d8896f143e 0x25f43c889050d96 0x1c3c10082329023 0x24cc46b8811115e)) (q (w 0x38145e9897305d6 0x25bc50f89190c36 0x25f436583750f62 0x16644dd88ae8467) (w 0x24cc14b82330b22 0x25bc702861b05d6 0x25f43d88a1f1232 0x30aa119c3750d96))) (q (q (w 0xe9c77f42978b22 0x2f4c4b98791120a 0xa5e1ba829685d7 0xa5c11982eb12e1) (w 0x3d841848414852f 0xa5c49982c10426 0x35f214bc37511ae 0x21ac5b0807909a2)) (q (w 0x2ed41b3822904be 0x1e441ba88d70fca 0x10f411986f70ce6 0x16645e989730c4e) (w 0x33da160c297115e 0x24cc1d389711a56 0xa5c45785990582 0x2f4c4b983750c4e))))) (q (q (q (q (w 0x1e4448282330ce6 0x3d5435083628467 0x25ba14bc3750a76 0x8ce33982970466) (w 0x8e61ba82391a45 0x8ce4bc823312da 0x273c5a18c130a29 0xbae33189788583)) (q (w 0xa544bc46738e3e 0xbac38d470f8d46 0x1b7a175c9730e1e 0x341c51b470f9c8e) (w 0x1ec616a8a368f23 0x23323f2c04712dd 0x3b62408c6b3074e 0x2412466c5bb0b6a))) (q (q (w 0xa2248cc907008e 0x1df41238edf055e 0x26ee41b880b1082 0x2ed6120823d0c31) (w 0x23ca5decbeb11ad 0x18242924bd39e12 0x16f409b8aa31827 0x238a68cc533140e)) (q (w 0x346445683ed142a 0x1fec3ee86ed0d7e 0x2ef41ba87ef06f6 0x2f4c010801d002e) (w 0x296472e88e2942b 0xc5468ccb1d0f42 0x304c38c4d2b874e 0x2a044f785bd0d4a)))) (q (q (q (w 0x14cc2848d2b1146 0xdd43f7837b0ff6 0x2a06010801d002e 0x14cc4f7869f0db5) (w 0x27bc68c88ac93df 0x285447d83a71502 0x1fbc18a8bd304ce 0x2ef41bd83750ff6)) (q (w 0x7400b80210fba 0x38c46688fe693df 0xdec1ff8346942b 0x8ec00e823f0d86) (w 0x1dc1d38b1e9503 0xfac1f3881b023e 0x3f9c64e881311f6 0x99c3ed81b9142a))) (q (q (w 0x2ef41ba87ef062a 0x27bc46d87dd11da 0x7454087fb0d7a 0x23dc7848021002e) (w 0x3d124f7c8f311c6 0x179a540c4ef0d8a 0x198c4794bbd8a62 0x239c7bb88f297a7)) (q (w 0x28ac36483489827 0xe541d383ad1186 0x5c3ed823b047e 0x2a22668c01d0042) (w 0x847a588fb192a 0x143a64ac017003a 0x120268cc4e90a82 0x23444654481890a)))))) (q (q (q (q (q (w 0x1a043f0448591da 0xbbc2428e9d0c92 0x275c42087c30806 0x183c2408cd1106e) (w 0x186421b8d19107e 0x273c11e824111ce 0x186c35986cd106a 0x8400e8f4b11f6)) (q (w 0x4d41b44d2b802e 0xf9c1f487ef1146 0x7400b823f0042 0x171c2d04d71847a) (w 0x7240f781190a2a 0x23b446882a50042 0x14526f5c4a108ea 0x37ac45681cf0396))) (q (q (w 0x34ac6b884850812 0x12f464a8d190902 0x186421b84b90962 0x1f0c4738241047a) (w 0x183c41a89cf1082 0x334435986cd107e 0x8400e8f4b11f6 0x304c250861b002e)) (q (w 0x7400b80210fba 0x90411e88db1e5e 0x2a020e7c01d11ce 0x16ac59042418dda) (w 0x252447a87ef11be 0x43c08487fb004a 0x1bcc23d80e701da 0x5c010869b0dca)))) (q (q (q (w 0x1acc29684ef003a 0x12160fd895088f7 0x121446f85ab0e41 0x90447d8cd108f6) (w 0x1f6c3ee80bb115a 0x11ee00e8021002e 0x1fbc1f680bb1145 0x8fc3ed847b1a8e)) (q (w 0x5c01087dd047a 0x73c5da8447003a 0x2f4c609861b11ce 0x156c34241cf91ce) (w 0xa0c230447b89fe 0xa0e177867f098e 0xfdc63183551065 0x1cec41587b30cc2))) (q (q (w 0x1fdc2018d710f12 0x192432687e10506 0x1f0c668843d11da 0x17b441f860f1082) (w 0x316c5e782dd0cba 0x1acc366883514e6 0x747a588fb0c46 0x28da141c0170042)) (q (w 0x1b9c28784ad048e 0x1c1474e85f70d1e 0x2f3c68382dd0506 0x23b446885ed18b6) (w 0x275c4058cd1087a 0x20d453989cf106e 0x23ec31186b30d9a 0x5c010801d1e96))))) (q (q (q (q (w 0x1b9c688428391c6 0x18d414143f78bfa 0x7400b80210fba 0x27bc0e785fd0d96) (w 0x2c846a585228507 0x19fe29684ef027a 0x11ee21585f308f5 0x13b400884430f09)) (q (w 0x23442f8854301b6 0x36e53985ed11da 0x28dc253843b08b5 0x36c62987070dce) (w 0x3b423d825118d6 0x341c5568d2d049e 0x14b447688d119a2 0x275c405873d0bda))) (q (q (w 0x183c41a8a73106e 0x21043d38d0d107e 0xc5430e86b70da6 0x1f8c3ed867f0fde) (w 0x8400e80170bfa 0x93e073843481b7 0x1b147d980ed1985 0x1cf406d88fb16da)) (q (w 0x14b427786d31082 0x1f6c33f861d0d6e 0x17f401080170fc6 0x8400b87dd003a) (w 0x36e47181cf003a 0x237c2bc857b07c1 0x2e541a4836d10a2 0xffc45586c908ca)))) (q (q (q (w 0x13bc29680db1186 0x8ec11f829d0fb6 0x5c01087e3054a 0xc6c51b40db803a) (w 0x12f42618dfe84a3 0x133451b429d83da 0x27bc14180da854b 0xa0e2fe8f7481b7)) (q (w 0x210221dc1ff1a51 0x29cc41b880b079e 0x238c14186d3106a 0x23dc6c680da8507) (w 0x1af447142838506 0x1142141c8d70506 0xa0c76744438962 0x1b1c1e1428381b6))) (q (q (w 0x235a1e1c8c30796 0xa0c46183771156 0xa0e06d823b047e 0x2a1223dc5ab1779) (w 0xddc1e144a786e2 0x3da43cc43c39186 0x15ec27f44c38f26 0x150e24785e289db)) (q (w 0x168c2f8c56b0bc5 0x8fc1bb88aa8d8f 0x5141b4423f8476 0x1ece2bd8d788f0b) (w 0x16b629881370b59 0x1fde18a83a701d1 0x702428c52b1a5d 0x33b428248a3811e))))))))) (q (q (q (q (q (q (q (q (w 0x2346364855b0aca 0xf52276c53709d9 0x168c6e143d58d92 0x2a063648d5e91db) (w 0xc7c1b58bd517e5 0x4bc09c87e2950b 0x2ef60878d60976b 0x34ba5e9c53712d9)) (q (w 0x1b0c1a080e71846 0x275c5848e5c97ab 0x80c5924b0994b2 0x29644eb8ee4964b) (w 0xbf40fb84089827 0x17b43108d089847 0x32564ea8af898d7 0x14e4360824f1aed))) (q (q (w 0x33462cb878a849f 0x112694c26715f9 0x135c06440458092 0x12dc0634d2b8152) (w 0xc041de44b781a2 0x976195825c8603 0x2b122dbc5b70015 0x1832562c6bb074e)) (q (w 0x1e526a5c267087a 0x21423cac5970992 0xc94153485189de 0x185467a4d5f86c6) (w 0x16142b980188c2b 0x2d4e2238b5299eb 0x1142bb856b0031 0x35c624686809ac3)))) (q (q (q (w 0x2fda6bcc5771e55 0x7026c6c2b5055e 0x65a6f5c0df01ca 0xc5440841978aa2) (w 0x1acc2b28d349c8f 0x1c9610487249a6b 0xf760e183dd038d 0x174274ecf2706b1)) (q (w 0x34d2772c56503ea 0x34d63c781ff83fe 0x102223fc47f0861 0x397277fc3ad03fa) (w 0x99c53c4f098986 0x29e631085ed179a 0x13b2784c3151e11 0x40c28044ed8212))) (q (q (w 0x2af2793c6c909e6 0x354c0ba8501007e 0x2af6110857b09da 0x1c7a0f0c1f703c1) (w 0x11d42c746098c12 0x6743834f2b88da 0x174427486e70a92 0x6762b28e250fb2)) (q (w 0xe544868bab11f9 0x220409388ff114a 0x33742fd894d0232 0x2404461850f0a2a) (w 0x24540ff88610aca 0x10fe21f85091232 0xe541d68c5511fd 0x1c2c15b80868a93))))) (q (q (q (q (w 0x1d140c085490352 0x172423588a50eba 0x1ca421f85930b32 0x21043b281ff10c2) (w 0xe8441a8a73139e 0x13240ce89110aca 0x20dc4eb883f140a 0x246448a86cd14da)) (q (w 0x21e480890f0a12 0xbc3ae81810355 0x38542fc846b0062 0x322c4864181885e) (w 0x17342c8859707ee 0xade37285651202 0x243c4808181010d 0x6b406b81a8810f))) (q (q (w 0x6ac0fa8ec281af 0x17244db8e3b01ba 0xc004848b01ae 0xc6fb80868007) (w 0x13240ce846b0e8a 0x192c3268911056e 0x1c1c385868d0dce 0x29cc3078a050742)) (q (w 0x1d9440589d7139e 0x20dc41a883f14da 0x2e1c0ff86cd1082 0x242c35c890f1202) (w 0x123c76c40038aca 0x1402004c54b0966 0x21e2ad85651456 0x134c06bc56b1db1)))) (q (q (q (w 0x35e47828f330bc6 0x37648282150a76 0x19746dd41819222 0x5442588524833b) (w 0x6a62d480c50bbe 0x696238857f0349 0x6ae5ac853b0db5 0x24120d6c15b0095)) (q (w 0x6b215bc90706f2 0x127424885e902c6 0x1c443868ae7092a 0x36dc0d48ed90dda) (w 0x2454510853b056e 0x32e44864163866e 0xbf403c8437088e 0x8ac0a888610a4a))) (q (q (w 0x2dc448841a98b52 0x15e448241a98352 0x6a20b1c91502c6 0x2a3c7e2890b0a76) (w 0x3ccc26989108353 0x3f9c48641ad8b5e 0x1ee44888a73001e 0x218451382fd0802)) (q (w 0x6b40f8822b0442 0x242c29d81a9120e 0x60445283ed0db2 0x3f1454781630356) (w 0xa34133890c8353 0x1ef4488883b001e 0x289c17e80790802 0x7c4115822110c2)))))) (q (q (q (q (q (w 0xfb436c861b0a76 0x58c0d58181114a 0x2e820d6cfc5151e 0x1dcc48389d519f2) (w 0x99c65c828d12c6 0x244215bc90d08a2 0x1e415b83f78c62 0xade1f6861b05fa)) (q (w 0x5408281a51dad 0x24347f38906887f 0x1ee40078a7318fa 0x242c29d84011222) (w 0x7cc0b18a2707da 0x126c76c4163910a 0x231426f85a501a2 0x10fc0b182ef1222))) (q (q (w 0x6b415b886100fa 0x1b640c088a50352 0x4c29d8fc5151e 0x58e5a0890b0356) (w 0x19dc76c86f30e31 0x60653885df09b2 0x218415b8a8f1681 0x13642f48a610456)) (q (w 0x29c40c085a51db2 0x58c48880dd114a 0x14ec2e180130356 0x2ff414b41639216) (w 0x258c03c8cb911fa 0x58c4858631121a 0x99c64a87b882c7 0xa541f6890d0802)))) (q (q (q (w 0x245434e8a8f075a 0x58c50386db0dc6 0x2984115886105fa 0x3d7c2f4888503e2) (w 0x244429d85c309b2 0x2d4438d4181920e 0x6042bb89048353 0x16ac2d788a51db2)) (q (w 0x3c420c0c5b30b4a 0x4c43fd41ab8456 0x19741338fd6835b 0x1a6c6458719121a) (w 0xbf448581630db6 0x14ec0c088c510c2 0x22940928fc507da 0x2d04547891101ba))) (q (q (w 0x14944ea8cf882c7 0x32e414684370ee6 0x186c1338079056f 0xcdc0078a07121a) (w 0xa14228443f922a 0x1b6431d8c8b1b86 0xada245c69b0d3e 0x122c007890d04ce)) (q (w 0x10fc37b8f7900f2 0xbf41f68163120e 0x21845a08fc5151e 0x244406e88c5114a) (w 0x3760c0890b0a76 0x18620b1c13b0359 0xfdc1f241819966 0xade25e8b10835b))))) (q (q (q (q (w 0x1b043658f970dbd 0x160c19443f78a72 0x25ac25f85b51db2 0x2454376852b09de) (w 0xca40dc89068653 0x281440741b9922a 0x6e60dc89048653 0x3b6221fc48d1db1)) (q (w 0x168c245c4d309b2 0xa52248c5e30bd2 0x35a14ac00f0d3a 0x14a42488b711af2) (w 0x124603c8e3481af 0x12762e787cf1745 0x36622a4c31b1085 0x32a22d1c6630c62))) (q (q (w 0x284c20745a98b7a 0x1a7610f84148c77 0x244c1fc83f71209 0x1b665ac86de87ef) (w 0x3b623a2c1f51109 0xc0c1de475d830e 0x1d963e9820d0822 0xc0620a83010821)) (q (w 0x1844309806b15a1 0x243424888608c23 0x230c1778d3b061a 0x19f448a449187ee) (w 0x242453080d68cfb 0x11340b1852281af 0x233429047cf8ff6 0x29dc53a84508fa7)))) (q (q (q (w 0x22060ff8860901f 0x175a503c5371209 0x14b428f4a759a4a 0x289c4ef4a7789de) (w 0x27744e649df8d66 0x3b642a7871c95a3 0x26247800914fa 0x2b4625a84b115a1)) (q (w 0x2d0629584ef0a3d 0x149a5a8c8cd1915 0xe1a1afc6ad06be 0x1d142e84b598636) (w 0x2a8e2dd8aa28e8b 0x177a5d0c07b1f69 0x3c5c2d586ef0916 0x6e44898919140e))) (q (q (w 0x33fc482448b8dee 0x2d44466880e8ddf 0x244c48c86ef1db2 0x1bbe37686f70372) (w 0x2464377852d1209 0x1bbe37b81b91226 0x2d462f380090bc5 0x2f7a5d5c44d0a45)) (q (w 0x52c73b4bdf821a 0x2d425fec52d02c6 0x13bc5e085ab029e 0x18bc53a4c958a5a) (w 0x218448984d103f2 0xfc45288510ab6 0x4dc0a58bfd00fa 0x16143a2414b82c6))))))) (q (q (q (q (q (q (w 0x281429087d30b22 0x13bc35986cd107e 0x1f4a3a2c55b170e 0x13bc3a289150b06) (w 0x14b450747458a5a 0x1d160a587450296 0x10ac29184370be9 0x1fec07e874509fe)) (q (w 0x2e1c037852d09de 0x13bc03085228beb 0x2a82507c52d0e8b 0x148c29084370b22) (w 0x218426881f91543 0x13bc50785f500fa 0x17d65c3806f0a5a 0x17d4507cc951211))) (q (q (w 0x17d629685091422 0x1843fd80fd1981 0x244c3608bdf0a46 0x17d629684ef0bea) (w 0x52e2fa814b141d 0x218403c82fd1971 0x114479584bd1622 0x4f447e813b086e)) (q (w 0x240d6890d0dee 0x6e429684ef1b22 0x242c06e83f711fe 0x147a0d6c1631226) (w 0x1b0407381ad119a 0x43429684ef1226 0x240e341ad82c6 0xbbc045821d01a2)))) (q (q (q (w 0x12145f08395144e 0x22122fac6b303f6 0x8ac7db49df93be 0x1b2c08685f51212) (w 0x17d647e83ed07f2 0x76c0ea854702fd 0x1e1c3ad872f013e 0x7dc47589590756)) (q (w 0x277c0cc85f510c2 0x1da41ac831b063a 0x1a2c36788410f4e 0x9c487890107da) (w 0x242a04fc6b311fa 0x210c17c86d7048e 0xd641ae831b063a 0x21043d3890f1202))) (q (q (w 0x35a0bfcb870d9e 0x1c1412985f31e72 0x3ab41db876d1222 0xd3c146828b05f2) (w 0x1df40cc890f0d22 0x183c41b89d71082 0xfcc1f886cf107e 0x2e1c04f807902fe)) (q (w 0x6b4359852d0296 0x23f408c8163004e 0x35e09b88a5027a 0x198c5cb851d0e3d) (w 0x97c133890d1222 0x1e9c06b835b02ff 0x1acc08c86cf1082 0x6b45c3813d11fa))))) (q (q (q (q (w 0x4f40bf88fc81af 0x13744668be682ff 0x124420980d1079a 0x21043be88c31222) (w 0x27c47f821f0d9e 0x52c08c8137114a 0x4f447e86b30a5a 0x218404581ad170e)) (q (w 0x242a06bc16301ae 0x210c1da87050c9a 0xd74348831b063a 0x20dc3d389d706b2) (w 0x243c48086cf1082 0x75635988fd170e 0x23fc114888114c1 0x94e2d58b5083b7))) (q (q (w 0x13241dbc595146d 0x1c1c53a85d1076a 0x24240fa856518ca 0x28141ad869104a6) (w 0xfcc0bf87a713ae 0x210441b883f07e2 0x22140ed86cf03aa 0x9c487890101ae)) (q (w 0x2e1c04f86b311fa 0x4f409b88a5035a 0x14b40a5811902c6 0x3ea464f8910813f) (w 0x27c48a86c51b1e 0x27e0b1852d09de 0xe846298a451109 0x1c1c38182b50e76)))) (q (q (q (w 0x208c3c086e70aba 0x342448789010cc2 0x275c23e816d03e2 0x281441a8a73106e) (w 0x3b9451540d7907e 0x2444377891501ae 0x17b44fb850b05ba 0x28443e98b870296)) (q (w 0x2f044848dcb0a12 0x148c21b85210b22 0x29cc277809f0a5a 0x35e41f8a05106a) (w 0x159448a86ef1221 0x3e444281f50ba2 0x24342268ab510c2 0x28440a588c301ae))) (q (q (w 0x24246e585230a12 0x14b429085911782 0x20fc502809f09de 0x2e1c36a40d79216) (w 0x294a06bcb3701ae 0x345a07cc8851456 0x242c4e182670bda 0x1b6c7f9861b11fa)) (q (w 0x14245088523086e 0x23fc0dc8a2b075a 0x4343e7890d07ee 0x27c3e980e701fa) (w 0x35c48986c109de 0x15cc571409f8a5a 0x52e2b98f2c81af 0x1d720b1c2ad080d)))))) (q (q (q (q (q (w 0x5fe0f681e90152 0x142a0d6c6f30e39 0x17820eac9f70f52 0x13242cd4253844a) (w 0xed67018500855b 0x88400a81050349 0x1c843538360834b 0x151e69384568a3b)) (q (w 0x1f6a251c4a31c45 0x17d609c859b825e 0x17cc6bf8d0b08fd 0x34422f9c0350566) (w 0x80467d46ef8bfa 0xfb4720892c8eb7 0x1da602389be8ebb 0x1db622784b919b1))) (q (q (w 0x1b2c31b8a170c69 0x24cc1d6888e8f53 0x1acc6c385128f9f 0x2206088804a8fa7) (w 0x22ca466c1391759 0x3512475c86f03ee 0x112c6d94a0f83ea 0xbf477f444b84ee)) (q (w 0xb542418a369423 0x314c20484050e16 0xe0c786470b9b06 0x14c0288b00948b) (w 0x20d44e788410f4e 0x84c1bb840c80a3 0x294e0998bc880a7 0x17da571c6971ddd)))) (q (q (q (w 0x1a4c314880b048e 0x2c0632688370d6a 0x2cde10f85851141 0x374c2e88de30ba9) (w 0x2f262288522975b 0x1b943468db50e41 0x100c157870497fb 0x15dc44642af8756)) (q (w 0x73c4f74c958ad6 0x27be35f800e839f 0x2f622b6c5790ad9 0x4f45da4bd98af2) (w 0x28f63648a3c976b 0x11ea576c21d15d9 0x1bcc7a3447b845a 0x330635d8e729973))) (q (q (w 0x2b4227ac4f511d9 0x13c406b48ed8b76 0xa762df829c81af 0x3d8a568c3711991) (w 0x18e45224cc98d76 0x2ece1058bb2948b 0x93a4ddc6211375 0x10e43ca424f821e)) (q (w 0x304e35d8c128f2b 0x17ea4dbc41d136d 0xeb47a7441d883a 0x2c2635c8b088bf7) (w 0x34f266cc6271a95 0x18841e74cfb9b96 0x1e76310879c879f 0x1c2a3e0c2030f81))))) (q (q (q (q (w 0xb0c0e3470b9872 0x2a2212bc25707ba 0x18e441c42c387fa 0x20e63798fe087fb) (w 0x1a8c56a82e30c25 0x2ede14d8bb68c27 0x10942138d950fdd 0x1b9c2a087069a17)) (q (w 0x313662682889a23 0xe161c2838306b1 0x333a68bc10b06a1 0x370a667c57b0a6a) (w 0x4042aa4d258b56 0xd3c15788428aab 0xabe18e831b0d22 0x37e21a7c04712e5))) (q (q (w 0x349e352846d093e 0x34f635b83a717ed 0xc3e14f82a3061d 0x352e16d82df0c09) (w 0x11fe230847f08bd 0x19743018dfb0e41 0x2d0c2c886930c07 0x273c21e88330ff2)) (q (w 0x361e698883514e6 0x36562dc82090685 0x36662c985970ad1 0x306a6dac53712f9) (w 0x17c219bc1b9066e 0x1f1476845a78b4e 0x8542d38a0b091e 0x134c4df45f18a76)))) (q (q (q (w 0x1f16247856b1da2 0x3b42505c4d9137d 0x14ec2f180c50b4a 0x21f4554898c818b) (w 0x8ac2ee889f046e 0x282c062822102a2 0x394c49688bf0f8a 0xdec48a837d128a)) (q (w 0x182449740c59696 0x16ac4be8b411bb2 0x178c24785e6846f 0x1f1618a8ac68c13) (w 0x227c1158b1b109d 0x282e3168e2a909f 0x17c629d85f114f5 0x16bc2d285771da1))) (q (q (w 0x544554cf330bd2 0x2c6e29d8b4b018a 0x4e45ba8b7d0c8d 0x1e471c89a69683) (w 0x21146e2887d05fa 0x169c66789450fbe 0x186c53d8133025a 0x2c6c496837d02a2)) (q (w 0x25f47298b4b125e 0x2aa258dc53b066e 0x2c6c2f880c50a76 0x314110884e818b) (w 0x24b41be88bf128a 0xcdc7298b4b0be2 0x2c6c11b898d0a76 0x29cc4e940c592fa)))))))) (q (q (q (q (q (q (w 0x34c442088350f4e 0x26ba11bc62504ce 0x2e6c4be45f19066 0x540e48147109f) (w 0x2a024e9c34d0026 0x13744cd8ed11c7a 0x3446528db5098e 0x26fc43e821102ea)) (q (w 0x2d3a540c2ef05fa 0x2b2435386ab0eda 0x324c4d78395177a 0x8446b38b2d04ce) (w 0x90c1a6801311f6 0x2a0463b89a704aa 0x1045278bf512fa 0x1b5a540c10b0092))) (q (q (w 0x4dc5404aa980f2 0x2a06085821102d6 0x21f4564c2fd1551 0x2fd452782431502) (w 0x1b3c5378e8e9503 0x36d44e981709637 0x213c4c649d38216 0x266c36788351ae6)) (q (w 0x12454088bf13a6 0x213e48a8bf5149e 0xb9431b86130e35 0x3f9c06389af060a) (w 0x4dc4c68393014e 0x29cc45f889f10fa 0x20d40fd82010406 0x5ac6da86d31336)))) (q (q (q (w 0x2fd442781f102ea 0x95402089a7149e 0x245408586cb11f6 0xaf416480c685cb) (w 0x1db438e8b4f03ca 0xd6c66c825f135e 0x22ac18986a70642 0x46409b898d12fa)) (q (w 0x2c9443e821102d6 0xb945cc8341072a 0x21043d387c311f6 0xb26085832b0026) (w 0x2e2c43e83951649 0x21043e182c900fa 0x1e9c3e18e868593 0x13e4096873285cb))) (q (q (w 0xa9c76887df030a 0x23ec05380a9014a 0x13e6048808f020e 0x18de05381b31451) (w 0x1b421b8c610a79 0x164463387df131a 0x7b426381831f5a 0x31c06482e303ce)) (q (w 0x2b7c053833d0c6e 0xfe436588fb07a6 0x3b140b6816b0b86 0x1b645f8211020e) (w 0x71c036833b0095 0x22fc108848f091a 0x3b4425981ec80db 0x61c51441078422))))) (q (q (q (q (w 0x5ac1bf806d020e 0x3241a683f90d96 0x25f2036c8bf0422 0x1b436a41078212) (w 0x954651406d820e 0x6140c382a71da2 0x27c40e081c70fbe 0x5ac1bf88fb15be)) (q (w 0x29405480a70422 0xd341fc86cb117e 0x3e7c633898c820f 0xb941f583e703d2) (w 0x1adc6968aad0062 0x2b7c3d3873d122a 0x37bc0e08841072a 0x1f43ef80d30306))) (q (q (w 0x84447d89b9020e 0x41e45f80a5014e 0x2b92171c26715ad 0xcac19b42e59a1a) (w 0x18de0a98b40867b 0x213e37985b90e39 0xa9a4e9c12f1d7d 0x28f4575838b176e)) (q (w 0x27c627983230e66 0x269a540cdb51ba1 0x173c4008a6d147e 0x144434486d29003) (w 0x1f2c30789cf107e 0x156c1ea842b1e72 0x1ab418f8be91002 0x356c45f859912fa)))) (q (q (q (w 0x383c0f8862f18ee 0x266c109822910fa 0x107475648019502 0xfc43be89cf051e) (w 0x28fc7e18841106a 0x954416892d17d2 0x1e445f89b90486 0x19945ee482d804e)) (q (w 0x26fc4168771068e 0x21f43178c77134e 0x84c45f85990452 0x3a92332ca811336) (w 0x11843e58a731fce 0x20023b8c43d134e 0x1e43b889af0cca 0xcac114887d1c1e))) (q (q (w 0x19963178a811336 0x1dc647d8ba7137d 0x38044e046658cca 0x19964be86651003) (w 0x1ff45d18b790b9d 0x173e3f489cf0fa2 0x27ec215855b0939 0x173c28884e7172a)) (q (w 0x1664400862f1c1e 0x84c4cd887d117e 0x7c411681530452 0x1276332811912fa) (w 0x173e5ef86ad16c9 0x24b224ec49d0ee1 0x3d3453a477193a6 0x1f0c3a582fd164a)))))) (q (q (q (q (q (w 0x1ec420887d1c1e 0x80431787df0daa 0x1b2447d889f13e2 0x3662400c94500de) (w 0x80c2ea8a751cda 0x25a44dc887d1c1e 0x1b5441f8a050c1e 0x1d74242482d8c5e)) (q (w 0x1ccc1ca8183117e 0x1ec3ef84f31476 0x1bc364862f105a 0x1d764008199128a) (w 0x28ba027c04f00a1 0x14635b8aad1f16 0x200603e807b0fbd 0x274e09d81310fbd))) (q (q (w 0x28ee5fa8ed30da9 0x93e12786ad19e5 0x169c53d84d31da1 0x26fc10a8db51af2) (w 0x13c42b58da094db 0xfb46f089769503 0x29b44a288bf17d2 0x293c1b68ea906ee)) (q (w 0x43c27f8bf5091a 0x15dc232898d0a6e 0x10cc6ad80c51382 0x43c2bb8fa109fe) (w 0x1a0256bc5370d92 0x119c4df4ae58cb6 0x266c5408ad71da2 0x2d061f6848495af)))) (q (q (q (w 0x2fd45a0849d1289 0x263445f824f1382 0xe544e987711d8a 0x5bc0ba8e2d0b9e) (w 0x2d9656b86c9021e 0x28dc29081190709 0x341426685910b2a 0x156c21585d70ba2)) (q (w 0xbc42328b9b09de 0x28ec203898d05ee 0x26e41f681fb1682 0x1f0c7548bf512d2) (w 0x281430788410f4e 0xddc4a28def107e 0x2d941bd89c115ae 0x1da43b68ca0870b))) (q (q (w 0x1a9c3558d67135e 0x269c1a4887d1fce 0x10ac02480431e72 0x2fd41b686c9021e) (w 0x4cc41f860f14e6 0x4dc4c68ec502aa 0x2b5c6f788351d52 0x18523b4c37b1382)) (q (w 0x1fe421b89af0f52 0x1a9427386a90a26 0x1b2408787690a06 0x22fc09b898d06da) (w 0x20d44e78119070a 0x2d941bd89c11bde 0x6fc046858e8c2b 0x140c27f804b09e2))))) (q (q (q (q (w 0x3b4421b8db28ed3 0x139c35484f10a26 0x2b7c0db8b468f53 0x2de636483d71996) (w 0x153c5bec54b0e39 0x1ea44fd8b790a9f 0x269c6b38fe7135e 0x21f43b484330086)) (q (w 0x18541ca833b164a 0x5547628137131a 0x43c47d81190266 0x3aa41b685c30d92) (w 0x29cc4e788410f86 0xddc4a28def106a 0x2d941bd89c115ae 0xf5a19dc385117e))) (q (q (w 0x13cc399818d0306 0x6842b446158d92 0x30473684a90a82 0x2c942ea84610bae) (w 0x21f4707820305fa 0x5b403786151002 0x28141c288bf0676 0x20fc3e1874b0c1e)) (q (w 0x25a44dc8def1082 0xddc4a285c3021e 0xdec4e08bf515ae 0x164429040c196ca) (w 0x13bc502855b0ba2 0x37bc4c6883f08ca 0xdec4a289c11476 0x3040f88ad706ee)))) (q (q (q (w 0x3a3c43e41a1917e 0x210451e87c31002 0x18bc5a086d5072a 0x200219dc3ed15ae) (w 0x101443e8395147a 0x27c21c2cad71d1e 0x1b247938a3d0376 0x13bc0dd8bd48c2b)) (q (w 0x8bc6b9898d08ca 0xe143dc86151002 0xfe41f6833b1382 0x7c456b85c311f6) (w 0x6840b888bf0182 0x152c6e0433b821e 0x13bc01f83d700fe 0x19944c684651736))) (q (q (w 0x170c3648229043e 0x43c0b880c115ae 0xe1419d8944870b 0xc7c7b841a18342) (w 0x43c0d0892d1d52 0x2fd464941a18d92 0xbbc18782ff1382 0x38dc05b848f0196)) (q (w 0x2edc1f0854d128a 0x6ec795849d045e 0x31fc1ca8bf1008a 0x30044c688ab15d6) (w 0x4f418f812f0272 0x1b24087892d0ee2 0x5440f88ad70b86 0xc3e06081a1029e)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,445696197539148818959743483933),(2,421967749017640905964235237204143015870468),(3,1491011),(4,121510062096436),(5,999919528296767638),(6,36574286156374983437623332),(7,1121530463808970968),(8,1805979735667294212),(12,119860593524869),(13,67),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(21,10920940892388130365445),(22,446468079780833630306850659425438015209538),(27,130869946521842268074213381),(34,990910679572848773),(35,139102516093015),(39,1697904891965546503),(40,51177732271744540592822693277680771078),(41,869298094323663007),(44,103374594981762691779411975),(49,126455515504783),(50,126457663250575),(54,188583129912552004862444784721734185090064694542524446),(67,604180029024783564174210605108),(79,118211795648564),(81,12282405014),(86,8523413693229088104591),(90,14899699867),(93,14430150815),(96,9298131907779262414972),(98,138555177050236),(106,126113435359428612),(107,9224371956382870790301),(108,1540347081171722327),(109,1573027),(110,136904298627124),(112,9335174015816044224660),(113,41543324335837308572156941708727599284),(115,9002984002601856114836),(116,19647332235249081641074710),(121,126112335646474244),(124,65288635803211324123938844),(131,2810107617267311941822904222234643504663289886),(139,7859209291242790887558),(159,959367336615452819),(160,7932901679850289528979),(161,1040432131183206535),(165,66196547657539709675143308),(177,11806208975238846586912),(190,2150128559605231334346751075393563),(191,4503200065954264826189011028680756),(192,1071983719806976166),(199,118209647952019),(200,1013430876934693072),(203,995397782834733202),(206,15100797039),(208,76170296588527717569446012),(210,1013422626704695429),(212,9224453006880566149264),(213,1085491220020134033),(214,1818843),(215,11363757332347545362452),(220,136901278269492),(231,12886237286),(234,906280312082334367367880622150),(235,232751467765222564116929134614),(236,139104395993295),(237,445707078019207398949166415901),(238,12986944728738600329247),(239,67405731727066671241920652),(240,1441187619047464977),(247,67103426606785008493543566),(255,4612231011163414175761),(267,58337607609948269104586897),(268,1085491220019667089),(269,1013430876934512799),(280,544999333767733286),(281,16711844023),(282,1121517267924459668),(283,4464634540024033370134),(284,16711868599),(287,117110941851811),(288,139102651064483),(295,1121513417553125508),(296,2150158270771006118240178636439596),(297,68010268698602297355378833),(299,623988277804270926111609954452),(300,12081004709),(301,11544076420),(302,11074043957),(309,108210298305266000844955695),(310,108211478896886720403791879),(311,262470492369517728868474404903),(316,100067236438150),(317,126455515504774),(318,126456052375686),(321,1335399),(322,1135039612819611855),(328,136905372786872),(330,136905372786904),(331,136904298651798),(332,32038858770779428822024222),(334,968387730076852374),(336,8892375605648100352162),(338,2150175605558518093897895155974188),(339,102266259734690),(342,1585320400450224159),(343,517282369375246295683788049565500465012740),(344,107598678058756990325727277),(347,7674777889197983408261),(348,126034501461787381667758092),(352,124830814715678308998627350),(353,37783433413497283649462305),(355,106115154444433),(356,513187683731053977178602765713310206140471),(358,9335043411976606220476),(363,15973753039),(368,71952497378440464888781446480398573582),(369,4058747622506749141040),(370,3456759802611396243640586916833859183545827332),(373,16711843942),(378,11806208971389616259089),(381,36573843258876828269674513),(383,1121528813870293176),(384,7121271963854503649425),(387,869296994543485073),(391,76170296588527717569232950),(392,1080995314088116368),(404,2924897),(406,1387141674136010772),(410,19275672069133640936976286897315938316),(411,136903694188596),(414,136903694655612),(416,846777897163456660),(417,8191340745017036873878),(421,828761848849604741),(423,1139537157682937943),(424,869298094323564692),(431,8191322751510859112615),(441,1121530462130938039),(444,16980287575),(451,124826092160020613624643610),(455,1099002567986733211),(456,120410818732189),(457,6678505075586893078685),(459,2150098845719558045365482201071620),(464,14020088509750529450013),(474,73752592523266991143714902),(475,17614238573113873849913672600012554271),(478,869298643609600157),(481,139101174259764),(482,76473561187222836313604253),(487,1072164286016599082043380785205),(488,139101174431901),(490,990909030104334517),(491,5111771402567281864138860839272596),(492,8191286701821508370567),(494,5111711971772587458231506138464396),(495,1135012671898681500),(497,1135011022027219100),(498,16712007893),(506,14462535618802949144606),(507,106114952658996),(510,14020390286112150470763),(511,12147925126),(524,80273342496835),(525,15053020599039849799746),(526,14648255077280829923332),(527,3300679087050905483648842515164069532507717638),(528,119860996194508),(529,887298196832829572),(530,896305396087570564),(531,950348591616016516),(532,124804368744580),(536,1459221259950268420),(538,13691822212),(541,1585320401456832529),(543,8043721781722404519988),(544,262474421489161483201370275844),(545,126457864577158),(546,1071983718196207782),(548,93091568047714663261249556),(549,1040455772629557383),(551,117661570228358),(552,126457663250566),(553,13209201878897367900213),(555,25233956985),(556,1585320401322909713),(558,136903694917825),(561,11806208975238309601309),(562,120960709206197),(563,16175079631),(564,206716307144805),(565,15053020595190753755202),(567,923326993851793540),(569,932334193106534532),(571,8892199938873548357792),(572,986377388634980484),(573,123709488234689),(575,99143871166988697640960004),(576,1477237858623922246),(578,36573843402994766265679903),(581,9335137992516113432628),(584,89469402851419782939861044),(590,76169447907695937065025623),(591,1130525566757953671),(593,108211478896886720404004943),(595,118210453495971),(597,1612345298226110519),(599,129661352860747545828704270),(603,7637744768020833730696),(607,2072783),(609,1391668916484759605),(624,1080987069898653895),(630,123709353918621),(634,1013430327178879111),(636,5111615402475036514915445814362236),(639,990910679573102740),(643,9261364524272049627284),(645,13208413748962578186278),(652,9002984002601855000597),(654,1071978769454391462),(673,8302034751047857709216),(675,4612231007314922668064),(676,262463237633895815540916764676),(679,1810651),(682,9003002018649833971859),(683,9335065929974206136480),(684,1013430877135978650),(691,262472305979671133941301526556),(692,307041169708493860410606764060),(694,139103322218702),(708,1139543210634526877),(717,954863736451022980),(718,122407650373614628820762655),(719,11437373174605322559519),(720,262472306053458110236139733022),(721,16712081639),(723,8302021240249243664543),(724,8892299023561633554589),(726,123709488152735),(731,986407080079646870),(741,16980386007),(743,604180029024666501374452768901),(759,1884387),(760,623991297609797029339568201750),(761,59928820097061),(762,116560514703492),(765,37782510923156367232720925),(768,886458763938104537795170590758),(769,7261652338798631491163308935626822),(771,72844459150362295791755409),(772,1013431976446238880),(773,128108608250023),(774,257522661221262924919569956886),(775,3514697),(776,8781695141208057626801),(777,75868876875959185482023074),(795,576945649653973277136303440023),(797,72844901921771756960768162),(800,76473450434697501013721236),(801,1139543209829441698),(802,1589827846287966216),(803,8486331036855090659462),(807,1639370194458083372),(808,1639378441399271468),(810,76473561187221734990135458),(812,106115489988767),(813,138554371571884),(815,201218077802542),(816,201218077605934),(824,139104328925358),(825,15503966420),(826,1697914241036247095),(830,13873086549499847704628),(831,1035946126090887302),(834,1711436585126035516),(837,11843354688055209811990),(844,126035018222850515277332499),(846,106115221553309),(867,8302021240249378316448),(875,4464634540572312633352),(876,1121515066820558900),(880,1121530463204868279),(885,139102986608828),(887,886396201694835028218805321794),(888,7181353014),(892,37783396461468940560269372),(894,7969822202791223001223),(895,5111763974927156791759565879345288),(900,1044962122311327951),(901,4237577169922017619586524747367021285474795552),(903,1121515066820583590),(905,139104060407996),(906,1540287703718518871),(913,1751936540138848260),(914,122056462278803),(915,1769950938648330244),(916,1787965337157812228),(917,108202661339683947196882988),(918,1071983719874216099),(919,1823994134176776196),(920,1842008532686258180),(922,126035128903311657187844116),(923,463922444504588310),(924,3514653),(925,1769972931565568044),(926,3547445),(927,8486371572000918790322),(928,13208413752811003355174),(929,3318029),(930,7969961830870466764935),(932,3481873),(935,3252501),(937,3318037),(938,26297198979345294431404036),(940,3350807),(941,37783433390982036237852701),(942,23021026078692798183743967682274269657792514891863),(943,3416349),(944,29319919527919614859722784),(945,16980549752),(946,8892199939422029078685),(947,1013431976714764481),(950,137453316399238),(951,3252519),(952,1134990128084647990),(955,107598678076774687773048885),(956,3481897),(957,3837283093787904884744),(958,3547433),(959,14352044320389790793794),(960,14499618272979467206722),(961,1783483730447679532),(962,968374537145335967),(963,1819512527466643500),(964,1842030525603495980),(965,14942340130748496445506),(966,126035128804232467466305562),(967,32038895664264827462058000),(968,3969702804136291953267514568527282565852545068),(970,436896997912608790),(971,3121461),(974,1072164277162116890666522304565),(975,9298244511517264707756),(977,1400676115739500597),(978,123709488275606),(979,3547447),(981,32038895686789422668677150),(982,118780872923779590154469442),(983,3350845),(984,2150158270771006118244577152737324),(985,1013428127954018461),(986,9335169515514951745656),(987,1139543211641372845),(992,436899745752383505),(993,3547457),(994,287221736446443472858439221268),(995,3252549),(996,3318085),(999,954868684588818493),(1000,3481929),(1001,4612231001816559042582),(1002,80273342496875),(1003,80273342496868),(1004,14610298737421724516418),(1005,116558031536260),(1006,864771401797632064),(1007,1134987379439861884),(1008,131951194325124),(1009,963850593599782998),(1010,1139533859148005463),(1013,3514711),(1014,228706539700328),(1015,819735405523927094),(1016,1035908187637710950),(1017,864795044384989340),(1018,1008886589873487968),(1019,37781330218940160975044630),(1020,1540287703248683030),(1021,810728206269186100),(1024,1134987380178100348),(1025,53199193175658590463164552),(1026,657604719426961424),(1029,3416421),(1030,3481957),(1031,8486502193434690511054),(1032,4612230989719984816164),(1033,3800484190578844942344),(1035,3481959),(1039,33551602609416438540681262),(1042,1035950523533221990),(1043,1121499673590669445),(1044,33550569483644323670048772),(1046,5111523784332700093370217372286984),(1047,69823657410009289765077124),(1048,139102919524565),(1049,4464634540025644245014),(1052,132506655138011),(1053,3449129),(1054,197370458308712),(1057,262463237744594294381683556356),(1058,1134992872366907445),(1059,51177630859696522518938014278050021382),(1060,36574286156377732552196128),(1062,72845455256526777146785932),(1063,1794207),(1064,1121514519011033236),(1065,15790975927630359339028),(1067,13134969048988400787509),(1070,139104932790465),(1071,15385052987364913676341),(1075,10537312390),(1076,9002839869819446263945),(1083,981897982155816976),(1088,59244043621148172366184581),(1093,8301958157414907936913),(1094,1117012568181407864),(1104,66498890031614532596768916),(1105,56825896815999337094086801),(1109,959367887847833764),(1110,711649014467035166),(1120,1121514519011123350),(1122,1085491220154351761),(1123,887309742778802308),(1124,139103322169537),(1125,262470492037476332793661702193),(1126,1040432681274720391),(1127,11437373174605322534943),(1128,527425932573040667241065750621),(1129,1013432525396541492),(1130,1139534415213011092),(1132,544994935452770340),(1134,1711506404651393116),(1136,118761551470739),(1138,139104597156028),(1140,9261364524271848161428),(1141,8264852992934283845665),(1142,118761685917903),(1143,139102986608813),(1144,1139547059462307960),(1146,37783433390982034291671069),(1148,64382089111547529435299997),(1153,9335178535360402260172),(1164,1139528365549494324),(1165,30528955906382802507399197),(1175,136904768757973),(1176,9335183028513058496716),(1183,7969952812678646243488),(1188,4464580473187998277652),(1190,4612231011163079073852),(1192,4464580475937247166496),(1193,711647912471830561),(1194,36573843258872980180303901),(1195,959366236768223379),(1196,36574286156377732686512160),(1197,106115153322007),(1198,206716307046453),(1199,14228070517),(1201,1035926876180766772),(1203,1116972980930379896),(1205,2072798),(1211,299616552193177004301131112470),(1219,981902380337037398),(1226,1008926177124515936),(1232,119860593524836),(1241,131956026753228),(1243,14648255077280829849604),(1245,13909367505765404090406),(1249,11806208974138932191261),(1250,1540287703718486098),(1251,30528586971505176942649375),(1252,14020592917858611003484),(1253,101167352160406),(1254,972895731106570438),(1255,3383639),(1256,1544791852162007048),(1257,1135025313731870844),(1258,3383607),(1259,3416445),(1260,309521886338924840862301519904),(1261,309521886338974382107604516896),(1262,15973728467),(1263,3651220003732954158389372245147679),(1264,544759509646406076895413289100),(1265,1540282755446104086),(1266,257522056057354327554863267872),(1267,1396149973036736534),(1268,11437373172956055117855),(1269,139104932954332),(1270,139104060408021),(1271,1139547611097522392),(1273,116558367064094),(1274,1080985420899664029),(1275,13208364209916567396422),(1276,139104597278908),(1278,4612230989720118878237),(1279,69292256807205571728209434992437534756),(1280,139102986404021),(1281,139102986444981),(1282,3514721),(1283,123709622222900),(1284,136904768684245),(1285,1333121018596032520),(1286,8302007698110052204680),(1287,309521583664748079433361121309),(1288,1441220604597608465),(1289,8892199938873414262946),(1290,3800484190579449061429),(1291,16779190503),(1292,16980517095),(1293,2892097),(1294,8855410050010434494609),(1295,139104932790456),(1296,136905574064312),(1297,139104597409980),(1298,106113676853276),(1299,810733703222796349),(1300,716158662750683278),(1301,9999646748),(1302,6789117977787597226120),(1303,11363739315200122454036),(1304,136349442048052),(1305,16980549684),(1306,16107348020),(1307,262470492037476332793191841836),(1308,136905372786901),(1309,623959260964788674888259264543),(1311,25233924197),(1312,106115221553311),(1313,1013430327178428571),(1314,32945590051500394952376348),(1315,3088693),(1316,114861087508177387602452557),(1317,544965795038658580),(1318,7969961814929762754695),(1319,16912425077),(1320,139102516584605),(1321,6789122482486601982087),(1322,10537312308),(1323,123708011675829),(1324,3416373),(1325,25233924149),(1326,139100503318685),(1327,287221736372624968617094840352),(1328,810736450055700532),(1329,116559037857856),(1330,963858837386477632),(1331,88521222914112),(1332,88517128732700),(1333,114861087508177387602190381),(1334,1135030815450980476),(1335,3088705),(1336,1085491220020134095),(1337,3383655),(1338,4464580493531446640672),(1339,122060220833990),(1340,3800484181234002878517),(1341,123709555343519),(1342,1712335),(1343,972883634532098184),(1344,123709756711093),(1345,703187724824897537175839735820),(1346,106115154485383),(1347,19647332235249081842450464),(1348,563017031751532604),(1349,11400650854583918886972),(1350,114852565098911131708596253),(1351,136901613240372),(1352,1337602078234935316),(1353,7969709598504874287239),(1354,116557896753201),(1355,31434469665966105446055953),(1356,14020592917858610585653),(1357,309521886338902304169849667620),(1358,37783433305389451108974621),(1359,31435650392705809076453384),(1360,4381532852079793546508650368204808),(1361,139104194584783),(1362,14020088513049064284205),(1363,1139514621721690274),(1364,4464634540572312633361),(1365,309521886338924839761984585760),(1366,11363716799950899028004),(1367,107598936367221066481573924),(1368,31435650392705808942235656),(1369,1396149973036736550),(1370,1585320401456848913),(1371,9224471039422762541239),(1372,8191196629828961018006),(1373,10920940921526195453990),(1374,604182749218571704770948735124),(1375,1603336999258325045),(1376,29319919527907518889558048),(1377,106114684551229),(1378,37781330218939061262123040),(1379,287221736446443471758726266900),(1380,4464634540573453484049),(1381,1085498367650955437),(1382,136904768676053),(1383,614085967227608363418248200340),(1384,1121515067424563350),(1385,1139547607204798626),(1386,138000387637410),(1387,1135024216233443424),(1388,12101532540046328512520),(1389,1966185),(1390,869298644079460514),(1391,851279847053607069),(1392,7084401004151520624668),(1393,1540278905007923207),(1394,76171219038336240225484972),(1395,12685090981),(1396,1396163716932059143),(1397,9002839869819446468756),(1398,990895282651799685),(1399,136904768495797),(1400,138546787033125),(1401,8486502191785355919559),(1402,6937173413731375961323562964074583),(1403,15973703839),(1404,11437373174605322436639),(1405,2072814),(1406,1396146124611698710),(1407,1396161517908705302),(1408,13909408048057655386157),(1409,1540278906014556182),(1410,1333121018595950600),(1411,66498779238544706425299091),(1412,15385147562958699069493),(1413,136903761756212),(1414,64381867651527906635710611),(1415,13208413748962578325511),(1416,936835043887792261),(1417,136904768659640),(1418,1035929081647349937),(1419,5111697105609606635056433543692320),(1420,66499000599473590939918484),(1421,36574286156395325073899537),(1422,11437274089915827929119),(1423,589388335463155137688662010639545270419460),(1424,122060220833975),(1425,15973728443),(1426,1441205211435073553),(1427,7084252354570109820981),(1428,1013431975908450337),(1429,1612349146651205687),(1430,544991083470569508),(1431,9002984003701568995476),(1432,12282405023),(1433,136901480038559),(1434,12986944727638753157151),(1435,65289853495509414803906708),(1436,136904768659649),(1437,1085498367650930864),(1438,113260906135695),(1439,16712114228),(1440,36573843402994766131421215),(1441,124825649627337670324174870),(1442,7121271974299998355601),(1443,932341340871843994),(1444,72845455265533977341075592),(1445,136904298897592),(1446,9335137974922451001506),(1447,69823804902881143901438114),(1448,8302034751045911183412),(1449,8523409190731657134287),(1450,1013430327178879174),(1451,16779059415),(1452,124826092160020613624684570),(1453,16779059359),(1454,5132068673496845808517936842449106),(1455,896317493198864519),(1456,15237479035876493942822),(1457,15436030057),(1459,8892199939422029086877),(1460,13208945174268497936422),(1461,762647537982355846428642172981),(1462,139102651064477),(1463,8892344075504450134176),(1464,8892344072205848141984),(1465,1071983720075149383),(1466,70428452257610098673991840),(1467,972878685320429701),(1469,1121528813870317752),(1470,16779026651),(1471,1040432681274720431),(1472,25234669689),(1473,1072091135268264128056886992946),(1474,3088727),(1475,98964167532596),(1476,36574286156393677283016726),(1477,846777897163235461),(1478,66497856896837421320347796),(1479,138552693170293),(1480,1139542661952872654),(1481,136354543116408),(1483,130857387475110),(1485,118211795779765),(1486,16778666159),(1487,9335133488917157421265),(1488,7674566198024459092103),(1490,106115221422141),(1491,8892199939423304171680),(1492,2007278),(1493,8523368657784918950023),(1494,58488567378209363114481932416573603872),(1495,1080963976730959895),(1496,13208364209916567281702),(1497,67101729398243836627697809),(1498,100615448461398),(1499,1135012671898640540),(1500,2048111),(1501,1126001074194759855),(1502,959370087072440498),(1503,13208364209916567396390),(1504,1013428677844287638),(1505,963870386419851397),(1506,16779034735),(1507,131951059542065),(1508,69521204589670402503131270),(1509,66497856797758229383905413),(1510,1603338098971279413),(1511,1612345298226176038),(1512,9334903782793958301858),(1513,123709622501462),(1515,544992186539212853),(1516,1139532216055480416),(1517,139101174423712),(1518,1949875),(1519,9002984002601855557765),(1520,4464634519132775514144),(1521,25233924212),(1522,9297978754048064987190),(1523,132506050724002),(1524,9297978755151536250903),(1525,16711852216),(1526,123625283051928447866822660),(1527,8486322015906839584791),(1529,106115154485398),(1530,138546787590249),(1531,4464634519132641296416),(1532,36574285980734597969993757),(1533,69823509836056703310332101),(1534,13208868623520260481094),(1535,4464634519132775505952),(1537,66497856883338167377436820),(1538,126035128867289459990429732),(1539,131957301944485),(1540,136903627808952),(1541,262474420603587145679784525828),(1542,7822234725107067043972),(1543,11363649242107862032389),(1544,12986944727639021322271),(1545,15385147558008749203492),(1546,139101979844796),(1547,968373436358566035),(1548,4464634540572312649736),(1550,9150589481488167305336),(1551,122113314174702019078783005),(1552,8191075032088662122631),(1553,1441187618913247249),(1554,13208337187768711561271),(1555,65894242622850078675615876),(1556,15237433991081509568534),(1557,122058140213407),(1558,8265145769249180598430),(1559,552184128157874140629813043340),(1560,73751264213560902250143805),(1561,1711506404651393084),(1562,1613965),(1563,66498779337639292866658461),(1564,1711436585663029340),(1565,14020088509750529458235),(1566,74961555258889419034435704),(1567,131945019637790),(1568,4575283464424686755886),(1569,959372835784401053),(1570,1441187617906622493),(1571,604184562607310149860105363604),(1572,8892330548760434614434),(1573,886458763716739087169086742566),(1574,767612288704757745798422511652),(1575,257522057164172478927826354196),(1576,14020088509750529368109),(1577,14020088509750529499195),(1578,1085473625686139025),(1579,13208364209916567371863),(1580,1004420927289032734),(1581,1612349146651205719),(1582,13208337187768912715823),(1583,75566719199019674828529814),(1584,62644818754065449564341822666352230470),(1585,13208337187768711766095),(1586,1585320400316006429),(1587,1135029716073283614),(1588,1085495069048963248),(1589,108211847827263496127111200),(1590,139104060186805),(1591,139104395845791),(1592,107598678058756989990314020),(1593,1441187618577834016),(1594,16175128798),(1596,1333122668668682257),(1597,1004420926617862174),(1598,132506252402833),(1600,7220847338972502162500218111107108),(1601,11806479192865621934111),(1602,1333122666856620037),(1603,1134975279442591774),(1604,1585320401457242144),(1605,137455128600798),(1606,4464634540574460395528),(1607,4464634540574460379144),(1608,968389381894430870),(1609,4464580475937112850464),(1610,9150598491986426708088),(1611,869294795519344656),(1612,36574286156395326885986336),(1613,1040450275608510671),(1614,31133566489222998084861974),(1615,139104395911375),(1618,72845418376549429549342860),(1619,100617260548135),(1620,8892330548759025148061),(1621,269902968788186869195566759980),(1622,1819512527936503857),(1623,136903694680243),(1624,1085473625686122641),(1625,15973769438),(1626,16779190447),(1627,9150670558927454314672),(1628,1843419),(1629,1085498365033455778),(1630,12101532542244747280389),(1631,927837191354343567),(1632,1711436585125765173),(1633,9002984002601855647876),(1634,1396163716931960851),(1635,7969822201690503389317),(1636,1387177408264028205),(1637,73752518749803148616515732),(1638,16175055055),(1640,1002763471934474052089535889474),(1641,122609976639518),(1642,7969961814929628725395),(1643,29319919527907518755242016),(1644,463918594066366486),(1645,12987070831176427241489),(1646,12987070831177568362525),(1647,1085473625552068770),(1648,12986944727088997072925),(1649,116557897015377),(1650,9261364504478491115668),(1651,12101532542246559785030),(1652,136905305546936),(1653,1949819),(1654,959366236432547868),(1655,36573732709031619284221974),(1656,8194355942810861777645007886712854),(1658,995412629462950021),(1659,55617340012301285031919703),(1660,1396198901773951014),(1661,69521204589670399416123540),(1662,66498484090639526938181777),(1663,139104395894989),(1664,72845455265533977341075596),(1665,8301994206005149466760),(1667,13134644787616005505101),(1668,886471457437845056170932953120),(1669,65289927088805083517845558),(1671,1022571721747150195295640870967),(1672,14020088509750731038780),(1673,136903694672053),(1674,7674638256168252850309),(1675,869298094323564677),(1676,1540282205959020614),(1677,36574286156395327020302368),(1678,14020088513050138124341),(1679,131407076188294),(1680,981886983952621719),(1681,136905573982392),(1682,1013428677844287623),(1683,9261301474976778084557),(1684,1396172513025105942),(1685,72845418304491284816035976),(1686,11363739317949035880468),(1687,9187451443338951557268),(1688,206716307144807),(1689,1540353673946349638),(1690,170161290184098417418325967965170319065117),(1691,257522661627167870579594543126),(1692,137452846440607),(1693,1085494516742758562),(1694,4612230989719984799776),(1695,9002961468658854166676),(1696,4340886313112791804416159038275616),(1697,999917878962176183),(1698,309521583664748079433361129501),(1699,118209782366374),(1700,37783396443450693290024989),(1701,13208337187766832455727),(1702,69521204589670402033369222),(1703,972878685253279879),(1704,9297861653862831333392),(1705,972878685320413319),(1706,37178048044889095121666070),(1707,2535588431865492539136796390588438),(1708,137454457438383),(1709,9002839869819446263940),(1710,62870636653085369849487496),(1711,6789226073525979463830),(1712,8302007727800624390277),(1713,12986944724889504325663),(1714,6789122481387224572037),(1716,972895731307823254),(1717,1612380482732597335),(1718,108205650081585031507910743),(1719,1540287703718486038),(1720,8892402629995449065648),(1721,15237447501881062907935),(1722,711654512695975969),(1723,1121513419298078901),(1724,8892344072205713907872),(1725,126455716831366),(1726,1855540226450571272),(1727,1639370194458026028),(1728,4612122917624860639254),(1729,940931148534666665823371108384),(1730,1013428127752831126),(1731,453131393561319269783134986262),(1732,1697891148070559782),(1733,1013431976446263489),(1734,4464634543322232627232),(1735,9003002018649834406021),(1736,9187469459386929922181),(1737,73751743860435318383739014),(1738,120407194837142),(1739,1121499673456427156),(1741,16175055023),(1742,309521584107501446457467330589),(1743,287231407963689860433635999773),(1745,226507516444776),(1746,8892344075503711551645),(1747,619040446360908765324125724806),(1748,812160605380890197605764071432),(1749,7969862735736350097556),(1750,36574286174413574290292804),(1751,16980385951),(1752,8892344075504718184593),(1756,15385071003414905135124),(1757,15973752991),(1758,16174932127),(1759,114852565098911131373150253),(1760,999917878961578119),(1761,999917878962176135),(1763,136904768757953),(1764,1607818055877165076),(1765,972895731106570390),(1766,1022438075987951764),(1767,11806353092075787255839),(1769,1585320401457225760),(1770,1139544860976062652),(1771,139104932782273),(1773,972895731106242695),(1774,1013431976379195590),(1775,16711876789),(1778,72845344589573134576918664),(1779,16711868597),(1780,1121517267924459677),(1781,6936696433976968110220),(1782,131955690741894),(1783,3080313),(1784,1949791),(1785,11806353092076257116189),(1786,3579082729298489434143),(1788,69521425955105635693084806),(1790,1130525566690705558),(1791,1071978771534889110),(1792,16711852213),(1793,119311306784854),(1794,16711884886),(1795,16712073433),(1796,1035927977974374454),(1797,262463237744553761983627837444),(1798,117653515968549),(1799,1134986279256858705),(1800,2150098845719631841347876782391300),(1801,122113314174702019414515744),(1802,12101532540046865457220),(1803,544992186539368503),(1804,1387164214124494868),(1805,20771682440423528494610438377968091180),(1806,37782842856461102850752541),(1807,106115154460822),(1808,118210453495986),(1810,119687567288493311217205314),(1811,1071983720074371111),(1812,1071983720075411495),(1815,972878685320405128),(1816,1396172513494884405),(1817,9187514498681872752846),(1818,10921017483819506597896),(1819,1035929081647349934),(1820,31435797822529465640943624),(1821,1540282755446136851),(1823,968391030222250120),(1825,2150158270771006118245676999958572),(1826,30527775301255134706024496),(1827,4612230989720119058468),(1828,262474420603564631530274086916),(1829,11363716799950764785669),(1830,206716307046501),(1831,118209849516198),(1832,999917878962077855),(1833,16711852215),(1834,486445391383289909),(1835,7969952812678377611414),(1836,7969822190144960209031),(1837,9335169526510067638392),(1838,1387164214594281522),(1839,1400675013476409397),(1840,12987070831177568575568),(1841,11363757363134139375652),(1842,1396149973305188390),(1843,32947139744644019507281964),(1844,262463238002862224959869075460),(1845,10920940921527000735752),(1847,15089936610131060293671),(1848,12986944728737795022865),(1850,8892168410377017901201),(1852,11806479192865353490461),(1853,4464580475936642932753),(1854,1477237857751449617),(1855,1585335794821341216),(1856,103374594995273491332653087),(1857,17614238573116594006839822205619388460),(1858,14647106643980540108804),(1860,3568263527607189246879915393821370851401130001),(1861,106115154362518),(1862,32038969482771267695296521),(1863,1441205211435089937),(1864,166648580784930822),(1865,8892344059559316570269),(1866,132506655137951),(1867,114852565098911131977130029),(1868,6004321182859828938084939829657605),(1869,103374078517964625997496327),(1870,6287809439765410196378456122703894),(1871,1008859096713429022),(1872,120959232549021),(1873,1130534363857469606),(1875,1333122667527708677),(1876,1135008823070654518),(1877,123705862897680),(1879,1387144422915153940),(1880,14610298723676822274079),(1881,88521356574736),(1882,12349530275),(1883,6862963503626974257287),(1884,1477237858221195271),(1885,13208364209916567142455),(1886,106115154460838),(1888,864790638552858654),(1890,1134994527406293116),(1891,106113677393948),(1892,1035951067718557792),(1893,815237298085150748),(1894,14905446628856175190060),(1895,12953346102),(1896,1135026966690889852),(1897,13909281928573975191583),(1898,1477237858758156356),(1900,981897982156111924),(1901,36573843357957120254713887),(1902,9335137990867785523362),(1903,13134604257418516668452),(1904,14020088505352482988085),(1905,11363748355934951743524),(1906,12987070831177568083997),(1907,1139528366354800704),(1908,1540278906819698695),(1909,107598678058758090038738980),(1910,1818735),(1911,1540278906819895303),(1912,88512699531280),(1913,37783396443433098956726304),(1914,17614096554156082120668585983056642079),(1915,88521222651934),(1916,123705863176220),(1917,134703127912598),(1918,126458065264745),(1919,11806479192864883712017),(1920,123705862881296),(1921,6247244631740855145399419461148678),(1923,8892344075504718569632),(1924,463926290983346229),(1925,136353804001366),(1927,1116980128896811128),(1929,1117015316825890936),(1930,6789217066326187851933),(1932,7969714098256210960517),(1933,139103724904655),(1934,1117016417612955768),(1935,1121530463741476960),(1936,1080951331877863556),(1937,131956496146460),(1938,3657466509564609364549745593785629328673931268),(1940,2150098845719631791801134055735300),(1941,1135030266232430748),(1943,71939609680763667063554182),(1944,1387225246146666546),(1945,1121520017173250208),(1946,9335178518313542369437),(1947,32038895664264827327799312),(1948,1477237858892283921),(1949,1121528814003601508),(1950,1085495616254386338),(1951,14228258825),(1952,123153423343712),(1953,10939736169),(1956,1139543209560785053),(1957,9334710100518767632471),(1960,1333157305701015560),(1961,1333157308117327925),(1963,12986944728737727643665),(1964,139103321989303),(1965,2150158270771006118239079124811820),(1966,9335178535360402260177),(1970,1333122667527847943),(1971,9150242665829321703544),(1973,138000991568022),(1974,76473450434699697889493151),(1975,67405731997284298554245260),(1977,1035926878462746676),(1981,9335151506614470058146),(1982,101167352012950),(1983,1071983719068778662),(1984,66498779238544706290983045),(1985,8191286701821508370577),(1986,62568405139634367174418568),(1987,73753219744093997557760205),(1988,1035947775090065607),(1989,262463237855265752723526688774),(1990,14027366532),(1991,11363716799951167463444),(1992,96725429056282854917668884),(1993,888917421989464634468352843829),(1994,507587455961990950708201242668),(1996,108211479504873220928684119),(1997,15385471823781741166645),(1998,1022438075987558469),(1999,51509734987502575441508606129532452868),(2000,972894631259168916),(2001,8744747601617900642452),(2002,1008928926440464542),(2003,16980435156),(2005,1540282755714834454),(2007,1008923424519667808),(2008,1333122667527847953),(2012,1139543211977121952),(2013,1010196854899879905402200621122),(2014,999917878962077875),(2015,122406174444905658178486278),(2016,1387164214594297909),(2017,36573732709031619754123286),(2019,15237479035876493942839),(2020,101167352037535),(2025,1603345245797105669),(2026,9335151503865019850935),(2029,8892199941622663151778),(2030,132505044115615),(2031,1139543211977121985),(2033,16980386011),(2034,1139543211977121937),(2035,1612345298226176055),(2036,1013430876733309121),(2037,1697913691146215479),(2042,139104395886694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733710 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e6c09d83951b25 0x28ec345898d080a 0x2b5c364810f17ea 0xcee4a283ed0232) (w 0x3ef406582ff09c1 0x2dc2a582bd1c66 0x2edc79583d707c2 0xd1c0dd8321045e)) (q (w 0x124c02480431b26 0x2e6c277813b13a6 0x170c364810f08ca 0x6840a7815115ae) (w 0x2f0c12740b78182 0x7c419d89c1016e 0x3040d08151117e 0xf5a05bc30f069a))) (q (q (w 0x119427780cb8a9e 0x2dc53f849d131a 0x2b5c2e186c9021e 0x3040d0814f02a2) (w 0x2fd416486d4816f 0x4d44968e011382 0x251456b81511d8a 0x68606080b70426)) (q (w 0x25146f782c90eb9 0x5c406080b70426 0x68656b81a1021e 0x43c5ef803d1a7d) (w 0xcf44e041bb8d92 0x158c66841a18342 0x281453a85d50a82 0x28da117c6d5107e)))) (q (q (q (w 0x133c26582bd99c2 0x3a3c60f83eb045e 0x210441f87c3140a 0x324c36a83a90732) (w 0x6841bd89c117ea 0x7c456b89691372 0x251410482fd113e 0x2dc108887d0426)) (q (w 0x2cc449640c18182 0x2632060c0b70182 0x2de05b80c10176 0x8bc17884c90579) (w 0x307c63284070732 0x1f0c1008df3188a 0x37bc41f8a051082 0x2fd4083806c8183))) (q (q (w 0x22c27c81ec80db 0x21f4060889f00da 0xbdc71a41079d1e 0x208c393873b00ee) (w 0x2d8466284ad0cc2 0x10f4133826d1a1e 0x273c420877d0f4e 0xfac6f7883514e6)) (q (w 0x2a443e41a187ce 0x11f42168ed11e72 0xd541268b2c84db 0x3bbc2888e3b0e5e) (w 0x12ba15ec4e90b26 0x28dc2cb84c90872 0x197c4d3826d057a 0x2743078bf512d2))))) (q (q (q (q (w 0x22fc4dc87891056 0xf9c1f589c11476 0x2b541548ecd0de6 0x25144dc88fb0e3a) (w 0x198c13c8f2e84db 0x21f44df80a50152 0x1a8c056826d05fa 0x7b40d089af0e3a)) (q (w 0x20fc5fa89691372 0x26344a28a3b117e 0x27046f78835139e 0x43c4b489b9020e) (w 0x59c0b4815906da 0x251451d88bf17ea 0x1f0c296898d1d52 0x2b5c1bb8def1082))) (q (q (w 0x41e05b85391382 0x28a42a985bf1da1 0x1b4048808b09f2 0x3a3c060887d113e) (w 0x56408789691372 0x28ec45f8bf502d2 0x14b44c68ea9128a 0xddc6f788410f86)) (q (w 0x2dc29c89c115ae 0x24403640c1820e 0x13242af8a3680db 0x307c1178c450ba2) (w 0x1e441641678402 0x59c44f806d10fa 0x16fc2dc8ed108fa 0x164406083eb07ce)))) (q (q (q (w 0x22fc3e18a05020e 0x37bc51d8841107e 0x5640b4894517ea 0x25a44dc8ea906ee) (w 0x14e44e08ad7021e 0x1b605b852d131a 0x824762875d02d5 0x28ec6f788bf0592)) (q (w 0x1b4296898d021e 0x14e44e08ad707f2 0x84470740c1816e 0x1d7460f816b045e) (w 0x21041648ec50f86 0x2fd451d8def117e 0x25a44dc889f0402 0x1b4296898d021e))) (q (q (w 0x14e44e08ad707f2 0x2632060c0c1016e 0x1b4087852d093a 0x30605b80c1128a) (w 0x2dfc35a85990be1 0xd8c4d38c870232 0x2b5c19588fb11f2 0x14b44c685391382)) (q (w 0x304496831f016e 0x26dc3c1410780da 0xbdc2cc8027139e 0x4643b8883507de) (w 0x1b544a88c93190e 0x2fd41c0820106c6 0x227c24e83e1128a 0x2ef45758395020e)))))) (q (q (q (q (q (w 0x1b4060892d063e 0x14e429689c1131a 0x43c3648ad7016e 0x2122036c32b1372) (w 0x294a05bc39503e2 0x1a6c67240c18422 0x59e34f8d3e820f 0x2f020d0c31f06c9)) (q (w 0x8be298813109ee 0x782036c06d12f9 0x7861f686cf14de 0x1ad430e85ed1b59) (w 0xdcc31b86dc84db 0x22401b42bd9c3e 0x226737882a806f 0x173463085651455))) (q (q (w 0x207a164c83f140a 0xb7416484a3099a 0x2d8434984e918ae 0x2414480890f138a) (w 0x20d453989cf087a 0x1812164c6b31a62 0x10f46f8865d04c6 0x234c5a842dd8c46)) (q (w 0x18d433d42ff9af2 0x1c142ff86490cba 0x10f44e2868f0d26 0x37448986b30bfa) (w 0x1a041778848861f 0x192467587048677 0xc3c48686630676 0x20d44eb89cf14e6)))) (q (q (q (w 0x16440f8867d106e 0x289c35989070bba 0x16ac48c89150442 0x298448480dd1226) (w 0x242406e8913170e 0x244c63a8f72861f 0x27c482433b81ba 0x198c62d890c867b)) (q (w 0x292464743638cba 0x2b621b2c6b9085a 0x38a414543738872 0x18b47e9824d0bd6) (w 0xe6c18d80e8870b 0x273c58183588753 0x10cc27f449d93aa 0x12be1858e74895b))) (q (q (w 0x162a265c69b0e31 0x2412267c46d08ea 0x46407c44e19412 0x2294712873719ba) (w 0x331457c8d070e52 0x20643d3880b140a 0x99c7f3881b102a 0x23fc0dc8901121e)) (q (w 0x241c03786cb07ee 0x1dc06e8909067a 0x23f227bc5ed00e6 0x242c48684f71ca6) (w 0x2414270861b0c62 0x2f3c48544e19222 0xcf448387cb14e6 0x2a3c14a890d04ce))))) (q (q (q (q (w 0x5b43f580d889ef 0x241451588191a5e 0x218410e890b1fce 0x118422f84d10856) (w 0x24344b1862709ee 0x241c06e8909052a 0x244454784e1067a 0x13cc69740d9910a)) (q (w 0x1f403d87fb120a 0x117c268842b10c2 0x24344b1862708c2 0x3640af829509ee) (w 0x241c06e89091222 0x36636c84e1067a 0x275c14585f30d09 0x3f9c40d88150efa))) (q (q (w 0x99c230845f1216 0xa5448689630c4e 0x1b64547891109ee 0x138406c83ad0aca) (w 0x374484833d120e 0x1b2c1fb88ff0372 0x13a43b040d99616 0x205c37740dd8b26)) (q (w 0x23c42641b98fd2 0x138603b8cbc87ef 0x1a942738d330e41 0xbfc187871e89ef) (w 0x320227cc909140e 0x1074649824d085e 0x13243c587d9195a 0x358c6418dd30aba)))) (q (q (q (w 0x1acc2cc81fb166a 0x10dc1c2454d8c56 0xda21c2c4e100ee 0x12a270c6190d56) (w 0x22c7c280d1087e 0x8241c887fb00fa 0x4d44428a2b027e 0x241c1d68002887f)) (q (w 0x3644898919122a 0x34400482568a9f 0x1f41048a2b087e 0x221409f87fb0116) (w 0xf7427d804a8013 0x3e4004830b04b2 0x28ac09a807d0116 0x221409f87fb0412))) (q (q (w 0x218417e8fb08013 0xfe412f82770012 0x14543aa850e8013 0x1db421b8591009a) (w 0x247b584e10e42 0x229409a83850a9e 0xd34480890f0a9a 0x202c420877d0f86)) (q (w 0x183c41a89cf106e 0x241c367883f140a 0x13e448c89150d66 0x18ac48289110cc6) (w 0x2212004c0d91226 0xdc45ba869d03b6 0x244c48c89151186 0xa8465d88ff01b2))))))) (q (q (q (q (q (q (w 0x2444331800911fe 0x36448988c30c56 0x39f2004c33d1216 0x41478c404d89a2) (w 0x246422b891481f3 0x20ca082c0d91226 0x46409a88a50b32 0x1acc4838009121a)) (q (w 0x241404f8919122a 0x361a0edc0d91226 0x243406c89131ee6 0x245435989070012) (w 0x244c482809f1232 0x153a12bc1db01b2 0x28da12cc905013e 0x17446c184cd05ba))) (q (q (w 0x24044878c9901ba 0x1acc6298009121a 0x4a221fc0d91226 0x27143ac805509d6) (w 0x13342e4846b16c2 0x172438a8129939e 0xd34480890f087e 0x24544838009121a)) (q (w 0x244c482809f1232 0x132453989cf01b2 0x242c74b8f94887f 0x164c5fe817f05ba) (w 0x243c2e685910b2e 0x2214104890d1202 0x29cc48389631ee6 0x20dc4eb8c53106a)))) (q (q (q (w 0x218448c89150d66 0x281406c891308b2 0x76c12c8105107e 0x10fc0048905013e) (w 0x3644898f7304ae 0x1f0c41a890712c6 0x281441b89d71082 0x27c4528105107e)) (q (w 0x242a0bfc009120a 0x241c48084c90dde 0x246448a855d0ac2 0x3644898905013e) (w 0xda46b5890a84af 0xb76004890d0d42 0xb2421585c508b5 0xb740bf855b0a0a))) (q (q (w 0x20d441f8a730c1e 0x28ac0828f7312c6 0x241c004890d04b2 0x241404f8919122a) (w 0x4160ed80d91226 0x281459a82571ac5 0x34c441a883f14e6 0x244c48c89150d66)) (q (w 0x241404f890701b2 0x416004890d020a 0xeb40bfc70b0bad 0x41448441db8aca) (w 0x242c5e28c5a820b 0x241c2ad84fd0d36 0x218212bc537013e 0xeb41158409017a))))) (q (q (q (q (w 0x117c26385670bc2 0x95c215845b1daa 0x170c480890f0a6e 0x21043e18591020a) (w 0x15042ad883514e6 0x10f42408919122a 0x183c482809f120e 0x244c31186d5107e)) (q (w 0x2f6004890d01b2 0x95e50382ff1221 0x41448280bd03e2 0x41412b8904817b) (w 0x3774483425783e2 0x181212cc43712c6 0x75216cc2d305b2 0xb7631185ed18c6))) (q (q (w 0x29cc6a582d917c1 0x242a16cc6d5106a 0x20ac41a8a7305ba 0x360c48782d90f12) (w 0x275c62988410f86 0x1acc31186d5106e 0x245412b80d91226 0x96405e890d12d6)) (q (w 0x2448281050b22 0x4643018c56817b 0x10f44e288330d26 0x170c18782fe84af) (w 0x241408289110a6e 0x244419d825684b3 0x20d44e78a7304b2 0x2f4004890d0da2)))) (q (q (q (w 0x24543598907020a 0x244c482809f1232 0x2e143fc40bd81b2 0x97c5b441059a62) (w 0x27142c883690e42 0x20d408c89cf14e6 0x188c698843d020a 0x1ab43528009121a)) (q (w 0x2454359890709ce 0x241405e84ef1232 0x1c0a05ec0d91226 0x95e2b085cd0906) (w 0x1894419895b16c1 0x2f447f8009121a 0x115c41a86b30b32 0x244c2848919122a))) (q (q (w 0x46477d425981b2 0x156c7b988330592 0x2f447f8009121a 0x142448c89150d66) (w 0x241a164c0d91226 0x244212cc259067a 0x23fc46185911952 0x229448382c9017a)) (q (w 0xb66442833d04b2 0x245416ec09f1231 0x244c16c8565120a 0xdc461542d981b2) (w 0x10fe2c880bd11fe 0x96445282d90ba2 0x4a216cc83f140a 0x271441984a309d2)))))) (q (q (q (q (q (w 0xd34480890f0b9a 0x20d453989cf04b2 0x2434311883f140a 0x1acc48382d90012) (w 0x244c19e8919122a 0x964452843f01b2 0xcf416489068253 0x4a616c81290b8e)) (q (w 0x364489833d1231 0x24543598d3084b3 0x24486812904b2 0xbfa004c0d91226) (w 0x8b44828129940e 0x2448480bd11fe 0x35c428240099222 0x1c14515855b0c92))) (q (q (w 0x19641ca80031512 0x115c41b89d70d66 0x27c48380d91226 0x3b6434d86a50dca) (w 0x24146de884f0e36 0x115c420877d0922 0x36447e89091226 0x2c0442140038012)) (q (w 0x30a45c48e3b07e2 0x229409285991f86 0x3f9c48683850006 0x241c485891106c6) (w 0x2414480890f013e 0x202c420877d0d66 0x20d453989cf106e 0x244c22b883f0c1e)))) (q (q (q (w 0x2406c88fd1212 0x2e245808ecc8007 0x314a05ec6b31f86 0x210c3ec82598aba) (w 0x1bc735837306ca 0x1cbc05e811902d6 0x1df43598e3b0e52 0x20dc4eb880b1082)) (q (w 0x20fc3078835139e 0xd9205ec26508ae 0x3a140b58e2500de 0x13ac3e942c98232) (w 0x186474b84371086 0xf9c38e86a30dca 0x2f42c882c906b2 0x1e9c3e1825f055e))) (q (q (w 0x20dc405838513ae 0x20fc30788410efa 0x1e4205ec6b308ae 0xfac34886951d2e) (w 0xb241ae835b07ce 0xabe35985970b26 0xa3423582591959 0x1cbc037837306ca)) (q (w 0x4640938bed02d6 0x2f466282af1852 0x22141c282091456 0x3f9c1b1854f121a) (w 0x1df43598901121e 0x29cc41b89d71016 0x22941bf883f0c1e 0x241404f89071d02))))) (q (q (q (q (w 0x20d44e788410f4e 0x242400188ff08ae 0x2447e80d91226 0x244a001c9111216) (w 0xa04fc0d905ba 0x241404f89150c5e 0x70a001c0d91226 0x3b4c368409f8306)) (q (w 0x76e10081da817b 0x4a648281290005 0x245448c8c9f0915 0x884452833b13be) (w 0x244c0948215061e 0x170c00488fd01b2 0x4a2004c8ff0006 0x170c00483f914c2))) (q (q (w 0x15ec12940038006 0xe00189108013 0x2d32032c4bd00c9 0x313206cc37711b6) (w 0x4a613087a70efa 0x2e9a129c5af16dd 0x16bc783425986ee 0x96612c8002855f)) (q (w 0x2c52164c3b31a59 0xb661b884151426 0xb762b585a50ecd 0x257217fcadd0005) (w 0x21415c430f9b12 0x1934158824705f2 0xf2c00142b19016 0x16942d789868573)))) (q (q (q (w 0x15ac269898685f3 0xcee6bc85e30bce 0x2ba219ec5290d8d 0x484079436395c6) (w 0xe1607480310236 0x3aa21fc04712e1 0xa9c3eb84f10712 0x2a405380a51342)) (q (w 0xa9a075c8e303ce 0x268406b8389871a 0x238c05481e5014e 0x268206bc091011e) (w 0xe361c881e58b7e 0x3ac06b848183d6 0x82c047808b037a 0x268206bc0910366))) (q (q (w 0x3ae2b981b5168e 0x19bc17680c30989 0x1f5c00f806900ce 0x82c05380eb160e) (w 0x61c048808b01ae 0x82c07581c503da 0x30e05380d70122 0x30a075c5731631)) (q (w 0x7aa061c091071a 0xa9c0c281b38b7e 0x2a404788e30186 0x82c06b80eb1342) (w 0x82c24040c38122 0x1f5c05281b10122 0x25c404580c30202 0x35e08089708187)))))))) (q (q (q (q (q (q (q (w 0x25c2080c58512e1 0x7920d8c9a10722 0x2a40d841b58a96 0x40410581b503d6) (w 0x30c10580df0386 0x4044d040df8306 0x79c05481e90a96 0x70a080c20b0306)) (q (w 0x82c06f810101ae 0x307206bc1830186 0x15dc25640df8b76 0x6c609d8baa8203) (w 0x1b240ab814f0b9d 0x6f618e8548836b 0x79618f836d1155 0x1a845d482e91b4d))) (q (q (w 0x1c3c37181390d36 0xc761be8ad10dbe 0xe366ad80fb0fc1 0x2a92240c5b50359) (w 0x25e2245ccc90f2e 0x15ec2f14491808e 0x215c27f4227844e 0x2a25ec55b0e02)) (q (w 0x364c59744c58b6a 0x301c1a044e18d92 0xd061e58a231406 0x26fa1e5c491137d) (w 0xa248c49108ae 0xc6434c436b86d6 0x13ee2d58be689f3 0xa2a0c63b0e7d)))) (q (q (q (w 0x1741b3447788ee 0x3124001405d80be 0x15365ba82a08a93 0xa2a7c6350f3d) (w 0xef45c645539886 0xc0e106830319be 0x223a2b1c2551a2d 0x34ec6bd45678aca)) (q (w 0x374c2b4458b881e 0xd3e1a789828b93 0x26022e7c7e512fd 0x304c3ff443f887e) (w 0x16e41a145dd8ba2 0x179e3488d1c8687 0x12f2062c0c51335 0x202c6028db901da))) (q (q (w 0x136c2f444bd8496 0x17ce2c087128be3 0x17fe373859313b5 0xcc2301c3ab0f11) (w 0x29644ff45e78bce 0xdd478f46058496 0x2c2230ac6c10b86 0x18ee30286378ab6)) (q (w 0x1856494861512f1 0x226c2b28d550eb5 0x25045bf81fb15be 0x2b4c03682bd0d72) (w 0x4d44c488bb0b32 0x209c4e58119027a 0x268c47988cd071a 0xc7c1b786c3132e))))) (q (q (q (q (w 0x19961bc8978871b 0x25e447986c10579 0xbdc1788bac857b 0x1ffc337cc830812) (w 0x381c56d863b0f76 0x22ec2cc81fb0466 0xaf44a083a71666 0x26c44b089971346)) (q (w 0x24a430a838d0006 0x19ba15ec665137e 0x2872337c59903f6 0x21e433788bb0a72) (w 0x296450287bb164a 0x25041d3832f0f36 0x19ee4df89b112c2 0x1af433d8e070639))) (q (q (w 0xc4c33289a30496 0xc4cb82bd12f2 0xaf64948615071a 0xdd415e8ce91311) (w 0x65c0e042bd9252 0xaf62d182bc832f 0x363a18ecadf038d 0x444606438d99ea)) (q (w 0xb2c32d4615911e 0x196e2cb81da8597 0x199618a824b189d 0x5b407c807b084d) (w 0x1a2e2c98faa8cfb 0x3a234cc68d0e0d 0x14ac27e469f9d9a 0x330a355c6c109de)))) (q (q (q (w 0x33d425646c7871a 0xf9c1d444ad8032 0x35cc3fe8d628753 0x1b76790816e8db3) (w 0x1c2e09283ed01d1 0x1f82387c11901d1 0x2ce44b747158276 0x381c22e47339b8e)) (q (w 0x1ccc318845d92f2 0xd640de835c8c63 0x3cca0dec34d000e 0xb5a2a1c53b0a86) (w 0xa544a042d78cd6 0x16cc45d47378a76 0x8542a189b28e7f 0x1cdc1f6873f1176))) (q (q (w 0x14ec65c829505ae 0xa544cb474b857a 0x1d5429c896e8eab 0x1d2e318874b0eab) (w 0x155a3acc3151705 0x155e1ca83a51e46 0x7c41158bc70801 0x15e45cf85e88ebb)) (q (w 0x17a43dd875c8ed3 0x155c1978f5d14b2 0x26cc35e824b0afa 0x3c6c3768fe31346) (w 0x1afc4f78337062a 0xcde29d82bd0dee 0x16ac39f859f1311 0x27543dd875d0bc6)))))) (q (q (q (q (q (w 0x268c7e0879314b2 0x155e29d82bd052a 0x12c633584b10301 0x12c44d9856b12f1) (w 0x2622258cf330a86 0x12c42d585b3175e 0x1d74559835904be 0x1e4c52c89d50f76)) (q (w 0xd342ab89a31f82 0x31414a83a7062a 0x14ec15e874b066e 0x1c5441743378eaa) (w 0xdec0078f1e8963 0x14ec19b80030d86 0x18c43aa87370eaa 0x3f40d88422801f))) (q (q (w 0x13bc11a86ab1b22 0x4a45748f02866f 0xd3400387a70e7a 0xa2a1c24b062a) (w 0x4c441744e189c2 0x28e449944b18962 0x17c7bf45579282 0x167e2a1888e8afb)) (q (w 0x155c703837d0521 0x2dec5f589788523 0xa462ab829106fa 0x268a2abc2111741) (w 0x18c64b88539052a 0x93a361cd970005 0x93e29c837b198e 0xc5438ac24b1589)))) (q (q (q (w 0x1cfe2d189888e6f 0x21e23a5c2091135 0x1d2c1d685650f82 0x2f7c4bc474b8422) (w 0x21a409686ad0fc2 0x1d2c0ba816f1aa6 0x19ec4bc474b8006 0x1d2c33dc3150496)) (q (w 0xa441fc800f057a 0x18c439f86b90dee 0x353c66386dc8e97 0x381c3a546dd8422) (w 0x1d2c33d8a348e97 0xa441fc800f057a 0x1cfc31886b90dee 0x19ec36089788cf7))) (q (q (w 0x1ae45578d1c8cf7 0x19ac2df87208e97 0x196c66e475593ea 0x10ac27f87551136) (w 0x1b9434686e7157e 0x203435c834d000e 0x21543cd8a050f32 0x3f0452c87bb0e7a)) (q (w 0x3b341ac465b874e 0x385408c878b0eab 0x13fc2aa842b0cfa 0x226c2ad855d0a02) (w 0x193432d8a9d0e0e 0x1c56d874b0c96 0x26c418a86b9069a 0x1f443c989d50496))))) (q (q (q (q (w 0x1cf442a8799101a 0x1eec59288790422 0x25e41d38fc114b2 0xbbc04080c68aab) (w 0x8042b2891b066a 0x4246f6889b014a 0x1b042aa80ed02be 0xfe406d8e0712f2)) (q (w 0x1cfc12583150d72 0x1eec59288790422 0xaf43188fc114b2 0xdec00183a7001e) (w 0x1fda19ac2910cf6 0x22ec5d783ed03f6 0x8741274555869a 0x134444d887912f2))) (q (q (w 0xc1f686d90bf6 0x3c19a85551176 0x168c15e873f0522 0x93c05d8978849f) (w 0x379c12743359176 0x7ec4d187370006 0x3c15e833507da 0x381414a400f8522)) (q (w 0x3e007824f0a12 0x3e0078295137d 0x25e2127c275169d 0x2fea13ac00f13de) (w 0x2cbc19b80e10ae2 0xfe406d827509de 0x38600786bf0522 0x25e427781b11bd9)))) (q (q (q (w 0x386070800f13de 0x27bc4bc83791311 0x2242007c0e1001e 0x168c70340e18b0e) (w 0x29c0f5400f801e 0xe4c56f88a283d7 0x3fe07f818303d6 0x7ac0e0808f0725)) (q (w 0xa4600c8c2684eb 0x2b7c1e983c1049d 0xafc04d424f803a 0x17c204dc0cf0192) (w 0x19ac5514225844a 0x6f64ea81bc852b 0xa15ec437172d 0x159444d42bf95de))) (q (q (w 0xcde2688878866b 0x3dea148c01f0521 0x21543a545559722 0xcbc3cc873d101a) (w 0x1fda2d1c3a70d76 0x15fc11245f187da 0x18c62578d14844b 0xa1e4c3c90005)) (q (w 0x1bcc1eb465b9c02 0x16642a3467b8d4a 0x36aa33ec56503ea 0x1b944e446d9826e) (w 0xa39bc7190d02 0x16fc7c1473f91a2 0x1a6c35285028ebb 0x1dc634d88e88edb))))))) (q (q (q (q (q (q (w 0xa3c8c7b30005 0x1aec39a4797822a 0x3762ae80dc8e6b 0x3c623d4c5971911) (w 0x16d440747b38422 0xc8c00147d388ea 0x3e447ad83308647 0x1f96202840905aa)) (q (w 0x1fde373855d13b1 0x2b1a08ac1150639 0xe9447a82010d22 0x434080431d8d76) (w 0x11c4ba41018a6e 0x11c7d347f99372 0x25cc7f584688ff7 0x11a64b8895f0ff6))) (q (q (w 0xa406c12519b1 0x4644f1437786ee 0x34741558ee2901f 0xe8c35b8d8d0812) (w 0xe8e2ad82188557 0xa40bcda50841 0x11ea40fc3b3127e 0xf4c001482791da)) (q (w 0x95612a800287a7 0xa1bdc37b0005 0xd2c0014347868e 0x20b64e580028697) (w 0xa1a2c3450005 0xeec001436f86de 0xf1e1e380028777 0xa087c10f0005)))) (q (q (q (w 0x44400143498692 0x3ee07d80028223 0xa081c1030005 0x1b24001410b8216) (w 0xdb61b680028d93 0xf6a18fc31f0005 0xce400143db8656 0xc8619080028673)) (q (w 0xdfa1e0c3c10005 0xcac1ef437f8656 0xcfe19f800287bf 0xa417ca7f0005) (w 0x2b7c001484d95c2 0x21865f9800290af 0xa434cb8b0005 0x2e6c00148859662))) (q (q (w 0x229657580029147 0xa461caa70005 0xcac1f148d197a2 0x234e60b800287c7) (w 0xa471ca010005 0x238400148e9986e 0x23ee501800291c3 0xa47cc8f90005)) (q (w 0x2d3400148fd99da 0x2406601800291ff 0xa482cba70005 0x63c00149079b26) (w 0x24266f38002831f 0xa1ffc3ff0005 0x255c00148ab9156 0x119623280029217))))) (q (q (q (q (w 0xa303c6070005 0x331c001490d99aa 0x24465288002921f 0xa08bc1170005) (w 0xcac3f940a38146 0x244e52e80028fe7 0xa48aca570005 0x3b0400149199d42)) (q (w 0x24fe76e80029237 0xa1c9c3930005 0x3c5400149579d96 0x257e7b6800292b7) (w 0xa071c32b01c5 0x344c00149639862 0x8fe11f80029343 0xa1a8c3510005))) (q (q (w 0xcac1ee49c9977a 0xf561ea800287bb 0xa4e5cd770005 0x14c00149db950a) (w 0xcae19583fc80a7 0xa1fec8810005 0x68400148819502 0x1b603680028343)) (q (w 0xa083c1070005 0x6ec001416782ce 0x7960f280028377 0xa06cc0d90005) (w 0x6d400145638ac6 0x185630a8002836b 0xa4efcc6d0005 0x377c00143418682)))) (q (q (q (w 0x27c65a2800293df 0xa36ec6dd0005 0x9d400140ff81fe 0x93e127800284eb) (w 0x25ea001c1150005 0x14c43e9411585d6 0x17c609285f093f7 0x4ac1f883f30f0d)) (q (w 0x4ae008872f0eae 0x11861468e2708c1 0x8b429b82f90675 0x14dc6bc42f992da) (w 0x262417c833b845a 0xd2217cc97f12da 0x64a1e0c3210782 0x102c17645518aa2))) (q (q (w 0x2af2151c2a307c2 0xe6c30142ed8a6e 0x102e2de8e5087c3 0x7ae13a81eb10ad) (w 0x9d64218f650e5d 0x180e344868f0eb5 0x1aec52c89d70bcd 0x83e1078da48bcf)) (q (w 0x19244f581d90ad9 0x27bc4bd89711caa 0x312a344c97b0a76 0x20d43d3875794e6) (w 0x8a412c49ff9082 0x280e18a8f309403 0x2ad44358a011962 0x20fc2b3873d140a)))))) (q (q (q (q (q (w 0x235c6f785471082 0xb541c08c408a8f 0xa9c3d18e311caa 0x19a44ef897105c6) (w 0x2bec32989730cba 0x25e446b897d1432 0x291c7e042e388fa 0xe544b88def0703)) (q (w 0x21ac4478a011962 0x235c2a381f903ea 0x16ec4b7842105c6 0x16442d58cd30b6a) (w 0xb8e4bc88d717ce 0x151e37985b50e31 0x1d94109859f1209 0x309440d897511ae))) (q (q (w 0x189c4b885ed087a 0x3c4b98233123a 0x2bfc28b459f92da 0x19dc7994517887a) (w 0x1c644b7873314c6 0x49428b85910b32 0x1e9c3f5859f115e 0x3094133881b1032)) (q (w 0x25b4119843d123a 0x25c42f6862707f2 0x3c2228bc00f12e6 0x1a74447859f8766) (w 0x2174371897d1e7a 0x235c1be89090a66 0x19de4b8800f12e6 0x27fa371c13d0145)))) (q (q (q (w 0x3bb475d471984ce 0x27c2399c83514e6 0x65c0e3476586ee 0x217614f83cd032f) (w 0x2416132812106b5 0x16ac23d848f0ecd 0x149c09b8d2088f7 0x1ebc410438f871e)) (q (w 0x3a21dcc6510772 0x2632074c315074a 0x3861d383a501c2 0x7fa247c4890c9d) (w 0x7fc44846518c5e 0x1d9e49a821f14ca 0x174426685950f15 0xdec43445958bae))) (q (q (w 0x71c2c0898d074e 0x88401c803b072a 0xee086896c8073 0x24d4532837d02ea) (w 0x25b22c0c53b0b86 0x8545e187af9ca6 0x277e29d817502e2 0xe9c44885f31319)) (q (w 0x19247e08395074a 0x247c2f9ce550986 0x260c4ef837506f6 0xec4c08581001e) (w 0x160659f8a208077 0x22424efcbeb12d9 0x130c5568039074a 0x24d448f8e0d0d7a))))) (q (q (q (q (w 0x277c1be837506f6 0x3c4c1803b1302 0x247c5da82968073 0xe400789830be6) (w 0x160201cc98b1302 0x262c01c803b86f6 0xdf45a5896c8073 0xe64c58039126a)) (q (w 0x2a1a14bc4f31985 0x196c4b64581874e 0xdd47028a1e8be7 0x130c5b549f19316) (w 0x3c4c186ed1302 0x27c448f87631316 0x1ebe3d7898a93e3 0x29cc55983e70e55))) (q (q (w 0x3f04326879313aa 0x1ebc48f82671caa 0x262c00789831302 0x17cc4f8898d074e) (w 0xdf44ef45f39316 0x17ce4c585f3126a 0x123a3d7c3231619 0xa4c7318cc10496)) (q (w 0x20dc4eb88410e7a 0x1b3c1c08980891f 0x261c1ca8b3b0c36 0x34ec33185b90826) (w 0x1adc6de88db18ea 0x29cc22989808703 0x1b3c42088350efa 0xe044c189df8c4a)))) (q (q (q (w 0x84c12c85f30d6e 0x153416c438191b6 0x84c1c0891f06e2 0x87c58b438191b6) (w 0x28642c8861b03e2 0x236c63a82a10a9a 0x27c61b882f90be6 0x190c3b3c7671319)) (q (w 0x21b42f9898911b6 0x15024ffc9350452 0x18944ff454186e2 0x27c42a089830be6) (w 0xb6446d89351312 0x262449a88db13e2 0x277e35b89de85b3 0x210439e8e0d065d))) (q (q (w 0x29f44c349f1872a 0x1b3c30d8c691676 0x1c6c20986f313e2 0x277c4c18d3b0cc6) (w 0x96418a86b711b6 0x277e2f9891f11b6 0x1c6c4c686e51519 0x1b3c41b89d71432)) (q (w 0x1d9a4f8c6630d6e 0x29942f989f101b2 0x8a4436821f1122 0x103a3b3c93513be) (w 0x27c646d8cbb06ee 0x1c1c34282d11c35 0x19744f8839505fe 0x29cc1d08bbf0956))))))))) (q (q (q (q (q (q (q (q (w 0x26ec41b883513ae 0x260452785651c9a 0x236c4c280d9131a 0x36613385f31296) (w 0x14412282490255 0x2bf448283f30236 0x21043d3873d1c62 0x36435b83150d9e)) (q (w 0x26143b3898304ce 0x29941c088b11296 0x24d44ef821f1122 0x1b2c78585f3123e) (w 0x3664c482d90be6 0xb6644383b31259 0xe061b881af1255 0x1d9e1d985650e69))) (q (q (w 0xa4627984f10521 0xcb2278c6b30e05 0x1d7c52c81a3005e 0x68e1ca881e805f) (w 0x1d7e1e982550691 0x329240fc4d11ce1 0x33f246dc6070116 0x1adc224494b8b0a)) (q (w 0xfb409280e88893 0x26ee2988d429307 0x14bc5aa84f508a1 0x277e266845a89eb) (w 0x3e220b1c16312a1 0x1a9428f85df1a4e 0x3c23a84f48bbf 0x2acc02a89e689eb)))) (q (q (q (w 0x25745238a2e80ab 0x27fe1fc80d893e3 0x2692503cd6f1315 0x1a2408a4a098c5a) (w 0xfe406c83790d13 0x11a44b64a138b96 0x11a67ef8a131192 0x25e2464c6330db5)) (q (w 0x14dc3b44a1388d2 0x11a6234822d1426 0xd3400382750f0d 0x1c4460a893084eb) (w 0xb363628579059a 0xe41bc868912f1 0x3f9c3fd834e8073 0x1ad4369883514e6))) (q (q (w 0x15e601c862f087e 0x1a261f583e704e9 0x21b22bcc57912d9 0x1da617e89891fca) (w 0x14dc7dc80b70599 0x15e402387691312 0x18bc773843f0d6a 0x28a01cc4690072)) (q (w 0x43c02284ff118e 0x7cc4c1404583ca 0x19c43f98710816f 0xfc44f442cd8dda) (w 0x15e63598d9c887f 0xeda2cac2ad0b29 0x1584338cbad055a 0x1da665682f10b2a))))) (q (q (q (q (w 0x25f20a0c1830281 0x18b431d47f38ace 0x11b423a858c9263 0x11a47ac891e88eb) (w 0x260e01c891e8b1b 0x5fa509c2111f05 0x20dc4eb88410f86 0x163a0bfc83f140a)) (q (w 0x20bc08382b916fa 0x2f7c02489071a06 0x1b241bb8cc30026 0x124c277852d021e) (w 0x28764ff84651146 0xf241dd8551031d 0x1b2411f89070846 0x14b436c88a308ca))) (q (q (w 0x5c22a8c10f06ee 0x43c1bb813b0e8a 0x23fc1a046d98a5a 0x28744b743419466) (w 0xf40838b568e8b 0x1d14116853102ea 0x241e4ff83770216 0x96463a82830fe1)) (q (w 0x8b448687e10b56 0xd12486c53106ee 0x25ba50fca330572 0x241c4ff8a1d121a) (w 0xae46ea88fa920f 0x16ac6e0490d9466 0x8b4298813b02e6 0x27fc483874506ee)))) (q (q (q (w 0x175c27787f28e8b 0x198c43949079542 0x16443c3873704d6 0x165462885d10742) (w 0x21d442d8d5110b2 0x241c26384d110f2 0x275c42087a70dee 0x281441a8a73106e)) (q (w 0xbbc35986cf107e 0x84c114814f02ca 0x1bc00d81f1043e 0x1c1c1ca841682cb) (w 0xb4c16a83570d22 0x226a135c2ef06ee 0x34d2169c88304b2 0x23741fc82d30742))) (q (q (w 0x9ac3598c510dee 0x5944eb88410f4e 0x59635986cf106e 0x5942ad84650fe5) (w 0xbbc1bb869d0dee 0x9ae14188e682cb 0x5963a2816513fd 0xacc421824d12e1)) (q (w 0x159c38386850dd2 0xd441ca83c91866 0x5406980fb0aa2 0x20dc4eb86f70036) (w 0x3ee12186b30d9e 0xb8a169c5510fb5 0x21a401f83c71146 0x3ec16943a186ee)))))) (q (q (q (q (q (w 0x1df414683a101f7 0x1acc36b86cf1082 0x5840b342d380de 0x17442c88dc10a4e) (w 0xd421d0c0610276 0xe8220bca550792 0x1b6403d85671aea 0x20fc502837705a6)) (q (w 0x1b5c12184170d9e 0x317a169c06f0d66 0xbfc12c85bd1ab2 0x5c0858869020e) (w 0xe8609b821306ee 0x4dc1bb81671921 0x16540b0840a8b2b 0x5861d0807f00c2))) (q (q (w 0xe840b0807b01f5 0x1b5c146824305a6 0x1b3c420877d02ca 0x1bc359874513fe) (w 0x154448e40fb8c5e 0x218c0ff888682c3 0x58401e807d082e 0x4f443041618c5e)) (q (w 0x24720b0c16102cb 0x4ec36c805f0342 0x27fc07d837702c2 0xf1c2b1405f8e8a) (w 0x58612c897881f7 0x235c0ff886b0452 0x686087862f1456 0x1d12146c8611239)))) (q (q (q (w 0x1b6414641a18342 0x59448e428d8276 0x124083871c85a7 0x228c1bb828d0aa2) (w 0x13bc41783d70a96 0xb4c36484650a5a 0x32a146c6f70b86 0x119429684ef105e)) (q (w 0x32e37b85c30d92 0x8a4169cce31931 0xb8a1d0c6b303e2 0x4c409d87db01f6) (w 0x18bc1bb83a102d6 0x156c48c87f281f7 0x1bdc14680cb01f6 0x1d144ff805f0342))) (q (q (w 0x14b436c84e080bf 0x26ca065c377021e 0x24341e884750902 0xf0c06588ff11f6) (w 0xddc02f806d0572 0x17e3a285c313fe 0x154207dc62905a5 0x4ec4b341a18db2)) (q (w 0x2f9c4de428d8262 0xb4e48488f7078e 0x68648481a112f5 0x5c401e81671791) (w 0x6a21e1c10b0026 0x1f40a7810704b2 0x53e0858377007a 0x41c38d86691379))))) (q (q (q (q (w 0x1abc38b82a28353 0xcfc19c827d0bde 0x5d411480b30352 0x42c1e1851b029e) (w 0x16f42dd81a10026 0xbfc0b2837705a6 0x23dc1e383c90572 0x19ec4bd40b39212)) (q (w 0xf242e1871b0d36 0xbfc059866d0572 0x42e085890911ee 0x11bc5d586a50e35) (w 0x64c0c7810b051a 0xf242de85b501be 0xbfc059866d0776 0x19b438f890911ee))) (q (q (w 0x242447b82ff0166 0x42e296897a8167 0x27fc48487450166 0x8a472c40b380be) (w 0x2cc065897a829f 0x17e4ff805f1212 0x2d243038d5d0725 0x1a6c35383448167)) (q (w 0x8ec10f81608197 0x5961bb89c906a2 0x96450081f101f5 0x1fcc4b8823b12f2) (w 0xd4448a816512de 0xd143588a1f1392 0x2e7420740fb86ee 0x18cc15f4165854e)))) (q (q (q (w 0x27244bd418f801e 0x138a0c9c3770d86 0x26f20d0cfa50966 0xd4411d83771fb6) (w 0x145a0d4c1930642 0x6a436f818f0a72 0x17c28481930d42 0x3f6a0c7c3770196)) (q (w 0x63c07d83770642 0x22ea0c9c3510476 0x6a64cb889b0cfa 0xddc13ec0cb0e35) (w 0x85c15d83108547 0xd4411d837700a6 0x64c0c780fb0642 0x166445740538546))) (q (q (w 0x87c0d4421792de 0x592151c40d00da 0xd4411d83770196 0x3ee0c780fb0642) (w 0x3ec15d83410545 0x8ec48a837700be 0x14c0c9818f06a2 0x5d401e87e080a7)) (q (w 0x843b240fb9aa6 0x354c02f8509028e 0x596116837702de 0x59436e830d0829) (w 0x1d920b2c22d06ee 0x8b40b2853711ae 0x8b446b816082cb 0x6ec6a9807e831f))))))) (q (q (q (q (q (q (w 0x8b41bb8d030a6e 0x2b920b2c165031e 0x19a46cd8fa50342 0x17c28482ff1402) (w 0x59402982b9078e 0x235a0c7c3771482 0x337c0c74193847e 0x63e0c980530776)) (q (w 0xae403683c90351 0x14c0c783771482 0x196c4de805f02ca 0x21e20d0c18f12f2) (w 0xf244cb889b0ca2 0x14c0b282b900da 0xc1c0c7865b137a 0x14c0c981a10776))) (q (q (w 0x25ea0b2c18f12f2 0x6860b2818f8466 0x3bf44bc83a104b1 0xddc0c982ff16fe) (w 0x1b42b38165063e 0x68402983c90572 0x1b945dd41a192de 0x20dc4eb831f0e0e)) (q (w 0xe5419a86b30d9a 0x2d8c15c806d0792 0x68411f82ff16fe 0x59418f837700a6) (w 0xc7c75e41a9932e 0xba43cf41bb82ca 0x1b2c1e386350376 0x2dfc1dd8cdf0572)))) (q (q (q (w 0x14c0d0823f05fe 0x5940d4831f06ee 0x6ee32d81a08353 0x26f466f86690a9d) (w 0x6ec1dd83c70572 0x68411f82ff16fe 0x59418f837700a6 0x6d468140538352)) (q (w 0x4bc09c87e106ee 0x594116819308ee 0xddc29b816f00a6 0x11dc4bc8053045a) (w 0x594029822d0326 0x28c470b805e80a7 0x43c1ff89db123a 0x43c4b8416580a6))) (q (q (w 0x5820b2c16500a6 0x59459f86df02ba 0xa0c029810f06ee 0x58618f88cc82bb) (w 0x28d40c9822d04b1 0x2804435416580a6 0x1b40b2896f03fe 0x64c515862f0ff6)) (q (w 0x5744b9805f022a 0x14e0298a35021e 0x25f20aec2670ef5 0x5961be8dd71812) (w 0x64e1be8beb12f9 0x17ca0d0cb5d0e19 0x64c365816506f2 0x121c2a183b88327))))) (q (q (q (q (w 0x29e440d8383056a 0x3f9c7848a151caa 0x24744b8861f087a 0x64c4ba81150466) (w 0x14c1fc81650be6 0x1e3c13a41658d96 0x1e41cf877d0252 0x3c2440d811f00ee)) (q (w 0xc547f38c9d1026 0x193412582670c3e 0x19dc2f941939caa 0x6a6119891d0d96) (w 0x59402983f90325 0x2474365811512ea 0x25c44bc81a90466 0x221c784889482cb))) (q (q (w 0x1fbc78487d68327 0x2484784898e8353 0x92c5488a0a8377 0x96608482ec8477) (w 0x5961be8beb02c9 0x9d61d985650d09 0x7fc4948cff1259 0x3824490888710c6)) (q (w 0x372c00f8e8b1256 0x4ec0b284c51bb6 0x53c116826b1a16 0x342c09d8e5702e6) (w 0x342a151ce3f04d6 0xa8a15dc7ef094e 0xa8e71f82bb0362 0xafe4d3824b13e1)))) (q (q (q (w 0x2894169cab510b1 0x252441f83b3140a 0xafe02982bf0d9e 0x264476383b30375) (w 0xd345b182bf1336 0x27020ddc22d00a6 0x26b4174c9a50b3e 0x370c2c881bb113a)) (q (w 0xa8c0b286b10d8a 0x53c72b81b100a6 0x4ec0b880ed02e6 0x14c78489a485db) (w 0x14c1d98165135a 0xa8c0d88e57113a 0x10d2183c13b02ca 0x12544f6431188e2))) (q (q (w 0x1ed427e8311003e 0xbb425c83071382 0x148409d8d6902ca 0x27b415f43078276) (w 0x13142dd801f092a 0x395c0d882a316c6 0x5c40768173029e 0x14c18386b70276)) (q (w 0x370c2c882ed09fa 0x164435b81ba857f 0x5c40768e5700a6 0x6c409d8173029e) (w 0x2f647c389ec829f 0x53c26285bb132a 0x53e09d8173045a 0x156c5b186b71a35)))))) (q (q (q (q (q (w 0x6c42c8814f057e 0xbb409d817303e2 0x148402982a3060e 0x92c4c7414f8276) (w 0x33646428e8482e3 0x6ee1a6800704ce 0x237c151cd3b0825 0x224c53381bb1322)) (q (w 0x24dc02883950f06 0x28bc0948aad1cc6 0x264c1a680071022 0x2ba43be862f0d6e) (w 0x210439e8cc90f4e 0x5c60b8831514b6 0xe541d98ec70825 0x296c420873d1f82))) (q (q (w 0x248402f800f1332 0x17c3538e2080bf 0x28644cd85090e36 0x237c3318d3b131e) (w 0x6ee0928c2880bf 0x20d40dd83711241 0x97c165840f0da6 0x12cc4598b970d02)) (q (w 0x34ec2368dbd0972 0x173c4cd86b311be 0x25fc3318c750b22 0x3c4cc8f4100be) (w 0xb2e1b88a40857f 0xb2c490817100a5 0x237c69d82bf0b82 0x1bcc63a85cf1336)))) (q (q (q (w 0x17c4bf86630e36 0x1d2a02fc00f1332 0xdc472741718496 0xb2e2988826857f) (w 0xbb62a58583130d 0x22da06ac03101a9 0x1f40634307910a 0x4bc17388ad0116)) (q (w 0x20b458a83610272 0xdb4442831f10ae 0xc444e488ae8623 0x221442d836d063e) (w 0xc4606d834d12ae 0xc862df8cf503bd 0x8040fd82030621 0x65a188c3f903e2))) (q (q (w 0xa7c1e9808f1bd6 0xcd629b88ae832f 0x4bc4568339921e 0x22cc42d80a30272) (w 0xc440f881fd03e6 0x22ca19fc36d110a 0xbf460c4335866a 0x5d442d88bd00de)) (q (w 0x97c19a890f1342 0x22d431086b906c2 0x4e4097806d115a 0x21fc051891314aa) (w 0xdb4442831f060e 0x231c27685f4860f 0xcd60978139004a 0xcd448781b510d5))))) (q (q (q (q (w 0xd061b68a2b02ea 0xc4418381f717a6 0xcfc0f883f901b6 0x35b44b84345827a) (w 0x1acc698883514e6 0x14dc1b6831f12e6 0x244c036834512f6 0xd0429b853b111e)) (q (w 0xc1c0fb83f901b6 0xd160f88311067e 0x2c541b088031c6d 0x21bc3fa808b00fa) (w 0x4e409783451126 0xc1c0fb836d063e 0x28c0f88311067e 0xc462c88cf6860f))) (q (q (w 0x2d219fc8fd0c29 0x24040e082a70bb2 0x215c1a580fb0082 0x29545bf87e112b6) (w 0xc7c479836d119a 0x9f205ac30703e2 0x73c52a8b7f10ae 0x198c2fe831f06da)) (q (w 0x4bc18383f9016a 0x223c29b8340816b 0x2d40f881f303ee 0x7f419c885a81f7) (w 0x7de0f88957115a 0x4bc0fb81cf01f5 0xd3405a836d119a 0xc1c2fe83f9063e)))) (q (q (q (w 0x30b438e40b5826a 0x23e40658901099e 0x244c52a8b7f10ae 0xc7c442836d039e) (w 0xc1c2fe81f107f2 0x21fa07dc0b5027a 0x224a0e7c20103f6 0x22140e78e9f03e6)) (q (w 0x28c07d80b5069a 0x3ee4a988ea816b 0x7de48f80471239 0x7f62da85bb1365) (w 0x342c28180ed13e1 0x92c3ed86c50a5a 0x108c2138f4b0fc6 0x108a13ec7d70c56))) (q (q (w 0x124c2468fe901b6 0xae219cc7db086a 0x10ac60a839510be 0xd0668887f68573) (w 0x1f7c0e381a30049 0x3b440282b90452 0x397470c8f39072a 0x20dc41f873d0c1e)) (q (w 0x124c24b86d31082 0xc544b384351e86 0x14b415d81650d7a 0x10ac3f180db047e) (w 0x1f5c19c87f50846 0x252c40241a38fb6 0x20fc30784351e72 0x9410f8867072a)))))))) (q (q (q (q (q (q (w 0x1b4c41b885f0766 0x18ac35e83390fea 0x1f7c11f842b0fae 0x68c0b28967008e) (w 0x68e21180db0fb6 0x90411fc3790fc5 0x9f4120c7df0fb6 0x14c0b289670fbe)) (q (w 0x348c0a6852284fb 0x53452d8966829b 0x1af41988a59106e 0xc5407683a50fae) (w 0x2db46858b2f004a 0x109c21281a30a5a 0x1f743ef86c50482 0x5363ef823f04fa))) (q (q (w 0x272c3f1804712cd 0x1f7c0d1814d1146 0x32420a6c241084e 0x534210423f826e) (w 0x904239846f08f2 0x9060108240829b 0xcaa0b0c36d02c1 0x87407c427d8c7e)) (q (w 0xae610e8d6481f3 0x6d215dc1130959 0x1aec731415582aa 0xcae298847a836b) (w 0x3a5a111c2230601 0x3df46af43018d72 0xd1647984b08673 0x399a1a8c0170c61)))) (q (q (q (w 0xe9c4b143778c72 0x21e364808686f3 0x32aa1bec6271f8d 0x8407f43838c72) (w 0xe861d385e681ff 0xc82017c0f1005d 0x1af41e741138226 0x75630e81d48643)) (q (w 0xac21dcc55d0bfd 0x82c0f542b18d72 0xf0e00b88da83d7 0x6821c0c1650701) (w 0x9247cf41a18d8a 0xd963148364878f 0x4aa11ec23d0b15 0xc54678412b8036))) (q (q (w 0xf4625e863a879f 0x1a6c45283890195 0xfcc5d643898d4e 0x33240e583f103a6) (w 0x99c18a8e3115fa 0xf4e2ae8c108397 0xa2c6df807705c9 0x99c34a868d023e)) (q (w 0x1fbc6128719046e 0x281459a88ad110a 0x1e9c3be89d714e6 0x210441b8835107e) (w 0x1064311843d0d9a 0x53435982430faa 0xcbc37d84f887ff 0x1f8c5e78e491816))))) (q (q (q (q (w 0x6d43f7864d0cfe 0x92c7e9845311b2 0x53435987d50832 0x102e2f6880b0bfa) (w 0x3ca206cbdd1d79 0x102c41b440f8aca 0x29cc420873d0efa 0x1acc31186cd106a)) (q (w 0x3f9c3f74417829a 0x1f743f183ff03ca 0x105c39f80531146 0x20d453984270346) (w 0x53435986230d9a 0xa0c2e187d70fea 0x1acc2688c8c8507 0x1fd40ff880487ff))) (q (q (w 0x87c1168229004a 0x2aa44024417829a 0x1acc3f082ef061a 0x24c2211c24b029a) (w 0x53451f88371586 0x105c21187e30a5a 0x18ec41b44178fae 0x1f741d386cf0fae)) (q (w 0x1acc3f1852d082e 0x1fd220bc62f029a 0x14dc0198e9b081e 0x2c2419686970632) (w 0x92c72e863b10be 0x273c3eb840f829a 0x20dc41a877d0e7a 0x1f741d386cf1082)))) (q (q (q (w 0x105c317814d0d66 0xdc4767854c8847 0x150c20587ef0fe2 0x210441b877d0e7a) (w 0x18bc35987d50da6 0x108c11687d7082e 0x68c27680250fc2 0x1fd2205ca73029a)) (q (w 0x1f82141c40b0506 0x1cb438f42a38546 0xa0c3f882a30cc6 0xe541d98025043e) (w 0x20dc3be873d081e 0x5344e784571082 0x105c284862f0fc2 0x18bc6d187d70846))) (q (q (w 0x39a2012c14d0d66 0x3a34144407380e6 0x186412f8cc50516 0x10647f387f10cc6) (w 0xa0e21487e10faa 0xa8e18f836d1391 0x18643538cb504f1 0x1fc412186630692)) (q (w 0x10a43f08fe70506 0x1df43d3862f084a 0x275c6298a731082 0x1fbc1ea855b106e) (w 0x1f8c5f188350546 0x53435987dd1146 0x1b2402980db084e 0x1f5c0d18025021e)))))) (q (q (q (q (q (w 0x31c0ab81e68507 0x6fc0db8305014e 0x22b4778828310ae 0x281422c8b3510ee) (w 0x1acc3f08be3107e 0x11cc45187e30fba 0x163c0cc87f50ab6 0x1bdc23c846f07aa)) (q (w 0x109c2818537029a 0x43c364805301b6 0x963ed81a3004a 0x109c0d189cb0fb5) (w 0x944b3800f04d6 0x6a472987da81b7 0x5341d3800f0fe2 0x259c06d81650fba))) (q (q (w 0x1c042fb4025804a 0x1aec199832d0d2a 0xa2c5358f3681b7 0x3ad42a4414d851e) (w 0x34440bf415786d6 0x175c252883713ae 0x21c20bfc83f140a 0x35e44a88b501ae)) (q (w 0x1d7a0d1c6c90691 0x6a6353869b0222 0xd2c0838d390725 0x59449d41bf8222) (w 0x1cc55d41e7801e 0x6ba039c62d160a 0x15c708426b874e 0x1e1a02bc35b1566)))) (q (q (q (w 0x332141c2990b3a 0x9202dc0d100b6 0x5ce71781730272 0x1760b9805d0049) (w 0x395c0ba803f0669 0xdc411684ed0212 0x62401241738a6e 0x6261398277054e)) (q (w 0x107400080771d31 0x299c0e240018ede 0x92147c395074e 0x1fb2096c133025a) (w 0x18ac35a83a70c76 0xc1602f89968267 0x279a1a5c37116cd 0x25442e440b87da))) (q (q (w 0x103e1f687c4812b 0x148c2288caf16bd 0xdd6007813d06ea 0xf3e3c58e85079d) (w 0x6c45ec8faf0a01 0x105e36284ef1936 0x97c3538bb90e81 0xf5a20cce8b1c3e)) (q (w 0x1a9c3798e1f0292 0xf5a0a4c69b0d4a 0x191a211c4ef0fa6 0xc7c15186fd176e) (w 0x1096087805306da 0xeb409e8bf91241 0x26544cd84c50d66 0x22cc2778c9b082e))))) (q (w 0x327c4cb44178176 0x39c20b842317b2 0x43c44984ef08ca 0x266402989370d92) (w 0x1a64612441793de 0x1e4c39e8a7310aa 0x847 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802838155950695659277295647),(1,544757999005658408721193205812),(2,421967749017640905964235237204143015870468),(3,1491011),(4,68010268680586249578455185),(5,999919528296767638),(6,36574286156374983437623332),(7,2040039),(8,1805979735667294212),(12,119860593524869),(13,67),(15,119860593524871),(17,119860593524883),(18,9798992004),(21,10920940892388130365445),(22,446468079780833630306850659425438015209538),(23,126032730542822310992363525),(27,589413590693635770808459561267767147560965),(28,139103322161207),(29,16711950388),(34,8117540287061985345588),(35,139102516093015),(38,1477237858892300305),(39,1697904891965546503),(40,51177732271744540592822693277680771078),(41,1581108),(42,1396149973036736519),(43,3456759797294058327420343978062528156147007492),(44,103374594981762691779411975),(45,7674638256168252833927),(46,7969822202790015025284),(47,1085494518823264352),(49,126455515504783),(50,15436669071),(54,16912449588),(57,49183586029543711984514224050252431364),(67,65289853517990023437983796),(68,13540410107939457957927),(74,477897147109524877472645136517),(77,515044717463179285298995593348),(79,66496823753066854013362316),(81,12282150964),(86,8523413693229088104591),(89,4888575746503794659020376374313012),(90,100609676443681),(91,3210026233041367851037),(93,14430150815),(94,36574286124864630124109855),(96,828749752543879303),(97,716158662146629732),(98,138555176222816),(101,1130506872912248884),(106,166648580919173126),(107,662084122818347024),(108,14362001472),(109,7221300427746963705813745826824212),(110,4612122917624860950560),(111,1117015317564457080),(112,66801047699485813583093813),(113,41543324335837308572156941708727599157),(115,9002984002601856114836),(116,19647332212729982784610326),(117,66196547783641049131622548),(121,126112335646474244),(124,972863841242325125),(125,1008893187613794337),(127,67101286662874168533590068),(128,123709353992325),(129,117107988783156),(130,4464634540025174442006),(131,1130504672546816052),(133,136354006229112),(135,14295408692),(136,86321663090740),(137,67405473472649639308132485),(138,14228062310),(139,7859209280796557885492),(148,15975348772433643823140),(149,2150148362716445149295238034014212),(150,10671546500),(153,65289853135181856356442165),(159,959367336615452819),(160,7932901679850490855571),(161,1040432131183206535),(164,5111788733727758058964618778517660),(165,66196547657539709675143308),(166,4237626198995285220980826199829189951743983624),(167,4381532852988701921376666746151044),(170,959349742952816692),(171,1085489568940482612),(174,31435871699585999497986056),(176,127005875036212),(177,96718530149646271223537696),(178,2040001),(179,950360687451996212),(184,940942028867007175288410349621),(185,68009936535593635615580188),(190,2150128559605231334346751075393563),(191,62642404889796026040024521114984611872),(192,1071983719806976166),(196,571983612852525207852974039172),(199,14228578424),(200,1013430876934693072),(201,6715317461001022382108),(203,428375616455404435738861903924),(206,15100797039),(208,76473782543647021421207762),(209,7859159749997756579892),(210,1013422626704695429),(212,1130498624762978356),(213,1085491220020134033),(214,1818843),(215,11363757332347545362452),(216,1040450275608510599),(217,932333094467485838),(218,1387177408666705956),(220,849258000516273619971831595074),(221,15237433991081509568543),(222,124825501864207505133060100),(223,512562792903111433488352452660),(229,479169086456809697021376991384302409654303),(231,711654509541597217),(234,110629920908487532063866950),(235,232751467765222564116929134614),(236,139104395993295),(237,517287690242321594003520894080182775193629),(238,12986944728738600329247),(239,67405731727066671241920652),(240,36574286156377732216512529),(242,117110270623796),(243,16710942784),(245,549694344805174999790249975860),(247,67103426606785008493543566),(251,1139528365683712054),(254,131956362371276),(255,4612231011163414175761),(263,8892344075503711543453),(267,1008922875367514199),(268,1085491220019667089),(269,1013430876934512799),(273,869295894025183377),(274,1013428677172764817),(275,8302034751048126046365),(279,15101255827),(280,544999333767733286),(281,16711844023),(282,1121517267924459668),(283,4464634540024033370134),(284,16711868599),(285,3726512548007251181576),(286,8892199941622528794758),(287,118211594469535),(288,89619191332988),(295,69823804902882792161992756),(296,2150158270771006118240178636439596),(297,1085491219751624864),(298,95118829854772),(299,940940819941250617650820399181),(300,9003024534996757266589),(301,11544076420),(302,11074043957),(309,11363757335096324431892),(310,544994935452770372),(311,262470492369517728868474404903),(314,14020088505352818434077),(316,100067236438150),(317,126455515504774),(318,1711473419906539573),(321,17614197988487021086148540720000385068),(322,1135039612819611855),(326,1117010915222388856),(327,544741073306250971324034293813),(328,117112150016204),(330,139103724822735),(331,9002984002597694890116),(332,32038858770779428822024222),(334,968387730076852374),(336,8892375605648100352162),(337,117110606323764),(338,2150175605558518093897895155974188),(339,102266259734690),(341,7708108024104677745792057365340192),(342,1585320400450224159),(343,1085491220020060320),(344,1032479775533247791200620224529),(347,7674777889197983408261),(348,828748653166469253),(349,8043753310768690602117),(350,130857387212871),(351,118210453495974),(352,124830814715678308998627350),(353,37783433413497283649462305),(355,106115154444433),(356,93091900341310668878880788),(357,123709488226497),(358,626471413208872015732659159093),(361,106391228158810043718033436),(363,15503990991),(364,9297978754047796494389),(366,1013430327178862785),(368,71952497378440464888781446480398573582),(369,7933054820930525536311),(370,3456759802611396243640586916833859183545827332),(372,76171476761270781768802333),(373,16711843942),(374,76472786333895349449113686),(378,11806208971389616259089),(380,117660696969302),(381,36573843258876828269674513),(383,869298643609600052),(384,14020088513049668362285),(385,596753596976872535763031662740),(386,127008626974816),(387,1035928523971657761),(391,4464580474287509905446),(392,67404403669591296861577303),(398,37782510824075525559132180),(399,12282388532),(400,130879429445378483172073525),(401,12013690932),(404,2924897),(405,123709488210113),(406,1387141674136010772),(410,8301859080971683397660),(411,131951059804241),(412,828762948428464278),(413,1085491219550281921),(414,1013430327111753888),(415,81922609283100),(416,114852565071879088181313568),(417,986376289995956374),(418,8855477608954795319428),(419,9002839868169239298100),(420,9002857882567748780084),(421,8892199938872273272989),(423,1139537163924217958),(424,72845455315073572302602373),(431,8191322751510859112615),(433,1540401502701936647),(434,114861087508186733451255816),(437,106115288719412),(438,12416639028),(439,136901614297140),(441,12101532540046865457160),(442,9187451444438463266999),(443,4021840609816753848364),(444,9002839868166621372477),(445,16711622708),(446,1860043277261791287),(447,1116998273120780341),(448,762629401696448978396220137492),(449,32946918338680239438708780),(450,10801235123717297160016109384839168021),(451,124826092160020613624643610),(452,9261094283002015547444),(454,73752444949314405359919237),(455,604183051671410072356545675419),(456,120410818732189),(457,6420241645857945133108),(459,2150098845719558045365482201071620),(464,15385147566805177770004),(465,1085491215925911645),(468,4611978784842451255318),(474,73752592523266991143714902),(475,17614238573113873849913672600012554271),(476,37783211994024354503122976),(477,106115557187636),(478,869298643609600157),(480,9002853371271070253108),(481,596749666750392611810372001844),(482,76473561187222836313604253),(483,6287809446716622978699781021671442),(484,106115556941876),(485,131949717823575),(487,297080352262427933156668006664191605575200020611039236),(488,1032507282617142323975602085941),(489,12987070831177366765599),(490,990909030104334388),(491,5111771402567281864138860839272596),(492,8191286701821508370567),(493,7084401006900166230069),(494,5111711971772292256281481385705525),(495,1135012671898484789),(496,15089999660526313381934),(497,1135011021691519029),(498,16712007893),(506,14462535618802949144606),(507,72845455256526777952116878),(510,59243416400315122732539956),(511,37783396443450691679297544),(517,11437274089915827871766),(518,130854837215398),(519,287221736372633977464543240212),(523,67707815860250104652628020),(524,108205982122962966325026917),(525,15053020599039849799746),(526,14648255077280829923332),(527,3300679087050905483648842515164069532507717638),(528,119860996194508),(529,6267574087600873661581346933801015),(530,76170813110890174182817844),(536,1459221259950268420),(538,13691822212),(541,1585320401456832529),(543,11437373171306787676191),(544,262474421489161483201370275844),(545,126457864577158),(546,1071983718196207782),(548,93091752515155400356765716),(549,1040455772629557383),(551,117661570228358),(552,126457663250566),(553,13209201878897367900213),(555,25233956985),(556,1585320401322909713),(558,16712073409),(560,6653363282440614524880624170696712),(561,11806208975238309601309),(562,120960709206068),(563,16175079631),(564,139103321989175),(565,15053020595190753755202),(575,99143871166988697640960004),(576,1794263),(578,36573843402994766265679903),(581,4612235508163019161645),(583,113954688291378191606964277),(584,206724293140567),(590,15237402456538739040278),(591,1130525566757953671),(593,108211478896886720404004943),(597,1612345298226110519),(599,1085469776657268881),(603,7637744768020833730696),(607,2072783),(609,1391668916484759605),(613,16443621598),(630,123709353918621),(632,14020088513051010891868),(634,136904298946775),(635,1540361928605098054),(637,1085491219684229282),(639,990910679573102740),(643,9261364524272049627284),(645,13208413748962578186278),(652,9002984002601855000597),(654,1071978769454391462),(672,8892366577557789139106),(673,1072088114392736784462169677853),(675,15973703895),(678,72846303896839357023404192),(681,959372835784204340),(682,626471413208876515484935659682),(683,936836143399403655),(684,1013430877135978650),(691,954848891298914397),(692,307041169708493860410606764060),(694,139103322218702),(700,37783396443433098956496925),(702,8781690626611434561671),(704,37781330218940160975093792),(708,1139543210634526877),(710,1139534415145738326),(717,954863736451022980),(720,262472306053458110236139733022),(721,309517654655852330344134361124),(723,8302021240249243664543),(724,8892299023561633554589),(726,123709488152735),(731,986407080079646870),(740,479138177808791629520348145693450481958940),(741,16980386007),(743,1139533865389334624),(750,309514329740872973494287368224),(751,621515421257923492424391000279),(759,1884387),(760,37782141889190203077427231),(761,14362280022),(762,116560514703492),(765,37782510923156367232720925),(768,886458763938104537795170590758),(769,4612122919273859915805),(770,1032508491654038717615017787445),(771,72844311508854062303027252),(772,1013431976446238880),(773,128108608250023),(774,257522661221262924919569956886),(775,3514697),(776,8781695141208057626801),(777,75868876875959185482023074),(795,15385579921717670150197),(797,1032507282617142321776377167925),(800,76473450434697501013721236),(801,1139543209829441698),(802,1589827846287966216),(807,1639370194458083372),(810,76473561187221734990135458),(812,106115489988767),(813,16711852084),(815,201218077802542),(816,201218077605934),(818,31435797993673398440861716),(823,58492522495126516876928229926137987103),(824,479138343962291097193669802090739676741663),(825,15503966420),(826,1697914241036247095),(830,4612231007314452406301),(831,1035946126090887302),(834,1711436585126035516),(836,49183586036971049914971112200256765956),(837,1540284404982276118),(846,106115221553309),(847,8194355942810861777645007618179094),(853,1121517267924459716),(867,73752444949314405359919252),(868,16443416628),(880,1121530463204868279),(881,14429904948),(885,139102986608828),(887,886396201694835028218805321794),(888,7181353014),(892,37783396461468940560269372),(895,5111763974927156791759565879345288),(900,1044962122311327951),(901,26296534923593984359268383),(903,45639348046437999524069408),(905,139104060407996),(906,37782658398028115235717152),(908,13909313462567795408951),(913,1751936540138848260),(914,122056462278803),(915,1769950938648330244),(916,1787965337157812228),(917,108202661339683947196882988),(919,1823994134176776196),(920,1842008532686258180),(921,13909844887875795599415),(922,15385147558008749203476),(924,3514653),(925,1769972931565568044),(926,3547445),(928,13208413752811003355174),(929,3318029),(932,3481873),(935,3252501),(937,3318037),(938,1000349247404609903721661693974),(939,1022632168038130917407990407206),(940,130870499910676773444444213),(941,37783433390982036237852701),(942,932333094467453073),(944,29319919527919614859722784),(945,16980549752),(947,15385147560757058314260),(948,479138343962291094171318359567668588314655),(950,1130522268021588116),(952,1130524467044843668),(955,107598678076774687773048885),(956,3481897),(958,3547433),(959,14352044320389790793794),(960,14499618272979467206722),(961,1783483730447679532),(962,968374537145335967),(963,1819512527466643500),(964,1842030525603495980),(965,14942340130748496445506),(966,126035128804232467466305562),(967,32038895664264827462058000),(968,1013428127953821748),(970,436896997912608790),(971,117108525670452),(974,1072164277162116890666522304565),(977,1400676115739500597),(978,123709488275606),(979,3547447),(980,1585320400987480096),(981,32038895686789422668677150),(982,118780872923779590154469442),(983,64381166666242057993084980),(984,2150158270771006118244577152737324),(985,7969709594656583590021),(986,9335169515514951745656),(987,1139543211641372845),(992,436899745752383505),(993,3547457),(995,3252549),(996,3318085),(999,954868684588818493),(1000,3481929),(1001,126458535805143),(1004,14610298737421724516418),(1010,29233467219287264427907096284066134673465280823316),(1013,3514711),(1014,228706539700328),(1019,37783211944483109334384672),(1020,68177841971287),(1024,1134987380178100348),(1029,3416421),(1030,463918594066366495),(1031,1540314091997552691),(1032,4612230989719984816164),(1033,3800484190578844942344),(1035,596755109204242885400321065117),(1039,1585320401457127441),(1042,1035950523533221990),(1044,33550569483644323670048772),(1046,101167351906356),(1048,139102919524565),(1049,4464634540025644245014),(1052,132506655138011),(1053,3449129),(1054,197370458308712),(1057,262463237744594294381683556356),(1058,1134992872366907445),(1059,51177630859696522518938014278050021382),(1060,36574286156377732552196128),(1062,7084401000295847854108),(1063,1794207),(1064,1121514519011033236),(1065,15790975927630359339028),(1067,851275997957562420),(1071,15385052987364913676341),(1075,10537312390),(1088,123709756710964),(1090,12282224692),(1093,8301958157414907936913),(1094,1117012568181407864),(1104,66498890031614532596768916),(1105,118211795779636),(1106,9002839868169843277876),(1109,959367887646392372),(1120,1121514519011123350),(1121,1139514621251829812),(1122,1085491220154351761),(1124,1121530463741853912),(1125,262470492037476332793661702193),(1127,11437373174605322534943),(1128,9334903782793958146100),(1129,968361341596360756),(1130,1139534415213011092),(1136,118761551192116),(1137,139102986403892),(1138,139104597156028),(1140,66498779337639291457347636),(1142,118761685917903),(1143,139102986608813),(1144,1139547059462307960),(1146,37783433390982034291671069),(1148,64382089098034530724585524),(1149,139102986444852),(1153,9335178535360402260172),(1154,1396146124410314759),(1157,959351393092788276),(1160,139102516387892),(1165,864726316451528734),(1175,136904768757973),(1176,126038486647600380874555445),(1183,9335137990867785367604),(1188,4464580473187998277652),(1189,64382863906313925882445969),(1190,4612231011163079073852),(1192,4464580475937247166496),(1193,711647912471830561),(1194,36573843258872980180303901),(1196,36574286156377732686512160),(1197,6789185535631103860788),(1198,206716307046453),(1199,76473450434699696614400052),(1203,1116972980930379896),(1205,2072798),(1211,299616552193177004301131112470),(1217,1139534415145648214),(1226,1008926177124515936),(1232,136903694671924),(1241,131956026753228),(1243,14648255077280829849604),(1245,1013431976379170999),(1249,11806208974138932191261),(1250,1540287703718486098),(1251,30528586971505176942649375),(1254,972895731106570438),(1255,3383639),(1256,1544791852162007048),(1257,1135025313731870844),(1258,3383607),(1259,3416445),(1260,309521886338924840862301519904),(1261,106115154108468),(1262,15973728467),(1263,12101532540046194294852),(1264,544759509646406076895413289100),(1265,1540282755446104086),(1266,257522056057354327554863267872),(1267,1396149973036736534),(1268,11437373172956055117855),(1269,139104932954332),(1270,139104060408021),(1271,16711876660),(1272,4464580470439084851220),(1273,116558367064094),(1274,1080985420899664029),(1275,13208364209916567396422),(1276,139104597278908),(1277,126458938482903),(1278,4612230989720118878237),(1279,14362878038),(1281,1387225246146682933),(1282,3514721),(1283,103372308125947652242915350),(1284,16643981417),(1285,1333121018596032520),(1286,8302007698110052204680),(1287,309521583664748079433361121309),(1288,1441220604597608465),(1289,999912927401263249),(1290,3800484190579449061429),(1291,16779190503),(1292,16980517095),(1293,2892097),(1298,106113676853276),(1302,6789117977787597226120),(1303,11363739315200122454036),(1305,16980549684),(1307,262470492037476332793191841836),(1311,25233924197),(1312,106115221553311),(1313,1013430327178428571),(1314,32945590051500394952376348),(1317,544965795038658580),(1318,7969961814929762754695),(1319,16912425077),(1322,10537312308),(1324,3416373),(1325,25233924149),(1327,287221736372624968617094840352),(1329,116559037857856),(1332,88517128732700),(1334,1135030815450980476),(1336,1085491220020134095),(1337,3383655),(1339,122060220833990),(1340,3800484181234002878517),(1341,123709555343519),(1342,1712335),(1345,703187724824897537175839735820),(1348,563017031751532604),(1349,11400650854583918886972),(1353,7969709598504874287239),(1354,116557896753201),(1355,31434469665966105446055953),(1356,14020592917858610585653),(1357,309521886338902304169849667620),(1359,31435650392705809076453384),(1365,309521886338924839761984585760),(1366,11363716799950899028004),(1368,31435650392705808942235656),(1370,1585320401456848913),(1371,9224471039422762541239),(1372,8191196629828961018006),(1373,10920940921526195453990),(1376,29319919527907518889558048),(1377,106114684551229),(1378,37781330218939061262123040),(1380,4464634540573453484049),(1381,1085498367650955437),(1382,136904768676053),(1383,614085967227608363418248200340),(1386,138000387637410),(1389,1966185),(1395,12685090981),(1396,1396163716932059143),(1398,990895282651799685),(1400,138546787033125),(1401,8486502191785355919559),(1402,6937173413731375961323562964074583),(1403,15973703839),(1404,11437373174605322436639),(1405,2072814),(1406,1396146124611698710),(1410,1333121018595950600),(1412,15385147562958699069493),(1415,13208413748962578325511),(1416,936835043887792261),(1417,136904768659640),(1421,36574286156395325073899537),(1422,11437274089915827929119),(1423,589388335463155137688662010639545270419460),(1424,122060220833975),(1425,15973728443),(1426,1441205211435073553),(1427,7084252354570109820981),(1428,1013431975908450337),(1429,1612349146651205687),(1430,544991083470569508),(1431,9002984003701568995476),(1434,12986944727638753157151),(1435,65289853495509414803906708),(1437,1085498367650930864),(1438,113260906135695),(1440,36573843402994766131421215),(1441,124825649627337670324174870),(1443,932341340871843994),(1444,72845455265533977341075592),(1445,136904298897592),(1447,69823804902881143901438114),(1449,8523409190731657134287),(1452,124826092160020613624684570),(1453,16779059359),(1456,15237479035876493942822),(1462,139102651064477),(1463,8892344075504450134176),(1464,8892344072205848141984),(1465,1071983720075149383),(1467,972878685320429701),(1471,1040432681274720431),(1472,25234669689),(1476,36574286156393677283016726),(1479,138552693170293),(1481,136354543116408),(1483,130857387475110),(1490,106115221422141),(1494,58488567378209363114481932416573603872),(1496,13208364209916567281702),(1497,67101729398243836627697809),(1500,2048111),(1505,963870386419851397),(1506,16779034735),(1509,66497856797758229383905413),(1510,1603338098971279413),(1511,1612345298226176038),(1515,544992186539212853),(1517,139101174423712),(1519,9002984002601855557765),(1522,9297978754048064987190),(1523,132506050724002),(1524,9297978755151536250903),(1527,8486322015906839584791),(1531,4464634519132641296416),(1535,4464634519132775505952),(1543,11363649242107862032389),(1548,4464634540572312649736),(1551,122113314174702019078783005),(1552,8191075032088662122631),(1553,1441187618913247249),(1554,13208337187768711561271),(1556,15237433991081509568534),(1557,122058140213407),(1559,552184128157874140629813043340),(1561,1711506404651393084),(1562,1613965),(1564,1711436585663029340),(1565,14020088509750529458235),(1566,74961555258889419034435704),(1567,131945019637790),(1568,4575283464424686755886),(1570,1441187617906622493),(1571,604184562607310149860105363604),(1577,14020088509750529499195),(1578,1085473625686139025),(1580,1004420927289032734),(1582,13208337187768912715823),(1586,1585320400316006429),(1587,1135029716073283614),(1588,1085495069048963248),(1589,108211847827263496127111200),(1591,139104395845791),(1592,107598678058756989990314020),(1593,1441187618577834016),(1594,16175128798),(1596,1333122668668682257),(1597,1004420926617862174),(1598,132506252402833),(1601,11806479192865621934111),(1602,1333122666856620037),(1605,137455128600798),(1607,4464634540574460379144),(1609,4464580475937112850464),(1610,9150598491986426708088),(1611,869294795519344656),(1613,1040450275608510671),(1615,139104395911375),(1618,72845418376549429549342860),(1619,100617260548135),(1620,8892330548759025148061),(1622,1819512527936503857),(1625,15973769438),(1626,16779190447),(1627,9150670558927454314672),(1628,1843419),(1629,1085498365033455778),(1631,927837191354343567),(1632,1711436585125765173),(1633,9002984002601855647876),(1634,1396163716931960851),(1636,1387177408264028205),(1637,73752518749803148616515732),(1638,16175055055),(1641,122609976639518),(1643,29319919527907518755242016),(1644,463918594066366486),(1645,12987070831176427241489),(1646,12987070831177568362525),(1647,1085473625552068770),(1648,12986944727088997072925),(1651,12101532542246559785030),(1655,36573732709031619284221974),(1658,995412629462950021),(1659,55617340012301285031919703),(1660,1396198901773951014),(1661,69521204589670399416123540),(1662,66498484090639526938181777),(1663,139104395894989),(1664,72845455265533977341075596),(1667,13134644787616005505101),(1668,886471457437845056170932953120),(1671,1022571721747150195295640870967),(1674,7674638256168252850309),(1676,1540282205959020614),(1679,131407076188294),(1680,981886983952621719),(1682,1013428677844287623),(1684,1396172513025105942),(1685,72845418304491284816035976),(1688,206716307144807),(1691,257522661627167870579594543126),(1692,137452846440607),(1693,1085494516742758562),(1694,4612230989719984799776),(1696,4340886313112791804416159038275616),(1698,309521583664748079433361129501),(1699,118209782366374),(1700,37783396443450693290024989),(1701,13208337187766832455727),(1702,69521204589670402033369222),(1705,972878685320413319),(1707,2535588431865492539136796390588438),(1708,137454457438383),(1712,8302007727800624390277),(1713,12986944724889504325663),(1716,972895731307823254),(1721,15237447501881062907935),(1722,711654512695975969),(1724,8892344072205713907872),(1726,1855540226450571272),(1727,1639370194458026028),(1728,4612122917624860639254),(1730,1013428127752831126),(1733,1013431976446263489),(1735,9003002018649834406021),(1738,120407194837142),(1741,16175055023),(1743,287231407963689860433635999773),(1746,8892344075503711551645),(1748,812160605380890197605764071432),(1751,16980385951),(1752,8892344075504718184593),(1757,15973752991),(1758,16174932127),(1761,999917878962176135),(1764,1607818055877165076),(1765,972895731106570390),(1766,1022438075987951764),(1767,11806353092075787255839),(1769,1585320401457225760),(1773,972895731106242695),(1774,1013431976379195590),(1778,72845344589573134576918664),(1780,1121517267924459677),(1783,3080313),(1785,11806353092076257116189),(1786,3579082729298489434143),(1788,69521425955105635693084806),(1790,1130525566690705558),(1791,1071978771534889110),(1793,119311306784854),(1794,16711884886),(1795,16712073433),(1797,262463237744553761983627837444),(1801,122113314174702019414515744),(1802,12101532540046865457220),(1804,1387164214124494868),(1806,37782842856461102850752541),(1807,106115154460822),(1810,119687567288493311217205314),(1811,1071983720074371111),(1816,1396172513494884405),(1818,10921017483819506597896),(1820,31435797822529465640943624),(1821,1540282755446136851),(1825,2150158270771006118245676999958572),(1826,30527775301255134706024496),(1827,4612230989720119058468),(1829,11363716799950764785669),(1833,16711852215),(1834,486445391383289909),(1837,9335169526510067638392),(1838,1387164214594281522),(1839,1400675013476409397),(1840,12987070831177568575568),(1842,1396149973305188390),(1845,10920940921527000735752),(1852,11806479192865353490461),(1853,4464580475936642932753),(1855,1585335794821341216),(1857,17614238573116594006839822205619388460),(1858,14647106643980540108804),(1860,3568263527607189246879915393821370851401130001),(1861,106115154362518),(1863,1441205211435089937),(1864,166648580784930822),(1865,8892344059559316570269),(1866,132506655137951),(1869,103374078517964625997496327),(1870,6287809439765410196378456122703894),(1871,1008859096713429022),(1873,1130534363857469606),(1875,1333122667527708677),(1877,123705862897680),(1879,1387144422915153940),(1880,14610298723676822274079),(1881,88521356574736),(1882,12349530275),(1883,6862963503626974257287),(1884,1477237858221195271),(1885,13208364209916567142455),(1892,1035951067718557792),(1894,14905446628856175190060),(1896,1135026966690889852),(1901,36573843357957120254713887),(1903,13134604257418516668452),(1904,14020088505352482988085),(1906,12987070831177568083997),(1907,1139528366354800704),(1908,1540278906819698695),(1909,107598678058758090038738980),(1912,88512699531280),(1913,37783396443433098956726304),(1914,17614096554156082120668585983056642079),(1915,88521222651934),(1916,123705863176220),(1919,11806479192864883712017),(1920,123705862881296),(1924,463926290983346229),(1927,1116980128896811128),(1929,1117015316825890936),(1934,1117016417612955768),(1938,3657466509564609364549745593785629328673931268),(1940,2150098845719631791801134055735300),(1946,9335178518313542369437),(1948,1477237858892283921),(1949,1121528814003601508),(1951,14228258825),(1956,1139543209560785053),(1960,1333157305701015560),(1961,1333157308117327925),(1963,12986944728737727643665),(1964,139103321989303),(1971,9150242665829321703544),(1973,138000991568022),(1975,67405731997284298554245260),(1984,66498779238544706290983045),(1989,262463237855265752723526688774),(1990,14027366532),(1991,11363716799951167463444),(1993,888917421989464634468352843829),(1996,108211479504873220928684119),(1997,15385471823781741166645),(1998,1022438075987558469),(2000,972894631259168916),(2001,8744747601617900642452),(2013,1010196854899879905402200621122),(2015,122406174444905658178486278),(2016,1387164214594297909),(2017,36573732709031619754123286),(2020,101167352037535),(2025,1603345245797105669),(2026,9335151503865019850935),(2030,132505044115615),(2033,16980386011),(2035,1612345298226176055),(2042,139104395886694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733710 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109e5398bc51d75 0x53a214cd4d1ad1 0x13bc1b88013149a 0xe5e08d8396829f) (w 0x10a2237c06b04f5 0x3adc012442989de 0x7a40f68183030a 0x206c3be8aba830b)) (q (w 0x28547f38f0907f6 0x25ba1fdc62704ce 0x24dc1fd89211ca6 0x11c6007899102ca) (w 0x263c238865b12dd 0xc4c0d1896e88e3 0x263a239c26106ae 0x90c1788261165a))) (q (q (w 0x1b4442087a708e6 0x173c4cd86b307d6 0x11ce28484711332 0x100a23ac2a312dd) (w 0x248223bc7c305e2 0x25ba239c47508e6 0xfbc5ff4475821e 0x1acc1a680b51d3e)) (q (w 0x11c44cc85cf1336 0x11dc42044798a12 0x11e449083eb0da2 0x1acc23a8473072a) (w 0x11c44cc85cf1336 0xfac3ac44738a12 0x263c3158aba88ef 0x1df4178840305b6)))) (q (q (q (w 0x296c1d388410f86 0x173c4cd893708e6 0x11ce23889990a12 0x20f43a04479860a) (w 0x266c359898f1d92 0x11c44cc85090b9e 0xc1416f82db1322 0x4e470f42df88e6)) (q (w 0x103438d827b0d4e 0x24845398bb10cba 0x1894698830f106a 0x1acc23c899104c6) (w 0x266428485cf1336 0x11cc02982d108e2 0x54c70f413985be 0xc9c70f42df8292))) (q (q (w 0xd40198a2e88e7 0xfd639d83f488f3 0x292c0d7839f078d 0x296c420873d0f4e) (w 0x11ee1cf8f8e835f 0x1a9c12f8bb91761 0x29cc3128e1f1d16 0xc144c88d31106a)) (q (w 0x14242e7899b0d66 0x263a246c4711332 0x464246892108a6 0x20d453988410efa) (w 0xc144c880531a62 0x14242e7899b0d66 0x522229c4711332 0x1c6c20a869d02a6))))) (q (q (q (q (w 0x2ec432e89971976 0x29cc312896f11be 0x24842468371106a 0x21043d384531a52) (w 0x173c4cd86b31a62 0x14c18289910a12 0x14720a4c4711332 0x14545a185910cba)) (q (w 0xdc40a4825f087a 0x273c2298d291242 0x34c442088350f4e 0x173c4cd86b30c4a) (w 0x14c23889990a12 0x11ca0a4c3051322 0x19e438d412f825e 0x74c0e6895882a7))) (q (q (w 0x20d44e78105138a 0x193470541058da2 0x3a6c0da8319085e 0x92c72e885f02e2) (w 0x4e44c9894f0c56 0x202c420873d0efa 0x20d44e7883713ae 0x24dc1d386b30da2)) (q (w 0x26642e7899b0292 0x7364c7850908e2 0x73434b8e5d131d 0x1acc36888410e7a) (w 0x266c0a48937074e 0x142423889990b9e 0x11c43178998839b 0x3dc008875083a7)))) (q (q (q (w 0x192c14188328023 0x10242028edf05ee 0x320c1bc82430232 0xdb418f81e5105a) (w 0x253c4908e9f016a 0x21043e181391326 0x24dc36888371016 0x173c4cd86b30292)) (q (w 0x26644b786c90a12 0x20a2182c98f08e2 0x2cac2558cc5190a 0x253c587830504ce) (w 0x21043be87a70272 0x1acc368883514e6 0x266428485cf1336 0x263c0e681d308e2))) (q (q (w 0xd747358ecc88a7 0x1d4c3918127009e 0x1e9c66280f70e9a 0x2dca027c8410efa) (w 0x164428980f79966 0x4471d84eb023e 0x273c027825f04ca 0x17ac6d44011906a)) (q (w 0xa412f85f9009f 0xce1268c850066 0x9965bf83890e35 0x44490836d063e) (w 0x114c4c886630066 0x3b40e681d3131e 0x1df44c988df129e 0x183c41b880b1082)))))) (q (q (q (q (q (w 0x52449b86d1107e 0x14242e7899b0d66 0x992008c4711332 0xc7c18289910cc6) (w 0x11d446f892106da 0xf9c7e988428067 0x13ac1ad83590602 0x253c34b868f0d26)) (q (w 0x202c42087a71326 0x24dc368883713ae 0x173c4cd86b30292 0x73623889990a12) (w 0x1a547668fd30e5d 0xd8c662835b06ba 0x1b9430c830104be 0x1e9c4c9894f0d46))) (q (q (w 0x20dc4eb880b1082 0x24dc3688835139e 0x173c4cd86b30292 0x198c23889990a12) (w 0x144421b85910e3a 0x20d44e781cd0a26 0x173c4cd86b30da2 0xcc23889990a12)) (q (w 0x10bc03b804e839b 0x13e33186b31fa6 0x13c12f80770515 0xb841ab404f849a) (w 0x1e9c14482470d12 0x3b3473242658efa 0x282170c2f7195a 0xb8460c826500f2)))) (q (q (q (w 0x1b4442087a71326 0x1d1c394872f0d66 0x210a050c94f0e4e 0xe1a132c39b0756) (w 0x81c3748c53033e 0x101420182fd195a 0x2841aa835304ca 0x1cbc415876b0cbe)) (q (w 0x49402787310e46 0x26440e6811f024e 0x20d409c8993129e 0x202c420877d0f86) (w 0x20fc307883713ae 0x173c4cd86b30da2 0x74c0a489370a12 0x3f9c01984711332))) (q (q (w 0x1acc368883514e6 0x266428485cf1336 0xce4c7803308e2 0x11ec125848906ed) (w 0xcb475783a10e6a 0x1cf40088033074e 0x1acc3688841106e 0x266c0a489370272)) (q (w 0x142423889990b9e 0xce34687048023 0x1e3a008c011132d 0x210c55d828b00e2) (w 0xebc1ce805101de 0x3f041258e190252 0xc5439e8c0f0efa 0x1c608c8d28809f))))) (q (q (q (q (w 0x14c1ca8fc1131d 0x14c4ae88410e7a 0x29cc20c898e8143 0x248409e86d3106a) (w 0x17c4c886b30142 0x32144f840a19336 0x38c4664812b0492 0x1df43d3831504ce)) (q (w 0x4844ae88410e7a 0x25bc05d88b30236 0x142402f89911326 0x257442087a71a52) (w 0x486029805f1322 0xc7c4ed823d06c1 0x1504490413986d6 0x266c46f80a10242))) (q (q (w 0x33fc4b7405f80be 0x32d446140a1932a 0x48651986ed11ca 0x2842e785b512d5) (w 0x2864cd85cf193e 0x52600b801d0481 0x210441a8a730f39 0x7362cc81ba833f)) (q (w 0x24b45f4825f19dd 0x170425c844b172e 0x1c6c63a86a30de6 0x269c33180d90b32) (w 0x14b46ed41d38392 0x74c2268b9709de 0xe547e041d38cc6 0x210439e80530cb2)))) (q (q (q (w 0x1a9c0a1892d147e 0x269c0e988bf0e36 0x25f40a486631a76 0x24b40cf8d308287) (w 0x26e4029852d029e 0x39720a4c97d0d6a 0x210439e8419101e 0x34c441a8a73139e)) (q (w 0x1e9c03841d38d6e 0x14b4420892d0852 0x26bc0298a5b0cfe 0x1c6c3538e1e80e3) (w 0x269a103c13d0cc6 0x326c15d889f009e 0x257429689d31082 0x13bc4dc896900a6))) (q (q (w 0x3b459b423d8c5e 0x3f0470c889f072a 0x1cf476889a7009e 0xc5429688411b96) (w 0x26e44b4805312ba 0x81c496823d09de 0x18bc03886630a8e 0x198c13d407192fa)) (q (w 0x387c3538cb50e36 0x1a0a103c2bf027a 0x148211ec66711da 0x32120c52d13a6) (w 0xefc071400d8d6e 0x240c4f68711092a 0x38e36286ed11f6 0x99636282950aa9))))))) (q (q (q (q (q (q (w 0x21043d382670c01 0x38d214ac83514e6 0x2472180c07905fa 0xc1649984691eb2) (w 0x37e21a9c7b717cd 0x7521adc5ab1a4a 0x22628589f70112 0x1cf442f85190659)) (q (w 0x756125881b102a 0x184a0d5c5370355 0xe1e3318c691596 0xe26240832b1365) (w 0xe221ceccb91365 0x12ec1ad43898596 0x13bc2948ddd0e3e 0xb5c1ce43a18b56))) (q (q (w 0x8c00f8024873b 0xb2c4fd80198032 0x18d4341401f8656 0x3612011c4d30cce) (w 0x10dc32e811913ba 0x99c399829506ba 0xb2e42087a70b56 0x8b46bc82dd0031)) (q (w 0x16942f242dd8a6e 0x134c00c432b8ad6 0x136432b8680875f 0xb5c19d8018877f) (w 0x14dc6c5433b9072 0xb0608c82c08807 0xbfc66f8669196d 0xdac09c8eb50776)))) (q (q (q (w 0xbfe6bc80188273 0x178c269856b0031 0x14dc11684031af2 0x2dc419e82fe86d7) (w 0x16c400c42ff8a52 0x23c25b433d8b4e 0x10662de8c2a8777 0x147a214c01112fd)) (q (w 0x1c7c352849f1a3e 0x379400c444b8e3a 0xa741a1801888a7 0xd0e13e89b8853b) (w 0x1742234c1210031 0x251c2b387cf02fe 0x62238c83f140a 0x1bcc21044738ca6))) (q (q (w 0x6223ac4670e3a 0x62240c467109e 0x67468744898152 0x12362de844a833b) (w 0xb0619c8ad50581 0x642da857506a5 0xce664f85891e92 0x8446ca875d0031)) (q (w 0x223c100847086a7 0x128c3d844719266 0x34f43fb8c8312b2 0x7ec6b18dd30556) (w 0x251c4ba88af042e 0x275c420873d0f86 0x20d453989cf106e 0x1adc367883f140a))))) (q (q (q (q (w 0x22d2249c3a712de 0x338224fc8951cf2 0x11c44be44a38402 0x136400c44a5971e) (w 0x322c35183870e12 0x621c3c8390b56 0x129e64f81210a8e 0x3ca2234c1d908d1)) (q (w 0x37f438e44ab9dd2 0x34a43998119086e 0x109a256c8410f4e 0x148429286a5086e) (w 0x12c60f98954884f 0x12ce6948119084d 0x2f6a25cc21d19f9 0xe5c3ac44bb8452))) (q (q (w 0x2c741f6826113ce 0xe5e18a87a7120a 0x4460888bcb0691 0x1a943798b530031) (w 0x99c67c8426897b 0x109e1f68579112e 0x142262ce7f0ce1 0x210439e83150252)) (q (w 0x28ba028c6b70d9e 0x46c0958249190a 0x1df47188d2904ce 0x1e9c18a89050e7a) (w 0x13ac12b84408237 0x144428a80270d1e 0x25d408c85f50d16 0x77e0ef8d588257)))) (q (q (q (w 0xc5457480f3035d 0x110652d88410f4e 0x7ae2dc818703d5 0x32267cea7035d) (w 0x2bf4209827f072a 0x3062269c2ef024a 0xae1aa8e850056 0x22bc4f98c210049)) (q (w 0xaf612f82bc86ab 0x1c843c2866900c5 0x8fa031c6a50d5a 0x324a031c06300ca) (w 0x8fe1d280a10402 0x18a20cc3710831 0x87c1a540638b7a 0x245a270c93b112e))) (q (q (w 0x2ca438344e380a6 0x275c42087c30812 0x1f46f244f9906e 0x10dc08c8dfe8a07) (w 0xa5438c835d0cba 0x142e42087a704ce 0x1c0a289c3151991 0x6228bca89056a)) (q (w 0x119c28cc71d0de6 0x18c0f6451b8b56 0x18e2de813d043a 0x24e228ec39f1875) (w 0xe9c54d451f80a6 0x149663e88628a47 0x1312298c5ab18e9 0xfa464982ab05aa)))))) (q (q (q (q (q (w 0x22bc29dc1fb090a 0xe9c592886b00c6 0x251c4ba89790dc6 0x275c420873d0f86) (w 0x25f441f8a05106e 0x25bc1fc86d5094a 0x3422031c96b123a 0xce51b83770066)) (q (w 0xdde17b83ab17ed 0x157c62e8c6b1de9 0x25c411f8463188a 0x25f419c8121111e) (w 0x251c4ba897911ae 0x20d453988410f86 0x7ec36a883f140a 0x31ac019412192de))) (q (q (w 0xfbc3718a37074e 0x1b8a019c1fb07a6 0x25d40198951074e 0x29cc41b89d7128e) (w 0x320c41f8a05106a 0xddc36a88410f86 0x374c09086b303f6 0x16d40fd80190ba2)) (q (w 0x18c2c88cd30b76 0x25bc36a883f140a 0xd52019c91d12e6 0xc0443584af0a06) (w 0x2ae40f4829d0306 0xfb44578209026e 0x21043be897911ae 0x1b544b584a50a16)))) (q (q (q (w 0x19c44be406387f2 0x374c32e831b094e 0xbc417b829506ae 0x373c1f681fb163a) (w 0x2814031859119a6 0x210441f87c30f4e 0x25d44bc88d70daa 0x25bc0198267128e)) (q (w 0x1f4012403392e6 0x12bc052818301a2 0x2ecc0f4809909ba 0x4d41a98ab903da) (w 0x2c9443580638416 0x25e446b83a70926 0x21043e1896d12e6 0x1b544b584a512fa))) (q (q (w 0x2661fc803312de 0x221441682170255 0x264090c96f06da 0x20dc4eb896d12e6) (w 0x20fc5028835139e 0x24744b5897d171e 0xd4a04cc0330daa 0x3e6457d4295826a)) (q (w 0x1b5441a8a73139e 0xa764b9897d0b22 0xc9401284af0a05 0x155c13d8369064e) (w 0x13740488d010256 0x16fc43580190416 0xe9c2498b250b72 0x1f0c4b9897911ae))))) (q (q (q (q (w 0x273c41b89d71082 0x164441f8a05106a 0xa7435986d508e2 0x25bc4b6891d0132) (w 0x1acc090803307f2 0x25cc48e8099053a 0x273c41b89d712da 0x1b5441f8a05106a)) (q (w 0x19d44b940998066 0xcc4b686d50132 0xf0c03e84528067 0x4861f486708133) (w 0x4ae4bc8c750065 0x251c4ba853b19a5 0x281441b89d70e7a 0x1f0c4b783a7107e))) (q (q (w 0x19ba13dc6d51082 0x30bc0e1429d874e 0xa5423d809101da 0x87414e88af0532) (w 0x156c26382ef05e2 0x17442ea89511926 0x24744a389750556 0x281441b89d70e7a)) (q (w 0x2c944358591107e 0x1b5442087c3074e 0x25c40378a0a853b 0x35a180c53d02da) (w 0x78c01281c30c6e 0xbbc6f280cd00fa 0x2442ab88670602 0x22bc09a829509ba)))) (q (q (q (w 0x25b414e81f103f6 0xe9c592886b04f6 0x2e3c3be88370d96 0x2864252819912fa) (w 0x25e401988410f86 0x4ac1fc896f0daa 0x1b8c4b640d7923a 0x2bb42cd8ace84f7)) (q (w 0x215c744886b043a 0xdb40b08a5516fe 0x25d446b86cb1906 0x142405a831f128e) (w 0x22ba0b0c96f04f6 0x15741bb8161110a 0x17442ea8dd30ab6 0x4ac2c880d7016a))) (q (q (w 0x28645c7897d094a 0x210441f87c3140a 0xcc4b783f90daa 0x25c206bc91d12f2) (w 0x28644be8e470496 0x4ae06b803312f2 0x373c64183770ed1 0x1e41ff416183f6)) (q (w 0x2b54053886b04f7 0x10dc22680250352 0x7a434d86a5071e 0x32cc57b871d03de) (w 0x235c253897d12de 0x2c8c104813711a6 0x58445789790cc6 0x21043e1894712ea)))))))) (q (q (q (q (q (q (q (w 0x25f45c7883f140a 0x25b425384a501ae 0x4ac01989790cc6 0xfe44b786d511ae) (w 0x21ac1ca84b8853b 0x78400c855b12a2 0x16d40ee83ed03f6 0xa742c88cd30b76)) (q (w 0x129c5c784a514aa 0x25bc1fc88d712da 0x35c4bc80330cc6 0x4ac36a883f140a) (w 0x1e2c2cb8f5683bb 0x3b343c1802b0d16 0x3a3c66d839b07d6 0x1df43e182fd164a))) (q (q (w 0x281441a89cf1082 0xae1bb86d5107e 0x181c07f809906a9 0x82452a88d703d6) (w 0x80c01540ff915e 0x20d46b980fe8057 0xcfc0f181c081ff 0x340402d80cd10ae)) (q (w 0x16fc00c84dd0122 0x82c30380ff0b72 0x12940cc802b10d6 0x22bc50c8b8f12fa) (w 0x20d409581dd1ae6 0x25d44bc88d70daa 0xcc4b783f9128e 0xbc4620403381ae)))) (q (q (q (w 0x397444783170962 0x121c38983951e92 0x2f5c1258edf0c92 0x764457856d12e2) (w 0xcc46b897d1b5e 0x202c420873d12f2 0x16e35b86d5106e 0x25e46118c7d10d5)) (q (w 0x1b5442087c30066 0x11bc29340d7874e 0x2d6c0a286a51ed6 0x13ec14d80d7115e) (w 0x25e401988d70b56 0x41206bc97300b6 0x8ac6d8855b129a 0x308c43589790066))) (q (q (w 0x3fe36a88410f86 0x3340b48b3d06cd 0x2446f28225066a 0x8ac26f8199034a) (w 0x10740e8802e819b 0x33444786b71066 0x34f44a882ef1d62 0x1cf44ba88d70556)) (q (w 0x20d44e7883713ae 0xe9c611886b0392 0x33636a88410f86 0x2044198824901e5) (w 0x20cc34b84eb0246 0x108406681f3138a 0x3fc2c885af0b4a 0x210439e89790066))))) (q (q (q (q (w 0x1adc36a8835139e 0x3364b6805b074e 0x156c27c82191529 0x1b94240870709b2) (w 0x33445785b316b6 0x1adc02d83a701ae 0x20dc4eb89790066 0x11a202dc9730daa)) (q (w 0x16c37140cd9fc6 0x8846d2847481af 0xcc1fc8c230f9e 0x1b5442087c312f2) (w 0x15bc0118816820b 0x8ac07f8db10f9e 0x25cc01983f90d96 0x21ac4bc830b12da))) (q (q (w 0xe8c4354023820a 0x223c3e78a110e0e 0x2d6c3728481041e 0x2f9c06b8023115e) (w 0x275c42087c307f2 0x25f45c786d5106e 0x25e4019805b019a 0xcd4416402391ae)) (q (w 0x3bfc3e781a506da 0xfe446b82fd1846 0x348405140d7915e 0x295444584b90716) (w 0x2cf468a40a38afe 0xbbc41683610bea 0x8ac05187cf1092 0x21ac18f83f906da)))) (q (q (q (w 0x28e21084d901ae 0x8c2d785b30b4a 0xc1c0668b8f12fa 0xcc4bc88d700b6) (w 0x8e36a88410f86 0xc2c3728a990d01 0x16e3318be71916 0x3ac474d846301e5)) (q (w 0x421786970632 0x397458480db0c9a 0x25c4125817110be 0x16c2c885ab12da) (w 0xe9c611886b09be 0x1cf43be87c312ea 0x20dc4eb880b1082 0x17f436a8835139e))) (q (q (w 0x28644be8e95115e 0x25e4019891d0046 0x31d4011405b91ae 0x28a066c91d12f2) (w 0x2e3c05a80cd0b5e 0x3a5450c897d00b6 0x25e448e80231072 0x1b5442087c30066)) (q (w 0x1adc0cf89708047 0x36f42b6405b92ea 0x25b457c88af12be 0x235c133805b0b96) (w 0x25f442087a712f2 0x25e4019897d1fea 0x25b202dc0230daa 0x1e9c1f68af90596)))))) (q (q (q (q (q (w 0x16b2051c2671082 0x22bc2d98733086e 0x8c01986d50146 0x33421e896c819b) (w 0x28c45785b30e66 0x28e01186d50066 0x164421b8ea31915 0x49412f89e3093a)) (q (w 0x31f44b68af9119e 0xcc1f681e110d6 0x20d44e788410f4e 0x16c35980230daa) (w 0x25e405189730cc6 0x16e1d387588047 0x198c0118dbb115d 0x25e401980a312e6))) (q (q (w 0x283c44740238c5e 0xd7c1de897d0b22 0x387c138864300d6 0x81c2a082bf115e) (w 0x235c20c86e3027a 0x24cc4b9862512f2 0x25c2019c96f0046 0x24cc1ca805303a6)) (q (w 0x30ac10b406b8046 0xdc42a0806b0b22 0x25e4011893311ae 0xce019896d12e6) (w 0x14c08d8cd30959 0x1424420862512ea 0x8c49982e30552 0x28e31286d500d7)))) (q (q (q (w 0x2474051867512d9 0x25cc31286d50066 0x2ad426e886a8067 0x16ec00c86570d02) (w 0x235c69d859119a6 0x281433986630a8e 0x24741718a5b107e 0x14c4bc803312de)) (q (w 0x81a051c0231266 0x24cc051840d04ee 0x25e401986630046 0xb6c2508a368147) (w 0x10fc0dd85c10d16 0x1e9c0e481251db6 0x296c41a89cf1082 0x280c32c40cd8b22))) (q (q (w 0x35e02988d71a76 0x35c457862f0199 0x1b94379851304ae 0x31d438d897d0b22) (w 0x1cf44eb8a051432 0x296c4208837107e 0x251c4ba80530d6e 0x198c4b780231266)) (q (w 0x28c4b689790066 0x3cfc58240cd923a 0x2bd412f8053058e 0x210441a877d139e) (w 0x2e042c886a30d4e 0x33463a871b12e2 0x198c69d80a312da 0x24cc4bc88d70066))))) (q (q (q (q (w 0x10f40ce40338046 0x38c44b68125115e 0x1894029806b1a52 0x34c442087a7106a) (w 0xcc1828b8f1266 0x1ae4b9891d0046 0x25b4184843d0581 0x150400f83e3082a)) (q (w 0x235c5318e9306e2 0x24cc4b983050b86 0x32e423380190272 0x1894698883500d6) (w 0x24cc4bc86cb12e6 0x8c0198305171e 0x14c5618fc0803f 0x170c48e893314c6))) (q (q (w 0x210439e8d3b12e2 0xcc4bc801f1bde 0x1ae011893311ae 0xefc57a827315a9) (w 0x642c886a30d4e 0x1ac2338c750e36 0x37bc4b68835139e 0x198c69d88390a62)) (q (w 0x25e446b8033003e 0x6200fc0231266 0x102c45f40238ae2 0xf9c4534033925a) (w 0xb5473f8121146e 0x34f415584050682 0x1cf43e186b7000e 0x281441b89d71082)))) (q (q (q (w 0x1ae1d38a5b107e 0x1ac0e78b1112a5 0x114401284a10066 0x19422181190262) (w 0x14b453b85211b86 0x1e9c00f84ef0176 0x5fa035ca5b1082 0x28141d68cdd0aca)) (q (w 0x7401240a3907e 0x22200bc021002e 0x1acc1368eeb0566 0x8610080a2803b) (w 0x602044c01704c9 0x149c08c8afd04be 0x7c277866b088e 0x33615584c48147))) (q (q (w 0x82019c0331289 0x281406640d78d6e 0xfbc3e1873d13ae 0x210441b883f07d2) (w 0xe9c0fd86d5090a 0x1c3788917114e 0xa4c1c18cc0819b 0x13bc2968af281b7)) (q (w 0x332a07fc01f14ee 0x41638e81ad0d36 0x4342778c9b003e 0x7c07f852d068a) (w 0x46e590801e81ff 0x9c1cb80711289 0x14b412088bf1b86 0x26e435b84ef0176))))))) (q (q (q (q (q (q (w 0x210400f80ff12d6 0x1c4b5892d1bde 0x1ae035893a8247 0x12cc03580a30209) (w 0x25ac28480cd04fa 0x1e9c41a862f0246 0x37bc41b89d71082 0x4c4012810d0176)) (q (w 0x14b42778dc30a42 0x18d411e406b803e 0x151c66540a388a2 0x28c3318c9b0996) (w 0x4340358be70612 0x14846e18131004a 0x13bc365852d14ee 0x1ae00b80ff003e))) (q (q (w 0x28e49684b3135d 0x22ca035c11b00d5 0x7c02d83ed0176 0x2c8449040cd8d6e) (w 0x17c4208937019a 0x1ac4cd862f1bde 0x1ae00f80ff12d6 0x336035896b00d9)) (q (w 0x218c1c684c7056d 0x221c098802508b6 0x370c21b842b08b2 0x228c04380210a42) (w 0x13bc271852d14ee 0x281430780070d92 0x111c28c40ff907e 0x21043e181611276)))) (q (q (q (w 0x43c36480e7140a 0x20dc4eb80871872 0x3343598119046e 0x1ac277852d0a42) (w 0x20fc00f8a77086e 0x21fa082c62f0daa 0x22dc010844719ea 0x9411b81051152)) (q (w 0x370c21b81190262 0x14b453b84650a42 0x1ac00f84ef0176 0x18bc36a80cd0d66) (w 0x1ac00f86d501fe 0x18bc00380cd0d66 0xf82066c06b00a6 0x32b4649840707de))) (q (q (w 0x320c156846b0f16 0x21043e1862f07a6 0x37bc41f8a051cfe 0x7c59080cc81ff) (w 0x6464d8990819b 0x10dc2b98119046e 0x43c29080e7082e 0x13bc2968a7708ca)) (q (w 0x248400f806b0d92 0x3344b5899b0d66 0x17e02f899680d7 0xe22035c11b00d5) (w 0x2ec01980cd8676 0x46429485cb0146 0x20d400f806b0f4a 0x245a019c8410f4e))))) (q (q (q (q (w 0x24c416c83a7044e 0x28e37b85291246 0xce35b80330d9d 0x7c03580a30fd9) (w 0x28e31780330d6e 0x250409983ed1169 0x8bc01281010a36 0x14a42778d250176)) (q (w 0xe82082c01f00d6 0x1e9c4f38105019a 0xcc05186cf1082 0x7c03587a50232) (w 0x24a2019c6b70c5e 0x221c2718a110a4a 0x7445b40a38f22 0x25042138c53093e))) (q (q (w 0x1b2c05d8635050a 0x10ac46a8791086e 0x645a984a1165e 0x1e9c3e1856b01ce) (w 0x20d4539880b1082 0x1b3c41b89d71872 0x1b24280855b0d66 0x14a46ee8d25022e)) (q (w 0x5c00f84ef00d6 0x1b3c42087c30146 0x45c46a806d0d66 0x13bc2948ddd1a4a) (w 0x7c035862f0066 0x2c840198053002e 0x42425c401d803e 0x33fc2c181a08067)))) (q (q (q (w 0x92035c4ef0dda 0x17bc07140a3821a 0x13bc67f85830112 0x33610e8de48113) (w 0x275c50282ab0ce1 0xfbc1f487c30e7a 0x12144208837107e 0x2222071c3a70daa)) (q (w 0x39a071c0e31a8a 0x1b24277852d021e 0xe942af87e4820b 0x2db4280889b01da) (w 0x2504264855b0d8a 0x13bc2ea85d1137e 0x16d400c847d0b22 0x6c35b801d0b76))) (q (q (w 0x2814420873d0f86 0x18bc36a89b1107e 0x2222086c01f0a5a 0x7ec0fa894516da) (w 0x319c5b681ce822f 0x7c086811718b2 0x2502086c01d0b7a 0x26c400d88bb01fe)) (q (w 0x22ec0fd8940822f 0x742de810d022e 0x16d400c801f020a 0x222086c01d0b76) (w 0x17544df83370976 0x16d400c8591003e 0x2814086801d0b76 0x22631786d5107e)))))) (q (q (q (q (q (w 0x13fc1ca8f9b134d 0x27d4086c1090066 0x2ad40fa887d113e 0x1644296806b18ce) (w 0x2242dd85b50032 0x281441b801d003e 0x22631786d5107e 0x13fc1ca8f9b1345)) (q (w 0x226c29681090066 0x17446a283370ab6 0x642c8801f0baa 0x20dc00e85bb0b6a) (w 0x18bc36a883f140a 0x18144d140898112 0x27d408488a1072a 0x1b5441b801d0b76))) (q (q (w 0x14b404481f10c5e 0x7d445d4117803e 0x46c08b889a8237 0x41400e85bd0112) (w 0x742dd85b50032 0x43400c4089803e 0xbc477a410d8a5a 0x1f0c11f8463188a)) (q (w 0x26ba08bc6d51082 0x1c40a189a70292 0x6467f85ab128a 0x7c00e85bb0b6a) (w 0x227c2af811680e3 0x1744156855b021a 0x2ad443e807103f6 0x16ac2c88c671372)))) (q (q (q (w 0x640448cff08fa 0x7c00e85bb0b6a 0x20fc50288370036 0x24e2038c62f0daa) (w 0x219401983950c76 0x134423e80ff01c6 0x28142e8855b0baa 0x275c1a18591107e)) (q (w 0x33fc31786d5106e 0x16ec2da80190112 0xce00f852d003a 0x38e1d38cad1925) (w 0x123c07180331151 0xd0c3bf878b103a 0x22467f847d0b7a 0x7c2dd85b50032))) (q (q (w 0x20dc4eb86b70036 0x17442ae85d50992 0x18bc36a883f140a 0xce038801d0b22) (w 0x1a6c071ccb50779 0x42410f80e71142 0xfcc43f40e7802e 0x144c5d68261061e)) (q (w 0x2074163848f110e 0x226442c877f061a 0x7c277852d01ce 0x16d400c847d0b7a) (w 0x210439e86b70b76 0x175426484d11a8a 0x28142e8855d0ab6 0x164431786d5107e))))) (q (q (q (q (w 0x6c0198089003a 0x32fc1fb403380e2 0x4241ee89e10536 0x222426e80910b0a) (w 0x2ad40fa81fb10ca 0x22d2086c1f10032 0x43462c83a70c76 0x39a086c5910a5a)) (q (w 0x19241e840e78b0a 0x225c3318681112a 0x7d444c88870396 0x1cf43d38837003e) (w 0x1b5441f8a051082 0x13241c141178c5e 0x13c2e6894d0f1a 0x1d9c13a819b0a26))) (q (q (w 0x31ec45c83b30aca 0xc34163811710fe 0x14b40738d7509ba 0x16f42c8801f09de) (w 0x16ec2da801908fa 0x275c420873d003a 0x1b5441f8a05106e 0x43404483f90c5e)) (q (w 0x20fc50280710066 0x18bc2de86d5106e 0x16d400c808919fe 0x6c00f801d0b76) (w 0x16d400c801f020a 0x224a019c01d0b76 0xe9c1d2899b16da 0x28431d898e809f)))) (q (q (q (w 0x14b449b804f132e 0x6408286d5106e 0x18bc00f85bb0b6a 0x1c600e85ab0066) (w 0x64296806b00bd 0x18bc00f85bb0b6a 0x1c400e85ab0066 0xce1d38b26803b)) (q (w 0x73c44481f51151 0x379424480ce80bf 0x135c00c406b8416 0x60c400806a80e3) (w 0x33fc06f406b830e 0x1254355408992d6 0x27ac4b5897903fa 0xbe01787ba8143))) (q (q (w 0x13bc07e81b10049 0x25ac2da8472821b 0xb3208bcc9f13d6 0x46e08b86bf001e) (w 0x103c1f683851589 0x48e35d83a7062a 0x42409b820919f5 0x4ae27785091c06)) (q (w 0xaec35081410049 0x6c42808dcb0b6e 0x14247018109026e 0x3d4c0b6413989de) (w 0xfb4495813d1a8e 0x5061d381fb080a 0x50445e81390255 0x1dd4592887b043a))))))))) (q (q (q (q (q (q (q (q (w 0x2694316885f0f76 0x140427f86a10856 0xe9c2848e030212 0x4ae4bd889d09de) (w 0x50e1258dc91799 0x22520a2c109112d 0x3b40a281430212 0xe9c35582350856)) (q (w 0x7ec0914149801e 0x247478489708247 0x4ac0a48115031e 0x4ae2ad8565074e) (w 0x27040a4c0891379 0x26aa0b8c97b0256 0x26bc08b8171001e 0x5c4007812b0ab6))) (q (q (w 0x156c05089be82ff 0x25f2050c1710256 0x2842ad8de9022e 0x46a050c12b02e2) (w 0x61e4d3811787f2 0x8d421580ed0285 0x45c4be88450d56 0x4ac2ad80a1030e)) (q (w 0x263a050c17f02e2 0x1c7208bc9910286 0x4ae65c85ab0bbe 0x50e26a84db0031) (w 0x4ae297800f0255 0x10ac027800f022d 0x25bc355823501da 0x13e050855b0256)))) (q (q (q (w 0xd6c26c84bd1915 0x16ac4de8a710322 0x25ec29484ef0ab6 0x13e050804f1332) (w 0x2864bd822105fd 0x136400c88390fa5 0x32208bc19114e2 0x1182032c0650886)) (q (w 0x25ea064c7790fa2 0x1994495417185fe 0x26b40a785ed0c42 0x3f408680250856) (w 0xed46c784fd01da 0x25ec3b184ef1c06 0x13c4a1855b0a12 0x2282086c9c1134a))) (q (q (w 0xed434d89bd01c6 0x13bc7018109043e 0x4342b2897b113a 0x250c2ad85091332) (w 0x26f2071c017009e 0x250c116897b05fe 0x2512071c0e3009e 0x156c44485650236)) (q (w 0x38c0b2804f126e 0x4346f48932821b 0x13c07181650ab6 0x13e2ad80e30256) (w 0x38e2c285730031 0x4361cf83b10f05 0x25ea08dcca51119 0x16ec666412b8112))))) (q (q (q (q (w 0x61e00b82a682ff 0x215a0c7c01715a9 0x5c1de4191802e 0x67600b8be68337) (w 0x19020cfc01711a1 0x5c47c41a1802e 0x6c600b8cde834b 0x181a0ddc0171a75)) (q (w 0x5c5a741c1802e 0x73e00b8ca88397 0xe4a0e8c017127d 0x5c4ad41d3802e) (w 0x7ae00b8f4883bb 0x19520f9c0170c85 0x5c79a41fd802e 0x83e00b82a08417))) (q (q (w 0x12ba10bc0170445 0x5c1814219802e 0x89600b854c8447 0x962001c0170005) (w 0x5c1e24227802e 0x2ce00b80b2845f 0x612022c0170089 0x5c2a04185802e)) (q (w 0x5ce00b8172846b 0xd2a11ec0170b51 0x5c0c4423f802e 0x90600b83868313) (w 0x13820dfc017037d 0x5c0314259802e 0x45c2bb851a802f 0x45e18a8e1880c7)))) (q (q (q (w 0x26f444e808905d1 0x25ec4958265935a 0x4ae09589bc84db 0x20e04280831085) (w 0x1a040af84991f45 0x21611484dd01a2 0x20e03c80831609 0x21ec11480850829)) (q (w 0x2040bc817b0106 0x25944da8a83034e 0x1e6c39c87990ef2 0x2060fa83b31f82) (w 0x3b41eb869b142d 0x151c45e80190102 0x198c0dd80bb1936 0x14242778e03134a))) (q (q (w 0x26644de889d009e 0x9b4095897b1382 0x81a040c9431256 0x26f42848e03029e) (w 0x2064a1808112f6 0x250c040822d02e1 0x9944bd4081937a 0x3114264817c8107)) (q (w 0x1eec1f781a70ba6 0x1d9c18e8739140a 0x21610083a510a6 0x25ec05d89c31179) (w 0x26947e08a590f76 0x53e040889d074a 0x3e84039cca700e5 0x3b407780f11906)))))) (q (q (q (q (q (w 0x2c2404287bb0eea 0x164406f89a508fa 0x2ec2968b21117a 0xe944da8965009e) (w 0x24ac09e889d0402 0x20409589c1029e 0x1e94095c97b1332 0x20c495897b027a)) (q (w 0x269471c892a8107 0x186c4dd807905fa 0x31f412089dd10f6 0x4ac04186630b56) (w 0x26f444e8081074a 0xa3404a819c8103 0x39c67d80df0262 0x8f410f810909de))) (q (q (w 0x2044a1810b12f6 0x30415c89668107 0xbf421589e4812b 0x161443d84ff134a) (w 0x2c8467d80df043a 0x48c0fd892b027a 0x2ec4e088bd074e 0x25ec044810909de)) (q (w 0x42c04180810332 0x26644de89ad0c4e 0x99c1f685808107 0x28605089bc8113) (w 0x30f2041c0810106 0x16dc27781391b96 0x2044bd81370a5a 0x151c446410b8106)))) (q (q (q (w 0x14b43318c9b01ce 0x250c040808309de 0x1b1a073c97b137a 0x326c10e81410d42) (w 0x18ec43d87bb0eea 0x26941d3862d0f82 0x42429684ef1382 0x20c040804f16da)) (q (w 0x39c08588bd1332 0x20604080a112f6 0x25e2041c42b1561 0x2322050c0810a56) (w 0x39e4bc800f0d82 0xdd2050c0a10102 0x13bc299813d1182 0x48e119891c8217))) (q (q (w 0x1caa044c1fb0111 0x193440a812b8dd2 0x62098cb090a46 0x332a09bcc9f19fe) (w 0x1e8c58e41399b96 0x5440ad8138827b 0x14cc27a82ff1696 0x29e209cc6c109de)) (q (w 0x21444e6842b086e 0x13bc29981090d8e 0x24e4007893b0d82 0x5060858165122e) (w 0x50401984c3065d 0x251435e824b062a 0x59449d8939122e 0x1c520a0c10b001e))))) (q (q (q (q (w 0x267418a83ed03f6 0x53e49289af116e 0x99c45f813d134d 0x148c326812a827b) (w 0x22d41258e5503aa 0x4f435d83a70112 0x2144434089862a 0x164423e80ed0212)) (q (w 0x5fc22580191996 0x224378892d114e 0x4dc30d8141029e 0x2ec360810b159a) (w 0x1f4c00d850909de 0x24ca042c00f0a66 0x214175408982ca 0x25c47c98b2a8217))) (q (q (w 0x1afc3768afb0cba 0x4f41d381308257 0x1af41258e55091a 0x3c18a812b12e2) (w 0x42c29980850112 0x38c2042c0850246 0x24841f683a71cbe 0x3144c8898f126e)) (q (w 0x2ec09b81391166 0x14cc00787d302ca 0x3c4b9810b8472 0x42c2e5896e8257) (w 0x4de08589708263 0xe9c09b8f090245 0x24cc0958131018a 0x2840b280850216)))) (q (q (q (w 0x141a027c04f0102 0x3c4c11740818d36 0x27e2050ccff010b 0x92085c58703d6) (w 0x2a404d412b827e 0xc54133860c8137 0x4de0f982348263 0x24ac69487a31349)) (q (w 0x26f450c89ad026e 0x24aa09bc9431382 0x164463a41398262 0x12547c68680827b) (w 0x38c44687710866 0x14520a0c1090722 0x1e4c4e78c29057a 0x54633189a51cba))) (q (q (w 0xc5466c89ad027a 0x13c4c583711256 0x33640a889ac82b7 0x546027898b062a) (w 0x10f43138c2b0271 0x262c2c8813d135a 0x27445034139809e 0x1e4268843d0c4e)) (q (w 0xc340dd887b135a 0x13c4c581391482 0xc34163413982b6 0x57c026887a82bf) (w 0x4c43f4892b0fa2 0x262c21e8627140e 0x182c16f404d809e 0x83c206897b142e))))))) (q (q (q (q (q (q (w 0x1a740a8892b044a 0x1344d686630376 0x1bdc09c88bd0b32 0x56c2e1804f1316) (w 0x189c5b08d7c8263 0x4c44de4139887a 0x7f2098c943026e 0x36f478987b51b36)) (q (w 0x49445e89bd19fe 0x4c44a183711256 0x262c4e0876312f6 0xdf46be4137809e) (w 0x134403c843d0c4e 0x36f40a08a1682a3 0x84c209819b0cd2 0x66c3348b3b0c6a))) (q (q (w 0xe44111888d0826 0x15944bd889d0212 0x5066de82130ab6 0x20742358d7f13bd) (w 0x183c39187310d0a 0x205440c824913ae 0x108c75d8513155a 0x26b4784865d0c4e)) (q (w 0x165c09e850d0e3e 0x26d44b285910b26 0x262c35d8127023e 0x2a2c7e0413d809e) (w 0x1aec50b89a50dca 0x1b9c398841a82b7 0xe043838c850b9a 0x108c42587730ffa)))) (q (q (q (w 0x10f4313826706fa 0x50409e815b135a 0x49c08f89b512ca 0xdc44958125117a) (w 0x26f4027898b0d76 0x4de09b89430262 0x26b40f4859102a1 0x6c40dd887b0716)) (q (w 0x84c5208411061a 0x262c08c8125117a 0x134409c413d809e 0x21ec2c889ad00f2) (w 0x1a9c12f871d142e 0x24ac70f8e8b02be 0x13c4c589bd027a 0x4dc09881191286))) (q (q (w 0x4de78781848263 0xe544e088f112f5 0x73c45e41398262 0x26b209ec5910b32) (w 0x31540dd887b02a2 0x6ec20941418826 0x22f4092804d135a 0x8fc495813d0282)) (q (w 0xecc44e821f137a 0x250c027898b0272 0x88a026c131072a 0x4c62098dbd01c6) (w 0x2c92051c0fd0145 0x3d9a07ec81f1436 0x1bfc071413980fa 0xc2c6f2811a827b))))) (q (q (q (q (w 0x4f4084814b07ba 0x46e02683f90b86 0x1b94555848b0549 0x3a41d483eb0e3a) (w 0xe9410089b512ca 0x159435d804d062a 0xbc60f40e99382 0x11f4712878b1d0a)) (q (w 0x5ac09c818d111a 0x7a405281770146 0x26d44b28a1303da 0x164402683a50402) (w 0x13c4c585970b26 0x21ec07481190422 0x25ac4e085650f82 0xe942c885930b2e))) (q (q (w 0x13c4c5892b12f6 0xbe02683f906fe 0x47c1f58249163d 0x2b042ee86e9100e) (w 0x15943ad8cdd1aae 0x26f472d89c10d76 0x26d4495897b005e 0xe94100804f1316)) (q (w 0x213c0ca402f809a 0x7a400a819d053e 0xb3a051c1350422 0x2234049865704ba) (w 0x62c0c681870432 0x29c05280a3004a 0x8443ae81ed03d2 0xf7c2b287c110f6)))) (q (q (q (w 0xfe44de896b1382 0xe9401781350332 0xbdc14c4093809a 0x2b0466b86e905aa) (w 0x270435d85650eb6 0x24c2c889bd1cb6 0x724017834d12f6 0x1341d28201136a)) (q (w 0x15943018760805f 0x273c25540938402 0x1ff408e82f70492 0x17ec6ab8cd70bba) (w 0x1aec2b2860319ba 0x28e2cc83a50402 0x23bc2f78ab7030d 0x2bec3da82910cd2))) (q (q (w 0x33fc3768a19097e 0x25ec05189c10ec6 0x22f405b892b137a 0x1344da8965005e) (w 0x22f2017c04f1316 0x27e41ca80850e16 0x25ec3b1858719fe 0xf3c71240859316)) (q (w 0x297c2b082450492 0x1aec18a82fd0f82 0x28e2cb8593074e 0x9ac55680d50d3d) (w 0x275452c8ae90a26 0xc5470987b90f76 0x4da053c3a70d76 0x135c0548b1107ee)))))) (q (q (q (q (q (w 0x21ec3c5847d111a 0x16442c985970146 0x22f41c8820912ca 0x2144e080a70be2) (w 0x24ac44e89bd062a 0x13c4c5804d005e 0x27c04a40a3936a 0x223407181190122)) (q (w 0x42410484a10f2a 0x49c06a8734813f 0x39fc6ab85dd0ffe 0x21ec04f878b0ac2) (w 0x29c05180fd0fee 0x1aec4da89650722 0xdfc2f888bd074e 0x26f418a80851382))) (q (q (w 0x13c4c5802f113a 0x25ec02683f91256 0x1d8c2c380a0810b 0x4243928094813f) (w 0x1f4045811a812b 0x27c101887b03e2 0x26f402681fb117a 0x70a045c02f113a)) (q (w 0x60c78980910b0a 0x22c7878967012a 0xbc44e81090182 0x22f4101887b03e2) (w 0xfe41bf808503f6 0x42a042c97b009a 0x27405f40958ec6 0x16443df81ed0e92)))) (q (q (q (w 0x134417e80fd164a 0x24408d409d80f2 0x27443d82950272 0xe9c1048135027e) (w 0x26f404280951382 0x27e026802f113a 0x332475882490839 0x1cf44e78405065e)) (q (w 0x1aec40387fd0f86 0x392c20e40a1874e 0x1eec3ec89cf14b2 0x19bc73f87a90f72) (w 0x1aec2cc87f70142 0x115400040a1874e 0x273c41d850f138a 0x1ea43dc87bd0fb2))) (q (q (w 0x16643fb866f1ac6 0x28da000c3a70d76 0x143c17882f70872 0x1ff43e189cf0812) (w 0x27642b08001100e 0x2843488697062e 0x27c45e85990fee 0x2544e086bb074e)) (q (w 0x262c02689b512ca 0x26f4017889d009e 0x64bd8085069a 0x2442ab808b0255) (w 0x7ec45e829509ba 0x26f4017889d010a 0x134000820310f6 0x10f40ae400192f6))))) (q (q (q (q (w 0x35e478e836a805f 0xba026c537045a 0x1344bd402f8c4e 0x1360008999137a) (w 0x269450586050ee9 0xbf403c889d074a 0x2312026c04d1286 0x8ac29b8d791e3a)) (q (w 0x132042c87b12f6 0x44cc85371412 0x266423389bc809b 0x3254026408b8002) (w 0x44cc808b12f6 0x26f40008999010a 0x2160f183f6809b 0xabc6d281ad1119))) (q (q (w 0x13645c985e88117 0x8844de808b1e3a 0x22e0008999009a 0x134045857b12f5) (w 0x172000c0011332 0xcca026c12f06e2 0x8ca02ec32f1f16 0x59449e408b9ca6)) (q (w 0x2560b289388123 0x24ba04fc45d1281 0x50c27240a18c66 0x2de2e485d08147) (w 0x2fe00786330dc1 0x2032050c00f0141 0xfec4d140c1862a 0x3a405f892881d3)))) (q (q (q (w 0x27c2f9800f1356 0x470386c1009e 0x3040b288a8813f 0x27e04f8978817f) (w 0xfb44b58825116d 0xcf45b7801881d3 0x14d407ecd790b4e 0xcc47488aac8237)) (q (w 0x3efc766411d862a 0x108c1f58513108e 0x1aec10085650b02 0xb2095c267074e) (w 0x1f442b0837d0b8a 0x4743c987990846 0x4a43d5402d8256 0x3f9c50a82b51036))) (q (q (w 0x3041258f091caa 0x22c48b8095062a 0x2440f3862702ca 0x246000804f0be6) (w 0x202463885450ad1 0x7ec6b98df503ae 0x367c45b8bef0942 0x3a42c888250032)) (q (w 0x26bc67f896b1062 0x14e44d480910036 0xc5430d804f0be6 0x92c35e808b124a) (w 0x3c4b983e51e76 0x32b204ac001013e 0x3b342e38e4518a6 0x165c0ed878b014e)))))))) (q (q (q (q (w 0x17cc4d4801b0b26 0x192c32686bd009e 0x92c30d83150b46 0x14e449887ff0f76) (w 0xe9c7e0873d10aa 0x22c4928091012a 0x3c4b983e51e76 0x390a053c001013e)) (q (w 0x92074c3590d16 0x4643aa411d852e 0x47401387b30e5e 0x337444b81451526) (w 0x2ba443980a71c76 0x1e843f387ff164a 0x53c498864d0f76 0x25437b83a70b46))) (q (q (w 0x186c79d83150496 0x22c1f286c1124a 0x3c4d489730a72 0x27c02785f30036) (w 0x62013c0910002 0x25667f883118de 0x269c35d83a70059 0x47c09388b5012a)) (q (w 0x267c18a8cd90182 0x10f4313801b1246 0x14e4045804f0be6 0x27c0008091004e) (w 0x164c2cb86ee805b 0x42407c8cc2812b 0x2714443811909ce 0x339c04a80930a2a)))) (q (q (w 0x1f9c40a8b2510c6 0xe9c31d87bb0f9a 0x1b0421e86270036 0x17cc1fd80010a72) (w 0x12fc00c4095809e 0x2544968cff1062 0x14e4045802d07f6 0x404f804f0be6)) (w 0x16c0270122 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16643981365),(1,66498779175494311507755060),(2,421967749017640905964235237204143015870468),(3,1491011),(4,68010268680586249578455185),(5,999919528296767638),(6,4464580473187998277668),(7,2040039),(8,15033172055),(11,8892330543261265666193),(12,14631420108),(13,67),(14,1761401),(15,1736825),(16,113945870707168114622603293),(17,1139532216055480524),(18,9798992004),(19,65977543565365),(21,170161290386927467331837613773944632303633),(22,117106042216501),(23,3800421136335905357832),(25,864776898751209525),(27,589413590693635770808459561267767147560965),(28,139103322161207),(29,16711950388),(34,990910679572996148),(35,139102516093015),(38,972883634666340484),(39,14429388853),(40,2454434036764687149841103202787334),(41,1581108),(42,1396149973036736519),(43,3456759797294058327420343978062528156147007492),(44,103374594981762691779411975),(45,130870832181755330613927989),(46,51177630859696522260670086447704023046),(47,864778000343506977),(49,1085491219751690453),(50,69520577152638178315796614),(53,5111763970089793090160534366593148),(54,16912449588),(56,1085487370991141009),(57,3300759405653483882031283557946767996256141316),(64,1130524467246309524),(65,59543433975687565199802376),(66,4888612898608099765847475249963153),(67,65289853517990023437983796),(68,16711843904),(69,2039991),(72,8053588021),(73,37782510954693659789369373),(76,4888600509535820735277076468244532),(77,4219253766396932070222623862227076),(78,396188872907111476492289441809),(79,16107110453),(80,136905305628885),(81,8855450585157538005196),(86,8523413693229088104591),(89,596749968981847515467665702964),(90,100609676443681),(91,58488547095799759462919605856837566492),(93,14430150815),(94,36574286124864630124109855),(95,75261461906056553014157365),(96,463918594066391071),(97,716158662146629732),(98,138555176222816),(100,1052320973002253936849722933256),(101,1130506872912248884),(102,8892253978219175354504),(106,166648580919173126),(107,933444573017588635725461889053),(108,14362001472),(109,7707625164623922361790234163109941),(110,4612122917624860950560),(111,1117015317564457080),(112,66801047699485813583093813),(113,121510330744989),(115,16712073432),(116,31243054257749664351880279084922284119049416048662),(117,66196547783641049131622548),(121,126112335646474244),(123,1071983719806713927),(124,972863841242325125),(125,1008893187613794337),(126,8892344072205713539231),(127,309521583738535040335841853471),(128,123709353992325),(129,117107988783156),(130,118211795853364),(131,1130504672546816052),(133,1139544862318305437),(134,14610384314609596538926),(135,14295408692),(136,604181237028121879175312220212),(137,67405473472649639308132485),(138,14228062310),(139,1387164214258737172),(141,9187564039926906618015),(142,9002984002597694783620),(144,3925101313739088668210543277058318757783666719),(145,16711843894),(148,15975348772433643823140),(150,10671546500),(152,596751481356737748658365374612),(153,65289853135181856356442165),(161,123709689569425),(164,1139547059596730488),(166,4237626198995285220980826199829189951743983624),(169,137455128617137),(170,959349742952816692),(171,1085489568940482612),(175,132504104657041),(176,479170744280113570200073380019597446930463),(177,96718530149646271223537696),(178,2040001),(179,950360687451996212),(185,8301994206005082431516),(192,1071983719806976166),(195,12483674284),(196,69822218365786768201179268),(199,16845750444),(200,103915527053364),(201,6715317461001022382108),(203,428375616455404435738861903924),(206,16175055020),(207,1139514621923090484),(208,9335137992516784791700),(209,7859159749997756579892),(210,7859141735599918260276),(212,1130498624762978356),(213,1085491220020109457),(215,2535600813985710066003550241194002),(217,932333094467485838),(218,1387177408666705956),(220,849258000516273619971831595074),(222,124825501864207505133060100),(223,62568700305553945506390068),(224,8892127868083760144436),(229,8523413684433733386406),(230,15237447501880391680031),(232,1139543211775852596),(233,783720903834050612),(236,139104395993295),(238,828757999954927668),(239,5071174395708444607062881718141068),(240,36574286156377732216512529),(242,117110270623796),(243,16710942784),(247,67103426606785008493543566),(251,1139528365683712054),(255,4612231011163414175761),(261,1139548158973821085),(267,106115221397649),(268,132503634845841),(269,1013430876934512799),(275,1099002018432221341),(280,544999333767733286),(283,4464634540024033370134),(285,3726512548007251181576),(287,1085473625350602909),(295,69823804902882792161992756),(296,2150158270771006118240178636439596),(297,1085491219751624864),(298,95118829854772),(299,940940819941250617650820399181),(300,8892366572054458662940),(301,11544076420),(309,11363757335096324431892),(311,262470492369517728868474404903),(314,14020088505352818434077),(316,100067236438150),(317,4612231011163414511633),(318,1711473419906539573),(321,17614197988487021086148540720000385068),(327,544741073306250971324034293813),(328,117112150016204),(330,918834939969118353),(337,117110606323764),(342,1585320400450224159),(344,1032479775533247791200620224529),(349,8043753310768690602117),(353,37783433413497283649462305),(356,93091900341310668878880788),(361,106391228158810043718033436),(363,15503990991),(364,9297978754047796494389),(366,1085491219550290113),(368,122112945239820544887889958),(370,3456759802611396243640586916833859183545827332),(374,76472786333895349449113686),(378,11806208971389616259089),(380,117660696969302),(381,36573843258876828269674513),(386,139103322144832),(391,4464580474287509905446),(392,67404403669591296861577303),(399,12282388532),(400,130879429445378483172073525),(401,12013690932),(404,2924897),(405,1013430326977495200),(406,1387141674136010772),(413,1085494518890537153),(414,68010305574074396729147551),(417,1711506409751666741),(419,9002839868169239298100),(420,9002857882567748780084),(423,1139537163924217958),(424,72845455315073572302602373),(433,1540401502701936647),(434,114861087508186733451255816),(437,1085491220154327233),(438,12416639028),(439,136901614297140),(441,12101532540046865457160),(443,4612231017758336589856),(444,9002839868166621372477),(445,16711622708),(446,1860043277261791287),(447,1116998273120780341),(456,120410818732189),(462,131956899324108),(471,1085491219885859020),(475,17614238573113873849913672600012554271),(476,37783211994024354503122976),(477,62568405198181712555810952),(480,9002853371271070253108),(483,6287809446716622978699781021671442),(484,106115556941876),(485,131949717823575),(490,990909030104334388),(491,5111771402567281864138860839272596),(492,8191286701821508370567),(493,7084401006900166230069),(494,5111711971772292256281481385705525),(496,15089999660526313381934),(506,32038895686787773401235486),(509,3800484190579650388021),(510,59243416400315122732539956),(511,37783396443450691679297544),(513,1013431976244936897),(526,14648255077280829923332),(527,3300679087050905483648842515164069532507717638),(530,76170813110890174182817844),(532,15034138720),(536,1459221259950268420),(538,13691822212),(541,1585320401456832529),(543,11437373171306787676191),(544,20771641868170936860701083576398135300),(546,1071983718196207782),(548,93091752515155400356765716),(551,117661570228358),(555,25233956985),(556,1585320401322909713),(560,6653363282440614524880624170696712),(565,15053020595190753755202),(571,130870499910675673597255727),(572,11363739322896838205445),(575,99143871166988697640960004),(584,206724293140567),(590,15237402456538739040278),(593,12986944727088997343261),(603,7637744768020833730696),(607,2072783),(615,3300680450672716323361681983706974225602592773),(617,51511499737896381262093986644911071263),(625,100059853537332),(630,123709353918621),(632,14020088513051010891868),(635,1540361928605098054),(639,990910679573102740),(649,1387177408398270509),(651,114852565098913881763053613),(654,14020088509750529450037),(655,6711410740),(673,1072088114392736784462169677853),(681,959372835784204340),(683,936836143399403655),(684,1013430877135978650),(702,8781690626611434561671),(710,1139534415145738326),(720,262472306053458110236139733022),(723,8302021240249243664543),(743,1139533865389334624),(759,1884387),(761,14362280022),(765,37782510923156367232720925),(772,1013431976446238880),(775,3514697),(776,8781695141208057626801),(797,1032507282617142321776377167925),(802,1589827846287966216),(807,1639370194458083372),(816,201218077605934),(823,58492522495126516876928229926137987103),(830,4612231007314452406301),(834,1711436585126035516),(837,1540284404982276118),(867,73752444949314405359919252),(868,16443416628),(881,14429904948),(885,139102986608828),(892,37783396461468940560269372),(903,45639348046437999524069408),(908,13909313462567795408951),(913,1751936540138848260),(916,1787965337157812228),(919,1823994134176776196),(920,1842008532686258180),(926,3547445),(929,3318029),(935,3252501),(939,1022632168038130917407990407206),(940,130870499910676773444444213),(950,1130522268021588116),(952,1130524467044843668),(955,107598678076774687773048885),(958,3547433),(960,14499618272979467206722),(961,1783483730447679532),(963,1819512527466643500),(964,1842030525603495980),(967,32038895664264827462058000),(970,436896997912608790),(971,117108525670452),(979,3547447),(980,1585320400987480096),(982,118780872923779590154469442),(983,64381166666242057993084980),(985,7969709594656583590021),(992,436899745752383505),(993,3547457),(995,3252549),(996,3318085),(1004,14610298737421724516418),(1010,29233467219287264427907096284066134673465280823316),(1013,3514711),(1020,68177841971287),(1029,3416421),(1032,4612230989719984816164),(1033,3800484190578844942344),(1039,1585320401457127441),(1046,101167351906356),(1057,262463237744594294381683556356),(1058,1134992872366907445),(1062,7084401000295847854108),(1071,15385052987364913676341),(1088,123709756710964),(1090,12282224692),(1105,118211795779636),(1106,9002839868169843277876),(1109,959367887646392372),(1125,262470492037476332793661702193),(1127,11437373174605322534943),(1136,118761551192116),(1137,139102986403892),(1140,66498779337639291457347636),(1143,139102986608813),(1146,37783433390982034291671069),(1154,1396146124410314759),(1157,959351393092788276),(1160,139102516387892),(1165,864726316451528734),(1188,4464580473187998277652),(1189,64382863906313925882445969),(1190,4612231011163079073852),(1192,4464580475937247166496),(1194,36573843258872980180303901),(1205,2072798),(1211,299616552193177004301131112470),(1217,1139534415145648214),(1232,136903694671924),(1243,14648255077280829849604),(1249,11806208974138932191261),(1250,1540287703718486098),(1251,30528586971505176942649375),(1254,972895731106570438),(1255,3383639),(1258,3383607),(1259,3416445),(1265,1540282755446104086),(1267,1396149973036736534),(1268,11437373172956055117855),(1271,16711876660),(1278,4612230989720118878237),(1279,14362878038),(1282,3514721),(1283,103372308125947652242915350),(1285,1333121018596032520),(1286,8302007698110052204680),(1288,1441220604597608465),(1291,16779190503),(1292,16980517095),(1298,106113676853276),(1302,6789117977787597226120),(1303,11363739315200122454036),(1307,262470492037476332793191841836),(1311,25233924197),(1313,1013430327178428571),(1314,32945590051500394952376348),(1319,16912425077),(1322,10537312308),(1325,25233924149),(1332,88517128732700),(1334,1135030815450980476),(1337,3383655),(1341,123709555343519),(1342,1712335),(1348,563017031751532604),(1353,7969709598504874287239),(1355,31434469665966105446055953),(1359,31435650392705809076453384),(1365,309521886338924839761984585760),(1366,11363716799950899028004),(1370,1585320401456848913),(1377,106114684551229),(1380,4464634540573453484049),(1389,1966185),(1395,12685090981),(1396,1396163716932059143),(1400,138546787033125),(1403,15973703839),(1406,1396146124611698710),(1410,1333121018595950600),(1412,15385147562958699069493),(1416,936835043887792261),(1417,136904768659640),(1421,36574286156395325073899537),(1425,15973728443),(1426,1441205211435073553),(1434,12986944727638753157151),(1440,36573843402994766131421215),(1443,932341340871843994),(1444,72845455265533977341075592),(1452,124826092160020613624684570),(1467,972878685320429701),(1471,1040432681274720431),(1476,36574286156393677283016726),(1490,106115221422141),(1494,58488567378209363114481932416573603872),(1496,13208364209916567281702),(1505,963870386419851397),(1511,1612345298226176038),(1519,9002984002601855557765),(1522,9297978754048064987190),(1548,4464634540572312649736),(1551,122113314174702019078783005),(1553,1441187618913247249),(1554,13208337187768711561271),(1557,122058140213407),(1561,1711506404651393084),(1562,1613965),(1567,131945019637790),(1570,1441187617906622493),(1571,604184562607310149860105363604),(1586,1585320400316006429),(1592,107598678058756989990314020),(1593,1441187618577834016),(1594,16175128798),(1596,1333122668668682257),(1601,11806479192865621934111),(1605,137455128600798),(1607,4464634540574460379144),(1609,4464580475937112850464),(1611,869294795519344656),(1613,1040450275608510671),(1625,15973769438),(1633,9002984002601855647876),(1634,1396163716931960851),(1637,73752518749803148616515732),(1644,463918594066366486),(1645,12987070831176427241489),(1651,12101532542246559785030),(1659,55617340012301285031919703),(1663,139104395894989),(1667,13134644787616005505101),(1671,1022571721747150195295640870967),(1676,1540282205959020614),(1684,1396172513025105942),(1685,72845418304491284816035976),(1691,257522661627167870579594543126),(1692,137452846440607),(1696,4340886313112791804416159038275616),(1700,37783396443450693290024989),(1701,13208337187766832455727),(1705,972878685320413319),(1707,2535588431865492539136796390588438),(1708,137454457438383),(1712,8302007727800624390277),(1721,15237447501881062907935),(1724,8892344072205713907872),(1728,4612122917624860639254),(1757,15973752991),(1758,16174932127),(1766,1022438075987951764),(1769,1585320401457225760),(1778,72845344589573134576918664),(1783,3080313),(1785,11806353092076257116189),(1786,3579082729298489434143),(1793,119311306784854),(1794,16711884886),(1797,262463237744553761983627837444),(1802,12101532540046865457220),(1806,37782842856461102850752541),(1810,119687567288493311217205314),(1811,1071983720074371111),(1821,1540282755446136851),(1833,16711852215),(1838,1387164214594281522),(1840,12987070831177568575568),(1845,10920940921527000735752),(1853,4464580475936642932753),(1855,1585335794821341216),(1857,17614238573116594006839822205619388460),(1858,14647106643980540108804),(1869,103374078517964625997496327),(1870,6287809439765410196378456122703894),(1875,1333122667527708677),(1877,123705862897680),(1881,88521356574736),(1884,1477237858221195271),(1904,14020088505352482988085),(1906,12987070831177568083997),(1907,1139528366354800704),(1912,88512699531280),(1913,37783396443433098956726304),(1915,88521222651934),(1916,123705863176220),(1920,123705862881296),(1927,1116980128896811128),(1929,1117015316825890936),(1938,3657466509564609364549745593785629328673931268),(1948,1477237858892283921),(1960,1333157305701015560),(1963,12986944728737727643665),(1975,67405731997284298554245260),(1984,66498779238544706290983045),(1998,1022438075987558469),(2013,1010196854899879905402200621122),(2016,1387164214594297909),(2017,36573732709031619754123286),(2020,101167352037535),(2025,1603345245797105669),(2026,9335151503865019850935),(2030,132505044115615),(2033,16980386011),(2035,1612345298226176055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733710 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x48c04ac3fb12e1 0x40488027005a 0x46a013c04f0be6 0x79c05f802d842a) (w 0x27c000804f0be6 0x29e72989168123 0x3c4ce89c7116d 0x2fe02785f30002)) (q (w 0x2fc06083fb1169 0x24406283a7005a 0x17cc04f80010072 0x6201cc04f0852) (w 0x24667f81d91fc6 0x3bc07882b11c15 0x1dd41f783e904d2 0x31e454b88130476))) (q (q (w 0x64c431807905fa 0x6c0f882210456 0x13c2f98927074e 0x249449185ed0496) (w 0x156205fc001001e 0x64148856b1486 0x229c05f8d7904a6 0x244062808b005a)) (q (w 0x186c01c8165014e 0x14d4360809f0db6 0x402780270852 0x48c04a8088804f) (w 0x13c2f9800f12e6 0x26ba000c0270002 0x11c4484027869e 0x744c4402d913e)))) (q (q (q (w 0x13e2c689348073 0x2632044c30512f9 0x74000404f809e 0x24600e891e8117) (w 0x1adc31c863d0eed 0x7445840958002 0x2fe00e8934813f 0x316000801d01b1)) (q (w 0xeba08dc01d12fd 0x7dc496412b89b2 0x4de7738944825f 0x158422d84870d09) (w 0x160c0114139899a 0x13e027897e8047 0x261209ec01d1301 0x11c044413f8ff2))) (q (q (w 0x3eea044c5cf009e 0x164c73041418ac2 0x35e419e836a828b 0x21144a4414b845a) (w 0x53e00080ed0212 0x22220a8cc35038d 0x407681090592 0xcbc06a833081db)) (q (w 0x49c0adc0010d6e 0x38ec079415d862a 0x20d44e787a700b2 0xc54198832f0062) (w 0x296c420873d0d6e 0x143467340318002 0x1d464740599c4a 0x1d600086b709a2))))) (q (q (q (q (w 0x87c114859905a5 0x85407e4165944a 0x16646a440fd8a6e 0x42a0b8c0010852) (w 0x17bc7ea410b8d8a 0x1c4414888ef07b6 0x42c4b584bf05da 0x5e637686c519fe)) (q (w 0x269a0bdce7b0001 0x202c42089af0642 0x5f641a8a73106e 0x44588047117d) (w 0x4dc000417f8116 0x1bac4c641378116 0x1d64467839501c2 0x1b3c42087a707da))) (q (q (w 0xc54000808b0d6e 0x86403581b281c3 0x16fc26b80a91646 0xe5443e894b0032) (w 0x269c1258fc118f2 0x1cf43be82090722 0x5f4331814f1082 0x4bc09b80e102fe)) (q (w 0x435b808b0d9e 0x3bc078800480d7 0x1124622847707ce 0xb442282011be6) (w 0x6c4c689bf00d6 0x210439e87a70f86 0x4bc09b8315027e 0x435b808b0d9e)))) (q (q (q (w 0x82c7ee8018800b 0x1ae67f86ed0722 0xa1c13f805708fd 0x2ab407780f10f92) (w 0x307c4aa8c451f82 0x224410083a50892 0x14023803900d6 0x1cf43d387c30036)) (q (w 0x4fc41f860f1082 0x4dc070817f062a 0x1adc04586cf025e 0x11c4c140058002) (w 0x10a4045800114da 0x4dc070817f000a 0x16000808b025e 0x34517805d083d))) (q (q (w 0x16641f98e3b078e 0x6c35b89e9087e 0x210439e877d0f4e 0x22c09f8835139e) (w 0x241406c83150002 0x1b3c42087a70116 0xfe418a80010d6e 0xc42c8819c801b)) (q (w 0x26fc0988395079a 0x2634006817f0426 0x4045802d0212 0x342a189a6801b) (w 0x1adc3678841131a 0x40978005027e 0x11c06c400d8116 0xfe4000808b001a)))))) (q (q (q (q (q (w 0x14dc0a5400d800a 0x9c19d89be80af 0x4045812f0182 0x15dc53e80a280bb) (w 0x86c02b8a7b0b4e 0x8b429b805d02fe 0x34214804f0112 0x4045800507f2)) (q (w 0xe9c7e08980800b 0x210439e808b126a 0x120c2438c8e801b 0x50407482811dc2) (w 0x3543c4859715fa 0x35c1f583e70062 0x16c1d3826b1022 0x273c41b89d70036))) (q (q (w 0x2ba439e8513106a 0x1b3c42087a7062a 0x17e2027c0010d6e 0xf1c349893908f2) (w 0xfcc71d8b890882 0x49421f85990cfa 0x210439e87a713d2 0x13c41a89cf1016)) (q (w 0x20dc4eb827d001a 0x400286b70d9e 0xa403a814c80af 0x43474e8e8508f2) (w 0x3f0408b8129036a 0x1df43d389390496 0x15c28983151016 0x13c00d88410e7a)))) (q (q (q (w 0x20dc4eb827d001a 0x400286b70d9e 0x10bc74d80f2801b 0x217c19686970632) (w 0x1df441b824b1cba 0x20d44e788410e7a 0xa600086b70d9e 0x245c1d380d71246)) (q (w 0x1b3c00d800d123e 0x400286b70116 0x24d40998980801b 0x13e29b80010116) (w 0x9401f84ed1129 0x3bc5348d5302ea 0xf9c55683c701a6 0x9ac0a7813307d6))) (q (q (w 0x1e9c02d88cf074e 0x1adc36788410e7a 0x10a429b86f70002 0x3f0202bc3150116) (w 0x51c49c80e5051e 0x3be42bd816f1aa6 0x4365837f1112 0x3b404584290a6e)) (q (w 0x14407783c680b7 0x10fc1f9805b0592 0x1cf400d81c913d2 0x21043d3831515d2) (w 0x34214804f00ae 0x1b3c41b89d704fa 0x1b2c002837f0d6e 0x2502028c08b0002))))) (q (q (q (q (w 0x15c02888a901fa 0x275c13e837f009e 0x1adc36586cf106e 0x342148001000a) (w 0x4cc491404f8116 0x10a429b804f122e 0x14000808b001a 0x279c02a815a801b)) (q (w 0x13e18a873d0f4e 0x3d5a028c3f90189 0x95c3c78a3703f2 0x210c34781af1d4e) (w 0x2bf434585111c76 0x49421f859907e6 0x1df43d3801b13d2 0x20d44e7883713ae))) (q (q (w 0x1cf4289883f140a 0x435b86cf1082 0x3a9c03a878e80ab 0x47c74281af08f2) (w 0x6c1cf810d1d3a 0x144c18a877d0f4e 0x1adc36788410e7a 0x158406d40578002)) (q (w 0x1a2c1fa85970a3a 0x15c0ae804f0062 0x273c41b89d70036 0x210439e8513106a) (w 0x15400086b70d9e 0x193c1dc846a8063 0x1e41028e7f0f52 0xb54410876b1832)))) (q (q (q (w 0xc3c12487310e46 0xc41308129198a 0x144c41f8a050036 0x1e9c18a8ae90e7a) (w 0x435b86cf1082 0x4a402b403180aa 0x210439e824b1f82 0xc5400086b70d9e)) (q (w 0x4e428685cc809f 0x208457e864f0906 0x3c428e87311086 0x15941d9827501de) (w 0x6c02780310592 0x2814307883713ae 0x2ba439e8513107e 0x1b3c42087a7062a))) (q (q (w 0x14402a80010d6e 0x20dc405809507f2 0xc600086b70d9e 0x1df471d84cf136d) (w 0x1e0c0928835139e 0x1e9c4f483f3087e 0x1b3c420873d0a26 0x26aa027c0010d6e)) (q (w 0x16441b58609073a 0x14dc11684d3009e 0x49469480310852 0x1e9c002800d00a2) (w 0x435b86cf1082 0x94c16e404f8116 0x15629b822d00a3 0x15ac20184b50031))))))) (q (q (q (q (q (q (w 0x86c2d98dbb0aee 0x15e29b80551176 0x15c02780511361 0xc42148537045a) (w 0xc60458005001a 0x2b0c014404f9246 0x218c1148c97123e 0x22c006804f0062)) (q (w 0x28142cc8ab502e2 0x1435b86cf107e 0xc40008429123e 0x42409840578116) (w 0x16e109839505b2 0x16c01485651611 0x10a40278057114e 0x435b86cf106e))) (q (q (w 0x247c00680050dee 0x15401889290116 0x7c018800d1252 0x28640bc40058002) (w 0x2634002898913fe 0x3fa006c08b12da 0x22c4c280010036 0xc64039403183f6)) (q (w 0x39740da842f0626 0x1cf44c0824b10be 0x210441b81350efa 0x6c01886d51162) (w 0x22c4c280050002 0x22c06c800d074e 0x2018c08b0852 0x3429b89810266)))) (q (q (q (w 0xc42e182f9126a 0x36045896d0116 0xc6075894b0031 0x92c00086b71591) (w 0x9c0c48618809f 0x271421b8dcd0cce 0x346421a808f0032 0x71c0e2853f09d2)) (q (w 0xab42ad80b71f02 0x6c59a859903f6 0x20fc5028835139e 0xe5410e81091296) (w 0x269c027887d0052 0xd0c045802d0852 0x1b3c41b89d707f2 0x400680470d6e))) (q (q (w 0xa540bf4027800a 0xa41ca894b004e 0x269c027887d043a 0x4240068047000a) (w 0x9e000808b005a 0x1df443e8af118f1 0x11c35b86cf1082 0x15ec0d58001001a)) (q (w 0x3402389bf004e 0x9e000808b005a 0xe9c592802910e1 0x10a401388410f86) (w 0x1adc00686cf0116 0x1ec012402d8002 0xf7404281c2809f 0xa5400b858509ba))))) (q (q (q (q (w 0x19bc4d188b50186 0x6c084821d0052 0x20fc50288410f86 0x22c2148027074e) (w 0x275c1fc8343000a 0x343678047106e 0x5e01680010d6e 0xb61d380290019)) (q (w 0x9c01680171129 0x35e41958018802f 0x3f445a402d84a6 0x21043e188711846) (w 0x268c1d386b70d9e 0x9c00085370266 0x137c0164057802e 0x268c110805700b7))) (q (q (w 0x5c29b8133112a 0x8fa00bc0270002 0x21e4432802782ca 0x28140028599156a) (w 0x3435b86cf107e 0x9c4df40578002 0x20fc5028005128a 0x435b800d0d9e)) (q (w 0xffc179826e804f 0x10b40a28a0b160a 0x24e479c84d100f2 0x1df4002834d10ca) (w 0x20fc502860f1082 0x1b3c41b880b012a 0x17600086b7001a 0x3f22035c23f0009)))) (q (q (q (w 0x21e445d80791ea2 0x1741b8806b1346 0x1401380571dee 0x5c02388410efa) (w 0x435b800d0d9e 0x15e1318bce804f 0x63c2e082190775 0x285c38f86f50de6)) (q (w 0xb4402b82590cc6 0x7242cc841d021a 0xa410e8a73139e 0x1adc00686cf106a) (w 0x40028429128a 0xa5445440578116 0x252c037807700ae 0xa40da8395029a))) (q (q (w 0x25144a089390496 0x210439e877d000a 0x254084804713ae 0x3436788371016) (w 0x87405c80010d6e 0x5c0458429004e 0xdc410b802680af 0x22c2148057000a)) (q (w 0x22545d28028804f 0x9c444837102ca 0x2814002808b0852 0x1adc00686cf107e) (w 0x542013c0170002 0x3449c8029072a 0x424276857b02e6 0x5c0138ef9000a)))))) (q (q (q (q (q (w 0x14dc028889a8053 0x5c0138ef91112 0x10c475c40178052 0x3bc18b87311cba) (w 0x1f9451b87c701e2 0x1ea4178846b0fb2 0xd0c4aa8c65188a 0xfe425183a50402)) (q (w 0x210439e87c30036 0x2814307883713ae 0x11c35b86cf107e 0x340458429002e) (w 0x2c2449c40278002 0xcc04584290aca 0x1b3c41b80170332 0x3402389450d6e))) (q (q (w 0x5fa013c0270002 0x342c885991856 0x9c1b8808b0852 0x57c4df4029800a) (w 0x2814014843b10fa 0x11c35b86cf107e 0x9c0068429002e 0xa6000808b000a)) (q (w 0xecc58481ff10e1 0x159435b86cf106e 0x5c014808b0852 0x9c002815f0002) (w 0x20dc1d98b091346 0x10a42b286b70d9e 0x400b80290116 0xa6115805a804f)))) (q (q (q (w 0x5c023817b10fa 0x400680270a6e 0xdc45bb804c8067 0x9c29b8005045a) (w 0x278c72e89a6809b 0x16441ca804d0232 0xdc4116836b0822 0x144df8033128a)) (q (w 0x20d44e788410e7a 0x9c02386b70d9e 0xa2002c00d0002 0x5ec438800d8a6e) (w 0xecc01385370c76 0x1b3c41b8017000a 0x24e2014c0010d6e 0x14dc31d802900aa))) (q (q (w 0x5c00283b3004e 0x435b86cf106e 0x9c29b863b1346 0x20dc00b80050766) (w 0x7c00086b70d9e 0x6000862f0002 0x33403840058f5e 0x14012807b0166)) (q (w 0x43c0e08099025a 0x5e00083910412 0x20ac3c083e10271 0x1c641f586611046) (w 0x8c45d885970b26 0x1c133837d087a 0x20dc4eb86b3069a 0x20fc307883514e6))))) (q (q (q (q (w 0x21ca013c62f08ae 0x22dc44b802b002e 0x1acc1a680071352 0x13c470e8a448053) (w 0x208c3c085610272 0x30946a5868d0cc2 0x165c2c985990e32 0x99c1be843d1762)) (q (w 0x20dc4eb834d000e 0x20fc307883514e6 0xce000862f08ae 0x27f40f08f010059) (w 0x13631785370d66 0x226c2c881430011 0xfb40f0897710f2 0x18bc359812513fa))) (q (q (w 0x14621e82368013 0x15624e8e2706b9 0x320c3d488cb080d 0x36043dc87fd1ba6) (w 0x10a46b9859903f6 0x494284834d000e 0xbf4017405787da 0x1d5a017c4d100f2)) (q (w 0x99c6f987b913aa 0x208c3d68aaa80b7 0x309433086870d1a 0xd340038a731a1e) (w 0x17621e80dd0c4e 0x1f2c6228139146d 0xf9c02e87b91096 0x3742cb805b07d6)))) (q (q (q (w 0xeb410085650126 0xbc43d8017113a 0xd340038627087a 0x40298943136a) (w 0xce013803280b7 0x41918103068d 0x1ae317827a80bb 0x1092038c1fb01fd)) (q (w 0x1bdc1b68537044e 0x258401040738002 0x34da03ac6b31136 0x99c66c86950d2e) (w 0xd422f4085887a 0x1f2c3b980770516 0xbf43228458806b 0x412a408980f2))) (q (q (w 0x24e00083468117 0x1e5a04ac0010691 0x419140998002 0x2ce00080f48147) (w 0xc7a05bc0010d91 0x442640b98002 0x30e00081908183 0x228a062c0011109)) (q (w 0x445240cd8002 0x356000819e81a7 0x23a206bc00111c5 0x447040db8002) (w 0x386000815681bb 0x22aa072c0010349 0x448540eb8002 0x3be000891081db)))))))) (q (q (q (q (q (q (q (w 0x246a078c001187d 0x40e840f38002 0x3fe00081d281eb 0x2682081c00103b9) (w 0x41ea41098002 0x21e0008086821b 0xff208bc0011059 0x408341298002)) (q (w 0x4be0008166820f 0x1b2099c00103c9 0x40aa406d8002 0x4de0008552826b) (w 0xa09cc0011101 0x412740038002 0x52e000836c827f 0xea0a6c00106dd))) (q (q (w 0x41bd403b8002 0x5460008a54829f 0xf22087c001021d 0x44f741558002) (w 0x56e00083c082af 0x65a029c00100a5 0x4065415d8002 0x2d600080b48197)) (q (w 0x1b8a022c0010089 0x4151415f8002 0x59e00081a282cb 0x6a20b7c001037d) (w 0x428f41718002 0x5d600084e282e7 0x412088c0010221 0x3e402740018002)))) (q (q (q (w 0x9207cc15102da 0x7c4bd40a38146 0x4408d8998820b 0x2fe05f89428023) (w 0x39fa08dc0531265 0xda0bccd070652 0x1d0c0598077085e 0x1e0c3c3874f1d0a)) (q (w 0x96a01bc11f0036 0xf2c4de407781a6 0x91c63885168167 0x18ac35c87830fb2) (w 0x5f602988a882f7 0x28320bfc0531111 0x24f20c1c537021e 0xb1412d418580a6))) (q (q (w 0x2dc0e3811102ce 0x44606d86ad0132 0x250a03bc0770125 0xf404a409380a6) (w 0x6260b2811a82cf 0x3d20a4c1490be5 0x36f401180190b72 0xf9c779402399fe)) (q (w 0xe6c1f3840481eb 0x4a604b8128831b 0x50451b83e105f5 0x6e450341418aba) (w 0x16646c0879502f2 0x14242f6812503f6 0x20439041798c3e 0xbd40a041918132))))) (q (q (q (q (w 0xe5406b4141831a 0x1ee42ad89c11386 0xfb46b98df50bf6 0x5460a88a2c831b) (w 0x1db427f8d3901c5 0x26410681308327 0x3a0c5d6413182aa 0x3d41bb8e7f18e6)) (q (w 0x30c01840f58f52 0x31941db8d408063 0x35c448855b0732 0x31cc036839501de) (w 0x5845a08163055a 0x6c45883ed03f6 0x281442087c30c5e 0x26140488def107e))) (q (q (w 0x35e00e89810d6a 0x80c66d84a90281 0x21b40358459103e 0x1b40108891002e) (w 0x261435a80d70046 0x18bc00d80911302 0x281442087c3003a 0x72a06bcdef107e)) (q (w 0x19c034815b0d52 0x51c0ae825b1986 0x2dc06e80f91786 0x3dbc38e4067821e) (w 0x43437984350086 0x43c07180190522 0x23c055818680d3 0x1a426b84b7019e)))) (q (q (q (w 0x92047c2191bca 0x5a403e807b00ba 0x56c047805d816e 0x2c42055c10f016e) (w 0x1c7403484c109ae 0xa7c37a894b04b6 0x43c0b5808f15ce 0x1ec0518076811f)) (q (w 0x96a03dc16900fa 0x1ec0478bc302ba 0x3bc442d80670156 0x22e4014810f0056) (w 0x2dc05e802710fe 0x1b4010862f003a 0x35c0238a4f1bde 0x19e00d86cb0022))) (q (q (w 0x19c4938071114d 0x35c023806d0036 0x1182033c6cb0022 0xbf479c855b1f3a) (w 0x23e03c845909a2 0x1b9402a855b0585 0x16fc38e8cb30322 0xe4408c812d0576)) (q (w 0x330c030857c80ab 0x59a051c0b7023a 0xfc35681930186 0x1540b680a317be) (w 0xfe1048099016e 0xdc37483e716b1 0x70c168864d02ee 0x125c1ca80c30df2)))))) (q (q (q (q (q (w 0x2dc28280db0856 0x264023806d0c5e 0x10dc09f403788fa 0x1ab435484f7012a) (w 0x38c01b801880ab 0x16fc05781ee806f 0x193412880e8812b 0x30c37c8e1505a2)) (q (w 0x11f4345842b072a 0x6401b850501b6 0x1e9c02a809501c6 0x1b40108835139e) (w 0xe4400d8047149e 0x183c502808f0412 0x37bc420877d107e 0x9405b815b0c5e))) (q (q (w 0x15604c812d000a 0x3fa055c4330251 0x5640b881ef015a 0x16fc0b7871d1966) (w 0x56c104839100d2 0x2ac00a80b70132 0x3d401f801d00aa 0x20fc5028a4f0f86)) (q (w 0x6c36580110c5e 0x21043d3804700da 0x38a00acdef106a 0xb140128003012a) (w 0x96c002829b053e 0x8241c88099025a 0x2b9c08981508007 0x2643b881c70e42)))) (q (q (q (w 0x12602080490412 0x7b40db81590195 0x16fc0588d39168e 0x22c07f804901c6) (w 0x82404c80150006 0x293c3e180f5007e 0x44317883f140a 0x11c036801b0d96)) (q (w 0x37bc41a88410f4e 0x34e401b80e88007 0x41c09781030626 0x273c42087a701d6) (w 0x37bc0368021106a 0x26400d8047149e 0x111200ac2090722 0x1fc03b825f00c2))) (q (q (w 0x54121803d0516 0x5a41b983651cd6 0x3d401f800300de 0x198c047887110ea) (w 0x20d431780b70052 0x21043be87a70f86 0x183c41b89d71016 0x1b4010883f140a)) (q (w 0x293c36580111bde 0x2640e4801b008e 0x54c3084015802e 0x125c06787711b9a) (w 0x198c0878557014a 0x125c068402989ba 0x3b40c585050432 0x2dc014802509e6))))) (q (q (q (q (w 0xa626e810f025a 0x9410c818b01d9 0xa424d855701a2 0x198c57b801909ba) (w 0x135c04d4029825a 0x28a014c02908da 0x198c087802900ba 0x10cc046804a806f)) (q (w 0x16e43798c8a8093 0x2c8c1a8404b8032 0x12c26b85bf0152 0x43c01b807d0092) (w 0x1ec05140378cc6 0x198c08780b70052 0x63c0a986168053 0x13745a480d104f2))) (q (q (w 0x4c331844f0096 0xf4020808b1a56 0x3acc009c0370052 0x226444b802b10b2) (w 0x18bc00e8027002a 0x293c6f7806d0042 0x1b2c00880d7008e 0xa0a00ac0670036)) (q (w 0x39ac60c839b05b6 0x80c5928cdb1636 0x218c03c881f05fa 0x249c4918887002e) (w 0x293c0108067002a 0x281406b804700da 0x210441f87c30efa 0x1b2c3178def0022)))) (q (q (q (w 0x21c04140158036 0x17cc70184ef019a 0x55a013c4d100f2 0x5e401340298a72) (w 0x24ac07d801b135a 0x1b4008887b117a 0xa44d2862d01de 0x380c2778c46804f)) (q (w 0x22f401380570be6 0x2dc01489b51256 0x9e077806d0132 0x4ec4e68c9b00c9) (w 0x330c3638bdf0086 0x13bc06680dd01f2 0x22f402b85f31c06 0xa410e89b51256))) (q (q (w 0x3bc0368099016e 0x1a443874027804e 0x1ae41d688f50016 0x403683d701be) (w 0x17cc0a48e0309de 0x227402f83ed031a 0x444d2892b117a 0xfe405b810f0052)) (q (w 0xe5404e4001804e 0x3c4c1ec400b8406 0x2c088858501c6 0x2647878005004a) (w 0x1dc40ef40058412 0x10cc04b80c30016 0x26407180190222 0x97c07b400b8722))))))) (q (q (q (q (q (q (w 0x134403c8089153e 0x32cc06440258406 0x4441ca8b250f7e 0x2c2df80250ab6) (w 0xbc4d68663000a 0x1e426882fd0c5a 0x444d2892b0be6 0x82401480bb10f6)) (q (w 0x8440094005802e 0x1f044d6887b0017 0x17cc2b283ad00b6 0x2ec008892b113a) (w 0x14011806d0052 0x31a000c0150002 0xbbc173885b1de2 0x30cc649836100e2))) (q (q (w 0xde463c81350082 0x90c08b807701ca 0x2dc099814b018a 0x1df431780b50172) (w 0x37bc41b89d71082 0x1b452780990332 0x1b2c008801b0216 0x39fc090887e800b)) (q (w 0x1b45278c330042 0x254417b82f101aa 0x3140b283951926 0x18bc05a801b0296) (w 0x20fc502883713ae 0x1b2c00880051bde 0x2dfc061889c800b 0x33dc6ab89ad0aca)))) (q (q (q (w 0x1b435c85f30b32 0x444d2815f0232 0x45c45e839501aa 0x52c06281650052) (w 0x400280b50172 0x5ec7e987288003 0xfc421c868f0d26 0x3f0c28a8b891c76)) (q (w 0x4942cc82610d16 0x202c35a862d039a 0x273c1b1883713ae 0x28fc42087a7106a) (w 0x97c2c88180800b 0x10dc7928cc51c76 0x1ac1b98145085e 0x219403c84d11e72))) (q (q (w 0x4c449d80170cc6 0x273c42087a70c5a 0x3f9c41f8a050c1e 0x5f451f883514e6) (w 0x614023806d000a 0x2c432401382e6 0x5fc0ff80531276 0x3f9c002817d0026)) (q (w 0x20d40238a7300da 0x7451f801101b2 0x6140ba80070d96 0x24a002c1730c5a) (w 0x1600080050052 0x52c5bf8cf704b1 0x66409b81890182 0x5fa003c1730172))))) (q (q (q (q (w 0x1e2cc80071dca 0x2814003805301e5 0x11c51f806d107e 0x1b2c00e801101b2) (w 0x40b98005069a 0x381418880e0800f 0x5340f38109014e 0x40b980070126)) (q (w 0x600280b9069a 0x1a5c12382e506ad 0x16417089c50512 0x1fac01a8e850e5e) (w 0x29cc3d3877d0c1e 0x47c093881b1032 0x38140428fe7087a 0x251c4ba810502ae))) (q (q (w 0x45413389710c3e 0x25bc091811b003e 0x26f2000c001020a 0x1601c8e0301ce) (w 0xfc08e866b0575 0xe4408780b71526 0x19ac3368030800f 0x2c03d80028017)) (q (w 0x26ac43c80f5000e 0x1f0c3d38a051de2 0x22ec03a80330056 0x210441a883f0042) (w 0x124435a80bd0166 0x268c4d889610d96 0x1408780b715b6 0xe000899712f2)))) (q (q (q (w 0x3c0a786331625 0x44bc8003137a 0x1e02989408007 0x2ca001c0010006) (w 0x26ac00789bd00e2 0x3c44a0859919ee 0x258400280530296 0x24a405c89a31362)) (q (w 0x44cb89790006 0x60c3d9804e8003 0x78404f40038a6e 0x3407e86b510da) (w 0x743178091027a 0x17cc70180628017 0xec082400b8016 0x21fc5088eaa801f))) (q (q (w 0x308c43140118442 0x884008804d17ca 0x3407e812b005a 0x1f0c02381390a6e) (w 0x11c0368def1082 0x9340de40118016 0x100454b87b9048e 0x4941f6889d075a)) (q (w 0x7c4110862d05fa 0x24ac4e0887b117a 0x4ac01689b5134a 0xec00680fd0342) (w 0x4408781390a6e 0x2e000800f0016 0x1140ce85db0059 0x14dc0a580d30256)))))) (q (q (q (w 0x2dc05c810f0272 0x4005800f001b 0x14442738cca8017 0x24ec63a85910b5e) (w 0x49441a8051139e 0x2fc0be86b5147e 0x14dc01d80fd0126 0x5cc029810f0272)) (q (w 0x46c0068175016e 0x30a005c0010016 0x15ec08880811ab2 0x192c2d0400d8b66) (w 0x2a2425085110dce 0x156c00c8685129a 0x46409685e10202 0x284443c80030286))) (q (q (w 0x26ac006889b075a 0x275c4e78a731fce 0x20d410a85b30f86 0x37bc45d8841106e) (w 0x3744de80b30012 0x43c09c85370076 0x26c44b085c3000a 0xe4948adb1346)) (q (w 0x1cc03b82d71ac1 0x43c29b81330296 0x2cc00180b9016e 0x25e405089bd0072) (w 0x2c00380010016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h20 h28 h36 h42 h44 h56 h59 h63 h64 h76 h95 h114 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,(R u1 Z3 1),(R u1 Z3 1)⟩,Z793,(R Z1627 u28 28),(R Z2616 u59 59)⟩,⟨⟨Z247,Z3941,Z247,Z247⟩,(R u20 Z992 20),(R u37 Z1907 37),(R Z2909 u128 128)⟩,⟨⟨Z492,Z4036,Z492,Z492⟩,Z1216,Z2166,Z3178⟩,⟨⟨(R Z644 u5 5),(R Z4125 u114 114),(R Z644 u5 5),(R Z644 u5 5)⟩,Z1447,Z2371,Z3519⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u76 Z816 76),(R u37 (R u1 Z1678 1) 37),(R u20 Z2651 20)⟩,⟨⟨(R Z321 u5 5),Z3961,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u85 Z1064 85),Z1958,(R u121 Z2934 121)⟩,⟨⟨Z529,Z4056,Z529,Z529⟩,(R u121 Z1268 121),(R Z2219 u123 123),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨⟨Z691,(R Z4143 u114 114),Z691,Z691⟩,Z1510,(R Z2406 u63 63),Z3574⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R u65 Z875 65) 85),Z1782,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z379,Z3983,Z379,Z379⟩,(R u85 Z1106 85),(R u101 Z1999 101),(R u121 Z2975 121)⟩,⟨⟨Z551,(R Z4075 u56 56),Z551,Z551⟩,Z1335,(R u37 Z2278 37),Z3372⟩,⟨⟨Z718,Z4165,Z718,Z718⟩,Z1532,Z2430,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3901,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z941 20),(R (R u36 Z1843 36) u44 44),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u65 Z437 65),(R Z4001 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1154,(R Z2058 u100 100),(R Z3102 u123 123)⟩,⟨⟨(R u76 Z606 76),(R Z4095 u56 56),(R u76 Z606 76),(R u76 Z606 76)⟩,(R (R Z1389 u95 95) u123 123),Z2343,Z3454⟩,⟨Z763,Z1550,Z2483,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u76 Z804 76),(R (R Z1632 u28 28) u64 64),Z2626⟩,⟨⟨(R Z271 u5 5),Z3946,(R Z271 u5 5),(R Z271 u5 5)⟩,(R (R u20 Z1011 20) u28 28),(R u37 Z1913 37),(R u57 Z2917 57)⟩,⟨⟨(R u76 Z498 76),Z4041,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1223,Z2170,(R Z3182 u64 64)⟩,⟨⟨Z650,(R Z4129 u56 56),Z650,Z650⟩,(R u85 Z1478 85),Z2375,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3824,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u76 Z820 76),(R u101 (R u65 Z1704 65) 101),(R u36 Z2661 36)⟩,⟨⟨Z335,Z3966,Z335,Z335⟩,Z1076,(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨⟨(R Z533 u12 12),(R Z4061 u56 56),(R Z533 u12 12),(R Z533 u12 12)⟩,Z1282,Z2250,Z3321⟩,⟨⟨Z695,Z4148,Z695,Z695⟩,Z1514,Z2413,Z3589⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3870,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z897 20),Z1809,Z2753⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u85 Z1110 85),(R u36 Z2016 36),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z592 76),(R Z4082 u42 42),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1339,Z2299,Z3395⟩,⟨Z724,Z1538,Z2444,Z3639⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3905,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z946 20),(R u37 Z1882 37),(R u127 Z2841 127)⟩,⟨⟨(R u65 Z450 65),Z4005,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1168 85),(R u57 Z2076 57),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z611 76),Z4099,(R u76 Z611 76),(R u76 Z611 76)⟩,(R (R Z1393 u95 95) u123 123),(R Z2354 u42 42),Z3467⟩,⟨(R Z773 u95 95),Z1556,(R Z2487 u128 128),Z3721⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3783,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u76 Z808 76),(R (R Z1655 u95 95) u128 128),(R Z2641 u123 123)⟩,⟨⟨Z288,Z3951,Z288,Z288⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u57 Z2925 57)⟩,⟨⟨Z502,(R Z4046 u56 56),Z502,Z502⟩,(R Z1231 u84 84),(R (R Z2193 u44 44) u59 59),(R Z3207 u128 128)⟩,⟨⟨(R Z666 u69 69),Z4134,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u85 Z1493 85),Z2382,Z3548⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,(R u1 Z43 1),(R u1 Z43 1)⟩,Z830,(R Z1737 u42 42),Z2678⟩,⟨⟨Z346,Z3971,Z346,Z346⟩,(R u21 Z1081 21),(R u101 Z1985 101),Z2946⟩,⟨⟨(R u76 Z542 76),Z4066,(R u76 Z542 76),(R u76 Z542 76)⟩,(R Z1311 u28 28),(R u76 Z2256 76),Z3327⟩,⟨⟨Z702,(R Z4154 u56 56),Z702,Z702⟩,Z1518,Z2417,Z3606⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3876,(R u1 Z91 1),(R u1 Z91 1)⟩,Z903,(R Z1814 u100 100),(R Z2777 u56 56)⟩,⟨⟨Z405,Z3991,Z405,Z405⟩,Z1129,(R u36 Z2029 36),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u76 Z597 76),Z4086,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1353,(R u101 Z2311 101),Z3417⟩,⟨Z736,Z1542,(R (R Z2458 u44 44) u64 64),Z3656⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z3910 u114 114),(R u20 Z147 20),(R u20 Z147 20)⟩,Z979,(R u101 Z1891 101),Z2855⟩,⟨⟨Z476,(R Z4009 u56 56),Z476,Z476⟩,(R u20 Z1187 20),(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨⟨(R u76 Z615 76),(R (R Z4116 u42 42) u114 114),(R u76 Z615 76),(R u76 Z615 76)⟩,(R u76 Z1426 76),Z2361,Z3506⟩,⟨Z777,Z1565,Z2548,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3791,(R u65 Z23 65),(R u65 Z23 65)⟩,Z812,Z1659,(R Z2646 u123 123)⟩,⟨⟨Z293,Z3955,Z293,Z293⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,(R u57 Z1245 57),Z2201,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z671,Z4138,Z671,Z671⟩,Z1503,Z2389,Z3568⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R u1 Z849 1) 21),(R u36 Z1770 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z353,Z3975,Z353,Z353⟩,Z1102,(R u101 Z1995 101),(R u57 Z2951 57)⟩,⟨⟨(R u76 Z546 76),(R Z4071 u114 114),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1319,(R u76 Z2265 76),Z3337⟩,⟨⟨Z709,Z4158,Z709,Z709⟩,Z1524,(R u127 Z2424 127),Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z931 u84 84) u114 114),(R u36 Z1831 36),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z414 1),Z3997,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1133 21),Z2051,Z3093⟩,⟨⟨(R u76 Z601 76),Z4090,(R u76 Z601 76),(R u76 Z601 76)⟩,(R (R Z1364 u28 28) u59 59),Z2325,Z3430⟩,⟨Z748,Z1546,Z2462,Z3665⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),(R Z3914 u56 56),(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,(R Z983 u84 84),(R u101 Z1898 101),Z2892⟩,⟨⟨(R u76 Z486 76),Z4013,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u20 Z1194 20),(R u121 Z2109 121),Z3166⟩,⟨⟨Z619,(R (R Z4120 u42 42) u56 56),Z619,Z619⟩,Z1433,Z2367,Z3512⟩,⟨Z786,Z1606,Z2565,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3762,(R u1 Z5 1),(R u1 Z5 1)⟩,Z797,(R (R Z1628 u28 28) u64 64),(R Z2618 u59 59)⟩,⟨⟨Z258,Z3942,Z258,Z258⟩,(R u20 Z995 20),(R u37 Z1908 37),(R Z2910 u128 128)⟩,⟨⟨Z495,Z4037,Z495,Z495⟩,Z1217,Z2167,(R Z3179 u64 64)⟩,⟨⟨Z645,Z4126,Z645,Z645⟩,(R u21 Z1449 21),Z2372,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,Z817,(R u101 (R u65 Z1692 65) 101),(R u36 Z2655 36)⟩,⟨⟨(R Z323 u5 5),Z3962,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨⟨Z530,(R Z4057 u114 114),Z530,Z530⟩,(R u121 Z1271 121),(R Z2220 u123 123),Z3317⟩,⟨⟨Z692,(R (R Z4144 u56 56) u114 114),Z692,Z692⟩,Z1511,Z2409,Z3577⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3865,(R u65 Z68 65),(R u65 Z68 65)⟩,Z883,Z1784,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z395,Z3984,Z395,Z395⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R u121 Z2976 121)⟩,⟨⟨Z555,Z4076,Z555,Z555⟩,Z1336,(R u37 Z2281 37),Z3378⟩,⟨Z719,Z1533,Z2435,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z943 20),(R (R u36 Z1844 36) u44 44),(R u127 Z2837 127)⟩,⟨⟨(R u65 Z440 65),(R Z4002 u114 114),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1156 85),(R Z2059 u100 100),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u76 Z608 76),(R Z4096 u56 56),(R u76 Z608 76),(R u76 Z608 76)⟩,(R (R Z1390 u95 95) u123 123),Z2344,Z3456⟩,⟨Z765,Z1551,(R Z2484 u128 128),Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,Z805,Z1646,Z2627⟩,⟨⟨Z284,Z3947,Z284,Z284⟩,(R (R u20 Z1013 20) u28 28),(R u37 Z1915 37),(R u57 Z2918 57)⟩,⟨⟨(R u76 Z499 76),(R Z4042 u114 114),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1224,Z2183,(R Z3184 u64 64)⟩,⟨⟨Z656,Z4130,Z656,Z656⟩,(R u85 Z1481 85),Z2376,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u76 Z821 76),Z1712,(R u20 Z2662 20)⟩,⟨⟨Z336,Z3967,Z336,Z336⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨⟨(R Z534 u12 12),Z4062,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1288,Z2252,Z3322⟩,⟨⟨Z696,(R Z4150 u56 56),Z696,Z696⟩,Z1515,(R u127 Z2414 127),Z3598⟩⟩,⟨⟨⟨Z87,Z3873,Z87,Z87⟩,(R u20 Z898 20),Z1810,Z2770⟩,⟨⟨Z402,Z3988,Z402,Z402⟩,(R u85 Z1111 85),Z2020,Z3052⟩,⟨⟨(R u76 Z593 76),Z4083,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1340,(R u101 Z2304 101),Z3399⟩,⟨Z730,Z1539,Z2450,Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3907 u42 42),(R u65 Z130 65),(R u65 Z130 65)⟩,Z954,(R u37 (R Z1888 u5 5) 37),(R u127 Z2849 127)⟩,⟨⟨Z455,Z4006,Z455,Z455⟩,(R u85 Z1171 85),(R u57 Z2080 57),(R Z3129 u63 63)⟩,⟨⟨(R u76 Z612 76),Z4100,(R u76 Z612 76),(R u76 Z612 76)⟩,Z1421,Z2356,Z3469⟩,⟨(R Z774 u95 95),Z1558,Z2488,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u76 Z809 76),(R (R Z1656 u95 95) u128 128),(R Z2642 u123 123)⟩,⟨⟨Z289,Z3952,Z289,Z289⟩,(R u21 Z1046 21),(R u101 Z1936 101),(R u57 Z2926 57)⟩,⟨⟨Z503,Z4047,Z503,Z503⟩,Z1235,(R (R Z2194 u44 44) u59 59),(R Z3208 u128 128)⟩,⟨⟨(R Z668 u69 69),Z4135,(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1496 u95 95),Z2383,Z3563⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R u1 Z836 1) 21),Z1756,(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨(R Z348 u69 69),Z3972,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u21 Z1083 21),(R u101 Z1986 101),(R u57 Z2947 57)⟩,⟨⟨(R u76 Z543 76),(R Z4068 u42 42),(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1312 u28 28),(R u76 Z2259 76),Z3328⟩,⟨⟨Z705,(R Z4155 u56 56),Z705,Z705⟩,Z1519,(R u127 Z2418 127),Z3608⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3878,(R u1 Z92 1),(R u1 Z92 1)⟩,Z908,(R u36 Z1822 36),Z2793⟩,⟨⟨Z406,Z3992,Z406,Z406⟩,(R u21 Z1130 21),Z2045,(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨(R u76 Z598 76),(R Z4087 u114 114),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1355,(R u101 Z2317 101),Z3418⟩,⟨Z743,Z1543,(R Z2459 u64 64),Z3658⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3911,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,Z980,(R u101 Z1894 101),Z2886⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4010 u56 56),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,(R u20 Z1188 20),(R u121 Z2100 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u76 Z616 76),(R Z4117 u42 42),(R u76 Z616 76),(R u76 Z616 76)⟩,Z1427,Z2362,Z3508⟩,⟨Z780,Z1570,Z2560,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3792,(R u65 Z25 65),(R u65 Z25 65)⟩,Z813,(R u37 (R u1 Z1666 1) 37),Z2647⟩,⟨⟨(R Z298 u69 69),(R Z3957 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1060 85),(R u101 Z1940 101),(R u121 Z2931 121)⟩,⟨⟨Z524,Z4052,Z524,Z524⟩,(R u57 Z1248 57),Z2209,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z672,Z4139,Z672,Z672⟩,Z1504,Z2391,Z3569⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1771 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z369,(R Z3977 u56 56),Z369,Z369⟩,(R u85 Z1103 85),(R u101 Z1996 101),(R u57 Z2953 57)⟩,⟨⟨(R u76 Z547 76),Z4072,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1325,(R u76 Z2268 76),Z3338⟩,⟨⟨Z713,Z4159,Z713,Z713⟩,Z1527,(R u127 Z2425 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3897,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z932 u84 84) u114 114),(R (R u36 Z1839 36) u44 44),(R Z2804 u114 114)⟩,⟨⟨(R u1 Z415 1),Z3998,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1140 21),Z2052,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨(R u76 Z603 76),Z4091,(R u76 Z603 76),(R u76 Z603 76)⟩,(R (R Z1365 u28 28) u59 59),Z2329,Z3447⟩,⟨Z749,Z1547,Z2465,Z3666⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3915,(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z985 u84 84),(R u101 (R Z1904 u69 69) 101),(R Z2906 u128 128)⟩,⟨⟨(R u76 Z488 76),Z4014,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1196,Z2154,Z3167⟩,⟨⟨Z621,(R Z4121 u42 42),Z621,Z621⟩,(R u76 Z1436 76),Z2368,Z3514⟩,⟨Z787,Z1608,Z2567,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z798 u12 12),(R (R Z1629 u28 28) u64 64),(R Z2619 u59 59)⟩,⟨⟨Z261,Z3944,Z261,Z261⟩,(R u20 Z996 20),(R u37 Z1910 37),(R u57 Z2915 57)⟩,⟨⟨(R u76 Z496 76),(R Z4039 u42 42),(R u76 Z496 76),(R u76 Z496 76)⟩,Z1218,Z2168,(R Z3180 u64 64)⟩,⟨⟨Z647,Z4127,Z647,Z647⟩,(R u21 Z1452 21),Z2373,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3821,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z818,(R u101 (R u65 Z1698 65) 101),(R u20 Z2656 20)⟩,⟨⟨Z331,Z3964,Z331,Z331⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨⟨Z531,Z4058,Z531,Z531⟩,(R u121 Z1274 121),(R Z2221 u123 123),Z3318⟩,⟨⟨Z693,(R Z4145 u114 114),Z693,Z693⟩,Z1512,(R u127 Z2411 127),Z3578⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z894 20),Z1785,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z396,Z3985,Z396,Z396⟩,(R u85 Z1108 85),Z2009,(R u121 Z2978 121)⟩,⟨⟨Z557,Z4077,Z557,Z557⟩,Z1337,(R u37 Z2285 37),Z3380⟩,⟨Z720,Z1536,Z2437,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3903,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u20 Z944 20),(R u37 Z1874 37),Z2839⟩,⟨⟨(R u65 Z443 65),Z4003,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1159 85),(R Z2060 u100 100),Z3105⟩,⟨⟨(R u76 Z609 76),Z4097,(R u76 Z609 76),(R u76 Z609 76)⟩,(R Z1391 u123 123),Z2345,Z3458⟩,⟨Z768,Z1552,(R Z2485 u128 128),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,(R Z1653 u95 95),Z2630⟩,⟨⟨Z286,Z3948,Z286,Z286⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z500 76),Z4043,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1228,Z2188,(R Z3205 u128 128)⟩,⟨⟨Z657,Z4131,Z657,Z657⟩,(R u85 Z1482 85),Z2377,Z3543⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u76 Z822 76),(R u36 Z1724 36),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨Z343,Z3968,Z343,Z343⟩,(R u21 Z1078 21),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z539 76),Z4063,(R u76 Z539 76),(R u76 Z539 76)⟩,(R Z1309 u28 28),(R u76 Z2253 76),Z3323⟩,⟨⟨Z697,Z4151,Z697,Z697⟩,Z1516,Z2415,Z3602⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u20 Z899 20),Z1811,Z2771⟩,⟨⟨Z403,Z3989,Z403,Z403⟩,(R u85 Z1112 85),(R u36 Z2022 36),(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨(R u76 Z594 76),Z4084,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1341,(R u101 Z2307 101),Z3412⟩,⟨Z731,Z1540,(R (R Z2456 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,Z956,(R u101 Z1889 101),(R u127 Z2850 127)⟩,⟨⟨Z459,Z4007,Z459,Z459⟩,(R Z1180 u95 95),(R Z2086 u42 42),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u76 Z613 76),(R Z4114 u42 42),(R u76 Z613 76),(R u76 Z613 76)⟩,(R u76 Z1423 76),Z2358,Z3491⟩,⟨(R Z775 u95 95),Z1559,(R u57 Z2490 57),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u76 Z810 76),(R (R Z1657 u95 95) u128 128),(R Z2644 u123 123)⟩,⟨⟨Z290,(R Z3953 u114 114),Z290,Z290⟩,(R u21 Z1049 21),(R u101 Z1937 101),(R u57 Z2927 57)⟩,⟨⟨Z504,Z4048,Z504,Z504⟩,(R u57 Z1239 57),(R (R Z2195 u44 44) u59 59),(R Z3210 u128 128)⟩,⟨⟨(R Z669 u69 69),Z4136,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1500,Z2386,Z3564⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 (R u1 Z842 1) 21),(R (R Z1761 u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨(R Z349 u69 69),(R Z3973 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u21 Z1085 21),(R u101 Z1987 101),(R u57 Z2948 57)⟩,⟨⟨(R u76 Z544 76),Z4069,(R u76 Z544 76),(R u76 Z544 76)⟩,Z1313,Z2261,Z3331⟩,⟨⟨Z706,Z4156,Z706,Z706⟩,Z1520,(R u127 Z2420 127),Z3610⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,(R u36 Z1824 36),Z2794⟩,⟨⟨(R u1 Z408 1),(R Z3995 u42 42),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1131 21),Z2046,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u76 Z599 76),(R Z4088 u114 114),(R u76 Z599 76),(R u76 Z599 76)⟩,Z1358,(R u101 Z2320 101),Z3424⟩,⟨Z745,Z1544,(R (R Z2460 u44 44) u64 64),Z3661⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3912,(R u36 Z154 36),(R u36 Z154 36)⟩,Z981,(R u101 Z1895 101),Z2889⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4011,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,Z1190,(R u121 Z2102 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u76 Z617 76),(R Z4118 u42 42),(R u76 Z617 76),(R u76 Z617 76)⟩,(R u76 Z1430 76),Z2365,Z3509⟩,⟨Z781,(R Z1577 u63 63),Z2562,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u76 Z814 76),(R u37 (R u1 Z1672 1) 37),Z2649⟩,⟨⟨Z300,Z3958,Z300,Z300⟩,(R u85 Z1061 85),(R u101 Z1941 101),(R u121 Z2932 121)⟩,⟨⟨Z525,(R Z4054 u42 42),Z525,Z525⟩,(R u57 Z1251 57),Z2214,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z674,(R Z4141 u114 114),Z674,Z674⟩,Z1506,Z2395,Z3570⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R u65 Z868 65) 85),(R u36 Z1773 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z372,Z3978,Z372,Z372⟩,(R u85 Z1104 85),(R u101 Z1997 101),(R u57 Z2955 57)⟩,⟨⟨(R u76 Z548 76),Z4073,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1327,(R Z2270 u100 100),Z3339⟩,⟨⟨Z714,(R Z4162 u56 56),Z714,Z714⟩,Z1529,(R u127 Z2427 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z933 u84 84) u114 114),(R (R u36 Z1840 36) u44 44),Z2806⟩,⟨⟨(R u1 Z417 1),Z3999,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1142 21),Z2053,(R (R Z3100 u123 123) u128 128)⟩,⟨⟨(R u76 Z604 76),Z4092,(R u76 Z604 76),(R u76 Z604 76)⟩,(R (R Z1366 u28 28) u59 59),Z2332,Z3449⟩,⟨Z754,Z1548,Z2470,Z3668⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3916,(R u76 Z178 76),(R u76 Z178 76)⟩,(R Z986 u84 84),Z1905,(R Z2907 u128 128)⟩,⟨⟨(R u76 Z489 76),Z4034,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u20 Z1199 20),Z2164,Z3168⟩,⟨⟨Z622,(R Z4122 u42 42),Z622,Z622⟩,(R u76 Z1439 76),Z2369,Z3515⟩,⟨Z791,Z1609,Z2594,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3764,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z799 u12 12),(R (R Z1631 u28 28) u64 64),(R Z2620 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3945,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z1001 20),(R u37 Z1911 37),(R u57 Z2916 57)⟩,⟨⟨(R u76 Z497 76),Z4040,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1222,Z2169,(R Z3181 u64 64)⟩,⟨⟨Z648,Z4128,Z648,Z648⟩,Z1470,Z2374,Z3524⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,Z819,(R u101 (R u65 Z1703 65) 101),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z334,Z3965,Z334,Z334⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R u121 Z1277 121),(R Z2222 u123 123),Z3319⟩,⟨⟨Z694,(R Z4146 u114 114),Z694,Z694⟩,Z1513,Z2412,Z3579⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z896 20),Z1808,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z400,Z3986,Z400,Z400⟩,(R u85 Z1109 85),Z2011,(R u121 Z2979 121)⟩,⟨⟨Z564,(R Z4081 u42 42),Z564,Z564⟩,Z1338,(R u37 Z2291 37),Z3384⟩,⟨Z723,Z1537,Z2439,Z3635⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3904,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z945 20),(R u37 Z1878 37),(R u127 Z2840 127)⟩,⟨⟨(R u65 Z449 65),Z4004,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1167 85),Z2064,(R u57 Z3111 57)⟩,⟨⟨(R u76 Z610 76),Z4098,(R u76 Z610 76),(R u76 Z610 76)⟩,(R (R Z1392 u95 95) u123 123),(R Z2351 u42 42),Z3465⟩,⟨(R Z771 u95 95),Z1554,(R Z2486 u128 128),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,Z807,(R (R Z1654 u95 95) u128 128),Z2639⟩,⟨⟨Z287,(R Z3950 u42 42),Z287,Z287⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1933 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z501 76),Z4044,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1230 u84 84),(R (R Z2191 u44 44) u59 59),(R Z3206 u128 128)⟩,⟨⟨(R Z665 u69 69),(R Z4133 u114 114),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u85 Z1490 85),Z2379,Z3545⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,Z827,(R u36 Z1728 36),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z344,(R Z3970 u42 42),Z344,Z344⟩,(R u21 Z1080 21),Z1983,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨(R u76 Z541 76),Z4065,(R u76 Z541 76),(R u76 Z541 76)⟩,(R Z1310 u28 28),Z2255,Z3325⟩,⟨⟨Z701,Z4152,Z701,Z701⟩,Z1517,(R u127 Z2416 127),Z3604⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,Z901,(R Z1813 u100 100),(R Z2776 u56 56)⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,Z1128,Z2026,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨(R u76 Z596 76),Z4085,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1352,(R u101 Z2310 101),Z3415⟩,⟨Z734,Z1541,(R Z2457 u44 44),Z3654⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z962,(R u101 Z1890 101),(R u127 Z2852 127)⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,Z1182,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨⟨(R u76 Z614 76),(R Z4115 u42 42),(R u76 Z614 76),(R u76 Z614 76)⟩,Z1424,Z2359,Z3501⟩,⟨(R Z776 u95 95),Z1561,(R Z2537 u114 114),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,Z811,(R Z1658 u128 128),(R Z2645 u123 123)⟩,⟨⟨Z291,Z3954,Z291,Z291⟩,(R u21 Z1053 21),(R u101 Z1938 101),(R u57 Z2928 57)⟩,⟨⟨Z505,Z4050,Z505,Z505⟩,(R u57 Z1242 57),(R Z2196 u59 59),(R u127 Z3251 127)⟩,⟨⟨(R Z670 u69 69),(R Z4137 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1501,Z2387,Z3566⟩⟩,⟨⟨⟨Z61,Z3859,Z61,Z61⟩,(R u21 (R u1 Z847 1) 21),Z1765,(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨(R Z352 u69 69),Z3974,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1086 21),(R u101 Z1988 101),(R u57 Z2950 57)⟩,⟨⟨(R u76 Z545 76),Z4070,(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1314 u28 28),(R u76 Z2262 76),Z3335⟩,⟨⟨Z707,Z4157,Z707,Z707⟩,Z1521,Z2421,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z930 u84 84),(R u36 Z1825 36),Z2795⟩,⟨⟨(R u1 Z411 1),(R Z3996 u42 42),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1132 21),Z2047,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u76 Z600 76),Z4089,(R u76 Z600 76),(R u76 Z600 76)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2322 101),Z3427⟩,⟨Z747,Z1545,(R (R Z2461 u44 44) u64 64),Z3663⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3913,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,Z982,(R u101 Z1896 101),Z2891⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4012,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,(R u20 Z1193 20),(R u121 Z2106 121),Z3158⟩,⟨⟨Z618,(R Z4119 u42 42),Z618,Z618⟩,(R u76 Z1432 76),Z2366,Z3510⟩,⟨Z785,(R Z1579 u63 63),Z2563,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u76 Z815 76),(R u37 (R u1 Z1677 1) 37),(R u36 Z2650 36)⟩,⟨⟨Z305,Z3959,Z305,Z305⟩,(R u85 Z1062 85),Z1957,(R u121 Z2933 121)⟩,⟨⟨Z528,Z4055,Z528,Z528⟩,(R u121 Z1265 121),(R Z2217 u123 123),(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z675,(R Z4142 u114 114),Z675,Z675⟩,Z1507,Z2400,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1774 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z378,Z3979,Z378,Z378⟩,(R u85 Z1105 85),(R u101 Z1998 101),(R u121 Z2973 121)⟩,⟨⟨Z550,Z4074,Z550,Z550⟩,Z1332,Z2276,Z3341⟩,⟨⟨Z717,(R Z4163 u56 56),Z717,Z717⟩,Z1530,(R u127 Z2428 127),Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,(R (R u36 Z1842 36) u44 44),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1144 21),Z2057,(R (R Z3101 u123 123) u128 128)⟩,⟨⟨(R u76 Z605 76),Z4093,(R u76 Z605 76),(R u76 Z605 76)⟩,Z1381,Z2333,Z3452⟩,⟨Z757,Z1549,(R Z2482 u128 128),Z3670⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3940,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z990 20),(R u37 Z1906 37),Z2908⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R Z1206 u56 56),Z2165,Z3175⟩,⟨⟨(R Z643 u5 5),Z4124,(R Z643 u5 5),(R Z643 u5 5)⟩,(R Z1442 u84 84),Z2370,Z3517⟩,⟨Z792,Z1614,(R Z2615 u59 59),Z3759⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
