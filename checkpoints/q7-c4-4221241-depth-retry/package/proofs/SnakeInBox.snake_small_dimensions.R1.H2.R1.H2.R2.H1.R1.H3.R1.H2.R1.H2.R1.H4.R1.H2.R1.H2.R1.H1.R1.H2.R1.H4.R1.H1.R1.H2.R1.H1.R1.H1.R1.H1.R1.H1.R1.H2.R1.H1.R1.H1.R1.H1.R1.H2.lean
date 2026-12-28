import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2752312 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (lf 1368227) (lf 1859779) (lf 69826572574799)) (node (node (lf 79791760533807327459983364) (lf 13087506460) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1044931881915957384) (lf 7315496973) (lf 17114783927)) (node (node (lf 3556974613) (lf 109963242962996) (lf 3556974613) (lf 3556974613)) (lf 7583703057) (lf 14564262040) (lf 3326217)) (node (lf 972865490711134344) (lf 3825655833) (lf 57731273252903) (lf 3227975))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (lf 810742502000967812) (lf 56630687948871) (lf 1974385)) (node (node (lf 110512261177481) (lf 109961766567966) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064430754) (lf 16040730831) (lf 1007675)) (node (node (lf 30238247673875) (lf 131953610063926) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 121510666272924) (lf 3440925)) (node (lf 103914386186381) (lf 12550824091) (lf 9076870068535266164902) (lf 3342673))) (node (node (node (lf 7231862348606289805445) (lf 13087408144) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875314855) (lf 12101532526851584983048) (lf 141303419117745)) (node (node (lf 927837190414786694) (lf 1335363) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906218125) (lf 53331750395921) (lf 141304358985967)) (node (node (lf 87421443301523) (lf 17046683715) (lf 87421443301523) (lf 87421443301523)) (lf 1387139475112755220) (lf 69825364418591) (lf 3195179)) (node (lf 122608365592727) (lf 4228243487) (lf 132506789404841) (lf 3318163))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 13355901063) (lf 13355901063)) (lf 89464347826477860678582308) (lf 1695949) (lf 2056439)) (node (node (lf 10403111059) (lf 17046986878) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 1080978823360118928) (lf 3227907)) (node (node (lf 10330428900450345598996) (lf 876640) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 11437233557518980268054) (lf 7315726435) (lf 3359031)) (node (lf 2214830097) (lf 1144019321196232862) (lf 1925347) (lf 3408231)))) (node (node (node (node (lf 286739) (lf 3506547) (lf 286739) (lf 286739)) (lf 29140078370853) (lf 598085) (lf 110621361578709332567638062)) (node (node (lf 110510650499207) (lf 126454307012636) (lf 110510650499207) (lf 110510650499207)) (lf 876589) (lf 14832738501) (lf 17248985321)) (node (node (lf 83417800140907063963435012) (lf 12080472116) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849681) (lf 8255135771) (lf 3178773)) (node (lf 87421711769747) (lf 31339638497305) (lf 13208364209916567371814) (lf 3424585))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (lf 30239321546759) (lf 98531217821735768159698950) (lf 62129722499121)) (node (node (lf 24740957921293) (lf 10604077086) (lf 24740957921293) (lf 24740957921293)) (lf 3020201997) (lf 13893165199) (lf 17114816699)) (node (node (lf 47830836387863) (lf 704579) (lf 47830836387863) (lf 47830836387863)) (lf 12148170899) (lf 69825498701915) (lf 3326245)) (node (lf 8117414157133615939732) (lf 103915996946589) (lf 7047274569) (lf 3473749))) (node (node (node (lf 4764803079) (lf 126453501706256) (lf 4764803079) (lf 4764803079)) (lf 6715398561535624495238) (lf 119310502125705) (lf 9445818464107209818288)) (node (node (lf 97317584773263) (lf 1335382) (lf 97317584773263) (lf 97317584773263)) (lf 4228259887) (lf 62128917192721) (lf 9445881521099734106334)) (node (node (lf 100615582834823) (lf 126457259802696) (lf 100615582834823) (lf 100615582834823)) (lf 1098981675319574692) (lf 140202699514015) (lf 3326251)) (node (lf 8191210140627843104918) (lf 69823216705591) (lf 16175145161) (lf 3440993))) (node (node (node (lf 13745036271623) (lf 126454038577176) (lf 13745036271623) (lf 13745036271623)) (lf 89464347826477860678565896) (lf 1695939) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 13087604776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8781505959783715618958) (lf 119860928987282) (lf 3326211)) (node (node (lf 88520954929301) (lf 15435915366) (lf 88520954929301) (lf 88520954929301)) (lf 100617327796375) (lf 7315726405) (lf 3506487)) (node (lf 6509830169) (lf 175926021652528) (lf 7584194605) (lf 3539303)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 3557138469) (lf 112713432342661) (lf 132507192058031)) (node (node (lf 84122371432581) (lf 139648446742556) (lf 84122371432581) (lf 84122371432581)) (lf 1417379) (lf 5436465223) (lf 140753999134952)) (node (node (lf 86321931657349) (lf 12214362166) (lf 86321931657349) (lf 86321931657349)) (lf 132503030800529) (lf 16846135515) (lf 3408153)) (node (lf 981886983818403986) (lf 8254906427) (lf 128108608413863) (lf 3195211))) (node (node (node (lf 78582687194285503361908741) (lf 85771570872336) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 927851487757353094) (lf 13577312605488510795824)) (node (node (lf 95118293082253) (lf 11274616867) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 1712209) (lf 3113082)) (node (node (lf 47830836371475) (lf 15435874371) (lf 47830836371475) (lf 47830836371475)) (lf 6863008549520194945170) (lf 53332690001951) (lf 3326247)) (node (lf 34636696870935) (lf 103915929829532) (lf 57731273269289) (lf 3408215))) (node (node (node (lf 79187223900077411688054791) (lf 85772107743256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 1384489) (lf 8560226109437932765320) (lf 1007667)) (node (node (lf 7674566190327676371080) (lf 15436374118) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4228243471) (lf 114912858284177) (lf 9445881518900173848766)) (node (node (lf 819738705199775878) (lf 139651399532616) (lf 819738705199775878) (lf 819738705199775878)) (lf 1098981675319459988) (lf 193520556818512) (lf 3277107)) (node (lf 1318945) (lf 105015911309471) (lf 1080992019110232232) (lf 3539297))) (node (node (node (lf 13745036271621) (lf 139648178307096) (lf 13745036271621) (lf 13745036271621)) (lf 97318121824393) (lf 1925339) (lf 1859763)) (node (node (lf 1677893651) (lf 126455112319016) (lf 1677893651) (lf 1677893651)) (lf 3288719377) (lf 22817570836) (lf 3457285)) (node (node (lf 119307280507017) (lf 16107044971) (lf 119307280507017) (lf 119307280507017)) (lf 1107989974220161174) (lf 1603340847951921220) (lf 3375425)) (node (lf 88521357598865) (lf 175925618933792) (lf 892973) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 47834058006599) (lf 140203773452463)) (node (node (lf 110511187370117) (lf 98966650126366) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 7449731143) (lf 140753864818904)) (node (node (lf 702645114753925252) (lf 12214599734) (lf 702645114753925252) (lf 702645114753925252)) (lf 1466419) (lf 14698569883) (lf 3522841)) (node (lf 1279039888305635340) (lf 16845873339) (lf 9076870068535266394310) (lf 3342667))) (node (node (node (lf 11074117765) (lf 92368640737296) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 44535120453641) (lf 141303419363537)) (node (node (lf 87420906365063) (lf 12214255651) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 53331750412305) (lf 1720444884832075870)) (node (node (lf 47832446984199) (lf 1597547) (lf 47832446984199) (lf 47832446984199)) (lf 1387139475112869924) (lf 69825364451415) (lf 3457321)) (node (lf 105014166282391) (lf 8523341883) (lf 62129453998121) (lf 3539287))) (node (node (node (lf 13355786375) (lf 92369177608216) (lf 13355786375) (lf 13355786375)) (lf 57727649128487) (lf 647245) (lf 2056437)) (node (node (lf 7674638256168252833928) (lf 1925283) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702671) (lf 132505178579089) (lf 3162371)) (node (node (lf 18143619751945) (lf 1925206) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680295) (lf 193520556703776) (lf 3424565)) (node (lf 2214846481) (lf 140200551833775) (lf 876643) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 92369446043676) (lf 22541666230281) (lf 22541666230281)) (lf 128104984289417) (lf 7315529805) (lf 2089207)) (node (node (lf 29139004497941) (lf 139649252048936) (lf 29139004497941) (lf 29139004497941)) (lf 3288702993) (lf 1540282755446259734) (lf 3358983)) (node (node (lf 720660063086346376) (lf 139654083887216) (lf 720660063086346376) (lf 720660063086346376)) (lf 3825655861) (lf 1892455) (lf 3506497)) (node (lf 319523) (lf 811075) (lf 1957999) (lf 3441009))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (lf 1466531) (lf 1613893) (lf 69826438291535)) (node (node (lf 79791760605864921497911300) (lf 109961632350236) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1044931881915941000) (lf 14027432133) (lf 16577781943)) (node (node (lf 1946329093) (lf 12080300084) (lf 1946329093) (lf 1946329093)) (lf 91882494582086001678942224) (lf 1794139) (lf 3178765)) (node (lf 972865490711117960) (lf 31339772715033) (lf 56631493189671) (lf 3342663))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 56630687883271) (lf 62129856946257)) (node (node (lf 110512261243017) (lf 10603905054) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 14027448463) (lf 8523833435)) (node (node (lf 47830433718291) (lf 139650191573046) (lf 47830433718291) (lf 47830433718291)) (lf 92484965266054652776169490) (lf 14832730268) (lf 3522845)) (node (lf 88521223348365) (lf 16845856923) (lf 9076870067985174806694) (lf 3375445))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1105927) (lf 1105927)) (lf 127004935774343) (lf 12101532530700077023240) (lf 9445818464107210014928)) (node (node (lf 927837191354310790) (lf 13422362659) (lf 927837191354310790) (lf 927837191354310790)) (lf 8707709976289488437388) (lf 62128917192777) (lf 141304358985919)) (node (node (lf 100615582834835) (lf 17047249022) (lf 100615582834835) (lf 100615582834835)) (lf 103915996995733) (lf 105785658228184424664121374) (lf 3244331)) (node (lf 122608365592719) (lf 8523341871) (lf 15638257865) (lf 3342687))) (node (node (node (lf 13356032135) (lf 109961363914776) (lf 13356032135) (lf 13356032135)) (lf 89464347790445215167578120) (lf 1679555) (lf 2023651)) (node (node (lf 14161207443) (lf 98967321215016) (lf 14161207443) (lf 14161207443)) (lf 12819226767) (lf 1080978823360086160) (lf 3252619)) (node (node (lf 10330428896601853558792) (lf 1925216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835849238) (lf 7047241765) (lf 3408183)) (node (lf 6509830173) (lf 4228325409) (lf 2056427) (lf 3424615)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 4899512325) (lf 110621361574202983892762670)) (node (node (lf 92919001325703) (lf 10469859356) (lf 92919001325703) (lf 92919001325703)) (lf 876591) (lf 15906480325) (lf 17248985305)) (node (node (lf 86321931657363) (lf 15772057652) (lf 86321931657363) (lf 86321931657363)) (lf 97318390276241) (lf 1558312547588464666) (lf 3211543)) (node (lf 102815008792731) (lf 3825541145) (lf 13208337187768711561254) (lf 3457353))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (lf 56628540153895) (lf 127007486189767) (lf 62129454063665)) (node (node (lf 9887797121270329483268) (lf 15771877406) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315234853) (lf 14966972559) (lf 1144052309766652090)) (node (node (lf 30238247673863) (lf 1597526) (lf 30238247673863) (lf 30238247673863)) (lf 12550856883) (lf 53332690034719) (lf 3211559)) (node (lf 8117414155484147122316) (lf 103916332548268) (lf 7047274537) (lf 3490133))) (node (node (node (lf 2617434119) (lf 15771762704) (lf 2617434119) (lf 2617434119)) (lf 8486322024707362447522) (lf 119311039013001) (lf 9445818464106941382832)) (node (node (lf 114909770817679) (lf 786467) (lf 114909770817679) (lf 114909770817679)) (lf 7449485359) (lf 101553310987325458780586000) (lf 9445881521099734106302)) (node (node (lf 100615985488019) (lf 13422649416) (lf 100615985488019) (lf 100615985488019)) (lf 1098981675319574676) (lf 139652943790286) (lf 3178801)) (node (lf 8191210140627843104910) (lf 69823216672815) (lf 16175145129) (lf 3473761))) (node (node (node (lf 22541666164743) (lf 10201423896) (lf 22541666164743) (lf 22541666164743)) (lf 97318121824421) (lf 1794255) (lf 2056403)) (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 2785348) (lf 3350935)) (node (node (lf 84122774184073) (lf 15772467302) (lf 84122774184073) (lf 84122774184073)) (lf 105015642742935) (lf 7315726373) (lf 3522871)) (node (lf 6509830161) (lf 175926021652512) (lf 7584194637) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 3557072901) (lf 109964384813188) (lf 140203907735759)) (node (node (lf 92918464454789) (lf 10603487262) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 6376005711) (lf 140753999134936)) (node (node (lf 99516339658901) (lf 13087719478) (lf 99516339658901) (lf 99516339658901)) (lf 797232803100295312) (lf 14832853147) (lf 3424537)) (node (lf 981886983952621714) (lf 8254873627) (lf 131407143526599) (lf 3244363))) (node (node (node (lf 10000343173) (lf 86871082516496) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 1035941177349128326) (lf 13577312605488242360368)) (node (node (lf 112710479126669) (lf 11275624488) (lf 112710479126669) (lf 112710479126669)) (lf 11879686285) (lf 53331750412361) (lf 25502367852)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 69825498701903) (lf 3375401)) (node (lf 52231030431771) (lf 1564735) (lf 7584161865) (lf 3424599))) (node (node (node (lf 9597689991) (lf 86871619387416) (lf 9597689991) (lf 9597689991)) (lf 26940786663461) (lf 8560262138234951729288) (lf 811059)) (node (node (lf 7674638247921714299016) (lf 876579) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449600047) (lf 132505178595473) (lf 9408965512754617893054)) (node (node (lf 1253401) (lf 786518) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 193520556818464) (lf 3309875)) (node (lf 2214846493) (lf 140200551866551) (lf 1925227) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 86871887822876) (lf 22541666164741) (lf 22541666164741)) (lf 128104984289447) (lf 1053962173398220994) (lf 1728691)) (node (node (lf 1946329107) (lf 11275165736) (lf 1946329107) (lf 1946329107)) (lf 7583703087) (lf 22817570836) (lf 3482023)) (node (node (lf 119307817394325) (lf 16108052592) (lf 119307817394325) (lf 119307817394325)) (lf 1107986125593821334) (lf 1603340847951921188) (lf 3408193)) (node (lf 88521223381137) (lf 1597507) (lf 132507057627309) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 99517145063557) (lf 56630151028807) (lf 8855513644349823500462)) (node (node (lf 110512261111941) (lf 100066161770526) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 7449862223) (lf 2056315)) (node (node (lf 810731505810817156) (lf 126456051843126) (lf 810731505810817156) (lf 810731505810817156)) (lf 3691421747) (lf 9224371956933029675162) (lf 3277083)) (node (lf 1279039888305586188) (lf 12819325107) (lf 9076870068535266394278) (lf 3178833))) (node (node (node (lf 11074183301) (lf 98965710602256) (lf 11074183301) (lf 11074183301)) (lf 96218610196615) (lf 57729796874309) (lf 141303419363505)) (node (node (lf 113809185431687) (lf 12215148598) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 53331750395977) (lf 1720444884832075838)) (node (node (lf 84022336846697872777953286) (lf 1925315) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1387139475112869908) (lf 52232909938719) (lf 3506473)) (node (lf 122606352326807) (lf 4228309039) (lf 13282160193960348811304) (lf 3359067))) (node (node (node (lf 10134610055) (lf 98966247473176) (lf 10134610055) (lf 10134610055)) (lf 31339370061861) (lf 745549) (lf 2007267)) (node (node (lf 1543675923) (lf 16107044899) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 132505178546321) (lf 3187075)) (node (node (lf 31338296188949) (lf 16107044950) (lf 31338296188949) (lf 31338296188949)) (lf 34638307581975) (lf 1859683) (lf 3473717)) (node (lf 6509830175) (lf 140200551833759) (lf 1007723) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 98966515908636) (lf 40133852274697) (lf 40133852274697)) (lf 792726454291169416) (lf 5436448781) (lf 2023655)) (node (node (lf 1946361877) (lf 100067638165556) (lf 1946361877) (lf 1946361877)) (lf 7583703085) (lf 188022797295638) (lf 3383707)) (node (lf 7969714099905612644488) (lf 31339772813353) (lf 57731273482311) (lf 3522881)) (node (lf 417827) (lf 1614019) (lf 69826572574823) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3391859) (lf 155655) (lf 155655)) (lf 1859747) (lf 5167980613) (lf 69826438291503)) (node (node (lf 84122371432583) (lf 10469687324) (lf 84122371432583) (lf 84122371432583)) (lf 385069) (lf 14832771277) (lf 17249001705)) (node (node (lf 3557007381) (lf 12080382004) (lf 3557007381) (lf 3557007381)) (lf 97318524493969) (lf 8255168603) (lf 3244301)) (node (lf 10404224882845128286226) (lf 3825639465) (lf 61029808136231) (lf 3375433))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (lf 30239724216359) (lf 98530627489893313900199942) (lf 62129856716849)) (node (node (lf 1155085) (lf 10603986974) (lf 1155085) (lf 1155085)) (lf 3288703013) (lf 14966972615) (lf 8523833403)) (node (node (lf 17044108140551) (lf 13422362691) (lf 17044108140551) (lf 17044108140551)) (lf 12282405043) (lf 1826911) (lf 3227941)) (node (lf 6936696433977169445004) (lf 9224227824150620029082) (lf 1908841) (lf 3391829))) (node (node (node (lf 1543577607) (lf 9664380944) (lf 1543577607) (lf 1543577607)) (lf 127005875364007) (lf 12101532530700077006856) (lf 9445818464107210014896)) (node (node (lf 1187857) (lf 13423108168) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 53331750363153) (lf 141304358953199)) (node (node (lf 87421443301511) (lf 13422477384) (lf 87421443301511) (lf 87421443301511)) (lf 103915996881045) (lf 105785658223678075989245982) (lf 3260715)) (node (lf 7010483411371519295630) (lf 8523341855) (lf 15638257833) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 10201251864) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826474012186542088) (lf 1794253) (lf 2023635)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (lf 16040583343) (lf 1080978823225868432) (lf 3260675)) (node (node (lf 10330428900450345598984) (lf 16107044960) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 11437260579116744491030) (lf 7315677221) (lf 3424567)) (node (lf 2214797329) (lf 3825606689) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 3557105701) (lf 630853) (lf 140203907735783)) (node (node (lf 110511187370119) (lf 15771861020) (lf 110511187370119) (lf 110511187370119)) (lf 10994736881380318609442) (lf 14832738445) (lf 17248887001)) (node (node (lf 99516071190675) (lf 131953475846196) (lf 99516071190675) (lf 99516071190675)) (lf 132503030833321) (lf 14967087323) (lf 3277079)) (node (lf 120407194837147) (lf 1531963) (lf 13208364209916567142438) (lf 3490121))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (lf 56627600613383) (lf 127007083520135) (lf 13577312605488510992464)) (node (node (lf 86321394720901) (lf 131951999451166) (lf 86321394720901) (lf 86321394720901)) (lf 7315234829) (lf 16040714383) (lf 25502367852)) (node (node (lf 47830433718279) (lf 786499) (lf 47830433718279) (lf 47830433718279)) (lf 12282388627) (lf 53332690001999) (lf 3227943)) (node (lf 8117414157133615890572) (lf 103916332548252) (lf 62129454243913) (lf 3539285))) (node (node (node (lf 4764917767) (lf 131951059927056) (lf 4764917767) (lf 4764917767)) (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 9445818463007429755056)) (node (node (lf 97316510998665) (lf 1335392) (lf 97316510998665) (lf 97316510998665)) (lf 4228243495) (lf 101553901283135817486237712) (lf 9445881521099733975230)) (node (node (lf 100615985488007) (lf 15772221512) (lf 100615985488007) (lf 100615985488007)) (lf 1098977826827436180) (lf 122610177917086) (lf 3211569)) (node (lf 8191210140627843072142) (lf 69823216672799) (lf 132506789159081) (lf 3490145))) (node (node (node (lf 40133852209159) (lf 15771828248) (lf 40133852209159) (lf 40133852209159)) (lf 92919941079177) (lf 1925327) (lf 2056371)) (node (node (lf 15944596496403) (lf 11274993704) (lf 15944596496403) (lf 15944596496403)) (lf 3288719401) (lf 2785300) (lf 3416479)) (node (node (lf 119307280507029) (lf 131956831289446) (lf 119307280507029) (lf 119307280507029)) (lf 855784546461073558) (lf 7046996005) (lf 3277119)) (node (lf 88521357631641) (lf 175926021586976) (lf 7584194605) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (lf 88253503491431971867082756) (lf 112163408068740) (lf 140203907735727)) (node (node (lf 110510650499205) (lf 10940039198) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 7449747535) (lf 135256306680024)) (node (node (lf 99516071190661) (lf 109963377180726) (lf 99516071190661) (lf 99516071190661)) (lf 1080961229026328744) (lf 14967070931) (lf 3473689)) (node (lf 1286173) (lf 12819341499) (lf 127008828350631) (lf 3260747))) (node (node (node (lf 11074084997) (lf 9663963152) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 1646665) (lf 13577312604388730732592)) (node (node (lf 95118293049477) (lf 12080021539) (lf 95118293049477) (lf 95118293049477)) (lf 15906250925) (lf 62127843434569) (lf 3113068)) (node (node (lf 47830836371463) (lf 876611) (lf 47830836371463) (lf 47830836371463)) (lf 29140480991253) (lf 53332689936415) (lf 3408169)) (node (lf 105014166282395) (lf 4228341815) (lf 7584161833) (lf 3473751))) (node (node (node (lf 10134560903) (lf 10200834072) (lf 10134560903) (lf 10134560903)) (lf 31338833174565) (lf 8560262142083443769480) (lf 203417839222834)) (node (node (lf 7674638256168252850316) (lf 1925155) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879702695) (lf 132505178579145) (lf 17249067249)) (node (node (lf 31337759301653) (lf 15435874390) (lf 31337759301653) (lf 31337759301653)) (lf 34638441930775) (lf 1585320401457250336) (lf 3375413)) (node (lf 2214846489) (lf 140200551866527) (lf 893035) (lf 3391845))) (node (node (node (lf 40133852209157) (lf 10469269532) (lf 40133852209157) (lf 40133852209157)) (lf 128104447402121) (lf 1679437) (lf 9224480056518695862450)) (node (node (lf 3556941843) (lf 15771959336) (lf 3556941843) (lf 3556941843)) (lf 3288703017) (lf 52232641372183) (lf 3514795)) (node (node (lf 119307280490633) (lf 17046683755) (lf 119307280490633) (lf 119307280490633)) (lf 1107989974220062870) (lf 1603338648525766692) (lf 3440961)) (node (lf 1335331) (lf 565315) (lf 131957302051020) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 56630687899719) (lf 9372026984762365821102)) (node (node (lf 92919001391241) (lf 10603749406) (lf 92919001391241) (lf 92919001391241)) (lf 1532067) (lf 14027448519) (lf 1040507)) (node (node (lf 1237015) (lf 12214689846) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 14832845004) (lf 3293467)) (node (lf 88521223397525) (lf 12819325083) (lf 8781695141208057757862) (lf 3211601))) (node (node (node (lf 13221666949) (lf 100065222246416) (lf 13221666949) (lf 13221666949)) (lf 127005338443943) (lf 12101532530700077023300) (lf 141303419314385)) (node (node (lf 96217938927759) (lf 548899) (lf 96217938927759) (lf 96217938927759)) (lf 12684992653) (lf 62127843418185) (lf 1720444884831944766)) (node (node (lf 84023517438318590189256710) (lf 16107044931) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363446580124630417428) (lf 69825364418639) (lf 3522857)) (node (lf 122608365592731) (lf 4228309023) (lf 16175145191) (lf 3211615))) (node (node (node (lf 11208351879) (lf 100065759117336) (lf 11208351879) (lf 11208351879)) (lf 57727649128457) (lf 745551) (lf 2007251)) (node (node (lf 10134659219) (lf 16107462768) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1080978823360118984) (lf 3195139)) (node (node (lf 84626873552489231146975240) (lf 17046683734) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 11437260579666835947558) (lf 843875) (lf 3506485)) (node (lf 2214830105) (lf 140200551768223) (lf 1941739) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 100066027552796) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957412) (lf 7315497029) (lf 2023607)) (node (node (lf 29138736029701) (lf 12080144436) (lf 29138736029701) (lf 29138736029701)) (lf 3288670225) (lf 188022327394326) (lf 3178761)) (node (lf 972865490711134356) (lf 31339772813337) (lf 57731273482279) (lf 3547567)) (node (lf 811043) (lf 1630403) (lf 62129856897103) (lf 3482023))))) (node (node (node (node (node (lf 286727) (lf 3424627) (lf 286727) (lf 286727)) (lf 1351717) (lf 5167980613) (lf 110620845065368920025317422)) (node (node (lf 92918464454791) (lf 10469769244) (lf 92918464454791) (lf 92918464454791)) (lf 368675) (lf 15906513101) (lf 17249001689)) (node (node (lf 3556941829) (lf 126455917625396) (lf 3556941829) (lf 3556941829)) (lf 132503030849705) (lf 6376087579) (lf 3326221)) (node (lf 10404369013426501148690) (lf 3825639449) (lf 13208364209916567371846) (lf 3408201))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (lf 56628003282983) (lf 98531217785703672605851654) (lf 62129722695761)) (node (node (lf 15944059559941) (lf 126454441230366) (lf 15944059559941) (lf 15944059559941)) (lf 7315267629) (lf 16040714439) (lf 17114816731)) (node (node (lf 30238650343447) (lf 13423370312) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 53332690034775) (lf 3309861)) (node (lf 8117288054694580748428) (lf 103916399665309) (lf 7584161895) (lf 3424597))) (node (node (node (lf 2617319431) (lf 9664462864) (lf 2617319431) (lf 2617319431)) (lf 127005875298439) (lf 119311039013063) (lf 8892402629997261095088)) (node (node (lf 44531361882121) (lf 704547) (lf 44531361882121) (lf 44531361882121)) (lf 3288719399) (lf 62127843385361) (lf 141304358887615)) (node (node (lf 100615985504407) (lf 13422559304) (lf 100615985504407) (lf 100615985504407)) (lf 846776247694688404) (lf 140202699612319) (lf 3309867)) (node (lf 8191075032088930599054) (lf 34638576148511) (lf 128108608430249) (lf 3408225))) (node (node (node (lf 1122313) (lf 10201333784) (lf 1122313) (lf 1122313)) (lf 89464347826477860678582280) (lf 1925325) (lf 2023603)) (node (node (lf 14161240211) (lf 11274838056) (lf 14161240211) (lf 14161240211)) (lf 16040452239) (lf 14698569875) (lf 3293443)) (node (node (lf 10330428900450345582600) (lf 17046683744) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 105015642841255) (lf 6644342821) (lf 3473719)) (node (lf 53328528744465) (lf 1441185969377509408) (lf 925805) (lf 3506535)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 2751766533) (lf 565253) (lf 132507192058063)) (node (node (lf 110512261111943) (lf 131951865233436) (lf 110512261111943) (lf 110512261111943)) (lf 1433773) (lf 1695823) (lf 1153056760913527000)) (node (node (lf 99516339626131) (lf 139650057355316) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833297) (lf 14832853203) (lf 3375385)) (node (lf 120407060603027) (lf 4228341787) (lf 131407277777063) (lf 3162443))) (node (node (node (lf 4630683653) (lf 83572547584016) (lf 4630683653) (lf 4630683653)) (lf 30239724199943) (lf 1035941177416278210) (lf 13577312605488510992432)) (node (node (lf 95117487743109) (lf 139648580960286) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 8781650092566125265038) (lf 25502367852)) (node (node (lf 47832447000599) (lf 1597536) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 69825498701911) (lf 3309863)) (node (lf 1302559) (lf 103916332482716) (lf 62129454243881) (lf 3359063))) (node (node (node (lf 4765048839) (lf 139647641436176) (lf 4765048839) (lf 4765048839)) (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 1007715)) (node (node (lf 6493974569610265067656) (lf 15435874339) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7449468967) (lf 132505178595529) (lf 9445881521099197104318)) (node (node (lf 711652314142883974) (lf 131954818023496) (lf 711652314142883974) (lf 711652314142883974)) (lf 9002857884217955877012) (lf 53332689952801) (lf 3244337)) (node (lf 8191210140077751713934) (lf 96114251522628260181950494) (lf 15638012073) (lf 3514795))) (node (node (node (lf 40134925950983) (lf 131951596797976) (lf 40134925950983) (lf 40134925950983)) (lf 128104447402149) (lf 1794243) (lf 1859795)) (node (node (lf 29138736029715) (lf 11275075624) (lf 29138736029715) (lf 29138736029715)) (lf 62125695688745) (lf 22817570836) (lf 3449251)) (node (node (lf 119307817394327) (lf 139653412798566) (lf 119307817394327) (lf 119307817394327)) (lf 1107989974220161190) (lf 7315431461) (lf 3350935)) (node (lf 88521357631633) (lf 1441185969377509408) (lf 893005) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (lf 99517413531813) (lf 1630279) (lf 140203773452495)) (node (node (lf 92919001325701) (lf 92369580261406) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 6375989319) (lf 140753999036632)) (node (node (lf 99516339626117) (lf 12214517814) (lf 99516339626117) (lf 99516339626117)) (lf 1080961229026328720) (lf 14967070875) (lf 3490073)) (node (lf 1279039888305635348) (lf 12685107355) (lf 131407143297191) (lf 3293515))) (node (node (node (lf 13221568645) (lf 10939924496) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 57729796874311) (lf 132507192074449)) (node (node (lf 918828892453707908) (lf 12080930868) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 62128917192783) (lf 2089087)) (node (node (lf 47832447049751) (lf 1925187) (lf 47832447049751) (lf 47832447049751)) (lf 31339638464533) (lf 69825498701855) (lf 3424553)) (node (lf 88521357582479) (lf 4228341791) (lf 7047028777) (lf 3490135))) (node (node (node (lf 11208302727) (lf 10939990040) (lf 11208302727) (lf 11208302727)) (lf 22542605918217) (lf 8560262142083443753096) (lf 2023669)) (node (node (lf 7674638256168252850312) (lf 1335403) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819243183) (lf 114912724066449) (lf 17249059056)) (node (node (lf 31337759301641) (lf 876630) (lf 31337759301641) (lf 31337759301641)) (lf 31339772698647) (lf 1585320401457250336) (lf 3391797)) (node (lf 53328528793625) (lf 105015642808479) (lf 909419) (lf 3424613))) (node (node (node (lf 40134925950981) (lf 10940022812) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 5436448837) (lf 2007221)) (node (node (lf 15944596496389) (lf 131952670539816) (lf 15944596496389) (lf 15944596496389)) (lf 62125695672361) (lf 188022797295686) (lf 3547567)) (node (node (lf 119307817394313) (lf 17047576702) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 1603340847951675428) (lf 3473729)) (node (lf 303139) (lf 581699) (lf 130307833036972) (lf 3408241)))) (node (node (node (node (lf 873787397950718084) (lf 3506557) (lf 873787397950718084) (lf 873787397950718084)) (lf 774711505958748292) (lf 47833655336967) (lf 9372022478413690945710)) (node (node (lf 110511187435657) (lf 13087522846) (lf 110511187435657) (lf 110511187435657)) (lf 1925307) (lf 14966989007) (lf 1007707)) (node (node (lf 17044108140563) (lf 15772074038) (lf 17044108140563) (lf 17044108140563)) (lf 3959873587) (lf 14832844956) (lf 3391773)) (node (lf 121506840682651) (lf 16845889723) (lf 9076843046387410583718) (lf 3244369))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 100616656707719) (lf 12101424440460528091144) (lf 141303419314353)) (node (node (lf 113810124972175) (lf 1597475) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 62128917192781) (lf 1720444884026638398)) (node (node (lf 84023517546408279781031942) (lf 16107724912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1387137825643986964) (lf 52232641437727) (lf 3162411)) (node (lf 105014031999119) (lf 8523341879) (lf 132506789404873) (lf 3293535))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 11208417415) (lf 11208417415)) (lf 89462576903014139050622984) (lf 12175328519692063703106) (lf 2007219)) (node (node (lf 14161191059) (lf 17046683683) (lf 14161191059) (lf 14161191059)) (lf 11745419407) (lf 941365585509941392) (lf 3219847)) (node (node (lf 10330320810210796666888) (lf 15435874400) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437260579666835947542) (lf 1053968771877191842) (lf 3522869)) (node (lf 53328528777241) (lf 1144019321196298414) (lf 1958123) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 10469531676) (lf 40134926082057) (lf 40134926082057)) (lf 1044928033423917192) (lf 5167947789) (lf 17114783975)) (node (node (lf 1677893637) (lf 13087703092) (lf 1677893637) (lf 1677893637)) (lf 7583703081) (lf 14564270233) (lf 3211529)) (node (lf 972861642219094152) (lf 3825655849) (lf 61029942616135) (lf 3211591)) (node (lf 1351843) (lf 1728707) (lf 62129856897071) (lf 3506545))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ee0e983bd07d5 0x13da4bec41d09ed 0x2a4bfc4210a5a 0x117a4c0c1330272) (w 0x15642a984bf0a4e 0xdb433383749307 0xdd640787c886db 0x5842a989858e26)) (q (w 0x197c1a849878202 0x8741d48347868e 0xc941b84989822e 0x45c10d83469317) (w 0x263e34e86bc931b 0x1ea42754991879a 0x15dc379c7d90de6 0x264e2f384090b66))) (q (q (w 0x7a4cac5c708a1 0x1f524cbc08d0132 0x26663fb87d59032 0x1c3c37d87af09f1) (w 0x14c427c499b82ca 0xc6c080833a933b 0x268641287ae933f 0x20943b049a38f0a)) (q (w 0x26424d3c70f134b 0x206440b49a98a6e 0x1ab44d6c7c71357 0xb9c06049af8aa6) (w 0x123428684729363 0x166a246c1a50352 0x5824d9c6670ce2 0x17ec35d49b5825e)))) (q (q (q (w 0x26e64d0870e936f 0x19441af49bb89f6 0x20a43b489bd8d7a 0x1ecc3db86ef0dea) (w 0x4dc18d835e937f 0xcbc19683de9383 0x43408a801e9387 0x271e4128822938b)) (q (w 0x272e35e89c9902a 0x273634e85410d62 0x273e0c4810f0349 0x27460a08145003d) (w 0x4dc27e49d3815a 0x275e4d587f693ab 0xcea4ecc62d0d5a 0xcac0c849db81f2))) (q (q (w 0x4a44ce49dd865a 0x277e2ae8586933b 0x219c4f0c4ff128d 0x1f1c40c871e93c7) (w 0x1ebc41287a28e3f 0x279e40c877293cb 0x1a6634c86570d2d 0x1f124f4c8130f21)) (q (w 0x27b641189eb904a 0x200e37d88030ca9 0x1ed24f7c80f0eb1 0x1d524f8c7e50ffa) (w 0xf6c1b649f3934a 0x1a624fbc24113eb 0xf6c1b849f98b9e 0x20643d249fb8d02))))) (q (q (q (q (w 0x1eba4ffc7c713fb 0x280627b89eb93d6 0x1de4501c7cf0f99 0x281e4f38756940b) (w 0xe4e2848393030d 0x1c84284c80f0f4d 0x27ea504c19b09e2 0xefc35e4a0b864a)) (q (w 0x283e4128770941b 0x1dc2385c70b0275 0xfbc1ae8a11934a 0x28560f681c49427) (w 0x285e3ba89ef0681 0x85c15043e787ce 0x286e0f681789433 0x71a50ec4ff1201))) (q (q (w 0x1d841ae4a1f83da 0x288e33c895c9443 0x1f7c512c8250fe9 0x28a650883ee944f) (w 0x1e5a515c7c50aad 0xa3422f87470f82 0x28be11f8372945b 0x2402518c67d0d25)) (q (w 0xca41a54a338cee 0x28de2e78694946b 0x1d2614686eb0e91 0xdc251cc68106e1) (w 0x194c2ba4a3b865a 0x28fe0f6817a947b 0x225a520c65f06e5 0xc941a54a4383da)))) (q (q (q (w 0x114c2418454948b 0x292615782a0948f 0x1d72525c8190ead 0xcf4526c7ab0f9e) (w 0x13fc4a24a4f89de 0x1f643fe87a894a3 0x15d452ac4ef14a7 0x29664ff855894af)) (q (w 0x296e12086830b41 0xa8252ec23906d9 0x283c4114a5f87a6 0xfc2531c3ef14c3) (w 0x29642794a65940e 0x29a63e787aa94cf 0x9fa535c1ed1149 0x1f7a536c1ff0402))) (q (q (w 0x29c63e98a6f904a 0xdca539c6a30d79 0x2372332c6650ce6 0xdca53aca6d0b9a) (w 0x1d1c1464a778d02 0x208e51288228e8f 0x90c1404a258d76 0x73253dc5c714f3)) (q (w 0x227c00f4a7d87b6 0x27444514895912a 0x3a244fc8c91256 0x50c00f41b5836a) (w 0x250c4918a7f8292 0x2a0e50883ea9503 0x206a4f7c9ef1035 0x29941a04a85901e)))))) (q (q (q (q (q (w 0x1ad2543c20d05fe 0x1a743584a898bce 0x2a3604f817a9517 0x2a3e4ad86d512b9) (w 0xfc41f582ff077e 0x1a742f38a8e9523 0x191a547c6b10d6a 0x269440a4a938bee)) (q (w 0x1a741df86b106ba 0x2a5e1df835c952b 0x2a66088810b003d 0x2a6e1df8a8306b9) (w 0xfac4f3c9e7102d 0x1d5c40c8734953b 0xbfc2da833904c2 0x4440c14a9f841a))) (q (q (w 0x50c53f89971543 0x5f4085899694ff 0x1dd253fca7f0302 0x152a551c737101e) (w 0x7340e284a50a2e 0x2a9e0ed8852954b 0x1da437a87b709ed 0x2aa61df852f06ba)) (q (w 0x20a43d9c80f0f65 0x2834556c4f71557 0x2aa62978aa90ca2 0x2abe0ed83c507dd) (w 0x1f24558c80f0f11 0x2ad62ab84431567 0x20a43b2c80f0ec9 0x2ae635e835d156f)))) (q (q (q (w 0x1d0c55dc80d0dc1 0xaec1414abd8016 0x2afe35586748577 0x1e4a560c80f0e6d) (w 0x2aee22f800b1576 0x7340e781ef13b9 0x1b0c1b849dd86e2 0x1ac2561c32d0cea)) (q (w 0x2b1e2ac8ac5935a 0xce250cca190699 0x205c3574ac98636 0x2b36192834c9597) (w 0x13aa567c52f09ed 0x1bec3d18ad18812 0x14bc27b8ad38f5e 0x2b5e0f5855895ab))) (q (q (w 0x2b663d288190f0d 0x10242d984eb087a 0x21bc56ec4c315b7 0x105c56a88710daa) (w 0x2b7e1df83ee95ab 0xde4570c31b06b9 0x2b96106857495c7 0x155c573c9ed0d79)) (q (w 0xf7a574c3c50a6e 0xf7e0e681c7073a 0x3a2374c6eb0dd1 0x20443c746eb8652) (w 0x13aa381c45f0e06 0xa82575c6ed0f4a 0xd341a583d1056e 0x7a576c3251316))))) (q (q (q (q (w 0x280c2a84aef821e 0x2b544324af19056 0x2bce3e787b695ab 0x20545444af58ed2) (w 0x1bec3d784f695ef 0x105c57bcaf715f3 0x153c16983ec95f7 0x16d431786350c16)) (q (w 0x117c3c886df0fda 0xbfc353847308ea 0x9041ed88590da6 0x21ac436867b0af2) (w 0x117a36fc6b710be 0x1b843718793081a 0x1b7c42e84fd1302 0x13ac276802f0bce))) (q (q (w 0x1ebc3b987f70f4e 0x206c37d86ed0dde 0x105c1fe8815102e 0x217c43588550b2e) (w 0x149c296886f0856 0x218c432853110a6 0x21bc36b8afb1512 0x28d236fcad510ca)) (q (w 0x263400f8981821e 0x2b561068260946b 0xcac1504afb8b6a 0x2bfe40a86b095fb) (w 0x1a7427b87af0df6 0x21c4581c52f1603 0x105c43286df0daa 0x21c458088648dbf)))) (q (q (q (w 0x1b7c29284170daa 0x2c1610689929603 0x2bda583c3bf15c5 0x21bc43286df0a4a) (w 0x2ae236fc4171602 0x4142764af7877e 0x2c2640a8a8a9603 0x2c0a585c7af0df6)) (q (w 0x19dc3484b0d882e 0x14dc1e68ab8961f 0x26b42ac4b118d3a 0x8342db85749627) (w 0x21c45868864962b 0x2c6633d8690962f 0x2b8a58dc6df0b22 0x13dc3db86f50ed2))) (q (q (w 0x90442e88650766 0x19dc42d8223082e 0x196436486cb0a4a 0x1b7c58b867b1636) (w 0x28141f54b1d8b2e 0xe140ed8b1f8aa6 0x216412483db10a6 0x14941d982dd163a)) (q (w 0x19dc36486cb10b6 0x80433d8b1b0cb2 0x2c5c36f859700c6 0x280650085528dbf) (w 0x1bd43b4838106c5 0x240c09784f70f6e 0x23ec1d98525082e 0x88c33d86910cee))))))) (q (q (q (q (q (q (w 0x27fc2a94b178b22 0x1f1c0f4855293ff 0x13b43d286ed1637 0x2c5c0808525163b) (w 0x2c862f38920962f 0x1a42591c5e712b5 0x2c5c3658b258cb2 0x1b7c2cb85910cf6)) (q (w 0x2c9e54e86b0962f 0xcec594ca0707d5 0x1e9c08084ec9657 0x1562596c81b0dde) (w 0x2cb44814b2f8986 0x2c5c59286c8965b 0x2c5e2cb85910cf6 0x190a592cac50aa5))) (q (q (w 0x261a15ac64b056a 0x256c0eb81290712 0x261e45688f7121a 0x2674598c9eb0aa5) (w 0x7a45434b3383ae 0x225c44c83890202 0xe240808a86966b 0x75c59988ed1206)) (q (w 0xa8415a8987166a 0x14042a6844708e2 0x149425283d307b6 0x196433b86c90d96) (w 0x90412286910d32 0x80433d8417162e 0x261e36f85970b22 0x2a1e32182b50bed)))) (q (q (q (w 0xd8258bc6a90541 0xc6c27c8b3595ea 0x17b43574b37825e 0x2b2e3768aca9673) (w 0x1e3259dc9ab0e21 0x110c39d878d8f9e 0xbfc2dc84c304ce 0x1c6637b8718967b)) (q (w 0x23ea59fc4c90aad 0x19dc5a0c3870702 0x9042c8867b0d22 0x2d160f48ade9687) (w 0xbac40b86ed0ee6 0x1ec204843e968f 0x12c4223883b1466 0x179c48686430622))) (q (q (w 0x105c5a386ad0bca 0x1914486443f8d3a 0x2cb2519c5e50bce 0x10fc51986ad1552) (w 0x164411184170d32 0x19dc12088fb0b2e 0x2d1221fc7890d3a 0x206c3568a3305d6)) (q (w 0x21ea3c4c69d0eea 0x1bbc21f4a3381f6 0x19dc47d890f0f12 0x2d0c12085970b22) (w 0x1e262588558887f 0x164433d843f0d21 0x2cb6284881a887f 0x2d1637a87ab09d9))))) (q (q (q (q (w 0x2d264cf8b478eba 0x1ac45a2cb45103d 0x1a745a6c1011697 0x1bbc3d384ec969f) (w 0x1b8c370800a96a3 0x288637d8a2096a7 0x4045a78b491245 0x10fe1208b43087e)) (q (w 0x2d0e5a3820d0681 0x261c21f88f90712 0x2b3a5a4c6df0202 0x2d562768b4f93ca) (w 0x2d245abc69d1695 0x190a5a4c6df0202 0x12c43214b5989be 0x192c24385f696b7))) (q (q (w 0x15bc1324b5d8c8a 0x1ab40ad81590ad2 0x1f1440a84eb0aa6 0x1ebc37d87330f46) (w 0x240c2978b55159e 0x19dc471890f0d3a 0x253a5afc223082e 0x2d7c3484b618bce)) (q (w 0x1b7c4c3843f1692 0x59221fc5910cf6 0x1e9c275498780f2 0x2d7e40d86ef1693) (w 0x1fca5b1c4091201 0x17943234b658e92 0x20542ac86ad0962 0x102448a4b678f8a)))) (q (q (q (w 0x2dae23e86ac96d3 0x1dc45b382eb07dd 0x91457e837096cf 0x3ac2794b6d8402) (w 0x2dc6192834896df 0x1cda5b9c4c51075 0xe7c33a437586ea 0xa845b6832b0e6f)) (q (w 0x1cf25bac2450402 0x1bdc3b5473d8dee 0x2dde194801e8ed7 0xa825bcc34b131a) (w 0xe0454b4b7b847a 0x2dfe2f388f696fb 0xa323afc6f70ebd 0x2acc2ac4abd957a))) (q (q (w 0x2e0e5a3833a9703 0xe1c0808b858ca2 0x2e1e4718b4d969a 0xa325c4c4c30879) (w 0xecc36947438e86 0x1ab4328869b06ba 0x1bec37787611036 0x1ab25c5c7a30f4e)) (q (w 0x1e8c2764b45968a 0x2e3e3288b44971b 0x2e4647582411229 0xe0447c82411245) (w 0x193c2b84b938716 0x2e5e3c9845e972b 0x2e661d483a70541 0x86c5bb4b7996f2)))))) (q (q (q (q (q (w 0x1ad21a8c3510696 0xe6450c4b7793ce 0x1fea50cc5e30cda 0x2e6e3e587fb8ffa) (w 0x1b4a5cec5590c6a 0xb743694b9f8a4a 0x1564559843c9743 0x130c20485b31747)) (q (w 0x10242d9843c974b 0x151c0c6851a974f 0x1f543c3451b8d4e 0x2bee17f8afa9753) (w 0x20025d5c7d50e69 0x1bde3bd86350dee 0xd2a5d6c03b0695 0x40419e4baf856e))) (q (q (w 0xefc5148b7c9763 0x1e2e3fe878a96fb 0x3260e780c90391 0xcc2519c1011465) (w 0x132442140e581ca 0x1dd41f74bb38986 0x2ede4fe8710976b 0x1b6636d86d90015)) (q (w 0x2bba36dc77307e1 0x2e645b8834b0076 0x38c33a4aef864a 0x2eee3fe87389773) (w 0x26e427e4bbd8e2a 0x2efe09789b51373 0x13f25e0c1df0aa5 0x47427c4b35966a)))) (q (q (q (w 0x226437d89fb0f5e 0x2f0e2a98b330f8a 0x14c436983db1131 0x2c0c4878bc30a4a) (w 0x19ec20b8b4d03d2 0x19dc32f86590b2e 0x2ec63af8bb09787 0x2f0c5e2cb4d1205)) (q (w 0x19dc5e24bc38cee 0x243436a890e978b 0x194435685e71552 0x1bd440a876906c2) (w 0x13f43d787b70df6 0x2f145a688fb025e 0x88c20b86771786 0x2f1632886b09787))) (q (q (w 0x1bd440a876906c2 0x13f43d787b70df6 0x189c2ac4bc7825e 0x239411e8b788c4f) (w 0x2c096816500d6 0x21f43c986e30dc2 0x3c407f80fb1306 0x156427684b701d6)) (q (w 0x1bbc38887c70f4e 0x80440b881b0dda 0x247445c891f1222 0x1b4c2928a008dc7) (w 0x2c8437186b49307 0x18c1fe88fb1242 0x105c1118bc703d2 0x37456146e38daa))))) (q (q (q (q (w 0xd2c01d801f01be 0x262a561c32516e2 0x5841f5811d0766 0x1e9437687110ee6) (w 0x14c45994bc989da 0xf4c45582a09667 0x2f2e192898b13f6 0x13a258bc5e3162d)) (q (w 0x19d436980e30a2a 0xadc5e5836b162e 0x2b0c5e480eb159a 0x2e7a28ac201064a) (w 0x1f3435885530d36 0x1de437686f5102e 0x1ac237ac3f10ee6 0xf6c37a4bcb902e))) (q (q (w 0x243444c88e305fe 0x1b8c12082450a2a 0x18c33d83fd0daa 0x2ccc5e185950b2e) (w 0x2f2228ac1e9082e 0x914577889101f6 0x14544bb890f1246 0x105c1fe81e9178e)) (q (w 0x18c11182010cf6 0x2edc0b045159786 0x2edc27646e389da 0x105c5818514978f) (w 0x1a9c2a386d28a2b 0x14565a68514979b 0x2d9a5e7cb4d0dbd 0x1b5c1df8a97134a)))) (q (q (q (w 0x2c8c5a24b6792ba 0x2f460f48b670daa 0x1f1c5c585250aa5 0x1e9436a86ed1646) (w 0x2f4e34e84ed12ba 0xbac4ae877315bd 0x1e9432386d50dda 0x2e3c27685e51646)) (q (w 0x111c0f48bd317a2 0x88c33d86950a02 0x14545e185970b22 0x145448b86df087e) (w 0x13b256fc6df087e 0x2f22591c6ed0f4a 0x914577888503be 0x80433d83fd15be))) (q (q (w 0x240c4ac8bc300c6 0x1b7c21f8515179e 0x8041228aee95bf 0x8045bc824895df) (w 0x2f2640b8a8e96f3 0x2a425e8c12b02c9 0x7a45e486ed0ee6 0x245c5bc823d11da)) (q (w 0x3ac07d888515de 0x25645e7890315be 0x18c1fe8bc30a2a 0x245a28ac43f0dbe) (w 0xe2c4764a918702 0x1b7c28a8a910482 0x2b3c0ad8b309523 0x21f20adc52f16aa)))))))) (q (q (q (q (q (q (q (w 0x19dc07580fb16f2 0x206c35a4adf923e 0x2de63d386ef8dde 0x2c8456f8bc389da) (w 0x2d041c08b930daa 0x2b7e03183fd047a 0x2e4e1c0838b11c9 0x1ebc27e4adf95be)) (q (w 0x1e8c5e9c6fb179f 0x47407d8bd589da 0x2bbc1ed837110f2 0x23d444b8677064a) (w 0x9041c58b8711f2 0x2a44599815b15be 0x105c1fe843f0a2a 0x56e36f80630cf6))) (q (q (w 0x1dd421fc80f0e25 0xfbc36fc1610a2b 0x21f455488908e27 0x2b7e1de83629523) (w 0x2cc62978b31159d 0x2d92599c1291135 0x1af416986070772 0x283c3d74b658d72)) (q (w 0x1b4c54986d6941f 0x1a441a58a938cda 0x4bc5e74bd78cee 0x1a741df8b26979f) (w 0x8f45cc8a3497b3 0x1b4a51ac6770402 0x197c1b84bdb87b6 0x8342db826497bb)))) (q (q (q (w 0x1bec3b0836097bf 0x2f865418ae28df7 0xd841d9811d1549 0x2c406a4be386ba) (w 0x2f9e5e2833a97cb 0x1bb63768757102e 0x13e45f4c9eb0aad 0xa4c36186aa97d7)) (q (w 0x19ac2f18b7506e2 0xa4c2fb466b8cda 0x178c36a86470d56 0x73c0cf81cc8bef) (w 0x23b429788f8833f 0x2fb60c480e896eb 0xa845f7c3d50da5 0x1d745f34bf1962e))) (q (q (w 0x28142ac4be7903e 0x2fce07384e8940b 0x2fa25fac8250f09 0x24544908acf0986) (w 0xe144764be98a5e 0x2fe604880d097ef 0x2d525fdc4e90ce9 0x1f459e4bfd820a)) (q (w 0x24841bc8aa897ff 0x274c0684c0192b6 0x20f44e9c3df013a 0x7ac44d8a911807) (w 0x2fa40e881db03c6 0x105c10082231552 0x2112548c6b707fa 0x7ac451888513a6))))) (q (q (q (q (w 0x35a4e9c1db03c6 0xc044228c05813a 0x274e4e983ef05d6 0x1dc44e981d11535) (w 0xefc5838761104a 0x80454889170636 0x10c4254849d094a 0x300435b806307fa)) (q (w 0x21f24e9c223082e 0x78c0f5889b1806 0x245c5f481d103b6 0x105c10089d306f2) (w 0x10c4254849d094a 0x274e35b806307fa 0x2b8c5f183bd115d 0x22ba548c3790636))) (q (q (w 0x13f44ea811d07be 0x2a443b487cf0f6e 0x2a464ae8923082e 0x1a6252cca591601) (w 0x7b40be4be389fe 0x2e0a600ca9917d3 0x30044484b83820a 0x7440be4c03915e)) (q (w 0x300c5aa8b3101d6 0x2cd408e81371706 0xff420b82010446 0x1a2c1bc831b00c6) (w 0x20943998bde980f 0x2643b088ed128a 0x227c0338361012e 0x7b46008183023a)))) (q (q (q (w 0x2c4444288a31532 0x301c4ae83791706 0x18c1fe82010446 0x2c4618d868b02b6) (w 0x2c925efc3bd15c5 0x2c0c48b4c0783b6 0x2c4620b8b111246 0x2214604c1051695)) (q (w 0x2d0a606cb031817 0x23e4607c105070a 0x30040d78c0d1806 0x30061fe868b082e) (w 0x300c47c83851705 0x51c60086510d3a 0x300634583fd035e 0xe14594cb290671))) (q (q (w 0xecc106865103b6 0x30365a3833e9807 0x301c608c53112b9 0x300e4578bdd1806) (w 0x10240e88a7f12a1 0x2c0427585531122 0x1ebc41287a30f8a 0x4744ae853109f2)) (q (w 0x105c45788f91806 0x301a601c68b07fa 0x304e29b8c078d3a 0x1ab260ac67b1806) (w 0x2c0c4514c178bce 0x9046008c03182a 0x105c33d82011622 0x2fea588c15b00c6)))))) (q (q (q (q (q (w 0x287c552818906ce 0x302c1b3c3fd03da 0x10c423584a90cd6 0x19ec34a84ff1146) (w 0x16542c8806307fa 0x19d25fdcb1102b6 0xe7407286ab17e6 0xe761fe8aa5038e)) (q (w 0xe740e8837916cd 0x10c418d846b0952 0x88c27f891712b2 0xccc03183fd0402) (w 0x13fc34a4aa58d2a 0x12945f9c43116cf 0xff44518aa51803 0x10c2552c69d00c6))) (q (q (w 0x302e2528c0389fe 0x2c0c5528c0117f5 0x18c1fe84170cf6 0x56c2cb85950b22) (w 0x2afa552c69d1622 0xc6c54a4abf8662 0xe8c1d0867497f7 0x72c1cd87368747)) (q (w 0x5042748abf0746 0x12a458188a3028e 0x13fc0b7843108d6 0x105c33d82010d2a) (w 0x16542c8806307fa 0x2a94588833302b6 0x18c1fe8c008737 0xe6c2368bf2954b)))) (q (q (q (w 0x18c1fe867b154a 0x304c588815b0b22 0x2a965c188908737 0x224445781ed0739) (w 0x2cd45c1811d026e 0xccc20b82010446 0x248c18d895d12ee 0x2afe4f58550873b)) (q (w 0xe725f9c53113aa 0x22421cec92306f2 0x51c3358367181e 0xd9e12088f90b2a) (w 0x2802335c7b309ed 0x303e2988c0183b6 0x12a41ce8367115e 0x2574218846b094a))) (q (q (w 0x2c441cd869509fe 0x18c1fe84170cf6 0xd9e0ad85950b22 0x2a3a1cdc417181d) (w 0x27c22b840316be 0x13245288945108a 0xe762ac84b10986 0x76c5e488190f8e)) (q (w 0x56c2c8839b12b6 0x1ef21cdc3670daa 0x27a62a2845f13d2 0x2a3e40784031691) (w 0x60a588c2df019d 0x7445288945013e 0x2fe25a4c1eb108a 0x130c5d34c15815a))))) (q (q (q (q (w 0x78c4428a991692 0x20643c387c7073a 0x105c100895b1792 0xeaa1cec06307fa) (w 0x69c1588b49872e 0x2ee260cc0d5035a 0x60c0bc832f0d16 0xb5406682a1162e)) (q (w 0xf4c36940cd8402 0x80414c86a90492 0x6245828896865f 0x27419783ab0352) (w 0x306405880cd01ae 0x80454c8c15003e 0xe1459e40cd8666 0x3066033809d10f2))) (q (q (w 0x34416a82b317e1 0x21cc159cc1901ae 0x7441008223019a 0x1aa45f74bf183c6) (w 0x306604b801e97df 0x71c60dc1790312 0xc6c1bc8b35023a 0xb741ed8249107a)) (q (w 0x18c54c84170446 0x2cd260ec20107fa 0x51c41e831b06f2 0x20c460e81cd023a) (w 0x12a428e8bf11066 0x118423584a5093a 0x88c21a843108da 0xe7403183fd082e)))) (q (q (q (w 0x7ac0f181d10daa 0x1b4c32c869497e3 0xb740608c1c983f 0x30260ec063183e) (w 0x28c0c14c1f85be 0x13fc53f4c2189fe 0x5ec0c4899694ff 0x2cd41d5811d091a)) (q (w 0x92418d828f0532 0x20e41c28a7f107a 0x10ac27f8c1d1842 0x20cc41888431532) (w 0x19ec10082231096 0x164403183fd082e 0x744199815b0b2e 0x6a2246c1eb03c6))) (q (q (w 0x143428b88731532 0x11cc35386d30a8e 0xb741d580d709ae 0xa6414d82d505be) (w 0x145e04f8201051e 0x2a6453f8c210491 0x265e03183fd0402 0x2a22611c4ff0305)) (q (w 0x30963d3880f1036 0x30a60758c2789da 0x308e0ad809f1846 0x7c4e88189038d) (w 0x129424e84a9182a 0x10c4450888313a3 0x8045f8848d1846 0xe742cb806307fa))))))) (q (q (q (q (q (q (w 0x56c1b386d50736 0x74433d85910b2a 0xff44e8448d83c6 0x10c428b899693a3) (w 0x223c456884d13a2 0x7440f181eb091a 0x18c1fe867b0402 0x1b54199815b0b2e)) (q (w 0x223a246c39b06ce 0x19ec6118517132e 0x56c2cb806307fa 0x13f25f8c42b0666) (w 0x20643d88181023a 0x105c5f88b010f4a 0x2fc60ad809f09fe 0x22b44398c251601))) (q (q (w 0x56c5f881f103e6 0x308e2618a5897e3 0x7cc45688a110e6 0x27447b4c2b83e2) (w 0x2945c880d10986 0x2f9c0cd8379070a 0x1eac40787cf0e42 0x2c040828a590f4e)) (q (w 0x223c4e888ac814b 0x274406688a08e43 0x11b403183fd0402 0x336254849d094a) (w 0x33443982b31105 0x147461580a50e42 0x11ac252849d0952 0x2fc4218846d08c2)))) (q (q (q (w 0xff420b82010446 0xe6c1ce859700c6 0x16540ad83670daa 0x296246867b0b22) (w 0xfc41bc83851721 0x15643e687cf0ef2 0x2e9442183010992 0x1e9456840cd882e)) (q (w 0x1c863e382b39032 0x253c3d3c4c50ab2 0xfc2066c0cd109a 0x23dc1bc8b9185fa) (w 0x29fc3bc8c211242 0x223c3e78a9903da 0x2f9e2ac8a590f9a 0x7b44cb85251741))) (q (q (w 0x2c0434d888f09ee 0x207c3d287af0d62 0x1f143e78819104a 0x2e8620b87cd0f8e) (w 0xecc1ed8ae31241 0x207c358869b0da6 0x4e459a4bf18ed2 0x29fc490831b06f2)) (q (w 0x3d4447800b03da 0x13ac2768b01005e 0x1b845f887cf0f56 0x149c22f8793101a) (w 0x12e45d085530a4a 0x24f44268be70982 0x88c4b888ad11b6 0x18c1fe84170402))))) (q (q (q (q (w 0x20c40f68c1c8973 0x156429284c91066 0x1eac3e68b010aa6 0x2b8c180883c8dc3) (w 0x1e4e1d983db07da 0x1e4c1f683011065 0x280429286d30766 0x1da440f86b10d36)) (q (w 0x12e437087cf0ef2 0x294066842b09fe 0x165c20b8223091a 0xd9c36a839b073a) (w 0x29633d859102b6 0xd94066caf509f9 0xe6e54c8c1a86cf 0x1a540df86590da5))) (q (q (w 0x7c404f84ff0302 0xb7c25480c10862 0x20721cec06307fa 0x194439c86af0ffa) (w 0x12362f38a9f15f6 0x12e645084c31159 0x35a370c6770d29 0x20ec033889903e2)) (q (w 0x130c5ff8b3d17e6 0x105c2188901093a 0x2f2a39cc90307fa 0x149440c86d30d36) (w 0x7ac2ac8a010f8e 0x78c37a47938992 0x7ac28b883a8deb 0x149450081d103b6)))) (q (q (q (w 0x13fc34a86590da6 0xdfc37a87390856 0x91447188fb05fe 0xb5416f82dd047a) (w 0x165c03183fd0446 0x2c0c48786d5121a 0x240c33d859102b6 0x10c228bc0a5082e)) (q (w 0x20ec37ac99713a2 0x78c0f5889910f6 0xff410081d103b6 0x80437a473980c6) (w 0x64237ac06307fa 0x2fbc0e681cb0282 0x1eae23584a50952 0x13fc34a86591305))) (q (q (w 0x105c37a87ab0862 0x7c4481806307fa 0x1bd43c9883a8deb 0x14c444c8b03121e) (w 0x240c20b87391402 0x287c0f6839a8deb 0x1f3c3bc83ec8737 0xc0426485590f9a)) (q (w 0xa0c15c80ce8f27 0x20ec0f8830b013a 0xa84124839d0f26 0x1bd45f783b307b6) (w 0x280429285311132 0x1b5448685170e72 0x105c1008b03121e 0x56c485859700c6)))))) (q (q (q (q (q (w 0x294481867b0b22 0xe7615b83ae814b 0x9045668ac3065e 0xff433d820115de) (w 0x19dc2cb859500c6 0xa0c1948c18865f 0xb745eb4517869a 0x7c124821d05aa)) (q (w 0xd1c1a58329064a 0x87633b820106a2 0xd46528899312b5 0x7440f684b90ab1) (w 0x13f4298811d02f2 0x1ec43e3835109ee 0x17dc35888171032 0x13a433a80350d36))) (q (q (w 0x81c37084ff003e 0x12e633b89c5069a 0xd3425c800f043d 0xb7411e83af1526) (w 0x105c147829905aa 0x87423586770b2a 0x11b423084a5093a 0x271437084ff0862)) (q (w 0x165c052815b0402 0x19ec1fe80630b22 0x17de1888c048973 0x17dc124814715d9) (w 0x1314451884503e2 0x1f1c2a985590a6e 0x2f24442881903c6 0x19dc100895d14a2)))) (q (q (q (w 0x13a22fbc6d50dc2 0x19d45b686f581c6 0xadc1508399072a 0x19ec1008325159a) (w 0x165633b859507fa 0x13141ef81f1109d 0x1f1c27e8559023a 0x22bc3d288190f62)) (q (w 0x2804204853109d6 0x2c0c4a8889103c6 0x1b8427f86d50bee 0xadc158851687bf) (w 0x1b5c36983950542 0x16541248a1907be 0x12a410e84b91732 0x118423584a5093a))) (q (q (w 0x1b8427f843108da 0x80405289c50cee 0x18c1fe84170cf6 0x2960ad85970b22) (w 0x8761d682930761 0x105c58189d31205 0xeb603182010492 0x25e454881d11749)) (q (w 0x88c1d6890f12a2 0x10c425484a5082e 0x1b24543806307fa 0x11b423084a5093a) (w 0x1a5c32c84ff0862 0xff433d8b0f0d22 0x56c2cb859100c6 0x83447643ad814a))))) (q (q (q (q (w 0x2c0c48183510763 0x2c1447c4351882e 0xd44487895112f2 0x208c317435189fe) (w 0x2a1c1a843df8d72 0x1184252849d0d92 0x19dc27f843108da 0x90434886970cb2)) (q (w 0x164403183fd0cf6 0x12e6052815b0b2e 0x19642528c030d1d 0x145e1fe86cb0da2) (w 0x192c348867706a1 0x19ec27f8431093a 0xb7428b869907fa 0xeb416a823d00c6))) (q (q (w 0x165c0ad80a50972 0xcea052c67b0b22 0x28441b1415b93e6 0xbfc4b2435187de) (w 0x8340ea82b507ce 0x23bc45282a10712 0x80412083db07a6 0xe264b182dd0766)) (q (w 0xe2448c837d166d 0x278c4a989050202 0x12942188435088e 0x19dc36586c90a4a) (w 0x88c34886970cb2 0x18c1fe84170cf6 0x259c05285970b22 0x7745df4389814a)))) (q (q (q (w 0x2944b343ad81f6 0xf9e5af86b487a7 0x12e62f384478812 0x219c48286e113c2) (w 0x90448c838106f2 0x1b544b285910cf6 0x145e1c483d3014a 0x27143708c0b065d)) (q (w 0x219c4828919065f 0x23bc1c5838506fe 0xff433d82010a2e 0x2944b1859100c6) (w 0xcba28bc38907a6 0x18c1fe867b0402 0xe241e989630b22 0x1234482432f814a))) (q (q (w 0x145c111832f0b2b 0xf4c05286d512ca 0x88c2ca432f8712 0x1cf4130459592ca) (w 0x1abc10388210bef 0x1b4c336869b069a 0x10c42dc84a50bce 0x271437084ff13c2)) (q (w 0x92416e85950cee 0x19ec1008223065e 0x165c2c8806307fa 0x259417f82510a2e) (w 0xe241e980a50daa 0x22940948952865f 0x145c36a85948d2f 0x1656052838907a6))))))))) (q (q (q (q (q (q (q (q (w 0x165419289fb0d2d 0xf4c1978867023a 0x4044824595814a 0x1b7e36f83f08d2f) (w 0x259428b82230919 0x2941c483d30daa 0x77407d86de8e73 0x241433b8aef110e)) (q (w 0x258c03183fd0e72 0x1b544b282ff0a2e 0xe241e9832f10ce 0x305a2cac595014a) (w 0x205459a87398ca2 0x254c0978bcf104a 0x24641978867082e 0x1b544b285170b2a))) (q (q (w 0x2941c483d30446 0x16560ee83f0865f 0xc6c080815b06c1 0x90448c85170446) (w 0x1e4e052832f11de 0x241451a83ad110d 0xff420b812f0f26 0x246428b896300c6)) (q (w 0x29419788ef0482 0xeb44f18694875b 0x2942c8867b086a 0xe6c5c18886875b) (w 0x2cd408e8137114a 0xe6e10082230636 0x179c2048b8b09d5 0x25942cb867b0446)))) (q (q (q (w 0x90448c85170daa 0x12944a3832f11de 0xf4c4a983ad0862 0x18c1fe80a50712) (w 0x16462808694875b 0xfaa2cbc8250fa5 0x7b4610479383a2 0x1f3640a86b48f57)) (q (w 0xcec377c6ef0eb1 0xd8408e817f01d6 0x28c3e688250ec2 0xe6a3acc31b0446) (w 0x1d6421884a50952 0x18c1fe841712a6 0x23bc12089190a2e 0x25942f3868b065e))) (q (q (w 0xeb433b89050daa 0xe26052838907a6 0x1d8c1b0812f12a5 0x219c4cf87571032) (w 0x19dc482831b0712 0x23bc1208919075a 0x2941118517065e 0x15041e286bc865f)) (q (w 0xe6e0a383708713 0x19121d6c6530ae5 0x30a1e9c64b090e 0x289431740c385be) (w 0x24ec37a8674890f 0x145e2f184710bc2 0x1bd600d8017029d 0x35a3abc0fb10f9))))) (q (q (q (q (w 0x17ec35c4759817a 0x1f3640788288ec3 0x205e147829307c1 0x208e007800d029d) (w 0x197c33b836f11f5 0x265e30c82a09307 0x23ea4cfcad90889 0x271632f867706e6)) (q (w 0x1abc4e8ca850fad 0xeba4f9c57713a7 0x45c5b88a11872a 0x2eb45b84a258076) (w 0x27942764a35864a 0x2f1c0af4a7f89f6 0x2a164f884fc82bf 0xd22548c0fb16ad))) (q (q (w 0x2a4e1498327043e 0xdca54cc8190fc1 0x1872561c06100c6 0x268c2204aef894e) (w 0x18bc40787f89347 0x6023fcc5890fc6 0x10745ea4afb80ae 0x17ec2f387f8960b)) (q (w 0xd41a64b378aba 0x264259ec1150306 0x29c42b949918a82 0x15cc4cc862e96bf) (w 0x1f3c3f3858a9717 0x13f41b387b70ca6 0x1ede59686b286cf 0x10342f784f189e2)))) (q (q (q (w 0x1f5e40787d69743 0x1acc5d6c9d10ae5 0x25ca359c5f10416 0x1f8a5dfc94d0b92) (w 0x1ff43f247cd8f9a 0x1e9654c87a48fcb 0x2d8c2774a998b16 0x5241264bc9886a)) (q (w 0xdbc1b8820105aa 0x2f3e04c8aa09797 0x2f56491837b121d 0x2f5e20485e713e5) (w 0x2f9e111811d06e5 0x5f23ecc7fd0fb1 0xe725f8c1810066 0xe761a6834b072a))) (q (q (w 0x2fce1d9811d06e1 0x162a5ffc24506dd 0x62c1d24c03882e 0x301655584fa874b) (w 0x302e4ad841d129d 0x13f42ba85970f5d 0x165e2ae841d0812 0x26423d7c2d71491)) (q (w 0x264609b8541180a 0x18d2524c0590b3d 0x13aa60cc6ad13ae 0x19a43654c1b8f6e) (w 0x196c338834c983b 0x1ba6374800a9857 0x1112616c67f0b35 0x91c1b94c2f80fa)))))) (q (q (q (q (q (w 0x30ce3fb862c9863 0x30d649081371159 0xf8261bc0b901ad 0xf144e64c39872a) (w 0x297e1ec8a5e939b 0x1b2a61dc299075d 0xdba61ec3b30bf2 0xb741b94c3f85c2)) (q (w 0x1622620c3251316 0x1a0c5ff4c438aba 0x311e341898a988b 0x30e64c58c411871) (w 0x1b4a5d7cbaf0699 0xbf44264c498bf2 0x1df43bd4c4b85fe 0x313641683ed0ef7))) (q (q (w 0xf5c1b682df0399 0x31462638634989f 0x162a629ca5f1315 0xe2262ac41d0aba) (w 0x1a7462bc541180a 0x316e157831498b3 0xd2c6208aed1871 0x1a046294c39864a)) (q (w 0x12be05f84ae98a7 0x317602b805d019d 0x110262fc0df0ce9 0x315420487df17ea) (w 0x2fd602f836e8fbf 0x168a3f1c80f0fc5 0x15043354c618bf2 0x2ddc1f6466b9052)))) (q (q (q (w 0x31341c44c638bce 0x2f5a632c3c50d3a 0x51c0be4bd78d3a 0x31a634e86ba98cf) (w 0x2c5a635c69d0711 0x31b636886cd0c2a 0xd7c637c3b30d99 0x298a638c6510d36)) (q (w 0x27ea531cc6b078a 0x31d61928c73828e 0x2c5c15083d50d99 0x1b3c33086d098ef) (w 0xe415c821e8cc3 0x1b4625689b08d9f 0x307a061c05d0185 0x7fc36749b180ba))) (q (q (w 0x92e100824a8d9f 0x1aaa198c2030661 0x177c30f46ab8bc6 0x10ce1fe84328c3f) (w 0x10ba30dc5df0c35 0x10042af442f87fa 0x10c61fe84308abf 0x1052274c3ff09d1)) (q (w 0xfec209441587f6 0x92610082488827 0x932127c201049d 0x177c30e424d8402) (w 0x17d62ee85f48c3b 0x88210fc1ff043d 0x19dc5b8422183fe 0x31e633e898a983f))))) (q (q (q (q (w 0x392566c6771599 0x19f458740e58742 0x1ebe0ff87ae8743 0x8d2577c5df15dd) (w 0x7e411b423583f2 0xc8e0fd8322846f 0x10a2212c3f70849 0xfdc213442987ee)) (q (w 0x8560fb8214884f 0x182a304c5d70c11 0x175c303460b8bae 0x29ee0478a7a8c0f) (w 0xe6a540c8e11501 0x7cc60a439b8cfa 0x2f7633e8bdc982b 0x2b7a62ac5a918a9))) (q (q (w 0x195c4c14c7b826e 0x271632b89c49307 0x28625b6c68316d9 0xa745494a198cb2) (w 0x2cde2d38b369527 0x2df25ebc5b317ad 0xe1454f4b7d8702 0x2bb66208aec953f)) (q (w 0x2a373c6e70015 0x1b9400546dd8dba 0xc637880308017 0xa32028c6f900a1) (w 0x1d0414646e58e7e 0xa363a2828c8de3 0xc8a37cc7510645 0x1e3c22f43238ea6)))) (q (q (q (w 0x1d063c8845e8e7f 0x117a3a2c79508bd 0x1e6422f47518f2e 0x142e3dd850a88bf) (w 0x19523a9c8050ca9 0x202c32a478f900e 0x195640486548f23 0x142a028c82500a1)) (q (w 0x20643a9450b904a 0xc63fe80308ea7 0x1c5a3c7c80f0f1d 0x1df439147178f9e) (w 0x1b9640886e48e47 0x1b7239fc8110e7d 0x204c37846dd9026 0x1d0640987408de3))) (q (q (w 0x1cb2392c80d0e49 0x20343c0472d901a 0x2e3f8800a8efb 0x1d12146c7f10519) (w 0x1f0438e47458fe2 0x1e063e087be8e3b 0x1d42373c7c10dcd 0x1dbc39447518f82)) (q (w 0x1cc63b787308e53 0x1c1a380c76f0e01 0x24ec00f47078ede 0x11a6234801e8edf) (w 0x7a1ffc3ff003d 0x22fc00f43fb87f6 0x1e5e49c801e8f2b 0x7a1f9c3f3003d))))))) (q (q (q (q (q (q (w 0x100400f43fd87fa 0x118e231801e8803 0x7a237c46f003d 0x249c00f479991d2) (w 0x1efe4a1801e8f77 0x7a3e0c93f003d 0x244c00f47cf9256 0x1ff6499801e8fe3)) (q (w 0x7a402c861003d 0x23fc00f4807925e 0x202e420801e9013 0x11ca00fc881003d) (w 0x4c239401d803a 0x6600c84728027 0x157a239c8d90edd 0x80c072455f840a))) (q (q (w 0x1dbe0fa879481cb 0xfca3cac8d70f2d 0x81420043f39182 0x1e5e33b8a348803) (w 0x1eea3ccc8b30f31 0x23843df47bb918a 0x1f0646e87c08f7f 0x1fc23e7c8c90f9d)) (q (w 0x23443fe47f19176 0x201642b88048ffb 0x2022403c8cd100d 0x20dc4054809916e) (w 0x7e43b801e9017 0x1232406cb6d06d9 0x76c574448d870a 0x165e2d48596901f)))) (q (q (q (w 0x20461068a3d0671 0xd345d78035043d 0x292c3ea88109027 0x1f5c1d683389023) (w 0x1abc410881b0ebe 0xeb610685b50bce 0x20661de813706bd 0x209612086830b3d)) (q (w 0xdba41bc76b06bd 0xb5c18b4841873a 0x9fc157822090c3 0x90c2e38a7b10ef) (w 0x2ebc1d7834a9103 0x28e245fc66d0d52 0x179c62848d994be 0x11f451648e98602))) (q (q (w 0x15cc2ba85d5054e 0x240420e890688fb 0x24342fd890691ff 0x249e20489509227) (w 0x22fa495c21b0699 0x8fc1ff48bf8cb2 0x29c50446658cca 0x56c4e040a7881e)) (q (w 0x56e1de83790636 0x24be0a481430f31 0x2022499c9bf09f5 0x166a49cc1490286) (w 0x1f642b9493b8482 0xce4327875b127f 0x179c10685b5075a 0xd7a1d6c3ad0ca2))))) (q (q (q (q (w 0x7a459749438632 0xb5c17180ce9413 0xc9c01d8348946b 0x26ac35a4a3d9526) (w 0x2ba65bb83f09527 0x1ab25b6c2ff0bce 0x26ac5bbc5730c9e 0x130c2224c518faa)) (q (w 0x59c5db84f298fb 0x1112640c0fb18ff 0x2f1c0b34b819702 0x32160f48b6c9907) (w 0x2af25c2cb851695 0xd2a116c227045a 0x2d4a51ec327147a 0x8ac2c44c878242))) (q (q (w 0x29ca644c55d0bf6 0x12fc22f4a738a52 0x8ac6214c8b896e 0x323e2958552991b) (w 0x99a1d2c3270749 0x1b22648c16506b6 0x2af2649c5f90a4a 0xbfc1f84c95863e)) (q (w 0x7e40fb8260992f 0x1cf438c8c909933 0x4fc005870c9923 0x99c07f80f10096) (w 0x326438c816702ca 0x4ac374413f8e7a 0x59c0b280ff01e2 0x48407881609937)))) (q (q (q (w 0x1cc03586e8993b 0x326e64e8c9b193f 0x29cc64ec9ed0aa5 0x4841af4ca18a52) (w 0x8943a486e9063e 0x99c107820b0452 0xc841af4ca384d2 0x328a653c121194b)) (q (w 0x154a64fcca7193e 0x47c0b04ca38a52 0x2c8c3e3411f81e2 0x1b8a655c5531953) (w 0x17e43194cad824e 0x3ac103834e995f 0x32c6157821e869f 0x3b609080ed02c1))) (q (q (w 0x1574659c22b0b15 0x9a42b78634996b 0x32de03f84c3088a 0xd7265cc0ad01b1) (w 0x25406c4cbb8ca2 0x17ec2c34cbd815a 0x2c40674cbf8aba 0x12fc2ac4cc18172)) (q (w 0x1ac09281649987 0x7dc0fe8572824b 0x321e0958c86998b 0x26f2663c07f02c9) (w 0x179c2b849bd938e 0x1aba664c3f507f2 0x3142665c5d50bb6 0x333e0fb8ccd8bce)))))) (q (q (q (q (q (w 0x154c2ac85071915 0x1ac2283c0fb032e 0x89c3fc4cd18d42 0x1aea113c64f0bfe) (w 0x13aa669c2c90596 0x12c1324cd587ea 0x1cf438c806b02ca 0x1d2e372874a99af)) (q (w 0x1e6a66cc02f0aed 0x33762668cdb8e7e 0xd7266fc5d90ae5 0x7dc1324ce18592) (w 0x10345754ce383f2 0x339e5ca86ac99cb 0x162a674c5ef08ee 0xb1c6214ceb809a))) (q (q (w 0x3fc0b34ced8596 0x1443874cef80e6 0x33c624d858680a3 0x1d3a675c04b19d5) (w 0x15742b84cf396a6 0x33661078cd899eb 0x117622e845b0999 0x33de2ed85d70d71)) (q (w 0x114267cc55d19d5 0x175466f4cfb89b6 0x33f61dc83ea99bf 0x200a67fc03f07f5) (w 0xedc1f54d018aba 0x335c1a781669a07 0x2f421a7c71900d6 0xa9c35a4bd180d6)))) (q (q (q (w 0x83c039826899af 0x33fe0ff8cfe9a0b 0x13340788b530f3d 0x3354035807909da) (w 0x342623b8aea9a0f 0x1aea685c79f0999 0x32f420a4d0d8d4a 0x344623b84ea9a1f)) (q (w 0x323c092811f1575 0x47c55e4abb99de 0x1c646818cef024a 0x344e17a82ed0ef6) (w 0x334468884931459 0x20842ac8553191e 0xbb468987ad0fa2 0x1dec1f84d1385ea))) (q (q (w 0x154c68bc7d11a2b 0x26164c281649a33 0x346e17682f50e8d 0x7400980190f9d) (w 0x2acc2224d1d92b2 0x1e0468d4ab38aae 0x6640d9838f0a8a 0x20843bd872307d6)) (q (w 0x116c2f7847b0d6a 0x1dd41f841998926 0x27a455d81b3887e 0x206c66886f08f03) (w 0x341c26685090f3a 0xf3a4f4c07300f2 0x279c67e43cf8eda 0x2a8c133476d99a2))))) (q (q (q (q (w 0x3dc0cb4abb87de 0x1a7c38e86e7030e 0x3b466886b11a36 0x1c8c4d5897b17a2) (w 0x1f443e3877b0e32 0xef43e1854481db 0x1dcc38883ef1936 0x1564249878119ca)) (q (w 0x1cc66c803081ef 0x2d4c23b847b041e 0x280c6538bd10ab2 0x207c3b587190fae) (w 0x1ab4410881b103a 0xbd43a18a2d0bde 0x17bc22f403185da 0x26ac56086ad193e))) (q (q (w 0x1dc43b98775134a 0x14cc294803107de 0xc63b683bf0d3a 0x15160188c9d1419) (w 0x1e0621f877507d5 0x33ba4bdc51502cd 0x26944de4c9f8e32 0x1ab44e88570937b)) (q (w 0x3fc63f4cd988ee 0x33662f78cd89a0f 0x16ac64684990b15 0xf4a68fc22b0aba) (w 0x10922dfc5bf0c1a 0x326c68f858b0f06 0x1f443e2871914de 0x162a690c22b0aba)))) (q (q (q (w 0x33742128d090fc2 0x1e8422e87830aba 0x326c0788bc6884b 0x34a212c4250dd2) (w 0x2f420dbc0d9036e 0x11763e88d210e32 0x14dc5e8cd131a31 0x28f61cc8a3c9937)) (q (w 0x1ab254eca9d1515 0x27f44d584eb0ad2 0xefc12e83ef0ee6 0x32744c74d098d3a) (w 0xefc68480311a47 0x8ac2d584248063 0x10942498552884b 0x10962d58d210ab2))) (q (q (w 0x87a684c9a7194d 0x348633b8b710f2e 0xfba692c6110b41 0x33bc5a94d2792f6) (w 0x27ca08fc125023e 0x1f12092c20b0be2 0x14a465181850a16 0x12ec3a38a2d0e3a)) (q (w 0x2e0409280f10966 0x32042db869d18fe 0x4fc3d684ea830b 0x16dc3b6818505da) (w 0x61634e8b24827f 0x1b24285c6690b35 0x1c762de86d50c1a 0x29436486690b31)))))))) (q (q (q (q (q (q (q (w 0x1b542de871d0c1a 0x27ce3b587e88e3b 0x17e418c8c4306ba 0x31b263fc6c90cea) (w 0x32061d48b9907ba 0x269e0b289a706c5 0x328e2998529172d 0x321c5a98d0902c9)) (q (w 0x1a9418f8ab89a13 0x10346848ca30e86 0x2ae64d3812b081e 0x263a684c8030f45) (w 0x2ef40b24d29938e 0x262c111811d04ce 0x18d2695c32506de 0x1fec65b4d2d8bce))) (q (q (w 0x1dd43bb8ac11562 0x34be64883ee996f 0x342698c4a70da5 0x15620dfc1bf0372) (w 0x7fc1a44d338982 0x19b41a64d358406 0x34e63ea85709a6f 0x1f022a2c69d0a89)) (q (w 0x34ee4b9801d0032 0x34f63b889a506bd 0x34fe31a8b9b0aa9 0x2ba26a0c69f0d59) (w 0x27a46414d438bda 0x154c2ac84930332 0x3ec17682f501da 0x6664f383f081db)))) (q (q (q (w 0x114a4f4c08908a9 0x26f2523ca47082a 0xb8412449bd877e 0x2ed26a2c59f0b32) (w 0x59412c8bb5887e 0xefc0188545134e 0x157e2f0855e9a8f 0x352622a80370899)) (q (w 0xfba6a5c4150899 0x26f61df89bd0ee2 0x154a6a6c2e50c35 0x135c2274d4f9406) (w 0x310a6a8c0950822 0x94c3174d538bf2 0x35563fd85731886 0x27b62a989ed0d71))) (q (q (w 0x316a6abc69d0d71 0x1b2a62dc0d105b2 0xc2458b82a107aa 0x31bc63f4d59861e) (w 0x31fe0a9850098df 0x20046958c91122d 0x179c1f786350766 0x256c26182ff196e)) (q (w 0x16dc03f81e90daa 0x14043494cb78cf2 0x19dc6adc1531a57 0x32de4a28cb70cf2) (w 0x19ce336867318dd 0x31be18480bd01a9 0x357630a83dd0d95 0x15125ffc3d717fd))))) (q (q (q (q (w 0x4fa6afc1e90b6e 0x1fc0f484091936 0x25144ab8929118e 0x231c6af8cb712ba) (w 0x25744a289571252 0x2db44ad413f996e 0x7a41d086d5196f 0x35862e48cb69abf)) (q (w 0x320a6afc1e91abe 0x157423e4d6381d6 0x1f5c4aa82c507e2 0x14a4052824d0ef6) (w 0xdbc410881b0a66 0x6fc3588b2508a2 0x52c10386cf19fe 0x19dc5768acd029a))) (q (q (w 0x24a446388c912b2 0x19f43b6869d064a 0x15646748cdc837f 0x14243ec87c71036) (w 0x14a427687a913fa 0x6fc0758cab0a66 0x188426d8c9b1146 0x231c12883a10dae)) (q (w 0x10d40f489571252 0x4fc48b8d5f12ba 0x6fe03c884500ce 0x18bc12b8ccd0fed) (w 0xbfc2f385fb166e 0x17242e1895b12aa 0x245c6af895d037e 0x3ec44241bf827e)))) (q (q (q (w 0xd2c08e8b990dbe 0xc94464895915da 0x13b468a87ac88fb 0x228c5ff847d01d6) (w 0x9742d589551936 0x24a44638677037e 0xc9433e81e912ae 0x4fc48b8d5f12ba)) (q (w 0x97659d86b0837f 0x358c576811d02ca 0x23244ac8c9b1146 0x7a44ab8929118e) (w 0x25740df869d122e 0x19f409f86771abe 0x1f8c3ba41bf922e 0x1de450180f688fb))) (q (q (w 0x2f4468983ef0a56 0x255c49488c7077a 0x192a07bc6b703d2 0x10944aa45299ab2) (w 0x211426d85290c1a 0x2564039806b00f2 0x255c49488c71192 0x34ba59bc621086a)) (q (w 0x1f442df877b05d6 0x15242a385531a3a 0x19e40f4871d0a4a 0x33bc2124b3b8daa) (w 0x32343f48719069e 0x192c44285f91902 0x256417582fd01da 0x188435b89571192)))))) (q (q (q (q (q (w 0x156425885530a4a 0x7a4463892908ba 0x19843f48d5281db 0x8ac55d83b31922) (w 0xd3c33980ec869f 0x8ac22e85530a4a 0x231c59d89550abe 0x228c59b84351252)) (q (w 0x19e436a867701ee 0x3b60f4813f037e 0x1dec1a7c2eb07e1 0x154c68e87d10b7e) (w 0x1c7429285490a8e 0x228c07685ab12aa 0x4fc0f486d501ee 0x7a465b8679037e))) (q (q (w 0x2ae468386e681db 0xbb417a82591a36 0x2a2a07bc3bf03d2 0x10963b982599356) (w 0x48409580f707de 0x351c018876d0a8a 0x3b44ae83bf03d2 0x6fc4ab8929118e)) (q (w 0xc609f81e91ac2 0x3b633c86d50d1d 0x155a07bc4a10c39 0x4fe259843d092e) (w 0x5920dfc0fb09d9 0x33b41f7445d8872 0x16fe20d8cf08a8b 0x101e20385ef0ae1)))) (q (q (q (w 0x15c2214c4290879 0x11dc2f786738de6 0x2ae620684ea8edb 0xc0a55dc569135d) (w 0x8c41ae474b8e96 0x8cc1b04b378776 0x125424885869677 0x88c175828097a3)) (q (w 0x1fb43044c9180ce 0x326e103834c8fdb 0x155a60dc5ef1835 0x8e41b745358a6a) (w 0x2b7e0938ade996f 0x33b620780ff09e5 0x1b4c678c5f90b11 0x341e358869b0c9e))) (q (q (w 0x1adc2cc832f0b35 0x12942184d138cf2 0x38c2744d1580c2 0x351e59e87989a5f) (w 0x147e29184650a3d 0x23b2291c531112d 0x4dc27d4d538a62 0x357e33e88e51ab3)) (q (w 0x209a6b0c1130695 0x1a741ef4d638ea6 0x186c36543df8bf6 0x179c34e84869acb) (w 0x42c0468798890f 0x2f3c497817d0302 0x26408a81829acf 0x5040a287989ad3))))) (q (q (q (q (w 0x35b627486749ad7 0x18b26b7c0570f31 0x1afa6b8c7b50ff6 0xd5c62a4d739056) (w 0x1a0c618435789fa 0x13c632784f09863 0x13c452aca550ae1 0x35be1968d6e89e3)) (q (w 0x20e2524c0571491 0x19c0428443098a 0x23c463086be9aeb 0x2ad43e2841d138e) (w 0x19ca55ac52f0aae 0x27ac27d4c618bce 0x2c026bcc5531aef 0x35ee2a987c713fa))) (q (q (w 0x35ba291c52311d9 0x27ec4fa818117e2 0x2dd42988897028e 0x2440c14d6f91da) (w 0x35fe6bd88789afb 0x24ba6c0c7210aad 0x3ac0c1817d0122 0x2c0443c81f309da)) (q (w 0x3604262883913fe 0x2dfa497c8ef03b6 0x26ac47c86b50daa 0x154c59287c70d3a) (w 0x207a6c0c69916ff 0x360e2f386b51a9e 0x76c6c085c911ee 0x354c49788eb11de)))) (q (q (q (w 0x35d43cc492f91de 0x1e2c5f8818111d6 0x21e43da81ed1ace 0x2ff60a38bfd09ee) (w 0x359e0e881ed1afd 0x20e426281eb1569 0x19c046808511d6 0x359c5f881810f32)) (q (w 0x1a542d28bfd082e 0x197c338832d0766 0xdcc1b688f916ea 0x23b40a3867d13ea) (w 0x21e40f18caa956b 0x15c07587990216 0x35bc5f8818102fa 0x1b5434c4bf1828e))) (q (q (w 0x154c2e48b7517fb 0x13243e388eb11ee 0x2c0452c89fd098a 0x7b40f888791072) (w 0x225c55a8bf103a2 0x18d2497c8ef125e 0x1c1c0554ab58992 0x24bc1bc88e48e0f)) (q (w 0x2fc62988d78925f 0x359e497867711c5 0x1a4c5bfcd5316fd 0x7b440988970cce) (w 0x23bc0be817f03a2 0x359c49788e30226 0xc042648b9c9aa7 0x23aa6bac5e71adf))))))) (q (q (q (q (q (q (w 0x35d447b85c90f4e 0xca43cc47a78b4a 0x60c02a88130122 0x1a626bfc11303e6) (w 0x2dfe0ed87a716fe 0x5040a286671a8d 0x1e9c44b869503da 0x20e447181eb16fe)) (q (w 0x23bc6b38d531afe 0x35e25bfc92f11c6 0x351e33c88ed16ea 0x5040a280910f31) (w 0x354e0f8817d0306 0x7c46b3c1450301 0x106c2c34d7f810a 0x17ec35f4d818bfa))) (q (q (w 0x361e4d58a889b0b 0x1c943824d898f8e 0x17246c488f68e0b 0x357c20486e111d6) (w 0x1f144fe89a109d6 0x23b429885530f8e 0x238c5bf887903c6 0x1e626afc8ef125e)) (q (w 0x1e626c5cd690282 0x35fc6a98115021a 0x238c41c8d5f112e 0x2e6c2ac4d53925e) (w 0x2dd40c24b9b8c66 0x78c0768d5f91f2 0x1e9e33b81e30f4e 0x36126bac5a51ae9)))) (q (q (q (w 0x23c447c8b7506aa 0x19ec33c8d4711ca 0x271c6ba86950cfa 0x23dc26485590f8a) (w 0x21e447781e30f4e 0x24bc471867716fe 0x274435a47a79aa6 0x5f402a8182925f)) (q (w 0x351e258845096ff 0x1324589cb130d69 0x35d636886d29aa7 0x36161a68baf043d) (w 0x2dd42988c75112d 0x2c406c4d8d91da 0x1e9e27f87a69b1f 0x1a426bac66d1ae9))) (q (q (w 0x15d26c8c67b0b7a 0x166a19bc4ef066e 0x35ca6c9c599014a 0x35ce4be85fb15e6) (w 0x35cc4d083e31455 0xcda515c4c312fa 0x155a19bc9fd0faa 0xe6a6cac1db0a62)) (q (w 0x2b4c4be4d9787ae 0x366e2de88f11b33 0x23e46cec41d1605 0x367e33d867911e2) (w 0x2bac3d887e106ad 0x1e9c475841d0812 0x300444b435791da 0xd5c4728c751b1a))))) (q (q (q (q (w 0x23ac20e8b0311f2 0xd5e47788ed0f4e 0x1544327843b0b15 0x2bac3f287c50d62) (w 0x1ec43da89a11356 0x186a21dc41d12fa 0x1b4c16f80bf0daa 0x10ec29281cd0d9a)) (q (w 0x27ec1b6866d0446 0x225c41c83db028e 0x367c0e881db03d6 0x23c420e8b0311f2) (w 0x1b545d288f68877 0x51c4fd866d0d9a 0x1494298889707b6 0xde4472843b1402))) (q (q (w 0x2c0c47c835711c6 0x23b46cf88f1083a 0xd5e47787a711d6 0x10ee088809102f1) (w 0x300605e82d5019d 0x16cc6964d8d8492 0x1f1c3fb855907ca 0x2dd438e88f70986)) (q (w 0x23b46cf852506ae 0xacc47787a711d6 0x14a21f2c7a711d6 0x263c47c860d0daa) (w 0x20e447b88971b36 0x131426181db07c6 0x209c2a885530962 0xd5c1f282b30f8e)))) (q (q (q (w 0x1e9c47588ed1b3e 0xd5e45988f511de 0xf961ab8b1b10b1 0x13b23d3c2e5187d) (w 0x13ec4764b1b81d6 0x7a42a987c51342 0x30fe08e835710b2 0x2c6c1a58b990739)) (q (w 0x27f461f8c791882 0x19f445988f507ca 0x238c33b8b93064a 0xf961ab8859070e) (w 0xc9433e8bf518f1 0x30fe02f824c97eb 0x1a62573cae70aa5 0x27c42c34d9b8a02))) (q (q (w 0x368e4f8858a9b43 0x172433e86771a55 0xe1c47186d50742 0x34ae1ab88591726) (w 0x3ac0f48ca9165d 0x1b343d38b169b4b 0x11426d3ca5f0cc2 0x27f42e187c70f12)) (q (w 0x2946d284ed11d6 0x934075803d0066 0x19dc0f4828f175e 0x19f41b78d2b11ee) (w 0xc944fd814b0f32 0xe1c47183db17ea 0x1e261ab88591726 0x28242ac8d4711d5)))))) (q (q (q (q (w 0x179c35a881f1406 0x30a41a68813007e 0x93436980a50b1e 0xf9429288b3162e) (w 0x34ac47b867703d2 0x52c3cc867d06de 0xf6c5fa832513f6 0x21641c388e31726)) (q (w 0x305a2c7c78906ae 0x179c2d3855d175a 0x45c34d834d040e 0x1e9c1d788f10da6) (w 0x1e242c78299048a 0xdbc0a587990f2e 0x14941ed89fb17ea 0x238c192867707ca))) (q (q (w 0x23dc5c9867d070e 0x148c1ab88591a56 0x102452b424587ca 0x148e2ae85a906af) (w 0x9161f2824516e9 0x1aea1f2c2d50499 0x55c27e458f8f9a 0x1ea44d0878b0882)) (q (w 0x165a0abc4ef0f46 0x3ac0aa8acd040e 0x55620e840902ae 0x13ca0abc24511dd) (w 0x169c2b942458812 0x149c6bc44f38aba 0x2eb64d686b48f13 0x36962f58d2b965e)))) (w 0x325266bccd707e1 0xd8c1af8ca70462 0x192b 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372529668),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,702641815212294172),(24,6678158251129471049753),(40,84929621543246900267909127),(82,127006949040225),(83,144131132336775173),(97,113260906135695),(100,67102393548584484380786833),(102,170979897163798),(114,100067639189659),(118,1148552061573202136),(123,1144046262788169902),(143,8052809879021055214904917690146841),(146,549496333707616297),(159,871608923411475773052359835680),(170,453140762109173428510096039961),(171,11274756136),(173,391843407708020756),(175,144128933447761928),(194,69825498693664),(204,209460723580960),(207,67103537305263849730130062),(217,154485142192160),(218,519992549275512371202573369491),(219,62870636590030026458628232),(223,22817251353),(266,10773132750418941878276),(270,12685050012),(271,94569275629700),(272,98967590576260),(275,304567405803572811809950130217),(278,17614360195764927671581866039235985412),(282,10846928735012546469894),(283,10847144907794660253702),(290,22817611796),(292,819750800968704134),(293,1035927981531660455),(294,1035923583082487942),(295,1035927981531652230),(300,3416191),(302,2302074),(326,14794766160564486242338),(345,3416137),(346,9445818464106941382829),(349,8744801622820511883400),(401,14905230450026009223186),(407,127006949040254),(408,837769598330101906),(411,15385052985715646210101),(419,103366241058964),(423,175933739171872),(424,18740416487087378012569622),(427,468428242215534612),(435,257522661221262928768196198422),(438,104465886920854),(442,2892073),(452,1720444884831887391),(457,1270082716897075218),(461,855784546461016217),(462,9002871395016837922964),(464,140753059111093),(465,9076897086833086128283),(466,75564874335441879479607453),(470,62126165499945),(472,92364748529701),(487,120897230824728158263427102),(489,9445818464106941358256),(495,38387564223371075929227312),(498,1035925232349929606),(499,884804),(505,80273342496835),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(515,1603338648525840457),(521,13423386756),(522,13691822212),(530,2629759),(531,12027736546106405347334),(532,54504960150234700186573878032471719942),(535,126457663258823),(536,113263121064070),(537,126457663250566),(541,5903665252851260727429),(543,3449113),(547,884809),(558,693270905441204571307908472854),(559,15053020595190753755202),(561,923326993851793540),(564,932334193106534532),(567,986377388634980484),(569,129202415255684),(574,2941249),(579,4685981961960238334000),(582,62125964075046),(599,71939277558301698171330705),(604,925769),(628,14631461010),(632,59380607778836),(633,1603343596999467044),(643,67797767896395293285730127999949578265),(644,3449173),(645,9261373541367982907558),(650,2629913),(651,1108019664523772055),(653,9408830389920510238877),(655,1810588),(657,56629748072468),(660,348491517859476152316911272690107876106385),(666,12986944721041146249247),(674,886461786031288119343574278176),(687,1884387),(711,1616862093402554430),(712,1108019664322625688),(714,1441182670305599513),(715,463918595274211350),(735,108202698242201286787850313),(762,16108069068),(763,130870057148278909912268836),(771,13503521126143398363182),(772,13503584177088541343790),(773,13503584176538181550126),(781,1080995317645164718),(782,1144046262788145326),(783,1144045712428351662),(787,12987016794579848142880),(810,235303676428338),(816,1153061708313116862),(818,63777589254200074196631684),(821,1724948482110308383),(825,59380608024644),(843,98962489155605),(844,17181769944),(853,139654822838458),(857,549496335720882217),(871,11275640973),(872,131401304367238),(876,14351864145614343290884),(877,228702177067040),(878,14499438098204019703812),(879,2066251526631447511060),(880,135255501242549),(881,252219172996694036),(882,14352044302795457003554),(883,14942159955973048942596),(884,15089733908562725355524),(885,7748447747163028619411),(886,229251932921876),(887,2531436),(888,14499618255385133416482),(889,2924612),(890,89620802109591),(891,11843318661460032880688),(892,14757656497436332810258),(893,15237262836703147900950),(896,3350793),(897,9924825742699498405954),(898,2400525),(899,15089778950056423038980),(901,118476722705714804257079302),(905,18740416455553383655456788),(907,3514649),(908,3547417),(910,9408947495606859579489),(911,2892061),(912,2891849),(913,3547421),(914,3252517),(916,3350821),(918,3252519),(920,3350823),(923,74357940935336641831592114),(924,25502294067),(926,3547433),(927,14352044320389790793794),(928,14499618272979467206722),(929,14610298719827390726178),(930,14794766178158820032578),(931,14905446625006743552034),(932,15089914065743839068194),(933,2271892336428547960621492127154192),(936,14942340130748496445506),(937,229256362475570),(939,819740897712480277),(940,62870636662092569238446216),(943,3547445),(944,14093884496544566927454),(946,3449143),(949,3547447),(950,57181181976653),(951,80273342496803),(957,3547457),(958,3252551),(960,154485544910880),(964,436899197472735254),(965,3481929),(966,3514697),(967,231455385731122),(968,237502699683890),(969,175932665479224),(970,80273342496875),(971,103366375415941),(972,756685010740740136),(978,2941269),(979,1108016912255041711),(981,7416352313389977116820),(983,1053947328648847525),(985,3449175),(987,22885122156),(989,900800198816596040),(991,1143994578694602878),(992,1080944183911415920),(998,3137895),(999,80273342496854),(1002,3416421),(1003,3449189),(1004,3481957),(1007,31435871731112847163572232),(1009,3449191),(1010,3481959),(1014,14462814868921438027822),(1016,819735405523927094),(1020,279807698323500495343442067494),(1021,3481969),(1022,1035908187637710950),(1025,227057339220018),(1026,684627416702812184),(1027,80273342496864),(1028,810728206269186100),(1029,657604719426961424),(1030,8634116662475879710870),(1031,572024229395562527),(1032,15385052969222166454313),(1033,9002826357370625622153),(1035,139650795937950),(1036,11437373169657520209951),(1041,86871620378757),(1042,8560329705973257527465),(1051,15975159621799385645078),(1056,609140250555727168007952367764),(1072,1080968925809049744),(1083,70124339162745081489850500),(1088,69822882484603316866179204),(1098,711649014467035166),(1103,689133764974657566),(1119,1148555905836744852),(1132,77077654900915705845399702),(1140,1657386792259231761),(1151,8486403092793753395252),(1161,8855473082259450224692),(1171,139651399532613),(1173,9002826357370692731013),(1175,2924652),(1177,38386863152497589892866070),(1180,6752319063033396625460),(1181,74357719601440902302064809),(1183,1914089222240485412),(1185,11437787504121840328726),(1213,11843061914494528815112),(1214,1540287703718486089),(1215,1540287703919812687),(1216,1098981675319402643),(1217,1103486373450924084),(1218,13023653535211940134920),(1219,84626873593025476285349905),(1220,99517413433477),(1221,1107989974220185750),(1222,846776247090651269),(1223,210015244501054),(1224,69824827285535),(1225,7583899684),(1226,69823140833611887920095368),(1227,77077839598069161934553250),(1228,3023205),(1229,232759024105024499357919133704),(1230,12618009843414641926169),(1231,12581147876616525348872),(1232,3383639),(1233,12654934849062871531528),(1234,3383607),(1235,153521491862174761383691993096),(1236,1720444883153903647),(1237,3416445),(1238,3121505),(1239,549498534677430304),(1240,113260906021007),(1241,1071984270166614182),(1242,84628017358724685541613588),(1243,14093884496544566927422),(1244,154487222747158),(1245,154487692648470),(1246,38386863012882152616624150),(1247,103670074928321627548999702),(1248,93694961032856553415680031),(1249,1144019320726470803),(1250,1103473178237648948),(1251,3383679),(1252,3137917),(1253,1715941285204574270),(1254,8523538463),(1255,56826191963905616159858828),(1256,3121509),(1257,23958863980),(1258,1540278906014588959),(1259,3121521),(1260,4501514521223411597392),(1261,11363446580124630360089),(1262,4990022473769221389124531729342606),(1263,1612349146718330950),(1264,119307280056392),(1265,119303454654488),(1266,2810197),(1267,3121473),(1268,70125667467947571359654023),(1269,2892119),(1270,4686022494356415168544),(1271,3121461),(1272,2941271),(1273,2941239),(1274,1148518521434792086),(1275,9408879909722450550934),(1276,140751985516713),(1277,1148518522240098454),(1278,3416405),(1279,187473242865696),(1280,436900846740488224),(1281,3514721),(1282,176478126473248),(1283,2629941),(1284,1585329197751541785),(1285,1148518522441425046),(1286,1720444884831944759),(1287,2810177),(1288,105016045437084),(1289,18740416487088478195335200),(1290,57429843203460139597349006),(1291,1445686270268571668),(1292,75867068865325044331724948),(1293,5866771764703841648776),(1294,977380085454143540),(1295,67101249760377172994998414),(1296,15237289858851003580454),(1297,16576921686),(1298,73751522476986785860853893),(1299,3023207),(1300,1400653572731174944),(1301,314470925933356883129471148089),(1302,2150158270771006118241827568320546),(1303,9076622340864785694855),(1304,140753864687799),(1305,98966515687445),(1306,7047444454062500708488),(1307,1108019663248892073),(1308,1148522370866495638),(1309,1107989974219931795),(1310,1130537659439423656),(1311,65287861030954679275782280),(1312,1108020210789826710),(1313,6198831174628346757150),(1314,1098981675453816980),(1315,8560262138234951237764),(1316,9076843046387410083975),(1317,3416373),(1318,2793781),(1319,2509009424744045641748),(1320,119307279974472),(1321,2924885),(1322,486445940937883668),(1323,468428241879990292),(1324,436893147877081117),(1325,8781695141206178586793),(1326,855784546259771542),(1327,9408893424920318804130),(1328,3137857),(1329,4685864838679354408991),(1330,169878304981024),(1331,436893148883714068),(1332,3514709),(1333,725165861937872926),(1334,127554691555464),(1335,3383655),(1336,2941285),(1337,1720444883154198590),(1338,905316444773875824),(1339,1148518522240155798),(1340,8560329678483520290951),(1341,1040442026653720711),(1342,77077212179048040338997390),(1343,51682885156884),(1344,9371635123209427206198),(1345,170978219327520),(1346,197368176230422),(1347,77380144857965164930662604),(1348,3113073),(1349,3113087),(1350,65289410570967669760229521),(1351,3449029),(1352,8523063321),(1353,3416172),(1354,571987942693027878),(1355,11437553313642615029798),(1356,12581147889262586806310),(1357,4685725226541284376608),(1358,69823149572128),(1359,508935898306781222),(1360,7969714102104837128325),(1361,2629929),(1362,9371648620259313098802),(1363,711652310518079512),(1364,38386973832966430196686886),(1365,3137879),(1366,210562785665094),(1367,11806488217656861523999),(1368,3449161),(1369,257520848090832965900827885576),(1370,111225344855152483302244369),(1371,3137847),(1372,2785357),(1373,4501478485278627242016),(1374,2150098843603384418178676142686212),(1375,188572754493520),(1376,3449129),(1377,1107994922022486151),(1378,2891898),(1379,67076719509536),(1380,1387139475247112228),(1381,27985395820),(1382,100617461989524),(1383,1540300898059345990),(1384,2785353),(1385,2809929),(1386,89464347826480609927438374),(1387,193520556703761),(1388,2793801),(1389,62127776276550),(1390,62128917127238),(1391,11437233557518174904345),(1392,11437260579666835972134),(1393,1396149973036736550),(1394,13134550208723080880169),(1395,4686022487209387999264),(1396,59377386389536),(1397,3416132),(1398,4990076947966394960892562672631956),(1399,1144046262788087982),(1400,210562987049040),(1401,3514711),(1402,2810167),(1403,38387896201687616417316902),(1404,227055460081734),(1405,7969745628951496278151),(1406,8633900483645847994530),(1407,3375226),(1408,22817447965),(1409,69825498636358),(1410,463918595274096660),(1411,1396185707164639270),(1412,3375231),(1413,2809983),(1414,109409930584151),(1415,140753999036597),(1416,53199193175658590463164552),(1417,59380138115104),(1418,13134523173381421309993),(1419,1148555905367113890),(1420,140753864818919),(1421,2785429),(1422,53332622385172),(1423,436900845062651936),(1424,131953610039350),(1425,3416084),(1426,67076719624224),(1427,67074370502688),(1428,2287648495859531022368),(1429,2287648495859530989588),(1430,3121493),(1431,1585329197751541792),(1432,572010484829044768),(1433,6715326459403781218327),(1434,26296719373020322945351702),(1435,11437445227251558137903),(1436,208915397484589),(1437,93695551301644764265496583),(1438,73752444805181622010978437),(1439,12987016787982039646225),(1440,100067638190105),(1441,30789882683412),(1442,8188166164),(1443,2531348),(1444,103915929829531),(1445,999444),(1446,434201),(1447,1535797298431975494),(1448,3448852),(1449,14647012050793696116740),(1450,572010484829044756),(1451,1040404),(1452,5192893617573557357044601449939088),(1453,9445818464107210014801),(1454,77380144857965164930400428),(1455,1616851646834032676),(1456,131954817998920),(1457,109963242938420),(1458,63473212966840620113051787592275951650),(1459,1108019664322633881),(1460,109963377156150),(1461,208915397189701),(1462,62126165401632),(1463,22818234436),(1464,1098981675453816996),(1465,6641476438213530296372),(1466,1144006670839177256),(1467,1711563578719141924),(1468,2793580),(1469,70730683680981960566825122),(1470,38385424139818956545589273),(1471,972865490711117959),(1472,31435650338658765123092488),(1473,30789882757149),(1474,3758530580),(1475,98967321116697),(1476,99136086640987943144570948),(1477,34156213174255431224524836),(1478,3375124),(1479,7248175124),(1480,1441182669835862033),(1481,100066832883737),(1482,1603349094557614148),(1483,14610298737421724516418),(1484,8633927506343123763357),(1485,34156213156237183216386080),(1486,34156139369260888378179616),(1487,9408965512754617630815),(1488,8187912212),(1489,31435650338658765257605152),(1490,508960089106333728),(1491,1477242805553799238),(1492,2924873),(1493,2924841),(1494,2891884),(1495,1098977826827509908),(1496,15975132598552018321433),(1497,900799097895395409),(1498,1265545583910060064),(1499,2793753),(1500,75566940623001154357485715),(1501,3481897),(1502,2433305),(1503,129208253546568),(1504,1585320401456832537),(1505,884756),(1506,3113011),(1507,2301972),(1508,1531322834251841556),(1509,609136019573621941037767655577),(1510,9408947493956786569375),(1511,7969898751339095335045),(1512,13208337187768711651407),(1513,227054990180374),(1514,9371765743541136334889),(1515,69826572263460),(1516,69822746910752),(1517,77078245480485829779841183),(1518,134702926586006),(1519,1396146124611698719),(1520,2287648496959243993120),(1521,140753059258521),(1522,62870636653085369849487502),(1523,1107986125592780823),(1524,7969709598505209872532),(1525,29319919505397767626555414),(1526,63475173286816934754680979),(1527,9408947493956987871391),(1528,436896994758483990),(1529,1107986125592977431),(1530,104465887043719),(1531,92364748562485),(1532,62870046267194771252543621),(1533,571987942693052454),(1534,140203907678424),(1535,9076838516396282732703),(1536,52896666541324006669254792),(1537,13208765030283403345958),(1538,210562785665046),(1539,69825498693663),(1540,8187715613),(1541,1080973869248733255),(1542,29140413874196),(1543,53332152991775),(1544,1143983581094993951),(1545,8523620383),(1546,7674552683927042113669),(1547,25502367857),(1548,4501514520123631337520),(1549,8187912260),(1550,9445881518900173889726),(1551,103366375415972),(1552,905316444572688532),(1553,4169401049957945049117),(1554,2793585),(1555,925716),(1556,1220721),(1557,124806717800596),(1558,9408911461862038323366),(1559,99135754491495030840434705),(1560,1040432131183132807),(1561,15348200036564627947600),(1562,8855256897381701705751),(1563,62870636594538024132477063),(1564,5152341179579961591754976406978708),(1565,103915594285212),(1566,9445881521099733065791),(1567,1035923583082487959),(1568,1107986125795221654),(1569,1612349146718330918),(1570,1040435979809603759),(1571,1040435979809628310),(1572,9408965512753543889007),(1573,131951059410985),(1574,210560637861920),(1575,8191178623676855869590),(1576,229255423000612),(1577,77077654900917355112841366),(1578,1612345297286537254),(1579,572024228724072470),(1580,69824827088918),(1581,4868293341433909987079714912698504),(1582,6494006103054195196039),(1583,75566940623001154357469331),(1584,62129387094084),(1585,62126568112160),(1586,572004984653348895),(1587,7969817686545936883860),(1588,210015244632126),(1589,210015244443679),(1590,633902378211998707192077582498),(1591,72845455265533977341075596),(1592,6288180879510229744508012237086742),(1593,1148518522240098457),(1594,1148518522441425049),(1595,5192928282312435154891671529078943),(1596,104465887043734),(1597,11437373169657520111647),(1598,99136086640987943144554504),(1599,14564261913),(1600,348491517859476151107542537548082288255133),(1601,252219172996677640),(1602,508960087965245465),(1603,119988322814686348131360772),(1604,108203546837467972772487209),(1605,123314603042287727034376258),(1606,13208364209916567019561),(1607,1585320401255530527),(1608,1044928025571155977),(1609,9445881521099733065823),(1610,28317776302989068723262828864965243730417902731268),(1611,1441214006923960352),(1612,10920940896786848227363),(1613,1098977826827304997),(1614,210562987048992),(1615,15975132591953740505093),(1616,572010485097414688),(1617,119688342092277903713206338),(1618,11437260579666835718163),(1619,11437260579666835742739),(1620,2891796),(1621,53332622442516),(1622,2066283051829241782292),(1623,13577880060690558484528),(1624,97318054699140),(1625,108202698242201285109932073),(1626,13208337187766832390185),(1627,9076653868811560542377),(1628,62870636594536924620849285),(1629,11437535302542707580966),(1630,62871559003799854209179781),(1631,13208440776058102145094),(1632,435807185773826451725500874887),(1633,1585329197751574560),(1634,195720318353443),(1635,84627500849882925092773910),(1636,195720653897795),(1637,3113067),(1638,229255758544932),(1639,229255758544931),(1640,3113019),(1641,1720444884831576111),(1642,2785347),(1643,1711543784019697696),(1644,549496335721177165),(1645,12433582936723997425730),(1646,2271892346101135253292025345753104),(1647,195720251244580),(1648,93693817303195487094300710),(1649,10920940896786378416136),(1650,3416141),(1651,1711563578719141956),(1652,1711563578450518093),(1653,13208337187768711176199),(1654,22817218565),(1655,10330428905398617710597),(1656,13208945174268498165798),(1657,11252811141231138619396),(1658,1603340847951962180),(1659,210015244607582),(1660,1612345848115683335),(1661,72846340826363998915141768),(1662,1441221703706804256),(1663,108312969494662),(1664,227057339260978),(1665,1441184320109936671),(1666,89464347826477860678475781),(1667,7708202091533860891797236109598758),(1668,187474920620082),(1669,119687788577355255106830352),(1670,1720444884026376251),(1671,515044718975996963971539378321),(1672,22817677389),(1673,1148548762434330850),(1674,122608969900183),(1675,194067560792096),(1676,436900844659933216),(1677,14905446625006944854050),(1678,119860593524822),(1679,1612345296749518889),(1680,846777347407708328),(1681,572010485298741280),(1682,74357830281905342680260774),(1683,18740416455553383655440392),(1684,227057674731582),(1685,508966138030923808),(1686,1657386792259289136),(1687,14631461015),(1688,77078245480477032680317118),(1689,1585320400316006417),(1690,134153036538019),(1691,1130537659036631188),(1692,1878060425221521476),(1693,8855419053362740494448),(1694,11843088949288446083094),(1695,279807093712985205292776423456),(1696,25502253147),(1697,508937547440037920),(1698,609136625549358428175966994566),(1699,8560194582591139020881),(1700,8560262142083443769477),(1701,70125667467949220828856452),(1702,1080995317645164735),(1703,235851754487840),(1704,7969916788280344584325),(1705,508966138030587921),(1706,70622499260159227230391534353090625577),(1707,210015244632158),(1708,1540282755446136863),(1709,1153056760913264665),(1710,77380661420849022000029855),(1711,1144006670838726688),(1712,9002857884217955819673),(1713,210564664803378),(1714,5192928283521803777459651633201326),(1715,7969714103204348756103),(1716,7969898762884168753285),(1717,6198822165229935296552),(1718,75566940623001157042061458),(1719,4169450606599229145105),(1720,12654975401803033411664),(1721,38387564200847579160322110),(1722,631423777164660390964994629766),(1723,194070111248406),(1724,436900846740176918),(1725,436900844458475549),(1726,7969714099905478402181),(1727,972864940955279495),(1728,108203030288100962167545929),(1729,62128917299232),(1730,9002826357370625622148),(1731,3416177),(1732,2891889),(1733,35893233098708137563563738014480908328),(1734,3691814546196360548097185681571974),(1735,62870636653085369849487496),(1736,140753864892647),(1737,9076870068535266394209),(1738,1585320400987488287),(1739,824256600089026713),(1740,56631157776457),(1741,140753059250328),(1742,572013784035156041),(1743,9113448230482069757992),(1744,12654961887705280823366),(1745,12654934865557425012774),(1746,508960089374793760),(1747,5192928282312435154896619734139042)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a826d4c12f09f9 0x1e2c5d34aa1812e 0x1ec44fe8cd49b57 0x5826d7cda91b5b) (w 0x239a6d8c38103d2 0x16f42e589311966 0x169421e84c3127a 0x1e2c1fc83f507ee)) (q (w 0xfdc6d44db38fca 0x36de0f185529b6b 0x293419d4db98a5e 0x36f6082833a9b77) (w 0x19826dfc0a302fd 0x352a6e0c6130a92 0x26845674d4b9a92 0x13ac5a789289b87))) (q (q (w 0x1f725a7c3f507ee 0x7c454645f78bee 0x37162e480ec951b 0x371e0f8809d02f1) (w 0x37262e1867b0d1d 0x154a6e5cd3d07d5 0xbf41f74dcd83b6 0x374633b834a9b9f)) (q (w 0x374e36a85c90d31 0x1a3a6eac69d1419 0x1f72347c67b0b7a 0x90c2cf4dd78ef6) (w 0x30966128cd49bb3 0x36b61fb8dad09ed 0x33226d7c3f71b5d 0x24f43d485b30fb2)))) (q (q (q (w 0x196c689860d19aa 0xfd43798b149993 0x35343664ddb87f2 0x377633c8d4d8d92) (w 0x20fc49e83110c95 0x12c426284c30bf2 0xfd41fb843d0b0e 0x37521fac5a907f2)) (q (w 0x1b544a0883f8a5e 0x1b544a08acf1556 0x1a743b04aab87ee 0x28da6f0c52f1bbf) (w 0xde419d4a3789fe 0xc6c3a94de38636 0x379e0ea83ea9bcb 0x36ec2774de9877a))) (q (q (w 0x37ae3a987629b77 0x200a6f6c3bf06bd 0x171434a4def8d3a 0x36be6d7885e9be3) (w 0x36ba6f9c6b70dad 0x292c19c4daf89fe 0x36bc4884df5840e 0x28c4094daf9252)) (q (w 0x37e658189409bef 0x24b41fb8daf1ba6 0x36be4948c25127a 0x26fe29783bf137d) (w 0x23f26e9c52f12f9 0x36bc49286771bb6 0x24a455586909bb7 0x24444968c25127a))))) (q (q (q (q (w 0x1ea45684ddb9bb6 0x24944968ddb1b66 0x24c26d9c9111b5e 0x3324537878b07ea) (w 0x33544a087a30f52 0x172c3488dad0a5e 0x36bc4928db311ce 0x309449e89291556)) (q (w 0x37e21fac911125a 0xfdc49483f50cf2 0x2cc06c43f5925a 0x34e43d844d989b2) (w 0x24d445e874a9223 0x24d60f183ea8e97 0x9fa555c5310aa5 0x90413f4d398486))) (q (q (w 0x52404681809b5b 0x88c4fa889c9b5f 0x22764a08531023a 0x1d4a6d9c7a319a9) (w 0x22742c54ddb866a 0x29bc56784f709fa 0xfe41fb8db31342 0x1b546fc43f987ea)) (q (w 0x239c27f89f9113b 0xfe42d485ab124a 0x227434c43f987ee 0x227649885bd07ee) (w 0x250436a8cc90d21 0x227427f8925169e 0x19f41fc89310b7a 0x24a41fa8c25127a)))) (q (q (q (w 0x2276051845687f3 0x24b25a7c24106e5 0xf40bf43f987f2 0x19c41b94037806e) (w 0x28c0c04c25904a 0x36ce0e881809993 0x3a26fbcdf702fd 0x1a045ed418f831e)) (q (w 0x37e604d827e97b7 0xf541d24dfb8b8e 0xa8458b8b99074b 0x2af26fec30f0612) (w 0x2cdc1b083b501b6 0xb6c30e4abd86ba 0x8f418382809bff 0x380e341836e9c03))) (q (q (w 0x115c25380590865 0x95c2204e05889a 0x28b2703cc55083a 0x26ba1e5c3c90796) (w 0xb3c11a4e098d3a 0x12ba11ac5870b16 0x1a744f644af89a2 0x36062d68d8093db)) (q (w 0x382e0f581db1065 0x1ba2553c1e9154d 0x2012706c0f5020e 0x21b40098019003a) (w 0x268409784fa9c1f 0x384e1ca82a09c23 0x34ee4b980131a75 0x385601d803304f5)))))) (q (q (q (q (q (w 0x2eba51fc145147d 0xaac35a4e17822a 0xb9c256861a8557 0x292c155833885cf) (w 0x124421342ab9356 0x386e29784fa9c33 0x7f40fd869d0f21 0xce40844e1d8ed6)) (q (w 0x14b40f1873f0e12 0x15442ac869f080a 0x130c3c884ed09d6 0x387446f86d511b6) (w 0x1dac52589fd1406 0xc0fd87630ed2 0x22f40fe81f70012 0x7ec19c400991a6))) (q (q (w 0x2bcc27d473f83ee 0x270409b87691c3b 0x388626185509c3f 0x7ec2978e1d0ca9) (w 0x200c57f465583fa 0x38760fe81fb0d3a 0xbfc41a809d1161 0x333c3e34e238602)) (q (w 0x2a3441a4ccf8b4a 0x130c26488931186 0x333c2a985590a62 0x1cfa667c1d101d6) (w 0x299637088b514ca 0x7445328ccf118d 0x299671180eb02fa 0x13fc667c9931185)))) (q (q (q (w 0x19e40fb8a651c4b 0x387446f86d511b6 0x38960fb8e2494cb 0x1b5446d8a6502fe) (w 0x232c0758e1d11be 0x38763b883e894cb 0x22e2713c1db14c5 0x2bde449814715ee)) (q (w 0x1a74463852f1c4e 0x97a713c1fb03f2 0x25c3b388b11776 0x50445c876f06c2) (w 0x7dc0fd81f9028e 0x38a602a8067023a 0x28a663d83bd1451 0x132412f83751b29))) (q (q (w 0x24404b88351162 0x28a445c81430ede 0x15403381f703f2 0x231c714889303b6) (w 0x389c46f86d511b6 0x1dec1f543759196 0xf141c48a29905a 0x2bdc463869d03b6)) (q (w 0x237c34e88c70a5e 0x388c46d86d51196 0xdd60fd81f906ea 0x54c27f80091185) (w 0x20d418083f08013 0x240c181d103e2 0x20fc46f86d511b6 0x1dac41689a50ee2))))) (q (q (q (q (w 0x232c0fd81f906c2 0x4740a388b9118e 0x2a8c64c400986ea 0x1d72551c2ff07de) (w 0x76c298873f1a9e 0x2444988c71196 0xef45418c7a95ef 0x22c26a7c1d103f2)) (q (w 0x2b343b7821b16da 0x353c45c81490286 0x28a46354d4f83a2 0x1b5446f8a29878a) (w 0x224c4638d4f11b6 0x74457b88b50012 0x76c390855295ef 0x230c46388cb0a62))) (q (q (w 0x224c57b818309fe 0x3ac53283750012 0xdd634e86548013 0x47463c83b31a45) (w 0xdd60f4852f06ea 0x157c1cfc39f18bd 0x8fc12082a10ede 0xc9446a81f5042e)) (q (w 0x462532c67d0cee 0x45c3b74af781be 0x7744498875029a 0x1b8a62fc0dd03aa) (w 0x85c691c8b10716 0x237c52f83a90692 0x2fd444988c718b2 0x7d408b876f029a)))) (q (q (q (w 0x47433b832511aa 0x353e62f80dd01d6 0x4623c0c78102c1 0x353c06e8153001a) (w 0x389e1588e149c47 0x236a512c36b144a 0x7dc2e585cf199e 0x31423d87069c53)) (q (w 0xc5c0cd85070ab2 0x1b5439187c711b6 0x13b446f87ad13fa 0xac446388cb06ea) (w 0x8e471486910506 0xa1c0018a2506de 0x19dc19288d3117a 0x1e5c62f80eb0cfa))) (q (q (w 0x388c3b780330076 0x348c6a7887501ba 0xa1e08e80eb18be 0x356a283ca850b15) (w 0x289621a86770cfa 0x236c542c38b1909 0x317e2e785c91162 0xe8462f8a251185)) (q (w 0x157c5dc4a259196 0x8e4120876f1432 0xd2c33e81f500be 0x2b3410d8677064a) (w 0x1ad43138c9898bf 0x1de44d58ac11406 0xbfc1f887730eea 0xdbc62f88b10716))))))) (q (q (q (q (q (q (w 0x237c36a8a5f11b6 0x7a451288c706ea 0x7d41438baf1196 0x19f433b832511aa) (w 0x189e6f788de850f 0x237c09489fb1125 0x3ac0ee837502be 0x19dc63c8325073a)) (q (w 0xa1c6208b9910ea 0x231c0fa88d50cfa 0x38a414180671196 0xe5415082b70562) (w 0x7d462088d518f2 0x231a512c67d050e 0x237c4fd88930252 0x7741d986e3153a))) (q (q (w 0x2e641ce80eb10ea 0xe2c33b8c79064a 0x310446a8a251162 0x28960fa867d050e) (w 0x338c39d871702cd 0x317e1c580eb00fe 0x230c2e48aa311b5 0x2a8e1c585a518be)) (q (w 0x1ebc3b782b918b9 0x20d41e8810f0542 0x7740f2889310ea 0x23540fa81d103aa) (w 0x9bc55188b08573 0x1e417e8d268edf 0x68c06948358716 0x375c66240d381ae)))) (q (q (q (w 0xbfc2f385b507de 0x237c1ba80308347 0x68c46d86d51196 0xae43b786910716) (w 0xdcc53288b10766 0x28941a587970692 0x19f46208677064a 0x233a0d1c28718f2)) (q (w 0x236a143c5bd1b32 0x230c29882871326 0xe8434984ff118e 0x224c33e867703ee) (w 0xa1e0d1885518ea 0x236c0d18e2510a9 0x162a15cc2870daa 0xdd60fe81f9083a))) (q (q (w 0x1f1c3ea85e70ae5 0x16940fe81f71b2a 0x1a7c401476f8986 0x20437f8741144b) (w 0x98c31a84bf0992 0x1f542fe873d0fee 0x33143fc87dd0fa6 0x22c446785e705fe)) (q (w 0x1dbc4618a370b86 0xae434a85a5118e 0x7e414386d511b6 0x7dc003800303f6) (w 0x19dc46988bd03fa 0x215463a88930cfa 0x15d2001c8cb0346 0x7dc3ea80078812))))) (q (q (q (q (w 0x1e8c58d41a383fa 0x195408e88031872 0x23540fa81fb118e 0x1a7433e867703fa) (w 0xe465800311be 0x7d611f814906e5 0xa1e10d803304fd 0x20215cc2ff1931)) (q (w 0x1b8232ac7f30e02 0x1a423b7c85509fe 0x234e2e588bd8daa 0x2356097838106c1) (w 0x29960fe81fb0ea5 0x1f7439e837f0571 0x236c15cc5e70ae6 0x7dc2e785c91162))) (q (q (w 0x169400188b903fa 0x7f40fb82b89547 0x1f8215cc0031172 0x233c1ba81a38346) (w 0x169415c88db0b7a 0x2c6e4638aa31186 0x233c2f38b5f06e9 0x22c42e585c511b6)) (q (w 0x169455188c31636 0x2a8e46381fd03ee 0x233a58dc1f71325 0x19e433d88df1bc2) (w 0x28dc46a885496bf 0x271c58d88c316be 0x15cc3ee87d30ed6 0x7dc0fd81f90bce)))) (q (q (q (w 0x19dc00188b903fa 0x235258dc8cb118e 0x1ae246ac1fb03f2 0x22c262fc69d0a5e) (w 0x1a4215ccb1b0572 0x188455186770dae 0x29944134b1b8d6e 0x1a7458d8b5f14cb)) (q (w 0xae258dc8cb118e 0x19c6a342b98b66 0x13ac0b285590806 0x27f438b8a03082e) (w 0x7a43b18769166a 0x7e409788d50702 0x230c3b788d583f6 0x2c6c46f86790572))) (q (q (w 0x232c46380031172 0x299450642b99546 0x1dbe46f869d0a5e 0xc45c84ff01da) (w 0x236c55188c70cee 0x2152532c8cb0572 0xc45c8a6511aa 0x235655188cb118e)) (q (w 0x19ec46f8d9d119d 0x1b543b74a658cf2 0xc45c8a650d22 0x236c55188c70cee) (w 0x232c46a88c30572 0xae626285588007 0x10c23b7c23d1a49 0x29962cd88d5894e)))))) (q (q (q (q (q (w 0x2a8e0a4808b02f1 0x172c66285e711b5 0x196c2cd4b1b8b4a 0x2aae0eb8aaa96bf) (w 0x19e464ccb0711bd 0x1d7c4108a88998b 0xc45a83790e7e 0x348e3068d1299c7)) (q (w 0x315434e88cf11be 0x2b443d18a6f1006 0x1a6432d84ff1186 0x7f40fd81f90d22) (w 0x7e436a8c9891bf 0x236c46f8003116a 0x22d40fc8cc519c6 0x68c62a4c998006))) (q (q (w 0x17242de88c3119e 0x22c20d1c5a503f2 0x22d40fc85cf091a 0x68c46d8ccf0006) (w 0x22d2246c1f71932 0x1d8c52580030e7e 0x123400188b506f2 0x7ec0828c0c891b)) (q (w 0x1cfe00188b503ee 0x30360fb81fb1819 0xdd264cc003116a 0x1f4c46188cf14de) (w 0x169458d85cf0b8a 0x236c54f88b086eb 0x7e434c81a306ea 0x7e600188b503f6)))) (q (q (q (w 0x264c46d81a311bd 0x7dc0fc84ff1186 0x68e24688b90cfa 0x236c3d186d50c4d) (w 0x7dc0fd899315a2 0x2fc20fbc1a303fa 0x7b40bf8893023a 0x22c461080a303a2)) (q (w 0x3ac0048875070a 0x13fc4658c990e7e 0xc45a81f71186 0x19f434a40098346) (w 0x22d40808c0c8347 0xe00488550006 0x344a004c75f0671 0x16f430686910cb6))) (q (q (w 0x16f469141f78daa 0x7ee20b845283f3 0x217a001c003118d 0xdd66da81fd87f2) (w 0x1c720fbc67f03ed 0x19ec6c943f98cfe 0x189e1c08ade891b 0x380238ec68317fd)) (q (w 0x17043b7473f8b82 0x21562d78c888edf 0x23a242fc5a7197d 0xe046f448758b66) (w 0x220600688809127 0x89a458c1e3164d 0x79441a422785de 0x29e08180a6906b))))) (q (q (q (q (w 0x369a45ac2fb1a85 0x16a40aa48b98d02 0x139423084e282ab 0x167433185a089c7) (w 0x16762d58c8c89cb 0x89a2d0c08f1101 0x14bc6b942278b5e 0x22062978a2a8cc7)) (q (w 0x230e229803d148d 0x13ba463c55d15c9 0x324c27b48cb9bb6 0x196432b841d0b0e) (w 0x1822467c7e10f62 0x1fbc2eb87430bd2 0x207c35845e98006 0x102427587ef94d2))) (q (q (w 0x237e4cf84ea91b7 0x19f434848e98812 0x28ae5268340933f 0x15d23d2c7a518a9) (w 0x29bc3c587d91c0e 0x157456887a30f52 0x2b7e2e5899e953f 0x582572c3db0d99)) (q (w 0x4bc5824b1b9376 0x2fc63288b4a964f 0xc181874b19e5 0x2ffe2f38b128e97) (w 0x10742c34c0d8986 0x58a646c55d1913 0x1a0433a4c93825e 0x22c11f827e9933)))) (q (q (q (w 0x1d043de8542997f 0x331620e84fc8f7b 0x7340e781ed0321 0x4cc19083608323) (w 0x27f45b584ea999f 0xb3c3054b6b9356 0x1b6438481088c17 0x4546be41098006)) (q (w 0x304629b8c108e13 0x3044451852f115d 0x338e30c84e49823 0x1b0636286c10ce9) (w 0x13e2362c6190da5 0x5044034cf393d6 0x24bc2794d23828a 0x168c2ef89969a4b))) (q (q (w 0x13144a745a38cfe 0x35dc2a849978992 0x4cc09c81089a4f 0xb3c3194d43825e) (w 0x34f41f442c7858e 0x384a69ec3bf0636 0x69c0d482e3057a 0x4f215ec1c9143e)) (q (w 0x4f61af835d0096 0xb8e1e6813706c5 0x353e094853b09f5 0x28b26adc783084d) (w 0x35ce00185390a7a 0x35de410877b07d1 0x4a46bec1d502c9 0x2d960018b649b27)))))))) (q (q (q (q (q (q (q (w 0x1b62116c0030459 0xc00546d98006 0x1b7600186dc8017 0x2d4a374c0030dd1) (w 0xc3734b538006 0x1d1e00187468dcf 0x1d0a3a4c0030e91 0xc37247438006)) (q (w 0x1bc600186f08dcb 0x28b2146c0030519 0xc68d4a2d8006 0x47e001811e9a37) (w 0x3252643c003190d 0xc55e4c958006 0xf2e00183ca957b 0x379a001c0031c19))) (q (q (w 0xfc1104da7878a 0x1a5433d891a9b6b 0x1cbc11b4dd78346 0xe140ab4ddb8dce) (w 0x379e2e781a29bc3 0x28b26f4c6e70e8d 0x25b26f7ccdd05f2 0x172c2e285cf1816)) (q (w 0x381e26189449c03 0xdca706c5c50345 0x28c1414e139366 0x27413d4e238b9e) (w 0x38a6001845e9c4b 0x6aa715c61f0c8d 0x3c01d80390326 0x1b6636c86fc8357)))) (q (q (q (w 0x19e449140838106 0x18ca37ec99f0d22 0x14bc6554e2d8986 0x38c62938caa9c5f) (w 0x25ba719c55d06ad 0x2c6a71ac6790cf6 0x644034e37825e 0x38e64b1801d0026)) (q (w 0x124471dc6e908bd 0xbc20680db009a 0x13ac27b84fb0aa2 0x27f43d98a0309da) (w 0x14bc41388291056 0xfc41da8d1a9c7b 0x106421e4e3f87d6 0x194c2c44e418966))) (q (q (w 0x390e3b58a6f06c2 0x28b219ec20d0679 0x26c4024e458bde 0xa0401a827c9c8f) (w 0x30243288b829c93 0xb0415f81ac9c97 0xb061008b7a857f 0x1b743854b7b89ca)) (q (w 0x393606d81088e17 0x393e2968527172d 0xdc457ec23915f9 0x2362728c67d06da) (w 0x1b4a57ec36d15fa 0x101471d4e5394be 0x2d3e3418b4e9cab 0xd7a72bc3830061))))) (q (q (q (q (w 0x396618d837d025e 0x10c258ac6531629 0x1a0c49d405980b2 0x396e089886c9277) (w 0x39765cb877d084d 0x60a72fc69d11b5 0x2b82730c18101ba 0x1a744db4e638456)) (q (w 0x121e2fd84869ccb 0x28b2265ccdb0995 0x19e43654cdb8bda 0x105c6a34e6792ee) (w 0x1cd45258ac89a8f 0x30fc1b84e69841a 0x17dc2b94c3f86de 0x31544f8897c8bef))) (q (q (w 0x1a4c27f894d1cd7 0x39be29783de9cdb 0x10f2734ce6904c1 0x19fc3654e71883a) (w 0x356e3748d5a9ce7 0x13ea73ac11102f1 0x17c57d4e778266 0x39e6246896295f7)) (q (w 0x39ee2f085df0b8a 0x39ec18a85bd1cf1 0x178414d85df052a 0x1b4c1ed88aa9cf3) (w 0x177c2f185250a62 0x7a409789bc9cf7 0x42c1fe49bd8a5e 0x39f60f9817b0222)))) (q (q (q (w 0x24ea73fc3b31ce5 0x223249dc5e10bbe 0x51c1b64e5b9cb6 0x3a0e32084509d03) (w 0x12c4320863512e5 0xc941b74e8585d6 0x7440de81a89d0f 0x37342a980eb1156)) (q (w 0x11c4233851d170a 0x280c2928db7111a 0xeac1d983e90ef2 0x2c3c36586c91216) (w 0xa7c2ef85e3052a 0x28b20dec67905d6 0x18bc668852705a6 0x1fdc40e83ef0aa6))) (q (q (w 0x33343ec87730f8e 0x256413f82070ae6 0x130c25b894d0142 0x169c2f38b9d0eda) (w 0x174c0f488b50aba 0x39e44b582eb126e 0x6f436a831712e6 0x115a744c2950536)) (q (w 0x28dc27f86771b6a 0xa5425884c3129a 0x1f1c2d38ccc9b6b 0x3a2e73c896b0ab2) (w 0x1b8427f89931299 0x51c07285169d1b 0x60c0bc81a90d16 0x242c1d58b8501d6)))))) (q (q (q (q (q (w 0x78c455888d1d1a 0x36d474581d103b6 0x21b404e827f040e 0x25cc18b851d1d12) (w 0xa6c14a81bd0daa 0x19e42388467053e 0x1fec74240e592c6 0x34bc1b941a988ae)) (q (w 0x242c33b83250cea 0x178c1c08387123e 0x19e40dec5e108e2 0x130c6d54db581ca) (w 0x1b5456889730f52 0x3a026d5c679161e 0x28040ed88ab07b6 0x242c1bc891f1cf6))) (q (q (w 0x25644a6841d1b56 0x25ac6da886d09fe 0x3944b186791cf2 0x2740d4894c9b57) (w 0x21b42018409103a 0xe1c2ae8c610d6a 0xc5c48585a70bce 0x1a5436a867712e6)) (q (w 0x25ac14d82950d32 0x3946d586791cf2 0x25646ce894c81cb 0x6a673c896b09fe) (w 0xc9433b851706e5 0x6a40de886c8a2f 0x2d620dec0e512ee 0x253444089730622)))) (q (q (q (w 0x25641c0886d09fe 0x6f433e8687123e 0x177423684670bbe 0x3944bb8e7912d6) (w 0x19f428b41bd92c6 0x22064de89588a2f 0x21b25acc1a912c5 0x258c1758b591102)) (q (w 0x242c0808caa9103 0x7a44ac85170a5e 0x6f4440891f12c6 0x21b20dec0e512ee) (w 0x25dc0de888196b2 0x2d3448541bd81ca 0x68c6d5c67716b3 0x3a1650383e89b6b))) (q (q (w 0xbac4ac89bd12c5 0x169c2434e898702 0x36d4744891e890f 0x36d60728977037a) (w 0xefc1bc842507d1 0xdcc0a383e09d13 0x19f40d1865f06de 0x242a745c29f0536)) (q (w 0x3a3617586771d12 0x247c4bb82eb1d11 0x6f46da886d1d16 0x86c13f4e8f81ca) (w 0x44c1d74e91812e 0xa54749c349069a 0x2fc46844e95853e 0xeba684c0eb09da))))) (q (q (q (q (w 0x34240c1834b03da 0x26444558e9504ee 0x157414f82950d3a 0x199c4ac8e8f1216) (w 0x3a2c48f8e8d0d2a 0x25ac0de8db510da 0x39607289771cf2 0x39a20dec65f06dd)) (q (w 0x9de2d5822b041a 0x21b44a6809f08a9 0x2aa44de8417083a 0x1a64320896312b2) (w 0xc4c73c896b05d6 0x8ac14d8295062a 0x23d41bf8e7912d6 0x34265a6886c9323))) (q (q (w 0xdcc48583e1028e 0x1a5432f8677187e 0x1adc14d8e79053e 0x3944c8891f0cfa) (w 0x247c28b8b589323 0x21b41c58959137a 0x264447a82eb0352 0x231a4c8c96301ca)) (q (w 0x51c2a649bd8812 0x2025acc47108da 0x4e427e46d98db2 0x25f44ac4db58846) (w 0x268473c896b0a4a 0x14942a887c51cd3 0x177c2f186790d92 0x177436a86430962)))) (q (q (q (w 0x190c26d894d0bbe 0x26444bb89630daa 0xa540728313062a 0x3962ee829b0bbe) (w 0x11c423683db0a99 0x178c33c86c90d96 0xbac1f449918bbe 0x247c734837f0ee2)) (q (w 0x1b2c36483b31322 0x26462ef85e30cf2 0x2efa734c1e907dd 0x94418a86211322) (w 0x2646072829b052a 0x11ca72dc1e31cb5 0x22340bc8c150216 0x1940f481e310da))) (q (q (w 0x22ac0e081c3085e 0x9e473c81d103b6 0x178c33c86c90d96 0xa5414d83170bbe) (w 0x173c23385cb09ba 0x11b4072899111ea 0x1f2c3fd8d2c80cb 0x149426180650aae)) (q (w 0x172c4a686c912e6 0x264447a85cf0cf2 0x169417585df0bc6 0x173c18a406581ca) (w 0xa5407280650c7e 0x179c5ce41c18536 0xbac0e0894d0986 0x19431f89730b4a))))))) (q (q (q (q (q (q (w 0x2a8423941c181ca 0x371a0e1ce611afe 0x70a217c10b0282 0x21b4455888d0d1a) (w 0x7440f481db03c6 0xc5c18a82790382 0xa6c07280650c7e 0x2d643694065852a)) (q (w 0x19603289628383 0x70e115837f1551 0x2b3c3d887d51379 0x16941b983251216) (w 0x10740e1891f01ca 0x39e44b5806512ee 0x21b40f48cc684f3 0x1c6455788ab028e))) (q (q (w 0x47427c87b90ef6 0x247c29782eb04f2 0x1944bb841d0386 0x242a13cce7912d6) (w 0x19f413c8de10a2e 0x10744b181c3123e 0xa5418a8621177e 0x25dc47a80e50536)) (q (w 0x256473c896b00ca 0x1fd471689628387 0x16941758c8914de 0x17ec2ae85cf129a) (w 0x3940e185cb12e6 0x39e44b5806512ee 0x199c1a4406592b2 0x1fc13440e58cae)))) (q (q (q (w 0x9e603184328387 0x9c602b82710499 0x28b228bc9a112f9 0x393c2a845578bfe) (w 0x19d406f84e88c7f 0x93c33e8325159a 0x1784238829b0bc6 0x19433b826b1cf2)) (q (w 0x1b7c09789589323 0xbac74a886d0702 0x8fc48f867704d6 0xd0c07580651322) (w 0x2aa60f48e5a8687 0x2df444043438686 0x8fc48f822305d6 0xc6434a8aa91322))) (q (q (w 0xd0c07286770692 0x194139826b12c6 0x2dc26e80d09103 0x119c08984ff02e6) (w 0x39e4032827108da 0x2de14a829b062e 0x2dc43683811425 0xbac44089770daa)) (q (w 0x247c02e800d0446 0x1a545548991047e 0x2c3c33b83490632 0x9ac4b1834301ca) (w 0x38da440c06504e6 0x2dc292886d0702 0x25dc4ac86d50da6 0x1a5444083b3077e))))) (q (q (q (q (w 0x2aa41a180e5161e 0x19dc2ef85e301d6 0x8fc48f805d001a 0x9cc13589631322) (w 0x2a244b940b780ca 0x25dc3b986d51356 0xe040f48b7d07e2 0x8fc48f822305d6)) (q (w 0x2c3c18c89631322 0x9ac05b834d0cce 0x39603282730cee 0xfc41f683551989) (w 0x1fa43f3877b15e6 0x25644a681d118aa 0x39443684ff02f2 0x2dc1a686670d2a))) (q (q (w 0x264402f823f123e 0x88c4b582eb0cee 0x9cc14d8e7904e2 0xd3a02fc06504d6) (w 0x1a2c57d40b786f2 0x223427481ed0cea 0x178423885e31b7a 0xa6c12780150662)) (q (w 0x1dcc5258353053e 0x19e473c8bdf1156 0x1dc44d28a9712ee 0xde403282230636) (w 0x35b2072c05f1216 0x74457d868b0d0e 0x5419880e5016e 0xa6c2f18353049e)))) (q (q (q (w 0x39e42f08471053e 0x2de02f890b00ca 0xc443c68b8912e5 0x107462a884b0fce) (w 0x25340f585a90812 0x39e44b584ff12c6 0x2532072c0650446 0x230c075811d160a)) (q (w 0x10cc07281830302 0x9c44b5846d12b2 0x247c11f829b1cf2 0x7440328273016e) (w 0xfb423e8c5481cb 0x2f7446183b3129a 0x88c4b582eb02fe 0x2564072829b04e2))) (q (q (w 0x11b473c823f0866 0x247c03282730346 0x7044bb426b816e 0x51c1b588ab18ca) (w 0xbac2ef85e304d6 0x2dc48f867d00ca 0xfc205bc95901ca 0x1fa43f0877b066e)) (q (w 0x16a42048c550aba 0x256405b84ff129a 0x39e44b582eb01ca 0x17c48580650446) (w 0x149433c86c8816f 0x2684567897d12ee 0x107420484eb0f46 0x13fc4b18959129a)))))) (q (q (q (q (q (w 0x177c2f180b70d32 0x1941398e7912d6 0x17e02f890b1a12 0x2efc4de8bab15a9) (w 0x39e44b582eb0b4a 0x188447a80650446 0x378414d8295062a 0x35fc45540b780be)) (q (w 0x25dc4b181a91826 0xc5412683130daa 0x19414d805f052a 0x16c454f40e59cf2) (w 0x25344ac81a98812 0x21b4072864309b6 0x17742ef80b7169a 0xc5418988f512d6))) (q (q (w 0x39e414d805f052a 0x19dc1928d6c816f 0x11c42f180b71216 0x19f412680150bc2) (w 0x19414d805f0496 0xbfc70e40159cf2 0x2a0c72c405f934a 0xecc1df8e6680cb)) (q (w 0xc205bc5df0bc6 0x1dc44d28363025e 0x39617f81e907de 0x14bc0978c0518bd) (w 0x19e44bb89590bf6 0x149455f84f68383 0x198c4bb86790d92 0x1234261896b083a)))) (q (q (q (w 0x13fc4b18959129a 0x19144b985e10bc6 0x1a642ee85df002a 0x7046d586908497) (w 0x25cc2f0848d12d6 0x17742ef80150c8a 0x258c05b824b10da 0x13fc204894c816f)) (q (w 0x15745a6886d18c2 0x23d449d896b0b4e 0xe844858699075a 0x177c00a864512e6) (w 0x2de05b891f0bba 0xefc1c0824b10d9 0x19e433e8977123e 0x111c4a641c1816e))) (q (q (w 0xe1c2f3886d09fe 0x70434886771216 0x177c00a864512e6 0x2de05b86990bba) (w 0x4bc0e0c9bf09f5 0x107456d424b8a5e 0x13fc4ac894d0986 0x177c246896b0dc2)) (q (w 0x2dc36a89730bc2 0x7b40d5426b8cf2 0x25347118c210442 0x179c1d6844711ea) (w 0xa7c1d5801508e2 0x41444680eb052a 0x1b544b9890b170a 0x2dc23384710a3a))))) (q (q (q (q (w 0x81c71141ab84d6 0x10243eb894d09e6 0x157435a8c611036 0x378400a85e70b4e) (w 0x25cc135890b0356 0x12344b580b70daa 0x25620d5c5e10bbe 0x207c50185510a5e)) (q (w 0x1b5c32384b11516 0x17742ef8015016e 0x6ae0d5826b92ee 0x26ac138c69d182d) (w 0xefc7328273904e 0xa6e1118b06852b 0xa0a0d5c1ab12c5 0x13cc050829f840e))) (q (q (w 0x253426487d71096 0x1ad46068b131036 0x542f38b6d11ea 0x17842ef8d1312d6) (w 0x258c0f486d512e6 0xc4e0d5886d016e 0x280c4ac8e7b0aa5 0x7a433c86b5103e)) (q (w 0x25cc2f381ab10da 0x247c05b89630daa 0x6ac43683130702 0x6ae373872e816f) (w 0x2de4b180b704d5 0x92a0e0c52f0381 0x1f5c6aa426b8702 0x205440d881d14de)))) (q (q (q (w 0x14bc2a843138aba 0x1f844d58c168663 0x2ea421e43378d3a 0x107420483438ae2) (w 0x25cc261855d0b4a 0x1a7c516434f929a 0x258c1a789588757 0x173c2e2896b0bce)) (q (w 0x2dc47a85cb12e6 0x247c1158e6a869f 0x1b24292854d07b6 0x177c2f186790d96) (w 0x2efc1a7847108da 0x25cc2de896b12b2 0x370c3e24467816e 0x119c4bb852f0aa2))) (q (q (w 0x17742ef86490962 0x2efc4ac841d002a 0x2dc4b985bd12d6 0x36745df401592c6) (w 0x25dc4b185bd12d6 0x2dc4b980150daa 0x39b4436401592b2 0xeb4485867701ca)) (q (w 0xf6c48f822b06fe 0x1b2c292854d0766 0x177c2f186791bba 0x18841a7847108da) (w 0x2dc2e1896b002a 0x39bc4bb40e592b2 0xbfc2d285e701ca 0x170c4b5834f002a))))))))) (q (q (q (q (q (q (q (q (w 0xd3a072c959016e 0x3142233c015150a 0x89c3e38a2d0416 0x12fc25b86a10d3e) (w 0x174c69f89af0aa6 0x11ca113c5e7126e 0x27c6bf8bcf1cc2 0x78c42588ab111a)) (q (w 0x11b60e881eb03b6 0xd72113c5a5044d 0x81c74a89a50632 0xfbc2fb890b0ee2) (w 0xecc115837f075a 0x149473d86d3123e 0x119c436846d044e 0x16942ef85e30bce))) (q (q (w 0x157400a834f05fe 0x1a142e1896b12b2 0x2dc072868d0d12 0x5431080e50dae) (w 0x18d454987f681cb 0x2dc2d285e7044f 0x2534261834f05fe 0xfc200ac01501ca)) (q (w 0x4bc49940b792f6 0x2cb456840e5877e 0x2ab43b0434f8d5a 0x5600a896288cf) (w 0x305a236c20d0671 0x4840b044719aee 0xc7618e833888e7 0x1ae223ec31f06b9)))) (q (q (q (w 0x8522e9c5330c06 0x1b9c68d45dd8e4e 0x82c17a82688bbf 0x83c20785748bc3) (w 0x191e25d85588bc7 0x2d4a331c07f0889 0xfa2342c7430452 0x4b4374472785fe)) (q (w 0xbec1f4472f8246 0x1f9e1798a2c8ec3 0x36a2425c04916a5 0x13c374486d8092) (w 0x22360428a3e9103 0x3562455c64f0b11 0x149c51648f58a62 0x247e293845e9217))) (q (q (w 0x162249bc13916a5 0xce249dc2cd05a6 0x1d7c1f48ae104a6 0x1c324a6c77b0ed6) (w 0x113a09ec13d0016 0x373a4acc4030962 0x41c5a9496383d6 0x124027826692d7)) (q (w 0x124c3194427884e 0x12404146338936 0x25de09c86e892e7 0x1cbc374842309f9) (w 0x13dc24c8d5692f7 0x2e421949918a7a 0x12a622880d70952 0x9924dfc5f10d5d))))) (q (q (q (q (w 0x1a843574a13809e 0x2a0e3168970947f 0x243a542c2ff04cd 0x25ba549c89913f6) (w 0x2a7e1b986830d02 0x117a191c6e70645 0x14e429e869d16d6 0x94e1298c429553)) (q (w 0xc9454f820118a5 0x4344034aaf802a 0x2a7c70b8baf048e 0x257c4b38325155e) (w 0x245463a88a0953f 0x102c20c8e3a955f 0x248463a88ac95b7 0x2bee123859e95c3))) (q (q (w 0x2c1e012802d04d1 0x200a596c32514ed 0x18b25acc5db0bb2 0x117a5bec4910932) (w 0x1af424c86a38d46 0x1a041bb4b898d7e 0xedc1e08742973b 0xd741c888029753)) (q (w 0x2eae32886ac8723 0x18345ce805d0499 0x1b34330866d0c2a 0x107c56d4b9d8d02) (w 0x4d40014adb880a 0x101456d845f09fa 0x2e740e64adb81ea 0x284a5cec14707b6)))) (q (q (q (w 0x1141324a138092 0x11650984fd0096 0x996101820106dd 0x125c29f813b09f9) (w 0xc005845f0e1a 0x4ee07a810703fa 0x1c3620f806f0881 0xa82509c1331949)) (q (w 0x5440642a1802a 0x2bb600a8aec901b 0x2e625aec01516b9 0x545434b99802a) (w 0x1ebe00a87ae950f 0x31da52fc01514bd 0x5461c4bbf802a 0x301600a8c5297bf))) (q (q (w 0x4a46cc01511b1 0x5400c4013802a 0x7600a801c8033 0x14a261cc0151901) (w 0x5445c4529802a 0x314e00a8dfc9173 0x394215ec0150579 0x547294c65802a)) (q (w 0x2dee00a8b7a98ef 0x2bf2160c0150581 0xc7c4014015802a 0xe4618f839095fb) (w 0x78c22f84770ab1 0xbc0fe81090dd2 0x7f406d870a9903 0x2bf63508afc81b7)))))) (q (q (q (q (q (w 0xdb2652c0131011 0x31d44484d09829a 0x18d2696c87d10e6 0xeec3a34d3f85fe) (w 0x28b41e387bc9aab 0x743f843c78796 0x126c4ef4d578026 0x35b671484ec9ab3)) (q (w 0x32926bbc9e51989 0x52652c01d0032 0x1b326d5c14707b6 0x51c1ed89fb0cda) (w 0x16fc3de4dc38d02 0x7322dfc64f0a0a 0xf6c4fd8dc71aea 0x35d63408aa3028e))) (q (q (w 0x116622c845b0a85 0x116e009801d0f31 0x2efa6eec40d1c9d 0xf741504bbf9aba) (w 0x8d667582349abb 0x35d26fec0ad0081 0x194419c4d7583da 0x394e04e88429ca3)) (q (w 0x31ec509888109f9 0x1ef422f83bd026e 0x1a5e34b88669103 0x36a2728ce510d61) (w 0x107c27e4e59892e 0x14fc29d88809cb7 0x80c0ff834c9103 0x399e2ae85749cc3)))) (q (q (q (w 0x216a735c2e70399 0x28ce5198851020a 0x1b120fdc1fb09f9 0x1982362c67f07ba) (w 0x4e472d46618bf2 0x39b653588869cb7 0x39be0f681f11061 0x39bc43981f31065)) (q (w 0x39e6211813a9cdf 0x139425882eb195d 0x9042e389951c92 0x290e5218878932b) (w 0x32be18885cd0501 0xd0a73dc5e70aed 0x29da745c41d0aba 0x1a40b24e8d847e))) (q (q (w 0x42c08888069d1f 0xc1c18682a09d2b 0x186c23581909d2f 0xa8274cc2e70323) (w 0x36a74dc3d707a2 0x297c00a4e9d820e 0x3a7e10b8b70802b 0x4c00e8019003d)) (q (w 0x9042a48d649d43 0x27ec4fa8dc30cda 0x21726b2c68107b6 0x62415e47578eae) (w 0x80453b88ba9d47 0x45c4024a778406 0x3a32752c851021e 0x2b444504e8d864a))))) (q (q (q (q (w 0x84610883389d4f 0x2d3a754c05504f5 0x6422d4eab865a 0x355e00c8d5688b7) (w 0x2092756c325169d 0x3abe2e38b4f0ce2 0x284c758c2cd046d 0x171c4124eb3999e)) (q (w 0x380a75bc7fd1d6b 0x8fc6844eb98482 0x3aee74b82809a13 0x3af6045814502f1) (w 0x362a751c1411d45 0x8da6c5c17d16fe 0x102c72a4237859e 0x52c0a688069cab))) (q (q (w 0x3c407f86e89d7f 0x100475b87ba9d83 0x220c75a88889d6f 0x3a8e00d8ea29d6b) (w 0x5e24dbc64f136d 0x3b0e07581051cda 0x2d3c224832b1d75 0x3abe2e682411d5e)) (q (w 0x2652669ccd307d1 0x13f440284170136 0x37a24cac11d0296 0x13da75dc0f5020e) (w 0x2d3c4684ec59346 0x10747624ec78406 0x3b265be8d5a9d8b 0x21023dbc7b71601)))) (q (q (q (w 0x2b3445b4841864a 0x51c5764ecb83fe 0x2414452867d0cee 0x3a6c65b4ecd9d96) (w 0x19dc1a58baf1732 0x240265bc3250cfa 0x3b462848ecf95a2 0x3b4e66289f118a9)) (q (w 0x29942cf4ed59202 0x221a76bc5c514cb 0x22944338cb701f6 0x3ac7658ecd120a) (w 0x3312766c5410a5e 0x241c47f89df13e2 0x244466249df886a 0x30444b349118aba))) (q (q (w 0x2e6411c836f07b2 0x19f433b8cb70696 0x100c2284ed9864a 0x2bac25384a10136) (w 0x310c30d89010fc2 0x1b5434485f91da6 0x241c32c86cd0da6 0x13a4235861a8d13)) (q (w 0x10276dc6750da6 0x86405a881b151e 0x3b6c34d8b17182e 0x1bf436a890d0abe) (w 0x3b4c48085cf0136 0x90440489070d12 0x4740a582230472 0x3b2c1a98a9306de))))))) (q (q (q (q (q (q (w 0x22641ed8d090cfa 0x23fc5e94ed3921e 0x10d45048ed70f8a 0xb6c15782a09413) (w 0x173c04d8e4904fe 0x4741b48a091202 0x202419586710cfa 0x13245cd4369865a)) (q (w 0x11ac4ee883b0602 0x2974120861b05ce 0x17e4486836913ea 0x19b436686d30daa) (w 0x216c68481e91da6 0x14c444c8d7507b6 0x3b6448789050cfa 0x297a1b4c5251d96))) (q (q (w 0x1a041b7827b0562 0x224407d887093bb 0xd4c5ef8a811413 0x2ee476d4b9b81d6) (w 0x1b543d382410abe 0x297c45c8c771082 0x86c5cd88bf180a 0x19f433b8acd175e)) (q (w 0x2ee629280eb064a 0xcb436986d10321 0x371c36a82410cda 0x3a0451c8a5d0526) (w 0x36ac68481471b86 0x2414298889907b6 0x2ee44878a330cfa 0x3b2c2928ecd06d2)))) (q (q (q (w 0x3ec43346d181d6 0x2c2c27d4a39910e 0x19dc5ef811d1617 0x1b440758ecb0cfa) (w 0x23fc27b4bb98d6e 0x7a40a3885a9b57 0x47462c8d791132 0x7a4610885a9d03)) (q (w 0x3ac47f818503a2 0x9046124ecd9606 0x105c7408ecd0b8a 0x2aca612c67d1606) (w 0x20ec03381eb16c6 0x24040f68dc702f2 0x1b4461289049567 0x7a46bc4bb99772))) (q (q (w 0x2a044388967184b 0x31041b7811d07b2 0xd2c10d8b990472 0xd4c33e8677159a) (w 0x38c1ff4e81864a 0x904766c55f0cea 0x301452f8bf506de 0x2ebc10d8b9b117e)) (q (w 0x3a0433e8677159a 0x24325cdc0eb064a 0x35e2769c90703ee 0x51c44c8ed983b6) (w 0x28746df4edd823a 0x241c3e285171202 0x3b745498b4f1b9a 0x27f47674edd8cbe))))) (q (q (q (q (w 0x22646e68ecf8f8e 0x19f451b81471dbf 0x371c5b98ab29dc3 0x23fc5d24ab39202) (w 0x3b845598ede974b 0x19f40758edd146e 0x4a45494ab3920a 0x1f144d084fb023a)) (q (w 0x243276fc65f0aa6 0x1a542e585c5174a 0x2e9648289010a02 0x1bf436a8d831219) (w 0x7a476f8ba50b9e 0xd4c4828ab310b6 0x2ee45cd867d121e 0x2ace0758ecb0da2))) (q (q (w 0x3b3a5d2c5e71219 0x78c76e8553146e 0x2acc43d8a33120a 0x1b445dc8b9b0cfa) (w 0x3162368c0eb1d96 0x2e6474f4a338252 0x36e2559c3d71d36 0x14946244b9b9952)) (q (w 0x29bc40f8d069773 0x29fc3d18a690a4a 0x31643df4c4989da 0x50c0a483d9112a) (w 0x8e4620836f023a 0x2b345cc8cb70436 0xc940898d611d96 0x38ba683c6770cfa)))) (q (q (q (w 0x38be4528d8383d2 0x3b2c65b8c5910a6 0x3aa40a74cb79a0e 0x8e41b78ab305ae) (w 0x19dc33e83251732 0x5c6c188069d3f 0x43c1a28e9f10ae 0x5344294ea9822e)) (q (w 0x14bc6934ecf9d4a 0x1eec2288ebf0962 0x9bc13687fd1c66 0x33fc1fe836f0482) (w 0x47433e814d1d36 0x31647678e2f040e 0x34d410b811d064a 0x43c08b8ea9183e))) (q (q (w 0x19dc368811d196e 0x1cda136cd07032a 0x45c1f086650802 0x8fc5ef8ab3021e) (w 0x31e462083730402 0x19f419286b704da 0xda4740426d8cee 0xd1474f426f9d96)) (q (w 0x8e458b4737821e 0x10041ff836f0cea 0x2ace0a68e9b0f7e 0x1bf414086410dad) (w 0x254420185cf08a2 0x32de2ae8e3314ae 0xa04272863b0dad 0x32dc4b785c50dfa)))))) (q (q (q (q (q (w 0x8fc561805514be 0x85c559814f17ea 0xd4c39b8c1f040e 0x43c33b867d064a) (w 0xf6c1324737822e 0x19f439b88e10dea 0x307c10b8c048deb 0x80411f8b990f7e)) (q (w 0x45c37a8c4106e6 0x341c136826f021e 0x9b633e83250da2 0x8e41208a191d99) (w 0xdac7138e9a84df 0x1cde3688b568deb 0x21023e6c7cd0b19 0x19f4137867d0cee))) (q (q (w 0x86c19286770696 0x38cc4a8426f959a 0xa042e285cf12de 0x1541ca8a5f0f5e) (w 0x81c1378bf5047e 0x3b2c566834b175e 0x1efa137c677064a 0xc9408a816b13ba)) (q (w 0x53a0b5c34501ba 0x3740b581190dea 0x1efc10b8a5e82d7 0xdbc0b58797183e) (w 0x5ae06e867d064a 0x1ff451b8b050f75 0x105c74146f58232 0x13f437e82830dae)))) (q (q (q (w 0x1e8c4a889a10b9e 0x21064b784ed160a 0x13f405584190e05 0x1ad4240869f055a) (w 0x268440f819b0d62 0x1e8c534807b0e46 0x774276815f0f5a 0x24c443488891292)) (q (w 0x1c1a381cc490903 0x156435a8c8b055a 0x1f1c40f819b1986 0x1eb44fe8a690e46) (w 0x25b40ee84ed1c62 0x24c4434888912be 0x29bc2ad8cf093bb 0x14943d18edb17de))) (q (q (w 0x3144ee84ed14fe 0xac418b82a1162e 0x173c37e82830daa 0xcc01e88410e06) (w 0x1bd401081151046 0x19f41928353068a 0x88c06e811d0cee 0x5ac1b582410472)) (q (w 0x9b439b86d104de 0x1c0c3cb86f48e07 0x19dc33e816b0482 0x1cdc13780dd023a) (w 0x4620b5c6d104da 0x46606e800d0292 0xa4414e83af1a69 0x1b44137811902d6))))) (q (q (q (q (w 0x46639b826d0cee 0x1c6c2c482cb0519 0x1ac466883930c9e 0x29bc40f83ed032e) (w 0x1e8c534877b0e46 0x77427681af0f5a 0x21c4448881712de 0x12020b5c2a30766)) (q (w 0xa0c0cd85cf0046 0x57c3d680670e46 0x22240ee812909da 0x2d2a137c869114e) (w 0x37c2af86750d36 0x37e33b867d064a 0x2fc43d1869b1a01 0x10043fe84ed0cea))) (q (q (w 0xdcc11f82010cca 0x5ac09188408597 0x10745b0416b90e2 0x29bc40f858b0d6a) (w 0x193c27687a314d2 0x5ac1ed826f1696 0xf414185cb0b9e 0x37c16581150066)) (q (w 0xd141ca82a10562 0xe741118ead06a6 0x19f462083730402 0x37e192867718f2) (w 0x54150839f0f7d 0x1e5c60f82170abe 0x80411f839d01be 0x3ab463c8c4106e6)))) (q (q (q (w 0x19dc13687370232 0x37e19286d10cfa 0x2cfa08cc9df1201 0x7a441d84fb13d6) (w 0x392448283050a5e 0x243448981190b9e 0x26cc16d8e488233 0x29fa08cc1190b8a)) (q (w 0x9b6482816b8a5e 0x3b52137c2e70395 0xc1c72442cb8b9e 0x37e208cc1190b96) (w 0x2c0c48243458b9e 0xd1476b839f91fe 0x202408c82a10432 0x22640a3814d10b6))) (q (q (w 0x47433e88b718b2 0x466195832d0ce2 0x29fa1d7c11d04d9 0x37c36883af06d2) (w 0x2c1448343af823a 0xd1413f89010b8a 0x3a6c08d82190066 0x46444c836f028e)) (q (w 0x47433e88b718b2 0xec6fd411981ba 0x462240c11b0a02 0x4661d780df0da2) (w 0x29fc332c5311209 0x260c1ed86f59132 0x2402381c11d06a6 0x46c582803b068a)))))))) (q (q (q (q (q (q (w 0x29fc3328899028e 0x1202332c0dd023a 0x3742e2869502da 0x120433289068903) (w 0x1b4408c890f0e06 0x4661d780df0cfa 0x19f453f85250d11 0x351c2ac4481823a)) (q (w 0x27f44d087c709fa 0x14040f484ed0f46 0x243c2408695120a 0x444165885b04da) (w 0x20244838033007a 0x8e411f824106d6 0xebc06e81190446 0x37c33e86d1023a))) (q (q (w 0x4660f68aa28067 0xc3475780590501 0xb9457784a70542 0x17144d988250d2a) (w 0xdcc195867106da 0x360c48240598cfa 0x37c368811910b6 0x8641a2839e8233)) (q (w 0xcb474d81191012 0x1641b6867d06e6 0xcc1a989c50d6e 0x36aa08cc0df116e) (w 0x20a442d87b3146e 0x226463585411466 0x1adc02c867d0232 0x22dc0198353138a)))) (q (q (q (w 0x28dc1cf411981be 0x3a5c243890c84db 0xb2e45b8e1505d6 0x46a1a2c66b18d5) (w 0x241c08c82cb04da 0x271445b86b700b2 0xdcc195832d06a6 0xdb41d980df0cfa)) (q (w 0x303c48241198066 0x4a442d8a3711fe 0x267a136c8990dea 0x9b42e289b30d8e) (w 0x271408c890f13ea 0x1b441a9837306da 0x46601980df0cfa 0x3322165c7a51791))) (q (q (w 0x216c0e8839f89fe 0x24142978d831956 0xebe48382cb1202 0xeba165c2cb1201) (w 0x90411180330da2 0x37321d7c0df0232 0x2a4c48285311952 0xb2c48344818cbe)) (q (w 0x7bc17380d08597 0x20ec36980b50136 0xf6c336832d0236 0x14941b484b10992) (w 0x154c2ac88991526 0x13b44fe87c71556 0x241436a81e9121a 0x173c51b899f10b6))))) (q (q (q (q (w 0x243c00a84810596 0x4641118241075e 0x19f445b86d10066 0x2b9444c403381be) (w 0x241476f8aab0a4a 0x233c50e885b03ba 0x7dc36a89070d32 0x193c2f3890d0b96)) (q (w 0x1f1c40f86b10d6a 0x196427689fd14d2 0x21ec5ab890f0cfa 0x19f44fa826c816b) (w 0x88c1654119921e 0x2404582811d0232 0xfb208cc90716ae 0x28b4314864f1276))) (q (q (w 0x334435886b5055a 0x66c4bf85591986 0x268453787c7103e 0x27f4534877b0e46) (w 0x38c427687ad0f46 0x241436a81dd121a 0x173c51b899f10b6 0x19f447e89070232)) (q (w 0x2d443d8b57121e 0xce36880df0066 0xcc0fb8c271219 0x37c3688b57121e) (w 0x2d62e28b188067 0x3b0206fc9d7182d 0x2aa457984ef1cb6 0x4663b1876913fa)))) (q (q (q (w 0x375208dc0a1195d 0x14bc27d8af31056 0x2bcc72c87bc84db 0xab63b1876919ca) (w 0x1ef4672876d1865 0xb2e2f384970b0a 0x33943f28d590f79 0xb2c6d487b10f6a)) (q (w 0xe92156c2ad06c2 0x142a1b4c2a1162e 0x19fc2e386c50c32 0x350424b8542874b) (w 0x1f644d0881d1b52 0x8f41d243af8fa6 0x126c6b88da8874b 0x12063de84970926))) (q (q (w 0x26847088ce51101 0x1dc43b980ff134a 0xe0409788930f02 0x31ea24dc1d5077a) (w 0x1dac1f78d931922 0x38443dc87710e1e 0xef41c0812f09f6 0x11742ac450b83aa)) (q (w 0x4bc1c081e91b52 0xae60f582b888bb 0x3b622a1cda31b51 0x199609b86298a62) (w 0x28b2335c1dd0dc5 0x105c4ac46898462 0x27f455c8b888da3 0x2cc408187c70dd2)))))) (q (q (q (q (q (w 0x36e4650852f1c7a 0x1bd60f183bf1736 0x3312381cd7715a1 0x21c66047378f62) (w 0x20ae2e38d388f4b 0x210608e81d11af1 0x1fc2440c1331ca9 0x17c472248938282)) (q (w 0x111c162869f0d42 0x44c1a38b9911b6 0x172c36a86fc919f 0x244e5ca8c1691ff) (w 0x248a4acc9211642 0x207c4ac8e5f11fe 0x2b443d48a690fb2 0x19dc019891516d2))) (q (q (w 0x25664e48dd491ff 0x251c29789c58d62 0x272647f869d11b6 0x275e2e286191a25) (w 0x234c4eec4b912c9 0x1e1c72049df92ce 0x10244ef8aeb119e 0x19dc1a686671cc2)) (q (w 0xf7436948cf8226 0x228429289df8bf2 0xbec31484fb0c5e 0x15cc0168a2d1a86) (w 0x25fc34f84ed1572 0x2bf428487d70ff6 0x206c40e89a11006 0x252435a855d102a)))) (q (q (q (w 0x234c4eb894f16c2 0xb144678951128e 0x2e6433383190cda 0xfd41a38c2b069a) (w 0x44c73081950066 0xc1414048cf8cee 0x15d432788da93d7 0x2b443d487d91433)) (q (w 0x14c44504a7f8812 0x275c27d8b9906d2 0x103c4a4855b1a86 0x1f5c27584f30ae6) (w 0x305c5a2881b0a12 0x2a8e66687b1032a 0x15ca559c81d0d69 0x2a8c497c64f125e))) (q (q (w 0x19e4469894f16c2 0x85c53f8951128e 0x39844e488cf040e 0x19dc01983f50226) (w 0x4e437a48cf91fe 0x220c4a3826d0266 0x1bd601983f51cbe 0x29a43ec881f1225)) (q (w 0x2b442f389138f52 0x259c33c88d312ca 0x27440549c98812 0x131470082830116) (w 0x8401388e90882 0x1ca415082150562 0x15d4516845f058a 0x1a842f385f10bde))))) (q (q (q (q (w 0x236c223864f0d3e 0xd1c1a683270652 0xcc1fa82511cc2 0x2b443d487d90cee) (w 0x102457587871c82 0x234c188884e94ff 0x1f04121896c9547 0x5d4141827f1546)) (q (w 0x10747008e350dc2 0x9c4748441098a 0x179c2f88729042a 0x15c4203857508be) (w 0x45446d864f0d3e 0xfd41288a7f021a 0x1ea43ec86770066 0x2bac3c38e4115a2))) (q (q (w 0x81c50c47298812 0x2b443d487d90e52 0x1ca633b84091392 0xac42648e530505) (w 0x275c2fc82a113b2 0x15744a485c5091a 0x272635a88151006 0x25fc22f8db50dd1)) (q (w 0xa8c25b87e69433 0x17e4150862d0c5e 0x25242e2848d13ae 0x272434f86a11432) (w 0x13ac08180f3081a 0x268428487fb09da 0x1ad440a881b103a 0x30ac1a68319064e)))) (q (q (w 0x2d844a78e61068e 0x1f9e33b867911a6 0x242a4e4c0eb1785 0x36dc25b82fb05e6) (w 0x2764317890b871a 0x12344eb85f90542 0x10344a4855b0b8a 0x1f5c27584f30ae6)) (q (w 0x1f1c60b881b0a12 0x85c4978ccd0fee 0x272473087e7040e 0x19e4469894f16c2) (w 0x1ca44a88883128e 0xcc1fa88cf0dea 0x37ac8ff0cee 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008535035191302),(3,1603338648525807652),(4,1950089428534181924),(5,1805979735667294212),(9,119860593524869),(10,9408663730893022838934),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,6678158251129471049753),(25,6752269497595817812020),(27,972885831676248197),(34,846840451219166201878174531591),(40,84929621543246900267909127),(44,628947292955189685733907775638),(47,1400681610680401961),(50,26296424225115143793803289),(65,178283314408939000453610389508),(82,127006949040225),(83,17594132340741),(90,140753864810665),(91,2066251526631447494664),(97,113260906135695),(100,67102393548584484380786833),(102,170979897163798),(105,62870636581021727692275848),(109,16321605477540953281576964),(111,24764170353),(114,4685896380919713292313),(118,1148552061573202136),(123,1144046262788169902),(132,163423802254450952530827460612),(140,51676314464630271848058075476910333977),(141,1085478022457639057),(143,983009018435187404163063734297),(146,549496333707616297),(157,465523892145839736004133222075585291001862),(158,3456732573873856003056359062939966033562222596),(159,871608923411475773052359835680),(170,55315034432642562874875929),(171,11274756136),(173,391843407708020756),(175,144128933447761928),(181,572010484828651540),(194,69825498693664),(199,66196437058138960729112723),(200,2676414771986259238377135594900756256647168142),(204,209460723580960),(207,67103537305263849730130062),(209,134155989614775),(212,56630687899689),(213,1328598175166021636),(217,154485142192160),(218,519992549275512371202573369491),(219,62870636590030026458628232),(222,1108020211259728038),(223,22817251353),(224,4685909891718595403798),(225,732891938021731965830582009881),(250,9076622340864785719431),(251,17114734823),(252,140203907670242),(253,846821112538636527652028735510),(254,548888),(264,1387139475112869933),(266,10773132750418941878276),(270,12685050012),(271,94569275629700),(272,98967590576260),(275,508966138500743216),(278,2150190453584585897409895756611588),(282,7261830578286269596025549368918039),(283,10847185470977632165894),(290,22817611796),(292,819750800968704134),(293,4685909891718595403801),(294,1035923583082487942),(295,1035927981531652230),(297,108202919607636516621590565),(300,3416191),(302,2302074),(306,135252682399907),(309,572010484828921881),(310,572010484828921878),(311,594283460661206683532781674650),(312,25502408817),(313,25703735409),(315,3800281511003427307561),(316,126457663250599),(323,8560104494653659848837),(326,1806001728584532012),(330,69826572509239),(333,1396207702229049397),(335,1044931881915711525),(336,102266259734690),(341,1878031834496253997),(342,51839068705442720663123166183353612151857958350670285664482959382),(345,3416137),(346,9445818464106941382829),(348,193520556646417),(349,8744801622820511883400),(350,36890539414285154468593473806165786772),(351,8744747577974843482260),(352,1040433780048076967),(355,13577312602188096593959),(357,11510585530381583088815481682088662143624597004318),(369,93696436884972440863948831),(371,131957436235919),(393,115154353777909426868248617),(398,1387141124581662756),(401,163425616602537183589726994436),(407,127006949040254),(408,1585336894333050960),(411,24093122673),(414,11363446580124630458388),(417,32644834493759068150743108),(418,69824827408415),(419,103366241058964),(423,8188166217),(424,18740416487087378012569622),(427,468428242215534612),(435,257522661221262928768196198422),(436,631406246227570903356657623197),(438,104465886920854),(442,188022327369783),(452,1720444884831887391),(456,124833028297921365044289574),(457,1270082716897075218),(461,855784546461016217),(462,9002871395016837922964),(463,905316444572688534),(464,140753059111093),(465,9076897086833086128283),(466,77077544396104293640642719),(469,304565289076457720656460890156),(470,62126165499945),(471,59323898467256683352228947814538002457),(472,92364748529701),(483,144295676237479092629783422816950273032236),(485,2576128490155799620174094440783916),(487,120897230824728158263427102),(489,9445818464106941358256),(495,38387564223371075929227312),(498,1035925232349929606),(499,884804),(505,80273342496835),(506,1491011),(508,1148550411634589793),(509,887298196832829572),(510,896305396087570564),(511,950348591616016516),(512,124804368744580),(515,1603338648525840457),(521,13423386756),(522,13691822212),(530,2629759),(531,54172044679000361373051270024059551785),(532,54504960150234700186573878032471719942),(535,6235715655576511996049),(536,113263121064070),(537,126457663250566),(541,5903665252851260727429),(543,3449113),(547,884809),(556,12913288357932668919838),(557,981897982156013608),(558,871613161145098342598279880729),(559,15053020595190753755202),(561,923326993851793540),(563,38387896287281850478157894),(564,932334193106534532),(566,1387139475112869929),(567,986377388634980484),(568,549501281107378224),(569,84626873656075871068520467),(574,11437260581316170539046),(576,94294716687189396287155348765429579818983223030169625),(579,572019281995743280),(582,1071984270166999137),(589,311992929976302328555099119641),(596,38552277347015212295478140490153599112),(599,71939277553794800009076881),(604,925769),(613,2150173129678439523142843855552528),(620,72845344589573134576918664),(625,131955422724240),(626,1071984270166769830),(628,14631461010),(632,59380607778836),(633,1603343596999467044),(643,31435871780660139646042134),(644,3449173),(645,70123932960531603381280793),(650,2629913),(651,1860043277261791305),(653,9408830389920510238877),(655,1810588),(657,56629748072468),(660,42540468488705584999613937695572877457),(666,12986944721041146249247),(673,257522661627167863981518143513),(674,886461786031288119343574278176),(683,18777597050402363529304283675741339692),(687,1884387),(711,1616862093402554430),(712,1108019664322625688),(714,1441182670305599513),(715,463918595274211350),(718,1612349146650828841),(720,1040442026922156167),(721,631419243840446821342454792354),(735,3992004913288940323454209287984094064637657118),(745,14093884496543895789647),(750,14905203422929881440260),(751,262463237744567271133242507268),(752,10920940896786646900744),(753,1603338648525545477),(756,119688305221314350359724078),(762,16108069068),(763,267426484172766186153988898852),(771,13503521126143398363182),(772,13503584177088541343790),(773,13503584176538181550119),(781,1080995317645164718),(782,1144046262788145326),(783,1144045712428351662),(787,1396146123605008409),(788,53332152672278),(793,13577312602189103489072),(799,980554900497293905711885549634),(803,1585320400316342304),(810,110921600388884028708667396),(816,1153061707239112815),(817,99135754491495030840434713),(818,53332152868895),(821,252217523729252372),(825,59380608024644),(834,17613609726801645310645872814238875652),(836,17614360255192095367082413535133007911),(839,1153055661200564440),(843,98966247833621),(844,17181769944),(849,123315119627687931564097602),(853,139654822838458),(857,549496335720882217),(864,77682892848727232232439986),(866,9408965504507206557855),(871,11275640973),(872,7969898738139854856261),(876,178283313818643190094904737796),(877,228702177067040),(878,1769950938648330244),(879,2066251526631447511060),(880,135255501242549),(881,252219172996694036),(882,1751958533056086060),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(886,229251932921876),(887,2531436),(888,1769972931565568044),(889,2924612),(890,495230725843178277867717582900),(891,11843318661460032880688),(892,14757656497436332810258),(893,15237262836703147900950),(894,1153055660595724342),(896,3350793),(897,56630687899670),(898,2400525),(899,15089778950056423038980),(900,7969808679346279424133),(901,163424406791147737239764647940),(902,99135754523020228232028167),(905,18740416455553383655456788),(907,3514649),(908,3547417),(910,1040432131183337631),(911,2892061),(912,2891849),(913,3547421),(914,3252517),(915,1441214007326736425),(918,3252519),(919,15089828501747556081668),(920,3350823),(923,1873554075674026006),(924,25502294067),(926,3547433),(927,1085494515534733448),(928,14499618272979467206722),(929,1783483730447679532),(930,14794766178158820032578),(931,1819512527466643500),(932,1842030525603495980),(933,18610368442077862137924355328336510980),(936,14942340130748496445506),(937,229256362475570),(939,819740904289386517),(940,62870636662092569238446216),(943,3547445),(944,1441214007326736429),(946,3449143),(949,3547447),(950,57181181976653),(951,9076883578782177681577),(957,3547457),(958,3252551),(960,2287648484312981094420),(964,436899197472735254),(965,3481929),(966,3514697),(967,231455385731122),(968,237502699683890),(969,175932665479224),(970,80273342496875),(971,103366375415941),(972,756685010740740136),(978,435807186105872349752217182343),(979,1108016912255041711),(981,7416352313389977116820),(983,105015844151461),(985,3449175),(987,67077457485853),(989,900800198816596040),(990,2555846082366163931527589801771038),(991,1143994578694602878),(992,1080944183911415920),(998,14130701413602044723238),(999,80273342496854),(1002,3416421),(1003,3449189),(1004,3481957),(1007,31435871731112847163572232),(1009,3449191),(1010,3481959),(1014,14462814868921438027822),(1015,2793594),(1016,819735405523927094),(1020,279807698323500495343442067494),(1021,3481969),(1022,1035908187637710950),(1025,227057339220018),(1026,684627416702812184),(1027,80273342496864),(1028,810728206269186100),(1029,657604719426961424),(1030,1040435979809554582),(1031,572024229395562527),(1032,15385052969222166454313),(1033,9002826357370625622153),(1035,139650795937950),(1036,11437373169657520209951),(1041,86871620378757),(1042,8560329705973257527465),(1045,8523301078498653831303),(1050,279245718563225617),(1051,15975159621799385645078),(1055,1720444883154165815),(1056,725162559644876887),(1061,14647034586384019038212),(1066,13208440776058034642985),(1071,1612358493171146822),(1072,1080968925809049744),(1078,12617964789823162097671),(1082,202317723410449),(1083,70124339162745081489850500),(1088,17614096576439607548987671326142685190),(1094,65287861030954679141539975),(1097,55011991546214832195797046),(1098,711649014467035166),(1102,70125667467947571225632921),(1103,689133764974657566),(1109,13208422760010325221414),(1112,549492485014355997),(1114,62126165434400),(1116,77380661294713593589498018),(1118,1148553161286230248),(1119,1148555905836744852),(1121,8560262138234951344264),(1123,13134550211471859949609),(1125,126043061030288249131016229),(1129,1148553161286230185),(1130,131405062922374),(1132,9408663734191759048854),(1133,999497),(1135,468418346611146760),(1140,57179973951496),(1146,1540284404713578527),(1157,479148645621257586785589056235220341497885),(1160,32644834516280914578276374),(1161,1535789602588917828),(1167,1010191112170186332089059213378),(1171,139651399532613),(1173,9002826357370692731013),(1177,38386863152497589892866070),(1178,1441205211233714205),(1179,119989097627488584571437060),(1180,6752319063033396625460),(1181,13208337187768711503919),(1183,1914089222240485412),(1185,11437787504121840328726),(1190,130868507621780567406034985),(1196,209465488687159),(1201,11806353090426586865681),(1205,14647012061239258005510),(1209,178284826525543290864759021572),(1211,123615875086332472095555588),(1213,1012738319093439244299231444996),(1214,1540287703718486089),(1215,1540287703919812687),(1216,1098981675319402643),(1217,1103486373450924084),(1218,13023653535211940134920),(1219,84626873593025476285349905),(1220,99517413433477),(1221,1107989974220185750),(1222,846776247090651269),(1223,210015244501054),(1224,1720563082667417679),(1225,7583899684),(1226,2256089372039962970597224355725896382592480075042102370328),(1227,1080973868241920017),(1228,3023205),(1229,232759024105024499357919133704),(1230,12618009843414641926169),(1231,140753864818871),(1232,3383639),(1233,12654934849062871531528),(1234,3383607),(1235,153521491862174761383691993096),(1236,1720444883153903647),(1237,3416445),(1238,3121505),(1239,549498534677430304),(1240,113260906021007),(1241,1071984270166614182),(1242,84628017358724685541613588),(1243,14093884491596093481022),(1244,154487222747158),(1245,154487692648470),(1246,13134550211472195493929),(1247,25502367789),(1248,93694961032856553415680031),(1249,1144019320726470803),(1250,69827176415287),(1251,3383679),(1252,1220716),(1253,1715941285204574270),(1254,8523538463),(1255,56826191963905616159858828),(1256,3121509),(1257,23958863980),(1258,1540278906014588959),(1259,1148544913740521641),(1260,4501514521223411597392),(1261,11363446580124630360089),(1262,16106913865),(1263,77078245480477030532505711),(1264,119307280056392),(1265,119303454654488),(1266,2810197),(1267,3121473),(1268,70125667467947571359654023),(1269,8560077473055895593096),(1270,572017632325910560),(1271,3121461),(1272,2941271),(1273,2941239),(1274,1148518521434792086),(1275,9408879909722450550934),(1276,140751985516713),(1277,1148518522240098454),(1278,3416405),(1279,187473242865696),(1280,436900846740488224),(1281,3514721),(1282,176478126473248),(1283,2629941),(1284,1144000077460652053),(1285,1148518522441425046),(1286,1720444884831944759),(1287,2810177),(1288,105016045437084),(1289,11437373172956122243091),(1290,57429843203460139597349006),(1291,1445686270268571668),(1292,465523892308116344900996872957946088275972),(1293,5866771764703841648776),(1294,977380085454143540),(1295,67101249760377172994998414),(1296,15237289858851003580454),(1297,16576921686),(1298,227055728549938),(1299,3023207),(1300,572004985190219807),(1301,1535758262815981588),(1302,262470492037476332793191841836),(1303,9076622340864785694855),(1304,140753864687799),(1305,69824827088921),(1306,7047444454062500708488),(1307,1108019662241996953),(1308,85772108300309),(1309,1107989974219931795),(1310,1130537659439423656),(1311,25502253115),(1312,1108020210789826710),(1313,6198831172421740118044),(1314,1098981675453816980),(1315,8560262138234951237764),(1316,9076843046387410083975),(1317,3416373),(1318,2793781),(1319,2509009424744045641748),(1320,119307279974472),(1321,2924885),(1322,486445940937883668),(1323,468428241879990292),(1324,436893147877081117),(1325,8781695141206178586793),(1326,855784546259771542),(1327,1148522920622260386),(1328,3137857),(1329,4685864838679354408991),(1330,74357498236005667636035718),(1331,436893148883714068),(1332,3514709),(1333,725165861937872926),(1334,127554691555464),(1335,3383655),(1336,2941285),(1337,1720444883154198590),(1338,905316444773875824),(1339,140198672515126),(1340,8560329678483520290951),(1341,1040442026653720711),(1342,77077212179048040338997390),(1344,9371635123209427206198),(1345,111230030337156604477898832),(1346,89464680084048367610806280),(1347,9445818464106941382860),(1348,3113073),(1349,3113087),(1350,65289410566464070132859025),(1351,3449029),(1352,8523063321),(1353,55314997876959025681563678),(1354,571987942693027878),(1355,11437553313642615029798),(1356,12581147889262586806310),(1357,4685725226541284376608),(1358,69823149572128),(1359,604170054205923431333189435488),(1360,7969754636151019479173),(1362,9371648620259313098802),(1363,86871619936289),(1364,126045569810004671625617474),(1365,1585320400987086873),(1366,210562785665094),(1367,77076400513297743734030366),(1368,3449161),(1369,3473516),(1370,111225344855152483302244369),(1371,3137847),(1372,2785357),(1373,4501478485278627242016),(1374,3456759802610970288277086651833422109386784772),(1375,188572754493520),(1376,3449129),(1377,1107994922022486151),(1378,2891898),(1379,67076719509536),(1380,1387139475247112228),(1381,27985395820),(1382,100617461989524),(1383,1540300898059345990),(1384,2785353),(1385,2809929),(1386,89464347826480609927438374),(1387,193520556703761),(1388,2793801),(1389,465523892044420257625445450637984921804821),(1390,62128917127238),(1391,1153055661200171177),(1392,77077876252823643182514206),(1393,1396149973036736550),(1394,77380661420849020725026975),(1395,4686022487209387999264),(1396,59377386389536),(1397,3416132),(1398,609140250555727159211389534356),(1399,1144046262788087982),(1400,210562987049040),(1401,3514711),(1402,2810167),(1403,950345293483909252),(1404,227055460081734),(1405,74357498236005667501957255),(1406,227055728287799),(1407,3375226),(1408,22817447965),(1409,69825498636358),(1411,89464347826477860678443013),(1412,3375231),(1413,69825297309718),(1414,109409930584151),(1415,140753999036597),(1416,53199193175658590463164552),(1417,59380138115104),(1418,13134410580640951328809),(1419,1148555905367113890),(1420,140753864818919),(1421,28412966746631784064270356),(1422,53332622385172),(1423,436900845062651936),(1424,131953610039350),(1425,3416084),(1426,67076719624224),(1427,3800421132487614472212),(1428,2287648495859531022368),(1429,2287648495859530989588),(1430,1148518522441482390),(1431,1585329197751541792),(1432,572010484829044768),(1433,6715326459403781218327),(1434,26296719373020322945351702),(1435,11437445227251558137903),(1436,208915397484589),(1437,93695551301644764265496583),(1438,73752444805181622010978437),(1440,100067638190105),(1441,30789882683412),(1442,8188166164),(1443,2531348),(1444,103915929829531),(1446,434201),(1447,1040432131183288470),(1448,3448852),(1449,1787965337157812228),(1450,572010484829044756),(1451,1040404),(1452,27716837426),(1453,9445818464107210014801),(1454,9445818464106941120684),(1455,9076901597031260020902),(1456,131954817998920),(1457,109963242938420),(1458,7748194942241286634894017040072748),(1459,1108019664322633881),(1460,109963377156150),(1461,27985395789),(1462,62126165401632),(1463,22818234436),(1464,1098981675453816996),(1465,6641476438213530296372),(1466,1144006670839177256),(1467,1711563578719141924),(1468,2793580),(1469,71939646596761015184359593),(1470,13577312604388730724423),(1471,972865490711117959),(1472,31435650338658765123092488),(1473,30789882757149),(1474,3758530580),(1475,98967321116697),(1477,34156213174255431224524836),(1478,3375124),(1479,7248175124),(1480,1441182669835862033),(1481,100066832883737),(1483,14610298737421724516418),(1484,851279847053607069),(1486,5192928280800834982871931223793817),(1487,9408965512754617630815),(1488,8187912212),(1489,31435650338658765257605152),(1490,131953475821620),(1491,1477242805553799238),(1492,1783483730783207455),(1493,25502253107),(1494,2891884),(1495,1098977826827509908),(1496,15975132598552018321433),(1497,900799097895395409),(1498,1265545583910060064),(1499,2793753),(1500,9408965512751395758175),(1501,3481897),(1502,2433305),(1503,5192928283521803781958850932129951),(1504,1585320401456832537),(1505,884756),(1506,3113011),(1507,2301972),(1509,609136019573621941037767655577),(1510,9408947493956786569375),(1511,7969898751339095335045),(1512,13208337187768711651407),(1513,227054990180374),(1514,9371765743541136334889),(1515,69826572263460),(1516,69822746910752),(1517,9408965508355497320607),(1518,134702926586006),(1519,628947897897714845561744703636),(1520,2287648496959243993120),(1521,140753059258521),(1522,62870636653085369849487502),(1523,1107986125592780823),(1524,7969709598505209872532),(1525,29319919505397767626555414),(1526,63475173286816934754680979),(1528,417812),(1529,1107986125592977431),(1530,104465887043719),(1531,92364748562485),(1532,62870046267194771252543621),(1533,571987942693052454),(1534,140203907678424),(1535,62128917184544),(1536,52896666541324006669254792),(1537,13208765030283403345958),(1538,9408663735841026490518),(1539,69825498693663),(1540,8187715613),(1541,1080973869248733255),(1542,62128917127200),(1543,53332152991775),(1544,139648580722783),(1545,8523620383),(1546,7674552683927042113669),(1547,25502367857),(1548,4501514520123631337520),(1549,8187912260),(1550,9445881518900173889726),(1551,103366375415972),(1552,905316444572688532),(1553,4169401049957945049117),(1554,436900846740119574),(1555,925716),(1556,1220721),(1557,124806717800596),(1558,9408911461862038323366),(1559,99135754491495030840434705),(1560,1040432131183132807),(1562,8855256897381701705751),(1563,62870636594538024132477063),(1564,42540468488705584409124457709483319453),(1565,103915594285212),(1566,9445881521099733065791),(1567,74357424264358147099312296),(1568,1107986125795221654),(1569,1612349146718330918),(1570,1040435979809603759),(1571,1040435979809628310),(1573,131951059410985),(1574,210560637861920),(1575,8191178623676855869590),(1576,229255423000612),(1577,631422264494694302494345109649),(1578,1612345297286537254),(1579,572024228724072470),(1580,69824827088918),(1581,4868293341433909987079714912698504),(1582,6494006103054195196039),(1583,1720444884026662999),(1584,62129387094084),(1585,62126568112160),(1586,7010587001310781128854),(1587,7969817686545936883860),(1588,210015244632126),(1589,210015244443679),(1590,633902378211998707192077582498),(1591,72845455265533977341075596),(1592,6288180879510229744508012237086742),(1593,1148518522240098457),(1594,1148518522441425049),(1595,631424986976139917556459077794),(1596,104465887043734),(1597,11437373169657520111647),(1598,99136086640987943144554504),(1599,14564261913),(1600,479135186863242091029630189647660570525702),(1601,252219172996677640),(1602,508960087965245465),(1603,14647012062339038109700),(1604,108202919607636519910301769),(1605,123314603042287727034376258),(1606,13208364209916567281737),(1607,1585320401255530527),(1609,84628017358724685071810568),(1610,3456759802610970303132669539180322655806996484),(1611,1441214006923960352),(1612,77078245471472032650027186),(1613,1098977826827304997),(1614,210562987048992),(1615,15975132591953740505093),(1617,119688342092277903713206338),(1618,981897982156111924),(1619,11437260579666835742739),(1621,53332622442516),(1622,2066283051829241782292),(1624,97318054699140),(1625,108202698242201285109932073),(1626,13208337187766832390185),(1628,62870636594536924620849285),(1629,11437535302542707580966),(1630,62871559003799854209179781),(1631,8560113501852780404871),(1633,1585329197751574560),(1634,1540287703248609302),(1635,84627500849882925092773910),(1636,7969898756287098986646),(1637,3113067),(1638,229255758544932),(1639,11437373169657520111635),(1640,3113019),(1641,115464222261428487344029743),(1642,2785347),(1643,1711543784019697696),(1644,549496335721177165),(1645,2292182188181057955849465059819566),(1646,2271892346101135253292025345753104),(1647,195720251244580),(1648,93693817303195487094300710),(1649,9408884439712303276198),(1650,3416141),(1651,1711563578719141956),(1652,1711563578450518093),(1653,13208337187768711176199),(1654,22817218565),(1655,10330428905398617710597),(1657,1589822351347335190),(1658,1603340847951962180),(1659,210015244607582),(1660,1612345848115683335),(1661,72846340826363998915141768),(1662,1441221703706804256),(1663,108312969494662),(1665,1441184320109936671),(1666,89464347826477860678475781),(1668,855784545857036423),(1669,119687788577355255106830352),(1670,1720444884026376251),(1671,515044718975996963971539378321),(1672,22817677389),(1673,1148548762434330850),(1674,122608969900183),(1675,194067560792096),(1676,436900844659933216),(1677,1819512527466668073),(1678,119860593524822),(1679,1612345296749518889),(1680,846777347407708328),(1681,716156463525953632),(1682,62129655570468),(1684,227057674731582),(1685,508966138030923808),(1686,54709649410832983379918876),(1687,14631461015),(1688,77078245480477032680317118),(1689,1585320400316006417),(1690,134153036538019),(1691,1130537659036631188),(1693,1080983771162443888),(1694,4685725226541485785110),(1695,13577312604388730732585),(1696,25502253147),(1697,215421516141055859897210675204),(1698,609136625549358428175966994566),(1700,8560262142083443769477),(1701,8560262142083645120710),(1702,633902378359595187678180262094),(1703,1540281106178498585),(1704,7969916788280344584325),(1705,508966138030587921),(1706,14905446627756328017964),(1707,981897982156128310),(1709,252563344724350999821138575364),(1710,9408699767386824523935),(1711,1144006670838726688),(1712,9002857884217955819673),(1713,210564664803378),(1714,5192928280497164641398677627412630),(1715,7969714103204348756103),(1716,7969898762884168753285),(1717,6198822165229935296552),(1718,841831266569043630429059850246),(1719,4169450606599229145105),(1721,2576128491667288936085707345477676),(1722,631416522170802078854182805652),(1724,436900846740176918),(1725,436900844458475549),(1726,10330428899900589785096),(1727,972864940955279495),(1728,13208377720165357969481),(1730,9002826357370625622148),(1731,3416177),(1732,2891889),(1733,4381498180994645698677214113071144),(1734,3691814546196360548097185681571974),(1735,62870636653085369849487496),(1736,140753864892647),(1737,10330568525233336295432),(1738,1585320400987488287),(1739,824256600089026713),(1740,56631157776457),(1741,140753059250328),(1742,572013784035156041),(1743,9113448230482069757992),(1744,12654961887705280823366),(1745,12654934865557425012774),(1746,508960089374793760),(1747,1441221703505272857),(1748,1540278906014588953),(1750,8560329682331811217544),(1751,7969898763983680381063),(1752,10330613560679451508756),(1753,972861642218995745),(1754,1540287703248461831),(1755,193520556818461),(1757,306275564543950868),(1758,1387139475112869917),(1759,7969898756286629200020),(1760,9445881516149314142367),(1761,9445881505702342811801),(1762,1148552061573071049),(1763,6235715653377287422097),(1764,1153055660529352905),(1765,2287648496959042617366),(1766,193520556818463),(1767,11806195461140087308305),(1768,103366241173652),(1769,12618144960201368461385),(1770,210015244501047),(1771,1099005866923573302),(1772,74357498236005667501842567),(1773,252559716987521837668862312452),(1774,119687567288493311217147970),(1775,1720444884228038750),(1776,11274756149),(1777,169328482099220),(1778,1878068121399910453),(1779,1098997069824581801),(1780,262463237744553761983627837444),(1781,170982246203442),(1782,11437553313642615029782),(1783,152464114477142015958780081212700852887598),(1784,1108019664255647913),(1785,17248944255),(1786,1878091758081318962),(1787,604180028581931131156804321428),(1789,8523301078498788278405),(1790,59243416400319521383055493),(1791,1144046262788145329),(1792,128104446951495),(1793,1040435979809603750),(1794,72241878047170969931948228),(1795,900782054391332945),(1796,572016532814282784),(1797,86871083065377),(1798,1099005317168423081),(1799,981897982155882520),(1800,1860038328989442073),(1801,74357719601440899416244374),(1803,9002826357370961207429),(1804,12027736547755672788998),(1805,1540300898059345942),(1806,226503556530224),(1807,28412966773666577981546527),(1808,1585329197751713865),(1809,905320293467455641),(1810,6494015113553259995281),(1812,262470492037476332792856092678),(1813,5152328797761643523430703074508974),(1814,111225344864159682557190192),(1816,436899197472735252),(1818,16576921702),(1819,28412966746644428917776404),(1820,119860593524832),(1821,262470492037476332790507159556),(1823,122113314174697071276531744),(1824,99135754568063921825587268),(1825,8783305930102920443747412010647574),(1827,60754758119759446761586712),(1828,1044931881915957381),(1829,3758530589),(1830,163423802254450953630540414980),(1831,119687567288493311217205314),(1832,1711537186949996580),(1835,6678158251129403940889),(1837,1540278906215915527),(1838,2150187984958800258232302042628102),(1839,1040457),(1840,134152566628500),(1841,93695551328666912121331753),(1842,1720444884228038718),(1843,1603338648861311012),(1844,11806353090426586923033),(1845,594283460661206683532781674646),(1846,725163659088871452),(1847,725163654659670032),(1848,99135754595085519656919108),(1849,9445881521099197178046),(1850,5903665252851260653701),(1851,1540282755446136851),(1852,3813571725788048532609759079953163911384203285),(1853,1603343596730744868),(1854,4381493223491685054086858595696774),(1855,9445881521099197177919),(1858,169878707699760),(1859,1107989974220185766),(1860,69822679785520),(1861,32644834516280915048079428),(1862,9408663735840825065607),(1863,84626873552489231146950663),(1864,8560104494653659881605),(1865,73751338000537200243277977),(1866,707149264137011296),(1867,1085469776657326242),(1868,326710787595978910934708934924408722735250),(1869,860288145685758111),(1870,16322454054790491575328774),(1872,981897982155915292),(1873,549711874266461908909560070291),(1874,6678405983748827086872),(1875,186930399789086),(1877,1040432130579153043),(1878,1040432131384615062),(1880,10847144917140509089798),(1881,6288274916705936020898976387719174),(1882,559608746337332333482026270748),(1883,490279570148915054280358805576),(1884,1040435979809603753),(1885,262463237744585288282276012038),(1886,6235720160275651002503),(1887,824246153117728864),(1888,1842008533156143110),(1889,46246947236024008235532309),(1890,31435871762645741338132488),(1891,824251651481321574),(1892,500914421643819639707609004409288189329412),(1893,100616253898804),(1896,231460620894260),(1897,1148516868543004724),(1899,74357461319985226348544134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c61589d71731 0x1f9e34f8b248e53 0x2e641a348cf8a4e 0x2d4c72748ff8226) (w 0x29fe20a8456925f 0xb544618063049d 0x173c711827f069a 0x19ec33384ff0146)) (q (w 0x29fa551c677146e 0x29fe5238461093a 0x15744af8b311c69 0x190422b840314ae) (w 0x19ec33c84ff0dae 0x37dc0c080eb03a2 0x10cc03180610502 0x86c523841714fe))) (q (q (w 0x19ec34c8aa3040e 0x28dc05184ff0cce 0x19dc01986f50b9e 0x10f429388808c83) (w 0x10744be897f198a 0x1dec40046f59cb6 0x2a8e5348ad09103 0x15742ba8b058fb6)) (q (w 0x1bcc2ba4b3f8812 0x8f4182827c8de7 0x12042828b449697 0x141613589468903) (w 0x248448d84c31d15 0x24545b489191642 0x130c2f3834296d3 0x21bc433855d083a)))) (q (q (q (w 0x1c0c4b6434390d2 0x2e560f48c0c9713 0x2e242f3891112be 0x24462048343025e) (w 0x20543b68afd1459 0x2e6435a8b13058a 0x3ec73083471106 0x1b8c3c4852d01d6)) (q (w 0xe040f48d79116a 0x251c0978b610aba 0x24444318949129e 0x244633b83f516d2) (w 0x140434a85cb0b8a 0x2e6e32086770066 0x323421e85f916b5 0x10746d44b5b883a))) (q (q (w 0x24646e98dd69793 0x2c9c4384bef9246 0x2fbc33c8e5f1c6a 0x102427787a31342) (w 0x14144a84b278cf2 0x172c593891510c6 0xd3407585011222 0x2e6c33386790cf6)) (q (w 0x141632086770066 0x117a488cb3f10d1 0x264c4b64b279d82 0x2e6e488812f0b2e) (w 0x356a41bc653106d 0xd8c6d48bef809e 0x1f743e9876b1342 0x1d8c1af4c33825e))))) (q (q (q (q (w 0x30cc2b9865318a2 0x30ce09780f101fe 0x3b0422f840d0de5 0x107c03689a29893) (w 0x2e641628ddb1cb6 0xd8c1af83190696 0x1bca08cc12f0232 0x1bce204891b0aba)) (q (w 0xe041df811901c9 0x3ec07880ff1112 0x8dc1b2411981d6 0x117c1e587310d76) (w 0x106429c85f10bde 0x396c6d484fb0aee 0x1dac4d089c70fb2 0x1eb43d187a90ca6))) (q (q (w 0x1a7408c84ef14ae 0x244409785971c6a 0x7fc33b83f50de6 0x466204867b040e) (w 0x172c2e28b9b16d1 0xcc12881190d2a 0x140428282070cee 0x36d462441198c82)) (q (w 0x1b8c3c4855d12fe 0xe040f489490f62 0x1a544a785c5199a 0x9b44a8867911a6) (w 0x24544318947025e 0x19dc01983f50232 0x19042808505040e 0x8de33d8df08233)))) (q (q (q (w 0xd9609783810cd5 0x179c0758c9b1865 0x108c11983668797 0xc7c6b18d0c86cf) (w 0x1f0c1d745058d4a 0x1f4c4d084fb12f6 0xd3410384f30936 0x4bc07580f101fe)) (q (w 0x1a744e243af8bce 0xcc42e86a58a5e 0x2142379c64110ce 0xa844ec862f1216) (w 0x12344eb85f91732 0x15cc206864f0ab6 0x206c28487d709d6 0x333435a87c70fee))) (q (q (w 0xd341a58baf040e 0x234c43785e710ae 0xa0a485c6770cf2 0xd1c1588a7b1c8e) (w 0xca44eb82a1042e 0x173c4858671064e 0x23c415490b90ae 0x179c4e4890a9223)) (q (w 0x19dc33c88d310de 0x2e644ef862e9217 0x214417d88530a4a 0x3cc10a862909f6) (w 0x320420787250266 0x13ac55c84f3172e 0x280c4bf8db50d3e 0x200c28487d70ff6)))))) (q (q (q (q (q (w 0x206c40e881f1342 0xc6433686b5102a 0x179c42b834d068e 0x3492392c0eb0aba) (w 0x94439289a3840e 0x234c43785e710ba 0x242c43486770cf2 0x190401983f50232)) (q (w 0x234c43785e71786 0x19dc37988710cf2 0x2c92379c64110ce 0x1c96297869d03d2) (w 0x11243b7490b9232 0x85c150473f8e7e 0x27161a58347064e 0x1cfc11b49d99732))) (q (q (w 0x1d8c4a149df8cf6 0x3b041038aa9069a 0x14f42ae83671892 0x3ac09789330a72) (w 0x2d44ef86d69287 0x28e44ec894312be 0x233435b867701d6 0xe041df81c116ae)) (q (w 0xcc1fa890b025e 0x242e37981190c82 0x36a427d869f0595 0x1dac4d0880306c2) (w 0x126c35a8821102a 0x15742f38381025e 0x36a2165c3af0632 0x15cc20b87d31342)))) (q (q (q (w 0x1864103855b16f6 0xb2c4af872913ae 0x28e44ec828f0532 0x25942f388cd01d6) (w 0x19dc4b3867911a6 0x284182829e8597 0x7943ea884709e6 0x4bc27d8e370f62)) (q (w 0x126c24083af8702 0xd9444388cd1732 0x179c2ae8a55081a 0x1ca618587a48903) (w 0x7440f28369108e 0x142c71b83af114a 0xab21d7c381119a 0x2d145c781d50d3e))) (q (q (w 0x260440383af0dc6 0xd944438481131a 0xe0409789670aba 0xc1442342ad8bce) (w 0x112471b828103ca 0x8f41d28b7b0a4a 0x2e641d383a90c32 0x22921b2c381119a)) (q (w 0x221c4b383650936 0xd9609783810cd6 0x81c2ad85f91715 0x20ac175859f09ca) (w 0x23c1218a7b085a 0xd944c68981100e 0xab44af866b110e 0x25941c085e70596))))) (q (q (q (q (w 0x4bc33c88d30d2a 0x19dc1fa891912ce 0x330c48f42ad8b9e 0x25fc4bd85530597) (w 0x333448d87b10f8e 0xa0c1408207047a 0x3c407f89d9060a 0x22ec1fa80eb0eae)) (q (w 0x35bc41e80a11786 0x1b544908b2103d2 0x173c33b86fd1246 0x464379890b055a) (w 0x1ff21b2c0330c82 0x72c056823b01c2 0x2f406781cd0502 0x212405081ef060a))) (q (q (w 0x25b41ee85e71ade 0x229c44488d313b2 0x39842e7896f1c6a 0xed41b343a78cee) (w 0x17bc7278a2d16a6 0x28621d7c52d0be2 0x2c4c40a876d1342 0x1e241d7855d0d6a)) (q (w 0x177462443af9af2 0xa141dd83670dce 0x3fc078855d075e 0x7a46bc852d0f12) (w 0xecc1e54285825e 0x22b433486710da6 0x1b5c1d289d70c32 0xe0421a867713be)))) (q (q (q (w 0x5921b3c5cf161e 0x268476083af90da 0x208440a8c8b0e32 0x1e241c086b51626) (w 0x223c2f3812f03d2 0xd9c4ec889111a6 0x9441428e35074e 0x3ac73080fb07ea)) (q (w 0x14b429286290cee 0xd9409781e91af2 0x464379890b055a 0x368a142c0330c82) (w 0xd9e4bd84230466 0x14b425b842117d5 0x7a414286e2874f 0x46448582ad0702))) (q (q (w 0xd9409780330c82 0x75c6bc41198de6 0xab62f58cda850b 0xd963f8810f10f9) (w 0x1bd21e5c1411011 0x171448689070986 0x38b448644818b96 0x93c24681f90bf2)) (q (w 0x9fc14182eb05aa 0x241c0fc890c8937 0x241a285cb3f1326 0x126c111824318aa) (w 0x2dcc474449b84fe 0x126a2eec067013a 0x397c487850b040e 0x1e2c24087fb14de))))))) (q (q (q (q (q (q (w 0x2b443d189a10f52 0x177401983f511f6 0x15c2240c11910b6 0x196c2ad88d3174a) (w 0x1ea433c87d90902 0x241472f8ad1121e 0x120608c8b631202 0xabc76b800d0441)) (q (w 0x196c32b827f0502 0x142e08c89048937 0x1c644d087c708b9 0x2b443d687a313fa) (w 0xcc47d84810a16 0x2c9222ec1191202 0x1a7408e818103a2 0xa02240c52f04da))) (q (q (w 0x34031850b90ee 0x115c229849d0866 0x241c2ae86730806 0x244c27545dd8b9e) (w 0x81c66646418bce 0xcbc316827f0fee 0x100c22b84530962 0x177424685f90c82)) (q (w 0x243c36a890d0bce 0x28dc32d85cf0d32 0x2414240890f0cf2 0xcc47d8a1d0146) (w 0xcbe22e84350232 0x335c6da83b31929 0x207c48386590d9a 0x1b543bd876b1342)))) (q (q (q (w 0x1e8c53481f711a6 0x1904275890d0f5a 0x9b4487867907ea 0x1b8c07f8d790a4a) (w 0x23ec09781e90702 0xcbc42d89050066 0x15741b3445d8232 0x1c443d883ae86cf)) (q (w 0x241c0fb890d1b0e 0x393c22f8b5306ce 0x3c407f845d081a 0x1e246bc86e30a5a) (w 0x243c1fa81e90702 0x216c097890504da 0x46401988fb065e 0x46629882848067))) (q (q (w 0x9b631a84950c5d 0xa1656889e51cb5 0x29a4327881f0d59 0x17bc20684eb0ce6) (w 0xd9e01484ee865f 0x2ed40b2445d82c6 0x12563c584428903 0x47409489fb1159)) (q (w 0x2d6c2f286728bbb 0x1e8c53784090aba 0x19ae56887a90f16 0x19ca379c67912cd) (w 0x13fc4fc46f58812 0x1e9633c88d28edb 0x165c3d889fd1195 0x20ae2ae8409198a))))) (q (q (q (q (w 0x1d4c27783350ae9 0x375219ac9fd0faa 0x15d629e8419155a 0x2c0243bc3c319a5) (w 0x41c76448cb96f2 0x13f42ae804f01ea 0x200c3fd83610676 0x20743b5875f1342)) (q (w 0x179c60b8821102a 0x2df41e348d38636 0x84427e84fb0776 0x193c63043c786be) (w 0xf1a485c4b911a6 0x1dac3af89a10ff6 0xc6c4108815103a 0x1a7c485840d0d6a))) (q (q (w 0xf1e2f384b911a6 0x114c22b849d0865 0x242e120805891a7 0x242e485865f169d) (w 0x81c2018cbf11a5 0x157405184f30ae2 0x247e4108a8a9227 0x58a4a1c2411dad)) (q (w 0x3a6c63249d78e22 0x224e0a2889293bf 0x27960a281410f7d 0xc3c38e4108bd) (w 0x236c1428aeb0d3e 0x1ad2142c32f0812 0x26ac57583390ade 0x295618d83791496)))) (q (q (q (w 0x1e84554c1eb0999 0x149c00185530aa2 0x3d450c8db512fe 0x125c5f747a1820e) (w 0x2cfe27e84fb06c2 0x393c27b8e190aa1 0x2dce62c88a496d3 0x2c2c4574b7992ce)) (q (w 0x2de65bc8c110c52 0xbac3b18df50505 0xefc04b8d3d06be 0x259c40383790636) (w 0x397c4914b7b9232 0xde41428b849717 0x2c2a5c5cb8b1737 0x3d459f4b0b8a5e))) (q (q (w 0x1ec43e38b850f42 0x841bc831b0ec6 0x1efc491832f14aa 0x5045bd8b8b1616) (w 0x1b545bc8147028a 0x7f401986210b96 0x2ee25bdc11d02a6 0xfb427d862f0766)) (q (w 0x1f543bd89a10fee 0x257a5d2c7dd0fa6 0x1b1c70149139226 0x2e9448982411a26) (w 0x7440f988470602 0x308432c865b0cbe 0x251c4f185cf146e 0x221c33c81530972)))))) (q (q (q (q (q (w 0x44401985e71196 0x25942f388cb110e 0x7ea489c033100e 0x20542e784ff1342) (w 0x25c35a84031142 0x22542f386410972 0x50c4898629115a 0x2dec08e81470292)) (q (w 0x25941bc83c683f7 0x1eac4a743c79232 0x2e1444780eb050a 0x24841bc831b1706) (w 0x54c0fe8033115a 0x24543d5887c9227 0xde418d8b3e974b 0x2ed45d2889a976b))) (q (q (w 0x3ac07a8b530846 0x13f427d84ed1c9e 0x206c3b589a10a12 0x1ad42078821102a) (w 0x179c25c86411196 0x54c0fe832f1226 0x4745d2c0330c52 0x1b5c0fd83c71773)) (q (w 0x7f4019811d16f6 0x3b0c5ab41fb82a6 0x257c41589470146 0x23344b3890b0d3a) (w 0xa7a415cb79035e 0x2fc45a3833f1d2e 0x5fc5ee80eb07a2 0x254427f80a3146e)))) (q (q (q (w 0x2384485896f0e06 0x19f42e5882b1616 0x28bc74a429f96f2 0x28c51b817f0cbe) (w 0x13b2415c94713c6 0x251c28480a31d86 0x2a2c46d89cd1036 0x2de601989670d3a)) (q (w 0x28b464482cf18a9 0x1f844858e4112de 0x2bac2f888e10f0e 0x193c34e869f0d42) (w 0xcbc46d8409088e 0x206c74e8b5096f7 0x2c0c6098a8b009a 0x105c1118a9896a3))) (q (q (w 0x3ac461837309da 0x28dc0bf865f0aba 0x2dec4a884ff0146 0x25bc33e815303fa) (w 0x2de45a888e11216 0x54c0198353053e 0x1594357429f8b96 0x292c4d587530672)) (q (w 0x28c46d89468acb 0x2a5c17582230502 0x15943b9876307d2 0xde418d869d077e) (w 0x2e122b2c91912ce 0x28c1bc817f01d6 0x2a5e4a8892309fe 0x2c2c545895916a1))))) (q (q (q (q (w 0xcc5c58a970a5e 0xa7c2b2815303fa 0x7ec01986d70b96 0xdb436389b2853f) (w 0x20aa4acc241169e 0x232c44384b902a6 0x19e401989650bce 0x27dc5c4482b8daa)) (q (w 0x6024d9c4b9115a 0x232c13a888303da 0x1a344508b6113ea 0x28da13ac6d50b9e) (w 0x22b44a789fb0cbe 0x1eac4a449f78cf2 0x3ac2118eb5114e 0x13b420b85270276))) (q (q (w 0x268428484fd09f6 0x232c35a88151036 0x25642af89f70bce 0xcc31489b304ea) (w 0xcbc1a986d502a6 0x8d44b6413b9056 0x26ce12885c51c02 0x25644b68c0b0469)) (q (w 0x390422f87311366 0x193c34f87870fc2 0x102446d864115d6 0xd4c36a8251086a) (w 0x26b46e64731865e 0x2d844d9c5310d6a 0x9d636a85cf04ea 0x5fc50084171185)))) (q (q (q (w 0x13fc051853103b6 0x37324fbc94f13ee 0x35d44444a978a62 0x13dc2928cf9114e) (w 0x3d454b870b009a 0x142450184ed01d6 0x206c40f89a114de 0x232c35a840f102a)) (q (w 0x25644fb85e70c82 0xcc09d873104ea 0xd4c36a815303fa 0x278c664413b9056) (w 0x2e0c73684b9128e 0xf1c1bc831b026e 0x7f4019891912ca 0x1994489427582a6))) (q (q (w 0x102422386411642 0x1c2e0f58d6e878f 0x1cc67538dc71085 0x1c2c39884ff1b7d) (w 0x206c28484ed01d6 0xf1c48985e70d6a 0x2a5c5908bac878f 0xf1e5d283c7026e)) (q (w 0x9d2398cd170ab1 0xa7c36a813b078e 0x2d34433413b83f6 0x21a20fdc13b0066) (w 0x13b44ca85271cf2 0x14243fd84fd09f6 0x205440d881d1342 0x12e435a840310c6)))))))) (q (q (q (q (q (q (q (w 0x53443785e70c82 0x18a443888530daa 0xcc5a6811d1616 0x2c2a13ac353065e) (w 0x81c279429f96a2 0x256414188691057 0x173c3eb80a10616 0x1c2c431881b105e)) (q (w 0x21bc2f384470d6a 0xa7c43886d5002a 0x2d3442b835304ea 0x322c31f42758066) (w 0x2ed409c800316a6 0x159c401869f1432 0x208440a875f0672 0x21bc2f386410d6a))) (q (q (w 0xa1441f88710daa 0x1f1c41380f5020e 0x29545c287630f62 0x9d442e83790636) (w 0xcbc0198b4d03fa 0xff209dc13b03f6 0x17144ac41fb9586 0x33ac6ca8e9c84eb)) (q (w 0x29bc3e584ef09fa 0x1e143c589fd1342 0x130c20e8ba70f0e 0x2e0a142c55d0812) (w 0x162a2b3c31b06f2 0xb54127463f89ea 0x244e141827f1197 0x3d45da8d870ec5)))) (q (q (q (w 0x25661bc8b85020e 0x1902377c6ef1b79 0x2afc4be46418812 0x188c5a249958986) (w 0x1f1c2a8869d18be 0x13b43d189fd138e 0x27de3278da08c47 0x1562311c52f0c45)) (q (w 0x2afe0f38a998992 0x27f45798adb09d5 0x1d8c3b4853f0a76 0x56c1de89c11c3e) (w 0x1dfc5b4415b86f2 0x14ee09c86dd16a6 0x1ec43e387a1176a 0x3d452a832f0ec6))) (q (q (w 0x1dfe1bc8b85020e 0x14c43d0cd891b99 0x541478d649383 0x193626a864c802b) (w 0xee41e182f91ae5 0xbe63c086df1636 0x5821dcc67d1285 0x4bc37146df83aa)) (q (w 0x250e20b84508f03 0x20664ea8af51031 0x9041dc8a490935 0x171405a865b0cfa) (w 0x126e2fd8c8c816b 0x275672f866b12dd 0x229c57587c7152d 0x2754639866b12be))))) (q (q (q (q (w 0x10d42048d9b016a 0x197c2e580330666 0x35b2335c13b15be 0x1f1c210869f13fa) (w 0x2a5c09a8a01164a 0x14c40ed89d58c52 0xa7c4a88c731142 0xccc6cd80b51292)) (q (w 0x197c2e581fd06a6 0x27c46214a4995be 0x14942fc822309f6 0x1b34365836f023a) (w 0x197c32c83db13f6 0x2a9c29889d493e3 0x7dc43489f110a6 0x29243b6829f10e2))) (q (q (w 0xd4c33589e3065e 0x2b7c01981fd0cfa 0x19ae09d85cb0d32 0x257c4b283370935) (w 0xa144b7449b853e 0x126e24d896712f2 0x25924eac64112d9 0x14c44564a498c82)) (q (w 0x29241428d9915b7 0x1c0c08e8a77002a 0x126c4ea83530066 0xd4c01984090686) (w 0x51c52e8d64802b 0xa7c450895107b6 0x253c4a388631382 0xcc19980b5002a)))) (q (q (q (w 0x5633583530276 0x27c41b7824110d1 0xa7c429887107b6 0x278c437865f1382) (w 0x173c4fc876d133e 0x4ec0198015086a 0x56335867d06a6 0x5600a8b4d0065)) (q (w 0x116419a8a6f0b7d 0x110476287870f0a 0xc76187c300ce 0x47472f81391b76) (w 0xde418d815b0aba 0x257c2048703083a 0xfd443389471232 0x172c5ad415b8066))) (q (q (w 0x1f845cd89211236 0x111c57585e50f0e 0xfd409d84090c82 0x2ee41e342858066) (w 0x2454431877f0c42 0xcc0ad8285053f 0x289440a415b87ea 0x3d408386b51432)) (q (w 0xcbc5c285e70f62 0xc6c3bf8a550aba 0x219c42e886906f2 0x4ec0ad84350eda) (w 0x27720adc03307ea 0x219c4a3856503ee 0x2482142c5c50066 0x19045c58b9b03ee)))))) (q (q (q (q (q (w 0xa1414f803307ea 0x2562142c3f50066 0x1f1c07a81070a76 0x29541978b850f62) (w 0x219c42e83790efe 0x15e414284350eda 0xcc1fa813b02b6 0x5600a8033169a)) (q (w 0x4ee48d81f71245 0x9f20adc72d1c9d 0x3b5a142c1ff0402 0x1124140429f8cf6) (w 0x38ea197c241104a 0xfba19ac4230842 0xfa21a1c1eb0602 0xc1415043c78dee))) (q (q (w 0x108c59a44418616 0xde46f644598466 0xc0455a449b8636 0x15961da8d548a77) (w 0x107423389f709ed 0x4a436f44678bf6 0x190608288908b7f 0x2cd222cc13908b1)) (q (w 0x2cd2335c229083e 0x1c842a846df882e 0x1dfe2628c2e8def 0x35121c8c9a50721) (w 0x79c4c347c391aa 0x2356170836c83cf 0x256642c84ff11d5 0x29b24c3c0991ce9)))) (q (q (q (w 0x27c646289d58146 0x1eea4fbc6190b35 0x286600e80130032 0x19fc15082c113ed) (w 0x19fe18487588583 0x221a3acc6831c25 0xf546ae49f783ba 0x34416c8314944b)) (q (w 0x3a6c40642d981b2 0x20360a38180862b 0x11639a87b10089 0x2640468bed0f7d) (w 0x213a524c1ed02f6 0x295608e81eb151a 0x59252ec54708b5 0x24e40c04a6d80d6))) (q (q (w 0x2da49cc1f3179e 0xe6a05bc07f03ba 0x2b7e74d82a10656 0x155a4ccc9991a7d) (w 0x39ac5ed45578bfa 0xce257ac3db028e 0x3a141a04b0b8412 0x39c28c84e89637)) (q (w 0x13a63fd8d3e81cf 0x224a28cc1390cd5 0x16ac463466b828e 0x4260fe81089127) (w 0x31da463c37917f5 0x16dc4de4b518d02 0x1b660fe86d8937b 0x393213bc37b04ed))))) (q (q (q (q (w 0xfdc6ad4b5b83fa 0xda65cc836896d3 0x27625bcc1011d39 0x34d44e249d99cc2) (w 0x2bb67308aec938b 0xcba5bdc3f71cb9 0x1754156432f8b8e 0xcd61fb8334855b)) (q (w 0x2f7a2abc5d70aad 0x7b415e45c79cc2 0x1961be8064857b 0x38fa072c38101c9) (w 0x147594b8b86fe 0x119e2d684669737 0xc4a1e4c3c90a09 0x33dc5b243138b5e))) (q (q (w 0xdd61ba8b3e8a0b 0xeb259fc5a91919 0xdec7314b65870a 0x1ca60f78728974b) (w 0x4625d3c10b1d45 0x1fc64941198252 0x2ed60f98182975b 0x59a5dcc3250735)) (q (w 0x5f25efc1e500f6 0x29ac0a38daf1d2a 0xecc58d4a6b914a 0xe7c0a28e949637) (w 0x2da21cfc1ed0f56 0x12ba300c6010bf6 0x582257c5490c2e 0x6340e4461783ba)))) (q (q (q (w 0x78c0f4885097db 0x150c3298b3497df 0x7942404543825e 0x28141a1448180f2) (w 0xfba502c1eb0992 0xef409b84fb141e 0x5ea507c53103b6 0x3ec43c4b358122)) (q (w 0x2adc1b14bfb90b2 0x30be320890e956f 0xeba619c12918ad 0x1dd4624c9a1087e) (w 0xbcc3a44c578ee2 0xecc35f4c6585f6 0x139433885f906ee 0x13ec20b811d0b3e))) (q (q (w 0x1a0c4d089c7159e 0x5343df43778a5e 0x23843068c2c8d7f 0xb02616c201040a) (w 0x297c70186710656 0x5141e54c778482 0x16fc09489ba8797 0x55c1c5885a8b7f)) (q (w 0xbb451649bb9bc2 0x80c10083729903 0x126624c8b68991b 0xc563418c8d0629) (w 0x162648c5c5133d 0x9042bc82751d8e 0xee4030882480b3 0xa341e743b98b8a))))))) (q (q (q (q (q (q (w 0xf3e16b82a0851b 0x1ec26384950e29 0xff4412407b97be 0x8646d644958802) (w 0x5340a584951d36 0x324e4d084fa97bf 0x1d0c373872d1735 0x325612083768e5b)) (q (w 0x1245b445c18b82 0x29b60968a6c9937 0x1662e28059133d 0x6ce17f81b302c9) (w 0x32862db85b5129d 0x198a104c20904bd 0x14b464d425f8b72 0x2cca331c4fb09fa))) (q (q (w 0x11942a64b33825e 0x50c755454d88c2 0x218640b88609937 0x11b2068c0b901a1) (w 0xc6c2364ca99d0a 0x16fe07c85be995f 0x55a47ac9a111e9 0x7e44684cb786f6)) (q (w 0x8ac62a4cc1840a 0x13e45f38c549993 0x2f9e20e89a114de 0x150a669c31f1bd1) (w 0x198266dc22b083a 0xc4414046618766 0x336e2d88cda99e3 0x21a267bc52509f1)))) (q (q (q (w 0xfba67cc88903be 0x34061dd82ed85da 0xf361e681371265 0x712176c3c305d9) (w 0xfdc27b41c5872e 0xfac17d8564872f 0x2140bc43f787e2 0xbbc17b8a2c9267)) (q (w 0xe5c73b897685df 0xe5e570890c85ef 0x181e35c82d30c0d 0x13dc27d804d16f5) (w 0x135c268845a92ef 0x341e12384e495c3 0x1eea686c3db11c9 0x2abc4804d178122))) (q (q (w 0x349e3a883f69a4b 0x7fc1008e251015 0x34d600d8011002e 0x25a249bc133126d) (w 0x2a0a69cc5d7167e 0x1fb2541c5d50bae 0x2cfc62a8741059e 0x3bc37442cf9a72)) (q (w 0x52c35f47ed81fa 0x9c01485768d7f 0x1b9c49b8b3a804f 0xa61da85650e86) (w 0x15de22782231805 0x4a0d5c1ab0469 0x2f4a69cc4cf09aa 0x322269ec12d0846))))) (q (q (q (q (w 0x17ec53789c7136e 0x2f264d08bc8936f 0x322633386711a89 0x351e12086831d0d) (w 0x26662d5899909e5 0x20c60f181eb1061 0x78c1f88a0708d9 0xdfc1c5885c940f)) (q (w 0xefc4724d5582ae 0x204436d4d5991f2 0xf362a083cc8db7 0x4e46ed82130671) (w 0x1d7c5718a1306be 0x84e1bc831b0ed6 0x23fc1828b1104f5 0x7cc00880ad0436))) (q (q (w 0x144c28e4a13813a 0x25c42618a829ab7 0x9d452086fc9507 0xc213ac2410b8a) (w 0x16dc1ab46fd8716 0x274c66f4357841a 0x274e2ed85d5041a 0x1662518c6771461)) (q (w 0x179c7044a418b86 0x358e0ef8b249abb 0x11b2342c2250d09 0x247a6b2c31b0ebe) (w 0x172c5fe4d6d8ebe 0x179c2da862e97fb 0x183c56184309adf 0x302561c59b0b3e)))) (q (q (q (w 0x72450a84ab00a6 0x293412240c182e2 0x6f632b81bc8957 0x33d250ac7d519e9) (w 0x19f45a04a4d8812 0x3fc1b381669ae3 0x1f1c4fe87d10e32 0x35d62d68e7086cf)) (q (w 0x960b2802502c1 0x150e11984230a85 0x10fc65380250dd1 0x35de3b88775134a) (w 0x59469980471c75 0x329c1b1852d004a 0x2694708843f1406 0xfac3b887750ef2))) (q (q (w 0x362699c12f0f12 0x15ca6c1c4db061e 0x20a43ea87e304a6 0x377c2fd83df104e) (w 0x2402129c5e70aba 0x202a1efc83b013e 0x27c04c88330282 0x210c0a08d168fc7)) (q (w 0x5f45bf87e31142 0xbcc66e47e38306 0x1a742384d1785e2 0x51c6234471877e) (w 0x119e2978466988f 0x36260e98531163d 0x2d20a7c0dd029d 0x68a05ac5c50742)))))) (q (q (q (q (q (w 0x7945c84d9b8b96 0x4740758aec9b43 0x36b26d1c16502ce 0xc3474d4dab8b8a) (w 0x120c7154daf9c92 0x25c24a4db988c2 0x326c120827f197e 0x1c3c4d08cc4997f)) (q (w 0x36ee1c380f90c2e 0x1a0c48586b704e9 0xc6c6b6846c84eb 0x374e2e582849b7f) (w 0x3a4a5f1c5c917c5 0x7fc10182910cee 0x1b545f14dd5853a 0x244c04e83169bd3))) (q (q (w 0x7fc00b829104fa 0x34d26f8c2970402 0x237269ac2eb0602 0x27cc6644df596ca) (w 0x145c70e49f3974a 0x374c46682eb0a5e 0xefc1bc89f31166 0x323433583e08a2f)) (q (w 0x6c3f8867d04ca 0xa7414b80170022 0x27c46df879887c3 0xde400b80110036) (w 0x145c4f9c8c50b92 0x202446488e107c2 0x6c00880171baa 0x540d487988a2f)))) (q (q (q (w 0x235c6f487bb0b52 0x145c00d8011002e 0x10d44f945179192 0x167c2cd860f0862) (w 0x19ec2de88e107c2 0x80428b88d11982 0x5c6ea8809040a 0xf8228bc01b0022)) (q (w 0x145c46e86b7052a 0x202428b8df487c3 0x4400d88571baa 0xd6c27e460f802e) (w 0x10744d08a6f18aa 0x18bc34f855686b7 0x1fd43578211080e 0xd6c40a87550fa6))) (q (q (w 0x237446083b50bce 0xd6e2ae83790636 0x8443578a3f0755 0x26ac25e84b5166e) (w 0x1dcc1e389a51496 0x23041f485e70ee2 0xd6c1bc831b11ae 0x37c42d285cf0f76)) (q (w 0xd4c30788b31a6a 0x23746ea88091192 0x6c42b85790a2e 0x2faa1adc011002e) (w 0x27c21d5c41d0986 0x23145b288b30b9e 0x23340ed85310756 0x31cc6468895023a))))) (q (q (q (q (w 0x1efc33c835b0fe2 0x2024464820307c2 0x6c00880171baa 0x80e42b851711ba) (w 0x5c14f85c513a9 0x1e621adc2050402 0x80c468835b1bea 0x215c6ea88090a2e)) (q (w 0x80e00b80110036 0x814100801714c9 0x2f4420d843c840b 0x3d4083813c86b7) (w 0x3d44b5413d8636 0xf865ca82028757 0x13aa25ac1010489 0x28418b44bd880a))) (q (q (w 0x24fa142c27f050a 0xa4414245178c9e 0x173c14b820103fe 0x23145b681ff9166) (w 0x8060f4862107c2 0x80c100838b03fd 0x7fe31083e1118a 0x80618081e507e1)) (q (w 0x372a0ffc1ff1199 0x1b466942858636 0x5940128ca706be 0x1b9a148c43f0eca) (w 0x18721f0c0f101fe 0x16662cf859905c2 0x692307c5c31a89 0x145c3d447658162)))) (q (q (q (w 0x138228bc4ed168a 0x215e22684530142 0x13fc460cb4d1009 0x11a4231846f1432) (w 0x173c42b48c583fe 0x18845b28799118a 0x11bc50c83fd07f6 0x23160ff846308d2)) (q (w 0xff41fd862110ad 0x11a42378a190b9e 0x3a82468c1ff08c6 0x1b8c07580fb13b2) (w 0x4bc11e81e90702 0x3adc33d87f10b3e 0x201401985a70ffa 0x19dc46884ff1c72))) (q (q (w 0xff43ca84010b9e 0x11a42378a191a3a 0x231440481ff08c6 0x235e627824c91a3) (w 0x167a49fc3251931 0x88c11587fd0b86 0x10342ab496b8802 0x1f942b8820b0b3a)) (q (w 0x1d8c3b387d518a2 0xa24eac5e707e6 0xeec2fb820b041e 0x1e54667835d05fe) (w 0x1e644b58d1d07e6 0xd4c33c860f0ffa 0x11a42378a1911a2 0x10040ff83fd08c6))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c35089d506fe 0x1e642f386510c9e 0xd4c33c860f0ffa 0x11a42378a1911a2) (w 0x10040ff83fd08c6 0x1b9c57e87468053 0x82c107837f199e 0x17fc2c585730846)) (q (w 0xc4c3b58a6f0fae 0x305c41088151036 0x183c3fe80290aba 0xfcc3ca867912d6) (w 0x179c468879907fa 0x34741a984011432 0x7fc237846308d2 0x1ff433d860e8053))) (q (q (w 0x305c40a8a6f10aa 0xd4c01487bf0d3a 0x2864468879907fa 0x7fc231846908de) (w 0x1b0458c40298802 0x2d12189ca410b86 0x13cc1038acd01d6 0x28f435583130ffa)) (q (w 0x1a6c60b881b0fae 0x1fc433e83250cea 0xff420085e70052 0x11a42378a1907fe) (w 0x231440481ff08c6 0x2314404867711a2 0xa646887990b6a 0x2edc12243138b66)))) (q (q (q (w 0x179c1a743ff975a 0x193c33944638052 0xc4c2f3840908c6 0x195c0fa43138052) (w 0x76453141f58cbe 0x13ac56c8d7488c7 0x11be32786f488d3 0x183e68d856507dd)) (q (w 0x1f3a339c46f0d59 0x3a32355c10d022a 0x5243e746c18292 0x2143e746f58286) (w 0x182462148558122 0x157449d8544918b 0x34604480d08a8b 0x234635a89e7192d))) (q (q (w 0x10ac6a5496b83ba 0x2fc419f49d58b86 0x2f1423649e7968e 0x2e424f8ca4b1356) (w 0x26ac72849f383d6 0x56c73b4a199496 0x21c53c415b9736 0x28f635f8372810f)) (q (w 0x266e29684191335 0x17de115855d0bed 0x298e29684b317d5 0x1d7c40e87390671) (w 0x179c27987dd0fb2 0x37407081a494cb 0x64e289819281c3 0x109a53cc49716f5))))) (q (q (q (q (w 0x109e27d84fd0c66 0x1d340968e8f0605 0xb243a386f10dce 0x2e9a378c3f107d6) (w 0x2d240d6474d83da 0x7841f84ad9834e 0x1ede32887b69693 0x34625c8c1d91b9d)) (q (w 0x346c0f4838b1c9e 0x26ac668890907c2 0x27f427680f116a6 0x240c5368ce511fa) (w 0x2e561c581e919de 0x19325cdc7d10e32 0x2e6c3e345f38be6 0x118423585208c9b))) (q (q (w 0x2e9629781848a43 0x216a5d3c0a11075 0x2eb60f581e907be 0x27525d3cba708ad) (w 0x29042cc84610942 0x127c2428ca48b33 0xe6c44c450d8a1a 0x1af463588fb0766)) (q (w 0x241a506c69d141a 0x163c2ce4a418352 0x21d44408b908b1f 0x2f1603e88e89723) (w 0x172448381a91201 0x170c7684beb8b7a 0x94c60b89071036 0x238c34e8beb121a)))) (q (q (q (w 0x94e2d289090066 0x217a231c2fd08c5 0x32ec2c7485f866e 0x16743f4876b0456) (w 0x1a3c32d81f88b1f 0x11bc12d8c1897e3 0x179c26185b91326 0x306649b8e4e84b7)) (q (w 0x313e2f385a719e9 0x1232562cac50aa1 0x205260ec679183a 0xe8a64cc8211c86) (w 0xc7c34240e781ce 0x16cc2d48ed28747 0x290265dc9090066 0x11bc1a74a4183ee))) (q (q (w 0x123432d869488df 0x170c34c4cc98cf6 0x3136626898e99a7 0x34d603a806d16a5) (w 0x13ec017804d16b5 0x13b427584f716b7 0x1f1c3e289fd1342 0x1b4a6dfc52f0aa2)) (q (w 0xf6c47d426f84de 0x373e094812f1132 0x3532178c2f10e91 0x1b2431b84dd0b86) (w 0x11ac28886990cf2 0x34ca31bc50d090a 0x32ec4714d3383d2 0x13744818a411977)))))) (q (q (q (q (q (w 0x374e2428a1d09fe 0x23ec5a0812f18e1 0x1ab408c889907b6 0x242401984eb0ad2) (w 0x26ac5cd88e31206 0x1f443e3876b13fa 0x374c42d81e90ab2 0x12c433c86cd0c6e)) (q (w 0x144423589050a1a 0x2e6e1df86ba8c6f 0x73c06589b106d9 0xecc70d811d0392) (w 0x22644d089c7131e 0x39440787c511f6 0x7a4481852f0aaa 0x11ac482850d0962))) (q (q (w 0x18dc487869d0a26 0x197c1298690901f 0x216c2978a0d0cce 0x14bc2aa87c5138e) (w 0x36fc48142539206 0x243c407825303c6 0x94e48284b10c6e 0x19f4487883f11f5)) (q (w 0x94c28e46378cf2 0xabc63b4253890a 0x36b44878281101f 0x325645b8c950482) (w 0x25fc4bd8ce508bd 0xbc0788c95120e 0x140c27584ed11c6 0x31fc225851d0c9a)))) (q (q (q (w 0x121448488fd0d1a 0x1f1c4fe88fb04a6 0x12c42ac87c51342 0x10ca225c90503d2) (w 0xf6c0a688571d72 0x243c54988990daa 0x100c356869d0232 0x5423584eb0ad2)) (q (w 0x173c0d1851d0cbe 0x25fc516464d9212 0x140c67285ab0a8a 0x23f428e8cd119ae) (w 0x34fa42bc9ab1212 0x18f44868a938bce 0x18f612984b10b4a 0x238c0a989bb10ad))) (q (q (w 0x112c4fe89ab0c9a 0x1dec3e289a114de 0x12c42ac87c70fa2 0x121448288fb03d2) (w 0x26c40e7485784a6 0xddc08e83b31132 0x258c289869d0712 0x20ec652890f03ce)) (q (w 0x143426d84cf07f2 0x1f4438c877b090a 0x1fec31e87c5138e 0x7a425885590f96) (w 0x16d454941e7920a 0x215c48381e7121a 0x121432688e31376 0x27f40a988fb04a6))))) (q (q (q (q (w 0x1f2c3fd87c71356 0x24140f484b10ab2 0x7bc53e41e78896 0x138c36b84a30a42) (w 0x14821bbc48509ba 0x7220cfc4a3033e 0x137c28981cf0196 0x263c1d9819f194a)) (q (w 0xddc36a890f0a5e 0x331c6c9811d1132 0x1214286838b00fe 0x271c3e8871904a6) (w 0x7a425885590f8a 0x2f9a065c901120a 0x243c32f89070a5e 0x2ff46cd86391992))) (q (q (w 0x19f412989050b96 0xdde235851c833f 0x32c471819f09ba 0x1f1422581e71202) (w 0x121425881e90ab2 0xdda065c8fb120a 0x27c49c419f890a 0x138427f851f03cf)) (q (w 0x36fa1c4c48509ba 0x1b54487851f032a 0x32c42d819f0712 0x94c48284b111f6) (w 0x14bc578883e8197 0x13b407587e2833f 0x31421a882713fa 0x2e4014438989fe)))) (q (q (q (w 0x5ec50f810b0222 0x2f3c1e5402983de 0x2eb442d84ff0052 0x10d436a890d03d2) (w 0x199444c8bff03de 0x138448685130a1a 0x67c48786d509ba 0x94c25880cb194a)) (q (w 0xddc28f8905090a 0x2272014c903090a 0x33ac59d40cb8b9a 0x94e30386bc833f) (w 0x1a22049c0931971 0x101c668858b0be2 0x1f544d58a6f19ea 0x15742d487c70f8a))) (q (q (w 0x179c50a87f68797 0xfc2203c5a910ea 0xefc4b1444b83d2 0x1f544d58ce68947) (w 0x16cc31687f709bf 0xb9430e44e18bce 0x220c089886289c7 0x27f4122450d9202)) (q (w 0xe5415883ce8a27 0x17141438acc879f 0x342143c21b0482 0x15e4167451d89ae) (w 0x147e0f18b24859f 0x142a290c09d19e1 0x196c14f800d0116 0x13fc33d8b19161e))))))) (q (q (q (q (q (q (w 0x1294698429f8b8a 0xedc37244318862 0x10b457d43b78782 0xc4c3e043c18d06) (w 0x142e0ff88dc894b 0x256a2c5c1170081 0x30c2303c8ed150a 0x23642e3461d8292)) (q (w 0x1292316c325175e 0x6ca31ec10f022e 0x76445241b38716 0x2e0c447464d908e) (w 0x1af619587ae8d13 0x1ad416484791459 0x335c66883f107d6 0x19a435482c08593))) (q (q (w 0x1b960a289328583 0x1f061af8eb106c1 0xa9e1f482a70d5d 0xd8a277ca2b09dd) (w 0x142a066c12f019a 0x30b428548579982 0x7fe0ff8a74913b 0x336a46ec6d517e1)) (q (w 0x172c29049338706 0x24e61c58da08a43 0x26da13ac35304e9 0x122c6dc49b18b5a) (w 0x275623089d4936f 0xffa20cc41914c5 0xdfc25143838706 0x128e730862c87ff)))) (q (q (q (w 0x16fa240c2fd0901 0xe1465445bf870e 0x281e1c28a068c5b 0x17da145c28b1a2d) (w 0xe2c05b45f78b56 0x285607d86e2816f 0x37ba50fc6831585 0x19ec2cc428b8516)) (q (w 0x4f60fe813c8b33 0xb221bdc37b1ac9 0x28ac27642c99996 0x2e0a515c90f185e) (w 0x297c63647b78f6e 0x2d6422f4a638d02 0x48c097872f0646 0x196c4ec4323825a))) (q (q (w 0x1a0e34188250ede 0x1fcc22f853904a5 0xa3c61d42538d46 0x1dbe449895e8d47) (w 0x369a449c69f0d61 0x3b02530cc6b14c2 0x29d60b381650256 0x1b43748ec108e5)) (q (w 0x35e203aca7500ea 0x2c7a239c1e9025e 0xde418d82ab0aca 0x13ac0178d430dce) (w 0x1f1c09c813313fa 0xaae2a98cab1af2 0x2b640d682b70081 0xcea241c4850906))))) (q (q (q (q (w 0x2d421bec31b06fa 0x121614982990c36 0x251a53acce104c1 0x10446ad4a7d9266) (w 0x2b42c581ad034a 0x2cc28e458b822e 0x36a453c84fa8a3b 0x3fc4eb4a79825e)) (q (w 0x2dec5b48b6b00e6 0x2dac1538a2c93af 0x1ee43d8877b1356 0x8ac11489d71b52) (w 0xd8c29e8539044a 0x275e09783bf01ca 0x1ef45cb81d5023d 0x26d41f08b8a950b))) (q (q (w 0x2a4e38c877b14da 0x1ce03980ff02c5 0x19441ac82a70d09 0x36f2561c321063e) (w 0xd8a578c8210ebe 0xfd41df835f1586 0x7b45f64ac386a6 0x5445ef8eb895f7)) (q (w 0x10ca59dc00f1046 0x194c5d84b8b94fe 0x83425a83570f5a 0x194c52b43578202) (w 0xc9449544b5949e 0x10c621885a28ca7 0x287a2d1c32d0735 0x360a495c241065e)))) (q (q (q (w 0x327c3d64a4f8162 0x1c745cc4a578e5e 0x2eb66c2834b1046 0x2ec6294854d150d) (w 0x59466380f10cc5 0x4bc1bf80731b62 0x170c5b34bcf83d2 0x6341374b678cf6)) (q (w 0x82c2fb426f8d4e 0x1d1c2f4860905f6 0x1b9c5a9893b0fe6 0x333c1b185890dd2) (w 0x8ac4d28a6f0722 0x4e428343918aba 0x183460e45078846 0x151c36645e98daa))) (q (q (w 0x13fc406493b8d4e 0x18f410b8910901b 0x128a5efc9d906d2 0x349a0bac17102ea) (w 0x7c43724be78ef6 0x2fc632c8d3697db 0x268e2f389a30699 0x254a5ffc43518fd)) (q (w 0xe2c1ab89030dfa 0x1f42db8b8086af 0x219452884c50812 0x29b25c0c1eb0dfa) (w 0x3b04397806b00a2 0x295c371405181fe 0xb34168805109da 0x1d445168d1b1cd2)))))) (q (q (q (q (q (w 0x14b41c581e908be 0x1a6c57240518a4e 0x1ab436a867911f6 0x11e44868a93121e) (w 0x330c44c85250a5e 0x207c55585530ab2 0x1eb44fe8a690f8e 0xe2c0f488fd1212)) (q (w 0x1f1a166c9031572 0x2d4c7278553172a 0x23f4484871914da 0x3c4166838b03d2) (w 0xb4648184ed01fe 0x39a451682d31add 0xfe43bc890d19ae 0x346c53689070e2e))) (q (q (w 0x117c3a88b5312f6 0x14b42938e4f121e 0x20042a985250a5e 0x334416887b90fa2) (w 0xe2c0f488fd1212 0x13b407f80f1059a 0x24bc2a942d19206 0x207c38c8a0314da)) (q (w 0x3c407f82d11042 0x7a447e890909da 0xb4616689030716 0x13d422f8ec102c1) (w 0x3344028852d0a4e 0x207c66b8a6d0aa6 0x29a43bd87190f8e 0xb3416887ad13fa)))) (q (q (q (w 0xe2c0f488fd1212 0x17c457440519206 0x14b416542cd85ea 0x1a6c35842cb8aa6) (w 0xb4e1808b4885a3 0x334a497c4c31209 0x241412d8901143a 0x35ba52bc2511376)) (q (w 0x170c24685f901be 0x156c32782ff120a 0x240206fc55d120e 0x241406f855b84b6) (w 0x96e12d890481bf 0x22643ff8a03152d 0x17e46398d6f1206 0x170c5b38cc90cbe))) (q (q (w 0x1b5c12d8901143a 0xbfc482862114ae 0xdfc47d82511376 0x10342ab8c4284b7) (w 0x3504668820b04aa 0x26ac6668a6f19ea 0x16d43fb87f50faa 0x300c2274a578bce)) (q (w 0x13cc67a82550806 0x205440d8a6f0fae 0x2ad425883df0d6a 0x16d447e8a570c6a) (w 0x37c17f89050bce 0x13fc21a825b120e 0x24142ad82511376 0x6ce09481b281bf))))) (q (q (q (q (w 0x21ec12ac1e311a1 0x156e21689e884b7 0x16d431a82b30fed 0xbfc480892f0bce) (w 0x26ee0288904925f 0x1ec427e49e990b6 0x105c201811d15d6 0x115422b8e7d1206)) (q (w 0x96c41d83df0ab6 0x27a427f89050992 0x179c06f88b70962 0x241c49785c3086a) (w 0x16d417f822688ab 0x7a42ac42278bce 0x89e22a82268ab7 0x13ea22acd4116f5))) (q (q (w 0x268434f86a10646 0x24be0f388fa8647 0x37c3f2825b1966 0x105c41d82270aba) (w 0x14ec1ef8403089e 0x130c50e89010962 0x24142da85e71a7e 0x202227c5e71566)) (q (w 0x32cc133820f0092 0x24bc2ae822b0bee 0x20746a0845f0e02 0x1f4c3ec873d14de) (w 0x28742278cf50fba 0x12fc261883b1202 0x242469f853b096e 0x54c11385b511fa)))) (q (q (q (w 0x179c482825b05fe 0x67c1c8444f81be 0x23ec481811d1a3e 0xf7c0f981e70302) (w 0x157447e89091076 0x1fd453788010ed6 0x9c450e84f3041e 0x37c12d89011756)) (q (w 0x16d42f382270faa 0x113c3fb89ab120a 0x16d42f389050e16 0x1fdc3ea8cf50812) (w 0x16d42f38227089e 0x216c6428904844f 0xd3a06fc0df044e 0x37c486425b8bde))) (q (q (w 0x269c4b980cc869f 0x17cc6524391825e 0x3704636893b061a 0x173c33c88b70daa) (w 0x1c644d083ae87bf 0xf8416587d10f8a 0x243445a85650e92 0xecc1da83bb07be)) (q (w 0x26ec471826b121e 0x149408c88990dc6 0x4bc0f48a150556 0x23f448488fb1682) (w 0xb2c0238984875f 0x113e3a1874916a6 0x1dc2380c31f1b95 0x39a45b487dd97a6)))))))) (q (q (q (q (q (q (w 0x113c1798231045e 0x14b407880ff0722 0x285415586e3116a 0x4bc0f487011a66) (w 0x280c6bb82ca889f 0xd443bc822f0feb 0x7a409782f31cd2 0x4bc3fa8778845f)) (q (w 0x1f24148844e8feb 0x26ec3b087490596 0x8bc09781e90e02 0x242447e88fb1682) (w 0x1dd462487f48523 0x24240f482910ee2 0x23ec0978b4111fa 0x113e0978c568523))) (q (q (w 0x1d1c5a983e108b9 0xc7c1ac82a70e86 0x8c42be87530642 0xd664d589fd0466) (w 0x2d7a22ec3e10e8d 0x15f62e281a30482 0x2b9a3a9c4b1174d 0xfda29bc1db0a6e)) (q (w 0x594078806d0dce 0x1f443bd87191b62 0x14da036c381165e 0x27445264537878a) (w 0x3c411646738ce6 0x20b43bd83fe845b 0xd3e2e4834e87ff 0xfc21bbc46106ed)))) (q (q (q (w 0x1d4a17dc74905f6 0x173c201855b157e 0x1d4e48289bb11c6 0xd0c47d83b31475) (w 0x202441d811d025e 0x23c050809b02ca 0xd0e48281e900ce 0xf6c64a8d0911a5)) (q (w 0x36a4487889911f6 0x114c20b8b31133a 0x238c2e7840303d2 0x268448189051376) (w 0x241c2fc857c8ec3 0xc042f385a70c62 0xd0c41d8b410992 0x1fec31b87610142))) (q (q (w 0x1f2c3bd8719138e 0x24143a987d10f8a 0x26ec47189030066 0x14bc55d43439212) (w 0x7a45fe890f0d3a 0x238c4818033120a 0xd0c48689091376 0x1b1c4c1434396c6)) (q (w 0x18c62be82410dae 0x97c4718e0d016a 0x1f245588d75120e 0x7a41a9867d165e) (w 0x130c21a83431206 0x34aa05ac90d120a 0x7a41dd83b5055a 0x4bc3c4841911fa))))) (q (q (q (q (w 0x23ec148890503d2 0x24344818905016a 0x24141d78290816b 0x2404486825f9206) (w 0x18c44fc43af816a 0x106633e83531bce 0xebc20c8c4f120d 0x240448683430fae)) (q (w 0xebe4dd88e3016a 0x18c648485a70065 0x2d0414883bb05f5 0x18c4483841911f6) (w 0x2d448085e7147e 0x206c3ba89bb11c6 0x7a448687c90596 0x240c1d7890911fa))) (q (q (w 0x27fc27540b5920a 0x7a45fe890f0a5e 0x2d41a18903120a 0xbd40cc89be816b) (w 0x2d402888e28333 0x230c3d540b5920a 0x14dc20b887b1132 0x1a742978b030a3e)) (q (w 0x241448180b510b6 0x21040bf42918b9e 0xec11042fb9842 0x294140827f055e) (w 0x20ea01dc5cf1186 0x7440f88b130992 0x199444c803b1842 0x169c483841911f6)))) (q (q (q (w 0x243c6f4890d0bce 0x2d442d89050522 0xa4648489030066 0x78c5d28de9121d) (w 0x241405a885b10f6 0xd0e06f890d1206 0x1b64373856512c5 0x36d42f18ccf0be2)) (q (w 0x15742d5822b0ae2 0x20fc48788dd120e 0x1dac4d089c70fb2 0x1eb43d187a90ef6) (w 0x2d447e890909d6 0x24344818905086a 0xa44471837f01be 0x197407643af80ce))) (q (q (w 0x2c0c652890f0a36 0x105c014849d09aa 0xebc201845308ae 0x240c48286651132) (w 0xd0c06f890d069e 0xa6033829111c6 0x7ac2978c9d1419 0x37a432f883b121e)) (q (w 0xa447d81a303ce 0xd3c06f890d0686 0x240c482829111c6 0xa603380b510b6) (w 0x240c5fe8a4111c5 0x3b62d9803281bf 0x79e05a822710b5 0x24240f380ed11c5)))))) (q (q (q (q (q (w 0x3b601489011206 0x243c07680df1219 0xa601489011cbe 0x1cc2076c1e31819) (w 0xffc41f41e783c6 0x89e113890c8687 0xebe05a885b1bd2 0x1ecc2758b5b09d9)) (q (w 0x209c4148b0313fa 0x2d442d865f141a 0xffe48189050a5e 0x1dac0f982e30711) (w 0xdfc1a1882d1076 0x241c47d86370456 0xffc5b381a30d2a 0x21ec05a885b120a))) (q (q (w 0x24041d7890f069e 0x28c14842e39206 0x2404171829191c6 0x2432171c0b510b6) (w 0xcc63e88e317d6 0x1e2c31b86950b4a 0x2b443d187a9138e 0x10d4014890916c6)) (q (w 0xd0e482890305c6 0x243426185b311bd 0x2d8c1ff890f01be 0xb8c21a80290686) (w 0x33cc54b4029920a 0x14c450042e38a62 0x2e9406f890e8687 0x2414481802903c6)))) (q (q (q (w 0x37c076890c81bf 0xa4206fc029120a 0x240c5d2890f075e 0xa40f180b510b6) (w 0xa606f8901120a 0x240c4808a41044d 0x37e72f8900816b 0x37c48780b51975)) (q (w 0xa205ac9011206 0x1f1c32340df8a02 0x39a2148cb6b044f 0x321c3a182f30776) (w 0x1dec45a836700da 0x1f1c4d58cd10fa2 0x37a036c1e9165e 0x339411340b5816a))) (q (q (w 0x12cc20d8ba281bf 0xd3e2938a00844f 0x243a1b3c9d119e9 0x19e46b888fb0496) (w 0x216c48189050cfa 0x92e01480b509fe 0x14bc581857f13d9 0x200c67283228713)) (q (w 0x26ac0058cd10df2 0x1f1c3e280ff01e2 0x23f42a98cab08e6 0x15ec210842303d2) (w 0x216c02888e30066 0x2d4481890509fe 0x2c4a191c9090052 0xe421d7c4bf0bd6))))) (q (q (q (w 0x1b8c69980ff01e2 0xecc1ed88fb1682 0x13d42d3890d07be 0x23f42c083230a4a) (w 0xe2448781191132 0x242402888e30066 0x240c27f885b03d2 0x241401480b5086a)) (q (w 0x1c6463883588647 0x1ec4066877b0ed6 0x13f447d8b410f72 0xf7c1d98dcf07b6) (w 0x226412588fd0daa 0xcc1c4890f0232 0x1494484805111c6 0x216c0f483231402))) (w 0xa405a890309fe 0xcd920a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1842008535035191302),(3,1603338648525807652),(4,1950089428534181924),(5,1805979735667294212),(9,119860593524869),(10,92915846938711),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,10330428900450345598981),(19,1603340847951192069),(20,14496989236),(24,6678158251129471049753),(25,761166618121920564),(27,972885831676248197),(29,571993587560506735461728845921),(34,125732122554532722414747655),(40,810701262730633241),(44,1099005314953715862),(47,1400681610680401961),(50,3210012722242485747737),(54,279806488991712879160425111577),(57,10330428905398147923973),(58,1012719579636335992036730863641),(61,279805883643345840009258369041),(65,178283314408939000453610389508),(67,8560329678483520364679),(73,62870636635070971340005509),(82,127006949040225),(83,17594132340741),(90,13423247412),(91,2693440830085643051028),(96,36059163474342033440765002573530923145),(97,113260906135695),(100,67102393548584484380786833),(101,72845750562080486868721817),(102,132503231586356),(104,62871558931741709610090631),(105,62870636581021727692275848),(109,16321605477540953281576964),(111,53331481927712),(112,6936696433976968110220),(114,572008835561480217),(115,1108019663919866011),(118,62128917127197),(123,1144046262788169902),(132,15717068780756244143063044),(140,53332152672281),(141,1085478022457639057),(143,983009018435187404163063734297),(146,549496333707616297),(157,1085467574210969654),(158,51509329277412895980921297327997755398),(159,871608923411475773052359835680),(167,711652314142908550),(170,55315034432642562874875929),(171,11274756136),(173,3813849396698058511013674757637530462705745939),(175,144128933447761928),(181,572010484828651540),(186,74357940894789401106915465),(194,69825498693664),(199,66196437058138960729112723),(200,2676414771986259238377135594900756256647168142),(201,995397782834733202),(204,549469943885013024),(207,7261870192367526728186649626689543),(209,134155989614775),(212,56630687899689),(213,3991974965117418947939198830384207515460091908),(217,34155364322247278636245000),(218,519992549275512371202573369491),(219,62870636590030026458628232),(222,134702926586022),(223,22817251353),(224,4685909891718595403798),(225,732891938021731965830582009881),(226,57430950143215849929097358),(243,436893148078538781),(250,1103482525362364551),(251,17114734823),(252,140203907670242),(253,74356280534697629862477956),(254,548888),(255,110512261324936),(256,1441214006923829265),(257,1335320),(258,1108013067185750179),(260,732877430173990796885817081864),(264,1387139475112869933),(265,8782535924445759337234570462740520),(266,10773132750418941878276),(270,12685050012),(271,94569275629700),(272,98967590576260),(275,31435871776152142173732896),(278,17614360195764927671581866038632030212),(279,18777495616066587975021076346650877977),(282,7261830578286269596025549368918039),(283,134155922505897),(290,22817611796),(292,819750800968704134),(293,16577364020),(294,1035923583082487942),(295,1035927981531652230),(297,67798375979969928268801065987965812802),(298,4169450602748187058205),(300,3416191),(301,8187912265),(302,2302074),(303,7416410871727051407385),(306,135252682399907),(309,572010484828921881),(310,13577312604388730724400),(311,42374132432687432042684275709155991709),(312,25502408817),(313,25703735409),(314,1040432130579251350),(315,463901001746087977),(316,126457663250599),(322,2287648496959243943958),(323,1040432131384615045),(325,18611342099260499994968271632409772081),(326,311992928758686608703401328670),(328,549492486021128224),(330,69826572509239),(333,1396207702229049397),(335,9445773416561567383705),(336,102266259734690),(339,14020966714974388289581),(341,262472608248006008348652863516),(342,34156176199688194714189870),(345,3416137),(346,9445818464106941382829),(348,193520556646417),(349,8744801622820511883400),(350,4503239674595318867594980774559892),(351,8744747577974843482260),(352,77078282310919730769502370),(355,13577312602188096593959),(356,940931147243236946980230332448),(357,1010265461698437987236072407072),(358,30789345812512),(359,59485508672314747383504830901214847042),(360,3113211),(361,1441214006923862033),(364,594274089346039146732810502280),(369,436896997308620822),(371,131957436235919),(374,11806488195116269117472),(375,2292174755704676234238832587186217),(376,15089914065744040394769),(379,123625283051928447866822660),(380,172881056431538711927719183810652794945553),(381,4381498177367314783455271631700055),(393,80273342496881),(394,1040432130780553366),(398,1387141124581662756),(407,69823804988457783896965289),(408,1585336894333050960),(410,262474421489161483201370275844),(411,24093122673),(414,11363446580124630458388),(417,436896997308629023),(418,69824827408415),(419,103366241058964),(423,436899197473046560),(424,18740416487087378012569622),(427,47283899277337),(429,886464203882927368394676707396),(434,55012803184930330922893340),(435,1715930838636224580),(436,77075699505508196780597405),(438,104465886920854),(442,465557787601701686410008561025746242519044),(443,1810639),(445,238047958835241),(446,1387138925356851220),(449,3210062261837581459476),(456,7947718069658779240211842315573733523209156952068),(457,1270082716897075218),(459,77077876126700309735440414),(461,855784546461016217),(462,9002871395016837922964),(463,7416352313389977116768),(464,140753059111093),(465,2150098842696874520912291057254404),(466,77077544396104293640642719),(467,34155954870289456265691158),(469,1787965339506745350),(470,62126165499945),(471,62128917159968),(472,92364748529701),(475,1751958533391613983),(476,8523413685533043662999),(480,8560329705973458854023),(483,34156139369251541321449520),(484,572017632392732727),(485,58654335504470251770695967488116015159),(486,572004985190408223),(487,105016045478050),(489,9445818464106941358256),(496,1823994134646661126),(498,1035925232349929606),(499,884804),(505,80273342496835),(506,1491011),(507,122113314206249756526043168),(508,1148550411634589793),(509,887298196832829572),(510,896305396087570564),(512,124804368744580),(515,508963387641200657),(521,13423386756),(522,13691822212),(530,2629759),(531,33618351529817106048159559575465636209210639589398),(532,54504960150234700186573878032471719942),(535,6235715655576511996049),(536,2843685336058022055623225140603224601492996230),(537,126457663250566),(541,5903665252851260727429),(543,3449113),(544,837766848812695697),(547,884809),(549,1441205210830995481),(551,97019507009774634582351879),(554,7707583076476418110140600786935814),(556,3800421123141765840903),(557,981897982156013608),(558,262463237744553761984097722374),(559,15053020595190753755202),(561,4685864838678884638737),(563,4685981958111478079561),(564,4169428079254102941764),(566,1387139475112869929),(567,7248609353),(568,572019278841569328),(569,436900846740365337),(574,11437260581316170539046),(576,2287648489260783419409),(577,4239531216986871672426098831982725),(578,5172633491494854327308035040927906),(579,572019281995743280),(582,1071984270166999137),(586,574474000446768720772995268740),(588,33551454954395203388096516),(589,1396185707164639254),(593,9076897063191639670932),(594,131951194325124),(596,38552277347015212295478140490153599112),(597,20737237012),(599,77077544328550300773507217),(602,3837229042896130572308),(604,925769),(606,22817644617),(613,2150173129678439523142843855552528),(620,72845344589573134576918664),(623,229255423000644),(624,508967236401700932),(625,1144046262788145343),(626,1071984270166769830),(628,15680241428791619616809),(631,306275564543836180),(632,59380607778836),(633,1603343596999467044),(642,945824577910313307724025806892),(643,31435871780660138639409159),(644,3449173),(645,1966243),(646,7379368705414207340568),(649,27984994324),(650,2629913),(651,59380607516692),(652,26296830053484765202685959),(654,61964864567030738534408327),(655,67076719624221),(656,1085460430070161553),(657,56629748072468),(660,42540468488705584999613937695572877457),(666,12986944721041146249247),(667,69827176439839),(669,13577312604388730871825),(673,31435871731103500307996679),(674,108210667240147475103080480),(678,14966956190),(683,279808000370424893023302664236),(685,193520556703769),(687,1884387),(690,1819512527802261548),(691,3691421725),(698,572004986734059575),(699,59487334326893186170286620833573822562),(702,9076870067984503595177),(709,4077229850498701648477168241541253),(711,38387453520365542636445737),(712,1108019664322625688),(714,1441182670305599513),(715,463918595274211350),(716,628946084066479763373703110854),(718,1612349146650828841),(720,1040442026922156167),(721,855784545185898643),(735,3468379728164115685401),(736,1022611318753575902177330470999),(739,76775866442592144233513108),(745,14093884496543895789647),(750,631421962337030851238893395991),(751,262463237744567271133242507268),(752,10920940896786646900744),(753,1603338648525545477),(756,9408924972660920139873),(761,77380144830927622167199917),(762,16108069068),(763,32644797411105990808772644),(768,314470926228392185669124931588),(771,732933045004696430901178187784),(772,13503584177088541343790),(773,13503584176538181550119),(775,8194885793539091788982667052392480),(779,10330428898801078157332),(781,1080995317645164718),(782,1040432131183157383),(783,1144045712428351662),(785,572019281593294868),(787,1396146123605008409),(788,53332152672278),(790,279252317310943273),(793,13577312602189103489072),(798,1080963426908545158),(799,886396504000112941366606348311),(800,1144000075715223573),(803,1585320400316342304),(806,86871083057185),(809,9002835366219214913669),(810,110921600388884028708667396),(816,1153061707238465599),(817,6936836653536546685960891316379652),(818,53332152868895),(821,716156463525953590),(825,59380608065609),(831,72845455265533977341075592),(833,4888635188481052806275113529090196),(834,2150098843603716459575852614696964),(836,8855139778498864259122),(839,1153055661200564440),(843,98966247833621),(844,17181769944),(849,12685009052),(850,69825498636343),(853,815235655193903190),(857,549496335720882217),(862,860288146155643045),(863,9371770235597569949822),(864,9408663735840825090183),(866,9408965504507206557855),(871,11275640973),(872,7969898738139854856261),(877,31434580319405102453825568),(878,1769950938648330244),(879,60147269511528445961879574),(880,135255501242549),(881,252219172996694036),(882,5903674260050381250695),(883,1823994134176776196),(884,1842008532686258180),(885,7748447747163028619411),(886,229251932921876),(887,486419549638770717),(888,239478005787934450217542898124089309144370341994446852),(889,16576921696),(890,824242854582845526),(891,53332622835785),(893,15237262836703147900950),(894,815204864639705113),(896,2287662008308016087062),(897,56630687899670),(898,2400525),(899,15089778950056423038980),(900,7969808679346279424133),(901,508966138500882449),(902,99135754523020228232028167),(905,18740416455553383655456788),(907,3514649),(908,3547417),(910,1040432131183337631),(911,2892061),(912,2891849),(913,3547421),(914,69825498636313),(915,1441214007326736425),(916,6383334645262242160775),(918,303085297293237660547276289512941126234192205779615748),(919,15089828501747556081668),(923,1873554075674026006),(924,25502294067),(926,3547433),(927,74357830277394046672822441),(928,14499618272979467206722),(929,1783483730447679532),(930,14794766178158820032578),(931,1819512527466643500),(932,1842030525603495980),(933,18610368442077862137924355328336510980),(934,8191345248066774179987),(936,14942340130748496445506),(939,819740904289386517),(940,8781695141205171814550),(943,3547445),(946,56825896815999337094086801),(949,3547447),(950,140750978621593),(951,13135117661176617934889),(957,3547457),(958,3252551),(959,99135754568056224505733137),(960,3209985700643312181268),(964,436899197472735254),(965,3481929),(966,3514697),(967,231455385731122),(968,237502699683890),(969,175932665479224),(970,80273342496875),(971,103366375415941),(972,756685010740740136),(976,62128917299231),(978,140204109078697),(979,1108016912255041711),(981,7416352313389977116820),(983,105015844151461),(985,3449175),(987,59377386430493),(989,900800198816596040),(990,2555846082366163931527589801771038),(991,1143994578694602878),(992,6288274916704792318260057989103622),(993,4990064567963310287396450707243142),(998,14130701413602044723238),(999,80273342496854),(1002,3416421),(1003,3449189),(1004,3481957),(1006,176477455302678),(1007,31435871731112847163572232),(1009,65287897906425674170875920),(1010,3481959),(1011,53332622925856),(1014,15089733919008555704326),(1015,2793594),(1016,819735405523927094),(1018,3579423429608251831705174155417493784695611398),(1020,279807698323500495343442067494),(1021,3481969),(1022,1035908187637710950),(1026,684627416702812184),(1027,80273342496864),(1028,810728206269186100),(1029,657604719426961424),(1030,7416415364334650335368),(1031,631419546256301606794429767842),(1032,15385052969222166454313),(1033,9002826357370625622153),(1035,139650795937950),(1036,3210048751589394890783),(1041,86871620378757),(1042,8560329705973257527465),(1045,1603372184637374567),(1048,85771571437601),(1050,279245718563225617),(1051,15975326258284200386582),(1061,14647034586384019038212),(1066,689131017068421206),(1067,17114095718),(1071,69826572509254),(1072,9372026958370261155984),(1078,12617964789823162097671),(1082,202317723410449),(1083,14094753694022032097327),(1088,3023169),(1094,65287861030954679141539975),(1097,3113051),(1098,711649014467035166),(1102,127558852305022),(1103,689133764974657566),(1109,13208422760010325221414),(1112,549492485014355997),(1114,62126165434400),(1116,77380661294713593589498018),(1118,1148553161286230248),(1119,1148555905836744852),(1120,684627416702812213),(1121,8560262138234951344264),(1122,7424248318089935564405843016663078),(1123,69822679785510),(1125,1035927981732978822),(1127,53332421566496),(1128,508966135279198240),(1129,70126184012810432111771782),(1130,1076464776828543126),(1131,4665503909531882011917083531722886),(1132,9408663734191759048854),(1133,999497),(1134,140203907670232),(1135,468418346611146760),(1140,57179973951496),(1146,1860039978256883743),(1151,6678505071188846551193),(1157,9371986421575031472278),(1160,1040442026183917703),(1161,70126183859670450447646854),(1167,3539071),(1171,139651399532613),(1173,4888635188482085977066728710340777),(1177,3800421132487614603289),(1178,1441205211233714205),(1179,14647106643980540108804),(1180,175924612112401),(1181,9445881518898898518175),(1183,77078245471472032650027189),(1185,8560226109437798056007),(1190,130868507621780567406034985),(1196,977373482948296728),(1205,4169450580207191957529),(1211,6936846558568276579038940359131208),(1213,1012738319093439244299231444996),(1214,1540287703718486089),(1215,1540287703919812687),(1216,1098981675319402643),(1219,7416311779893550694533),(1220,99517413433477),(1221,1107989974220185750),(1222,846776247090651269),(1223,210015244501054),(1224,1720563082667417679),(1225,7583899684),(1226,4169428084752600719433),(1227,1080973868241920017),(1228,4169450606048332554276),(1229,1967609157000026101533576614035464),(1231,140753864818871),(1232,3383639),(1233,9002826357369283158119),(1234,3383607),(1235,153521491862174761383691993096),(1236,1720444883153903647),(1237,3416445),(1238,3121505),(1239,549498534677430304),(1240,124826276857168573095288894),(1241,59380138172447),(1242,84628017358724685541613588),(1243,628946386297930151885222052014),(1244,154487222747158),(1246,1603338097092108329),(1247,25502367789),(1248,62128917241887),(1249,1144019320726470803),(1250,9002857884217687482516),(1251,3383679),(1252,1220716),(1253,1715941285204574270),(1254,8523538463),(1255,56826191963905616159858828),(1256,3121509),(1257,58830851842089),(1258,1040450275138724041),(1259,28318010486681759827875920290199600375787405123602),(1260,9002826355171669549204),(1261,11363446580124630360089),(1262,16106913865),(1263,6752283043033209102486),(1264,119307280056392),(1265,119303454654488),(1266,9371662145907978174590),(1267,3557064724),(1269,8560077473055895593096),(1270,572017632325910560),(1271,3121461),(1272,229251932921897),(1273,1441205210830938129),(1274,1148518521434792086),(1275,85768349687833),(1276,140751985516713),(1277,1148518522240098454),(1278,3416405),(1280,436900846740488224),(1281,3514721),(1282,508960088368021521),(1283,3578907068570915905565),(1284,1144000077460652053),(1285,1148518522441425046),(1287,3579060194257251205151),(1288,105016045437084),(1289,6678482549341814923397),(1290,252219173265154070),(1291,1445686270268571668),(1292,229251932921892),(1293,5866771764703841648776),(1295,596757225156504626526554570918),(1296,15237289858851003580454),(1297,16576921686),(1298,1148522919883980959),(1299,3023207),(1300,572004985190219807),(1301,9371756723147742052388),(1302,262470492037476332793191841836),(1303,9076622340864785694855),(1304,140751985369269),(1305,69824827088921),(1306,7047444454062500708488),(1307,1108019662241996953),(1308,85772108300309),(1310,628947895647189542324503871614),(1311,25502253115),(1313,6198831172421740118044),(1314,1098981675453816980),(1315,8560262138234951237764),(1316,345762778207363394073066260456438406217854),(1317,3416373),(1318,1603340847951962185),(1319,72845197002109746018394248),(1320,119307279974472),(1321,2924885),(1322,42207370364345423964930287365037236247),(1324,436893147877081117),(1325,8781695141206178586793),(1326,77077249176143169047486504),(1327,1148522920622260386),(1328,572004985190211609),(1329,77380661380303427321823394),(1330,508963386500227108),(1331,436893148883714068),(1332,3514709),(1333,65289410674552660413906974),(1334,84628017358716988960219143),(1335,3383655),(1336,2941285),(1337,1720444883154198590),(1338,51513588687416626131668767890401968164),(1339,140198672515126),(1340,56826647007790112698937377454725210118),(1341,1040442026653720711),(1342,60450091442404039577640985),(1343,8560262141533687447684),(1344,9371635123209427206198),(1345,13577884560991651110985),(1346,3122275847721433683508483148507025452130705433),(1347,9445818464106941382860),(1348,3113073),(1349,3113087),(1350,65289410566464070132859025),(1351,3449029),(1352,8523063321),(1353,8782545827966073593255171086090265),(1354,571987942693027878),(1355,193520556761119),(1356,1585329197751205905),(1357,4685725226541284376608),(1358,69823149572128),(1359,604170054205923431333189435488),(1360,7969754636151019479173),(1361,3514441),(1362,9371648620259313098802),(1363,86871619936289),(1364,831929559901757939104627621921),(1366,210562785665094),(1367,77076400513297743734030366),(1371,14130485214428430385174),(1372,2785357),(1374,3456759802610970288277086651833422109386784772),(1376,3449129),(1377,63144820938417884160137008842360930308),(1378,67076719624272),(1379,67076719509536),(1380,1387139475247112228),(1381,27985395820),(1382,100617461989524),(1383,1540300898059345990),(1384,2785353),(1385,2809929),(1386,89464347826480609927438374),(1387,193520556703761),(1388,66497561681378247422673036),(1389,8855148785700870807639),(1390,62128917127238),(1391,6752292051881731285145),(1392,8043721778971679006760),(1393,1396149973036736550),(1395,4686022487209387999264),(1397,3416132),(1398,74357940741665912788271252),(1399,1144046262788087982),(1400,1715902247910916125),(1401,3514711),(1402,5172633491494854327295388845072537),(1403,950345293483909252),(1404,227055460081734),(1405,67103463518287554891948182),(1406,227055728287799),(1407,3375226),(1408,22817447965),(1409,69825498636358),(1410,2924617),(1411,89464347826477860678443013),(1412,3375231),(1413,11363446580124630491177),(1414,109409930584151),(1415,140753999036597),(1416,53199193175658590463164552),(1417,59380138115104),(1418,13134410580640951328809),(1419,1148555905367113890),(1420,140753864818919),(1421,7046908466876461121556),(1422,53332622385172),(1423,436900845062651936),(1424,131953610039350),(1425,3416084),(1426,67076719624224),(1427,262470492037476332790977044486),(1428,2287648495859531022368),(1429,2287648495859530989588),(1430,1148518522441482390),(1432,572010484829044768),(1433,819741999438700567),(1434,65287897906426778783719557),(1435,11437445227251558137903),(1436,208915397484589),(1437,38552297555138740928982142557407461509),(1438,73752444805181622010978437),(1439,1612349146651091017),(1441,30789882683412),(1442,8188166164),(1443,2531348),(1444,1441182670305599505),(1445,8560329677933764706449),(1446,434201),(1447,1040432131183288470),(1448,77078245444448234050519202),(1449,1787965337157812228),(1450,572010484829044756),(1451,1040404),(1452,27716837426),(1454,9445818464106941120684),(1456,131954817998920),(1458,7583735849),(1459,134155922383001),(1460,30830486416546749686530052),(1461,27985395789),(1462,62126165401632),(1463,22818234436),(1464,1098981675453816996),(1465,711638566556065814),(1466,1144006670839177256),(1467,1711563578719141924),(1468,1992487067235100303366),(1469,262474119257666047147497807878),(1470,13577312604388730724423),(1471,972865490711117959),(1472,8006702132854585106449),(1473,30789882757149),(1474,3758530580),(1475,98967321116697),(1476,8855473044873370214422),(1477,574473699432943061508901879940),(1478,3375124),(1479,7248175124),(1480,34154847908002001754251281),(1481,100066832883737),(1483,14610298737421724516418),(1484,851279847053607069),(1485,1720444884832075831),(1486,5192928280800834982871931223793817),(1487,9408965512754617630815),(1488,8187912212),(1490,69825498636320),(1492,1783483730783207455),(1494,332153975285343375351958518053358019993748),(1495,1098977826827509908),(1496,42540468488705584999613945944997118097),(1497,900799097895395409),(1498,7969700589106596290696),(1499,2793753),(1500,855784546662342809),(1501,3481897),(1502,2433305),(1503,5192928283521803781958850932129951),(1504,1585320401456832537),(1505,884756),(1506,468418346610925585),(1507,2301972),(1508,15237474523479364001817),(1509,609136019573621941037767655577),(1510,9408947493956786569375),(1511,846835615442145820106281000985),(1512,13208337187768711651407),(1513,227054990180374),(1514,9371765743541136334889),(1515,69826572263460),(1516,69822746910752),(1517,9408965508355497320607),(1518,134702926586006),(1519,347128560581578966596517353839139484852381),(1520,2287648496959243993120),(1521,140753663238297),(1522,62870636653085369849487502),(1523,71946757446614276297152795970126667808),(1524,7969709598505209872532),(1526,716156463324733575),(1527,85772108308513),(1528,138000857333908),(1529,1107986125592977431),(1530,104465887043719),(1531,92364748562485),(1532,62870046267194771252543621),(1533,756690509506084885),(1534,140203907547305),(1535,14563221529),(1536,52896666541324006669254792),(1538,9408663735841026490518),(1539,69825498693663),(1540,8187715613),(1541,1080973869248733255),(1542,62128917127200),(1543,53332152991775),(1544,139648580722783),(1545,8523620383),(1546,7674552683927042113669),(1547,25502367857),(1548,2150175607069896720337866682720260),(1549,8187912260),(1551,103366375415972),(1552,905316444572688532),(1553,4169401049957945049117),(1554,436900846740119574),(1555,925716),(1556,1220721),(1557,124806717800596),(1559,1144013271868620821),(1560,1040432131183132807),(1561,572024228724072473),(1562,8855256897381701705751),(1563,62870636594538024132477063),(1564,42540468488705584409124457709483319453),(1566,9445881521099733065791),(1567,74357424264358147099312296),(1568,1107986125795221654),(1569,1612349146718330918),(1570,1040435979809603759),(1571,8523251546600475189401),(1573,131951059410985),(1574,572008833883701280),(1575,195720653889604),(1576,229255423000612),(1577,631422264494694302494345109649),(1578,1612345297286537254),(1580,69824827088918),(1581,4868293341433909987079714912698504),(1582,6494006103054195196039),(1583,1720444884026662999),(1584,62129387094084),(1585,62126568112160),(1586,1842034377115516977),(1587,7969817686545936883860),(1588,210015244632126),(1589,210015244443679),(1591,72845455265533977341075596),(1593,1148518522240098457),(1594,1148518522441425049),(1595,77077581330114941900103842),(1596,104465887043734),(1597,11437373169657520111647),(1599,14564261913),(1600,2150158270771006118241827769647145),(1601,252219172996677640),(1602,508960087965245465),(1604,70126220825223339737153670),(1605,123314603042287727034376258),(1606,135252212474006),(1607,1585320401255530527),(1608,1153055660529082537),(1609,227055460081686),(1611,1441214006923960352),(1612,943343559232885840658659852310),(1613,1040432130579177619),(1616,131954817966121),(1617,119688342092277903713206338),(1619,11437260579666835742739),(1621,53332622442516),(1622,2066283051829241782292),(1623,1387139475247112233),(1624,97318054699140),(1625,108202698242201285109932073),(1626,13208337187766832390185),(1627,92362802389045),(1630,62871559003799854209179781),(1631,70126220757662197494333593),(1633,1585329197751574560),(1634,1540287703248609302),(1635,84627500849882925092773910),(1636,1071984270166917217),(1637,3113067),(1638,229255758544932),(1639,11437373169657520111635),(1640,3113019),(1642,2785347),(1643,1711543784019697696),(1644,549496335721177165),(1646,2271892346101135253292025345753104),(1647,195720251244580),(1649,9408884439712303276198),(1650,3416141),(1652,1711563578450518093),(1654,22817218565),(1655,10330428905398617710597),(1657,1589822351347335190),(1659,1540353673946251286),(1660,8486204919017993150497),(1661,72846340826363998915141768),(1662,1441221703706804256),(1663,108312969494662),(1664,11806168438992969998368),(1665,1441184320109936671),(1666,89464347826477860678475781),(1667,8781695141206178586759),(1668,855784545857036423),(1669,119687788577355255106830352),(1670,9408699757490346573864),(1671,515044718975996963971539378321),(1672,22817677389),(1673,1148548762434330850),(1674,122608969900183),(1676,436900844659933216),(1677,1819512527466668073),(1678,119860593524822),(1680,846777347407708328),(1681,716156463525953632),(1682,77076400387152422738755614),(1683,53171412006152339592386521243666800672),(1684,227057674731582),(1686,54709649410832983379918876),(1687,14631461015),(1689,2150175604651270254801620190830609),(1690,14647043593583743614985),(1692,1085487370991116421),(1693,1080983771162443888),(1694,1860043276791521287),(1695,13577312604388730732585),(1696,25502253147),(1698,609136625549358428175966994566),(1699,1040435979809628329),(1700,8560262142083443769477),(1701,8560262142083645120710),(1702,633902378359595187678180262094),(1703,1540281106178498585),(1704,7969916788280344584325),(1705,508966138030587921),(1706,100066833662009),(1707,981897982156128310),(1708,1144014372185038888),(1710,572019281593352224),(1711,1144006670838726688),(1712,9002857884217955819673),(1713,549492487161618457),(1715,7969714103204348756103),(1716,7969898762884168753285),(1717,6198822165229935296552),(1718,2531455),(1719,1657386792661680169),(1721,2576128491667288936085707345477676),(1724,436900846740176918),(1725,436900844458475549),(1726,10330428899900589785096),(1727,972864940955279495),(1728,13208377720165357969481),(1730,9002826357370625622148),(1731,3416177),(1732,3579060197555853058077),(1733,4381498180994645698677214113071144),(1734,3691814546196360548097185681571974),(1735,62870636653085369849487496),(1736,140753864892647),(1738,1585320400987488287),(1739,824256600089026713),(1740,56631157776457),(1742,572013784035156041),(1743,9113448230482069757992),(1745,46527969929404608068507939381226709000),(1746,508960089374793760),(1748,1540278906014588953),(1749,1040432130579267720),(1751,4888635176391241144747968905339013),(1752,10330613560679451508756),(1753,972861642218995745),(1755,193520556818461),(1757,31133049917337438513209366),(1760,9445881516149314142367),(1761,9445881505702342811801),(1762,1148552061573071049),(1763,6235715653377287422097),(1764,1153055660529352905),(1765,2287648496959042617366),(1766,193520556818463),(1768,103366241173652),(1771,1099005866923573302),(1772,74357498236005667501842567),(1773,252559716987521837668862312452),(1774,119687567288493311217147970),(1775,1720444884228038750),(1776,11274756149),(1777,169328482099220),(1778,1878068121399910453),(1780,140203907424409),(1781,170982246203442),(1782,11437553313642615029782),(1785,17248944255),(1787,604180028581931131156804321428),(1789,8523301078498788278405),(1790,59243416400319521383055493),(1791,1144046262788145329),(1794,72241878047170969931948228),(1795,900782054391332945),(1797,86871083065377),(1799,981897982155882520),(1800,1860038328989442073),(1803,9002826357370961207429),(1808,1585329197751713865),(1809,905320293467455641),(1812,262470492037476332792856092678),(1816,436899197472735252),(1821,262470492037476332790507159556),(1824,99135754568063921825587268),(1828,1044931881915957381),(1829,3758530589),(1831,119687567288493311217205314),(1832,1711537186949996580),(1835,6678158251129403940889),(1837,1540278906215915527),(1839,1040457),(1842,1720444884228038718),(1843,1603338648861311012),(1844,11806353090426586923033),(1846,725163659088871452),(1847,725163654659670032),(1849,9445881521099197178046),(1851,1540282755446136851),(1853,1603343596730744868),(1855,9445881521099197177919),(1860,69822679785520),(1864,8560104494653659881605),(1866,707149264137011296),(1867,1085469776657326242),(1868,326710787595978910934708934924408722735250),(1869,860288145685758111),(1874,6678405983748827086872),(1878,1040432131384615062),(1884,1040435979809603753),(1885,262463237744585288282276012038),(1886,6235720160275651002503),(1887,824246153117728864),(1888,1842008533156143110),(1889,46246947236024008235532309),(1893,100616253898804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752312 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc06685a71219 0x13fc42d805111c6 0xa405a8903120a 0x9d447d40cd9212) (w 0x240c45b811d025e 0x13fc42d805111c6 0x241c4828029016a 0x97c42d4323819a)) (q (w 0x97e01480b509fe 0x52c40482191bf5 0x90413a8c771a12 0x238c2e788b707b6) (w 0x243c066890700a2 0x13fc42d81e91662 0x240c19182e31132 0xc8e4828029016a))) (q (q (w 0x24341acc52507f1 0xc8c47d825f08e6 0x7a44818b31121e 0xa405a84ff10b6) (w 0xc8e0668907120a 0x11cc4868359121d 0x216c47d825f04d6 0x2d4481890509fe)) (q (w 0x97e06689070052 0x1b1c487852f13d9 0x19c42fc899f06de 0x9044128a5b0cb6) (w 0x241c191841704be 0x238c2e7824b019a 0x240c42d805103d2 0x241401480b509fe)))) (q (q (q (w 0x1464df85048053 0x2cd205ac11f172d 0xb242ac40cd8222 0x1ba4662815a8223) (w 0x149c088411f926e 0x4420adc1e31b6e 0x3ec437424b83c6 0x1cf453a425f911e)) (q (w 0x34fa164c2250ed6 0x179c65985710da2 0x181c03385af0aba 0x2eec3ec87e50ff6) (w 0x8ac2d782510c42 0x207439c835c8647 0x13fc11583230ece 0x244c03184528647))) (q (q (w 0x3184103840304fe 0x173c370802914ca 0xc8c2d388ed0146 0x288c1a985790aba) (w 0x1dec3c9432389fe 0x1ad401d88211842 0xeb44a988ed0146 0x25545b386770052)) (q (w 0xc8e27f85e70646 0x1eac35a8af11109 0xef44a988a30076 0x28c1bc831b0646) (w 0x13fc2e186e10052 0x27e42f38df30cf6 0x31ba191c4ff0c42 0x2f40f781cb0342))))) (q (q (q (q (w 0xd761cc82a08343 0xdee27d837b0f71 0x25da190c3210745 0x2346b343899322) (w 0xe8e0a084a48733 0xf7e6c2810d0949 0x63a1ffc93709f9 0x2d3442e418f865a)) (q (w 0x1661dc80588833 0x106e2a98a190f8d 0x1aba22bcb4d10dd 0x203c6d5449d93de) (w 0xcbc25384491bfe 0x142c33d88250b36 0x1b5a197c2410b8a 0x19c475c899f0d8e))) (q (q (w 0x146e2e281a3065e 0xa041578c770dad 0x146c52d84491b56 0x171428581a3133e) (w 0x1b1c271451b8482 0x166c19784a713f2 0x146c32d81bd104a 0x6f612085c50cf6)) (q (w 0x196c32f83b9169d 0xdbc3388058865f 0x90433d86c700b3 0x162253c5c5133e) (w 0x68a02cc2410cf6 0x17140de832f0a02 0x218401c8bf88a37 0x5c40a48281092a)))) (q (q (q (w 0x32fc64d814702de 0x20943388b4f0a36 0x138c57780f7095a 0x90428584a705ca) (w 0xcbc02c85c50346 0x1b5c4cf40f7837a 0x5c62e281bd065e 0x22b44578bd71141)) (q (w 0x251462c895085cb 0xff464d8500892b 0x171419781a30a16 0x86465f44a7837a) (w 0x2d441ed84a71046 0x3454030866902e2 0x3dc52d859b0eb2 0x9040de832f00b2))) (q (q (w 0x3de2e2850b0cf6 0x245c0b8c2e31135 0xb8e748866a837b 0x1494197ccf30aa5) (w 0x289433a85930da6 0x38c06e8baf0582 0x21740a881e90652 0x18448b81bd05c6)) (q (w 0x19ec05284170cee 0x39c06441518b8a 0xe942c982a1062e 0x289419785250da6) (w 0xa0413f82af0582 0x105c28585010892 0x246442e81e9122e 0x171433d80a50cee)))))) (q (q (q (q (q (w 0x3dc285891902a2 0x2d9c56e8aae8193 0x105c0d780c90cee 0x5c407b89211232) (w 0x3dc48c8417122e 0x171433d8b0f0dae 0x39e11e8ce28193 0x21745ef81191135)) (q (w 0x142c5cc8d610a02 0x37620a8c9171232 0x5444c683650ce2 0x142c0ca8b9913b2) (w 0x6fc42e417181ce 0x245440d84ff0a12 0x5c443e80ed0d6a 0x19dc49089190bce))) (q (q (w 0x5c607b85c50cf6 0x19ec58780c90dae 0x13fc20c40c98b8a 0x32401484b9122a) (w 0xa2064c0f71242 0x5448b41bd969a 0x16cc171c91d0583 0x2f0a18bc0f71242)) (q (w 0x14941d281510eae 0x86c1fe83291402 0x294216844904fe 0xa433b8171082e) (w 0x21745a68b3303d2 0xc5c48a84ff122e 0x24642f385c50a16 0x32607b80c91242)))) (q (q (q (w 0x13fc17185b31229 0x1b5c58781bd10ba 0x24842e2867b0192 0x2a6473740c981ee) (w 0x60c5808a9703a2 0x28c2848a030076 0x1ad442e881b103e 0x375c33b8029169a)) (q (w 0x245c2f385c50af2 0x3dc48c80c91242 0x24542d982c08193 0x3dc490891d0192) (w 0x1a7c29389ae8193 0x2e4c642891881ef 0x54649080c911ca 0x19dc0b8cb650051))) (q (q (w 0x12e448a8b670583 0x217449080c911ca 0x30c4189415182a2 0xc9408a810d0dea) (w 0x3ac1038acc862f 0x10243ea85131cf6 0x6ce0ea81b2865f 0xd96566820717ad)) (q (w 0x53440b8a111a41 0x129e1928bf51862 0x2604252814d1861 0x142c38e8b990f2e) (w 0x171a256c3250cee 0x2b4c27d44e3980a 0x14c45b3894f023a 0x51c456896512b6))))) (q (q (q (q (w 0xf7c08a8e1709c6 0x142c33b83250c3a 0x3112271c86f0cf6 0x2e641a5451387b2) (w 0xd2c07586e28a37 0x223a2bdc50b1732 0x7a42ee857b142a 0x144c33b89650716)) (q (w 0x138c47b895b064a 0xe842e185008af7 0x19dc33d86d70d26 0x138c0a9857b0aff) (w 0xa40a9845689c7 0x15ee064815109c6 0x14bc4c789f1104d 0x31cc1cd89790766))) (q (q (w 0x27c43e3439b92ca 0x22b42c0c5311b9a 0x15ec4378de10736 0x138c01488f712ca) (w 0x1d721cdc0c902a2 0x164e4a7857b9546 0x115c6f08b6708da 0x23dc1cd83190cbe)) (q (w 0x3240a884e30052 0x1bf4014439b92b6 0xccc0b8839a89c7 0x13ec02686008b5f) (w 0x17762978acf18be 0x16662e18aef0b31 0x166463989b3112d 0x332432d865f0f4e)))) (q (q (q (w 0x2d3442c895916ce 0x179c25c88eb0b86 0x32433d85af11da 0x264a2ccc39b02a2) (w 0x23ac08a8acd040e 0x19dc5b3861d07be 0x357447c45af864a 0x146c5fd460196ea)) (q (w 0x27ec44b451b81d6 0x146c3718119023a 0x144c42c8157064a 0xc9433b81e90c02) (w 0x142c2d788ed10b2 0xb9425c84948b5f 0x128c103811d028e 0x18741ef8115159a))) (q (q (w 0xc9433b867b16ce 0x145a172c0290afe 0x307c1a5820701d6 0x35ba24ac3250cee) (w 0x149c36985f905de 0x13f427d8b7d0a4a 0xa8408e838d19be 0x128c1ce88bf040e)) (q (w 0x3ac2068acd175e 0x1fec66a84ed09d6 0x20744d085090fae 0x2e6435a88151036) (w 0x19dc2da85e7092a 0x144c285867b064a 0xe2c4b542ef864a 0xbbe17785ae871b))))))) (q (q (q (q (q (q (w 0x130c69f8c510fed 0x2d9c5668945040e 0x16d42f38865062e 0x16bc17282ef0dfa) (w 0x3242cc80290cee 0x1b4a172c39b02a2 0x34fc2fc843919ee 0x1ec43fb82631ade)) (q (w 0x81c1118ccd0e6a 0x297c58b8acd06de 0xf7c08e8e17022a 0x19ec2bc861d153e) (w 0x179c33b85b50a16 0xbfc19285130d6e 0xcbc39a426391de 0xe2c17f85b50386))) (q (q (w 0x3ac05b88868387 0x81c5b88acd1732 0x142c13188670386 0xbfc19285130cee) (w 0xecc5fa41c391de 0x75440380eb0e26 0x22943cb834b0252 0x221c2568b991302)) (q (w 0x2d9c433838b12d6 0x144c17f81c3128e 0xc9433b88ef0a16 0xd920e1c5e712a6) (w 0x219c30e83df022a 0xe842e1894718fe 0xc9433b86d71462 0x23bc0b881c312ce)))) (q (q (q (w 0x64e0c981a48387 0xb941cd81c302a1 0x285c49c40c98192 0x4061288de10202) (w 0x221c5ee81051635 0x118c4528a6b028e 0xbf46f086d512ce 0x406128810110ce)) (q (w 0x54604f81f11019 0x5440e1c9cd1149 0x23740808967108e 0x219c4f18be316ce) (w 0x32448c820d128e 0x94a080cb4d12a6 0xc34e899104b6 0x209c0fb870d12ce))) (q (q (w 0x13bc40887870f62 0x24b431085790812 0x9446f0820d12c2 0x3244a981010b6e) (w 0x7945d082f88203 0x24b44338697070e 0x94e34e833312c2 0x33fc2be86390195)) (q (w 0x32fc64d876d13c2 0x46c2d0884704a6 0xccc2de867b128e 0x254c0fb89670482) (w 0x24640648275023a 0x32e08088ef119a 0x46e08e814716e5 0x29844528daf1d7d))))) (q (q (q (q (w 0x16408d8867070e 0x32c21a83b90cb6 0x23342de827512a6 0x23bc0fb89670482) (w 0x16606489190202 0x9042cd863b1255 0x291406e81fa8197 0xc9431d83cf14b6)) (q (w 0x13e2080cead1a8e 0x150420b88290f66 0xe744a9868318d6 0xa0402a840101ba) (w 0x47445280cb0202 0x351c1438ead1d7e 0x1a5419288cd0482 0x7dc4b3867b0cee))) (q (q (w 0x211a065c5bd0742 0x139441a863901a6 0x91c253805500b6 0x201c0fd8867078a) (w 0x3ac06e816d114a 0xc944668d851d7e 0x259c33d86770d2a 0x23bc2de83a103ee)) (q (w 0x246402c80290196 0x97430b40558192 0x45c43388870716 0x1c4202dc0eb022a) (w 0x47430b80d384b2 0x254a08dc0fb0716 0x46c4338c470386 0x7dc4b38887073a)))) (q (q (q (w 0x19dc19280cb11de 0x229462c89528237 0x16c08d8b990e3a 0x233408e80550f2e) (w 0x7dc4b3869d064a 0x16401480cb11de 0x2a7202ac0c91232 0x219c443838b03ba)) (q (w 0x91e08a81170387 0x201c086810f0385 0x128c61883b3048e 0xc9433b867b1316) (w 0x201c0fd8d068387 0xc944668d8501ba 0x31145cc811a83f7 0x7ec3cb83cf00b6))) (q (q (w 0x70c08e80550c76 0x259c34e80cb11de 0x19dc19283a103ee 0x233448c80590052) (w 0x15606485bd0cf6 0x7e430686691ce5 0x16e29786f680b3 0x1bc3c5877d0851)) (q (w 0x237c3d485331946 0x16dc12d84eb0dee 0x1be02d869d0812 0x271c48b852f0a09) (w 0x13ac03787a30966 0x18842bc869d024a 0x16dc48e83f50192 0x15e409d840900aa)))))) (q (q (q (q (q (w 0x10dc581406f8192 0x4ec48b82e300b6 0x239402a80c90af2 0x13546ab405b80de) (w 0x2644028406f899e 0x29a44d089c7103e 0x14bc34e84eb0f46 0x15e4226840300a3)) (q (w 0x245c1fc892300de 0x15402d89150c42 0x248c58680c90b7a 0x32402a891707f2) (w 0x48c09684988197 0x7a46bc840f13da 0x13fc42e8b0300a2 0xe2208dc52f122a))) (q (q (w 0xcc43e289a1138e 0x105c2068d4b0962 0x245448e8b0300a2 0x140c23280518a5e) (w 0xfe4491811b0196 0x188402d85bd0af2 0x32e48b80550192 0x32446e89d50a95)) (q (w 0xb5c1b4854c824b 0x192c15a8a870eae 0x18342f48cab0052 0x248c0f48b4d0daa) (w 0x49427f811b10ba 0x22ec2de857900de 0x324310805b122a 0x32c292891700aa)))) (q (q (q (w 0x32e587802880df 0x21744918b4d0daa 0x19ec2bc84ff0236 0x188402d89150b7a) (w 0x46e48b80550192 0x46c46e80511245 0x245c037850308ca 0x16f4310857900b6)) (q (w 0x882028c0550192 0xc340ff8dab1676 0x287c5a780610892 0x196c32f859f1256) (w 0x9046488699053e 0x16f402883a10cf6 0x2864413405b8192 0x2194037c20d18be))) (q (q (w 0x2d346f0885910e2 0x16c02883a10052 0x196c24685f903f2 0x46e06485bd00aa) (w 0x2544528838500dd 0xc742ef406f91d6 0x1e1c2bd870d15aa 0x2bac2db820d0e6a)) (q (w 0x25d4493895d11f2 0x2e1407a81071cbe 0x54c0fe806f1bc2 0x46c27f8a1f0446) (w 0x1441d080290d32 0x17e40fc865f00b6 0x16f402a865b091a 0x83425a405b8192))))) (q (q (q (q (w 0x3642037c4090b6e 0x251202dc0c900b6 0x2d34271411b9cbe 0x1442e08b08824b) (w 0x4ee02a811b0192 0x205408380db1925 0x2c0c3588b85083e 0x14bc5a6813b1bc2)) (q (w 0x154609869d0236 0x1244413850481b7 0x378447582a313e2 0x242c18a8b03158a) (w 0x18842bc8863028e 0x14bc02d86d500a2 0x16f433d811b040a 0x36c450869d0192))) (q (q (w 0x36e5a680551826 0x16f433d86770b21 0x51c450413b8192 0x4ec08984a30a6e) (w 0x154297851f1106 0x19dc028869d0236 0x397c33d80db0052 0x1f3c14388ec81b7)) (q (w 0x21940a5814d024a 0x15428f852f1822 0x16c028869d0daa 0x494432411b8192) (w 0x70e2978b750277 0x46c64682750a3e 0x1a7436a80550cf6 0x46e064805b00a2)))) (q (q (q (w 0x70c0758b1d1d49 0x323413a84a31862 0x46c19286d500aa 0x32402d8b670cf6) (w 0x22120e1c0db00a2 0x3740b587cf022e 0x154a06ec11d01d6 0x280c38e8c11154e)) (q (w 0x2e94442416b903e 0x2a2c0b58b9917de 0xc94199834b1d96 0x30445538caa82d7) (w 0x5ac07580dd029a 0x1545b3811b0386 0x32402d86d500a2 0x1345bc40dd81b6))) (q (q (w 0x304c58184ed09f6 0x219452881a2809b 0x46c297804c8237 0x205440d89a10a12) (w 0x16f434e8b4d0d62 0x10d4064805100aa 0x13606e802901b6 0x1bd40be81b50b45)) (q (w 0x37643287cf1146 0x3ac6f083b10681 0x21943e780dd1936 0x20543af89c718be) (w 0x1a7460986b11042 0x19dc01483c10cbe 0x15432d848d0bf2 0x13432e805b0d16)))))))) (q (q (q (q (q (q (q (w 0x3242de805101b6 0x21940a388a281bb 0x2946098b0306e6 0x19ec06e8d49082e) (w 0x1a2c32f80db00a2 0x13432d848d0c72 0x16c06485bd00aa 0x13433b8029169a)) (q (w 0x16f437081bc809b 0x2fa2052c0c90cf6 0x22bc07580db828e 0x8342c08b851456) (w 0x2a0206ec029070a 0x23e4120890b1c92 0x33244ae863b01ba 0x19ec37080a510e2))) (q (q (w 0x1542de889d00a2 0x32402d86d5009a 0x378458a846c814b 0x187408687be81bb) (w 0xa419284a31c2e 0x9d418a88f901ba 0x1f1c54b88af028e 0x1ea44fe875f0fb2)) (q (w 0x25444938ad10f5a 0x14433d84ff12ba 0x13402a85bd113a 0x29434580c90daa) (w 0x33442ef40dd80b6 0x1c6440f8e6919de 0x29a4091812d0ef6 0x3ac27686e30f5a)))) (q (q (q (w 0x7a44c584a30766 0x46e5a680290716 0x1b8c0758bad1411 0xa4192811b023a) (w 0x14433d8b4d024a 0x25d44a085bd113a 0x1540f480a50d16 0x374438838b04a2)) (q (w 0x32402d86d5009a 0x11243418a088237 0x29ec1408cab029e 0xa1c51e81011822) (w 0x1404014890b064a 0x46c47c8241169a 0x1a2c06e887103d2 0x1b54026889d014a))) (q (q (w 0x16f402a805100b6 0x2762026c67b0192 0x1b8c44880eb0e7e 0x1b5c1c081e9142a) (w 0x21c409789670cf6 0x171458c804d09fe 0x1565a6887080a3 0x13fc02a80510051)) (q (w 0x13fc02a80290cee 0x254425c897880a3 0x1efc0868dc680b7 0x21c141821b13ca) (w 0xae44278311013a 0x2b4445789fd0f8e 0x134280805b0cca 0x17144ae805112a2))))) (q (q (q (q (w 0x15ac19c408792ce 0x207c1bc80150d6a 0x2b443d68a690ebe 0xa418d8975014b) (w 0x146026805112a2 0x1f02064c92715d5 0x213c3958dc7023a 0x1f1c72d82b90dba)) (q (w 0x41c06487630f62 0x2e1445780eb01ea 0xd4c1fa83790cca 0x32618d895104a2) (w 0x1464ae808700a1 0x1342bc80c900a9 0xde4552408792ce 0xbec6108c1103da))) (q (q (w 0x259c02a80a30076 0x134014831b010e 0x144370805112ba 0x16a01dc67b0b8a) (w 0x19ec34a85bd0b86 0x7a454940518cee 0x1ee44ba835307ea 0xdfc27e896700b7)) (q (w 0x2574097803b11f2 0x34445164087809a 0xeec1da8cd70ab6 0x269c4fe89ab0fa2) (w 0x1c4438c8229089e 0x3c45e78b690cc6 0x1e2402d849701fe 0x259c0f484730dc6)))) (q (q (q (w 0xd4c1fa8579086a 0xec47c837f12ea 0x1404026895d025e 0x16e0288153010e) (w 0x1fbc043cad112a1 0x19bc37540c98d3e 0x1efc2de81891a8a 0x44c21d897917da)) (q (w 0x224408e84170986 0x36dc27d84f70aa2 0x268401d83530cf6 0xae442781f10f46) (w 0x13fc4a889fd0f8e 0x259c0268665115e 0x16c438895d00a2 0x1efc1948d8481bb))) (q (q (w 0x7c4089843b17da 0x1d4430741018cee 0xd4c1fa864719ae 0x2e6208dccd106fe) (w 0x32242728dd10c22 0x13f41b084170446 0x25e42de8101023a 0x1ac435a8651055a)) (q (w 0x23841a983f50776 0x13447c837f12ba 0x5ae0898bed19a2 0x19441af811d0201) (w 0x13447c837f0d62 0x14b4125889102d6 0x207c15c884f01ba 0x1dec3b589a10f8e)))))) (q (q (q (q (q (w 0x1eb43d189fd14d2 0x23e41bf835307ea 0x199445789510076 0x13fc0648967009a) (w 0x2574028805b10e2 0x16c43884ff010e 0x154014405180a2 0xc6c19e405580a2)) (q (w 0x2f540148b47009a 0xd4c01d88f900a2 0xb243a1405b809a 0x15ec18e87ad1616) (w 0xc6c2db820d15a2 0x2544043c5190756 0x23e45ea897507ea 0xa418d83530076))) (q (q (w 0x257402d804d00a2 0x13dc6ee84ea8193 0x1d743d8841714d2 0x18e42368a191a96) (w 0x25d41fa8dc90dae 0x13418d835317aa 0x32410684ff0b86 0xec47c895d00aa)) (q (w 0x292206ec0510052 0x1ec44578375023a 0x40650c86650ec6 0x197c32e84350636) (w 0x2f542bc848d01ba 0x41c07a804d06a6 0x32410684ff0b86 0x15402d80eb185e)))) (q (q (q (w 0xa401d88f912ba 0x19bc08040dd80a2 0xd4c5ea85790ce2 0x41c07a804d0636) (w 0x32410684ff086a 0x15402d80eb185e 0xa401d88f912ba 0x2954457410180a2)) (q (w 0xfd433282ab06f6 0xd4c01d88f912ea 0x16c08280eb009a 0x13fc4ae80510052) (w 0x11d472780550192 0xd4c4ba83f501ba 0x156080895d009a 0x10c11486df1a89))) (q (q (w 0x40402a83ab126e 0xfd433d80c90b86 0xec47c8bd512ba 0x41c026831b06a6) (w 0x259c028802900b6 0x14633b82368077 0x44202ac1d318c5 0x2243df405b9126)) (q (w 0x149c27d40c9812a 0xa45ff805081bb 0x5ae1c0804c8203 0xa943a482cb0de1) (w 0x1dc419c8ccb07e2 0x292c4d587171406 0x7a43b18769134a 0x5920dac0fd01de))))) (q (q (q (q (w 0x376c023804f1372 0xeec1da81b506c2 0x4bc1a983f500ca 0x3f4077831b03d2) (w 0x5ac02682510af2 0x1c44525837c80cb 0x13409780651b62 0x1d241dd822e80cb)) (q (w 0x7a41a983f50596 0x4bc5e38db081df 0x1de466b40fd809a 0x6d638887171356) (w 0x14940dec3a517bd 0x2854155825f115a 0xd4c1fa85010232 0x4bc0a9857910ae))) (q (q (w 0x1440f4816b009a 0xa24014867703ee 0x70e0f4816b116a 0x1fd450183b501dd) (w 0xd4c1fa8779089e 0xed438041fb83d2 0x7a40fd83ea83ff 0xeec396856483f7)) (q (w 0x594012886d03f6 0x1f143b587191342 0xd4c1fa80ef0fa2 0x9609781e903fe) (w 0x81629283a513b1 0x4bc50a84731116 0x19dc0f4816b009a 0x8bc08c88a8845f)))) (q (q (q (w 0x15e401281011296 0xa40b5804d04a2 0x22b2080c1c301d6 0x2854155825f040a) (w 0x54c1a983f50232 0x7a40b5804d025e 0x7dc4b880eb0cee 0x54c07e81010a02)) (q (w 0x365207ec02900a2 0x3f2080c8f50f8a 0x1eb2032c03b00ca 0x253a004c56b0012) (w 0x1db40fb8971014a 0x19ec58780290636 0x17ca052c04d0b8a 0xf545128e0f1d2e))) (q (q (w 0x17a442985470a92 0x1404437866507f2 0x17142bc8857009a 0x296052886f11ba) (w 0x2a8407ec3a302f9 0x2e140f680eb16fe 0xa418d83790d12 0x111a0b5c04d00a2)) (q (w 0xc6c1bc8ad10012 0x5ac27f894f009a 0x10bc75e84a48013 0x223c7378a130226) (w 0x65a0e1c84d115a 0x4cc49b83930206 0x10dc3a284fd0e36 0x1ac429685271c9e))))))) (q (q (q (q (q (q (w 0x78c6db85590c8e 0x26843e482b90386 0x29a42848723103e 0xa456887ad0f46) (w 0x5ac27f894f0012 0x21bc3328015115a 0xfd405286d512e2 0x24da004c04d06a6)) (q (w 0x2ca46e58b2b005a 0x29618d835307ea 0x39dc275802f0bb9 0x206c4d089c70a12) (w 0x17e45cd4133902a 0x205411189c70b36 0x5ae34e8a8b152a 0x1b9a0e1c223118d))) (q (q (w 0x8442b28139005a 0xd8466783390676 0xfd43b5875f15c6 0xb61bc831b06a6) (w 0x397c29781330c45 0x209c43b82128267 0xfd46f287910ee6 0x1a741bc831b06a6)) (q (w 0x12745644205877e 0x1a7410285630ac2 0x9442bc801506f2 0x7dc01d804d12c2) (w 0x236c4f1420592ca 0x81401480510423 0x254c0fb803b0d3a 0x7446e5420592ca)))) (q (q (q (w 0x22946108137077a 0x1edc443839f1d2a 0xa42d0831b06f2 0x16cc4a389e300a2) (w 0x5402688670bce 0x504189421392c2 0x8141098952845f 0x130c20484e0840b)) (q (w 0x7dc4ad8323128a 0x19ec1bc816b0076 0x196c2e28cc90bf2 0x13402880290636) (w 0x8bc0be416b846e 0x22840f68ebd1542 0x354c73742139106 0x179c1098c2103a2))) (q (q (w 0x2e0c5c280eb0972 0x2418d83790cca 0x144014804d0dae 0x8140b585c50d32) (w 0x167c3b5829a8427 0x2c0c62f8417105a 0x5ac10981f70076 0x8dc01485f90cb6)) (q (w 0x13433d80511992 0x393a0b5c2050b8a 0x15b427542138756 0x142419c8015045f) (w 0x205440d875f16b2 0xec0048a891042 0x13418d83790d4a 0xa0c1938440846f))))) (q (q (q (q (w 0x504252821b069a 0x2740f88dc70dca 0x2ecc56b88428483 0x3ac25c88a10482) (w 0x207c2848a0309da 0x7dc0048a891036 0x199410186a50076 0x8dc0148677009a)) (q (w 0x1714102816b09fe 0xfc4180895a8483 0x1f4401d877b03ee 0xde40f582b917b2) (w 0x70c01d4247809a 0x70e02681f70a42 0x70c129c4b912b5 0x70e0148247108a))) (q (q (w 0x22144228b4b11fd 0x264c076870b040e 0x29444ad85e70b66 0x227c6e342478b8a) (w 0x90c14186ab0436 0x171404e85210622 0x131456342599146 0x14dc12c884503d6)) (q (w 0x91c0fb803b0d3a 0x80c1208a510386 0x4f20b5c16b040a 0x1104417413d8096) (w 0x1124500828103d6 0xe940738525082e 0x14045ef8299047a 0x80c2e2867700a2)))) (q (q (q (w 0x24310866510a6 0x81402686a50076 0xce20e1c16b10ca 0x206c3af8509045e) (w 0x8be2f386b51042 0x20543b589a106e9 0x8dc01442419042 0x8140b588650386)) (q (w 0x100c4a184fc8387 0x349c27580a106aa 0x2684284882f18c6 0x12dc264862b0ef6) (w 0x205440d84b1097e 0x1ad407b8b131042 0xa402885010bce 0x1a9401d80090ace))) (q (q (w 0x540e1885117de 0x8140b5886b10ca 0x1714026835307ea 0x1dac09e849a8013) (w 0x231c6098a8b1042 0x3aea00ac379077e 0xc841b1413d863a 0x5ae1a983f506be)) (q (w 0x70e02683bf0075 0x816169888110e9 0x259211bc6770d25 0x19ec46e823702e2) (w 0x1644ee417191de 0x70c1d9817113c6 0x1b544ee41718012 0x91e0e1817113c6)))))) (q (q (q (q (q (w 0x134477837f0759 0xf7a12cc6d512ca 0x211a12ec8070652 0x229473681f1040a) (w 0x19c4193843084bf 0x204c11189890cda 0x2dfc0c1826704ba 0x221c40081130e7a)) (q (w 0xbfc03e820510ea 0x1f64a388ef12ca 0x8163848d7f04b9 0x251c12f807d108e) (w 0x19dc3708b670b4a 0x259412382590052 0xef445281710daa 0xecc0e188ef06fe))) (q (q (w 0x80c004804d0cf6 0x131c1e3407d90ce 0x179c17f8205108e 0x25945b280290b6a) (w 0x221a0b8c94711de 0x9745bf811300aa 0x22945c888470e12 0xbfc026837f02e2)) (q (w 0xa433b8b67128e 0x23bc46e896516ca 0x1540e88c6280ab 0x23bc46e896505fe) (w 0x179c20484de80ab 0x25942dc87270ee6 0x134477837f03ee 0x1f4433805513c6)))) (q (q (q (w 0xbfc23840558012 0x13400488ef06fe 0x8420b8c0550076 0x70e02a803b0d3a) (w 0x247c18d837f1299 0x70c3708029040b 0x24477807d0cf6 0x16f402a803b009a)) (q (w 0x1ba02ac17112ca 0xc6c1a983f5010e 0x4cc138406f996e 0x21e352803a80fb) (w 0x12ba099c055009a 0x12c427441718856 0x3a9427680d10f52 0x2e6405881a501d6))) (q (q (w 0x6342a386c506d2 0x7bc0ca82030d4e 0x32f462d858a81a3 0x7bc4e78805012a) (w 0x123410f8c2a8387 0x2e6416c8619012a 0x135c31e81c30752 0x34470780b30a3a)) (q (w 0x214c41781ef02e2 0x80c0998a0f0e16 0x1341a98d5500aa 0x179c2da82ff0c42) (w 0x2442c8b650052 0x2fbc5b640958b86 0x2442c8d55012a 0x256026835300aa))))) (q (q (q (q (w 0x219404a84b910c5 0x21642db846e812b 0x183429440d18012 0x136c352803b0daa) (w 0x7ac41780d110c6 0x154026867b154e 0x34643785bd0406 0x1a9415583590075)) (q (w 0x13402a835307ea 0x5c615a8a248267 0x12c436a860d0bd2 0x214c5ec8b130076) (w 0x355402a82030cca 0x16f4004804d06a6 0x254432886f01a2 0x134352805481a3))) (q (q (w 0x7ac26d882e8387 0x79c43581330a02 0x190c258864505d6 0x179430685bd0daa) (w 0x3440e1803b11ba 0x355404a886f10ca 0x154004804d06a6 0x3461df8204812b)) (q (w 0xfe2099cdd10051 0x381c31a41c38a8e 0x1ddc33b87fb16ce 0x16d42f383ef0052) (w 0xdfc04a82ff16ca 0x1341de800911da 0xea108c05503b6 0x256c02a81f71826)))) (q (q (q (w 0x127c68e42118422 0x70c30683d30c96 0xec17586d507f2 0x23b402a82050c5a) (w 0x16f410888a30012 0xea0e1c04d0636 0x1341d983bf0bd2 0x1232102c5bd00aa)) (q (w 0x1341a9867b0f86 0xba2123c0550012 0x184418480bd146a 0x37443678d8d1732) (w 0x91c3388c2b1026 0x7c4442811317da 0x2e0434e88451162 0x1b845b381f70076))) (q (q (w 0x8140e180290cee 0x80c1a9867b0b7a 0x23b41bf809500aa 0x844451804d0012) (w 0x84625c89448387 0x2d94014867716ce 0x2447681c312b6 0x164c65741c3812a)) (q (w 0x3f2123c37f16ca 0x3f60f88d7f0e12 0x253c42689971789 0x1c2c42142599942) (w 0x3f412c85e70972 0x15402682470052 0x97604a8b671942 0x344c3468e7f07d1))))))))) (q (q (q (q (q (q (q (w 0x182a12fcbf11856 0x9a40228b070caa 0x97c103851704c2 0x34fc31784b70bf2) (w 0x361c3b987350fee 0x15e403e84b90076 0x1341bf81c300aa 0x2d9401485e705fe)) (q (w 0x1f602a85e70e16 0x46e2a985270235 0x159403b84f502d5 0x153c3a88445087a) (w 0xdfc1a983f50a4e 0xca425240779c82 0x13ec08e843b1b0a 0x46c0f1888f00ee))) (q (q (w 0x1e2c3e3881f1c82 0x29a43bd876b1342 0x1eb43d187a913fa 0x17bc2f881f117da) (w 0x11bc014825915a2 0x25c44a7806f0812 0x24650825d00fa 0x2d9c02681c300aa)) (q (w 0x12e44754077812a 0x1dc12cc8f700fb 0x1de04a8b670012 0x2d9425c82550a19) (w 0x1f62f3807d06fe 0x223c72081e30235 0x1dec3c587c7103e 0x1ea44fe8a690226)))) (q (q (q (w 0x13b420480290f5a 0x32844b880eb048e 0x1dc03e88f7129e 0x154004804d16ce) (w 0x1f8a03bc1c3012a 0x13fc3b980eb13e6 0x1bc0f68a19168e 0x1a241068caf048e)) (q (w 0xc6c0d7897111ee 0x1c2c3f1406f996e 0x8bc4ac8a4301d6 0x2d9425c8e4b170a) (w 0xc6c65b806f0bce 0x13403b86770052 0x70c04a80550012 0x76c142406f835e))) (q (q (w 0xd4c4568c35077a 0x76c09b8dca80ef 0x1dc5b28897077a 0x40203bc31b196e) (w 0xbfc507407d8986 0x19dc5b3807d11d6 0x2402a80950386 0x12e4450407d809a)) (q (w 0xa433b8b6700fa 0x1540e1806f00ee 0x1de04a804d0012 0x1da03ec37f02ad) (w 0x134004807d0c42 0xef46c482aa80ef 0x1bc4b888ad0a62 0x2403e835307ea))))) (q (q (q (q (w 0x1dc02681c300aa 0x1a742978ae68013 0x70c02a81f70076 0x21a004c009040a) (w 0x1540e1804d03ee 0x21c03788ac810f 0x15403b800903b6 0x15620488ea8013)) (q (w 0x72a037c1e314cd 0x1d9203bc0bd07ba 0x62403b83691732 0x2c41b44087821e) (w 0xc4a04ac077034a 0x40669d80190026 0x23b208dc7d101dd 0x3ec5a241c39cae))) (q (q (w 0x1dac0398ac2840b 0x1ee43b888150e1e 0x8be0978da917a6 0x1a52123c1dd1429) (w 0xa433d86770b86 0x23b401288f684ab 0x70c4a9402591e6 0x2b445db81648387)) (q (w 0x4bc1a98b9303d2 0x2a4c08d425d80fe 0x974642894e8237 0x251a12ec3531726) (w 0x70c12c825d13ba 0xa40288009009a 0x2ef4682425d84aa 0x18cc542407380e6)))) (q (q (q (w 0x20041388d4109f6 0x26ac67289a10e2e 0x1cd4399873b0e7a 0xbfc097835307ea) (w 0x1a141208a3e84bf 0x9061a983f50642 0x33944d08d4114f1 0x58c388870f1356)) (q (w 0x99c114824101e2 0x1ce09780730bc2 0x2c9a080c01d0201 0x15d412d841f0a72) (w 0x23bc1c1822f01ca 0x1a74135894712c2 0x2e4c01483f50386 0x144004825506a6))) (q (q (w 0x97434786d50076 0x14602680290cee 0x109a0b1c1271af9 0x1e0c54987b91002) (w 0xd4c1fa8ec102b2 0x1ac17f812f0702 0x2e3c12b86fa80d7 0x1cc0358517171a)) (q (w 0x179c2da82ff04be 0x2ec2035c12f0702 0x1b24240884709b6 0x183402c86690766) (w 0x233433d86d503f2 0x254c09785c30702 0x275a02cc04d0012 0xf24416876b194e)))))) (q (q (q (q (q (w 0xe041a983f51736 0x922039c3bf0d3a 0x2dec6b98043058a 0x2dac3b88cd1054e) (w 0xd8c3b189a51356 0x15e42fc84e50446 0xefc34e835307ea 0x56620b85390a7a)) (q (w 0x2e6c03988371059 0xefc072822f02b2 0x259402c803b0d3a 0x25842bc88ef00d6) (w 0xe0409785c3086a 0x1660048953009a 0x1fac3a0840d1835 0x14f429c86210b76))) (q (q (w 0x1adc34e80e50dae 0x2da2035c35307ea 0x329c1b1804f19da 0x206c3b58bd30a12) (w 0x305c0978821102a 0x6f4452404f8702 0x15e4292804f0a7e 0x221c21a88cd0052)) (q (w 0x25941c0812f048e 0x384440a8c16809f 0x1ef2027c965009e 0x29e424b804902c6) (w 0x1c5c57984fb1b52 0xd7c3b1876919ca 0x15e402786510d3e 0xe044b0835307ea)))) (q (q (q (w 0x211a027c12f086a 0x1ee4182877b0402 0x112429284f70502 0x8f407383a5082e) (w 0x13c1de88a517be 0x1ac01d81f712ca 0x1641288033161e 0x170c0978247110e)) (q (w 0x14044a98381086a 0x19ec2bc88cd12c2 0x19dc0048153009a 0x2132019c0510052) (w 0x31fc004404f932e 0x2e4c018802880b3 0x24019804d06a6 0xfd4036403191da))) (q (q (w 0x164028406b86a6 0x7dc5ec803a80b3 0x7a4026838112b6 0x5aa036c0090066) (w 0x6d43a889a50aca 0x2f3c2ac84770e1e 0x1eb43dc87d109d6 0xfe447b89711526)) (q (w 0x19407f85250a5a 0x1e2437184730076 0xfd42bc812f04d6 0x7a4026838106a6) (w 0x1b603680330012 0x205438c89a1179d 0x332c08d40739042 0x7fc45a802500e6))))) (q (q (q (q (w 0xd4c1fa857903d2 0x4bc019806d0c42 0x9602680090702 0x17145878df300c9) (w 0xa4004867b004a 0x96019806d0c42 0x19ec0148df3161d 0x19603686210b8a)) (q (w 0x132422489eb1089 0x2e64589823d01ce 0x32b2039c6210a16 0xda44e288a301d6) (w 0x10b4272821705b6 0x1294121891114f6 0x179c039898d1302 0x13402c838103d2))) (q (q (w 0x171428580330012 0x1b43108051004a 0xa433b80650076 0x221407d8c268067) (w 0x9403680090066 0x245a680250062 0x1f644108b768013 0x9619c875b0ebe)) (q (w 0x3182018c2731bbd 0x291a019c55d0b4e 0xa0410d8a7f04f2 0x28c2e780091c46) (w 0x7bc0a3843a8077 0x12dc2968550809b 0x1662a48a5c80a3 0x196118823308b9)))) (q (q (q (w 0x1c643e888b501dd 0x2c4a036c3b503d2 0x1ce1dd83b5055a 0x1c3c0048d3d11e1) (w 0x23cc4bd8c8a81cf 0x1894225411b91ce 0x1ed43bd87e50b1a 0x11c002811b0f72)) (q (w 0x23c2002c1570092 0x23c2002c0050012 0x11e47b80090b4e 0x1e24073800502c9) (w 0x4b400081e902ae 0x1d0a000c621008e 0x268c0144005966e 0x4745058b74808f))) (q (q (w 0x19f4251404991ca 0x47409780e791ca 0x1a8c52288e48237 0x1b5447b861b07ee) (w 0xfac1d986d30d9a 0x244798157117e 0x1bb438841598cf2 0x120c0db80cc82c7)) (q (w 0x62415887990122 0x2cc0d381ad15b2 0x286439b416b911a 0x3344758207023a) (w 0x55c0488d510082 0x35ac0be40cd8166 0x10cc0b58489019a 0x118400488f1111a))))))) (q (q (q (q (q (q (w 0x21e40ed889703a2 0xccc0f5883903c6 0x24dc68640cd91da 0x33142928e4f0392) (w 0x62415987b112fa 0x11d447988e70f32 0x21e40ed889703a2 0x55c5c2810703c6)) (q (w 0x23c420e8b0311f2 0x35ac37288ed0012 0x20e40ed889703a2 0x3340a9895903d6) (w 0x21e40e8843a82d7 0x6d60f5883903c6 0x6d40dbc11d0e05 0x23c4066895902d6))) (q (q (w 0x3360a988ed0012 0x204a0b5c1b70875 0x35ac3cc81790652 0x19dc00488f102d6) (w 0x25643f1416b97da 0x20e4066802902d6 0x78c0f5889710f2 0x54c47681d103b6)) (q (w 0x16942f3870a819b 0x19e46e286e111ee 0x7c441c8ba511f2 0x19dc06688ed1b16) (w 0x47407341b58052 0x39e33b86290cca 0x130c41c80731409 0x1b5447288f701fa)))) (q (q (q (w 0x280447c852d18ea 0x107411b8b03069e 0x225c0da88eb1b3e 0x55c473802901ce) (w 0x334476800911e2 0xc6c22c83aa80e7 0x51c6bc88e51c9e 0x23cc0ab88e7023a)) (q (w 0x6f622c8212836b 0x5f20e1c31b0556 0x72644b8a43036a 0xd0c592869f0669) (w 0x3d408381c90a62 0x55c0398e4b170a 0x24478847511e6 0x27d2039c0cd11da))) (q (q (w 0xeac472804311ae 0x2e1452181c3036a 0x23cc0ab88e71c96 0x6d644b800911e2) (w 0x116408fc40b023d 0x19443b58aeb1342 0x2b1c3e887c70f8a 0x117c72784c50572)) (q (w 0x10741a78a010a5a 0x2bac72d811e8393 0x1dc43b989a51342 0x20e40f8816b02b2) (w 0x1d4423081570392 0x19dc1a7852d08be 0x6d40148c7511ca 0x149447988e71c9e))))) (q (q (q (q (w 0x225c58188f908ea 0x256420e8a010a62 0x24478815300e6 0x1332039c8ed019a) (w 0x156c69a80690002 0x1e7438c87c502ca 0x13f43a087b91342 0xcd42968e4f16a6)) (q (w 0x1e246bc80ff01e2 0x2e1c33b811b0dc6 0x239c039885903d2 0x23c423a88f302ae) (w 0x154a000c8ed0012 0x2e1c0b089b50092 0x1eb438c815703d2 0x27f43e38a97112e))) (q (q (w 0xa2024c8ed09da 0x38c408840698226 0x1eb43bd815711ce 0x26844bf8a69103e) (w 0x1f1c00488f10f46 0x3ac47684ed13fa 0x44c5c2802880e7 0x216403981e310f2)) (q (w 0x55c00080eb0092 0x21e40f1805a8003 0x25fc5c280290226 0x1dec4d087c7103e) (w 0x1eb43d189fd14d2 0x23c40ab88e709da 0x16e47680eb0012 0xa2039cd290ee1)))) (q (q (q (w 0x6740e640cd98f2 0x3ac0244111839e 0x298a02dc05b10b2 0x1b5433b8325175e) (w 0x370449d845a8227 0x5661948028823f 0x21640c48d6b0dd5 0x5ae0ed81e9112e)) (q (w 0x58e0f4816302cd 0x346420d82a51751 0x1f8a0cec1db163e 0x2e9458181eb083a) (w 0x6bc0f6805911f2 0x2d3442c800911e2 0x7260ab8e4b10f2 0x18a409a83ab0339))) (q (q (w 0x36744ac419d970a 0x225c02c81c911f2 0x55c4738b4d033a 0x149400488f111e6) (w 0x51c61288588393 0x239433e8aed023a 0x149402c88f90d4a 0x1660e480290cee)) (q (w 0xa402c80e7112d 0x23b402d80010392 0x674073802880b3 0x55c47388970a62) (w 0x2fb43cc40e791e6 0x7ac41c81e910b2 0x134c12c419d81ce 0x1d340ce8c1515c2)))))) (q (q (q (q (q (w 0x39c23580bf06ee 0x21e402d88ed00b2 0x21640f5883903c6 0xf3c067419d83d2) (w 0x1b5413741c98396 0x1a9447c86791276 0x2b7c15088e5072a 0x72e43c80091166)) (q (w 0x1b4c49d863904dd 0x116459b874a839b 0xf6c1f488e51512 0x194433c81cd0766) (w 0x154466886b116ea 0x1dcc3b187c7103e 0x12c42758aeb14d2 0xac402080d90806))) (q (q (w 0x3d40e582a3056e 0x2f45cc8029170a 0x69c0d285110392 0x55c0108091015a) (w 0x20e400488f11166 0x23b40738879031a 0xfa459b83028083 0x13743b987630c42)) (q (w 0x36427f89590566 0x24478815702f6 0x393a0bdc8591072 0x23ac6cc84470bde) (w 0x6941e7817b013e 0xeac15180b10e9e 0x270c22c8b85144a 0x3a447280290632)))) (q (q (q (w 0x143c3cc818f02d6 0xaf41d980b9017a 0x1046b58afb038e 0x22cc479815711ce) (w 0x20e40e8800911e2 0x6340f4885903d6 0x39c0f1887908b6 0x16c000819d11da)) (q (w 0x27f425e40b980b2 0x2941f58e4f0ee6 0xa41d988eb0556 0x1bac57d8a8d11ca) (w 0x1e646b584e7031e 0x239c062888d0082 0x290c0c688f302ae 0x23b407381af032a))) (q (q (w 0xae402a83ca8083 0x14b46e288eb083a 0x239c35282ab11f2 0x140c00488f111e6) (w 0x28141d9826e818b 0x31447c88f70cf2 0x20e463388e50d4a 0x290c00481570082)) (q (w 0x23b407381af032a 0x33140178c1881d3 0x268427584ed097a 0xbe3e387c513fa) (w 0xa45df83a90129 0x393c47b81b50daa 0xae432384c31072 0x22cc47988e70ab2))))) (q (q (q (q (w 0x39c0d781951486 0x2c0c47c8a011b3e 0x5ae00488f1083a 0x23941ed814715f5) (w 0x23e4353816b005e 0x239c20e8b031402 0x63400488f111e6 0x1304589416b81ce)) (q (w 0x2e140e1817b8bde 0x20e447286770052 0x25640208c6701d2 0x239c0a98a4302d6) (w 0x2447888f302ae 0x65447680e7035e 0xf844d0886c8083 0x1b42b287c502ca))) (q (q (w 0x4bc45a81fb01de 0x30e40f7809480db 0x23dc06286d51072 0x1245c3867700da) (w 0x4bc47c81ff0cf2 0x23cc0ab88e704d6 0x39c0c681951166 0x316476804110b2)) (q (w 0x1e9c5ba86a70da5 0x46c28d8d7907ae 0x1245c38677064a 0x23b442c80e71166) (w 0x31447280e98cfa 0x1941c840c58082 0x2efc1d982a31a66 0x1b447b86d50d9a)))) (q (q (q (w 0x7fc47c86790d4e 0x19dc08d88e50382 0x3a421a80ff01e2 0x3142808049170e) (w 0x239c22d804110b2 0x23c445988f302ae 0x10647680e70012 0x133c2e481711b81)) (q (w 0x268a062c6130daa 0x19dc00488f1064a 0x23940ff806c81d3 0x23cc0ab88e701d2) (w 0x1b65c386770236 0x23dc062870311d5 0x46c6bc8b7500da 0x21640248b870cee))) (q (q (w 0x23b400488f11166 0xa462986488093 0xae40da84b11072 0xa440178e4f0ab2) (w 0x239434d82bf0556 0x2e7436488eb144a 0x184c36a80c51b82 0x23c445988f311ce)) (w 0x6bc0ca8a430012 0x36c67901ce 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,112711216930856),(1,1842008535035191302),(2,8032601757910752933959974668091436),(3,1603338648525807652),(4,231),(5,1805979735667294212),(9,119860593524869),(10,38386973828454584030527509),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(18,3984965125072392437796),(19,1603340847951192069),(20,1474612),(22,15975357797225420202022),(23,7159953064510787111588457475489847),(24,69826572509278),(25,7584145476),(27,972885831676248197),(29,7969898762885242626201),(32,4503205024968272024290914411544608),(34,125732122554532722414747655),(35,9002812830075377737780),(36,512557957015320492186943160352),(38,6752224489640379424901),(39,8855337954478413062225),(40,1585329197751656527),(42,109962437632040),(44,122606821580840),(45,92368976748584),(47,1400681610680401961),(50,2150190453584585946951140925186069),(52,86321931657268),(53,34156065550746200398290969),(54,23295369886964987993512006082528576523170132328480),(55,436893148883689492),(57,176480139853886),(58,1012719579636335992036730863641),(59,77077212143019243320066193),(61,279805883643345840009258369041),(62,11274756151),(65,178283314408939000453610389508),(67,5172564149018489470253818430251153),(73,62870636635070971340005509),(74,347124904149781452896249896242654462771345),(82,119989097609474737965539360),(83,17594132340741),(90,381133865048005235161100188365071239602201),(91,2693440830085643051028),(92,92365486620705),(96,36059163474342033440765002573530923145),(97,113260906135695),(100,9371851293243634425982),(101,140753999036468),(102,104465886789684),(104,69822679785513),(105,2302079),(109,7969817685996046852244),(110,1540284404982276118),(111,53331481927712),(112,6936696433976968110220),(114,572008835561480217),(115,6198817658877904609320),(118,62128917127197),(123,486442092177580064),(126,72543518985556547006005393),(128,131956026753228),(132,15717068780756244143063044),(136,67102393467518591308046478),(137,77077913330975872629620884),(140,53332152672281),(141,604169449263375725463628619799),(143,5192928282312693328252705994694696),(146,53332085645337),(153,103366039601204),(157,83569393975337),(158,51177427936562260286568372912303284230),(159,871608923411475773052359835680),(167,711652314142908550),(168,905324141086974097),(170,55315034432642562874875929),(171,11274756136),(172,12013690932),(173,7708187255892936298190171066007581),(175,144128933447761928),(177,3578920581017521782792),(186,74357940894789401106915465),(189,53331481591825),(194,69825498693664),(200,2676414771986259238377135594900756256647168142),(201,4482878044082744748514611005898892),(204,549469943885013024),(207,7261870192367526728186649626689543),(208,4888610422728648514998616997470353),(209,134155989614775),(212,56630687899689),(213,3991974965117418947939198830384207515460091908),(217,4169355996368008847368),(218,4427045046812072757511373355459939637011939358),(219,83020040822857),(222,1182079707976110946377330707888855978778968085),(223,22817251353),(226,57430950143215849929097358),(243,436893148078538781),(250,1103482525362364551),(254,548888),(255,265743168031686678),(257,1335320),(258,67077457289241),(260,732877430173990796885817081864),(264,13422698582),(266,10773132750418941878276),(270,12685050012),(271,94569275629700),(272,98967590576260),(275,31435871776152142173732896),(278,17614360195764927671581866038632030212),(282,7261830578286269596025549368918039),(283,140753998905525),(290,22817611796),(291,30788271939606),(293,7708187255892936311700969948119069),(294,1035923583082487942),(295,1035927981531652230),(297,16106831945),(306,135252682399907),(310,13577312604388730724400),(313,25703735409),(315,463901001746087977),(325,18611342099260499994968271632409772081),(326,311992928758686608703401328670),(330,69826572509239),(336,102266259734690),(339,14020966714974388289581),(341,262472608248006008348652863516),(342,34156176199688194714189870),(345,3416137),(348,193520556646417),(349,8744801622820511883400),(352,16442597417),(355,13577312602188096593959),(358,30789345812512),(359,59485508672314747383504830901214847042),(360,3113211),(371,131957436235919),(374,11806488195116269117472),(376,15089914065744040394769),(379,123625283051928447866822660),(393,80273342496881),(398,1387141124581662756),(410,262474421489161483201370275844),(411,24093122673),(418,69824827408415),(419,103366241058964),(423,436899197473046560),(424,18740416487087378012569622),(427,47283899277337),(429,886464203882927368394676707396),(430,1130507421997170850),(435,1715930838636224580),(436,77075699505508196780597405),(438,104465886920854),(443,1810639),(454,508966134272466969),(459,77077876126700309735440414),(460,7969898751339229552775),(464,140753059111093),(467,34155954870289456265691158),(469,1787965339506745350),(471,62128917159968),(472,92364748529701),(475,1751958533391613983),(486,572004985190408223),(496,1823994134646661126),(498,1035925232349929606),(499,884804),(505,80273342496835),(506,1491011),(507,122113314206249756526043168),(509,887298196832829572),(510,896305396087570564),(511,119998505561550017840734212),(515,508963387641200657),(521,13423386756),(522,13691822212),(524,100065759117365),(530,2629759),(537,126457663250566),(543,3449113),(547,884809),(549,1441205210830995481),(551,97019507009774634582351879),(554,7707583076476418110140600786935814),(555,131951596798005),(556,3800421123141765840903),(559,15053020595190753755202),(563,4685981958111478079561),(564,4169428079254102941764),(569,436900846740365337),(574,11437260581316170539046),(578,5172633491494854327308035040927906),(579,572019281995743280),(593,9076897063191639670932),(594,131951194325124),(596,38552277347015212295478140490153599112),(597,20737237012),(604,925769),(606,22817644617),(613,2150173129678439523142843855552528),(620,72845344589573134576918664),(632,59380607778836),(633,1603343596999467044),(643,31435871780660138639409159),(644,3449173),(645,1966243),(646,7379368705414207340568),(650,2629913),(651,59380607516692),(655,67076719624221),(656,1085460430070161553),(657,56629748072468),(660,42540468488705584999613937695572877457),(666,12986944721041146249247),(667,69827176439839),(669,13577312604388730871825),(673,31435871731103500307996679),(674,108210667240147475103080480),(683,279808000370424893023302664236),(685,193520556703769),(687,1884387),(690,1819512527802261548),(691,3691421725),(699,59487334326893186170286620833573822562),(701,2531401),(704,3579060194257116930079),(711,38387453520365542636445737),(714,1441182670305599513),(715,463918595274211350),(718,1612349146650828841),(721,855784545185898643),(735,3468379728164115685401),(739,76775866442592144233513108),(745,14093884496543895789647),(752,10920940896786646900744),(753,1603338648525545477),(762,16108069068),(763,32644797411105990808772644),(772,13503584177088541343790),(779,10330428898801078157332),(781,1080995317645164718),(783,1144045712428351662),(787,1396146123605008409),(788,53332152672278),(793,13577312602189103489072),(799,886396504000112941366606348311),(800,1144000075715223573),(803,1585320400316342304),(806,86871083057185),(809,9002835366219214913669),(816,1153061707238465599),(818,53332152868895),(825,59380608065609),(831,72845455265533977341075592),(836,8855139778498864259122),(844,17181769944),(849,12685009052),(850,69825498636343),(853,815235655193903190),(857,549496335720882217),(862,860288146155643045),(863,9371770235597569949822),(864,9408663735840825090183),(871,11275640973),(877,31434580319405102453825568),(878,1769950938648330244),(880,135255501242549),(881,252219172996694036),(883,1823994134176776196),(884,1842008532686258180),(886,229251932921876),(887,486419549638770717),(889,16576921696),(890,824242854582845526),(893,15237262836703147900950),(897,56630687899670),(898,2400525),(899,15089778950056423038980),(900,7969808679346279424133),(901,508966138500882449),(907,3514649),(908,3547417),(911,2892061),(912,2891849),(913,3547421),(914,69825498636313),(916,6383334645262242160775),(919,15089828501747556081668),(926,3547433),(929,1783483730447679532),(931,1819512527466643500),(936,14942340130748496445506),(943,3547445),(950,140750978621593),(951,13135117661176617934889),(957,3547457),(959,99135754568056224505733137),(960,3209985700643312181268),(964,436899197472735254),(965,3481929),(966,3514697),(967,231455385731122),(970,80273342496875),(971,103366375415941),(976,62128917299231),(978,140204109078697),(979,1108016912255041711),(983,105015844151461),(989,900800198816596040),(990,2555846082366163931527589801771038),(991,1143994578694602878),(998,14130701413602044723238),(999,80273342496854),(1002,3416421),(1003,3449189),(1004,3481957),(1006,176477455302678),(1007,31435871731112847163572232),(1011,53332622925856),(1014,15089733919008555704326),(1016,819735405523927094),(1020,279807698323500495343442067494),(1021,3481969),(1022,1035908187637710950),(1026,684627416702812184),(1027,80273342496864),(1029,657604719426961424),(1033,9002826357370625622153),(1036,3210048751589394890783),(1045,1603372184637374567),(1048,85771571437601),(1061,14647034586384019038212),(1066,689131017068421206),(1071,69826572509254),(1083,14094753694022032097327),(1097,3113051),(1098,711649014467035166),(1103,689133764974657566),(1109,13208422760010325221414),(1112,549492485014355997),(1114,62126165434400),(1116,77380661294713593589498018),(1118,1148553161286230248),(1120,684627416702812213),(1121,8560262138234951344264),(1122,7424248318089935564405843016663078),(1123,69822679785510),(1125,1035927981732978822),(1127,53332421566496),(1128,508966135279198240),(1129,70126184012810432111771782),(1130,1076464776828543126),(1132,9408663734191759048854),(1133,999497),(1140,57179973951496),(1151,6678505071188846551193),(1171,139651399532613),(1177,3800421132487614603289),(1178,1441205211233714205),(1179,14647106643980540108804),(1181,9445881518898898518175),(1183,77078245471472032650027189),(1196,977373482948296728),(1214,1540287703718486089),(1215,1540287703919812687),(1216,1098981675319402643),(1219,7416311779893550694533),(1221,1107989974220185750),(1222,846776247090651269),(1223,210015244501054),(1226,4169428084752600719433),(1228,4169450606048332554276),(1229,1967609157000026101533576614035464),(1232,3383639),(1234,3383607),(1236,1720444883153903647),(1237,3416445),(1238,3121505),(1240,124826276857168573095288894),(1243,628946386297930151885222052014),(1246,1603338097092108329),(1248,62128917241887),(1251,3383679),(1252,1220716),(1253,1715941285204574270),(1256,3121509),(1257,58830851842089),(1261,11363446580124630360089),(1262,16106913865),(1263,6752283043033209102486),(1267,3557064724),(1272,229251932921897),(1273,1441205210830938129),(1274,1148518521434792086),(1275,85768349687833),(1277,1148518522240098454),(1278,3416405),(1280,436900846740488224),(1281,3514721),(1283,3578907068570915905565),(1284,1144000077460652053),(1289,6678482549341814923397),(1292,229251932921892),(1293,5866771764703841648776),(1296,15237289858851003580454),(1297,16576921686),(1298,1148522919883980959),(1299,3023207),(1300,572004985190219807),(1302,262470492037476332793191841836),(1303,9076622340864785694855),(1304,140751985369269),(1305,69824827088921),(1306,7047444454062500708488),(1307,1108019662241996953),(1308,85772108300309),(1311,25502253115),(1313,6198831172421740118044),(1315,8560262138234951237764),(1318,1603340847951962185),(1319,72845197002109746018394248),(1320,119307279974472),(1321,2924885),(1324,436893147877081117),(1327,1148522920622260386),(1332,3514709),(1333,65289410674552660413906974),(1334,84628017358716988960219143),(1335,3383655),(1336,2941285),(1337,1720444883154198590),(1339,140198672515126),(1342,60450091442404039577640985),(1343,8560262141533687447684),(1345,13577884560991651110985),(1349,3113087),(1351,3449029),(1352,8523063321),(1353,8782545827966073593255171086090265),(1354,571987942693027878),(1355,193520556761119),(1357,4685725226541284376608),(1363,86871619936289),(1364,831929559901757939104627621921),(1366,210562785665094),(1371,14130485214428430385174),(1372,2785357),(1374,3456759802610970288277086651833422109386784772),(1376,3449129),(1378,67076719624272),(1379,67076719509536),(1381,27985395820),(1382,100617461989524),(1384,2785353),(1389,8855148785700870807639),(1391,6752292051881731285145),(1397,3416132),(1398,74357940741665912788271252),(1402,5172633491494854327295388845072537),(1403,950345293483909252),(1404,227055460081734),(1406,227055728287799),(1407,3375226),(1409,69825498636358),(1410,2924617),(1416,53199193175658590463164552),(1417,59380138115104),(1419,1148555905367113890),(1424,131953610039350),(1425,3416084),(1427,262470492037476332790977044486),(1430,1148518522441482390),(1435,11437445227251558137903),(1436,208915397484589),(1438,73752444805181622010978437),(1439,1612349146651091017),(1441,30789882683412),(1442,8188166164),(1444,1441182670305599505),(1446,434201),(1448,77078245444448234050519202),(1450,572010484829044756),(1451,1040404),(1452,27716837426),(1454,9445818464106941120684),(1456,131954817998920),(1458,7583735849),(1460,30830486416546749686530052),(1462,62126165401632),(1463,22818234436),(1466,1144006670839177256),(1472,8006702132854585106449),(1474,3758530580),(1476,8855473044873370214422),(1477,574473699432943061508901879940),(1478,3375124),(1479,7248175124),(1483,14610298737421724516418),(1484,851279847053607069),(1485,1720444884832075831),(1487,9408965512754617630815),(1490,69825498636320),(1495,1098977826827509908),(1497,900799097895395409),(1498,7969700589106596290696),(1500,855784546662342809),(1501,3481897),(1504,1585320401456832537),(1505,884756),(1507,2301972),(1508,15237474523479364001817),(1509,609136019573621941037767655577),(1510,9408947493956786569375),(1512,13208337187768711651407),(1513,227054990180374),(1516,69822746910752),(1517,9408965508355497320607),(1520,2287648496959243993120),(1522,62870636653085369849487502),(1523,71946757446614276297152795970126667808),(1526,716156463324733575),(1527,85772108308513),(1528,138000857333908),(1529,1107986125592977431),(1530,104465887043719),(1531,92364748562485),(1534,140203907547305),(1536,52896666541324006669254792),(1538,9408663735841026490518),(1539,69825498693663),(1540,8187715613),(1541,1080973869248733255),(1542,62128917127200),(1543,53332152991775),(1544,139648580722783),(1545,8523620383),(1551,103366375415972),(1553,4169401049957945049117),(1555,925716),(1556,1220721),(1560,1040432131183132807),(1561,572024228724072473),(1563,62870636594538024132477063),(1566,9445881521099733065791),(1567,74357424264358147099312296),(1568,1107986125795221654),(1569,1612349146718330918),(1573,131951059410985),(1574,572008833883701280),(1575,195720653889604),(1577,631422264494694302494345109649),(1578,1612345297286537254),(1580,69824827088918),(1582,6494006103054195196039),(1583,1720444884026662999),(1584,62129387094084),(1585,62126568112160),(1586,1842034377115516977),(1588,210015244632126),(1591,72845455265533977341075596),(1593,1148518522240098457),(1594,1148518522441425049),(1597,11437373169657520111647),(1600,2150158270771006118241827769647145),(1601,252219172996677640),(1605,123314603042287727034376258),(1607,1585320401255530527),(1611,1441214006923960352),(1612,943343559232885840658659852310),(1616,131954817966121),(1619,11437260579666835742739),(1621,53332622442516),(1622,2066283051829241782292),(1624,97318054699140),(1626,13208337187766832390185),(1630,62871559003799854209179781),(1633,1585329197751574560),(1634,1540287703248609302),(1635,84627500849882925092773910),(1637,3113067),(1638,229255758544932),(1639,11437373169657520111635),(1640,3113019),(1644,549496335721177165),(1646,2271892346101135253292025345753104),(1650,3416141),(1652,1711563578450518093),(1654,22817218565),(1660,8486204919017993150497),(1661,72846340826363998915141768),(1662,1441221703706804256),(1663,108312969494662),(1664,11806168438992969998368),(1665,1441184320109936671),(1669,119687788577355255106830352),(1671,515044718975996963971539378321),(1676,436900844659933216),(1677,1819512527466668073),(1681,716156463525953632),(1682,77076400387152422738755614),(1683,53171412006152339592386521243666800672),(1686,54709649410832983379918876),(1687,14631461015),(1690,14647043593583743614985),(1692,1085487370991116421),(1696,25502253147),(1702,633902378359595187678180262094),(1703,1540281106178498585),(1708,1144014372185038888),(1711,1144006670838726688),(1713,549492487161618457),(1716,7969898762884168753285),(1718,2531455),(1721,2576128491667288936085707345477676),(1724,436900846740176918),(1725,436900844458475549),(1727,972864940955279495),(1728,13208377720165357969481),(1731,3416177),(1733,4381498180994645698677214113071144),(1735,62870636653085369849487496),(1739,824256600089026713),(1740,56631157776457),(1745,46527969929404608068507939381226709000),(1746,508960089374793760),(1748,1540278906014588953),(1752,10330613560679451508756),(1753,972861642218995745),(1755,193520556818461),(1757,31133049917337438513209366),(1760,9445881516149314142367),(1761,9445881505702342811801),(1762,1148552061573071049),(1765,2287648496959042617366),(1774,119687567288493311217147970),(1776,11274756149),(1777,169328482099220),(1780,140203907424409),(1781,170982246203442),(1782,11437553313642615029782),(1787,604180028581931131156804321428),(1790,59243416400319521383055493),(1794,72241878047170969931948228),(1797,86871083065377),(1803,9002826357370961207429),(1808,1585329197751713865),(1812,262470492037476332792856092678),(1816,436899197472735252),(1821,262470492037476332790507159556),(1824,99135754568063921825587268),(1829,3758530589),(1831,119687567288493311217205314),(1832,1711537186949996580),(1837,1540278906215915527),(1839,1040457),(1842,1720444884228038718),(1843,1603338648861311012),(1846,725163659088871452),(1847,725163654659670032),(1860,69822679785520),(1866,707149264137011296),(1868,326710787595978910934708934924408722735250),(1869,860288145685758111),(1874,6678405983748827086872),(1887,824246153117728864),(1888,1842008533156143110),(1889,46246947236024008235532309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2752312 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbe261802f0ab1 0xbc47589591b15 0x239c63a88e50556 0x54c00488f111e6) (w 0x2e5a017c1af1486 0xebc0da8e4f0fce 0x1b447b802f0052 0x39c0d788f311ce)) (q (w 0x1246af848f032a 0x10447680e706ee 0x402d80590172 0x10636a8dc0805f) (w 0x55c024c11b048d 0x356202cc67711da 0x24d2036c3b31772 0x23e45ba806d00e6))) (q (q (w 0xd3c167406d82ae 0x37c1138aeb0fc2 0x23ac2d2841d00aa 0x19e436a8de90d22) (w 0x16442c806d0d6e 0x23c447380290cee 0x23dc47680e70012 0x2944d2800480ab)) (q (w 0xa8c3b886510d42 0x289449a88b111ca 0x1b5408f83b307b6 0x22cc47981570cf2) (w 0x23e2002c00911e2 0x23dc02a8005174a 0x1643c88ed01ce 0xbc43c81571c95)))) (q (q (q (w 0x349c49b87dc80ab 0x149c29683351c9e 0x1f9c19a8a0080b3 0xebc08180f300b2) (w 0x1eb42968be680b3 0x1642768cab1c62 0x1b463a88e5075e 0x23c4479815711ce)) (q (w 0x16601488ed0012 0x19dc02c804910b1 0x21e400280550052 0x23b407380b9005e) (w 0x60ab800100b6 0x24ea002c7970051 0x8c373402f87b6 0x59c0cd812b0242))) (q (q (w 0x1c6439183f702c2 0x13b2011c1dd0ef6 0x6c414640498f5a 0xfac30b82f3071e) (w 0x1dec45a80230b2a 0x77439181970e32 0x124391819a8047 0x1661d4802880ab)) (q (w 0xa202dc2170051 0xd34014406d8692 0x2964c5802880e7 0xa205cc34b0051) (w 0x263401440c5868e 0x3a608b802881cf 0xa2077c10f0051 0x4540144103821a))))) (q (q (q (q (w 0x43e33b8028821b 0xa208ac21b0051 0xc9c0144117864a 0x47e19982208237) (w 0xa2095c3330439 0x2bb40144157983e 0x5c65cc802882d7 0xa20c7cacd0051)) (q (w 0x1b84014419d8742 0x69e63a8028834b 0xa20d8cbaf0051 0x310401441b5980a) (w 0x70e59e80288383 0xa20e3c8130051 0x35a401441c997ea 0x5560aa80288397))) (q (q (w 0xa20e6cdf70051 0x314c01441cf9c2e 0x7e6384802883ef 0xa20fdcb2d0051) (w 0x3a9401442018b8e 0x85e1b480288427 0xa210dcd2d0051 0x2604014421d91fe)) (q (w 0x8a650980288443 0xa2117cda30051 0x24fc014423d9462 0x90e36080288483) (w 0xa2124c4a30051 0x2e04014425597e2 0x966329802884af 0xa20bac1750051)))) (q (q (q (w 0x8dc014425b8d56 0x3f607e8028846f 0xa2043c0870051 0xec0144095812a) (w 0xa608980288077 0x96a089c6f502f1 0x9760be8181011a 0x1f3a12fcce51459)) (q (w 0xcea131c14d0296 0x46c33a426981d6 0x350412f426b8d52 0x5c212fc5e71356) (w 0x2db203bc09500ee 0x199c039409583c6 0x3ac039426f8cae 0x64e0c981ac84e3))) (q (q (w 0xfbc09f8c8f1901 0x76c3b987870f8e 0x6b65a68864827f 0x251213ac22b118d) (w 0x27cc4228151137a 0x208440d877b0fae 0x1a745a688650d62 0x9d448b8c131146)) (q (w 0x255213cc8ed1bc2 0x9e613c82858012 0x154c25d852b0ea1 0x17ec2c742878ab2) (w 0x35b419d4289877e 0x561bc831b002a 0x1f6c0bc8a6916dd 0x81c08a8007113e)))))) (q (q (q (q (q (w 0x27418881f10506 0x2bac3e382b9108a 0x304c2d484091146 0x54c00a81a514a2) (w 0x25542ae85cb12a6 0x10941f6428d8012 0xc4442281eb0523 0x7c40c1429985d6)) (q (w 0x2d5c42280eb013a 0x304c3e388a30572 0xec4a2840915d6 0x1b5c14682990d0e) (w 0x544a983bf0d6e 0x2d7200ac95302a6 0x17e404e86450576 0x209c15c86bb108a))) (q (q (w 0x2bac2e582990f8e 0x251425c840912b6 0xefc34e80150eda 0x179c339401592a6) (w 0x28dc108403b8b5a 0x43c3d2895b021e 0x28c1348bb48423 0x2514528875f108a)) (q (w 0x102444288210a76 0x318437786b50fee 0x15742f385a71b0e 0xde44a9800912aa) (w 0x257451182110636 0x1fcc11188c484d3 0xd6c42280030a42 0x1f8459b82b9033e)))) (q (q (q (w 0x2bac3b187870f8e 0x2e142d484090aba 0x9a44ad8bfd14a2 0x288c10883790636) (w 0x254c494801512ba 0x1052001c00912aa 0x277c01b830d136e 0x304c45181471b2e)) (q (w 0xcc4ad8bfd12ba 0x197c0fa88d30806 0x29442e78a370146 0x244aa88c9128a) (w 0xc48b867d12a6 0x67e0f18c22802b 0xc44141820713cd 0x4140cf895b0b96))) (q (q (w 0x33c26980c283eb 0x44c01c8093009a 0xa0c10389e701d6 0x7cc2e583110a42) (w 0x5404e81f5110a 0x94c4a98003122e 0x1c8415c404d802a 0x254c00a804d108a)) (q (w 0x96c37a8a2e802b 0x922026c117021a 0x43c02682590dea 0xc48b867d002a) (w 0x25145288dc48007 0xc5b288ec802b 0x7441de8c62809b 0x24e00188ed05fe))))) (q (q (q (q (w 0x5a41b883b318c5 0x24c48b8117008e 0xb0417f800912aa 0x19e4026800311da) (w 0x340c09f404d83a2 0x10241668aeb0ee6 0x43c00a85b101be 0x8ac1de807d17c2)) (q (w 0x244aa892912ae 0x24e4a9800311da 0x5cc0b781b111b1 0x19e40878237022e) (w 0x1f1c1438d1a8187 0x27c436d857b063a 0x89c0618bf70762 0x37a44a285b10812))) (q (q (w 0x256c36a8093122e 0x24a44648957009a 0x23b44a9800912aa 0x301a026c1d10006) (w 0x1344ae81af1822 0x1f468c404d92a6 0x7c442282fd03a2 0x134451800311da)) (q (w 0xc64503409392a6 0x211417e81a718e6 0x221400188ed03e2 0x254c02688a303da) (w 0x292061c093122e 0x257413c8c4d0766 0x245c33e81470186 0xbf40e889530126)))) (q (q (q (w 0xc47681f1108a 0xa42049c04d1146 0x74413c80a50766 0x23b40f8884505fa) (w 0x51c33e89530006 0x642061c04d1146 0x1b4c36a82e705c2 0x370c336832b065a)) (q (w 0x257463983db13ea 0x2433e81470186 0x24c292804d1146 0x37a415c89448127) (w 0x2f644ae809512b6 0x2d243bc8a0303a2 0x2214049891700fa 0x7c442282fd03da))) (q (q (w 0x134451800311da 0x2c144de404d92a6 0x244aa8de9128a 0x2d944ad800311da) (w 0x254c13c895d11da 0x81c13840938006 0x8ac03e8a94812b 0x70c48b83190187)) (q (w 0x304c451889f028e 0xc476800912aa 0x24c4a9810f009a 0x288c36a82368227) (w 0x1340be811312ba 0x2152089c95b0126 0xd8209fc1c702b2 0x45c48b822b00fa))))))) (q (q (q (q (q (q (w 0xb420b4c8ed0632 0x28d43ec86cb103a 0x1b3c0b88e670c2a 0x5a40398133040e) (w 0x1d8c09f8179023a 0x95c2048aeb108a 0x13446486790daa 0xc47685b1021e)) (q (w 0x254c089800912aa 0x44e049806912b6 0xc7c17a84bd1459 0x2a5453985d304c2) (w 0x1424115807d077e 0x206c48b873d138e 0xb146cb8821102a 0x4cc10381711516))) (q (q (w 0x24a4464895700e6 0xc47685b1021e 0x304c451869d00d2 0x254c00489550126) (w 0x45c0618916827f 0x44c4ae813f0632 0x255400188ed0126 0x30f462140c38012)) (q (w 0x2bac3b987e1126a 0x2a6c4ae86d50812 0x45c48b822b00fa 0x256c33383190cda) (w 0xc47685b10126 0x22140f1800912aa 0x24d2089c9530186 0x4fe03e859d0cc2)))) (q (q (q (w 0x96c06b805d03f5 0x22e4014830f02da 0x12c409f891702ea 0x1f846db85590a4a) (w 0xacc42287730f8e 0x19e436a823704ae 0x256c087804d1192 0x255400188ed0126)) (q (w 0x30c44281e30012 0x1a014c11312a6 0x14243eb8245012a 0x43c2ae8a8b1036) (w 0xc47685b10126 0x2574089800912aa 0x1f455b40298052 0x245c1e289a90456))) (q (q (w 0x257408e86f5113e 0x294400a825d0396 0x25544ad8029128a 0xc47689530012) (w 0x56049810f009a 0xef4115807d06a1 0x1bd444f891703b6 0x294412e81cb023a)) (q (w 0x1340048955128a 0x5417f89530126 0x5425c800311da 0x154c38f81968007) (w 0x600088ee802b 0x22aa014c67d0349 0x12ec21e404d858e 0x8c024407d880a))))) (q (q (q (q (w 0x2bac2b78a188127 0x1e0204ac9ab0d6a 0x2932061c0fb03ba 0x52c0a741138b52) (w 0x4fe0e480cd094a 0x1ca0a7c2830001 0x13a0b4c10302b2 0x363c10b404f9766)) (q (w 0x2b2a0b7c67f03ee 0xfac6e587730ca2 0x196433680b882eb 0x22e04580008323) (w 0x5c20cbc27f0001 0x45c132836f0472 0x2b404880ce8387 0x5240a182df112a))) (q (q (w 0x297c0e18bcb06de 0x4cc0d8824902e2 0x86c4198069021e 0x1adc08b8353034e) (w 0x3002099c2030d02 0x201410b80ad006a 0x84c0a5818f0362 0x43c0e480cd06de)) (q (w 0x2fbc1ed8681022e 0x7ac0998aa7105e 0x80c0e881e303b6 0x64a0fac8670267) (w 0xa4c02c80b101c2 0x3860e988a480b3 0xa3c02d821d110e 0x4cc0d380e08327)))) (q (q (q (w 0x8a444340e183ea 0x6d40a180e1100e 0x69c09982030326 0x63a0c9c1f50486) (w 0x22520dac10d022a 0x9220e9c80b03b2 0x50c0818681021e 0x90c0d381b503a6)) (q (w 0x22920c9c1f50326 0x2c4461f41b5834e 0x24452f8bcb06de 0x201c03480ad00b2) (w 0x5240a18887108e 0x69c1018681022e 0x64c07081b503b2 0x1660e8813303ea))) (q (q (w 0x15c0bc8069110d 0x1640e081fb049a 0x4cc0fa819301c2 0x33202bc68103a2) (w 0x7540f488a507b6 0x43c0e3405980ae 0xf9412680bd019e 0x2b4074814d022e)) (q (w 0x1a0408b836f1d7e 0x70c07340bd87b6 0x229475f83db017a 0x2f63408887108e) (w 0x162067c3571289 0x7a40ea81dd017a 0x15e0e8805703ca 0x2a9c45281d510cd)))))) (q (q (q (q (q (w 0x201c0f1801e80b3 0x78c0ed8872803f 0x2fbc4fb8866817b 0x15e004805681c3) (w 0x15c0ed8c5912cd 0x81c2cb88a081cf 0x240c784ff114e 0x51c08e816d01ce)) (q (w 0x76c44a40e78006 0x382c3264133900e 0x5b407381f882db 0x51c0a481430266) (w 0x78444340e783a2 0x70410e8831108e 0x5e4048803504de 0x54c10181d1021a))) (q (q (w 0x19f4100413381ce 0x39c02b816d821e 0x6d60758b568327 0x64e02b89670326) (w 0x2214286841d16a9 0x30c46bf888909fe 0x2f44188891003e 0x45c07580690206)) (q (w 0x4cc073815300ae 0x15c0c9816d03c6 0x7a4423401f81ce 0x7ac43340bd905e) (w 0x1ebc62e40e783ca 0x5c4058880702ae 0x3a6c1e880e901de 0x3340b683730382)))) (q (q (q (w 0x4ce08b88cd0cfa 0x1ca462e8cb102ad 0x3a410981710162 0x5b41b981c11d36) (w 0x7a4101867d019a 0x15c0e881170266 0x39c05e8059032a 0x30041b74057803e)) (q (w 0x2b474d8171006a 0xd60d880b900e6 0x84c402810f0cfa 0x2b60ca81170406) (w 0x43c33e80e90069 0x2b40f488cd1d7e 0x2f402b814d0296 0x74408b805901ce))) (q (q (w 0x7e00f80e1003e 0x187c33c8b4d0195 0x12942e482970c86 0xd61fd80090406) (w 0x1efc0c2852f0f9d 0x80c0f480350daa 0x104c26a880707f6 0x10542458461094a)) (q (w 0x15e2e68000806b 0x2f2017c681005d 0xdfc144405981ce 0x2f61c080c2815b) (w 0x1212061c2330a0d 0x6c04340cb853a 0x3060bb80c0810f 0x1da070c69d10ed))))) (q (q (q (q (w 0xe142c0407783de 0xd4c53b88d881cf 0xd740c84133822e 0x5b633686590362) (w 0x20bbc69d1811 0xc2c00041918b96 0x70618680008327 0x20e1c2190001)) (q (w 0x173c000405b80b6 0x7461888000838f 0x20e9c3070001 0x27400041d5860a) (w 0x2860508000813b 0x2051c0a30001 0x23c0004097812e 0x45608a8000811f))) (q (q (w 0x20ecc2390001 0x26c00041dd8476 0x78611f80008137 0x20fac27d0001) (w 0xa0400041f984f6 0x7ee128824c8003 0x1742100c251043d 0xe04549421184a2)) (q (w 0x58e1c381628427 0x85e02b80a119f5 0x866051805708a5 0x157462a8a71000d) (w 0x87627f8a468437 0x1b5410fce5f0f7d 0xff410c86990f76 0x54c10180350322)))) (q (q (q (w 0x1f41674035894a 0x1f84296852700fb 0x16a41598d990f0e 0x1eec101c41d1606) (w 0x201c01a84ff0f9e 0x243fe831307e6 0x1f3c0d487ba806b 0xd400487fd09fe)) (q (w 0x11409e84ec8433 0x1acc3af850901c2 0x206c3b988270f9e 0x8342d5855d1042) (w 0xfcc1c28a8b13e2 0x1efc34e80350f2a 0x1a6400487fd0daa 0x1f3a070c4a50432))) (q (q (w 0x38401487f10d4a 0x1a6436a88070f7e 0x1f3a070c219094a 0xd400487fd0352) (w 0x129407085c90f76 0x38633c88bc806b 0x87a09ec0351181 0x43c252819101c2)) (q (w 0x243fe81a9027a 0x3845d287be8433 0x1eec2e4813d021e 0x201c10c81e9094a) (w 0xcd201ac035100a 0x13ac6d4855908ee 0x3fc3d687b90fa2 0xe2c371821301e2)))))))) (q (q (q (q (q (q (q (w 0x84e0f4812f0f12 0x1f3a03ac38100e9 0xf842764035806a 0x87e00489688433) (w 0x3942114c4b70a69 0x1eb4534875f103e 0x36402980d48473 0x3560a0803480a7)) (q (w 0x12c42bb423b828a 0x17c63d423f8fc2 0xe3202fc22b077a 0x71c34a42438bce) (w 0x7ea128c10f049b 0xcb41b9837105ba 0x23404c88070286 0x1f7a129c67d0012))) (q (q (w 0x50c19683730446 0x19c0458097100e 0x257c2d4867d083a 0x6440cb42578012) (w 0x3154627822312ca 0x1e8c3d48a6f0fb2 0x3ac2918245040e 0x1c0c204811d02fe)) (q (w 0x91612b800912be 0x1a5433c8e5f12cd 0x6444ee4259821e 0x9664a3825904b7) (w 0x5f40c0808b1d29 0x3a5404b818284bb 0x229412e81451a46 0x159c40c88871cda)))) (q (q (q (w 0x246412c83790636 0x257c4a3841d048a 0x232c0cb42458012 0x6dc4af4259829e) (w 0x1c0a0dbc9470012 0x244af8947026e 0xdcc35e8000826f 0x764150425d86da)) (q (w 0x236452f832b06da 0x8d6395823484c3 0x1f4c0838a6f0355 0x81c02d80070a46) (w 0x53a0d5c5a90aba 0x2774132c1910382 0x4d409881ab04d3 0x259c13082570e06))) (q (q (w 0x229409b8919068a 0x251c20e88cd125a 0x4d60db800912be 0xcb40d5c1e10069) (w 0x313a138c9fb13ea 0x25942048c5514e2 0x88c127808b04ca 0xa3c4a3800912be)) (q (w 0x6440e081f4849f 0x18cc44987bc8383 0x26843ff84bd09ee 0x1e143c689fd1356) (w 0xc0426384430f0e 0x24b4033809d108e 0x4d40d7841d12c2 0x244af89470b5a))))) (q (q (q (q (w 0x211c204840684f3 0x259413c81f90326 0x1adc138824f0382 0x6dc4a3800912be) (w 0x26c457f41f9826a 0x93c1df81c112ca 0x251c004895f1232 0x93e0fc89670d3a)) (q (w 0x257c0e0885f12c9 0x1f320e0c9670012 0x9ee2d68e650bf6 0x9ec4b2825704c9) (w 0x78440385a30766 0x259c12781c10446 0x257c4a3841d03f2 0x2b7a0e0c1350012))) (q (q (w 0x397c4a341f983b2 0x315401687e8849f 0x25840c880e1021e 0x44212bc00912be) (w 0x268402e84f70a4a 0x378c0bc87551d2a 0x159c76188871cda 0x5cc0e24111835e)) (q (w 0xa8408d807300da 0x201a02ec1dd00ba 0x444087805d02d2 0x289412b896504f2) (w 0x7e448c824f12ce 0x251c20e88cd0446 0x6dc122800912be 0x65a02ec1c1026a)))) (q (q (q (w 0x5a401a808b04b6 0x1b602e8947021e 0x44676184ab1bc5 0x244af829504f1) (w 0x304512896682e7 0x7d417581d31d12 0x6240b989650322 0x444045809d100e)) (q (w 0x251c4668567110e 0x4d40d781b7048a 0x1b6036805d0382 0x1b448c8e9b06d9) (w 0x6dc46681c100ba 0x2c14003405d826a 0x257c4a3855d0b52 0x17602e82070012))) (q (q (w 0x1b7409b8a6f0469 0x3d476187d30096 0x1c0c29180070436 0x81c08a855d0b52) (w 0x257c4a3841d125a 0x25c01081b70012 0x9a4130400780ba 0x1074466834512ce)) (q (w 0x65a025c00912be 0x1b60c8826503f2 0x233402588a513ba 0x17404b81b7128e) (w 0x96c12c404b800e 0x3404b80070096 0x1e004894700ba 0x26842fc8b9f09f5)))))) (q (q (q (q (q (w 0x313c2f387d30ff2 0x259c6f489650b4e 0x68c452865918b2 0xdac175867d028e) (w 0x53c12c855d0446 0xdc01f811d032e 0x257c00688d30806 0x13fc0e380a30012)) (q (w 0x2e2c10e4037800e 0x71c051800903c2 0x28c10e404b89fe 0x12c12c8063038e) (w 0x71c0518009032e 0x9440da86f28097 0x40bf82af023e 0x29fc219806300c2))) (q (q (w 0x71c0518009148e 0x1c01b804b09fe 0x28a408e8db2800f 0x9d448c8a6b18b2) (w 0x25944438de912ce 0x6941c28b651c96 0x13fc003800912be 0x12e0da817e806f)) (q (w 0xf43ea876f04dd 0x234c67f87630806 0x348c0a2814106c6 0xf34452804b023a) (w 0x24641bf822b077e 0xdc33c867d12ce 0x13fc003800912be 0x6e412a86d2806f)))) (q (q (q (w 0x348c0e5810d0376 0xf402f88a4807b 0x17dc3fc82070bf2 0x259c33c8b650bce) (w 0x13fc1bf822b015a 0x17244b282ff0b4a 0x244af855d000e 0xdbc11f8998807b)) (q (w 0x297c103803f199a 0x45c08681cf00e6 0x23345b285e7021e 0x244af855d09fe) (w 0x1504018403f8cfa 0x201c452803f12ce 0x24640a48143028e 0x1694004895f007a))) (q (q (w 0x1c01b85c912ca 0xc4614817e8063 0x13fc01b85c912ca 0x43c10381688063) (w 0x25945b285e70bee 0xdfc004895f1bd2 0x40c0ac81cc806f 0x348c27f8277021e)) (q (w 0xdc4b383cd114a 0x211c01a837f05fa 0x94c04f80991232 0x244af8031011a) (w 0x6a44a34031800e 0x244af80070062 0xc604e8178800f 0xde27e849709f5))))) (q (q (q (q (w 0x11f201ec5690d69 0xfe17a8d1b0aca 0x16c01a8a5f0391 0x2bdc120404b822a) (w 0x4fc1ec86c302e2 0x1760ab818f021e 0x13c4154847f0aad 0x1fe434f86a10a2e)) (q (w 0x88c175820500aa 0x3a40cb814f110e 0x63c075805d0136 0x1c43388cd125a) (w 0x169c310855f0aba 0x6742f3800912be 0x5b4120405d838e 0x4fc1b780e303b2))) (q (q (w 0x16c0258a5f0266 0x67436b805d022a 0x23340aa8947038e 0x45c33e800710ce) (w 0x242af895f021e 0x246400f838b0c42 0x1c43383870702 0x384519896680bb)) (q (w 0xe1c087838b0322 0x29202fc00710ce 0x45402d8ebf1d36 0x2d5c4b34061919a) (w 0x3ac087819101c2 0x17c4528061031e 0xe0448c838b0cfa 0x17e0038867070e)))) (q (q (q (w 0x17602f805d12c9 0x784047825d032d 0x2360c880e080bf 0x23e1e1860518d1) (w 0x7400c80130069 0x22c04b813c8027 0x76541894a8033 0x117a04cc00712a5)) (q (w 0x7c42e409f98ca 0x2ec08040a583d2 0x14e02980d70166 0xdb44c3810b0355) (w 0x28c1ed814702f2 0x17ac35a40ad83da 0x962059c893172e 0x219a031c19700c6))) (q (q (w 0x50400c40998132 0x64c06c40bb8306 0x2d42058c1ef0162 0x30614783d911aa) (w 0x330c1148c8f0169 0x151c0c68076816b 0x28940c98be481af 0x1b3436480bf0942)) (q (w 0xd205fc50b1a9a 0x4600d8011002e 0x4a00bc2ff0895 0x280c05a401b89a6) (w 0x36637d8b8c816b 0x2c5a071c0110541 0x440b841018022 0x47e00885288223))))))) (q (q (q (q (q (q (w 0x3a6a099c01103ed 0x4403b41358022 0x4de008816e80ef 0x1b2025c0110095) (w 0x44130406d8022 0x30600880c0827b 0xca008c01101ad 0x42c00c40d78806)) (q (w 0x246a00cc18102fa 0x1fb40b140d181a2 0x14b4727845f1a6a 0x42e20e81e9069e) (w 0x4fe54589ad1c41 0x1f1c40f80510165 0x2ce2758aeb14d2 0x28020a0caad0d71))) (q (q (w 0x83411c414383c6 0x1a84458415595a2 0x58e3a88a2d0aca 0x322c2c1869f0f1d) (w 0x4e417b802d16d2 0x1442a888211036 0x1f1c35a84fb09ee 0xc6c04a85e70f62)) (q (w 0xde45c2810701ea 0x146230861a805b 0x222444884671105 0x4fc4a24169911e) (w 0x2da09fc95b12ba 0x26544a840b785fe 0x4fc0c2896f12f2 0x130c563416d8012)))) (q (q (q (w 0x14bc34e895b128a 0x5b209fc95d027e 0x25420b6c13f0a5e 0x5b40b4897901da) (w 0x5be004813f02db 0x2644b38a91110d 0x5b6004816c82e3 0x221443281df027d)) (q (w 0x218c2338870827f 0x5bc0ef8cf910de 0x5c4004813f02d2 0x5a40f1816c827f) (w 0x2409f8003000e 0x5a61bc8688827f 0x24820b6c31b01da 0x1320b6c16d01da))) (q (q (w 0x1fec6c082ad0aae 0x1a7c35085ed14de 0x36943e287cb0c9e 0x77c2ac8ac71626) (w 0x255443284c30b5a 0x244ad80031252 0x1f1c323810a809b 0x50c3768123025a)) (q (w 0x25c449e83871b76 0x3e4004896d1816 0x134076886f03be 0x1b4c0608e9881db) (w 0x51c336832b065a 0x14c44568c7307b6 0x25b460581430a4a 0x5b402680ed033e))))) (q (q (q (q (w 0x13609f86790012 0x14b422c84051c51 0x26542348b850a4e 0xc6c261888b10fe) (w 0x3b6004888906f2 0xcb40608e9917b5 0xf6c0a3866d0656 0x14c443980c198e6)) (q (w 0x2654085c0090a4a 0x2d3442880ed10fa 0x134442888f1112 0x220a026c13f0012) (w 0x92a076c04d0ace 0x8c3b987c71042 0x149c29683870dda 0x253c4a589250d6e))) (q (q (w 0xac005402381f2 0x1c8c38d833f0336 0x4b409481870ebe 0x1f4432886a10246) (w 0x1f9c6b18d79002a 0x3e40ef80231782 0x2e4a2892510c6 0x149429880c11141)) (q (w 0x78c6bd40158012 0x3b448a800b002a 0x4fc02689451106 0x257c0978dba8017) (w 0x1442fa40158012 0x2bc33682c317b6 0x27ec14781930386 0x2dc004813d04e2)))) (q (q (q (w 0x4740948847114a 0x4ac02e8dbb00f6 0x16b420e80f90a4a 0x24644b2800912be) (w 0x251c4a98887002a 0x8e005813f0132 0x1d541b8831913b5 0x47445283db15f2)) (q (w 0x19e402e8dbb0b7e 0x2464004895f083a 0x254c4438023002a 0x2c09f8099128e) (w 0x5600181ac8017 0x322c01582a90e0d 0x1544f384c9097e 0x8e0828a591c62))) (q (q (w 0xae27f81c70d31 0x2472026c06308a5 0x1461fa80230ace 0x144490831b02d1) (w 0x332a028c1e3002a 0x13b40118a69103e 0x2b6a011c1fd020a 0x1b5c0828cab18e6)) (q (w 0x19f4126802b0cbe 0x1944012406389fe 0x2f442668cd908f2 0x14c41db85550f36) (w 0x27cc6258151115a 0x1f1c3f0893507e2 0x16ac16689f10ee6 0x15740318385041a)))))) (q (q (q (q (q (w 0x8c4b6897110de 0x2c21a8009169a 0x560f18051002a 0x2e14016840d0379) (w 0x222c43f84350066 0x2444483790636 0x1e844394023910a 0x1b5c32f810b18e6)) (q (w 0x19f45b2802b049a 0x214427f802310fa 0x223c442800b169a 0x174725400b802a) (w 0x2e0058953110e 0x4a00ac00310c9 0x2ec00c402389a2 0x96457801983da))) (q (q (w 0x24028c4b91291 0x2fb46fe80d480c7 0x3ac10388a102f2 0x7cc27684f3152e) (w 0x14243eb8a03013a 0x206c40f84031086 0x218c35a80330e16 0x18c2f385a70076)) (q (w 0x2d3400a80990016 0x9cc62f406396ca 0x52c01a407b8bf6 0x6445340af84e2) (w 0x280c2768a9701d6 0x1ad440d881f0a12 0x2d9427f80090bce 0x2ba05bc00910d2)))) (q (q (q (w 0xb2057c271029a 0x11641d580b31bba 0xb621a831b06f2 0x20bc6fe87d71055) (w 0x1ad438584031036 0x26c2f385a70066 0x21c420c8853015e 0x309c01680eb00f6)) (q (w 0x26400a800b016e 0xce0318b4d03fa 0x226c0a480d711a5 0x13fc051801902fe) (w 0x3ac0e380090066 0x2c05b8c27005a 0x2d340fe8099002a 0x3ac00c402d80c6))) (q (q (w 0x21ac4548b4509fe 0x2c01685d50bb6 0x2d3404c80151382 0x2bd2016cb6500c6) (w 0x14944568e6f0d36 0x25f454b82b90d62 0x1ec43e3881f1242 0x2e145918a6906f2)) (q (w 0xc2019c96d09da 0xae408e884d1cde 0x1ec43e38cc5152e 0x25e401980eb0566) (w 0x654605894f1606 0x256c004896d0016 0xc6016896508ae 0x248454b80ad1159))))) (q (q (q (q (w 0x2e1459183790f8e 0x22b408e86288067 0xcc075801902fe 0x13fc01580a30dae) (w 0x115c4ad800b0062 0x253a018c02d12ca 0x256c004896d0352 0x822019c031005a)) (q (w 0x27cc55e803f0102 0x1dcc3b187350dfe 0x8ac04a86e70dba 0xe145a6831b08b2) (w 0x22b201fc10701ea 0xfc49080db01ce 0x3ac019843509fe 0x115c0188385170a))) (q (q (w 0x24f44b8895b12ca 0x2c004802d12da 0x10cc20884508017 0x104006809b0026) (w 0xbc1ed80af1a72 0x582009c1910012 0x1dcc38883eb17e6 0x180c2108140805b)) (q (w 0x14b4167402f8a7a 0x1e2c03e40318a4e 0xce293852d14de 0x15ac7208e5b1c51) (w 0x1ec42ed869f0bde 0x236c22382390f0e 0x2e142048ad1012a 0x2d3400a81fd06f2)))) (q (q (q (w 0x229c32f8c72807f 0x1f1c4b78a9701c2 0x102446d8aeb0d3a 0xfc00488691236) (w 0x2d3400a800b0322 0x7f400586210406 0x55201fcb4d002a 0x2d3404c803f070a)) (q (w 0x206c5478216807f 0x2e94545841700b2 0xfc43180991606 0x21c45a680150016) (w 0x2aa42a84041969a 0x1663cf8e4f0aa6 0x18e20685ef07cd 0x4c21183ff10b9))) (q (q (w 0x2a5c02c88530756 0x1ec43e3810712fe 0x21ac0fe8095170a 0x1b54004886910c6) (w 0x188401f80630082 0x1ee5a680150016 0x32ac09881070669 0x233c2988629181e)) (q (w 0x4c553885300fb 0x18c03d83790832 0x21a4431886b0132 0x2d3400a803f0012) (w 0x4e00580410daa 0x1144bf83ab00b1 0x18c04a87b10f8e 0x21ac5a185ab041a))))))))) (q (q (q (q (q (q (q (q (w 0x188401f8013070a 0x2443480150016 0x2d3404c8b4d03fa 0x2a2c1f189ca8027) (w 0x5434e852f174a 0x230c06d4041969a 0x105c45388891236 0x2c0c60981770d4a)) (q (w 0x25244b784ff0146 0x4c003803f0012 0x2c0c88b4d002a 0x7ac1d58d0a80f7) (w 0x2e942118ac5170a 0x2c0c297802f0082 0xfc0fe86210d3a 0x4c005800700c6))) (q (q (w 0x92017cb4d002a 0x1f1c0758641152e 0x22ba012c095170a 0x81c3e3806d152e) (w 0x248c05189e71646 0x254427f802506f2 0x4c0058007007e 0x22ba012cb4d002a)) (q (w 0x5fc00c811d0c52 0x28c01280eb0c82 0x1c01f895109fe 0xbc5a680150026) (w 0x544068401980f6 0x25244b788a71092 0x96009803f0012 0x1141d589d300b1)))) (q (q (q (w 0x94017c5ab12fe 0x1dcc3d887c713e6 0x8340738095170a 0x7f43108019070a) (w 0x2c0038063007e 0x665a680150026 0x31cc21183ff1229 0x2a5c02c88a10756)) (q (w 0x1ec43e3810712fe 0x7f43108095170a 0x197c4a5800700c6 0xac4a4819101c2) (w 0x4c00580190daa 0x2d3400a8009007e 0x22840ed807c804b 0x941bc891518e6))) (q (q (w 0x3844a4894b0cbe 0xfc00481910056 0x54009800700c6 0x2c00c86d5169a) (w 0x136c702811e804b 0x229c42485c909fe 0x19e436a80091292 0x13ac4f98403005e)) (q (w 0x8e43b987b10f8e 0x8340738095170a 0x18c00c8025070a 0x7f40058621000e) (w 0x4c01f8b4d002a 0x4e0ec836e8017 0x14a00cc4d70045 0x6465e80350112))))) (q (q (q (q (w 0x962c28b9a8047 0x8da015c223032d 0xd2017c00b0dae 0xf6c4fd814b0392) (w 0x288201fc00b022e 0x22c41f587710ca2 0x12dc0b1404183c6 0x1040f388b50776)) (q (w 0x8940b1404583c6 0xebc46784b7008a 0xbfc0f181e7116a 0x3b041198350808b) (w 0x7fc656845f0516 0xe0409383bd191e 0x7a42a9855b0926 0x2c0f7813680a7))) (q (q (w 0x75c38b80b480b3 0x175c64c8cca80c7 0x8ac1c0812f0426 0x18c3bc801680db) (w 0x289c2c440178716 0x762eb85d9003a 0x2e2031c00b00e5 0x2c06240738016)) (q (w 0x1f6005810280f7 0x562040c00b0219 0x2c10a40898016 0x2b6005810e812b) (w 0x46a057c00b022d 0x2c0ab40b38016 0x2de00580cc816b 0x44205cc00b02d5)))) (q (q (q (w 0x2c0c740bb8016 0x1600580048183 0x69a062c00b0339 0x2c0d840cd8016) (w 0x35600581ca81a3 0x4ca06bc00b0399 0x2c08440db8016 0x3b60058d2481cf)) (q (w 0x88207ac00b072d 0x2c11740f98016 0x416005823c8207 0x922083c00b0a19) (w 0x2c02341098016 0x42e0058254808f 0x3ba014c00b0051 0x2c03b40ef8016))) (q (q (w 0x3f600580fc80ef 0x21a034c00b00d1 0x2c07440878016 0x436005826a81d3) (w 0x7a087c00b0229 0x2c02d401f8016 0x12e005804a80b7 0x942030c00b00c1)) (q (w 0x2c05241118016 0x2e0058010814b 0x8ec01a807d02f9 0xd2008c39901aa) (w 0x22401a40d581d2 0x1b9c038815c822b 0x194459c874700ca 0x26ac21f835f194e)))))) (q (q (q (q (q (w 0x1dd41188233134a 0xfbc1a887710ee6 0x1c60f281ff0602 0x1b8a08bc1e51169) (w 0x150c08b856507c2 0x30da08bc1e5025e 0x20403780350962 0x7c40bc80eb00fa)) (q (w 0x152037c1d1013a 0x3bc06a40a98152 0x12a426c8d0e81ab 0x2f62077c1d109b6) (w 0xc43281e90702 0x98c09a80b68237 0x47e05a800500b6 0x2ec0ec83d706dd))) (q (q (w 0x19f460988a3023e 0x46e08d8917015e 0xc4328a911109 0x254a08dc9530236) (w 0x46e08d80030276 0x7b4008411f8d4a 0x226c094c4ff0247 0x612095c85d10fa)) (q (w 0x14dc095812d803e 0x2452095c69d0a3e 0x4ac096891b1b32 0x46c39280090a5e) (w 0x344100411f823e 0x80401c8c6e8257 0x30403980d10176 0x201cc0af015a)))) (q (q (q (w 0x941b1400183aa 0x1744d289c717a6 0x46c08f8099025e 0x18fc4c74025877e) (w 0x2dc1b983b30446 0x29bc33e80af023a 0x2ae46b940b7938e 0x47c08d8961125a)) (q (w 0x1a746f58dec825b 0x47c02e8099025e 0x8c455b41318236 0x4c418f812d011e) (w 0x1dc440a87a3054e 0x17401280e5077e 0x4bc004895f0aba 0x46c08f869d0132))) (q (q (w 0x1840da80c0804b 0x229401289190cfa 0x46c04c869d1866 0x68405d4061823e) (w 0x34403984db026a 0x58403c80eb108e 0x221c29280d302ca 0x1c0c12384fb128e)) (q (w 0x2bc4b289a1016e 0x7c02e855d015a 0x30cc45280251232 0x16ac08d80990d3a) (w 0x47c004895f00c2 0x29b410c874680e7 0x1c3c3d18cfd05da 0x1840cc80730ee2))))) (q (q (q (q (w 0x24b404c805d003e 0x246408d869d12c2 0x121a030c11f004a 0xdbc0e383b305fe) (w 0x2464057867d018a 0x310c4a38223004a 0x1adc36b8337167e 0x257c2d385fb0c42)) (q (w 0x18408f811b0012 0x1ab44e88112804b 0x18e095806280c3 0x1ce05d83d70341) (w 0x1da46728a0300a5 0x17c40ba40538ec6 0x7fc029862700ca 0x7a409383bd195a))) (q (q (w 0x23e1da83ea80a7 0x50a05bc10f04b1 0xfb2068c52d0842 0x15943bd8afd05e2) (w 0x13b405480490f46 0x117c3a886e901e6 0x78c467817b014e 0x136c20184a88093)) (q (w 0x28c0f8806f03a2 0xf4575405780ae 0x30c27e87b11356 0xf62ae81390846) (w 0x2c4c35a847706cd 0x5ec71d40a98bde 0x3c407f8789007a 0x14b40f4812f0dc6)))) (q (q (q (w 0x45c03840d388e6 0xf640094071825e 0x1152009c681015e 0x2f4c4d58ce5006e) (w 0x1dc43b9844f1342 0x286a01bc12f07de 0x249c03740e580d2 0x344024884f00ae)) (q (w 0x23a2024c0e51122 0x254426280578b52 0x19c04e80a3109e 0x25d4024406f804a) (w 0xf433288af0aba 0x244b7896700de 0x51405b403d804a 0x22bc037803d0476))) (q (q (w 0x6444b380150cca 0x244b7892307ea 0x13201ec02510e2 0x81c27f81c70012) (w 0x15c42b98403124e 0x179c35a881b0fae 0x25e42d3855d10e2 0x9401e800912de)) (q (w 0x254449384068093 0x12404e80a3109e 0x25bc438803d12f2 0x44201ec0250012) (w 0x27240bc404989fe 0x1c2c450884303e2 0x253c5b086650b4e 0x3662026c949122a))))))) (q (q (q (q (q (q (w 0x1e8c3d485a90066 0x12e4568896d1816 0x2400a8007009a 0x124056808d07ea) (w 0xce012803d0cf2 0x2ae444180f30669 0x149428480bf09da 0x13ec06e84fd1036)) (q (w 0x42c34687b10d6a 0x7c407e8d8704b2 0x210c0108081021e 0x169c385823b028a) (w 0x252c4a78b611142 0x19e402486291292 0x2b4046811d0012 0x8425c8b888043))) (q (q (w 0xcc08e80150132 0xf4056808d0012 0x2524023894e8043 0x12e402b896c8067) (w 0x1f404c804f0066 0x22c04e80350112 0x1240108067012e 0xf404686790012)) (q (w 0x7740004021815a 0x16c08780e3006a 0x38a000c0b30112 0x65c0a781dd0562) (w 0x2cc000807b04b2 0x60568009008e 0x20bc01ac0a11392 0x169c0e388670e16)))) (q (q (q (w 0x21bc2f3800910d2 0x84056803d011a 0x13401d8862809b 0x234010886910de) (w 0x860568009007a 0x201ec1d501c5 0x25e2026c0a1038e 0x2840f7800101de)) (q (w 0x22bc448884f01d6 0x46405e80d30dc6 0xfd40e3895d025e 0x841c0897503d2) (w 0x94491800912de 0x17c40328c828003 0x161c2c480610872 0x1fcc22f86090d3e))) (q (q (w 0x23c03a855b0a8a 0x1dcc38887c70fc2 0x89c06f804f95d6 0x249c4a8806b0b52) (w 0x25bc1c0855d0002 0xfd4004892312ea 0x6012802103d2 0x8c0c580b10079)) (q (w 0x2c03b80870032 0x149407581ef0142 0x11cc371888f109a 0x256c09780bd01a6) (w 0x25c44a78053115a 0x7a41fa800912da 0xe040568001011a 0x294c01340198042))))) (q (q (q (q (w 0x10c090808319da 0x3545e38db102ce 0x7a4422804d01d6 0x169c38583f50702) (w 0x9e00c85e70042 0x1b8c01ec3a7164d 0x4bc07b85430087 0xe041fa85a7004e)) (q (w 0x840f483af0bce 0x159401b40278032 0x14b40ff809f0ea2 0xa14239812f01ee) (w 0xe0445a83f5004e 0x840f483af0bce 0x3ac02340278032 0x20545ac8b450632))) (q (q (w 0x179c2ed821f1996 0x3dc0618042806f 0x25142ae85a7025e 0xebc01b80271292) (w 0xfd405680090bce 0x64010838103d2 0x221407d8092804f 0x150c01e4043804a)) (q (w 0x1b8c444812f0b4e 0x10c09780bd01ee 0x9c2f383af006e 0x2b400483810032) (w 0x6601081e907ea 0x71c38580351079 0x248448a8b210b4e 0x23400480191236)))) (q (q (q (w 0x13a00cc0ad0002 0x25c42ae85a9044e 0x303406f840912da 0x9e01281e90702) (w 0x640138c0d1241 0x240f48001011a 0x601083f5015a 0x259200cc02512cd)) (q (w 0x660568019011a 0x145c06c82070055 0x28402680eb171e 0x169c0978071108e) (w 0x179c4af896112a6 0x641fa8009038e 0x251c01083810002 0x9e00089190002))) (q (q (w 0x313c3e98bc912a5 0x400c895f0812 0x246401380090042 0x17c06a40018002) (w 0x433e80ad0172 0x43c0604021838e 0x840a686bf01aa 0x57a010c0250002)) (q (w 0x117c05380c70e5e 0x1f1c2ad847b19ba 0x34471889fd00aa 0x844488a09037e) (w 0x25744388119115e 0x25bc4a089510092 0x19f400f800912ea 0x34ba010c0250002)))))) (q (q (q (q (q (w 0x404065810d08d6 0x53c29282b101c6 0x14087809b1af2 0x22b44fd803f023a) (w 0x1244ad886f0232 0x4c046894f038e 0x242af80ad0042 0x433e801f015e)) (q (w 0x2d407c804a8043 0x400980ad0176 0x71c36b80c48027 0x9e012800112a2) (w 0xae4348c29008d 0x11a01ac0fb1785 0x179c05780ad1392 0xf401a8888807b))) (q (q (w 0x24024802b0bce 0x4c33e80af015a 0x40108621004e 0x25438280aa8057) (w 0x66c279853b0552 0x103c39187d70ff6 0x208440d881d081a 0x169c07586b509e2)) (q (w 0x25240198b611106 0x188401380130056 0x2bc05680090042 0x2572010c001003e) (w 0x1f1c3f085530062 0x400f80df15d6 0x25bc21a89271282 0xec01280210012)))) (q (q (q (w 0x94010800912de 0x154c018895a804f 0x37c57587c70fc2 0x244b6893d0812) (w 0x2b40468021003e 0x30340128001004e 0x86000801f0042 0xb2013c02512ce)) (q (w 0x28e402e802b9646 0x2bc024809912a6 0x9c009867d003e 0x844a380210002) (w 0x4e01080188003 0x4009803b12bd 0x102000c0090042 0x4e00083bb044a))) (q (q (w 0x36c02c84d90035 0xdfc680401983de 0x454031401b8002 0x860008091010a) (w 0x1784323801b1459 0x16dc5dd87790fa2 0x87c38a87170e32 0x331c4cd81ff0f12)) (q (w 0xe2c03f812f1266 0x6e00081e9024a 0x9e6668773192d 0x132a016c5b50001) (w 0xb4136863519d2 0x27cc00040318bce 0x13b42f180e68067 0x26944fe87d5199e))))) (q (q (q (q (w 0x30c01987710ee6 0xce000855d0456 0x4c06880a902c5 0x40f188cf059a) (w 0x41c589f28027 0x33441168266806b 0x26ac56084ed19da 0xd43b9877513fa)) (q (w 0x32d201dc07905fa 0x1f8466782671096 0x97c3a187630e6a 0x17f42fb820b041e) (w 0x157411587f90bfe 0x106000802d0bce 0x10451f8afd1029 0x42f382ff0aba))) (q (q (w 0x403c81b28083 0x1fec6a780308087 0x1ddc4d087d51356 0x10c64b87710ee6) (w 0xc600082ff003e 0x7c0608207004d 0x4a444840278002 0x19940098871115e)) (q (w 0x25044ba837f00da 0x25bc0d489510b56 0x4012895d0012 0xd428a81028087) (w 0x19f400f80ad00f2 0x293a01ac0010716 0x1407c82010192 0x2b40f78073016a)))) (q (q (q (w 0x11e000802509b6 0x7c0578a090055 0x401288710716 0x3ac2928caa8057) (w 0xac0f78039008e 0x22bc01a884f09b6 0xa427f88710232 0x10c491801f0cfa)) (q (w 0x259c0d489510b92 0x4004896f12ba 0x1b4092402b804a 0x16ac01d40358002) (w 0x38201cc001059a 0xee01580ad0b92 0x2e010800b0031 0x220c08380331086))) (q (q (w 0x218c4a588a10026 0x26433285ab0352 0xec01580ad002a 0x41a983f506fe) (w 0x33c01a8a7c8033 0xfd401d80190b56 0x2a00cc00106a6 0x56c424888900d2)) (q (w 0x1f1c40f8e410efe 0x21a4453877b0f16 0x1eb43d489fd14d2 0x16dc568801b0cca) (w 0x257c14289490812 0xd4c1bf83f50032 0xec01580ad0012 0x3ac084400b8002)))))))) (q (q (q (q (q (w 0x14c43148cab023a 0x6a448a80ed003e 0x5404c86930a02 0xac36a8679015a) (w 0x66000800b0076 0x245c00dc1a91229 0x640a98501020a 0x2c01d802b0daa)) (q (w 0x2a5c45340198002 0x14045758c730f8e 0x252405781050812 0x644af82851236) (w 0xac36a803b0016 0x22a4020400b8012 0xd4c1fa837f115a 0x10444740198002))) (q (q (w 0xd4c1fa837f0026 0x25c2009c0010b56 0x640918013006e 0xc00384ff0cca) (w 0x102009c00b015a 0xd400a886f10d6 0x16ac1a983f506fe 0x1044b240158002)) (q (w 0x4c00a896112a6 0xd4c1fa837f0016 0x13fc00840138002 0x21a40f488d08023) (w 0x222442481ef0022 0x179c02288a70e16 0xa144b68665005a 0xfd4009895f043e)))) (q (q (q (w 0x2c004835306fe 0x2bc49040138002 0x4740758d8701ae 0x2a5c3148cab0f8e) (w 0x13fc05681db0a62 0xf407a40158006 0x66012889b115e 0x2484590870b1079)) (q (w 0x19f4066802e803f 0x6400881f1003e 0x1c27f85ab002a 0x4009800b0006) (w 0x6609d80008023 0x7e437803d10b9 0x8644d803d1159 0xe2c4908b2111a1))) (q (q (w 0x2f34011402b8002 0x1a8c3d382d503de 0x141b7884d03f6 0xf6c01c800f001a) (w 0x25e449e8971007e 0xac057867d007a 0x7c1c581190042 0x400480a50032)) (q (w 0x3a401f4005804a 0x9c4528887001b 0x25941c580310486 0x24b404c89531232) (w 0x16ac002896712c2 0x4c21a800b0022 0x229a002c0250002 0x246c4b780cd002a))))) (q (q (q (w 0x2222007c0250012 0xe3401388a7001a 0x3c434838b002e 0x25bc4b6802d0bce) (w 0x24c44af821f1236 0x2c0048013000a 0x253a002c0250002 0x8ac00e81a90082)) (q (w 0x360008ca106fe 0x6a44a7803d1229 0xc00381fd001a 0x4002800b02a6) (w 0x64006801a8007 0x2462003c00107ea 0x1c04c895314fa 0x84400185010052))) (w 0x4004800b000a 0x4028896c8003 0x4800b000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h32 h41 h42 h44 h46 h50 h59 h62 h64 h92 h96 h107 h112 h114 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u57 (R u50 Z2951 50) 57) 62)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),Z2814⟩,⟨⟨Z163,Z3948,Z163,Z163⟩,(R Z1040 u92 92),(R u37 Z1915 37),(R u121 Z3038 121)⟩,⟨⟨(R u42 Z475 42),Z4038,(R u42 Z475 42),(R u42 Z475 42)⟩,(R u32 Z1202 32),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3359⟩,⟨(R Z616 u92 92),(R u32 Z1400 32),Z2604,Z3645⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,(R Z934 u114 114),Z1782,Z2859⟩,⟨⟨Z186,Z3969,Z186,Z186⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z515,Z4061,Z515,Z515⟩,(R u57 Z1251 57),(R (R Z2379 u112 112) u126 126),Z3454⟩,⟨Z705,(R u85 Z1490 85),Z2645,Z3696⟩⟩,⟨⟨⟨Z87,Z3905,Z87,Z87⟩,Z971,(R Z1842 u44 44),Z2905⟩,⟨⟨(R Z349 u69 69),Z3991,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1112 85),Z2026,Z3239⟩,⟨⟨Z539,Z4101,Z539,Z539⟩,(R (R Z1314 u30 30) u58 58),Z2401,Z3519⟩,⟨Z769,(R u32 Z1561 32),Z2680,Z3756⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3927,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1011,(R u101 Z1889 101),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),Z4016,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1168 85),(R Z2061 u112 112),Z3321⟩,⟨⟨(R Z588 u44 44),(R Z4135 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1365 u59 59),(R u50 Z2542 50),Z3572⟩,⟨(R u32 Z791 32),(R Z1603 u96 96),(R u101 (R u85 Z2745 85) 101),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3840,(R u1 Z15 1),(R u1 Z15 1)⟩,Z894,(R u50 (R u42 Z1726 42) 50),Z2830⟩,⟨⟨Z174,Z3954,Z174,Z174⟩,(R u21 Z1048 21),(R u101 Z1936 101),(R u124 Z3089 124)⟩,⟨⟨Z480,Z4044,Z480,Z480⟩,Z1218,(R u37 Z2296 37),Z3412⟩,⟨Z645,Z1408,(R Z2616 u59 59),Z3654⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,Z944,Z1791,Z2875⟩,⟨⟨Z261,Z3975,Z261,Z261⟩,(R u21 Z1082 21),(R u101 Z1997 101),(R u121 Z3144 121)⟩,⟨⟨Z519,(R Z4083 u107 107),Z519,Z519⟩,(R u121 Z1271 121),Z2385,Z3496⟩,⟨Z720,Z1543,(R u50 Z2650 50),Z3712⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3911,(R u1 Z92 1),(R u1 Z92 1)⟩,Z983,Z1853,Z2909⟩,⟨⟨Z387,(R Z3998 u107 107),Z387,Z387⟩,(R u21 Z1131 21),Z2031,Z3258⟩,⟨⟨Z546,Z4107,Z546,Z546⟩,(R Z1336 u92 92),Z2428,Z3525⟩,⟨Z773,Z1566,(R u124 Z2690 124),Z3760⟩⟩,⟨⟨⟨Z146,Z3933,Z146,Z146⟩,Z1015,(R u101 Z1894 101),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4021,Z455,Z455⟩,Z1180,(R (R Z2112 u106 106) u107 107),Z3327⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,Z1381,(R u50 Z2553 50),Z3578⟩,⟨(R u32 Z796 32),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R u50 Z2766 50),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z901 50),Z1751,Z2839⟩,⟨⟨Z178,Z3960,Z178,Z178⟩,(R u85 Z1061 85),(R u37 Z1959 37),(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨Z496,Z4051,Z496,Z496⟩,Z1227,(R u101 Z2310 101),Z3433⟩,⟨(R Z669 u69 69),(R u21 Z1462 21),Z2630,Z3663⟩⟩,⟨⟨⟨Z61,Z3896,Z61,Z61⟩,Z954,(R Z1813 u107 107),(R Z2883 u64 64)⟩,⟨⟨Z287,Z3981,Z287,Z287⟩,(R u85 Z1104 85),Z2011,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,Z1282,Z2389,Z3506⟩,⟨Z736,(R (R Z1552 u96 96) u126 126),Z2657,Z3718⟩⟩,⟨⟨⟨Z113,Z3918,Z113,Z113⟩,Z989,Z1867,(R u57 Z2925 57)⟩,⟨⟨Z401,Z4004,Z401,Z401⟩,(R u21 Z1143 21),Z2044,Z3262⟩,⟨⟨(R Z562 u107 107),Z4113,(R Z562 u107 107),(R Z562 u107 107)⟩,(R Z1340 u92 92),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3559⟩,⟨Z777,Z1591,(R Z2696 u114 114),Z3764⟩⟩,⟨⟨⟨Z152,Z3939,Z152,Z152⟩,Z1021,(R u101 Z1901 101),(R u121 Z2943 121)⟩,⟨⟨(R u42 Z463 42),Z4027,(R u42 Z463 42),(R u42 Z463 42)⟩,(R u32 Z1190 32),(R (R (R u42 (R Z2142 u41 41) 42) u46 46) u58 58),Z3334⟩,⟨⟨Z600,Z4154,Z600,Z600⟩,(R Z1390 u92 92),(R (R u50 Z2562 50) u58 58),Z3614⟩,⟨Z808,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R u62 (R u50 Z2771 50) 62),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1770,Z2850⟩,⟨⟨Z182,Z3964,Z182,Z182⟩,(R u85 Z1066 85),(R u37 Z1970 37),(R u124 (R Z3104 u92 92) 124)⟩,⟨⟨(R Z507 u106 106),(R Z4056 u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,Z1235,(R u101 Z2320 101),Z3439⟩,⟨(R (R Z695 u30 30) u46 46),(R u85 Z1482 85),Z2641,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3900,(R u65 Z67 65),(R u65 Z67 65)⟩,Z967,Z1825,Z2893⟩,⟨⟨Z331,Z3985,Z331,Z331⟩,(R u85 Z1108 85),Z2020,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z532,Z4093,Z532,Z532⟩,(R (R Z1310 u30 30) u58 58),Z2394,Z3512⟩,⟨Z756,(R u32 Z1557 32),Z2666,Z3724⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3922,(R u65 Z118 65),(R u65 Z118 65)⟩,Z996,(R u37 Z1873 37),(R u121 Z2931 121)⟩,⟨⟨Z405,Z4008,Z405,Z405⟩,(R u85 Z1158 85),Z2053,Z3317⟩,⟨⟨Z576,(R Z4128 u107 107),Z576,Z576⟩,Z1352,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3566⟩,⟨(R u32 Z785 32),Z1597,(R u37 (R u21 Z2719 21) 37),Z3780⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,Z1034,(R u37 Z1908 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z471,Z4033,Z471,Z471⟩,(R u32 Z1196 32),(R (R Z2192 u41 41) u44 44),Z3340⟩,⟨⟨(R Z612 u92 92),Z4164,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u32 Z1395 32),Z2594,Z3618⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2806,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 (R u65 Z873 65) 85),Z1712,Z2823⟩,⟨⟨Z164,Z3949,Z164,Z164⟩,(R Z1041 u92 92),(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨(R u42 Z477 42),(R Z4040 u107 107),(R u42 Z477 42),(R u42 Z477 42)⟩,Z1205,Z2276,Z3372⟩,⟨(R Z617 u92 92),Z1402,Z2610,Z3651⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,Z936,Z1785,Z2862⟩,⟨⟨Z187,(R Z3971 u107 107),Z187,Z187⟩,Z1076,(R u101 Z1988 101),(R u57 Z3117 57)⟩,⟨⟨Z516,Z4064,Z516,Z516⟩,Z1256,(R (R (R Z2381 u106 106) u112 112) u126 126),Z3458⟩,⟨Z708,(R u85 Z1493 85),Z2646,Z3707⟩⟩,⟨⟨⟨Z88,Z3906,Z88,Z88⟩,Z972,(R Z1843 u44 44),Z2906⟩,⟨⟨(R Z352 u69 69),Z3993,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1128,Z2028,Z3241⟩,⟨⟨Z541,Z4102,Z541,Z541⟩,Z1320,Z2406,Z3521⟩,⟨Z770,(R u32 Z1562 32),(R u124 Z2681 124),Z3757⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3928,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1012,(R u101 Z1890 101),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z447 65),Z4017,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1169 85),(R Z2062 u112 112),Z3322⟩,⟨⟨(R Z589 u44 44),(R Z4136 u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,(R Z1366 u59 59),(R u50 Z2545 50),Z3574⟩,⟨(R u32 Z793 32),(R u32 Z1612 32),(R u101 (R u85 Z2746 85) 101),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3841,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z896 50),(R u42 Z1727 42),Z2832⟩,⟨⟨Z175,Z3955,Z175,Z175⟩,(R u21 Z1052 21),(R u101 Z1937 101),(R u124 Z3090 124)⟩,⟨⟨Z486,Z4045,Z486,Z486⟩,Z1220,(R (R Z2299 u41 41) u46 46),Z3424⟩,⟨Z647,(R u32 Z1411 32),(R Z2618 u59 59),Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,Z945,Z1797,Z2878⟩,⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1999 101),(R Z3155 u126 126)⟩,⟨⟨Z520,(R Z4084 u107 107),Z520,Z520⟩,(R u121 Z1274 121),Z2386,Z3500⟩,⟨Z722,(R (R Z1548 u96 96) u126 126),(R u50 Z2651 50),Z3713⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3913,(R u1 Z102 1),(R u1 Z102 1)⟩,Z984,Z1862,Z2910⟩,⟨⟨Z388,(R Z3999 u112 112),Z388,Z388⟩,(R u21 Z1133 21),Z2033,Z3259⟩,⟨⟨Z550,Z4108,Z550,Z550⟩,(R Z1337 u92 92),(R (R Z2429 u107 107) u112 112),Z3545⟩,⟨Z774,Z1571,(R u124 Z2691 124),Z3761⟩⟩,⟨⟨⟨Z149,Z3934,Z149,Z149⟩,Z1016,(R u101 Z1895 101),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4022,Z459,Z459⟩,Z1182,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3328⟩,⟨⟨Z593,Z4149,Z593,Z593⟩,Z1384,(R u50 Z2554 50),Z3579⟩,⟨(R u32 Z797 32),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R u62 Z2767 62),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u50 Z903 50),(R (R Z1762 u106 106) u114 114),Z2840⟩,⟨⟨Z179,Z3961,Z179,Z179⟩,(R u85 Z1062 85),(R u37 Z1960 37),(R u124 (R Z3101 u92 92) 124)⟩,⟨⟨Z497,Z4052,Z497,Z497⟩,(R Z1229 u96 96),(R u101 Z2311 101),Z3434⟩,⟨(R Z670 u69 69),(R u21 Z1467 21),Z2632,Z3665⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3897,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,(R Z1817 u107 107),(R Z2884 u64 64)⟩,⟨⟨Z288,Z3982,Z288,Z288⟩,(R u85 Z1105 85),Z2016,(R u62 (R (R (R Z3183 u30 30) u46 46) u58 58) 62)⟩,⟨⟨Z528,Z4090,Z528,Z528⟩,Z1288,Z2390,Z3508⟩,⟨Z740,Z1553,(R u50 Z2659 50),Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3919,(R u65 Z115 65),(R u65 Z115 65)⟩,Z990,Z1868,(R u57 Z2927 57)⟩,⟨⟨Z402,Z4005,Z402,Z402⟩,(R u21 Z1144 21),Z2047,Z3263⟩,⟨⟨Z565,(R (R Z4124 u107 107) u112 112),Z565,Z565⟩,Z1341,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3560⟩,⟨(R u32 Z780 32),Z1592,Z2700,Z3775⟩⟩,⟨⟨⟨Z155,Z3940,Z155,Z155⟩,Z1022,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121)⟩,⟨⟨(R u42 Z466 42),Z4028,(R u42 Z466 42),(R u42 Z466 42)⟩,(R u32 Z1191 32),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3335⟩,⟨⟨Z604,Z4155,Z604,Z604⟩,(R Z1391 u92 92),(R (R u50 Z2563 50) u58 58),Z3615⟩,⟨Z814,Z1659,Z2795,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z923,Z1771,Z2855⟩,⟨⟨Z183,Z3965,Z183,Z183⟩,(R u85 Z1068 85),(R u37 Z1972 37),Z3105⟩,⟨⟨(R Z509 u106 106),Z4058,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u57 Z1239 57),Z2325,Z3446⟩,⟨(R (R Z697 u30 30) u46 46),(R u85 Z1484 85),Z2642,Z3689⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3901,(R u65 Z69 65),(R u65 Z69 65)⟩,Z968,Z1830,Z2894⟩,⟨⟨Z333,Z3986,Z333,Z333⟩,(R u85 Z1109 85),Z2022,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z533,Z4094,Z533,Z533⟩,(R (R Z1311 u30 30) u58 58),Z2395,Z3514⟩,⟨Z757,(R u32 Z1558 32),(R Z2672 u60 60),Z3733⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3923,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1000,(R u37 Z1875 37),(R u121 Z2932 121)⟩,⟨⟨(R u1 Z408 1),Z4009,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1159 85),Z2056,Z3318⟩,⟨⟨Z577,(R Z4129 u107 107),Z577,Z577⟩,Z1358,Z2488,Z3568⟩,⟨(R u32 Z787 32),Z1598,(R u37 (R u21 Z2720 21) 37),Z3782⟩⟩,⟨⟨⟨Z159,Z3944,Z159,Z159⟩,(R Z1036 u92 92),(R u37 Z1909 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u42 Z472 42),Z4034,(R u42 Z472 42),(R u42 Z472 42)⟩,(R u32 Z1197 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3341⟩,⟨Z613,Z1396,Z2597,Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),Z2811,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3835,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 (R u65 Z875 65) 85),(R u42 Z1723 42),Z2824⟩,⟨⟨Z172,(R Z3951 u107 107),Z172,Z172⟩,(R u21 Z1044 21),(R u101 Z1933 101),(R u124 Z3083 124)⟩,⟨⟨(R u42 Z478 42),(R Z4041 u112 112),(R u42 Z478 42),(R u42 Z478 42)⟩,Z1214,(R u37 Z2290 37),Z3375⟩,⟨(R Z639 u5 5),(R u32 Z1405 32),Z2613,Z3652⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,Z941,Z1787,Z2869⟩,⟨⟨Z247,(R Z3972 u112 112),Z247,Z247⟩,(R u21 Z1077 21),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨⟨Z517,Z4079,Z517,Z517⟩,(R u121 Z1265 121),Z2382,Z3491⟩,⟨Z718,Z1496,Z2647,Z3708⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3908 u107 107),(R u1 Z90 1),(R u1 Z90 1)⟩,Z980,(R Z1844 u44 44),Z2907⟩,⟨⟨Z353,Z3994,Z353,Z353⟩,Z1129,Z2029,Z3242⟩,⟨⟨Z543,(R Z4104 u107 107),Z543,Z543⟩,Z1331,Z2408,Z3522⟩,⟨Z771,(R u32 Z1563 32),(R u124 Z2682 124),Z3758⟩⟩,⟨⟨⟨Z139,(R Z3930 u107 107),Z139,Z139⟩,Z1013,(R u101 Z1891 101),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z449 65),Z4018,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1170 85),(R Z2063 u112 112),Z3323⟩,⟨⟨(R Z590 u44 44),(R Z4137 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,(R Z1367 u59 59),(R u50 Z2548 50),Z3575⟩,⟨(R u32 Z794 32),(R u32 Z1623 32),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u50 Z898 50),(R u50 (R u42 Z1729 42) 50),Z2837⟩,⟨⟨Z176,Z3956,Z176,Z176⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u124 Z3095 124)⟩,⟨⟨Z488,Z4046,Z488,Z488⟩,Z1221,(R u101 Z2304 101),Z3427⟩,⟨Z648,Z1447,(R Z2619 u59 59),Z3658⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,Z946,Z1801,(R Z2880 u64 64)⟩,⟨⟨Z284,Z3977,Z284,Z284⟩,(R u21 Z1086 21),(R u101 Z2000 101),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z521,(R Z4085 u112 112),Z521,Z521⟩,(R u121 Z1277 121),Z2387,Z3501⟩,⟨Z723,(R (R Z1549 u96 96) u126 126),Z2653,Z3715⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3914,(R u1 Z103 1),(R u1 Z103 1)⟩,Z985,Z1865,Z2911⟩,⟨⟨Z391,(R Z4000 u112 112),Z391,Z391⟩,(R u21 Z1140 21),Z2034,Z3260⟩,⟨⟨Z555,Z4109,Z555,Z555⟩,(R Z1338 u92 92),(R (R Z2430 u107 107) u112 112),Z3546⟩,⟨Z775,Z1572,Z2692,Z3762⟩⟩,⟨⟨⟨Z150,Z3935,Z150,Z150⟩,Z1018,(R u101 Z1896 101),(R u121 Z2941 121)⟩,⟨⟨Z460,(R Z4024 u107 107),Z460,Z460⟩,(R u32 Z1187 32),(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3331⟩,⟨⟨Z595,Z4150,Z595,Z595⟩,(R Z1388 u92 92),(R u50 Z2557 50),Z3610⟩,⟨Z804,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R u62 Z2768 62),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,Z904,(R (R Z1763 u106 106) u114 114),Z2841⟩,⟨⟨Z180,Z3962,Z180,Z180⟩,(R u85 Z1064 85),(R u37 Z1961 37),(R u124 (R Z3102 u92 92) 124)⟩,⟨⟨Z499,Z4053,Z499,Z499⟩,(R Z1230 u96 96),(R u101 Z2313 101),Z3436⟩,⟨Z671,(R u85 Z1475 85),Z2636,Z3666⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,Z1818,(R Z2885 u64 64)⟩,⟨⟨Z290,Z3983,Z290,Z290⟩,(R u85 Z1106 85),Z2017,(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z530,Z4091,Z530,Z530⟩,Z1296,Z2391,Z3509⟩,⟨Z753,(R u32 Z1554 32),(R u50 Z2660 50),Z3721⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3920,(R u65 Z116 65),(R u65 Z116 65)⟩,Z991,Z1869,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4006,Z403,Z403⟩,(R u85 Z1156 85),Z2049,(R u124 Z3295 124)⟩,⟨⟨Z568,(R Z4126 u107 107),Z568,Z568⟩,Z1347,(R (R Z2459 u46 46) u64 64),Z3563⟩,⟨(R u32 Z783 32),Z1595,(R u37 (R u21 Z2710 21) 37),Z3776⟩⟩,⟨⟨⟨Z156,Z3941,Z156,Z156⟩,Z1025,Z1905,(R u121 Z2945 121)⟩,⟨⟨(R u42 Z469 42),Z4029,(R u42 Z469 42),(R u42 Z469 42)⟩,(R u32 Z1193 32),Z2188,Z3337⟩,⟨⟨Z606,Z4160,Z606,Z606⟩,(R Z1392 u92 92),(R (R u50 Z2565 50) u58 58),Z3616⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),(R (R Z2800 u114 114) u126 126),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1773,Z2856⟩,⟨⟨Z184,Z3967,Z184,Z184⟩,(R u85 Z1069 85),(R u101 Z1985 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R u57 Z1242 57),(R (R (R Z2376 u106 106) u112 112) u126 126),Z3447⟩,⟨Z698,(R u85 Z1487 85),Z2643,Z3690⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3902,(R u65 Z70 65),(R u65 Z70 65)⟩,Z969,(R Z1839 u44 44),Z2902⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,(R u85 Z1110 85),Z2023,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z534,Z4095,Z534,Z534⟩,(R Z1312 u58 58),Z2399,Z3515⟩,⟨Z766,(R u32 Z1559 32),(R u124 Z2678 124),Z3752⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3924,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1008,(R u37 Z1879 37),(R u121 Z2933 121)⟩,⟨⟨(R u65 Z434 65),Z4010,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1166 85),(R Z2058 u112 112),Z3319⟩,⟨⟨Z586,(R Z4132 u107 107),Z586,Z586⟩,(R Z1363 u59 59),(R u57 (R u50 Z2490 50) 57),Z3569⟩,⟨(R u32 Z789 32),Z1599,(R u101 (R u85 Z2736 85) 101),Z3783⟩⟩,⟨⟨⟨Z160,Z3945,Z160,Z160⟩,(R Z1037 u92 92),(R u37 Z1911 37),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z473,Z4036,Z473,Z473⟩,(R u32 Z1199 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3351⟩,⟨(R Z614 u92 92),Z1397,Z2598,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),Z2812,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3837,(R u1 Z10 1),(R u1 Z10 1)⟩,Z883,(R u50 Z1724 50),Z2829⟩,⟨⟨Z173,(R Z3952 u112 112),Z173,Z173⟩,(R u21 Z1045 21),(R u101 Z1934 101),(R u124 Z3084 124)⟩,⟨⟨(R u42 Z479 42),Z4043,(R u42 Z479 42),(R u42 Z479 42)⟩,Z1215,(R u37 Z2291 37),Z3380⟩,⟨(R Z644 u5 5),(R u32 Z1406 32),(R Z2615 u59 59),Z3653⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,Z943,Z1788,Z2871⟩,⟨⟨Z258,Z3974,Z258,Z258⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z3143 121)⟩,⟨⟨Z518,Z4080,Z518,Z518⟩,(R u121 Z1268 121),Z2383,Z3495⟩,⟨Z719,Z1532,(R u50 Z2648 50),Z3710⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3909 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z982,Z1849,Z2908⟩,⟨⟨Z366,(R Z3997 u107 107),Z366,Z366⟩,(R u21 Z1130 21),Z2030,Z3246⟩,⟨⟨Z544,(R Z4105 u112 112),Z544,Z544⟩,(R Z1335 u92 92),Z2424,Z3524⟩,⟨Z772,Z1565,Z2683,Z3759⟩⟩,⟨⟨⟨Z141,(R Z3931 u112 112),Z141,Z141⟩,Z1014,(R u101 Z1892 101),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1171 85),(R u121 Z2109 121),Z3325⟩,⟨⟨(R Z591 u44 44),(R Z4140 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1378,(R u50 Z2551 50),Z3577⟩,⟨Z795,(R u32 (R Z1627 u30 30) 32),(R u62 (R u50 Z2764 50) 62),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z899 50),(R u50 (R u42 Z1732 42) 50),Z2838⟩,⟨⟨Z177,Z3957,Z177,Z177⟩,(R u85 Z1060 85),Z1958,(R u124 Z3099 124)⟩,⟨⟨Z491,Z4049,Z491,Z491⟩,Z1224,(R u101 Z2307 101),Z3432⟩,⟨Z651,(R u21 Z1461 21),Z2627,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3895,(R u1 Z44 1),(R u1 Z44 1)⟩,Z953,(R Z1812 u107 107),(R Z2881 u64 64)⟩,⟨⟨Z285,Z3980,Z285,Z285⟩,(R u85 Z1103 85),Z2009,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z522,(R Z4086 u112 112),Z522,Z522⟩,(R u121 Z1280 121),Z2388,Z3505⟩,⟨Z724,(R (R Z1550 u96 96) u126 126),Z2654,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3917,(R u1 Z104 1),(R u1 Z104 1)⟩,Z988,Z1866,(R u57 Z2923 57)⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,(R u21 Z1142 21),Z2043,Z3261⟩,⟨⟨(R Z560 u107 107),Z4110,(R Z560 u107 107),(R Z560 u107 107)⟩,Z1339,Z2444,Z3547⟩,⟨Z776,Z1579,(R u124 Z2693 124),Z3763⟩⟩,⟨⟨⟨Z151,Z3936,Z151,Z151⟩,Z1019,(R u101 Z1898 101),(R u121 Z2942 121)⟩,⟨⟨Z462,(R Z4025 u112 112),Z462,Z462⟩,Z1189,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3333⟩,⟨⟨Z598,Z4153,Z598,Z598⟩,(R Z1389 u92 92),(R u50 Z2560 50),Z3613⟩,⟨Z805,(R (R u32 Z1631 32) u64 64),(R u62 (R u50 Z2770 50) 62),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,Z920,Z1765,Z2849⟩,⟨⟨Z181,Z3963,Z181,Z181⟩,(R u85 Z1065 85),(R u37 Z1969 37),(R u124 (R Z3103 u92 92) 124)⟩,⟨⟨Z502,(R Z4055 u107 107),Z502,Z502⟩,(R Z1232 u96 96),(R u101 Z2317 101),Z3437⟩,⟨(R (R Z694 u30 30) u46 46),(R u85 Z1481 85),Z2639,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3899,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,Z1824,Z2891⟩,⟨⟨(R Z298 u69 69),Z3984,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),Z2019,Z3211⟩,⟨⟨Z531,Z4092,Z531,Z531⟩,Z1302,Z2392,Z3510⟩,⟨Z755,(R u32 Z1556 32),(R u50 Z2663 50),Z3722⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3921,(R u65 Z117 65),(R u65 Z117 65)⟩,Z992,Z1870,(R u121 Z2930 121)⟩,⟨⟨Z404,Z4007,Z404,Z404⟩,(R u85 Z1157 85),Z2050,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨Z573,(R Z4127 u107 107),Z573,Z573⟩,Z1349,(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨Z784,Z1596,(R u37 (R u21 Z2716 21) 37),Z3778⟩⟩,⟨⟨⟨Z157,Z3942,Z157,Z157⟩,Z1027,(R u37 Z1906 37),(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨Z470,Z4030,Z470,Z470⟩,Z1195,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3339⟩,⟨⟨Z609,Z4161,Z609,Z609⟩,Z1393,(R (R u50 Z2567 50) u58 58),Z3617⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),(R (R Z2804 u114 114) u126 126),Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3878,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z932 u114 114),Z1774,Z2858⟩,⟨⟨Z185,Z3968,Z185,Z185⟩,(R u85 Z1073 85),(R u101 Z1986 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z513,Z4060,Z513,Z513⟩,(R u57 Z1248 57),(R (R (R Z2378 u106 106) u112 112) u126 126),Z3452⟩,⟨Z701,(R u85 Z1488 85),Z2644,Z3691⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,Z970,(R Z1840 u44 44),Z2903⟩,⟨⟨Z335,Z3990,Z335,Z335⟩,(R u85 Z1111 85),Z2025,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z538,Z4096,Z538,Z538⟩,(R (R Z1313 u30 30) u58 58),Z2400,Z3517⟩,⟨Z767,(R u32 Z1560 32),Z2679,Z3755⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3926,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1010,(R u37 (R Z1888 u5 5) 37),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),Z4015,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1167 85),(R Z2059 u112 112),Z3320⟩,⟨⟨(R Z587 u44 44),(R Z4134 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,(R Z1364 u59 59),(R Z2537 u114 114),Z3570⟩,⟨Z790,(R Z1601 u96 96),(R u101 (R u85 Z2742 85) 101),Z3784⟩⟩,⟨⟨⟨Z161,Z3947,Z161,Z161⟩,(R Z1039 u92 92),(R u37 Z1912 37),(R u121 Z3036 121)⟩,⟨⟨(R u42 Z474 42),Z4037,(R u42 Z474 42),(R u42 Z474 42)⟩,(R u32 Z1200 32),(R u124 Z2269 124),Z3352⟩,⟨(R Z615 u92 92),(R u32 Z1399 32),Z2600,Z3644⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),Z2813,Z3831⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
