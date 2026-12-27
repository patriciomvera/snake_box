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
private def s2752312 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 13577312605488242360368) (lf 57349)) (node (lf 87420906365063) (lf 8254873627) (lf 3162371) (lf 87420906365063)) (node (lf 711652314142883974) (lf 12101532530700077006856) (lf 3490121) (lf 711652314142883974)) (node (lf 99517145063557) (lf 1040479) (lf 92368640737296) (lf 99517145063557))) (node (node (lf 13221568645) (lf 132503030849681) (lf 2023635) (lf 13221568645)) (node (lf 10134659219) (lf 4228309023) (lf 3178773) (lf 10134659219)) (node (lf 10404369013426501148690) (lf 14832771277) (lf 3490135) (lf 10404369013426501148690)) (node (lf 100616656707719) (lf 13208364209916567371846) (lf 139648178307096) (lf 100616656707719))) (node (node (lf 13355901063) (lf 1387139475112869924) (lf 1153056760913527000) (lf 13355901063)) (node (lf 3557007381) (lf 4228259873) (lf 3457321) (lf 3557007381)) (node (lf 1302559) (lf 7583965261) (lf 3244397) (lf 1302559)) (node (lf 792726454291169416) (lf 62129453998121) (lf 139648580960286) (lf 792726454291169416))) (node (node (lf 92919001325703) (lf 11437260579666835849238) (lf 3113068) (lf 92919001325703)) (node (lf 2080579607) (lf 56629748359175) (lf 3522871) (lf 2080579607)) (node (lf 270367) (lf 22952001606) (lf 3219847) (lf 270367)) (node (lf 7315234829) (lf 69826572574823) (lf 139650191573046) (lf 7315234829)))) (node (node (node (lf 1106053) (lf 3288719401) (lf 9445818464106941382832) (lf 1106053)) (node (lf 1187857) (lf 12819325107) (lf 3252619) (lf 1187857)) (node (lf 10330428900450345598996) (lf 8560262138234951729288) (lf 3244363) (lf 10330428900450345598996)) (node (lf 1368103) (lf 140202699612319) (lf 1179664) (lf 1368103))) (node (node (lf 7231862348606289805445) (lf 1080961229026328744) (lf 1859763) (lf 7231862348606289805445)) (node (lf 14161207443) (lf 69823216672799) (lf 3408153) (lf 14161207443)) (node (lf 120407060603027) (lf 14027448519) (lf 3408225) (lf 120407060603027)) (node (lf 127005875298439) (lf 128108608413863) (lf 100066027552796) (lf 127005875298439))) (node (node (lf 13745036271623) (lf 103915996881045) (lf 140753999036632) (lf 13745036271623)) (node (lf 99516071190675) (lf 1441185969377509408) (lf 3260715) (lf 99516071190675)) (node (lf 105014031999119) (lf 7583965201) (lf 3244399) (lf 105014031999119)) (node (lf 385069) (lf 15638257833) (lf 131952670539816) (lf 385069))) (node (node (lf 110510650499205) (lf 1107989974220161174) (lf 1720444884831944766) (lf 110510650499205)) (node (lf 3691175955) (lf 12027736546106405347334) (lf 3408193) (lf 3691175955)) (node (lf 2214797329) (lf 14564270233) (lf 3441021) (lf 2214797329)) (node (lf 12684992677) (lf 13503584176538181550126) (lf 139651399532616) (lf 12684992677)))) (node (node (node (lf 872488965) (lf 62125695672361) (lf 203417839222834) (lf 872488965)) (node (lf 6493974569610265067656) (lf 103916399665309) (lf 3416479) (lf 6493974569610265067656)) (node (lf 119307817394327) (lf 1695949) (lf 3391829) (lf 119307817394327)) (node (lf 30239724199943) (lf 23623090256) (lf 85772107743256) (lf 30239724199943))) (node (node (lf 2617434119) (lf 3691405331) (lf 2089207) (lf 2617434119)) (node (lf 1677893651) (lf 140200551866527) (lf 3277083) (lf 1677893651)) (node (lf 1279039888305586188) (lf 16040714439) (lf 3514795) (lf 1279039888305586188)) (node (lf 1384489) (lf 9076870068535266394278) (lf 131951865233436) (lf 1384489))) (node (node (lf 22541666164741) (lf 1098977826827436180) (lf 1007707) (lf 22541666164741)) (node (lf 99516071190661) (lf 4899512325) (lf 3375413) (lf 99516071190661)) (node (lf 8191075032088930599054) (lf 132505178579089) (lf 3408241) (lf 8191075032088930599054)) (node (lf 1532077) (lf 132506789159081) (lf 1474612) (lf 1532077))) (node (node (lf 92919001391241) (lf 3825655861) (lf 9445881521099734106334) (lf 92919001391241)) (node (lf 84022336846697872777953286) (lf 1646665) (lf 3547567) (lf 84022336846697872777953286)) (node (lf 88521357631633) (lf 14832853147) (lf 3383707) (lf 88521357631633)) (node (lf 7449485359) (lf 1080995317645164718) (lf 131956831289446) (lf 7449485359)))) (node (node (node (lf 2483200005) (lf 7583703057) (lf 2007251) (lf 2483200005)) (node (lf 7674638256168252850312) (lf 1564735) (lf 3383707) (lf 7674638256168252850312)) (node (lf 972865490711134356) (lf 5436448837) (lf 3359063) (lf 972865490711134356)) (node (lf 10847144907794660253702) (lf 1859683) (lf 109961363914776) (lf 10847144907794660253702))) (node (node (lf 11208302727) (lf 12550856883) (lf 17114783927) (lf 11208302727)) (node (lf 29138736029701) (lf 140200551768223) (lf 3309861) (lf 29138736029701)) (node (lf 6936696433977169445004) (lf 1712209) (lf 3408231) (lf 6936696433977169445004)) (node (lf 89462576903014139050622984) (lf 9076870067985174806694) (lf 109961766567966) (lf 89462576903014139050622984))) (node (node (lf 79790579942186610048679940) (lf 34638307581975) (lf 16846119099) (lf 79790579942186610048679940)) (node (lf 17044108140563) (lf 5302198343) (lf 3522869) (lf 17044108140563)) (node (lf 8191210140077751713934) (lf 2785348) (lf 3359091) (lf 8191210140077751713934)) (node (lf 3288703013) (lf 7584194605) (lf 109963377180726) (lf 3288703013))) (node (node (lf 9887797121270329483268) (lf 3825655833) (lf 9445881518900173848766) (lf 9887797121270329483268)) (node (lf 100615985504407) (lf 57729796874309) (lf 3342663) (lf 100615985504407)) (node (lf 29139809902597) (lf 14832845004) (lf 3539327) (lf 29139809902597)) (node (lf 12819243183) (lf 62129722695761) (lf 12819243183) (lf 12819243183))))) (node (node (node (node (lf 155653) (lf 16040583343) (lf 13577312604388730732592) (lf 155653)) (node (lf 96217938927759) (lf 12819341499) (lf 3187075) (lf 96217938927759)) (node (lf 1253401) (lf 119310502125705) (lf 3539273) (lf 1253401)) (node (lf 99517413499013) (lf 778271) (lf 98965710602256) (lf 99517413499013))) (node (node (lf 11074117765) (lf 97318390276241) (lf 2023603) (lf 11074117765)) (node (lf 10403094675) (lf 8523341879) (lf 3211543) (lf 10403094675)) (node (lf 87421711769747) (lf 14832738501) (lf 3539287) (lf 87421711769747)) (node (lf 127005875314855) (lf 13208364209916567371814) (lf 86871887822876) (lf 127005875314855))) (node (node (lf 13356032135) (lf 1387139475112869908) (lf 140753999134952) (lf 13356032135)) (node (lf 3556941829) (lf 175926021652528) (lf 3506473) (lf 3556941829)) (node (lf 88521357582479) (lf 5436448785) (lf 3309933) (lf 88521357582479)) (node (lf 1044928033423917192) (lf 16175145191) (lf 98967321215016) (lf 1044928033423917192))) (node (node (lf 110511187370119) (lf 105015642742935) (lf 2089087) (lf 110511187370119)) (node (lf 30238247673863) (lf 6912860231) (lf 3277119) (lf 30238247673863)) (node (lf 2214830105) (lf 188022797156374) (lf 3375485) (lf 2214830105)) (node (lf 11879686309) (lf 62129856897103) (lf 1638472) (lf 11879686309)))) (node (node (node (lf 1204357) (lf 62125695688745) (lf 1007715) (lf 1204357)) (node (lf 97316510998665) (lf 12819325083) (lf 3293443) (lf 97316510998665)) (node (lf 10330428896601853558792) (lf 8560262142083443769480) (lf 3293515) (lf 10330428896601853558792)) (node (lf 30239724216359) (lf 140202699514015) (lf 126453501706256) (lf 30239724216359))) (node (node (lf 1543577607) (lf 1080961229026328720) (lf 1728691) (lf 1543577607)) (node (lf 7748434236364146507923) (lf 96114251522628260181950494) (lf 3424537) (lf 7748434236364146507923)) (node (lf 981886983818403986) (lf 14966989007) (lf 3440993) (lf 981886983818403986)) (node (lf 819750800968704134) (lf 127008828350631) (lf 109961632350236) (lf 819750800968704134))) (node (node (lf 22541666164743) (lf 846776247694688404) (lf 140753864818904) (lf 22541666164743)) (node (lf 99516339626131) (lf 175925618933792) (lf 3309867) (lf 99516339626131)) (node (lf 122608365592727) (lf 114912858284177) (lf 3285391) (lf 122608365592727)) (node (lf 483373) (lf 128108608430249) (lf 139649252048936) (lf 483373))) (node (node (lf 92919001325701) (lf 1107986125593821334) (lf 1720444884026638398) (lf 92919001325701)) (node (lf 2080563207) (lf 127007486189767) (lf 3440961) (lf 2080563207)) (node (lf 270361) (lf 14564262040) (lf 3506557) (lf 270361)) (node (lf 11611185293) (lf 140203907735783) (lf 1884262) (lf 11611185293)))) (node (node (node (lf 1409359877) (lf 7583703085) (lf 2023669) (lf 1409359877)) (node (lf 7674566190327676371080) (lf 103915996946589) (lf 3449251) (lf 7674566190327676371080)) (node (lf 119307280507017) (lf 1794255) (lf 3424597) (lf 119307280507017)) (node (lf 56628540203047) (lf 23623090208) (lf 86871619387416) (lf 56628540203047))) (node (node (lf 4764917767) (lf 12282405043) (lf 2023655) (lf 4764917767)) (node (lf 1946329107) (lf 105015642808479) (lf 3440925) (lf 1946329107)) (node (lf 103914654638221) (lf 13893165199) (lf 3539297) (lf 103914654638221)) (node (lf 26940786663461) (lf 8781695141208057757862) (lf 139648446742556) (lf 26940786663461))) (node (node (lf 40133852274697) (lf 1098981675319459988) (lf 1007675) (lf 40133852274697)) (node (lf 99516339626117) (lf 1459208065542299652) (lf 3391797) (lf 99516339626117)) (node (lf 8191210140627843104918) (lf 132505178546321) (lf 3457393) (lf 8191210140627843104918)) (node (lf 1532079) (lf 15638012073) (lf 126455917625396) (lf 1532079))) (node (node (lf 110511187435657) (lf 31339772813353) (lf 9445881521099734106302) (lf 110511187435657)) (node (lf 87421443301523) (lf 44535120453701) (lf 3178821) (lf 87421443301523)) (node (lf 88521357598865) (lf 14967070931) (lf 3408255) (lf 88521357598865)) (node (lf 4228243495) (lf 1144046262788145326) (lf 139653412798566) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 91882494582086001678942224) (lf 2007219) (lf 4630683653)) (node (lf 7674638256168252833928) (lf 4228341815) (lf 3211529) (lf 7674638256168252833928)) (node (lf 972861642219094152) (lf 7315497029) (lf 3408215) (lf 972861642219094152)) (node (lf 100617059377319) (lf 23757373539) (lf 1245208) (lf 100617059377319))) (node (node (lf 13355786375) (lf 12282388627) (lf 16577781943) (lf 13355786375)) (node (lf 1677893637) (lf 1144019321196298414) (lf 3227943) (lf 1677893637)) (node (lf 8117288054694580748428) (lf 7583965263) (lf 3457383) (lf 8117288054694580748428)) (node (lf 89464347826477860678582308) (lf 62129454243913) (lf 1294366) (lf 89464347826477860678582308))) (node (node (lf 79791760533807327459983364) (lf 11437260579666835947558) (lf 139654822838458) (lf 79791760533807327459983364)) (node (lf 30238247673875) (lf 56630151028807) (lf 3359031) (lf 30238247673875)) (node (lf 1318945) (lf 2785300) (lf 3252619) (lf 1318945)) (node (lf 7315267629) (lf 1639371844329504812) (lf 1490998) (lf 7315267629))) (node (node (lf 86321394720901) (lf 3825639465) (lf 9408965512754617893054) (lf 86321394720901)) (node (lf 100615582834823) (lf 12101532530700077023300) (lf 3375433) (lf 100615582834823)) (node (lf 1315075283132653572) (lf 1826911) (lf 83572547584016) (lf 1315075283132653572)) (node (lf 16040468655) (lf 62129722695729) (lf 16040468655) (lf 16040468655))))) (node (node (node (node (lf 155655) (lf 16040452239) (lf 141303419117745) (lf 155655)) (node (lf 113810124972175) (lf 12685107355) (lf 3195139) (lf 113810124972175)) (node (lf 31338296188949) (lf 8560262142083443769540) (lf 3162443) (lf 31338296188949)) (node (lf 94569275629700) (lf 8523603999) (lf 100065222246416) (lf 94569275629700))) (node (node (lf 11074183301) (lf 132503030833321) (lf 2056419) (lf 11074183301)) (node (lf 14161191059) (lf 4228243487) (lf 3227927) (lf 14161191059)) (node (lf 102815008792731) (lf 14832738445) (lf 3318163) (lf 102815008792731)) (node (lf 127004935774343) (lf 13208337187768711561254) (lf 92369446043676) (lf 127004935774343))) (node (node (lf 7305658333200028598407) (lf 11363446580124630417428) (lf 140753999134936) (lf 7305658333200028598407)) (node (lf 83417800140907063963435012) (lf 175926021652512) (lf 3195179) (lf 83417800140907063963435012)) (node (lf 105014032031887) (lf 7583965257) (lf 3342701) (lf 105014032031887)) (node (lf 1044931881915957384) (lf 132506789404841) (lf 109962437656616) (lf 1044931881915957384))) (node (node (lf 110512261111943) (lf 855784546461073558) (lf 1720444884832075870) (lf 110512261111943)) (node (lf 1677910023) (lf 56630151012359) (lf 3350935) (lf 1677910023)) (node (lf 270365) (lf 22952001558) (lf 3391869) (lf 270365)) (node (lf 12685025453) (lf 62129856897071) (lf 126457259802696) (lf 12685025453)))) (node (node (node (lf 9798992004) (lf 7583703087) (lf 1007667) (lf 9798992004)) (node (lf 114908697043081) (lf 16845889723) (lf 3326211) (lf 114908697043081)) (node (lf 10330428900450345598984) (lf 8560262142083443753096) (lf 3342667) (lf 10330428900450345598984)) (node (lf 30239321546759) (lf 139652943790286) (lf 131951059927056) (lf 30239321546759))) (node (node (lf 2617319431) (lf 3691421747) (lf 9224480056518695862450) (lf 2617319431)) (node (lf 1220629) (lf 105015911309471) (lf 3490073) (lf 1220629)) (node (lf 1286173) (lf 16040730831) (lf 3473761) (lf 1286173)) (node (lf 1035923583082487942) (lf 131407143297191) (lf 1277980) (lf 1035923583082487942))) (node (node (lf 40133852209159) (lf 1098981675319574692) (lf 2056315) (lf 40133852209159)) (node (lf 86321931657349) (lf 1613893) (lf 3326251) (lf 86321931657349)) (node (lf 122608365592719) (lf 132505178595473) (lf 3342703) (lf 122608365592719)) (node (lf 163831125229612) (lf 16175145161) (lf 100067638165556) (lf 163831125229612))) (node (node (lf 110511187370117) (lf 1107989974220062870) (lf 141304358985919) (lf 110511187370117)) (node (lf 3691241495) (lf 113263121064070) (lf 3506497) (lf 3691241495)) (node (lf 270353) (lf 8255135771) (lf 3539325) (lf 270353)) (node (lf 12684992653) (lf 140203773452463) (lf 1966192) (lf 12684992653)))) (node (node (node (lf 4630585349) (lf 3288670225) (lf 2056437) (lf 4630585349)) (node (lf 7674638247921714299016) (lf 103916332548268) (lf 3514795) (lf 7674638247921714299016)) (node (lf 720660063086346376) (lf 14631420108) (lf 3490133) (lf 720660063086346376)) (node (lf 56628540137479) (lf 193520355377184) (lf 98966247473176) (lf 56628540137479))) (node (node (lf 4765048839) (lf 12550840499) (lf 2023607) (lf 4765048839)) (node (lf 3556941843) (lf 140200551833775) (lf 3522845) (lf 3556941843)) (node (lf 121506572181645) (lf 16040714383) (lf 3342691) (lf 121506572181645)) (node (lf 22542605918217) (lf 9076843046387410583718) (lf 92369580261406) (lf 22542605918217))) (node (node (lf 40134926016521) (lf 1499191) (lf 17114816731) (lf 40134926016521)) (node (lf 702645114753925252) (lf 13691822212) (lf 3473717) (lf 702645114753925252)) (node (lf 8191210140627843104910) (lf 14698569875) (lf 3482023) (lf 8191210140627843104910)) (node (lf 12483674284) (lf 1080992019110232232) (lf 131953475846196) (lf 12483674284))) (node (node (lf 110512261243017) (lf 31339772813337) (lf 9445881521099733975230) (lf 110512261243017)) (node (lf 100615582834835) (lf 57729259987013) (lf 3293509) (lf 100615582834835)) (node (lf 88521223381137) (lf 14967070875) (lf 3441023) (lf 88521223381137)) (node (lf 7449468967) (lf 1974385) (lf 7449468967) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 97318524493969) (lf 2056439) (lf 10000343173)) (node (lf 1204243) (lf 4228341791) (lf 3178765) (lf 1204243)) (node (lf 972865490711134344) (lf 7315496973) (lf 3424599) (lf 972865490711134344)) (node (lf 96218610196615) (lf 1884387) (lf 126454038577176) (lf 96218610196615))) (node (node (lf 11208351879) (lf 12550824083) (lf 17248985305) (lf 11208351879)) (node (lf 3556974613) (lf 1144019321196232862) (lf 3309863) (lf 3556974613)) (node (lf 8117414157133615939732) (lf 5436465169) (lf 3506535) (lf 8117414157133615939732)) (node (lf 89464347826477860678582280) (lf 62129454243881) (lf 126454441230366) (lf 89464347826477860678582280))) (node (node (lf 84122371432583) (lf 11437260579666835947542) (lf 25502367852) (lf 84122371432583)) (node (lf 1677910035) (lf 6912811079) (lf 3408183) (lf 1677910035)) (node (lf 2214846493) (lf 22817570836) (lf 3449251) (lf 2214846493)) (node (lf 3020201997) (lf 15906472108) (lf 126456051843126) (lf 3020201997))) (node (node (lf 95118293082253) (lf 3825639449) (lf 17249067249) (lf 95118293082253)) (node (lf 100615985488019) (lf 12101424440460528091144) (lf 3408201) (lf 100615985488019)) (node (lf 99517413531813) (lf 778331) (lf 85771570872336) (lf 99517413531813)) (node (lf 12819226791) (lf 13577312605488510992464) (lf 12819226791) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 8781505959783715618958) (lf 8892402629997261095088) (lf 141838207991812)) (node (lf 927837190414786694) (lf 16845873339) (lf 3227907) (lf 927837190414786694)) (node (lf 10330320810210796666888) (lf 8560226109437932765320) (lf 3195211) (lf 10330320810210796666888)) (node (lf 98967590576260) (lf 8523603999) (lf 109960827043856) (lf 98967590576260))) (node (node (lf 13221666949) (lf 132503030833297) (lf 2056371) (lf 13221666949)) (node (lf 10403111059) (lf 8523341855) (lf 3375385) (lf 10403111059)) (node (lf 120407194837147) (lf 6375989319) (lf 3375457) (lf 120407194837147)) (node (lf 127005875364007) (lf 13208364209916567142438) (lf 98966515908636) (lf 127005875364007))) (node (node (lf 1122313) (lf 1387137825643986964) (lf 135256306680024) (lf 1122313)) (node (lf 86321931657363) (lf 175926021586976) (lf 3244331) (lf 86321931657363)) (node (lf 122606218076303) (lf 5436416017) (lf 3211631) (lf 122606218076303)) (node (lf 1044931881915941000) (lf 15638257865) (lf 1376296) (lf 1044931881915941000))) (node (node (lf 84122371432581) (lf 1107989974220161190) (lf 1720444884832075838) (lf 84122371432581)) (node (lf 3691192343) (lf 6912794631) (lf 3375425) (lf 3691192343)) (node (lf 2214797329) (lf 22951804950) (lf 3416479) (lf 2214797329)) (node (lf 11879686285) (lf 13503584177088541343790) (lf 131954818023496) (lf 11879686285)))) (node (node (node (lf 1089541) (lf 3288703017) (lf 811059) (lf 1089541)) (node (lf 114910844559501) (lf 9224227824150620029082) (lf 3350935) (lf 114910844559501)) (node (lf 10330428900450345582600) (lf 181425459019852) (lf 3375445) (lf 10330428900450345582600)) (node (lf 56628540153895) (lf 6376005665) (lf 139647641436176) (lf 56628540153895))) (node (node (lf 4764803079) (lf 3959873587) (lf 2007221) (lf 4764803079)) (node (lf 29138736029715) (lf 140200551866551) (lf 3522841) (lf 29138736029715)) (node (lf 1279039888305635348) (lf 14966972615) (lf 3490145) (lf 1279039888305635348)) (node (lf 1035927981531652230) (lf 9076870068535266394310) (lf 126454307012636) (lf 1035927981531652230))) (node (node (lf 40134925950983) (lf 1098981675319574676) (lf 1040507) (lf 40134925950983)) (node (lf 99516339658901) (lf 5167980613) (lf 3211569) (lf 99516339658901)) (node (lf 7010483411371519295630) (lf 114912724066449) (lf 3375473) (lf 7010483411371519295630)) (node (lf 1433773) (lf 16175145129) (lf 109963242962996) (lf 1433773))) (node (node (lf 110512261111941) (lf 9076653868811560468630) (lf 141304358887615) (lf 110512261111941)) (node (lf 3691175943) (lf 126457663250566) (lf 3522881) (lf 3691175943)) (node (lf 88521357631641) (lf 14967087323) (lf 3359103) (lf 88521357631641)) (node (lf 4228259887) (lf 140203773255855) (lf 2080894) (lf 4228259887)))) (node (node (node (lf 2483134469) (lf 7583703081) (lf 2007267) (lf 2483134469)) (node (lf 7674638256168252850316) (lf 103916332482716) (lf 3547567) (lf 7674638256168252850316)) (node (lf 7969714099905612644488) (lf 1679437) (lf 3539285) (lf 7969714099905612644488)) (node (lf 10846928735012546469894) (lf 23622975520) (lf 100065759117336) (lf 10846928735012546469894))) (node (node (lf 10134560903) (lf 12148170899) (lf 17114783975) (lf 10134560903)) (node (lf 1946361877) (lf 140200551833759) (lf 3227941) (lf 1946361877)) (node (lf 121508719730829) (lf 8781650092566125265038) (lf 3359079) (lf 121508719730829)) (node (lf 57727112224777) (lf 9076870068535266164902) (lf 98966650126366) (lf 57727112224777))) (node (node (lf 40134926082057) (lf 34638307680279) (lf 17114816699) (lf 40134926082057)) (node (lf 1237015) (lf 1630279) (lf 3506485) (lf 1237015)) (node (lf 8191210140627843072142) (lf 14631461010) (lf 3539313) (lf 8191210140627843072142)) (node (lf 1417261) (lf 7584194637) (lf 139650057355316) (lf 1417261))) (node (node (lf 1155085) (lf 3825655849) (lf 9445881521099197104318) (lf 1155085)) (node (lf 87421443301511) (lf 57729796874311) (lf 3342661) (lf 87421443301511)) (node (lf 29140078370853) (lf 9224371956933029675162) (lf 3506559) (lf 29140078370853)) (node (lf 11879702695) (lf 62129856946257) (lf 11879702695) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 132503030849705) (lf 2023651) (lf 11074084997)) (node (lf 1543675923) (lf 4228309039) (lf 3326221) (lf 1543675923)) (node (lf 972865490711117960) (lf 14027432133) (lf 3473751) (lf 972865490711117960)) (node (lf 127005338443943) (lf 1892455) (lf 131951596797976) (lf 127005338443943))) (node (node (lf 11208417415) (lf 1482805) (lf 17248887001) (lf 11208417415)) (node (lf 1946329093) (lf 4228325409) (lf 3408169) (lf 1946329093)) (node (lf 8117414157133615890572) (lf 5436448841) (lf 3539303) (lf 8117414157133615890572)) (node (lf 89464347826477860678565896) (lf 57731273269289) (lf 131951999451166) (lf 89464347826477860678565896))) (node (node (lf 92918464454791) (lf 11437233557518980268054) (lf 3113082) (lf 92918464454791)) (node (lf 17044108140551) (lf 4899528711) (lf 3506487) (lf 17044108140551)) (node (lf 2214846489) (lf 6375923735) (lf 3187075) (lf 2214846489)) (node (lf 7315234853) (lf 1957999) (lf 131953610063926) (lf 7315234853))) (node (node (lf 112710479126669) (lf 3825541145) (lf 17249059056) (lf 112710479126669)) (node (lf 100615985488007) (lf 12101532530700077023240) (lf 3424585) (lf 100615985488007)) (node (lf 95119098552453) (lf 778319) (lf 86871082516496) (lf 95119098552453)) (node (lf 11745419407) (lf 13577312605488510795824) (lf 11745419407) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd822fac2dd06c1 0x9b22fbc2e306fe 0x94a132c2650846 0xa4c125c24b0836) (w 0x9a2136c0d30306 0x113c23445f98466 0x18c036800c8bf7 0xd8e1c183628bfb)) (q (w 0x136a2ffc5710a31 0x159c2b246018ae2 0x21a302c5290c07 0xdbc18a4607840a) (w 0xc9609c813d064a 0x182621184290761 0x119a305c0e70211 0x17fc253446787c2))) (q (q (w 0x11a4206825c8c1b 0x124c24a857509be 0x32307c51d0a42 0x184e064861181a2) (w 0x158c30ac5710add 0x4e230cc4690c2f 0x3230dc1230196 0xd9a30ec0f301ee)) (q (w 0x3841b1461f81da 0x14642b8850e86c7 0x188e2b384e88c43 0x112e22584130891) (w 0x1042312c5710a4d 0x147a208c4990ab2 0x9922acc53b0aaa 0xf4c2254627856e)))) (q (q (q (w 0x10e415b82688c53 0x18b62b385108c57 0x189428c462f8a52 0x14ba318c3610c4b) (w 0x18d627686338a62 0xa040904637872a 0x1574289412186da 0xdb615184688503)) (q (w 0x3c231cc57109cd 0x180427344a38946 0x18f60b7814e8c77 0x45231fc17d03a9) (w 0x5bc0a8464182de 0x136e26d825a8c87 0xc3c26585250a15 0x8dc1274645839a))) (q (q (w 0x19261e984468c8f 0x13360e6848f0999 0x1292325c43904d1 0xc7c18544a58ab6) (w 0x159c269431f8612 0x145429884d689a7 0xe5a122c35d048a 0x10ec1db462f8c5e)) (q (w 0x66c132464d8346 0x194615781d48c9f 0x14522b7c6390add 0x15c429b46538a62) (w 0x1084215826a8a6f 0x10ae26581cc8843 0x4a61aa812906ed 0x132e07d80f50019))))) (q (q (q (q (w 0x18ec16246558bc2 0x1966227845e8caf 0x101a32dc073022d 0x18042b1465d87ba) (w 0x113c151845f04b6 0x334063800c8cbf 0x188e31185648cc3 0x33408f4663858a)) (q (w 0x3d426585fd0ccb 0x46406385fc8ccf 0xe32333c667023a 0x53c197838d86ea) (w 0x5842c9466982ae 0x15d42ae851c8cd7 0x13fa2bac3610a3b 0x13fe17f852b0aba))) (q (q (w 0x1c263855b090d 0x10b423682688a57 0x181422f446d8476 0x942337c3970cdb) (w 0x8b412046718c7e 0x19d611982508ce7 0xe5a33bc38106c1 0x159c27e467982da)) (q (w 0xd6417d867b8a22 0x19fe116825a8cfb 0xa2c15d468184e2 0x1232145c15702a2) (w 0x157c282448d891e 0xd62247c30f093a 0x752341c4910a22 0x94412782ad03d2)))) (q (q (q (w 0x32342c2330bf2 0x18cc1c846878196 0x17fc2b145778aee 0x1a2e29885208d13) (w 0x13cc169468d89be 0xc3c282848309e7 0x191e06586468d1f 0x117a348c23903a9)) (q (w 0x146424c86938ac6 0xe0422783610d2b 0x1a66060835a8d2f 0x126434dc5630cb1) (w 0x10bc221469d8a32 0x181630283968d3f 0xb12350c4330885 0xe4a351c3930c6a))) (q (q (w 0x9e413046318c62 0xd84290849509be 0xa641bd82d701ce 0x10cc221842f0b9a) (w 0xe4a352c3a90312 0x1444248852902d6 0x2f41bd86a786b6 0x105422146a58d4a)) (q (w 0x10cc35284730d53 0x1a962cd83ad0752 0xd6a331c66308bd 0xd141cb46ab817a) (w 0x1a9435484708d5b 0x1a961d683a90866 0xe4a336c66d0725 0x57c1b186a98c4a)))))) (q (q (q (q (q (w 0xdec15b85bb06c7 0x110c20a847108e6 0xea421982d70d4a 0x752352c59b075a) (w 0x1a3412f46af88ae 0x130c29885008d1b 0x14060de82ff0987 0x1ac610b83c1068a)) (q (w 0x169a257c497095d 0xa042b446b3816e 0x125428a835a8d6b 0x15aa35cc4d70d6f) (w 0x1aee22f86b78d6e 0x144c1ad46bd817a 0x121c00344938926 0x126426d44898912))) (q (q (w 0x1a9635285ee89b7 0x1afe1ad86210ced 0x1a94360c44f0d75 0x1742352c59b017a) (w 0x1a9422186c3885e 0x1532352c3a90866 0x1a4413446c5899a 0x8cc12646c7834e)) (q (w 0x138624b84e0849b 0x752364c2370019 0xf0417f46cb833e 0x1362366c057068a) (w 0xb442f14497892e 0x14ae29581cc89b3 0x1034367c6b90485 0x1af413e80bd0da3)))) (q (q (q (w 0x732369c5c30d7b 0x1adc22e44c7898e 0x17140d185d888bb 0x1ade284830e8b8b) (w 0x1b56149829103a9 0x94c12781810d91 0x1b26311846084a7 0x19c621382870ce1)) (q (w 0x14b42a9c5550aa5 0x1b661bd847a8daf 0x93a36dc1fd08f5 0x7a412746dd804a) (w 0x1ace05e86b28dbf 0x1b861a283490b0d 0x1a371c62d0951 0x1a1a240c4830902))) (q (q (w 0x1b54126824f004a 0x2a421644838466 0x13062aa84c08dcb 0xd9a306c60d06cd) (w 0x1af42e846e78d1a 0x103422f46e9885e 0x158c26f825f0dd7 0x14642908499092a)) (q (w 0x18c2290c0e706ce 0x176a376c47b06f6 0x1bbe16b81890a42 0x3405280a108d9) (w 0x8cc126824f004a 0x35c14c85f888db 0x12a42748109058a 0x1bc61ad85110922))))) (q (q (q (q (w 0x17e21b1c38306c5 0xdcc1ab46f38ca2 0x1abc216847b0152 0x19d40f486f304c6) (w 0x8cc23686f1015a 0xe4c22686d888db 0x12542b2852f08be 0xb2c27484ed0922)) (q (w 0x1b662b2845e892b 0x170c10b82b70929 0x69c23685d50b6e 0x10cc23e86ef0346) (w 0x1ba41d583ad0086 0x11b60b582d706c6 0x120c2d980b70de1 0x11b42eb85e1034e))) (q (q (w 0x10cc16b816b0a42 0x11b637480430312 0x14861ad86e30211 0x11b2371c6e306b5) (w 0x11b635e82d70d2e 0x1246248851106b5 0x166a241c1a70905 0x1aa2236c6a508da)) (q (w 0xe0435f8677020a 0x1a9613c85da820b 0x126624c851906cd 0x2dc354c35b0a1e) (w 0xadc13485a501ae 0x16d421782330906 0x68c13f86d30b96 0x11b41b181050d4a)))) (q (q (q (w 0x166c021843305ae 0xd8e2ae84aa820b 0x1462236c10909d6 0x197423f44838c72) (w 0x93c255c42708f6 0x198a2dac42f0886 0x11ea2e5c44f0546 0x1bac1214639856e)) (q (w 0x116c0e883dc8cbb 0x2aa1eec47d080e 0xac423d44078246 0x1a9635781d508b7) (w 0x135e2b584d70cb9 0x24a32ec635072d 0x15435846d380ce 0x18be31786988dd3))) (q (q (w 0x1b3a225c3690895 0x28c0a846cf8182 0x1bae0b0866c8147 0x17ba377c0c10d75) (w 0x1bce16b86f18d2e 0xe161c2844f0dd5 0xda422346eb8bde 0x197e116865e8deb)) (q (w 0x187c37bc6250721 0x584318461f8706 0x1bee16b86f98706 0xa5237ec07b0da5) (w 0x4fc09d81e5050a 0x10f43724285812e 0x1abc08f8115047a 0x22e0fb808b03aa))))))) (q (q (q (q (q (q (w 0x115c0d582af08f5 0x48c2dd42af83a6 0x1c41578295027a 0xa1403e808b0132) (w 0x8fc33086fd001a 0x169413d86b08117 0x1a92142c04700e2 0x26404981f703ce)) (q (w 0x22c2d181e7850a 0xa160b2815b0312 0x32157c45708b5 0x454091843d80d6) (w 0x9c437380d702a2 0xadc0d58585045a 0x198416b818903fa 0x9c4373445b8086))) (q (q (w 0x35c07c8585045a 0x15fc2be845b02ae 0xca41998379050a 0xbb41888313065e) (w 0x10c16b818905e2 0xa160b6816502b6 0x169623d8415088d 0x16940fe808708b5)) (q (w 0x1d408f445b8086 0xda433345a586d2 0x45c09185fc8ccf 0x1b9c14a80d7064a) (w 0x6ac11681cf03a6 0x160413d86670b0a 0xbac1b4845b0b4a 0x15fc2be85870cc2)))) (q (q (q (w 0x10c16b84330312 0x8fc08283ad0752 0x45e0b6816502b6 0xdd42d186610279) (w 0x115423d838906de 0xa5404c834f062a 0x74c0fb81ff03fa 0x6aa09ec073039e)) (q (w 0x10c33086670b4a 0xbac09e85ad052b 0x4141d680430866 0x48c0a84325847e) (w 0xccc37e800d0c3a 0x16ac1bac32f0652 0x45c19282ed0b72 0x1bec1d68043050a))) (q (q (w 0x10cc1d581050de6 0xa5208bc16502b6 0x16341ba82ed027a 0x5b408b85b10b7e) (w 0x10c219815b02ca 0x11f411f8105075a 0xd9a08bc6fb0de6 0x159c28d811d01ae)) (q (w 0xb5c19286990a22 0xa16082807306d2 0x41414281730b75 0x168c1a2862e850b) (w 0x5cc0ba85bf0b72 0xd1403885c8864b 0x9ec03b85c50126 0x12cc26b813104e2))))) (q (q (q (q (w 0x144c28a855d0a62 0x1de34c80c10c5e 0x11562d883750b7d 0xca419780430115) (w 0x79c2d5408b8666 0x1dc22a808b0b46 0xca41998379064a 0xbb41888313065e)) (q (w 0x10c16b8189050a 0x1bcc23e86fb075a 0x45c21983ab020a 0x162410c82c680ef) (w 0x117c226847b0532 0x14bc29884ed0ad6 0x1712045c345072e 0x13b4165827104f6))) (q (q (w 0xd241cb852f0a62 0x10cc04585870432 0xbb419785ed075a 0x854165408b8086) (w 0x177c2e4827103cf 0x5bc33384ed0b4a 0x14bc2d885310cc2 0x1b6a142c3970c5e)) (q (w 0xd840b7829506f6 0x117c34c844d0b62 0x15c42b585110a32 0x14a429385310ace) (w 0x177a192c2d70a5e 0x11ec14c82b70d02 0x137c2b5845f089a 0x9c407786e688ab)))) (q (q (q (w 0x5bc33385df045a 0x6c05a85b1000e 0x14541ac835b0d32 0x156c24384550a62) (w 0xdec1be830f0a12 0xd0c19e83250726 0x6242df858d050a 0x116a142c04305ae)) (q (w 0xd242bf857d02de 0x1a641c9839706f6 0x1612192c5150a5e 0xadc16386810432) (w 0x8642bf433d8532 0x11ec14c833d058e 0x117c226863106f6 0x14c427684df0ad6))) (q (q (w 0xbac1b48285064a 0x62408b80770116 0x11f437d83ad05ae 0x10cc1d481050de6) (w 0x52420a847a80ef 0x1cc1b4811d088e 0xccc04382ed02e6 0x16fa043c04303fe)) (q (w 0x111a045c5b9068a 0x5cc04c4117885e 0x187c2c180470b6e 0xca41a286e90d62) (w 0xa1616b82ed0b9e 0x159c23d844d0db1 0xe5c318852906f6 0x1252192c34902da)))))) (q (q (q (q (q (w 0x4f42c1433d82ca 0x18c40ad816102da 0x111c20a847b06f6 0xcf414282eb06d2) (w 0x170c2e6821704ee 0x7fc0fe819f034e 0xeb4021818903ee 0x1a5c2eb847d0baa)) (q (w 0xb5c21983a9020a 0xdd4176413d80ee 0x169c2c18285852a 0x5840b2816d0b6e) (w 0xa1214ac04302b6 0x3cc09542858086 0xccc157815702aa 0x1bb2199c313065e))) (q (q (w 0xbb41b48447082a 0x10c16b82850666 0xc942c1428582e6 0x16dc34b85d7050a) (w 0xb5c14a86310706 0x14c427682c6850b 0xd24192c3970a5e 0x7ac04843338432)) (q (w 0x5cc1118071038e 0x6ac04383330b06 0xabc14c82b703aa 0xdec1c185b7050a) (w 0x175409e82950c62 0xb5c34b85d708fa 0xea408283ad0086 0xa5a03bc0770866)))) (q (q (q (w 0x8dc21e408783d2 0x16d209ec251038e 0x6ac0c181f703fa 0x93c11b8233001a) (w 0x60e21782530496 0x56c0b7808b072d 0xd9c1c180d7022a 0x159c28d852906c2)) (q (w 0x11341ee845f0aca 0x341ab842d003e 0x184c128811706d2 0x2c0c2408b885e) (w 0xa5c25582510116 0x74c0fb81fd033e 0x10bc1d582d7039e 0xcbc19481830626))) (q (q (w 0x45c1b482ed0622 0xeb403b81050c26 0x22e21980430752 0x10b436380a906ad) (w 0x7a40ea82870506 0xeac21982330cea 0x11f437841eb885e 0x7a40f2813c84a7)) (q (w 0x11fc23d828303aa 0x7ac0d5867104a6 0xcbc19481830116 0xda417683110626) (w 0x1dc309842f022e 0xea402182d70866 0x1bca03bc105075a 0xda4176832f08e2))))) (q (q (q (q (w 0x10cc2218449082a 0x4141d683a90086 0x18ec130407780ee 0x11b4165408b8592) (w 0x5bc2d24105816e 0xe1c1538468827b 0x7a607c82688307 0xaf20f5c3e108c9)) (q (w 0x402129c1cf03a2 0x752142c00b0012 0x19ec180428787da 0x8cc36e824c852b) (w 0xd94310835a854f 0x41e37181068667 0xfca19ec55906cd 0xb7435443438662))) (q (q (w 0xea62aa853a86eb 0x9a40fb80fb0359 0xa0c043426984ce 0x99a043c251049e) (w 0x49414741a7834e 0xeae28e8364851f 0x9421d6c03b0769 0x1a1eec4170852)) (q (w 0x6a41354449891a 0xaf614182bc8353 0x99a22ac2b50ca1 0x7f4135445b8402) (w 0x69a234c2330bf2 0x11a415e446d8876 0x1b7c12842bd8bf2 0x123627884ee890f)))) (q (q (q (w 0x60a24ac4550bf1 0x60e22783870756 0xaf21d5c1e30451 0x8cc12784690d0a) (w 0x125621c8494857b 0xf601c803d0121 0x99a255c0a50859 0xa6423a44b3807e)) (q (w 0x135e206844d04ba 0x18aa277c3d70d1d 0x1446119850981f2 0x107623b841d08f1) (w 0x93223bc3350c0d 0x10d42fc4479885e 0x145621786748a27 0x7a228cc4350d3d))) (q (q (w 0x5d437e41e9886a 0x14be20a86708a3b 0x1a245c48b000d 0x13140e64007890a) (w 0x73626481cc890b 0xc3a262c505061d 0x142c18744c98a0e 0xc3e286830e8a0b)) (q (w 0x12b21cdc5350735 0x13c425a44ad8a62 0x13162af84c4896b 0x1212003c561000d) (w 0x158426444858ac2 0x12de2ad84b68993 0x73225dc55b0975 0x149427a41cd8a96)))))))) (q (q (q (q (q (q (q (w 0x122e292848a89e3 0x127a27ac5250a09 0x10bc153449f89ca 0x121c00f8184854f) (w 0x10ec1da44e584a2 0x21c13345058346 0x142e0fc822a8a0f 0x115c2438297049d)) (q (w 0x11543254297884e 0x173c16e85d28a1b 0xa5e20a82968a4b 0xd9220ac1a10019) (w 0x5ac35645318c1e 0x14ee36482ca8a6b 0x1aea180c3450601 0x36c244454b8da2))) (q (q (w 0xcec1a0830e8aab 0x157611a828e8ab7 0x9722afc2170595 0x36e06d85618462) (w 0x36605880d90211 0xe4c2b2c4910a51 0x15c60f181848acf 0x97a2c0c18f0749)) (q (w 0x1f40484583831a 0xd041cb45858102 0x12c06f810c8b4f 0x38e071855481bf) (w 0x117a2aac0570219 0x103c1d245b588a6 0x171601983a48b87 0x173602880bb021d)))) (q (q (q (w 0x11822e2c0310b89 0x123416541db83b6 0xe4c2eac5330ba7 0x824107842a8bbf) (w 0xd8c27582ca8413 0xaae27182aa8bf3 0x252271c4ff072d 0x122204ac09b0286)) (q (w 0x36606f80d90b9a 0xec206fc44f0cd9 0xfac2388143884a 0xeba27fc3c308fa) (w 0xfac03b8471084a 0x11c623e83c309fe 0x11ea27fc4110a1d 0x180412e45cd8662))) (q (q (w 0xf6429d45fd89ce 0xc7c16a83088a77 0xc2c0108304863f 0xc1616a83048043) (w 0x1abc0ea82b108e5 0x69a110c2270442 0x88420441a78566 0x89e19683f28443)) (q (w 0x150a204c0b706b5 0x13c61ed82d309e2 0x64e14f819304b5 0xe8a2a1c19b04cd) (w 0x102c23d860787be 0xec2309c45f089a 0x10c403bc3af00ee 0x10419782ec8c3f))))) (q (q (q (q (w 0x18ee07683648c43 0x47a328c0cf049d 0x6a2036c06d01a2 0xca417641a98876) (w 0xe601c83ac8cc3 0xeb61c9862506c9 0x1e2333c067023d 0x3dc08e449f893e)) (q (w 0x19d602e81730ce3 0x1a161f182db0741 0xe5a34cc0c90019 0x13ca352c4010dae) (w 0x181423044f38902 0x94424381848c0b 0x10cc1e18442830b 0x1b1e0b2862e8d53))) (q (q (w 0x1b260b083830729 0xe4420582f90749 0x1a0c1d4852708be 0x146c28f85ff0c06) (w 0x45217cc2dd0bea 0x242368c0cd00ce 0x6ac36bc08303ee 0xfac23e82208357)) (q (w 0x116e101845a8443 0xeb236cc5ff06c9 0x12cc28946db82d6 0x1ab2259c233086a) (w 0x116c35745658aca 0x107622a841d08ea 0xb2a36ec37d0759 0x39c1b341db83b6)))) (q (q (q (w 0x199603586648dbf 0x1ba613c816b0211 0x5761c1815d0759 0x196a010c0210609) (w 0x1c408a430582e6 0x17f4162465b82e6 0x1bb60b083928bfb 0x93a37dc2150591)) (q (w 0xf7c1d046fd885e 0xdb6227836c8dff 0x110621983c30881 0x7aa380c38106d9) (w 0xda43244703889e 0x8b413882428c93 0x1c1e1e484468e0b 0x1392384c46308fd))) (q (q (w 0xa8c30744e580ea 0x6940e1460f8702 0x1c2e0d181c2834b 0x9aa386c1a304d5) (w 0x46a387c5050852 0x10e431c44e589ca 0x1b54158855c8c73 0x14aa2aec1d50d5e)) (q (w 0x64c12f829b013e 0x7ec1f9471184b6 0x1c5621d82668e27 0xe841d281f5032d) (w 0x1a161dd8684832f 0x1122335c16b0cd5 0x28a38bc0b50186 0x740e040a38142)))))) (q (q (q (q (q (w 0x160c0bd4025804a 0x131c24584b701de 0x77c23047198856 0x81419a83f083bf) (w 0x134c0ef8240840b 0xd141c841df8c06 0x12ae14684aa8e37 0xe92012c1e50049)) (q (w 0xd14271433d867a 0x1c7e341851a8e3b 0xf3c390c47d0885 0x113c1c084648e47) (w 0x1c961a3839688cb 0x1c9e1d8833105d9 0x111a394c3eb0c3d 0x105c30f472b886a))) (q (q (w 0x11f41e183eb0886 0x1ca61e1872887d7 0x11c21f5c43707d5 0x10cc03b4471886e) (w 0x69e21d81a680ef 0x14ea331c1650cc5 0x10e420e453b8426 0xecc20f83b6883b)) (q (w 0xc24013831e8767 0x11241cd84108613 0xb7c16e80e904ae 0x18541b083650bf6) (w 0x95e16886930bfe 0xd64329856b08bd 0xa541ac425784ae 0xede21a8442852b)))) (q (q (q (w 0x103435d441f879e 0x1cb616e83a08d27 0x1cbe03081a10385 0x4aa398c2dd06cd) (w 0x4ae0ab815902de 0x97a0acc4f306b1 0xfa2399c0e90462 0x128406241f583ea)) (q (w 0x34433340c58902 0xe0c1c085c08903 0x199e1f683b28943 0xee239ac3ed08f5) (w 0x179a143c437050e 0x3121dcc349068e 0x31607380e901de 0x17aa174c4f905d1))) (q (q (w 0x12f40cc44f98792 0x9ec2e344bd8916 0x1ce6304826a8e6f 0x1cee1e98075038d) (w 0x12e60bd848b0971 0x1cf60ba80710239 0xedc22184310bc1 0x1cfe1c085668887)) (q (w 0xc3a3a0c37d0acd 0xa6c10447438892 0x1b3a3a2c2c50596 0x12e2377c6ef081a) (w 0x12e612082430032 0x1ada251c0070945 0x1a423a3c37f06fa 0x1a46132850d0336))))) (q (q (q (q (w 0x1d0a3a4c45508f5 0x10ec386474b859e 0x9d4073825c8e1b 0xe042fd474d845a) (w 0x1d3e01d82ec8bf7 0x95e227838104ad 0x1912233c44f08cd 0xb7417d475187b2)) (q (w 0xba622482e88ea7 0xd923aac0cd0229 0x3e4132475781d2 0xc1e20283068eb3) (w 0xb22202c41b04cd 0x3cc32d475b82d6 0x170c12d475d818e 0x1d7e1f286448b87))) (q (q (w 0xd9232bc6570e99 0xe04073860f8c1e 0x183e1c0860e8ec3 0x7aa3b0c2790ec1) (w 0x15bc16141eb8aea 0x8bc12d446788ce 0x131c0c684888adf 0x37407284488aeb)) (q (w 0x1d9601786de8ec7 0x1d521fec3d707f9 0xe0c31d475580d6 0x1d9e1be830e8c77) (w 0x1a023b4c0ef0911 0x902340c2c30366 0x125c161867f0366 0x101a0d9c48d09c2)))) (q (q (q (w 0x5b437d476b8476 0x1db606184888df7 0xd9a343c0d30d0d 0x1d8e3b1844905ce) (w 0x1dbe16882d90e85 0x660098019037d 0x1120dfc2cf061d 0xa9426347718102)) (q (w 0x6fc1ac429d853a 0xb3c16f876e837f 0x1dbe0c783a6854b 0x128a2b0c0e90ac1) (w 0x3fc132409f813e 0x168c28885b28ee7 0x85c20145a98b52 0x1dde14f842a8eeb))) (q (q (w 0x1a423bcc1df0971 0x11d2348c0f9056e 0x3e415b862b084e 0xae40ea44758872) (w 0x65e2e281968ef7 0xb0a2e2c40d0481 0x12e612084b903b2 0xd9a2e2c5c508bd)) (q (w 0x3042ca477d85be 0x166a359c6b30b22 0xae439a477f817a 0x3bc3be4735886e) (w 0x1e0604180908efb 0x752024c0490219 0x4aa3c1c21f044a 0x814095c3f10626))))))) (q (q (q (q (q (q (w 0xacc15681d4840b 0x1e16061809e855b 0x1642126c17d0499 0x1c42c447878d0e) (w 0xde01b81c08f13 0x19fa3c5c23b0e19 0x7d61f481f5053e 0x1c32200c3e50801)) (q (w 0x10a4282467f8466 0x6623c6c3cb0e1a 0x666399856103e6 0x1dca0f9c1a30e29) (w 0x1e0c0e245618342 0x6fe22481be8ee7 0x1e3e03080f70229 0x2ce05f80b3037d))) (q (q (w 0x2fe0ce80610381 0x11220cec2d10e95 0x1dca0dfc0b10176 0x1e3438683030472) (w 0x141a1e8c3d10346 0xab42a145078466 0x10bc12784870daa 0xed22a1c233086a)) (q (w 0x1cc2393c3c90e4e 0xad425045598ab2 0x93c36a819b04ce 0x8cc21a842f0a86) (w 0xd5c18983f08e97 0x1742189c42d08f6 0x2dc2d043578e96 0x95415e86550b66)))) (q (q (q (w 0x1b9418943f1815a 0x11f422d81a3073a 0x115420e87490a0e 0x6041f88297092a) (w 0x10d42178515090e 0x10761bd80ad0466 0x8ec23d84770255 0x196c23e81a3084e)) (q (w 0x1d64325864f03a2 0x1a442b080f908ea 0x10d41c185b7056e 0xd5c20e85d70d66) (w 0x4ae056837b0702 0x35c0e8c69d06c9 0x2b421a842f057a 0x165220ec4630256))) (q (q (w 0xeb42db816b01f2 0x165222dc0d70306 0x37c0ad816b0b4a 0x11de34b80ad0a4a) (w 0x11dc1e481a30e1d 0x10d434b82d708b6 0x168220ec41d0256 0x35c15a86550db6)) (q (w 0x1b540cd846904ce 0x10bc28a824f0302 0x116e1198255086a 0xe7421680a90019) (w 0x12cc13381a30153 0xfc414b849508aa 0x10bc28a84870302 0x2b4119845b086a))))) (q (q (q (q (w 0xfc60b083ac852f 0x4ac20e82970ba1 0xab436a824c8257 0x15ac309424d8566) (w 0x143c329837b0a6e 0x11a214bc35b0666 0x145436a81810996 0x10d411980cf0ca2)) (q (w 0x5ac39f441d885e 0x150c0c1859308ef 0xdc0804495883a 0x66c133824d03f2) (w 0x10bc21a82330daa 0x164a01bc0cb0492 0x32126c78701fe 0x11dc126452581fe))) (q (q (w 0x35c24a80d70306 0x93620e812d0256 0x9ac0d086870579 0x10d41198463049a) (w 0xd5c22d424d885e 0x12cc22a85ee86af 0x5f4292810108b7 0x34c065803708f2)) (q (w 0x11de20a826a806f 0xd5c06580d3006e 0x10d4119841d049a 0x68c29780a8806f) (w 0x9415640a98336 0x4ac360402584c6 0x10d42178506849b 0x10bc12784350152)))) (q (q (q (w 0x116c28a81810466 0x2a62178233090e 0x4021abc0a10c21 0x2841ab80d5004a) (w 0x406153800c804b 0x10d41198267004a 0xb5c18340258142 0xd9c22181c708fe)) (q (w 0x143c2f485ff07a6 0xc1e2f9835b06ea 0xd9c03c82d9091d 0x118418e845103c2) (w 0x17fc2b5813108be 0x143c3298053096a 0x58c1ad81070a2e 0x14e2ce85af0bca))) (q (q (w 0x78424f4297852e 0x169c1cb84610ab6 0x12d4294856b0262 0x1d0428b862d0ca6) (w 0x16bc2f8816306b6 0xe6430341e18b3a 0x143c18982af0a6e 0x7841ad833306f6)) (q (w 0x8ac0ea86af0112 0x110c0e3847d03ca 0x9c183829707a6 0x3c0688285003a) (w 0x8cc12a8249001a 0x28406b842f086a 0x98c0d1819b0312 0x93409580a9004a)))))) (q (q (q (q (q (w 0x2a40508101006e 0x352012c037049a 0x94050800901f6 0x9612680370152) (w 0x12c41d181f10399 0x117c2da81210816 0x14dc2b582c7025e 0x143c329848d096a)) (q (w 0x58c1ad81410a2e 0x16842d982530be6 0x14a044c1d70532 0x71c09883d30022) (w 0x41c28b8047096a 0x16bc0b180e106b6 0x1aea008c59d0b7a 0x2941ce842d089a))) (q (q (w 0x14e21784350466 0x168404480dd060d 0xe9416e85e28113 0x102c1ad850f0a6e) (w 0x22415b80110d76 0x7401381c707a6 0x794029847701a2 0x954124828303aa)) (q (w 0x9ac04381890cfe 0x10bc289843508d2 0x12ac00640118466 0x11e40be839d03aa) (w 0x6840438011054e 0x19fc289846904d6 0x10bc01b824d004a 0x46119812b086a)))) (q (q (q (w 0x174200ec3810665 0x1d3c0e240118022 0xcc40ea822507a2 0x141422382030686) (w 0x10a413283c90c12 0x9621a826b0472 0x50a013c3c90d41 0x10dc1e5873507da)) (q (w 0x5b43924037833e 0x21e10f81c680a7 0x3b4044c38307e1 0x2a63be80b2814b) (w 0x69202fc05f0b09 0x3a40ce40d58796 0x21e1e7808681bb 0x117c080c61706d9))) (q (q (w 0xf241f6861e820f 0x71c030800c8243 0x1b52095c3cf0f06 0x4be12583dd0242) (w 0x1b540ea82350ca1 0x3407985ba8287 0x69612b85e28313 0x21e095806b010d)) (q (w 0x16241bd816d0c61 0x7ec0fc821d08f6 0x11cc21f81c68257 0x4cc10081fd023e) (w 0x3403580290382 0x19f4166812b017e 0x4bc1a285eb05ba 0x21c21385ef0bda))))) (q (q (q (q (w 0xa441288423046e 0x10bc067824b0daa 0x1e240b684e2810f 0x4ac0e280bf808e) (w 0x67c333842505ae 0xd1427c85eb0242 0x10bc21887230bda 0x35c04481888243)) (q (w 0x18c41c185ba8257 0x4ce0ad816f025f 0x4ac044878f0b75 0x2fc08a419f81ae) (w 0x48416e8133033e 0x1c8c2f68345019e 0x50c2f7842f0862 0x10bc043817d0302))) (q (q (w 0x442ed81a50bc6 0x17fc054835a810f 0x149c1be837f0c5a 0x2a61cb86310a52) (w 0x1c8c0b286ad0bd9 0x18b42f785290862 0x178c2d6835b04ae 0x62408c40bf885e)) (q (w 0xdf4228866c8243 0xb7c31680b30287 0xe5c054852905b2 0x1c8c0b285ed068a) (w 0x2fc12b85ef0862 0x21c2ed85e30b5a 0x92a043c42f0022 0xc32054c0cf0daa)))) (q (q (q (w 0x10c0d740b385aa 0x70c12881f70612 0xda403a83d30e76 0x10bc32484330846) (w 0xc4419480b28087 0x1b042f740b3863e 0x10427280ad0862 0x60418f80b305de)) (q (w 0xda421184330086 0x21c1e9864900ea 0x372021c42f0022 0x17dc39882fb06fa) (w 0x21e3be82dd0bea 0x13e439886250a69 0x10c439184470bda 0x166c12b80e70bde))) (q (q (w 0x441b585e30bb6 0x1c1a059c043085e 0x113c08340bf8866 0x19406a41078702) (w 0x10e021859a81ab 0xe04227816b0cd9 0x92c11a863e8313 0x183a0cfc6d5049e)) (q (w 0x62402141a584f2 0x17e111805e8313 0x176a0d7c5a70ecd 0x1d9408640118022) (w 0x12bc2ff81bf0383 0x18142b685630ab6 0x5ac36e827908c2 0x146c3b141bf81ce))))))))) (q (q (q (q (q (q (q (q (w 0xf5c277830f0d06 0x1b7405d80b1037e 0x39c0b583ad06fe 0x67c2f680370bd6) (w 0x16b42dd84310e46 0x2241d6837b0bde 0x5ac00880e705e2 0x10c05b80b30312)) (q (w 0x5ac290842f015a 0x10c00880e704f2 0x10e0af83ac8023 0x61a059c3d70ea1) (w 0x7140f187270012 0x2620b84130386 0x1742021c3830085 0x541ae40118022))) (q (q (w 0x57e1b48628802b 0x6720c3c6950e61 0x1c7c39841898d0a 0x6541d48188837f) (w 0x1b9c28f840b08a2 0xb743988187037e 0x61e05a822d04e2 0x1c620c4c4d30ef1)) (q (w 0x97412085b5053e 0x138424b860303be 0x8b413885230a36 0x123424b84b8837f) (w 0x146c24b877883af 0x68c39341e18a46 0x7ee12b85ee83e3 0xe040e8421f8bb6)))) (q (q (q (w 0x11f4112c5ef03a3 0x2242dd422b81ae 0xff211bc0d701f2 0xc3c26e855103ea) (w 0xd1438b81890a9a 0xc9c16e82df06fa 0x4f41b383650bc6 0x16b405680b5037e)) (q (w 0x4ac367854b001e 0x17b407b8271045a 0x2240d885bb0bb6 0x8dc095c01101ae) (w 0x7d6115847f08c6 0xcc2b487850925 0x8ae34b83850cb2 0x4412a82250bde))) (q (q (w 0x2b42a542258206 0xda403a82710236 0x8aa11bc5e90bc2 0xe040e886590202) (w 0x40c008821f046e 0x1822080c1f5044a 0x68c386826508de 0x9261e985e2844b)) (q (w 0x138a126c3830dd9 0x5b408e8263808e 0x1cf416e85890266 0x1052148c43f09f2) (w 0xa5e31586270476 0x1d5414b86f90b75 0x8942f582dd0266 0xd1436385ad0522))))) (q (q (q (q (w 0x4ba099c47d0bda 0xc240ad862b05ae 0x192408d811d0836 0x9242f1836900ea) (w 0x46e21880110266 0x864097c5d5072d 0x9261dc813382da 0x2b432d813d0b12)) (q (w 0x1b3c2a585bb0b5a 0x17b4138822d014a 0x46c09ec0110bb6 0x4060fa810108fa) (w 0x166a08dc22b03a1 0x4408081d18d7a 0x7d61e482248203 0x89611682710d9d))) (q (q (w 0x15e2115c11b0bc1 0xa8c380803103ae 0x2d4116865f0c1e 0x6220ebc2710a96) (w 0xe5c271852905be 0x163c023816d068e 0x17040b7865b022a 0x2d40eb82370b66)) (q (w 0x894052854b015a 0x6c41158271045a 0xd14099422b8d7a 0x4ce2f885e50b16) (w 0xee40b682630229 0x8de2d8858d02de 0x6240f084fd010d 0x21e1a2818701de)))) (q (q (q (w 0x8b40d882dd046e 0x2b432d80b5044a 0x61e00882710a96 0x61c2f382490b0d) (w 0x152c056865b0266 0x16f2099c01104e2 0x4cc2df85b9010e 0x2d4052822d0362)) (q (w 0x21e00882710a96 0x4ce1a286f70be9 0x113c23283f708b9 0x18b430a85290722) (w 0x61e1c0835b0a1e 0x5a60b48349072d 0x1c5c1eb84f705a5 0x1a0c1ad84610186))) (q (q (w 0x14a4075862d0c06 0xe0c075c6ed0112 0x78621a81f08313 0x220f8c0e70a41) (w 0x10d40d181e10072 0x261e48027082e 0x9e2dd82dd0df1 0x178c00485090bd6)) (q (w 0x166c08d815f0bde 0x4411f841f0836 0x16ea01cc10104aa 0x4cc1bd838308ea) (w 0x17bc2f180090bd6 0x166c2f6811b02be 0x954008823f0072 0x1af400840098202)))))) (q (q (q (q (q (w 0x4ac09e40098012 0x46e0df87308073 0x75c2f9822b01ae 0x152c06180b50362) (w 0x3209ec01104e2 0x46c06b8755080e 0x106420d816f0f1e 0x1c8c2f585ad0b76)) (q (w 0x4ac043411b8862 0x75c112813d0236 0x2d405680a50362 0x44138854b0186) (w 0x21e2ed859b0bc6 0x404043815f0b35 0x87c1f58038810f 0x21c2ed81d70b36))) (q (q (w 0x178a01cc1b10022 0x40401c859b02be 0x2600480110d7a 0x68c28283030389) (w 0xb9c17187428023 0x88c10e81d48073 0x65417386e6810f 0xa6c14f852a8203)) (q (w 0x4ae14d87768237 0x40209ec68d06c9 0xb7c373410181de 0x804132415f831a) (w 0x3bc0c6813c837f 0x75e1f683b0831b 0x75a10fc5290721 0x75e21b81d50d96)))) (q (q (q (w 0x1dea115c43b0e71 0x12c08642378562 0x6426183008097 0xf8c3af40198026) (w 0x92631b82ca847f 0x5dc120426382da 0x57e077815e84cb 0x1e12148c4390e91)) (q (w 0xf2c0084297817a 0xabe13a86568023 0x662158c2770e89 0x5c402f4005800a) (w 0x10e070804280bf 0x3861e083bf0be1 0x6ea0ccc08302a9 0x58c08442c7877a))) (q (q (w 0xb5636283e885a7 0xbbe0b2816b0b21 0x3b41b284830591 0xc061c181610542) (w 0x170a183c0c10b59 0x148c28f84e10752 0x17fc1b181c08613 0x128a0e0c4e709d6)) (q (w 0xa64235430d85ce 0xecc21483df04de 0xd9416b80d7076a 0x10ec2ff86150cee) (w 0x33c0cf426f8702 0x10a411c81d68627 0x75e0d184550e2a 0x2140ab832b0131))))) (q (q (q (q (w 0x68c0fa8024863b 0x7840208504804b 0x73415541e18792 0x7d60fc81d4839b) (w 0x131c24584bb0009 0xf140d1826e800b 0xbe01782e884df 0x1c62025c0e50095)) (q (w 0x941db42ab82ee 0x17e408640258792 0x5dc0dc42e9842e 0xaae11682aa8373) (w 0xba02bc05705d1 0xbe1b2836706fe 0x14cc366835f0729 0x85c02b85d30a06))) (q (q (w 0x6202bc34502d6 0x92200cc3c10036 0x1e2a124c345042e 0x94c28542e981ea) (w 0x24e040809284a7 0x55a193c0ef0b05 0x20c18e814f071a 0xcce2ff863a863b)) (q (w 0x3842f383bd0bc9 0xd5e19f84c881c3 0xaa615480ed0a61 0x4aa114c1e50451) (w 0x84e16582c50426 0xc521aec05d0229 0x1da21a5c34f0696 0x9641d3434f81d2)))) (q (q (q (w 0xe921b6c5370932 0x5b42be438d8ab2 0xe1c154439582ca 0xdc61b883788553) (w 0x15d21bcc3c7075d 0xaac12043878316 0xe6611684e1092e 0x9121cec31b07b5)) (q (w 0xaea122c17905a2 0x104c20242bb8406 0x2ec00a810e8747 0x14a43168533095e) (w 0x43e1dd8752802b 0x4e08680130211 0x18041b180db0892 0x2ca06dc4e709d6))) (q (q (w 0x119a084c45308a2 0xf243854363842e 0x70c397843c874b 0x112a0e1c2e90346) (w 0x1db21d3c47d079a 0xb3c1ac43b3816a 0x8640b382ca8773 0xf1611685fc82cf)) (q (w 0xf2e05880bb0915 0xed41d7820107e5 0xd6433d810e8403 0x1184311855e821f) (w 0xf1c1758020875f 0x1ae434982468043 0x79e0b681e6848f 0xbae26986030b89))))))) (q (q (q (q (q (q (w 0x79a163c217058d 0xf461a383b58cba 0xf6e0c782dd0dcd 0xf763988625072d) (w 0x28605080a70271 0x86a053c3d908c1 0x122c26780e50092 0xb140f7842b090a)) (q (w 0x7dc3b840498596 0x3960408669063a 0x37a0f7c29d0591 0xcb4010421b8702) (w 0x861bc82010622 0x80622084170e51 0x100a14ec22f070d 0x2aa108c3c10422))) (q (q (w 0x78c0eb4311847a 0x5a431a8166863b 0x6c347416784f2 0x24a196c35906b6) (w 0xa8c37d409380ba 0xe1e10183f286f3 0x173c2d580cf0b31 0xa0c0f281f487d3)) (q (w 0x7d60b2866c83cb 0xa0e176832f0b99 0x6a2143c457050d 0x143415e42ed81f6) (w 0xd72197c233090e 0x1bfc23d40f781ee 0x5521aec44d0816 0x11f410043f1824a)))) (q (q (q (w 0xa1e21282868403 0x15a1bcc27706f1 0x30c122405784fe 0xfce05b8520848b) (w 0xaaa1e8c16d07a1 0x10cc01042ab84e6 0xe6613983988043 0xeb21fec45108bd)) (q (w 0x1a8a201c16b01ce 0x9c411681df0256 0xd6400d80c50916 0x14a407780e90c5a) (w 0x6e1c98567075a 0x31611682750485 0x12c30583cb0561 0x42a025c4af091a))) (q (q (w 0x552028c0510176 0x28c091813903ca 0xb7418485f48147 0x1a02085c18f077e) (w 0x7a2121c4e1091a 0x2c401741e98476 0x144374810d0aaa 0xbe0b580e704ee)) (q (w 0x14621983c70de9 0x9d617380ef0679 0x5ac13e80bd03e1 0x1a1c0be80d484fb) (w 0x39206ac19f0aba 0x5cc07b40e58716 0xe4c1bf81ae8613 0x8fe11f872c835f))))) (q (q (q (q (w 0x7ba19ec16b072d 0x8bc2fe40d981b2 0x18cc06d81ae83df 0x22c276819101b7) (w 0x5ac073820d0eb6 0x39c06d84ec8117 0x64607381c081b7 0x2c4026848b0425)) (q (w 0x123425786e9021a 0x13613c86ad0a66 0x7062bc848d06f1 0x1c02097c165025d) (w 0xbd41b041c18382 0x149c31685ff06b2 0x1d6a109c3910a52 0x38c263820d053e))) (q (q (w 0x123429d8015009a 0x14a430185b50a66 0x18c200ac16b0d5a 0xf5c302404d86fa) (w 0xf6410840e38682 0x16c405b859e841b 0xc54072800c8423 0x494093812303aa)) (q (w 0x18740b8863d02ae 0x17ba072c07f00fa 0xab411b85db0e02 0x2360468336824b) (w 0xfbc103808f066d 0xec046408f8bde 0xeb406b85128077 0xab40b586bd0ba2)))) (q (q (q (w 0xdec03e84030bb6 0x48c02e800c811b 0x18740b8814f01ca 0x17603d808d0b36) (w 0x341b980c70621 0x2040a3831503aa 0x1fc03e80850106 0x1ec046859b0c3a)) (q (w 0x8dc32c85ee811b 0x17409285730c06 0xa3a02ec07d011a 0x1164094823d026e) (w 0x20418a81d5001a 0x1fc03e80850106 0x23a046c05d00f6 0xfc2ed82790c1e))) (q (q (w 0x342cd80ff0082 0x75406b861d062a 0xfc40ab81270246 0x1f40b8808d02aa) (w 0xfe02e807b00fe 0x23630e87610b35 0xec04c8329008a 0x75415d81fd03f2)) (q (w 0x8dc2f782ad0bb6 0x74c046828a8077 0x17bc15685db0076 0x2340a8403b846e) (w 0xec18a8127008b 0x17403d807f02e2 0x8dc2f782ad0bb6 0x11201dc07d007e)))))) (q (q (q (q (q (w 0x5c401d800d0246 0xab42ed805d00f6 0x1f401f82370bde 0x2ac09a83768077) (w 0x341aa828d0512 0x2040a2831503aa 0xec0a480850106 0x1fc03d805d007e)) (q (w 0x31c0e8403b80fa 0x32c022c5d1007f 0x158c30a85fa80bb 0xe4203fc2990cb2) (w 0x85c1a282c30c6a 0x42c2f584710bda 0x8b40af84890e8e 0x125c12186728103))) (q (q (w 0x2041dc8517011b 0x23e138854b0186 0x23c2f183690609 0x1af42cd875d0b8e) (w 0x1fc2f782b70bb6 0x17409c86d50ba2 0xec0b88083029a 0x1fe14c8123013a)) (q (w 0x25c190832b0629 0x4e409d81e506de 0x5c403f815100ba 0x174202ec1230076) (w 0x129c14986010e9a 0x5ac2f7810d046e 0x24402381a504f2 0x2842cd80a30bb6)))) (q (q (q (w 0x18740a4814b01fa 0x5c414c805d01ae 0x66436a405d8076 0x9f420185d106f6) (w 0x3f42cd85db02e2 0x1fe02e81230c3a 0x13841cc829b04b9 0xd9409e85230316)) (q (w 0x13ca047c271045a 0x6ec1ac836105ea 0x5dc28b8523097e 0x4ac12c839903be) (w 0x63414d829f0582 0x152c061808f045a 0xbcc279408f84e2 0x14cc1ac83610722))) (q (q (w 0x23c04685170a46 0x30c2e3818d0916 0x4b400d854b0eba 0x8b435e859b013a) (w 0x176a046c37b04e2 0x1af42cd808d03d2 0x54c1b78315062e 0x20c36a85d1010a)) (q (w 0x2160b88123029e 0x1744042803f0275 0x1fc0a780830daa 0x174091803b02e2) (w 0x186c0228138807f 0xec0b88123007e 0x18b41fb821e807f 0xa72022c35b08ba))))) (q (q (q (q (w 0x18c338405d8462 0x1fe34c818480c7 0xcb2042c31b09e1 0xdf41bf83d70c5a) (w 0x157c2ef83af09d2 0x1af42cb408d842e 0x960f08024811f 0xe9204bc61508c9)) (q (w 0xcc41818713063a 0x10cc28283b10022 0x11fa008c1a30792 0x10a40f983b708de) (w 0x2661e4872b0022 0x7140f181d708fd 0x2643268303074a 0x68c1e4872b076e))) (q (q (w 0x18a423783868133 0x14141d880110662 0x10cc04c84170746 0x1c32008c1a30792) (w 0x26620b841b03c2 0x9613384290049 0xedc0d1843308de 0x10cc012409d8792)) (q (w 0xdac39540258346 0x2861e480110132 0x3412980230da5 0x44408980fb038a) (w 0x2840e182e901f2 0xcd428284290e1a 0x80c1c38343044e 0xf2439581a3013a)))) (q (q (q (w 0x8e0088099004a 0x4404c847f076d 0xba41b5409d8792 0xf2404c872b001a) (w 0x5fc0e140a18022 0xa4415b80a1050a 0x18840208425013a 0x8c32683b10456)) (q (w 0x68c0088099004a 0x462ed83c90866 0x35c07c81830b75 0x3407f81a88047) (w 0x69c36a82a70c8e 0x11b2012c233085e 0xf1c1b54041856a 0x10cc23f84450a32))) (q (q (w 0x15c2f14099885e 0x58412440578bda 0xfc006409d8706 0x3e407b86d10143) (w 0x16240ba809d0b76 0x16b42a583d1015a 0xd142cd87370d8e 0x176c2f680570bc6)) (q (w 0x58404640578022 0x106c28487370b76 0x2760e882f100a2 0x2f42878045012d) (w 0x11622783810d56 0xda402884170041 0x1a5c16b80450b36 0x15c1e3809d0bde)))))))) (q (q (q (q (q (q (q (w 0x171c00885db0bda 0x1bac2dd40218022 0x1fc068832f01f2 0x8cc217843305da) (w 0x16ea022c5d10132 0x41202bc51102ba 0x59402b859b04fe 0xcbc36a80d70b5a)) (q (w 0x10410b842f049e 0xb4a020c4330466 0x16b42cd80d704fe 0x16ec01285110c56) (w 0x18b42578529049a 0x96119835b0a2e 0x171c01280ad0081 0x4401085d1008a))) (q (q (w 0x158a008c5ed0bb6 0x17bc010c659012e 0x105c03b83df0e52 0x4435480110786) (w 0x176c137869a804b 0x27c36c40418022 0x152c16f85630186 0x10439b869708be)) (q (w 0xe1422783810d7a 0x1a1c19740418bc6 0xbb40fa85ad0046 0x176c119844f0702) (w 0x10cc02085d1085e 0x1744217844706d6 0x441e184330082 0x113c1c081f48047)))) (q (q (q (w 0x2b435387868083 0x8cc19781a90702 0x176c02884330082 0x2b400e40418046) (w 0x19ac1c9401d81ae 0x15ac31981a70942 0x1b54177821a808b 0x8cc1278659008a)) (q (w 0x176c0288041003a 0x8c008802508fa 0xd940198296803b 0xe041c2869706b6) (w 0x158c2b485ff0502 0x742e8844f08be 0x1dc1ef8020803b 0x441e1801d082e))) (q (q (w 0x44012847d0bde 0x7621780be8023 0x42010c40b08bd 0x6bc024402384f2) (w 0x90416581d9099a 0x134c256863309ce 0x5ac26e84df0c02 0x432012c0b9015e)) (q (w 0x12f401680350c1a 0xa7c14d802504be 0x8b40b580e7055e 0x6c41cf80b9015e) (w 0x312012c0230022 0x9437484a909a6 0x22a012c01101ce 0x5ac0d784cd053e))))) (q (q (q (q (w 0x39c37186e8805b 0x13b40ed40338022 0xd625484ad0c06 0x16fc1bd803701a9) (w 0x10c1f9801b0422 0x44073810306d6 0xfac00e816b0046 0x8c29d85d1085e)) (q (w 0xa6c016404182d6 0x13b40c880db0c66 0xa6c0f7404582d6 0x5ac02282c48093) (w 0xa7c002812a808b 0x4340098765008a 0x149c27084af0bfe 0x5ac024802d0a66))) (q (q (w 0xdc0cf400581ce 0xe7c002401386f6 0x10401180110362 0x84400985be806f) (w 0x40c02183f30036 0x5ac011801101ce 0xdac1f580ad085e 0x740818033006e)) (q (w 0x149c36440138ba2 0x9400940238666 0xfac2f640138bde 0xce10c8262804b) (w 0x5bc3c786650241 0x152c05685bb0b5a 0x8b413880a50d9e 0x7600e85d10022)))) (q (q (q (w 0x178c25b87470425 0x152c06182eb02f6 0xdfc059403784e2 0x14a41618391053e) (w 0xfec1fc803709d2 0x2422883d907ae 0x6c422f85b508c2 0xecc3a3403784e2)) (q (w 0xd141dc877d0426 0x17fc14080090bc6 0x9401b85630ad2 0x9c42a581070bde) (w 0x8d404340378022 0x340c08251038e 0x5cc32d80f701e6 0x19e42c3404180e2))) (q (q (w 0x1162dc80410dc2 0x14c2dd80410b11 0x18cc1ad80ad008a 0x1062b4856b0502) (w 0xa7c2d681650649 0xdfc39a81090626 0x178c10985bb06f6 0x2422683fb07f2)) (q (w 0x94020845f08c2 0x4405281070bde 0xda401b85d1085e 0x262cd83c9003a) (w 0x76151829f05a9 0xde12e805d04c1 0x10611682770365 0x24a022c2210bdd)))))) (q (q (q (q (q (w 0x1bcc185405782e6 0xf0c1b480730402 0x178c12b804480bb 0x4421983c300ba) (w 0xc8c1b840458b36 0xeac09f81390052 0x147404d80830452 0x5cc05080cd00ce)) (q (w 0xd14046405780ae 0x15c2d68165025e 0x171c2f68277042e 0x166c0048011008a) (w 0x85c1a2812e808b 0x1441f585e30bda 0x17bc11285d1085e 0x9dc2d681650b96))) (q (q (w 0x4402285c70076 0x232022c59b0012 0x242e3827705e2 0x1bf42e840578022) (w 0x15c10085ec80bb 0x166c1e885e306d2 0x7042f7816d04ee 0x2402285c70b12)) (q (w 0x5b41da40458022 0x242e382770672 0x2cc1ff40578022 0xb242da829f003a) (w 0x14b424686030aa6 0xdfc1be85330a52 0xce400d853b072e 0xe7c097821704ee)))) (q (q (q (w 0x85c00882770672 0x118200dc0090b8e 0x7241ec83990ada 0xc9c08d401d8396) (w 0x8b413b84e10082 0x1a3c14f808080e7 0xdfc1be83d70166 0xe442da846106f6)) (q (w 0x145c299856d06b2 0x2d4061801d00e6 0x199a00ec2770a96 0x10cc1418473087e) (w 0x1984143407787da 0x6ac11b855d00ee 0x284033826d0902 0x10bc067805101ee))) (q (q (w 0x41c2f7801d0ba2 0x6c0b285ad0076 0x171c19c801104aa 0x15c2c481730012) (w 0x11c200dc59b008a 0x178c18a81fb0712 0x17b41a6835306a2 0x4402b85890036)) (q (w 0x942f7401b808a 0x178c01182a9068a 0xf142e8842f00a2 0x9dc150816101da) (w 0x4400d85c70b76 0x552004c59b0012 0x157200dc0830572 0x7600d813900fa))))) (q (q (q (q (w 0x1722011c5330059 0x12c0114005800a 0x180409580368047 0xc64253803509ea) (w 0x14cc1ac802f072e 0x172402585170a46 0x2ec1bd837f08e2 0x148420185ef0026)) (q (w 0xe7c07387610dba 0x240b5801104f2 0x14ec0118004804b 0xfd41cf816b0092) (w 0x2413c80e7004a 0x1c2400940058022 0x10cc00283c90d3e 0x941fa85d10012))) (q (q (w 0xb1a002c0090d7a 0x3e43684009831e 0x15dc381401182e2 0xcec1bf83908027) (w 0x9606785d08047 0x32016c5130ba1 0xa9c2e8402f8612 0xde28b835a806b)) (q (w 0xde01b84b50261 0x1742022c17d0ba1 0x93c2e8404984a2 0x15e12585d080a3) (w 0x174203bc0d30ba1 0x3442e8407f8192 0x21e0c085d08103 0x1742045c2330ba1)))) (q (q (q (w 0x1b542e8408d88f2 0x25e28a85d08127 0x174204cc5190ba1 0x14442e8409d822e) (w 0x28624385d0813f 0x1742051c4690ba1 0x1b42e840ab8966 0x2be15e85d080db)) (q (w 0x174205cc7870ba1 0x16a42e840bd8aba 0x2a605485d0817f 0x1742062c6470ba1) (w 0x742e840c9865e 0x7400d8092803b 0x104c21180488037 0x32e1058400803b))) (q (q (w 0xbea04ec4350139 0x7c2066c2cf067e 0x171a067c0b702c6 0x63c280406180c2) (w 0x99c0cd809281a3 0x19c04840d38116 0x3d40ff800d00f6 0x34c134826701f6)) (q (w 0x284064809308aa 0x15fc01286c300ba 0x22c12a809f017e 0x1b5a02ec43908c6) (w 0x3405e807b003e 0x2e407e80970142 0x1b0c055802d04ce 0xbbc15b84390116))))))) (q (q (q (q (q (q (w 0x5b402e866b0af6 0x5ac0ad816502c2 0x5940b085a280bb 0x176002805c8123) (w 0x27e07c81610b75 0x7405180a90729 0x20408a8067003e 0x2ba00ec09f02b6)) (q (w 0x1afa033c6c3086a 0x16bc1b483e905ba 0x16cc00681a90cea 0x9403f8091072a) (w 0x40c02e808b015a 0x19c0b2801d013e 0x15ea00ec09f00ba 0x15c4046409182d6))) (q (q (w 0x24c03e805f007a 0x28c15680770172 0x10d4016806704d6 0x1740ad808b02d6) (w 0x5b4048866b025a 0x1b5c133402d803a 0x1ec1568093003e 0x10d405080510092)) (q (w 0x22c05c800d0d86 0x3fc07e816b025a 0x19ac0b68091005a 0x74177801d02b6) (w 0x7e0ba86d0803b 0xfa016c0fd0ed5 0x9dc004400b8016 0xf61de80ca8013)))) (q (q (q (w 0x9d201fc279019d 0xd240194049832a 0x6e0b8801a8067 0x171a028c1790555) (w 0x88c2e3405d879e 0x11602285c680bf 0x171a033c3d30b8d 0x1c42e34077843a)) (q (w 0x1d603a85c680e3 0x171a035c06b0b8d 0x21c2e3406580ca 0x2460cd85c6810f) (w 0x171a037c06f0b8d 0x6c40d6409f8342 0x28e0d883d48143 0xc7a025c2790095))) (q (q (w 0x10c439040a986d2 0xe5c18c8038815f 0x148c29983590dbe 0x12c05880bb0a2e) (w 0x39c36e827f0a42 0x2c2c4403982d6 0x1712005c5ad0b76 0x145c32984970ad6)) (q (w 0x2414d80508097 0x130412d87330326 0x9ec26884d50c02 0x1602004c18f045a) (w 0x125c29b856d0042 0x19c223405189a2 0x20404380568163 0x20636180b080af))))) (q (q (q (q (w 0x189c11d809f0019 0x1d4054409f8c56 0x824095856e8153 0x115405540b1841e) (w 0x1160438045001a 0x3205cc05d015d 0xe82030c06100d6 0xf5c230406b85ca)) (q (w 0x1aa05dc3fd0d6e 0x13bc20584f307c6 0xff4230845f07ae 0x182035c6030d06) (w 0x26a05fc11f01e6 0x17e0b8807d00be 0x73c15a81bf0521 0x50433580d880fb))) (q (q (w 0xe24093801a8137 0x77c04284608037 0x1a0c1ce8460810b 0x8b413240cb8c06) (w 0xc2400f800c819f 0x1de03b878081a7 0x47408c80c700c1 0xbac0bb80ca80c3)) (q (w 0x14cc246855e818f 0x58413d8345072e 0xecc30180ba81ab 0x6f417082db097e) (w 0x36610b827b0d62 0x17da06dc3bb0bd5 0x67408740e58d16 0x15ac01180ba81db)))) (q (q (q (w 0xd6434186530a52 0x3ce0b286308047 0x4ac3ab80190915 0x17fc19380cf0e0a) (w 0x153c27084970082 0x8b410b827b0aae 0x4ac22986628033 0x1a0a020c4f50c8a)) (q (w 0x152c0618603010a 0xefc16e80d0810b 0x3d600285ea81a3 0x8ec03e82050c71) (w 0xadc07c84270472 0xdec1c185b90a12 0x77424f407d800a 0xd241a0855b002e))) (q (q (w 0x18bc3a08037048e 0x16b40b285ed0182 0x5bc05f8060802f 0x1bc032800c80c3) (w 0x124301802080cb 0xdd41b383b30a36 0x29a010c2dd069e 0x91c329817b0ad6)) (q (w 0x102c11f404986b6 0x118422f85b507b2 0x146c28f86030752 0xd1408782cf0776) (w 0x65a037c13306fa 0x180c29b845f0816 0xac17f84fd09f6 0x12438b806f0e62)))))) (q (q (w 0xc3c25b84bb0042 0xb441be837f0e8e 0xd140878133059e 0x3d42f183bb05ba) (w 0x14cc1068072817f 0xb3c3a3871b0032 0x8b40af83b30046 0x30c05a834504f6)) (q (w 0xacc05084208033 0xc2400681e9005a 0x642ee801101f2 0xf4405685bd0b16) (w 0x16742f2854b01aa 0x66002827b002e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,231),(3,216055242866692),(4,11400596800938936016937),(5,80816118136848),(8,6752224489640379424901),(9,572019281996005456),(10,508946893825826841),(11,16107405365),(12,72542928383470070846005272),(13,77077101390495557019115572),(14,12281348129),(15,707149264204210309),(16,119989724983430174661320708),(18,86321931657268),(19,10604044361),(23,5866753747556284637316),(25,62128715661329),(26,103366375022644),(27,17594132365324),(28,56628540153881),(29,87421711687821),(30,13577312601638340780073),(31,3691225113),(32,222852783929008265773390856221),(33,253977),(34,9408663727043187736616),(36,10773407474944013664260),(37,187470491066404),(38,6107480096),(40,11400556268543296331817),(41,23622918161),(43,846760851511083048),(46,16175145000),(47,62870525909568882736169000),(48,7969709598505209856040),(49,7969898751339229552775),(50,110510717607976),(51,15638011944),(53,1032550195794295250226291818500),(54,7969898751338826735668),(55,188573828309065),(56,84122371432488),(57,130868249353846688470679556),(58,110511187370024),(59,52896408282395678191190056),(62,77077876338408531528769608),(63,84122639949876),(64,1108004269078249512),(66,15385089000218208673842),(67,90718635196456),(68,253974),(69,12282388532),(70,103366375276596),(71,100065759117365),(72,100617059360808),(73,103915527053364),(74,62870636590030026458628232),(75,100616321007668),(76,140753059110964),(77,6491064365531781745506202151018521),(78,127557845835828),(79,9408663723744921944104),(81,1080992019110232105),(82,450591),(83,25502294061),(84,8560194582588253306920),(85,104465886666804),(87,140204109078760),(88,122112945014635065558507558),(89,4169455102501000265774),(92,140204109078568),(93,217728804593742),(94,9408623198495705374772),(95,109958746513448),(98,1098981673708707892),(99,15386223929314538594345),(100,9076897063189559279668),(101,229272602935340),(102,1477237857550147654),(103,11363446581224343445545),(104,255039829302657495793232322568),(105,48060594296453870786855057),(108,2292169807873343435428004045692936),(109,126451421356105),(110,27203708962205364761321478),(111,8523595808),(112,1080990367828746281),(113,7583932448),(114,28790546511),(117,508958439771643935),(118,279805582039125282952212267014),(121,6308806685),(122,102),(128,463901551636135943),(131,1040439),(135,508963388111003716),(151,43984223600669),(153,62129319952457),(161,745504),(172,12544128283277801865220),(175,2693476866580652826631),(179,62126098161681),(180,193521629995025),(195,8523751444),(196,62127239241759),(201,11437445227251558137903),(206,3320765254175459262470),(220,732877430173990796885817081864),(230,38083487868852574695555102),(232,1245237),(239,1878031834496253997),(243,175925618876433),(244,855784545185898643),(245,4686022496006085263430),(269,1040416),(283,140200551743647),(290,2693476865481141198853),(294,2883615),(299,8523423799),(306,11363446580124630491177),(330,468418346611146760),(338,405364103403053074),(344,1819630175009447968),(380,56631157661734),(384,30790016958495),(387,10469416981),(388,716156463324733575),(390,255037108518469977442206498820),(414,23622975513),(421,119860794826897),(423,218256749289476),(427,1769964137016311881),(430,7261734061884462672133291944763462),(433,4685981958109129015337),(438,124825649627337669183266871),(442,56629747957780),(450,1040415),(454,31435871780652443064647702),(461,27381252195),(467,140203907424409),(468,3481959),(473,218256615055366),(476,22817644617),(488,40135932846097),(493,31132533331943281901510678),(494,463914746983481366),(510,3113051),(516,22817251353),(520,227057339220018),(562,25636626542),(581,222652312633348),(582,3547457),(584,3416084),(594,3252503),(599,3547417),(603,3252517),(610,213861052039244),(613,100615582834820),(619,6288180879510229744508012237086742),(620,13422338053),(621,15237289858851003580454),(631,34156176199688195116933124),(639,187474920620082),(644,1148518522240098457),(656,252219172996694036),(667,3383655),(669,62126165434400),(677,3758530580),(687,1441214006923960352),(690,62127306178580),(691,6308495380),(704,108202698242201285109932073),(730,3113019),(762,188023401332809),(763,22952075343),(769,3416445),(780,1715941285204574270),(782,87421443301508),(789,1148518522240098454),(790,3416405),(800,5866771764703841648776),(801,67101249760377172994998414),(809,3514709),(812,3113087),(817,67074370502685),(823,8187936800),(833,3416132),(836,3121495),(850,4169459613797343166496),(858,3121493),(859,217709342736460),(862,434201),(865,2007092),(887,3758530589),(888,2080838),(892,573471),(904,51509674063520575171931068739289661444),(907,224853684822022),(910,4169432575156477493256),(920,188023401160726),(928,6107168788),(931,26575888460),(951,108202919607636518030991401),(954,13577312604388730732585),(959,10200981525)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2752312,get4 s2752312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2752312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3b4015803101b1 0x17dc39880b506fa 0xd14037854b0266 0x6400280e104f6) (w 0x14fc03584dc8047 0x40406780730e22 0x2d4116818f0012 0x2613d854b0186)) (q (w 0xae1c0807d0bd1 0xa6415b83630bd1 0xc2400f800d03d2 0xcc2dc858701f2) (w 0x242ec802b01d6 0x8c2cc854b015a 0x2fc13d80e10032 0x6600b80050d7a))) (q (q (w 0xd04173862d02b1 0x30c00981eb0ae6 0x61c1c08465016a 0x32009c44f07c2) (w 0x27c07f809f01fa 0x1af42d0808f0b26 0x3c41b382d70152 0x12400780030002)) (q (w 0x93405d84a5096e 0x146c294856b0bee 0xd6c24882710ca6 0x3d400980670a96) (w 0x600c82f10d7a 0x7441b480610b75 0x6400b8001015a 0x600c82f10312)))) (q (q (q (w 0xe1b2830d06c1 0x2cc1ac86b50b69 0xe3c3ba803d09de 0x157c2fb800306fa) (w 0x624274851b0aa2 0x152c06180b5077a 0x394277401384f6 0x1a0c23083fd0a7a)) (q (w 0x4a00bc60300d6 0x2d406180170012 0x413d83bd0a96 0x6417886bd01ea) (w 0x16419f82fc8003 0x14c1be8747033a 0x146c29485f50bee 0x26003849b09fa))) (q (q (w 0x151400481df0195 0x9c408087170766 0x30c05a86bd045a 0x600085ec8013) (w 0x1c442a080c709b9 0x63c028802104ca 0x152c061822d0202 0x16c0dc401384f6)) (q (w 0x126c0f387110162 0x1c27484dd097e 0x4040c780850916 0x2d413d86bd045a) (w 0xb7400440078186 0x41fa80050bd6 0x4a004c2710a96 0x142f982dd077e))))) (q (q (q (q (w 0x4e12b800107ea 0xa5412f81b50095 0xe3c1af82a50772 0x13741d9837d0e8e) (w 0x2d424584e90562 0x9cc0af82450a96 0x13fa00bc22d0012 0xbcc35b835908a2)) (q (w 0xb6400b8391067e 0x9cc0af854b0766 0x5e294822d0012 0x5c1b080cd0e8d) (w 0x9cc0af854b0766 0x146c27e822d0012 0x143c26b8410802f 0xe441ac837b06be))) (q (q (w 0x12a00cc2f705ea 0x6741dc82fd036e 0xdf41bf8747071e 0xac400b801906c2) (w 0x137427e851b0a52 0xfd4063839b09d2 0x4c218800108fa 0x91405a848b0e2e)) (q (w 0x57c2a583b30a82 0x4e116800904e6 0x64c2fb83e70edd 0x146c29c82dd077e) (w 0x1524063801309ba 0x57c2a583b30a82 0x8b412b800904e6 0x1bc2004c00107ea)))) (q (q (q (w 0x16ea009c0f505ba 0x2bc20d85db0a12 0x174004859b0026 0x3d416e86f90002) (w 0x4401740138d7a 0x16ec183800b0b12 0xb7437c877f0bb6 0x1bbc1e880ad01ea)) (q (w 0x24009827b0a96 0x17ba008c5e30013 0x1d408f815b0436 0x2b40e8801106d2) (w 0xe9c2f140118a96 0x196415f86188027 0x17bc22783810436 0x2400080130022))) (q (q (w 0x1a24001401183a2 0x17bc1c283810cb2 0x9ec2a580c3016a 0x1c00880f50d7a) (w 0x2400083f501ea 0x4c008827b0a96 0x60e880010012 0x342001c09104cd)) (q (w 0x1e1a38055042a 0x102c2a383570cdd 0x14dc1b6858107ce 0x2616e804d077e) (w 0x63c1ed840f0719 0x2ac006401185ba 0x22c15b862b01fa 0x103426d40138002)))))) (q (q (q (q (q (w 0x59433182c509ce 0x242878358802f 0x3bc074837f033a 0x260a1801105f2) (w 0x14ec14f833b0081 0x660b28017025e 0xcec00c818b0081 0x4bc29d80e30286)) (q (w 0x37200cc21702ca 0x43c1bf837d009e 0xf0409980d10022 0xdec321401f868a) (w 0x48c04982f90106 0x401280d3018a 0x5c14f80088043 0x16d40e6400982ca))) (q (q (w 0x12bc30182c90136 0x14cc29483e5091a 0x85c081833d0d4a 0x5ac13f853b077a) (w 0x8e000807e802f 0x22a015c0010d85 0x4046402d8002 0xc60008092805f)) (q (w 0xd2019c001012d 0x404c40358002 0x106000806c807b 0x312024c0010179) (w 0x4064404b8002 0x13e000809c809b 0x21a012c0010049 0x400e40518002)))) (q (q (q (w 0x14e0008056803b 0x202022c0010089 0x400d40558002 0x3401181188003) (w 0x3603180410c3a 0x9e42f180150bd9 0x360b7800c802b 0xe042ed801d01bd)) (q (w 0xb8c079401b820e 0xad4001402386fe 0x122001c439005a 0x94320404180be) (w 0x12600d85ee804b 0x17b202ac36900a9 0xf7202bc5e30aca 0x16b43a38165069e))) (q (q (w 0x43c01284d9059e 0x29409983450b76 0x176c2f585e30bda 0x15401580b9000a) (w 0x178a012c0490862 0xd7202cc43100aa 0xea40f6845f046e 0x14c02880290c06)) (q (w 0x146c28f80ad06f6 0xdd4099861d059a 0x16ec08782dd0e62 0x17b406d83450bd6) (w 0x9406b808900b2 0x10c401580b9000a 0x5b438e40258092 0x36c2f5858905ba))))) (q (q (q (q (w 0x11c03885e30bda 0x10c40028055004a 0x166c01580490172 0x12405c85ec804b) (w 0x59c01240298056 0x1dc1a58040808f 0x19401d81710002 0x2b4023800b0b12)) (q (w 0x39c02185210b76 0x12405c816b002a 0x4b401282790056 0xfc2d640018052) (w 0x62ed8001004a 0xc4017804b0089 0xe00080030056 0x17a4033847f0079))) (q (q (w 0x1e2005c01b0002 0x5a4053849d001e 0x14a42b584c50026 0x1d0401b80e30b76) (w 0x8c021862d0ca6 0x17ac2d68409016e 0x166c007c01d000a 0x2c001843500aa)) (q (w 0x178c000802907ea 0x166c02884ca8017 0x2b405b8033009a 0x2e400180570b5a) (w 0xac00582f10092 0x60008435003a 0x142cd80390bd5 0xf3405740038002)))) (q (q (q (w 0x16b2005c0490056 0x4406b80210012 0x16ec00383bf0b12 0x9dc01585e30b36) (w 0x6c00080a5031e 0xa003c00b07ea 0x142f580070206 0xb42848026800f)) (q (w 0x132004c5db0bc6 0x2242b380d7015a 0x241b540118706 0x11f4218802b088a) (w 0x17ac003800b0092 0x342d64007800a 0xda418080190b76 0x1c2f68003042e))) (q (q (w 0x16ea001c00104ee 0x7421a85090022 0xac2ed85ef005a 0x2e00180098036) (w 0x99c01881f70129 0x162401a807b00d2 0xd2400982b70c56 0x5c00785bb0672)) (q (w 0x166c01684350086 0x1c2ed85ef0bda 0x6c000800b0006 0x7a001c0050bd6) (w 0x9dc2f185ed042e 0x1c004800b8002 0x2c2ed40098006 0x28c004836b009e))))))) (w 0x400280070006 0x50bd6 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  intro h30 h32 h41 h42 h44 h46 h50 h59 h62 h64 h92 h96 h107 h112 h114 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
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
  have u58 := (R u62 (R u57 (R u42 Z2952 42) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u43 := (R (R (R Z4125 u50 50) u107 107) u114 114)
  have u48 := (R (R (R Z4133 u50 50) u112 112) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have good : Claims4 f s2752312 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R Z2884 u64 64),(R u1 Z3 1)⟩,⟨Z331,(R u21 Z1467 21),Z3317,Z331⟩,⟨(R Z560 u107 107),(R Z1844 u44 44),Z3658,(R Z560 u107 107)⟩,⟨Z923,(R u48 (R u43 Z2388 43) 48),Z3900,Z923⟩⟩,⟨⟨(R u65 Z65 65),Z1218,(R u121 Z2937 121),(R u65 Z65 65)⟩,⟨(R u65 Z434 65),(R u32 Z1559 32),Z3412,(R u65 Z434 65)⟩,⟨(R Z644 u5 5),(R u101 Z1933 101),Z3722,(R Z644 u5 5)⟩,⟨Z970,(R Z2615 u59 59),Z3939,Z970⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1310 u30 30) u58 58),(R u124 Z3099 124),(R u65 Z129 65)⟩,⟨(R u42 Z478 42),(R u32 Z1614 32),Z3512,(R u42 Z478 42)⟩,⟨Z724,(R u48 Z2025 48),Z3813,Z724⟩,⟨(R Z1036 u92 92),Z2666,Z3980,(R Z1036 u92 92)⟩⟩,⟨⟨Z175,(R Z1366 u59 59),(R (R u62 (R (R (R Z3184 u30 30) u46 46) u58 58) 62) u64 64),Z175⟩,⟨(R u43 Z519 43),Z1775,Z3579,(R u43 Z519 43)⟩,⟨(R u48 (R u32 Z787 32) 48),(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3868,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u21 Z1086 21),Z2811,Z4064,(R u21 Z1086 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1187 32),Z2910,(R u65 Z19 65)⟩,⟨Z353,(R u85 Z1484 85),Z3322,Z353⟩,⟨(R Z588 u44 44),Z1868,Z3665,(R Z588 u44 44)⟩,⟨Z936,Z2424,(R (R Z3910 u50 50) u114 114),Z936⟩⟩,⟨⟨Z87,(R Z1230 u96 96),(R u121 Z2943 121),Z87⟩,⟨(R u65 Z447 65),Z1572,Z3433,(R u65 Z447 65)⟩,⟨Z651,(R u101 Z1985 101),Z3759,Z651⟩,⟨Z982,Z2630,Z3945,Z982⟩⟩,⟨⟨Z146,Z1331,(R u124 (R Z3103 u92 92) 124),Z146⟩,⟨Z488,(R (R u32 Z1631 32) u64 64),Z3522,Z488⟩,⟨Z767,(R u48 Z2031 48),Z3821,Z767⟩,⟨(R u21 Z1044 21),(R u124 Z2682 124),Z4030,(R u21 Z1044 21)⟩⟩,⟨⟨Z180,(R Z1390 u92 92),(R (R Z3234 u59 59) u64 64),Z180⟩,⟨(R u43 Z528 43),(R Z1788 u33 33),Z3615,(R u43 Z528 43)⟩,⟨(R u48 Z795 48),(R u124 Z2269 124),Z3876,(R u48 Z795 48)⟩,⟨(R u85 Z1107 85),(R Z2832 u53 53),Z4113,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1195,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),(R u1 Z36 1)⟩,⟨Z400,Z1532,Z3331,Z400⟩,⟨Z598,(R u101 Z1889 101),Z3708,Z598⟩,⟨Z953,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3918,Z953⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1251 57),(R u124 (R u121 Z3026 121) 124),(R u1 Z102 1)⟩,⟨(R u42 Z463 42),Z1595,Z3446,(R u42 Z463 42)⟩,⟨(R (R Z697 u30 30) u46 46),(R u101 Z1996 101),Z3763,(R (R Z697 u30 30) u46 46)⟩,⟨Z989,Z2642,Z3957,Z989⟩⟩,⟨⟨Z155,(R Z1338 u92 92),(R u62 (R u57 Z3111 57) 62),Z155⟩,⟨Z499,(R u42 Z1727 42),Z3563,Z499⟩,⟨Z772,Z2053,Z3827,Z772⟩,⟨(R u85 Z1062 85),Z2692,(R (R Z4042 u50 50) u114 114),(R u85 Z1062 85)⟩⟩,⟨⟨Z184,(R u32 Z1395 32),Z3258,Z184⟩,⟨Z533,Z1818,Z3620,Z533⟩,⟨Z805,(R u101 Z2311 101),Z3881,Z805⟩,⟨(R u21 Z1133 21),(R Z2855 u117 117),Z4150,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1202 32),(R u121 Z2933 121),(R u1 Z43 1)⟩,⟨Z404,Z1553,Z3341,Z404⟩,⟨(R Z614 u92 92),(R u37 Z1906 37),Z3716,(R Z614 u92 92)⟩,⟨(R Z959 u17 17),Z2488,Z3928,(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R u121 Z3038 121),(R u65 Z117 65)⟩,⟨Z473,Z1599,Z3495,Z473⟩,⟨Z718,Z2011,Z3786,Z718⟩,⟨Z1010,Z2646,Z3969,Z1010⟩⟩,⟨⟨Z162,Z1358,(R u121 Z3150 121),Z162⟩,⟨Z513,(R u43 Z1770 43),Z3570,Z513⟩,⟨Z776,(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u46 46) u58 58),Z3833,Z776⟩,⟨(R u21 Z1077 21),(R u62 Z2768 62),Z4053,(R u21 Z1077 21)⟩⟩,⟨⟨(R Z270 u5 5),(R u32 Z1400 32),Z3262,(R Z270 u5 5)⟩,⟨Z544,Z1830,Z3651,Z544⟩,⟨Z897,(R (R (R Z2376 u106 106) u112 112) u126 126),Z3886,Z897⟩,⟨(R u85 Z1157 85),Z2871,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1170 85),(R Z2885 u64 64),(R u1 Z5 1)⟩,⟨Z334,(R u85 Z1475 85),Z3318,Z334⟩,⟨Z565,Z1853,Z3660,Z565⟩,⟨Z926,(R u48 (R u43 Z2389 43) 48),Z3901,Z926⟩⟩,⟨⟨(R u65 Z67 65),Z1220,(R u121 Z2938 121),(R u65 Z67 65)⟩,⟨(R u65 Z437 65),(R u32 Z1560 32),Z3424,(R u65 Z437 65)⟩,⟨Z645,(R u101 Z1936 101),Z3724,Z645⟩,⟨Z971,(R Z2616 u59 59),Z3940,Z971⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1311 u30 30) u58 58),(R u124 (R Z3100 u92 92) 124),(R u65 Z130 65)⟩,⟨(R u42 Z479 42),(R (R u32 (R Z1628 u30 30) 32) u64 64),Z3514,(R u42 Z479 42)⟩,⟨Z755,(R u48 Z2026 48),Z3816,Z755⟩,⟨(R Z1039 u92 92),(R u124 Z2678 124),Z4017,(R Z1039 u92 92)⟩⟩,⟨⟨Z176,Z1384,Z3211,Z176⟩,⟨Z520,(R u43 Z1782 43),Z3610,Z520⟩,⟨(R u32 Z789 32),(R (R u43 (R Z2192 u41 41) 43) u44 44),Z3873,(R u32 Z789 32)⟩,⟨(R u85 Z1103 85),Z2812,(R (R Z4106 u50 50) u114 114),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1189,(R u57 Z2923 57),(R u65 Z21 65)⟩,⟨Z391,(R u85 Z1487 85),Z3325,Z391⟩,⟨(R Z589 u44 44),Z1869,Z3668,(R Z589 u44 44)⟩,⟨Z941,Z2428,Z3911,Z941⟩⟩,⟨⟨(R u1 Z90 1),(R Z1232 u96 96),(R u121 Z2944 121),(R u1 Z90 1)⟩,⟨Z455,Z1579,Z3434,Z455⟩,⟨(R Z669 u69 69),(R u101 Z1986 101),Z3760,(R Z669 u69 69)⟩,⟨(R Z983 u81 81),Z2636,Z3949,(R Z983 u81 81)⟩⟩,⟨⟨Z149,(R Z1335 u92 92),(R u124 (R Z3104 u92 92) 124),Z149⟩,⟨Z491,(R (R u32 (R Z1632 u30 30) 32) u64 64),Z3524,Z491⟩,⟨Z769,Z2044,Z3823,Z769⟩,⟨(R u21 Z1046 21),Z2683,Z4033,(R u21 Z1046 21)⟩⟩,⟨⟨Z181,(R Z1391 u92 92),(R (R Z3236 u59 59) u64 64),Z181⟩,⟨(R u43 Z530 43),Z1797,Z3616,(R u43 Z530 43)⟩,⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z2271 u106 106) u107 107) u112 112),Z3878,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u85 Z1108 85),Z2837,(R (R Z4141 u50 50) u114 114),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1197 32),(R u121 Z2930 121),(R u1 Z37 1)⟩,⟨Z401,Z1543,Z3333,Z401⟩,⟨Z600,(R u101 Z1895 101),Z3710,Z600⟩,⟨Z954,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3919,Z954⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1265 121),(R u124 (R u121 Z3027 121) 124),(R u1 Z103 1)⟩,⟨(R u42 Z466 42),Z1596,Z3454,(R u42 Z466 42)⟩,⟨Z711,(R u101 Z1997 101),Z3764,Z711⟩,⟨Z990,Z2643,Z3960,Z990⟩⟩,⟨⟨Z159,(R Z1340 u92 92),(R u62 (R u57 Z3112 57) 62),Z159⟩,⟨Z502,(R (R Z1735 u33 33) u50 50),Z3564,Z502⟩,⟨Z773,Z2056,Z3829,Z773⟩,⟨(R u85 Z1066 85),(R u124 Z2693 124),Z4043,(R u85 Z1066 85)⟩⟩,⟨⟨Z185,Z1396,Z3259,Z185⟩,⟨Z539,Z1819,Z3632,Z539⟩,⟨Z808,(R u101 Z2313 101),Z3882,Z808⟩,⟨(R u21 Z1140 21),(R Z2856 u117 117),Z4153,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1205,(R u121 Z2934 121),(R u1 Z44 1)⟩,⟨Z405,(R u32 Z1554 32),Z3352,Z405⟩,⟨(R Z615 u92 92),(R u37 Z1911 37),Z3718,(R Z615 u92 92)⟩,⟨Z967,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z3932 u50 50) u114 114),Z967⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),(R u121 Z3040 121),(R u65 Z118 65)⟩,⟨(R u42 Z474 42),(R Z1601 u96 96),Z3501,(R u42 Z474 42)⟩,⟨Z719,(R u48 Z2019 48),Z3789,Z719⟩,⟨Z1011,Z2653,(R (R Z3973 u50 50) u114 114),Z1011⟩⟩,⟨⟨Z163,(R Z1363 u59 59),(R (R Z3155 u117 117) u126 126),Z163⟩,⟨Z515,Z1771,Z3572,Z515⟩,⟨Z777,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u46 46) u58 58),Z3854,Z777⟩,⟨(R u21 Z1080 21),(R (R Z2776 u50 50) u53 53),(R (R Z4057 u50 50) u114 114),(R u21 Z1080 21)⟩⟩,⟨⟨Z284,(R u32 Z1405 32),Z3263,Z284⟩,⟨Z546,(R Z1839 u44 44),Z3652,Z546⟩,⟨(R (R Z906 u17 17) u50 50),Z2382,Z3895,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1159 85),Z2872,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1171 85),Z2905,(R u1 Z9 1)⟩,⟨Z335,(R u85 Z1481 85),Z3319,Z335⟩,⟨Z577,Z1865,Z3661,Z577⟩,⟨(R (R Z932 u81 81) u114 114),(R u48 Z2392 48),Z3902,(R (R Z932 u81 81) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z1221,(R u121 Z2939 121),(R u65 Z69 65)⟩,⟨(R u65 Z441 65),(R u32 Z1561 32),Z3425,(R u65 Z441 65)⟩,⟨Z647,(R u101 Z1940 101),Z3756,Z647⟩,⟨Z972,(R Z2618 u59 59),Z3943,Z972⟩⟩,⟨⟨Z139,(R Z1312 u58 58),(R u124 (R Z3101 u92 92) 124),Z139⟩,⟨Z480,(R (R u32 (R Z1629 u30 30) 32) u64 64),Z3519,Z480⟩,⟨Z764,(R u48 Z2028 48),Z3817,Z764⟩,⟨(R Z1040 u92 92),Z2680,Z4022,(R Z1040 u92 92)⟩⟩,⟨⟨Z177,(R Z1388 u92 92),(R (R Z3232 u59 59) u64 64),Z177⟩,⟨(R u43 Z521 43),Z1784,Z3613,(R u43 Z521 43)⟩,⟨(R u48 (R u32 Z793 32) 48),(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3874,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u85 Z1104 85),Z2813,Z4107,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1191 32),(R u57 Z2925 57),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z392,(R u85 Z1488 85),Z3327,Z392⟩,⟨(R Z590 u44 44),Z1870,Z3670,(R Z590 u44 44)⟩,⟨Z944,(R (R Z2429 u107 107) u112 112),Z3914,Z944⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1239 57),(R u121 Z2945 121),(R u1 Z91 1)⟩,⟨Z459,Z1591,Z3437,Z459⟩,⟨Z671,(R u101 Z1987 101),Z3761,Z671⟩,⟨(R Z985 u81 81),Z2639,(R (R Z3953 u50 50) u114 114),(R Z985 u81 81)⟩⟩,⟨⟨Z150,(R Z1336 u92 92),Z3105,Z150⟩,⟨Z496,Z1712,Z3525,Z496⟩,⟨Z770,Z2047,Z3825,Z770⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u124 Z2690 124),Z4034,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z182,(R Z1392 u92 92),Z3241,Z182⟩,⟨(R u43 Z531 43),(R (R Z1813 u97 97) u107 107),Z3618,(R u43 Z531 43)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u37 Z2296 37),Z3879,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u85 Z1110 85),Z2850,(R (R Z4144 u50 50) u114 114),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1199 32),(R u121 Z2931 121),(R u1 Z39 1)⟩,⟨Z402,(R (R Z1548 u96 96) u126 126),Z3337,Z402⟩,⟨(R Z612 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3713,(R Z612 u92 92)⟩,⟨Z956,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3923,Z956⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R u124 (R u121 Z3029 121) 124),(R u1 Z104 1)⟩,⟨(R u42 Z469 42),Z1597,Z3458,(R u42 Z469 42)⟩,⟨Z715,(R u101 Z2000 101),Z3774,Z715⟩,⟨Z992,Z2644,Z3963,Z992⟩⟩,⟨⟨Z160,Z1341,(R u121 Z3143 121),Z160⟩,⟨(R Z507 u106 106),(R (R (R Z1763 u97 97) u106 106) u114 114),Z3568,(R Z507 u106 106)⟩,⟨Z774,(R u121 Z2109 121),Z3830,Z774⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2696 u114 114),Z4046,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z187,Z1397,Z3260,Z187⟩,⟨Z541,Z1821,Z3639,Z541⟩,⟨Z814,(R u101 Z2317 101),Z3883,Z814⟩,⟨(R u21 Z1142 21),Z2859,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1214,(R u121 Z2935 121),(R u65 Z63 65)⟩,⟨Z406,(R u32 Z1556 32),Z3372,Z406⟩,⟨(R Z616 u92 92),(R u37 Z1915 37),Z3719,(R Z616 u92 92)⟩,⟨Z968,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3933,Z968⟩⟩,⟨⟨(R u65 Z126 65),(R u121 Z1280 121),(R u124 Z3090 124),(R u65 Z126 65)⟩,⟨(R u42 Z475 42),(R Z1603 u96 96),Z3505,(R u42 Z475 42)⟩,⟨Z720,(R u48 Z2020 48),Z3791,Z720⟩,⟨Z1014,Z2654,Z3974,Z1014⟩⟩,⟨⟨Z172,(R Z1364 u59 59),(R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64),Z172⟩,⟨(R u43 Z516 43),(R u43 Z1773 43),Z3574,(R u43 Z516 43)⟩,⟨(R u48 Z781 48),(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3861,(R u48 Z781 48)⟩,⟨(R u21 Z1082 21),(R (R (R Z2804 u114 114) u117 117) u126 126),Z4058,(R u21 Z1082 21)⟩⟩,⟨⟨Z287,(R u32 Z1406 32),(R u124 Z3295 124),Z287⟩,⟨Z550,(R Z1840 u44 44),Z3653,Z550⟩,⟨Z920,(R u48 (R u43 Z2383 43) 48),Z3896,Z920⟩,⟨(R u85 Z1166 85),(R Z2880 u64 64),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1180,Z2908,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R Z349 u69 69),(R u85 Z1482 85),Z3321,(R Z349 u69 69)⟩,⟨(R Z587 u44 44),Z1867,Z3663,(R Z587 u44 44)⟩,⟨(R (R Z934 u81 81) u114 114),(R u43 Z2401 43),Z3906,(R (R Z934 u81 81) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1224,(R u121 Z2941 121),(R u65 Z70 65)⟩,⟨(R u65 Z443 65),(R u32 Z1563 32),Z3432,(R u65 Z443 65)⟩,⟨Z648,(R u37 Z1969 37),Z3758,Z648⟩,⟨Z980,(R Z2619 u59 59),Z3944,Z980⟩⟩,⟨⟨Z141,(R (R Z1313 u30 30) u58 58),(R u124 (R Z3102 u92 92) 124),Z141⟩,⟨Z486,(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3521,Z486⟩,⟨Z765,(R u48 Z2029 48),Z3820,Z765⟩,⟨(R Z1041 u92 92),(R u124 Z2681 124),(R (R Z4026 u50 50) u114 114),(R Z1041 u92 92)⟩⟩,⟨⟨Z178,(R Z1389 u92 92),(R (R Z3233 u59 59) u64 64),Z178⟩,⟨(R u43 Z522 43),(R u43 Z1785 43),Z3614,(R u43 Z522 43)⟩,⟨(R u32 Z794 32),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3875,(R u32 Z794 32)⟩,⟨(R u85 Z1105 85),(R Z2830 u53 53),Z4110,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1193 32),(R u57 Z2927 57),Z35⟩,⟨Z395,Z1496,Z3328,Z395⟩,⟨(R Z591 u44 44),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3707,(R Z591 u44 44)⟩,⟨Z945,(R u48 Z2444 48),Z3917,Z945⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1248 57),(R u124 (R u121 Z2976 121) 124),(R u1 Z92 1)⟩,⟨Z462,Z1592,Z3439,Z462⟩,⟨(R (R Z694 u30 30) u46 46),(R u101 Z1995 101),Z3762,(R (R Z694 u30 30) u46 46)⟩,⟨(R Z988 u81 81),Z2641,Z3954,(R Z988 u81 81)⟩⟩,⟨⟨Z151,(R Z1337 u92 92),(R u62 (R u57 Z3106 57) 62),Z151⟩,⟨Z497,(R u42 Z1723 42),Z3546,Z497⟩,⟨Z771,Z2050,Z3826,Z771⟩,⟨(R u85 Z1060 85),(R u124 Z2691 124),Z4038,(R u85 Z1060 85)⟩⟩,⟨⟨Z183,Z1393,Z3246,Z183⟩,⟨(R u43 Z532 43),(R (R Z1817 u97 97) u107 107),Z3619,(R u43 Z532 43)⟩,⟨Z804,(R u101 Z2304 101),Z3880,Z804⟩,⟨(R u21 Z1131 21),Z2852,(R (R Z4147 u50 50) u114 114),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1200 32),(R u121 Z2932 121),(R u1 Z41 1)⟩,⟨Z403,(R (R Z1550 u96 96) u126 126),Z3339,Z403⟩,⟨Z613,Z1905,Z3715,Z613⟩,⟨(R Z957 u17 17),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3924,(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R u121 Z3036 121),(R u65 Z116 65)⟩,⟨(R u42 Z472 42),Z1598,Z3491,(R u42 Z472 42)⟩,⟨Z717,Z2009,Z3784,Z717⟩,⟨Z1005,Z2645,Z3964,Z1005⟩⟩,⟨⟨Z161,Z1353,(R u121 Z3144 121),Z161⟩,⟨Z512,Z1765,Z3569,Z512⟩,⟨Z775,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3832,Z775⟩,⟨Z1076,(R u62 Z2767 62),Z4049,Z1076⟩⟩,⟨⟨Z247,(R u32 Z1399 32),Z3261,Z247⟩,⟨Z543,Z1824,Z3641,Z543⟩,⟨Z894,Z2325,Z3885,Z894⟩,⟨(R u85 Z1156 85),Z2862,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1215,(R u121 Z2936 121),(R u65 Z64 65)⟩,⟨(R u1 Z408 1),(R u32 Z1558 32),Z3380,(R u1 Z408 1)⟩,⟨(R Z617 u92 92),(R u101 Z1932 101),Z3721,(R Z617 u92 92)⟩,⟨Z969,Z2594,Z3936,Z969⟩⟩,⟨⟨(R u65 Z128 65),Z1288,(R u124 Z3095 124),(R u65 Z128 65)⟩,⟨(R u42 Z477 42),(R u32 Z1612 32),Z3509,(R u42 Z477 42)⟩,⟨Z723,(R u48 Z2022 48),Z3792,Z723⟩,⟨Z1015,Z2657,Z3977,Z1015⟩⟩,⟨⟨Z173,(R Z1365 u59 59),(R (R u62 (R (R (R Z3181 u30 30) u46 46) u58 58) 62) u64 64),Z173⟩,⟨Z517,(R u43 Z1774 43),Z3578,Z517⟩,⟨(R u48 Z784 48),(R u43 Z2188 43),Z3866,(R u48 Z784 48)⟩,⟨(R u21 Z1083 21),Z2806,Z4061,(R u21 Z1083 21)⟩⟩,⟨⟨Z288,(R u32 Z1411 32),(R (R (R Z3314 u96 96) u112 112) u126 126),Z288⟩,⟨Z555,(R Z1843 u44 44),Z3654,Z555⟩,⟨Z921,(R u48 (R u43 Z2387 43) 48),Z3897,Z921⟩,⟨(R u85 Z1167 85),(R Z2883 u64 64),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
