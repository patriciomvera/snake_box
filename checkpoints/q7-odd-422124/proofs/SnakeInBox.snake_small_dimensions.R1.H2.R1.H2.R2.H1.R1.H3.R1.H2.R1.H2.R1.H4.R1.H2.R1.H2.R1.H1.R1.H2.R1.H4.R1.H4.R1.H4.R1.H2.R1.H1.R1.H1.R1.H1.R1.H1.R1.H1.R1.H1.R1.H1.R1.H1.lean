import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (lf 17314136068) (lf 11879686309) (lf 14966972615) (lf 3326211)) (node (lf 95117487743109) (lf 12550824083) (lf 15101321435) (lf 92369177608216)) (node (lf 119307817394325) (lf 68723839311901) (lf 7047028777) (lf 138554572243056)) (node (lf 125905424130181) (lf 9445602264933595545776) (lf 9445818464107210014928) (lf 125905424130181))) (node (node (lf 1105927) (lf 7449600047) (lf 62128917192721) (lf 3244331)) (node (lf 7674566190327676371080) (lf 34638307581975) (lf 9445746397716005191888) (lf 125354795368476)) (node (lf 1286173) (lf 106115557073053) (lf 1941613) (lf 1286173)) (node (lf 10847144907794660253702) (lf 15503794375) (lf 2072827) (lf 10847144907794660253702))) (node (node (lf 1122313) (lf 62125695688745) (lf 132506252353681) (lf 3227975)) (node (lf 810733705035423890) (lf 101717107974297) (lf 1099008067021611172) (lf 109962437656616)) (node (lf 35736342700049) (lf 1432179870104207406) (lf 139104127393965) (lf 35736342700049)) (node (lf 26940786663461) (lf 1044949476249747592) (lf 9335178535360133824700) (lf 26940786663461))) (node (node (lf 84122371432581) (lf 106114751766697) (lf 14832853147) (lf 3187075)) (node (lf 1253401) (lf 16845873339) (lf 62129454243941) (lf 131954281152576)) (node (lf 1008911880453062800) (lf 35738289143840) (lf 131407143362735) (lf 1008911880453062800)) (node (lf 8560118005452542083208) (lf 14027432077) (lf 17248952545) (lf 8560118005452542083208)))) (node (node (node (lf 9798992004) (lf 12684992677) (lf 14966972559) (lf 3277079)) (node (lf 112711552966797) (lf 434212) (lf 15101321423) (lf 109961363914776)) (node (lf 6789122479188201341064) (lf 68723570745373) (lf 132506789404873) (lf 6789122479188201341064)) (node (lf 125906229436549) (lf 9445602263833815416992) (lf 9445818464106941382832) (lf 125906229436549))) (node (node (lf 2617434119) (lf 11879702671) (lf 114912858284177) (lf 3178801)) (node (lf 7674638256168252833928) (lf 34088551759894) (lf 9445746397715736690848) (lf 1376296)) (node (lf 6936696433977169445004) (lf 139100905971885) (lf 68726792429613) (lf 6936696433977169445004)) (node (lf 127005338443943) (lf 13893165191) (lf 2056379) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 35737416605713) (lf 14966907031) (lf 3293515)) (node (lf 1237015) (lf 106115288703145) (lf 57181517430822) (lf 138549740404776)) (node (lf 88521223381137) (lf 106115691372719) (lf 1957999) (lf 88521223381137)) (node (lf 468396903785332744) (lf 647245) (lf 17248936127) (lf 468396903785332744))) (node (node (lf 110511187370117) (lf 132504104607917) (lf 139103322218715) (lf 1179664)) (node (lf 1677901832) (lf 1548349) (lf 62129454243913) (lf 126457259802696)) (node (lf 55528894308389) (lf 106115691421857) (lf 62129856946257) (lf 55528894308389)) (node (lf 163831125229612) (lf 1062970472298815628) (lf 141304224686273) (lf 163831125229612)))) (node (node (node (lf 303109) (lf 15906218125) (lf 53331750412361) (lf 3309861)) (node (lf 113809185431687) (lf 103915996881045) (lf 6510329936) (lf 131951596797976)) (node (lf 7969822190145161576584) (lf 106115557187741) (lf 132506789388457) (lf 7969822190145161576584)) (node (lf 30239724216359) (lf 827469) (lf 2007219) (lf 30239724216359))) (node (node (lf 11208302727) (lf 16040452263) (lf 132505178579145) (lf 3277117)) (node (lf 86321931657363) (lf 105015642742935) (lf 1876069) (lf 1638472)) (node (lf 8117414157133615890572) (lf 9298023808194401632412) (lf 132507057823949) (lf 8117414157133615890572)) (node (lf 100617059360903) (lf 1646665) (lf 8389492796) (lf 100617059360903))) (node (node (lf 40134926016521) (lf 62125695639569) (lf 14497136790) (lf 3318163)) (node (lf 100615582834835) (lf 864792845495992488) (lf 128108608413863) (lf 125356540198966)) (node (lf 123705863938193) (lf 12819292335) (lf 1648378493358686254) (lf 123705863938193)) (node (lf 128104447402121) (lf 1794255) (lf 140754267521246) (lf 128104447402121))) (node (node (lf 110512261177481) (lf 132503030800529) (lf 123709890863261) (lf 109960827043856)) (node (lf 101715094462613) (lf 33539064504349) (lf 7584161893) (lf 126458870415456)) (node (lf 10773132750418941878276) (lf 141300197744817) (lf 508967238281003056) (lf 10773132750418941878276)) (node (lf 12483674284) (lf 7449747535) (lf 3162371) (lf 12483674284)))) (node (node (node (lf 10000375941) (lf 4228259887) (lf 62128917192781) (lf 3260711)) (node (lf 1187857) (lf 9002839869819446395028) (lf 123710025179297) (lf 100066027552796)) (node (lf 102265051635858) (lf 139100906021021) (lf 1080992019110461608) (lf 102265051635858)) (node (lf 56627600613383) (lf 56630151028807) (lf 137455329886386) (lf 56627600613383))) (node (node (lf 11208417415) (lf 8781505959783715618958) (lf 132505178579089) (lf 3350935)) (node (lf 99516339658901) (lf 855785096552431766) (lf 9003074085041039229092) (lf 1966192)) (node (lf 53328528777241) (lf 35738356211759) (lf 132507057627309) (lf 53328528777241)) (node (lf 819750800968704134) (lf 119311039013063) (lf 9445872513900345131228) (lf 819750800968704134))) (node (node (lf 110510650499207) (lf 97318524493969) (lf 14564270233) (lf 3342701)) (node (lf 12282175639) (lf 1531963) (lf 1044962122311188646) (lf 109964048269376)) (node (lf 123708011454617) (lf 35738356260897) (lf 16175194319) (lf 123708011454617)) (node (lf 128105521160329) (lf 7315529805) (lf 137454927200446) (lf 128105521160329))) (node (node (lf 7379454317793297612932) (lf 12550840499) (lf 1008927827197264028) (lf 131951059927056)) (node (lf 119307280507017) (lf 35738221977629) (lf 7047258153) (lf 131956697071716)) (node (lf 95119098552453) (lf 141300197728433) (lf 132507192107217) (lf 95119098552453)) (node (lf 7315267629) (lf 6375989263) (lf 3252619) (lf 7315267629))))) (node (node (node (node (lf 1106053) (lf 12685025453) (lf 16040714439) (lf 3350935)) (node (lf 95118293082253) (lf 1482805) (lf 15101321435) (lf 98966247473176)) (node (lf 101715094446217) (lf 33538661785629) (lf 132506789404901) (lf 101715094446217)) (node (lf 99517413499013) (lf 9445602264933595545760) (lf 9445818464107210014896) (lf 99517413499013))) (node (node (lf 1543577607) (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 3260715)) (node (lf 7674638247921714299016) (lf 4161200166) (lf 8302034753247350751392) (lf 126454307012636)) (node (lf 103914654638235) (lf 139101174472877) (lf 68727060930661) (lf 103914654638235)) (node (lf 10847144912193109417990) (lf 13490512007) (lf 16980599003) (lf 10847144912193109417990))) (node (node (lf 22541666164743) (lf 62126769446959) (lf 8855446076609906966728) (lf 3162443)) (node (lf 810731505810817156) (lf 106115288719529) (lf 1892455) (lf 123156577386536)) (node (lf 53328528744465) (lf 1432179320012849198) (lf 1080994217999302828) (lf 53328528744465)) (node (lf 26940786663433) (lf 1044953874296258696) (lf 9445872510601273245884) (lf 26940786663433))) (node (node (lf 92918464454789) (lf 97318390276241) (lf 14967070875) (lf 3219847)) (node (lf 18143619768329) (lf 12819325083) (lf 7047274597) (lf 138551351017536)) (node (lf 1351717) (lf 35738289045536) (lf 16040714415) (lf 1351717)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 17248952513) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 11611185293) (lf 16040714383) (lf 3293463)) (node (lf 918820095555379332) (lf 4026966052) (lf 1827035) (lf 123155503644696)) (node (lf 7969714099905612644488) (lf 95507501207548606221221916) (lf 132506789404841) (lf 7969714099905612644488)) (node (lf 1026915284316102788) (lf 630857) (lf 9445818463007429755056) (lf 1026915284316102788))) (node (node (lf 4764917767) (lf 16040468655) (lf 132506252353743) (lf 3211569)) (node (lf 10134659219) (lf 105015777091735) (lf 9445746396616225063072) (lf 1474612)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 13429734148748914294828) (lf 8117288054694580748428)) (node (lf 100616656707719) (lf 127007486173319) (lf 16846119099) (lf 100616656707719))) (node (node (lf 40133852209157) (lf 62126769446957) (lf 14899937478) (lf 3342667)) (node (lf 30238247673863) (lf 106115288703129) (lf 495453140528185382) (lf 105565330604086)) (node (lf 106113677893785) (lf 12953575607) (lf 62129856897103) (lf 106113677893785)) (node (lf 468400752277372936) (lf 22146564172) (lf 17248805055) (lf 468400752277372936))) (node (node (lf 110512261111941) (lf 132503030833297) (lf 123709890977949) (lf 92368640737296)) (node (lf 17593863946248) (lf 35738222026805) (lf 62129454243881) (lf 131954818023496)) (node (lf 55528088969221) (lf 141300197744829) (lf 62129856946225) (lf 55528088969221)) (node (lf 1433773) (lf 1695823) (lf 141304224555201) (lf 1433773)))) (node (node (node (lf 9463472261) (lf 8707709976289488437388) (lf 62127843434569) (lf 3326245)) (node (lf 113811198713999) (lf 6936804533563976614036) (lf 6510329888) (lf 138548666662936)) (node (lf 7969822190145161560200) (lf 139101174472891) (lf 128108474212521) (lf 7969822190145161560200)) (node (lf 56628003282983) (lf 827397) (lf 2056419) (lf 56628003282983))) (node (node (lf 13355786375) (lf 12819226767) (lf 114912724066449) (lf 3162431)) (node (lf 99516071190675) (lf 855785096552530086) (lf 7315693605) (lf 1835104)) (node (lf 1318945) (lf 9298010295745849426076) (lf 132507057823917) (lf 1318945)) (node (lf 127005875364007) (lf 4899528713) (lf 1024060) (lf 127005875364007))) (node (node (lf 40134926082057) (lf 62126769446929) (lf 14899789974) (lf 3178861)) (node (lf 10268893331) (lf 864792845495992472) (lf 131407143297191) (lf 126456051843126)) (node (lf 123708011454621) (lf 864796144299327662) (lf 16175194343) (lf 123708011454621)) (node (lf 97318121808009) (lf 14631420108) (lf 140754267521214) (lf 97318121808009))) (node (node (lf 110512261243017) (lf 8855301943827497320616) (lf 139103322218653) (lf 123154966773776)) (node (lf 88520954929289) (lf 68723570860085) (lf 62129454227529) (lf 131956428636256)) (node (lf 10773348923201055662084) (lf 141300197744801) (lf 508967238012370992) (lf 10773348923201055662084)) (node (lf 1417261) (lf 6375989319) (lf 3187075) (lf 1417261)))) (node (node (node (lf 11074117765) (lf 7449485359) (lf 62128917192777) (lf 3309863)) (node (lf 88520417992841) (lf 9002857884217955877012) (lf 123709890961569) (lf 105563585773596)) (node (lf 119857237680274) (lf 106115557138605) (lf 1049465172316979368) (lf 119857237680274)) (node (lf 56628540203047) (lf 56629748359175) (lf 16980549861) (lf 56628540203047))) (node (node (lf 13355901063) (lf 1450033) (lf 132506252353737) (lf 3178821)) (node (lf 99516071190661) (lf 855784546461073558) (lf 1062977070778040484) (lf 2064508)) (node (lf 35736342732817) (lf 11732417495893935570990) (lf 139104127590605) (lf 35736342732817)) (node (lf 1035923583082487942) (lf 119310502125705) (lf 9445872513900345131196) (lf 1035923583082487942))) (node (node (lf 92919001325703) (lf 132503030849705) (lf 123709622395033) (lf 3285391)) (node (lf 12282159251) (lf 4228358203) (lf 1071984270166769830) (lf 123158187999296)) (node (lf 123708011454609) (lf 35738356162593) (lf 16175194287) (lf 123708011454609)) (node (lf 6789194545579406164104) (lf 893005) (lf 17249050865) (lf 6789194545579406164104))) (node (node (lf 7379454317793767399558) (lf 12148170899) (lf 1135028616763637916) (lf 138548129792016)) (node (lf 119309428007063) (lf 68723839311925) (lf 7584161865) (lf 138553766936676)) (node (lf 125905692598437) (lf 141300197728417) (lf 132507192107185) (lf 125905692598437)) (node (lf 4094009381) (lf 14027448519) (lf 3260675) (lf 4094009381))))) (node (node (node (node (lf 1204357) (lf 11879686285) (lf 13893165199) (lf 3178761)) (node (lf 112710479126669) (lf 4026966052) (lf 15101321423) (lf 100065759117336)) (node (lf 119307280490633) (lf 68723570810925) (lf 128108608659657) (lf 119307280490633)) (node (lf 125906229502117) (lf 9445602264933595480224) (lf 8892402629997261095088) (lf 125906229502117))) (node (node (lf 2617319431) (lf 11879702695) (lf 123709085573321) (lf 3309867)) (node (lf 7674638256168252850316) (lf 4161200150) (lf 9445746397716005191840) (lf 131951865233436)) (node (lf 121506840682645) (lf 139101174472861) (lf 68727060930637) (lf 121506840682645)) (node (lf 100617059377319) (lf 127007083520135) (lf 16980598971) (lf 100617059377319))) (node (node (lf 40133852209159) (lf 35737416605737) (lf 8855378520966094717072) (lf 3195211)) (node (lf 810733704834072708) (lf 106115288719513) (lf 60480119693382) (lf 125355600674856)) (node (lf 53330676293657) (lf 106115691405495) (lf 1135039063399170220) (lf 53330676293657)) (node (lf 216195324652584968) (lf 8560262142083443769480) (lf 17249034479) (lf 216195324652584968))) (node (node (lf 110510650499205) (lf 132503030833321) (lf 16846119067) (lf 83572547584016)) (node (lf 17593863946248) (lf 16845856923) (lf 57731273498665) (lf 123158724870216)) (node (lf 29140078370853) (lf 35738154827808) (lf 1080995317645164718) (lf 29140078370853)) (node (lf 8560118009301034107016) (lf 14832738445) (lf 17248821441) (lf 8560118009301034107016)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 8781650092566125265038) (lf 3178789)) (node (lf 918828892453732493) (lf 99517816152213) (lf 1827023) (lf 125354526933016)) (node (lf 7969822190145161576596) (lf 95509714816837451367415836) (lf 128108608430249) (lf 7969822190145161576596)) (node (lf 1026919682362613892) (lf 827465) (lf 2056437) (lf 1026919682362613892))) (node (node (lf 4765048839) (lf 12819226791) (lf 123709085573265) (lf 3178813)) (node (lf 10403111059) (lf 101717107859607) (lf 15504023779) (lf 1490998)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 13429788191944442740780) (lf 8117414157133615939724)) (node (lf 127005875314855) (lf 15503777927) (lf 2072701) (lf 127005875314855))) (node (node (lf 22541666230281) (lf 35737416572945) (lf 122060287819926) (lf 3293521)) (node (lf 152833727062022) (lf 101716973658265) (lf 131407277777095) (lf 109963377180726)) (node (lf 123705863938201) (lf 12953575599) (lf 62129856897071) (lf 123705863938201)) (node (lf 468400752277356552) (lf 1695949) (lf 16846282943) (lf 468400752277356552))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 139103053766813) (lf 100065222246416)) (node (lf 2147688456) (lf 35738222026781) (lf 7047274569) (lf 138551887888456)) (node (lf 55528894341157) (lf 106115691389089) (lf 62129722499121) (lf 55528894341157)) (node (lf 1532077) (lf 5436465223) (lf 141303419248833) (lf 1532077)))) (node (node (node (lf 10000343173) (lf 1433647) (lf 62128917192783) (lf 3162407)) (node (lf 113261375783055) (lf 9002857885867424759972) (lf 53332622835744) (lf 1277980)) (node (lf 120407060603027) (lf 103916399665309) (lf 132506789159081) (lf 120407060603027)) (node (lf 30239321546759) (lf 1459221259950292996) (lf 2056371) (lf 30239321546759))) (node (node (lf 11208351879) (lf 16040583343) (lf 132506252353741) (lf 3211583)) (node (lf 99516339626131) (lf 855785096552530070) (lf 59380608049188) (lf 1867876)) (node (lf 18143888220177) (lf 1564735) (lf 139104396091597) (lf 18143888220177)) (node (lf 127005338427527) (lf 5436416009) (lf 8389492796) (lf 127005338427527))) (node (node (lf 79791760605864921497911300) (lf 91882494649641645491191824) (lf 15101272265) (lf 3195245)) (node (lf 100615582834823) (lf 833265998702641304) (lf 1071984270166999238) (lf 131953610063926)) (node (lf 106113677861009) (lf 1581121) (lf 132507192058063) (lf 106113677861009)) (node (lf 128105521160357) (lf 1679437) (lf 140754267390142) (lf 128105521160357))) (node (node (lf 7379382255801213173892) (lf 8855234388183685070992) (lf 139103053652125) (lf 125353990062096)) (node (lf 101715631349911) (lf 68723570860061) (lf 62129454227497) (lf 138553498501216)) (node (lf 10773348927599370608644) (lf 106115557171361) (lf 508966138500743216) (lf 10773348927599370608644)) (node (lf 3288703013) (lf 7449731143) (lf 3195139) (lf 3288703013)))) (node (node (node (lf 11074183301) (lf 4228243495) (lf 53331750363153) (lf 3162411)) (node (lf 97317584773257) (lf 9002857885867424645268) (lf 141302345474257) (lf 109961632350236)) (node (lf 119859250954395) (lf 106115557138589) (lf 1080992019110232232) (lf 119859250954395)) (node (lf 56628540137479) (lf 1468216364308684806) (lf 16980549813) (lf 56628540137479))) (node (node (lf 13356032135) (lf 35737416622121) (lf 123709085524113) (lf 3227973)) (node (lf 99516339626117) (lf 106115288719541) (lf 1099005867797004452) (lf 100066832859176)) (node (lf 53328528777233) (lf 1432179870104240182) (lf 139104127590573) (lf 53328528777233)) (node (lf 1035927981531652230) (lf 1044953874766045382) (lf 9445872513900345000124) (lf 1035927981531652230))) (node (node (lf 110511187370119) (lf 106114751783057) (lf 123159866572952) (lf 3342703)) (node (lf 12282159239) (lf 12819341499) (lf 1071983720075411622) (lf 125357211287616)) (node (lf 864779649611399312) (lf 35738221944865) (lf 16040911055) (lf 864779649611399312)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 17249050849) (lf 8560118009301034123428))) (node (node (lf 7379454317793767399556) (lf 12550856883) (lf 1826911) (lf 85772107743256)) (node (lf 88520954912905) (lf 35738221912093) (lf 7584161833) (lf 131956831289446)) (node (lf 99517145063557) (lf 141300197695665) (lf 132507057856721) (lf 99517145063557)) (node (lf 7315234853) (lf 16040730831) (lf 3293443) (lf 7315234853))))) (node (node (node (node (lf 1204359) (lf 15906250925) (lf 16040845519) (lf 3211543)) (node (lf 112710479093893) (lf 491573) (lf 1843423) (lf 105563317338136)) (node (lf 119307817394313) (lf 68723570810909) (lf 128108608659625) (lf 119307817394313)) (node (lf 125905692565637) (lf 9445602264933327044768) (lf 9445818464107209818288) (lf 125905692565637))) (node (node (lf 4764803079) (lf 12819243183) (lf 132505178595529) (lf 3326251)) (node (lf 7674638256168252850312) (lf 3691298838) (lf 9445746397716005126304) (lf 138548935098396)) (node (lf 121506572181645) (lf 103915996946589) (lf 68727060930605) (lf 121506572181645)) (node (lf 96218610196615) (lf 15503843527) (lf 2056411) (lf 96218610196615))) (node (node (lf 40134925950983) (lf 62125695672361) (lf 14967054487) (lf 3244363)) (node (lf 810733705035423876) (lf 101717107875993) (lf 60480119693350) (lf 126455112319016)) (node (lf 53330676293649) (lf 12953575611) (lf 1135037413527748780) (lf 53330676293649)) (node (lf 468400752277372964) (lf 1044953874766045320) (lf 17248936159) (lf 468400752277372964))) (node (node (lf 92919001325701) (lf 106114751766673) (lf 1126021967399051418) (lf 85771570872336)) (node (lf 2147688470) (lf 9224227824150620029082) (lf 7584161895) (lf 125357748158536)) (node (lf 29139809902597) (lf 106115691421873) (lf 1974385) (lf 29139809902597)) (node (lf 483375) (lf 15906480269) (lf 141304224686305) (lf 483375)))) (node (node (node (lf 73733) (lf 15906349229) (lf 1712209) (lf 3227941)) (node (lf 918828892453707908) (lf 103916265447589) (lf 1843297) (lf 126454038577176)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 132506789388489) (lf 7969822186296669536392)) (node (lf 1368103) (lf 598021) (lf 2007267) (lf 1368103))) (node (node (lf 10134560903) (lf 11745419407) (lf 123709085556937) (lf 3244349)) (node (lf 801725406134829203) (lf 100617327796375) (lf 15436906723) (lf 1572928)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 139104396091621) (lf 8117414155484147122316)) (node (lf 127004935774343) (lf 1035941177416278150) (lf 1024108) (lf 127004935774343))) (node (node (lf 40133852274697) (lf 62126769446953) (lf 14899937430) (lf 3211615)) (node (lf 152835740327942) (lf 106115288604825) (lf 131407277777063) (lf 123157516910646)) (node (lf 106113677893777) (lf 12819325111) (lf 1648379043718479918) (lf 106113677893777)) (node (lf 101716168335525) (lf 1794253) (lf 16040845503) (lf 101716168335525))) (node (node (lf 110511187435657) (lf 132504104607913) (lf 139103322218701) (lf 105562780467216)) (node (lf 88520954929301) (lf 68723839311931) (lf 7047274537) (lf 125359358771296)) (node (lf 55528894275589) (lf 106115691323553) (lf 508967238281003088) (lf 55528894275589)) (node (lf 1532079) (lf 6376005711) (lf 1157563658807279808) (lf 1532079)))) (node (node (node (lf 11074084997) (lf 3288719399) (lf 53331750395977) (lf 3227943)) (node (lf 113261375774854) (lf 9002857885867424759956) (lf 6510215200) (lf 92369446043676)) (node (lf 120409073885339) (lf 139100906021045) (lf 1080992019110461640) (lf 120409073885339)) (node (lf 56628540153895) (lf 1630279) (lf 1859763) (lf 56628540153895))) (node (node (lf 13355835527) (lf 16040452239) (lf 123709085556881) (lf 3277119)) (node (lf 86321931657349) (lf 828762948696850582) (lf 1099008067021611234) (lf 1884262)) (node (lf 35736342732825) (lf 35738356244535) (lf 139104396091565) (lf 35736342732825)) (node (lf 127005875298439) (lf 468418346611163144) (lf 139105067180221) (lf 127005875298439))) (node (node (lf 84122371432583) (lf 106114751783081) (lf 15101272217) (lf 3309933)) (node (lf 10268893319) (lf 864792845495894168) (lf 1071984270166999206) (lf 138550679928886)) (node (lf 123705863905425) (lf 35738356260913) (lf 132507192058031) (lf 123705863905425)) (node (lf 128105521225897) (lf 663629) (lf 140753462083774) (lf 128105521225897))) (node (node (lf 7379454313395251101828) (lf 12282405043) (lf 1135030266232520908) (lf 126453501706256)) (node (lf 119307817394327) (lf 35738221977645) (lf 7047258185) (lf 126459138850916)) (node (lf 99517413531813) (lf 106115557105825) (lf 132507192107241) (lf 99517413531813)) (node (lf 4094042157) (lf 7449862223) (lf 3227907) (lf 4094042157)))) (node (node (node (lf 738671712145571973) (lf 7449468967) (lf 62127843385361) (lf 3195179)) (node (lf 6493974569610265067656) (lf 1499191) (lf 141302345441489) (lf 123155772080156)) (node (lf 119859250946194) (lf 139101174472885) (lf 1080992018976014504) (lf 119859250946194)) (node (lf 10846928735012546469894) (lf 13893181639) (lf 16443547829) (lf 10846928735012546469894))) (node (node (lf 7305658333200028598407) (lf 26941189333009) (lf 132505178546321) (lf 3293509)) (node (lf 702645114753925252) (lf 101717107974313) (lf 1099008066820260004) (lf 105564391079976)) (node (lf 53330676293661) (lf 1432179870104240174) (lf 130307497500845) (lf 53330676293661)) (node (lf 1384489) (lf 972891882211819656) (lf 9445872513899808129212) (lf 1384489))) (node (node (lf 110512261111943) (lf 132504104607919) (lf 14967087323) (lf 3252619)) (node (lf 819738705199775878) (lf 12685107355) (lf 1908841) (lf 126456722931776)) (node (lf 1008894837687255184) (lf 35738289143856) (lf 16040911023) (lf 1008894837687255184)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 17249050817) (lf 8560081976655523119240))) (node (node (lf 86321394720901) (lf 12282388627) (lf 23488880718) (lf 1245208)) (node (lf 101715631349909) (lf 68723839311917) (lf 62129453998121) (lf 138553901154406)) (node (lf 125906229469349) (lf 7121298999747529801888) (lf 132507057660081) (lf 125906229469349)) (node (lf 7315365933) (lf 14027448463) (lf 3318163) (lf 7315365933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4e14985910539 0xa7605e8183064e 0xa4a381c2770569 0x4a2382c0bd02fa) (w 0x7c2383c2090416 0x16fa384c347069a 0xa5a2dfc5c30b1a 0x112a2e1c31d0596)) (q (w 0x8c415d470b891a 0xcb40f883510ba6 0x1302386c5bf0632 0x135a25dc4bb0b1e) (w 0xb7c08f44c18b2e 0x1132387c12b0262 0x1862388c485073e 0xb2c35f46198cb6))) (q (q (w 0x177c2de4713859a 0x198c32247158b42 0x1c5e2d085bc8c8b 0x1c6618f859d0e29) (w 0x15ca38dc5e50949 0x1164372471d89ce 0x154c2e9471f88ae 0x1afc16386ca8e43)) (q (w 0xb1416786bc8e47 0xb0c34346bd8e46 0x1af635e86850d02 0x1142391c3a109b1) (w 0xb2434347258742 0x16ea389c7130d02 0xe8c22647278b42 0x1c5a395c4870e53)))) (q (q (q (w 0x1694173472d8bba 0x1cc60a586948e5f 0x7c2303c6070199 0x9bc1c4473384c2) (w 0x1cde29785be8e6b 0x16ea2ffc5ff0c15 0x1922305c5910b2a 0x7a41e586250ca2)) (q (w 0x1cee13d82968e73 0xa4a39ec3a30011 0xc7c2de473f82ee 0x180c31347418b3a) (w 0x16742de462783d2 0x16940f847438656 0x1d1e19a83628e8b 0x16fa3a4c20103e1))) (q (q (w 0x1d3623a874b8a6a 0x1d3e34884f10d19 0xa5a3a8c27f0011 0xd3c0f847538656) (w 0x1d5e291868c8eab 0x1b6a3acc26f03c9 0x1aca3adc14d0296 0x14842df475d829a)) (q (w 0x1ca624087288ebf 0x12823b0c5a308cd 0x18940f4476388de 0x1d0e23987428c4b) (w 0x16e23a8c751056d 0x119a386c70d0b22 0x2e40894115822a 0x34c00447658296))))) (q (q (q (q (w 0x16743a9476781ae 0xc941c4475384ee 0x148c2da47698296 0x1db6037810a8ed7) (w 0x4423b7c07f013d 0x8941bf477180de 0x94c1b24773845a 0x1dde05b81128eeb)) (q (w 0x17422d5c5ab0b31 0x14433247798b42 0x1df632f85f68ef7 0x7c23bfc0010c42) (w 0x191a3c0c3170652 0x1df61e580010efa 0x16623c1c65f0c8d 0x282140c2810b4a))) (q (q (w 0xcb40f84785810a 0x180c30043198632 0x180e2d385988c03 0x1cea3c3c27d0b31) (w 0x2d43a9473b816a 0x1e2e0b481c68f13 0x9f40f844f589ea 0x1e3e05e87528f1b)) (q (w 0xe0a3c8c5a30b31 0xe3436c4793868a 0x148c36a47958dba 0x106c24b47978da2) (w 0xfec29c83d28f33 0x16023cdc5890b06 0x7c23cec589040e 0xbec1b2479f8b52)))) (q (q (q (w 0x1e8e29385b08f43 0x16ba3d2c40f092d 0x17dc00047a78a42 0x8941c045f78bf2) (w 0xf7c2a345f9845a 0x16ca3d4c5830b12 0x148c37547ab85d2 0x13407547ad8dce)) (q (w 0x1ec617d85b28f5f 0x1b323d9c0c901cd 0x16ba3dac6d1071a 0x1e3415a47b787b6) (w 0x9dc14a47b98366 0x106c27f83b68f77 0x7a23dfc0530f7b 0x6143dd477f8efe))) (q (q (w 0x188631081e88f83 0x7c2323c6470795 0xc540f847c3861e 0x14fc25c47c5864e) (w 0x13d612784f48f8f 0x19c2104c209052d 0x4c23e4c41b0842 0x13c33547cb80fe)) (q (w 0x4e434d47cd80a6 0x17c400047cf828a 0x11f424945f18be6 0x1f4606580ea8be7) (w 0xcc23e9c5a10ba5 0x292170c20f05c2 0x21422143318106 0x1f560a4809f014e)))))) (q (q (q (q (q (w 0x193a3ebc5230b5d 0x11fe23f83cb0c8a 0x1ad2322c24d06c9 0x1f0a327c6b90a46) (w 0xf7c2c147c38636 0x8bc04b47d98b12 0x14c27f81ca8fb7 0x1f7e02981ca8fbb)) (q (w 0xe1c1c1825d0f85 0xe2413387088fc3 0x1f9618e87e38706 0x16ec2ca82010529) (w 0x15dc10947e7840e 0x157c0f847e984d2 0x8ac10182748fd7 0x112a3f6c3870706))) (q (q (w 0x120422547ef890a 0x1fce06d84508fe3 0x1fd61c482010525 0x133e2c384cf0b15) (w 0x1fde1a584870ba9 0x1fe6029804d0ce1 0x1fee188832103e1 0x7b413c818b0529)) (q (w 0x1ffe0a983888ffb 0x200601d803d056d 0x1282401c1630525 0x12b426b480588f6) (w 0x200411681ba900f 0x36422882b7056a 0x202e12f83869013 0xe1c1c483490ff5)))) (q (q (q (w 0x7c43fd8792901b 0x1e4e406826904be 0x203e21584850951 0x2046240846b0949) (w 0xad411280d50375 0x1a43bb48138566 0x205e1cb84dc902b 0x206608880150219)) (q (w 0x7c240dc225070d 0xe241a2834904d2 0xe5c264481d8706 0x20861a281f0903f) (w 0xa4a411c34b0565 0x1762412c015002e 0x17943fb482789a6 0x140427786e88fef))) (q (q (w 0x20ae29785ba9053 0x1d22416c4570221 0xcc26c4749844e 0x20c618d8708905f) (w 0x174a419c4dd0a39 0xa5241ac4dd0b26 0xa6241bc58f0b2e 0x174a41cc58f0b2e)) (q (w 0x10ec2c4483b8456 0xf9c047483d8a1e 0x18063008000907f 0x210617483350705) (w 0x15d2421c25f0f85 0x206c1594845883e 0x6dc15b481b8692 0xe1c1a487c2908f))))) (q (q (q (q (w 0x10f405348498712 0x1d561a887549097 0x21362cf81890531 0x174c427c2310565) (w 0xada428c5a106a2 0x214e13b8703045a 0x113a104c2090531 0xba44014855890e)) (q (w 0x215e2a485d89007 0x2166127824d0cf1 0x1c0a42dc7550e05 0x21443c0485d8696) (w 0x1e7c2e9485184ee 0xc401a809e90bf 0x1bac128867090c3 0x1c00180be90c7))) (q (q (w 0xc8c18981f090cb 0x7ac0f783328627 0xc4c11587d28667 0x21a62ca85d290cf) (w 0x1b82435c4ad09a9 0x1912436c66f04a2 0x1aec34a86690602 0x1b5c18086988c8b)) (q (w 0x17542ad879e90df 0xc0434e48718bae 0x1e0c31e48738dda 0x148c29283950796) (w 0x140427e86ea8c7b 0x2124421881c8f07 0xc6c13483889087 0x21d62c984be9093)))) (q (q (q (w 0x21de376838d0df5 0x21e600d820b0315 0x1c423edc0350fb5 0x16dc170471188aa) (w 0x16de15e885c85c3 0x1caa2e1c0b90b85 0xb2c3b2472b88aa 0x1f9e19487e68ecb)) (q (w 0x1c3242ec37910cd 0x17f4000470d8b42 0x17d62fa80008bfb 0x7a2000c5fb0001) (w 0x187c0f445fb8c3a 0x7a631181e88c3b 0xf2a30fc6430795 0x192c1e546238c92))) (q (q (w 0x18ce33086328797 0x17ea30ac6610c29 0x198430f45fb8cc2 0x190e33186548c3f) (w 0x18722fac6630be9 0x197c307461d8cc6 0x185e32f86168c1f 0x2320c65f0c81)) (q (w 0x196c0f440018cb6 0x18fe328863e83d3 0x17f2324c6510c99 0x194431145fd8ca2) (w 0x184e31c86128c47 0xae231cc59d0fcd 0xd9c42e464b8f72 0x19360b4828886cf))))))) (q (q (q (q (q (q (w 0x194606a80d10011 0x19562da8521097d 0x196e28084f90dcd 0x143c32fc43b078d) (w 0x120c24483d28cc3 0x1ee63aa82b48cc7 0x1f9e12985231089 0x1de42ea823506a5)) (q (w 0x94c1b1485d8b42 0x138c27886fc90cf 0x122421584a090f7 0x211627d884490fb) (w 0x21fe128804d0399 0xe1a440c1690509 0xc4c1b38883869a 0x974133882086cf))) (q (q (w 0xe0a410c3890706 0x218415b436786ce 0x5143cc488581ba 0x89c119809e910f) (w 0x222e00e82949113 0x4c23fec7fd04f2 0x125a446c29310f2 0x8342a1488f8832)) (q (w 0x224e021877c9123 0x114a448c3e31121 0x81c3a2489588fa 0x1dfa3a2c5bf0b7a) (w 0x17520c9c1930332 0x15242b848978b42 0x226639387d30a42 0x1ff613c87fd052d)))) (q (q (q (w 0x226e133825d03e1 0x227620a84190795 0xaa244fc2a101d1 0x131a0e1c0e90386) (w 0x182406748a1832e 0x18d41a140cf8002 0x70425a43438c3a 0x93c1b2456b8ad6)) (q (w 0x105420c877c8c3b 0x229602480431147 0x224a453c89b0cd9 0x1802449c0ed0092) (w 0x180607680490086 0x1c9a454c2bd0d59 0xd02455c5750a42 0x22620f3c33d03ce))) (q (q (w 0x44451433d8b3a 0x22940e681cb032a 0x22721a0c59d1156 0x1ab2300c4970c02) (w 0xd0419e88998696 0xd0615e87ba867b 0xcf627e85df0679 0x4a244ec3e30a85)) (q (w 0x51435748a5823e 0xcf619e86011157 0xc3618681e90c61 0x132217ec2fd06c9) (w 0xf8c2de4631832e 0x22be1cf870a915b 0xc7c19587cf0c01 0x194054433d867a))))) (q (q (q (q (w 0x177c1c248b180fe 0x177c44b48b38d5e 0x32c1c988a2916b 0x70c19a88b29147) (w 0x4cc127823b1146 0x93c11d88b29147 0x1c9c290856e916f 0xa8c35785df0ad6)) (q (w 0x167427e88b7066a 0x1a522b5c133049e 0x228c2b548b78272 0x10a4054456b8d6a) (w 0x228e03f806507a6 0x2245cc2bd0569 0x1e3c3c48879110a 0x19a413b82bd0f76))) (q (q (w 0x167434a86af0d5a 0x4e4127823b0ad6 0xcf40df813304a2 0xc7c19587ce867b) (w 0x53c334433d867a 0x1e262ae83d28ad7 0x17da19ec33d0c01 0x18b418546018196)) (q (w 0x148c25a462d8bf6 0x16cc16d862c8f1f 0x1f5c35a41c38386 0xcf43e7c6bb0c5b) (w 0x21e63eb86dc867b 0xcfc0f4c1e90c6d 0x16ca442c2db067f 0x17f430848bb85ea)))) (q (q (q (w 0x22fe2ef8726917b 0x1ae445987090a6e 0xcac0a281330b3a 0x22ce45b81450d5e) (w 0x14dc460c709112d 0x3b2461c5e9117e 0x14dc38448c5809a 0x124c1f78892918f)) (q (w 0xe4411d88b3092e 0x1ac2449c6bb067a 0x17ec31448b3871a 0xaf414b462984aa) (w 0x176c3bc48c984ee 0x230e46186d49197 0x21c2466c5db112d 0xd2c467c3810636))) (q (q (w 0x22468c5e3057a 0x235606e88d381b6 0x226418e88a906fd 0x51409988b70d5e) (w 0x86410b82a89153 0x85c12a41c38386 0x12cc2fa81c90c56 0x70c07180cb0726)) (q (w 0xa0c45485af03f2 0x50c0a281390476 0x7de0fb85b48387 0x95624b83ef08fd) (w 0xbbc2d9462b8722 0xcf40e1862a916f 0x70c249462b9126 0x70e19e88930c56)))))) (q (q (q (q (q (w 0x131a015c02b0991 0x1bfa315c21b042e 0x12407648938aa6 0x23661c8877c91af) (w 0xfce1f983f70989 0x236e18f831d0d4d 0xaa46ec34b0701 0x231c35c402b8052)) (q (w 0x237e2ce88970e4e 0x237a470c5530b11 0x12341e948df863e 0x230c471c45f07c6) (w 0x167418f87150e4e 0x1b52461c6d70d96 0x239636b86cb0bd2 0x9dc15982bd0d5d))) (q (q (w 0x23a6313865891cf 0x23ae2ed85df0dc1 0x23ac38085e30dc5 0x23b62a985d691d7) (w 0x1424477c3a109a9 0x14c1db48f18aa6 0x22e613b88b891e7 0x1f4247ac05301d9)) (q (w 0x70c35a47d18086 0x7de0fc81f68387 0x17542ec85530bdd 0x5ac02481cc83f3) (w 0x230e47288c291ef 0x1aea472c5e30709 0x167409c88db0e2a 0x10c46c48db8d76)))) (q (q (q (w 0x124c1f788d701da 0x239c45348f9892e 0xb6c15288a91132 0x71c185818f05b2) (w 0x17dc0ff84b30c5e 0x10c07185af0b66 0x50c0a281390506 0x12cc2d740e391ee)) (q (w 0x38e07181cd05b3 0x70c47c88ab11b6 0x18be2ac87788617 0x1c9a453c45f08f1) (w 0x22a62ce83290a6e 0x167446f88e3117d 0x23e246dc6bb063e 0x38c47c48ab9156))) (q (q (w 0x236a071c1c31156 0xc2c19e80e311d6 0x38e45588f9028a 0x16740e1c5db0e2d) (w 0x38e07186b48617 0xcf631186570a55 0xac62ec82b108a5 0x38c311c4f90d69)) (q (w 0x8f4122862481c7 0x155c0d984d68e2f 0x22ae2ed88a88aaf 0xd2c468826910e1) (w 0x25c05148d18bc6 0x237e1d0845291b7 0x1762471c45d089d 0x1d542ea48e78b26))))) (q (q (q (q (w 0x23de2d085db1152 0x21c247cc5a50b81 0x217a47dc5e30e12 0x178c134825f0e12) (w 0x23f60cb81c890bf 0x139445083f50991 0x154c3ec43f5832e 0x154c42f88ff8a12)) (q (w 0xe5c22649018bc6 0x24162d285ba9207 0x114a483c3ef0925 0x97c0f8481f903e) (w 0x22a4384490984d2 0x242e2ca82989153 0x324486c39708a5 0x1a543f28668921f))) (q (q (w 0x24461cf83d28fcb 0xa5a489c3a10899 0x8d42b2488b9116 0x245e44b8779122b) (w 0x24661d180dd0899 0xd8a48dc55b0ba5 0xfcc24a491d8c56 0xe76016839c87e7)) (q (w 0x14ac1ca863f0cad 0x195e48384968c7f 0x241e19c819b0545 0x180448fc19d054d) (w 0x248631286210bfa 0xfcc1f883ed0989 0xfce1a882b287db 0x4e05380130149)))) (q (q (q (w 0xaca124c24906c9 0x122c2254923834a 0x249e20183ae924b 0x107424a4929899a) (w 0x4fc249492b8286 0xf94093808e925b 0x28405382050032 0x49e02e8008811f)) (q (w 0x81603480bb0225 0x1794384831b0fe9 0x24be29785b88feb 0x4321b3c34b06cd) (w 0x154c42f493181b2 0x121401983ae9267 0x20ba49ac44f08a2 0x14c42c5482f8062))) (q (q (w 0x24e606c844e926f 0xc4c1c0857b117d 0xd9a2bdc7d30ab6 0x177c3e943678bbe) (w 0x24f620d84949277 0x125a49fc0d908a1 0x82442d49418842 0xe64262494384ee)) (q (w 0x1c241c143998a96 0x17ca4a3c849128b 0xbc08949498266 0x18ec1ca494b821a) (w 0xd2c15a43958be2 0x14cc0c284b88c77 0x2c405b8008929b 0x213e11a884e929f)))))))) (q (q (q (q (q (q (q (w 0x15ea4a8c0b50011 0xe40dd457b9152 0x255601c800892a7 0x191a4abc2070701) (w 0x213c3cf49598c1e 0x256e3aa85d70baa 0x6ea4aec7a50781 0x10ec2c5495f844a)) (q (w 0x1f0619387c092c3 0x12d24b1c0bd1099 0x2f44a844e189c2 0xbfc0fb836492a3) (w 0x115421d84a892cb 0x1cd6164873492cf 0x25a621d84550941 0x129a4b5c5db0b71))) (q (q (w 0x154c2e8496d8882 0x25c6043870e92df 0x25ce24284250945 0x25d62ac84890bad) (w 0x46a4bbc2f9050d 0xc942df49798296 0x25f6039810e92f7 0x166c2d083230b75)) (q (w 0x11cc396497f8a7a 0x12a24c1c32b1303 0x10042284985885a 0x9341b14987889e) (w 0xb9417185d49313 0x112c01d844e85cb 0x3ae02780ea9317 0x24562e889150ba9)))) (q (q (q (w 0x128a497c59b125d 0x10bc1df498d885e 0x264624384a4931f 0x34c059827b015d) (w 0x1c4439483d29327 0x265624384a08e53 0x161a482c52f1209 0x1a43304997844e)) (q (w 0xe8c4c787288cc3 0x1512394c05d01ae 0x12b425e498f8422 0x266e05588549333) (w 0x20aa3b0c4810ec1 0x169c233482b8b36 0x16842e0499d8906 0x268603483be933f))) (q (q (w 0x1e8a4d1c3a109b5 0x93c2b949a585fe 0x26a617d8284934f 0x26ae21c80850151) (w 0x26b62d0832b1055 0x12ea4d7c4270b11 0x6fc28d49b182c6 0x26d609f83609367)) (q (w 0x113a4dbc3af0895 0x16843fb49b98916 0x26f602e81109377 0x26fe2e085210ae9) (w 0x25aa39bc5e70e6d 0x25ae2cd85a10a5e 0xada4e0c34b0571 0xb742df49c3835a))))) (q (q (q (q (w 0x271e019893e938b 0xa624abc9570e4d 0x4424e4c2770b3e 0x122431749cb80e6) (w 0x5fc13c82948c5f 0x1cce12b8732939b 0x273e0d4825b03c5 0x19a21ccc4e90731)) (q (w 0x51433f44e9828e 0x7c418c88f893a3 0x1d86234876091f3 0x10be212842f07a5) (w 0x274e27684fb0df9 0x7c24eac7550fa5 0x16f42dc820f05ba 0x36422b844c93af))) (q (q (w 0x276e29f84be93b3 0x15924eec1fd0b69 0xa124efc2370816 0x206a4f0c30513ba) (w 0x121c4ec49e38b2a 0x27963a382b493b3 0x279e09b830106c1 0x201a4f4c13701cd)) (q (w 0x6cc1f948078366 0x27ae25688f087e7 0x4424f6c79f0b31 0x150c2dd49c7938e) (w 0x154c3e949ef88de 0x10840a3849693e3 0x27d625688ee93e7 0x27324fbc41d092d)))) (q (q (q (w 0x2736164859f061e 0x21243e187091015 0x15644d7480b928e 0x251e13e82b29093) (w 0x150a4d7c2e90ebd 0xc4a4fcc3e70422 0x1cc08549fb8ab6 0x27fe207849493fb)) (q (w 0x150a500c34b1275 0x5141b24a03840e 0xb3c0338112940b 0x28260698724940f) (w 0x12a2392c4590e49 0x1d32505c1570882 0xf9c4c74a0d864a 0x25fe2ef897e931f))) (q (q (w 0x28224f8c5db13e1 0x17a45064a0988b2 0x21f62f0887c941b 0x131a507c4e30991) (w 0x167c3e04a1189c6 0x25ce22a89728f83 0x1982482c59b1209 0x176c4d6445b88b6)) (q (w 0x26b628589ce8cc3 0x12d2279c4f30fcd 0x116439447e789c6 0x210e15e88428e53) (w 0x22a2405c5e31015 0x178c2bd48a98bc6 0x1ec001807c8af7 0x30400280c680f7)))))) (q (q (q (q (q (w 0x30627288a080fb 0x1bda063c59d0af5 0x1a22272c4ef09f2 0x4c22bdc7f90ef6) (w 0x1fe62df877b93f2 0x1de20b7c16f0511 0x17844b649cf8bba 0x27e616d82a292db)) (q (w 0x166210dc21b098d 0x11bc1e94a138b42 0x282a50bc469142b 0x25ea505c48708ae) (w 0xc062497b8bbe 0x18340ba40c5800e 0x34c059810c9433 0x287611881da9437))) (q (q (w 0x1a5250fc55f09b5 0x1372510c669027a 0x107437547eb8fd6 0xe3c3be4a238842) (w 0x121c2294a258a4a 0x10d423884a6944f 0x85c10f85729453 0x28b617f85b29457)) (q (w 0x1132124c1410491 0x1132517c039007a 0x1fc2518c02f0066 0x10b41e947f18742) (w 0x186c0d04a33886e 0x14144fa461b8bfa 0x6c08f812e93eb 0x181200dc005003a)))) (q (q (q (w 0x67a00ec0550be2 0x15ca02ac6210c2e 0x10c42c0412f8836 0x11b41e9419f8a6a) (w 0x1ffa30bc4750c0b 0x36c22747ff8ff6 0x28de297858a946b 0x1a524fdc9fb1275)) (q (w 0xb044294a39826a 0x35c518810a9477 0x226c040809e947b 0xb2c1024a3f80c2) (w 0x290e15f87ba9483 0x21323b6c4590ed9 0x1762522c0bb0582 0x8440464a478eaa))) (q (q (w 0x292e1c5877c9493 0x137240bc18f102d 0x1440e64a4d831e 0x294628184d6949f) (w 0x72a529c0d9056d 0x65c1514a55832e 0x444055811294af 0xacc4a982b494b3)) (q (w 0x296e02681ca92a7 0x24c252ec0b70211 0x3640884931858a 0x2986058800894bf) (w 0x298e0a4894f0215 0xaca532c3ef0ef9 0x7fc25a4a6784ee 0x16441594a6983f6))))) (q (q (q (q (w 0x29b603783c494d7 0x29b2537c98b136d 0x17d43034a6d88b2 0x181e0a283628beb) (w 0x5c4307c60f0c41 0x29ce06c82b894e3 0x197253ac0530399 0xf41d74a778c4e)) (q (w 0x29ee2a6873894f3 0x1386291816909c1 0x29f622583970f7d 0x296a53fc037075d) (w 0x10f42514a5b843a 0x18840ca85f68947 0x2a0e127835e9503 0xd7a542c2bf0e05))) (q (q (w 0x125a543c2ff0496 0x1bc0534a89827e 0x87411084c69517 0xa8c0e08284951b) (w 0x11644be41c186be 0x272e22c89ca92fb 0x15ca4fec45913f9 0x219a547c3f707de)) (q (w 0x440e64a918282 0x2a562ee88969527 0xcd454bc9f10d75 0x2a6e45b86209533) (w 0xf4a4c1c59d1305 0x2a7e2358a9d88e2 0x3a2550c0391045 0x198436a4aa38086)))) (q (q (q (w 0x1aca552c6d10d32 0x8ec1c24aa782a6 0x3c1d983949553 0x2ab619287149557) (w 0x1a4a557c145092d 0x1a0c345867d1306 0x260e160885a8d07 0x2232558c3271119)) (q (w 0x2ace16580b9063a 0x1d4e05c82c10ea5 0x16c255ac2c1056d 0xb144e04ab785de) (w 0xc7c2f583889383 0xe2441883869573 0x2ace0a58ab29577 0x136231dc2c50c75))) (q (q (w 0xd240f84abd836e 0x2afe15a8349868a 0x1b3c34c85dd0e85 0x9dc55a4ac18b42) (w 0x2b160ab86689587 0x2b1e0b282f70515 0x2b26281855310d5 0x91e12382410c41)) (q (w 0xbf2565c7550575 0xc941c242fd848a 0x2b3e0b38288959b 0xa4a568c2cb0d55) (w 0xd2c45a4ad38596 0x2b5e36886dd15ab 0x294256cc193098d 0x1752528c4ad0aa6))))))) (q (q (q (q (q (q (w 0x65c2654adb8696 0x2b7e2af89ce95bb 0x15d2570c503096d 0x11a41e94ae3849e) (w 0x2b862568ae095cb 0x5d2573c7190d55 0x206c4a94ae983fa 0x1a7a40dc2770696)) (q (w 0x210a575c14b02b2 0x167c2e14aed8bda 0x2bbe19c86248b87 0x148c25a88030b69) (w 0x200e01181ca896b 0x1bca578c8d10d09 0x2512579c5e50bc6 0x2aec12b82610f86))) (q (q (w 0x2a9e55386949577 0xe0c1c482610e11 0x2bde29984ba95eb 0x1aaa57cc75510e1) (w 0x1ccc1c34afb8592 0x16944f74afd8e12 0x18e43998745139a 0xc7c55c873504ae)) (q (w 0x9e442e45a58b3a 0x14a629485b48c73 0x266239ac2fb0b69 0xbdc31247458a0e) (w 0x28544eb49ef85d6 0x273c44b855f0aba 0x199a55cc5dd0b42 0x15242eb4aff8282)))) (q (q (q (w 0x1d763ae86949603 0x2c0e24b84210cc9 0x2c1634a81490cd1 0x5340ab88670ccd) (w 0x5fc3a248678266 0x1f0455847458b3e 0x248e3aa89228f83 0xd443aa87c50e7d)) (q (w 0x2ac60d58ab48e7f 0x2bd4188832115f9 0x1cc435743118bca 0x2bf60a986ae956b) (w 0x1a6a583c60d02e5 0x290a584c159029a 0x1742521c59f02fe 0x14dc3864b0b8806))) (q (q (w 0x162c11587808e1b 0x14d4218819f0b76 0x176c386419f8b3a 0x2c361ef83c08e1b) (w 0x2ac2587c9510cf9 0x8ec3a34ab184ee 0x17742f087008e8f 0x2c4e2a685729623)) (q (w 0xd8a4e1c2771385 0x68258ac3390486 0x17ac2d241a1843a 0x69c02d81da8b4b) (w 0x2c5e3c087ba834f 0x1e4a525c38f1495 0x7ec0b94b198bda 0x2c7648483849637))))) (q (q (q (q (w 0x2c7e25d898f003d 0x27da590c47d10ad 0x9bc4674b23828e 0x53c1bf48cf8bc6) (w 0x19c02d8008964b 0x2e43e28292964f 0x2cae10a81f09653 0x1534596c19b098d)) (q (w 0x2405a8698965f 0x205452c80089663 0x186e515861a902b 0xfc62ba83f10ae1) (w 0xc62599c3270535 0x15744e74b35846a 0x2ce629884ba966f 0x12f259dc3e3114d))) (q (q (w 0x156c3d44b3d906e 0x3a259fc7fb0642 0x152426d4b41808a 0x200640080089687) (w 0x15ca5a2c2250379 0x8744424b478476 0x23a6474852a9693 0x1dd24a0c1431281)) (q (w 0x10c42c547758282 0xc460a983109697 0xe225a6c7fb15e9 0x2d325a7c14b0ff6) (w 0x95c1c34b4d8296 0x2d360a58b4d069a 0x15ca5a1c3971685 0xbdc0b94b518842)))) (q (q (q (w 0x2bba5a9c2870512 0x10d41e94aef866e 0x2d5e20e83b696ab 0x2ae456f846913ad) (w 0x73255cc5a1112e 0x25fc3844b598476 0x225a5adc5d512ff 0x2d762d085d3080e)) (q (w 0x254a5afc1431189 0xae25b0c2b30bf2 0x81c3844b638462 0x52c3b487270706) (w 0x231c2c14769864a 0x231e499855313e2 0x1bba5b2c1890979 0x24ea361c6c309f2))) (q (q (w 0x2cec3934b678abe 0x2da611585649677 0xc4c191870916cd 0xa2458d828696cf) (w 0x1be427386f69637 0x2416482890896d7 0x2cf6164817f1679 0x119a5b6c46d0b79)) (q (w 0x2752233c58d022e 0x2dbe18c832d0ab6 0x17025b8c1370d3d 0x2d0a5b9c5a308da) (w 0x157c18c4b43831e 0xd924eac32d13aa 0x15943e94b75827e 0x284114827296ef)))))) (q (q (q (q (q (w 0x11d42dc4b798152 0x2d745bb4b7b8a76 0xcbe16e832e96ef 0xc640f885410b7d) (w 0x2dfe519801296fb 0x29ea403c55f100d 0x2141f44a7b8a96 0xfa629d84750866)) (q (w 0x1f2a5c0c1650509 0x118c08f47cb816e 0x2e1602381ca9707 0x1fc2524c3e71491) (w 0x122c22947f188aa 0x291613b8a44970f 0x2ad24e1c2bf1385 0x143c59c4ab58242))) (q (q (w 0x18be2ee862e9713 0x2d92505c5e11415 0x166c5bd4b658b3e 0x29562778a5496f7) (w 0x169255dc2c91575 0x54c58c45a58592 0x2d361678b4c9633 0x2dba463c5e3118d)) (q (w 0xb244674b6f8bb6 0x18e613b8638919f 0x1cfa40dc2bd1035 0x177c3b4473f857e) (w 0x2cf62cf8b3c8ed3 0x2cfa10dc19b0435 0xcac39d4b3f8bc6 0x9c555473b8b3a)))) (q (q (q (w 0x28fe0aa8a3e804f 0x2cfa555c307050d 0x13c425a4b3f864a 0x18bc50b896a9717) (w 0x2e3e02780ec971b 0x280c1c44b918282 0x165415d4a038b76 0x22b645687269727)) (q (w 0x15425cac4eb038d 0x51433e455194ee 0x117c2eb4a77827e 0x67c2c18479044e) (w 0x1984497852f0a1e 0x168441587810ab6 0x138c363419f8bb6 0x160222fc4e50d8a))) (q (q (w 0x20ac21d87810ab6 0x14bc2d085db033e 0x19862cb82b4833f 0xd9411d87a50b15) (w 0x11bc31783d28d8b 0x138c34746c788d2 0x138c37447a58d1a 0x13b437b4b9789ee)) (q (w 0x2daa5cbcb970dce 0x163c2de487b90f6 0x139c35c4b6b8b26 0x1bac27386e89733) (w 0x68e01281a29737 0x1c525cec34b16b9 0x6cc0f8471596ce 0x1360268668973f))))) (q (q (q (q (w 0x26fa5d0c22703e1 0xd924dfc2e906ba 0x7d617b828b03ea 0x1a6a111ca2b0445) (w 0x4541e94a2b95fa 0x2e965b7874c9747 0xeac26e840b007d 0x192e1a4864a8757)) (q (w 0xa9a5d3c2e91101 0xb3c1c04ba9832e 0x10743744bab84de 0xb241c04bad8cee) (w 0x1c244fd4baf84de 0xbe434c49fb8646 0x108433a4bb18d96 0x7ac0f683529767))) (q (q (w 0x2ede241896e976b 0xa524e9c9d31735 0xb243a0817f0b2a 0x10942504741863e) (w 0x2ee602886729737 0x125a59bc489166d 0x4f43324417882e 0x6dc1594bbb8cfa)) (q (w 0x12ec256851c977b 0x14840b18bbf897e 0x9440288575039a 0x8ec1b24bc18762) (w 0x2f1617c83609787 0xafc19489230f01 0xba4362492384ee 0x1b162d0852f1056)))) (q (q (q (w 0x2f1e34784e70d21 0x2f2636f84e30db9 0x2f2e35184e70d49 0x2f3637084e70dbd) (w 0x109e213843107a5 0x128a5e2c1371789 0xcb410944a382a2 0xafc533432d8106)) (q (w 0x100c2b24a67835a 0x114c11884d3179f 0x134e2ea85d71726 0x112a392c0d90e49) (w 0x2f462438b9388aa 0x155c26a879b03e1 0x174c2c985a70b52 0xd2c2f185531266))) (q (q (w 0x2f4e0a884a68f37 0x2f5622985cf09b5 0x11322aac55510d5 0xb9c484486b88ba) (w 0x6445404bd78702 0x13fe27f812e9503 0x245a5ecc3db0a55 0x48c08c4bdb8bba)) (q (w 0x245a16fc0ad05be 0x128421d83d10fe2 0x262c1d7491788d2 0x11144b78a6e97bb) (w 0xf4425084a502ae 0x245c1e784690b46 0xebc2ab81f097bf 0x113c225898b01be))))))))) (q (q (q (q (q (q (q (q (w 0x2dac2df85370afa 0xf443b081170246 0x168c08a84a1094a 0x245c252815d08d2) (w 0x11a4250844117be 0x48e1c6868c822f 0xab426b45578d12 0x15fc2be85790702)) (q (w 0x4645b585bf068a 0x262c05682df01be 0xf443b08a6f089e 0x11a425281530942) (w 0x45e48b8bdf022e 0x7b41a2c59b0a85 0xb7c08c85bd0b7e 0x5443b0844f015a))) (q (q (w 0xf4448b8117088a 0x129425085a3079e 0x504334411788d2 0xaea16fc6af0233) (w 0xc8c2df457d807a 0x2b6a48bc5370aff 0x12145cd4bdf8906 0x2f8620185869737)) (q (w 0x20ce1cb85491065 0x1154212839f0779 0x39c51c8668884b 0x12b45cf84dc9473) (w 0x1f342bd86c0973f 0x12a41fe89ce97c7 0x5642f583d3090a 0x2644234846f08ae)))) (q (q (q (w 0x26462f5845702b2 0x45a4c2c4851309 0x95c0ed4be58902 0x15741d384d497cf) (w 0x2a6e4b28a9a97d3 0x2a52204c4090129 0x8c46c4a95890e 0x2fae1c980e701da)) (q (w 0x44c358806f0cd1 0x2b2401e8a5097db 0x2c661628b189593 0x1df25c0c3051701) (w 0x39c0768023001e 0x2fc619a8a9497df 0x14b25e0c41f1781 0x2422296c6270cb2))) (q (q (w 0x273428b4bf384fa 0x76c0f0826f0e66 0x122c1e942c98592 0xef25fbc48d17eb) (w 0xa9a5fcc3a108b2 0xd7a3bec77d0056 0x115c2544bfb85f6 0x2ffe24389ce97fb)) (q (w 0x20aa600c53b097d 0x2632601c5a10bb6 0x14ec3bd498d88e2 0x70e23a81c30b82) (w 0x14ee08689fd05a1 0xe6e0ce839b0995 0x2ff2265c3af08a5 0x13123bdc5e5090e))))) (q (q (q (q (w 0x113a1cec4c7073a 0x50446249fd81be 0x100c1a585d697fb 0x179424383af13fa) (w 0x301602980e893fb 0x262a603c4851315 0x56438d4c098902 0xa3c17084be8e37)) (q (w 0x45e2ee8116851f 0x9dc15e8aa10b6d 0x2cc05d800885c3 0x2ac606a8ab09543) (w 0x155248eca8d1239 0xffc04f4555874e 0x9743fd4c0b8152 0x2e561278b9484bb))) (q (q (w 0x2afa606c24f17f5 0x101c226478d8f1a 0xe9c3f744078806 0x2ac05681288fdf) (w 0x303e230811e957f 0x1e8a608c2f31501 0x140453a47a38612 0x124c1f7842294eb)) (q (w 0x4f44fb4423892e 0xc0409d8364827b 0x271e16289c693ef 0x2382240c481089d) (w 0xf5c24b4c138bc2 0x2d2e29c8b4a982b 0x25c260bc0d308a1 0x42a4b8c3cf08e2)))) (q (q (q (w 0x8dc04b4c19816e 0x1fb63f685d29837 0x1624107823503e1 0xe0260ec2dd0b16) (w 0xe025b4c5d316d2 0x220c5a74bf397e6 0x97441048838296 0x154c28d425d901a)) (q (w 0x2884249451b8b16 0x24de2188936901b 0xc4e12f83131209 0x2492482c53115c1) (w 0x102c60d4b4f97ba 0x12c02285f68817 0x12e22c8938808b 0xa9a5eec3d108ed))) (q (q (w 0x178c4b74c1b9502 0x30861fd870a983f 0x247a544c41b1511 0x17a4189491f8056) (w 0x2d764bf8b5c8627 0x2d725adc5df16b5 0xabc2294c238bbe 0x112c1cb84c4855f)) (q (w 0x309e02e83be984b 0x49a5edc48717b5 0x36431d4c2980d2 0x156424688ca9857) (w 0x15562818554985b 0x3de22980f70895 0x1142617c5e30b15 0x36c15b4c31875a)))))) (q (q (q (q (q (w 0x29a45384c3384fe 0x3ae0a180ea94e3 0x23b261ac5a71229 0x8d43bc48ed8bc6) (w 0x275e2d085d513ae 0x25c261bc233012d 0x30e60a68005016e 0x260c05981851391)) (q (w 0x16541594c3b8582 0xe841e14c3d8bb2 0x80c5d04c3f88b2 0x121c2254ba185ba) (w 0x3b400682889883 0x3116256851e9887 0x269c0e585491499 0x2f8c0744a4d849e))) (q (q (w 0x12b413b89ec97c7 0x27b60f681ef0b3e 0x12f2623c5a707a5 0x12b40d981f1030a) (w 0x1662624c9ed0b3e 0x2ac2e6c2bb0b9a 0x312426b859f04ee 0x83c14d4c49895a)) (q (w 0x312e2cf81850972 0x3124625880703e1 0x27b613b84ad13da 0x2af24a6c59f1299) (w 0x6240044abd875a 0x2af44f6859f097a 0x14fc3aa49ed895a 0x27b428186b8957b)))) (q (q (q (w 0x62460083d29893 0x2f043324c018b3e 0x12b45094c4b8d02 0xd02626c59f04ee) (w 0x58c5fe86d9063a 0x1b0634486c110fe 0x21fe20f857b076d 0x21fc34087cd076d)) (q (w 0x2002340c6c1083e 0x1b0613b8c3312c6 0xaea3e6c0bd003d 0x1f3400480db157a) (w 0x7340b184bf131e 0x19ac337857b049e 0x9dc256807b0d02 0x141c28284df0b3e))) (q (q (w 0x1b0415e83ad072e 0x1ee4f6850309a2 0xaec3aa81851665 0x167c13b80db016a) (w 0x26c04e82388cd7 0x1f141f187550e1e 0x1f3414d84bf064e 0x19ac0048189017a)) (q (w 0x9dc256807b010a 0x27b426884cd0b3e 0x1a4a03dc3cf075a 0x148409980e70b62) (w 0x1a1c1808b0e8137 0x4cc04d80e70d26 0x2f8c62586888137 0xa6c00a809b16f2))))) (q (q (q (q (w 0xa3c4c7853f07be 0x242cc8189097e 0xaec15e80c901b6 0x167c13b84ad0566) (w 0x140c283850509be 0x1ec1d689ed09a2 0x2af403dcc49189a 0x2760c484be8137)) (q (w 0x61425f42398b3e 0x167c256809b0eaa 0x180c1e9407b80f6 0x167c13b84ad00f6) (w 0x30cc004407b874e 0x1ec52282c10137 0x1ee4f684d1075a 0xa3e029813701d9))) (q (q (w 0x167c0c283290535 0x13464278b9e899b 0x2324104830f0f86 0x1ec2cf8277057a) (w 0x180e2d487ea8413 0x19ae2cf818513b5 0xd243e181850681 0x35442343418b3e)) (q (w 0x2ef442783408d03 0x6dc26e8277057a 0xd02360c07b095a 0xd0615e870310a6) (w 0xc3c3e1831b09a1 0xd0405580091116 0x9dc15e82090d82 0x1172104c07b0b3e)))) (q (q (q (w 0xd0606d87f3144e 0x14141a080d11875 0x221a0c07b13da 0x9dc52282c10d02) (w 0x213406e800889a3 0x27400446c184ee 0x15242b8852101ba 0x12b436082ad09ba)) (q (w 0x137c2cf824f00f6 0x2761a089ed1892 0x63c3ee86550d25 0xba41af83350576) (w 0x167c13b84ad0536 0x63c5654655849e 0x9dc0b18185038e 0x27432a89ed09be))) (q (q (w 0x3124127834109a2 0x27b428286b0813b 0x27b428386a9013a 0x15c451286ba813b) (w 0x63c20984dd0a92 0x3a43ee8a4d0052 0x16ca32ac24f00a6 0x104c51246c18602)) (q (w 0x13742a489a70ae2 0x1b045878021036e 0x1ac412786550d26 0x1f3605984d08cab) (w 0x25440db85cd09b9 0x195436486c10d2e 0x137c2cf8277095a 0x141c624807b0a0a))))))) (q (q (q (q (q (q (w 0x173604e87cd13da 0x195607480530d61 0x1b0458746978192 0x1aa434b869301ba) (w 0x141404e87cd0b9a 0x1aba04ec9ed0a0e 0x134204ec09d0412 0xab458b42099876)) (q (w 0x1cbc0f841b38366 0xaac08d84bf0a7a 0x1e0414d829512a2 0x30040d984dd0ac2) (w 0x1e4406e80090312 0x1ec2cf8277095a 0x8240d9c0db013a 0x134642c886c8413))) (q (q (w 0x6dc26e85cf0575 0x1e442468c010012 0x167c04e807b0366 0x15861a084ad04ee) (w 0x1d5460080bf0999 0x2a5459b85dd0e86 0x16842b0844d08ba 0x6cc10487910682)) (q (w 0x27b4282807b013a 0x1ee25682770b3e 0xa1a04ec65917b1 0x9f43a440bf85d2) (w 0x8641ec87388367 0x22dc1b283610b6a 0x56c4c2420992ca 0x13362a0857e8683)))) (q (q (q (w 0x62414b827b0011 0x2f4a2a0c2930b3e 0x5444b645618882 0xa940d082a68aff) (w 0x166c2ee89d68343 0x32451345cd88e6 0x102611984088d2f 0x45a397c5df1739)) (q (w 0x7b451f41178906 0x1f2e0a487ca8f9b 0x2f7a3bdc1590ef5 0x11545cd48478b4e) (w 0x21b6287893690a7 0x1d0243fc47516f9 0x144b847418b3a 0x24de5d08c1c9193))) (q (q (w 0x180a4b6c0d5138d 0x143c0cf46038b26 0x70e2d081c2833f 0x2f0229dc4590a75) (w 0x8a404b4971837e 0x1bfa4c2c0a90142 0x1ad24c7c6ed09da 0x304a271c6b709c6)) (q (w 0x139c37f49c78876 0x27b65cc86b693b7 0x1aaa4edc9db0e01 0x169c5db42cd859a) (w 0x1d544a34a258bc2 0x92617f8248928f 0x135a51fc9331825 0x8962c9879f044a))))) (q (q (q (q (w 0x291635b84ed0d61 0x293635884fb0d71 0x291a55ec42b07a5 0x7be0f681ef0aca) (w 0x2b2e00380db0995 0x2c5e239832b0261 0x2cce15e83490565 0x1e6002800700f1)) (q (w 0x225bec5050979 0xb6c1524b9981ae 0x12b428287229737 0x2e7605d8ad28e47) (w 0x17a429788751055 0x121c4c5482b8b36 0x2b862cf8ae0973f 0x15ba09dc13b1311))) (q (q (w 0x210414349898a5a 0x30842544841854a 0x12941ee84a8976f 0x2f062af879e977b) (w 0x24425e9c0691831 0x11644894bdf931a 0x17e619985f89227 0x80c3f689e304e9)) (q (w 0x9d61a583870706 0x12da3f6c5e311c1 0x2cc40048e1961a 0x242a400c2770176) (w 0x11644de490b8b1a 0x9dc15b49bd81ae 0x26f450d800893c7 0x11641658a41161b)))) (q (q (q (w 0x115c069885497c7 0xc8e191895697fb 0xf9e10883e70a8d 0x151e2488b210ae5) (w 0x205622c89bd1029 0x1dc24abc25313ed 0xed40e5477182aa 0x27de3b3844e876b)) (q (w 0x17424a9c84f12a5 0x1ac1e34b218b1a 0xe8c0378a629803 0x2f7260cc44d14c7) (w 0x189c04e4bdd879a 0x23ce28088f2813b 0x211a5eac3a117a9 0x1e7c3c34c1d8bca))) (q (q (w 0x209c229478783e2 0x30ee2d085ee904f 0x125a60cc4591831 0x17a458e42098412) (w 0x312604280a4963b 0x1794188825d04e9 0xa9c48784c884bb 0xc4619c85fa84eb)) (q (w 0x1612549c00f1525 0x178c5a645858a62 0x846108883e969b 0x2d0200cc0190011) (w 0xf4461a483f8196 0x2f7e22a8bde9683 0x242253fc40514fd 0xc7c2ce83130ffa)))))) (q (q (q (q (q (w 0xb2c405431384de 0xe3438f42cb8d56 0x30d63e186aa8ffb 0x28fe21d8509147d) (w 0x1aaa4e6c9cd0d55 0x301c1e94c4b863e 0x99c1c24c079812 0x169c2ea4c4d8636)) (q (w 0x2e4e1d08b92989f 0x223b1c5e70ec5 0x1fcc1df891900ca 0x31461d0843d08aa) (w 0x6f2629c48b1681 0x310c3004c55845a 0x31661ed863e98af 0x4425980210729))) (q (q (w 0xa242d7800907b6 0x18fa62dc0b1016e 0xa242d780110966 0xe8461380088c7f) (w 0x42a613c4591412 0x2c32093cbd3024e 0x252c0044205840a 0xf5c0658a64961b)) (q (w 0x39c24b80ed001e 0x2faa532c1390926 0x1e7c17346578cae 0x25f25e9c1f10e12) (w 0xa4a5f5c0b301a6 0xc7c45f87191122 0x1aac13b8c2a8e33 0x30ae17086aa9123)))) (q (q (q (w 0x2413f8a091011 0x11644de89cb1032 0xaf4355480981b2 0x10ec28a8c009397) (w 0x31762438af89803 0x22e415c85f90f19 0x2fcc5b043498692 0x14241d083bc8bf3)) (q (w 0x214e23d8852877b 0x10361cf84850819 0x1fdc2eb859512a5 0x30042f6834b090e) (w 0xef621d8455077a 0x20444078a9d0955 0x214a255c5ed02a6 0xa2a408c3cd07a2))) (q (q (w 0x1aac073867d060e 0x1b243d7867a90a7 0x3240b188530d26 0x2d2c1f288550fd2) (w 0x9a4099815b06ea 0x31744b384a107a6 0xd2c24388470bae 0xaf416284ab1022)) (q (w 0x26ec22a8c01077a 0x2d2a1bac43b0bda 0x25d41e943bd84d2 0xdd435c44ab908e) (w 0x1b2629089b086eb 0x1aaa3d7c50f12c1 0x37439547e99086 0x2406d88548e57))))) (q (q (q (q (w 0x1aaa395c4550e56 0xdd4395484391a2 0x12ae2f684aa86eb 0x23b44c589fd0895) (w 0x1cae1a58487146a 0xd2c2438a290955 0x12ae35c81530bda 0x211e4dd8aab0dd9)) (q (w 0x1aac576849911a1 0x12ac34e872b108e 0x24d224cc3750d72 0x83c6198435099e) (w 0xd2400483d304d2 0x207440c81110902 0x36422b896d101e 0x12640ac82c51632))) (q (q (w 0x1ae44dd85ed06ea 0xd260c18b9c841f 0xe045d7893312bd 0x28c03288d286eb) (w 0x16242c3850f07ce 0x3640af43e7887e 0xddc2ad822f07ce 0x208c1ba831d0f86)) (q (w 0x2bcc40585b705c2 0xb8613b82bd0696 0xaf4405894911a1 0x1ac410786b905c2) (w 0xc4c46e42e18d56 0xaf417085e9063e 0x114a15ec6b90d56 0xbac14342e19222)))) (q (q (q (w 0xc7e1fe84428627 0xc7a1f3c7ff0d31 0x54c12e431f87c2 0xc8e1a5832284bb) (w 0x4a2071c0e30d55 0xf5c39c4443981e 0x2c2454f84a48933 0xc1460844a58d36)) (q (w 0x286c4128b0c8957 0x52c3b280b9063a 0x1f8c41887e0899f 0x1cae23a870e8bdb) (w 0x1f0e2ae848d0ef1 0xc3233cca230cf1 0x4e432b47e193f2 0x1ffe21b84a68fc7))) (q (q (w 0x16342258b0b14dd 0xf341fe8804903b 0x20165a089150ba2 0x15c4016821700a9) (w 0x12a40a6847a9063 0x211e1e883cd0942 0x214e36a87750cd9 0x2e52468c13715fd)) (q (w 0xcdc18848d3832e 0x16fc1a285bc8623 0xc7618e86aa868b 0x163445784871229) (w 0x17f43088b1a915f 0x237611580128c23 0x123438584030ef1 0x24d63d38586922b)))))))) (q (q (q (q (q (q (q (w 0x1aaa4a9c40b013d 0x14244d1488b9116 0x1c4e38986aa9347 0x174a4ddc509138d) (w 0x1aaa4cbc55b132e 0x122c5a740b98172 0x9ec35549c787a2 0x21d62c6887484f7)) (q (w 0x245a4fcc1331551 0x141c59e45e98bd2 0x27f6610877a922f 0x1aaa193c3270d55) (w 0x5dc35541838306 0xa5614a86aa82ef 0x1aaa14cc2990d55 0x1c0c355429d853a))) (q (q (w 0xa5e14b86aa8e07 0x1aaa187c30f0d55 0xa6c355431b8636 0xa4e14986aa8537) (w 0x30a382c7050d55 0x2f435540c38506 0x2d605a86aa817b 0x1aaa059c0b30d55)) (q (w 0x167435540bb8176 0x167e2cf86aa8b3b 0x1aaa0bec17d0d55 0xb0435542bf857e) (w 0x9de13b86aa8583 0x1aaa146c28d0d55 0xc54355427984f2 0xc5e18b86aa862b)))) (q (q (q (w 0x1aaa0bfc17f0d55 0x6243554185830a 0xb5614182d48313 0xb42169c28305a5) (w 0xa0c0c642d18506 0xa4614886aa831b 0x1aaa195c32b0d55 0x1d9435543298652)) (q (w 0x1eee3dd86aa8ecb 0x1aaa3e2c7c50d55 0x209435545b78b6e 0x1e063c086aa904b) (w 0x1aaa428c8510d55 0x2134355485b90b6 0x20de41b86aa909b 0xcca41cc8390d55))) (q (q (w 0x230c35543338506 0x22e645c86aa9187 0x1aaa47bc8f70d55 0xc2c35548ab9156) (w 0x1fd63fa86aa8617 0x1aaa3a1c7430d55 0x1f9435540c7818e 0x223644686aa8fcb)) (q (w 0x1aaa405c80b0d55 0x254435548a99152 0x264e4c986aa92a3 0x1aaa4b1c9630d55) (w 0x286c35549c99392 0x31614180c49437 0x1aaa03ec28300f9 0x28ec3554a239482))))) (q (q (q (q (w 0x290655286aa9477 0x1aaa537ca850d55 0x260c35547538ea6 0x2a1655986aa9307) (w 0x1aaa552cac10d55 0x2e2c3554aa99586 0x233e46786aa9567 0x1aaa31cc6390d55)) (q (w 0x206c3554ac195e2 0x170e2e186aa9037 0x1aaa561cb0f0d55 0x1d1435549c39386) (w 0x290e52186aa8e8b 0x1aaa55dcabb0d55 0x1f0435545a58b4a 0x1cfe39f86aa8f83))) (q (q (w 0x1aaa576cb290d55 0x1cec3554af19662 0x2bfe5b286aa8e77 0x1aaa3a0c7410d55) (w 0xa0c197419f833e 0x299e53386aa865f 0x1aaa491c9230d55 0x2b4c35542c98592)) (q (w 0xa0e141853a95a7 0x1aaa29dcab10d55 0x8e435549439286 0x19ae33586aa8473) (w 0x1aaa4a6c94d0d55 0x1ec35545418a82 0x2ac659986aa80f7 0x1aaa570cae10d55)))) (q (q (q (w 0x278c3554b0b962e 0x242e48586aa93c7 0x1aaa400c8010d55 0x8143554b0d97c6) (w 0x2a8655086aa840b 0x1aaa587cc4d0d55 0xdd435543498692 0x2c5e5f586aa86eb)) (q (w 0x1aaa38cc7190d55 0x17b435544cf899e 0x12d625a86aa8bdb 0x271a355c9170d55) (w 0x9440e6491788ae 0x3144a54b1989fa 0x252e0658aa2818b 0xe12551c4ad16f9))) (q (q (w 0x2a4c31e4b298e12 0xa2e008828a9663 0x163c0c788330975 0x58c2908573076e) (w 0x211420f89710396 0x159c12880511632 0x20ce0df84fb0762 0x205e0e58817076d)) (q (w 0x25c608f8b831681 0x2c662ec8c3b0bad 0x1c42599c7d907a5 0x2cf654a8bdb0556) (w 0x11545ed84031881 0x1cfc5334b4f97fe 0x1c14056895494cf 0x9dc15f8a6f0566)))))) (q (q (q (q (q (w 0x213c2b247058e7e 0x29ec0b38ad892ab 0x10bc3f88b4096c3 0x259e24384a912ce) (w 0x309a5b2c8390979 0x112a4d0c3a11342 0x183c5744b7d8742 0x15fa307c5230a4e)) (q (w 0x37a574c48308d6 0x24442284b8b8156 0x301c06f8481172b 0xdcc2ec4b9d88aa) (w 0x292411c43738ba2 0x7c41c814b02aa 0x2b440c48a2300d2 0x20e60aa82ca8473))) (q (q (w 0x29262d3848b0ba1 0x38a5cec27b1739 0x104c5254baf80f6 0xe3c308874497c7) (w 0x184641f86bf0962 0x184435fcbe311e5 0x1b2c36c883f0f2a 0x18461d086e1072e)) (q (w 0x18fa3a2c487176d 0x17d231fc5af07b6 0x2b725dbc2a7123e 0x2b7652b83351602) (w 0xc84221c4430261 0x177c1914b0183da 0x1dec1ee871a8647 0x143c25b471b890e)))) (q (q (q (w 0x13a424b450f8a62 0x14c635786b30842 0x17422c80d70215 0x194632885b68217) (w 0x97e2f1825f0701 0x1f4e3e98ba10b05 0x87e10f82210545 0x88627e82410ae6)) (q (w 0x12fa5f1c27b052d 0x2eac2fc4beb830a 0x5dc38445f9858a 0x2c4e1208b129757) (w 0x164c2d3850f07a5 0xee01d857c97e7 0x22e22bec5e31235 0x17844ba491b91aa))) (q (q (w 0xc9c0c1829a92eb 0x301e21784a09803 0x92c14281fd0ae1 0xb402a424b85ee) (w 0x1fc05e8130805b 0x304620d849080ab 0xf2a613c4871725 0x115c49c4c3b87de)) (q (w 0x15c06b81089273 0x317e06d8452989b 0x440b9838b12b1 0xa415249598512) (w 0xf5c5f740298546 0x1d344cb831887af 0x10c61e984310a6a 0x1c2a1cec54f0739))))) (q (q (q (q (w 0x11c423583d31222 0x10ec24385e10942 0x2cd42df454f88aa 0x11cc2ee8bff152a) (w 0x12bc2d58a148e17 0x18e42a9885d13ae 0x18bc5ff88f70b3a 0x45c60345ab890e)) (q (w 0x45e22a84870bba 0x11a452583eb07a5 0x14045c2462f88de 0x1d2e237874a91ef) (w 0x2ffc5a7846f0f11 0x1d8c1e94789822e 0x2f943c4843b185a 0x17ac3b1c455090e))) (q (q (w 0x285616786a88f13 0x1ad259ac5eb16b9 0x1ac459a8b5d871a 0x121c4604b358f12) (w 0x2fc2df48c18bd6 0x2e162f5846f0a6a 0x1cdc603cb5d0d61 0x2b9414382e90f12)) (q (w 0x230239bcb85166a 0x14f435a44cd899a 0x11a42d185bf068a 0x1cdc59a85eb07a6) (w 0x13321a2c28705d2 0x22cc2f5834508de 0x2e3c33443458f12 0xd1457344cd8d62)))) (q (q (q (w 0x2bec0be82928e6f 0x15ec076867e9183 0x1aa461084a90266 0xd0424289910f12) (w 0x1cdc2378be507a6 0x133433f44858bd6 0xd0424285a50266 0x2f9439b846f07a6)) (q (w 0x1e244c883450bd6 0x1d0426685568683 0x1694099815b0936 0x1e244c883450bd6) (w 0x58c41543418682 0xa8c0ca8a4a890b 0x1aa419a86b107d6 0xf4c54a87890682))) (q (q (w 0xd14573846f08d2 0xd060aa8a8a832b 0x3ee22580fb08a5 0xd162dd889d0b79) (w 0x222c0bb88d50f71 0x472234c9230f76 0xbec3b5446f9372 0x12a622a84a28937)) (q (w 0x151a2d2ca430d51 0xa2c58345bd8f3e 0xa2e17d89a90622 0x17c22f5caab0cf9) (w 0x940d047378196 0x185439b82a701d2 0x1d62012cb1b0c1a 0x115c25241a1859e))))))) (q (q (q (q (q (q (w 0x1ae42a4824a859f 0xcd414585d9149a 0x11e2125c3b1054a 0x174a145c3cd07a2) (w 0x1c6230ac1db0462 0xefa38cc59d018e 0xe343724741884e 0x112424587410eb3)) (q (w 0x1b0c3c786f311f6 0x58c0c1817d0dde 0x11241df87588307 0x2341f0837b0baa) (w 0x242c00f831b06d2 0x1c6435d81830526 0x44c0aa87650dde 0x23605d8ad1021e))) (q (q (w 0x156c0ed851d163d 0x60e2e982310abe 0x60a0f2c1e50d51 0x30d41bb836906f6) (w 0x6242ca82931896 0x44c0468239109a 0x1bba046c0bb15a2 0x60e579838d1066)) (q (w 0xebc1c380f308a1 0x174c2b1855f0456 0x1b9433987090306 0x1aa4485831b186a) (w 0x5c412806900c2 0x14568808d164e 0xe34377408d8176 0xe1e3d586ba8307)))) (q (q (q (w 0xe1c56981890305 0x62456943bf8176 0x2b441df8c4b0e32 0x236046871f0176) (w 0x121c2f287f50ba9 0x115c08980171216 0x2b4405d808d02b2 0x56450d8008811b)) (q (w 0xa5a1dfc45715a2 0x60a1f0c59d1896 0x9ec14b86c38b3e 0x240598a1b0e3e) (w 0x1eac568808d077e 0x2cc13d83e10d76 0xf860468ad10012 0xdec08e8463189d))) (q (q (w 0x1d62231c30f06d2 0x1d9c568818b12fa 0x26e23acc6ef15a6 0x1d640f6811d0ffa) (w 0x118c14b859f0dde 0x1d9c1aa83e10eb6 0x24059827b1326 0x236568808d077e)) (q (w 0x144354817f0591 0xf41c683b70dde 0x107c1cb83ad0066 0x22fa1dbc6e509f6) (w 0xefe6258ae707c6 0x1aa21f0c0d708a1 0x8045e98257149e 0x2bca231c1630476))))) (q (q (q (q (w 0xa521dbc3a3076e 0x2b442c6859508c6 0x2f5c13c890888c7 0x2b441c0846316d2) (w 0x1aea231c6f109da 0x1d661748c4b0b66 0x76a1dfc59d077d 0xdbc52b86a902ee)) (q (w 0x1d6423183350e12 0xf437286f1076e 0xe8c1d483ad0066 0x26e4367897907c2) (w 0xc0038ad10ca2 0x554339808d01ae 0xda45d5829286df 0x14447e43a395a2))) (q (q (w 0x19cc1d183b78d52 0xda4149816302aa 0x102407b43a395a2 0xf861d680d7007e) (w 0x6bc35480510391 0x1bc41f08409831e 0x58c0aa86730746 0xe8e56883690526)) (q (w 0x1bc435486ab0ddd 0xf86276850109ee 0xe8c231c6510d9d 0x234001836907c2) (w 0xdbc08381010e3e 0x1bbc0bf83b68747 0x2b441498163071a 0x242c2e943b789da)))) (q (q (q (w 0x1bcc0e4855b02c6 0x1440cb81cb04a2 0x5fc0c144f789da 0xddc27b86a9034e) (w 0x1bc41db8c3506f6 0x1b3c0aa867315a2 0x20d21dbc0d71172 0xdec0da803f046e)) (q (w 0x165c14b44f7986a 0x8dc04a46518b1e 0x102401f83ab09ba 0x13dc14981630ca2) (w 0x2560aa867315a2 0x1bcc35489ad1869 0x25427d850107c2 0x41c1d183b7075a))) (q (q (w 0x2b441b7871f0202 0x1faa04ac08d01ae 0x30d41658a1f188a 0x2d6211bc31b061e) (w 0x8dc149837f02c6 0x16c01886a90a02 0x1b9456881090082 0x35c0828c3086df)) (q (w 0x13742e384528747 0x2ee21d5c837075a 0x63c13c81cb1136 0x8ec37283ab052a) (w 0x46c5e943ab8d52 0xfc1148b87076f 0xa3410081c7031e 0x1c35483ab02c6)))))) (q (q (q (q (q (w 0x60a100c23b075a 0xe8c36182010d56 0x1b941f0838306fe 0x26f41d6836f0172) (w 0x2f9a100c0d715a2 0xa440da823700b6 0xeb41b78201186a 0x6d606b8ad1137a)) (q (w 0x226c13c86c30529 0x71c02881630ce6 0x8ec568819714aa 0x27340c1405189da) (w 0x14435487330403 0x6d4378875906fe 0x1b9406b88b90d9e 0x2bd2028cad1137a))) (q (q (w 0x114a0dacad106e2 0x5dc164803d0b96 0x6d41c4820103e2 0x26f437280d700b6) (w 0x1aa20dac4c315a2 0xcd40da820194ae 0x1bbc0c28708836b 0x2b444de86e5071a)) (q (w 0x63c2e784dc8453 0xcd406b82a308a6 0x1bc41148837075a 0x6d60288ad1036a) (w 0xfc328810508a1 0xfe06b83ad09ba 0x1bbc082c17f0d51 0x8020bfc38d14ae)))) (q (q (q (w 0xfc378817f034e 0x1dcc11a8233044e 0x1b940288335036a 0xc2318ad1137a) (w 0x1c2201fc08d012a 0x254028803f0636 0x121c518403f811a 0xfc0ac84570222)) (q (w 0xfe568808d01ae 0x1ac424b841d0cd1 0x1502028c13302aa 0x2cc55986e70f56) (w 0x1ae402b80610012 0x23656882cb10c6 0x12441cb80d31129 0x25620d87bd0012))) (q (q (w 0x5fe10b82190545 0x22ec0dac2cb0d49 0x15c03080950c52 0x7dc02083550132) (w 0x22ec09e86288133 0x6d60fb8355036a 0x6d43e48a21092d 0x144046817f0132)) (q (w 0x2f7400384ca811b 0x2a14580818f09ae 0x61410581c90a3e 0x172c2e4816301f2) (w 0xdfc14984cf0e12 0xc7444182cb0ca2 0x2b44028808d0172 0x1aa402085ad091e))))) (q (q (q (q (w 0x17cc22740518476 0x1164586813301e6 0x14601f8051011b 0x58c05987ab15a5) (w 0x2b443d588248133 0x3cc04c800881e7 0x2663548041039a 0xcc06b88950925)) (q (w 0x2e418e8ad281e7 0x15c51080f281f3 0x7340b180f90132 0xfc02880410d52) (w 0x20a42cf899880a3 0x2204cc4df0cb6 0x9ec14c40f39412 0x117c004859f0166))) (q (q (w 0x264034805d01e6 0x11ba04cc6a915a2 0x264c2e18297061e 0x167c06980b304f6) (w 0x174079845f0012 0x26400b8ad108b2 0x1de41c807681e7 0x196c41484ad105e)) (q (w 0x1ae404c801701e6 0x1aa402884df09fa 0x140415e86cc80a3 0x4f434c409989fa) (w 0x5c03080f90cda 0x1dc04a86d481e7 0x1aa402086cd01e6 0xe3436840779122)))) (q (q (q (w 0x107444a8490812b 0xcc4f186cd0cda 0x1dc06b80570062 0xfc028808d15a2) (w 0x15e18d834880a3 0x1ae425a8bb3092d 0x1dc02b88fa80ef 0x117c511813302aa)) (q (w 0xfc05d84590472 0x288c09985f315a2 0x2363b3803f08b2 0x30fc26f850900ed) (w 0x8e4511813302aa 0x35c04680090176 0x14422c8ad101a6 0x17cc2264077807e))) (q (q (w 0x2ec059808d8e7a 0x1dc3b8810f1442 0xfc56884590eca 0x104419e407780a2) (w 0x7fc3588c11071a 0x11f424885af07b2 0x3ce01f80770b66 0x88a09ec0d70b6d)) (q (w 0xfdc5ec81e70482 0x194c31b862507f2 0x42fe85af0922 0x292c1c784110be2) (w 0x16cc18482f5071a 0xd54010813d0d32 0x4f4366803f0172 0x1ba204cc0991542)))))))))) (q (q (q (q (q (q (w 0x114c1cb83ad0c62 0x3345cd8c1a827b 0x4f41c780010c12 0x7fc070802101ae) (w 0x62d785b30012 0x196c3c18ae11051 0x2642d785210002 0x1aa407980b30176)) (q (w 0x14845df400180ee 0x62456982e90b6a 0xe3416586b50b3e 0x34c06b86b10012) (w 0x19e2010cad10212 0x83428d40998f92 0x9a41498935030a 0x26447d85e30636))) (q (q (w 0x124c24b847d081e 0x2b44010813302aa 0xfc02880770002 0x15c08089f68003) (w 0x2d6c38487191406 0xefc3b488a7112e 0x31c2ef8ae70b42 0x435d859d1896)) (q (w 0x601f848f15a2 0xb9c08480ad1731 0x1ccc0e982790b52 0x23040bb870906fe) (w 0x2e418e814b01f2 0x28742ec402195a2 0x242c2238c3506f2 0x19c50388c10e12)))) (q (q (q (w 0x35c004805702fa 0x14655d8ad101a6 0x114c2af8563075d 0x11f440640778bb2) (w 0x1dc232811c815b 0xc3c61a836b015a 0x1de58680091326 0x5dc0e9870906fd)) (q (w 0x19c03680770526 0x2b44028810900b6 0x46a028cabb0042 0xeb42b240778916) (w 0x1dc2ec84530752 0x95c13c85a905ce 0x114a063c37f0e66 0xdc40bb81db007a))) (q (q (w 0x69a079c7090b96 0x31c61a829106f2 0x2406b805b01e6 0x2aec02880bb0166) (w 0x125a010c02115a2 0x31e09980518132 0x2b4c046c0ef0119 0x1c241b4817700ae)) (q (w 0x31c22c8b170266 0x3ce568802102aa 0x2c5c09980bb0119 0x1852046c45915a2) (w 0x242c61a837b06ee 0x35c004817d1182 0x1cc079808d12fa 0x840aa80c7162e))))) (q (q (q (q (w 0x1cf41e1402195a2 0x1cc28a81a102fa 0x2365688b1708b2 0x20e45a680ad11f5) (w 0x31e0108177015b 0x31541498101145d 0x124c23e88cf06d2 0x76c28582cb0266)) (q (w 0x224456880c70342 0xfc000802104de 0xd1c2d48720818f 0x26e44c3811d075e) (w 0xb2c5a68107182e 0x16c00480d31326 0x8404685e3018e 0x2b2046c001007e))) (q (q (w 0x4010808d00ae 0x2cc5f14001807e 0xfe06c8a3a8043 0x124a02bc73d08a1) (w 0x165414b408d88fe 0x2acc35a40ad8b1a 0x7c441d8380818f 0x288435940f38e12)) (q (w 0x179455d881a81f3 0x16e02d86a88203 0x1f3405483ff012d 0x1840aa81eb04ce) (w 0x25c199837e8237 0x27c05483ff186e 0x5fe2998586827b 0x161a0c2c1e10d51)))) (q (q (q (w 0x164c60f418987ba 0x16020d0c48d17d2 0x1d1c3ec41a787ba 0xb1453941b58ba6) (w 0x74e06c89828393 0x39c07680cb0039 0x78629a83d2803b 0x2ca2100c2690425)) (q (w 0x115c4fe42238bc6 0xacc0d287c4844f 0x27a114c2bf04ee 0x8bc004807f00c2) (w 0x204c15980d501a2 0x1f143aa885b0452 0x3561608277064e 0xe34358845917d9))) (q (q (w 0x35414b859f0d6a 0x2e433482c104ee 0x4fc0a389d10d2a 0x10dc62440d58266) (w 0x4b423285d88453 0x2a7c2b283d30cc6 0x284135842d086e 0xd4018808310c2)) (q (w 0x11043c283d28467 0x2afc221423792ea 0x8e60f683270106 0x4cc35980d91059) (w 0x19fc06a806d0582 0x19c06c810884f3 0x42616081330176 0x43439f845701f1)))))) (q (q (q (q (q (w 0x240688a6f0166 0x14ec16081330212 0x276207cc67f04f2 0x28ec55481bb007a) (w 0x19fc06a86b301b2 0x4dc34a403d81f2 0x10442540f9807a 0x93c3ee81cb0d62)) (q (w 0x4262eb85e10d72 0x120c244822907a5 0x8bc11884ef0212 0x63c0dd895f06a2) (w 0x4c2084c6b70d52 0x1e4452413192a2 0x20c19380a112a2 0x1e42028a2680f3))) (q (q (w 0x11c41e9842d0e22 0xc9c041813108d6 0x42415d8755069e 0x3e408c80e10266) (w 0x1ad203cc03d04ee 0x1ac428e838d0976 0x1643a4820704d6 0x10b4048808f014a)) (q (w 0x11c460783d30252 0x20c193800708d6 0xcc01b80a0811f 0x2d044c58b87093e) (w 0x4b45c1811f0afe 0xd3c1938083011e 0x29a019c0070eaa 0x175424f823704e6)))) (q (q (q (w 0x1e7c2438a2f170e 0xd40d887c50466 0xcc15d803b0062 0xd5413b811900f2) (w 0xc607c803d0266 0x6ac14e80b50011 0x29bc15b885b0e7e 0x9dc07c8031057e)) (q (w 0xc601e81450d66 0x176424f840b11b9 0xc544b885a7138e 0x15fc095870f0f8a) (w 0x2f424380550952 0x12fc35a403380fe 0x1ac400b858d071a 0x103405088e7148e))) (q (q (w 0x1d5424380930ac6 0x102c1398012802f 0x1e7c09485d90e0a 0x25d42a280170f8a) (w 0xcc2358a9f1466 0x8e44648b0b0eaa 0x37400480bd00fe 0x1acc08c848701b6)) (q (w 0x4cc01e81450062 0xf409b869506aa 0x1a5409b867e802f 0x209424e8b788063) (w 0x256c3e285e1111a 0x299c03d827707e6 0x16a42ec403380fe 0x4a454f8c0f0aba))))) (q (q (q (w 0xf4a01ac07f00aa 0x17642d38603074e 0xab401a87c50abe 0x232411c87550066) (w 0x19fc0048119017a 0x121c06d80dd0062 0x5c099835501b2 0xd64e886b28067)) (q (w 0x1a52019c03301b2 0xf63598037827e 0x15653b8b710d15 0x1ad41c68c270d61) (w 0xe3462886b080f3 0x464243807b0d6a 0x23e01a867f002e 0xcc4048c4e90d65))) (q (q (w 0x11843ed847707ba 0x1f043a4870717ba 0xf43a980b915da 0x2aa451d89c30266) (w 0x260c0f682c10e06 0xf600b8033011e 0xf416084570219 0x2a840998033011e)) (q (w 0x5c04782c10d02 0x514339403384ee 0x51c345403d8cca 0x16744c0408f8282) (w 0x8343dd40b58656 0x2a543aa88510e4e 0x7cc59d0bba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12953264180),(9,7674638256168252850309),(11,1035928523971657761),(12,81923415318662),(13,66498963705999737574629509),(14,21762694075073012154105860),(16,9002857885865545457716),(18,30831297996714905113403396),(19,54980682244105),(20,4161200135),(21,57181517045767),(22,21460573363691889757585447),(24,85772108046369),(25,100609676443681),(26,123155503390753),(27,85768417058849),(29,896320791733747847),(30,8264825971334438985744),(31,100617059246132),(34,218257957265417),(37,122059281064089),(38,79167588868105),(40,1080973871396167712),(42,1008892088639037473),(43,972888030498144388),(45,84121834545192),(59,122606016749714),(60,15504015585),(61,127008962437172),(62,85772108734517),(70,53331549061152),(71,1008889883777048593),(72,123154966519841),(74,125356539977782),(76,1080973871396167761),(77,828762947891282052),(78,4132561619849797025836),(86,1130506872912248884),(89,84122639949876),(90,139103321694260),(92,86321931657268),(93,84122639835188),(94,86321663090740),(95,1548341),(96,495452590638030889),(97,684629066775560245),(98,65288783381670813104136245),(99,8412544041315241697332),(103,29688357502980),(106,8486326485968878993441),(113,1026874044844417049),(117,436889297707253777),(121,77380476696671216616276140),(123,122059079557273),(124,1139534413132390452),(125,122059079753881),(128,8486515689937706418228),(130,125905154768936),(133,905311496300560519),(138,9224371956933029240979),(139,139103322210505),(140,79169199546393),(141,58337054058985828161470597),(145,125354526711832),(147,534850851397385166723711402130),(151,4169459613798484222000),(152,66497856775238580838645812),(157,292768063391244305),(158,343036697214103452595040042334695627735093),(183,6778429445),(187,95119098552372),(190,92919806599220),(191,77380144857962414540718253),(193,125359358738505),(194,8560118003803140194344),(196,77380144857966263704068272),(198,1026913085091250229),(201,3800290512154562715652),(202,139103321989175),(207,1139543212245458996),(208,1085495069048955073),(209,10847144912193109417993),(211,77380144857966264442396877),(217,860288146155643045),(218,633900866870243242868195467296),(224,2398355985748178935849),(225,76473561025074554004021396),(228,869299193969426585),(233,100616857919540),(240,1139543212782469326),(242,8560118009300698333224),(243,174826644299830),(244,175375997321260),(247,75566719199019677915766967),(250,35737685041184),(251,8389009453),(252,76171551048213166906933438),(256,72846488364282292471103628),(258,7969898764533436194868),(260,4612122910476558893088),(263,1013416031312281672),(264,130302598029444),(269,468430989786751023),(271,7449534511),(272,508950742049349673),(273,8892199941621991964832),(274,9261337509272361509036),(275,123708951240857),(291,1783487578738401321),(292,562985690569318417),(293,340322248263816458185892908593298056478742),(298,53332689911840),(302,8855450571411964747933),(303,8892199942722308997295),(314,999856298793558054),(315,12282388532),(317,12013690932),(320,1139544861311459475),(321,497709930947399875603196969013),(325,123160135065756),(327,328798509677649945),(329,846777896022474804),(330,9002857885867223318580),(331,9002857885867223187508),(333,9002857882567748780084),(334,828757449729155124),(343,999907981209788583),(344,9224444015625169723559),(350,869295340913229876),(351,101717107875892),(352,101717107744820),(358,101716168220724),(359,633893310382750239453092511772),(360,864792845495894069),(361,864792845495762997),(362,833265997897203765),(364,8389435429),(367,105562780213273),(368,999918977735532694),(370,140752388055195),(382,292758717542432797),(389,1139543211641372724),(390,37478951172067865758367772),(392,1751935993403334700),(393,4362559541),(395,139100906020916),(396,139100905914525),(397,106115557072948),(398,106115556941876),(399,8855513638850856026253),(401,9335151485721333129389),(404,139100905906228),(405,139100905775156),(406,76473265746556739388678289),(407,7084410015748688412725),(414,4132561619851139448876),(415,288265014660677676),(416,62871559080369843699064974),(417,283758665985802284),(418,633901773896676373164203671724),(435,1139516820946346144),(441,1126030763626078369),(442,5192893603971444587754761239969844),(451,2064573),(458,450401749010792452),(460,62129319829577),(461,4058752127207096115207),(462,906270640343736057006167490606),(474,3837287599036799721510),(475,539800194735999713831216709778),(478,77380144830927622167339181),(479,139101979811892),(485,27381055564),(491,44535455678489),(499,5192853989889966067631084611747868),(500,9335083938325132976273),(502,468430992605569056),(504,508966138500735024),(506,463926292258414633),(515,131406136729750),(517,16040190086),(523,53331481927712),(529,101553901355192311743774736),(530,127558450012361),(531,132505782591689),(535,123709689569481),(536,633901773896662850269217366173),(557,8892362091551219982469),(563,9039904516195933970589),(564,76473560930496214258229300),(575,6375981132),(576,123709756735638),(578,9335137994714264338469),(588,364834454663184428),(589,563012082606809141),(593,68010268698602296885616785),(594,5192853998655858959553049280380956),(597,37781182613461273590161412),(605,129757943210148),(608,1071984270166614182),(614,109960826716185),(616,1080969473349263401),(617,9445813951708402213014),(624,4612194981816908029993),(625,15436906601),(626,126459138875433),(628,79171347292193),(633,4612194980715517452305),(634,4169419059958408093734),(639,4169459609948582707241),(647,9003096601389707141321),(660,68726255222829),(662,37480722248663321169739820),(664,1008911879311859729),(675,75564873997626272056475696),(679,132506252288157),(680,4095636594410358423596),(682,132506655170767),(683,125357748584472),(688,77380144799411771899355281),(693,106113677893648),(701,900803498021822473),(702,1126032410947338415),(706,72846562326921515114274992),(718,16980549684),(719,16443547700),(722,1031427681042202664),(725,77380587593330433837236276),(731,106115154231348),(734,470469809547786666125860405296),(735,1153060608667254972),(742,1139536614907429021),(756,1139543211641413805),(757,702645113142550552),(758,9445602261633181294644),(761,14966071328),(762,13195683086340),(763,26642268164),(764,633898146381118055256826503321),(765,213858904293420),(766,27179139076),(767,3318039),(768,1787959290313760772),(770,1139532215585702045),(771,436884902143983641),(773,1153060608666992819),(775,309519165997400627436425879556),(776,72544072468961695472549913),(777,3350821),(779,139103053660317),(780,3285287),(781,279805884713302023485532454916),(782,508942496047636512),(783,26105987148),(784,217707194990636),(785,15301681193),(786,222105241501740),(787,224854020571180),(789,57181517258799),(790,15301845105),(791,1139534415614517254),(793,3187007),(796,9445872498503692214324),(797,869295345343078550),(798,4612194985113899565060),(799,563011530904739884),(800,3252551),(801,3219821),(802,9297861653860683423776),(803,26575749196),(804,3318097),(805,8523265057949247438998),(806,6778429481),(807,131956697178221),(808,1022420481855356980),(810,109953914445846),(811,55531847024665),(815,8892375602351109120136),(816,1022421581367271574),(817,15101321420),(821,1031448573240516660),(833,5608368697541545656344),(843,15101116439),(862,833201119059836952),(863,4169292961916815351814),(864,8389140509),(866,633901773564580930585797074976),(867,139104395993309),(868,127558717644837),(900,12953575596),(901,139104060448925),(902,76473450412161358250614934),(905,833201118925619224),(906,1139544861647274177),(907,1819489987478298665),(908,9335079428127294914612),(909,1013428677173059737),(910,508967237945262128),(911,119307280056392),(913,127008962584742),(914,127007083389081),(915,1153060609204256956),(916,123708548259975),(917,626463553899457148871869874316),(918,1139544861244620988),(919,139102114029751),(920,106113677860892),(922,68726725025845),(923,1751930493294796804),(924,351322556269445164),(925,1139511871331786804),(926,110514274451588),(928,8892312547007516950664),(929,9445872513899069415476),(930,1153045214162182304),(932,105015844151461),(933,9445872508951267483836),(934,9445872508949925167261),(935,1080989265095893016),(936,6789226069126456328324),(938,12819292332),(939,8412399913481976782872),(942,88520954478620),(943,1153060607593250925),(944,139103322202266),(945,140754468741321),(947,10268893316),(949,68727060865084),(950,7416311777694326096017),(951,53198639728292136364343429),(954,508942496047505425),(955,65288783381671362859958405),(956,140754468847838),(957,123709018349721),(958,31435871690582098778046468),(959,261234070107766788),(960,139100905914420),(963,1099002566174687404),(965,3837377660034230853670),(966,7121271975400315388054),(967,563012082808430628),(968,1139544861311721650),(969,77380144655275690619568285),(970,125357748912192),(971,8855464076159572877366),(972,62128917127200),(973,1085495069048840375),(974,9445818464106941382829),(975,16845750444),(976,562985691106377760),(977,68727060406301),(978,1035953268822188056),(979,1941629),(980,633901471333153050184327233708),(981,1548413),(982,8855464086055177527368),(983,77380144848955216427032752),(984,8389140533),(985,10133700633),(986,125357748830262),(987,1024077),(988,828762948696899734),(989,9002857885867558862900),(991,4169401049959085973529),(993,140754468790479),(994,103915527053364),(995,73753035317191154129543332),(997,8117414155484079988869),(998,7121222419309793493125),(999,16913301617),(1000,247720521641435143),(1001,77380587593335932133900477),(1002,39881383643390443131807643919503704200),(1003,8389533797),(1004,9445818464106941358256),(1005,13825794191),(1006,4169292949822187552793),(1007,3837251556495415623705),(1008,307027567890899491850291560476),(1009,55531847000089),(1010,77378373727299014924402704),(1011,59380540940324),(1012,9445818439364641030196),(1014,8892375605649107067056),(1015,127008694272207),(1016,127008694296777),(1017,118760544854163),(1019,137454054547639),(1020,5192923328738667914020240177209492),(1021,106115557081245),(1023,77379554490089513793355921),(1024,7342632904283420532788),(1025,3837138962656239214599),(1026,5192920855881346659210373745016988),(1027,1044962122512392367),(1028,905324692453458073),(1029,1085473625417711668),(1031,9445818456959042052256),(1032,9445867996554339098780),(1034,7416419867934143488136),(1035,4827785482275393497908434744713224),(1036,7969822190145161576581),(1038,9445836474106733330632),(1039,999881587628498982),(1040,77378373745326616365760657),(1041,869295895434641574),(1042,846777894210412596),(1043,9224412490427241128086),(1044,126457259827241),(1048,18777576772944821565163925595765407783),(1049,1031386441974095889),(1051,1022420481855488052),(1054,77380144857962415681773744),(1055,40135865606151),(1056,77378373727299015125934102),(1057,1085489568940482612),(1058,508966136420106257),(1059,633901470742785173434148708505),(1060,9445818460806728720560),(1063,1076461478293684399),(1064,9445872480361213517876),(1065,72542264440274665255387161),(1066,15101264022),(1067,137453853196399),(1068,1080943079768596521),(1069,828762948294066228),(1070,9445872498503692271798),(1071,132507124637873),(1074,85772108734599),(1075,68008017894027495310082076),(1076,140753461821619),(1077,8265141254103606952086),(1078,9445818459157327061168),(1079,9297978754048064987190),(1080,1153054010657718444),(1081,9298059818841827450941),(1082,138004548853924),(1083,138553767559292),(1084,1026926276546273344),(1085,131956832239721),(1086,1085491220020134095),(1087,9445872489157440684189),(1088,55529364168745),(1089,9445602261634255134873),(1090,288265014862004268),(1091,508960089106292761),(1092,7047444454062500708488),(1093,9002857885867223064628),(1095,62128917159968),(1097,1135039613288546406),(1098,13288783967),(1099,140754468716734),(1100,12953575478),(1101,106115355779217),(1103,283757015711555592),(1104,495453140528062505),(1105,539803519761609985081052635269),(1108,1139543209829457972),(1109,139104395567156),(1110,9445872513900344877244),(1111,77380292440922754368864457),(1112,62871559003799854209179781),(1113,1638501),(1114,139103120662718),(1115,8389140539),(1117,8389091357),(1118,19662946308),(1119,1139544861982597308),(1121,6715173350761017294900),(1122,22542136057873),(1123,1139543212447031489),(1125,139104396099806),(1126,139104395968702),(1128,702640711069343769),(1129,4169428067157797052452),(1130,12282159236),(1131,22542136057861),(1132,55530571743236),(1133,515045322516465967765447049350),(1135,127008492822678),(1136,604184865318429934631098302600),(1137,1008928375744692374),(1138,8892199942722308931744),(1139,130857119236286),(1140,33853944789819433645621292),(1141,141295566585920),(1142,1085494518689046718),(1143,1071984270166999241),(1144,132506655146185),(1145,360328107062009881),(1146,40134926139417),(1147,328789163828887559),(1148,76473561164703735578198173),(1149,132506050896044),(1151,9445818460256838688944),(1152,1085494517548261569),(1153,122060287426631),(1154,1099010815733571789),(1155,56629211357231),(1156,132504104681649),(1157,1130504672546816052),(1158,14899396679),(1159,14898749463),(1160,119860459282631),(1161,1040453573203402902),(1162,140754468667599),(1163,1035951624051818649),(1164,999917878022430855),(1165,869299193969147956),(1166,468430990457823264),(1167,57181517307911),(1168,31131979925112522782482436),(1170,14698610886),(1171,1076486768202145926),(1172,1076488417469587590),(1173,436900845800595473),(1174,53332622712861),(1175,9445872513900143747292),(1176,7969862735186661417108),(1177,132506654875825),(1178,9445818464105330507901),(1179,9445818460806795747517),(1180,123709957791897),(1181,139104194404542),(1182,508960090515644448),(1183,118760544854169),(1184,62128916733969),(1185,9002839870917078843444),(1186,9445602263833815384224),(1187,842274297670369446),(1188,14966595681),(1189,30239321432071),(1190,8892375604550803234868),(1191,86321931657350),(1192,86321663098932),(1193,72239811696543703319511174),(1194,72544367756486159990448306),(1195,563012080190595089),(1196,3689700135648576765992),(1197,9445732866023918813356),(1198,8560194582587112169504),(1200,77380144848956865694474416),(1201,8449437545957482864692),(1202,68723839180832),(1203,1153045214162133152),(1204,9445818456959444811977),(1205,139104396026076),(1206,7969862735186661417095),(1207,1153058959735447774),(1209,1013430876330598560),(1210,132506252337342),(1211,4362510365),(1213,1139540462862344349),(1215,139103590424767),(1218,62871743399174749788635270),(1219,14497210518),(1220,20605326119329653072569700807524859948),(1221,14899937415),(1222,68010268680581851062206621),(1223,1135033563357347945),(1224,139103321989273),(1225,84672664199220),(1226,1153045214430691536),(1227,9445858998153123594415),(1229,123709554860179),(1230,123709823869082),(1231,1139544861982818492),(1232,1040450275138674841),(1233,1085498367583789222),(1234,68727060570157),(1235,4169459613797343305769),(1237,72845344589573134576918664),(1239,1153060607592603709),(1240,129757943210021),(1241,1049465172316979241),(1242,436884902144081949),(1243,8486502191784751857798),(1244,14698610838),(1245,1085494518890438832),(1247,42041906573280111658965842854001745953),(1248,869295344537772182),(1250,9445872506202152755387),(1251,126458535805128),(1252,8449437548706731819060),(1253,106115288719412),(1255,139104194666718),(1256,83569393803297),(1257,131956832010345),(1258,9445872503451293245597),(1259,1153060609204142300),(1261,1135039062928752745),(1262,68723503636517),(1263,131957436235919),(1264,8389042221),(1265,828762947891413044),(1266,55617340012327121138876448),(1267,562985691710201881),(1268,35736074264598),(1269,132506655170761),(1270,16108011625),(1271,1819489987679658030),(1272,139104396042430),(1273,62128917061649),(1274,130857387729097),(1275,122060287451268),(1276,9445602264933594439713),(1277,139104395731133),(1279,114905475432480),(1280,139104194404535),(1281,348491185633614272747026863485177120096416),(1282,436884902009765913),(1284,127007083143315),(1285,132506251894929),(1286,1139543210634780829),(1287,56631627399206),(1288,60480052568102),(1289,139104597328050),(1290,106115288473640),(1291,139103322218702),(1292,14315123789751604518916),(1296,85771571437601),(1298,132506655138011),(1299,15101116566),(1300,77380144799411770892746909),(1301,1013415480079679516),(1302,8389140525),(1306,122060287697043),(1307,77380587593332633129058480),(1308,85771570847766),(1309,824254949345116212),(1310,8191327234217752035463),(1311,1085494518890438849),(1312,76471273209926263048142876),(1314,15436677225),(1315,1126030763625996460),(1316,17181819099),(1317,5235089414),(1318,16107765865),(1320,132506655170726),(1321,828762948696850585),(1322,463901001410486280),(1323,56629010030633),(1324,7969822190145161552008),(1325,31434395815932269334568977),(1326,55616491367525793297137797),(1327,7969822202790015082632),(1328,707149264137011332),(1329,65289410746610254452277393),(1330,53330005172249),(1332,57181383139373),(1333,1103486374659940518),(1334,8560226109437932413073),(1336,2109620681105968176554161054457860),(1338,328789163828871193),(1339,702645111263600673),(1340,1035941177416278183),(1341,4169464116846946369580),(1342,67103352491011850828587033),(1343,126457260597391),(1344,2140070034721820958724),(1345,508942496182009897),(1347,563012080190865453),(1348,508960089106292765),(1350,57181517373487),(1351,508963938873499696),(1352,508942496181723153),(1353,57177826205701),(1354,16980385982),(1355,132506654851196),(1356,132506654310463),(1357,1783494176277905440),(1358,1013431426824650909),(1359,123709890871453),(1360,84122639843380),(1361,1099005318040985764),(1362,9334872209209396985884),(1363,106113677393948),(1364,824250001542791220),(1365,8389042205),(1366,1139544860908855453),(1367,53331683188761),(1368,7121267469051774681140),(1370,88521223381056),(1371,68726725025851),(1372,9445872510600937742558),(1374,1085491219885859020),(1376,72845971855428429407485976),(1377,5608481308422950846488),(1378,123705863905296),(1379,35737685041193),(1380,132506655170695),(1381,8486502186286790926483),(1382,77380587377136757713928349),(1383,3557105669),(1386,139103120662711),(1387,9335079444064575684662),(1388,33249297426072284300648452),(1389,1153058958460068023),(1390,77379443278135985015545897),(1391,1139537714419056815),(1392,1085497268072390708),(1393,4169450606598088564777),(1395,139102986444852),(1396,1085491219952541841),(1397,869283249036984348),(1398,6789185535630768283700),(1399,1819489987813892140),(1400,55011622525754514354896924),(1403,1085495068914458788),(1404,1153054010657661100),(1405,106115288604724),(1406,123705863938112),(1407,1044961022799028276),(1409,5608458778882961834008),(1410,88520953921552),(1412,1013398437112578076),(1415,77378373754327766762922036),(1416,141302344679536),(1417,4169432591649823121449),(1418,508942495712141344),(1420,8855509135252101005502),(1422,76473450290568017609179296),(1423,623994323909329200985427476613),(1424,140753931976926),(1425,53331213426705),(1426,58337681405931764137042065),(1429,12483657775),(1430,495453140528062511),(1431,508963939410173999),(1432,309519165997607807314681004073),(1433,77380144857964064479494320),(1435,139103724904655),(1436,1085495068914720932),(1437,633901773675225362940823044252),(1438,76473413563732298728677559),(1439,72846340947958439605567645),(1441,1044962114592628775),(1442,1035927981732978822),(1443,797199263834374224),(1444,288265014861987879),(1445,77380144830927622167199917),(1447,1139542662556950729),(1448,4169459613798484017169),(1449,10773348934746800193540),(1450,1085491219885859022),(1451,3837359656632313847816),(1453,1139548160047956161),(1454,1867849),(1455,53329065615377),(1456,2292169807873454138417041912438821),(1457,8818399452329718177942),(1458,73753035317168061633691700),(1459,139103724642493),(1460,5192915901098505925667241630073016),(1461,1153060608063275196),(1462,77380587633871626173907101),(1463,1139543209560957085),(1465,9335151509363181977757),(1466,436884902009765917),(1467,9445872508401847091374),(1469,9445872513899338244253),(1470,127008492945609),(1471,68010120926460533521105029),(1472,68723033874473),(1473,122608030015634),(1475,14698463382),(1476,1085493418036633764),(1477,819738705199800454),(1478,139104396026081),(1479,40134322102289),(1480,40136536694801),(1481,127008694321353),(1482,981903479714422934),(1483,126459139653737),(1486,68009604530228557247610932),(1487,15101264007),(1488,12819341489),(1489,75566055071188231870718099),(1490,9445872508949925126301),(1491,103910627254313),(1492,56628540153878),(1494,8486403073003550941265),(1495,8523219974115425591321),(1496,7084369465202650300469),(1498,105565935550637),(1499,3837386668332325994500),(1501,5756068777312087449624),(1502,9445746397715736666272),(1504,138004750196908),(1505,97311141625888),(1506,292768064196550681),(1507,1080990364607520792),(1508,1035953271506542656),(1509,1080990364875956252),(1510,1080990367291875392),(1511,1080995317645107374),(1512,15101141190),(1514,8560329692228892278934),(1515,5192915901399372249449101197197466),(1516,1639371844329701420),(1517,1139542662556950734),(1519,68010268689586851159474333),(1520,77380144848943670346965168),(1522,1153060607929049304),(1524,127558852821199),(1525,9003074083391570026548),(1527,42886054019097),(1528,16980385855),(1529,9261364535817794076873),(1530,14966964428),(1531,1827020),(1532,1044962121103253657),(1533,562985691710398512),(1534,15100747923),(1535,16980492513),(1536,73751042816591677388529716),(1537,139104396026044),(1538,40134926082070),(1539,1867976),(1540,123709756735623),(1541,7637744768020833730696),(1542,4612194960923569856553),(1543,121508518387858),(1544,62128917299273),(1545,8892375605650248040624),(1546,6510190624),(1548,8191259678574074052753),(1550,123709756547255),(1551,1126032413497737409),(1553,139103590539457),(1554,999917871914877031),(1555,15503990985),(1556,110511187443849),(1557,106115154108468),(1558,16980517071),(1559,8892393620597372362928),(1561,101167352037523),(1562,106115557081140),(1564,1013422626637553797),(1565,224306748072012),(1566,8781650082668976988326),(1568,15101264070),(1569,29139205824517),(1571,16846012620),(1573,139101174472756),(1574,6789122479188067098759),(1575,140752388317374),(1577,140753596367067),(1578,1035932929870848134),(1579,14646962521644095184919),(1580,4132561619850736533508),(1581,5792966771809792360501),(1582,1153054010858987692),(1583,122059079737491)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c0218049019d 0xa7c354804981da 0xafc23441098066 0x9dc35d859d0212) (w 0x1c9c24581e08213 0x30b43aa85db119a 0x1d2a08fc59d1156 0x1684456412b8bce)) (q (w 0x11401580e8825b 0xe641c586471496 0xe344c4414189f6 0xbac54783f70486) (w 0x12540fa828708fe 0x6c627d841b028a 0x1caa0f0caaf0d09 0xa45254229879e))) (q (q (w 0x8ce2f08994845f 0x19fa11bc5150d51 0x23c01e42398002 0x23e2468b7c807b) (w 0x1c6a135c45512cd 0xd3412f427388ae 0x9e61a6857c84bf 0x2d6a146c0011581)) (q (w 0x9dc55842918b42 0xab616088008533 0x3172102c4590409 0x11644d042c98bc2) (w 0xbd62758b128597 0x46a187c59f16c9 0x1164531411b8006 0xc9e3848c4e862b)))) (q (q (q (w 0x16aa198c5db0fa5 0x316c05c43338bba 0x98613086a88693 0x1aa2131c2630d51) (w 0x5e4354426584ca 0x5de0bb86a882f3 0x1aa212bc2570d51 0x9bc354426d84da)) (q (w 0xdae28886a884df 0x1aa21b7c5070d51 0x142c35443718a26 0xde628686a886ef) (w 0x1aa2161c2c30d51 0x9c4354437b95f6 0x96e12d86a884e3 0x1aa212cc2590d51))) (q (q (w 0x1b435441d783ae 0x1c603886a880db 0x1aa2039c0730d51 0x18c354406780ce) (w 0x17e02f86a880c7 0x1aa20bec17d0d51 0xafc35442c7858e 0x7460e886a8857f)) (q (w 0x1aa20ecc1d90d51 0x69435441d583aa 0x6a60d486a8834b 0x1aa20d7c1af0d51) (w 0x5ec35441ad835a 0x6060c086a882f7 0x1aa2035c06b0d51 0x6ac35441cf839e))))) (q (q (q (q (w 0xb3616686a88357 0x1aa20eec1dd0d51 0x78c35441db83b6 0x77e0ef86a883c7) (w 0x6ea0dcc1bf0371 0x6fc0c541bb837e 0x6360df818c8317 0x147a16bc1bf05ad)) (q (w 0x6fc28c4383837e 0xb560df82d48747 0x12f20dfc1bf05a1 0xea62cf82d1820a) (w 0x221d5c1ad09b1 0x3fc0f243cf8356 0xd2c2fc40fd81fa 0xf6643482b281ff))) (q (q (w 0xa221f0c22d0371 0x6943fd43f38966 0x125c1f7820887f3 0x26a1ffc4930413) (w 0x3b204dc2c700ce 0x2f5415d403d807a 0xaac0bc8184880b 0xaae0358bd50eaa)) (q (w 0x209a204c2c714a5 0x10364e0863b0b2a 0x135426e81b906ed 0x10764b785530b26) (w 0x16542c680bd1801 0x168c1928b6c885b 0x110e1bd8380886f 0x96e132825b03e1)))) (q (q (q (w 0xa1c4f785ff0199 0x33615182a5033a 0x67603982370789 0x19c02d81d10ea1) (w 0x176c5d241d1858e 0x6b4161882288a3 0x175c5e085d488bf 0x20644b68a6088c7)) (q (w 0x364162814b1262 0x6ac06e82b888cb 0x11be06482a488d3 0x30cc15a83510375) (w 0x1740048a0904fe 0x364087806900e6 0x4cc3b6809080bb 0x6b4204447781b2))) (q (q (w 0x12264dc8b948907 0xe961d281af09b5 0x12562198237078d 0x1cc244811102c2) (w 0x127613881e48913 0xa4c05d80ef00ad 0x2aac37a40218042 0x246a077c0010d3e)) (q (w 0x9c4048449f8696 0x12ce39e893e8953 0xa4a200c40114f1 0x253a25ac0bb02fa) (w 0x436086811100b6 0x132e0f28b450309 0xae415b81b303c5 0xae40d281f08367)))))) (q (q (q (q (q (w 0xade3dc875504fa 0x1e2a267c1051391 0x20408d44d589f2 0x136e13f863a8237) (w 0xa1a275c0110511 0x34426d44f785e6 0xbbc17f8a8089b7 0xacc5d081dc8a0f)) (q (w 0x1276031849c8a17 0xa221fdc3fb17c1 0xdd41594485890a 0xd2c4e582771856) (w 0x1e3401c81ba86eb 0x9bc4848269128e 0x6ee1a5838104be 0xc6c61a81a50531))) (q (q (w 0x1e041ee89968533 0x168429a812d0b72 0x119c4eb450d8b3a 0x119e245846d10ba) (w 0x2922288cc03095d 0x14343c083d30ab6 0x300c05f8513985a 0x11740698b868a2b)) (q (w 0x16fa28cc9c7075e 0x29241e985350662 0x146e616855306ee 0x11720ddc2c30375) (w 0xe242e7881d01ee 0x57c11140f78702 0x7540ec82010146 0x8dc49480f7142a)))) (q (q (q (w 0x9bc2c3858b0aa6 0x3de32686b48147 0xf741f280a3077e 0x14d4506812d0b7e) (w 0x9e404b89fb0a2a 0x75661686af0b42 0x7665d480e70d1d 0x4cc0ec864d0da1)) (q (w 0xb5405783890192 0x22c21f834100fa 0x1f6134818d0402 0x2be4dc83b9170d) (w 0x8040c6c1630511 0x8dc2c5843f0116 0x1184305851900fa 0x17a4134853708da))) (q (q (w 0x307c47d8adb1152 0x7541e9848b112e 0x1abc13c89fb012e 0x145461685a10012) (w 0x225c19a82a480fb 0x1a43a0408b8192 0x122c224844701be 0x2c72034c0050116)) (q (w 0x1dc5eb82e701ea 0x16844fd8a0d0c16 0xf4c3ca8535112e 0xcd444b848b01be) (w 0x146168069054a 0xf9405140698192 0x283445f85bf07ba 0x25c07b853513f6))))) (q (q (q (q (w 0x30b42d086af04f2 0x30b424583d30a2a 0x9bc0bc81de80ef 0x22e035823711f6) (w 0xb4c14481630995 0x22e11b806b0116 0x1bda04bc3af10d5 0x22c15181970c9a)) (q (w 0x225c19a8c55012e 0x1de28a8c2d00ee 0x19341bb825b1665 0x14344f88553069e) (w 0x16fc1bb81a68117 0x25e29a832f0c9a 0x11d43a68ba70a35 0x1b740458bb5012e))) (q (q (w 0x154c52489f1185a 0x6242df408b8a1a 0x14d404589fb1266 0x30b42a98a4907a6) (w 0x13141c686e8812f 0x3245c383970e7a 0x1c44c84e3054a 0x29242a480970006)) (q (w 0x1ad42458897066a 0x188410f8b2c812f 0x5b414382f10bee 0x1c22051c28902de) (w 0xbc1e040f582ee 0xc39e83d3170e 0x1e2bc8577000e 0xbe1a582c308d1)))) (q (q (q (w 0x5b611b85530749 0xa520b7ca4907a5 0x20742ca831b02ee 0x1564246837311f6) (w 0xf620c4c37b1016 0xa4a0d3c55b034a 0x7561bd844301ea 0x243f984011469)) (q (w 0x16c03381070136 0x41e1cd8a4a8137 0xd4c5da82dd0689 0x24bc2c984b683b3) (w 0x8061b5859b0a5e 0x87e36e819515ad 0x88e525802b1809 0xf7c4e2425b92b2))) (q (q (w 0x2f9425083d310ba 0x2a5422b89911272 0x9e624387c3142e 0x18e001806312a5) (w 0x30e08a80c30ff1 0xa1c181838d04b5 0xac525425b89da 0x88e27682228057)) (q (w 0x245c119887d16a9 0x9942c5423388ae 0x211a16ec36b0a66 0x41425d42e78856) (w 0x2e7c4db432f86d6 0x88c4ac4341890e 0xe3434d8a9f07d6 0x88e1438307060a))))))) (q (q (q (q (q (q (w 0xc1e22d87290011 0x115411b80730cbd 0x11ac4888bd086e7 0x1e7411243a588e2) (w 0x1d2112c5531826 0x9cc1e94015802a 0x56c2f6407598a6 0x7c40bd87c68773)) (q (w 0x16342d483d30abe 0x12b42ea8c4f0bae 0x111408d832687b3 0x1dec13989f707a6) (w 0x46e243822708ae 0x21d2193c15b161d 0x1d20c3c53f030e 0x54c5144075844e))) (q (q (w 0x89c48b83d287bf 0xf960bd8af6844f 0x10064ba8c470ba9 0x2aac3514445890e) (w 0x5fc4d944478dfe 0x5fe21585590b12 0x2b7415483970d2d 0x2af2154c487032e)) (q (w 0xddc13787ed0fb2 0x289a22dc553144a 0x154c20e84dd0072 0x1076243896f0b26) (w 0x10d4230c5390b0d 0x10741d383d308d3 0x14662f5869288db 0x2406e803b144d)))) (q (q (q (w 0x30bc4d981870077 0x2b2c2ca82c90a72 0xf4c21a84870fee 0x61e60e834b12ea) (w 0x255228dcb3907a5 0x1fdc2eb83a10b2a 0x121c1a58bd10586 0x6f41b681dc8a3b)) (q (w 0xef41068007088a 0x258451f848711f6 0x9bc2c4855b1092 0x3b2003c2370876) (w 0x2314336404d809a 0xc7c04f436d8d0a 0x277c38e823b014e 0x24424b431f8a92))) (q (q (w 0x123415843bd8132 0x29c3ed89df14fe 0xcb401b42b184c6 0x76c158840f092e) (w 0xadc2d083bd04c6 0x14f40bd86b30d5e 0xb1c06c82b703a2 0x7462f785170d5a)) (q (w 0x10242e5818f103d 0x36416385970cc2 0x14f40bd84b88563 0x9fc509432d8b36) (w 0x1116033800884ff 0xef4357405b80b6 0x302c3ed809e877b 0x98c0f281e30416))))) (q (q (q (q (w 0x60c372409f80da 0x27c19683bd0307 0x74416380d9056e 0x1ab42f789d30562) (w 0x5ec25f409f8d6e 0x17bc28b859b0a7a 0xac416380d9056e 0x5e41e741d193a6)) (q (w 0x98c02841b38366 0xadc13f81b303ca 0xe5c50786b480a3 0xad40c785cb08a6) (w 0xcb402885910812 0xac416380d9056e 0xcb40c185ef13a6 0x17bc4e982b103a2))) (q (q (w 0x4cc16380d9056e 0x1ab404f86b70136 0x26e0bb87ba80a3 0x36451d885b0f02) (w 0x250a04fc2cd0b3a 0xf3a059c0d10166 0x2cc4a18aa90176 0x6c435c40b3859a)) (q (w 0x16b433f86b1082e 0x17bc35986af13a2 0x3744f1405180a2 0x26a068c2bf0356) (w 0x26e2ce82bf0652 0x222c14b80ab0011 0xacc0d287810356 0x167404d82b70eaa)))) (q (q (q (w 0x144055c2bf04ee 0x1ae2028c5ef0d5a 0xf4a0d5c6b10f32 0x1b413180831816) (w 0x4cc01b809110fe 0x1abc0d581ed03d6 0x1ab416380d9056e 0x6c6359805118a6)) (q (w 0x1abc0e8c7b10d75 0xd120d8c1b10417 0x26e428809b0b4a 0x19c25a820303c9) (w 0x145c08e89930012 0x7b40bb859f15da 0x74c01f80d10166 0x314c35682cd01b2))) (q (q (w 0x6aa028c1b100a2 0x14435986af13a2 0x16842ce809a80a3 0xd640664067857e) (w 0xd6c2a3409b920e 0x26c14340b3866a 0x1abc07081ab0d6e 0x2ca028c6b300a2)) (q (w 0x2204dc41b0b42 0xcac39d8c4d096a 0xb3434a86690172 0x27cc3cc8133027e) (w 0x1742059c6b90d76 0x1b418f81051216 0x1a5433486b50172 0x4cc09f82cd0d6e)))))) (q (q (q (q (q (w 0x106c608849708fa 0x17bc35c8b23071a 0x14435880b30b5a 0x1e62028c6b30d5e) (w 0x14635c8051006a 0x1ac2059c3590b65 0x112a028c6af00a2 0x3362eb898b124e)) (q (w 0x1442028c0510d65 0x18e442e8599062e 0x176c28683d30916 0x1684616859d013e) (w 0x9c403681e4813f 0x1b44336836b020a 0x185c4b587b4823b 0x17cc46641ab8d32))) (q (q (w 0x124c53c88948363 0xd84174860b0812 0xadc29b81b1066a 0x30b42ed82c701b2) (w 0x6ae4bb8c2d0356 0x1aec0f6c2fb07fd 0x1a820d5c1ab0407 0xfc2d2817715da)) (q (w 0xe34166811d03a6 0xba418086b11646 0x27c35d84930412 0x47201fc0510356) (w 0x1814386411d871a 0x36415b803708a2 0x6ae61686ad058e 0xb3406a811d0d61)))) (q (q (q (w 0xfc0a381ab03a2 0x26ac1e9403f80a2 0x9c4036814901ab 0xe34350867508ce) (w 0x47661685db053e 0x6ae2ed836b0d89 0x25dc0d58b230239 0x35208ec09f0d62)) (q (w 0x2bb206ac27100da 0x86c35186f7020a 0x189c10a833906c6 0xc0445982cd0796) (w 0x124c45b83ef0412 0x1aec60a8965092e 0xfc028811d0406 0x156c18c8036823b))) (q (q (w 0xdac2978c030662 0x6ae08e805116ba 0x19c4616846701a9 0x1440d585db0d3a) (w 0x51c099803f053e 0x74401fc11d027e 0xdac082830e81ab 0xcba0a3c2cd0d6a)) (q (w 0x16bc35081ab8a42 0x1aec45981470172 0x47409f803f01aa 0x2fc601403f80a2) (w 0x16ba04fc09f172e 0x27c4c787b10356 0xfe028803f172e 0x14636684510d39))))) (q (q (q (q (w 0x310c48381f51241 0x7b434986ff0626 0x3563d88692813f 0x11fa04fc09f028a) (w 0x125c24983ef182a 0x5140198684823b 0xfc01a811c828f 0xd8c10b82a2807f)) (q (w 0xfbc1e586270672 0x124c60a8965092e 0x240c5ab41ab916e 0x3ac027847d0192) (w 0xfc35740eb9256 0xa2436485ae807f 0xfe01f86b283db 0x4cc1b080d91761))) (q (q (w 0x17343a28335080e 0x17745ed8a9517fe 0x1b5a101c457090e 0x76210bc4871272) (w 0x20742b1840701b2 0x2f6c54a8bff0406 0x115c10b85dd0b42 0x2dec3314203890e)) (q (w 0x9fe2d085dd0b9a 0x1a92101c203007d 0x9fc3a2833510ce 0x115c2ee8bdb152a) (w 0x762158c9770d76 0x2a545ff881d0ac6 0x121c2ee85a117b6 0xa7c15886bb08ae)))) (q (q (q (w 0x2f6a0ecc03f0406 0x1b8c22b85dd122a 0x297a0ecc03f03b2 0x1ec40ec4203858e) (w 0xc3e22b88548563 0x17ec30681730511 0xa94004821d0016 0xc3c06480d7054e)) (q (w 0x1b2c143830505e6 0x121c5fe838d1272 0x76601f81d90562 0x2f1434c827f0f69) (w 0x1b5c3428a95066a 0xc3e1d980ec8563 0x129a18bc27f0d75 0x2f6c5ff847307fa))) (q (q (w 0x1be218fc4870bba 0xe3433a868d1522 0x2a5418f833502a2 0xfc0ec83170d76) (w 0xca64bb86a6862f 0xbe433e830f0989 0xcd42a4803106c2 0xc5c1948a9517fe)) (q (w 0x1adc01f89d303b2 0xe3410f430f8f62 0x1a6a10fc48704fe 0x2f6c1f5821f04b6) (w 0x7a419d421f8dbe 0x96e1cc895883d3 0xe3418bc287060a 0x1b84343821f0dc6)))))))) (q (q (q (q (q (q (q (w 0xfc0ec830f0dbe 0x123c38f8c4083b3 0x1bb45ed8bff0806 0x19c40a8831e843f) (w 0x1a245e28a910d3a 0xcd437586d9043e 0x1b643d886ed152a 0x112a0ecc03f03b2)) (q (w 0x1aec5ed8bff0806 0x1a1210fc48708ae 0x19c1f58549020e 0x1a4c2ee8bdb17fe) (w 0x2940098210820f 0x4cc468823b0b76 0xff41b0835f0f02 0x1d0c19a89df046a))) (q (q (w 0x2f6c54a8bff0b3a 0x41c35d85dd0b42 0xf5c2b7401393a6 0x16ec5528521026e) (w 0x167403383eb0a92 0x17742d08bdb17fe 0x169443b40a5891e 0x18ba052c0a50dae)) (q (w 0x167439685490736 0x29435d821197fe 0x87c00982e9020e 0x84436a40a593a6) (w 0x294588870100ce 0x274c10f801305d2 0x4e0ec803f0d6e 0x53451e84450225)))) (q (q (q (w 0x19e16684570172 0x2962d983010d29 0x7642438bfd00ce 0x1692033c03f0026) (w 0x5443344107870e 0x1ce420985728423 0xcdc4d2838b14f6 0x2a341a1421f8672)) (q (w 0x1ad211ac2ef05fe 0xe34187c6ad0b4a 0xe3437c432985d2 0x188402280ec865f) (w 0xcc61cc8a4a808b 0xca435b833b907e 0xd8c10d80448653 0x16cc19486b8808b))) (q (q (w 0x4c0ec80670cfe 0xafc4a884ce8027 0x4c357406781a2 0x121c49c40138d62) (w 0xca636389d683b3 0x16fa100c6c70401 0x17846168537142e 0x7c41718760868b)) (q (w 0x4ac1a2855b07a6 0x4ae54a8bff185a 0x245c11982e71539 0x8ce24385e108ae) (w 0xd16174812b0d75 0x1ec401f8013050e 0x1b5c5c6833286c3 0x17841008332870f))))) (q (q (q (q (w 0xd84009803f0d76 0xcce43785b28403 0x178422b82e70681 0x16b401f84870026) (w 0x22410943418402 0x5dc2d383d30a72 0x17844ba88710baa 0xb941a94213890e)) (q (w 0x11ac524899d0ab6 0x1a5a172c4870bc2 0x2c842ac80e7075e 0x19fc2d982e90f76) (w 0xafc06884870bc2 0x1ab416481770066 0x8041b08013007e 0xd0433f43538682))) (q (q (w 0xe2e2d982008683 0xe6e1e985591269 0x464514844104e2 0x1ada138c5e10266) (w 0xcd41728271008a 0x84a022c29f090e 0x1784022887104ca 0xc041778695090e)) (q (w 0xd041c582e905fe 0xd4c1b0803f0026 0x4e52286b10402 0xca201fca1713ad) (w 0x2e3a022c4870bc2 0x1a6c2b0866f05be 0x1aba100caab0446 0x9844a240138026)))) (q (q (q (w 0x159411881c88427 0x1ab43978a010696 0xcc2111c0130d76 0x1ac44e986b9123e) (w 0x2972111c6b70446 0x136c06c800900b6 0x9960a58a15005e 0x455586950d5a)) (q (w 0x98412b85bc84e3 0x8ba194c37f0476 0xba419483350732 0x1acc35c841b050e) (w 0x45558a150e62 0x1ac435b827113a6 0x2da2111c0130446 0x177c2d0872f064a))) (q (q (w 0x9c635d822f8696 0x1a5456a81390be5 0x24541e943298d76 0xcc635d85df077e) (w 0x7944a88261076d 0x20940d285170526 0x208c2d280db02fa 0x9dc14c85b7093e)) (q (w 0x1ae206dc02f0586 0x1adc33f86b10282 0x27ec07f42238446 0x1b5c4bf80948683) (w 0x3fe2f180ff0702 0x285407f89fb0d75 0x3fe009822304de 0x178c37683410d99)))))) (q (q (q (q (q (w 0x3fe111801301fe 0x1a5428a80a30d69 0xcd401484ed0d76 0xd062f180bf0702) (w 0x1ac21a9cbad092d 0xe2409983530682 0x1bba1a0c5e3017e 0x1bd424284ed0146)) (q (w 0xd0457586f10dca 0xe2419a81550052 0x407f80bf0702 0x178c1378a151106) (w 0x1a5207fc0130446 0x285444180011556 0x4c11185e304de 0x145435a40ff81fe))) (q (q (w 0x178c1c681558d76 0x69c3fd43418d62 0x1a1433e834b0376 0x69e2f183550d7a) (w 0x3ac161856b0f25 0x2aac0d386ad0d2a 0x6ea0d3c5e309da 0x69c36981bb817e)) (q (w 0x41c34641a78bc6 0xb7436841078d0a 0x103c06687090696 0x178c249849708fa) (w 0x50c09c87e486a7 0xe3408383530266 0x178c0d3837b0b5a 0xfac1b5851a820f)))) (q (q (q (w 0xa244ac86b502c6 0xd044e389e1071a 0x4c11180ff08ba 0xdac082851a834f) (w 0x271c2f1868d0312 0x1a542b587e48313 0x1adc27680eb14ca 0x69c1bd838d0312)) (q (w 0x11741a085e3020e 0x1ac4009822301fe 0x2a5435d40eb8d66 0x19f2083c89901ff) (w 0xd5435e868504ba 0xe3418b86d48313 0x4cc4108a38834f 0x32414380e705d2))) (q (q (w 0xd2c161825d09a6 0x69e24385e5034e 0x1b4c35182c304b9 0x41c5558189034e) (w 0xe220c4c5e500ea 0x17940a9831d0426 0xe6401541a786f6 0x1a64027813501ca)) (q (w 0x36a015c6d50cda 0xac342404f98a6 0xee40d3804f0da6 0x1d44e9818906f6) (w 0x65435d402b8bca 0x1adc1c6825a809f 0x36e14383050d72 0x174406f8929144d))))) (q (q (q (q (w 0x165413d8865097a 0x121c14a88370526 0x1a3408287ab0b3e 0x69c1bd829f071a) (w 0x1d4015804f01b6 0x39600980eb0bca 0xcec13a819b11d1 0xf6c2d983091176)) (q (w 0x4d433b41898b5e 0x1a541c684cd0312 0xdec0d383b901ca 0x121c015804f01b6) (w 0x4c07585e513a6 0x27ec095402b8d62 0x1ad41b58af6809f 0x23ec1448163071a))) (q (q (w 0x4c075802b090e 0x315400a81da81b7 0xee41c081d510ca 0x210c0d3831b02ee) (w 0x9bc2f2800106f6 0x36c35840158026 0x121c01588fb002a 0x215a009c01301d6)) (q (w 0x98412b812f0f3e 0x1dda00ac37f0476 0x119c218402b8296 0x36e2d085db185a) (w 0x1b6c249847d0095 0x2dc25940e58266 0x1164163805d0162 0x39400989770d2a)))) (q (q (q (w 0x4c22c80730406 0x14c458240e58d5a 0x1ae440a81490242 0x2c405b805681d7) (w 0x19a202bc45901e2 0x2d1c03140b18a62 0x26142ec840f0a92 0x29b2078c39f0892)) (q (w 0xf4c451842903ae 0x1fc11480f1124a 0x42c2d0845900e6 0xa9419a80b101a6) (w 0x15c14180c90ece 0x3ac14f87b10d76 0x1ae400980e500e6 0x2c435c40578d5e))) (q (q (w 0x1a5202bc0570292 0x247c3bf40b192ee 0xc0c17884eb165e 0x1b7c370869b050e) (w 0x15e07280570162 0x1b8c078c9e10c7d 0xec406d813583a2 0x1aba0c4c567053e)) (q (w 0x39400981890162 0xec409a405780ae 0x14545e441358ace 0x4d42ed80db0162) (w 0x39402b89ed053e 0x8c06740578026 0x2c607380ed001e 0x2d42072c0350cfe))))))) (q (q (q (q (q (q (w 0x394357413584a6 0x14dc57c40e580ae 0x185c1e985bf0916 0x11445b785db185a) (w 0x247c1f688d88313 0x2c5437e419b96a6 0x18340fa86210336 0xc4c07387370c02)) (q (w 0x66e33f81451886 0xa7c33e80db013d 0xd8a04fc19b12ee 0x7942fe823b15de) (w 0x7d40b180410046 0x310c14480ed01ce 0x8dc04f81d5828a 0x27e14f82d30336))) (q (q (w 0x19f43d880db0d25 0x27c4bb829f178e 0xb4c04f84df03aa 0x250400e409f853e) (w 0x27c35740db9886 0x315c073409f8026 0x39404f86b28337 0x17743b1405780ae)) (q (w 0x1abc009805703a2 0x32416f80e680af 0x128c4b983d30902 0x27e2438455131a) (w 0x1ab2072c65d0739 0x75635d80570156 0x108433681490665 0x4cc2d686cf092e)))) (q (q (q (w 0x344550805c8293 0x116416682050292 0x124c1f783d68293 0x76e0a2849703af) (w 0x2b0a101c6850d9e 0xc040bb829317de 0x8241f7895b05d2 0x223c249849708fa)) (q (w 0x84e01982bf04ee 0x1aca111c6c10d3d 0x52410180d10426 0x4c0ea85ad0bde) (w 0x1b520a4c56700ae 0x1e420eac7010156 0xf4c24582038c72 0x176c0cf850d095e))) (q (q (w 0x1aec0cfc59d185a 0x52402b801303aa 0x132c0be800883ab 0x34e16680d701a6) (w 0x34c08780b90665 0x16b40398459059a 0x7840a281d681af 0x35e36780d70d0a)) (q (w 0x116402e82ad0785 0x19fa0ebc2bf00e6 0x125c24983ef07ae 0x35c0eb86b30066) (w 0x4c0ea86b9046e 0x35e357814900ae 0x223c58282551259 0x27cc16682050266))))) (q (q (q (q (w 0x52602b80130d66 0x19fc076800f0039 0x764f983b1006a 0x19fc0eaca650d29) (w 0x52400e801283c3 0x29c200ec6b301ae 0x1ae20a4c011165e 0x2f0a114c6bb033e)) (q (w 0x840f2813305d2 0x1cc22c82cd040a 0xdc4082859f0043 0xcf212ac6f90d22) (w 0x125c4b285af07de 0x4440998c150926 0x1cc22c82cd01a6 0x95411b867f053e))) (q (q (w 0x34c227425583b6 0x39212dc07308b2 0x247454d86270c82 0x11f41f7825b0d1e) (w 0xec4249849712ca 0xa7c35c8237116e 0xb34069811081cb 0xd412dc07308b2)) (q (w 0x1ae411b80e50266 0x51432b40e5853e 0x396114825501ca 0x34c08780b90911) (w 0x7407286b28453 0x7606b80570026 0x1c4c03984590451 0x1aba06bc2370d0e)))) (q (q (q (w 0x2d3c009401d803a 0x2b144ab875c81cb 0x81624782cd040a 0x5441e2846b17bd) (w 0x115421e80710946 0x1aec102867e8453 0x10942b288e6840b 0x694243837115fe)) (q (w 0x95613b82bf0566 0x159c07282050025 0x792102c057003a 0xdc42d282551742) (w 0x1ae0be806b057e 0x9561f884990ae9 0x12ec29085710a9a 0x19b417f82ef04a6))) (q (q (w 0x159c033822910a6 0x22033c10506e2 0x121c0688a3500d6 0x19c199406b88aa) (w 0x159c243806b0da6 0x213c3e240678d76 0xa744858293148e 0x131a035c27712a2)) (q (w 0xbfc53d84c51062 0x1e5c1c88ab70b6a 0x9762b386d30da2 0x240be806b0d29) (w 0x97406882bf146a 0x121c35d80670d82 0x148425d406788aa 0x924177825500d7)))))) (q (q (q (q (q (w 0x2c54334877504a6 0x4141b882290232 0x1ad208cc6c10d2a 0x5243f342298ed6) (w 0xbbc35b86b50a46 0x19c35d81190452 0x3940098487040a 0x19e02b801d0ace)) (q (w 0x22ec3d187b714f5 0x19c3574119984a 0x4c0cf80e480cf 0xdcc33f414980ae) (w 0x22102c0130d72 0x28d40ae8177093a 0x121c06882c9057e 0x1b2c199838682bb))) (q (q (w 0x92606488548453 0x9ac09987b3089d 0x19c10286b90bc2 0x74009848708aa) (w 0x142c0d287c4803b 0x9dc1b881050b4a 0x840094067857e 0x167c0828bcd09be)) (q (w 0x2f1c02b801d10f6 0x34c0874021803a 0x116416681d70172 0xd40d5410f80e6) (w 0x1a2c3d280670d0a 0x1aec00e84df021e 0x15c0098021033e 0x1254488819c821f)))) (q (q (q (w 0x34c4dc8161087e 0x1cc22c81d704b6 0xc04104892c81a7 0x34c34580550cfa) (w 0x1aec00e84df021e 0x15c0098021033e 0x1a1c0eb80d681a7 0x15c009802101a6)) (q (w 0x1aca010c01d09be 0x1ab407080350356 0x138a06bc6bb01a7 0x27b40cf80d700ce) (w 0x840098057003a 0x1b5c53286a680cf 0x299435140d78dea 0x34e06980d6821f))) (q (q (w 0x3b411d804103c9 0x4142d282e906ca 0x34c26f84e3057e 0x67c070806700aa) (w 0x15c00e802113da 0xa6a010c6af0026 0x24dc60489b91716 0x2e244388b9d08f6)) (q (w 0x1154082859f05ba 0x17844b4854f0876 0x9ac0ae84e3090e 0x27b41b985e10a9e) (w 0x115400e84df00ae 0x7601081490026 0x52c01587670219 0x8622c8a1500e6))))) (q (q (q (q (w 0x174c12b823103c5 0x177c2d0897f16ee 0x125c20783c68057 0x4c039837108b2) (w 0x9b400c813c80ab 0x2884062811314b2 0x3bc02a80198266 0x1cc22c80210056)) (q (w 0x4c00e8371142a 0x11f453d8c2480ab 0xa1c24982f10606 0x210202bc88f0d2a) (w 0x15c09981110192 0x6402b40678bbe 0x4c039845900ce 0x28a00cc01d142a))) (q (q (w 0x1a7c3778057923e 0x21ec35c86ad0032 0x4c00e802100aa 0x179403a40198d6e) (w 0x1b5a00cc01d0032 0x185c556402183da 0x860108c230b36 0x19fc06d81430cd1)) (q (w 0x314c5bd83d280ab 0x19e2ef85a11846 0x169c3cf809307a5 0x24e0f686ba80eb) (w 0x4c00e837100ce 0x314c09683d280cf 0x28e2ef8c230b36 0x13ac0b9891f1179)))) (q (q (q (w 0x1ab4143828903f6 0x31625886b909ce 0x314347810f0da5 0x1bd2062c0670032) (w 0xa1c55582e90146 0x7403380c50d3e 0xf4c0388c0a80cf 0xd1c1a6808310fe)) (q (w 0x9b40a783850e12 0x314c02a83250bbe 0x1561d886b90bbe 0x1a32062c7cf0d71) (w 0x312069c6930fae 0x1a3202ac6b300aa 0x78202bc67d00ae 0x1ab402a86b30032))) (q (q (w 0x64009801d00ce 0x19e1b884b680ab 0x215406480e70a31 0x1154135813302a6) (w 0x6402a85e5169e 0x3f200cc01d0026 0x17415b81b304c2 0x136c22c80d91012)) (q (w 0x2caa02ac2c300e6 0x63c016817b128e 0x148426384c50976 0xc143db85af14f6) (w 0xb614f85b305e6 0x9c202ec26d1649 0x19da016c2c3005a 0xa1c4a082e900ba))))))))) (q (q (q (q (q (q (q (q (w 0xd2c35c867f005a 0xfe40f1402d8586 0xb0c136807100ba 0x15401686b281b7) (w 0x1c40af402d86e2 0x15416183670056 0x16bc35d402b86e2 0xac04940fd8a42)) (q (w 0x7400c8371005a 0x250433b402d8026 0x1ae4273834b01b6 0x1561b88055178e) (w 0xac5e58aab13b5 0xb427386f100aa 0x64009801d0d72 0x280424980ee8057))) (q (q (w 0x694099847d0aca 0x364404804b130e 0x4c13284590392 0xb600e82c30696) (w 0xba41f9805d0ce9 0x9c414385af1282 0x8bc06982c30696 0x1f5c377404b8586)) (q (w 0xb0c117804b0dea 0x1cbc05f8b688097 0x1561a585df0b42 0x24e37d87e30d4d) (w 0x24c55587d70d41 0x12c359867f00aa 0xb0c35c802b005a 0x1472015c019003a)))) (q (q (q (w 0xac2f28bd1073e 0x6600c801d0026 0xea2015cc4b0145 0xdc41bd831d106e) (w 0x1c40f2402d820a 0x2eec581404b84da 0x19b4532866680ab 0x16ba02ac0551282)) (q (w 0x12c02a86f500d6 0xdc4082802b005a 0xdec00080130d72 0x11e202ac01d0032) (w 0x1c646298a03024a 0xefc5738c4b0b3a 0x172035c5df0b42 0x31202ec1770e12))) (q (q (w 0x641bd805500d6 0x1f5c1874055803a 0xa7c14c80ab0d76 0x7400c86b900aa) (w 0x1eac26286fe80ab 0x2b41b485d70a92 0x37c033899b10f6 0x2f4442a83e3072e)) (q (w 0x262c28e83d30942 0x22bc408842f0b26 0x394629826b100a 0x17940d3848708aa) (w 0xdec000801300aa 0x23ea00cc01d0032 0x21b41e9848b07ca 0x178c11b826f1092))))) (q (q (q (q (w 0x26e41dd8b8680ab 0x63c06483d303c6 0x1c2415182a51696 0x212459f8381066a) (w 0x1542f1823704de 0x1cc0c681e480cf 0x1a3c3d2805680d7 0x8dc02a806700d6)) (q (w 0x11bc057405584de 0x23ec2ea82dd066a 0x21b41e9848b0b4e 0x178c11b826f1092) (w 0x19e50a867e80af 0x6400986ad00aa 0x17c0de4055803a 0x8dc12f81e503ba))) (q (q (w 0x1a403b405f84de 0x28341e9809700fa 0x1aea034c5e306aa 0x159c1d8806901e2) (w 0x178c11b826f1092 0x1aca02bc05701c2 0x4c356805703aa 0x6ec02a801d0032)) (q (w 0x15600e80190bc6 0x154107800704d5 0x178c2b380130762 0x17a003c01d0032) (w 0x178c137844301ea 0xec42b382bd06f6 0x20f421f815e80ab 0x30d42ad87a90b12)))) (q (q (q (w 0x312c00085e31016 0xdec02a831b063a 0x64003823704de 0x301a003c013003a) (w 0x1f6c0ef401386de 0xa1403687d502c6 0x185c3cc89bf09d2 0x1a542d0859b0836)) (q (w 0x25dc3d886bb0d62 0x13641d6840a8033 0x1aba00ec7db09ae 0x96447c40198032) (w 0x1e642ba84e90a42 0x166c196841b0c2e 0x1ec435d86b10d2a 0x64357823b12ee))) (q (q (w 0x1c00984ad17d2 0x301c52686b90cfe 0xd435740138d66 0x9200cc0e11886) (w 0x1c26180191166 0x2c200cc0130d5a 0x1e1a02ac145053e 0x201c256859b065a)) (q (w 0x1ec437a405786de 0x17e003805700aa 0x1abc02f80550305 0x9e2009c0190026) (w 0x2dc58f40198bba 0x16c10b8aab0d32 0x121c4fb818117fa 0x1c00c836f08ae)))))) (q (q (q (q (q (w 0x1aec2e2824a80ab 0x63c19a84d707b2 0x6402a82a7054a 0x121c22b88550192) (w 0x12b41b78be90962 0x9fc06a4055800e 0x17e00989770cfa 0x4c02f80550d61)) (q (w 0x1a8424d86a680ab 0x1ad424d86ba80bf 0x1baa034c67f0032 0x154034806b865e) (w 0xac202ac013000e 0x92034c0e10f62 0x12c4034806d89d6 0x126c15840698986))) (q (q (w 0xe3401240778da2 0x1dc03ec6b109d6 0x1ac03480e10986 0x4c003805500d2) (w 0x15c0e840558d5e 0x85a02bc055000e 0x1a614f81230032 0x364163805b0221)) (q (w 0x1a340a68bfd08ae 0x2aac17d876b00be 0x1a2434880690b5a 0x30a02dc4871272) (w 0x20c13183d300c6 0x19d44ea887f02a2 0xd3c3aa838d0d42 0x2ffc59b8adf142e)))) (q (q (q (w 0x24e42ee85a1152a 0x2e444bb81d1090e 0x154003805700b6 0x4e35786b10026) (w 0xa0400481811545 0xde42cd832d03e2 0x1c8c0d481af095a 0x1cc22c83c280ab)) (q (w 0x19fc02bc3a106f2 0x104038803c80b7 0x17e0cd8620807b 0x63c151833906b2) (w 0x7ec0b1803d030a 0xc4c35682870512 0x15c169805b06f2 0x19fc3d98404807b))) (q (q (w 0x6b41d58597006a 0x15c1d08379007a 0xf600380130d5e 0xf40038c270025) (w 0x1f6425481b48027 0x30b42ed8a4907a6 0xddc2a986bb0b42 0xf600987b1000e)) (q (w 0x23ac616808b02dd 0x16e2a985670dc6 0x109a01ec03d0d5d 0x18e22c8bf9124a) (w 0x2d52034c3a106ee 0x25bc2c9822517d2 0x1ce51285e1090e 0x1c0098377007a))))) (q (q (q (q (w 0x2d9c19180f28027 0x165413e86bb0bbe 0xb0c0d6845f14d6 0x4c00386ad0696) (w 0xdbc32785ae807b 0x9840bc81dc80ef 0x1dc260855f0f0e 0x30cc53585970012)) (q (w 0xb0c0d6845f005e 0x4c00386ad0696 0x106c30d402f807a 0xa6151802909d6) (w 0x185c23c403d866a 0xa4438a812d0916 0x177c3e18b670b36 0x4bc4fc893c80ef))) (q (q (w 0x24ec45a854908fa 0x2d9c01e85df09f6 0x13ec00980070986 0x1ac435c802f0d76) (w 0x11f43d58014807b 0x106c24b81331822 0x13ec014401589f6 0xcd403380148053)) (q (w 0xe3427580250052 0x1ae400980070986 0x1acc358803d005e 0x117c2cb83aa802b) (w 0xde41d086ad004b 0xa60038013002a 0x1c00980770d75 0xcd42b58384805f)))) (q (q (q (w 0x15c415184210476 0x13642a4818f0ade 0x25ec5b5852111de 0x1f0c35c83a10c2e) (w 0xf65b381e10bbe 0x1aec01e84f10d69 0xde435c8029005e 0x1c00a80570026)) (q (w 0x16bc01087968053 0xe840128aab0d32 0x86003801306f2 0x130c258806d0cfd) (w 0x16bc291806c804b 0x16b4010802501a6 0x15c35c84c30052 0x563598007002a))) (q (q (w 0x178c52481a107a5 0x231c07e40218aa6 0x178c2a983770b06 0x1c00a802584de) (w 0x15c08d40158026 0x1fda014c5e508b6 0x1ed2017c45f0b2a 0x2cdc50b8291022e)) (q (w 0x22641ec403d890e 0x1b44256836f17d2 0x54c13586cd071a 0xf436b8aab0d32) (w 0x5401784870bca 0x19fa017c0070026 0x130c017807d0052 0x1c0098015184e))))))) (q (q (q (q (q (q (w 0x167425682d08027 0x1ab405586ba802b 0x9dc24140298026 0x12b41b783a8805f) (w 0x19e01787b5007b 0x1b606882130f29 0x1a9203ec2230db5 0x1f403686e10d82)) (q (w 0xacc0048755053a 0x6b403d8c3301a2 0x19c3568277057e 0x16b42f78013000e) (w 0x12b41d440298052 0x105420c808c80cf 0x1f60a2806d892e 0x1b5436586cf0d0a))) (q (q (w 0xacc15580088107 0xafc0d68c3301a2 0xde402b808304ee 0xa600980070052) (w 0x30b42ed850d02dd 0x2541bb80668107 0xa4034802f0d9a 0x1ed2017c0070026)) (q (w 0x142c3dd408b80ce 0x135c004858f02fa 0xafc0d68c3301a2 0x222c578408d84ee) (w 0x2f45784093852e 0x1f1404981cf0536 0x7e419a89e70d32 0x163c2cb849308fa)))) (q (q (q (w 0x268c47881a90b26 0x1a14045814502da 0xbc04686cb0d9e 0x154c1bb80830d76) (w 0xa600980070052 0x1674256836f05a1 0x1be454486a0805f 0xbc603408b8dce)) (q (w 0x1aec003801300ae 0x1be4443868c805f 0xdbc046c8b30dce 0x1aba049c6b30d5e) (w 0x24c00a86b3011a 0x1aec0038013005e 0x5dc0d781de802b 0x4542a1820701be))) (q (q (w 0xf4c4cf848b015e 0xde421484330c2e 0x1c4195859d0b42 0xa414f80710782) (w 0x1541d08379005e 0x1560098007002a 0x2572046c9f30cd2 0x24e332807180e2)) (q (w 0x24c53280710ccd 0xe841bc808d14ee 0xbc00a800713e6 0x19ba00ac6b90052) (w 0x299434d80551282 0xa400a86e10cfe 0x5635d86b3005e 0xa616680b9018d))))) (q (q (q (q (w 0xe3429188730b69 0xa62d680290116 0x1ac014807d0aad 0x17ec12183f08053) (w 0x29a40b8860d0c3e 0x1e3c29180110b6a 0x22dc346874f0722 0xa402b86b900fa)) (q (w 0xa60098007007a 0xa4370803d10f1 0x1acc00a8013000e 0xa604186ba802b) (w 0x19fa017c03d180d 0x1abc0ed802f00d2 0x1acc00380150026 0xbe13b845e802b))) (q (q (w 0x4c02ac03d000d 0x177c2ce843680af 0x1a72034c6fb0d42 0xe342ef859d086e) (w 0x2994198806910ee 0x1ab422e823900ae 0x4c00a802f0002 0x1f5c3754057800e)) (q (w 0x15c01e86b5071a 0x35a01ec0070026 0x1c0178077005a 0xb600980150472) (w 0x19ec18e805d0095 0x12e11c837b01ae 0xf4c09987b3170d 0x312c2ce8a030f86)))) (q (q (q (w 0x12c2ef85a1077e 0xdec11c802d1282 0xe841bc8013005e 0x5401e86b9000e) (w 0x18b41bc8066805b 0x4c01e86b9005a 0x5401286b3000e 0x177401f4015800e)) (q (w 0x167455c4025890e 0x1e2016c4870bba 0x54009800700aa 0xd445b18a46800f) (w 0x2f3c157401383d6 0x5615c82b50bb2 0x292a017c19911ed 0x93c27f802f0a96))) (q (q (w 0x1acc35c86b10d6e 0x6c00f402f800e 0x11d40f7808705d2 0x1cf4614894f06ca) (w 0x246442c8911073e 0x1c60c8a35089a 0x36422c89b90b42 0x6e06c8c190122)) (q (w 0xc541f483a30785 0x11dc27488090206 0x12341e984930266 0x26e434a801b08fa) (w 0x1c4bb86ad01b2 0x12200dc02f08b2 0x5200fc67f006a 0x6c00f40138026)))))) (q (q (q (q (q (w 0x151a00ac6b3000e 0x74200dc24f0836 0xcd400d4015802a 0x168435b86b114ae) (w 0xf242a8401b89fa 0x180433f401f8a5a 0x59c020862101d6 0x234c52a833702ca)) (q (w 0x1a544838a571752 0xd5414f81bf0d6e 0x1c127801512ee 0x2b1c58a8620805f) (w 0x51407388d70c02 0xbc00d403d8626 0x1acc35c8007002a 0x243c56e401583a2))) (q (q (w 0x26c4144401b9752 0xca42b58acc805f 0x8c40e4867f16be 0x22645008b770456) (w 0x5435786ad0bbe 0x1aba01fc0070b5a 0x15242634041802a 0x65c52b83351276)) (q (w 0xfc02086b709fa 0x29a01fc6b9000e 0x26e40578b870776 0x2354032876e8093) (w 0x176444d89df0092 0x53c1a585a703de 0x1f6c1be8c3c8097 0xd2c05080a913be)))) (q (q (q (w 0x317c1dd8a3480ab 0x15e03280590012 0x261402a80dd09a5 0x12c1e980850866) (w 0xb82025c14f0696 0x291a02ac3d1079a 0x28413389df00ea 0x15446a807f1162)) (q (w 0x15c02583cd0852 0x3044358404b829e 0x1654009405588fa 0x1ab406c82c50c76) (w 0x50433f40139132 0x10402a80130d62 0x2aac23286948027 0x15e22c86bb0d5a))) (q (q (w 0xa24293852516c1 0x13f436b85af09ee 0x1a54025866880bb 0x1aec33f8aab16be) (w 0x18f2025c00700ae 0xa242488167082a 0x12c23e86bb0b5e 0xfc00983b100ba)) (q (w 0x4e35b8041000e 0x13f40cb805504e9 0xd243b686688083 0x11f424886950842) (w 0x1aec5558731089e 0x32402083b108b2 0x15447140419752 0x15e0cb82748097))))) (q (q (q (q (w 0xf5456780cb0729 0x123424583d30cfe 0x10402583b100ae 0x2ea432680c90d5e) (w 0x1c27e803f002a 0x1acc35c86b70026 0x121c49c86ac8027 0xc201fc013002b)) (q (w 0x15c41b185210e16 0x273c54a8549066a 0x13bc12786bb090e 0xfc00986af000e) (w 0xc43d886ae8063 0x10608380128063 0x1a3434488330cc9 0x2dfa025c57b01d2))) (q (q (w 0x309202ec15b1136 0x277c02e804b08aa 0x175c06488d50a92 0x1fdc1a585a909a6) (w 0x179462984ef090e 0xc402084e10026 0xc63568007007e 0x6c2ee85e50415)) (q (w 0x13bc00984870062 0x4e35b86b9000e 0xc62ee874517b5 0x267c2c888270575) (w 0x2c642a485710a42 0x1aca01fcad50b42 0xcd458c854909fe 0x2d72020c24f1506)))) (q (q (q (w 0x114a025c99f0b36 0x1a540258617074e 0x4c20d8ae30a42 0xba400380d909fa) (w 0x2b5402086b305f2 0x1abc35880070d5a 0x185a02ec6ad15aa 0x2b5458c803f0aba)) (q (w 0x364489805c807f 0x1d7a02ec0130d5a 0x157c2e385710632 0x148402540678a92) (w 0x13f4359841b15c6 0x12c39286b08097 0x1a5430b828705d2 0x1ab4003801312ee))) (q (q (w 0x4b2034c05d091a 0x2d9c2ef863b0b22 0x122c1e980690d5e 0x364009805d091a) (w 0xd2c206405d8d5a 0x17602e86ba80d3 0x30342f7833509a5 0x1a2035c5ad06aa)) (q (w 0x36403586af01b2 0x1ae39286d880d3 0x1f6c04c87cd0011 0x27043258809036e) (w 0x4cc03582c509b6 0x36460884910926 0x253c5c1812880d7 0x6dc13e83210112)))))))) (q (q (q (q (q (q (w 0x136c4e0863b0c96 0x1b6c34f8aeb058a 0x122c1e987b100d6 0x2aac034847d091a) (w 0x4c35680d900ba 0x7c571405d800e 0x13fc17b82eb0442 0x130c1c680410836)) (q (w 0x93c1aa805d0026 0x244c358800709fa 0x1f2c334401f8026 0x157c09a86170632) (w 0xcd458c85490aba 0x3243b382a50d2a 0x25dc1aa8013003e 0x1aec00384fd00ba))) (q (q (w 0x2cc3d0401f8d66 0x1c127801f181a 0xcdc0b2852c803f 0xba45418881050a) (w 0x106c025822115c6 0x1ac2020c4fd07aa 0x185c033804113ea 0x4c35d86950d6a)) (q (w 0x12341e98977049e 0x1c27e864d0916 0x17400f87b10d66 0x2e1c1d68008803f) (w 0x1b9a020c3d31746 0x1c36c80770c9a 0xf4c2d380408097 0x1abc03b8b5c8083)))) (q (q (q (w 0x116422540698026 0x4c034804b0742 0x1abc03b86b48097 0x7c02540698c9a) (w 0x904401404b8d76 0xa8c153833f0bea 0x12c5c084f71502 0x2b3c00f80e109fa)) (q (w 0x1aea025c00700ba 0x1c009806b80d2 0x3240934071803e 0x282455a8349054e) (w 0x15434a8a8108b2 0x2aac5c084f71822 0x2b3c00f801300e2 0x12c23e800700ba))) (q (q (w 0x181c33f401f8d66 0x12e1aa8b19066a 0x12c23e80351279 0x1c12784ff0a92) (w 0xcd4064803e8097 0x281430380e705d2 0x1ab433f80350d2a 0x13d435a403f92ee)) (q (w 0x19c1a189f5043a 0x11d4303831303ea 0xf4c33f80350d2a 0xfc246848b0d62) (w 0x25dc12780130096 0x1aec003801f09fa 0xfe003801300d6 0x117402a8a7d0d61))))) (q (q (q (q (w 0x148435a802f0a0a 0xbe33f85af0c9a 0x7c0038013007e 0xf433f403f8d66) (w 0xf601f801f000e 0xf40098069000d 0x7c009802f0d76 0x12ac3ee401f800e)) (q (w 0x1ae400f86b2805f 0x564135811a803f 0x4c00c820b0bca 0x26bc2b84019803e) (w 0x1ed201ec24f1506 0xf43ca87f7032a 0x152419a81170b36 0x2ffc54a8a17004a))) (q (q (w 0x4c2ee85a1166e 0x1aec00384fd003e 0x2a9c13586548027 0x3242f2848f1556) (w 0x17941a584d30cfe 0x4c3d886ad0d5e 0x64003801f090e 0xf63d88012804b)) (q (w 0x30140178601048d 0x1b641d2809e805f 0xa1c56784f7005e 0x2aac343869b1456) (w 0x2b3c27b802e807f 0x9ac33f86b1050e 0xf401f85e5154e 0x6401280131556)))) (q (q (q (w 0x1ae400f848f000e 0xcc06c89e48027 0x2a0a00cc2770582 0x26c09f81fd0fc2) (w 0x106c3cc82f515c6 0x1adc35888d3032e 0x93c00c86ad09fa 0x7e00986bb000e)) (q (w 0x65c22780c9054d 0xf4c1f48694804b 0x11f4246848b125a 0x116435b8669004a) (w 0x93c00c86ad003e 0x4c35d800713e6 0x65c0b58bb6803f 0x13f435b86b511a6))) (q (q (w 0x6435680e1003e 0x1acc0038013049e 0x205c0238a4a8033 0x7c07d8650803f) (w 0xf4c1f5848d074e 0xcac05c81c316e6 0x152409980370a42 0x106c097879915c6)) (q (w 0x1aec27e824f0b3a 0xf4c21982ca803f 0xe8422c808f124a 0x27cc334801f0d62) (w 0x1acc0098019000e 0x6600980010d5e 0x2c5433f81090d59 0x15242b881ff061a)))))) (q (q (q (q (w 0xd8c19a82db0bb2 0x13f412780350c3a 0x168400980070032 0x159410a8738803f) (w 0x15c429085c10516 0xbb419a85d90a92 0xbf41b183ef05d2 0x24b444784970c3a)) (q (w 0x93c00f8121027e 0x16742d0800709fa 0x9d4067402f8026 0x3b417680430326) (w 0x27a446b861d05fa 0x1bc4345801f026e 0x1c27e8019005e 0xd424986b2803f))) (q (q (w 0x1aec00c801f08fa 0x38c01586ae803f 0x4c00380190cfe 0x7e35d86b3003e) (w 0xae00c803500d9 0x19fc07180770d5d 0x6400980070056 0x6635d86b3003e)) (q (w 0x13f435680570d6d 0x95200fc11d0066 0x29542a6800d0c1e 0x2a1c12788a111a6) (w 0x4c00f402b89fa 0x42c4c2401f800e 0x214219806f0172 0x15401a8091006e)))) (q (q (w 0x4cc00f848d17ee 0x1aba00fc013023a 0x7c009802f8002 0x10545f7867e807b) (w 0x127a01fc4970832 0x1a5413b89cb12c6 0x38c09c80438d5a 0x11e33f8013000e)) (w 0x7c01e86af007e 0x7b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12953264180),(3,40),(9,1966133),(10,15100747830),(11,1035928523971657761),(12,131956428734577),(13,9445732822038083985449),(14,1044962122311254159),(15,8855473106447766396993),(16,1085495069048930497),(18,999917871444713513),(19,54980682244105),(20,132507124072500),(21,2535581006037575509996883528810537),(22,139103724904500),(23,10268180532),(24,9335133491666540495008),(25,100609676443681),(26,123155503390753),(27,85768417058849),(29,8301890617715759136900),(30,8855473106447766396982),(32,571995401650329545038755971204),(33,1031430421164228636),(34,139104597450977),(35,8855306433678060994593),(36,66196105007740083969859726),(38,79167588925465),(39,139104395993281),(40,76473450344616702910054428),(43,999856298793558057),(45,8892371100399137947712),(47,17531453764976303055044633),(49,8892375605648637345945),(54,7584096288),(57,132506722296033),(61,127008962437172),(65,139104396099636),(71,127008090218697),(72,123154966519841),(78,4132561619849797025836),(82,10470006849),(90,139103321694260),(92,86321931657268),(93,84122639835188),(94,86321663090740),(96,495452590638030889),(102,9445768915713873477822),(113,1026874044844417049),(120,68726993518645),(123,15301255209),(124,1139534413132390452),(127,15101051004),(128,8486515689937706418228),(132,824226905892225049),(140,67103352545063844530937885),(142,794656),(143,1139543209493848116),(149,139104395993276),(152,66497856775238580838645812),(157,292768063391244305),(163,5608247083309310836769),(170,140753662607460),(191,5192893615155299776852430391975977),(195,596756620472116792888850251817),(196,139104395649181),(197,1026915284114505769),(201,3800290512154562715652),(209,10847144912193109417993),(216,1139543209627361312),(220,819750800901324841),(224,2398355985748178935849),(233,100616857919540),(236,15100993689),(243,174826644299830),(244,2361467000100808409132),(251,8389009453),(252,76171551048213166906933438),(256,348489191284505871409286870859534207197209),(257,633901773675234369590187786292),(263,1013416031312281672),(264,123705863938064),(269,468430989786751023),(271,2535581006341208966993587477078064),(275,8486515695986161492121),(276,623994625882363064320715571252),(281,76171219002316788786765977),(282,37782769249630993271726134),(292,15101263895),(309,140752589496480),(313,123708817023129),(317,12013690932),(326,8892330548751776514072),(327,328798509677649945),(329,846777896022474804),(330,9002857885867223318580),(340,77379553958600426735984681),(356,132506252140716),(359,633893310382750239453092511772),(362,833265996822650921),(363,864792845495762985),(364,8389435429),(370,72846082653008461403963549),(371,633901471333094497890808225945),(387,8892362091551219982482),(389,1139543211641372724),(392,1751935993403334700),(397,106115557072948),(398,106115556941876),(399,9335133491666540036253),(403,77379554359468629777588276),(414,4132561619851139448876),(415,288265014660677676),(417,283758665985802284),(418,132506251657277),(438,6715299469142098518048),(442,9445818439364976762932),(449,1080992018976014377),(461,77380144767878876852781181),(474,3837287599036799721510),(485,27381055564),(495,77380144799411770893017245),(496,860287595594170409),(499,5192853989889966067631084611747868),(506,463926292258414633),(509,9445818463005751959728),(512,9445818456959444680894),(526,77380144826435017454829742),(529,101553901355192311743774736),(534,1130498624762978356),(547,1135033560404377653),(560,77380144857950869467300013),(561,1153048513099579564),(564,77380144857960215316136109),(566,42540184515161070453434470858789077165),(567,10133946423),(575,6375981132),(594,5192853998655858959553049280380956),(616,1080969473349263401),(618,454892702644117542),(626,126459138875433),(633,4612194980715517452305),(635,8389091381),(643,37781330214436560542425092),(646,1153060609002676276),(647,9003096601389707141321),(649,1153060609002545204),(650,140754468872421),(652,1134992878205313048),(660,68726255222829),(679,132506252288157),(682,132506655170767),(688,77380144799411771899355281),(706,72846562326921515114274992),(718,16980549684),(719,16443547700),(756,1139543211641413805),(762,13195683086340),(765,213858904293420),(766,27179139076),(776,72544072468961695472549913),(777,3350821),(780,3285287),(782,508942496047636512),(785,15301681193),(786,222105241501740),(787,224854020571180),(789,57181517258799),(793,3187007),(801,3219821),(802,9297861653860683423776),(804,3318097),(806,6778429481),(821,1031448573240516660),(833,5608368697541545656344),(843,15101116439),(863,4169292961916815351814),(864,8389140509),(867,139104395993309),(900,12953575596),(907,1819489987478298665),(913,127008962584742),(922,68726725025845),(924,351322556269445164),(932,105015844151461),(934,9445872508949925167261),(938,12819292332),(939,8412399913481976782872),(942,88520954478620),(950,7416311777694326096017),(956,140754468847838),(958,31435871690582098778046468),(965,3837377660034230853670),(970,125357748912192),(973,1085495069048840375),(975,16845750444),(979,1941629),(981,1548413),(982,8855464086055177527368),(983,77380144848955216427032752),(984,8389140533),(985,10133700633),(987,1024077),(991,4169401049959085973529),(994,103915527053364),(1000,247720521641435143),(1006,4169292949822187552793),(1007,3837251556495415623705),(1012,9445818439364641030196),(1015,127008694272207),(1016,127008694296777),(1023,77379554490089513793355921),(1031,9445818456959042052256),(1032,9445867996554339098780),(1044,126457259827241),(1049,1031386441974095889),(1057,1085489568940482612),(1058,508966136420106257),(1071,132507124637873),(1074,85772108734599),(1079,9297978754048064987190),(1080,1153054010657718444),(1082,138004548853924),(1083,138553767559292),(1088,55529364168745),(1090,288265014862004268),(1092,7047444454062500708488),(1093,9002857885867223064628),(1097,1135039613288546406),(1100,12953575478),(1103,283757015711555592),(1104,495453140528062505),(1109,139104395567156),(1115,8389140539),(1117,8389091357),(1121,6715173350761017294900),(1125,139104396099806),(1126,139104395968702),(1131,22542136057861),(1133,515045322516465967765447049350),(1135,127008492822678),(1136,604184865318429934631098302600),(1137,1008928375744692374),(1138,8892199942722308931744),(1140,33853944789819433645621292),(1141,141295566585920),(1142,1085494518689046718),(1145,360328107062009881),(1146,40134926139417),(1149,132506050896044),(1151,9445818460256838688944),(1152,1085494517548261569),(1154,1099010815733571789),(1158,14899396679),(1164,999917878022430855),(1177,132506654875825),(1178,9445818464105330507901),(1180,123709957791897),(1188,14966595681),(1189,30239321432071),(1190,8892375604550803234868),(1192,86321663098932),(1200,77380144848956865694474416),(1204,9445818456959444811977),(1205,139104396026076),(1207,1153058959735447774),(1210,132506252337342),(1211,4362510365),(1222,68010268680581851062206621),(1233,1085498367583789222),(1235,4169459613797343305769),(1241,1049465172316979241),(1242,436884902144081949),(1245,1085494518890438832),(1262,68723503636517),(1264,8389042221),(1268,35736074264598),(1269,132506655170761),(1272,139104396042430),(1274,130857387729097),(1277,139104395731133),(1279,114905475432480),(1285,132506251894929),(1288,60480052568102),(1292,14315123789751604518916),(1298,132506655138011),(1299,15101116566),(1300,77380144799411770892746909),(1302,8389140525),(1306,122060287697043),(1307,77380587593332633129058480),(1310,8191327234217752035463),(1312,76471273209926263048142876),(1316,17181819099),(1320,132506655170726),(1322,463901001410486280),(1323,56629010030633),(1325,31434395815932269334568977),(1338,328789163828871193),(1344,2140070034721820958724),(1345,508942496182009897),(1350,57181517373487),(1353,57177826205701),(1354,16980385982),(1355,132506654851196),(1356,132506654310463),(1359,123709890871453),(1365,8389042205),(1378,123705863905296),(1379,35737685041193),(1380,132506655170695),(1381,8486502186286790926483),(1383,3557105669),(1388,33249297426072284300648452),(1392,1085497268072390708),(1393,4169450606598088564777),(1396,1085491219952541841),(1399,1819489987813892140),(1406,123705863938112),(1412,1013398437112578076),(1424,140753931976926),(1432,309519165997607807314681004073),(1437,633901773675225362940823044252),(1438,76473413563732298728677559),(1441,1044962114592628775),(1444,288265014861987879),(1447,1139542662556950729),(1466,436884902009765917),(1472,68723033874473),(1481,127008694321353),(1492,56628540153878),(1495,8523219974115425591321),(1502,9445746397715736666272),(1512,15101141190),(1516,1639371844329701420),(1525,9003074083391570026548),(1528,16980385855),(1529,9261364535817794076873),(1530,14966964428),(1533,562985691710398512),(1534,15100747923),(1537,139104396026044),(1539,1867976),(1543,121508518387858),(1546,6510190624),(1555,15503990985),(1558,16980517071),(1564,1013422626637553797),(1565,224306748072012),(1580,4132561619850736533508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf435b84fd00ad 0x15a4263403d800e 0x4e402181970b5e 0x13f4248867f01c6) (w 0x124c01786af0d6e 0x4c00f803d08fa 0x2cc200fc019000e 0x13f420d85af0ada)) (q (w 0xfe01986ac807b 0x12441fb852508fd 0xf2021c9a715c6 0x13f4021803d882a) (w 0x640038013005e 0x1a1c5d786ca805f 0x1b40178147008e 0x10e0038013003e))) (q (q (w 0x112a023c02f0cfd 0xec43df845d072e 0x12447083d28097 0x6e411d80590072) (w 0x15742af801d0ae6 0x1c8c4fa85050a92 0x19a402586b10742 0x4cc256800709fa)) (q (w 0x7c0178043053e 0x38c2cf806d0286 0xf40098007008e 0x124200ec019000e) (w 0x6400e847d007a 0xbbc0154019800e 0x64359401d9506 0xbfc2fe8aee8033)))) (q (q (q (w 0x1f44127861d06c6 0xb8c2ec401f91ae 0x2a7c607855d0b52 0xc24381310252) (w 0x1fbc1e9400380fe 0x22242ec402b8b4e 0x1fc00187c50abe 0x2ec5fe848700c2)) (q (w 0xbe22b8c390056 0xe63f8808f07a5 0xc200ac0150031 0xe5c5e84031805a) (w 0x10e2438024807b 0x13f4127821f0039 0x435b86b10d5e 0xc435d8007002a))) (q (q (w 0x7600c84570026 0x19a427988330d69 0x7435786b1005e 0xc435d80070002) (w 0x4c05c8a3d0012 0x645fe848708ae 0x65c01e84c8803b 0x263401c84fd0d6e)) (q (w 0x542438007003a 0x1aba00ac01908ae 0xc435d8015014a 0x4c00c84570002) (w 0x4ec5f88644802b 0x2b140a6875d0d5e 0x400a813302ae 0x1c00c848f0026))))) (q (q (q (q (w 0x761d38a26802b 0xe2017c70908c5 0x1b7a018c455131a 0x187201cc69b0232) (w 0xcc35b8363046a 0x1aec009824f0d5a 0x1c00c84fd063e 0x1ab408086ae807b)) (q (w 0xf600c8013007a 0x19fc34a86c10211 0x6400981010d5e 0xf601e86ad002a) (w 0xf4356807b180d 0x6401e8c270026 0x11e00a867e807b 0x1adc024c48700ad))) (q (q (w 0x1c00c84fd007a 0x2a7c3ff80408097 0x1a5a00ec487003a 0xa4c4a880e9075a) (w 0x93c53a816300a6 0xba444f8a828083 0x14c3ef804100ab 0x6427e803d0026)) (q (w 0x1ac4003824f0096 0xf414f801505ae 0x1063578047000e 0x94442288330ead) (w 0x1405e800280b3 0xc237801c8007 0x1643328327066a 0x48424786890d06)))) (q (q (q (w 0x2d0a002c31d0bca 0x1f7447985730706 0x13f4128841f1066 0x7406480e880b3) (w 0x14c02c86690006 0x14358831d0bca 0x121c02085e5005e 0x12c003803d002a)) (q (w 0x121c01880130032 0x1b8a001c04b0032 0x1a5a002c6a7051e 0x7636080e90c22) (w 0xa8400585071505 0x219413d80e90012 0x58c02a8293052a 0x93c2cf87df14ea))) (q (q (w 0xe3400e869b0d42 0xb427e8053000a 0x6402580030cfe 0xa7c00a82d70026) (w 0x1b62002c007007a 0x14376869d0d82 0x640258003005a 0x243435f40038026)) (q (w 0x14c4a580e90192 0x167c5f54005890e 0x16bc29087ad095a 0x179401780050dda) (w 0x54243867f0006 0x12c0168007007a 0x12c61380130032 0x23d435840038032)))))) (q (q (q (q (q (w 0x54001867f0266 0x2cf407c4005800e 0x1b5c08486e28017 0x84452d8342802b) (w 0x18741b182ef05fe 0x5457e84fd0266 0x560a880b509a2 0x2a54353824913d1)) (q (w 0x761278363066a 0x74371800b0d95 0x11c00a84550266 0x4c00c8003000a) (w 0x29401c400b800e 0x121c00980150016 0x11c00284550006 0x2e003801909fa))) (q (q (w 0x2c1d087b30899 0x11540018133090e 0x2e00c8047000a 0x2d3c36f801f0dfd) (w 0x115402180030266 0x1c00c8047000a 0x640028c270016 0x56c0268046800b)) (q (w 0x640018133000a 0x295a001c6b9000e 0x65c3ef88f506b6 0x1154021400589de) (w 0x1f7c1c785068017 0x5646680028027 0x1aec35681890d29 0xbe45ba86b28033)))) (q (q (q (w 0xc2a00ec0030032 0x541b282e91676 0x4fc09085db0b3a 0xc35980190d76) (w 0x74a00ac335003a 0x7635d867f1156 0x23ac07185150d75 0x1c0018567003a)) (q (w 0x1bd4289811e803b 0x159c47588c3003a 0x145407b401d8006 0x7435d8003000e) (w 0xc2b3801511d6 0x7e4f586d0802b 0x4cc048876d0d61 0xbe3d88014805b))) (q (q (w 0x7e366801f0da5 0x472018c2ff0a51 0xbe01786ad0066 0x1c01cc4ef0d6d) (w 0xbe01786b2807b 0x10649987ab0709 0x16cc1828a8d03d1 0x27ac36c404389ee)) (q (w 0x1a12023c79b0dba 0x1fa2025c6cb0002 0xc2f188431292 0x73410e81a280ab) (w 0x2f6202cc1690f16 0x16414385af060a 0x190c00185670086 0x79c31b86190c6a))))) (q (q (q (q (w 0x5600a8007005e 0x13e4021c0470d6d 0x5426f84ef0a02 0xbc00180070d5a) (w 0x11e02a86ae802b 0xbc00a80598d5a 0x8c2fa40158d66 0xbe5678a551752)) (q (w 0x1c0178a970d6d 0xbe00a83350006 0xbc0a28ac700bd 0x5419c8337000e) (w 0x30b42868bf4805f 0x1aec02ec5db119a 0xcd4001802f00bf 0x1861888a18805f))) (q (q (w 0x3403082ff13b9 0x18652a8197038e 0x125a033cbd90b69 0xd6460a84931876) (w 0xc44313865300ce 0x1ad2034c339066e 0x71c0c786b714a2 0x1a417f85b503fa)) (q (w 0x5401787b100c2 0x18600380030ace 0x65c1fa83930ef9 0x125c1f7873880d7) (w 0xcdc2d983590926 0x18401883910672 0x1a2018c015005e 0xbc01884f9145a)))) (q (q (q (w 0x5400380030ace 0x159c4758154805f 0xbc018c64d0006 0xcd4001805f000e) (w 0x17d402980f080c3 0x3c2011cacf0046 0xa9c01181cb0a02 0x2b3c27b8b811502)) (q (w 0x1a65ec85ae8047 0x71c0ba86130cb2 0x71a036c5b31692 0x1b42d98b4905b2) (w 0x16ba011ca930046 0x8c036c5b303fe 0x13e462c85ae8047 0x1a2037c0230a02))) (q (q (w 0x712034c5fb0ca6 0x1a40c88011001e 0x13e42d982db00de 0xc2b3806d0046) (w 0x1840178015000e 0xcd407f400f8d66 0x14ac2d74011801e 0x340ba86130cb2)) (q (w 0xd0c10e81c70396 0x159c2d982fb05de 0xf4c1ea8011000e 0x178424385d50b4e) (w 0xc007833512ea 0x87450886b6801b 0x342d982ef0686 0x121c2eb85490aa6))))))) (q (q (q (q (q (q (w 0xcd4001800f0bc2 0xec40c3400d8022 0x1b8c10782690023 0xc2b380070dae) (w 0x194c31981e6802b 0xf542b385b10a56 0x14e443a86d08047 0xa341ef8518805f)) (q (w 0x18600185e10d0e 0x83c36e850f0db1 0xbc49c806100a6 0x8740e381cb02c6) (w 0x163401182db03d2 0x17542d383d30b26 0x175c2a9801512ea 0x2a542f0848710e2))) (q (q (w 0x340018567066a 0x1b7a011c007001e 0x135450886d306ea 0xba416d81e9043a) (w 0x152400380230b66 0x21c42eb8553002a 0xcd454a85e1090e 0x36007800d0006)) (q (w 0xf542b388e90b5d 0x8c06086b68047 0x154c2d383d30d76 0x121c2eb85d50a92) (w 0xc4ba85e1152a 0xcd419b8339000e 0x1b7418380cc8047 0x154c1398bfd08ae)))) (q (q (q (w 0x17542d383d30bae 0xbe4ba85e1090e 0x26ca00dc01b0dbd 0x143c37b40538cd6) (w 0xe0416a80530016 0xbc00d82690b16 0x1c14f85b305d2 0x175c2a985930b1a)) (q (w 0x169c1e98539086a 0x121c43889750baa 0x13200dc0030bc2 0x111c1c283270266) (w 0xf7c13482e90d1e 0x30436f85b304e6 0x15244388a95000e 0x169c1e985d70aa6))) (q (q (w 0x25d42f084870baa 0x1aec00dc01b0006 0x3c0068023152a 0x16345f9400d866a) (w 0x1cc2ea84e51052 0x25d42f08007090e 0x21c2011c4df0006 0x7cc017c5e1090e)) (q (w 0xcd40078023001a 0x4fc00c400d8006 0x3e00186b306c6 0x3c011c2fb007d) (w 0x136006836306be 0x1abc4fd8c0301ed 0xc003801d0d76 0x1edc01384c8803b))))) (q (q (q (q (w 0x13dc0c984d50396 0x13435740279526 0x1c01386b680df 0x1ab2013c00311da) (w 0x1acc013805580aa 0x9e026801d00de 0x64c0b483b518b1 0x2a4c27b82890b5e)) (q (w 0x124400185670d6e 0x4cc020847d000e 0xc2f1847d0926 0x9c03786b300aa) (w 0x1ada013c04d003a 0x1aec4f8805594ae 0x1c006800300df 0x14845708c0680e3))) (q (q (w 0x15c35b88df0b5e 0xbec00182a50192 0x34003835f00e2 0xcf42d74075804e) (w 0x324016838d0822 0xdc24880b9054a 0xd8c01a835f05f6 0xf4c359802d87aa)) (q (w 0x1d423e848d0916 0x34001856700e2 0x224c2eb4035804e 0x1a038c8cd14ae) (w 0x2a02037c00300de 0x253203ac2a309ee 0x38c1e9850f00a6 0x15642c685930b4e)))) (q (q (q (w 0x42eb85d50d1e 0x1c36f85e311f6 0x2b843ca40538006 0x23b446f85af0a42) (w 0xa94064807500a6 0xc52b86b31526 0x9c01a806f000e 0x2b3c03a4053801a)) (q (w 0x1abc2f1804080ef 0x124c0998a570d6e 0x11f4003800d0006 0xd403780530d66) (w 0x3a013c00d004e 0xd2c371400f801a 0x226435740358dae 0x3e013800f0083))) (q (q (w 0x1041b1802306bd 0x3e013800d001e 0x25bc2a488a10d6d 0x176c2d080071196) (w 0x1d341e940238006 0x30b4011848b006e 0xf82011c0030bb6 0x301c01bca511592)) (q (w 0xc02b86b711be 0x14e0648007053e 0x1234245802d07a5 0x1aec152805308fa) (w 0x9c00185670046 0x341af82e906c6 0x1a016c6b3001e 0x1de435d405380aa)))))) (q (q (q (q (q (w 0x159c47580530aa6 0x17a443b40538006 0x217c29c858707ba 0xdc4d1805b0e12) (w 0x295c151818f0d6e 0x159c4758007053e 0x122c2e783d30006 0x238a029c053091a)) (q (w 0xdc46f87950002 0xa7c0018a570d6e 0x1560648007001a 0x1c2442f840f08c1) (w 0x173c357849107a6 0x11f42e5848d0916 0x14c03b82a500aa 0x1c013800d0006))) (q (q (w 0x3e359802d001e 0xcc35d80230d59 0xba417f82f70d66 0x3c006836306be) (w 0x1644f0801c8047 0x9e00780230d66 0x1b4016c05300dd 0x9c011800f001a)) (q (w 0xc1a2835e801f 0x1002011c00f001a 0xa52013c4870bc2 0x16a449a82d70e92) (w 0x174459084570b2a 0xf4c2158559101e 0x21bc514802705ca 0xd7c099803305d2)))) (q (q (q (w 0x1c00185e106c6 0x2fec24385ad06aa 0xce006800f0046 0x9c2a98a290d45) (w 0x14e24385e10bae 0x8cc37480130d1d 0x4ac2f0826b0d46 0xaa009c30105d2)) (q (w 0xf4a02ac487177a 0x11a4106841d07f6 0xa543a4818b03d6 0x15422b82d71116) (w 0x25bc59085950b52 0x17842a98a25006e 0xc040298013090e 0x1784154802317f6))) (q (q (w 0x4cc14f83550006 0xcc1af82e906c6 0x4e0068007001e 0xbc2eb85530029) (w 0x121c00185e1119a 0x25ac4b48794802b 0x121c2f0804f0d8e 0x8c01a80148047)) (q (w 0x9cc16740158006 0x80436c4033890e 0x1b7c01ac69b0a9e 0x121c2f085d70aa6) (w 0x1a64008820e809f 0x184027826907be 0x8c2b38aab0066 0xbc4ba8015000e))))) (q (q (q (q (w 0x17842eb8553004e 0x12a008c003090e 0xea013c0e103b2 0x25d42a7842d1596) (w 0x16542eb8553005e 0xee2f084870baa 0x1a6c45d8a9315b1 0x5436586df0076)) (q (w 0x442a4802f03e6 0x121c2f085d70aa6 0x3c00980070006 0xe14099836c8077) (w 0x210c134831b064e 0x1c00880270076 0x4c24385e1005e 0x89a013c003001e))) (q (q (w 0xcc58484a504d6 0x121c2f0845705ce 0x1b7c01a8686805f 0xf9a01ac4870bc2) (w 0xd34134803b85aa 0xbc01a834b0e12 0x1c00180230bc2 0xcc015402f802a)) (q (w 0x121c4b7845705ce 0xd3401d402b8bc2 0xac3ca834b1266 0xbc0398b930a06) (w 0x8c24385e11556 0x5600a80070006 0x2264011c0130d5d 0x6c0384027804e)))) (q (q (q (w 0xc2f08007090e 0x24cc1a6846c8037 0x154c51280230e12 0xa7c154801b0d6e) (w 0x3c2f08013004e 0x3e0068003000e 0x7a009c0070072 0x13bc26f80030086)) (q (w 0x6e00384f90a02 0x6a00fc79b0d5d 0xa8a011c00f009a 0x1a013ca51031e) (w 0xc01e80270c46 0x36011800f001a 0x4a011c0010d19 0x3c26f800d00e6))) (q (q (w 0x27439a400d8006 0x64001400f89ee 0x159c007401392ee 0x4c122823d0962) (w 0x3e003800d0006 0x26d200cc00300be 0x1b5c6018a4105d2 0x1aea013c4b10ace)) (q (w 0xcd401387551156 0x3c00186b30032 0x108c20883ca801f 0x19c1ae8c15092e) (w 0x17ec31386490ca6 0x1acc00cc8b70c4a 0x159c258823d048a 0x34003824d0006)))))))) (q (q (q (q (q (q (w 0x159c0344027801e 0x13dc00681f70006 0x1b7c0a788e48057 0xba431586770d46) (w 0xc015823f0b66 0x1c555800d0476 0x12c402c802b8082 0x9e3598027003a)) (q (w 0x20c1e985cf0405 0x30b402e859d0a1a 0xc00986bb0bb6 0x4e1aa8027095e) (w 0x1c5c324803f0845 0x22dc3d88391071a 0x91411e824d0032 0x1c00986b3005f))) (q (q (w 0x4e00680030ace 0xae003864d0055 0xce07180470095 0x7435980070056) (w 0x28da009c0270026 0x6437f40278bb6 0x91433b843f004e 0x6c378824d047a)) (q (w 0x13bc27c84e51052 0x159c003801309be 0x4e006823b0006 0xcd41ad81b10d75) (w 0x1c006800314ae 0x3dc003401b8d6e 0x4c00d86b2804f 0x17c01880068037)))) (q (q (q (w 0x6c009802d066a 0x1ec419f401b8006 0x2b3c27b80750432 0x1ac35b402b83ee) (w 0x93411e80190722 0xc2b3800d03ee 0x22142d94031800e 0x7dc0cb821b0546)) (q (w 0x1c00680310d6e 0x4e009801b0d66 0x7dc126823d0031 0x4e01e80128033) (w 0x14421c838d0ce9 0xf4c29a88ff0b0e 0x8ec2ed8c2d1492 0x1aec0018553001a))) (q (q (w 0x3c009824d12ee 0x154c014800d000e 0x3e00e80030026 0x14d41ae89ff0b0d) (w 0xcd423e83d30382 0x27c404188cb1492 0x154c11d85db185a 0x4c00680030d76)) (q (w 0xb200dc007001e 0xc009801b1532 0xf4a007c6b3001e 0x6e2c685a7120a) (w 0x12441e9840f0b09 0x7e200ec47d0916 0x16b4356879b0036 0x154c2818555003a))))) (q (q (q (q (w 0xc006823b0026 0x6c00f80368037 0x1c006800f005e 0xc00985030ace) (w 0x6c01980270037 0xc2b38007005e 0x16ca00dc00f001a 0x19241c6842306ba)) (q (w 0x6445b86250722 0x660fb824d047a 0xac00987a715c1 0x1c006800f0036) (w 0x8c36e401d8006 0x14241d08062803f 0x82011c6870db2 0x434489010a12))) (q (q (w 0x38c00f838d0046 0x6c0158019003a 0x340018567000e 0x2202000c00f0026) (w 0x4359400f85f6 0x25ac013859c8003 0x400186c7008a 0x289423640138d76)) (q (w 0x660f585e10aa6 0x158200dc7b10025 0x19c40bf869d153e 0x1784006823b000e) (w 0x7600084870006 0xe6a00fc5330f5d 0x8a42b08ae908e2 0x16b42f0866d0882)))) (q (q (q (w 0x1b043334021890e 0x76447a867e8047 0x93400d8021002e 0x3411d801306aa) (w 0x5e00380010006 0x93400986c10039 0x5c00ec00d000e 0xb242f085330f5e)) (q (w 0xd54003824d0042 0x3411d80010026 0x5e35a801b0006 0x24040806511b5) (w 0x24644088023146a 0x742a7843b08aa 0x8416481eb071a 0xc2f0823b001e))) (q (q (w 0x9341aa80130b5a 0x4243800d000e 0x26ec6034009802e 0x1cc281800d0476) (w 0x24007c0030002 0x115c01286768013 0x121c00380031416 0xaa41ab85b2802f)) (q (w 0x1435b401b8d1e 0x4c00185e10036 0x1c1268009002e 0x163588001001a) (w 0x142a7800b0d45 0x2400980030d82 0x24d2002c0070002 0x13741d383d3086a)))))) (q (q (q (w 0x175c2c9879f045a 0x154c512896f0032 0xc2f0823b000a 0x4243800d0026) (w 0x2582002c009053e 0x140403986e90f4e 0x8ec00284df09de 0x4c00080030bc2)) (q (w 0x42002c00d000e 0x210c3574009802a 0x1400484870d5a 0x2004c0030002) (w 0x2435b80070092 0x1b7c00f88fa8013 0x2427784e51052 0x17840028487001e))) (w 0x1c006823b0002 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h15 h28 h44 h46 h60 h64 h79 h81 h106 h127 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u41 := (R (R (R (R (R u42 (R Z2140 u10 10) 42) u44 44) u46 46) u58 58) u170 170)
  have u34 := (R (R (R (R (R u42 (R Z2143 u10 10) 42) u44 44) u46 46) u58 58) u170 170)
  have u59 := (R u57 (R u41 Z2921 41) 57)
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u98 := (R u34 Z1712 34)
  have u105 := (R u41 Z2064 41)
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have u107 := (R (R (R Z3971 u15 15) u43 43) u79 79)
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R u85 Z1103 85),(R u101 Z1995 101),Z3327⟩,⟨Z285,(R u121 Z1280 121),(R u107 Z2409 107),Z3922⟩,⟨Z604,Z1516,(R u60 Z2667 60),Z4163⟩,⟨Z925,Z1654,Z2906,Z925⟩⟩,⟨⟨Z88,(R u21 Z1144 21),Z2031,Z3521⟩,⟨Z401,Z1358,Z2482,Z3953⟩,⟨Z671,Z1540,Z2753,Z671⟩,⟨(R Z959 u17 17),(R u107 Z1799 107),(R u127 (R u121 Z3132 121) 127),(R Z959 u17 17)⟩⟩,⟨⟨Z141,Z1189,Z2057,Z3645⟩,⟨(R Z508 u106 106),Z1423,(R Z2593 u98 98),Z4022⟩,⟨Z794,(R (R Z1578 u15 15) u63 63),Z2799,Z794⟩,⟨Z990,(R Z1867 u98 98),Z3209,Z990⟩⟩,⟨⟨Z178,Z1219,(R u101 Z2311 101),Z3866⟩,⟨Z565,(R u85 Z1482 85),Z2648,Z4075⟩,⟨(R Z827 u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2851,(R Z827 u79 79)⟩,⟨Z1039,(R u101 Z1935 101),(R u127 Z3298 127),Z1039⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1107 85),(R u101 Z1999 101),Z3427⟩,⟨Z293,(R (R (R (R (R Z1312 u10 10) u25 25) u28 28) u58 58) u154 154),(R u127 Z2416 127),Z3928⟩,⟨Z612,Z1520,Z2679,Z612⟩,⟨Z929,Z1658,Z2910,Z929⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),Z2044,Z3545⟩,⟨Z405,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2486,(R (R Z3963 u15 15) u79 79)⟩,⟨Z718,Z1544,Z2771,Z718⟩,⟨Z969,(R u107 Z1809 107),(R u127 (R u121 Z3144 121) 127),Z969⟩⟩,⟨⟨Z155,Z1196,(R u107 Z2214 107),Z3668⟩,⟨Z512,Z1431,(R (R (R Z2618 u49 49) u59 59) u179 179),Z4032⟩,⟨Z814,Z1584,Z2806,Z814⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u127 Z3246 127),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z182,Z1223,Z2358,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1500,Z2653,Z4107⟩,⟨Z898,Z1635,Z2862,Z898⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1957 u98 98),Z3305,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),(R u85 Z1112 85),Z2016,Z3495⟩,⟨Z333,Z1331,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3936⟩,⟨Z616,Z1529,Z2686,Z616⟩,⟨Z941,(R u42 (R u34 Z1729 34) 42),(R u121 Z2934 121),Z941⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1168 85),Z2049,Z3602⟩,⟨Z486,Z1384,Z2541,(R (R Z3969 u15 15) u79 79)⟩,⟨Z723,Z1550,Z2791,Z723⟩,⟨Z979,Z1818,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z979⟩⟩,⟨⟨Z160,Z1201,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3756⟩,⟨Z541,(R Z1442 u124 124),Z2630,Z4057⟩,⟨Z818,(R u127 Z1597 127),(R (R Z2832 u53 53) u63 63),Z818⟩,⟨Z1025,(R u101 Z1895 101),(R u127 (R Z3258 u123 123) 127),Z1025⟩⟩,⟨⟨Z186,Z1227,Z2370,Z3906⟩,⟨Z594,Z1506,(R u60 Z2658 60),Z4134⟩,⟨(R Z904 u17 17),Z1641,(R (R Z2881 u64 64) u184 184),(R Z904 u17 17)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1961 37),Z3317,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u21 Z1131 21),Z2025,Z3503⟩,⟨Z353,Z1338,Z2468,Z3945⟩,⟨(R (R Z665 u69 69) u79 79),Z1536,(R Z2695 u124 124),(R (R Z665 u69 69) u79 79)⟩,⟨Z946,Z1771,(R (R u121 (R Z2945 u105 105) 121) u123 123),Z946⟩⟩,⟨⟨(R u65 Z128 65),Z1180,Z2053,Z3613⟩,⟨Z497,(R Z1392 u123 123),Z2589,(R (R Z3977 u15 15) u79 79)⟩,⟨Z790,Z1558,Z2795,Z790⟩,⟨(R Z983 u81 81),Z1849,Z3205,(R Z983 u81 81)⟩⟩,⟨⟨Z174,Z1214,(R u107 Z2258 107),Z3817⟩,⟨(R u107 Z548 107),Z1447,(R Z2644 u123 123),Z4067⟩,⟨Z822,Z1609,(R u127 Z2840 127),Z822⟩,⟨Z1035,(R u37 Z1908 37),(R u127 (R Z3263 u123 123) 127),Z1035⟩⟩,⟨⟨Z191,(R u121 Z1268 121),(R Z2377 u106 106),Z3914⟩,⟨Z600,Z1512,(R u60 Z2662 60),Z4144⟩,⟨Z921,Z1647,Z2888,Z921⟩,⟨(R u21 Z1080 21),(R u37 Z1973 37),Z3322,(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1104 85),(R u101 Z1996 101),Z3328⟩,⟨Z287,Z1288,(R u127 Z2411 127),Z3923⟩,⟨Z605,Z1517,Z2674,Z605⟩,⟨Z926,Z1655,Z2907,Z926⟩⟩,⟨⟨(R u1 Z90 1),(R Z1154 u151 151),Z2034,Z3522⟩,⟨Z402,(R (R (R (R Z1363 u25 25) u28 28) u59 59) u155 155),Z2483,Z3954⟩,⟨Z700,Z1541,Z2764,Z700⟩,⟨(R Z962 u17 17),(R u107 Z1800 107),(R u121 Z3137 121),(R Z962 u17 17)⟩⟩,⟨⟨Z149,Z1191,Z2058,Z3661⟩,⟨(R Z509 u106 106),Z1425,Z2594,Z4025⟩,⟨Z795,(R (R Z1579 u15 15) u63 63),(R Z2802 u117 117),Z795⟩,⟨Z995,(R Z1868 u98 98),Z3210,Z995⟩⟩,⟨⟨Z179,Z1220,(R u101 Z2317 101),Z3868⟩,⟨Z570,(R u85 Z1487 85),(R u60 Z2649 60),Z4077⟩,⟨Z883,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u127 Z2852 127),Z883⟩,⟨Z1040,(R u101 Z1939 101),(R u127 Z3299 127),Z1040⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1108 85),(R u101 Z2000 101),Z3428⟩,⟨(R Z295 u69 69),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u127 (R u107 Z2420 107) 127),Z3931⟩,⟨Z613,Z1521,Z2680,Z613⟩,⟨(R Z932 u81 81),(R u42 (R u34 Z1723 34) 42),Z2911,(R Z932 u81 81)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),Z2045,Z3546⟩,⟨(R u65 Z434 65),Z1373,Z2487,(R (R Z3964 u15 15) u79 79)⟩,⟨Z719,Z1545,(R Z2776 u53 53),Z719⟩,⟨Z970,Z1810,(R u121 Z3150 121),Z970⟩⟩,⟨⟨Z156,Z1197,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3670⟩,⟨Z520,Z1432,(R (R Z2619 u59 59) u179 179),Z4050⟩,⟨Z815,(R u127 Z1586 127),Z2812,Z815⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45) u53 53),(R u127 Z3247 127),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z183,Z1224,Z2359,Z3900⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1501,Z2654,Z4110⟩,⟨Z899,Z1636,Z2863,Z899⟩,⟨(R u85 Z1060 85),Z1958,Z3306,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1128,Z2017,Z3496⟩,⟨Z336,Z1335,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3938⟩,⟨Z617,Z1530,Z2689,Z617⟩,⟨Z943,(R u42 (R u34 Z1732 34) 42),(R u121 Z2939 121),Z943⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1169 85),Z2050,Z3606⟩,⟨Z488,(R Z1389 u123 123),(R u34 Z2560 34),(R (R Z3972 u15 15) u79 79)⟩,⟨Z777,Z1551,Z2792,Z777⟩,⟨Z980,(R u34 Z1822 34),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z980⟩⟩,⟨⟨Z161,Z1202,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3810⟩,⟨(R u107 Z542 107),(R Z1443 u124 124),Z2639,Z4058⟩,⟨Z819,(R Z1600 u79 79),(R u127 Z2837 127),Z819⟩,⟨Z1027,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u127 (R Z3259 u123 123) 127),Z1027⟩⟩,⟨⟨Z187,Z1230,Z2371,Z3909⟩,⟨Z596,Z1507,Z2659,Z4137⟩,⟨(R Z906 u17 17),Z1642,(R (R Z2884 u64 64) u184 184),(R Z906 u17 17)⟩,⟨Z1076,(R u37 Z1969 37),Z3318,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1133 21),Z2028,Z3505⟩,⟨Z384,Z1339,Z2474,Z3946⟩,⟨(R (R Z666 u69 69) u79 79),Z1537,(R Z2697 u124 124),(R (R Z666 u69 69) u79 79)⟩,⟨Z954,Z1775,(R u121 Z2977 121),Z954⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2054,Z3632⟩,⟨Z499,(R Z1393 u123 123),(R Z2590 u98 98),(R (R Z3979 u15 15) u79 79)⟩,⟨Z791,(R Z1575 u63 63),Z2796,Z791⟩,⟨(R Z985 u81 81),Z1853,Z3206,(R Z985 u81 81)⟩⟩,⟨⟨Z175,Z1215,Z2267,Z3823⟩,⟨(R u107 Z554 107),(R u21 Z1449 21),(R Z2645 u123 123),Z4070⟩,⟨Z823,Z1614,(R u127 Z2841 127),Z823⟩,⟨Z1036,(R u37 (R u34 Z1911 34) 37),(R u127 Z3292 127),Z1036⟩⟩,⟨⟨Z192,(R u121 Z1271 121),(R Z2380 u106 106),Z3916⟩,⟨Z601,Z1513,(R u60 Z2664 60),Z4146⟩,⟨Z922,Z1648,Z2889,Z922⟩,⟨(R u21 Z1081 21),(R u101 Z1985 101),Z3323,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1105 85),(R u101 Z1997 101),Z3351⟩,⟨Z288,(R (R (R (R Z1310 u25 25) u28 28) u58 58) u154 154),(R u107 Z2413 107),Z3924⟩,⟨Z606,Z1518,Z2676,Z606⟩,⟨Z927,Z1656,Z2908,Z927⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1156 85),Z2042,Z3524⟩,⟨Z403,(R (R (R (R Z1364 u25 25) u28 28) u59 59) u155 155),Z2484,Z3957⟩,⟨Z710,Z1542,Z2767,Z710⟩,⟨Z967,Z1801,(R u121 Z3138 121),Z967⟩⟩,⟨⟨Z150,Z1193,Z2060,Z3663⟩,⟨(R Z510 u106 106),Z1426,(R (R (R Z2615 u49 49) u59 59) u179 179),Z4026⟩,⟨Z796,Z1580,(R Z2803 u117 117),Z796⟩,⟨(R (R Z1010 u28 28) u148 148),Z1869,(R u127 Z3239 127),(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨Z180,Z1221,(R u101 Z2322 101),Z3895⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),(R u85 Z1493 85),Z2651,Z4105⟩,⟨Z894,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2855 u117 117),Z894⟩,⟨Z1041,(R u101 Z1940 101),(R u127 Z3300 127),Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2009,Z3488⟩,⟨(R Z297 u69 69),Z1322,(R u127 (R u107 Z2425 107) 127),Z3932⟩,⟨Z614,Z1525,Z2683,Z614⟩,⟨(R Z933 u81 81),(R u42 (R u34 Z1726 34) 42),(R u121 Z2931 121),(R Z933 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1166 85),Z2046,Z3598⟩,⟨(R u65 Z443 65),Z1375,(R u121 Z2516 121),(R (R Z3965 u15 15) u79 79)⟩,⟨Z721,Z1546,(R Z2778 u53 53),Z721⟩,⟨Z971,(R u107 Z1811 107),Z3158,Z971⟩⟩,⟨⟨Z158,Z1199,(R u107 (R Z2218 u105 105) 107),Z3694⟩,⟨(R (R (R Z534 u9 9) u15 15) u43 43),Z1434,Z2626,Z4053⟩,⟨Z816,(R u127 Z1588 127),Z2813,Z816⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1889 101),(R u127 Z3252 127),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z184,Z1225,Z2365,Z3902⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1503,(R u60 Z2655 60),Z4112⟩,⟨Z901,Z1638,Z2875,Z901⟩,⟨(R u85 Z1062 85),(R u37 Z1959 37),Z3310,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1129,Z2019,Z3498⟩,⟨(R (R Z350 u69 69) u79 79),Z1336,(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3940 u15 15) u79 79)⟩,⟨Z651,Z1532,Z2692,Z651⟩,⟨Z944,(R u34 (R Z1735 u33 33) 34),(R u121 Z2941 121),Z944⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1170 85),Z2051,Z3608⟩,⟨Z491,(R Z1390 u123 123),(R (R (R Z2563 u49 49) u58 58) u178 178),(R (R Z3973 u15 15) u79 79)⟩,⟨Z788,Z1553,Z2793,Z788⟩,⟨Z981,(R u34 Z1831 34),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z981⟩⟩,⟨⟨Z164,Z1206,(R u107 Z2254 107),Z3811⟩,⟨Z546,(R Z1444 u124 124),(R Z2641 u123 123),Z4061⟩,⟨Z820,Z1606,Z2838,Z820⟩,⟨Z1030,Z1905,(R u127 (R Z3260 u123 123) 127),Z1030⟩⟩,⟨⟨Z189,Z1231,Z2375,Z3910⟩,⟨Z597,Z1510,Z2660,Z4139⟩,⟨(R Z908 u17 17),Z1644,(R (R Z2885 u64 64) u184 184),(R Z908 u17 17)⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),Z3319,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u21 Z1140 21),Z2029,Z3517⟩,⟨Z396,Z1340,Z2475,Z3949⟩,⟨(R (R Z668 u69 69) u79 79),Z1538,(R Z2698 u124 124),(R (R Z668 u69 69) u79 79)⟩,⟨Z956,(R (R Z1787 u33 33) u43 43),(R u121 Z2979 121),Z956⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2055,Z3635⟩,⟨Z502,Z1421,(R Z2591 u98 98),Z4018⟩,⟨Z792,(R (R Z1576 u15 15) u63 63),Z2797,Z792⟩,⟨(R Z988 u81 81),(R Z1865 u98 98),Z3207,(R Z988 u81 81)⟩⟩,⟨⟨Z176,Z1216,(R (R Z2275 u106 106) u124 124),Z3825⟩,⟨(R u107 Z558 107),(R u85 Z1475 85),(R Z2646 u123 123),Z4071⟩,⟨(R Z824 u79 79),Z1620,(R u127 Z2849 127),(R Z824 u79 79)⟩,⟨Z1037,(R u101 Z1933 101),(R u127 Z3293 127),Z1037⟩⟩,⟨⟨Z193,(R u121 Z1274 121),Z2382,Z3918⟩,⟨Z602,Z1514,(R u60 Z2665 60),Z4150⟩,⟨Z923,Z1650,Z2897,Z923⟩,⟨(R u21 Z1083 21),(R u101 Z1987 101),Z3325,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u101 Z1998 101),Z3424⟩,⟨Z291,(R (R (R (R (R Z1311 u10 10) u25 25) u28 28) u58 58) u154 154),(R u127 (R u107 Z2414 107) 127),Z3925⟩,⟨Z609,Z1519,Z2677,Z609⟩,⟨Z928,Z1657,Z2909,Z928⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1157 85),Z2043,Z3525⟩,⟨Z404,(R (R (R (R Z1365 u25 25) u28 28) u59 59) u155 155),Z2485,Z3959⟩,⟨Z715,Z1543,Z2768,Z715⟩,⟨Z968,(R u107 Z1808 107),(R u127 (R u121 Z3143 121) 127),Z968⟩⟩,⟨⟨Z151,Z1195,(R u107 Z2203 107),Z3665⟩,⟨(R Z511 u106 106),Z1428,(R (R (R Z2616 u49 49) u59 59) u179 179),Z4027⟩,⟨Z797,(R u127 Z1583 127),(R Z2804 u117 117),Z797⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1870 u98 98),(R u127 Z3245 127),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z181,Z1222,(R Z2325 u105 105),Z3896⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1496,(R u60 Z2652 60),Z4106⟩,⟨Z897,Z1634,Z2859,Z897⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),Z3304,(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),(R u85 Z1111 85),Z2011,Z3491⟩,⟨(R Z298 u69 69),Z1325,Z2435,Z3933⟩,⟨Z615,Z1527,Z2685,Z615⟩,⟨Z936,(R u42 (R u34 Z1727 34) 42),(R u121 Z2932 121),Z936⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1167 85),Z2048,Z3601⟩,⟨(R Z455 u105 105),Z1381,(R (R (R Z2537 u81 81) u97 97) u117 117),(R (R Z3966 u15 15) u79 79)⟩,⟨Z722,Z1547,Z2790,Z722⟩,⟨Z972,(R Z1814 u97 97),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),Z972⟩⟩,⟨⟨Z159,Z1200,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3752⟩,⟨(R (R (R Z538 u9 9) u15 15) u43 43),Z1437,Z2627,Z4056⟩,⟨Z817,(R u127 Z1592 127),(R (R Z2830 u53 53) u63 63),Z817⟩,⟨Z1017,(R u101 Z1891 101),(R u127 Z3257 127),Z1017⟩⟩,⟨⟨Z185,Z1226,Z2369,Z3903⟩,⟨Z592,Z1504,(R u60 Z2656 60),Z4133⟩,⟨Z903,Z1640,(R (R Z2880 u64 64) u184 184),Z903⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R Z3316 u124 124),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1130 21),Z2022,Z3501⟩,⟨(R (R Z352 u69 69) u79 79),Z1337,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3943⟩,⟨Z654,Z1533,(R Z2694 u124 124),Z654⟩,⟨Z945,Z1765,(R u121 Z2943 121),Z945⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1171 85),Z2052,Z3610⟩,⟨Z496,(R Z1391 u123 123),(R Z2588 u98 98),(R (R Z3974 u15 15) u79 79)⟩,⟨Z789,Z1554,Z2794,Z789⟩,⟨Z982,(R (R Z1843 u44 44) u164 164),Z3193,Z982⟩⟩,⟨⟨Z172,Z1213,(R u107 Z2256 107),Z3816⟩,⟨(R u107 Z547 107),(R Z1445 u124 124),(R Z2642 u123 123),Z4063⟩,⟨Z821,Z1608,Z2839,Z821⟩,⟨Z1033,(R u37 (R u34 Z1906 34) 37),(R u127 (R Z3262 u123 123) 127),Z1033⟩⟩,⟨⟨Z190,(R u121 Z1265 121),(R Z2376 u106 106),Z3911⟩,⟨Z598,Z1511,(R u60 Z2661 60),Z4141⟩,⟨Z920,Z1646,Z2886,Z920⟩,⟨(R u21 Z1078 21),(R u37 Z1972 37),Z3321,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u21 Z1142 21),Z2030,Z3519⟩,⟨Z400,Z1341,Z2478,Z3952⟩,⟨(R (R Z670 u69 69) u79 79),Z1539,(R Z2699 u124 124),(R (R Z670 u69 69) u79 79)⟩,⟨(R Z957 u17 17),(R u107 Z1796 107),(R u121 Z2981 121),(R Z957 u17 17)⟩⟩,⟨⟨Z139,Z1188,Z2056,Z3639⟩,⟨(R Z507 u106 106),Z1422,(R Z2592 u98 98),Z4019⟩,⟨Z793,(R (R Z1577 u15 15) u63 63),Z2798,Z793⟩,⟨Z989,(R Z1866 u98 98),Z3208,Z989⟩⟩,⟨⟨Z177,Z1217,(R u101 Z2304 101),Z3854⟩,⟨(R Z559 u79 79),(R u85 Z1481 85),Z2647,Z4072⟩,⟨(R Z825 u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u127 Z2850 127),(R Z825 u79 79)⟩,⟨Z1038,(R u101 Z1934 101),(R u127 Z3294 127),Z1038⟩⟩,⟨⟨Z284,(R u121 Z1277 121),(R (R (R (R Z2408 u15 15) u43 43) u45 45) u63 63),(R (R Z3919 u15 15) u79 79)⟩,⟨Z603,Z1515,Z2666,Z4152⟩,⟨Z924,Z1653,Z2901,Z924⟩,⟨(R u21 Z1085 21),(R u101 Z1988 101),Z3326,(R u21 Z1085 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
