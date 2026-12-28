import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2755172 : Store4 := (node (node (node (node (node (lf 141839281733636) (lf 12819226767) (lf 1892455) (lf 86871082516496)) (node (lf 17043571204103) (lf 12685058221) (lf 1085498367919390896) (lf 1335396)) (node (lf 119307280490633) (lf 1679555) (lf 8389599345) (lf 16644923512)) (node (lf 55528894275589) (lf 123709622509721) (lf 3211591) (lf 55528894275589))) (node (node (lf 2483200005) (lf 1080961229026328720) (lf 16108036326) (lf 10939990040)) (node (lf 936845489248256136) (lf 8523341855) (lf 17114800375) (lf 12080472116)) (node (lf 51129237069837) (lf 14832771277) (lf 3514795) (lf 51129237069837)) (node (lf 162730942447652) (lf 6241755165) (lf 3391829) (lf 162730942447652))) (node (node (lf 10134560903) (lf 9002857885867424645268) (lf 139104396091565) (lf 13087506460)) (node (lf 99516339626131) (lf 12752224440) (lf 1121530463204868280) (lf 15034138720)) (node (lf 86441664369572614550765582) (lf 13893165199) (lf 3522847) (lf 86441664369572614550765582)) (node (lf 1053944579064430754) (lf 123710025195735) (lf 3539301) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 12819325083) (lf 140203773452495) (lf 10604019742)) (node (lf 118207768879239) (lf 1468229558850871302) (lf 2089087) (lf 139653010145376)) (node (lf 18143888220177) (lf 123709085556881) (lf 3375413) (lf 18143888220177)) (node (lf 15906218125) (lf 6510338129) (lf 3449251) (lf 15906218125)))) (node (node (node (lf 1597573) (lf 1450033) (lf 1612349146650951718) (lf 14362476560)) (node (lf 96217938927759) (lf 16980091053) (lf 2056437) (lf 16107462768)) (node (lf 972861642219094152) (lf 1794255) (lf 1729451534465237088) (lf 17047576702)) (node (lf 98967120789636) (lf 136354006220952) (lf 3408201) (lf 98967120789636))) (node (node (lf 10000343173) (lf 1482805) (lf 909419) (lf 123155503644696)) (node (lf 10403111059) (lf 12819226783) (lf 17114783959) (lf 138550545711156)) (node (lf 103914386186389) (lf 14832738445) (lf 3244301) (lf 103914386186389)) (node (lf 483373) (lf 139103053766813) (lf 3318163) (lf 483373))) (node (node (lf 13355901063) (lf 170428463366166) (lf 1135037413930401964) (lf 126454307012636)) (node (lf 99516339626117) (lf 1630403) (lf 17114816731) (lf 1925334)) (node (lf 855771350710796430) (lf 1712209) (lf 3457321) (lf 855771350710796430)) (node (lf 7315267629) (lf 140202833862871) (lf 3506535) (lf 7315267629))) (node (node (lf 24740957921293) (lf 68723570860085) (lf 1974385) (lf 131951999451166)) (node (lf 963857191810515078) (lf 963883583311200390) (lf 1720444884026638398) (lf 16107044964)) (node (lf 303139) (lf 1080978823360118928) (lf 3522869) (lf 303139)) (node (lf 4228259887) (lf 123710025212121) (lf 3187075) (lf 4228259887)))) (node (node (node (lf 1335443) (lf 11216124826914795126800) (lf 131407143297191) (lf 15771762704)) (node (lf 927837191354310790) (lf 139100905971869) (lf 2023651) (lf 16912769148)) (node (lf 32437673631771) (lf 1053962173398220994) (lf 3227907) (lf 138555109113976)) (node (lf 843815) (lf 14832853147) (lf 3539273) (lf 843815))) (node (node (lf 11074183301) (lf 169328347742228) (lf 2056427) (lf 15771828248)) (node (lf 1946361877) (lf 140200551768223) (lf 136905775456441) (lf 1597540)) (node (lf 990895282651873420) (lf 7449731143) (lf 3408153) (lf 990895282651873420)) (node (lf 1417379) (lf 139103053652125) (lf 3490145) (lf 1417379))) (node (node (lf 1677795335) (lf 136901614280857) (lf 69826438291535) (lf 136349911810076)) (node (lf 2080579607) (lf 827461) (lf 1711436585126035516) (lf 17047404670)) (node (lf 999903581552427150) (lf 7584096337) (lf 3244331) (lf 999903581552427150)) (node (lf 11879686309) (lf 140202833862815) (lf 3244397) (lf 11879686309))) (node (node (lf 95117487743109) (lf 68723570745373) (lf 7584194609) (lf 12080021539)) (node (lf 18143619768329) (lf 180325276237892) (lf 1148555359906676926) (lf 15772467302)) (node (lf 1466531) (lf 122610110881943) (lf 3506487) (lf 1466531)) (node (lf 7449600047) (lf 123709958095064) (lf 3441021) (lf 7449600047)))) (node (node (node (lf 872488965) (lf 11879686289) (lf 9076843046387410583718) (lf 139647641436176)) (node (lf 97316511015049) (lf 4228341791) (lf 1126035163149254834) (lf 14362771508)) (node (lf 981871590655615122) (lf 6241755205) (lf 3326211) (lf 981871590655615122)) (node (lf 3288653861) (lf 6510321741) (lf 3293515) (lf 3288653861))) (node (node (lf 2617434119) (lf 9002857885867424759972) (lf 68726792429645) (lf 139648178307096)) (node (lf 3557007381) (lf 12819308721) (lf 1121531563521933528) (lf 16107724912)) (node (lf 34636696870935) (lf 16040730831) (lf 3522841) (lf 34636696870935)) (node (lf 1532079) (lf 1826911) (lf 3391845) (lf 1532079))) (node (node (lf 1677860873) (lf 4228358203) (lf 132507192058063) (lf 98966650126366)) (node (lf 87421443301523) (lf 6778560517) (lf 1139548161054572732) (lf 15772418144)) (node (lf 53328528793629) (lf 132506252353743) (lf 3211569) (lf 53328528793629)) (node (lf 11611185293) (lf 122609976598687) (lf 3482023) (lf 11611185293))) (node (node (lf 112711552868493) (lf 16980091067) (lf 132507192074417) (lf 1753251)) (node (lf 1261025489527685128) (lf 180325276237832) (lf 8523849825) (lf 139653412798566)) (node (lf 6778363941) (lf 1108007568621101206) (lf 3326269) (lf 6778363941)) (node (lf 16040468655) (lf 195720318328900) (lf 3408255) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040583343) (lf 196819964190790) (lf 10939924496)) (node (lf 25840603766799) (lf 12685058205) (lf 1085498367650955440) (lf 15436374118)) (node (lf 119309428007061) (lf 1794253) (lf 8389599329) (lf 16912449643)) (node (lf 88255274414894044026257412) (lf 136903762043033) (lf 3227975) (lf 88255274414894044026257412))) (node (node (lf 4630683653) (lf 12550840499) (lf 16644907238) (lf 98966247473176)) (node (lf 936845489248239752) (lf 11732696719070832476190) (lf 16712130791) (lf 15772057652)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3547567) (lf 85837127663781805736280084)) (node (lf 162730271342600) (lf 8389369885) (lf 3473749) (lf 162730271342600))) (node (node (lf 13355786375) (lf 20804255782) (lf 132507057627309) (lf 14362574876)) (node (lf 86321931657349) (lf 12752224432) (lf 17114833147) (lf 1753188)) (node (lf 87421577519247) (lf 16040845519) (lf 3227941) (lf 87421577519247)) (node (lf 1417261) (lf 140202833862875) (lf 3359079) (lf 1417261))) (node (node (lf 84122371432581) (lf 9224227824150620029082) (lf 140203773452463) (lf 126454441230366)) (node (lf 118208171532435) (lf 127008023109831) (lf 8523735135) (lf 15435874404)) (node (lf 53328528777241) (lf 132505178579089) (lf 3391797) (lf 53328528777241)) (node (lf 8707709976289488437388) (lf 6510321745) (lf 3473785) (lf 8707709976289488437388)))) (node (node (node (lf 1204359) (lf 7583703087) (lf 131407277777095) (lf 123154966773776)) (node (lf 113810124972175) (lf 16980091037) (lf 2007267) (lf 16643981347)) (node (lf 972878684850667668) (lf 1925327) (lf 3162371) (lf 136355548954736)) (node (lf 1368103) (lf 136354476007576) (lf 3424585) (lf 1368103))) (node (node (lf 11074084997) (lf 33538661720085) (lf 1941739) (lf 10201366552)) (node (lf 12013756563) (lf 17114325167) (lf 16577781975) (lf 139650057355316)) (node (lf 846763051944411276) (lf 15906480269) (lf 3522833) (lf 846763051944411276)) (node (lf 385059) (lf 139103322218701) (lf 3408225) (lf 385059))) (node (node (lf 13356032135) (lf 170428463366166) (lf 1957999) (lf 10469859356)) (node (lf 702645114753925252) (lf 1859779) (lf 17114816699) (lf 16107880560)) (node (lf 999886538786652302) (lf 6510223439) (lf 3506473) (lf 999886538786652302)) (node (lf 4094009381) (lf 123710025162911) (lf 3539303) (lf 4094009381))) (node (node (lf 42333143965709) (lf 33538661785629) (lf 7584211053) (lf 136350046027806)) (node (lf 1253401) (lf 1035941177349128326) (lf 1148555360443678942) (lf 16643981412)) (node (lf 319523) (lf 6241689621) (lf 3359031) (lf 319523)) (node (lf 3288719375) (lf 123710025212113) (lf 3219847) (lf 3288719375)))) (node (node (node (lf 1597587) (lf 11879702673) (lf 9076870068535266394310) (lf 131951059927056)) (node (lf 1187857) (lf 139100905906333) (lf 2023603) (lf 17046683683)) (node (lf 87421711769747) (lf 1679437) (lf 3252619) (lf 139654620758136)) (node (lf 6912598055) (lf 14967070875) (lf 3162443) (lf 6912598055))) (node (node (lf 1105927) (lf 1387141674136010772) (lf 1941613) (lf 131951596797976)) (node (lf 29138736029701) (lf 1144019321196232862) (lf 136905641238745) (lf 15436636262)) (node (lf 990895282651824268) (lf 5302181903) (lf 3424537) (lf 990895282651824268)) (node (lf 1532077) (lf 1135030266232520908) (lf 3514795) (lf 1532077))) (node (node (lf 73735) (lf 16711622809) (lf 69826438291503) (lf 138548935098396)) (node (lf 1677910023) (lf 565253) (lf 139104127525053) (lf 15033204832)) (node (lf 8191210140077751713934) (lf 6510223377) (lf 3260715) (lf 8191210140077751713934)) (node (lf 12685025453) (lf 140202699612375) (lf 3342701) (lf 12685025453))) (node (node (lf 112709673787525) (lf 11658900734477227884572) (lf 62129722499121) (lf 12080930868)) (node (lf 10330320810210796666888) (lf 1477224662940811272) (lf 1148553160883421374) (lf 131956831289446)) (node (lf 1859747) (lf 119311441649815) (lf 3522871) (lf 1859747)) (node (lf 11879702695) (lf 123709958095056) (lf 3539325) (lf 11879702695)))) (node (node (node (lf 1409359877) (lf 16174686381) (lf 9076870068535266164902) (lf 85772107743256)) (node (lf 792713258540826760) (lf 8523341883) (lf 16980582645) (lf 123157382692916)) (node (lf 981886983818403986) (lf 7315497029) (lf 3350935) (lf 981886983818403986)) (node (lf 2617548809) (lf 8389402717) (lf 3342667) (lf 2617548809))) (node (node (lf 4764917767) (lf 9002857885867424759956) (lf 68726792429613) (lf 86871887822876)) (node (lf 3556941829) (lf 12685090993) (lf 1121531563521933496) (lf 16644595832)) (node (lf 52231030431767) (lf 14027448463) (lf 3490077) (lf 52231030431767)) (node (lf 1925295) (lf 69825498701903) (lf 3424613) (lf 1925295))) (node (node (lf 1677860873) (lf 1414164371881811994) (lf 132507192058031) (lf 13087522846)) (node (lf 118207768879251) (lf 1630279) (lf 1139548160517701820) (lf 131956428636256)) (node (lf 18144022437905) (lf 123709085573265) (lf 3244337) (lf 18144022437905)) (node (lf 15906218149) (lf 140202699579551) (lf 3252619) (lf 15906218149))) (node (node (lf 112710479093893) (lf 103916399665309) (lf 132507057660081) (lf 15033172003)) (node (lf 1261025489527668744) (lf 180325276221448) (lf 8523817073) (lf 16107044971)) (node (lf 3557072901) (lf 1108004270018969750) (lf 3244351) (lf 3557072901)) (node (lf 12819226791) (lf 195720318328868) (lf 3211649) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 16040452239) (lf 196819964190758) (lf 98965710602256)) (node (lf 87420906365063) (lf 16980091061) (lf 1085497268139327664) (lf 1335403)) (node (lf 119309428007049) (lf 1925325) (lf 8389533793) (lf 16913358972)) (node (lf 99517413499013) (lf 136904298930329) (lf 3342663) (lf 99517413499013))) (node (node (lf 4630814725) (lf 12148170899) (lf 1925227) (lf 13087473688)) (node (lf 10134659219) (lf 12819325087) (lf 16712130775) (lf 131953475846196)) (node (lf 85837127663780156267462668) (lf 14027432077) (lf 3383707) (lf 85837127663780156267462668)) (node (lf 162730942447624) (lf 139103322218715) (lf 3490133) (lf 162730942447624))) (node (node (lf 13355835527) (lf 20804255766) (lf 139104127393965) (lf 123155772080156)) (node (lf 99516339658901) (lf 12752191664) (lf 16980599003) (lf 15436791910)) (node (lf 122606218076303) (lf 16040714383) (lf 3375401) (lf 122606218076303)) (node (lf 3288703013) (lf 123710025195679) (lf 3408231) (lf 3288703013))) (node (node (lf 79174032212100) (lf 1548349) (lf 140203773255855) (lf 10604077086)) (node (lf 118208171532423) (lf 118211393151111) (lf 8523735103) (lf 876644)) (node (lf 53328528777233) (lf 132506252353681) (lf 3473717) (lf 53328528777233)) (node (lf 1433647) (lf 6510321697) (lf 3506553) (lf 1433647)))) (node (node (node (lf 1335431) (lf 7583703085) (lf 128108608413863) (lf 9664495632)) (node (lf 113810124955783) (lf 103915996946589) (lf 2007219) (lf 16644333688)) (node (lf 972878684850667656) (lf 1794243) (lf 3187075) (lf 138554572243056)) (node (lf 385063) (lf 14967087323) (lf 3457353) (lf 385063))) (node (node (lf 10000375941) (lf 169328817643556) (lf 1958123) (lf 126454038577176)) (node (lf 1220629) (lf 17114325151) (lf 2039929) (lf 1753283)) (node (lf 990878240020267148) (lf 1695823) (lf 3277079) (lf 990878240020267148)) (node (lf 10994736881380318609442) (lf 123709890863261) (lf 3440993) (lf 10994736881380318609442))) (node (node (lf 1122313) (lf 12416622745) (lf 69826572574823) (lf 15771861020)) (node (lf 810733704834072708) (lf 630853) (lf 2072701) (lf 16644751480)) (node (lf 999903581552459926) (lf 5436465169) (lf 3522857) (lf 999903581552459926)) (node (lf 7315365933) (lf 140202833862863) (lf 3178861) (lf 7315365933))) (node (node (lf 9887797121270329483268) (lf 68723570810925) (lf 7584210993) (lf 138549069316126)) (node (lf 18143619768341) (lf 1035945575395639430) (lf 1148555360443678910) (lf 16912449636)) (node (lf 1351843) (lf 186923151294484) (lf 3408183) (lf 1351843)) (node (lf 7449485359) (lf 123709890961617) (lf 3391869) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 16174686383) (lf 9076870068535266394278) (lf 136349106503696)) (node (lf 44533509529617) (lf 9298010295745849426076) (lf 2056419) (lf 17046986878)) (node (lf 102815008792731) (lf 5436448837) (lf 3260675) (lf 139654889193596)) (node (lf 6912532487) (lf 1126021967399051418) (lf 3195211) (lf 6912532487))) (node (node (lf 4764803079) (lf 1387141674136010772) (lf 68727060930661) (lf 136349643374616)) (node (lf 1677893637) (lf 12819341497) (lf 136905641238713) (lf 1597547)) (node (lf 18144022454295) (lf 14027448519) (lf 3473689) (lf 18144022454295)) (node (lf 1925293) (lf 1008927827197264028) (lf 3539297) (lf 1925293))) (node (node (lf 1677795333) (lf 136351858458776) (lf 110620845065368920025317422) (lf 139648446742556)) (node (lf 2080563207) (lf 6778560517) (lf 1139548161054703836) (lf 126458870415456)) (node (lf 18144022470681) (lf 7583965201) (lf 3309867) (lf 18144022470681)) (node (lf 15906250925) (lf 122610245099679) (lf 3244399) (lf 15906250925))) (node (node (lf 95118293082253) (lf 12685107381) (lf 132507192107185) (lf 1597603)) (node (lf 1261025489527685140) (lf 1477224662940811272) (lf 8523849849) (lf 136354877866086)) (node (lf 1351717) (lf 1108007568621101254) (lf 3506491) (lf 1351717)) (node (lf 12819243183) (lf 123709958062288) (lf 3359103) (lf 12819243183)))) (node (node (node (lf 4630585349) (lf 132503030833297) (lf 9076870067985174806694) (lf 86871619387416)) (node (lf 936828446616682632) (lf 4228243487) (lf 16712114357) (lf 12080414772)) (node (lf 981886983952621714) (lf 7315628109) (lf 3416479) (lf 981886983952621714)) (node (lf 3288653833) (lf 6510321693) (lf 3178833) (lf 3288653833))) (node (node (lf 4765048839) (lf 9002839869819446395028) (lf 110016824881924623630434348) (lf 10940022812)) (node (lf 86321931657363) (lf 104466222612656) (lf 1121531563521802424) (lf 16913031292)) (node (lf 86441664369572614550798358) (lf 14966972615) (lf 3359007) (lf 86441664369572614550798358)) (node (lf 1532067) (lf 53332689936415) (lf 3457381) (lf 1532067))) (node (node (lf 139273) (lf 12819341499) (lf 140203907735759) (lf 14362591262)) (node (lf 87421443301511) (lf 6912860231) (lf 9335178535360133824700) (lf 136354475212896)) (node (lf 53328528793625) (lf 132505178595473) (lf 3309873) (lf 53328528793625)) (node (lf 12684992653) (lf 140202699514015) (lf 3375481) (lf 12684992653))) (node (node (lf 112711552966797) (lf 139100906021045) (lf 1085498367919587536) (lf 15033720928)) (node (lf 101715094462601) (lf 181426532761676) (lf 8523817057) (lf 16108052592)) (node (lf 6778429477) (lf 1108007568553853078) (lf 3350935) (lf 6778429477)) (node (lf 11745419407) (lf 195719848296484) (lf 83572547584016) (lf 11745419407))))) (node (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 196819494158374) (lf 13087408144)) (node (lf 96216999387271) (lf 12684992669) (lf 2023669) (lf 1925283)) (node (lf 828746454143238280) (lf 1695939) (lf 8121098337) (lf 17046683755)) (node (lf 94569074278532) (lf 123159866687640) (lf 3375433) (lf 94569074278532))) (node (node (lf 9463472261) (lf 837768498751226002) (lf 893035) (lf 14362542104)) (node (lf 10403094675) (lf 17114325179) (lf 17114783975) (lf 136351522422836)) (node (lf 85837127663781805736230924) (lf 15906611405) (lf 3178765) (lf 85837127663781805736230924)) (node (lf 162730942431240) (lf 123709890977949) (lf 3539285) (lf 162730942431240))) (node (node (lf 11208417415) (lf 20804059158) (lf 1080994218401956012) (lf 10469802012)) (node (lf 99516071190661) (lf 12617973936) (lf 16980598971) (lf 1753195)) (node (lf 105014031999119) (lf 8781650092566125265038) (lf 3408169) (lf 105014031999119)) (node (lf 4094042157) (lf 123710025162959) (lf 3457383) (lf 4094042157))) (node (node (lf 83572078723204) (lf 33539064504349) (lf 8855513644349823500462) (lf 15771877406)) (node (lf 711652314142883974) (lf 127008023044231) (lf 8523604031) (lf 1925220)) (node (lf 53328528744465) (lf 1080987069898670284) (lf 3506485) (lf 53328528744465)) (node (lf 3288719399) (lf 12986944728738600452128) (lf 3539321) (lf 3288719399)))) (node (node (node (lf 1597575) (lf 7583703057) (lf 127008828350631) (lf 9664552976)) (node (lf 927837190414786694) (lf 139100905971885) (lf 2056439) (lf 16912449571)) (node (lf 972878684850651272) (lf 1925339) (lf 3195139) (lf 139654083887216)) (node (lf 319495) (lf 16846135515) (lf 3490121) (lf 319495))) (node (node (lf 11074117765) (lf 169328817643540) (lf 1925347) (lf 10201423896)) (node (lf 29139004497941) (lf 140200551866527) (lf 3080313) (lf 15033983072)) (node (lf 990895282651873428) (lf 5436465223) (lf 3375385) (lf 990895282651873428)) (node (lf 1433773) (lf 139103322218653) (lf 3473761) (lf 1433773))) (node (node (lf 1677795335) (lf 16711622837) (lf 62129856897103) (lf 131951865233436)) (node (lf 1237015) (lf 6778626117) (lf 8389369917) (lf 16913186940)) (node (lf 999903581552459918) (lf 6510223437) (lf 3162411) (lf 999903581552459918)) (node (lf 7315234829) (lf 123710025097375) (lf 3195245) (lf 7315234829))) (node (node (lf 86321394720901) (lf 68723570810909) (lf 7584194641) (lf 139648580960286)) (node (lf 13745439023113) (lf 5436399685) (lf 1148555360443547838) (lf 17046683748)) (node (lf 1368227) (lf 122610110881991) (lf 3473719) (lf 1368227)) (node (lf 4228243495) (lf 1013431976714764496) (lf 3416479) (lf 4228243495)))) (node (node (node (lf 1089541) (lf 132503030849681) (lf 8781695141208057757862) (lf 138548129792016)) (node (lf 82209907356971112272592904) (lf 1564735) (lf 2056371) (lf 13087703092)) (node (lf 120407194837147) (lf 7315529805) (lf 3293443) (lf 120407194837147)) (node (lf 95668720124038) (lf 1810525) (lf 3244363) (lf 95668720124038))) (node (node (lf 4764852231) (lf 6936804533563976614036) (lf 62129722662989) (lf 138548666662936)) (node (lf 3556974613) (lf 12819341489) (lf 136904835801273) (lf 1925315)) (node (lf 34636831121435) (lf 14966989007) (lf 3490073) (lf 34636831121435)) (node (lf 1433763) (lf 1135028616763637916) (lf 3375461) (lf 1433763))) (node (node (lf 1677795333) (lf 1531963) (lf 140203907735783) (lf 10940039198)) (node (lf 1252017190694215686) (lf 6778626117) (lf 1139548161054703804) (lf 15033262176)) (node (lf 18144022470673) (lf 101553901350691461298487312) (lf 3178801) (lf 18144022470673)) (node (lf 12684992677) (lf 140202699579599) (lf 3285391) (lf 12684992677))) (node (node (lf 112710479126669) (lf 12685107357) (lf 132507192074449) (lf 1753123)) (node (lf 1261021641035644936) (lf 180324605132808) (lf 8523849841) (lf 138553901154406)) (node (lf 3557138469) (lf 999917878962077846) (lf 3277117) (lf 3557138469)) (node (lf 11879702671) (lf 123709823844560) (lf 3383707) (lf 11879702671)))) (node (node (node (lf 4630618117) (lf 16174686353) (lf 136905372803303) (lf 10200834072)) (node (lf 936845489248256140) (lf 8523341871) (lf 16980549813) (lf 126455917625396)) (node (lf 1286173) (lf 7315496973) (lf 3482023) (lf 1286173)) (node (lf 3288637449) (lf 68725987057693) (lf 3375445) (lf 3288637449))) (node (node (lf 9597689991) (lf 9002857884217955877012) (lf 139104396091597) (lf 98966515908636)) (node (lf 99516071190675) (lf 104466222612656) (lf 1121531562716496056) (lf 17047249022)) (node (lf 86441664369572614550798350) (lf 16040714439) (lf 3490079) (lf 86441664369572614550798350)) (node (lf 1925307) (lf 69825498701855) (lf 3506533) (lf 1925307))) (node (node (lf 204809) (lf 12685107355) (lf 140203907735727) (lf 123155906297886)) (node (lf 118208171548823) (lf 6912794631) (lf 1139544861982818492) (lf 138553498501216)) (node (lf 53328528793617) (lf 132506252353741) (lf 3326257) (lf 53328528793617)) (node (lf 15906349229) (lf 1843297) (lf 3408249) (lf 15906349229))) (node (node (lf 918828892453707908) (lf 139100906021021) (lf 1085498367919587504) (lf 819235)) (node (lf 101715094446217) (lf 1695949) (lf 8523751521) (lf 16643981419)) (node (lf 6778298373) (lf 136904298930391) (lf 3547567) (lf 6778298373)) (node (lf 16040452263) (lf 1603340847750348836) (lf 85771570872336) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8de11b848d0481 0x1c5e15382ab0381 0x136a38cc5ef0b71 0x8ba26dc4df0912) (w 0x93411d44df816e 0xf5c1ba471b8506 0x17dc2b5471d8952 0x914390c52f0e3f)) (q (w 0x2dc392c0f50e47 0x17b62f785ec8e4f 0x1ca614f818d0485 0x14442898551035a) (w 0x814047472b8002 0x4cc12f811c8e5b 0x12a41bc412d825a 0x17d2397c0df04bf))) (q (q (w 0x37400a45f58bee 0x2bc11740d981b2 0x127424f87108e63 0x1cd624784d48e67) (w 0x1cde15282a90381 0x12fa39cc4c309b1 0x1ce225fc4c1090e 0x13ba260c285093e)) (q (w 0x1cf61ed873b855a 0x168239fc71f0ac1 0x16cc2d847418bde 0x14742b182308b63) (w 0x1d1624d84bc8e87 0x135a3a3c3cb06f1 0x15ac12147498986 0xe5c21984dc8e97)))) (q (q (q (w 0x128425286d08e9b 0x127424d86a88e9f 0x123424b84d68ea3 0x14ee290853a8ea7) (w 0xbf42aa85a90b31 0x129425e4599835a 0x127c14284d88eab 0x1d6615682c48eaf)) (q (w 0x1d6e2b185ef0bbd 0x13623aec2ad02a1 0x7023afc291093e 0xf6c3974761898e) (w 0x1d8e0e881c08e5f 0x523b2c5ef0ac5 0x136a35dc68d0d76 0x168a3b3c3b1087e))) (q (q (w 0x16923b4c5bd0bb2 0xe6c31b476b8b66 0x1dbe1e583768edb 0x16dc3b8c5f70b85) (w 0x1dd61d483108ee7 0x12f22aac5550359 0xebc3af47778942 0x1d761e8875c8ef3)) (q (w 0x196e32b865b0029 0x1dee06f80e101b6 0x19e435680d90cb9 0xe7c09340d98ef6) (w 0x1dfe14582c68efb 0x151a2f8c5e10be1 0x6843c0c5630bde 0x162e2f0858a8f07))))) (q (q (q (q (w 0x17f23c2c4c309d5 0x176c288478780ba 0x1e2e00085510f13 0x1e3613e828f0381) (w 0xbf400087890b2d 0x1e3e168862a8f13 0x1e462d085ef0b11 0x1e4e08b83a90729)) (q (w 0x9fe13f82930381 0xff2149c3b10ee9 0x146c28c477582fa 0x14742dc83f88a33) (w 0x16e60be81a08a37 0x7023cac4c50931 0x13142638311088a 0xa4c13f84db09b2))) (q (q (w 0x7cc14582c28527 0xa4e149879783f6 0x12e23ccc4f90c6d 0x126c3cc479b870e) (w 0x127412784ba8f33 0x12ec12786228f3b 0xffa3cfc40d0946 0x1e8e16887a182fa)) (q (w 0x1e9623f84330c56 0x1e943d3c4ff0c65 0x90c2b585250b6e 0x7cc0a8861d0542) (w 0x5bc0cb81fd03f6 0xdcc208804b0316 0x128c31384b906de 0x1e7e31c879f081a)))) (q (q (q (w 0x1e7a3d2c1f3032d 0x65a3ccc6390f32 0x1224276879f83f6 0x1eae025816f0f53) (w 0xdbc3d6c79f09e5 0xba23d5c7ab0972 0x7ec279833d06de 0x128c16484b9032e)) (q (w 0x1044206804b02de 0x5bc0cb47af8f32 0x7ec3d9c04b0f63 0x128c3d487ae8f6b) (w 0x1e64208804b02de 0x1ea628286ca8f33 0x1a923d7c1f30585 0xdbc1c347b78a0a))) (q (q (w 0x1ed427684890972 0x104420683df0946 0x12c0b784a30f5a 0x75423e47ad8822) (w 0xdbc27547b58906 0xdbc24484b88f73 0x11223ddc4f309da 0x7023dac47d0f6a)) (q (w 0x16cc2c747bd8996 0x14e23e0c54b0f7f 0x1f0e07d85398a46 0x1f16104843308fd) (w 0xb1c16282870e6d 0x1f26058863e8f8f 0x144628985110001 0x1bba289c5250e95)))))) (q (q (q (q (q (w 0xb44377474b82fa 0x14842d2836d0f97 0x2dc3a582310ace 0xdb43c882f28b4b) (w 0x1eb41cd85a485e7 0x5f436145a58f32 0x1ebe0fd87ae8e97 0x11222d2c4f90b49)) (q (w 0x1f3623f84830646 0x5323e7c79d0d55 0x13e435547d1822a 0x93c35547d3893a) (w 0x1f4c25d84f90fab 0x103425187ad0b4a 0x1eb602c80f88b4b 0x1a723e9c05f05ed))) (q (q (w 0x148c2a647d785a2 0x15ce29185728a9b 0x15a23ecc0b70461 0x1e2c0d645238a46) (w 0x15462a881ac8ad3 0x7022cbc59705f9 0x9ec0e0478b84ea 0xb4417847db851a)) (q (w 0x130c3dc84b88fbb 0xa4c32a47b98936 0xa4e384816f02c6 0xa443af8497047d) (w 0x2b405b81750d56 0x14d42a580fb0346 0x16342c7851f0a42 0xb44149805f05ee)))) (q (q (q (w 0x1c5437786550936 0xe5c0c582db0592 0x5bc25187ab073a 0xb8c208840d0096) (w 0xdb405b87d48527 0xbdc2c4851d0b42 0x12ec37782d100be 0x128c16d849b0f72)) (q (w 0x1c5228ec411081a 0x128c149851d0f56 0x1044206804b02de 0x158c2f785308527) (w 0x147e38c85888a3b 0x8ea290c7190a8d 0xa8439341d783ae 0x17642c6454b81a2))) (q (q (w 0x1f222c6c5350ac7 0x2ac113458f816e 0x168627f82928157 0x9222f7c7990b4a) (w 0x128c25d47ab81a2 0x54433447b98936 0x1f223eac54b0f93 0x93c35287d502ba)) (q (w 0xe5426987ae8f93 0x65c0dc824f0156 0x1264262804b02de 0x11fc21f8311098a) (w 0xb241b783730f92 0x126c17184110946 0x7cc0fd81fd0376 0x1ee4025816f032e))))) (q (q (q (q (w 0x1e642d282930bde 0x3e2055c40d081e 0x2ac25c41fd8e42 0x2ae24d840d0946) (w 0x2149c7410a61 0x1f321b7c50d0a16 0x5bc0cb81af03e6 0x1c14208840d0096)) (q (w 0x44c0a6440f8e1a 0x142e15087aa89a7 0x1bb2207c5a1081d 0x103a286c75102fa) (w 0x2ae3cc85a50156 0x1522207c2830ca5 0x168629a85498bb2 0x1f622f7c0ab0d9d))) (q (q (w 0x10c43de47998a46 0x1ee606980f88f5f 0x14ca2d2c5a50bdd 0x130c27645338bc2) (w 0x17be0b787a48bc3 0x1e6a3d2c4ff0d95 0x128c05585a50936 0x68a055c40d07be)) (q (w 0x15ac12345a582fa 0x1d404f45258a4a 0x1ef62c680f88f37 0x17c3e987c10b49) (w 0x128c12984ba8f93 0x2723e6c0ab081a 0x17dc2a2409d80c6 0x1b3a3efc56b0fab)))) (q (q (q (w 0x12fa3e6c7cd0936 0x1f341c187e184a6 0x52a3e6c0ab081a 0x15cc12540a7814e) (w 0x1e2e140878a8497 0x1f8e27c85050e1d 0x1eec279833d05d1 0x1f8a3f2c2c90f77)) (q (w 0xe0c17483350906 0x7ec3f287e10592 0x2ac3d981f30096 0x1f34251840d0822) (w 0x1ece1c287e08157 0x1e7c3f247cd8dc2 0x1e7e025816f0f9a 0x5bc0cb81fb0f75))) (q (q (w 0x1034251804b0592 0xb443e441978822 0x18e43e782db0dde 0x2ac3cf81970316) (w 0x65e251840d0822 0x16da0fdc54d0341 0x11fa206c56b0bee 0xe1a208c4830646)) (q (w 0x17c0d2456b85c6 0xb04109878a8f3f 0x86438b47bb858a 0xa0c3e4c2c1058e) (w 0x1d561bf87548f9b 0x125c3e7c1d10471 0x16623f1c1d509ae 0x1d409947e58222))))))) (q (q (q (q (q (q (w 0x1e463c882fa8fcf 0x16ea3f4c49d0ea9 0xf041ba45bb8be2 0x1fae16883fc8be3) (w 0x74616381d1046d 0x1fb614287050f15 0x1fbe13b82870381 0x8e21e8c3d109dd)) (q (w 0x1fc60d98223030e 0x3ce17c858d01e5 0x166228fc51f05ed 0xb12229c45108a6) (w 0x9bc11947f3842a 0x16ec1fd42338172 0x1fd621d817909a2 0x1cda3fbc43309ad))) (q (q (w 0x1fe616082c70436 0xfd22e3c5d90b8d 0x64420347fb8796 0x9c613887f48ffb) (w 0x1fd61ac83c707e9 0xf043ffc3a707e1 0x170e3ea85c29003 0x44404080830ad1)) (q (w 0x2060ab813d0282 0x16f2041c5650465 0xa4085413d8bb2 0x107c25f4233821a) (w 0x176606282368b7b 0x1e2c39b81f30589 0x86439b41f38502 0x81a3eac2c1058e)))) (q (q (q (w 0x7cc39b82130112 0x7ce3ea82810f16 0x5d424b87f707fd 0xb1a103c2410476) (w 0xc9c223880383aa 0x101a402c4d709b2 0x454131480785b6 0xa401582369013)) (q (w 0x203616886ea9017 0x8da407c4d70e09 0x7d43b14811815a 0x8ec12082230ec7) (w 0x12542764241858e 0xbea409c4a7083a 0x12ac20e481586aa 0x206619183f6902f))) (q (q (w 0x1f9228cc5190001 0x55c091812700d2 0xb14101848080d3 0x17417d481b842a) (w 0x75e0eb823c903b 0x3a212fc3c904bd 0x18ca074c0050006 0x13b240fc5fd041e)) (q (w 0x83c38648218f5e 0x1cdc16248238c2e 0x209e1aa85fc904b 0x702414c1f90f5d) (w 0xa52415c28904f2 0x150214ac1af0372 0x102c27545418afe 0x13bc22f87ae905b))))) (q (q (q (q (w 0x86c163482f89e6 0xabc27748318502 0x135a419c7af0382 0x8ec12084970856) (w 0x1c52120c2850582 0x13ca41ac50109f6 0x1bb2278c4f1091e 0x7640c344f385a2)) (q (w 0xd143964837805e 0x20de0b688368e5b 0x119a113c171044d 0xb241754467885a) (w 0xba616482e885d7 0x111a176c2c905d9 0x10ac22444478856 0x61e0b681868893))) (q (q (w 0x14320c4c16d0311 0x5b43b1450d8936 0x1c6e062871a8ec7 0x115221ec4270879) (w 0x5a40c144558852 0x1f8e14787e28307 0x114a0dec1bd0fe1 0x127c10344538852)) (q (w 0x1cae0b4872a840f 0x228bc5170001 0x1454000450f8a1e 0x14562a781ac8003) (w 0x96a0d6c5530359 0x164c17e425b8aea 0x154e2ca82fc8a9f 0x14f217ec59b05f9)))) (q (q (q (w 0x16cc29b453d8bee 0x14fe2d9853e8a6f 0x1452295c57f0a55 0x17a42a745158bd2) (w 0x15d62f585ce8a9f 0x154a287c5eb0a1d 0x176c2a145538bd6 0x15fe2ed85828a87)) (q (w 0x6b2000c5d70001 0x16a428b41ad8bae 0x15e62be85788a2f 0x522afc57d0abd) (w 0xc1c00a457d8d6e 0x160e35a8014860f 0x52164c2c90029 0xc0400a42cb8596))) (q (q (w 0xc3618680148603 0x522c9c6b10029 0x1afc00a45958d7a 0x16a635c80148b37) (w 0x522d9c6ad0029 0x189400a45cf8d66 0x176e35780148baf 0x522f4c6970029)) (q (w 0x190400a45eb8c0e 0x4e0098310802b 0xc422fbc6750621 0x3c18840098012) (w 0xc4634385f6801f 0x160a2bec6870af9 0x5cc16545838d0a 0x164e34085928597)))))) (q (q (q (q (q (w 0x166a2cac6910b29 0x1a242d4459b8d2a 0x16ce33c85b28b53 0x175a2e7c6830b9d) (w 0x19f42ed45d78c42 0x17a633985e88bb7 0x522f5c6030bd5 0x127c3f140158c7a)) (q (w 0x180e0be82308bef 0x1aea303c17d0459 0x1c04004800f0026 0x111c0ef84d88c4b) (w 0x19d63ad822e8c83 0x109c0e4831b0b31 0x1352343c3fb07fa 0xd641f746418c82))) (q (q (w 0x13c40e988288d2f 0xab416282c109de 0xb12356c4a907b6 0x80404d46af8556) (w 0xc411c46b183ea 0x6f60de82230d67 0xb042fb81f50382 0x4ca35ac241058e)) (q (w 0x2c41b646b7906e 0x1af61a882fa8d73 0xdb235fc4f300be 0x1f8e07d82938526) (w 0xff23f8c39d0162 0xdb4056823702ea 0x20de0ed84469053 0x20a63a087191051)))) (q (q (q (w 0x8e441bc327106d 0x123c24984d709b2 0x20ee3b2822e9073 0x136c26c81d50ec1) (w 0x20f626184ee8ec3 0x1ad6142849f0d69 0x8ec01881db030d 0x136c26c84970472)) (q (w 0x88c0de823a8063 0x86410981c0837b 0x21060c88404907f 0x5a40d04843889a) (w 0xf543c9484582d6 0x10dc3c44793898a 0x34c28c443782fe 0x211e07d80f9016a))) (q (q (w 0x212602a804f0a31 0x63c28c4847908e 0x21240d381a502fe 0x212e2a485e29093) (w 0x213625483db1079 0xdb2427c4a91079 0xab43354025804a 0x1892428c15d0586)) (q (w 0x213c1a1885387a6 0x4aa42ac4a90bc2 0x194411283a9023a 0x127c05680b1047e) (w 0x2166068872490af 0xa5c156866b10ae 0x7840ea885110aa 0xc9c22381b303b6))))) (q (q (q (q (w 0x1c4c261874909b2 0x11a428386cd09fe 0xab44274851893e 0x34407c485787b6) (w 0x217619384d890b7 0x2156261874910aa 0x217e1ec83d50c49 0x68a428c28510a1)) (q (w 0x5ac0b4824701e2 0xbea078c54d0ae6 0x166a430c05f05a2 0x218e3848009001e) (w 0x19fa432c2ad0585 0x1442433c16907f6 0x17c07c486981a6 0x21b6068824490d7))) (q (q (w 0x1442437c43507f1 0x14143884871816a 0x2146428850710e7 0x21d607180e50d75) (w 0x68a43bc4410e91 0x14e402780f90072 0x15d42ac48798a9a 0x72418b8211087a)) (q (w 0x153c2e6843c8aeb 0x109c0e4831710f7 0x21fe02a81a290fb 0x155a43dc42710f5) (w 0x167228ac2110a2a 0x72421e454f8a9e 0x22060ce82468b3b 0x220e29c857301f2)))) (q (q (q (w 0x155e1b785570421 0x22160f481e70491 0x146a443c1e90485 0x101a444c43905ae) (w 0x79c202488b8076 0x2d407d41ed83da 0x1efc430488d80aa 0x178a447c4af0bca)) (q (w 0x224625783fb027a 0x177c449c2d10a35 0x146244ac1c9095e 0xa14207489782fe) (w 0x22661f0888e881f 0x179a445c0391115 0x12bc07c889b8a72 0x225405a8556913b))) (q (q (w 0x220644080f68aaf 0x8440d482a30489 0x6a6442857b0ab6 0x91a151c8711101) (w 0x6a60d482a3031e 0x7140cc88870421 0x156c2e8859d07f6 0xdb416c82d70a22)) (q (w 0x3c40d480ed01a6 0x3c629c857302ce 0xc540ccc59d07f5 0x6a607d836d033e) (w 0x155c0f481e70485 0x79e25785e70ae6 0x6a2151c3db0cd9 0x14e442385d303ce)))))))) (q (q (q (q (q (q (q (w 0x1c6444180d30e82 0x6a625785e70bbe 0x6a20f3c2a30e29 0x1c6427e874101e2) (w 0x140c25785e70bbe 0x6ac2ba88668353 0x177c38c85030352 0xa5c12141a9895e)) (q (w 0xf9c1a981a88357 0x1d0438c85b101e2 0x12bc2f385df0bca 0x21fa078c4fd0a06) (w 0x17342e9836f112e 0x12bc44185e68353 0x2264078815d01a2 0xc741ff40f190a2))) (q (q (w 0x125c26c42a38632 0xb5e24f8285047e 0x5021f2c3e501e1 0xfe20f5c1e903d6) (w 0xe6417e4557863a 0x15d622b84f08ab7 0x1c3438a86f703ce 0x13c422588408af7)) (q (w 0x19b40f382ad0af6 0x34405682d70e2a 0x14e43b880f901f6 0x67c25785e70bba) (w 0xffa0cfc39702ea 0x14442e8859d06d6 0x14e407d82a310f2 0x177c38c8539111a)))) (q (q (q (w 0x6621b5c4af0bce 0xa8c1b5819d0352 0x177c2a688790e32 0xf940cf84af0bce) (w 0x66642880f109fa 0x66434784c10d25 0x66627e80f1072e 0x3ea0cec05f05f1)) (q (w 0xe6c0cc419f80be 0x11040c340f181e2 0x6a602787b88333 0x68a151c4fd0ddd) (w 0x2c4323436b8042 0x4c007859287cb 0xd0c1e9857b8012 0x110438b85e1107a))) (q (q (w 0xa142548749087e 0x13f437686ef093e 0x1ba437386810a06 0x3c642880f10b3b) (w 0x1560bf8055034d 0x1fb22d8c7bf0bc9 0x12ba2e6c2850d22 0x69c2e8c5490bc6)) (q (w 0x1a4e35b82d68d1f 0xc5618a83170a35 0x1ade29b85e5095d 0x1c5433681e70e75) (w 0xd2c01e87888e77 0x69443082f7062a 0x177c2f2854d0f7e 0x1ee6168805f0bce))))) (q (q (q (q (w 0x1c3a3f6c2590489 0x1ee2423c619043e 0xb442ef851b084e 0x1a3c0b4817f095e) (w 0xfe2078c0f100be 0x344123468f884e 0x178e2e385e28f73 0xa3c43b4867895e)) (q (w 0xc9c3a4428f893e 0x1164171834690e3 0xd1e1ec808b06ba 0xab4417821b0585) (w 0x1d422081e290ef 0xb842bf859690f3 0x2144078859c90ff 0x167642086c481e3))) (q (q (w 0x22063c2844b08ae 0x13c4253844b0b39 0x3c2d9459d9102 0x220636480130012) (w 0xa3c38b88670b39 0x1ee22cec6c90cf2 0x179c0c888678ae6 0x13b425384af0d8a)) (q (w 0x22041ee845d0cba 0x1c5c193859d071a 0x1304261828f0e92 0x140c367849f050a) (w 0x167633c86c90d96 0x21442ce84fd0da1 0x32409540f181e2 0x220e1c583788b3b)))) (q (q (q (w 0x221e1d883a90c49 0xbec3dec0d10f79 0x3e42c68860911b 0x3ac44180cf07c2) (w 0x12a402f86eb07be 0x20ba2c6c3b90e26 0x170c0d248958e2e 0x115c37a81911082)) (q (w 0x163436648978896 0x158c17d458d81e2 0x7141fd48998a6a 0x15620e4c7190392) (w 0xd3c0e482110aa6 0x7ac1f383530696 0x14bc299853d0b5a 0x72606880f90a62))) (q (q (w 0xab444a82810585 0xe6c0e4866b07b6 0x1c0437f868d0412 0x1c2c254805f0dd6) (w 0x85438b88208393 0xb8c20e41eb8436 0x110c24a84c90c4a 0x1c04346889509d6)) (q (w 0xb4417b45538952 0x1c5c40982db0ab3 0xf4c1eb86250886 0xd2437a84810aa6) (w 0x6941f3818b0322 0x14cc2a485630b5a 0x12a444b81eb0a6a 0x13c22a9c68d0e02)))))) (q (q (q (q (q (w 0x34433583db055a 0x225c1cd855301f2 0x1c2c02f86eb0392 0xa3c38b88548393) (w 0x7243888733050a 0x1c0434687130b1a 0x2144078870b0d9a 0xff429081a28393)) (q (w 0x13e40e445538322 0x204e10a82c28b1b 0x110426387370382 0x1a341cb84db09b2) (w 0x3ac44148218e02 0x21042e181a290ab 0x8fc37a81750322 0x2b442a84930956))) (q (q (w 0x1e2242ac05f01f6 0x158c17d82d5059e 0x33c06988550a6a 0x17c37586ff0d16) (w 0x1c8e39180f890ab 0xf7c27384e310aa 0xee40e483bb00be 0x16343888733050a)) (q (w 0xdd2273c0f10d9a 0x123c211840b0716 0x110426b84850902 0x139c1a482c30e6e) (w 0x1a341ef80eb0412 0xa1439986cd0e02 0x2144385858d0e22 0x7241df866b0772)))) (q (q (q (w 0xb3c17e44e781e2 0x15242b1884905f6 0x138c42a80f90a6a 0x1bac37f868b07be) (w 0xf841dd83b900be 0x1ccc0e486cd09ce 0x3c42c68711050a 0xc6416a87888777)) (q (w 0x50417d82f9006e 0x14bc29a853d0ac6 0x17c15080d101f2 0xcb4410866b07c6) (w 0x136421f84c50c4a 0x1bfc345839709b6 0x5060c881a2806f 0xf9c2d6858b10c1))) (q (q (w 0xa84068872285ab 0xf8616887f08633 0x116431283b10ca2 0x121424084c50846) (w 0x1cdc22084d709b6 0x87c18c866b0586 0xb541a483530c2a 0x1ccc14283bb006e)) (q (w 0x17c0e4858d0e22 0x1c2c37587010d1a 0x92201bc85101e2 0x87c16141c983fa) (w 0x2104198840683fb 0xe6c38842d58322 0x3e4390850a8633 0x104c0ff81c08777))))) (q (q (q (q (w 0x110424a84c70832 0xeea1f1c4db09b2 0x2c04843bb81a2 0xecc190809e89c7) (w 0x4ac09983910286 0x220c43a80c900de 0x1be14183df099a 0x1c443c987670c49)) (q (w 0xa0c255834700de 0x1dc44034143843e 0xdb443a859f06ee 0x124c11f80ad0192) (w 0xa0c1cd806f090e 0x1bac16883df0716 0xb0c43c873680df 0x154c0ba806f0e22))) (q (q (w 0x1a340a186f50322 0xb4410f82830e02 0x1674033406f8dd6 0x27c0518085028a) (w 0x1bc42f807706c6 0x87c14180eb00be 0x59c328866b0c2a 0x1c2c01b816302ba)) (q (w 0xde42880f10d9a 0x115c27584950829 0x1254209406f883e 0x1bc22b80ab09d6) (w 0x15cc2e5406f883e 0x20ba0a1c24301e3 0x144c2a244e78562 0x1c2400988628a27)))) (q (q (q (w 0x198406881c88a7b 0x6942d080f88b1b 0x1eec101878a8b3b 0x7020f9c7d503e6) (w 0x1c222cfc21b042a 0x8e22d0c43109d6 0x1f8a390c17102da 0x1c8e1cd81751022)) (q (w 0x1f56331866d0aa6 0x1c84403c59f058d 0x1682408c49d049e 0x6f440845a1885a) (w 0x12942d0824f093a 0x18f444a86549023 0x1fc440882830502 0x12942d0805f05a2))) (q (q (w 0xa5c156858c9023 0x2254140821b057e 0x1a0437186ef0322 0x12ec20f85a11022) (w 0x17c252849d049e 0x154c39187048b1b 0x10c421586f109ae 0x1c8402f82d1100e)) (q (w 0x1c8c37388068e47 0x103a391c1bd0e42 0xb443f8881189f2 0x13e4376482180be) (w 0x1c8e39182851042 0x93c25d841f0b1a 0x163601b84a5093a 0x20a4410c39b0ded))))))) (q (q (q (q (q (q (w 0x3e40e485310322 0x1c5a3eac7d501a2 0xa5c3ea4849851e 0x1c2427684d707b6) (w 0x201c218842d0856 0x8f23eac1bd0e42 0x5d40568807892e 0x154c22f87e309da)) (q (w 0x18f40e0839b0e2e 0x103c32a86490c9a 0x1f5414182750502 0x1f5602f82d10fe2) (w 0x3e4297871f0f71 0x6441ed866101a2 0x17c3ea86e30dde 0x127412784bb083e))) (q (q (w 0x16362c68037094a 0x16323eac59f057d 0x127425d841f0e46 0x163601b824f094a) (w 0x1e2c38b846309e1 0x1f3c0e047238502 0x13bc15f8463092e 0xb823e7c72309e2)) (q (w 0xef443f45818b02 0x1c343de86be877b 0xe5c1cd84c10cda 0x1ef616d837c8d7f) (w 0x3e417b8851819e 0xb4441485310b12 0xf9c16683bc90ab 0x158c2d682fb05f2)))) (q (q (q (w 0x72429a8533031e 0x19841a880d101f2 0x1afc42a86e50dd2 0x1c843e78297055a) (w 0x168402f8401037a 0x93c24e84bb0842 0xef601b84a50b1a 0x1c0b680cb0479)) (q (w 0xa0c391801102e2 0x10842d080eb077a 0x129424e824f0976 0x1c52065c58d006e) (w 0x3ec1cd80ad040e 0xa0c29c87191052 0xbec32a85910b12 0x1bbc3e583510fe2))) (q (q (w 0x93c02f80cb0e1e 0x1c32065c58d006e 0x1ba2103c4ff09f2 0xc41cb885509fe) (w 0x193a103c05f040e 0x13fc1dec6e907c2 0x32c02f82070506 0xdc12784a5093a)) (q (w 0x20a429840cb8b1a 0x19a406886bf01f2 0xef416883db0506 0x81e02f86e90e1e) (w 0xe5c01880d103cd 0x162429c882901f2 0x17c16888610b22 0x1304193857a877b))))) (q (q (q (q (w 0x1bb41e983d70e92 0xef61de86e70dde 0x103c14284f30fe1 0x81c1a88505077a) (w 0x81e127849d00be 0x1bf434486b50e19 0x32c10384ff09f2 0x32e01b824f0b1a)) (q (w 0x19bc31d87cd0c01 0x211a103c6670cae 0xef639082c70d5a 0x193431e83db1129) (w 0x81c1de82830caa 0xb1a1dec83108d2 0x180414183e1843e 0x87c30845338c76))) (q (q (w 0x163639082c70ff2 0x58c1de85331022 0x7ca1dec16702ba 0x14ce35686190e12) (w 0x1afe31e82830e41 0x19a2103c533040d 0x5740b3820709fe 0x7cc309453382c6)) (q (w 0x81c29984ff0dfa 0x59c12783bd0d7e 0x1274065816302ba 0x16a2065c037094a) (w 0x81e37e8013001e 0x1ec21dec1170255 0x7fe20c841303fe 0x119a299c6b30475)))) (q (q (q (w 0x213c3c282038406 0x1afe42e87488d67 0x12f2391c2650fed 0x117c27647cd849e) (w 0x85c044809e8f9f 0x1fde25084b8842f 0x127425d84f90e9d 0x1972408c037049e)) (q (w 0xa5c15681c901a2 0x21760f9860890ab 0x190c32e82830b19 0x16360b1815d02ce) (w 0xb123eac1bd0fa9 0x1b243ea82750b3e 0x1b140c888550cf2 0x13e4368805f083e))) (q (q (w 0x204424e824f0b1a 0x8e22c6c0cb006e 0x124c26b85330332 0x1f7c0d14199891e) (w 0x6641c384bc8fab 0x3ac2c686cf050a 0x93c065849d07be 0x217432e458d806e)) (q (w 0x1ea2408c15d02ce 0x204242ac0cb0b1a 0x1972408c6790d92 0xa5c15680ad10b2) (w 0x17dc0ed82bf046e 0x130c3a486bf088e 0x2176127849d050a 0x1b42431c58505c1)))))) (q (q (q (q (q (w 0x1b3c408885d09fe 0x93c2c686cb10aa 0xfe201bc0370196 0x91a065c2cf0872) (w 0x145c43482cf832a 0xdd22c6c5550aa2 0x65c20a481187a6 0x65e25084e10826)) (q (w 0x102c42ac33f05d5 0x12941c184bc90bb 0x284013807e90f3 0xa040e84027813e) (w 0x127c12041d18e2e 0x33400580648483 0x21fe119810b021a 0x220e253845703d5))) (q (q (w 0xbaa44bc85d09d5 0xdec1e3889f8086 0x37c3a348a186f2 0x2403248a38702) (w 0x22961b2835f001e 0x20ac15f84750e91 0x43a15fc5e108be 0x264162447580c6)) (q (w 0x113c16e84028133 0x20c438b82c0889f 0x6660cc8838914f 0x20e60858041021d) (w 0x75e11e81d7030d 0x22a620980ab0829 0x22ae0618063020d 0x1ae2456c849057d)))) (q (q (q (w 0x20fc16346b985a2 0x22c6250883c915f 0xdb2459c05b1029 0x5ac12148b585a2) (w 0x22de38f85dc82d7 0x3d23f8c1630fe1 0x2c40b1839d0526 0x22e605780f48527)) (q (w 0x13c245dc38507e1 0x8140a848bd88be 0x177425748bf89e2 0x230e2ef84ae9183) (w 0x13aa462c36507e5 0x4b2463c4a708ae 0xf34278407b80f6 0xdea464c45d025b))) (q (q (w 0xa2c26d48cb8956 0x11741ee84f0919b 0x7ee0fd85c0919f 0x1702468c35b07e9) (w 0xcf41bd48d38a46 0xdfc3a3433d86f2 0x235612988788e8f 0xb1246bc2530215)) (q (w 0x1efc3e948d9852e 0x107c25c48db8b92 0xa8443648dd8946 0xdd4024837891bf) (w 0xb96172837691c3 0xdf2471c2530e89 0x80c27748e581ca 0x239e250820389d6))))) (q (q (q (q (w 0x136a474c48f11c1 0x93406648199032 0x4ba475c10d0212 0xd241fb48ed8506) (w 0x23c62b9850a91df 0xb92479c1f50901 0xce427842e581c2 0xa8412248f5866e)) (q (w 0x23e61d583f691ef 0x66625e82850331 0x23ee1b180770145 0x12ea47ec2eb06e9) (w 0x13aa47fc41f0936 0xa4411f49018792 0x241625583789207 0x175a483c0bb0a31))) (q (q (w 0x18c4004800f0026 0x29e05280a69213 0x702130c2610235 0x136426a81df04ba) (w 0x1bf400482069217 0x22e60aa88b8840f 0x52a408c4a91021 0xa2c26b490d84c2)) (q (w 0x119a487c48b092a 0x3d2102c205068a 0xe143bb46b78d6e 0x244e38c87ea9223) (w 0x3ea48ac1690fd5 0x22dc123489b9136 0x246601b861e922f 0x115c48dc4a70bc1)))) (q (q (q (w 0x247e14b816a923b 0x248624e825110f1 0x93c25e83831231 0x19ea48cc4a5093a) (w 0x127412789190eaa 0xa5c10482c48cf7 0x15cc2a6816b108a 0x19de33d867682d7)) (q (w 0x12ba33dc4a10f39 0x33c1be49198bce 0x19dc257868a9247 0x1e2c38b87f28cef) (w 0x177a3f9c8a71062 0x19fc33b81691226 0x229e22b81968cef 0x824132891f0585))) (q (q (w 0x15342918845045a 0x1c7c0b484af0bce 0x111a422c6770ce2 0x136c099832b03c2) (w 0x2304422868a923f 0x245433f468b8d16 0x230622f882a908b 0x65a492c33707ed)) (q (w 0x107c22b84bb0916 0x229e20f88a6832f 0x1f642b2813d1089 0x19c4129861f02d2) (w 0x24542e0816b0cee 0x82416341698cfe 0x187e1b287fa82d7 0x2062338c7651185))))))))) (q (q (q (q (q (q (q (q (w 0xa2c3b346778756 0x1d9e13282c68cff 0x1d220b4c1690d15 0x12843a2468b8936) (w 0x65e25381969033 0x22a2037c4a700dd 0x12943a348458946 0x22a625084ee8e8f)) (q (w 0x1afa239c47310f9 0x93c12046bf8986 0x22961ac88a490fb 0xc2359c4a90d65) (w 0x124420d4031893e 0x127c4564417882e 0xd2c02987888837 0x2ec17882f7069e))) (q (q (w 0x17c3c3434f82d2 0x19d633a84ae8923 0x7a412c888b0ad1 0x90c12381a1045a) (w 0x6442b9854d0a46 0x71c11641e982d2 0x153429181e90342 0x144c0d041c78322)) (q (w 0x21040c881ed03e2 0x8c445851683d3 0x1c7c11883fd048e 0x151c2a287650e32) (w 0x7c60b4819102fa 0x148c0e3801b0461 0x71c2e08686838f 0x15540f881a30342)))) (q (q (q (w 0x5f40f4819105aa 0x9660b488410852 0xfec0b4831b0f11 0xb540e385c107fa) (w 0x68c01a88410852 0x1d7a01ac191080e 0xff218dc4c50752 0x1c3a214c23111a6)) (q (w 0x144e41a870d09ea 0x15ea2b4c2a30da5 0xebc48f457b8dce 0x36c2cd46878516) (w 0x22dc122478781c2 0x2c00180cc906b 0x230e254837c915b 0x11d20c1c1c50305))) (q (q (w 0x2fc0854475818e 0x140c407491581b6 0x141c386480f8856 0x59431d49278a06) (w 0x57c2ff41658c02 0x17aa0b2c16502b2 0x184400780090026 0x249649283f08c03)) (q (w 0x24a625483c906f9 0x24ae1af83ad07e5 0xdda1e8c2ad07a1 0x22496c0410086) (w 0x202497c36106b6 0x5a43f2408182d2 0x1a60b480688fcb 0x10da229c16908a5))))) (q (q (q (q (w 0x5a41b7443782d2 0x60b4800086df 0x1e22287c1690a1d 0x5a428c478982d2) (w 0x14460b485108a33 0x155228bc1690a2d 0x5a42a8455582d2 0x6b60b481ac8aa3)) (q (w 0x14522ccc1690b31 0x5a4434451582d2 0x16360b4858c90d3 0x1aea0b4c169120d) (w 0x1552483c0bd0186 0x12843c249318a2e 0x24d61bf87449267 0x4c004800f0bb5))) (q (q (w 0xea448449378db2 0x1fbc16349398762 0xe341a189089277 0xc9c44a85e1127b) (w 0xa1424f87490982 0xa3c31886211092 0x25062548626927f 0x24f441e493f927e)) (q (w 0x1d2426083270bc2 0x245a49ec285093e 0x24f248bc4af0322 0x141c314493d9282) (w 0xe341eb89089283 0xc9c31384a90f0a 0xa1424f87490982 0x127c12788049287)))) (q (q (q (w 0x2502402c4c3050a 0x6924a0c633074a 0x207c2e5854d0922 0x18b404f81911082) (w 0x24242308339068a 0x112c40286351282 0x1c5c0ea81e11286 0x1d24193893f127a)) (q (w 0x18c424f82850982 0x23042f043458c42 0x207e4138632900b 0x18ee0ad81610c75) (w 0x4ca413c38107ed 0xfe20f0c1e103be 0xbac1bb451f8a3e 0x1c404d48c1920a))) (q (q (w 0x1e2249ec063107e 0xdc49b493f859a 0xe0c1bf89419212 0x1b24187830b060a) (w 0x128c15c849d097a 0x135c28287049287 0x211420f84b30dfa 0x10bc215842d0862)) (q (w 0x1b641bf86c88967 0x15f2259c2b70966 0x43406180bd0092 0x17c20e8631021e) (w 0x69c326818b009a 0x4f42a680830b72 0xb440be87a10b82 0x107c38286fd086a)))))) (q (q (q (q (q (w 0x12cc25f87450af6 0x82425189430d46 0xc3c1858305085a 0x8c205ec2b9085e) (w 0xdb42d384b38a46 0xe5c1d7864d0172 0x5f4168842b09b6 0x87c28086fc9287)) (q (w 0x15340d3805d0c22 0x246648c817d0412 0x12bc259c4b30bcd 0x251e3d8841c928b) (w 0x2f438085070df9 0xbec3e081a69293 0x1742bd82d102fa 0x252410f860106a6))) (q (q (w 0xc1418589370412 0x5f43734949861e 0x253627a87049297 0x121c25384d70e12) (w 0x15ec4a18948929f 0xadc187830b060a 0x1c0448c86e69287 0x24664a18705017a)) (q (w 0x69a4a1c4f50e11 0x12c209494982fa 0x12e217842d082a 0x90a209c2e70d91) (w 0x254625785e70ae6 0x10724a9c7010316 0x10bc21689530826 0xf242d04413852e)))) (q (q (q (w 0x140c27a86d90e12 0x127c382830b05d2 0x10c424c42e98e02 0xba44a34953885e) (w 0x1a8c21781bb085a 0x104c4a980bd1232 0x10ac218894f017a 0xba605e8701056e)) (q (w 0x24da209c2e711c9 0xc2c18283c90a06 0x1b243808705061e 0x1c0427a87090b42) (w 0x123426b8705017a 0x124c2158431056e 0xab44a140bd85d2 0x121c249853285d3))) (q (q (w 0xdc427582b28a67 0x43c299888101be 0x10c440580c7020e 0xc140df81bb085a) (w 0x1c021b8c30f0616 0x127c26b45338a06 0x24da472c42b0862 0xc141c183810a66)) (q (w 0x2394382830f0616 0x8e2299c6c9056e 0x127425e8493030e 0xae415b8371036a) (w 0x212c0d241b58a66 0x24660c8884b895e 0x15f4070810d009a 0x6d43808881122a))))) (q (q (q (q (w 0xc1410483710a66 0xadc15c830f0616 0x43a0dac0bd0de2 0x692052c10d014a) (w 0xdc60c882430fbe 0x8c2299c209009a 0x5f439fc2450e7e 0x43c06780ad0af6)) (q (w 0xc2c1828533021a 0x2f43788297061e 0x6d615c81b50d46 0x8c2299c49b09ad) (w 0x1e0e0be81910f06 0x15cc4a1c1910485 0x254e257894f8bce 0x1b224aac6f1052e))) (q (q (w 0x2f44aa87010706 0x5f425941b5836a 0xc3c18583050af6 0x1eae0c887aa92ab) (w 0x179c2b982e90cce 0x6d44848297095e 0x1bc4182830b061e 0x255425742e9817a)) (q (w 0x255e47286a3016e 0xc3c0da8909056e 0x1eaa4acc3050616 0x256e25785e70ae6) (w 0xba64ac82e90e09 0x2dc4acc7650c05 0x19ec351886d0ada 0x199c1748701052e)))) (q (q (q (w 0xc3c0da8909055a 0x10824aec3050616 0x13dc384895d017a 0x10c4299495d88d2) (w 0xa5c1b845338856 0x1bf410f860100b2 0x6d4484820912ba 0x1bc4182830b061e)) (q (w 0x1c042998705017a 0x2f637382b705d2 0x15f20dac0b701ed 0xade052810d01c2) (w 0x1b22174c4a109d9 0x10b405e84ed0952 0x6440d243718862 0xdc427e87088afb))) (q (q (w 0x87c27d86fc92bb 0xdc438480590c22 0x31c3c186a292bf 0xe0408782b7015a) (w 0x824026895f0c62 0x257436c89190dce 0xc2c18788810412 0x255c4a642b7860a)) (q (w 0xadc15d83710e12 0x250c27288408f07 0x13962a2871f0ee2 0x24660c8817d0342) (w 0x1e0c318824d0d46 0x1c243738209056e 0x9a42aa42b786e2 0xfec0f881e9039a))))))) (q (q (q (q (q (q (w 0x1d9438c8771045a 0x5f40d085470a8a 0x14cc35181910e0a 0x109410482bb049e) (w 0x139438441e98dce 0x6440d041f186e2 0x1b9c104817d03e2 0x7ee0fd83fa83e3)) (q (w 0x127449087551281 0xc14185830f1102 0xaec0f886a28577 0x7a615b870103d2) (w 0x6ec38285cd0a65 0x1c142e688e483e3 0x13fc49b42b78376 0x69c3c0822c8577))) (q (q (w 0x1a8c132837182fa 0x13dc38281f10a66 0x107c37e857b00be 0xc3c18583050412) (w 0xba438481e90de2 0x1516218842d017a 0x151420a804b0bdd 0x1bc4251842f085a)) (q (w 0x129c276454583d2 0x17be168857a8b9b 0x1e7a3c0c05f05ee 0x2204255841d0316) (w 0x179c2a6842f0412 0x10b40f486f1095e 0xc3c48485450e02 0x1e023c1c3050616)))) (q (q (q (w 0xb6c187830b060a 0x12bc2f287bf0f06 0xc3c48485450e02 0x1ec22a2c3050616) (w 0x211449b404b8096 0x126c26a47818f66 0x1d123c1c42b0862 0x13fc38286d9070a)) (q (w 0x1e7e37e825309ee 0xba43c0841f0e12 0x10c425787010946 0xc3c1858305085a) (w 0x7a437880bd085e 0x107c3cf48e58a8a 0xc1421684a30f02 0x1e06217830f0616))) (q (q (w 0xc142bd805d1291 0xadc351830f0616 0x13ec37e821f0c02 0x1c243c0870109ea) (w 0x10b421882090b9a 0x2f4187830b060a 0x15342a281e90de2 0x105205ec8e50bce)) (q (w 0x11c3d8404b8096 0x8ae115836c83d3 0x10b421884a91201 0x4c4016812e8617) (w 0x4c63c18704805b 0x4c22a2c2d10ee9 0x8e2098c3970736 0x69a3c0c4870926))))) (q (q (q (q (w 0x227c084478380be 0x170c202479f86f6 0xad427645c38b72 0x10c4299842d0942) (w 0x12e251804a8f63 0x15843b888430de2 0x1b9c057817d046a 0xa2c35186310c9a)) (q (w 0x10bc0dd81f104a6 0x10b405e847f0dfa 0x1c2429982650856 0x9620f8c7050f62) (w 0x10b402542598ee6 0x2102025c42f0376 0x11b42db87738ee2 0x5f421a83fb03f6))) (q (q (w 0x12c37881910dce 0x1bf40f8824f0d46 0x10ac21680bd08fe 0x7c625286c88097) (w 0x12c382849b0976 0x12ee17487088097 0x1b64185c30b0d91 0x13dc28287090f63)) (q (w 0x2f423f86fd0096 0xed2025c42b085a 0xc161878305070a 0x1dac18286b90c61) (w 0x5f405c82350ace 0xe5c25184bd0dce 0x1c7c4a143058c9a 0xa5c05c822f0ac2)))) (q (q (q (w 0x1bc432680bd058a 0x13541458265060a 0x1a8c24d84310856 0x1bf2182c533050a) (w 0xc3e025841f0a0a 0x1932421c8d50d91 0xa4c35188290506 0x21b406887270ada)) (q (w 0xf6c14b866702ba 0x10c438485a105d2 0x1b241688131085a 0x1512098c8430c62) (w 0x162435185a18e32 0x12041a48861006e 0x18c409884f70dfa 0x2f4215842d1086))) (q (q (w 0x250a098c3050e0a 0xb443ba840d881a 0xba4421c2970ccf 0x1bc421684310e12) (w 0x4c424e86a3061e 0x1c1427c83050e0a 0x1d543644131860a 0x8b2187c1310db2)) (q (w 0x170429182c704ca 0x5f4168843507fe 0x12c05e841f0dfa 0x127435183050e0a) (w 0x1742a948e5861e 0xd940be86111203 0x10b437e848105a2 0xb12308c0bd0856)))))) (q (q (q (q (q (w 0x10341fd4941817a 0x10d44a0829702fa 0x1a8c47286f10c22 0x4c436c830f093a) (w 0x1b9c0f883050e0a 0x7c606f89048263 0x5f402f81910fa9 0x94c35186311286)) (q (w 0x1bc414b8131049e 0x12c37e86e7083e 0x64427285a4860b 0xc3e098824f0d46) (w 0x8b42b3876b0d71 0xa2c13283970c9a 0x10ac218853309aa 0x1a8c0be804b096a))) (q (q (w 0xbaa206c131049e 0xc3c25d4045808a 0x1bc42168431060a 0x12c37e86e7083e) (w 0x94c318430580be 0x1ec2182c131060a 0xad429987050a0a 0x12c438484ed060a)) (q (w 0x4c421684310096 0x1c1420686e68097 0x18c4182804b09ee 0x1b9a025c13104a6) (w 0xd240258701111e 0x2f4215842d0902 0x21a42a841318dfa 0x4c60988630860b)))) (q (q (q (w 0xff2187c54f06ad 0x8d21abc17f05b2 0xa2c32680af1296 0xadc351895704ca) (w 0x8d60258701099a 0x1442206c05f05f5 0x8d2258c551031e 0x18c425785e70a46)) (q (w 0x1c1211ac04b0e02 0x1c0409882350a02 0x12a427641318096 0xada11ac42d0862) (w 0x12d6025870109ea 0x1c0225dc3af1199 0x12d4351804b0cea 0xacc24388a28a67))) (q (q (w 0x14cc13282c309ae 0x12ec32680b90d92 0x10ac0df81bb0862 0x12d435184e1017a) (w 0x1c0436c894d0262 0xd9424040bd8096 0x2f418587088263 0x140c15b40bd8db2)) (q (w 0x13f411a87088377 0x6fe05e804b0e02 0x2f402581bb0e01 0x5f4338822c8377) (w 0x1a8c02587010dce 0xb6c1a742358376 0x62c378841d05a2 0x255412189430dce))))) (q (q (q (q (w 0x6fc4078297090e 0x179c2f285730f7e 0x10942168431095e 0x99436480bd085e) (w 0x1c040dd86a3046a 0x71c0d1404b8096 0xb4441440bd82fa 0x6fe05d85108377)) (q (w 0x1a3a027c04f01ed 0xa1401841c785a2 0x15f40c181a2846b 0x60c0d242b78322) (w 0x6b42bb41838346 0xa1c41741ad84e6 0x140c354430b90ee 0x109627d86a4869f))) (q (q (w 0x188c31b83450c71 0xdae00d836a8857 0x8600d8021034d 0x1aa2216c1770e55) (w 0x82c2a8442f89ea 0x9a4116420b841a 0x10c61268236841b 0x12d636b83af0c95)) (q (w 0x1c5a299c1910811 0x12c0e0454f8096 0x15de02587368383 0x9fa308c04b0f8d) (w 0x12c3ed427f8096 0x192e025878a8c63 0x1ed2326c04b0fdd 0x12c3fc46718096)))) (q (q (q (w 0x1b2602587628d47 0x20aa36cc04b1049 0x12c3c646e78096 0x1bf602588328de3) (w 0x22380c04b0f75 0x12c35a40098096 0x1c1602587c88d6b 0x20fa384c04b0ec1)) (q (w 0x12c00747178096 0x4e0258012801f 0x7aa1f1c04b07c5 0x12c44a41eb8096) (w 0x74602581d08e6f 0x106a3b0c04b1149 0x12c15f441b8096 0x7ce02581f2857f))) (q (q (w 0x1fca2cfc04b0b3d 0x12c42447638096 0x1e3602588828f17 0x242a3d8c04b115d) (w 0x12c49747b58096 0x1f1e025893a8f77 0x20123e4c04b1279 0xa0c160404b8096)) (q (w 0x1f6e10481a08fab 0x1ad23f7c0090bd1 0xa1424f87f38e42 0x201600985948ff3) (w 0x24009800f0b9d 0x2096140854e901f 0x4c3f7c00f0fdd 0x23448681509057)))))))) (q (q (q (q (q (q (q (w 0x3c402408d81ba 0x2dc34d48058012 0x8140a8482f8c52 0x70425382af09e2) (w 0xac445f42af8dfa 0x186c05c86228563 0x112c27848338b1e 0xabe15882ae907f)) (q (w 0x2022424c43507fd 0xcfc2754877891a 0x4c00780149107 0xb4c49f488f8012) (w 0x229605a8518912b 0x24c2457c35907e5 0x167c16148bf8176 0x1944058863491cb))) (q (q (w 0x195405886389217 0x19140588628925f 0x105622d84149263 0x189249dc3a70c49) (w 0xfda49ec35b06c2 0xf3c312493f86ca 0x252e19183f29283 0x8da2ecc2910bb1)) (q (w 0x1a2a318c0c50c62 0x4a4a6c6bf088e 0x22a24aac3a7075a 0xa2c31f48a9855a) (w 0x257608b862492af 0x1bf244cc89901f1 0x129c3c244e789ce 0xeb449d495f88c2)))) (q (q (q (w 0x1b7c27b86da9277 0xe9c4aa87ee92c3 0xe941d5882a8fdf 0x258e1af83f692ab) (w 0x137a4b2c15b0c29 0xeb4484496784ca 0x1f0e3e185a692d3 0x169a4aec95d0299)) (q (w 0xeac31247998f32 0x72c0d6496b874a 0x72e1c283f4835b 0x259a4b6c0b90ca9) (w 0x1dc401a496f8a46 0x10a42b082d912e3 0x25ce0be84e50462 0x250a216c17b0859))) (q (q (w 0x1f7e14b81a50fbe 0x5324bac1f50e11 0xbc09549778aee 0x25ee02e881492f3) (w 0x1b8a4bec3531039 0x15344b8497f883e 0x5f41fd85c10b6e 0x2606145873892e3)) (q (w 0x20f20f5c47903d5 0x11e626184ed0686 0x15da401c803088d 0x7e416249838bee) (w 0x1eb20fcc54f09da 0x7542a747ad82ce 0xa2c3bf87490582 0x261e1c288e2930b))))) (q (q (q (q (w 0xa14127849b0fe5 0xb0c404859e8fe7 0x262627f870a9013 0x16124c5c44b08fd) (w 0x118c48d458582d2 0x6f42cf82c69237 0xd5c01a498d893e 0x15bc38c85490b8e)) (q (w 0x1a22e3c17d0ada 0x952034c12700d6 0x153c48d406b8452 0x70248dc6e70512) (w 0x1f4312498f8882 0x1f60978133022e 0x137626283a909b9 0x8b23e0c7c10d79))) (q (q (w 0x14c0d2499182ee 0x265624d86be9327 0x24d2461c3d31185 0x126c4a64935894a) (w 0x1f2600387c8929b 0x2320f8c3cb03e1 0xab4185408d8016 0x109e21384368617)) (q (w 0x7c201ac17d0069 0xc2404641f18702 0x10de25188fe811b 0x136426d84c7131d) (w 0x152401a427f84fe 0x200c26b48ff8ee2 0x25061e289409007 0x18f2292c5250a5d)))) (q (q (q (w 0x6f231ec6210162 0x69a13ec49f04fa 0x2e432447c18f82 0x191a4cbc69f131f) (w 0x1a4a4ccc69d0172 0x1fe2349c291075e 0x25041f947f9849a 0x44e089812a9283)) (q (w 0x19224cdc49b0fed 0xfc24cec62d0162 0x196a4cfc3a5078a 0x122c26c49a18026) (w 0x246c39c49a3892a 0xb0c1098708934b 0xa2c409827e8e13 0xf3c04581509027))) (q (q (w 0xb044ba82c6879f 0x269e0fa81c092eb 0x25d24d4c21f0905 0x58430249ab8516) (w 0x83c02e81a4935b 0x26c61298638935f 0x26ce35284ff0d55 0x5f42e1846b03f5)) (q (w 0x1c2c27f871283f7 0x13f4283870e88d7 0x1474117446b88d6 0x6cc159451d81ea) (w 0x153c02545c3835e 0x1104345404b8512 0x1a2e250804b0a9e 0x1534291836b0c05)))))) (q (q (q (q (q (w 0x5f44b883fb0b82 0x1c8c30343fb8322 0x11c40fd472387f6 0x1a0a0fdc19107f6) (w 0x2102238c173114e 0xa5c225824901e2 0x3c60c888b11266 0x231a0ccc24f0331)) (q (w 0xab446749718786 0x1194155812c919f 0x53c054811a825b 0x13ec34a40a982a2) (w 0x12c320414f8d12 0x119626184a10e72 0x247a320c3cd12bd 0x64405e4739815a))) (q (q (w 0x85437340bd8a9a 0x27c0ee802692bf 0x255e1428956804f 0x41a390c7210ce5) (w 0x2cc28c49b580c2 0x26e61af8908936f 0xafa4ddc32b013d 0xe441d942bf8d16)) (q (w 0x4cc095832107da 0xb44214468b8146 0x4c2c149bd82fa 0x20624dfc00f0012) (w 0x226c25749c18706 0xe941d589be9137 0x270e05b80f4937f 0x1b20c6c18d0961)))) (q (q (q (w 0x122443b431f863e 0x9d613a859e8963 0x1b6641886a30db2 0x1ada43bc3a507e1) (w 0x238417549c581a2 0x1f5c1fc869c938f 0x272e0b0889a9393 0x11044e6c28909b5)) (q (w 0x274616883f8939f 0x1b0a19fc33f0901 0x10cc1fc49d38d72 0x275e38c89d589b6) (w 0x27660668065021d 0x1baa4edc4ab06e9 0x1c4c35386f512e6 0xdb411787d693bb))) (q (q (w 0x179c2ef85230e82 0x200c4ee8265095e 0x27761ba8487091e 0x27724efc4a90f09) (w 0x5f42a949e1815a 0x278c48b86a693c7 0x27744cc899705a2 0x277c4f0810f009a)) (q (w 0xfd419a833913b6 0x276400487f5078e 0x21fc06780e101b6 0xeac1cb8381126a) (w 0x25ca43fc3a5075e 0x173c3c385930172 0x36c07085e9002a 0xcd400782ea8f0f))))) (q (q (q (q (w 0x179c150824a932f 0x203c257877b0322 0xeac4b580090a7a 0x1852125c0cf074a) (w 0x1774257870b135e 0x91c2b7871f0a92 0xa8441a49af8322 0x198c37c8835895e)) (q (w 0x92c3fa89af0dea 0xddc06f80cf04a6 0xeac1d283f5132e 0x12a41ba49af8702) (w 0xe041fa8997135e 0x276643f83a50756 0x24125806511d5 0xf1c1e4800f0026))) (q (q (w 0xebc1d5838113b2 0x276643f8253074a 0xf242b988f70a79 0xdd42f380cf0ef6) (w 0x19416484af11d6 0x25ac00780130012 0xe941d783ab0702 0x2764255887f04a6)) (q (w 0xf1c17189da80cb 0xe044ec80650ef7 0x8bc303899880cb 0x207247bc2650516) (w 0x23dc33b86010bde 0x179c2f285230f7e 0x23de1a48925095e 0x1baa4ccc49b11a9)))) (q (q (q (w 0x994385820f06e2 0x185433b835f00ba 0x209c4cc88f70c4a 0xe041f883c1124a) (w 0x20ac1af842486e3 0xf241b886ab0d4e 0x209c1f889250782 0x1964cc838100ca)) (q (w 0x209c339882b06c2 0xe041f883c1124a 0x81c27d853c91ef 0xdc449f893d06c2) (w 0x24941e083c911ee 0x26641c0882707e2 0x12a4255824a86e3 0xc4416488c106ea))) (q (q (w 0xfac3dd800f0026 0xe941d5838106b6 0x63c133872a8497 0x5ec0bb8243045e) (w 0x179c25985730a46 0x196c05c82a1095e 0x4c004888f0a7a 0xf244b589bf001e)) (q (w 0xe041fa87fb078e 0xe941d783ab1332 0x277c4ed89ae8a7b 0x21fc18883350672) (w 0xe041f5824b00ca 0xdc41d283ab1332 0x14f41e3895480cb 0xe041b8806507ea))))))) (q (q (q (q (q (q (w 0x92e1e388d080cb 0x1cd2032c7f900c9 0xf0443b4371890e 0x14f6243837487d7) (w 0xdea395c3cb01cd 0xdc41bd4735891e 0xbb61b982ec86e3 0x20f21b9c26f0e61)) (q (w 0x1a9a398c4a90792 0xa242bb47bb84a6 0x6cc0dc82208ff3 0x21fe1368990907b) (w 0x16f2468c2c906e9 0x193416048f7870a 0x26463eb840c927f 0x10660b781730831))) (q (q (w 0x26be1eb83d31055 0x205a49ac9350cf1 0xfd20b7c17302de 0xd041be41738702) (w 0x102240bc1510952 0x1a02204c19505be 0x179c2ee8771017a 0x5224ecc685095e)) (q (w 0x43416081290132 0x1884129810b019a 0x26611480070022 0x5240a683d9011d) (w 0xb02047c1b7001a 0x33404c808f0252 0x1a3412983830216 0x195c114829713b2)))) (q (q (q (w 0x36400680110b66 0x23e4a18621000e 0x23e04785c70d01 0x199c2a2829904b1) (w 0x1a442c983fb0876 0x16cc25283830e8a 0x23c00680070022 0x1aea047c62104a6)) (q (w 0x44003808f13b2 0xbac1be408f801a 0x12a4278845d0133 0x36619a82ea819b) (w 0x204429e871b076d 0xfd41f8832101b2 0x188400683810792 0x140c33e412982e2))) (q (q (w 0x166c34886730252 0x16cc200869109ea 0x340088007011e 0xa1424f87208253) (w 0x248433c41498ce6 0x9340a481290d1a 0x23e310808f0ce6 0x52094c3c902e5)) (q (w 0x175c16880d10526 0x25344cc865b0516 0x141434a869110ae 0x16cc0d8846909fe) (w 0x442c985070d1a 0x26f200ac00d000e 0x240c3394173816e 0x5c405680b70c7a))))) (q (q (q (q (w 0x19ca0b6c0eb02da 0x5b605b816d093e 0x6de339824d0291 0x19cc0a4c24f0291) (w 0x526114814884b3 0xa4e2b088ff0ac9 0x12fc31ec37f0cf1 0x19f2390c4010842)) (q (w 0x1f6a31ec0150c7a 0x9a405d82c7031a 0x8b4118887f04ca 0x1e842e0854d0a46) (w 0x12f424e85e902fa 0x1a0c25182d10c7a 0x10d434284690e42 0x5433e89350d22))) (q (q (w 0x3400380110b26 0x1a160b985d68c7b 0x18f412782530bd2 0x3400380110b26) (w 0x1c8619083f08c7b 0x3431e85010d75 0x1f6e34880070022 0x22de25788b710d9)) (q (w 0x215c2eb82970cb6 0x16cc3ed80650e62 0x5433e863d0d76 0x560088007001a) (w 0x1f6e1b6839713a9 0x540a748ff84ca 0x1c31e86bb08d2 0xdd200ac00d0022)))) (q (q (q (w 0x1dba0a7c4a506fe 0x1aea31ec38101be 0x2d428b476f89f6 0x6d602f81b49207) (w 0x39c4cc84f70b29 0x53c1bf83cb06f6 0xaec25280150592 0x54180830d060e)) (q (w 0x5744e142bb8ede 0xed414588028edf 0xaec2cd846908ca 0xed600a8301061a) (w 0xed4232c5050b29 0x12dc1bd43b587be 0xf6c23380e703fe 0x6e415384ef05d2))) (q (q (w 0xed4254824f044e 0xb2416584690932 0x166c2548015060e 0x11920dcc0eb0576) (w 0xaec2cd81b90986 0x6e424d84648373 0x7fe1e4814e8373 0x242412989c108c9)) (q (w 0xb240ff89370372 0x54180830d060e 0x24da0dcc2bb0b36 0xc3418383c90a0e) (w 0xaec2cd80150602 0x39a113c1b90d76 0x24dc2ca838110ae 0xdd41be85070a02)))))) (q (q (q (q (q (w 0x12a40dc86bb044e 0xb2418682bb0b36 0x220400a8301060e 0x541868301060e) (w 0x89e1e388e08373 0x16ca153c3c111c1 0x16ca15dc0bf018e 0x6e2174c06300c2)) (q (w 0x91a1dac2070012 0xcec04d44658322 0x149407c44998146 0x166a0cac051032a) (w 0xdd2072c0e301ca 0x17c0a043438686 0x24d64a186f88283 0x22724a6c05f1135))) (q (q (w 0x4724e0c05101a6 0x9a40c6411d8722 0x27660be842893ab 0x1baa4eec3c106f1) (w 0x20cc3f149e18936 0x279e06d837a93cb 0xcdc4f4c3211055 0x129445149eb871a)) (q (w 0x27b627b86aa9147 0x1a624f7c4f70d49 0xd6c41548a39146 0x266434c49f186c2) (w 0xeb403d49f38d52 0x30c3f7807b8606 0x14f434c49f5800a 0x244424484eb10ba)))) (q (q (q (w 0x1ecc00183850942 0x27e61e4869893ef 0x20430249f793ee 0x15c4048853f013a) (w 0xc9c12482711036 0x644150863f0652 0x1a841e389f51056 0x8cc06780170006)) (q (w 0x1a7c4518659070a 0x27dc355869d11ee 0xee44f9839704a6 0x3a2040c38d13d6) (w 0x20447e409d9146 0x23dc04e84a50fea 0x94c1c282330006 0x217427589ec8103))) (q (q (w 0x1224074800306ea 0x8cc3d984a3097a 0x1a944518253070a 0x1ecc21089f30102) (w 0x27411940e98102 0x4a44f6409d870a 0x1a9407489eb013a 0x2064f982530102)) (q (w 0xfc204ec4f713e5 0xe1404e86ab13f2 0x258c415409d8102 0x14fe1e383c101d3) (w 0x1a9404083850d32 0x20604088bb013a 0x43204ec9f90d55 0xe1420f87871142))))) (q (q (q (q (w 0x138404089ef094a 0x1aa404e8253097e 0xf1c41583ad12aa 0x1e1e34c8385071a) (w 0xd7c41583c10d31 0x24941fb84f70d4a 0x27cc3c3809d070a 0x17a606d85e8813b)) (q (w 0xe14252837911c2 0x20634c809d0102 0x1fc204ec0e10bd1 0xea441545e980be) (w 0x1a7c41984610f0f 0x24cc06880f110b2 0x266414b862302ba 0xaac3da88570cb2))) (q (q (w 0x1a644ca89af0986 0x1aa4339854f0512 0xce41fa40f18ea2 0x3c434d837f12aa) (w 0x1ed44ca89af1266 0x19cc2a782ab0512 0x1aa434c84c30ea2 0x3d43b9852e81e3)) (q (w 0x1a7c419815501a2 0x246c14589570c46 0x178422586731332 0x265442686590942) (w 0x1a6407888b1135e 0x17864d980f18d52 0xe743d9c6b90d39 0x20cc0b1805f0f86)))) (q (w 0x238a3dac63f01d6 0x1aa43da86230706 0xb823e1c699094a 0xd443ee86bd00a6) (w 0xfbb 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910703620),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1335409),(16,162730942308357),(18,1531274453324038149),(19,62871669742819887648219278),(22,990895282651873413),(24,1139531664621764789),(26,13209201878897367883780),(27,12147499033),(34,126457663250575),(37,9408979023553701060770),(39,1261021641035644935),(42,1333121018260299781),(50,139103322169497),(52,386578382959305064947376266618520136220689),(53,136351858229301),(55,9408961006405741690977),(61,68009641230048174714011781),(62,5030582337589516297595148469174392),(64,1121520014354227252),(65,1909594965038891037),(70,8191286701271551254663),(71,10939588632),(76,74357424408490929240064134),(78,7932910683750807928884),(82,972878684850643080),(83,999886538451083406),(84,67103426624814251014062222),(85,1121523314164293729),(94,15976492714780099649589),(101,195721459179597),(102,631422266302677912840251293830),(108,126457864577158),(114,9371914350785645805694),(116,596755109130455911304506277940),(120,1148554806257745972),(121,24181099080591836279111688),(137,6936691930377139413132),(142,995397782834733202),(148,1148541614467711129),(150,140202833731759),(152,8892402629996791070865),(158,3481957),(160,162734633418777),(161,24092590118),(164,139104932503715),(167,1121520017173307590),(178,711654512695975969),(180,224853684822022),(181,12617973809),(182,139099159863317),(183,1071983719337214115),(185,6778429465),(193,89471284000410157895974916),(195,11544076420),(196,12080947332),(198,477413449291587588),(202,463888355483107335),(203,1148554810352263352),(204,1139547611298726069),(206,180325276237849),(207,153933775577108),(212,153933775577095),(213,20805312550),(214,37480611392548597034950684),(218,153935184863254),(219,139099160911924),(220,80273342496881),(221,15385431335370928988252),(222,1098981675722277045),(223,218256615055366),(224,102266259734690),(227,23891632229),(228,2287567419519688425480),(229,1121520017173250201),(232,9408699766287916875924),(235,9002839869819446263940),(240,1067474069576982676),(243,9298163434072474353694),(244,11678310551),(245,9408947495606993428642),(246,196819493986351),(248,1040455223410417817),(249,828761848111423633),(252,77078245480456139811684514),(253,62129320009781),(254,132503903371409),(255,1148554809278390470),(257,77078245480486929828659406),(258,131957436235919),(259,1080983771162443888),(261,1783487581959700529),(262,1387177408666705956),(267,8892267488468435869836),(275,9076811512942943658119),(277,12544200338675702603813),(281,972878684850667653),(282,139102986371253),(283,846777897163456660),(288,1139511872942522516),(293,1013428677844263057),(300,139104932356148),(301,1927574729402048538),(303,1148541614534877334),(304,981889732597473426),(312,563005484932898845),(314,1085471426193268898),(318,139100771778741),(319,76473561187221733714968733),(327,1148557009375109293),(329,1391668916484743172),(330,1135011022027219100),(337,139646097719393),(339,9076811514592278274183),(343,77077876437481676621471894),(344,1148539962515513494),(347,89471284013947345996677124),(349,963869836328476806),(351,631425893781221133866136699042),(356,896305396087570564),(357,124804368744580),(359,170431214698503),(362,24025817167),(363,1139531664151838868),(370,8191327264457945718919),(372,963854442695893129),(373,126457663250566),(374,1035947224662728838),(377,3394561236020217675784),(382,224307486244940),(384,923326993851793540),(386,32038674249289997230465028),(387,932334193106534532),(389,77078097884006441846825117),(390,986377388634980484),(391,33853834091343343000322064),(392,119860593524899),(394,229254953050189),(396,1135043453593067613),(397,139102919237789),(399,9887945740058032709636),(414,1108004270019043478),(415,8892393607403165769904),(417,9076874563337726845126),(418,1148557005348339736),(419,8892371093253319286929),(423,1135006070264832052),(427,23891582981),(437,162730271219717),(439,26105397252),(440,76473265944738765915865238),(441,1387177408263856153),(474,8855419053362740609158),(477,4685644149102332813320),(478,8080520668436440973452),(487,8301967182756440096913),(488,1148555360443572383),(496,132503769120913),(497,42041825443648048303734247538453610658),(498,85768618057749),(501,1139534415481471191),(509,59380540940341),(516,196819964190727),(518,180325276221465),(519,103915996545052),(520,1085498367650930864),(521,9076838537839242371207),(522,74357830281905344559308966),(523,1071984270166769830),(524,1108013067185733795),(525,77078356160951918754439330),(530,1080962875139235892),(531,4169455108548314046470),(532,454900949316829204),(533,684616420914790424),(534,93696436970541933161390086),(535,1135006070667681844),(536,846776246755074196),(539,1139547611097522360),(542,13429788193594314162220),(547,131957301805228),(548,138554371571884),(551,196820165517391),(553,4685972950910813814828),(554,13503521126143398363182),(562,20804591638),(563,1080995317645164718),(565,139654621692001),(568,1148554810351706214),(569,558506282614112305),(570,7969822201690033627269),(572,1148557009710866622),(584,10201726985),(588,932341889620869256),(600,9039760383413524357277),(601,207261498900500),(602,1139532208941039644),(605,139104060448925),(607,136904768684216),(608,140204712886453),(617,8191210140077953040531),(621,139104060407996),(622,9335151509363181977757),(623,169328817643545),(625,927837191354343567),(626,19932373095),(627,77078097884006442517938335),(632,140203706269886),(633,16912449605),(645,1396185706023608345),(646,136905640345637),(647,26373832708),(648,26642268164),(649,139654890127481),(650,33853833920188962826453008),(651,27179139076),(652,27447574532),(653,229255422976068),(654,2213847997219260776468),(655,486444289791393800),(656,2924841),(657,3547445),(658,18857902102),(661,3547409),(665,196819964190790),(667,3514649),(668,3547417),(669,3514653),(670,1103503968993730758),(671,596755109241145382946622308404),(672,3547423),(673,3252517),(674,23891583029),(676,3481897),(677,571986291881926681),(678,3547433),(679,140200551743650),(680,1783483730447679532),(681,463926291520061448),(682,1819512527466643500),(683,1603336998922854468),(684,180326685523976),(685,1837526928593756238),(687,3350833),(689,3481929),(692,139653010104420),(693,8523404687681248616600),(697,3547447),(698,1148550411634589886),(699,105014904504479),(700,3350845),(701,119860593524836),(702,162734633517064),(703,3252551),(704,1765467134257324038),(705,80273342496875),(706,179773708083206),(709,3449161),(710,767554864691446071364862287876),(711,98966515687445),(713,80273342496868),(714,1134987379439861884),(715,217710416478284),(716,3911061066182694387756),(717,1143994578694602878),(718,1771058585455820980232),(719,132503634845858),(720,27985223733),(722,1333121018595950600),(724,1080944183911415920),(728,3088713),(729,117657543164036),(732,1333121018596032550),(733,3121509),(734,1121528813870317752),(737,139650795937950),(739,170980971159605),(742,1148555359906750654),(743,1035908187637710950),(744,2433145),(747,684627416702812184),(748,9334881263145278742681),(749,1008886589873487968),(752,9187559511582294417460),(753,3088743),(756,53330877587481),(757,657604719426961424),(758,3416445),(759,119860593524805),(760,9076811514592278274246),(762,3383679),(763,1139511872942645421),(768,981897982155816976),(769,169331569106964),(771,169331569164341),(776,828759099332354205),(783,8892344072205847748753),(786,1117012568181407864),(792,55617266207344130883035289),(797,711654505246302225),(798,1013428126947205273),(800,1148557008704381135),(805,103915996954786),(806,103915527094429),(813,711649014467035166),(819,56631627333685),(824,9298244511517264969932),(826,66524480446484),(827,1139534415280054460),(829,140204444549301),(831,139104395829405),(834,5608467797629438042165),(835,1139542662220849300),(837,5111704542923278284822045606903944),(839,195720251220036),(841,1139534412930850964),(843,8892344075504718643407),(849,1085470876638658719),(854,1148536114828820639),(855,140200082014383),(856,860283745827127432),(857,77078356133924276226678990),(858,139100570427554),(859,544953148775776276),(860,1531279404817424409),(861,1116972980930379896),(862,1477242806694608904),(863,1148557009576632508),(868,105015844151461),(876,1085468677414076575),(883,139100905914530),(888,1139514621721690274),(894,77078097798411661318832287),(896,855785096418181265),(898,1148521271421845649),(900,76473561092629649805295761),(907,102266460979345),(908,3416421),(909,1098977826827378841),(910,1148536666665377990),(911,3383607),(912,1013431976446271693),(913,93096623288861797659746357),(914,279240770760917012),(915,279252316102795286),(916,20804788271),(917,68010305569537258440245382),(918,131401304367238),(919,1148536666664984729),(920,1148557008301646014),(921,134702322122872),(922,1130522268155822230),(923,9408947495606255190178),(924,9335133486166498844693),(925,76171551115762207072157726),(926,1148555360443490463),(927,279252316371206164),(928,3416405),(929,229251731456020),(930,1139547611432943800),(931,1121520016703086742),(932,1148557009576886460),(933,14361731109),(934,9335178535356911689821),(935,16712130686),(936,136905640345652),(937,139104060145843),(938,1121530462735098040),(939,139104999932085),(940,140200082014367),(941,3088693),(942,1148541610709139598),(943,1139548159443640477),(944,1085491219885858953),(945,1148550408480137378),(946,3416373),(947,12349472829),(948,2924885),(949,3514709),(950,1134990675491397656),(951,10330613559580342558742),(952,3383655),(953,27716862055),(954,195719848296501),(955,1148554810553467064),(956,1139548159779184797),(957,1040455223477985487),(958,703187724824897537175839735820),(959,139100570386589),(960,1112492474403037348),(961,162730942431257),(962,1148557009711120606),(963,76472712479359560427216948),(964,477424446555078660),(965,9408979020801566482594),(966,1148550411634221218),(967,10201112600),(968,187472101801992),(969,1139531116677685405),(970,9335160520960953245874),(971,139099966333085),(972,187470289600537),(973,7674638263315883761806),(974,136905708339381),(975,609136020532996763450292224148),(976,1603340847750348853),(977,195720318328885),(978,131955757670497),(979,1080947481976250392),(980,131955757654113),(981,1396172513494687769),(982,1261061223655587857),(983,1148555905367113890),(984,846778996876394641),(985,12544596668636446564377),(986,810733701343641625),(987,1080962875004821556),(988,170426852696089),(989,833264897378680884),(990,1108007568553459783),(991,3514697),(992,4169401047208830468104),(993,9187289282410512654388),(994,1085498367650144305),(995,828759100137685149),(996,6862968002277859770501),(997,17046683717),(998,1121531563521802421),(999,9408965512754818957487),(1000,8191210155471250104470),(1001,180324605132825),(1002,104465954152605),(1003,12080160820),(1004,169328347742233),(1005,107606942871186185640247316),(1006,812187197394931635963761901636),(1007,860244156898131976),(1008,136904768684185),(1009,3394507171931082620936),(1010,262466865186095392525568417819),(1011,8117414164280441471121),(1012,1121520016703291573),(1013,23891583012),(1014,170428396429334),(1015,68010231742057156204273716),(1016,436886549196644360),(1017,16980582581),(1018,1085491219751690447),(1019,1148554810553598168),(1020,1139515721770090655),(1021,1013428677844271263),(1022,24025817158),(1023,1013431976647655581),(1024,1013430327178879133),(1025,76473782561672414241456312),(1026,1135026966690889852),(1027,9261364504478491115668),(1028,619042864433931441464321237149),(1029,846777897163235461),(1030,16643981381),(1031,1035947774888738918),(1032,1148538315999994054),(1033,76473561187221734788710557),(1034,1477242804748034056),(1035,77077212323189069018554518),(1036,1148557009912266936),(1037,1085497266528518319),(1038,180325276221457),(1039,1080947483116970008),(1040,1135033556780458077),(1041,1135039057157390385),(1042,1148522921024987298),(1043,1013430876867526809),(1044,126037453499358650271760452),(1045,981897982156111924),(1046,77078245480483081605071047),(1047,1008905282778824725),(1048,132503500660909),(1049,98966516727829),(1050,69827108790294),(1051,131957301944485),(1052,972878684850651271),(1053,229252201357332),(1054,131953946140816),(1055,140202632265839),(1056,24025874535),(1057,105010273493045),(1058,9187550532977523703905),(1059,1144011620587798544),(1060,13134644792563807584292),(1061,66523675017224),(1063,1148557008100319422),(1064,1108007568552812567),(1065,77078171589914098054824056),(1066,131407076188294),(1067,140204712845471),(1068,279240771163594772),(1069,1261025489930362888),(1070,131407277514886),(1071,9150589481488032718968),(1072,180326685605913),(1073,1837524728295251974),(1074,140200350449823),(1075,238046817804313),(1076,218254736023556),(1077,153933775577110),(1078,170428463308825),(1079,1603350194404761668),(1080,9408979022452847386812),(1081,1135043453593198689),(1082,9150553421901131186296),(1083,1139534415682822360),(1084,1121530462063755417),(1085,4575296993366853124140),(1086,1139547607070425236),(1087,169333179719725),(1088,119861130412236),(1089,9408965512753544028359),(1090,170427591024662),(1091,9335169515514481582200),(1092,229256563826765),(1093,196819493773319),(1094,2951785314162456076296),(1095,981897982155915292),(1096,66527702065188),(1097,27985281125),(1098,58279351328774),(1099,77078245480483081000902790),(1100,2951785314162053398536),(1101,544953148775759880),(1102,544953148775776264),(1103,126457663250569),(1106,224851805773830),(1107,1148554810352263394),(1108,1148555360644874399),(1109,6789108968389319204997),(1110,98966516703367),(1111,1085491220154384591),(1112,1148557009912316094),(1113,1477242804748099601),(1114,186923755470868),(1115,66524614483993),(1116,10330415389101976133654),(1117,1121520017173348505),(1118,1148550411030347951),(1119,32038674280816295408738310),(1120,8191327264457878585478),(1121,1148538315932745878),(1122,1085491220154384529),(1123,1148555360108077278),(1124,1148550411231813822),(1125,1040450275608412310),(1126,139104060407965),(1127,140203907473567),(1128,609133602681357510002217107588),(1129,2924853),(1130,136905573982361),(1131,1121515064739938452),(1132,12349472831),(1133,197367035363353),(1134,1121530463808970968),(1135,170432825384985),(1136,1108007568621101191),(1138,1085471976418918562),(1139,77078245493997728710770894),(1140,1130525566757953671),(1141,65287750332474188973015172),(1142,990891434361176212),(1143,123709823844433),(1144,1950128460190179353),(1145,8892402629995650343087),(1146,140201759989950),(1148,1139534415280079053),(1149,8892253978219175354504),(1150,74357424408491479600316550),(1151,107606942871138354669789204),(1152,463926291520061457),(1153,222652782518278),(1154,1040453574210543766),(1155,9150292209824074612856),(1156,981897982155882520),(1157,1116978479696379925),(1158,549711270947250233615007760526),(1159,139104060465309),(1160,9408961008054606168217),(1161,27985223716),(1162,7969961814929628668051),(1163,8121016342),(1164,572013784303312944),(1165,1148557008704086178),(1166,1148557009375518910),(1167,9335133486166498844820),(1168,136903627546777),(1169,1108007568553852951),(1170,123709823844559),(1171,138554572218465),(1172,1148541614467629206),(1173,1085491220154261661),(1174,999917878961578119),(1175,1144000077460652053),(1176,1008892088639291413),(1178,1396255537897652286),(1179,1008926177124515936),(1180,9335047910074916995096),(1181,9150598491985956544632),(1182,9150598490336890331256),(1183,855785095948419229),(1184,74961702841846459052318840),(1185,20804591678),(1186,66524010545172),(1187,74357719596934552016502918),(1188,1333121018596032520),(1189,1067476821644902605),(1190,66522601168916),(1191,25300885566),(1192,8120680486),(1193,8121016382),(1194,9335065932723052249140),(1195,139100904914972),(1196,229254952820756),(1197,544992183921664025),(1198,5030587289350263811487800436637816),(1199,1139543209560907938),(1200,1135039062526124128),(1201,1085491220020134093),(1202,9150233644879191466009),(1203,169337474687001),(1204,68010231796101449700802584),(1205,9335169517714511872120),(1206,1144000075715223573),(1207,238056951423001),(1208,9408965510005369086171),(1209,572013784303312916),(1210,9335151500565008548002),(1211,8191129076934062063766),(1212,6936718951975306297477),(1213,180327490813969),(1214,180326417072145),(1215,1121528814003601508),(1216,1148557009576755357),(1217,76471605575623301466964127),(1218,9408979022450364006557),(1219,1139547611433017497),(1220,1117024657507024993),(1221,1085497268139065455),(1222,9335137972173671932066),(1223,1035913683047718933),(1224,1477279639193157657),(1225,162730942447623),(1226,1148557009912176828),(1227,1035947775090065607),(1228,139104932782233),(1229,1148557009912398040),(1230,1035913686403563541),(1231,1139534415481471135),(1232,65894058146376852752597022),(1233,139103456428220),(1234,9408979022453518598306),(1235,860289795288826018),(1236,1085498367650955409),(1237,9335151500564739932317),(1238,6641476413471297085465),(1239,9408843898519966613556),(1240,1144051206965936152),(1242,6789090952341408063623),(1243,1842001386330562566),(1244,72846082648514208631816216),(1245,8744693552372574724238),(1246,6778429460),(1247,1139534415615606891),(1248,66522601168903),(1249,1261037034869563414),(1250,544953149178454036),(1251,74357424408491479600316615),(1252,195725150224436),(1253,4464242683972142899208),(1254,139104060407981),(1255,139104395952301),(1256,23891640421),(1257,1531341527224393753),(1258,37782842847449505415356420),(1259,15385724089138387132484),(1260,55529901039636),(1261,1040453574210543814),(1262,9076811514592278274198),(1263,1148557009174118615),(1264,139104663568484),(1265,463926291520200712),(1266,445705567857926436460463071240),(1267,9076770979995400216723),(1268,8154442780211179585588),(1269,1004424226965717044),(1270,1144013269788139572),(1272,8302016732799110881332),(1276,1148541615004352564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755172,get4 s2755172 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755172 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62c1fc85210349 0x120c20b84330412 0x1e1a426c41f08fa 0x116422d827f0762) (w 0xd244c8445b8ce6 0x146c16d8589109a 0x211448784330a3e 0x107c22d869d0fae)) (q (w 0x2354311805f0f86 0x178434c87510d52 0x146c3e281a488b7 0x147e2c885890a9a) (w 0x25f41a489a90c09 0x112c28f87d71322 0x1f5c02f81911082 0xd2c239451f8d3a))) (q (q (w 0x1efc0d289d11322 0x17142e4854d0e32 0x12dc0c8851f0b96 0x1a742f0845b0d3e) (w 0x1a641c1862300be 0x18441df865888e7 0x131c1cb859f07ce 0x274421984d709b6)) (q (w 0x16242b187190b5e 0x18140b3835312fa 0x19cc4ab847307c2 0x47c07886ab0ea2) (w 0x188c35485e10f86 0x1a7434c87d70706 0xdb41cc878882cf 0xec421f83708733)))) (q (q (q (w 0x1e4c1bb83d91056 0x11ce46d840686e3 0x157406787ad0421 0x19640f6890306e2) (w 0x1dc428581a50732 0x15cc29c854d0e82 0x1a842c885890b0e 0x154c0bc817f08d2)) (q (w 0xb7416f82db00be 0x19621b8c19108e6 0xfe42bb85c111e2 0xe6633984330882) (w 0x137424083431055 0x181410f82c30732 0xdc44c8897d0692 0x6443eb847305b6))) (q (q (w 0x255c3dd867f0c46 0x1a742f081670e8a 0x1f0c08f845b0d3e 0x1aa42568699094a) (w 0x3c607886ab0ea2 0xfac3fa895501d1 0xd641af882a81d3 0xe5c1d789e482cf)) (q (w 0x18fc12589ac8687 0x18121b8c3af12aa 0xf2c4f8865902b6 0xfac1b883f107ee) (w 0xd24446865886e3 0xd0c1f883f70796 0xdfc02f87d706e2 0x1a6c04086230d32))))) (q (q (q (q (w 0x27c2078c6a901e2 0xd0e1f883f70782 0x92c1b8c3ad1055 0xfc21a1c343074e) (w 0xe663fa892b0fde 0x3c2220c53f07e1 0x216a22dc63f0746 0x59c3fd865902aa)) (q (w 0x1294040862313ba 0x20407c862288e7 0x196430f8604896f 0x33c25b815502c2) (w 0x11ce040862308e6 0xe6422083c106e1 0x1d043d943718fea 0xdc431f84730a62))) (q (q (w 0x116c040862300be 0xf244f6437186e2 0x3c41cb83f10733 0xe6407844418d4a) (w 0xcd41ba43998d4a 0xfd41f883ad06d2 0xd0e25283430732 0x3c21ccc34907e9)) (q (w 0x27a222dc6a509ee 0x53c1fa83f1066a 0x11ce1e484eb0992 0x122e46e848b114d) (w 0x11041cc883305e5 0xf240a782db0686 0x188c245805f0d32 0x20634e82d10102)))) (q (q (q (w 0x27c4179c32106d1 0x102c1f883f51022 0x1fdc1b8842108c2 0xdfc25284730792) (w 0x14f447088548687 0x11cc1e483430102 0x1962040c37f094a 0xd0e14b82ad0f56)) (q (w 0x15f21b8c37f06e1 0x1642be439980ba 0x117401f809080b3 0x774240809f0146) (w 0xb142a782ab03be 0xfe10f8759058e 0x172430287bf1039 0x112c23b8841007e))) (q (q (w 0xf6c18541df8ce6 0x107c20889ae8617 0x19cc22b806f0f1a 0x21aa205c0810d36) (w 0x1a7c06881910a4a 0xc2c32c815d0816 0x1a64040869b0ce6 0x1f1a220c6a70942)) (q (w 0x12fc0f584738d5e 0x110431187bb0706 0x1a6435384a10ce6 0x204282869a8883) (w 0x3c422086a50d32 0x26bc27544418d4e 0x19cc01f836308ee 0x13b42b981aa88ef)))))) (q (q (q (q (q (w 0xd4c4be81df0b22 0x12240c884770c0a 0x188c1c18879097e 0x102c34f87d70bd2) (w 0x1a6c220863f0942 0x1a6c3db86a70102 0x77e35380f10102 0x6a4069818f0a49)) (q (w 0x188c22087b48353 0x20434d81df04a6 0x3c20efc6990d4e 0x77c35586a709f2) (w 0x1106326863e8817 0x193223bc4331315 0x122e30886a3042a 0x1a9c20583710d35))) (q (q (w 0x1a9c0ef86ab08b6 0x4a434d41df8d32 0x1a7c1cc860486e3 0x19cc104878d043e) (w 0xf6c22f84e28733 0x27439b848111d6 0x1dc03980790656 0x18141b180a30142)) (q (w 0x12a4339804d00ba 0x1962039c2ff0d32 0x1e612182990e5e 0x25f416882d30305) (w 0x1e42a885150a86 0x15f40d181ed038a 0x15342b986a10322 0x1efc2ee87710bce)))) (q (q (q (w 0x1e60ef84af0bca 0xd2424084330a35 0x115c34e87d705f6 0x1a6423480790d3e) (w 0x1cc2f287bf0bbe 0x12bc2f3854d0732 0xd7c1b8407383be 0x1f5c4be40798d36)) (q (w 0x108a04ec3630c0a 0xcac240848508ae 0x181401f81050146 0x27434e82d112fa) (w 0x1a64339807900e6 0x15341cc85e50f7e 0x77c25684af0bce 0x11dc4e8403f8d56))) (q (q (w 0x1ce34f84231082 0x1cc22b8785069d 0x13240b34079895a 0x1e4463869b06e2) (w 0xfc4d7869d00e6 0x153438c87710732 0x12bc2f385df0bba 0x1aac25481df095a)) (q (w 0x140c34d403f8d32 0x9541a182c480e7 0x12bc2f385730d56 0x1a7c256803f0c46) (w 0x164302407983be 0x153403c8209043e 0x188c34f84af0bce 0xd3a02cc1df007e))))) (q (q (q (q (w 0x1f5c2f4863f0cfe 0x188c1e489af0d36 0x1a6435581df007e 0x55422082c680f3) (w 0x95432c80d1113a 0x1cdc27881af055a 0x1e3422b805f00f2 0x12a401f862300b2)) (q (w 0x77c25686730d56 0x271c408403f8d32 0x1e64cb837680b3 0x140c35589df0d51) (w 0x27ac34c833909fa 0x3a421286aa813b 0x27434d83ed13be 0x27634c833913d6))) (q (q (w 0x141c27e803f0d49 0x27604e89550d36 0x1a9404e85010d51 0x7b60c682468307) (w 0x1aaa195c5010d49 0x59c1c788c709ea 0x60c04e86a913d6 0x1ce04e86a900e6)) (q (w 0x60e16f82dd1129 0x12a440882a701b1 0x1a6c35583ed02ce 0x274354850309ea) (w 0x274354832b00e6 0xcd438e40738d32 0xe0c06f8378813b 0x1cc0ef40d9894a)))) (q (q (q (w 0x59e44582ce80e7 0x9e1098089004d 0x1a6a167c3c90d65 0x13f4355432b8a0e) (w 0x11741eb89de8673 0xfd403983f08687 0xd3e05a878880e7 0x232a1b8c4a90e6d)) (q (w 0x87c098437985ce 0xe3e10f80a28263 0x242101c4c90405 0x30c03d43998402) (w 0xb44437407b800a 0x143a205c7190187 0x74c4d340b38166 0x227c1bd41d384ba))) (q (q (w 0x124407b4425867a 0x189c05786428883 0x11de0dc85a888b7 0x2a225bc0150d11) (w 0x2a641e822103ee 0x26d20fbc4451399 0x87c05040dd81ba 0x13402e83490bd6)) (q (w 0x17943df855905e2 0xb8c04882d1095e 0x1a0422b816f05b6 0x1c008808f0d06) (w 0x88600a8689001a 0xb4425785b10fa5 0x115c0b7868105b6 0x1a0a00ac0150d12))))))) (q (q (q (q (q (q (w 0xa5c110801512b6 0x19e415686570556 0xdb20b7c54f002b 0x11c425b4221869e) (w 0x111624d86cc869f 0xc7a238c49b11b9 0x124176431f839e 0xbb612787e88093)) (q (w 0x36226ec3c310ed 0x52443e40d987aa 0x138e0d987c88293 0x66228ac3af1189) (w 0xebc4d541998936 0xf761ee88168a3f 0xafa157c4b7055d 0x3ac22042bf8936))) (q (q (w 0xf8e20c83e28883 0x65219ec33d0f3d 0x55c034419581a6 0x18dc05b86a880d3) (w 0x18dc28086328833 0x14fe26489708a4b 0x15761af83590af5 0x3ec07c80d31149)) (q (w 0x15c02885188b0f 0x31c21840518b0e 0x7400d842880af 0x139411681a30526) (w 0x1f5200dc17d0322 0x1c843fd401d849e 0x23a447e45198796 0x1b3a2c3c48f05fe)))) (q (q (q (w 0x94425e45a98702 0x16c607887510b5f 0x12fa2e4c2530c6d 0x132427585c910ba) (w 0x27440285f111c2 0x12841f881cb0642 0x72e31b837f0792 0x1324277829710b1)) (q (w 0xfc41fa8321076e 0xdfc252865302aa 0xfd22e4c0b70792 0xeb440285e1813a) (w 0xf241bf83f1074e 0xeda2e4c5c90bd3 0x172404043b78bd2 0x138425282ed0e76))) (q (q (w 0xfc41db84c90396 0xfd2040c3c906fe 0x2040e5c3f10642 0x14f2040c37f0792) (w 0x20436743b7938e 0x1fec19a88048103 0xe1431e80d90a32 0x13cc21440d98d9e)) (q (w 0x1b3c3aa850d0dda 0x42c05680bf0d52 0x8cc2ca45c9870a 0x1294212837b05ce) (w 0x172636785c9070a 0x107c2a48823034d 0x154c12286f70ade 0x1bb427980630542))))) (q (q (q (q (w 0x1d5406d850d0b2a 0x172406780410d9e 0x19b40408715009a 0x1061c284bf01b2) (w 0x43c06780ad0e7d 0x16c428682a1021a 0x20438a84a50eaa 0x1041c280d90cda)) (q (w 0x19c2020c2530d9e 0x5cc37640818896 0x1fec28c807881b3 0x277433680798796) (w 0x6d2286c0cf01a2 0x91c2d8c5710a6e 0xbb4354850d0b93 0x18dc36784a506fe))) (q (q (w 0x14360c884010082 0x36407887510f99 0x18dc28686f70946 0x1b2411b40418082) (w 0x7600e82c7037a 0x106020837f0d9d 0xe5608b83a70729 0x1652286c2a10cd9)) (q (w 0xa4a2f4c0c7017e 0x107c3ce429385b2 0x18462d4810a8bd7 0x1c5230fc329013d) (w 0x1842ca463f8ec6 0x36c2ca465780c6 0x18fc493467181c2 0x201a31fc69109fa)))) (q (q (q (w 0x22541b646738912 0x13a419882f88d03 0x19b434082a1069a 0x185c3a085f50f7e) (w 0x17742f283b90796 0x24b432b80ad0bbe 0x43408584af009a 0x1c0c31f86df0702)) (q (w 0x384019800b0e2a 0xe7436f43318d9e 0x43406283810ca6 0xb821a6c6cf020e) (w 0xbe416882d3056e 0x165c2a1857f103a 0x25c090813e856f 0x23bc17c82b70666))) (q (q (w 0xa8432983a102ae 0x24b433680c50772 0x150429587bf0216 0x17941c0863d0a9a) (w 0x13f425786df0bce 0x13432b80430c2e 0x1c0c1988397069a 0xcc00587150452)) (q (w 0x25e12686cf01c2 0x184433680cf1069 0x144c36f824d0db2 0x17a438a869109fa) (w 0x93431f4097812e 0x23d417941218dbe 0x4a43b1847503a2 0x19c42f4824d07e2)))))) (q (q (q (q (q (w 0xf241c0869101c2 0x97c36780970242 0x1b3c04b81210702 0x4864908710812f) (w 0x1b3a04bc6cf012e 0x2e44ec41218242 0xdb418e8788827f 0x162440a425f85a2)) (q (w 0x167c30486cb0816 0xa0c0de82c70f62 0x17c15bc2d10cf2 0xe240b98699093a) (w 0xa4401842e181d6 0x1a6417086cf075e 0xc6075838702e6 0x5cc34c86790d69))) (q (q (w 0xbce1ab878885c3 0x1a64367824f05c1 0xb86075838902e6 0x55430481f30cb9) (w 0x190c1d187e302c2 0x19e4170824f0062 0x1a641c4805f05a2 0x72018c0eb02e6)) (q (w 0x76141849d049e 0x221404a85010421 0x63c0d281a3038a 0x1444434855f00a2) (w 0x1f4c197859705fa 0x153444487bf10c2 0x177c2f285730a72 0x7436684af0bce)))) (q (q (q (w 0xdc36086930d9e 0x2b402f82d10d8e 0x190c05b8699016a 0x19dc440401d8162) (w 0x1de42628051924a 0xa441d7801d0062 0x2d636781730d32 0xdb44cf839700a1)) (q (w 0x177c0aa87410cba 0x66436684af1136 0x190c02f82d1050a 0x1a6401b86c1016a) (w 0x1b3c00e803102e6 0x2d6477886080a3 0x1b34127849d056d 0x2d43df85e5095e))) (q (q (w 0xdb41cb83a30c86 0x1b04028805f05a2 0xc40b98699006e 0x2d606582f28063) (w 0x1b3432e824f0db1 0x32e33c84af01a2 0x3dc06580c30d95 0x1d0429c813d0bbe)) (q (w 0x17c01885a70b46 0xc60b9869900a2 0xc2028c8a510c5 0x12b40ef401d803a) (w 0x1c6423789c88063 0x17943df88610bbe 0x188c07886a7095e 0xcac354869900ca))))) (q (q (q (q (w 0x77a061c0f10d4e 0xfa061c0c30a02 0x1a9c34d833909c2 0x214420340cb8062) (w 0x30c34e40f1848e 0x1ca065c0cb0d4a 0x32c34c83c90702 0x1a641c080e880e7)) (q (w 0xb6c49440e98196 0x7161f980ca8333 0x7141e588df0cb1 0x32c25785e70ae6) (w 0x1a6401886a7007e 0x1efc3eb82fa838b 0x181402d84af0bca 0x32c0e2834906ca))) (q (q (w 0x1ada0e2c0310d4e 0x34c02741df82aa 0x1d04108c681009f 0x12bc2f385df0a72) (w 0x25541d7832d0b1e 0x7141cb80cb0d42 0xfc21780310d4e 0x10ba01fc0310d4e)) (q (w 0x1aac01886a701d2 0xc601f862300e6 0xfe02d815b1139 0x1a92039c3090405) (w 0xc634e80310186 0x18ca022c3410089 0x232061c64f0162 0x26c1928367066e)))) (q (q (q (w 0x21604280610142 0x1ac4050832500fd 0xa040e9820100ff 0x84c03f408d8c96) (w 0x1e94368407f835e 0x9341638705043e 0x19e405f82e9011a 0x26e06286c1018e)) (q (w 0x1b4410f84f70d95 0x1fcc48882c7012e 0x93433c808d0136 0xba406380c5093a) (w 0x93433c8701017e 0x26e14282c0811b 0x28616082750589 0x93414286791319))) (q (q (w 0x3a612687628197 0x130413284df13f1 0x22041d5867707e2 0xe242f384dd0a46) (w 0x71631384ad095e 0xebc3a089d30c85 0x12bc1f885df072e 0x189c0e283cd0712)) (q (w 0x2e434041c5895a 0x112c12684090062 0x1b9c0d584f10582 0x220419683cd025a) (w 0xe941d783ab0c86 0x19e40c886c7072e 0x74e05c822e8357 0x130401881fb0d85)))))))) (q (q (q (q (q (q (q (w 0x15cc3a087710356 0x12bc2f385df0bba 0x1b3c27d86d1038a 0x1b2c28386c10a02) (w 0x10cc3d186c28357 0x71626084db0062 0x19e4362891b074a 0x22041d581c48407)) (q (w 0x12bc2ef87190406 0x19e4362891b0c82 0x1b0436786d10356 0x1b2c283850109f6) (w 0x1c642a286c28357 0xc20e2c4af0bbe 0x9bc117420381d2 0x7431342758172))) (q (q (w 0x1b0c0e2803101d2 0xc2074c1ab0cf2 0x2e432141c58c96 0x12ec21987a2856f) (w 0x148c38c8603056e 0x1b0c25785e70bbe 0xb8600e86c2856f 0xc406582e98c4e)) (q (w 0x13d436086cf056e 0x6ac07486d109fa 0x6ae142803081d3 0x89e1538227001d) (w 0xade14082190585 0xbce25384c909dd 0xc761ec83d50af5 0x214a154c2a90c99)))) (q (q (q (w 0x1d9c00d432587ae 0x263200dc9190412 0xf4c039432b850a 0x180c14989d88663) (w 0x1f62199c6c30527 0x122440443378e96 0xf6c4544339891a 0x270c3a185308683)) (q (w 0x34448b434d816e 0x8c407781a286af 0x15cc2a68523085a 0x245c2f3829b01a6) (w 0x3be0c884af12a2 0x6b21b3c3c50729 0x91c12287ed03de 0x5bc3d7826283df))) (q (q (w 0x20dc11b43878382 0x8de14287490982 0xfda1c4c3270891 0x18da1c6c3f5071a) (w 0x61402b4395812e 0xf361bf83ea878b 0xbca203c0410dbd 0xd841fb44098786)) (q (w 0x112602e87c0885f 0x1f8c298839713ad 0x5cc313446f81f6 0x4f43f544758d86) (w 0x5cc323448d8aca 0x14ae026810e89bb 0x150627f85050e29 0x1e6a08ec11d0255))))) (q (q (q (q (w 0x186a2a1c21d0116 0x5cc30e455f89ba 0x4f43ba457f8cc2 0x18e2041c17d0106) (w 0x17322c7c6ef02e6 0x17364538457092a 0xfda2f4c1730cc1 0x105a1c6c38d12d2)) (q (w 0x17aa20bc45905c6 0x14842d245eb8946 0x43c387804d1092 0x2ec0c689b10b7a) (w 0x180c43f820d015a 0x5cc2c78383091a 0x1b4438382d102fa 0x26642c745218dde))) (q (q (w 0x148636885210e2a 0x148401882ed0da1 0xc449086d08beb 0xdc01846058a42) (w 0x17d437085210c23 0x2122290c6050c72 0x17d60be860311a6 0x834026818d0b49)) (q (w 0x1534291810f10fe 0x17d42e080ad0176 0x2484018817d0f42 0x1b5c36d82d1086a) (w 0x181612985bd0da6 0x134132816b1291 0x1534291810f0c0e 0x21242fa85c1015a)))) (q (q (q (w 0x2ec0c6416b82fa 0x90c301887f041a 0x188e0be85730a46 0xdec31fc0e108ed) (w 0x164417a82db13ce 0x184c150805d0c46 0xf241a483610a42 0xeb403d88bb104e)) (q (w 0x193c3348801040e 0xb44041816b0df6 0xc42de81f10946 0x1ee129877b05da) (w 0x128c1e4882d03fd 0x1ec27b86e883e3 0x7c429082530b7a 0x1f8430287550912))) (q (q (w 0x6fc105407b84a6 0x6342d285b900a6 0x1534291887f041a 0x17d41ff80bb0b82) (w 0x7c60be82d1086a 0x18cc3fa89b90719 0x20c30d880103e2 0xbb4018862b05a2)) (q (w 0x1ee03d862f0c52 0x1ec1c1837f0c51 0xc20ffc6c100f7 0xb440b5420783e2) (w 0x128c25e849d0062 0x5ac31781f082d7 0x128c25e849d0062 0x93c317820682d7)))))) (q (q (q (q (q (w 0x189a0b5c16b04a6 0x16f4365420784a6 0x5ae03d816b040e 0x1ec0b583850c4d) (w 0x1ec361416b83fe 0x2664360407b82d6 0x1a1c419416b930e 0x237431589bd015a)) (q (w 0x189c176837f0062 0x101c0b586290936 0x16ba03dc4a300f6 0x18fc482416b893a) (w 0x82e13689d483ff 0x7fe0ff80db1209 0x8364be89130b11 0x184a1b0c4f900f5))) (q (q (w 0x9942c4897d0e0a 0xb44246822d1226 0x12dc12986e902fa 0x128c0b580310a0a) (w 0xe0c2de83610a42 0x208a1b0c07b04a6 0x36c3e0810f0cae 0x13cc05688d70a56)) (q (w 0x5f42de870d137a 0xc412983830dda 0xd8425689990242 0x5f4224412180f6) (w 0x1c6c3d880310c12 0xec44018497098e 0x1dfc145820912ea 0xd8636586c30cf2)))) (q (q (q (w 0x18221c6c0b91379 0x14844bd8237011a 0xe740dd84ff0b12 0x190c1c68031050a) (w 0x1b0c36582d106c2 0x1ec367849b086e 0x1ea21b0c12104a6 0xe3603d81210bd6)) (q (w 0x65c21bc4f90a41 0xc436181f10d96 0x94c03d86c7071a 0x209438041218242) (w 0x4841b041978e0a 0x18cc282807a8243 0x93c11a43618242 0x269427f8520846b))) (q (q (w 0x1ec31b849b0c42 0xe36090863306c2 0xcb402985850fb9 0x20cc2c489390d7a) (w 0x8a40be89bd1226 0x13fc215444985a2 0xd8431b838d0892 0x484319807b0802)) (q (w 0xb0c10c872c86c3 0x193415681510dfa 0x4841b0862a82a3 0x268c055841486c3) (w 0x126c14583e304fe 0x11fa055c41f0946 0x115c3c6854f03c2 0x18dc27c85210b9a))))) (q (q (q (q (w 0x26f405688330156 0x1e7401886210c56 0x4841b0841f0946 0xf4c1d940ab80f6) (w 0x115c3c6806f0822 0x82a037c41f07be 0x1bc21b41e18176 0x189c03d86210c6e)) (q (w 0x1be055812106c2 0x17f410f835d0905 0x162449c897d08b2 0x26f416889131066) (w 0x2ac037862b02fa 0xd8420f879d0062 0x1be090807b0946 0x225a03dc5050c6d))) (q (q (w 0x2ae40883d311c2 0x486009800f0769 0x82e21788010496 0x1e1213fc34910c1) (w 0x101a1aec46107ae 0x6ec1cb82350816 0x1ec4305897b0b12 0x12dc127849d037a)) (q (w 0xa0c2f586db05a2 0x65c30541bb8062 0x16244b088b30a42 0x12dc12784cd0816) (w 0xc42f586db05a2 0x260c32f41bd80de 0x11bc0aa809b058e 0x17c0de8407050a)))) (q (q (q (w 0xb440dd89310c8a 0x12dc127806f01d6 0x6ee36980310bd6 0x1bc0dd82ed05c1) (w 0xdc03741bb8062 0xc201bc0310376 0x265409041bb8cf6 0x1bc0758474837b)) (q (w 0x5742a54235806e 0xea41d88120850b 0x99e133842c86c3 0x1c7c11881a909be) (w 0x3ec298852f0eca 0x58c0b986e500be 0x7a41be438d816e 0x15ac20b831d0f2e))) (q (q (w 0x198433f87930af6 0x1bc07584a30c8e 0x5cc20f823506fe 0xdc037838d050a) (w 0xe360b986d2863b 0xdfc0378037063a 0x5cc374431d846a 0xdc1d9c4ff0763)) (q (w 0x3da18ec31d00de 0xe321dac5710a6e 0xdfc0378037063a 0xdfc1c6431d846a) (w 0xf8e01b806f046a 0x104601b817300dd 0x216420ac8570cc1 0x191c4588163052e))))))) (q (q (q (q (q (q (w 0x26542bd83a907a6 0xf8c20889a51236 0x126c0378037016e 0x14841ae8401069e) (w 0xc762518235063a 0x15440c688690b91 0xdc1d9852087c7 0x104618e847100de)) (q (w 0xd74055891b0379 0x10444cd84c30157 0x11c425b84a3046a 0x2ac23a41bd863a) (w 0xdc251899b0986 0x11c425b806f01d6 0x1dec09040ab863a 0x16c446f441187d6))) (q (q (w 0x107e330841781a2 0xe34208851902e6 0x11c40378037046a 0x2ac29081bd063a) (w 0x134402d831e8157 0x34c00c836f0a4e 0x17cc07d80f50efa 0x159c29185370a76)) (q (w 0x2bc1b9826f073e 0x660378163006e 0x1fc202dc05f00dd 0x2ac00c805b09e6) (w 0x1d1c2f4401980de 0x33c0688475071a 0x14dc05780eb01ee 0x6420383730ace)))) (q (q (q (w 0x16c03780370156 0x2ac06c806e8033 0x5dc1f1405b806e 0x21641a68299053a) (w 0x2ae05b80d102ba 0x137c43f826903d9 0x14c429787650e3e 0x1e641b640af836a)) (q (w 0x3d605b82d302f6 0x5420b1c43700b5 0x13c4158837d05ce 0x198406782ad07b6) (w 0x128c07a80ab015e 0x10041a7806f006e 0x16c323839b0dca 0x1bc01b817302c6))) (q (q (w 0xcd42bd405b8032 0xf2c28c87fb06ee 0x2ae06780d10cc2 0x19841e488df0a41) (w 0x15ec1d6851907e2 0x6d4297871f0ef6 0x1bc01b81730156 0xe3426e837f1002)) (q (w 0x6402d803700de 0x220c1db4019846a 0xf2401bc4890a7a 0x19841e586c280b7) (w 0x6421084be80df 0x2be25285f08157 0xc207ac44709b5 0x93c3b141518506))))) (q (q (q (q (w 0x6f6127803082c7 0x1d541e587f5076d 0x1ca11ac019094a 0x93e00c84a10786) (w 0xb6616c81810851 0x134a173c0df0215 0x38e15683db01c6 0xb0c162828304a9)) (q (w 0xfe068803e84ab 0xa0e162895f0581 0x13b218ec3c70d2d 0x139a18fc45f11e6) (w 0x314018434d87b6 0xc241e98058818b 0x896112803080b3 0x4a2126c24d0061))) (q (q (w 0xa34018434f813a 0x6160c28030851b 0xc2128c2510061 0x8e4018436f8e36) (w 0x8f611e80308473 0xc211dc23b0061 0x8fc01842818502 0x3260648030847f)) (q (w 0xc2060c0c10061 0x31c01840bf817e 0xe7e24e8030818f 0xc21dbc49f0061) (w 0x9ec01842238446 0x626114818884f7 0xc2148c2910061 0x1d7c01843e38e66)))) (q (q (q (w 0x10b641880308823 0xc2217c80b0061 0x1bc401844378bee 0xa5611482948893) (w 0xc2120c2410061 0xa3c01844619052 0x11c62608030851f 0xc2207c40f0061)) (q (w 0x74401842d785ae 0x106e20d803083a3 0xc20f9c1f30061 0x1e2c01844758ec6) (w 0x1276476803088ff 0xc224fc7570061 0x248401841498292 0xc6e18d80308943))) (q (q (w 0x22b2251c9150061 0xd1401844bd8452 0x13063c08030868b 0x20ca269c229105d) (w 0x1ad401844dd8452 0x1486318803089cf 0xc2293c5d90061 0x1a4c018452b8fe6)) (q (w 0x9f613e80308a6f 0xc229ec6d90061 0xbb401844318862 0x75e0eb803085db) (w 0xc2114c2290831 0x19cc0184097812e 0x15e02b80308833 0xc21cac3950061)))))) (q (q (q (q (q (w 0x284018432b8656 0x32e06580308143 0xc215dc2bb0061 0xadc018408d811a) (w 0x26e04d8030856f 0xc21e2c3c50061 0x5ac0184237846e 0x65e0cb803082d7)) (q (w 0xc22a8c79d0061 0x3a4366403182c6 0x15ae1c0805882c7 0x20e20a3c1470731) (w 0x89411f4399897a 0x15dc130809f03b2 0xf3c045814b0572 0xa6414e855483b3))) (q (q (w 0x428b852d01ae 0x91c39483048003 0x15942a4814081af 0x6f43a580190d8a) (w 0xc161da824684c3 0x1d2c13087d90379 0xa6c06b4261837a 0x35e0bd81770486)) (q (w 0x994145845b045d 0x27443b486b8876b 0x135c26c8433072e 0x113c12f83f888b7) (w 0x171409e876b02ce 0x20ec2b285670ada 0xb6422d8265076a 0xb6607586c705a2)))) (q (q (q (w 0x1c7c2a480d70281 0x64419b85610aca 0x50600c86c50d8e 0xb6436143378e9e) (w 0x1b4415f84c30d96 0x111428f86430282 0x6436284ad0cf2 0x4820a0c261016e)) (q (w 0x268215fc677124a 0x210216cc00f0012 0x8fa0a1c1910286 0x71213dc22304f6) (w 0x246c26d4027804e 0x145a1dac68d0e22 0x3da227c18d1326 0xe9c462445b815a))) (q (q (w 0x16ec26843a78786 0x1d6c30343c387f2 0x13241e984ea897b 0x124c11e44d98952) (w 0xf242f0423d890e 0xa5c41f8532890f 0x13ae2ee894f0ee2 0x6cc143811d0265)) (q (w 0x7b409c8242823b 0x73c00f8111031a 0x14ec05c81270246 0x91200fc1d30ace) (w 0x91a088c135026e 0x14a2091c18f01aa 0x48c0e7806d0a22 0xb340ab8111024a))))) (q (q (q (q (w 0x13441b6801f05a6 0xe8c05c883b0ada 0x17cc2b3876b0a76 0x4a200fc1d30a46) (w 0x174a036c3c90e42 0x44621e82730af2 0x1a8a092c261040d 0x5aa093c2830ff2)) (q (w 0x1b1209ac251047a 0x2b415d80190666 0xc1c28125021e 0x1d2c1688552826f) (w 0xe1400c86c5026a 0x1b0c0158029009a 0x14ec12d4029826e 0x114422987e500d2))) (q (q (w 0x9c40f284390286 0x182413281c50786 0x23411c82d10746 0x19740c38297015a) (w 0x14f421680a103ae 0x13dc1b786cb0c86 0x14ac0b586cf0926 0xe1433c86c7073e)) (q (w 0x6436286c30052 0x64362801b024a 0x6e36681250d86 0x10ec14c829d117d) (w 0x171c33381230526 0x1b3c1e8865d07f6 0x1ddc40c816b0912 0x49400d86d10e9e)))) (q (q (q (w 0x6436286c70d86 0xff200dc6cd070a 0x8c01a4029827a 0x8ea011c6030eea) (w 0x702034c291018a 0xb1c21b81f5107a 0x26c06581ab011a 0x1b3409286790292)) (q (w 0x2343d486ce811b 0x1b4204dc01b0d82 0x26c01880a189f2 0x1b3c00d86c10cf2) (w 0xcca018c6cd011a 0x6436280310172 0x1f7c160408d8d9a 0x167c304827700ba))) (q (q (w 0x64433c8209043e 0x11cc05086ce8137 0x1b2c04d80a18efe 0x1b0400c86c50cf2) (w 0x190c36681250036 0x19e4050409b811a 0x190c092801b0d82 0x1b0a050c6cd011a)) (q (w 0x1b3400c86c51232 0x2612050c0a10412 0x141436740cb888a 0x19e405086d10196) (w 0x1b34092801b0d82 0xc404d808d0c86 0x1b82046c0e90063 0x28636f809b89ea))))))))) (q (q (q (q (q (q (q (q (w 0x28427e85030e29 0x84c044861e8143 0x8fa013c1c5004e 0x41a044c28d030a) (w 0xbaa065c06101c2 0x12941bf80af054e 0xfbc2c38996815f 0xc24057412586ea)) (q (w 0xe412240af8032 0x6fc34040398486 0x1d041158912826b 0xbec1978558826f) (w 0x4f60aa89c48273 0x74c118803904cd 0xcb410840398542 0xeac1d286e50af6))) (q (q (w 0x50e16888c5072e 0x179c0aa857303dd 0x12bc4a289c50cea 0x3a400d414981a2) (w 0x50619b814082d7 0x2a20b5c06502d5 0x9e414582890e2e 0x187409382c1058a)) (q (w 0x2a631082970542 0x61625582e306f9 0x91406789430c5a 0x189c1e383090152) (w 0x5ac03585e70ae6 0x8c31540a9895a 0x2a431c86410c5a 0x179c291854d02d6)))) (q (q (q (w 0x17743b885df0e32 0x137447f81d28047 0x12ba054c2d10c36 0xb444f140238046) (w 0x18b412584910c56 0x189c31a801906fe 0x53a011c16b0046 0xdfc1e387fb066a)) (q (w 0x35e06b87d8829f 0xd0c33084170b1d 0xdfc25c8421029e 0x100436186eb094a) (w 0x53e4f0802301d6 0x53c37580190dc5 0x97a0a7c02302e6 0x1d0438c83f9009e))) (q (q (w 0x179c2ef81810a72 0x198416884af128a 0x1e220c6c0b70cca 0x60409b868f0aae) (w 0x4de2ef871905a2 0x22bc0c0c4fb0dd1 0x1b943778211072e 0x14e43a0804f026e)) (q (w 0x19d44a285e70bbe 0x215c1e380b7095e 0x3a41968023031a 0x12d41f94137829e) (w 0x2714307815506b6 0xf1c09b8149007e 0x13341ef80e9016e 0x49a011c14f0046))))) (q (q (q (q (w 0x64407412780d6 0x6c17441378c4a 0x53e1e086248037 0x194430a867f0a2a) (w 0x8c2a5815502b6 0x63600d80650c6a 0x73e1e4854f109d 0x1940c681270cd5)) (q (w 0x25ac4e781cf0e26 0x49e00d868d0046 0xd7c2ae81731211 0x24240b9857a831b) (w 0xf340c688f90046 0x6c032812706fe 0x1374117401b8046 0x10fc33f84db04ca))) (q (q (w 0x12bc2f385230756 0x274433041278036 0x1b920c6c5df0e32 0x6340a481c7838e) (w 0x1c6426684db0866 0x137c13280b70bbe 0x6c25785e70a46 0x26fc0a482d8831b)) (q (w 0x8c266818d074a 0xdb20a4c0b70036 0x6361cb83a50bde 0x11ec0ebc06b058d) (w 0xf2c0c684db07e6 0x137c05b82650292 0x179c29184ad0046 0x6c25785df0e82)))) (q (q (q (w 0x12ec21989d08293 0x148c0a4862b0152 0x177c38c87410bce 0x49c074801b095e) (w 0x12e200dc16b0036 0x6424d84a50842 0x75a093c37f0153 0xed448d814983aa)) (q (w 0x12dc26682cf039e 0x636011896b0036 0x19ac0c684170e25 0x4820c6c01b024e) (w 0x7561bf83cd0a32 0x7540ebc1730dd5 0x6360c680230036 0x18d20eac76503a5))) (q (q (w 0x49e00d818d024e 0x99414581d30c35 0x10cc4e8862a831b 0x1c641d581d389b6) (w 0x179c291818d0bbe 0xe940e941e5895e 0x8c0c681e50242 0x1c642f385230036)) (q (w 0x3d20c6c4af0bbe 0x4841d284db0292 0x994256801b0046 0x179c291818d09be) (w 0xfca011c127095e 0xc8c37788df00de 0xeac0fb84db039e 0x15cc00d84b70046)))))) (q (q (q (q (q (w 0x148c0c684df04ca 0x6e09384af0bce 0x8e1d5894b09b5 0x148c05b86030035) (w 0x49c0c684af0bce 0x3a40a086cc8037 0x6e0b5801b0c4e 0xf3c0ec80a71219)) (q (w 0xf1c3bd8124814f 0xb4423740f5891e 0x30a093c6eb0c6a 0xafa061c92f09f6) (w 0x1cd20a0c01b0356 0xc4416488d10e56 0x10fc11380090026 0x136c24780f50282))) (q (q (w 0x6c0b581ab093e 0x2c409e40f587d6 0x25ac447890905b2 0x5ac00d82ed078e) (w 0x3d41d583af07d6 0x4c07388c08283 0x108c24140e7801e 0x5043fa80e68293)) (q (w 0x3d41d583eb02d6 0x50605889ca81cf 0x223c48486010922 0x1fec3fa836512d6) (w 0x5ac00d82ed01ce 0x3d41d583af07d6 0x2c4430864681cf 0x1efc2f3853901ee)))) (q (q (q (w 0x1e3c17d418d8bca 0x17943df818d039f 0x1bd20c6c491095e 0x83c2ce819113b6) (w 0x1944385861502c2 0x1244067818d0c6a 0x1fec1a4833506ee 0xebc0b5801b05da)) (q (w 0x39c090824b078e 0x63607a83ab07d6 0x74e0aa82a110b1 0x194433587131216) (w 0x2c42ff41d98c6a 0x14e444e80f70c76 0x1efc0e784af0bce 0x33c0ec84af0bca))) (q (q (w 0xd2419a809d06ee 0x207c0e741d98922 0x7641fa41cf8922 0xebc00d82ed02d6) (w 0x39c090824b078e 0x63407a83ab07d6 0x2b429b890a81cf 0xcd443a837c81eb)) (q (w 0xfcc24780c90c4a 0x104429b831b0046 0x19ac32883cb075e 0x3d4093815b02c2) (w 0xbb431a805f0356 0x6c176861502d6 0x189410089ba8047 0xfcc1e583c70566))))) (q (q (q (q (w 0x131426382b9127a 0x11c424f84db0e12 0xbb434683b70356 0x22c06780a6831b) (w 0x55429c866b01ee 0x25ac1b686510b4e 0xebc1d283e907da 0xb44093818d072e)) (q (w 0x8c37584e701ea 0x6ac346863500be 0x5ac00d82ed076e 0x109c43d402381ce) (w 0x244c17d83170076 0x22e168851b0ab2 0x2672053c3e50c55 0x6440c78681030a))) (q (q (w 0xcb41228243019e 0xebc1cb829701eb 0x179c2b980e707d2 0x177c38c81c70e82) (w 0x49e011816b095e 0x6161b682110f1d 0x244a0c6c44f0aa9 0xa6c0c680a702f2)) (q (w 0x6144978021053e 0x1cc4161820901ea 0x1d0438c81c7024e 0x177c2b985390a9a) (w 0x6c0d584af0bce 0xebc1cb802302d6 0x8619680e707d2 0x1d04300814306d9)))) (q (q (q (w 0x179c2ef81610a72 0x17c25780b11136 0x84484888f0242 0xebc1d583a507d2) (w 0x8c073816b072e 0x10fc4e8857a8043 0x136c219849f098a 0x60437740a78356)) (q (w 0x12bc2ef871907f2 0xfcc068806e81eb 0xb44315805f01ee 0x14e4219847101ea) (w 0x29c09083230bce 0x136c24f84c502d6 0x1c6400d81ab0042 0x1be01184af0bbe))) (q (q (w 0x1bc05685370185 0x84238816b014e 0x12bc2ef87190036 0x22bc223406f8046) (w 0xb5c0ed83c705fe 0x840d584db015a 0x1102053c06f0036 0xd6c19a81cf1246)) (q (w 0x127c247816b07e6 0x179c29c801b0042 0x8c25785e50f7e 0x22bc053806f078e) (w 0xba4010806f078e 0xa42d1401b82d6 0x186a010c8b505a2 0x37c0a64023873a))))))) (q (q (q (q (q (q (w 0xf601e82f68053 0x1b72037c5010db5 0x30e27a80a78942 0x3d61db841b046d) (w 0x49e063824d021d 0x25c06181f90dc1 0x8f40d58281038a 0x49c015842f0832)) (q (w 0x30e0638007049a 0x1b4a037c20300dd 0x13b420c81751226 0x177c28086db08be) (w 0x1b74063824d095e 0x153c0e284a90706 0x49e04b80070502 0xf142a7824d0581))) (q (q (w 0x12a407a8127000e 0x3d60638007049a 0x1c64230874d07fd 0x1b4c16884af0bbe) (w 0x8ec218849702ea 0x31c12683b70356 0xe0c36e80f50142 0x13ba061c08d0186)) (q (w 0x2d207ac3c903a2 0x1c1c3e586ef0272 0x13d43378123016b 0x177c38c85e70ae6) (w 0x49e25785e50f7e 0x17c416d880d05e9 0x1c2c40d83490ec2 0x158c268843309ee)))) (q (q (q (w 0x9142b6856f0bda 0x19ac32882a10746 0x13417681270e26 0x10bc0e2815104ca) (w 0xac20c823d01ea 0x25c17380cf000e 0x9041c0810b021e 0x93400380c70186)) (q (w 0x23c2e7402b811a 0xf24101816f0aea 0x10b417686bb01d6 0xe0412684a308ee) (w 0x31e27a859a8187 0x128c04b86bb0186 0x93417680650702 0xedc0d5823a8187))) (q (q (w 0x13d403786e081eb 0x3d404b867d00df 0x9342ed80bf044a 0x42e046802b0186) (w 0x12a41b882f300e5 0x30c08580a680e7 0x11c2015c08d0056 0x29e1db81ab10e2)) (q (w 0x30e070810106f1 0xb040d5806f012d 0x128436e824d001a 0x69c10487c680df) (w 0x14840838175009a 0x384006824d018a 0x1e240cd8138820f 0x11840bf83a10486))))) (q (q (q (q (w 0x191436982d11226 0x15cc2a687bf020e 0x12bc2f385df0bca 0x93414b86d70066) (w 0x41e03784a10dba 0x1bc08381f5058d 0x41e046802b049a 0xa0404b854f0135)) (q (w 0x1b7403781070356 0xac006808d0942 0x13427a80b480df 0x177c2f287190f7e) (w 0xc9c40d409b895e 0x13dc385876107ee 0xbb40e2809b0e26 0x41e27b870a8137))) (q (q (w 0x10b40c384c106f5 0xbb40018713020e 0xf1c007809b0086 0x43449683c10792) (w 0x1941c0809701c2 0x10e126800d0066 0x17442be80c30df1 0xb1c104804d09ea)) (q (w 0xf241e3800f0136 0x384086892d0782 0x1941c080971072 0x10c126800d0066) (w 0xae046802b00de 0xaa019c08f0d05 0xa041e240438a06 0x25f41ce85fe80df)))) (q (q (q (w 0x1efc2ef82d108c2 0x93425782a30bca 0xac02180970356 0x23c0628240811f) (w 0x10c04b81b7049a 0x2fc11280f4811f 0x21c03f409b849a 0xc03080850566)) (q (w 0x21635881c080ff 0x10bc0378057005e 0x1c5c15e807f08ee 0x6ac01583df04fa) (w 0x6dc047832b0136 0x15e1268043012e 0x1bc01780850579 0x88c23b8717085e))) (q (q (w 0x31403485270196 0x934047832b00ae 0x6dc0d583b7011a 0xbe02180970136) (w 0x15e26180a71005 0x6dc01784a90836 0x10c04b83b70356 0x462017c08d049a)) (q (w 0xcaa021c3db07a6 0x25c126846b0d1a 0xbc389802b09f2 0x36c07086ba80d3) (w 0x1fe168820c80df 0x1a604684a100d1 0x1a3428282030e15 0x128401581ab012e)))))) (q (q (q (q (q (w 0x216017808d00d2 0x21e250868d0405 0x93404b83e300ad 0x21c250870b0a0a) (w 0xac0178069010a 0x55c305402b811a 0xbe0b2865f0c8a 0x195202bc4f70df1)) (q (w 0x1094052406989ee 0x94c055408581b6 0x1fe0be807e810f 0x7a046c02b0dde) (w 0x1984323801f84de 0x162c0e3881d05a2 0xf9c2d585ad0e32 0xac0f58473005e))) (q (q (w 0xe6c1ef80eb0066 0x12241a084bf06a6 0x94c3bb80370772 0xc41c184a50032) (w 0x94c04680ab095a 0xbe25680310706 0xb44239813f0bfd 0x186425f860d03d6)) (q (w 0xac282802f0c26 0x3ac00c803304a6 0x12b401884a50706 0x19244218646805f) (w 0xac10f8473058a 0x94c07580190066 0xc41c182530156 0x210c3774037895a)))) (q (q (q (w 0xdc37c8847058a 0x24c12980190056 0xdc2348086806f 0xbc25680310706) (w 0xc41c180aa810f 0x82046c253095a 0x51a010c59302fa 0x18c271838f0676)) (q (w 0x774010808f8466 0xa5412e80850382 0x23410f82c7058a 0x21c08f80b90732) (w 0x94c015839b005e 0x133407580190066 0x12b401884a50706 0x164c14985ce8043))) (q (q (w 0x2140e081dd011e 0x2e414a825d0732 0xdc16382c5023e 0x94c0158469043e) (w 0x133407580190066 0x12b401884a50706 0x28c19d8090805f 0x18c0d7821909c6)) (q (w 0xb440418644806f 0x16c0f586d308e6 0x129401580eb0066 0x235400c808d097e) (w 0xc41c182530042 0x5f44804021895a 0x1be437787cb0c32 0x64046802f0042))))) (q (q (q (q (w 0x1dc401a40218056 0x25cc27285b70176 0xd7c413402f8a8a 0x1fd409b805b875a) (w 0xbc36a8649015e 0x8401580190106 0xb4425680310706 0x15b413781d480c7)) (q (w 0xa841d689430c8e 0x15ec2ae866107ee 0x1b4c05782350fea 0x84015806312fe) (w 0xc41c18253097e 0x23401084f9095a 0x16dc3b880bc8043 0x1bb43ba80638b82))) (q (q (w 0x266437b870309e6 0x6401580210062 0xc842404021895a 0x2162d085de8107) (w 0x6436e8087895e 0xdf40f4841c811b 0x15d446382ab092a 0x129c22b83d705c6)) (q (w 0x182c01f8628811f 0x120404683630056 0xab4221865f0123 0x1b4c25385750e6e) (w 0x24dc00c86dd0f1a 0x19f422b84d9011e 0x55412a86448127 0x18a402f80d1113a)))) (q (q (q (w 0x6436e808d0056 0x197c33e878d0da6 0x242046c09307b6 0x197c046816f0886) (w 0x23c49b809307b6 0x1b7422b84d90da6 0x23633e878d0032 0x6b4118408f8d82)) (q (w 0xf641ea89368123 0x25e10d81e28127 0xd3a04dc54f0585 0xf5c09040a38702) (w 0x21c2c940a587a6 0x5f405b89448157 0x6c2ed40bb8c22 0x8404386ba817b))) (q (q (w 0x96205fc5930056 0x175c27e868d02e6 0x6c2ed8593017e 0x5b44e240c38b2a) (w 0x196c00d85db02ba 0x29a062c5b310ae 0x126c3ca831102e6 0x5c416580c50d1a)) (q (w 0x12a423b83430b26 0x5bc35d40c58b66 0x18840198021123a 0x1a5406281b108ee) (w 0x1a12019c5950186 0x2ac31285931332 0xc042ca830d1102 0xca055c033060e)))))))) (q (q (q (q (q (q (w 0xac1a240338022 0x316015842a8187 0xcc2049c3cb0125 0x129c1ae40cb8952) (w 0x166254805881c3 0x1f3a036c38100d9 0x6447340f58556 0x42e254856a820f)) (q (w 0xda086c4a90699 0x54401340378006 0x43e0e68110804f 0x492039c54f00e5) (w 0x2ac0154111891e 0x49430885d6824b 0x2ae2ca80bd0156 0x2f625788670bcd))) (q (q (w 0xaa092c5770671 0x2fc3424127810e 0x8244a441378b26 0x184417685da827f) (w 0x2fc2eb86bb0b66 0x22742eb4143826e 0x31a0a3c143017e 0x50c0558401019a)) (q (w 0x53614b83cb08ee 0x5342e78575018d 0x33c0a180ab08ee 0x51c068865b0796) (w 0x51e05f85d7052e 0x31c15685750199 0x33c068865b0796 0x2fc2eb84770392)))) (q (q (q (w 0x3360a381430156 0x51e0a184f50155 0xb220a6c1910199 0x115c20e84f1002a) (w 0x12a41e4814d0b9e 0xb2c23b81470b36 0x17c066818b0286 0x88200ac0bf0bae)) (q (w 0x2541cb81a5031e 0x4e41a4830f07e6 0xf7c168888910c2 0x1d042f3854d00be) (w 0x12bc2f287bf0bbe 0x6e42c18593019b 0x5405580bf0bae 0xf2406340158286))) (q (q (w 0x560a180ab002a 0x542ed81370c21 0x562d980bf0bae 0x1012055c4f30819) (w 0x251a05fc4af0bc6 0x31e4638457092a 0x125c24480c90111 0x64010862c8113)) (q (w 0x14c01e81a28287 0x53a01ec5890a8e 0xdfc18e4053878e 0x5361e58976828f) (w 0x11e40a7c361123d 0xc8426d41578516 0x5ae3b887fc82cb 0x1b4c00c82930da9))))) (q (q (q (q (w 0xde038803682db 0x1b52038c269045d 0x23636d86e1011a 0x2b405c814f0c89) (w 0x38436982d10fb6 0x1d0438c867d1236 0x53e36084af0bbe 0xd84322893103bd)) (q (w 0xac061849f01a2 0x197c26180e1029e 0x1b0427d86e110ae 0x53e36d85010dbe) (w 0x215c32f83570185 0x7ec36940c38d82 0x1b840a786d50186 0x1b6c28086df09f6))) (q (q (w 0x2cc0488674829f 0x22e40b38299053a 0x14e42b980d1048a 0x17743b885e70a46) (w 0x197c2fd80c3095e 0x138442b808d0a12 0x13340a784690dae 0xa8445b408d8d82)) (q (w 0x2ce19a833e8123 0x19141cb86b90da5 0x6ac21f867f09b6 0x24dc2cf80b28187) (w 0x123c26284c706ea 0x1b4a059c67d09ae 0x24c05984331126 0x12bc2ef87410186)))) (q (q (q (w 0x6ac048865f0716 0x3ac36084ad076e 0x2dc30186d28127 0x24c25785e70a46) (w 0x2360a7808d0dc2 0xac25780850da5 0x12a042c08d0c52 0x48c000404b8952)) (q (w 0xc2c32f408d9286 0xdcc322891701a2 0x12a404786d50cfa 0x24e25785e70a46) (w 0x2512059c4a90615 0x21fc000817b06d6 0x15342b981911286 0x35425785e70a46))) (q (q (w 0x1b5c059865f0187 0x35604786d50cfa 0x148c06a82750c89 0x24c23284af0bce) (w 0x1b5425785e70ae6 0x1ef42754093811e 0x33c068865f07b6 0xac31484af122e)) (q (w 0x12a404786d50126 0x21405086c10dbe 0xc8418f4085829e 0x10fc35f84d50892) (w 0xca047c3b70986 0x230a019c007001a 0x164175838b01b6 0x5f405c89448127)))))) (q (q (q (q (w 0x12bc08784bc8143 0x25c0e082571122 0x191c019818902fa 0x19fc18984c301ea) (w 0x10fc26d8329014e 0x2714046891681ab 0x179c259857302f6 0x1b8c33a84af04d6)) (q (w 0x284372866102b2 0x5bc48e80d50172 0xca40538189012e 0xcc025843f09b6) (w 0x24a046c8570952 0x23400983d3118e 0xd0c26184ad002a 0x10c13188e4811b))) (q (q (w 0x130c025867f0ea6 0xf4c004843f109e 0x15cc1228297109e 0xd0c01984af0bce) (w 0x3a428180cf000a 0x57405b89c48087 0x18aa049c6630c5a 0xd40c886610f72)) (q (w 0x15cc2a687710126 0xf6c25785e70bba 0x2dc3014093802e 0x179c31686e30a46) (w 0xa5c4a884af0322 0x262049c093109e 0x26f204cc3430952 0x286371867f131e)))) (q (q (q (w 0x68401d81770001 0x112c1048533122e 0x1dc42a6847d090a 0x15cc4a181910bba) (w 0x59201dc4af0bce 0xd4372803b0096 0x10fc25684230142 0x17743b885e70a9a)) (q (w 0x2641e98009095e 0xd0c021809301d6 0x3a404680170066 0x5e04285070a06) (w 0x23c00483d306e1 0xd0c2548017051e 0x140c074808d0066 0x136a00bc0850a0e))) (q (w 0x10fc025878d0106 0x115c26c8009006b 0xd0c283808d002e 0x214281803301d2) (w 0x2f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,32038858707712539820605444),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,9798992004),(11,9408979020803780690041),(12,2040039),(13,2072801),(14,14362124313),(15,563008231094607901),(16,2039961),(17,702645111263830040),(18,1531274453324038149),(19,66800826230512325762359348),(20,8191322747111201783961),(21,1253428),(22,990895282651873413),(23,69825901404213),(24,14362550392),(25,1335420),(26,631425893486037192741194670242),(27,779209607222534277),(28,767615916330996502305775525908),(30,228702982275079),(31,66522534060049),(32,138555177050236),(34,15436669071),(36,126458401448087),(37,9408979020803177160866),(39,153933305774087),(40,3763487110842024108038),(41,9150598493086072537208),(42,1333121018260299781),(43,1144040757578834022),(44,1148544363515281623),(45,8892344071655420829849),(49,1607843348000579637),(50,139103322169497),(52,1144000075648606236),(53,136351858229301),(54,1148541614467686553),(55,9150553418602596302968),(56,1387177408666705940),(57,9408839397120100630690),(60,69521536644577827296108694),(61,1134990676565172248),(62,5030582337589516297595148469174392),(63,55531847196689),(64,9298244508217119441007),(66,15033376864),(67,8120999989),(68,1130498624762978356),(69,1032541129256462985584435191816),(71,77078356160951920163569716),(72,69827108790297),(75,8892393596405767504012),(77,1148521270885056674),(78,1148536666665394383),(81,1148541614467702937),(82,1148549861341847756),(84,1139547611030290647),(85,1477319224564776985),(87,136904298946775),(89,9408924963310440538269),(90,107606500153797932988039174),(93,66527232270361),(94,66523003871257),(95,66527836299302),(96,86321663205428),(97,309521583738562054784498728983),(98,69277554475032),(99,631423777865821336993803911302),(100,86321663090740),(101,1148549861811642583),(102,4564091843982465033714625331601433),(107,93703114786498596472930329),(108,138546787033113),(110,6789117975588439728263),(112,1148557008704299215),(113,1148536113151058067),(114,9371914350785645805694),(115,139103322177751),(116,1753209),(119,4686017988558166859801),(120,108210298944842579611279398),(121,24181099080591836279111688),(122,1148555360443703471),(131,9408965514404019552462),(133,9408875429215923265689),(134,9408924963311111651487),(136,621515421257923492424391000279),(137,6936691930377139413132),(142,6383285104566225485964),(144,131956026753228),(145,20804001799),(146,74055598628810863773212829),(147,10268647525),(148,1148541614467711129),(150,140202833731759),(152,1085498367919530129),(154,119998431860154211355762694),(155,80273342496821),(156,1477236208416882696),(158,544952599288422420),(159,1333162803259154440),(160,544951499508293640),(161,16710942744),(163,9187564039927376830671),(164,9150670558927454339248),(166,68010010227982793205563542),(168,12684861492),(171,77078356160951369401082004),(177,2031830),(180,224853684822022),(181,27716804678),(182,1121519458960449556),(183,140200551743609),(185,6778429465),(193,58281029066821),(196,11074043957),(202,56626996518919),(203,1148519070922055732),(204,1148541614467235911),(206,180325276237849),(207,153933775577108),(212,2147688455),(218,153935184863254),(221,140204444549172),(222,16711622708),(223,218256615055366),(224,102266259734690),(226,103915527094324),(229,123709958062285),(233,571974197052645396),(235,136347495342105),(240,4612163433526550913045),(243,9298163434072474353694),(248,563012082942648373),(249,828751402549518388),(254,132503903371409),(255,72544072572557683256926340),(258,131957436235919),(261,72543851202621599487598737),(267,8892267488468435869836),(272,841831266642830606724032045062),(276,1134990677303009301),(295,1148554810285105371),(317,9002853371271070253108),(319,180333933535257),(322,572010482547023897),(329,56631627259924),(340,860291443549528221),(343,9408920463559774953622),(344,1148539962515513494),(347,104465215660084),(362,24025817167),(368,1753113),(370,8191327264457945718919),(373,126457663250566),(374,136904298913844),(382,224307486244940),(386,171150531211984904),(391,33853834091343343000322064),(394,229254953050189),(396,1135043453593067613),(402,9408956492909435781240),(405,1139543209225240628),(412,74055598637826859120976029),(414,74357424381469327919071380),(416,1148555360644817055),(417,1148557009375387855),(419,8892371093253319286929),(427,66527365947417),(432,1139542661952815261),(435,1126023616598892701),(440,9408924967162288111778),(441,1387177408263856153),(451,631406246116890438914400272505),(452,138554371711148),(454,123151745196057),(458,138546787024920),(467,9408924968811823866001),(472,131948911960089),(473,1080933736067276825),(477,4685644149102332813320),(478,8080520668436440973452),(494,9408807865323961442454),(496,132503769120913),(509,59380540940341),(515,138555176222816),(516,1148544913673773246),(517,229256563925093),(519,103912170749980),(521,9076838537839242371207),(522,1148557007629615134),(527,711638566824222745),(532,454900949316829204),(554,13503521126143398363182),(557,1261089810957910024),(562,20804591638),(563,1080995317645164718),(565,139654621692001),(569,1148519071861719197),(570,1148550408479981620),(575,9408979020801566326836),(579,1148541614534877391),(581,1085468676138983581),(582,20737466404),(584,10201726985),(588,932341889620869256),(590,990878240020267060),(600,9039760383413524357277),(603,1966243),(617,1008889885857587221),(620,140203706245335),(621,139104060407996),(622,85772107948053),(623,169328817643545),(629,1697997262150230086),(632,140203706269886),(633,16912449605),(645,1396185706023608345),(646,1134993976039800895),(647,26373832708),(649,139654890127481),(652,1013428677844246687),(653,229255422976068),(654,2213847997219260776468),(657,3547445),(658,1135039057694236696),(668,3547417),(670,1085468676138983476),(671,1148550411634614491),(672,139654889087073),(673,72845455409656312242610321),(674,23891583029),(676,3481897),(678,3547433),(679,140200551743650),(680,136905708339252),(684,180326685523976),(685,1837526928593756238),(687,85772107948060),(689,3481929),(692,139653010104420),(697,3547447),(698,1148550411634589886),(699,105014904504479),(702,162734633517064),(703,86871619575838),(704,1765467134257324038),(710,767554864691446071364862287876),(711,139648178307125),(715,217710416478284),(716,3911061066182694387756),(719,132503634845858),(720,27985223733),(722,1333121018595950600),(724,1135030815719366780),(737,139650795937950),(771,169331569164341),(776,6509985817),(786,1117012568181407864),(798,1013428126947205273),(806,103915527094429),(826,66524480446484),(831,139104395829405),(832,12544263402265765904390),(837,5111704542923278284822045606903944),(843,8892344075504718643407),(854,1148536114828820639),(860,1531279404817424409),(861,1116972980930379896),(907,102266460979345),(908,3416421),(911,3383607),(913,93096623288861797659746357),(914,279240770760917012),(915,279252316102795286),(916,20804788271),(923,9408947495606255190178),(924,9335133486166498844693),(926,1148555360443490463),(928,3416405),(937,139104060145843),(942,1148541610709139598),(950,1134990675491397656),(951,10330613559580342558742),(952,3383655),(953,27716862055),(961,162730942431257),(964,477424446555078660),(966,1148550411634221218),(968,187472101801992),(979,1080947481976250392),(983,1148555905367113890),(988,170426852696089),(990,1108007568553459783),(991,3514697),(997,17046683717),(1000,8191210155471250104470),(1004,169328347742233),(1009,3394507171931082620936),(1011,8117414164280441471121),(1018,1085491219751690447),(1022,24025817158),(1023,1013431976647655581),(1024,1013430327178879133),(1031,1035947774888738918),(1033,76473561187221734788710557),(1040,1135033556780458077),(1043,1013430876867526809),(1053,229252201357332),(1056,24025874535),(1057,105010273493045),(1059,1144011620587798544),(1061,66523675017224),(1063,1148557008100319422),(1064,1108007568552812567),(1066,131407076188294),(1067,140204712845471),(1071,9150589481488032718968),(1072,180326685605913),(1074,140200350449823),(1078,170428463308825),(1079,1603350194404761668),(1081,1135043453593198689),(1082,9150553421901131186296),(1087,169333179719725),(1091,9335169515514481582200),(1092,229256563826765),(1093,196819493773319),(1100,2951785314162053398536),(1109,6789108968389319204997),(1113,1477242804748099601),(1114,186923755470868),(1115,66524614483993),(1118,1148550411030347951),(1121,1148538315932745878),(1122,1085491220154384529),(1123,1148555360108077278),(1124,1148550411231813822),(1126,139104060407965),(1127,140203907473567),(1129,2924853),(1132,12349472831),(1135,170432825384985),(1140,1130525566757953671),(1149,8892253978219175354504),(1154,1040453574210543766),(1155,9150292209824074612856),(1157,1116978479696379925),(1161,27985223716),(1163,8121016342),(1165,1148557008704086178),(1170,123709823844559),(1172,1148541614467629206),(1173,1085491220154261661),(1175,1144000077460652053),(1176,1008892088639291413),(1178,1396255537897652286),(1181,9150598491985956544632),(1183,855785095948419229),(1184,74961702841846459052318840),(1185,20804591678),(1190,66522601168916),(1191,25300885566),(1192,8120680486),(1193,8121016382),(1196,229254952820756),(1197,544992183921664025),(1198,5030587289350263811487800436637816),(1200,1135039062526124128),(1201,1085491220020134093),(1202,9150233644879191466009),(1203,169337474687001),(1206,1144000075715223573),(1207,238056951423001),(1209,572013784303312916),(1212,6936718951975306297477),(1214,180326417072145),(1216,1148557009576755357),(1220,1117024657507024993),(1223,1035913683047718933),(1226,1148557009912176828),(1229,1148557009912398040),(1230,1035913686403563541),(1243,1842001386330562566),(1246,6778429460),(1248,66522601168903),(1250,544953149178454036),(1255,139104395952301),(1262,9076811514592278274198),(1264,139104663568484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755172 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x115c26c8035001d 0x62404b40358686 0x1d4c08c8329070e 0x10fc047867f09b6) (w 0x130c07a88570606 0x22d201dc04b0952 0x230c16d8403131e 0x1d043b88245019e)) (q (w 0x179c2ef85dd0ae6 0x254c3714043895e 0x273c1cb83a90086 0xdc4225829708fe) (w 0x3c1e984d9109e 0xc00583430076 0xcc0748017006a 0x1bb2001c0850a06))) (q (q (w 0xd60628017810e 0x115c37b8191017d 0x8a4308403b8896 0x13c40f3815d138a) (w 0xee07586cf0076 0x57406887270c21 0xec14b82ad0cda 0xc28184fd006a)) (q (w 0x15142b44003810a 0xac25785df0e32 0x2ec2b440358006 0x13f400180350c72) (w 0x141c1d84003810a 0x18cc30880850006 0xd600180850a0e 0xc01a81270dd1)))) (q (q (q (w 0x1772001c0850a0e 0x6c00140358ee6 0x10e150894e8077 0x1dc407b888b0d01) (w 0x177c2ee85390e82 0x12e02f84af0bce 0x8a433a82650585 0x1b409040838076)) (q (w 0x1d7433640858196 0x18dc48b80cf01a2 0x21e001803b0dee 0x13ac046c0cf0331) (w 0x1bcc257808f922e 0xf2410280870a02 0x21e001803b0a26 0x1bdc31b895b0cd9))) (q (q (w 0x18cc4ad86688127 0xab404985010de6 0xf2404384f1052e 0xc01d851301d2) (w 0x25e06c8636810f 0x3a40018085010d 0x1a02042c03b0a26 0x21e05b822f099e)) (q (w 0x644425846d0069 0x1bdc31b805f095e 0xec28980a30e1a 0x19a201ac00301d2) (w 0x21c0e280bd10ca 0x148c3a082df0412 0x179c2ef84eb1096 0x18cc257819100be))))) (q (q (q (q (w 0xd428086fb0de6 0x28c19683c9096e 0xec289812d01d2 0xda01ac0850006) (w 0xda42048073055a 0x4a403681ff0242 0xf2425b80a30702 0x21601d852480e7)) (q (w 0x19b4043c0d10369 0x12bc2f386ad0a72 0x1cc0358085096e 0xec28980e9006a) (w 0x19a204cc4ad0006 0x179c3568539010e 0x1ac04c8501095e 0x1cc04284b7095a))) (q (q (w 0xec28980e9006a 0xd5405540878006 0x118c0e082b70c2e 0x12dc27784f10996) (w 0x26601d870d0a26 0xa5c156886d0cd9 0x17942b987bf0132 0x12a41e484af0bce)) (q (w 0xc01d851301d2 0x22420980148133 0xfc327866901c6 0x70415b86130282) (w 0x13bc27884cb08c6 0x12a400183c9096e 0x19a2044c03b0a26 0x22414b82ad10da)))) (q (q (q (w 0x140425785e70ae6 0x21402f80870132 0x144c074803500e6 0x4da01ac0030076) (w 0x1ce0048013001e 0x1b4042c0a30216 0x13bc2648072810f 0x1ce25483c91192)) (q (w 0x91431680d10cc5 0xa5c15689430113 0x12bc2f3857300e6 0x1ce0018035010a) (w 0x21600183c9011d 0x1bdc31683730c91 0x179c291892b010a 0xf24039806d095e))) (q (q (w 0x3a401a803b0006 0x203c04284ae80db 0xf2446484ef0992 0x522039c0030952) (w 0x922047c35908ba 0xf240c884eb011a 0x224046c5e70ae6 0xab425785e70ae6)) (q (w 0xac01a8073052e 0xb0a039c00300da 0x132c341859f038a 0xd445e84ef010a) (w 0xc25784a90792 0x267409e8648810b 0xab404686630c5a 0x24ac2578085052e)))))) (q (q (q (q (q (w 0xd400183c900e6 0x1b6074806d0056 0x4c00780090029 0x15d41e480e88013) (w 0x3e001803500da 0x31c20e80471251 0x231c24a8457094e 0x110c24040138792)) (q (w 0x4c171800906be 0xaac10d80e90027 0xc29f800f02de 0x3e01a806d08ae) (w 0x1374023c26f0ce9 0x4da036c6370c36 0x1ce0088007001a 0x179c31c896f0585))) (q (q (w 0x3c04184af09ea 0x16a427a86d08107 0x21601d80030702 0x1c5437b80430cd9) (w 0x195400f866e8087 0xec02184f50e0e 0xa4007801f895e 0x1b4427a86ce8053)) (q (w 0xe4401440438076 0xfc40e580090ffe 0x20c014c0850fea 0x3c02180350006) (w 0x10c01480028107 0xb02014c035001e 0x1ac49f806d12ce 0x12bc2f385230052)))) (q (q (q (w 0xec2568083042a 0x250a014c073006a 0x1c5437b866d0542 0x11943dc80c280db) (w 0x1c1c37c866f0322 0x179c2b9806d09ea 0xc01483cb095e 0xa600780430076)) (q (w 0x9b426780250b19 0x1f6426f819300e2 0x1be431c8951016e 0x52a012c4f50e0e) (w 0x7c31e80df008a 0x72c00487ff0722 0xd404287f507e2 0x7e001800f0086))) (q (q (w 0x1c0c37b80ef0c6d 0x1d0400f80250e2a 0x179c2ef85730a46 0xa5c007803b095e) (w 0x13d449a401f8052 0x12bc2f3857300da 0xa414b801f0796 0x3c01d80030086)) (q (w 0x18dc27a8638803f 0xfc30b40258076 0x9c46240298cda 0x103c0a0861706ca) (w 0x142c104866d0586 0x1c5437b81910afa 0x15cc01a80030066 0xec25785e70a9a))))) (q (q (q (q (w 0x7c015802500be 0xb54025406d801e 0x54449786550746 0x1be42be82090586) (w 0x17c03684f50e0e 0x17743b885e70a9a 0x7c0158025095e 0x254c37b404b801e)) (q (w 0x13d44a986f880db 0xec025829700da 0x1434049404b801e 0xd5c337406d8e2a) (w 0xec03684f50df2 0xf2c00f802b004a 0xc00780430096 0x99430386ec803f))) (q (q (w 0x12bc2f385230586 0x4fc376404b8076 0x12c10f861700ba 0xec25785e70a9a) (w 0x2e401c404b806a 0x209c33683ad0ca6 0x2774004835f0a32 0x12c14b8245019e)) (q (w 0x15cc00f84ab0e06 0x1fd425785e70a46 0xc01a85a90086 0x3c01d8715004a) (w 0x200402d80088073 0x25b4023404b8fea 0x10c042804b0caa 0xc0078025006a)))) (q (q (q (w 0x5a01cc03909ea 0x211c46c40178076 0x122c337803f116e 0x179c29183730caa) (w 0x11a4256806b095e 0x3ac039800f006a 0x5e00b84f50072 0x9401d80910e29)) (q (w 0xe600780170056 0x13cc09c808b0489 0x179c2b986ed00be 0x12bc2f287bf0bbe) (w 0x3c00b802b004a 0x19b42bb81c3052e 0x1e22023c0330076 0x244c09c831502fe))) (q (q (w 0x2c42798861009e 0x16e376870300be 0xb0a035c03b0d9d 0xe402d8047081e) (w 0x1efc2f385390bbe 0x9401d84af0bca 0xe600780170056 0x45422d80cf0299)) (q (w 0x504329833904f6 0x185c01482a502ea 0x86c2cf8783038a 0xe41048215043e) (w 0x12bc2f385390a9a 0x17c001803500d6 0xcc00b802b004a 0x21b2014c00f0076))))))) (q (q (q (q (q (q (w 0x27040284033852e 0x15640668139129a 0x19bc1e586ef0f96 0x7c20084690066) (w 0x179c2b9870700be 0x13d425785e50f7e 0x940018029006a 0x1b4400780170056)) (q (w 0x13d432a81510586 0x7e00780170052 0x17c497804f0169 0x1c642f3853909ea) (w 0x12bc2f287bf0bbe 0x5c01580250052 0x7e00f811f001e 0x32402180e50299))) (q (q (w 0x167c08a84b104f6 0x1e0c0ba8215038a 0x12bc2f3854d0412 0x211c01f866f0aee) (w 0xc015802508d2 0xd400f821b002e 0x3c01484f50d2a 0xc0a086548007)) (q (w 0xd4234801f108e 0x5c015802500be 0xe007802909ea 0x13c4474885506e9) (w 0xab41ed84a909de 0x1c0068014801f 0x57431b40078022 0x3443b7400d8cda)))) (q (q (q (w 0x5e1af80088023 0x2200fc1350b2d 0xdc2012c1cb090e 0x14fc0094029800e) (w 0xf241b881af08ae 0x1d43454013800e 0xd60a2812a8067 0xe9c495808f0011)) (q (w 0x1ec3194039843a 0x54c005811a8077 0xfe022804905d6 0x12a4232885102d5) (w 0x11e14986ea8087 0x41a00bc0af002d 0xf241f7809d0222 0x1261bf8019049e))) (q (q (w 0x1241f78697002d 0x18aa00bc37f0792 0xbc3164049883e 0xe34314405b82e6) (w 0x1b604b839b00d7 0x204a038c39d0abd 0x1ce00389cf0aee 0x64039805b0091)) (q (w 0x1c403540498936 0x12603683970092 0xfec316405b8766 0x136c219862b0032) (w 0x16c1ce861b0516 0x25cc369405b872e 0x16c26980190daa 0x13fc1cd870c80b7))))) (q (q (q (q (w 0x126024805b12c2 0x16e37789810c8d 0xa4c37c89810c91 0xe5c1ce80b700b6) (w 0x8a02dc49b0032 0x126c02d86391302 0xa4c3764023872e 0x6441080b70736)) (q (w 0x8e02480230eda 0x8c31480b702d9 0x8c4c486dc8047 0xa2c09280728093) (w 0x19aa02dc007139e 0xe5c024805b050a 0x1b741ce86510c6a 0xc941b840498046))) (q (q (w 0x1b600389cf0cfe 0x19ac4ac85310021 0x1c4c4c0885713c2 0xe7405b86510092) (w 0x8c31a86dd072e 0x12625584128023 0x1c94134829d0b31 0x34417e89b70a3a)) (q (w 0x26dc136851c80e3 0x1c606882fd00e2 0x8c36e80110631 0x52c022837c8023) (w 0x8e1b38117091e 0x65407982dd00e1 0x1c4a022c15b01a2 0x75c31a407189ee)))) (q (q (q (w 0xe8c034864e80e7 0xe5c00d8041002e 0x19ba034c01100e6 0x184a03dc66909ee) (w 0x13dc37986fb008a 0x11430c4083816e 0x1ec04186f90e0e 0x13dc3194045816e)) (q (w 0xc4c24880450c72 0x20041e580090692 0xfc4105892507ee 0x6400d804100d2) (w 0xe5c039801706fe 0x258c00440178022 0xdfc1cb8147015e 0x460088073002e))) (q (q (w 0xe5c16887390851 0xe7432887110516 0x5e36e86eb02fa 0x1ef2020c7391379) (w 0x189417880458726 0x33c2ad832d0696 0x1efc01e824502d2 0x16fc38c812f0ae6)) (q (w 0x26f41ff80ad0b82 0x5f437f839705a2 0x1bd4255839d0ca2 0x1c4c33582a107f6) (w 0x2334036805b0866 0xe74328828b0cfe 0xe5c38880170dd6 0x5e36e839b0dba)))))) (q (q (q (q (q (w 0x4403283a30e21 0xe04025405b802e 0x1bfc0f886ea8097 0x12c38580650e22) (w 0x5c02d865100d3 0x21c03840178022 0x12c38580650e22 0x4401080168097)) (q (w 0x5e06783048023 0x153a02dc4a90e79 0x1c2bb4065800e 0x1ee00387ae80e3) (w 0x1c5a041c0070c99 0x1c39b4085800e 0x226003859e810f 0x1e32045c00708e9))) (q (q (w 0x1c48d408d800e 0x2460038472811f 0x122a049c0070655 0x1c19c4097800e) (w 0x27600382a88133 0x7ca050c0070219 0x1c0cb40a3800e 0x2ae003853c814f)) (q (w 0x26a013c007004d 0x1c059409b800e 0x2e44de86ea800f 0xbc37540b18ca2) (w 0x11ac36e40b38dea 0x55c42186ea816b 0x2c425486f50e22 0x2e405680468173)))) (q (q (q (w 0x1bd438586dd0a0a 0x217c4ae4047816a 0xd0c443806c8173 0x21c143803280db) (w 0x12a410f88fb064a 0xce082810300da 0xb3416f82dd003d 0x1d042b1897d05f2)) (q (w 0xd4c02e856d0ade 0x21fc0bd8000803f 0x16d42a685230346 0x1194091813b07ce) (w 0xd4c0af801f1286 0x242000c19100ba 0x430a821f0066 0x19ac07586ff0022))) (q (q (w 0x1b43888073000e 0xb94312401f8162 0x241c07f88fb064a 0x23ec192808680bb) (w 0xcf403780fd006e 0x185410f809100ba 0x1c4400f80590002 0x12a4003866b00da)) (q (w 0x1bfc00880b30e26 0x1bd4058807301d6 0x37445586ba8003 0x1b740008046803f) (w 0x603980b10096 0x38437583610081 0x21cc0588001011e 0x10638586dd016a))))) (q (q (q (q (w 0x1baa023c0df0171 0x17636e804b80fe 0x12403a89070779 0x1894023809d00e2) (w 0x20c089404790be 0x4040828217003e 0x11c47d836300ee 0x7e06f8347043e)) (q (w 0x1cc00f804b0c29 0x10405886dd0002 0x241c0418034803f 0x1dc0308217013e) (w 0x11c48288fb06c6 0xd606f8347043e 0x7c01a805d0c29 0x1cc02080010162))) (q (q (w 0x175422a84e8803f 0xbc4022812e806b 0xcb41a588870c4a 0x1ca412280cf006a) (w 0x16242fc80ad037e 0x16844de803d0ada 0xa841df817d05a2 0x19fc03687130dd6)) (q (w 0x425584010516 0x42201ac0b108d2 0x169401b804d00de 0x9940f080330136) (w 0x8b42a380ad0c2a 0x16844de807f091a 0x23404886eb02fa 0x437f84f90e26)))) (q (q (q (w 0xd438880730162 0x1b74020801f0cd6 0x6058807300d2 0x7e27f83b10c65) (w 0x1aa019c79106d9 0x67200fc01f06fe 0xcc29a85630306 0x64406b403580be)) (q (w 0x163a01bc5230ae6 0x10a00fc001003e 0x1c7c1328995014a 0xf6298852f1076) (w 0xf407d815d0829 0x17c05b81730dc6 0x234c391403d8032 0xf4316862b0a8a))) (q (q (w 0xf624d84c30032 0x10637985050ded 0xd4428287030069 0xd417787fc8087) (w 0x14bc3b880430df6 0xd602f80fb0fc6 0xac427883dd08cd 0x32021c3db055a)) (q (w 0xc1406780430a0a 0x17c006c0b70322 0x2dc00c8041006a 0x64400b8042808b) (w 0xd40ae80450cd2 0x6402f80b70082 0x21200bc03d0076 0xd602d88650996)))))))) (q (q (q (q (q (q (w 0x33c06880430cbd 0x6436a8191060a 0x7c00b806a807b 0x5e000801106fe) (w 0x150200fc0d30d01 0x3433140418152 0x1192006c05f02ba 0x1c7c37b866d01a2)) (q (w 0x3407d852f0a0a 0x10400780b700be 0x361d880a90032 0x10844cd40418f4e) (w 0x3400c80410c72 0x3e00c800e8083 0x400680410075 0x172c202400d802e))) (q (q (w 0x113401dc0370322 0x1b5c36a86db0dc2 0x5c05440418032 0x1e433740438002) (w 0x64418280cf01a2 0x6402b84f7016e 0x101c1d880af00be 0x3400b80410086)) (q (w 0x13dc20340418002 0x18e4319862901ce 0x400680170082 0x17c269803c8083) (w 0x10400680010c52 0x1641e48024801b 0x5c020800d0032 0x3600080210002)))) (q (q (q (w 0x1b8a00bc6e50075 0x9600c814302e6 0xc142d38451003d 0x17c05b8037002e) (w 0x64431586e50dde 0x5cc0178638802f 0x40088025002e 0x132401f837c8023)) (q (w 0x3c1a082ad0366 0x1c05083db119e 0x3442bf84a50032 0x2dc182400f819e) (w 0x9402f8191001e 0x18ac0318544801f 0x64007862f0c5a 0x84000800d0022))) (q (q (w 0xd644a040018002 0xad43f3400d85fe 0xae43e8400f80ca 0x6c38840118112) (w 0x7e0188626802f 0x400f800105c1 0x2540d240018006 0x8600080a6803f)) (q (w 0x96000802b0c4d 0x1842017c0010379 0x404540378002 0xf6000849c8077) (w 0xbb201fc0010375 0x41ca40418002 0x11600080928087 0x1542023c0010181))))) (q (q (q (q (w 0x405140498002 0x13600081508097 0x2aa02bc0010191 0x401340598002) (w 0x16e000827a804f 0xada015c0010055 0x15c00a40018002 0x7f401388c4802b)) (q (w 0x101c388402786ca 0x176020863480af 0x18d2030c0410de9 0x118c03d40638006) (w 0x19603284f109de 0x52034c4590845 0xdc36e4015808e 0x11e01580030c6a))) (q (q (w 0x18cc27c80450085 0xdc023802b005e 0x56c0c883ba8087 0x25c1f0865f0c16) (w 0x17c00c86d5009a 0x1b6c017802b0c52 0x182a035c043008e 0x1f8c32f81610096)) (q (w 0x12e015862903a6 0x12c1d180450dbd 0xb44314805f0db6 0xac49886450da6) (w 0x11c021802f00d6 0x6421080488087 0x11c0218469094a 0x1b0401b86268087)))) (q (q (q (w 0x11c25680430062 0xc02086ea8063 0x172021c6c30062 0xc401280030056) (w 0xc00d8056804b 0x237a00dc03107be 0x3e4022c52f0e3e 0x3da024c0d100be)) (q (w 0x14a022c0d1008a 0xd941f9813300ee 0x1a4242404b809a 0x12c49d83890262) (w 0x138402681fd0b86 0x242c10f803106ca 0x56c30a8045015a 0x1334075866b0092))) (q (q (w 0xc012801b00be 0x158c13f83f2808b 0x67c3f18535072e 0x1f2024c2d100be) (w 0x2224110404b801a 0x108c04040538e82 0xbdc02884011082 0xd6402985890b8a)) (q (w 0x12c1cb893b065a 0x34c00882c300e2 0x17c37f84cd019e 0x24ac02682d100b2) (w 0x6a4029404b815a 0xfcc17b8397065e 0x14c429a83490ac6 0xb4402f80f91132)))))) (q (q (q (q (q (w 0x144025804880a3 0xe8c3f140498dfe 0x3ac02486511216 0x8a024c2d100be) (w 0x123c00a88750826 0x45c1b3803d005a 0x24ac026800d0012 0x6442c040098796)) (q (w 0x3602a81a50a1e 0x3404a85430c29 0x33c00882c300e2 0x158c07b804f05ee) (w 0x169c2d185390a9a 0xb4402f836d0066 0x21d2006c32d009a 0x4408a805b12f2))) (q (q (w 0x13416180990112 0x218400f830e8023 0x14c2a48563031e 0x9142b6856f1112) (w 0x2b40768011052e 0x24ec1968359001a 0x1bfc1ef8009072e 0x124168805900be)) (q (w 0x12ac1be40098796 0xbdc03080cf05b6 0x158c14b894301ee 0x168c01385730a72) (w 0x58435c86150b4e 0x24328890b0746 0x1141e582d10092 0x3ac021803100be)))) (q (q (q (w 0x2600d8003004a 0x22006c2d10fc5 0x32004c0310082 0x1944075890b0746) (w 0x2400e8042801b 0x1043854009804a 0x2436580310006 0x2427b801a8013)) (q (w 0x4620585308013 0x56004802b0c71 0x6e00480370dc1 0x1c4a00ec0030dd5) (w 0x1b8200fc0090006 0x5436880370082 0xec21040098012 0xfc00c8023805e))) (q (q (w 0xac00a8063004b 0xfa00dc01b002b 0x9402340238046 0xe44b2401b8036) (w 0x86c068801300a2 0x5400380290cd6 0x7400186ff002e 0x1e00d801f0792)) (q (w 0x54459851b0b11 0x5c385843505a2 0x4e00e801b0006 0x16dc2b9877101e1) (w 0x5c0c8886f0b82 0x6c1e4801d05a2 0xc25480070e16 0x4422d4025803e))))) (q (q (q (w 0x17c00e801b002e 0x1262008c0150006 0x24ec002800b00ce 0x1d4008800f023a) (w 0x1bd403280010432 0xd433580d1004a 0x1c2c00986150042 0xc00a804d000e)) (q (w 0x6c00f83c90952 0x33c15740058056 0x14e4013800101ee 0x185433585a7055a) (w 0xe8c0b0815506da 0x14328890b001a 0x17c00d80170792 0x7c00182d1002a))) (w 0x60b1802b003a 0x400c80230012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h36 h41 h42 h44 h52 h58 h59 h64 h80 h96 h106 h114
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u105 := (R u41 Z2064 41)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u41 Z2924 41) 57)
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u41 (R u37 (R u1 Z1677 1) 37) 41)
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2755172 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R u85 Z1169 85),Z2594,Z3897⟩,⟨Z305,(R u96 Z1537 96),(R Z2909 u128 128),(R Z4002 u114 114)⟩,⟨Z606,(R u101 Z1890 101),(R u64 Z3275 64),Z4157⟩,⟨Z903,Z2256,Z3644,Z903⟩⟩,⟨⟨(R u1 Z43 1),(R Z1231 u84 84),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3921⟩,⟨(R Z404 u80 80),(R u27 Z1572 27),(R u121 Z3026 121),Z4044⟩,⟨Z680,(R u101 Z1933 101),Z3337,Z680⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u42 Z2347 42),Z3708,(R (R (R u20 Z1011 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1340,Z2794,Z3948⟩,⟨Z491,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R Z3104 u128 128),(R Z4124 u43 43)⟩,⟨Z749,(R u101 Z1997 101),Z3467,Z749⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2409,Z3783,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,(R u85 Z1487 85),Z2849,(R Z3973 u114 114)⟩,⟨Z547,(R (R Z1791 u33 33) u43 43),Z3211,Z4140⟩,⟨Z788,Z2052,Z3563,Z788⟩,⟨(R u85 Z1112 85),(R u64 Z2443 64),Z3861,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,(R (R Z2619 u52 52) u59 59),(R Z3908 u43 43)⟩,⟨Z334,(R u96 Z1541 96),(R u121 Z2931 121),Z4010⟩,⟨(R Z613 u80 80),(R u101 Z1895 101),(R u64 (R Z3288 u32 32) 64),Z4161⟩,⟨(R (R Z933 u84 84) u114 114),(R (R Z2273 u100 100) u106 106),Z3653,(R (R Z933 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z63 65),Z1288,(R u37 (R u21 Z2716 21) 37),Z3931⟩,⟨(R u65 Z443 65),(R u96 Z1587 96),(R u121 Z3037 121),Z4048⟩,⟨Z703,(R u101 Z1940 101),Z3375,Z703⟩,⟨(R u21 Z1046 21),Z2365,Z3756,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z2804 u114 114),Z3954⟩,⟨Z502,(R u101 (R u65 Z1698 65) 101),(R u121 Z3143 121),(R Z4128 u43 43)⟩,⟨(R Z771 u80 80),Z2011,Z3512,(R Z771 u80 80)⟩,⟨(R u21 Z1080 21),Z2414,Z3791,(R u21 Z1080 21)⟩⟩,⟨⟨Z261,Z1507,Z2859,Z3977⟩,⟨(R Z564 u91 91),(R Z1813 u100 100),(R (R Z3237 u59 59) u61 61),(R Z4144 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z2060 u100 100),Z3570,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),Z2462,Z3866,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1206 u32 32),Z2639,Z3913⟩,⟨(R Z352 u69 69),Z1545,(R u121 Z2936 121),Z4014⟩,⟨Z621,(R u101 (R Z1904 u69 69) 101),Z3321,Z4165⟩,⟨(R u27 (R u20 Z945 20) 27),(R u101 Z2311 101),Z3660,(R u27 (R u20 Z945 20) 27)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R u101 (R u85 Z2746 85) 101),Z3935⟩,⟨(R u42 Z472 42),Z1599,Z3087,(R Z4088 u114 114)⟩,⟨(R Z721 u80 80),(R u37 Z1970 37),Z3433,(R Z721 u80 80)⟩,⟨(R u85 Z1061 85),Z2375,Z3762,(R u85 Z1061 85)⟩⟩,⟨⟨(R u36 Z150 36),Z1436,Z2823,Z3958⟩,⟨(R u27 Z518 27),(R u42 (R u36 Z1726 36) 42),(R (R Z3183 u58 58) u61 61),(R Z4132 u43 43)⟩,⟨(R Z775 u80 80),(R u36 Z2028 36),Z3521,(R Z775 u80 80)⟩,⟨(R u85 Z1103 85),Z2418,Z3813,(R u85 Z1103 85)⟩⟩,⟨⟨Z285,Z1520,(R u64 Z2874 64),Z3983⟩,⟨Z570,(R (R (R u36 Z1839 36) u44 44) u52 52),(R Z3261 u128 128),Z4149⟩,⟨(R u85 (R u65 Z873 65) 85),Z2203,Z3578,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1144 21),(R (R Z2484 u80 80) u128 128),Z3876,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1222 96),Z2644,Z3917⟩,⟨Z385,(R u27 Z1565 27),(R u121 (R Z2945 u105 105) 121),(R Z4040 u43 43)⟩,⟨(R Z666 u69 69),(R u37 Z1910 37),Z3327,(R Z666 u69 69)⟩,⟨(R u20 Z990 20),(R u42 Z2340 42),Z3668,(R u20 Z990 20)⟩⟩,⟨⟨(R u1 Z102 1),Z1336,Z2770,Z3939⟩,⟨(R u42 Z478 42),(R u96 Z1637 96),(R Z3099 u128 128),Z4096⟩,⟨Z736,(R u101 Z1987 101),Z3439,Z736⟩,⟨(R u85 Z1066 85),Z2382,Z3776,(R u85 Z1066 85)⟩⟩,⟨⟨(R u20 Z158 20),(R u21 Z1449 21),Z2838,Z3964⟩,⟨Z539,(R u42 Z1732 42),(R Z3207 u128 128),Z4136⟩,⟨Z781,Z2045,Z3546,Z781⟩,⟨(R u85 Z1108 85),Z2426,Z3830,(R u85 Z1108 85)⟩⟩,⟨⟨Z289,(R u96 Z1530 96),Z2892,(R Z3998 u43 43)⟩,⟨(R (R Z590 u28 28) u44 44),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u64 Z3267 64),Z4153⟩,⟨(R u20 Z896 20),(R Z2219 u105 105),Z3604,(R u20 Z896 20)⟩,⟨(R u85 Z1159 85),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3882,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1170 85),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3899⟩,⟨Z308,(R u96 Z1538 96),(R Z2910 u128 128),Z4004⟩,⟨Z607,(R u101 Z1891 101),(R u64 Z3276 64),Z4158⟩,⟨Z908,Z2259,Z3645,Z908⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3923⟩,⟨(R Z405 u80 80),(R Z1577 u32 32),(R u121 Z3027 121),Z4045⟩,⟨Z694,(R u101 Z1934 101),Z3339,Z694⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R u42 Z2348 42),Z3712,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2795,(R Z3951 u43 43)⟩,⟨Z496,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u121 Z3132 121),(R (R Z4125 u43 43) u114 114)⟩,⟨Z761,(R u101 Z1998 101),Z3491,Z761⟩,⟨Z1076,Z2411,Z3784,Z1076⟩⟩,⟨⟨Z178,Z1496,Z2850,Z3974⟩,⟨Z551,Z1808,(R u64 Z3219 64),(R Z4141 u114 114)⟩,⟨Z790,Z2053,Z3564,Z790⟩,⟨Z1128,(R u64 Z2449 64),Z3862,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u20 Z1189 20),Z2626,Z3909⟩,⟨Z335,(R u96 Z1542 96),(R u121 Z2932 121),Z4011⟩,⟨(R Z614 u80 80),(R u101 Z1896 101),Z3317,Z4162⟩,⟨Z936,(R (R Z2275 u100 100) u106 106),Z3654,Z936⟩⟩,⟨⟨(R u65 Z64 65),Z1305,(R u101 (R u85 Z2736 85) 101),(R Z3932 u114 114)⟩,⟨(R u65 Z449 65),(R u96 Z1588 96),(R u121 Z3039 121),Z4049⟩,⟨(R Z718 u80 80),(R u101 Z1941 101),Z3399,(R Z718 u80 80)⟩,⟨(R u21 Z1049 21),Z2369,Z3759,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R u27 (R Z1367 u25 25) 27) u59 59),Z2806,Z3955⟩,⟨(R Z507 u106 106),(R u101 (R u65 Z1704 65) 101),(R u121 Z3144 121),(R Z4129 u43 43)⟩,⟨(R Z772 u80 80),(R u36 Z2016 36),Z3514,(R Z772 u80 80)⟩,⟨(R u21 Z1081 21),Z2415,Z3792,(R u21 Z1081 21)⟩⟩,⟨⟨Z262,Z1517,(R u64 Z2861 64),Z3978⟩,⟨Z565,(R Z1814 u100 100),(R Z3258 u128 128),(R Z4145 u114 114)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u42 Z2135 42),Z3572,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1132 21),Z2463,Z3868,(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1216 96),Z2641,Z3914⟩,⟨Z353,Z1546,(R u121 Z2938 121),Z4015⟩,⟨Z645,Z1905,Z3322,Z4166⟩,⟨(R u27 Z954 27),(R u101 Z2317 101),Z3661,(R u27 Z954 27)⟩⟩,⟨⟨Z88,(R (R Z1313 u25 25) u58 58),Z2753,Z3936⟩,⟨Z473,(R Z1605 u91 91),Z3092,Z4090⟩,⟨(R Z723 u80 80),(R u37 Z1971 37),Z3434,(R Z723 u80 80)⟩,⟨(R u85 Z1062 85),(R Z2376 u106 106),Z3763,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),(R u96 Z1439 96),Z2824,Z3959⟩,⟨(R u27 Z520 27),(R u42 (R u36 Z1727 36) 42),Z3204,(R Z4133 u114 114)⟩,⟨Z776,(R u36 Z2029 36),Z3522,Z776⟩,⟨(R u85 Z1104 85),Z2420,Z3817,(R u85 Z1104 85)⟩⟩,⟨⟨Z286,(R Z1524 u32 32),Z2875,Z3984⟩,⟨(R Z587 u44 44),(R (R u36 Z1840 36) u44 44),(R Z3262 u128 128),Z4150⟩,⟨(R u85 (R u65 Z875 65) 85),Z2205,Z3579,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1156 85),(R (R Z2485 u80 80) u128 128),Z3879,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1223 96),Z2645,Z3918⟩,⟨(R Z400 u80 80),(R u27 Z1566 27),(R u121 Z2973 121),Z4041⟩,⟨(R Z669 u69 69),(R u37 Z1911 37),Z3328,(R Z669 u69 69)⟩,⟨(R u20 Z992 20),(R u42 Z2341 42),Z3670,(R u20 Z992 20)⟩⟩,⟨⟨(R u1 Z103 1),Z1337,Z2771,Z3940⟩,⟨(R u42 Z479 42),(R u96 Z1643 96),(R Z3100 u128 128),Z4098⟩,⟨Z743,(R u101 Z1988 101),Z3456,Z743⟩,⟨(R u85 Z1068 85),Z2390,Z3778,(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1470 u25 25) u61 61),Z2839,Z3968⟩,⟨Z542,Z1765,(R Z3208 u128 128),Z4137⟩,⟨Z782,Z2046,Z3547,Z782⟩,⟨(R u85 Z1109 85),Z2427,Z3854,(R u85 Z1109 85)⟩⟩,⟨⟨Z291,Z1532,Z2901,Z3999⟩,⟨(R (R Z591 u28 28) u44 44),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u64 Z3269 64),Z4154⟩,⟨(R u20 Z897 20),(R Z2220 u105 105),Z3609,(R u20 Z897 20)⟩,⟨(R u85 Z1166 85),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3888,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1171 85),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3901⟩,⟨Z331,(R u96 Z1539 96),(R Z2911 u128 128),Z4007⟩,⟨Z611,(R u101 Z1892 101),(R u64 Z3278 64),Z4159⟩,⟨Z926,Z2268,Z3651,Z926⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2700,Z3927⟩,⟨(R u65 Z434 65),(R u96 Z1582 96),(R u121 Z3028 121),Z4046⟩,⟨Z696,(R u101 Z1935 101),Z3341,Z696⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),Z2358,Z3713,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2799,Z3952⟩,⟨Z497,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u121 Z3137 121),(R Z4126 u43 43)⟩,⟨Z765,(R u101 Z2000 101),Z3508,Z765⟩,⟨(R u21 Z1077 21),Z2412,Z3786,(R u21 Z1077 21)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1500,Z2852,Z3975⟩,⟨Z556,Z1809,(R u64 Z3220 64),(R Z4142 u114 114)⟩,⟨Z792,Z2057,Z3568,Z792⟩,⟨Z1129,(R u64 Z2451 64),Z3863,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u20 Z1195 20),Z2630,(R Z3910 u114 114)⟩,⟨Z344,Z1543,(R u121 Z2934 121),Z4012⟩,⟨(R Z616 u80 80),(R u101 Z1898 101),Z3318,Z4163⟩,⟨(R u27 (R u20 Z941 20) 27),(R u101 Z2304 101),Z3656,(R u27 (R u20 Z941 20) 27)⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R u101 (R u85 Z2742 85) 101),Z3933⟩,⟨Z459,(R u96 Z1589 96),Z3052,(R Z4084 u43 43)⟩,⟨(R Z719 u80 80),Z1958,Z3427,(R Z719 u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2370,Z3760,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z141,(R u96 Z1432 96),Z2811,Z3956⟩,⟨(R Z510 u106 106),(R u42 (R u36 Z1723 36) 42),Z3158,(R Z4130 u43 43)⟩,⟨(R Z773 u80 80),(R u36 Z2018 36),Z3515,(R Z773 u80 80)⟩,⟨(R u21 Z1085 21),Z2416,Z3810,(R u21 Z1085 21)⟩⟩,⟨⟨(R Z270 u5 5),Z1518,(R u64 Z2868 64),Z3979⟩,⟨Z566,(R Z1815 u100 100),(R Z3259 u128 128),(R Z4146 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3574,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1133 21),Z2472,Z3874,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1217 96),Z2642,Z3915⟩,⟨Z373,Z1551,(R u121 Z2939 121),Z4016⟩,⟨Z647,(R u37 Z1906 37),Z3323,Z4167⟩,⟨(R u27 Z956 27),(R Z2325 u105 105),Z3663,(R u27 Z956 27)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1314 u28 28) u58 58),Z2764,Z3937⟩,⟨(R u42 Z474 42),(R u96 Z1633 96),Z3093,Z4093⟩,⟨Z725,(R u101 Z1985 101),Z3436,Z725⟩,⟨(R u85 Z1064 85),(R Z2377 u106 106),Z3764,(R u85 Z1064 85)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1444 u84 84) u91 91),Z2829,Z3960⟩,⟨(R u27 Z529 27),(R u36 Z1728 36),(R Z3205 u128 128),Z4134⟩,⟨Z778,(R u36 Z2030 36),Z3524,Z778⟩,⟨(R u85 Z1106 85),Z2421,Z3821,(R u85 Z1106 85)⟩⟩,⟨⟨Z287,(R u96 Z1527 96),Z2889,Z3992⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u36 Z1841 36) u52 52),(R u64 Z3265 64),Z4151⟩,⟨Z883,(R Z2217 u105 105),Z3595,Z883⟩,⟨(R u85 Z1157 85),(R (R Z2486 u80 80) u128 128),Z3880,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1224,Z2646,Z3919⟩,⟨(R Z401 u80 80),(R u27 Z1570 27),(R u121 Z2976 121),(R Z4042 u114 114)⟩,⟨(R Z670 u69 69),(R u37 Z1913 37),Z3331,(R Z670 u69 69)⟩,⟨(R u20 Z995 20),(R u42 Z2342 42),Z3689,(R u20 Z995 20)⟩⟩,⟨⟨(R u1 Z104 1),Z1338,Z2777,Z3942⟩,⟨Z486,(R u96 (R Z1653 u80 80) 96),(R Z3101 u128 128),Z4100⟩,⟨Z747,(R u101 Z1995 101),Z3460,Z747⟩,⟨(R u85 Z1069 85),Z2391,Z3780,(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R u85 Z1475 85),Z2840,(R Z3971 u43 43)⟩,⟨Z543,(R u36 Z1771 36),Z3209,Z4138⟩,⟨Z784,Z2047,Z3550,Z784⟩,⟨(R u85 Z1110 85),Z2428,Z3858,(R u85 Z1110 85)⟩⟩,⟨⟨Z293,Z1533,(R Z2906 u128 128),Z4000⟩,⟨Z599,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u45 45),(R u64 Z3270 64),Z4155⟩,⟨(R u20 Z898 20),(R Z2222 u105 105),Z3613,(R u20 Z898 20)⟩,⟨(R u85 Z1167 85),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3895,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1180,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3905⟩,⟨Z332,(R u96 Z1540 96),(R u121 Z2930 121),Z4008⟩,⟨(R Z612 u80 80),(R u101 Z1894 101),(R u64 Z3281 64),Z4160⟩,⟨(R (R Z932 u84 84) u114 114),(R (R Z2271 u100 100) u106 106),Z3652,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1282 u91 91),(R u37 (R u21 Z2710 21) 37),(R Z3930 u43 43)⟩,⟨(R u65 Z437 65),(R u96 Z1583 96),(R u121 Z3036 121),Z4047⟩,⟨Z697,(R u101 Z1939 101),Z3372,Z697⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),Z2359,Z3715,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59),(R Z2802 u114 114),(R Z3953 u114 114)⟩,⟨Z499,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u121 Z3138 121),(R Z4127 u43 43)⟩,⟨Z767,Z2009,Z3509,Z767⟩,⟨(R u21 Z1078 21),Z2413,Z3789,(R u21 Z1078 21)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1506,Z2855,Z3976⟩,⟨(R Z559 u91 91),Z1811,(R u64 Z3221 64),(R Z4143 u114 114)⟩,⟨Z795,(R Z2058 u100 100),Z3569,Z795⟩,⟨(R u21 Z1130 21),(R Z2457 u44 44),Z3864,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u20 Z1201 20),Z2636,Z3912⟩,⟨(R Z349 u69 69),Z1544,(R u121 Z2935 121),Z4013⟩,⟨(R Z617 u80 80),(R u101 Z1901 101),Z3319,Z4164⟩,⟨(R u27 (R u20 Z944 20) 27),(R u101 Z2310 101),Z3658,(R u27 (R u20 Z944 20) 27)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R u101 (R u85 Z2745 85) 101),Z3934⟩,⟨Z471,Z1595,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4086⟩,⟨(R Z720 u80 80),(R u37 Z1959 37),Z3432,(R Z720 u80 80)⟩,⟨(R u85 Z1060 85),Z2371,Z3761,(R u85 Z1060 85)⟩⟩,⟨⟨(R u20 Z149 20),(R u96 Z1433 96),Z2812,Z3957⟩,⟨Z512,(R u36 Z1724 36),(R u64 Z3174 64),(R Z4131 u43 43)⟩,⟨(R Z774 u80 80),(R u36 Z2022 36),Z3517,(R Z774 u80 80)⟩,⟨(R u21 Z1086 21),Z2417,Z3811,(R u21 Z1086 21)⟩⟩,⟨⟨Z284,Z1519,(R u64 Z2873 64),Z3980⟩,⟨Z567,(R u36 Z1819 36),(R Z3260 u128 128),(R Z4147 u114 114)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2201,Z3577,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1140 21),(R Z2482 u128 128),Z3875,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨Z35,Z1218,Z2643,Z3916⟩,⟨Z375,Z1553,(R u121 Z2941 121),Z4037⟩,⟨Z648,(R u37 Z1908 37),Z3325,Z648⟩,⟨(R (R Z983 u84 84) u91 91),Z2329,Z3665,(R (R Z983 u84 84) u91 91)⟩⟩,⟨⟨(R u1 Z101 1),Z1335,Z2765,Z3938⟩,⟨(R u42 Z475 42),(R u96 Z1634 96),Z3098,Z4094⟩,⟨Z727,(R u101 Z1986 101),Z3437,Z727⟩,⟨(R u85 Z1065 85),(R Z2380 u106 106),Z3775,(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z156 36),Z1447,Z2837,Z3962⟩,⟨(R (R Z534 u9 9) u43 43),(R u42 Z1729 42),(R Z3206 u128 128),Z4135⟩,⟨Z779,Z2035,Z3545,Z779⟩,⟨(R u85 Z1107 85),Z2425,Z3823,(R u85 Z1107 85)⟩⟩,⟨⟨Z288,(R u96 Z1529 96),Z2891,(R Z3997 u43 43)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u64 Z3266 64),Z4152⟩,⟨(R u20 Z894 20),(R Z2218 u105 105),Z3602,(R u20 Z894 20)⟩,⟨(R u85 Z1158 85),(R (R Z2487 u80 80) u128 128),Z3881,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u96 Z1228 96),Z2678,Z3920⟩,⟨(R Z403 u80 80),(R u27 Z1571 27),(R u121 Z2979 121),Z4043⟩,⟨Z671,(R u37 Z1915 37),Z3335,Z671⟩,⟨(R u20 Z1001 20),Z2345,Z3707,(R u20 Z1001 20)⟩⟩,⟨⟨(R u65 Z115 65),Z1339,Z2793,Z3944⟩,⟨Z488,(R (R u96 Z1654 96) u128 128),(R Z3103 u128 128),Z4102⟩,⟨Z748,(R u101 Z1996 101),Z3465,Z748⟩,⟨(R u85 Z1073 85),Z2392,Z3782,(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R u85 Z1481 85),Z2841,Z3972⟩,⟨Z545,(R u36 Z1775 36),(R Z3210 u128 128),Z4139⟩,⟨Z786,Z2051,Z3551,Z786⟩,⟨(R u85 Z1111 85),Z2435,Z3859,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1536,(R Z2907 u128 128),(R Z4001 u114 114)⟩,⟨Z605,(R u101 Z1889 101),(R u64 Z3272 64),Z4156⟩,⟨(R u20 Z899 20),Z2255,Z3620,(R u20 Z899 20)⟩,⟨(R u85 Z1168 85),(R (R Z2567 u52 52) u58 58),Z3896,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
