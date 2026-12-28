import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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

def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev n4 := ReplayFast.Store4.node
private abbrev l := ReplayFast.lf
set_option maxRecDepth 524288 in
private def sShared : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 69823216705567) (l 0x7f03c00fc070) (l 1122313) (l 1122313)) (n4 (l 303139) (l 0x5f82dc14e097) (l 1122313) (l 1122313)) (n4 (l 2023635) (l 16510681304) (l 1122313) (l 1122313)) (l 7449468943)) (n4 (n4 (l 3424565) (l 2015464) (l 1122313) (l 1122313)) (n4 (l 0x7883841a20cd) (l 92919001325701) (l 1122313) (l 1122313)) (n4 (l 88521357631641) (l 3260675) (l 1122313) (l 1122313)) (l 0x7f02600fc018)) (n4 (n4 (l 3375433) (l 12214255651) (l 1122313) (l 1122313)) (n4 (l 3424553) (l 14832771277) (l 1122313) (l 1122313)) (n4 (l 16913006656) (l 0xd8050026412c094) (l 1122313) (l 1122313)) (l 17046683755)) (n4 (n4 (l 0xe805802a414c088) (l 0x1fc0bf05d02d815c09e) (l 1122313) (l 1122313)) (n4 (l 3211543) (l 10201423896) (l 1122313) (l 1122313)) (l 0x6082fc17609f) (l 1122313))) (n4 (n4 (n4 (l 98966247473176) (l 3557187603) (l 1122313) (l 1122313)) (n4 (l 0x7f82fc15e09f) (l 3326251) (l 1122313) (l 1122313)) (n4 (l 14966989007) (l 1007733) (l 1122313) (l 1122313)) (l 3244363)) (n4 (n4 (l 0x6e828413a09b) (l 1122313) (l 1122313) (l 1122313)) (n4 (l 3342667) (l 3260715) (l 1122313) (l 1122313)) (n4 (l 909419) (l 1286173) (l 1122313) (l 1122313)) (l 3408255)) (n4 (n4 (l 16040730831) (l 565253) (l 1122313) (l 1122313)) (n4 (l 0x7883841a20cf) (l 7583965201) (l 1122313) (l 1122313)) (n4 (l 1466419) (l 10134560903) (l 1122313) (l 1122313)) (l 3375425)) (n4 (n4 (l 62126769446929) (l 53330676293649) (l 1122313) (l 1122313)) (n4 (l 3691307015) (l 0x788304162091) (l 1122313) (l 1122313)) (l 0x4600b0038010006402c008) (l 1122313))) (n4 (n4 (n4 (l 69823216672815) (l 17114833147) (l 1122313) (l 1122313)) (n4 (l 1335443) (l 53330676293657) (l 1122313) (l 1122313)) (n4 (l 12080472116) (l 0x26c03801b80c804c016) (l 1122313) (l 1122313)) (l 0x70828413e091)) (n4 (n4 (l 31339772715033) (l 1900760) (l 1122313) (l 1122313)) (n4 (l 17114783927) (l 0xff07d03d81dc0be) (l 1122313) (l 1122313)) (n4 (l 3506559) (l 3691372583) (l 1122313) (l 1122313)) (l 35737416622121)) (n4 (n4 (l 3408183) (l 0x70828413e099) (l 1122313) (l 1122313)) (n4 (l 0x1600a00488238118088) (l 958563) (l 1122313) (l 1122313)) (n4 (l 8523833403) (l 0x7e837419a09d) (l 1122313) (l 1122313)) (l 0x6002d0080034)) (n4 (n4 (l 1925155) (l 15772418144) (l 1122313) (l 1122313)) (n4 (l 1695949) (l 0x50010004101f00f0070030) (l 1122313) (l 1122313)) (l 1974385) (l 1122313))) (n4 (n4 (n4 (l 0x2a807402e0160088014) (l 3416479) (l 1122313) (l 1122313)) (n4 (l 0x15403a01700b0044) (l 1925187) (l 1122313) (l 1122313)) (n4 (l 1597573) (l 11074084997) (l 1122313) (l 1122313)) (l 30239321546759)) (n4 (n4 (l 0x7002600c0018) (l 15906513101) (l 1122313) (l 1122313)) (n4 (l 0xe106f03701b00d0) (l 12819226791) (l 1122313) (l 1122313)) (n4 (l 1677860873) (l 0x7f83841be0db) (l 1122313) (l 1122313)) (l 16913399920)) (n4 (n4 (l 0x1bc0be050027c12c08e) (l 0x49806c02e014009c044006) (l 1122313) (l 1122313)) (n4 (l 12080300084) (l 0x7002d00c0034) (l 1122313) (l 1122313)) (n4 (l 0x15602f01600ae016) (l 10603905054) (l 1122313) (l 1122313)) (l 15772155968)) (n4 (l 0xda05d027813809b) (l 0x29006802c014008c008) (l 0x41808c02600b0038010007) (l 1499191)))) (n4 (n4 (n4 (n4 (l 6510288983) (l 15034163352) (l 1122313) (l 1122313)) (n4 (l 16912613392) (l 33537319477269) (l 1122313) (l 1122313)) (n4 (l 6510288921) (l 925801) (l 1122313) (l 1122313)) (l 1597475)) (n4 (n4 (l 98966650126366) (l 1335429) (l 1122313) (l 1122313)) (n4 (l 0x50010004101f00f0070020) (l 13087473688) (l 1122313) (l 1122313)) (n4 (l 2064547) (l 0xf007783a819c0ae) (l 1122313) (l 1122313)) (l 10403111059)) (n4 (n4 (l 1466531) (l 70927023743073) (l 1122313) (l 1122313)) (n4 (l 99517749035156) (l 99516071190675) (l 1122313) (l 1122313)) (n4 (l 3359079) (l 35736342700049) (l 1122313) (l 1122313)) (l 3506485)) (n4 (n4 (l 1384489) (l 3187075) (l 1122313) (l 1122313)) (n4 (l 15906250925) (l 62128917192721) (l 1122313) (l 1122313)) (l 1007723) (l 1122313))) (n4 (n4 (n4 (l 0x7882c415a0a9) (l 3449251) (l 1122313) (l 1122313)) (n4 (l 3391821) (l 0x16603701a008c026) (l 1122313) (l 1122313)) (n4 (l 3441023) (l 69823216672799) (l 1122313) (l 1122313)) (l 0x6082fc16e0af)) (n4 (n4 (l 15033172054) (l 2056315) (l 1122313) (l 1122313)) (n4 (l 16107044931) (l 0x70834419e091) (l 1122313) (l 1122313)) (n4 (l 0x6c826412e095) (l 3383707) (l 1122313) (l 1122313)) (l 0xe106f03701b00a0)) (n4 (n4 (l 10603749406) (l 1728691) (l 1122313) (l 1122313)) (n4 (l 0x7f830417e09f) (l 3162443) (l 1122313) (l 1122313)) (n4 (l 35737953558553) (l 12013756563) (l 1122313) (l 1122313)) (l 3293443)) (n4 (n4 (l 12214689846) (l 98966515908636) (l 1122313) (l 1122313)) (n4 (l 53330676293663) (l 5839052807) (l 1122313) (l 1122313)) (l 0xa8048022410c084) (l 1122313))) (n4 (n4 (n4 (l 1958123) (l 11074183301) (l 1122313) (l 1122313)) (n4 (l 5973401625) (l 3482023) (l 1122313) (l 1122313)) (n4 (l 53332555702301) (l 3285391) (l 1122313) (l 1122313)) (l 8523833435)) (n4 (n4 (l 0x7e83e81d80dc) (l 1941613) (l 1122313) (l 1122313)) (n4 (l 87421443301511) (l 3522881) (l 1122313) (l 1122313)) (n4 (l 70927023611969) (l 0x1bc0a004f826812c08e) (l 1122313) (l 1122313)) (l 0x5d8274136093)) (n4 (n4 (l 4094042157) (l 0x6082f81600a0) (l 1122313) (l 1122313)) (n4 (l 0x7f02d80fc036) (l 3490121) (l 1122313) (l 1122313)) (n4 (l 0x4580ac03600c005c024006) (l 3522847) (l 1122313) (l 1122313)) (l 99517145063557)) (n4 (n4 (l 1220629) (l 3326211) (l 1122313) (l 1122313)) (n4 (l 0x50010004101f00e0060020) (l 8523751535) (l 1122313) (l 1122313)) (l 0x7002a00c0028) (l 1122313))) (n4 (n4 (n4 (l 47832446984211) (l 1597587) (l 1122313) (l 1122313)) (n4 (l 2023607) (l 12819325083) (l 1122313) (l 1122313)) (n4 (l 3539285) (l 0x45006801c00c0054024004) (l 1122313) (l 1122313)) (l 0xe106f03701a00a0)) (n4 (n4 (l 3375385) (l 0xbe05b82c814c096) (l 1122313) (l 1122313)) (n4 (l 9664380944) (l 53328528744465) (l 1122313) (l 1122313)) (n4 (l 958517) (l 876643) (l 1122313) (l 1122313)) (l 0x15602f015c08c016)) (n4 (n4 (l 0x4a00d00380148098048008) (l 860201) (l 1122313) (l 1122313)) (n4 (l 0x60828413e09d) (l 2023603) (l 1122313) (l 1122313)) (n4 (l 6510321741) (l 0x1a00b0050024411c088) (l 1122313) (l 1122313)) (l 69825498701903)) (n4 (l 0xf605f02dc14c096) (l 5436465223) (l 30238247673863) (l 10469269532)))) (n4 (n4 (n4 (n4 (l 16912908340) (l 712775) (l 1122313) (l 1122313)) (n4 (l 53332690001999) (l 0xb404e0254124084) (l 1122313) (l 1122313)) (n4 (l 0x6d034c184092) (l 0x7f03800fc060) (l 1122313) (l 1122313)) (l 3506535)) (n4 (n4 (l 15101272217) (l 99516339658901) (l 1122313) (l 1122313)) (n4 (l 69825364418591) (l 69825498701911) (l 1122313) (l 1122313)) (n4 (l 15033262176) (l 0x7f830417e0bb) (l 1122313) (l 1122313)) (l 6510288983)) (n4 (n4 (l 0x5b026006c018) (l 1007667) (l 1122313) (l 1122313)) (n4 (l 0x18c0a604b0238110087) (l 0x7f03000fc040) (l 1122313) (l 1122313)) (n4 (l 2751602697) (l 16040845519) (l 1122313) (l 1122313)) (l 0xdc04e826812808c)) (n4 (n4 (l 69823350956087) (l 8523735087) (l 1122313) (l 1122313)) (n4 (l 3318163) (l 3375473) (l 1122313) (l 1122313)) (l 17047249022) (l 1122313))) (n4 (n4 (n4 (l 2617434119) (l 0x15602f01600ae046) (l 1122313) (l 1122313)) (n4 (l 3424537) (l 1630279) (l 1122313) (l 1122313)) (n4 (l 92918464454791) (l 15771828248) (l 1122313) (l 1122313)) (l 14967087323)) (n4 (n4 (l 0xd804c8258128088) (l 0x29006802c0140088008) (l 1122313) (l 1122313)) (n4 (l 35737953558581) (l 88521357615255) (l 1122313) (l 1122313)) (n4 (l 729175) (l 6510321693) (l 1122313) (l 1122313)) (l 0x1e00b105702b0150090)) (n4 (n4 (l 0x67827c11e087) (l 0x70837c19e09f) (l 1122313) (l 1122313)) (n4 (l 0x5b82a414e087) (l 0x15403a01700b0014) (l 1122313) (l 1122313)) (n4 (l 0x6002a0080028) (l 69823350956091) (l 1122313) (l 1122313)) (l 0xff07d03d81bc0be)) (n4 (n4 (l 565315) (l 1908841) (l 1122313) (l 1122313)) (n4 (l 53332287348761) (l 62126769446953) (l 1122313) (l 1122313)) (l 0x7f82fc16e09f) (l 1122313))) (n4 (n4 (n4 (l 6241787981) (l 0x7802780e001e) (l 1122313) (l 1122313)) (n4 (l 7315628109) (l 3473749) (l 1122313) (l 1122313)) (n4 (l 1237015) (l 86871619387416) (l 1122313) (l 1122313)) (l 7047094343)) (n4 (n4 (l 70926084087873) (l 1677893651) (l 1122313) (l 1122313)) (n4 (l 2751668233) (l 417827) (l 1122313) (l 1122313)) (n4 (l 0xe006e836819809c) (l 6510223437) (l 1122313) (l 1122313)) (l 3219847)) (n4 (n4 (l 0x6082c415a0a9) (l 15033720928) (l 1122313) (l 1122313)) (n4 (l 3424615) (l 99516071190661) (l 1122313) (l 1122313)) (n4 (l 1794253) (l 2064451) (l 1122313) (l 1122313)) (l 0xdc0500274134094)) (n4 (n4 (l 0x7802400e0010) (l 3691323431) (l 1122313) (l 1122313)) (n4 (l 1532077) (l 0x5b826412e087) (l 1122313) (l 1122313)) (l 17114816699) (l 1122313))) (n4 (n4 (n4 (l 0x7002400c0010) (l 0x15403a0170088014) (l 1122313) (l 1122313)) (n4 (l 62128917192781) (l 0x26c03e01c00dc064016) (l 1122313) (l 1122313)) (n4 (l 84122371432583) (l 0xa004c8258128088) (l 1122313) (l 1122313)) (l 0xf107703a01a00b0)) (n4 (n4 (l 3288703013) (l 0x26c03e01b80c804c016) (l 1122313) (l 1122313)) (n4 (l 0x67827c12208f) (l 1204357) (l 1122313) (l 1122313)) (n4 (l 7449747535) (l 10201251864) (l 1122313) (l 1122313)) (l 0x4a00d003801800a4048008)) (n4 (n4 (l 12953452704) (l 11879686309) (l 1122313) (l 1122313)) (n4 (l 0x5c010007103701b00d0030) (l 88521357598865) (l 1122313) (l 1122313)) (n4 (l 0x6082c4152091) (l 12215148598) (l 1122313) (l 1122313)) (l 3408153)) (n4 (l 47832447049751) (l 35737953443865) (l 0x6082fc15e09f) (l 0x1f40de06e036c1a409a)))) (n4 (n4 (n4 (n4 (l 3539297) (l 86321394720901) (l 1122313) (l 1122313)) (n4 (l 0x708284132091) (l 2056439) (l 1122313) (l 1122313)) (n4 (l 12819243183) (l 6510288921) (l 1122313) (l 1122313)) (l 62128917192783)) (n4 (n4 (l 3408193) (l 69826438225983) (l 1122313) (l 1122313)) (n4 (l 0x58010006102f01700a0020) (l 0xda05d0270136092) (l 1122313) (l 1122313)) (n4 (l 0x4600b002000c8058028008) (l 3309867) (l 1122313) (l 1122313)) (l 0x166034018808c026)) (n4 (n4 (l 16846119067) (l 11074117765) (l 1122313) (l 1122313)) (n4 (l 3457287) (l 0x5b02a006c028) (l 1122313) (l 1122313)) (n4 (l 1794243) (l 1368227) (l 1122313) (l 1122313)) (l 0x7883841a2091)) (n4 (n4 (l 0x708304142099) (l 85772107743256) (l 1122313) (l 1122313)) (n4 (l 0x7883041620a9) (l 0x4580ac01e00c005c024006) (l 1122313) (l 1122313)) (l 16107462768) (l 1122313))) (n4 (n4 (n4 (l 98967321215016) (l 1581121) (l 1122313) (l 1122313)) (n4 (l 15906611405) (l 35738356211743) (l 1122313) (l 1122313)) (n4 (l 15033172035) (l 3490145) (l 1122313) (l 1122313)) (l 0x9c04c0254124084)) (n4 (n4 (l 0x50010004101f00f0060020) (l 16980476124) (l 1122313) (l 1122313)) (n4 (l 35738221977645) (l 0xfe06f836819c09e) (l 1122313) (l 1122313)) (n4 (l 99517749035156) (l 13087801408) (l 1122313) (l 1122313)) (l 3490133)) (n4 (n4 (l 0x66827412208d) (l 3178773) (l 1122313) (l 1122313)) (n4 (l 0x70834419a091) (l 0x7802a00e0028) (l 1122313) (l 1122313)) (n4 (l 3359007) (l 0x7482a414e089) (l 1122313) (l 1122313)) (l 12080144436)) (n4 (n4 (l 7583965263) (l 17046986878) (l 1122313) (l 1122313)) (n4 (l 1532079) (l 3473791) (l 1122313) (l 1122313)) (l 3408169) (l 1122313))) (n4 (n4 (n4 (l 1679555) (l 0x7883041620ad) (l 1122313) (l 1122313)) (n4 (l 0x4d00e803c01c00d4064014) (l 1204359) (l 1122313) (l 1122313)) (n4 (l 0x5d827c136093) (l 0x50008203e01e00e0060020) (l 1122313) (l 1122313)) (l 0x7e83841ba0cd)) (n4 (n4 (l 0xea05d02b81580a2) (l 0x7f830417e0af) (l 1122313) (l 1122313)) (n4 (l 0x600260080018) (l 10000343173) (l 1122313) (l 1122313)) (n4 (l 0x15602c015c08c016) (l 35736342732817) (l 1122313) (l 1122313)) (l 704579)) (n4 (n4 (l 35737953542169) (l 0x70837c1b20a1) (l 1122313) (l 1122313)) (n4 (l 0x27004001c80d8050018) (l 13087703092) (l 1122313) (l 1122313)) (n4 (l 0x7f02780fc01e) (l 0x7002700c001c) (l 1122313) (l 1122313)) (l 958515)) (n4 (n4 (l 0x4a00d003801800a404c008) (l 630853) (l 1122313) (l 1122313)) (n4 (l 12148162724) (l 1433773) (l 1122313) (l 1122313)) (l 8523735119) (l 1122313))) (n4 (n4 (n4 (l 1335363) (l 0x58010006102f01700b0050) (l 1122313) (l 1122313)) (n4 (l 69823216705591) (l 0x4780bc03e010007c03400e) (l 1122313) (l 1122313)) (n4 (l 3539315) (l 704547) (l 1122313) (l 1122313)) (l 69825498701915)) (n4 (n4 (l 0x4d00e803801a80c8048014) (l 12885426211) (l 1122313) (l 1122313)) (n4 (l 10939990040) (l 0x7f82fc16e0af) (l 1122313) (l 1122313)) (n4 (l 11208302727) (l 16040452263) (l 1122313) (l 1122313)) (l 0x7802d80e0036)) (n4 (n4 (l 0x29006802c014008c044) (l 3539327) (l 1122313) (l 1122313)) (n4 (l 0x7f02700fc01c) (l 35737953558569) (l 1122313) (l 1122313)) (n4 (l 0xfa05f02ec16409a) (l 92369580261406) (l 1122313) (l 1122313)) (l 33538661785629)) (n4 (l 0x7002780c001e) (l 0x6082c415e0a9) (l 3514795) (l 10469531676))))) (l 1122313) (n4 (n4 (n4 (n4 (n4 (l 95118293049477) (l 3506487) (l 1122313) (l 1122313)) (n4 (l 0x5b82bc1520a7) (l 12886237248) (l 1122313) (l 1122313)) (n4 (l 1597526) (l 0x7882c4152091) (l 1122313) (l 1122313)) (l 0x5b826412e093)) (n4 (n4 (l 1728707) (l 6376005711) (l 1122313) (l 1122313)) (n4 (l 0x6002d8080036) (l 3440925) (l 1122313) (l 1122313)) (n4 (l 1810525) (l 0x5d827c13a09b) (l 1122313) (l 1122313)) (l 5436383241)) (n4 (n4 (l 3556974613) (l 2015448) (l 1122313) (l 1122313)) (n4 (l 15033172003) (l 0xf605f02dc164096) (l 1122313) (l 1122313)) (n4 (l 0x7e83c41da0ad) (l 16107724912) (l 1122313) (l 1122313)) (l 0x4f80fc04001f80e805c01e)) (n4 (n4 (l 0x5b827c132097) (l 3473689) (l 1122313) (l 1122313)) (n4 (l 9664225296) (l 16845856923) (l 1122313) (l 1122313)) (l 3288719399) (l 1122313))) (n4 (n4 (n4 (l 3293515) (l 16912728094) (l 1122313) (l 1122313)) (n4 (l 97318390276241) (l 0x70837c1b609f) (l 1122313) (l 1122313)) (n4 (l 1335331) (l 15906218149) (l 1122313) (l 1122313)) (l 0x2b806002e816809801c)) (n4 (n4 (l 0x1a40b204d0258128093) (l 16175145129) (l 1122313) (l 1122313)) (n4 (l 3288702989) (l 0x5f82dc15e09f) (l 1122313) (l 1122313)) (n4 (l 0x5b024006c010) (l 0x7f02a00fc028) (l 1122313) (l 1122313)) (l 0x5b027806c01e)) (n4 (n4 (l 35737416572945) (l 0x70830414209f) (l 1122313) (l 1122313)) (n4 (l 3391829) (l 0x4d007803801a80c8048014) (l 1122313) (l 1122313)) (n4 (l 3457321) (l 99516339626117) (l 1122313) (l 1122313)) (l 0x7002d80c0036)) (n4 (n4 (l 0x60828413e091) (l 17047715966) (l 1122313) (l 1122313)) (n4 (l 18144022470681) (l 3244315) (l 1122313) (l 1122313)) (l 0x5c010007103701b00d0050) (l 1122313))) (n4 (n4 (n4 (l 70927023743041) (l 1253401) (l 1122313) (l 1122313)) (n4 (l 92369177608216) (l 10603487262) (l 1122313) (l 1122313)) (n4 (l 3277119) (l 0x7f82fc1760b7) (l 1122313) (l 1122313)) (l 1679437)) (n4 (n4 (l 3440961) (l 87420906365063) (l 1122313) (l 1122313)) (n4 (l 0x6082f81600a0) (l 88521223381137) (l 1122313) (l 1122313)) (n4 (l 0x6082fc1760b7) (l 0x1b00a004c8258128088) (l 1122313) (l 1122313)) (l 10200834072)) (n4 (n4 (l 7583965261) (l 1613893) (l 1122313) (l 1122313)) (n4 (l 3375401) (l 11879702695) (l 1122313) (l 1122313)) (n4 (l 1351843) (l 11208417415) (l 1122313) (l 1122313)) (l 35736342749213)) (n4 (n4 (l 0x7803000e0040) (l 10201096216) (l 1122313) (l 1122313)) (n4 (l 0x708304142091) (l 7584161833) (l 1122313) (l 1122313)) (l 12550824091) (l 1122313))) (n4 (n4 (n4 (l 0x15402e0160088014) (l 0x9e04c025c124086) (l 1122313) (l 1122313)) (n4 (l 86321931657349) (l 7449944103) (l 1122313) (l 1122313)) (n4 (l 3473717) (l 16040583343) (l 1122313) (l 1122313)) (l 12148162708)) (n4 (n4 (l 92919001325703) (l 0x58010006102e01600a0020) (l 1122313) (l 1122313)) (n4 (l 0x2fc08003f81e80dc05e) (l 3441009) (l 1122313) (l 1122313)) (n4 (l 3359031) (l 16040452239) (l 1122313) (l 1122313)) (l 87421711769747)) (n4 (n4 (l 13087604776) (l 2751782919) (l 1122313) (l 1122313)) (n4 (l 0xda04f0270136092) (l 3178845) (l 1122313) (l 1122313)) (n4 (l 0x6082c415a091) (l 53330676293661) (l 1122313) (l 1122313)) (l 16040714383)) (n4 (l 3359103) (l 0x70828413a099) (l 29140078370853) (l 0x7003000c0040)))) (n4 (n4 (n4 (n4 (l 6510223377) (l 581699) (l 1122313) (l 1122313)) (n4 (l 3408215) (l 35736342749201) (l 1122313) (l 1122313)) (n4 (l 97318121824393) (l 0x7883041620af) (l 1122313) (l 1122313)) (l 12148048020)) (n4 (n4 (l 3162371) (l 18143888220177) (l 1122313) (l 1122313)) (n4 (l 0xb00548298148088) (l 10604077086) (l 1122313) (l 1122313)) (n4 (l 3195139) (l 35737416605737) (l 1122313) (l 1122313)) (l 4228259887)) (n4 (n4 (l 3440993) (l 0x60027808001e) (l 1122313) (l 1122313)) (n4 (l 98965710602256) (l 3375457) (l 1122313) (l 1122313)) (n4 (l 0x5380dc05e028013c08c00e) (l 92369446043676) (l 1122313) (l 1122313)) (l 0x204042011004800c004)) (n4 (n4 (l 3391797) (l 5839118407) (l 1122313) (l 1122313)) (n4 (l 0x60828413a099) (l 92919001391241) (l 1122313) (l 1122313)) (l 1794255) (l 1122313))) (n4 (n4 (n4 (l 16912678936) (l 3375445) (l 1122313) (l 1122313)) (n4 (l 35738356211759) (l 1368103) (l 1122313) (l 1122313)) (n4 (l 12282405043) (l 18144022437905) (l 1122313) (l 1122313)) (l 12953567392)) (n4 (n4 (l 3227941) (l 62126769446957) (l 1122313) (l 1122313)) (n4 (l 0x2fc07f03d01b80bc03e) (l 0x7f02d00fc034) (l 1122313) (l 1122313)) (n4 (l 1826911) (l 3195179) (l 1122313) (l 1122313)) (l 0x70837c1ba0d9)) (n4 (n4 (l 53332690001951) (l 0xd8050026412c088) (l 1122313) (l 1122313)) (n4 (l 1335431) (l 7047012421) (l 1122313) (l 1122313)) (n4 (l 88521357631633) (l 47832447000599) (l 1122313) (l 1122313)) (l 7584161833)) (n4 (n4 (l 0x4600b0038010006402c014) (l 1482805) (l 1122313) (l 1122313)) (n4 (l 0x25406a01d00b8058022) (l 1941739) (l 1122313) (l 1122313)) (l 69825364451415) (l 1122313))) (n4 (n4 (n4 (l 6375989319) (l 3506497) (l 1122313) (l 1122313)) (n4 (l 1695939) (l 0xf605f02dc1640a6) (l 1122313) (l 1122313)) (n4 (l 3277149) (l 12550840499) (l 1122313) (l 1122313)) (l 3350935)) (n4 (n4 (l 3457353) (l 0x7883bc1da0b1) (l 1122313) (l 1122313)) (n4 (l 1269787) (l 53328528777241) (l 1122313) (l 1122313)) (n4 (l 29139809902597) (l 12214517814) (l 1122313) (l 1122313)) (l 3408225)) (n4 (n4 (l 16980598971) (l 3277083) (l 1122313) (l 1122313)) (n4 (l 16912810024) (l 0x7e83841ba09d) (l 1122313) (l 1122313)) (n4 (l 0x7803800e0060) (l 1946361877) (l 1122313) (l 1122313)) (l 69826572574767)) (n4 (n4 (l 10469687324) (l 62129856716849) (l 1122313) (l 1122313)) (n4 (l 10403094675) (l 6510223439) (l 1122313) (l 1122313)) (l 35736342732825) (l 1122313))) (n4 (n4 (n4 (l 1543626759) (l 0x7802d00e0034) (l 1122313) (l 1122313)) (n4 (l 3473719) (l 0x5800c205e02e01600a0020) (l 1122313) (l 1122313)) (n4 (l 17046683715) (l 12282388627) (l 1122313) (l 1122313)) (l 0xea06d03381980c2)) (n4 (n4 (l 11275165736) (l 0x16603701a00c4026) (l 1122313) (l 1122313)) (n4 (l 11274616867) (l 2056371) (l 1122313) (l 1122313)) (n4 (l 15033983072) (l 3359063) (l 1122313) (l 1122313)) (l 4765294601)) (n4 (n4 (l 0x5c010007103601a00a0030) (l 69825498701855) (l 1122313) (l 1122313)) (n4 (l 16912924726) (l 7449485359) (l 1122313) (l 1122313)) (n4 (l 0x4d00e803c01c00d4064024) (l 35738356260897) (l 1122313) (l 1122313)) (l 11879686285)) (n4 (l 3691405331) (l 3691421747) (l 811075) (l 11275624488)))) (n4 (n4 (n4 (n4 (l 1450033) (l 0x4a00d003801800a404c024) (l 1122313) (l 1122313)) (n4 (l 3490073) (l 1417261) (l 1122313) (l 1122313)) (n4 (l 3408231) (l 3547567) (l 1122313) (l 1122313)) (l 5973401625)) (n4 (n4 (l 3244331) (l 0x7883b41d20b1) (l 1122313) (l 1122313)) (n4 (l 4094009381) (l 3473761) (l 1122313) (l 1122313)) (n4 (l 84122371432581) (l 0xf605b82c814c096) (l 1122313) (l 1122313)) (l 0x1880a404a0230110085)) (n4 (n4 (l 14832853147) (l 3326235) (l 1122313) (l 1122313)) (n4 (l 3522871) (l 11274838056) (l 1122313) (l 1122313)) (n4 (l 0xff07d03b81bc0be) (l 0x26c03e01c00dc064026) (l 1122313) (l 1122313)) (l 0x5f82ec16e09f)) (n4 (n4 (l 7449862223) (l 0xc2051024810c084) (l 1122313) (l 1122313)) (n4 (l 10134659219) (l 13087719478) (l 1122313) (l 1122313)) (l 3522869) (l 1122313))) (n4 (n4 (n4 (l 53332690034775) (l 53328528793625) (l 1122313) (l 1122313)) (n4 (l 1007715) (l 69823350956063) (l 1122313) (l 1122313)) (n4 (l 0x7f82fc17609f) (l 17047576702) (l 1122313) (l 1122313)) (l 0x1a00a00488238118088)) (n4 (n4 (l 3522857) (l 3260747) (l 1122313) (l 1122313)) (n4 (l 1843297) (l 0x7802600e0018) (l 1122313) (l 1122313)) (n4 (l 0x5c010007103701a00a0030) (l 3457383) (l 1122313) (l 1122313)) (l 0x7802700e001c)) (n4 (n4 (l 0x7f830417e0b7) (l 7046995977) (l 1122313) (l 1122313)) (n4 (l 12885450816) (l 3457393) (l 1122313) (l 1122313)) (n4 (l 3959857203) (l 0x45806c01e00c005c024006) (l 1122313) (l 1122313)) (l 0xff07b03b81bc0be)) (n4 (n4 (l 0x5b02d006c034) (l 811059) (l 1122313) (l 1122313)) (n4 (l 0xe106e03601a00a0) (l 0xb604f025c124086) (l 1122313) (l 1122313)) (l 0x2fc08003f81e80bc03e) (l 1122313))) (n4 (n4 (n4 (l 92368640737296) (l 16040468655) (l 1122313) (l 1122313)) (n4 (l 6510321755) (l 12080930868) (l 1122313) (l 1122313)) (n4 (l 3391859) (l 0xe006f836819c09e) (l 1122313) (l 1122313)) (l 5436448785)) (n4 (n4 (l 0x6082fc16e09f) (l 12953567408) (l 1122313) (l 1122313)) (n4 (l 2089207) (l 3227907) (l 1122313) (l 1122313)) (n4 (l 30238247673875) (l 1318945) (l 1122313) (l 1122313)) (l 6376104027)) (n4 (n4 (l 16980590812) (l 0xb605702a014e0a2) (l 1122313) (l 1122313)) (n4 (l 2064619) (l 12080021539) (l 1122313) (l 1122313)) (n4 (l 3359055) (l 53332690034719) (l 1122313) (l 1122313)) (l 3408201)) (n4 (n4 (l 30239724216359) (l 31339638497305) (l 1122313) (l 1122313)) (n4 (l 86321931657363) (l 0x2fc08003f81b80bc03e) (l 1122313) (l 1122313)) (l 47830836387863) (l 1122313))) (n4 (n4 (n4 (l 1712209) (l 2064470) (l 1122313) (l 1122313)) (n4 (l 3424599) (l 0x23405a01d0070036012) (l 1122313) (l 1122313)) (n4 (l 31339772813337) (l 0x6c8284132095) (l 1122313) (l 1122313)) (l 3375413)) (n4 (n4 (l 3556941829) (l 0xdc050027412808c) (l 1122313) (l 1122313)) (n4 (l 0x608284132091) (l 3154452519) (l 1122313) (l 1122313)) (n4 (l 3408241) (l 1564735) (l 1122313) (l 1122313)) (l 0xd80500264128088)) (n4 (n4 (l 0xda05d0278136092) (l 3557007381) (l 1122313) (l 1122313)) (n4 (l 5839118407) (l 0xae054029c144086) (l 1122313) (l 1122313)) (n4 (l 6241755205) (l 1351717) (l 1122313) (l 1122313)) (l 0x7f83c41de0af)) (n4 (l 7449468967) (l 35738221977629) (l 4228358203) (l 2751537159)))) (n4 (n4 (n4 (n4 (l 1597575) (l 69826572574799) (l 1122313) (l 1122313)) (n4 (l 0xe106f03601a00a0) (l 0x60027008001c) (l 1122313) (l 1122313)) (n4 (l 7047012391) (l 17046683734) (l 1122313) (l 1122313)) (l 0x7e83841ba0db)) (n4 (n4 (l 53328528793629) (l 0x58010006102f01700b0020) (l 1122313) (l 1122313)) (n4 (l 53332690051105) (l 12214362166) (l 1122313) (l 1122313)) (n4 (l 794713) (l 16912711708) (l 1122313) (l 1122313)) (l 11274993704)) (n4 (n4 (l 1925206) (l 0x1fc0c005f82e815c09e) (l 1122313) (l 1122313)) (n4 (l 15771959336) (l 1335382) (l 1122313) (l 1122313)) (n4 (l 16107044950) (l 34638307581975) (l 1122313) (l 1122313)) (l 3293467)) (n4 (n4 (l 16980599003) (l 0x7f837c19e09f) (l 1122313) (l 1122313)) (n4 (l 10469859356) (l 0x7f83841be09f) (l 1122313) (l 1122313)) (l 96217938927759) (l 1122313))) (n4 (n4 (n4 (l 0x60828413e099) (l 0x17203d01d00c4032) (l 1122313) (l 1122313)) (n4 (l 0x70837419a09d) (l 0x29406a02d0138098042) (l 1122313) (l 1122313)) (n4 (l 0x4780bc03e010007c034016) (l 47832446984199) (l 1122313) (l 1122313)) (l 0x7882c415e0a9)) (n4 (n4 (l 319523) (l 1597507) (l 1122313) (l 1122313)) (n4 (l 0x6f828413e097) (l 62125695639569) (l 1122313) (l 1122313)) (n4 (l 3473751) (l 0x2ac05e02c015c08c016) (l 1122313) (l 1122313)) (l 0x26c03e01c00dc04c016)) (n4 (n4 (l 893035) (l 12885606464) (l 1122313) (l 1122313)) (n4 (l 16107044971) (l 3556941843) (l 1122313) (l 1122313)) (n4 (l 3522841) (l 0x6c8284132089) (l 1122313) (l 1122313)) (l 0x6082c415e091)) (n4 (n4 (l 6241689621) (l 7315267629) (l 1122313) (l 1122313)) (n4 (l 0x15403a0160088014) (l 0x5b027006c01c) (l 1122313) (l 1122313)) (l 29139004497941) (l 1122313))) (n4 (n4 (n4 (l 3252619) (l 0xff07d03d81dc0de) (l 1122313) (l 1122313)) (n4 (l 35736342749209) (l 2064579) (l 1122313) (l 1122313)) (n4 (l 5839052807) (l 2483101701) (l 1122313) (l 1122313)) (l 87421443301523)) (n4 (n4 (l 3211577) (l 30238650343447) (l 1122313) (l 1122313)) (n4 (l 17046683683) (l 0x29006802c0118088008) (l 1122313) (l 1122313)) (n4 (l 0x2fc08003f81e80dc03e) (l 5302181903) (l 1122313) (l 1122313)) (l 0x4700b803c0100074034014)) (n4 (n4 (l 16980590828) (l 0x7083741b20a1) (l 1122313) (l 1122313)) (n4 (l 1957999) (l 0x70830414209d) (l 1122313) (l 1122313)) (n4 (l 0x4600b003800c8058028008) (l 12550856883) (l 1122313) (l 1122313)) (l 0x1740b605a02cc144092)) (n4 (n4 (l 3424585) (l 3539287) (l 1122313) (l 1122313)) (n4 (l 0x7883bc1da0e9) (l 0x70828413e09d) (l 1122313) (l 1122313)) (l 31339772813353) (l 1122313))) (n4 (n4 (n4 (l 86871887822876) (l 97318524493969) (l 1122313) (l 1122313)) (n4 (l 0x16603701a00c4046) (l 0x58010006102f01600a0020) (l 1122313) (l 1122313)) (n4 (l 3490135) (l 811043) (l 1122313) (l 1122313)) (l 7047094341)) (n4 (n4 (l 0x5300d805c028013408800c) (l 7584096337) (l 1122313) (l 1122313)) (n4 (l 69825364418639) (l 2056427) (l 1122313) (l 1122313)) (n4 (l 1106053) (l 0x27804001e80e805801c) (l 1122313) (l 1122313)) (l 16913268832)) (n4 (n4 (l 1777753) (l 3359091) (l 1122313) (l 1122313)) (n4 (l 1543577607) (l 3539313) (l 1122313) (l 1122313)) (n4 (l 0x7e83741b609d) (l 7449894951) (l 1122313) (l 1122313)) (l 0x4600b00380100064028008)) (n4 (l 0x4d00e803c01c00d4048014) (l 0x5c00e206e03601a00a0030) (l 0xe805802a4148088) (l 0x6f828413e09b))))) (l 1122313))
set_option maxRecDepth 524288 in
private def pShared : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4e10c892d1a022c24009483b91221832419c92d15b23402415c4511929208e1a485dd155918ee31d85088ee71dcc192481b949232d2409c62d02e2216409146fb8df60d42405c8111999200e0f882910fa51fee0b88aed0712057401647f389b21f6c33147eb83e21c6c62847e3846a09f2239c17110b2303423980d88fb711f44da85f90c221a623d1cca919da20c425686a902c2332453487a28fa712f437440eb928203ac3e5cb510dea318425c47c3912219923ddc2d90f67024448247ab902212c4069813b09b11e8e08a8a988f372e4425a479392520d0c5828ae116e91e2e4148ae48f07016c56e477b8bb22644131477390c210523b5cd1909d625523b1c4510baa078a3adc73b16911d4e514874b831613620f1c1e312191d0e5ce87308e7717e430847339a3213ac0c48b748e57158409d8b308e4718ec676471393aa0d84389893c8af710b42bd85028e2709a468c8905023a1c4c0158ae1098a03642818c2512e205c44ae88b910e91c4e2168d4514021c4c38dc9250c591c4e4228865072a1992385c41b11611c0e2b083c305591bee41484288497092c25a46f397920b92375c59d1ad11b8e26c85d50d4a249436dc62d02e2048c369c38902ba2bb44b883d88d9718b40b8856500751b0e6a68bbc8d770924359c811052232f2355c241065a2192351c27d046a0ab234dc6150bb51a4e168872d03b2174c3be468b985207c43314683830a2c1233dc291146a16d2339c19304b1192e602864a8cd72dc46b4466391e2114c26c465b82b621e223dc47b0ad9194e169846a8c972e346b4464389ca18ee65483448c671b94364891c8c5725d42748cb109c5188e0e988e48c371b9405246138d3a2a44652460b8baa1a920a5c14b0649180e4208ac089272a4424984128bf720a411845f38be614a406085308be70a141f88b188bd72cc42d981ac89372bf424d45e3894613622edcd2d0126028c26c45d3930a172e524852489e7218427945c39312023438645bb8ad209822d9c1ab0ee116ae48885b48b47106c1de459b9a521d72265c1050995164e52480cc8b17237461480828b0713a408280f88af721243324573831a21843b8456b91ca05b42b1ca950ab7292459a45538c4228f22a5c2d115b9150e4da8d148a7702541d6453391fa05e21f9c3f3075914ae60a85948a47041423a83ed01f1146e60a83148a270764285cc150169140e21683d889f72d144a444f3864a2cc2275cae1168a2352271cb3109b704ec2094233995208ca269c05d15aa1c32265cd4d1351130e5c48a7c89770da40b844b3982a14f2255c5f91691128e2298c408937174406c449382b62272245c8fd11c9120e12c847b83b60a220e1c1c3113911ce262862c876713241d9446b89d232c44ba8b3088c70644215445b9aba0362229c805089717e423e44438982072c43c443b8c9a2722219c1630b6910ae158842387da345220dc32510c21d52209ca911061102e21684b888070fb42b643fb90520c021f9c70d012a017456a43eb908221721f1c3e107b704341e9c82903b907ce1d48a3507910ece54883b3122207cc1e5c831078710a41ddc82904e90ece0c88a911a2a20141d5c5f908fa20c21d1c301105203121cdc1911a290e4e40c834087170e340b84383885a19921bdcb1d080a03ac6b04373943205521b5cb4d02a9092e12581e486c725045ce821c86b70b54482435399320eb21a5c2c119290d0e200892919290cee32485b4866732a4284432b8be21604191c38901b10c6e46488b886270f9424081f886170f941c687e4860702a40cc893c85f72d840cc874085e713a416142eb8bf21ae2171c2d300c107ee0fd81e485b7311406c42d383662392165c4e907da0ac4161c3bd057703e4159c6b90bf21c22155c86103190a8e4b880d88537053406c4293875a1934510428b890a0552141c03d06520b1213dccdd106109ce134890484d70cc464a4263875a28f464c83910049096e1348c0084a71424125cca91721090e16a8c1c847707f43ac8b248467139468a422b873205c2111c2d51101086e0a880d884272da4332420b80d61c82101c3811a6907ee654872083e706442da41eb908205720f1cb1103460a120edc14b0319074e42681cb8bf230e20e1c15b106106ee536815b82b633b20d9c6cd0357218419241a3858216c4582419b8b62006a0c9c06b0ce9062e65a8a490979060e11080d882f732a44be883c82e704ec1de416b94fa058e0f2815b99522c320a9c199007a07e20a5c8610131050e0408829150904ee6768133995220b2095c84102a9048e2c085f101b1046e4a0892c82271bf428089251049032e00880cb1559042e0f88291020702ec2b040fb896203ce0f884d881d71974164899481c732a40f240db96122d444ca40d389622cc2065c8410191030e0f883ed14e102ee13a847d105217e421488050b6a02ce4888a7081571584051c05301d1026e0228bc909b9024e69686150359022e1d6804103aa3452041c10500f70fb40d68a7100e703a4035cca909c9018e408896913a232f425e847d149217e465a88050d3226d4620405b8202014e6548cec80970fb42748043820a096201dcc9111b20362019cd250e921832015c42d1609008e11888290219006e4748b6903d1004e23884951329002e4c682111061000e40880091061) (ReplayFast.packedGroup 6 0x3a6c6588269145600e423581ab0d9a348c2568ba30c2528ae1c184a90055348e43c8a6d121233546fd8ca49d3704d4652890901aa35e44b6817d11fa027453e86cd03561fb431484c508d600e41c18c7511053a4e0be88450fda03b4176831d1d26121474d8cf501aa18a426281351af20364652896d142a242443c8b0d01c62f543a6835901ba348c5154e9b871a18b2749c38d0c5a0e343f6831d0c523a2e5c9817097a720440018bd304f93a0e6808d210de939ee25a856311c939ce51a896d1cd72f245ea4e6388e22dc4164892c9cb706845c4856a9ca735e40f8812d0ac2083425e81ab0ab611ac686834d120a0d6c460838b1432057465289b1002a232444a8b391212240a725c5c9056214c43f6831d007a0d6c652834d120a28641958d0d102218aa195c4bb0c5a0cac0ae4e4380a6000a71dc4950de938ce30188d5119a07aa715c8110385388e44e8e1b82b61582709c09106b523ae40888ea9c1713045ea4e0381220dcc4824dfb826a18b26f9ca1114b216a26f5c2c10c05378e096869c9bb720340d881789ba70d4c29d8a0b17660e846204dcb845a330468a4dc391ba3582465c96d146a232a6ddc2691b6720244824dab856a2022629cc5303d5368e63289ca9b3703443704d9396e619926c5cba102e1360e3668a6c9af71df40118a7c9ae7340c01d4d6b90b2303406c4d6383920e0a6adc97917a934ce6998b0c98e730d458d8c72846708cc1a24d538b4201cc35e4d4b93a205a26a1c9850b2622c269dc63b03b1232e46583c89a67038c5ea4d2b84c634c4691c5410b69346e1f188e487470f241d181d89a27047458d8b2316562bca685c6c1191a0d4a681c50503d533ee2a084dc98b71d8462d4cf385a20f82675c8c90191338e2c484a105c9336e1848cd395da0552665c55311a2134a661c2d102d132ee4da8698995716c45d14c638d1a16146318caa996706c41304cab8d1a2db426e4ca38bea1c1451984449937262c21e4bb38bd22eca649c0010b69322e13888e499072f2413e4c7b890a2cc2639cc3516462cac5714c6b8cc23102631c9111a29316e5918b2b16362b4a629c23902a9312e614896d17a9310e4e8869898772274619c4f30d992f2e12a8bca985730ac06a81350ab130ae1a483290d49308e46481ea9837121418d4c1384aa302e33c889c980713545fdc1ed14e12fce12a86791776058c44e4beb84aa294a5f1c0bd040220525edc13d09420dc25e9c35d095a21725e5cd5511392f0e30c827114a52eee33c833a976713542694bab8aca1cf406c4ba390821cc25cdcaf512ca0fca5c9c8b902aa0e2414d4b8b83560ef25c1c77d16f716cc0324b7390920f625b5c0d11482122e60c848a96c7121414c485b82e218b439e856510b519ce51c82b107da19cc0614b5b885a1d2425c4b53979221b25a5c51b14e12d0e51c81f114e12cee11d8259099a2cce410853507e518ae348862a962729545894b0b92a22c2a581c2f916052bee6b88afa95e72c745794aeb8b322baa571c9b915c52b6e2448ada95a728145694acb8fda2b2a559c07915652aae2128aaa8b3704242cd4b2b803a19b2591c4610cd92c6e434866c96272d644ca4b0b89da2652581ca8913292bee5ca899495e710144ca4aeb9a0a2652571c59113292b6e52e899495a732e44ca4acb82ca2652561c51913292aee02c8994956722f44ca4aab8c122652551c24d13292a6e326891494970e445254a0b8722282a549c3910e39290e6248a42946731245194a1b9892286a545c05d015928ae3688a2a94271b445094a3b931228ea541c5f90429288e5248a2294d721845354a5b90c2296a531cca914c529ee654853894e711e441e4a6b88aa20f2531c5550a19296e11480fc94a70a8451e4a4b804a28f2521c8b5147928ee5948a3c94672a841d64a2b995a0eb2511c3190bc1286e640870c942712343864a0b8e521c32475cc0911d51dee250877a94073024495427b85fa09ea041c47501051e4e20087929087069442147639a5a1d8a2c5c4750b15138e34884e28d0709a434149fb8d22104a291c4e90a45012e23a804a93e702f44b042a38a8a0a8a4f5c2691101166e2e2859a93c709a401549db9a322dd24e9c0850821272e0248c889387145450c8734911718b4332888b15da2eb40ae49bb8936036421a8730936720940f8836c8307060c4d5c7350e621dd424d49a391660a124cdc2b505f61d044c9c01502e1262e60a8d4893072044418497b895a1aa24b9c54502120f624b5c82906a1258e258856092b722a40aa495390222f2451486fb8df62f524a5cd451499250e2f982d8927709a4461857b0cca05c45ae863914b22dd2499c209157a1b82495cbc910221d4a491c135058200aa489c2c11225246e48c88f492270b6c015490b982a2b22481cbc906e123ee2d18adc91e72bc427e8bb491d72c845e484b50f160f82471ca19029a236e46180d891a701145e480b9119707ec5ea48c3885a00ac5708c94917733e452642db95f20b6a459c015115706640b848a390221fca44dc09104e513ee31484fb1499224e67a862c887710ec386488b82e219943068c4d0547106415148838a0605c44b8887b81b221ce57e8bad02ba0d52435c2c1026a2932431cc850af1216e26280d890a70554425caed0cc9210e31681710aca048a3c5c78b03b9)) (q (ReplayFast.packedGroup 6 0x1d400688fd06ba0e141548c050ce1450e00485ed036220340799143082604a44e2846d05aa19ac7f9817902022f4e1998bd310823542335c0e500ea003447e838505523014462866aa24700240d8880d12d22dec30884ab089605e456e800301e6450c2098075001a23f445084ad02522714236838505520b544628b710c6a35a4891876d0305450e40683b11fa540ce28d839a9b470b5442e8da30e61414e2428115169a1964659836515321fe4595882d026229a44ba893100a61eac8158451138a414c0b050db8362436c819820d097a06ac40d9003077a2dec4e28975162a1fe407283e50de940ce258880d106240ac07d84ad138a40cc09450db8e7213a41f681b10392436a801c1b1200544ee1f286a88a6706c4406849d0a65434e61490d2a267203469686e8a20717b440686d91a5a09245e48f53220544ae04888c0a2472e145348730a0c72984831509b824a0f220c1ca6100f2060a5bdc9691885246e5b88b8d18e1326e454884108da199439c83ed19361b9409486d903e20a44374820d09d229aa869c3ed11ba402e23a8a7099370f3469488a91082326c19a86890ff21b643328739108211b4805843921f6271430a90d2a0172034332862b0e71326e2368d29079a442c0c88c9b0872132480586e512361fe2805c46d0252402c36c4c9b8db206441e68d2922160b3448d87f90dca2d3409481f10522402c64d804519aa283412e82a9070a271438c80910769246e885891b0bda0fb41fa84e912ea05ec33a8258a227444c0aa8485169a2dec3fc511394c20c8c58d9113059a10e4841909b02521b940a1c4d102a9052e21c8b4d0ff2052c332873907da0fd4274897504b2050c36e511b9a9a1a6a0a5ccd50e8a336409483851262052a841c3a91aca420a889ccf5032228e4236812905aa2674398510b8562246a191c1550472057280dc15502ba406c1915103901a1362191c239064602840f0892509a10c8e53080790c5a05c420c8322a1f702440cc8d00a03708e469483cd14d2116436481290ff2134480d89c5033218b280dcd4d074a406c23a891b8cca1ce280dc80d203543ae11c871b09a1052e554821ca1a70fb40d884e9020a434c835c82d0779424e0aa814d02ea0da425d862d08322e4a7f1caed0b36055469280a11fc543ce21c90f30ff22a641b29093170a11b40aa8659164641ac66a8941138a14a46a6901aa0d712145bd8931032208748358aa905520e140228cd902952dee0d8817d01221b644e28d2d0a5217346a68b7aa1e706c45308b4d025622e40aa846d029a06440ba8bdd21e6271429490eb02fa1b64696902b13ba083428d81ab14e21d641f683bd0e72072448d8308a1d743ac35450f3812240cc875c3b51262238459150e3953a13a41f685ed101a0554454884108da29ac10689fb0db1436e1de882d02aa434e2f688a902f5432e26490aba15611b280dc69b0db142ae85582d5036213a4482817d04c2406c52850a399aa0ea452089a1025227141c28265092a430c8518cc4a18706c4406817d04c21b64416805313f542ee34886d8a1670cd43fc90931962359423681910992052e0a590ab9b261ce20a5c1b1056225d41fa84e910e2052c14450a395621bd284dc1f1025a326a849c84105aa298403c8a9906ca0f441dc89bb18a626745915083a10604a25a5cb4b13b9422e420836a9fc73f8c30650638502418a621c5ed101a310a841c6e50ff141ee1cc838aa0e725d412c506b94c22c04831c32120b72c6c5918ab29937203464d86e8a01707c4406900aa0a70f944a083649937326c4ee40f3901a03ca825c8dd0251410e1598258a0771a4454884c91962359444e50338122408a815c80d0c2a3f4a811c9410d51406e44090139036164c2f681b1101a26c40bc88fd055222946218b14a0170a4405d86e8a007041427483bc9ff7045408c81551aa13fce4d888809fd714a452081ac96f72dec0d64fe382e218b453482a29fb713841c24fd39a5a13627e5c0bd15a234527e1c6d516613eee09586ad07d53ece1e2885a9f5735e407482911d753e8e1228cd5078a2d7402a8d0d09c2353424c4f9b97b20f443698981124a05c27c9c05309b13e2e27088ea9f0710b46c98f3b07053dee256869d025a35e41948ba306993bce6bc85b11e16276c52649c385b6270c3988ef309353dce16a8ba29ed720d46bc8ae9108601527b1c18b0d313d6e7698a7c9ea7062c13e427b90122302531c053103a0dd413d8a629e972274586805300061a727a1cd2d0ac110ce219889c9e772c1452683951a8a2b2a799c40904893cae6b98e329e471fb418e860311aa21541c48bab0d613c4e29882b5026a0b041a686031bf62e8c6888e331e26006c78dccf913953c4e15e8c550c6204aa70dce1b14f93c2e21682691296278a781c24502b200e441c83830be53bee2b0869c9de7319445d4eeb84ca12546384ee3875204b453e4e0b80062f242258e0a9db72bb44208ecb194a28d40c88d790d062c62769ce4316193b2e4548841194a13242da84290776000a221c31d0fda2e4c24280d91ad60e2459c81eb02ba32944548909088616d2761c34d090a05545768cb10f86343275dc05312c5362e00688fd00aa2ce417a8d8a9d67172434e81f109d23aae65889750e553a8e2e4869d025a35e4691c03d14570ca43164e9b9a1a) (ReplayFast.packedGroup 6 0x2c1464a84c50c52346406c48e390e6238aae5c8910705570e0da808900222d84ad18aacab770ef426c86ed0ab956ce1b48b5d03f1290e521844d0c4956ae5048bc0ab472e74655559b832a221425a509b9342426a30dcc6d0c35564e0de868510f153ae54094eaab172f243799583846a23b2abdcb4d11711f8e3f1809aaae701440b641fb83f62f02ab5c8112ab5558e3c58cf2aab70f2c37955539c862e42aa5c25326f5550e47e8009152221e2a9dc9d11a5a4c8a05dca9101761582a99c33326f554ae27c840d13b5548e5b483d8876727445bc83b2aa37146c1998cbb99763452a89c3d50cba246aa85c45d187a13620edc1db1781540e0c2801aa9f72a4405d8cbca9e72c2432e8d00a9d7099463854e3902205e2a6dc18b0005534e4da937aa99712cc2ae54c393a2108aa5dc92d072a1bd2a59c1f10fe552ae1f684751a5a29c2839c4e907ea41ca22dc20508b5528e10880350aa5526e12e85d50155524e30a85608b170e942c5548b95da0322a41c7110ffa23d2a3dc6311a222c0aa39cbcd06ea05e2a35c9c116362c8c5958b0aa8c7518c02284c90a99518e60880d11001516e69680aaa8a723f425a544b91fa092aa21c9eb11020b541a4543ba6d61b82a19c00d041150ae15884c1039650ac3488ccca85725b444e8a7d090a23f437c88a526960db2a11c10502214f6e4f58110a7f729d49fd8a7b161a29f403a93da94b7290c99989bd054a4f4c66889d914b61b32a0dca7b161a227453e84f12665504e001851ca8172e941c08a750a9210f2a01ca7527f710f40368a78a29705648a581db0ad94fce61083a90bb24ccc61d53e3946a13244b68bd5075219d438482ab00a6072c04c80b9093a4f8a9f5d33305314f8e00a835d14fa01d44e680030a3a4f6e4528670a29728d48a553d394fa014444e53cb8baa09742d053c38c9216b4172424b84962f529ddca711a2a00c45cc53b386521d0a971d2e30d514eae9d58d61152215629d5c96d025a307271dcb511c754e8e2e1893918d14e6e03481ed18814e4e40884d8a717296427e8a10a70734b42ae537b902209f22a1c54311d94dce69687aa815702ac0d64cab858232aa9b5c8a513d54d8e69682d1102215740518fd2a6b706742be8154a6a72d3450e534b82aa2864440534393a23102385c70b04c14cee1198814a66709542b48a5297d705e456e8cd1179a1fd49198beb04c14cae264932a94c706e45314e0b9522382a98dc4c926354cae5488e1a94c70bf45314e0b9212382a991c4b114054c6e1d488ca971713a45c5521388ea484a989c84118a54c2e0228e72a43704f490d530384321c6410e52fb802a0e2a979c8a102d14bae3248a6aa5c710841da46eb90fa1baa96dc9eb12014b4e440925311814b2e44088c114320b5416e8091060a2044345862b148a1fa401e832a991715a4645528b96aa2b4405e847525154b0e446877c8df71bec47652bba4b623c236dc1c1084a00f436d52b391f24aae01e862ca54726c4136881b24f54a6e176820115a202f40608d2d188209b42e58cc2a5270c1444082d505ba4a4c63c44a389461582949c969102249ec308844b13f54a2e6968c40a50726c493dcc7d017a204434c527393c63c2c1ca857b155549ae134926382fa241292dc8050896258a929c17d15a202f416a924305ba0c141cd881101222014362924b88963f4a921c0bd05aa0b7440883b2a47733943b289ca9e87014c7a14deb85b637aa581cc3116462cac58d8b02a4672cf407a843aa4571d64538522384fa1a640fa89f28917242424544c39212130a90dc2510daa294a10dc3f90435484e0828092a41712c443a52038bda203464151fb890a33aa8f9c8a5110147ae21c8a9d1182229458a8b7b0c22112c1ad86d908da478e548800281772a440c884c90175476e0b58bd49ab7146c6ad51d3976212d28e5c1011812376a8e1c333236622025e9c4bd11fa1b6400484131bb611b408082d517a546ee2998438a36717b440682d508da302464151a385020aa403a91a3120946ae58a89051182229415491a385aa11b45e486d90bda2034604827d0c2212ac2588ddaa0b712b421086d920b63384512846d025207c4614919b8dd2277428d910393a21af2831c61d20b6418c55482a9070a1cb455e8b7b0a2234ea8a9ca9d01921fc4464905b20c62aa415483850e5a2af45e48b7b04a60ff2079c2a91182229458a8b7b0c22206c225835b0db211b4401812901e608741da8a2522a503ce0798941049227128bdca9d0bda20348bd8bc904fa184422586d9220627148cd821d076a12b431886e920b607c44988128a33708640cc8385066a06845908045096945ce8b988c0a32706445385173866617b440689b1120a0b54641846ca3170304460835b162a26c423688a522060aa28adc4850c2a32ca8c1d16b138a15441e0918322b60ed28c1c4ad23060cd48c5846d173a1b640948a3922e5462e256819122e61b628c1c92506b62ae28bdc35b08d945ce8998d2d169545ae8ad916306b615441e083b512822ae28b1c2e122b719646a85043a0860ef28a9d15320b6456c10e505b94c2416a8adc4ad101a24c436c812903e21ba28a9cb0120c70c845309062a0b72cac82d40f3901a3f4c07989c5128204a2831cb2b20c5452e12e828883070fb4535466b8bda06c4406817904fa))) (q (q (ReplayFast.packedGroup 6 0x4bee4ba81c92f5643ec4508d5925f60762d45c4e9166212140b8862d02aa106450c9683120a254404882f8ac5717740358053066658ac418598b987a662ad41ccf503b2190ca615a7b9b761c92bcdc9252f3605c2d39c80906b609cc1a45a6b90224dcc14e869ab4c70da425d979baf3618b2d2dcca134b61f94b058e02b4b7696c4a887b314320daad2dc38b073215c400a88112556694c10d81f900e215340a680fb16422f240ae84bd1192156c1fe5a5396ba0dac0b8814d0435692eb25862cb48720241ad982b0d0264cc55a575b9a825d6ad1dcdbb022166ae16a8ba319ea52ac0a088050356112c1de8b311f8666ac7e95a33a1165c8ad15c159020a526ac89c5d53225480e3b99202b447670ccd95a1ba6d60aa2bf9c3bd0b9a5fcac7dc9dd041a112c324851b098229ac1568d7d08c51baec558ab4ae57000c25e8593041a06ac40897bb04c205e4450848500ea0034b9586eb0949556e5e488112ab663ec41852eb89d22044c31883113ba083425e844b0a3606ac2c9881b0982118c13081790d4601446be92eb1485684e4ba81c906265eac6808a8101ca0244585854d1ab207e437291f308022da40525a0b9a025eac1be8091171a01c40d088eab407024410e59fb905a04040bc8261028a290acf9d50b187a277428d9192b377294c32299bb2e262ad44cc8c51169a2f74bd98b03033a0552cddc975039213a418997ab1a02228454080e5171a024458580711ab207e432a99bb2ee567ae08299e333b6464cc958804b3c74dacc358ab4b3b71c94c3d8110b3a72e240d085631342130ace5cab50df21ad442881850902246c63881d11142204400683e0b38734b4b0159bb890a1c2a909c2b9009515ce1f681590b9a41cc2b99212b36734b41f68159020a516ca498b4b1ada2774295804ab3570134bf959a38522526accdc3f92d05580e15885ad0322580a955c03d2555664e53a872114f629e272dc0d11cb5464e1f682b12325662e1d0998388ba178a5a5cb4b0ac165ee112887d10f5580e1f684e914e2050440282ab0356112c83983bd1662580c26c5973877a5fcc598478b94a60984128805102f21e2c2d2596b828a294a229c1f108a5658e4d081a10791114e0968b4308a61582cadc5ad0c9255aaca9cc5d15b9652e0908da2b2870db4a559923242564ee37e99330dc20e64408862b07163272c99c909320564ae2259392b24733d466a862cadc75b8c316591b81f6114c5a1591384ba06b2c59cd2d020a13a4c59590b882a4dea821c4e92085640e5e48a912ad6204400198fb846a3d4a32dc8fd0cb6000ac79d33304c1346e35a81d1090200344d08d1b18e153ae24094eab1d7016c0bc58e387da0ac423598db856641cac69d333294651cc02d8560b19713a44ba903ab187268472d4d1b9142346ac5dcbc927264c8c25e8a2d1036006c9bd8cf5046a0f0ac59c04b2b7719d4384805315060bacadd54d3a726277425e851b1036534c53858ab901260aac49d8931209628e16a91f2b1375f6c608589385aa2692c11c0d10992608ca21588b8b820114a31988391360d22c3dc6f930e70244c15586ba6d609a43d9854cb0c7263417e85d9106212f4225881b09821a8ac2dc82d00a6056a6a1cd430b41614e5a9937ab097298c0809472b08720443c19392b07711741d087f29097212c1b554cba99627721e1d3930786026a0adc8111fa5550eaa1815b082560ce11189a4b05722944605823914a1be2c0dc141100a06ac541844b2b755ece49897b2b02704b41d48e22b0173d8c7e95803877a16cc04957fb897a206c9bd4c33872a13f45e88638a07740ec6588c32afe715d452157eb80fa353462857e39962359471557db90120d6abe9c3791a9a1a022b1c56309695f2e2a2840b14a95f0e1c696a2af7720443c18830af670c8433457ab839225d41898c70af47289449896c2aef718a4bbd52aba55605c4bcdc1512c955e4e07282c918e15e2e2a28502af070fa4529577b898a21eab69d6932da55dce3728750aed71754ae1574b88a210b4ba557638d860442badc57d18b55d4e5d186031a223152ba5c9230ec55d0e552871510f55cee1a68b192b4635e2b99c63d005221eab0dc81911e90c4e189961b1ab15caeb9588f50ea23214372887b000a2beab95c24111122beab91c4cb133225d4010571b956a0414436571381c204145b0570b81e22f02b6dd6732d265b6ab81c8190d295bee62881050111508ea1181b4ade71564615871aadd70b040c285b103462bb439842fb85f625d4b5d56c3ad365a4cb6156e3ab663564492807cadb75a6c56d56d3ace65a6c57d56cb976205b2b61d67316255aee1c681991ab1054e0a980e1124a3142b59c65d15b5086e439821a9bd721cc6f556ab90e63ecab51c87308e535ae4398d6aad3721cc58d569390e62caab45c87317555a0e4398b92acf721cc365567390e62c8ab35c8731375598e4398842acb721cc16d565390e6204ab25c8730245590e439803a97f701a45fd563b93a228a2b19cba90fea2b72b15c9d12986226451456238bca1de411d5573858204d45d1559bab361b5452182512ae5586e4a0807cac2712445a6839cac174d4c3f256038aea18945b28375147557ee0c88d1d19fa052440a55f3918a0c42af5c0d50c59324e2a08c92abc7179415c823aabb725cc44555d390e6) (ReplayFast.packedGroup 6 0x2ec4eb55e3381ca2a045795e2b8c0a2f445795e2396122d445795e1b84f233eaf09c00915222424e815e0b87a20ee435854e39812538af01c769121220745ea56e3ad560ba4616888d1ac20354b715dfb839204141c183609107257463d888309d20d82ef9ddeb11aa18b44ae9682bbd718a4275862d149a25746695de3899a24841615ddb9022152aee9c47118e1772e22488e4bb7725a4edd5dc3980a0602eddc24930154f2e7a180e9279576ce02081d5084576ae696860aadc70ad4b715da3857222b4e7555f3886257caecdcd5d32f5356e0c889911ab6372a65dc9dd097a146c40d8cbabb2727444b488a2bb172aa4334580b93a22044c055d83848a3534686462393422e243119962ab5756ac1e45d7b848a1a04e0581109a8734b4e7d8ca510021cb416888fd0b42350c25981bd00322daaeb9c6150d220382c05cd2d301626d42f15d6b978a2052a8dc4692a3620b2eb1c2b136f5338e2c48ce9088212440c18a9109921a846715d5ba8c621b42a68a9113f62774225851b0982118c5328bd4baa72e040d4936b113648ae19e993309214f6e04893dab0b7616c69693933a16277449a851b24560ef2ea5c9eb0351750e12d982b37f574ee0c883ed09d266cca5596030a3616246748a72b8572a445209c2a86c71a6c2e485cd06c552ce51c94b2ba672de4e95c2d11a5a742ae91c89104254e0e1689382ba3714b4b0d5d138bba530ae75c2b139d5674e26499d2ba170924a655d039812556ae7dc6910175512e484944a91075e2c4415cf3987a60ea72dc9a11cb5658e0689962b30730f4cc15ceb87da06440ed8258aac70c34b918641169a19a403a956323a5736e44d9cdb036a01d4b1d825323a5738e5a08add0eb6614ae6dc94101220ed4d0186592f45734e436872d3605732e5b08e133465730e5b08aad3986384c0105cc385a24d8ca6587e12ed571ce06888fd155a0b54396881138e612b409683eb1ee602241ae85b123a606d45c883332c7571ce40880d111fa1cb4418865b097a12142ad9c7301951e6e0dc8a63103a1e6ae5dc10512ea09146868c093206556c2e484ad01222d3489d5cb3808a02445a683e50d5212b4aad5cab8d6a720c5a683e512f5728e01888a11a7628a268dc1bd1a3612542388aeb0f26186ae3dd71b38f65c4ae4dcba92c66016c2095c939022550ae45c3ed20e5720e37c898307da274481989dcaa971284674954b17b507ee070815515da22a43418cf503f6026ae3dc72d320571ce46496cab8d725d41b1c36b1a1919ce122809111362c6433983631af1718e84585c8b2975c8c6ac8091113620445de83ed323601f41b1cb9d06c6652c1f55c5b9136680ca618cd5177a0fd462c5c539082714ae09daf33825644e06986f908d2568c44d84b310a2644c55a4143906212b46d183c10b1a050ae29c811106270ce2749c32b8970b541f58f7306ba33d48e98b7d09ea242c0d583c9053a034ac75c72d01a223f432d8811000606f4c755c438a56578a6bdca4105a235eae1dc4e9100221040019c33841a06ac14580d2b8571df472180e8b8470a545e286f0b8372904a2d5c139396180ae05c8110765664e0f581f38a0a0f746f552f38b964bcc638531b929a4c6c0f9860133256dee1f69b7ab80700f4af55b7b83e26deadfdcc090df16fce08284e91a5a0fb423a981b2956310467a841d0c5a335434d47039b562302df5cb811a5a6fac546829118521c0adf5c9253495642e67484a10b12642c0c1c4e903056f8e10684150d4215844768d1d05596f6e0e48d4d2c26214ade9c7011082114469685d503522a34615819b15826bcc7198f1ab7970e341c581eb0c5a0e24b215bc399d2128454897fb0ac16eeea9d81c4ae9734b4ba58284b7271f941b59b9314396ece6a68a1d0392212c3f25bab905a6e8e0298982b7370dac696837937273534da55b8bade62104482989b27666e2cab989591bf56e2e35282d10baa532ab79cc1105a2532c2ea96f2b70704b4d915b7b852230a45a55b738e360222db5c1c91a9a0e0cbe589a906d62d345ae817115da13ecb415b6381821c929b1d36303696d6e4b9888b10a625744825b538fda1724b55805509c26d0c38d8d78b6970b44a65471b81aa1c6ada1c5d505226cead95c7ed163234b49b988112996121434d981b09c2055466a94ab00aa053467a9b2aa997532c9c95343820a13a469683ed30364d0ad9dd4cb0ac16cce4228db2b6575a2c4a45b238baa20d40555b1b9852042aa6dc81110822b045d1835d095a536cb1d5b13b2660712d85c1710c5a1b4cb255b03b26621b2d7dc2f90042222c4298213120a25744045af390822b046888ba2b5d721040f59313025613442c6863110ba0f746d15ae394320b541348ca513720de41a4882310220e2c1c683ed13a205741c4862d0bc6592c0f88558b5b712140955ad3908226b4b91836b2fb56b2e40889ad0e4a35c40cc80910f666b0c6509a8b272620c4228829121f620cc49686a52716598c2d45a8b841a06acd455ac3943209a4392836b17796aee6d58904b5670444134890505f226b4b918dab2e266aae5ae8b4d35276a4c0b85aa393ba260ad4dc9dd000557eeafd856cb3071984cc142bb85762cc297dc9d10bba178c345845102a658ac1a2882d351625d497d82f92e2631444cc8b4d09766a4e31684192d05)) (q (ReplayFast.packedGroup 5 0xea41715d9b958a2e3458e9e2b3e860f545798331192a766c14655f3a6d63332a89d51323e61472a89cd651962034447e86528fc70ea451682e900d61f8c6b09513232628c422895f329d62bcafc5c12b18390dee1bd8d00bf0706442318bc9008a7dee136896b1036560afb9c3f5039a55ec43a5f6b81227d8e37a80b11282226c4795f5b913633321c9c37b05e20e4afa9c1c909d20962fa5c69d0b175e6c2c58d60a5871384961538ba7163a0afa1de2b18e14e2e4d6938abe777cec6254eeb8a5a06147755d6b93a275aaf9dc9790a36434af21c3f53c8534ce699889c9b8734b46e15d1b971a31c4e8d837aacf733c489580a8be6702a424e8891039a02a4f998d61013a32c458e82f519ea07240b8967b174230749d5851d121210cc6108c3abe672c74b315f2ba0f61402f91c48925557c6e2b8838abce779cc2fe5f038dfa7c4c6588c9d071a2b14280820909927c0a755c38d007a32744d98eaa944728b461e8a228377014c5868a7d09927c2af89ca910d227c4c1308b2d0cfa06ec4fd5f1395221a4441681ab00a61b344fd865114d97c2e1158500be072a44348800d1eb5348e6918500bdf776ec1a652f380d278ea201c40325e61192f61c4513d8626caf79c6fd0d2278eaf65d51b3d9632eaf75cb7114557b6ef6d89a4bdc77b4c40a9edb802a2ec41418500bda716e41a281ab1c867b2e2dd94a2bd8712046385ebb92d20d32f59c02d3b7621d2f55c875113620941b689b318527a8a499d4bb02360b2456d47238e461404b2989329be7062400884e912ea482c39584511a02046c4198df2a90709cc1b65e4b93625b6c1908aa90dc224cc104851111360db44e88bc91022792a9c1c28106722c04370893304121aa43968511095a226c1b6872393a2260c39181d889f72f4427d89db10d54f2e0489dbb00594c0e02293030dc13d0e0168d2d05a209247a193cb01d220949c185a1144a24c40e48d090b9a5b6c1048c9d027208f4a414cbb896227444b488111976260af51c4b13b257a6e16a8b9d104a4f2c3d9802ca7970b4412493cabd27140423a90d3022679eaf45c875225600b46969e8393d60db2f3dc3ed112629c2ef1c0f53bc5352e4b48d4abb470114ed1538381824e0a311c0d10c4516ee24e85babbb725a4eed5e738a8a598aed9c5dd3b65770e4529dc2bb770304edd5dd38592774a961c5bd258579ae4929b0abb872e34ee15e6399e216f40e645bb93b216ea3f1cbc90666038c3f15e5b832213724b5c4dd12f210a428d896b0a85794e4ec8260bbb70924eed5e4b83b218ecb1d5e4387da0ac42e685bd0905352e1688d4abc77274440885e2bad7) (q (ReplayFast.packedGroup 4 0xba456692c311fa2614259855b0032169460d848abb1724c4ec55dabbb56370c6665c03815237ec60e8bc90716700c3168015275633d4a254513983a6f2c43a5f7b81522c744848bc93ef630a46b0966328a60ba45be85110a257f2e1c5893cb5070e2c4e88969002a2e841748511350618b2fe1cd6b02e149ae67a80d5026a35849d58c1d013a24245e4926b1a657dee4e89f7b3a25782e20c9e0b10f57ece6ba85213ad60d14285806b16fa0e6cfd996cabf7715acfd9cc231839186e1118b1d33251e4e58e9dd30f26186c5795fab8d3a2f144b6893d146a2ec4a25424b978a2f244848b89157a092a5b1c0a905aa4eac50c8c091792242447e8e6b04962ee426080150ab6072c1c585a5039a232404e8b63019109aef15826aa9d7544c0e65f9b90ea4dac28e8c093f3612140958c1d1792674c9d5818529d57e6e0d080d113427e6afd1c17d26d614740688c0903427e6e72d8e7b11922f240f58c1c8c6778cc69e8c6d192a2c141028d39044618cc3a84cd3815221d4b81893d26d614740689e2b05d200344d0817d04d27d0c2408cd315e631b45828cf5025630749d58bc923b5334e1348cd2ae0778ac1349702ac371214b0d9e2b3e865c0e1ea8af319a70cc46698c94ac372b14132961abb372e34ecd82652e063bac4a28d613f27) (ReplayFast.packedGroup 0 0x306e66684753e763584d319663039a)))))
set_option maxRecDepth 524288 in
private def commonOut : List (Nat × Nat) := [(4025,0x1d80e102b010407a035),(2285,0x8003f81b80c205e02c014007c020),(2257,0xe106c034419a043),(2545,0xbf04d415207f030810407801f),(269,0xc105d02c41520a2),(357,0x16008804101b80d4048014),(937,0x1b80d005802b811804c016),(2057,0x3520e90308160086037),(1981,0x3fc1ec0c105401840be028),(633,0x1a103a01700b0014),(1149,0x1d00d00580230110028008),(1589,0x4d807003701900a402c007),(305,0x6a02d013809804201d00b8058022),(1273,0x24c03601700a004e006),(3413,0xfd070830414409d),(2241,0xe106f83601a00cd02180e006e032),(3785,0xb005701f00dc052016),(1433,0x6a02100d406602e016008800c004),(1577,0x7f83f41f40cd),(377,0x16008803801a80c8048014),(3165,0xb704b01fc0e206802c015c082016),(2297,16510754985),(2757,0xbf059810007f03881a00bc026),(3493,0x1600ae038014806402c014),(225,0x4001840bc05c02c015c08c020),(717,0x5b02d016609b),(877,0x1fa0c105a827c132023),(2653,0xd80500264126088),(3489,0x3f81600ae03800f8064028008),(3029,0x26412c08803000d403c015),(2041,2015337),(2901,0xe106082dc144091),(3173,0x1fc0c205802b810406a01d),(1261,95668787273862),(2313,0x26804101b80d405a019),(3545,0x3f41800b50300100032015),(3613,0xfd07801f80e006102f015c06a014),(2733,0x2000fe07103401780b0057),(3017,0x1520a004f8264128087),(477,3449175),(1077,0xff06082dc1640a6),(3885,0x5f810007f03d01b8082037),(3753,0x5481fc0d606802c015c06c018),(701,12282404997),(2885,0xc105d02c4144091),(3825,0x1d00b003801a80c8052005),(449,12282405012),(1617,0x7e035010007e03d01700b004401e),(1369,80273342496835),(1277,0x15603f81840ae046),(549,3514711),(2273,0xce83a00e2043),(1941,0x3fc1fa0f607883a81820a2),(465,0x10006802080f80700300148098040008),(3765,0x4a00e204101c00dc052024),(1169,0xff06082dc16a096),(893,0x4001fc0dc068031017807c026),(2641,0x6300d406102f815c098042),(2673,0x29007102c015c0a0044),(3189,0x3881840bc05802b8104052015),(73,0x4600ae03801b8080032014),(2549,0x33016004001a80c205e0280138084020),(2173,0xe1060826412c094),(2233,0xce83600e2043),(1621,0xff07e837816e09f),(3181,0x2aa04101c00d406401d),(3669,0x3f41e00e106c02d813207f03801600ae04101c00d405201c),(1785,0x1f80e106c02d014009f04e026412005e02e015c05201d),(705,0x26803801a80c8048019),(1485,0x6a02100e80580290138088024004),(3925,0x1f80e104f02640fe029),(341,3416373),(1601,0x2cc07f03881a00c4046),(3245,0x10007f038816c0b0057),(2657,0x26c03e01c00dc06a029),(3625,0x3fc1fa05e02c015c06a014),(2737,0x1fa0e106f02d013e09804001c40dc06802c0118082034014806402a010),(429,2089176),(297,3023207),(93,0x3f81840b005702080e006e016),(3373,0x1fa0a904e82640fe068030015c080037),(2089,0xfd07503841ba09b049021c0e805802b810c06e035),(1109,0x708304160099),(2649,0x3401600ae04602080dc04c01f),(69,0x4d825407f03500e807003701900b0052022),(2341,0x35a05802b811806e019),(3981,0xc10548274132091),(3409,0xd801780b0057),(1857,0xd80500264128087),(2677,0x7b02a413806102c0158082035),(3693,0xfd07082d013e09904001c40dc0680230104068029),(925,3498343),(997,0x1b00b50590280132085),(2457,0x33006a030817409c042),(445,0x36014009904a02100ac01e),(541,0x332042011004800c004),(3573,0x7083041580a204c01fc0f406e03581600ae037),(1477,0x1a102c011006a014),(3001,0x1b80a004f8274128093),(2645,0x26c05701f00dc06a019),(1313,0x3501800ba05a027013008401c),(1345,3514649),(421,0xff05b82c814c096),(1633,0x4a00d00380148098048019),(1237,0x3fc1ec0f106f02f81580a2),(769,0xff07e83d81dc0be),(1925,0x5f02dc16a087),(293,0x1fc0e206102f00f8052011),(1805,0x4001840bc05802b8140040016),(3501,0x1fa0f6070830416a094),(3861,0xb704c825c108056),(3837,0x5b8158032015),(2437,0x2fc07f038818408201f),(2877,0x7401800ac018),(1557,0xc105f81f806c01e),(385,0xa104c81800ac040),(2749,0x7e83b01c209d),(1069,0x1d40c105b8288140091),(229,3514721),(3549,0x7803000fe05702000dc052019),(657,0x13401b80d4048019),(3421,16510025825),(1497,0x634084037011006402e004),(569,0x1e20ea06082dc1440a0),(2533,0x1f80e106c815c06e029),(3653,0x26804101c00dc06a01d),(2245,0xd802180e406e019),(2717,0xfe07102b80dc052019),(3361,0x7002a413006803081600ae018),(3053,17114595480),(2193,0x26c10e06102b810c06e029),(2353,2015321),(1005,0x1570340118066026),(3205,0x6b034015c06e035),(2685,0x7f03081600ae04602080e006e016),(2857,0xf1060828814009f),(3601,0x9401c407a03801800b4052008),(1145,0x5b027812e085),(1973,0x7503041500a203080a0042019),(1901,0x1fa0fb05f02a013206102f015c082028),(381,0x3041680a104c8180080015),(637,0xff07b030416e0b20540280132097),(2729,0xb881840bc057),(1749,14563868769),(349,0x3a01700b003801a80c8048014),(3945,0x63025207403501840ae042),(2105,0x26804101c00d406401d),(2497,0x3f01c20d8068833414009902c015c070029),(821,0xb305201d00a903401840b0043),(1101,15100993689),(2253,0x2f015c08c03e01c00dc052016),(1165,0x15209f04c8258128091),(3589,0x1fc0c205802b810406e029),(733,0xaa01d00c204d),(1413,0xe00490218108060),(3509,0x7e83d81c20c105b80d0032015),(3145,16913203326),(3149,0x7002600fc060),(521,0x2ac07f03081600ae046),(3789,0x7b02dc1520a404e826412208003a01840b805802b0140082014),(509,3449129),(2441,17114833101),(2045,14698111043),(3137,0xfe07082640fc036),(1337,0x1b003d01d00c4032),(2909,0xc105082640c001c),(1677,0x7802dc1500a204f827413209604a022410007003401840b00460228104038015),(1085,0x5d02b81580a2),(1053,99516809453721),(3985,0xfc06082a413e099),(2049,0x15402c010c06a019),(1421,0xea06d0338198093),(2669,0xff07e83d817c068030815c06e029),(785,0x3881840b805802080f8070011),(3633,0x1fe0fd05402740c0028),(2021,0x13601f00e006e023),(1501,0x2fc08003f81840b603e),(2121,0xfd07503701b40c10510274136092),(1093,0x1fa0c105a8288140094),(1161,0x3fc1d40b705a82b0144096),(1813,0x2000c205e02e01600ae020),(697,0xae04101b80d403a019),(729,2793753),(3057,0x2000c205e02c015c08201d),(2937,0x3f818207e03001600ae03801b00a4032014),(677,0x5200d00580230110052019),(1781,0x1fe0fd07702dc1580a2),(3285,0x3fc1fa0de03a01a80c005f02c015c08403701a8070032014),(1657,0x5200d00580280118052019),(2509,0x26c05701c00dc04c013),(2529,0x2fc08003f81b80b6057),(961,0x2ae06802c0118088008),(1017,0x3401600ae04601f00dc04c016),(897,15570501729),(81,2810137),(3153,17114734761),(1569,0x166034010c06e029),(161,0x2ac0ff07e83e81e00e004e01600ae046),(3457,0x7802d00fe06803081600ae034),(261,2629943),(793,0x7b03701b20c005b82a413a09904b0250112056),(1969,0x157034018808c026),(1257,14631461010),(3497,0x30416e0a803f81800b005701c00a0032014),(2097,0x1fa0e106e834419804301c00dc052026),(3701,0x8003f81d008203c01b80d4060014),(3729,0x7b82d413a099),(1581,0xda0670330180040),(3425,0xfd07b818006c01c),(1797,0x7f03881840ae03e),(2261,0x6c0140086028),(1893,0xfd07d82a00c205e02b810407c028),(2465,0x1600ae03801b80d4052019),(945,0x30016407e02b8100032017),(2797,0xfd06082d4140094),(2201,0x2ac05e02b810c06e019),(4065,0xf106082e81440a0),(3257,0x2a807403501800b40580270108038014),(2449,0x7f038815c04c016),(2565,0x63031011e02f01680ac03e01d00d804001f00e0060024006),(209,0xff05b82c813e096),(869,0x1fe0ea0608288140091),(3877,0x3f01d20e106d034419809903f815c070029),(2433,0xfc07083781b009904882040fe041),(3569,0x34007f03d01b80d006202f01600ae037),(2941,0xb404f026003c015),(1289,0x312042011004800c004),(2825,0xfd06e81ac0c001c),(1885,0xce81780ae016),(1177,0x7e03841b00a004f8264110084),(601,3547417),(417,0x6982dc14c096),(3297,0x3f81a80c005f02c015c08404101b80d4032014),(1465,99517748912261),(789,0xfe06102b811806a01d),(1097,12953321535),(3429,0xfd06082d815009903f81800b005701b00d4030014),(4001,0x2dc14009904a0220108056),(153,3367253),(2593,15570288694),(2557,0x11a07883b81600a904001840bc05a02c00f807402000f8070024007),(2833,0x4d007003501680a403a014),(4069,0xb004e82640ac040),(265,16577372308),(1537,0x26c03e01c00dc032013),(2801,0x4d008203801a80b4052014),(749,0x2c015c08c03801b8080032014),(145,0x1d40c105f82b014409f),(3817,0x14009f04c8250122087),(3809,0xf10548298132091),(1285,0x32a042011004800c004),(597,3514697),(3777,0xa804e0260050015),(1793,0x7e83841b8099),(953,2941269),(4061,0x7e82000fc07103401840b805802b0140060020),(1689,0x8003f81b80c205e02e016007c020),(1081,235),(1125,0x8003f81b80c204101c00c004001f),(2317,0x33006d02f817409c042),(1649,0x38016807f035815c082037),(993,99517748977817),(3629,0x14009b03841bc0d004e026408203e01c00d4060029),(3741,0x1fc0c005802b810808203701a806402c014),(3401,0xfd06e03041440a0),(1405,0xb60490218108036),(3801,0x26c07f01b80d405e029),(181,0x5fc10006102f01600a0020),(1853,0x10007103701a00c205c02c0140060020),(585,0x4001fc0c205c02c015c08c020),(485,0x17f02f01600ae046),(889,0x2fc08003f81e80e205e),(1945,0xa804c01840b2028),(1061,0xfd07082d413a094),(3277,0x1fa0dc06082c41520a2),(2161,0x1fa0dc05b0184086035),(1773,0x14803401600a0043),(3449,0xff07e83d819e0be),(2393,0xbe04f8264080023),(1361,0xcf051024810c084),(2149,0x59021410206102e010c082037),(1049,0xd8050026412c085),(3177,0xcc06300d406803081740b00570260110084016),(3757,0x7f03c01c00b403f81c00d2057023010407c037),(3417,0x3f418209801b00d4030015),(1513,0x6a00e2068031018408c043),(1509,0x58010006102d816004001f),(3045,0x5b828c128034),(2157,0x7e83841b80d805a021c0e805802b810c06e035),(2873,0x6d0338198085),(3009,0x6600d405a028813008e042),(1821,0x1b00b50500264122085),(3305,0x7f03881b80d006102f0160082011),(3281,0x3f81600ae04101c007c032014),(1193,0x4001fc0e206802f015c07c026),(2589,0x7e02dc152070),(2125,0xa002000c204101f00e0052011),(3833,0x7e83d81c20d906082f816e0a2),(1173,0x1fc0e206802c015c04c016),(1445,0x2f01600ae03e01c00dc064016),(2541,0xe8070836406c018),(2969,0xf105d02c41520a2),(1605,0x580100071030816009a020),(1653,0x7e83e81b806d),(185,0x15703a0160088014),(2357,0x6082fc16e07103081700ac01d),(1553,17114833005),(1153,0x5c010007f03881b00d0030),(3829,0x3f41ec0e106c830416e0af),(501,0xff07e83d81dc0de),(2293,0xf1070036016c043),(2029,79169333698569),(2205,0x1c20de06e036013a099),(2693,0x15602c015c06e007),(1549,0x3f41820b6054828810007f03881b80d006102c015806a019),(1665,0x7f83f41e20ad),(2661,0x1600ae03800c8058028008),(1409,0xda0670330130018),(1873,0x3fc1c00c105402640be028),(3689,0x7802d00fe06102c015c068029),(1181,0x3841820b705a82c81600a80538288130096),(3505,0x1c00b603000e4052019),(2881,0xfd06e02c415c0a2),(665,0x14803881a00c2043),(3933,16912810089),(589,0xff07d82b81580a2),(1573,0x5f810007f037018406e01f),(2429,0x1fa0c105a01fc0d006002c015c08c03701a80c8052018),(3957,0xff060827c132091),(3949,0x3f013e09903f01c4062029),(133,0x4001fc0b005701f00e006e01f),(313,1769655),(2609,0xfe0780380102041),(453,0x6082c013a099),(121,0x7083601a00cc0380118086037),(281,0x25203e01c00dc064026),(533,0x26c04101f00dc06a026),(3169,0x8003881b00d006102e0160082011),(3357,0x70026006c018),(2957,0xf005a02600e0015),(1865,0x1fa0d906082dc15009d04c81c40c205002000e406c028),(3737,0xae04101b80a4032014),(3073,0x7402c015c08803801b8080032014),(2113,0x136093030810c082021),(1213,0xe106e036014005f),(3537,0xce81780b0057),(2445,0xc802000fe06102f016808203e01d00e006002f010007c038012),(1593,0xfe06d033819807e),(4045,0x2dc15209d04c82140c205802b0140082011),(4013,0x7082640ac036),(2773,0xa0020008203e01c00c003a015),(2845,0x2cc06e034011806e029),(369,0x8003a01840b80580280110040014),(2333,16108085391),(3905,16913334326),(1989,0x4001fc0e205802b80c0032011),(45,2810185),(3301,0x14807802a412807003401840b005701b0078038018),(2337,0x7b81840b005702080e006e023),(1529,0x2000fe06102d816007c020),(3101,0x1a00b005701f00dc02c007),(481,0x3f81e80e205802b810407c016),(1629,0xbc05701f00e006e029),(1977,0x7f83f41bc0be),(1953,0x1f80e106f82600bc05702080e006e029),(493,2892105),(2785,0x16807e03000d806801e),(1197,16980344955),(3597,0x6102f01600ae04101c00dc032014),(1481,0x1fa0ea06e02c415c0a2),(2281,0xb802000e206e0340140082029),(3225,0xfe07103401840b0057),(3709,0x1fc0c205702080e006e016),(2629,0x7e83b01b80b3),(397,16980344941),(2481,0xb605a01600ae03801a00a4032014),(3293,0x6601fa0b405482580e006a03401800b4058027011008403500f0070030015),(557,0x3a816e0b305602a414e0a2),(3897,0x3a01820b0054827c122088),(3349,0x1780b005702080d403e019),(1461,0x2c00710308170082019),(3793,0x3f81d00e204101b80d405a014),(2405,0xfd07503a01820a204c81600ae03701a80c804c023),(969,0x2dc1500a004f827413209604a0244108056),(1321,0x33006a02d0138098042),(2249,0x26c07f02080dc06a016),(1701,0x25003801b80a4048019),(1205,0x8003f81e80dc06801f00e006e026),(3965,0xfc054015c06e019),(321,0xff06082c013e099),(2697,0x7b02a40c205802b010406a01d),(2889,0x6d0338198087),(2929,0x3841820b70510158042019),(2153,0x26c07f01b80d403e019),(401,16980590797),(3717,0xae03800c8058028008),(2713,0x19d03701a00c4057),(2945,0xfd06e02dc15209d04c8254108056),(1829,0x1c00d8054027c13205701c80dc06a028),(3433,0xff07e826006a015),(3929,0x7e026006e029),(2197,15571099801),(3261,0xba05882a4144091),(469,0x1ad02f01600ae046),(1381,0xa80490218108028),(613,98966515687445),(1377,0xdb051024810c084),(1669,0x6500d404101d00c4052022),(2061,0x7e83e81b40c104d824c086037),(3341,0x5b82a40e0043),(1909,0x16e09f04e8264122085),(433,0x7e83e815006002b811808203801b80a0032014),(649,0x1820a204e82640fc056),(2517,0x7f02780c205f),(1613,0x1fa0fb059026c1280930310118086037),(3389,0x7002600c0036),(1033,0x1e20ea060828814009f),(301,15571026103),(2181,0x1640940218104072037),(3005,0xc105f82dc1580a2),(3325,0x19c03a01c40d406803001680b004e023011008401c),(33,0x4d00e803c01c00d4064019),(2301,0x7e83e80da05d),(2821,0x1fa0dd060018008001c),(3065,0x15403a01a80c005d02d016009c0420208084032014),(725,0x2fc08003f817807c033),(3841,0x2fc07f038818409e03e),(3117,0x3481600ae03e01c00dc032014),(2093,0xe106f834419804602180e006e029),(3989,0x1f80f10548274132040),(3377,0xc1054828813e09d),(905,0x7082dc14e05602000e4052019),(537,0x8003f81e80c205e02e016007c020),(1961,0x15703701a00c4046),(957,0x3f81bc0b404c02100e8058022),(4017,0x1c20d804c8250110085),(273,2089192),(1725,0x10006102f01600a004101c00a4032014),(3265,0x1600ae03801b80c8052007),(165,0xfd06e836019e0b204a01800b804302080e006e01a),(757,0x3a01700b0038010006402c014),(1661,0x2fc08003f81b807c03b),(2553,0x19804001fc0f606f03501840bc058021010403e014),(2025,0x2ac05802b811806e019),(3313,0xb705481c00c0018),(1429,0xea06d0338198087),(3381,0x3a01840be05701c00dc032014),(689,0x58410007103701a00a0030),(3477,0x7e830416c0a803a01600ae03801a80a0032014),(2933,0xff06f02dc13e099),(2169,0xfd075036816409b049021810a060023010c082037),(2117,0x7f83f41c209d),(3037,0xd005e02c015c088008),(1717,0xf106082e81620a2),(2077,0x3f81d00c205802b810403a014),(3577,0x3040d205802b80dc06a019),(1913,0xff07b02dc16a0b205702a005001e),(4009,0x26809501e00e006a032),(3961,0x7e03800ae03801b80c8052016),(257,0x62006c01e00c005c024006),(2033,0x7e83a81820b60598274136085),(21,0xf605f02dc16a096),(1673,0x6d0338198056),(3129,0x788384152099),(2133,0x2c810a07e0308170086037),(901,0x1d00d005c02c0140088008),(1841,0xd804f8264122087),(2849,0xff06082fc1580a2),(3337,0x54826412c07003000d403c015),(2137,0x3f41b40c005902701360920428184086037),(1541,0xb002000fe06102e016c0b0020),(9,0x7083601840b5051026412c091),(1709,0x4001fc0bc04101c00dc06402f),(1025,0x35007f02b811806e01f),(1249,0x7f83d81d40de05b82c81580a2),(2385,0x9b83a40ae023),(1233,0x1c20b604c810006c031),(61,0x5801f00e006e035010006402c014),(1521,0x25006801c00c0052023),(2817,0x3f81a80c005f02c015c08404101b80d402c014),(1001,0x1a802f015c08c016),(3521,0x1840b005701c007c032014),(3733,0xae03801b80a4032014),(2389,0xc1054828813e099),(3557,0x1fe0fd060828813a099),(3197,0x2ae07f03a01780b604101f00dc06a032),(2189,0x15c08c03801b808003a019),(2913,0xda0670330168034),(3581,0x7802d80d2036),(3921,0x5701f00dc052016),(833,0xbe05b82c813e099),(137,0xfc050818008001e),(2605,0x2f01600ae03801b8080032014),(685,3481969),(2377,0x740380052023),(2129,0x13a09b04281fc0e806102e010c082021),(1401,80273342496854),(1997,0x7f03f41c20c105f82d816a0ad),(2789,0x5b82d413a099),(593,0x2f01600ae03801b80c804c016),(2309,2064473),(1837,0x3881b00d006102e0160082011),(3317,0x15207f03801800b005702080d402c015),(2525,0x26c11602b00f80700370190078030012),(2141,6510288963),(1681,0xff07e027c132040),(1065,0x7e837016a094),(1765,0x26c04101c00dc06402f),(2361,0xbe05b82d412a023),(253,0x1fa0e006e02dc13e08003f81c40c004101e00e0060018),(285,0x26803c01c00d4048014),(745,2433305),(989,0xf60708300080018),(3769,0x7002600b2057),(1389,0x7e024810c084),(1113,0x708304132031),(1881,0xe005401780b003701a80a003e01d),(77,0x2fc07f03d01c408203e),(1753,16510615704),(3901,0x4d81820a001c00dc06a016),(3089,0x16c0a90408184082036),(2761,0xb002000c205e02c011402a009),(4041,0x10007403081700b0050022010403e014),(829,0x5f810007f03d015c08201f),(1825,0xce81840bc057),(3041,0x1e20c105b828813a099),(2777,0xc105082740c001e),(4005,0x3841820a203f81600ac03701a80a003a019),(105,0x15403a01700ae014),(1929,0x1fe0b70540184080028),(1457,0x3f41ee0e0060827813207f038815807c01f),(949,0x6082d81500a7),(849,0xbf05980fe06e034017808c03e),(853,89620802109591),(1817,0x1fe0fd07b03c41820be),(713,3481929),(553,0x3081600ae04101c00dc06401f),(857,0x2ac07f02c015c03e016),(865,0xb604e00d8032015),(3969,0xfc070028413207f03a01a40ae020),(1733,0x1820a804c81840a2028),(3565,0x1fa0b50358180032015),(3465,0x7803000fe06803081600ae040),(985,16510623897),(3133,0x1c20b605482640e0036),(565,0x154030816006a01d),(2417,0xe106e036019e0a0),(157,2810197),(2321,0xb304980d006202300d8050006),(2985,0x3fc1fa0f6070036817c09e),(1697,0x7f03c015006102c015c08203801b8080032015),(1889,0x16a0a804c81840ba028),(365,0x1fe0ea05f82dc1580a2),(173,0x15602c015c06e019),(1225,12953321521),(1,0xab01840bc057),(1985,0x1ec0be05b82d4150028),(2741,0x2000fe07a03881780b0057),(2009,0x1d40e106082dc144091),(773,0x16c09e02b80d8032017),(1897,0xb081840bc057),(2213,0x10007f03a0104078035019009003e019),(1365,80273342496803),(1737,12148162693),(2721,0x4001fc0e206102e01600ae046),(2269,0x14807001c40d0043),(3873,0x4001d008203e01b80d403a019),(4049,0x3f41b20b705481840b80560280104040011),(1801,17114603673),(913,0x1f80a2050027c12006802f01600ae04001c00dc052008),(1221,3547423),(801,2548009),(661,3547445),(2521,0x1fe0fa07b038418209f),(721,0x14903a0160088014),(1517,0x2e008003881ac0d0030),(2397,0x1780ae03e01b80c804c016),(781,0xff07e83c416e056),(3761,0x1fc0b005702080dc06a01f),(2505,0xab01600ae016),(1209,1482915),(1301,0x7f830414009f),(3273,0x1fe0fd07883a416e0a2),(201,2548021),(2613,0xe006d0338198060),(2017,0x2a807402f816c0b0014),(2081,0x16008803c01c00d4064014),(3853,0x2fc08003f81b8076037),(2365,0xb301a00ae023),(2681,0x1b00b5050027c132093),(693,0x10007103601a00c205c02c0140060020),(3937,0x7e02d813a09904a02200ae017),(3677,0x1fa0a804001fc0e205802b80d4050015),(2373,0x26c0b402b80dc046019),(1921,0x15009804a0104072028),(653,3547447),(797,2941225),(1861,0x3f41d40dc06082b81440a0),(1417,0xb40490218108034),(529,0x26c03e01c00dc06a026),(2725,0x10007103581a00ae030),(3121,0xfe06802c015c09e03e),(3641,0x1fa0b403f01c40c205802b8104068029),(29,0x1fe0ea06082fc1580a2),(1309,0x30a06a02d0138098042),(3193,0x1980aa01d00d406102c0138088042),(2037,0x8c01840b004101b806402c014),(1349,3252517),(2221,0x2a80dd03a015c086019),(3369,0x1fa0e106082a414409d),(3721,0x13601f00dc06a029),(3781,0x1c20dc067828013e091),(645,3547433),(1637,0xd405a027013008402200c805400c004),(2305,0x15503f81c40d0043),(13,0x5f02dc14c096),(1993,0x19d02c015c08c016),(1641,0x7003701b20c005b82a413a0990480220108056),(1545,0x58010007f030816c0b0020),(1721,0x3fc1fa0f1075030417e0a2),(425,0x32806a01d00b8058022),(3125,0xb705482640e0060),(3161,0x1600ae03c01c00dc06a019),(2781,0x9a81d00b005701c006402c014),(1357,3350811),(2065,0x1c20de06e036013e099),(5,0x15603081600ae04f),(3213,0x15c08c04101c00dc06401f),(737,0x30a042011004800c004),(513,0xa004c825812807403400f007003701a80a404c024),(2485,16174735529),(409,3383655),(1325,0x1980c882000d406102f01680b004e02100c405a020),(149,17114833116),(2953,0xe005a02600c0015),(217,2892117),(741,3481897),(2425,0x1600ae03801b80c8052013),(1561,0xb704e025c12a087),(1769,0x136035010807403801b80c805c02c0110064024004),(753,0x2c015c08c03801b80c804c016),(1729,0x6800c205e02e01600a0020),(1373,0xcd051024810c084),(3289,0x1780b005702080dc06a019),(89,0x26c07b01f00e006e016),(353,0x3a016008803801a80c8048014),(3237,0x1fe0fd07d03d81e00b404e01800ae04101c00d4038015),(1713,12282404885),(329,0x33206a01d00b8058022),(861,0x2ac07f02b807c032016),(1777,0xa8030817c05001f),(2345,0x3dc1b205702080e006e023),(621,0x2aa07f03081600ae046),(361,0x55410006102e01600a0020),(2765,0x5c010007103501a00c005f02e810806001c),(841,0x7102c00e00600290130080032014),(3517,0x1fc0b005701c00dc06a01f),(3529,0x3f41f40c003001600ae04001c00a4032016),(241,0x30016409603f010006c01e),(1745,0xff07d03c01bc0ce),(2581,0x5fc16c0a904001fc0c204101c80d404001f),(3233,0x9b04601f80c105b015c06a019),(2413,15569698851),(3025,0x1c20df06602d013e034),(2601,0x5c010007103701a00c2030),(813,0x2000e206102f01700b0057),(2625,16913203254),(1009,0xce82a413a09903f81c40d006102b010407c03701a809c042010),(1385,0xc00490218108040),(405,0x7e83e81d40c1051028013e09d),(2185,0x1fa0fa06d036413609302b810c082037),(3217,12952526881),(1597,0x15406e81d00b0014),(2793,0x1ec0c105b82c8158096),(3593,0x1fe0fd07b03c017c0ae),(2461,0x6801f00e006e03201800a404c024),(2869,0x3fc1ec0de05702b014409f),(1041,0x1fc0b605a01f8072029),(3637,0x3f41f40e105400d4050015),(3881,0x15403a01700b004d),(765,3449113),(1473,0x2e01600880380100064028008),(2477,16980336797),(1329,0x33a07f03881600ae04f),(3585,0xe006082dc14009d04c81c40d0056),(2561,0x47823405e02d00f807402000f8070024007),(169,0xc1050818003c018),(885,0xe005482600e0018),(2453,0x3f81840b00570280104040016),(3333,0xa9050026412c09404001fc0e206002c015c08203500f005c02a007),(3713,0x10007f03881780b0057),(3345,0x1fc0d406002c015c08404101b80d4032014),(413,0x2fc08003f81780b603e),(981,0x7402e015c02c014),(85,0x2f01600ae038010006402c014),(3221,0xd681600ae016),(3605,0x7f03081600ae04101c0064028008),(4033,0x3f81c40d004101c00dc06a026),(3821,0x14802b8110052019),(669,0x31806a01d00b8058022),(1741,0xfc07802040c2041),(2217,0x1fa0fa07083781b80d2068833016c09a03f8140086029),(1157,3547457),(921,0x60829c10c029),(3093,16175005865),(3241,0x5200d0058023011004a005),(337,0xea05f82e81620a5),(1333,0x1a103d01d00c4032),(141,0x1c20d804f826412c088),(333,0x1fa0fb07502b81580a2),(1341,3383583),(3473,0x3081780b005701c007c032014),(221,0x55c1f80f105482800fe06102f01600a0020),(1789,0x7f830416e0a0),(2369,0xb303a40ae023),(673,0xb304d80dc06801f00e006e026),(933,0x16702c015c08c016),(437,0x7e83e81c209d),(1281,0xfe07102c015c04c016),(2069,0x15602b810c06e019),(2997,0x5a01f80c005701b00d0032017),(525,2793801),(1353,3318043),(3269,0xb005701c00dc064007),(3993,0x70030417e0b504c8254122056),(1305,0x32206a01d00b8058022),(1253,0x7803bc19c0ae),(289,16576921686),(3069,0x15703701a00c4057),(3229,0x1f80e006082a413207f03401600ae035),(3113,0xb303c016807f03401880ae034),(189,0x19d03d01d00c4032),(2861,0xff05f82dc1580a2),(1905,0xb002000c205802b814008201f),(2981,0x7f830016a07e02b8100032017),(3085,0x9b81d00b005701c006402c014),(1045,0xf605b82c814c017),(345,2793781),(41,3383639),(3705,0xd005802b80f806e007),(2897,0xf106082dc1440a0),(941,2941257),(3481,16510615577),(3657,0x2000fe07103081700b0057),(2753,0x16603d81b80d0026),(3013,12282405027),(577,0x10007402080f807803801a80c8040014),(57,2547993),(197,2941271),(2229,0x1c20d80680334132043),(3889,0x9c04c015806a015),(1693,0x59c0d003801800a404c008),(3353,0x1fe0fd07082d0130015),(109,0x1840b5051026412a086),(965,0x33015404001d00e206e03501a00b40580270118088042),(1505,0x6600e206a03081680a2042),(1917,0x2ac0a802f0160050016),(629,12953444519),(1241,0xfc05b02780ae017),(3977,0x1fc0e806903081700ae020),(233,2892097),(125,0x15602b811806e01f),(2225,0x1c20de06c034019a043),(2585,0x7e02400c2051),(2745,0xff07e83781820b7),(3697,0x3c016807f03a81a00b00570230110068008),(1185,0x1800b60540260080039),(53,3383607),(2989,0x1fa0dd067030013a040),(2265,0xb303dc0e2043),(2013,0x1fe0fd07b03b81c20d9),(805,0x3c41a00a9050026412208e),(2325,0x3c01c007f03581a00b0057),(2473,0x1fa0e106e830008001c),(3609,0x2ae0fd07d015c06a014),(1265,0x5f02dc16a096),(3097,16913334398),(2705,16577372324),(497,0x2c206802c014008c008),(3617,0x6c408203801a80b4052014),(977,0xce83841b00a004f827012c09204701600ae046),(3797,0x5b0278032017),(3845,0x3c017e0b105602a0144090),(1489,0xff07e83d81bc0be),(4037,0x7e83700fc056),(2813,0x9e04d025007f03a01a007e03a01c00dc06a0320148090038017),(3645,0x1e00e005a026010007f02c015c052015),(489,3449161),(1129,0x3f81c40bc04101f00f0060020),(3725,0x1b80a9050027c13a09904a02440ac01e),(317,15571091608),(825,0x3fc1fa0fa07b03c01c20a803a015c08203c01a80a0030014),(1105,0x1a00b005701f00dc04c016),(837,0x3f81600ae04601b80c804c01f),(1217,0xab01780b0057),(101,0xec06e02d00fc034),(1469,0xb3010c06e029),(2905,0x1f809f04c825c10c084),(3141,0x1fc09904081c4082036),(1137,0x3f41f60b705a82b0144096),(237,0x4d410004101f00f0070030),(3185,0xc205802080dc06a01d),(2617,0x5200d006102c015c09e044),(3441,0x3f41ee0c105a02a013207e02c015c06a01c),(3745,0xe806c02a40d2036),(3649,0x3c016c07f03801780b005702080e006a029),(3469,0x2000fe05802b80e006e01f),(2237,0x17007083601a00cc05b01c40d0043),(1525,0x2a814803a01a80d006102c011808804201a80a4044015),(1533,0x26c05701f00e006e013),(2809,0x7882a40ac036),(2665,0x3701a00b005701f00e006e016),(1317,0x32a06a02d0138098042),(845,0x15c08c03801b8080032014),(1849,0x5f810007f038818408201f),(3385,0x7002600fc036),(245,17114833132),(1437,0x13403a01a808403c01c00d405c02c0148088028006),(2409,0x1d005702080e006e023),(3681,0xb403f01800b005701c00d0052014),(1609,0x2fc08003f817807601f),(505,0x6a02100e805c02c011004800c004),(113,3383679),(1397,0xf00490218108070),(4057,0xfd059829410007103401580a004101c00dc052026),(3533,0x3f81fa0fa07081f80b005701c00dc052019),(561,0x26c07f02080dc06a026),(2329,0x33204201a808802a006),(389,0xa104e82640c0040),(2177,0x26c03e01c00dc052016),(3021,0xe106082a414409f),(2277,0x19c03881600a0043),(3869,0x1600ae03801b80c8052016),(2381,0x15006802b80dc046019),(1869,0x7e83641820b7054027013207103081600a0028),(2837,0x19d03f81a00b005702300dc06a029),(517,0x5b82d4148094),(1117,0x1ec0ef05f02dc1640af),(1013,0x70830417c09802b80dc030017),(3857,0xb504c825410c056),(3157,0x788380152098),(1877,0x3f01820b605082640e806102f01600ae035),(681,0x31806a02d0138098042),(3321,0x1fc0b005702080dc06a007),(1645,0xfd06e02d4148094),(3849,69826572460119),(2537,0x58010006102f016009a020),(177,3137889),(3453,0x1fa0c104c0250068018),(2633,0x15602f015c032016),(3309,0x16c0a9038018006c018),(2401,0x4600b003801a8074032011),(205,0xff05b829813e096),(1057,0xea060828813e091),(2805,0x6082dc14009f),(49,0x1780b005701c00dc052016),(3445,0x1fe0fd07b03a41c009c),(4021,0xe104c8250110085),(2925,0x7e036819c0cc),(2853,0xc105f82b014409f),(37,0x13401e00dc06a019),(3253,0x6600e206a02d014409c042),(2001,0x11807083041500a104c0160050016),(3553,0x1fc0d606803081600ae016),(709,0x3841820a905101fc0b005601b80d403a019),(1269,1900727),(117,0xe106c030816a0b2051027c132097),(1965,0x2000c205e02c015c0a0020),(973,0x4001fc0e206802c015c09e030),(3541,0xaa81780b0057),(1189,0x1ec0be05b82c812e087),(3893,0x1fa0e106082d414409f),(1933,0x7803bc19c0a7),(1425,0xea06d0338198085),(1833,0x3601820a804f02640c205802b80dc06a028),(2701,0x5540d004601f00e006e026),(3109,0x3f81c40d006102c015c09e044),(3033,0x1e20e106e033c14009f),(1705,0x5801f00e006e026010006402c008),(817,0x2c015c08c03e01b80c804c016),(3077,0x1a00b005701c00dc052019),(2709,97318457368713),(1449,0xf005a01fc0de034),(3749,15570133046),(1201,0xab01780ae016),(2993,0xb604e026006c015),(2005,0x46415009e03f815c050016),(2921,0xda067033016c036),(1565,0x4001d00c205e02e0160040014),(309,0x7b02dc1640a904c821c108056),(473,0x3f81840b0057023010406e029),(2973,0x1fe0e105400d805001e),(2769,0xff07e838416e09f),(3397,0x15707e830414006002c00d4030014),(3513,0x1c20c105b82d006801e),(3049,0xfe04e02600fc015),(581,0x5800fe0710308170040019),(393,0xa104c818003c01c),(1757,15033884824),(917,0x1d00bc05c02c015c02c014),(573,0x10007402080f807803801a80c8048020),(2513,0x4201a008803801800a804800c004),(3249,0x5000e206102080f8070011),(4029,0x7003040fe071034015807003701a80c0052026),(1585,0xbf04d810007f01c00dc06202f),(1453,0xb705a82a4128085),(3661,0x3f81a00c205802b8110052007),(25,99517144998021),(761,0xc005b02a0072019),(1141,0x4001fc0e205802b80c0022008),(1949,0x7b02f816e0b20540254108028),(3561,0x7e83d818207e035815c032017),(3461,0x1fa0c105a828814009f),(3953,0xc603fc1f809f04c81d00e206a03401840ae04201c00a404c024),(605,0x6082c013e09d),(881,0x15607e83a81c20c105b02d414405802b811806c019),(3437,17114832989),(1121,0xf605b82d415e096),(1809,0x4001840bc05c02c015c040016),(461,0x4d80fe04101c00dc064026),(3525,0xfd07b030413007e03001600ae03801b00a4032014),(2917,0xb802000e206c0340140082029),(1229,0x1c20b404c8100068031),(457,0x33c1600a004f827413209704882200ac01e),(1393,0xfe049021810807e),(17,2892057),(2493,0x16603701a00c4057),(2621,0x1de0df06e8330130018),(3061,0x9e04e026003c015),(1685,0x17e04001fc0d405e02d013809804202080b8058022),(1029,12214394934),(2841,0x5200d005802b8110052007),(2085,0x9e02180dc032017),(2637,0x2f01600ae04101c007c032014),(2577,0xb605a026006c015),(2689,0xbe05b829813e099),(617,0x31a042011004800c004),(1957,0x5402000c205e02e0160050020),(2101,0x19c03a0160088014),(1293,0x322042011004800c004),(441,16980566236),(3329,0xe106f0340140099),(3805,47832447131673),(3621,0x7f83f41bc08003a01c40d006102f815c0a004101c00c0052014),(2053,0x4d807c03701a80c8032016),(2829,0x3f41ec0b7054828013a09904882200ba056),(3917,0x1fe0fc070837c0bc05702080e006e029),(3405,0xd801840bc057),(1493,0x1d40c105d02c4144091),(2961,98966516727829),(3973,0xfc07882a4140040),(2165,0x3b41ba0da06082f813e09c),(3941,0x18c03a01a80d006102b811808403e01c00dc052026),(2349,0x9b81780ae016),(1073,0x1f40be05d82c813e09d),(2421,0x1fc0d406803001780b0057022010808203e01b80d406401c),(65,0x16007c03701a8080032016),(929,0x1fe0fa07b038417c09f),(4053,0x6002a00fe07103701840ac01f),(1441,0x4d80ae04101c00dc06401f),(3865,0xa904c8248112056),(873,0x7e82d41620ad),(3209,0xff07e83c01c207403801700b005702080e006c014),(1625,0x15403a01700b0043),(2573,0x33011f04001bc0d406102f0160084020),(1761,86865109786647),(1937,0x1fe0fd07b03c01da0c105f02e8150028),(213,3416405),(3673,0x1fa0e104e82640fe07103401600ae041),(249,0x3fc1fa0f107683a416e0a2),(2469,16980443356),(1845,0x2fc08003f81c40bc03e),(2501,0x1b00a004e026410e035),(3365,0xc1056028814009f),(373,3514709),(2977,0xbf05b82b014409f),(2569,0x15607801c00c205e),(3773,0xfe05b02a013006102c015c082018),(1245,0x7f83d81d40de05702b014409f),(3081,0x4001840b805802b810403e016),(2289,0xab01fc0c2057),(641,12282405028),(2489,0xe805c02b80dc032014),(3813,0xb002000c2058028013404001d),(3665,0x8903701a008c03801800a402e007),(3393,0x1e20c1050027413205601c00dc06a029),(3913,0x13607e01fc0c004001b80d4032016),(3485,0x2f01600ae03800c8058028008),(1089,0x5501c20dd06c83041740b705701600ac014),(3909,0x7e03a01c2017),(545,0x7e83041740b105702a00c205e02c014007c028),(2949,0xa0020008203e01e00e005a025),(909,0x70830416e09f),(3105,0xd005802b811002c008),(325,16980590685),(1021,0x1820b30568280130018),(3685,0x1fe0fd05a0180068015),(2965,0x2d81520a004f827412808603a01a00c205e02c015c088036),(809,0x4001840b805802800d404001d),(3997,0x4001fc0dc06101b80d403e019),(1133,0x7b03a81740b705a82b0144096),(2865,0x60828813e091),(277,0x7883041520a0),(2893,0x6d0338198093),(2109,0xf106082a413a099),(2145,0x1b207f03a01840b8043),(1297,0xd4829c0ae04601b8038010007),(3201,0x2000fe07103401840b0057),(609,0xb001fc0e206102f0160040011),(2073,0x6c40fe04101c00dc064026),(1037,3481959),(2209,0x558152087030815c086037),(777,0xfe05401840be028),(625,0x1fc0e806102e015c08c014),(193,0x1a103d018806e035),(97,0x4d80ae03e01c00dc06a01f),(129,0x8003f81780b005701f00e006e016)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem commonOk : (fits4 (runProg 6 (evenMask 217) (sShared,get4 sShared 0) pShared).1 commonOut) = true := by rfl
set_option maxRecDepth 524288 in
private def sNeg : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x1d80e102b010407a035) (l 0x8003f81b80c205e02c014007c020) (l 0xe106c034419a043) (l 0xbf04d415207f030810407801f)) (n4 (l 0xc105d02c41520a2) (l 0x16008804101b80d4048014) (l 0x1b80d005802b811804c016) (l 0x3520e90308160086037)) (n4 (l 0x3fc1ec0c105401840be028) (l 0x1a103a01700b0014) (l 0x1d00d00580230110028008) (l 0x4d807003701900a402c007)) (n4 (l 0x6a02d013809804201d00b8058022) (l 0x24c03601700a004e006) (l 0xfd070830414409d) (l 235))) (n4 (n4 (l 0xe106f83601a00cd02180e006e032) (l 0x7f83f41f40cd) (l 0x16008803801a80c8048014) (l 0xb704b01fc0e206802c015c082016)) (n4 (l 16510754985) (l 0xbf059810007f03881a00bc026) (l 0x1600ae038014806402c014) (l 0x4001840bc05c02c015c08c020)) (n4 (l 0x5b02d016609b) (l 0x1fa0c105a827c132023) (l 0xd80500264126088) (l 0x3f81600ae03800f8064028008)) (n4 (l 0x26412c08803000d403c015) (l 2015337) (l 0xe106082dc144091) (l 235))) (n4 (n4 (l 0x1fc0c205802b810406a01d) (l 95668787273862) (l 0x26804101b80d405a019) (l 0x3f41800b50300100032015)) (n4 (l 0xfd07801f80e006102f015c06a014) (l 0x2000fe07103401780b0057) (l 0x1520a004f8264128087) (l 3449175)) (n4 (l 0xff06082dc1640a6) (l 0x5f810007f03d01b8082037) (l 0x5481fc0d606802c015c06c018) (l 12282404997)) (n4 (l 0x1d00b003801a80c8052005) (l 12282405012) (l 0x7e035010007e03d01700b004401e) (l 235))) (n4 (n4 (l 80273342496835) (l 0x15603f81840ae046) (l 3514711) (l 235)) (n4 (l 0xce83a00e2043) (l 0x3fc1fa0f607883a81820a2) (l 0x10006802080f80700300148098040008) (l 235)) (n4 (l 0x4001fc0dc068031017807c026) (l 0x6300d406102f815c098042) (l 0x29007102c015c0a0044) (l 235)) (n4 (l 0x3881840bc05802b8104052015) (l 0x4600ae03801b8080032014) (l 0x33016004001a80c205e0280138084020) (l 235)))) (n4 (n4 (n4 (l 0xe1060826412c094) (l 0xce83600e2043) (l 0x2aa04101c00d406401d) (l 0x3f41e00e106c02d813207f03801600ae04101c00d405201c)) (n4 (l 0x1f80e106c02d014009f04e026412005e02e015c05201d) (l 0x26803801a80c8048019) (l 0x6a02100e80580290138088024004) (l 0x1f80e104f02640fe029)) (n4 (l 3416373) (l 0x2cc07f03881a00c4046) (l 0x10007f038816c0b0057) (l 0x26c03e01c00dc06a029)) (n4 (l 0x3fc1fa05e02c015c06a014) (l 0x1fa0e106f02d013e09804001c40dc06802c0118082034014806402a010) (l 2089176) (l 235))) (n4 (n4 (l 0x3f81840b005702080e006e016) (l 0x1fa0a904e82640fe068030015c080037) (l 0xfd07503841ba09b049021c0e805802b810c06e035) (l 0x708304160099)) (n4 (l 0x3401600ae04602080dc04c01f) (l 0x4d825407f03500e807003701900b0052022) (l 0x35a05802b811806e019) (l 0xc10548274132091)) (n4 (l 0xd801780b0057) (l 0xd80500264128087) (l 0x7b02a413806102c0158082035) (l 0xfd07082d013e09904001c40dc0680230104068029)) (n4 (l 0x1b00b50590280132085) (l 0x33006a030817409c042) (l 0x36014009904a02100ac01e) (l 235))) (n4 (n4 (l 0x332042011004800c004) (l 0x7083041580a204c01fc0f406e03581600ae037) (l 0x1a102c011006a014) (l 0x1b80a004f8274128093)) (n4 (l 0x26c05701f00dc06a019) (l 0x3501800ba05a027013008401c) (l 3514649) (l 0xff05b82c814c096)) (n4 (l 0x4a00d00380148098048019) (l 0x3fc1ec0f106f02f81580a2) (l 0xff07e83d81dc0be) (l 0x5f02dc16a087)) (n4 (l 0x1fc0e206102f00f8052011) (l 0x4001840bc05802b8140040016) (l 0x1fa0f6070830416a094) (l 235))) (n4 (n4 (l 0xb704c825c108056) (l 0x5b8158032015) (l 0x2fc07f038818408201f) (l 235)) (n4 (l 0x7401800ac018) (l 0xa104c81800ac040) (l 3514721) (l 235)) (n4 (l 0x7803000fe05702000dc052019) (l 0x13401b80d4048019) (l 16510025825) (l 235)) (n4 (l 0x634084037011006402e004) (l 0x1e20ea06082dc1440a0) (l 0x1f80e106c815c06e029) (l 235)))) (n4 (n4 (n4 (l 0x26804101c00dc06a01d) (l 0xd802180e406e019) (l 0x7002a413006803081600ae018) (l 17114595480)) (n4 (l 0x26c10e06102b810c06e029) (l 2015321) (l 0x6b034015c06e035) (l 0x7f03081600ae04602080e006e016)) (n4 (l 0xf1060828814009f) (l 0x9401c407a03801800b4052008) (l 0x5b027812e085) (l 0x7503041500a203080a0042019)) (n4 (l 0x1fa0fb05f02a013206102f015c082028) (l 0x3041680a104c8180080015) (l 0xff07b030416e0b20540280132097) (l 235))) (n4 (n4 (l 0xb881840bc057) (l 14563868769) (l 0x3a01700b003801a80c8048014) (l 0x63025207403501840ae042)) (n4 (l 0x26804101c00d406401d) (l 0x3f01c20d8068833414009902c015c070029) (l 0xb305201d00a903401840b0043) (l 15100993689)) (n4 (l 0x2f015c08c03e01c00dc052016) (l 0x15209f04c8258128091) (l 0x1fc0c205802b810406e029) (l 0xe00490218108060)) (n4 (l 0x7e83d81c20c105b80d0032015) (l 16913203326) (l 0x7002600fc060) (l 235))) (n4 (n4 (l 0x2ac07f03081600ae046) (l 0x7b02dc1520a404e826412208003a01840b805802b0140082014) (l 3449129) (l 17114833101)) (n4 (l 14698111043) (l 0x1b003d01d00c4032) (l 0x7802dc1500a204f827413209604a022410007003401840b00460228104038015) (l 0x5d02b81580a2)) (n4 (l 99516809453721) (l 0xfc06082a413e099) (l 0x15402c010c06a019) (l 0xea06d0338198093)) (n4 (l 0xff07e83d817c068030815c06e029) (l 0x3881840b805802080f8070011) (l 0x1fe0fd05402740c0028) (l 235))) (n4 (n4 (l 0x13601f00e006e023) (l 0x2fc08003f81840b603e) (l 0xfd07503701b40c10510274136092) (l 235)) (n4 (l 0x1fa0c105a8288140094) (l 0x3fc1d40b705a82b0144096) (l 0x2000c205e02e01600ae020) (l 235)) (n4 (l 0xae04101b80d403a019) (l 2793753) (l 0x2000c205e02c015c08201d) (l 235)) (n4 (l 0x3fc1fa0de03a01a80c005f02c015c08403701a8070032014) (l 0x26c05701c00dc04c013) (l 0x2fc08003f81b80b6057) (l 235)))) (n4 (n4 (n4 (l 0x2ae06802c0118088008) (l 0x3401600ae04601f00dc04c016) (l 15570501729) (l 17114734761)) (n4 (l 0x166034010c06e029) (l 0x2ac0ff07e83e81e00e004e01600ae046) (l 2629943) (l 0x7b03701b20c005b82a413a09904b0250112056)) (n4 (l 0x157034018808c026) (l 14631461010) (l 0x30416e0a803f81800b005701c00a0032014) (l 0x1fa0e106e834419804301c00dc052026)) (n4 (l 0x8003f81d008203c01b80d4060014) (l 0x7b82d413a099) (l 0xfd07b818006c01c) (l 235))) (n4 (n4 (l 0x7f03881840ae03e) (l 0x6c0140086028) (l 0xfd07d82a00c205e02b810407c028) (l 0x1600ae03801b80d4052019)) (n4 (l 0x30016407e02b8100032017) (l 0xfd06082d4140094) (l 0x2ac05e02b810c06e019) (l 0xf106082e81440a0)) (n4 (l 0x2a807403501800b40580270108038014) (l 0x63031011e02f01680ac03e01d00d804001f00e0060024006) (l 0xff05b82c813e096) (l 0x3f01d20e106d034419809903f815c070029)) (n4 (l 0xfc07083781b009904882040fe041) (l 0x34007f03d01b80d006202f01600ae037) (l 0xb404f026003c015) (l 235))) (n4 (n4 (l 0x312042011004800c004) (l 0xfd06e81ac0c001c) (l 0x7e03841b00a004f8264110084) (l 3547417)) (n4 (l 0x6982dc14c096) (l 0x3f81a80c005f02c015c08404101b80d4032014) (l 99517748912261) (l 0xfe06102b811806a01d)) (n4 (l 0xfd06082d815009903f81800b005701b00d4030014) (l 0x2dc14009904a0220108056) (l 3367253) (l 15570288694)) (n4 (l 0x11a07883b81600a904001840bc05a02c00f807402000f8070024007) (l 0x4d007003501680a403a014) (l 0xb004e82640ac040) (l 235))) (n4 (n4 (l 16577372308) (l 0x26c03e01c00dc032013) (l 0x4d008203801a80b4052014) (l 235)) (n4 (l 0x2c015c08c03801b8080032014) (l 0x1d40c105f82b014409f) (l 0x14009f04c8250122087) (l 235)) (n4 (l 0xf10548298132091) (l 0x32a042011004800c004) (l 3514697) (l 235)) (n4 (l 0xa804e0260050015) (l 0x7e83841b8099) (l 2941269) (l 235))))) (n4 (n4 (n4 (n4 (l 0x7e82000fc07103401840b805802b0140060020) (l 235) (l 0x33006d02f817409c042) (l 0x38016807f035815c082037)) (n4 (l 99517748977817) (l 0x14009b03841bc0d004e026408203e01c00d4060029) (l 0x1fc0c005802b810808203701a806402c014) (l 0xfd06e03041440a0)) (n4 (l 0x26c07f01b80d405e029) (l 0x5fc10006102f01600a0020) (l 0x10007103701a00c205c02c0140060020) (l 0x4001fc0c205c02c015c08c020)) (n4 (l 0x2fc08003f81e80e205e) (l 0xa804c01840b2028) (l 0xfd07082d413a094) (l 235))) (n4 (n4 (l 0x1fa0dc06082c41520a2) (l 0x1fa0dc05b0184086035) (l 0x14803401600a0043) (l 0xff07e83d819e0be)) (n4 (l 0xbe04f8264080023) (l 0xcf051024810c084) (l 0x59021410206102e010c082037) (l 0xd8050026412c085)) (n4 (l 0xcc06300d406803081740b00570260110084016) (l 0x7f03c01c00b403f81c00d2057023010407c037) (l 0x3f418209801b00d4030015) (l 0x6a00e2068031018408c043)) (n4 (l 0x58010006102d816004001f) (l 0x5b828c128034) (l 0x7e83841b80d805a021c0e805802b810c06e035) (l 235))) (n4 (n4 (l 0x6d0338198085) (l 0x6600d405a028813008e042) (l 0x1b00b50500264122085) (l 0x7f03881b80d006102f0160082011)) (n4 (l 0x3f81600ae04101c007c032014) (l 0x4001fc0e206802f015c07c026) (l 0x7e02dc152070) (l 0xa002000c204101f00e0052011)) (n4 (l 0x7e83d81c20d906082f816e0a2) (l 0x2f01600ae03e01c00dc064016) (l 0xe8070836406c018) (l 0xf105d02c41520a2)) (n4 (l 0x580100071030816009a020) (l 0x7e83e81b806d) (l 0x15703a0160088014) (l 235))) (n4 (n4 (l 0x6082fc16e07103081700ac01d) (l 0x3f41ec0e106c830416e0af) (l 0xff07e83d81dc0de) (l 235)) (n4 (l 0xf1070036016c043) (l 79169333698569) (l 0x15602c015c06e007) (l 235)) (n4 (l 0x3f41820b6054828810007f03881b80d006102c015806a019) (l 0x7f83f41e20ad) (l 0x1600ae03800c8058028008) (l 235)) (n4 (l 0x3fc1c00c105402640be028) (l 0x7802d00fe06102c015c068029) (l 0x3841820b705a82c81600a80538288130096) (l 235)))) (n4 (n4 (n4 (l 0x1c00b603000e4052019) (l 0xfd06e02c415c0a2) (l 16912810089) (l 0xff07d82b81580a2)) (n4 (l 0x5f810007f037018406e01f) (l 0x1fa0c105a01fc0d006002c015c08c03701a80c8052018) (l 0xff060827c132091) (l 0x3f013e09903f01c4062029)) (n4 (l 1769655) (l 0xfe0780380102041) (l 0x6082c013a099) (l 0x7083601a00cc0380118086037)) (n4 (l 0x25203e01c00dc064026) (l 0x26c04101f00dc06a026) (l 0x8003881b00d006102e0160082011) (l 235))) (n4 (n4 (l 0x70026006c018) (l 0xf005a02600e0015) (l 0x1fa0d906082dc15009d04c81c40c205002000e406c028) (l 0xae04101b80a4032014)) (n4 (l 0x7402c015c08803801b8080032014) (l 0x136093030810c082021) (l 0xe106e036014005f) (l 0xc802000fe06102f016808203e01d00e006002f010007c038012)) (n4 (l 0xfe06d033819807e) (l 0x2dc15209d04c82140c205802b0140082011) (l 0x7082640ac036) (l 0xa0020008203e01c00c003a015)) (n4 (l 0x2cc06e034011806e029) (l 0x8003a01840b80580280110040014) (l 16108085391) (l 235))) (n4 (n4 (l 16913334326) (l 0x4001fc0e205802b80c0032011) (l 2810185) (l 0x14807802a412807003401840b005701b0078038018)) (n4 (l 0x7b81840b005702080e006e023) (l 0x2000fe06102d816007c020) (l 0xbc05701f00e006e029) (l 0x7f83f41bc0be)) (n4 (l 0x1f80e106f82600bc05702080e006e029) (l 2892105) (l 0x16807e03000d806801e) (l 16980344955)) (n4 (l 0x6102f01600ae04101c00dc032014) (l 0x1fa0ea06e02c415c0a2) (l 0xb802000e206e0340140082029) (l 235))) (n4 (n4 (l 0xfe07103401840b0057) (l 0x1fc0c205702080e006e016) (l 0x7e83b01b80b3) (l 235)) (n4 (l 16980344941) (l 0xb605a01600ae03801a00a4032014) (l 0x6601fa0b405482580e006a03401800b4058027011008403500f0070030015) (l 235)) (n4 (l 0x3a816e0b305602a414e0a2) (l 0x3a01820b0054827c122088) (l 0x1780b005702080d403e019) (l 235)) (n4 (l 0x2c00710308170082019) (l 0x3f81d00e204101b80d405a014) (l 0xfd07503a01820a204c81600ae03701a80c804c023) (l 235)))) (n4 (n4 (n4 (l 0x2dc1500a004f827413209604a0244108056) (l 0x33006a02d0138098042) (l 0x26c07f02080dc06a016) (l 0x25003801b80a4048019)) (n4 (l 0x8003f81e80dc06801f00e006e026) (l 0xfc054015c06e019) (l 0xff06082c013e099) (l 0x7b02a40c205802b010406a01d)) (n4 (l 0x6d0338198087) (l 0x3841820b70510158042019) (l 0x26c07f01b80d403e019) (l 16980590797)) (n4 (l 0x19d03701a00c4057) (l 0xfd06e02dc15209d04c8254108056) (l 0x1c00d8054027c13205701c80dc06a028) (l 235))) (n4 (n4 (l 0xff07e826006a015) (l 0x7e026006e029) (l 15571099801) (l 0xba05882a4144091)) (n4 (l 98966515687445) (l 0xdb051024810c084) (l 0x6500d404101d00c4052022) (l 0x7e83e81b40c104d824c086037)) (n4 (l 0x5b82a40e0043) (l 0x16e09f04e8264122085) (l 0x7e83e815006002b811808203801b80a0032014) (l 0x1820a204e82640fc056)) (n4 (l 0x7f02780c205f) (l 0x1fa0fb059026c1280930310118086037) (l 0x7002600c0036) (l 235))) (n4 (n4 (l 0x1e20ea060828814009f) (l 0x1640940218104072037) (l 0xc105f82dc1580a2) (l 0x19c03a01c40d406803001680b004e023011008401c)) (n4 (l 0x7e83e80da05d) (l 0x1fa0dd060018008001c) (l 0x15403a01a80c005d02d016009c0420208084032014) (l 0x2fc08003f817807c033)) (n4 (l 0x2fc07f038818409e03e) (l 0x3481600ae03e01c00dc032014) (l 0xe106f834419804602180e006e029) (l 0x1f80f10548274132040)) (n4 (l 0x7082dc14e05602000e4052019) (l 0x8003f81e80c205e02e016007c020) (l 0x15703701a00c4046) (l 235))) (n4 (n4 (l 0x3f81bc0b404c02100e8058022) (l 0x1c20d804c8250110085) (l 2089192) (l 235)) (n4 (l 0x10006102f01600a004101c00a4032014) (l 0x1600ae03801b80c8052007) (l 0xfd06e836019e0b204a01800b804302080e006e01a) (l 235)) (n4 (l 0x3a01700b0038010006402c014) (l 0x2fc08003f81b807c03b) (l 0x19804001fc0f606f03501840bc058021010403e014) (l 235)) (n4 (l 0x2ac05802b811806e019) (l 0xb705481c00c0018) (l 0xea06d0338198087) (l 235)))) (n4 (n4 (n4 (l 0x3a01840be05701c00dc032014) (l 0x7e830416c0a803a01600ae03801a80a0032014) (l 0xff06f02dc13e099) (l 0xfd075036816409b049021810a060023010c082037)) (n4 (l 0x7f83f41c209d) (l 0xd005e02c015c088008) (l 0xf106082e81620a2) (l 0x3f81d00c205802b810403a014)) (n4 (l 0x3040d205802b80dc06a019) (l 0xff07b02dc16a0b205702a005001e) (l 0x26809501e00e006a032) (l 0x7e03800ae03801b80c8052016)) (n4 (l 0x62006c01e00c005c024006) (l 0x7e83a81820b60598274136085) (l 0x6d0338198056) (l 235))) (n4 (n4 (l 0x788384152099) (l 0x2c810a07e0308170086037) (l 0x1d00d005c02c0140088008) (l 0xd804f8264122087)) (n4 (l 0xff06082fc1580a2) (l 0x54826412c07003000d403c015) (l 0x3f41b40c005902701360920428184086037) (l 0xb002000fe06102e016c0b0020)) (n4 (l 0x7083601840b5051026412c091) (l 0x4001fc0bc04101c00dc06402f) (l 0x35007f02b811806e01f) (l 0x7f83d81d40de05b82c81580a2)) (n4 (l 0x9b83a40ae023) (l 0x1c20b604c810006c031) (l 0x5801f00e006e035010006402c014) (l 235))) (n4 (n4 (l 0x25006801c00c0052023) (l 0x3f81a80c005f02c015c08404101b80d402c014) (l 0x1a802f015c08c016) (l 0x1840b005701c007c032014)) (n4 (l 0xae03801b80a4032014) (l 0xc1054828813e099) (l 0x1fe0fd060828813a099) (l 0x2ae07f03a01780b604101f00dc06a032)) (n4 (l 0x15c08c03801b808003a019) (l 0x5701f00dc052016) (l 0xbe05b82c813e099) (l 0xfc050818008001e)) (n4 (l 0x2f01600ae03801b8080032014) (l 3481969) (l 0x740380052023) (l 235))) (n4 (n4 (l 0x13a09b04281fc0e806102e010c082021) (l 80273342496854) (l 0x7f03f41c20c105f82d816a0ad) (l 235)) (n4 (l 0x5b82d413a099) (l 0x2f01600ae03801b80c804c016) (l 2064473) (l 235)) (n4 (l 0x3881b00d006102e0160082011) (l 0x15207f03801800b005702080d402c015) (l 0x26c11602b00f80700370190078030012) (l 235)) (n4 (l 6510288963) (l 0xff07e027c132040) (l 0x7e837016a094) (l 235))))) (n4 (n4 (n4 (n4 (l 0x26c04101c00dc06402f) (l 0xbe05b82d412a023) (l 0x1fa0e006e02dc13e08003f81c40c004101e00e0060018) (l 0xf60708300080018)) (n4 (l 0x7002600b2057) (l 0x7e024810c084) (l 0x708304132031) (l 0xe005401780b003701a80a003e01d)) (n4 (l 0x2fc07f03d01c408203e) (l 16510615704) (l 0x4d81820a001c00dc06a016) (l 0x16c0a90408184082036)) (n4 (l 0xb002000c205e02c011402a009) (l 0x10007403081700b0050022010403e014) (l 0x5f810007f03d015c08201f) (l 235))) (n4 (n4 (l 0xce81840bc057) (l 0x1e20c105b828813a099) (l 0xc105082740c001e) (l 0x3841820a203f81600ac03701a80a003a019)) (n4 (l 0x15403a01700ae014) (l 0x1fe0b70540184080028) (l 0x3f41ee0e0060827813207f038815807c01f) (l 0x6082d81500a7)) (n4 (l 0xbf05980fe06e034017808c03e) (l 89620802109591) (l 0x1fe0fd07b03c41820be) (l 3481929)) (n4 (l 0x3081600ae04101c00dc06401f) (l 0x2ac07f02c015c03e016) (l 0xfc070028413207f03a01a40ae020) (l 235))) (n4 (n4 (l 0x1820a804c81840a2028) (l 0x1fa0b50358180032015) (l 0x7803000fe06803081600ae040) (l 16510623897)) (n4 (l 0x1c20b605482640e0036) (l 0x154030816006a01d) (l 0xe106e036019e0a0) (l 2810197)) (n4 (l 0xb304980d006202300d8050006) (l 0x3fc1fa0f6070036817c09e) (l 0x7f03c015006102c015c08203801b8080032015) (l 0x16a0a804c81840ba028)) (n4 (l 0x1fe0ea05f82dc1580a2) (l 0x15602c015c06e019) (l 12953321521) (l 235))) (n4 (n4 (l 0xab01840bc057) (l 0x1ec0be05b82d4150028) (l 0x2000fe07a03881780b0057) (l 235)) (n4 (l 0xb081840bc057) (l 0x10007f03a0104078035019009003e019) (l 80273342496803) (l 235)) (n4 (l 12148162693) (l 0x4001fc0e206102e01600ae046) (l 0x14807001c40d0043) (l 235)) (n4 (l 0x4001d008203e01b80d403a019) (l 0x3f41b20b705481840b80560280104040011) (l 17114603673) (l 235)))) (n4 (n4 (n4 (l 0x1f80a2050027c12006802f01600ae04001c00dc052008) (l 3547423) (l 3547445) (l 0x1fe0fa07b038418209f)) (n4 (l 0x1780ae03e01b80c804c016) (l 0xff07e83c416e056) (l 0x1fc0b005702080dc06a01f) (l 0xab01600ae016)) (n4 (l 1482915) (l 0x7f830414009f) (l 0x1fe0fd07883a416e0a2) (l 2548021)) (n4 (l 0xe006d0338198060) (l 0x16008803c01c00d4064014) (l 0x2fc08003f81b8076037) (l 235))) (n4 (n4 (l 0x1b00b5050027c132093) (l 0x10007103601a00c205c02c0140060020) (l 0x7e02d813a09904a02200ae017) (l 0x1fa0a804001fc0e205802b80d4050015)) (n4 (l 0x26c0b402b80dc046019) (l 0x15009804a0104072028) (l 3547447) (l 0xb40490218108034)) (n4 (l 0x26c03e01c00dc06a026) (l 0x10007103581a00ae030) (l 0xfe06802c015c09e03e) (l 0x1fa0b403f01c40c205802b8104068029)) (n4 (l 0x1fe0ea06082fc1580a2) (l 0x30a06a02d0138098042) (l 0x1980aa01d00d406102c0138088042) (l 235))) (n4 (n4 (l 0x8c01840b004101b806402c014) (l 3252517) (l 0x2a80dd03a015c086019) (l 0x1fa0e106082a414409d)) (n4 (l 0x13601f00dc06a029) (l 0x1c20dc067828013e091) (l 3547433) (l 0xd405a027013008402200c805400c004)) (n4 (l 0x15503f81c40d0043) (l 0x5f02dc14c096) (l 0x19d02c015c08c016) (l 0x7003701b20c005b82a413a0990480220108056)) (n4 (l 0x58010007f030816c0b0020) (l 0x3fc1fa0f1075030417e0a2) (l 0x32806a01d00b8058022) (l 235))) (n4 (n4 (l 0xb705482640e0060) (l 0x1600ae03c01c00dc06a019) (l 0x9a81d00b005701c006402c014) (l 235)) (n4 (l 3350811) (l 0x15603081600ae04f) (l 0x15c08c04101c00dc06401f) (l 235)) (n4 (l 0x30a042011004800c004) (l 0xa004c825812807403400f007003701a80a404c024) (l 16174735529) (l 235)) (n4 (l 3383655) (l 0x1980c882000d406102f01680b004e02100c405a020) (l 17114833116) (l 235)))) (n4 (n4 (n4 (l 2892117) (l 3481897) (l 0x1600ae03801b80c8052013) (l 0xb704e025c12a087)) (n4 (l 0x136035010807403801b80c805c02c0110064024004) (l 0x2c015c08c03801b80c804c016) (l 0x6800c205e02e01600a0020) (l 0xcd051024810c084)) (n4 (l 0x1780b005702080dc06a019) (l 0x3a016008803801a80c8048014) (l 0x1fe0fd07d03d81e00b404e01800ae04101c00d4038015) (l 12282404885)) (n4 (l 0x33206a01d00b8058022) (l 0x2ac07f02b807c032016) (l 0xa8030817c05001f) (l 235))) (n4 (n4 (l 0x2aa07f03081600ae046) (l 0x55410006102e01600a0020) (l 0x5c010007103501a00c005f02e810806001c) (l 0x7102c00e00600290130080032014)) (n4 (l 0x1fc0b005701c00dc06a01f) (l 0x3f41f40c003001600ae04001c00a4032016) (l 0xff07d03c01bc0ce) (l 0x5fc16c0a904001fc0c204101c80d404001f)) (n4 (l 0x9b04601f80c105b015c06a019) (l 15569698851) (l 0x5c010007103701a00c2030) (l 0x2000e206102f01700b0057)) (n4 (l 16913203254) (l 0xce82a413a09903f81c40d006102b010407c03701a809c042010) (l 0xc00490218108040) (l 235))) (n4 (n4 (l 0x7e83e81d40c1051028013e09d) (l 0x1fa0fa06d036413609302b810c082037) (l 12952526881) (l 0x15406e81d00b0014)) (n4 (l 0x1ec0c105b82c8158096) (l 0x1fe0fd07b03c017c0ae) (l 0x6801f00e006e03201800a404c024) (l 0x3fc1ec0de05702b014409f)) (n4 (l 0x3f41f40e105400d4050015) (l 0x15403a01700b004d) (l 3449113) (l 0x2e01600880380100064028008)) (n4 (l 16980336797) (l 0xe006082dc14009d04c81c40d0056) (l 0x47823405e02d00f807402000f8070024007) (l 235))) (n4 (n4 (l 0xc1050818003c018) (l 0xe005482600e0018) (l 0x3f81840b00570280104040016) (l 235)) (n4 (l 0xa9050026412c09404001fc0e206002c015c08203500f005c02a007) (l 0x10007f03881780b0057) (l 0x1fc0d406002c015c08404101b80d4032014) (l 235)) (n4 (l 0x2fc08003f81780b603e) (l 0x7402e015c02c014) (l 0x2f01600ae038010006402c014) (l 235)) (n4 (l 0xd681600ae016) (l 0x7f03081600ae04101c0064028008) (l 0x3f81c40d004101c00dc06a026) (l 235)))) (n4 (n4 (n4 (l 0x14802b8110052019) (l 0x31806a01d00b8058022) (l 0xfc07802040c2041) (l 0x1fa0fa07083781b80d2068833016c09a03f8140086029)) (n4 (l 3547457) (l 0x60829c10c029) (l 16175005865) (l 0x5200d0058023011004a005)) (n4 (l 0xea05f82e81620a5) (l 0x1a103d01d00c4032) (l 0x1c20d804f826412c088) (l 3383583)) (n4 (l 0x55c1f80f105482800fe06102f01600a0020) (l 0x7f830416e0a0) (l 0xb303a40ae023) (l 235))) (n4 (n4 (l 0x16702c015c08c016) (l 0x7e83e81c209d) (l 0xfe07102c015c04c016) (l 0x15602b810c06e019)) (n4 (l 0x5a01f80c005701b00d0032017) (l 2793801) (l 3318043) (l 0xb005701c00dc064007)) (n4 (l 0x70030417e0b504c8254122056) (l 0x32206a01d00b8058022) (l 0x7803bc19c0ae) (l 16576921686)) (n4 (l 0x15703701a00c4057) (l 0x1f80e006082a413207f03401600ae035) (l 0x19d03d01d00c4032) (l 235))) (n4 (n4 (l 0xff05f82dc1580a2) (l 0xb002000c205802b814008201f) (l 0x7f830016a07e02b8100032017) (l 0x9b81d00b005701c006402c014)) (n4 (l 0xf605b82c814c017) (l 2793781) (l 3383639) (l 0xd005802b80f806e007)) (n4 (l 0xf106082dc1440a0) (l 2941257) (l 16510615577) (l 0x2000fe07103081700b0057)) (n4 (l 12282405027) (l 0x10007402080f807803801a80c8040014) (l 2547993) (l 235))) (n4 (n4 (l 2941271) (l 0x1c20d80680334132043) (l 0x9c04c015806a015) (l 235)) (n4 (l 0x59c0d003801800a404c008) (l 0x1fe0fd07082d0130015) (l 0x1840b5051026412a086) (l 235)) (n4 (l 0x33015404001d00e206e03501a00b40580270118088042) (l 0x6600e206a03081680a2042) (l 0x2ac0a802f0160050016) (l 235)) (n4 (l 0xfc05b02780ae017) (l 0x1fc0e806903081700ae020) (l 2892097) (l 235))))) (n4 (n4 (n4 (n4 (l 0x15602b811806e01f) (l 0x1c20de06c034019a043) (l 0x7e02400c2051) (l 0xff07e83781820b7)) (n4 (l 0x3c016807f03a81a00b00570230110068008) (l 0x1800b60540260080039) (l 3383607) (l 0x1fa0dd067030013a040)) (n4 (l 0x1fe0fd07b03b81c20d9) (l 0x3c41a00a9050026412208e) (l 0x3c01c007f03581a00b0057) (l 0x1fa0e106e830008001c)) (n4 (l 0x5f02dc16a096) (l 16913334398) (l 16577372324) (l 235))) (n4 (n4 (l 0x2c206802c014008c008) (l 0x6c408203801a80b4052014) (l 0xce83841b00a004f827012c09204701600ae046) (l 0x5b0278032017)) (n4 (l 0x3c017e0b105602a0144090) (l 0xff07e83d81bc0be) (l 0x7e83700fc056) (l 0x9e04d025007f03a01a007e03a01c00dc06a0320148090038017)) (n4 (l 0x1e00e005a026010007f02c015c052015) (l 3449161) (l 0x3f81c40bc04101f00f0060020) (l 0x1b80a9050027c13a09904a02440ac01e)) (n4 (l 15571091608) (l 0x3fc1fa0fa07b03c01c20a803a015c08203c01a80a0030014) (l 0x3f81600ae04601b80c804c01f) (l 235))) (n4 (n4 (l 0xec06e02d00fc034) (l 0xb3010c06e029) (l 0x1f809f04c825c10c084) (l 0x1fc09904081c4082036)) (n4 (l 0x3f41f60b705a82b0144096) (l 0x4d410004101f00f0070030) (l 0xc205802080dc06a01d) (l 0x5200d006102c015c09e044)) (n4 (l 0x3f41ee0c105a02a013207e02c015c06a01c) (l 0xe806c02a40d2036) (l 0x3c016c07f03801780b005702080e006a029) (l 0x2000fe05802b80e006e01f)) (n4 (l 0x17007083601a00cc05b01c40d0043) (l 0x2a814803a01a80d006102c011808804201a80a4044015) (l 0x26c05701f00e006e013) (l 235))) (n4 (n4 (l 0x7882a40ac036) (l 0x3701a00b005701f00e006e016) (l 0x32a06a02d0138098042) (l 235)) (n4 (l 0x15c08c03801b8080032014) (l 0x7002600fc036) (l 17114833132) (l 235)) (n4 (l 0x13403a01a808403c01c00d405c02c0148088028006) (l 0x1d005702080e006e023) (l 0xb403f01800b005701c00d0052014) (l 235)) (n4 (l 0x2fc08003f817807601f) (l 0x6a02100e805c02c011004800c004) (l 3383679) (l 235)))) (n4 (n4 (n4 (l 0xfd059829410007103401580a004101c00dc052026) (l 0x3f81fa0fa07081f80b005701c00dc052019) (l 0x26c07f02080dc06a026) (l 0x33204201a808802a006)) (n4 (l 0xa104e82640c0040) (l 0x26c03e01c00dc052016) (l 0xe106082a414409f) (l 0x19c03881600a0043)) (n4 (l 0x1600ae03801b80c8052016) (l 0x15006802b80dc046019) (l 0x7e83641820b7054027013207103081600a0028) (l 0x19d03f81a00b005702300dc06a029)) (n4 (l 0x5b82d4148094) (l 0x70830417c09802b80dc030017) (l 0xb504c825410c056) (l 235))) (n4 (n4 (l 0x788380152098) (l 0x3f01820b605082640e806102f01600ae035) (l 0x31806a02d0138098042) (l 0x1fc0b005702080dc06a007)) (n4 (l 0xfd06e02d4148094) (l 69826572460119) (l 0x58010006102f016009a020) (l 3137889)) (n4 (l 0x1fa0c104c0250068018) (l 0x15602f015c032016) (l 0x16c0a9038018006c018) (l 0x4600b003801a8074032011)) (n4 (l 0xff05b829813e096) (l 0xea060828813e091) (l 0x1780b005701c00dc052016) (l 235))) (n4 (n4 (l 0x1fe0fd07b03a41c009c) (l 0xe104c8250110085) (l 0x7e036819c0cc) (l 0xc105f82b014409f)) (n4 (l 0x13401e00dc06a019) (l 0x6600e206a02d014409c042) (l 0x11807083041500a104c0160050016) (l 0x1fc0d606803081600ae016)) (n4 (l 1900727) (l 0xe106c030816a0b2051027c132097) (l 0x4001fc0e206802c015c09e030) (l 0xaa81780b0057)) (n4 (l 0x1fa0e106082d414409f) (l 0x7803bc19c0a7) (l 0xea06d0338198085) (l 235))) (n4 (n4 (l 0x3601820a804f02640c205802b80dc06a028) (l 0x5540d004601f00e006e026) (l 0x3f81c40d006102c015c09e044) (l 235)) (n4 (l 0x1e20e106e033c14009f) (l 0x5801f00e006e026010006402c008) (l 97318457368713) (l 235)) (n4 (l 0xf005a01fc0de034) (l 15570133046) (l 0xab01780ae016) (l 235)) (n4 (l 0xb604e026006c015) (l 0x46415009e03f815c050016) (l 0xda067033016c036) (l 235)))) (n4 (n4 (n4 (l 0x4001d00c205e02e0160040014) (l 0x7b02dc1640a904c821c108056) (l 0x1fe0e105400d805001e) (l 0xff07e838416e09f)) (n4 (l 0x1c20c105b82d006801e) (l 0xfe04e02600fc015) (l 0xa104c818003c01c) (l 15033884824)) (n4 (l 0x1d00bc05c02c015c02c014) (l 0x10007402080f807803801a80c8048020) (l 0x4201a008803801800a804800c004) (l 0x5000e206102080f8070011)) (n4 (l 0x7003040fe071034015807003701a80c0052026) (l 0xbf04d810007f01c00dc06202f) (l 0xb705a82a4128085) (l 235))) (n4 (n4 (l 0x3f81a00c205802b8110052007) (l 99517144998021) (l 0xc005b02a0072019) (l 0x7e83d818207e035815c032017)) (n4 (l 0xc603fc1f809f04c81d00e206a03401840ae04201c00a404c024) (l 0x6082c013e09d) (l 0x15607e83a81c20c105b02d414405802b811806c019) (l 17114832989)) (n4 (l 0xf605b82d415e096) (l 0x4001840bc05c02c015c040016) (l 0x4d80fe04101c00dc064026) (l 0xfd07b030413007e03001600ae03801b00a4032014)) (n4 (l 0xb802000e206c0340140082029) (l 0x1c20b404c8100068031) (l 0x33c1600a004f827413209704882200ac01e) (l 235))) (n4 (n4 (l 0xfe049021810807e) (l 0x16603701a00c4057) (l 0x1de0df06e8330130018) (l 0x9e04e026003c015)) (n4 (l 0x17e04001fc0d405e02d013809804202080b8058022) (l 12214394934) (l 0x5200d005802b8110052007) (l 0x9e02180dc032017)) (n4 (l 0xb605a026006c015) (l 0xbe05b829813e099) (l 0x31a042011004800c004) (l 0x5402000c205e02e0160050020)) (n4 (l 0x19c03a0160088014) (l 0x322042011004800c004) (l 0xe106f0340140099) (l 235))) (n4 (n4 (l 47832447131673) (l 0x7f83f41bc08003a01c40d006102f815c0a004101c00c0052014) (l 0x4d807c03701a80c8032016) (l 235)) (n4 (l 0x3f41ec0b7054828013a09904882200ba056) (l 0x1fe0fc070837c0bc05702080e006e029) (l 0xd801840bc057) (l 235)) (n4 (l 98966516727829) (l 0xfc07882a4140040) (l 0x3b41ba0da06082f813e09c) (l 235)) (n4 (l 0x18c03a01a80d006102b811808403e01c00dc052026) (l 0x9b81780ae016) (l 0x1f40be05d82c813e09d) (l 235)))) (n4 (n4 (n4 (l 0x1fc0d406803001780b0057022010808203e01b80d406401c) (l 0x16007c03701a8080032016) (l 0x1fe0fa07b038417c09f) (l 0x6002a00fe07103701840ac01f)) (n4 (l 0x4d80ae04101c00dc06401f) (l 0xa904c8248112056) (l 0x7e82d41620ad) (l 0xff07e83c01c207403801700b005702080e006c014)) (n4 (l 0x15403a01700b0043) (l 0x33011f04001bc0d406102f0160084020) (l 86865109786647) (l 0x1fe0fd07b03c01da0c105f02e8150028)) (n4 (l 3416405) (l 0x1fa0e104e82640fe07103401600ae041) (l 235) (l 235))) (n4 (n4 (l 0x3fc1fa0f107683a416e0a2) (l 16980443356) (l 0x1b00a004e026410e035) (l 3514709)) (n4 (l 0xbf05b82b014409f) (l 0x15607801c00c205e) (l 0xfe05b02a013006102c015c082018) (l 0x7f83d81d40de05702b014409f)) (n4 (l 0x4001840b805802b810403e016) (l 0xab01fc0c2057) (l 12282405028) (l 0xe805c02b80dc032014)) (n4 (l 0xb002000c2058028013404001d) (l 0x8903701a008c03801800a402e007) (l 235) (l 235))) (n4 (n4 (l 0x1e20c1050027413205601c00dc06a029) (l 0x13607e01fc0c004001b80d4032016) (l 0x5501c20dd06c83041740b705701600ac014) (l 0x7e03a01c2017)) (n4 (l 0x7e83041740b105702a00c205e02c014007c028) (l 0xa0020008203e01e00e005a025) (l 0xd005802b811002c008) (l 16980590685)) (n4 (l 0x1820b30568280130018) (l 0x1fe0fd05a0180068015) (l 0x2d81520a004f827412808603a01a00c205e02c015c088036) (l 0x7b03a81740b705a82b0144096)) (n4 (l 0x60828813e091) (l 0x7883041520a0) (l 235) (l 235))) (n4 (n4 (l 0x6d0338198093) (l 0xd4829c0ae04601b8038010007) (l 0x2000fe07103401840b0057) (l 0xb001fc0e206102f0160040011)) (n4 (l 3481959) (l 0x558152087030815c086037) (l 0xfe05401840be028) (l 0x1fc0e806102e015c08c014)) (n4 (l 0x1a103d018806e035) (l 0x4d80ae03e01c00dc06a01f) (l 0x7f03c00fc070) (l 303139)) (n4 (l 1859747) (l 0x5f82dc14e097) (l 235) (l 235)))))) (l 235) (n4 (n4 (n4 (n4 (n4 (l 2023635) (l 16510681304) (l 7449468943) (l 3424627)) (n4 (l 14161240211) (l 0x4a00d00300148098048008) (l 2015464) (l 92919001325701)) (n4 (l 88521357631641) (l 35738356244535) (l 3326223) (l 0xce057027811e086)) (n4 (l 0x7f02600fc018) (l 3375433) (l 12214255651) (l 235))) (n4 (n4 (l 819235) (l 10201366552) (l 16913006656) (l 0xd8050026412c094)) (n4 (l 17046683755) (l 0xe805802a414c088) (l 0x1fc0bf05d02d815c09e) (l 0x6782bc13e08f)) (n4 (l 3178761) (l 3309933) (l 6241755165) (l 10201423896)) (n4 (l 0x6082fc17609f) (l 98966247473176) (l 3557187603) (l 235))) (n4 (n4 (l 0x7f82fc15e09f) (l 1007733) (l 22541666164741) (l 0x6e828413a09b)) (n4 (l 47830433718291) (l 1122313) (l 8255135803) (l 12885721152)) (n4 (l 909419) (l 1286173) (l 0x7882c415e091) (l 0x5b82bc14e087)) (n4 (l 3408255) (l 16040730831) (l 565253) (l 235))) (n4 (n4 (l 0x7883841a20cf) (l 7583965201) (l 1466419) (l 235)) (n4 (l 548871) (l 15906218125) (l 3457381) (l 235)) (n4 (l 3309863) (l 62129454227497) (l 3375425) (l 235)) (n4 (l 62126769446929) (l 3227943) (l 53330676293649) (l 235)))) (n4 (n4 (n4 (l 3691307015) (l 0x4600b0038010006402c008) (l 5436465167) (l 0x4780bc03e010007c02c00e)) (n4 (l 0x7e83ec1da0dd) (l 85771570872336) (l 17114833147) (l 13356253318)) (n4 (l 1335443) (l 53330676293657) (l 12080472116) (l 827491)) (n4 (l 0x26c03801b80c804c016) (l 62126769446959) (l 1946329107) (l 235))) (n4 (n4 (l 0x70828413e091) (l 31339772715033) (l 1900760) (l 17114783927)) (n4 (l 0xff07d03d81dc0be) (l 3506559) (l 0x6e828413a095) (l 3691372583)) (n4 (l 52232909938719) (l 0xb604f026012e092) (l 35737416622121) (l 0x5900e806c0340194088024)) (n4 (l 7449665575) (l 0x7f83841be0cf) (l 3408183) (l 235))) (n4 (n4 (l 0x70828413e099) (l 7584210991) (l 0x1600a00488238118088) (l 958563)) (n4 (l 8523833403) (l 0x7e837419a09d) (l 0x6002d0080034) (l 1925155)) (n4 (l 86871082516496) (l 0x50010004101f00f0070030) (l 1974385) (l 3416479)) (n4 (l 0x15403a01700b0044) (l 1925187) (l 11074084997) (l 235))) (n4 (n4 (l 30239321546759) (l 0x7002600c0018) (l 15906513101) (l 235)) (n4 (l 13087506460) (l 0xe106f03701b00d0) (l 31339638464533) (l 235)) (n4 (l 1677860873) (l 958565) (l 12148170899) (l 235)) (n4 (l 16913399920) (l 0x21c04e017004001e006) (l 0x78834419a091) (l 235)))) (n4 (n4 (n4 (l 0x5b82cc14e097) (l 7584161893) (l 2089087) (l 548899)) (n4 (l 12080300084) (l 0x7002d00c0034) (l 0x15602f01600ae016) (l 10603905054)) (n4 (l 15772155968) (l 33539064504349) (l 1499191) (l 6510288983)) (n4 (l 15034163352) (l 16912613392) (l 70927023726655) (l 235))) (n4 (n4 (l 31337759301653) (l 6510288921) (l 925801) (l 9664495632)) (n4 (l 31339370061863) (l 98966650126366) (l 99517413531813) (l 1335429)) (n4 (l 1597540) (l 0x1dc0be05802bc14c08e) (l 0x50010004101f00f0070020) (l 31337759301641)) (n4 (l 2064547) (l 10403111059) (l 1466531) (l 235))) (n4 (n4 (l 70927023743073) (l 99517749035156) (l 99516071190675) (l 3359079)) (n4 (l 35736342700049) (l 1384489) (l 3187075) (l 15906250925)) (n4 (l 1007723) (l 3449251) (l 0x16603701a008c026) (l 3441023)) (n4 (l 69823216672799) (l 0x6082fc16e0af) (l 15033172054) (l 235))) (n4 (n4 (l 2056315) (l 70925010329681) (l 16107044931) (l 235)) (n4 (l 0x6c826412e095) (l 35738222026805) (l 3383707) (l 235)) (n4 (l 0xe106f03701b00a0) (l 10603749406) (l 0x7f830417e09f) (l 235)) (n4 (l 35737953558553) (l 12013756563) (l 12214689846) (l 235)))) (n4 (n4 (n4 (l 98966515908636) (l 53330676293663) (l 32437673631771) (l 5839052807)) (n4 (l 1958123) (l 11074183301) (l 5973401625) (l 3482023)) (n4 (l 8523833435) (l 0x7e83e81d80dc) (l 4630585349) (l 1941613)) (n4 (l 87421443301511) (l 70927023611969) (l 22541666164743) (l 235))) (n4 (n4 (l 4094042157) (l 15772057652) (l 0x7f02d80fc036) (l 12080414772)) (n4 (l 3490121) (l 99517145063557) (l 1220629) (l 0x50010004101f00e0060020)) (n4 (l 8523751535) (l 70926084186193) (l 0xf107703b01d00b0) (l 6644359207)) (n4 (l 0x7002a00c0028) (l 47832446984211) (l 95118293082253) (l 235))) (n4 (n4 (l 2023607) (l 12819325083) (l 3539285) (l 3473729)) (n4 (l 0xe106f03701a00a0) (l 7449731143) (l 3375385) (l 9664380944)) (n4 (l 53328528744465) (l 958517) (l 876643) (l 0x4a00d00380148098048008)) (n4 (l 860201) (l 0x60828413e09d) (l 2023603) (l 235))) (n4 (n4 (l 548883) (l 6510321741) (l 0x17c0a004f826812c08e) (l 235)) (n4 (l 1171471) (l 69825498701903) (l 5436465223) (l 235)) (n4 (l 30238247673863) (l 10469269532) (l 1677795333) (l 235)) (n4 (l 16912908340) (l 712775) (l 53332690001999) (l 235))))) (n4 (n4 (n4 (n4 (l 0xb404e0254124084) (l 0x7f03800fc060) (l 31339370061833) (l 3506535)) (n4 (l 15101272217) (l 2064491) (l 99516339658901) (l 22542605918217)) (n4 (l 69825364418591) (l 69825498701911) (l 2064484) (l 15033262176)) (n4 (l 6510288983) (l 0x5b026006c018) (l 55528894308389) (l 235))) (n4 (n4 (l 35738221912093) (l 0x7f03000fc040) (l 2751602697) (l 0x1dc0de068033c18c08e)) (n4 (l 95119098552453) (l 16040845519) (l 7449731087) (l 0xdc04e826812808c)) (n4 (l 69823350956087) (l 3539301) (l 3375473) (l 62129722662957)) (n4 (l 2617434119) (l 0x6c826412a089) (l 0x15602f01600ae046) (l 235))) (n4 (n4 (l 92918464454791) (l 15771828248) (l 14967087323) (l 0xd804c8258128088)) (n4 (l 0x29006802c0140088008) (l 35737953558581) (l 88521357615255) (l 729175)) (n4 (l 6510321693) (l 0x70837c19e09f) (l 30238650327047) (l 55528894341157)) (n4 (l 0x1ec0be05b82c814c096) (l 3506547) (l 51129237069845) (l 235))) (n4 (n4 (l 0x5b82a414e087) (l 3539273) (l 0x15403a01700b0014) (l 235)) (n4 (l 0x6002a0080028) (l 0x6082f81600a0) (l 12885778496) (l 235)) (n4 (l 69823350956091) (l 0xff07d03d81bc0be) (l 565315) (l 235)) (n4 (l 0x49006802c0140094044004) (l 31338833158153) (l 1908841) (l 235)))) (n4 (n4 (n4 (l 0x7482a414e0a5) (l 29139004465171) (l 62126769446953) (l 0x7f82fc16e09f)) (n4 (l 6241787981) (l 0x7802780e001e) (l 0xc805c02a009) (l 0xb6057029c144086)) (n4 (l 7315628109) (l 3473749) (l 1237015) (l 86871619387416)) (n4 (l 70926084087873) (l 62129722662989) (l 1677893651) (l 235))) (n4 (n4 (l 2751668233) (l 417827) (l 0xe006e836819809c) (l 6510223437)) (n4 (l 3219847) (l 0x6082c415a0a9) (l 15033720928) (l 99516071190661)) (n4 (l 2064451) (l 35738221944865) (l 3691323431) (l 1532077)) (n4 (l 0x5b826412e087) (l 0x15403a0170088014) (l 0x26c03e01c00dc064016) (l 235))) (n4 (n4 (l 84122371432583) (l 0xa004c8258128088) (l 0xf107703a01a00b0) (l 3288703013)) (n4 (l 2064419) (l 0x67827c12208f) (l 1204357) (l 7449747535)) (n4 (l 10201251864) (l 0x4a00d003801800a4048008) (l 12953452704) (l 11879686309)) (n4 (l 0x5c010007103701b00d0030) (l 88521357598865) (l 0x6082c4152091) (l 235))) (n4 (n4 (l 12215148598) (l 3408153) (l 47832447049751) (l 235)) (n4 (l 35737953443865) (l 3959873587) (l 0x2d806d035019009802c) (l 235)) (n4 (l 3539297) (l 0x708284132091) (l 2056439) (l 235)) (n4 (l 7047258153) (l 12819243183) (l 6510288921) (l 235)))) (n4 (n4 (n4 (l 385069) (l 62128917192783) (l 15906480269) (l 3408193)) (n4 (l 0xda05d0270136092) (l 0x4600b002000c8058028008) (l 0x166034018808c026) (l 7047258153)) (n4 (l 11074117765) (l 876630) (l 0x5b02a006c028) (l 1368227)) (n4 (l 0x7883841a2091) (l 0x708304142099) (l 85772107743256) (l 235))) (n4 (n4 (l 0x1a00b0050024411c08c) (l 0x7883041620a9) (l 0x4580ac01e00c005c024006) (l 0x7482c4152089)) (n4 (l 16107462768) (l 98967321215016) (l 55528894275589) (l 1581121)) (n4 (l 15906611405) (l 35738356211743) (l 15033172035) (l 0x9c04c0254124084)) (n4 (l 6241869853) (l 0x50010004101f00f0060020) (l 7315529805) (l 235))) (n4 (n4 (l 0x7e83c41da0cd) (l 16980476124) (l 35738221977645) (l 9663963152)) (n4 (l 62129856946225) (l 13087522846) (l 0xf007683a81980ac) (l 99517749035156)) (n4 (l 13087801408) (l 3490133) (l 0x66827412208d) (l 1677893637)) (n4 (l 0x4900c802c0140094044004) (l 0x7802a00e0028) (l 1695823) (l 235))) (n4 (n4 (l 1335396) (l 12080144436) (l 2617319431) (l 235)) (n4 (l 99516339626131) (l 3178813) (l 0xac0540294144084) (l 235)) (n4 (l 7583965263) (l 17046986878) (l 0x4580ac03600f005c024006) (l 235)) (n4 (l 3473791) (l 3408169) (l 1925347) (l 235)))) (n4 (n4 (n4 (l 52232641372183) (l 0x7883041620ad) (l 0x4d00e803c01c00d4064014) (l 0x1800bf05d02d815c09e)) (n4 (l 1204359) (l 1859779) (l 35738222026781) (l 0x7e83841ba0cd)) (n4 (l 0xea05d02b81580a2) (l 0x7f830417e0af) (l 0x600260080018) (l 10000343173)) (n4 (l 0x15602c015c08c016) (l 704579) (l 35737953542169) (l 235))) (n4 (n4 (l 0x70837c1b20a1) (l 7047094281) (l 0x7f02780fc01e) (l 4228243495)) (n4 (l 6241869851) (l 10940022812) (l 0x7002700c001c) (l 958515)) (n4 (l 0x4a00d003801800a404c008) (l 630853) (l 12148162724) (l 1433773)) (n4 (l 3277107) (l 8523735119) (l 1335363) (l 235))) (n4 (n4 (l 0x58010006102f01700b0050) (l 69823216705591) (l 7315497029) (l 0x4780bc03e010007c03400e)) (n4 (l 1531963) (l 704547) (l 69825498701915) (l 0x4d00e803801a80c8048014)) (n4 (l 647239) (l 12885426211) (l 10939990040) (l 0x7f82fc16e0af)) (n4 (l 16040452263) (l 0x7802d80e0036) (l 0x29006802c014008c044) (l 235))) (n4 (n4 (l 3539327) (l 1794139) (l 0x7f02700fc01c) (l 235)) (n4 (l 35737953558569) (l 819286) (l 0xfa05f02ec16409a) (l 235)) (n4 (l 92369580261406) (l 3178861) (l 0xfa07b03881a40b2) (l 235)) (n4 (l 0x7002780c001e) (l 0x7482c41520a7) (l 0x6082c415e0a9) (l 235))))) (n4 (n4 (n4 (n4 (l 3514795) (l 10469531676) (l 3506487) (l 548869)) (n4 (l 0x5b82bc1520a7) (l 12886237248) (l 0x5b826412e093) (l 1728707)) (n4 (l 6376005711) (l 0x6002d8080036) (l 4764917767) (l 3440927)) (n4 (l 1810525) (l 0x7f02400fc010) (l 0x5900e80680328188088024) (l 235))) (n4 (n4 (l 5436383241) (l 3556974613) (l 2015448) (l 15033172003)) (n4 (l 0xf605f02dc164096) (l 0x7e83c41da0ad) (l 0x5900e806c03401940c4044) (l 0x5f82dc1660a7)) (n4 (l 0x5b827c132097) (l 16845856923) (l 3178789) (l 876644)) (n4 (l 3288719399) (l 12214632502) (l 16912728094) (l 235))) (n4 (n4 (l 97318390276241) (l 0x70837c1b609f) (l 1335331) (l 15906218149)) (n4 (l 16175145129) (l 0x5f82dc15e09f) (l 0x5b024006c010) (l 0x7f02a00fc028)) (n4 (l 0x5b027806c01e) (l 35737416572945) (l 0x70830414209f) (l 3391829)) (n4 (l 3457321) (l 99516339626117) (l 0x7002d80c0036) (l 235))) (n4 (n4 (l 0x60828413e091) (l 17047715966) (l 18144022470681) (l 235)) (n4 (l 0xfe07783a819c0ae) (l 0x5c010007103701b00d0050) (l 70926084202605) (l 235)) (n4 (l 70927023743041) (l 14161191059) (l 0x60828413a091) (l 235)) (n4 (l 1253401) (l 729113) (l 62129856946257) (l 235)))) (n4 (n4 (n4 (l 92369177608216) (l 10603487262) (l 1105927) (l 0x1a00b00488238118088)) (n4 (l 0x75038c1840a2) (l 3440961) (l 87420906365063) (l 7449600047)) (n4 (l 0x6082f81600a0) (l 88521223381137) (l 0x6082fc1760b7) (l 0x1b00a004c8258128088)) (n4 (l 31338833174537) (l 10200834072) (l 7583965261) (l 235))) (n4 (n4 (l 3375401) (l 11879702695) (l 1351843) (l 7852564533)) (n4 (l 35736342749213) (l 0x7803000e0040) (l 10201096216) (l 0x4c807403601a00cc044012)) (n4 (l 0x708304142091) (l 7584161833) (l 12550824091) (l 0x15402e0160088014)) (n4 (l 0x9e04c025c124086) (l 15772074038) (l 86321931657349) (l 235))) (n4 (n4 (l 0x70828413a091) (l 3473717) (l 16040583343) (l 12148162708)) (n4 (l 92919001325703) (l 0x58010006102e01600a0020) (l 0x2fc08003f81e80dc05e) (l 87421711769747)) (n4 (l 1677795335) (l 0xda04f0270136092) (l 16510681304) (l 53330676293661)) (n4 (l 3359103) (l 0x70828413a099) (l 29140078370853) (l 235))) (n4 (n4 (l 47830433718279) (l 0x7003000c0040) (l 6510223377) (l 235)) (n4 (l 581699) (l 3408215) (l 827461) (l 235)) (n4 (l 12148048020) (l 3162371) (l 0xb00548298148088) (l 235)) (n4 (l 10604077086) (l 3195211) (l 35737416605737) (l 235)))) (n4 (n4 (n4 (l 44531361898505) (l 10469802012) (l 4228259887) (l 3440993)) (n4 (l 0x60027808001e) (l 0x5b80fc07003781a809c02e) (l 98965710602256) (l 3375457)) (n4 (l 92369446043676) (l 0x204042011004800c004) (l 18143619768341) (l 0x60828413a099)) (n4 (l 92919001391241) (l 876611) (l 1794255) (l 235))) (n4 (n4 (l 16912678936) (l 3522845) (l 3375445) (l 35738356211759)) (n4 (l 1368103) (l 12282405043) (l 0xf107703b01d00d0) (l 12953567392)) (n4 (l 62126769446957) (l 0x2fc07f03d01b80bc03e) (l 0x4d00e803c01a80c8048014) (l 0x7f02d00fc034)) (n4 (l 7584211023) (l 1826911) (l 33538661720085) (l 235))) (n4 (n4 (l 29140480991253) (l 53332690001951) (l 0xd8050026412c088) (l 7047012421)) (n4 (l 88521357631633) (l 47832447000599) (l 7584161833) (l 31338833174565)) (n4 (l 2483200005) (l 0x4600b0038010006402c014) (l 1482805) (l 0x25406a01d00b8058022)) (n4 (l 0x7f83dc1de0bf) (l 1941739) (l 69825364451415) (l 235))) (n4 (n4 (l 6375989319) (l 0x7e83e81d80dc) (l 3506497) (l 235)) (n4 (l 0x7083741b20d1) (l 0xf605f02dc1640a6) (l 1543675923) (l 235)) (n4 (l 0x5b827c12e087) (l 12550840499) (l 3350935) (l 235)) (n4 (l 1269787) (l 53328528777241) (l 29139809902597) (l 235)))) (n4 (n4 (n4 (l 12214517814) (l 3408225) (l 1302559) (l 16980598971)) (n4 (l 3277083) (l 1532067) (l 16912810024) (l 0x7e83841ba09d)) (n4 (l 0x7803800e0060) (l 0x7f83c41de0cf) (l 3539303) (l 1630403)) (n4 (l 1946361877) (l 69826572574767) (l 10469687324) (l 235))) (n4 (n4 (l 62129856716849) (l 10403094675) (l 9597689991) (l 6510223439)) (n4 (l 35736342732825) (l 1543626759) (l 0x7802d00e0034) (l 3473719)) (n4 (l 0x5800c205e02e01600a0020) (l 17046683715) (l 12282388627) (l 0xea06d03381980c2)) (n4 (l 11611185293) (l 11275165736) (l 0x16603701a00c4026) (l 235))) (n4 (n4 (l 53332690051153) (l 11274616867) (l 2056371) (l 3359063)) (n4 (l 0x5c010007103601a00a0030) (l 69825498701855) (l 16912924726) (l 7315365933)) (n4 (l 7449485359) (l 0x4d00e803c01c00d4064024) (l 35738356260897) (l 0xb40560294144084)) (n4 (l 3691405331) (l 3691421747) (l 811075) (l 235))) (n4 (n4 (l 15033204832) (l 11275624488) (l 1450033) (l 235)) (n4 (l 0x4a00d003801800a404c024) (l 1417261) (l 52232641437727) (l 235)) (n4 (l 3408231) (l 3547567) (l 5973401625) (l 235)) (n4 (l 3244331) (l 0x7883b41d20b1) (l 4094009381) (l 235))))) (n4 (n4 (n4 (n4 (l 3473761) (l 84122371432581) (l 0xf605b82c814c096) (l 0x6c8284132097)) (n4 (l 11274838056) (l 1925220) (l 0xff07d03b81bc0be) (l 3506533)) (n4 (l 0x26c03e01c00dc064026) (l 31339772698647) (l 0x5f82ec16e09f) (l 0x7883b41d20d1)) (n4 (l 7449862223) (l 0xc2051024810c084) (l 10134659219) (l 235))) (n4 (n4 (l 13087719478) (l 53332690034775) (l 53328528793625) (l 1007715)) (n4 (l 69823350956063) (l 0xcc056024011a084) (l 0x7f82fc17609f) (l 57728186064937)) (n4 (l 860261) (l 14967070931) (l 4630683653) (l 1843297)) (n4 (l 0x7802600e0018) (l 0x5c010007103701a00a0030) (l 3457383) (l 235))) (n4 (n4 (l 1155085) (l 0x7802700e001c) (l 0x5900e806c03401940c4024) (l 0x50010004101e00e0060020)) (n4 (l 0x7f830417e0b7) (l 53328528793617) (l 3162411) (l 12885450816)) (n4 (l 16107044964) (l 3959857203) (l 0xb604f026012e086) (l 0x5b02d006c034)) (n4 (l 811059) (l 0xe106e03601a00a0) (l 0x1c00a104f0270130090) (l 235))) (n4 (n4 (l 0xb604f025c124086) (l 10940039198) (l 0x2fc08003f81e80bc03e) (l 235)) (n4 (l 92368640737296) (l 0x2d807003681a809802c) (l 16040468655) (l 235)) (n4 (l 6778626117) (l 6510321755) (l 3211631) (l 235)) (n4 (l 12080930868) (l 10604019742) (l 0x4700b803c010007402800c) (l 235)))) (n4 (n4 (n4 (l 4630814725) (l 0x7882c415a091) (l 5436448785) (l 0x6082fc16e09f)) (n4 (l 12953567408) (l 2089207) (l 1597603) (l 3227907)) (n4 (l 30238247673875) (l 1318945) (l 6376104027) (l 16980590812)) (n4 (l 59930162274341) (l 31339638579221) (l 12080021539) (l 235))) (n4 (n4 (l 24740957921293) (l 3375461) (l 0xf0070034419c0cc) (l 0x600240080010)) (n4 (l 53328528777233) (l 53332690034719) (l 3408201) (l 30239724216359)) (n4 (l 7584161893) (l 31339638497305) (l 86321931657363) (l 0x2fc08003f81b80bc03e)) (n4 (l 47830836387863) (l 1712209) (l 2064470) (l 235))) (n4 (n4 (l 3424599) (l 1946329093) (l 31339772813337) (l 0x6c8284132095)) (n4 (l 3375413) (l 3556941829) (l 0xdc050027412808c) (l 42333143965709)) (n4 (l 0x608284132091) (l 55528088969221) (l 3154452519) (l 3408241)) (n4 (l 1564735) (l 0xd80500264128088) (l 0xda05d0278136092) (l 235))) (n4 (n4 (l 16108036264) (l 3557007381) (l 4228341811) (l 235)) (n4 (l 5839118407) (l 6241755205) (l 11275108392) (l 235)) (n4 (l 1351717) (l 0x7f83c41de0af) (l 7449468967) (l 235)) (n4 (l 1335403) (l 16107044899) (l 50029859676187) (l 235)))) (n4 (n4 (n4 (l 1409359877) (l 35738221977629) (l 4228358203) (l 2751537159)) (n4 (l 31339370061861) (l 69826572574799) (l 0x60027008001c) (l 7047012391)) (n4 (l 17046683734) (l 0x7e83841ba0db) (l 53328528793629) (l 0x58010006102f01700b0020)) (n4 (l 53332690051105) (l 12214362166) (l 794713) (l 235))) (n4 (n4 (l 3227913) (l 16912711708) (l 0x7e83b419a0ad) (l 34638441930791)) (n4 (l 11274993704) (l 1925206) (l 0x1fc0c005f82e815c09e) (l 15771959336)) (n4 (l 22541666230281) (l 69827243663455) (l 1335382) (l 16107044950)) (n4 (l 0xe80548298148088) (l 16980599003) (l 0x7f837c19e09f) (l 235))) (n4 (n4 (l 6778560517) (l 10469859356) (l 0x7f83841be09f) (l 96217938927759)) (n4 (l 0x60828413e099) (l 0x17203d01d00c4032) (l 0x70837419a09d) (l 0x29406a02d0138098042)) (n4 (l 3506473) (l 0x4780bc03e010007c034016) (l 18144022470673) (l 47832446984199)) (n4 (l 319523) (l 0xf107603a01a00b0) (l 3473751) (l 235))) (n4 (n4 (l 7315234853) (l 0x2ac05e02c015c08c016) (l 0x1a00b00500244118088) (l 235)) (n4 (l 0x26c03e01c00dc04c016) (l 893035) (l 12885606464) (l 235)) (n4 (l 16107044971) (l 3556941843) (l 6241689621) (l 235)) (n4 (l 35737953542185) (l 16577798361) (l 7315267629) (l 235)))) (n4 (n4 (n4 (l 0x15403a0160088014) (l 0x5b027006c01c) (l 29139004497941) (l 53332555816989)) (n4 (l 16845889723) (l 0x7883bc19e0af) (l 3244397) (l 3252619)) (n4 (l 0xff07d03d81dc0de) (l 35736342749209) (l 5839052807) (l 2483101701)) (n4 (l 87421443301523) (l 30238650343447) (l 235) (l 235))) (n4 (n4 (l 17046683683) (l 3309861) (l 0x29006802c0118088008) (l 0x2fc08003f81e80dc03e)) (n4 (l 819267) (l 0x4700b803c0100074034014) (l 1089541) (l 17046683748)) (n4 (l 16980590828) (l 0x7083741b20a1) (l 1957999) (l 29139004465157)) (n4 (l 1925283) (l 0x70830414209d) (l 235) (l 235))) (n4 (n4 (l 0x4600b003800c8058028008) (l 12550856883) (l 69823350956079) (l 47830836371463)) (n4 (l 3539287) (l 0x7883bc1da0e9) (l 0x70828413e09d) (l 31339772813353)) (n4 (l 0xe805802a414c0a4) (l 86871887822876) (l 0x16603701a00c4046) (l 0x58010006102f01600a0020)) (n4 (l 3490135) (l 811043) (l 235) (l 235))) (n4 (n4 (l 7047094341) (l 7584096337) (l 69825364418639) (l 1106053)) (n4 (l 16913268832) (l 1777753) (l 55528357437477) (l 3539313)) (n4 (l 0x7e83741b609d) (l 0x4600b00380100064028008) (l 3391845) (l 3277079)) (l 0x420050018008002400c004))))) (l 235))
set_option maxRecDepth 524288 in
private def pNeg : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72e12d9ac13a3a0fb41258ed88347068c39241dbb61a076a12dc43104b6072c1d6852d04b6072c1d683ed1c1a2b540b29205212a2ff4bc681650506221416a9b551b4a0dc40dd4283af1a22147f29c2505b64ed46d282828397096c5a2824b04ba6a7416281cb1432084c452807503f647d484a823d2a5a1cf461e8efd2a2a086c43e851521ca1af420682f2842747d42968e0d2a5a5454e1691ad042628f415d8604842714b484a8bfd110a369410942bb910a3f9415d421383762212129d51d04da32920e5c25b049647d45a28ad50396094c109978884a72b5412582c5353a059484a993527ba2ff49729b0504667454e9285f505b507ae6ca95ec8397072c12d824b23ea2d140f5823c8397096ca36824b058a072c9ee425b841a096a16dcfe5384a493212dd0a5212a5d940b2825b05b60fb404e807509d24c54c9a92e52f1a3a540818da51fca6c34846940085b7096c84a8165147a4294bc682db04964f744468c15058a094c12a8125310a4b94d829c251fca6c3492687b104c5096e84a8165147a5d9485282db168a50b412d83ed013a01d48728d390326103414e9935241a21f415a82f285f74254bb294ed2b5a13f4e1e991534da4d32179c2e31d29096e12593dd111a0b1412d42ebb84a5bd2171cda5361a4ed49229975027a4f146a290d5382a01f4392970d1ab90b6e9089acd04950b4e846830c83e7557457e979d017a07ca165c985061906eee128fe5276a19b4b0a81bb32e90b0ee3697250b690a2e27e9c3d099a33f49a69b452a59074e2da99350b7a45d41519ca485671c9403e861505274b94bf4427bb4ca4e12139cb711d59068e0d18d4c8497092c0f18273041a425412581e304e609ec5a28293056652b4dbe81d2817703ecd86807c83a7059451e97651c9a074c05d828a85777094a74924d07f10a2ebc6828b0f3a239412292f531ca7094926969d34ca53a456281488517059451e97650515074ee6a8dcd03a502eea9281bc856705941598e948557558439a42b382ca28f412582932eca078c13d8b4505660aac0b280752f1a02ea155c1ad168a0aaa159c1ad316a0aae0e99d1c852705941498b588547719427e4293b6fa0a4a14dc06325290a4e0b28a3d2eca2d147f294dd03a60912145d4ed216a074a139c273121a55b413d978d168a42545fe852d1fca0a2c70694ad36fa3a14149873d10c246b4e1695152b8a2f840e98578852752b47f28bfd2f1a38e4336877d002a60349269c2511090a2e84a852d17fa09ecbc688851fca2d14e128da5276a02ec742821305aa4934141d945278a381445e90fd1f1a585205ddc25276a6c3405d427ba14a09ec90240bb817657f4e9292bd0bea43f431a924c84f70834139d56d168a5d9451e81651c1a6df40e98e848497078ca36820d04964292135c00b0e59092e0f1946d041a28542a6824b2eca28f40b2888d27ba3054a569b7d264a082412d825304aa0494a38988525ca4fc48a290f5361a3f9484c8263a1aa08ca129d1ad04a5096e1068a150a9a50b469c825504a71034bc69b051fca7094926969d34ca45a2125c1e33021090ee3a9a248447052c87e421382ca084a0f1cb4503c6088cd4890d8847772b46ea93cd29d9072eafa8165240a5e34d8280cb384a02b47f290fd249a35c2111ccbd03c6088c0e5932505aa2b54c9a92e529f216f40b29205212a5e345fe80ad140a1c54d328c2d04676c140658da500f9072e0e58165197a42545fe80ad03b5072ee268795168a29c413699fd15aa072cc9a422b9b4a4ed403e422383c61d22109cad504264072105d1950cea082a10dccfd2f624dd2105c20b00f9084e0f58bd484173704526420383761cd20f9d0652f7a18020f1c8a5197a2d140f19d1d21b21d9405681f283f75d9451e81ad03a7074ca7641f380ea3f949328eb5035a4dd496c80751fca4994cba93c51c0a040c87e41e38f2a2d140b281e315aa40745ea81eb0eca02b4a168165212a2ff49ee8fe50cda65d49e28e05019643f20f5d83d19222b54c9a94f914ca58740e5c1cb3999078e0b28cbd015a42545fe824503b73f943b280fb31ca43f4e128da505ca0054d0e980d2c2a6d5492641d3b26a29949e69d2d39da72b4a96823d2a2a4a120e5cefd326a53b4a968f153a5a4f320e1db6d0e3a44720ddd3c5117906ceafa867505ea0f820d5d11d00c646320d1c015343a72920cdc2dd0fba4f720c9c51507da17b20c5c50d10f9060e39e83dc82f736948c64173999a0f720b5ca352aa1058e8188a2082b701f46e0415380063f320a5c0032579050e2868ea882774ed4422976c826727f49da884502572cd4694976c82471eb428e411b9a522cd2089c27d2bd9042e8da925482074ed474a40fba76a6392079c4dd104903ae75e92d481c74ed439240db9eca2b645568be135a9034e6fe996081974ed4d8240c3afe2531205dd60d0f5a5852021c3cd008502cee929d150e4902aeb06961481475db4578409bbafa0262049d6b51e79022e4ce8b4d1c39020e466843480f722f43d84073842a34c2035d61500fa018e9c29a651859016e592814d1299014e96286b10479012ec52829480875694c9a403ba09a2752019c40523c900ae30684f5396a0142011dc252af9006e23e921d314a61b2009cc551b6a68f49a29a7d292a1fd43a68aa0801774f4001dd252bf9) (ReplayFast.packedGroup 6 0x17ae21586e527f210ac3c445e388561b9429d85e31e9a27d4d6e816505ba17ac7d08c3d327a715429e8f0108aa0e74566850d137a46d49de93b5005517ae16e89f535ba3b549fc89550aa617b443692488bc749d421586e513fa14ec5fe943908561b944fe9445359a42a429dc53b159a49d40a9d0950a6713cc1f9457b8daa15b4abe454bb26a10cebb290948a7710a4a268b0d071a10ac37282dd0c1a06e4214944d05ba5924215d275358251342158e4d071a2c34566820d0a764252215dac1289a10ac1c6820d212a588485295ad362a0b74d868fe5086618549de93b51b4a1c9486a93710f6219b460e82da88675e3478e85c518ca3af4e0e8ed538ca3d34b46859509ca5d747b48b94885710ac7f044038e7a1242215dac1289a1854d3a845508562b346b289bd05ba0a446e890d5183a1ec416d93bc885727d4d6e83c288770834c424463a9e20a9229ddadd041a14eca9282fa8a7713cc7a6446b85aa50b4698430bab3a0c2a265c4cb365a4f94abe44cb899675f22e5cb4516da39b46268bed0b9611ace6e8d850a7601d4b5e846307f610ec22e81450856100a21dc3f3212a2ff430a8bed244a4e6444081fb24f2645411e85b52b8a4b94d228da50875118ea6e8add08c514ee2359cdd0b962fb4a6e8add168a0594b5e83c30a760f6c84a8c3d348a11745fe8b75028a36942194463a13a15942319a4488d72d14e4e87952d7a3044279d5ad2eca13f42c884f329d9118e75c9b6487b748942c184fd322a53e22e5d3dd184a2fb4bd680ad0f5a172c22e8e6507b673744fe902d08c66b94246829d08d50f6e9ee85cb08ba39945f687ad015a5eb46128c4d1cda2db4a9283db0a961234a56857a87b772743ca807534b1172e5f687ad2f5a4f742e59cdd07b6185429945cba7ba172c51e80ad2f5a3094a6e8add168a5af49128d890b0601d4a568153348a176c2c5929d27322df415245db9b7a041415245d3b2ba03322e5ca3d2a6a1e54460442b918a51d4c06996127421cc421545c3a95a4e020edd7cd03b516ee0ed95ec8b67287475c98c48837369420d45ab80064a52221d2a53999118e51a9965228232647b4846288374894e1e8615016511ae6d2846b131a4af420d86790006110a091d3550245168ed269c25295a0fc49264153999a054a26dc0030a35054e73e8bb8896777e47be84b302a658522bdcbb90bca36949da87ad0ab634f42bd93fd09b621c42768bad0c51136e5dc85e5276a1eb46d29c250ab634f42bd927d10e22eb420e96a535ea000ce48929509b611aa2bdc7a12ab215ec412454ba94a152a2cdcbe526da46622c9d2b128e9162e2368a9509f9160ea7c9d01043515eebb889e088672b54a7c9d01326a086cc8a92e5086625322b9c73d047915aebee911c8ac752b4e129a4d08162d94926455bb84a52b4b0a81533ac9154e3588d2082d705ac6fe454bb57a63549c04543bafa34a418644d3b80a60d229dcf0129f214ec93c84d28a7760f411e4533af625af2295c23b08d9148e63a91888a372f74ab292948a2716f4e52450b8e7a4672281d7393a825f241bd44fb8aaa7592279ca95043512ae5ee84aa89d710b494a44e3b84a4a5226dd6cd094512ee34684ba89a7299410d44cb83aa1874abe44c38aea1a5417544bba82a4932259c75d3bf27592255d5652239128ebee826289375f74249cbdd1d62122e6f68262890756547b2852488f748d4b72912488e77094610446b815a4ed41864463815a27f41868d2d0c7a0dd222dd8bd06aa4972229d87d35d1112e59680cc88875634bba82fd1cba01f4b0a8ad525ca16f44a2443b9cfa1722219c61500b1108e6ce8724885723142158df1166a75f44f28be5109110ae2158423220a5994090442b887a58b46aa44239bfa2094ea6962d0bca048215dd199190a0aea20dd33102d265846fe882509da7534b16868d2b9a3d64efe44139baa5f62205d4ad05d5100ee1284e5295a5bd211dcdd5047664d21fdc94d387a45d4a76993514ca645410d43f3ab5a5d9427e9c3d29da13341f543e38cf20f8a1f5d91503f50f8e6d2872487b727f4056902d0c5a30943d4811b116216b431e93311a59046e08d830c87a719d4e5a43cb8b6a0a0c99e43c3878254b4d6a92791f5a11b411dc23b1baa4d821ddc6ad242a6ac21d9c361031a0daa1d5d3b535f90e8e91291891b1a44d4c36404b8e22012a1cdc85d11b90e4eb069ca4838758340e141bb893a06ea1c1caed07050dee0e6837a86e71fe41b941db8ff2076a1c5c6fd247a73d21c1c3a51c390dee2628e1c86e729b470e436bb42a38721b1d5d528090d6ed3e8f8486a769f406e4333855a0cca195d34506550d2e6fa88d48677351419d43439e1a2d7219dd80516b90cce7da9b5c83271bb40c9432ba63a7552009ddf90025014e85a8052864743145844133acba04ca11dca75047505ce8d6817286371af472842db893a0b6a189ddf90e990c2e2828a54860777e43c64193915a6ad2131cbdd17390aee5ee93ac85e742d4eba421ba16a4f320fdcf552699084ee269a2c83b729b411a41e384ca0e52141d0b5089a1bd49e6424b95aa56940ce425ba76a50320e5c1cb04b632f429681cb04b632f43ee9b7d1c1a0594d86824b058a0a0c902425b84b6091412d81cb1d0a096c1d681e3201a076a0e5c1cb36fa6b043ee824b1dd1)) (q (ReplayFast.packedGroup 6 0x504bae9c9107f22464325821c8ca7194c8e285bb043a0a022ddce5d05f639b45fe82c3299a4814bc69a0112320bf4616975d301a064407195e102ea422217dc653238a0b0c1c446539cda0b0ca6689fd388a68e41c082c3299a5dd41da978d39127244bc6959105873974e4e82c30ca639b2161c2c320020b0c75e88e1058639741da81cb2a92072c1618e5d095a4254ad68005147a33d4a569c611d7a0becc3842c3858639741da9c29214a5e34410948d0e320b0e72e881913e24ad44208ed501026bb473689f1256a4b841be8bb532c219e48988f1d187a0ed4afa8569102a4df4dac82c285f70bec72e8e6d0b767114120821d17f25d74e4883f93402192e32592c085f739742dd8e6d095a53341368f2505f62734d868d6521420bec4e68d65361a5334329968885f7533432982fd093a56341da9b0d05f636948528315043a09842fa980d0cf257848c087252eda5a3430a8ebd1daa2e9217dcf2505f5194e3298da505f9194ea66820d256a63c45da8679095a2ff4ac6865305662732005d29500162e522ddc5bb0959194eac68bfd1cda63c444a97088c97127417e45bb868239742dd864a81b73f3469645bb9f8a23d4bba83b51d923c94d649b1d1cda7124ea08951387a23d47e289490faa18549e486151f8a081430685bb15520ed4e048cf5147a076caf645bb9e4a399467a8a3d0b75192e1a0864b01b6093469a8c9512ca70f4aec84fc815740c464640db8c9606041a08f251cd216444e68f252dda470479296ed0c2a6414d6a89652e7a036c0a8821d2b5a42549028bfd0155192e0c083411cba192c24094b5049a5d948ba88f1299a70f430a88d9240a39b417e821d1b4a194a325db1d03020d0472e8f25076a61a472e83410302192c30a85911112273232dd2250bb5192ed8e92890c9623a2055d78d1aca56343928c2d04f60bf4bba958d0155194ebc6958d0c1a1c9486a87b104c1192e9749b1d0b2227346b281e90fd235945868f75091a5dd4ac681e5070a605472a9845076a7024392916521aa19e413892b120621ec4bcc96f110ea5314d728e292d5a0c94e2e914d1cb22dd466e8cf110e277f449890cd112a3684ea89a0d06261274abe46438c9a0d9231dd1ad12aa517466c4633a6e20502311c50d3a6a702229dd07d1aa9024ed028092858730f409a8825171113cee1284bd223905eeb2e817a87a73e541e945e38bc600d4279838d2cda2b3486c8165212a2ff416e85392f1a4ef47f28da5276a0b0c97280c50c7216f40dd44f38bc600d42798acd227a51340b2853b21290b0e03e90d5185a4dc4e4882c28a77178c01a84f3159a44f4a268165240a178c01a84f3159a0b745fe978d277a4ed4e128fe50a764af45da82c3a1fa7314336462b853601f2279c4f3212a5d942c894ed0c5654b4e96821a8c57178c01a862b289a0b74afa82c3362a2d54311462b89e610a22f9d4f9387a2534ad69875322a75e2279cbfd05866c542f1803535ba0b74279944d02ca53e44c8983d286a17b423886bd0c4654b2279c2c3362a0b745fe85e3006a2d543119ad509e649d2311c6230dca54542f98fb889e7178c01a86230dca0b745aa944505866c545fe89f535ba47a45f085ed081a56e41be9961078617ce31186e50bc64ce2161c6230dca588451e89f535ba49d49128b810515188e3118a3d058617cc2004623a7f217ca161c5f305864fe22a1cda5384a127430dd3b500d50b0e2f1803521b20e340b2966d159a2b542f98ed513ea6b74e749ced18d259442f9c5f3071a6b744fa85e3006a0b0ce20861b362a178c01a8543028a49d47a6862302ca513489e84f31599188e84a9c9d0bc619122a1c543277902ce4ee97488a87150ce4e85e30d31150e9da978d3ab2150c0598f4c89a7077424940b38be60e3430a85e3006a27d4d6e9275129a70f41fd8ff5152a61d4566823d08da44f47a2944c8a87178c01a89fd3afa150cd2a9cc501650fae2d28a4c8587178c704461b8be60e342f1803513ea6b7430d944d227a2b3451e82c3170249d21e9d3b507a50b0e51e9c9d24ea48949cc888105860faca7642c3af62178c4fa9add1baa5694e3c8c6d2b8a1ac4c8a9279170a16d41e192a5215a5c74e66965533fa0b0c85e84d28c3717cc54846138f620b6a2f9c5e3006a6b34b3690d9159a17cc7329b1507b649d22f9c5f30bc600d493a966d159a184c30a83fa8c27178c01a92e5118a3094e2e88750cf205ec9de45f38bc62ac2059d3712be1178e2f192748c0730b413d961481c73694071442b92aa0e444b8453b9b4a19e4001807d274a58522f1c5e3071a14ec21586e50c063b545fe93f9244a28f49cc9c3d240a11f4e3286152f1a53f45be8f4d0c5a27f49de8b951b4a4ed40599d3c83474ed40d146038c06178c1c6853b17fa10ac37282dd0be61902305c09121a9180e39e85e3071a14ec5fe842b0dca0b7487085f3b87a18549de85fb9b4a4ed40598bb5032117ae6d293b50165178e29d8bfd08561b944fa9add0bc651342f585fb159a17cc16e8d6524ea0444d6a952d0e7a3eb4794861506f21a142f691ad248a2ed433c8725276a4ef22fdc42b0dca744429d85e3289a17ac5fe82dd277a27d4d6e8da5276a1c9486a93712b7246b42f6835d078649d22f9c35d0bda715422a85eb0bc6513429d8bfd08566842015d1ad08b1) (ReplayFast.packedGroup 6 0x1b4c7ac47738da616c23b5c6d324411d8e36985988eb71b4c0e441f38da607ca3a9c6d32c2a44748b69c8d0c011d2e60486088e872e5474e97dd05751cee5aa8ee53aba1caa399d1ad1d211cae36994588a47148cbd88c5d34da140e50e85028e3770944ac40abb16a6db405596148c073f9493283050cd90a4e149925d0c061c6c90290a527ba28f45fe820d111a26d47f2850d02822ed433c80e336091c6ea36829324ba19d43018539182a42945fe93dd1fca1f24195cbb50cf208ca301db05062a0e34bc6829324ba54940658da50c060cac366850d290a1c6c3958c2d04666c349ee472bb84a6c7413d83f92c2a4a549fe9c65092631942b69225111a3bb4abe4603b60a032c18a838d2f1a1854195d3dd09473694e129b0d01c6435461687b1392209ec339c6732c291c8ebf082da85270a4c30a9a75136a1c8c29c9205214a2ff40f093dd25ca483419584a28e475e3418a9b05019670946d2965d07c617d43918f0129f24b942de860339691c8ed82838d182a52b416d93dc852770f4ad6828107f51c6e97289b50e3651b433a829338311c6e4da854b841a152a389c28304366a3499e932d26fa5cf2251cc1528da2d5422c870b9b4a6c12195c445142a3b546068955111a095451e8d890cb66be2381db0d276a43a22b1dc25295a6934eb283f5081614142b19445058662d43818c8d2c2a44741a697dd09860cac9828b40865745b424944c38da6102c282960d1eea130ce1294ad349a62d4b98832b1bda1c2ceb283f50e063234b0a911d22da0d342514703a88a0b0c7ba90310e060174db6470b8da652b4d26960d384a51141618f75316a3f3405a842100064864db696150c4a527425d93d51bc1130e20594ad349a130cd1a93508e0752b47ba933120621c0c1fa80e51ae91c0e36994ad1eea4ac49989031096218941fa9b6d1aea415482e93d509763e62335c66b00f91beee12960d316a5852379c6d31e31110ecfe826d08851b6e96294f8837736940dd440bb49a102a2adda4d0ab5070ec5a81c285772f7415d41bbb61a06ea1c9d8b5072511ce25e84728d6728f46c6452baa82198e33192b48da71b4c5b641e3a9ca3d7478281e28687681479e46d3b61a1b4cb1e8d65068633442958d6d0da658f458686b31b3114ae29596050db638d419686d32c7a6c9488a88ad0eba1accbd446eba3ea08f2259c06301c514ae0b286b3240901ee8268b8503f51b6e369963d3bf23684e1886da86875e343ae808505b601ec1a146db8da60ac2371c6ad066a24b2351c31d01051b4e369832c8d7746d459a46d396da1b4c4ba86bb312a1a8cb0288ad0eba1b8c71a86db07da35b46408835235a255411886e31c6a1b4c4ba86a32c0a1b6c1f68d6d190220d4d9291150e7a1d1411e80fd24f2489451e82a5273a14aa36dc6e31c6a1a8cb0286d312ea22b43ae86db0c4a07048d6873d106a0a24456875d29b203f451e84b321291b6e36d86e88dc71a8cb0286db2f1a1b4c61c46db8da625d435d97688da71aecc4a875d16da1b4c90290a5147a2ff407e8c0d1fca5a34bae83f905b60212369cb6d0d7662543ae8315010a3ef4e2282db1fca27f4c0695e102751aee35196050eba1aec71a808516da0b6c7f292652542603235dc20d0d751b2ed3681fb09f91aee5b690a50d6759c42fa80032f1a02146d283428d57063476286b48be76ab4b2c43439efa77e434dd3b52c291a8e351832c867703c492646a395aa64d44088ad5222a6c94c9a86a301fa0cec34d920d1c6a0d0cc4a9a750be51a6e3518ad5222a6c9434d99353a0253b40b280fd06764074355852b3a5a1acc13686bb1ada02149728de50d966b04c4a8e653a6a14346d2909517fa01646068b6c8d972b54c9a86c3ba02733235dcad5326a74040b29b25222a4254a9685f3327a110a359cad50d3653b4e80993502ca1a8c07e833b203a2404355c16515aa6c9488a92c5031a11b49c881db03d709f40f546a395aa4454d9294ed0e224b141ed433bba022b54c9a961d2722175419d88348d37059426c8b153ada20d407e942d02ca2db40428a41081a1d7434d433ba85a1d743568e3516da103404292650d350d0e0428b6d181a05947be9b25222a22b46d288c5068650b435e861909b220d439e941d1e0260f423692e51ada309473280590c2a0cb4a7c991513aa071419d9d4523390d0e4628c0d068607141968f01387a4b9430a84588d373f9416d81f113b90d0e7be88ad0c1a30341a1918124891a4e6fc91ad1fb112ce5fe820d312a2db419492051efa77e4456875d2f1a02149da8da509665854582908d191a6874ca692b131f2189413c807d285a20d49728f2d12591a2eb9888711bc224c4eae9c0106251a0e8da8b1d3af914ee8ca853a8cf716d4952952c8af743142bd467385b63f94d0690fc88274a7420945239d4a148a331c663299a6b0416146638cc639b2325c31d1a61198e17e860d093a0b0cbba83b50cc64dc43d881412d1a19b4325924c8cc70ed486a88bd0cc633d40a08bb505865dd4ac68da508f201f494a96150c2a4b942569c650b7a18e463289cd038a19ae0aa8c708cc722f486a97752b1a12b49128da508f216ee94a83488c9733d44aa942d05aa1ae46e246539b5a4b9449642fbba6a53122d5c5ab17690b0e16194cd1cba0ed417d8bfd1cda194c51e8fdd19ea))) (q (q (ReplayFast.packedGroup 6 0x2bae28691ec8f7700f48a687ba95c74534e868d7494172b5450594ec9577185435597b121091aae56a98a5063a14044fd821514c61aac55d823c88c76294c1694e120d245d4b6e846295b71b1446e8a4bb8aa298a025c1710095268e4d1932514963054780932495a72cf43c146ab863a08f4bf68aad0d55218e431946c955764d48ba8aaa8147028c03e4acbafc201f2561cefd14e52aee556982894174ab49628ae51416286a559d7e10e352aae99e89d52dca55340fd4aa3b1ca22544424a9bb84a5852549d6c5216a6d32545cbc5229a1e8a2a9cd750aa62de2541c4bb0a211aaec52804b368225f49f68bd5261a1aaa53dc105368129cea969ad5286a0802365d52d1ef25fb493c8201105261d43654053886216d4c9a80531baa08024d1cc150d5a30540c689a294d76c44d184a63aa5a2ab41749ad494b7075420a976c94a751b43029c2d03a230c24a5c8cd1295116e22d81951eca2892525d1452da1290e21883c293670ff44d98a44947763543d14a33b10a44623c1c66327aa1e0a505d2151415012e404804a945720247984a2390122e022c5c8090b150f0e40483c2943720245e040539012014a509d62510a5282e3569cc09407629418e8d8c93f75b14e268bd493e73a54d82981893d73b7425449c393866c124d1d325134630524f1c1f534ea21524edd8a51335274e74a81f535fa61647ce49cbac1a3dd4b9a80129387202474a81cd1f4214724dddcbd233a2d94232884893673c0470697151c9a2b824d5c5452aca5bc24d1cad5364113ee02e84fa90a724f4366948510a5144e4a682b938ca144a285d5ad038a142c14a499b863a0a524c5c8dd38aa262a431ce8501aa218c3024993877a214a4c5d20d0795248e491894293071a94e5e497b9e023a524b9d4ad08163f04282885289d71674275872492d724ec3c5947d0cd9258e379861092b757a43bd9dfc92a775743c9494bb07a10d24a1d17d0b1a1e8a3d9c9e516690d4e1a987b292770c140da878a926716346e4492b9a7a0574b0a4923a7fa5ed4696491b8ed64932489c895276a44823f5c7eb0f65170e24685c292175834c5a8d7482d705acc8e474bb88a1d2a481d29502965db247dcf95112a4482479c5110f361612475ce2d11611d2e60684e513fa4314ebe874b34aa627432448e3a25204ea0d9cfe50365236e3b284a291a72ed4bae800339220fe4465d295118704ecbca871a8df74ed437d488bb49a52b4b0698b5111522ee5e2914d0f5522cec6a87ca91575e64da4841c91471e4c39586cd290a42e244dc1cb0bc5224ea1e87ca9117130c1fa4883a76a128a261da4d384a58347e68003223a02d43d8921908423dd4e108d7512da6dd4261487b947a0a92439c6151ba10a2e6768852809734c402585a88f071e0c33445539aea41b42aa87ba8447088c94a486b950a5c942be48638a5a2434ab688630d622214ae29c2d2732645418e8e0d2f6218548d6886b18ba26944aa860d1b4a116497285b490d7218c4358755121a55b43589399322a6d142a997b1099a489484a867b051642b2435d399121a55b443186b1322a6d14bd884cd147a462484a910d2a5a19ec07690ac90c728f49cc97b1099a54848ac8a988aa728f46c4890d2ada3cc49cc97b1099a154ca90915890b730346d287053a8a2a9433c9b0127424634392968d248a05b4a4e859d27aa50549f288538f16212230ddc250c35212e8fe9cbc908728f48c4483b8f660d6c7004833986a19548aa47bb862620ae3cd88fc8937709427284bd0b01200e03e87fb1091202e40585391cca219414e880303da09c4a62881b062a5e34b3686631d9a2a949d0870500062dd4b2e9d7d257263d44fe851d316a709434493b509364a52369c2d52b69202e7328865053a200c0f68271298a206cd68481397da583416e48039cca2dd414e9cbd10ca27048ce83251006597440993a5298a613440586790a55204eb2e8803053a39945ba919d064a24144e09cbd369221945c88c590cc62c3440d880b1d9a39945ba829d397a15d4331919d064a27042828865137a377459e88130da613542d687a310624bc4ba8879a90270a747328b7510ca72f44e0919d064a198c4098af916ea72f433188131bba26f42ba91f50a0a53f40c8882b1dda1d8413a83b10f763ec2415cb3d1bba26f433185050ff620ac63c48139bba26f4282837d26e220c4d2a9d7d25726cb4409482b8cc61e4c3c18ce0902721241d8881290474f5425d879b0b0a380240dc7dd0bc5202e8ea93a12b0a71c42829c5d3afa4ae4d9688490762202c6ee88138ff65d42405dcfd2e1a20b46ae996d15ea1e2a401c29d1cca2dd48ce8905369221947b8966d0fba178cc0094d50cc60c944e09cbd1006202c18a965d1cca3b348ea93a12572526428e9d0d0eb5202e7329b49233a24147b890a51cca3b34c26867917fa01f458685390205200e14e8e6516ea46744829b4910ca3dc43ee85e330025354c96965d053a39945ba919d064a72f428285750f5659b433195c88da715d42828e6509aa03d452e87ab2f011a2e369868a8ff71b4cc1c47f38da609423f5c6d30f411f8e36997008fb71b4cd9847d38da64b223e5c6d30c011f0e36983588f771b4c67847b38da621c23d5c6d30ca11e8e36997308f371b4c6f047938da655623c5c6d302411e0e36981608ef7) (ReplayFast.packedGroup 6 0x108cb0a9295363211cc269499b8a1a74d4195484b9b4a4bb44da8475276a212a099c87d2e2a30547b69d350e9510ce2198da528191b8e3c98d80886710cca0643bba6023e721b5cc3d080a6a044aa8f9c88672d6c219836b0d8a0ff41dd88dd0a1a038c86a937119f2265451e82810f4a0cace9a82bd28ba421472287792d290eee1fe825b058634141dd8995147a0a043d289fd170770947f2976d257a381433c800326e201f4b0a9a3106c7155439d43bb9a0a0ff412d82c3181a15042de81bb0c3629a402e873a8767681419a8a1096f72ec442493890f150dae5ad937488672d6c106979126ea10cc2de8ae504b626541b58a330fe206ea519c125260228ca219c20d2f22096c4ca836b08666d32425c48d1fca139423985f5301a0fe433c91810f9a038c03e93891096284a1b5d2e5228a6ab403e8a1121aa0cd49b887332d2a1994a3843239fca0e621c1cee5051507ae72686ca88f7043423d4afba41a30d45554a6b94d6038a195c0e313fa2342089c59d16411aeebc286ba88276d04c14841288d772445b1cb0521f91b0ea7699350b7a4b940354b5b96b63694c729b0d1b4a1b0c05dc16515aa02ec80e8539005a53e205dca1b02ca425405d8f0094370734d7e8a1b281a6bf4bd89ac11e026164d3a961d30a21ad2361cda5324a1b0c0b28ad5360a1b6c5b183508d8724146d2816515aa64943618619203a1cf416a8fe5249a0fe43e6841106e756c428e46c39b4a64945b140bb878a19125b1d42d2b621474d1884e50de12d6ed868b5b16c602ec99286c339aa0c741b9846b00351b0ead885b931ca03ec559807c81772d6c5b180bb06e650b408986c286e768c41b98bb48d8773540b2901d1a621ae48ba897d0d8502eead892f51fca639405d89fbafc211ca089c2d50037639439180ba8d8775b45629cd5359a1b0c35e8e852f2229144aa8191176a19e405d46c38d863b54c72801b29fa2daa361c4590c2a5ec43f243738cf203ec03e4b6395aa2d8c1b981650d86044c36d835082272b540b2901d031a713426c8619326a7404a7c96d1258a076c6ca811336810dce5b18ad516b6059478083cd1e2a10c41b98619203a0634a7c89fb2da10dce78a83cd241a53e41b992c502ca2b5419591493a422bec35a432ba85a51b4b6885d504aa10341958cb893f74b148a44b6395aa05945b189fb0c32136480e9c4d031a64d4e8094f9258a076c0259b4103d605625b1cb6302ca2b545ad89fb0c32407439e82d5389a0634780838306467404a7c9ccd258a076c6ca83192bd90c8e06a84ad2b621e947f290f1064613940da975523fa55142fa8679060a0a2c03e4383b55a45141c18ac934a22a24d349ac10c6127ee5b186c39e0258743618165078a42525b1c16515aa2d6c1f48b631e020f3478a8373203a71340c68159143753e49628a1a86e705941b98dcd192260b44fd43739e2a0f340b28ad529f216f496283730d6a74840b8861b35f90dce2ea82f902b20dcc1b58bd52bda0854c144b6382ca6b3456a904516c6186426c901d389a06347808b7b079a3c5496e83b306e6044a5b1c3e91a0a059456a8b5b285a3c041e68f1529f210c42de92c515f61ad481a9d210e7a2d8c1dd840d18fa116465c837d176a4604cb088310cf22a945268d5d304a01f4e5e82ed200a4a34ac68bbd10922c841b191d100aa3e921ddc61b1f392d8e3318885385a56c4206869d248a2ed48c08003154a58443cc9cbd313a119473a8a5d0ea52bee2ea82f906e628441b58bd52bda085457d4b7b8db60be25add2e51d122d6c5bd9c5139aa4c940b2831d16c601942ec83bb148a14345c186e312fa56c410092f51fca10d4c728c3d02651b8e371899a97073b545c14b63a64a73545618a7338aa61025bdd2e51d1271449928b7b0bb20eec52295b114e64bd461e874a8dc750b424a8cd928ba2b121ddc021041a39341a183ba96f7059499292e516f62b0c6084b7b96f60594e2a86e316c62914341892d340a6ac4a7a8351155a54b2341dc55285a12549228ac526e2695434192552e5a54b25b1cb6300412dee606840d212229ca5adcb5b38a22dec0328b53148a57025bdcb5b16f67144e6a8b7330822dcc5229cd525ca2e4c0858ac510ca1f94ad8922525ea70f430a8fe502666392085ccc102162e2a5c9d42d092a2b1443295b125ea27f47904b73a5ca2dca579d18127424914579968c97171014660892d24aa2c14bc28fe501352deee288b5b2b624bd47f298e52d1a07c42394b5ba5ca3b545ad8b7b38a273542ec8b53148a2e0e4aa906915892dee76a8b731e0273545228955158a60b4d9487e496e73c04e6a82690fc910ee79a843a96d73f9401181f134612d8e79a820d01260eea5adced525ca30342068b5b16c64b947808b53b58217625adcb5b16a62d8e7808a4496b73c045624b53a6fa3c043f295b134ea4bd41b28ebd1fca639407d976d1ae211ca5a5da3103e20b6a5a1dc5514e5252ee4e87a52d2a75a44a54b3baaaa22542ec956d158651b2599ce750e592caeaa2868d15a52c8e0018679384a13aa58dd62d3a9a1e2a145d70505152c4e33c82b2961710c43654b03b07a12546ac8b8d125a08549dc4afbb0ea6d0201dd51514e506ae30a9c6503552aae46c85b5267a64d455592c5153a45d401d4af3876a3034a2a9d4d3afa1cc495c893b1211)) (q (ReplayFast.packedGroup 6 0x5d74e488fe5281a096c5b183ba9417282c561c3fd2f22265231dc4752f2257e2505c59507fa03a43d249a39b4a4ed415945f3938a0e0a5e9d20d03a51b0e0718c2d392243543d893b5384a03ace32829a97c72d6c5f19c9d0d8606b4e088c1517a64394b108a6300a664f43224bd3a6ea704460a81ad0c1a05146068f6d062a233493882811ef223e411e81e12c321854972993d258a3a5470699391b4a145435e84588d871834e4e95b102ca425432286c30ee22f4c0a285f317d63c022f9c88d0be6268a361c60d1cca1b0a5f1db0d16b62f8c50593750c763a52505c7952b622b540b290950c8a282c3b88bd31586286c5fd86ab15762eaa561c165212a1e5432295b117a62b0c4d99b050db650324d9c7950c8a26cc56586db8d9633f436d4acb9b4a032c92e8fe508e619d45654ac395aa2b0c0659b05384a098a5e9cbd31b4a1472505ca0b0d871b0c05d4bfb9b4a71441d5807d384a43543158bf38f624e5438d49b39b4a096c46e8fe5384a19d4315807d272a43543d880228d87369456a95b1384a53e436192c504b62e4c1d54a0b95aa56c42ca8bdb0a392eaed8282e114d52f4e56a8bd30a391b6e36d8ac315aa3c042c89c3d399a587418c4be396b62f8c5d58a0b323226cc0d69715182a07ac9ba49b382ca425410692ad136a26cc5f5d93d14e5282ebc88a0b2e292f8e7068ad5110a2f6e6d28bd3b84a4ed43614bab83625c541884ba3a44a41e25e5d38930ca01825c5c0e336224e225addb0d16b516ee6d285bb0e492d6e5ad8b8b3a3a2f2c5aa8795174619145d5962139a92f2e5c598e51b4a2e8c5228b5b3a3a0b0c07d8bcb39aa28f414092f51fca27f409d8b83257a14342f54bcb971603ecc728ba3148a2d6ce8e82c3181a2eac5e1cee53aba2eea3a9d89d0ea52eee52d819114d271f45da975d0f1619e4e4880e317676c647504bab97162e8c5228c0d175649125d1cb8b17462d6ce8e8fe501663a145aa87c917572ed4bae800339223f94c7280fb1b4a70940dd8b6b16964de4bb692950b7a0b5458297950dba0c5497a40b39fca0834c88979124e256b4e6a92f5387a639407d84730c2a3694bf0872497472e2c3f246b3958a5714359496bb84a25aa14dc29b0e490eee0dd8b4b0b7a0eea5c5db0d0865234e4929aa52de906ae0fa8da5240a56b4b0c81e1384a13f4e1e85bd25ca06aa4b5c96b28fa0094230447b822a11ea2c9c59305d510ce2198b5b0586234c5c58e95110a2d545d1864503ea58849389afd0a3a30342728fe5232262740594ba396aa68c41be975d04e20fe45d1992512b253f45d59afd147a1064b104baba9fa0734272851d062a49c414095ad11e270f442a8cfd07aa1b2c8969b0523ea1f1424682f535c92e8e5cd8b5534622ed433c9cf900fa18545de8ba32f626bf25d1cb5534624604552975d1ed20df4cb09c3d2b5a0714140851d21e213948c897c131fa47f4c6e8743012a05f25cdd2e50cea582442a42639b4a1b0a5c5c8d316b618ec9da8da5384a3f945c58b550f9206ec5358bb50b7a185433c800300fa4a549729c6523526d325c5cb5b05863f94e1293b51b4a296c5c5807d0c56435461681dd26e21ec4e48938934621c6c87e976d1dca71f4b6697950f3632141314b8ba76a16ca461c6750f8a0bd4154463ba76a3694e128fe50c763db42d9862b00fa435461687b13922230a2d9d2e503a518eee1293b51b4a0a04bb286c291a7503446985bd08662d6c9ba80d516aa06ea469d40d11a610cc5ad9765369a4b946d293b500fa43549b8937501aa3c42075cfe50e365db4a7e80ea821707c438d48d388662d6ca0688d326e918ae6d2862a91a7369414093b501aa1e945aa9c251fca234cd184a53b93a6b342da92e500fa43549b88fe50f92006452943bb85aa1b72099cda5276a3f9403e90d526e21ec43e484730d391cce3d28473301a46043e480d488676c342198b5b0e6642d40998e95077628f4d7e8fe503c2483442a810b03ea30342869a810c7674d415e8f9d0b666c12085c20d0e9749c41f943bba58a64440fa83bb10aa48343a543bb850214347f2851d1b222e4cd7e474b85021474c8881f515ca4b141048b932b4a6bf41bd80e10e961d1461e83ba82672d6c21987330b7a04cc9728da50c3504ce0f0813291470144071413396b610cc39985bd114604ca5c9d94103f64e62451c5bd0f2a2d6c1618a5ba76a3694e128fe50c3606ecb0a8ee53aba22f4d0e93712bc263e4b4690fd01c6296c02e88a283a736940e98063056504ce140991102065c547b689fd02973694e128fe52c2a052c09d473385861ccc74a85b52c32150442a8b7303ea143414088cb0a3a04ccd824b73841a49c41f99910826774d44fe8b3534aa61549b88c9907074e247f28191176268c4bb6889d07051cce2da92e50e6604ccb0c828125ca36949da807d21aa30b49b887b1392209ece128fe50e364a54b46976d29fa3b54bca91892bf104ceb0c8541050204cc465d095086253b4c9e8dd5040254b2399cda5041a5e4493899112b5a70f430a918d21aa30b49b887b1392209ec39995f9075670947f288ca96a75e54bb6473390961ccc341d3b51fca68c423990fd285a28b45829470909736940818f6d1fca27ee4fd807c82670b0c099884b181a36949da9c251fca06445da975d0cf2000c5919c9107f2) (q (ReplayFast.packedGroup 6 0x421406a820d04b63f94d609375161a3dd49d8969506864b94718839b0d660eca231c68301d2421406a966d112a118c32196950d7a31f46aa9365243256c49ba8f7504f1190e07480d5112a59b48ae95b126ea3dd45aa8643187a4df46aa88dd135a1084160464396aa2254b3684ad1aca26c48a68bc50c8621e415483990ed21724c6a8ced077a224a321c8951aca0d14aba8e450642190cb5286151801118e34180e901aa2254b368d65132a56c49ba8b55091a65c419040d381a64592025c04b39da118a459cb05051643f21a9d2b106411a4e586869295c73f943418f75161a35945a2848d34822604a588ee53aba0df45da91810aa64ac433c8aa5229a2f1400889c10f560a2cb58469392aa333434940a3a76a27f47f280a297674ed4b84819081374dd425689fd11c6038c1c1d0d5185a4dc4e48838291c74ed43419375263223742568d6511c61fc47729d5d080a026c03e8a01185a4b34e48878b1765026e4f284ad0d062cf4371809a865750b43418f75161a1e542568d65168a4ed44fe8bcb11c613e4071832b21d25a548b297850cca19f4958903114225ab457192fd180a63541a987fc91c72c347ba93b5179635944f28d9d11c601f45009165185a74349589c912d5a6c6460288b291c727946ee8b3d0ff61e4c2444bcbb0ca2f2c8e68a50813712b434192e50ff633044968ea12032391458283bd2f0a026a25ddc251aca4ed44fe8fe502764af47029c910cf24dc43d8801d00fa19b425d897115a5042e08581908d674df410686650cfa024c508455384e240c42a9443baaaa4b944de8aa310aa083479a80930876328490a837a946724ec42444739fca11ca1d9cf35041a455421d94bd07650d0e092834314650eee972862a966738945994be3a59a28025b9cd650cf2000c638807d02aa5852335dc25276a6c346b29a3103762ed433c866a8d072d6c3418b7317c60eea535ca3d3652462439e94fd13310eee97a98e507764c945358a450c1a0514e6a92250d663f944fe88e3032129aec72879d393a29acd8685b901662dac7428b550d7a747401d8ac487774bd42ca862d14d76c34e6a9225148a63940598e85387a18545358b5505e12f8e341831516e64724e6a95b13a3a49c45fe8be3148a3034c7289cd0c8a0eec07d879517852f8e0598e8516aa0eea5b9c6830fc91ace76a89550d650eee07d83bb31c91a0e3419c9d16e62f8c322874b21292f8e5ad8be30d062dcc2d98b13171617cc21883f3212a06ac4659afc8357014cc9e8a6291972d6c5b98be30d0616cc5898b8b0be60fcc3ca860d288a0b0c1d58a5b03a616f446545f38c1a223455a9b051fca48944fe9b7902762bc40714b8b8f2a1834e4e9445058618b4614851d244a4ed4dbc8a6b01c62e2c77290d5185a2eec9b89c910be52c4e306831523926bf41d58da517a62bac36145b38c1a72747328145181a214c05c85b30a39214e30688530a3a06446d293b516262ed2429d27105020a4c7bc8adbb27a07825b9c683393a2f8c5ad8b7315b619147604adb88d6421430694450d8a2654a068a6315b60d7428687f114d511ae838899530c12dce3419c9d16b605143d28315214a19143418b5b028a1e9418a8c0d0c1a2f8ca2282c30f2a286ca06825b17851a0e5f18b5b14161a0c5b9846b10c62d5442981ab2d82268c58583f31dfa545425a909519fa5ec4d7e83ab23da43b470a820b9b4a169410549a3911a6c149129b7914d511ae0d5863b08d64ab440689b514c65884c9e805296e71a0c5058be316e66c340d589a31fca16ccd8281cd110a2e6c3658b55187a12d4a9898c526ca0faa2d9d3b50b6604ca5b9db0d14161a0c0d58b73134711d427281f51566268a5b9cb730d0506ae18a927105262ff447c8f7919fa06aa341ca0b0d062fecb608853281a36945f193b50e662d540dd85bd14a64212399d3b51b4a2f8ca2282c328da296c2de8a5297f71a0c5f18bfb281a3f94d8687328d071a0c5614bdba76a0a6a341cbe317f60ff4d868be3041a4254bb2940d1b4a1e54a2282c31fca4ed452d85bd369a4b9403e90d5185a4dc43d89c9100321a0a5fdcbfb062a42945fe80d516aa286a5fdc315214a08341fe4a0b97c62d6c5058bfb17b606cc4298bf3308230a2429cbfd2bea58843024bf396b62f8c5fd8bdb141606cc5f98fe5110a2e6cd7e87c50732489417a88f110a92fce7f28bf30f922ed433c885297e770949da8da50d3a18149128bf2836718ec2358c2903ea48946d29c25276a06ca235d79132226bf41d595ad1b4a70940d9db0d17e770f430a80e305362fcc86a4bdb97f62d6c5f18a0b062a0a045ed91c92b5a181440688f10f8a06cc8f6432385ea0c8a5fdcb5b17c6282c2ca8bfb08d61a74afa8b5534622ed433c851d10a757d44d1446b850256b4938864511e211ac44288550f8a06ca235c2812b5a49c432288f117fa0c546d2848d288a0b0c9da846b16aa3b94eae964d2962709436188530c2a3c24315446ba76a0eee7f29a31077611acbae4bfb96b616548228be314162f6c614820d322256b4d869c3d0a3a185453580e3235a435461693710f6272443414bdba4e20a045fe820d2eca2f6c0fa4a0ba88a0b0c5058bfb1c320c5406a87a5281a096c9f48b551b4a70944618b83346233942d54bfb9416165406a87a52bea2d5418a8a1bb462) (ReplayFast.packedGroup 6 0x2d4c09d89d30627225435e84a527ea14ea5a9cbcb168a2d4c5f183731d292f8e7f288951aca186c9da9c250cd64b345b98305036a1e6c2fa858515052f2e7f28643179604ecd7e802383ea5e44442413ba76a70943158b73257a17d409d979500452f2e32195550cc62d14411843b21ca1564bc89714887710ec0fa4823967a3f949da9c250cd62dcc2fa82db004624944114b738cf2000c5b981c50b7519aee1293b5346219ac5da81c50cf2000c2dd46439f9252e2089c1130b2a47e4321944505862f2c34193d10c86044c2ca8be31601190e089859523f2044c2ca8b0102262f2c3418d65168a10348fe97550c863f9429d8305036a0c4c29585308c873f943218885276a27ea321d5250c86212c74a4643b58207d43f693b50c861d62089c11316a62f2c341874315c6399460693b513051d0e0898c0d17961a0c6b28013802630345d98e9480272ecc1b9411397961a0c6b28113002611447f2968d176a19e403e93b506e61d0a009c11317961a0c6b28b451f9252e47ba8b0d091a004a089cb5317961a0c0898b6102265d548fe8b5317961a0c5a28fe50a760c140da831296a70b0c2644313acda3594145807d22ca435461690310f62724487e95e50f3623f42c285110e3a7094189453bacda3594d188dd106fa2ed4cb086791aaa14ac9a447439aca19e4081807c82273f245f194b880273424eae8ee51fca52c4b46801336d12f8e3318bcb0d062d148fe975512d27574772806d00272c347ba86630516004c5f181130ee61e2c95e8485109243f4bb6903d0ff92f2e5e58743393a1a0c44a89d10e8614ec34188950cc626f49728b53161a18cc5714b539cca198c6b28fe503225d749b8918107f269545528b5303225d74e4899292b6221f428a84052602040cabc47438e862f2e2ca853b16011d0e34188951f9252e45868f750a761234684942d235a2ba43a193b511091d0e3418895137a3f24a5c8f750a76123433180788a7714ec2ca975523fa303434188950cc626f46b28743161a2f2c231806d276a65243d8839a8e8714ecbaa91fd181a1a0c44a8663137a35943a18885276a0e6c7f287b132911d0e29d8595081a30343418b3d137a225497292590e8650b43c183d08e8730347f2853b09ca1a0c4de840d24b21654baa91fd1daa22543318d65346254c4bae948d07f20e6cca48ced0e863af40fa97588a771a0c44a8c0d1f9252e4baa91fd0cc6377429d828b317114ee3418895181a12ec7e494b92eaa47f42068663137a55546f4942d3aba1fec9d44b5390ca202c14e86890f324ae48a6875b09212f2e3418b0d137a118c9da8b3d1bba3dd4baa91fd168a41245e596a535ea1fec3b9867939223da4424848501c6434411687850ffa0c325b5c50d1faa17223d5cc2502625f9443c85c9135a3a8460298d508421eac880402b92aa00aa51dcc05147518ce73293b50c650aae58e99f88f87202c8a687c294670c14145807d185a7244bb690fd2c6a579451947bbacda22546b2906d0f76288242dcdf13af9260e2468d6500fa459486a92b120724dc4bcc8983130118ce34180a13aba1fec2468d650c66216c4e082ab084518ceb529015256219e48c081ed0e4a26044f289ba90b71a0c0509d5d0ff6123481c885b29623a8242dcd6510b61c94e5e90d50d4a18ca5f1c15d17c5044e6b284210cf20b0403e811323190c4e8369b6d229a0c4a231c48d0d063dd48fe975508c65a9495e8bb52d5a5c649c4806d05165db45b5801288c75d548fe86831aca19e427086792eaa47f424686831aca37747f284e5133275743fd828b0be12dae3fd8b388f870a744328b29181a474427c9245045a0df48c08831154a6094e5e9025200a1f0a235c48d161a3f9427294b113327574772801305165082009cb0d1eea3594500807d1c624594616914d178a4ac4e48801334e1190e2728fe50f625e644ac9545313a0b54208873d1ab112ee9f484ba932751f44c944bb8d06359425d8643132a503423580d5112a2dac34184bb0c862654a06846b01aa22543629acd1aca118c12d88dd00fa459486a92b132c240c49b88b5326ea3dd45aa913d06420ce46d0853b0c4a63b4bfa87e296a76b345a9894b0d7a68c2235d79107fa1b1452588dd0a1a26f46b2846b062a1b0a321c6831aca190c3ca889506362dae1fe8645214a0c543d280a328190c6e3418643112a12ec6b2831b1127096c03e431b912a35948b290d5256265849b884d1359a2d4c18d894a8c8712ec3418d6501aa3bc407487a5281a096c7f2839b14366034a1687d087675884d7e48e3912a35945aa913d32e215cc1904b439d2a07345a1432b83ea43244424b439686215204dc1f501d222121adc35b1b01286e1068e4d004245549728b052801118e77e8a628977503434184bb112a1e5423183fd1aca1a6418a846b81461e9225dc4bb28192b8e7328ae28977421423183fd0976399423544bb89764dd406a908508c60ff450d87a50656026a50dc4bb01aa421423183fd0d06359418a8a1b0d8650b447144bba10a118c1fe8683288a5034ad8907109761e92075c31501d50d0e4aa8a2c88c71a0c6b28463068622545a987a48d6731f4666887886a759b444a8d65276a26c403e82a922ca55d41a94b53a81a096c03e90d5185a1ec4e489c251fca1c6c5a9862a8737139438d43438d06))))) (q (q (q (ReplayFast.packedGroup 6 0x50b48d69d5d1dca57848c082552d1a51c48fe9755116512ce149842b837a4812431c293222125ee4b1864312f641144318393947a0e4a4bdc9630c8625ec21584b2803763946d2801a885710acad69c3d0c2a14ccc7280fb09462b32215d095322264f4521867339a912ce74285332ada425432280cb878633f41fd497b897225ecad681e1387a2b3430a8403b1ca03ec251497b92f673540e99afc92f764447f28673152664d41e1918506ba074c4bd8f9d2d3252b49de46739fca2b3452298e501f605046d29c25176a5d740019c9107f219ca0e9d3b503a5258e4b18403111a190c1c69225273270f4e328615360a032c259440392c6190c201842b002628f430d40138c8610ac30d8393b22248149cc813928523fd40de461bb62a186cd7e442baaaa190c4de85190c8626f4215863b240a4e640de88551fea50a2259c4b3072510ae4de92e523da7154215440392c6190c01a86050192100a261cd65231a6b62119cf75384a583488e8c8d117a4cc4119496392c6130ca368c15358226d46068191176a2dccd8244c392c6190c261801313861584d6086e50c3607d24e1c0130c86258c2618d65181a3f940d48bb336c2270a009c64312c6130caaa92e5137a004c720966132222d8c0fa4013937a190c4b184c3181a004c0d489c390aa71544e1401383222dcc5da42d3a36a0b4a4e5c8a302d9130e01a94890807221430dcd652c1a186a4b1c64312c60e3420184c33609100e3218963071a198ca3694ad1eea6df4d788d65137a2cf46ee925d0ee62f3420189b5169208e410685c51daa2fa44e584a0880737747ba838d36fa6bc43318b3d0ee62f344de94ad1aca30345f493d913973dd49589331206270844b689cb3531286e6b2960d276a31424b1cf752aaa198c3218fe512c628a401a86e5277a3f946b2866b276a50b450d49639fca3dd46b28c0d02820df45da975d26e24ac499890310cf22dcce4883f934aa4ef4a569b7d0d5270847e09af12c8a25b44e59b6d12c675924e5d7d51395130edbe8f751aca58342619b6d067a08ce3d885628c871a0c3218b450466100c0099d61062a0d6c3ca96c9112a2d147f283b317c604ec8e243b3b5fa0ecc74a8e7101da27ca201c6430d0608cc5a2840300276c745f19b048807190c3ca868306b608ccb648403081a004c91c8b452dda2f8c0e64013968a37145f18f9c88073f9444a8d652d1a2ed4bae91810cf22dcc1fc8aa5231a18540e69c3d2b5a61d414082010a3a08f4272840284671a0c32182331daa44f45aa801311c629ac44648e38d0644f45aa88951aca73e453586151b9a022447140138d06190c44a8795002604ccd8240138d0644f45aa88951aca3f94cb8839922a20c821addc9d0f2a0d6c5cc835b112a359460681a900250d6e44a8d65227a01a4119d13d16aa3dd444a95d1248a342461e8bb50e7a19e4d6a82328c871a0c321835b01d62d0c305804b06e52d0e075864306b62284341864306b63f940758b43136a497407489bd156a04ecd824b438d0655545a1835d16d21094d6281cd001a2d8a5a1cd651686044c42a8f9d2b5a26f48d6887338792d0e7f28d650cd64ed4a1691ad14361fb2075c6830c860d6cab6946d134a64c407586050c762212075c6832aaa17644428133b84a4ed45b9813301d618aa1addc9d2082190c3418d6506b6182c0e69b0516862da442a8f9d0a1a26f4015460b8cd618ec8d6888d1b9a2da48764b43b5fa07345259b0486b73f94341864336c205045da8b7308770734d82885516d250a47ce88cd0e8a038428e46438d06190ce4e8663015210ec341835b35fa2d0c4f98b111daa182a1adcfe50d062d14e12866b276a2a0e5b992bd176a17d4bb68191150662b41ad443b981a3f940c89b61176a2d0c5b9dc25276a2dca5a1cb433609190e3218fe5087638344d28b3b0276221221dcfe50c86198c21d813b0226059474a4113b22207d221dcb45104610ec74a44bb89761a0c6b28113179651141618343112a11442e08ed50f562d4c3e047ab96aa114444a944505862c346b287aa96a70d4cd7e434389760d0c9128a3d0d06044c5e58b53288a0b0c6b2863b050214744fe83830426274edbc918c84271a0c25d811317962d4c1a1863b110a3dd45868691147a3e7498c8855080a0a04a2292e52602084ce768b92842728f4140851d0c5a48941099c3d09fa2e4c30a9c65368a6454b1495b50caa63121a1c6830976044c5a9834335fa3594e1280a3276a2dcc31595f901d74af42fa9c6501d50d0e089868309762f2c3028f75161a2d4c34890ed263247b420292e508576bf45b1cfe5384a4ed43358b73285a4af45b1892c96a70dcc31d802280975e440fa463b9fca28f4e1293b516e62ed42fa968d0e363b54a7e918886e72034302837301d218ecad68fe535fa70f409d9a75137a47b21b9c80d322218125e5c11309761a0c5a28bcb393a0dcc3ca864508520b0c5f18e9486e73f945a2866306e6439451e82811eda3a54411813a86e772746b295b102ca4254322837300962ecc0518ed512aa57e48348a2c86e756c41b981cd35fa18b44fe8b5308563e72025cb45276a7094335882316e650b416695f9176a012c1a1819096a712540254bcb822612ec3418b4517962d4cad48fe52d1a2ed433c852b17c6274a5a9c6830976044c5e588951fca) (ReplayFast.packedGroup 6 0xdec0e682f9366a00ca0d1cd652c1a068a009ce65181a1f746b2978d12c60bf47f2819137f20df4bae918113ca367481883f9154a4784491989d064a1d6c4ac4923a33a4cd42c6875a937714e4bc689bb1246064a441c88310a926ae912816516fa03e48c484252d8a57b464e8c609247489429c8165273270f45be80f90c2a46240e68ed50bf5064e44a86631aca6bf414283ab0df62dcc7f29a1d257a63e437949bb87761f744b181cd35fa50c248dc71d2d0a347448d468ba95a3dd43ee8d65231a43048b297352faa4ac4e1080111f823014345477b981a70946d29c5d00b23364e04887534aa58b4ea681b512762c8c63897990ef626ec8de819285370eec6128e65181a369427e9c3d38ca185414d9c5d00b23364e04815d0b3a16b4d2a962d036a24ec916879b26625e6449189ba94871f74706843b891a190ce1047a3b6820be4386876d116a44b2119da4d04651f0e6ee8b3d020230343ee829d101621943e1914d178a2ca4cbe879b0ef61f4c3d19aa890a705347ae49638f5a286a0f9d79d367a07ca195c7b12f322a02321cf752c1a6bd442883f90ac51d4e3cc9cbd233a39d452e875287770eec321849d36090eee1dd86430656258c3b288530f2a190cbc693bd214a10ecc7248538c860eec195896302ca11a474a443b91f20fcc7bc8cfd01720fca195c6432f1a258c19589630776190cbc68765277a41840b28a3d1d2a6bf421d90c51fca30344299b6131c9258e24e864287773a04321c6430f7a1514282938d077656b451e8165050a5f144b19c0d24825094b0c84fd322a24840f5ce4d03d6290a4b1c1652f8a28f414295ad2aca14142a28c0d1dc217e4a129c3d0c2a19e4bb2993525ca46346d29c948777190c1dd864312c655945ee8d65392a4ed4315851b1c7a26ac45e49638c86258ce06801303565092009dc0d32227214ab28bdd002624420d5d911390a22541c9d56517ba004a4b1c643271a1ef44b18393050a6364e4290950356190c9c695650a0a1ef49b4895d1622192486a43938c860e4c1ddd4252aca2f74e4a81d3276a0eea1c9c963285a7274321938d18223034ab28bdd240a0e4c009dc950c574ed431543939aca5594282854525ca26f44ae9c5528526b5449691f50e7a2c14c668cd51dea07b4382933118e205546964963ab42190c9c687bd212a6ce4142936912ba14344b181aba84a06ac1c949638c861ef49c6936912ba35944de8dd08c87190c4b18013071a25cc51e8165111a305486c94ad0fc64c9414985a08fc722543f147db981a49149b89a5506fa6584ea688253afa1c243989665109a1f6a4b9c64312c61e544b9801309664c944b18863111a45c40098863111a4894321838d12c62b440098863111a190c1c6896313e61c2c9128b6b24ba70f430a9a19231a1724c449165213a1cf49588255305a28e460a49f380261c2c0098863111a258c9129c3d0cea4974d0c9889273258b4ea692e50e7a004c259932505266c743219b0507b62e4c60a9915128a4614b568d092d4a405444e918116462dea431c01309664c9450a8643071a258c431942d16aa1af460a825515aa1864780901d05f24b9416a94f90b7a64544a69b050c2a36948c6916526621482431c0130c860e344b1928110c6004c259932512c66402431c0130966218c99244b380266c14009864312c625ec44a8a1b0719070e1d481c28027258c3218013096627ccd8a89f50dca28f4261861b1599130e3729225147a60c42f686bd11e2115433a85e3232a35544d68679098527ce259801312c6190c4f995ad147a059440690e5113620e23f1cb551aca3dd4cb8862493e7258c3ca864313e625ce44d8c1093e727cc259801312c61e5432189731822425490287e307860c74a4881bc878706b40659d1c92e727cc259801312c6190c3f18973086248141fd8a23078642549cc8b9319fa19ea4b9d225288a0b0c52298e53062369456288f100ca0b248ca8f8107321da4154936503aa12942ce815d24321ec4a3e89728fc73734406861b39a927ce259801312c61e54321889512f6736432189f312c512ce00989630c8612cc51e8165362a43943f1853339a91f8e45287e28cf76454da2867b02711d8e7b087628fc722546b28b551eea65a4cb891b10c4a5ab44d88da1357a5cd43f140138c86004c4e983b313a6004c4b1864302ca14cc1ad98e493a7004c0b289630c86274ca2693bd16aa19aa4e9c64312c6004c0b295ad112a35944f98e952c1a709427e9c65223a6874c7c89d293e725ecc7043b38a662b32009c9630f2a190c2598013076630444f9889b088527ce84a8acd13ea032a221c6c10f2a02b4e40844304b10ece1d985e3113600a21d9c01307662b344fa861b0dc90ece009879518220ecc5d484310c350ece97283b331ca5c821d9d2e503a60d6ee8e94ad16aa2d2a30dc0cb2129004e44a897b002651840099205212a25ec44a87950c8a02b4e408a1b0c35270eac6828a8c3706f40e68f9d2a2a15c2009c97b112a3594434897b112a286cc708e9494373594b0693b514361c74035444388622b5478083c30b0674041fd92a5088673b4e6688b39202587480e44b3b93a258cab8497b997a178a079c56501e5258e331864312c625eca36838d264a0a4c55a84b3147a05944468c151fca06a427294ad136a1aa4900820d301a)) (q (ReplayFast.packedGroup 6 0x6b04c109355205a1654658816b10fa3f945808f75387247f4baa891a82d74d541dd8e78965722541dd88a90bb24d542ca9a751fca13945808ed5081a5b849be83651d7a5ca4a4687b138722caca9847c38a5622543318ddd137a0aec82283bb1036359461484990f864d548168cb102d63f94580840d23fa5d543f68ad32e2a3dd4e1c891bb5e2246a569c4e51fca40b49aa8895288a1254c40868115a63be20b5d355077640b465888950cc605aa3e1d0451852225433189bd25ca206c6b282cd0bba11d448e8c0d0f861d947f281912a3228b45da975d092a101433c9c91125a1bcc9a0416bbae257744f28d9d237221243fd80d88a570aec1dd881b12c614ac0b59c9d0245128e0da8a32824734144b18d650776048ce4a82fd0a3a13942ca84a323fa5d541a984e082d7215428e885d205a16540b5888535823a547ba848d16320b020b5c0ad05ea05aa3b1db4121ba2532295c3bb1036258c15d90451aca30a42958475299a70349aa902d09ca2c04235840d23fa5d54b8a87ed06a60a44270861510ba1d8c8084353a05a459461690311ed247841a9452ba08a0eec61483bb0a5630346b28fe503226fe41be91810c2a27946ce9031154a478449144a382462c0428e42bb8576128cd8a86e5244a15442519b15147a489415d86e51aca0eecba0845510ba3a643728ef50776170482c83132b51128e15d83bb1036128c9128a3d029626f4a288269034607d248dc28b3291052e51e92250776206c6b2814b12361a2c9aa902d0c423b548c49b2925a253f439e8f052f621854148916504e24ac45048fe51aca0a446e8916521aa40c43d891e112b2551438e95652eea0b048369b6d2c9a2f14bea83050ed51a2e4b192251aca0eec2ee91c5387a18543459a78923748941dd8475299a703497693551fca29841be8bb52eba40c489083f923c20b04b82891a82970eec40d826912c607d2251c3bb103657e415d84a310191d8e42e902d015a0bd4ac498d11bfa06d4a9e89ad08421d8a251d35535fa0eacb0689630946052c44a89bd0c2a3af430291ed041a3cd478e42bb85762f8c9de42bb8776206c6b282bb1daa5f9444e8b7326aa27f4316902d06c622546ee8663032628f48c49b2929fa1cf45414363877640b431689fd26aa3b5440d8d6513b20eec40d896335f92a0eb949bfd3a7a09c4998867935ca349432e96d501c61c94696985d392a0a2a5b9d5f90346147215dc3bb05761e043b28191176a2dcc28e42bb8776206c180935513fa18b481680c106ea3a741dd89fd0c5a0f24331896339a2064436a89e51b3a0df415d88988fb730341dd8595205a3094579962d3a9a1f6c8ea855d036a48b4d72991d0f36250c6204353ae521cb4b6682ba8a570ed4068852a924770f40e2892284d756b4dbc44f384d613ca335c4292e2926ee4dd93bd0bc62b341dd93b50cd651347ba8353006a2f8c372849d1fca2dcc9d892bd176a17b4bb6968d024a3af476a975897c712747f28b730c762ed40a09b148cd70874a22866b0dca6b0401a849d17c519aea2293b5043a3bd429c978d1fca19ace128a82937754944dd8363284a2734c7280fb1b4a1eb450d9d1d06b6100c52d9c25295a4ff469e801b05b62d2c39d85f53aba3b94a4280030ee6122c94a4a1bb1ca1eb46d28a4501f62734a229ac11d0a02b450d8fe526f2100ce128a692802088c0da91fd1636402250dd5290d7a4de21b1c9bb07761f741b18a1b1d2a07d47ba852335fa638424682d1110a3e7410681250eca3f94e109c39202a0cf48c082c12d1a278c9544523947a148a50dc9bb07761f743d68a1b137a22541b181a313d610ec3618a43041a220c4a69c1d1e3a496479a82d110f9220e30a9a7511051b0e21d83bb0fba1eb450d8895137a068c4f58d6514860834a9a95ad387a1854361443b87761f743d68a1b112a26f40d189eb08765c524f5c605101a47b41069a751e6a23c402d931113d5068e9129399387a719430a81a286c705941dd87dd1aca0d8c33981cd03ea6b044428aa3061202b47ce89ab387a253476e9875152a05342819b4105f206146868a7d350a62343d18ff5198a741412147a3b0ea45d40e687a3285a56224d5c3bb0c2a278c14880d385ea034a339d44507761f743d68a1b276a22547f2866b16e64af45da93592d1a1034569436382ca0eec3ee83630ce6258c2919afc8ce722543394363a55a14e4a18880c8ce76b045f88604937726ec33998e50f5a7474a1282c306b6100ca568a5b0a1a006c1b18b4a8ce70eec33989ab1d2a53024d5cc0d135671944a686150bf526ae9da960d0f5a30346b29ca5012222f2339c67313564e64d7e87ad032526ae33983bb38ca2a544d581cd35fa3a5451e86930eca1d047ce8a7ba53a29ea4d5c7ad03466b640c941a38f5a068a339c3bb0fba0b0c4b19c9535fa3a549129c3d0c2a1a2a4dddc9d0a725e340ed89bb0ce6100ce6a8615135604624ddc3bb0a7226ec0098e65181a0dac4a684fd0c2a45d47f281910bf670248c08aa310ca2a947ce84950a150dae1dd85391376004c7328c0d2f1a0dace1e9175038a06445da918116e62a94551919d2c221cf4ab48f9c86d7053454a9c65077614e44dd8013112a198c97281011cca5e3430a88830bfa068ce4a8aa30a061f0c7f2836b1f3a702424a9785125a631440e812d165a) (ReplayFast.packedGroup 6 0x104e0ed860d07760fb451e92250ea270f4209805b1a2218548d688db0b75016e6c48a3d0c1a48943a8805b0826344439e808b1a1246144a295ed04360e2e9968c6081173b544aa808a8827016c3a88d89147a41d432d808b08265b741c5408b947a462463a8dbd071604240fc844936a2022a275d2250c8a10a427543abb6f2236a455d21911550c8e5198323361a26ec3ed83ab0dca2034b8a9b0d07761234e0687950cc6060c0fa92ed14271d9446d9b712962284a1d5c3ab361a0eec0c58bbb0bc626a4a264bbb8776040c1f689a883173034aaa9b0d0f2a198c9ea818b1dea51349de9d5d276a12745dd418bb61a0eeca6081039d2a040c3b288db17a6062a1d5db0d362a0eacd7e876511b62f4c57547db94664b9478089ba864728cc10889bb0c8a10a419189a50dca5c545aa8b4b03e90c8e322842904220eec97c83bb359a436461283230fb65442191c3bb2aaa6b3486c832300b61d44391974d12762bcc4d49b1535fa2d2ea568b4a92d740b45aa962d184a75346c2896b10b7216cbf2889d11d5216e9228cd926e23674d2a885a92d725ac58d48eb9d4237c447588488fb70eecd6690d905864394be2944d0fb63db24c9cda5295a693443083dd2d4a4054591918113265d5492243238cea7534161887d064647b2579c3bb184a4b9487297c5289a3a546068e6515e63694d268cd9343a1854aee8512927719d41dd8c253a9a0b0c39d893b21ca5f14a268e951d423994d269c250ef6071414d47238cea753416184a92f720c8e39d89a88a3711943e546d3a3ea1b4a051c9c300f9160e17a8d5494676c3451945639eea3694b069b6d067a158c49a4393867a24d47ba85638f6221442b14a33877628cc1c985830146481429c90c92b5a23c428d8e95110a21543e2832281470eec1c991c90c56146c0fa9c95181a12ec33580a30e463f9486286230a3a398414040a38f8a1ca2315dafd0c560eea2c1c3bb14660e4c2c180a310564324e4284bb093a2212415ca330b0620ac1dd809b0976602204dca330b064314051851b077620ac24690451fca3224140809b31ca56b46b29b7937f11c8e3229271218a1a7228dc3bb276a36941158c2d04f6127428d482b81460eec41584bb2a0120ae05183bb07263464a84849d077619ae74a81f52b6230347328bd10a39028e1dd839301461f14335848d284a1a0c6a44393af1a0e4a051cdb9014614e474a40a38c260eea181c3450b4a37f22c1ca330776160c181978d01450c0e2c191c935f9160e51983bb276a36941158c2d04f6160c51983bb239218ae1428613893a12ea051dc950975160ebc6851b8a3612ea1c9c393097519ae3e28b5513525114161920894670eec4dd9555146619ac2f1821d0b06123405186e50c2600d410690a52f1a4ef4db88fe5276a36941158543384a50048b29c7d0c564ac40ee971910560c0a309c66b1fca160c30987c8814719ac05145838cd6513405186e53582160a051cc0d0322184e5da867904564ef2459c8b310e919ae335861301461c8c29999108e472214a5687228147184c33583bb0146060ca568fe50e46188a0c1c3bb241a3984902978d03a653040fa40a3a9822692309c66b0c26028c706820d214a3f94bc68e9503062dea051c6130cd66b0429c978d110a4ed46d281831fca5002309c6132e2a3a540818c0d0f5a060c5344613877610a429c86452f1a0fa47f28623276a184a311c1f510aa399431141838a866834391466b87760eb41b4866a81a7034c11548b38cf208aa335c0ad07760eb433588b31fca1d945bdce9502063694a0048b38f2a160a335c795077619143358fd08b0711ac56a81653a0264d42c19ccd39da09b4459446bb4ea0fea519ca33058611ac5bd8ef5289a3f940c180352f224724372978d277a36941159c250a86028c5d983830c560774bf2889d315a124a0c1c5e3244a28f41dd818329912dee2358b7b051652b43918023295a1c8c3b28fe5147a1d0439e8861235a47242dd81bc8e471c8c11545bba44a07347ce81050b750a2e1dd98a916f74894275db7911b63a522ddd29d0b15060e5aa85e31dea48941dd8729184a060c0988ed5113a0e64e729a5d135a4d9454c8679000648649b8873d277a16ec275971902ba2dea421ced529fa210a0c1cb5507761ca40988ed526ca2a6490c8182946726ec1ed846bb62a1d947f29afd0756184e6d2822b0a86500486a9a0d0c25266e316899a8ac76df42b14233b16a08ca15dd4bd32412c0e1ae8b0291b74ed446d447b86aa11ea38dc49d0e35170e1f685c28ac758342b144f3897a13ca275cda509d501ae6d2806a8c876df432146b39cfa1aca4c9c3b51325244e7ca89128e07369438142ab96ea0aaa599c595166524ae6d2892a91176df444546fb8f5a1bea395c6630e5526ee4dd83bb05764bd45669355205a11ac2ca95391f12291444d85b91fca2c0476a840d2eaa2b14e508e85125238847f292f526aa2734a1280ad2b1206d41828a3305160862235c9bb05762b34e6a846b1af204ec97a446b93760aec56692f50276291444d959882770eece58452b9c4a2a2a15dc3bb057614ac7a6859531620eec15d852b1e9a165410e8ef51aca3f9486291f9160204ec37291fd2eaa11aca269ac1006a128c29d452b85760eec40d8d650a5622544de8ddd0cc61f0ce4e8b2b041a))) (q (q (ReplayFast.packedGroup 6 0x225444944738a865af493a80e92f221e944ca871b89ca68c4bae83f90e3650322a1d6bd24ea65e4bc683150f4a4fa4a069275141a12ec84285432f2200844ca92e508e65f845e54543a4ea28343419c25095a03545aa81b50a86244c9668bb50bea180a5e5db0d0455150e7ca88950a851ecec5687b28cc70c8c5f6475396ea1d1440044ab89561d4a4adc66312b507ceaae81f28f7756343dd4aa3b6fa2a8a295c5950a55134e1f684d28d37369434d44e39b4a138a3b1cb250ec508cedbe823283d710c40f540739e8a01ca5b1c3230a590c2e27284bd06161cb2269c48d36110c2e1859d3c9647000c34d84e31646134a2a9cf650881214ebd28852937727f473284e510022f9459490c528122cd426a8e2510ea695433c97990822372448287cb1aa123ce47987e481673f948d6840d1136130493a42bb880a0aea219c35112fa6d020f1dced3a5a64540f14bdbb13a24145ed4b5bb61a1c9457895808c5718ac5649a51151259a41918a10940728f418e8a0322ea0a52505cf7523b1296e7ca88950455256e7ba8ddd167a256a315d4dd06461b12481c28d2b6921ee43d8a8d1e71202e42e880a859721d433c85ad32c275346fe94653969070e191966894e76b0419194dd0a5a3124191852d14e60c8c4d04a73864653740b2842914e6226c29682dd1f2a02b4902978d0a1250d44c48dfd135a19e48bc82dd1136070c1fd82448387070c5f64a73864614b47ca832329ba5a04db28a7302ca4814ad884292f1a73745f68cfd0b4a36949da894d0596719495e800309c74ed4271430b8006138a479c323048907ee29c94f927326504c8a80f903f501aeb0687ad276a01aa3a9c5d10ea5136e8168fe5295a136ca3a980d0f624cc4af0948d07ea5db431e86d88c073f9430188f2866702941b241bb83761c6c16d83332b7a0c2a0ddc5050e35254e772895297375414da04a33a2fa5294d72463bb15a1be226dd4ad05b52a8e151823287776df42f1490b9eea242a3e9d91d298a16343e9452b8a560eec0268a8a87775314c8e84d5128514ae4a194c50a566b920e1c4210006070a191db0d06460eec551978d09761414e4a871b1b4a4ed426d85f495470c8c551863b077628cc97290c9240a14e4ad6976511e26d343dc85bd173612740dd84bb16aa721231dc3bb064618ecbc6831509762f74ab29c0d0bba72544fe8fe51b4a4ed4481463b86462a8c8e483bb0c7618acaaa92051cc2296ce0681f5093a282a52dce65181a296c4ae8855093a2d6a52ddd350a1a296a31dc3bb06462a8caaa86452c4249c4614863b2f1a10cca0c862a8c772a8c3228a3325ca07844024aa3b61a0c8c5518a33077618ece4e820d21924254059978d2b5a26f425d8961387918ee191863b284a1a0c24e98e48c7718ec55183bb13762c341688f751aca28cc59e8ddd0f2a198c1918b451fca6bc43cd8553146626f41dd832325ca127425d8b6312ba10143da4553961a3dd4d78848d03ea72546068e65028233a42a9837c93770c8c1dd87950cc62d1451989bb2f1a0c545e5866b104617724ddc3bb0a725f1425d849d0cd518ee19183bb0c564724bc684bb0c767252551db0d1545154e545855295470eec1918a33154626ec44a9c850c2526ee1919425093a1a0a191db0d064628cc4dd87db244a23c444d9c9d25ca152c3f083db0f72102c1d58022881728f491283bb0cea2d5442a94ad08160f740b9873d20f26562205daf5202a0fe48c0840b108649123edc9bb07760c8c44d8a3325ca1c4c2a587db288a0b0c52c848d0fc2264ce428885142659324c9dd4d0cea58b45aa895d13262152275c5eb30991f6e51992e5064626ec38987db0f711c4ed3a88f10ea2253415c9875322a1c4a5cdcb9b11090c8e1918a3d14820c8c4dd84eb147a10ac95683db2e2a0eec51e86e5244a481411d978d0b163f9432d94ad05421fb2275c3230c1a26ec51992e5147a13ac902978d0c1a074c9de44eb864618344dd8a3309d628f490281bd04764b9454983db147a4814bc687950c1a0eecd6692251b12040c0ed83ed00b6162c32d8dbd07460a9476a873d0e7634248c29b4d2bda086c64e838a8e77555430691ad0e763e7428688da94b718349e0473b8cc6257442a873b0aaa296a02dc1db1b121e54331955525ca34142a0805b04364bf439d44eb864618344dd8a330c1a0eec275844b01b603cc4b59445058618341dd83ed244a7214dbc88852c9a1a7449e96253a6a18b48168d8519b2216c76a878b3652069439e83dd24c272a24b5d4450586183433a895d10aa2474316896a81e75114161860d077648949ea8b553aba7214dbc88852c9a1a7449e9d350c5a40b46c2878b244a4e64ca09c3d38ca42b445889ed1be1036e30683bb09d6112caaa92e51a0a4e645c99ced322a6d145c28945230a036c30683bb07da28f49128b510e7a3424b568ed535ea40548c492d107f24c84a7e96a91e0a03cc205888481e70fb43068c25104a03cc58298350816631206dd44505860eec1f68b550e76221434e949d0aaa01748168d850836036a225c44b07b61ee2225ca3d359a48943a89c3d273265045c9861538ca73b4e569b45170a0f6c7068e951eda5ee4612862d205a361445885e931123af498a986d06aa112a275c60d244a4b9427584130b7619d45aa8b4b10a916eedbc88db1109) (ReplayFast.packedGroup 6 0x46a155c145055621d4d2a80032f3212aa481d4352292080448145cbad7a172c235897b048a2d140a9497b968a25ec52d45cb912a091497285cb114a3c0403a45cb8cea59d444a824525ca2d142e597450e265af2235d6bd0f2a19145a2889b14b609140568bfd29ba11ac06580d32ce911ae5a287950c8a226c52d824508d65af2069c0d327b9276e4ed8501063a6294b109205303a10d47f6964094070c7450189db0c9645d443d425b93865af2301c5eb24a11a0e78088f28d473a3478049c3941a270c35186030d051a8e351889504b61e54381869884b7096ca0692bd0cf22f2a351c6a311ba042c4e180d509b6752438183fd0c1a28344e186030975136e38183fd138603543068a0d0f4a136c84290c50975136e38183fd09b65a5458e8b5b1c89136e4e18d4096b7270cd5046a38e060ff44e180d502161834e9a8b1128ba0af48428c2d2d2a3914e4886552e5a36a412dc9c30e060ff430683150f4a096c4fe95808217035408586a3132a2d6c6b287032d212d6e38183fd0d462654606810b16b6270c06a8d650c1a283425d908509b622e2351cb5b0f4a61844e1410b96b61e944e180d50e060ff430686c5141a042c4ca940d093a12ec84288cd0d46020c52592490e7a2374b4a87f112aa0b8a085c70307fa30340c8870307fa35945ad87a502163fc44f28d9d0c1a12b45068bb50cf21fecc3283bd32aa200a3fdcbb50cf25d7438183fd1aca03545ad87a51386303426d937502163fc44f28d9d0c1a12b450686711d7a63d447681fd20323064424807d0bc20f943fd89f882171c0c1fe89c30c1a283425d8dd889b74c244e14b5ba18a359438183fd13860354506860d13fa12ec84286c51572265452588dd04b614345ad49c3938606f493a870307fa1834256952509b6042ca0686fb11b622f46ce89e526e21ec45d881ba9387270c094410b8e060ff46069525205249d430684ad281a70940c8810b11b636945da8eed1b3a2c8a26dc9c326ea23cc93a870307fa10a4a06864511b614341f488dc93871c0c1fe8a4901aa270c4aa8c0d2d2a26547f4870307fa270c44e97e524ea52b4814860d095a136ca068da5384a0b6c59185f489b71c0c1fe860d24ea0fb481489fd0c5a136ca0649c39386292406a92750e060ff4a06833b07da262a19dc70307fa18348149275295a5034e12833b01221e4a19dd47d3aba0cea3c9c793281a70948149275117a24aca2284ad1dca1fc43cd9329117a02d4a069c251b4a270c52480d524ea52b4814870307fa28342b583f527fa28ec4c5d0851316236a2b5c73d141a47d42b58a3b210a0d7421a456ba7fa15aa3c9d2750e060ff430696b893171854286898a93871f947ba83bb24ea1c0c1fe860d20a2270c38183fd0c1a1f947ba83bb35e249d4a5687930f4a3594a229029095a28344a983310c4a50b45aa87f101aa01ac8409b6d067a5c1467686e3012101ae6b284ad25ca26f459e88dd0f3610146d886c5141a1104842914d1475254e4e1870307fa18343f28f75077649d4a568d65288a40a4b529af5084219e44288da136da2c44eb280d525ca237458289532161270e3f292752c1a50324a9c70338d11e4e3f2879324ea5f54b9a870307fa18347ba83bb35e249d4a568d65288a40a42568a0d03b22ae421c8fe501aa265477287f112a61e6cc609a2909da42347229229210a28ec3ec47938e060ff430687e51eea0eecd789275295a3594a229029095a28340ec8ab908721c0406a89951dca1fc43c982d88e071c0c4e186d094b73e5444a960d14b601ac8b2871d02c51c0e38180d50e36072c5fe80a3112a503412d960d0165028e4e193752d7a1c0c06a871b281a096c0518bcb185a724403840a3b8a223ca4e1c71b11921c0e3819791132a1c6cd1047038e065af4bc88995041a1b14214877913851c0e092820d0e064254bb286a122c208340929ac126ea4294bc696bd01465d6476a9791132a1c6c0e586c5160a4fa42d180308e07083409280a31e3a5d6448a8d0d22724d7446e86151daa5af438d8220814708343688125041a028c48a85c50c2a5af4bc889950d8a168c85290852f1a1de475e871b1c8a4234381940c81475af4bc88995041a1c6c0e590a539c25af49f48125041a1c6c0e58ac093874dd42d19084816701ac38e90808b471c6cbd09b0d0b46035405987e524625a54246871b1ad2049438d81cb361a1f947ba8bc91aca283477289c3361a52b43b28fe5265252c44dc97550145270e772942d361a1f947ba8bc9141a4b94e1a8b050eca3f94198932929626bd4baa9c91138643f22d1c1d90e3502ce059871b03960834b10899527d2168c7228dad221218ac37045a38e36072c8468d15281a3f942d1462bba325a54c7480b10c5502ce38d81cb1daa14a4d8680b3024a08342a18995091a3b5438d940d04b636946b4942d310a4b94e9c807c8167150c4ca848d0e362d1405996948a873b5438d81cb17b11c6eb5e92750e3603549328543285a7274506889334621e941be95b125624dd4129860320ea12ec34190853ad244f4a08471ba4ea150ca1696bd01d25e443d2899527d21c6a2a1d3e90a865af493a9c9d141a11cc06a89130f4a56c4c309375132a68c41be92b10c0612ec34189788c071274a064913ad7a150c23980d524ea224e5069a31218a2ed434186791aca)) (q (ReplayFast.packedGroup 6 0x6d944199675137a050a15dc45d0c2a1434b3a883336ca642436482bb092a101453c9154906720cc61a8093034109aeb5e93dd04d6010c5868f7512b6266c22e922517da0a8c9da9cdd218a08ccba289fd2cba18b427185e907c63234db288753a7a40c459a8adb06e9266e119974504d673744ad80432cba266cb3a90c51eea2c343168e6d189a123427282e32fa23d0445d8ed092b71854021826b39ba4a6486282332e8a59746ce89e51aca3dd4586862d0f2a39b4626848d09ca5f4445d9aa524325e648d085491b92256c7d487ca808709ace6e82332e8a39b402186150a1a23ccb3a9b65149624cc2de97b115562fb422e84051b4a12f42469a450d92597415540438086588422e826b39ba08ccba28e6d189a59744cd82e32cea30f4432893301a65a82021c2332e8a09ace6e862d1cda31345fe89fd133659d40218a4b1266034c4f4845b17262fb422e88a313960b8cdb286c9187a4f824cdc99b17d90b8e24689ba84d708ccba2828117da09ac17196750a1a1274ad68b5b09fa4b94e32817b00c6138a135d27117da4ed424e8da5050273c424682332e8a39945fe95ad0f2a2c3413584fd38ca138c5ed83e3343a12acb5298f912b64632119c20d0466588422e42338f2a727411993dd0742194c03a8ba117da21ec10694dd03d6222cb5e960121f227a4a4098cd2a59222e16e9711111507ae0f596bc84670834119889b01d26b0403a8b0d001508ce119820d0a36425429996bc8a3703a4106800b94565af2185c59509ca1274e1293b51b4a138c185800b117a389426a85cd2c6a5e642088dc90a3508ce5f6820d316a08cc074849d39ba6b0403a96bd212a56b4e7893b50b2a09cc271830b191a22f48fa8785206221acdb24273b16a7194632861534ea59d402089bd04e508ce5f682dd046652a243dc87b17da681444d82dd2e4a71b4582820d358201d42418813316a4ed42ad487bb3fa21ec4bd82dd12724b944018bed0ac652a2119c23307267194485800092f708344e480e939ba43144bd99fd041a4b94b5a8a65100659d442e8d6517da6b04b10807508ba165427286610da6164a43dc97b10f62c34a54487b913667f4106864b10f6032c79e990d024a092a4bdd9fd041a7274a6e93dd1742194cd4480751e7a5104972880312f648e41dd497bb93a194c03a94dd17da158c91c82dc89074254bb280ca8aa70c8cd224653ae8a29ccb5e486b8caa5e6490c8b0d1eea1654246903920920b54a1695b50b7a1394208886b120a5d143299b6c90d72c347ba8d0104522414d229b6d25ca330245dc9fd1cda3134ac2833d34aa5234e2c94d12e522e54db28e2505ba2b6c4008be511752b6e32a91f5187a74d44328cad2cea6914a349c9919822b6cb6c48bb9002531459a88bb20111eeeba293dd2d7a123489e84e5218a3dd446d8d65112a3e543c8967534ea74a4208824903da1c14a568025256240c433c89e10f7601f246dc4e5218a62d4279848d0b266a94e12913d1eea39b46268895276a02ac47d96a50e0a2784b1887f295f75374b0090952cea2ff457d845d1446489446d9cdc95f75374b00967515f66242165c2cb0fe506eeb5e94dd2c0259d40dd9cf1227a5374e6e8afb10d60b742a98315119a6914852944917fa405499088951a0a120ca96486bb9e22bec16e8315214a2ff43ca967523e221acd2294790e8a46544bd486bacea73c457d82dd062a42945fe88cd147a44f443582d52a5a0654db29cb926ca48642b984b090d715f443581e305e52bee89e8e6d189a52b457d833d126a486442887eb309106eead688db97da43141e9c4fd387a719430a84e300c60f4a57dcda1168a204a3f5d7d52e6a44f4258896d1eea189420487ea91e72bec4794a2b945623ca1fdc3fb11e5096e12d88f2900758e4479446b88d623ca351c6a311e51fee39c88f283f707ec479415382a623ca11dc23b11e5010e02188f285c7398447941eb83d623ca525c54111e5014e02988f295572aac4794b0b961623ca041c3e911e52d6e0f088f289772b8447943cb879623ca1edc3db11e514ce29988f28497092c47943f387e623ca26dd27911e50ace15988f2821753e447942f3aaaa0bca5e5cdd511e51c0e56a88f290f72b94479464bb55a23ca069c8d911e5032eda688f28e2753b44794a5b841223ca22dd2c511e524ce90688f28ea713940a287528157057496680aa8b27164c81c44f389aa7234e8684f2907724cc41d4483b59a30f46aa8dfd1cfa1694241845b1af925ee89e96e895b717f459281c28fa74894ca09c3d221a070a2e5c5cb17d9050ee9a814292c759744b141c3838644e22f1c3ed0bc52a2ec9a88f28d770c8c9ee495b9eea5ab420e868d12b52bee30a850d15f622ca451c8a30d75272eb2e89ca8b370b74191927491670c8cb3a415b9b4a056c6fe452b984a27f429588b33af914ae61293b513fa369475489e50a5623ecc26452b8b3614aa519ca3315161f4a515c3f32129270e19189c281871f1461280c30f5111aea6e846b2a5a28ac1408adb24e128aea6e846b2a5a14f4db2823d145625ecba2835d0d9230f41fd861502a62ff48da860317d911ae466846a92f73934c508b0b08d708ec934425b8a7a6b5427881eb04b504aec7a856d025512ae14e886516ea3d225cdc83d1735046e5fe978517da46d49da908d0f5a) (q (ReplayFast.packedGroup 6 0x127433a83d30b0645d400189ac9537511454d823306462d8ca6e8f950ff658042a998991166198c2e593b50b362c2c25a820b36c92a6e54d832303762bea54dcb6304670c8c119452bacba2254295400380061c4c2de8a9a8607225418143338c9a0cca15dc2bb00ea2f2c25d42bb85760b7452d8cb50ac659d404193dd09a608cc7a84bcb8ac659d404193dd29ba73245e591f505760eec16e94ad14b632d404193dd046619625e5c5632cea020cbb04a5b8ac659d404193dd09a60aec16e94dd39ba224403a8a5b077605e252dca5b17966b822b1c08327ba134ca6e856339ba5af42b89ad500ea1cf4581456384665d1404193dd0a1a158c03a846b0311158e15d82dd097626f41dd856317d911ae04193dd09a66b5225dd6bd01064f7426982bb29ba12ecd6a846b04b654b426d82988107020c171967481070aec04180750bc60b74a5696bd04665d1411d89fd0c5a32d440d8a4b14b600e2171c2332e8a74d428682332e8a597404180752d7a08ec4fe82bb05ba40b43168cb51cda3134171800881075af411d881b359a08ccba28e6d29ba31340fd80830e061174b3a9d350d0669144dd95688477737440d82bb05ba08ccba2879529ba5af4b2e876517da08ec0a98a3d244a0f6c2c580751b7a176ca5685e32a42691439e939938ca138c6469a1d25624cc4c7c841d07ba1dd4a8680e30456143427d872a82a7737415d8bed276a0b743b282332e8a59747368c4d08ba39940a989332cea74d4286811b0256023493683e310ea1c1431d845323321d6c249894317b663f2499cbed05760b7411997452cba206c2698083126601d41e58a8b295a178c30a85eb230a5a94a6c411b9036117411997451cca0aec11d8bed05ba597426994dd3a6a143408d9b6517360bec03a86a309d621d459a8ebd23ba0a0c08544ebacba17aa17dc50d1cca59742f1848d09d60bea0a9c81b2d7a0aec0a9481b85760b743b296bd05760b741199745103618b47329cdd08ba48945f68aa3146201d240dc2bb05ba206c03a94ad0df6190c81c46fb903601d415d82dd08ba48945518bec90370aec40d845d239206f4518481b8576206c16e82332e8a1bece9a978510ca59d4db29a4514664b944b18bec9467332424a84d30576012237dc1650576206c16e82332e8a39b4626909517da2ff4e1298b5276a1bec64688bd343a09c43d898f9274228cc26584230f6646624ddc73d0a1a59744dd44d385760b742699a451e5a6d94846876505a60d749ee8d15080a59d461e82332e8a046cb10845d212a170c0b280748237143408d42d3ad7a134cd228f2d36ca0d749ee82bb05ba08ccba28e6508ba73c490296212f1a2fb45fe93b505a6106c95e44d3a9ba5af4269845d39e2202c51182bb05ba5af4269845d0eca73c4119974529ba42545fe993d17da4ed41fd81fb0336258c37d89bd343a59d4af08c3505a66d921fdcbed27ba0b743b2922500ea52b466685e315464e64e3284e3191a4ac420e91851515202eb5e84d308ba0aec0de91c88d0708ccba284e5057661e2269c4d300ea059415d82dd04665d14214920517fa64f4bc68bed276a1a0c37d9a1d2bc20b4cdb2853d186a4f74405967489a708ccba28b75187a0aec3a284d336ca14f461a93dd2cea399440583fb0c2a2fb4b2e93b538ba0f8c43a44d385760b74a5682332e8a1c84e6e8b0327ba399426985e311565612581c2bb05ba11ac19886438c862fb215dc2332e8a0aec5818a3d14c630f429e835d36ca1b24b5e875339ba49c48da8bfd17da2fac3014a63ad7a0aec3a98f7939b91d4e5819cf102ca01d4a6e82bb16d269143a2823325212c0e15d82332e8a537458180752d7a42541408bfd16d273744fe9a4517d61d4c531845d0d9213940a2816d357208a23a9c2332e8a0aecb5e909517d62fb49da9c2529ba2da4d22828139ba27f4902978d17fa2c0c03a8e6d189a30f4e2a853d327a1d4cb3a9b6508ba014c4de9cb522ca4354616867906961ec413d88750af6234c34d84e309ea07cce868e2d157a31143e54beba9ba1854286967538aa6822581c2bb29ba2c0c5f5909496070aecad89cdd04665d144fe94dd1606276c0398a030866117436484e5028a240c16a832b052a1cf424d8bec86572ab4d4a823c9207407469894f50e7a29e4c86892d17fa30f440049db85762c0ca6e81a1340a276c4818bd512fa080411e49db857656c4e6e90c504665d1416a80451ff2276c22e86c909ca0514195948d0dd6534215dc26b00ea059415d86830e06192c4018858857709ac03a816527ba08ccba282bb17fa5284119974511466d948da93dd05762ff4135807519525af4419826b00ea08ccba288a336ca46d49ee978505763e42419c26b00ea068415d81650c2a5af47249a6104d601d415d88a30c2a08cce9848a385762ff4135807502ca4f7411997450caa6924b3a8c352d7a0f644519cdd04665d144fe93dd0c5a09ac03a816505762ff432a9a492cea30d441992e51ac23324d228865166a21d433c80e317d920ceb5e88a339ba08ccba289fd27ba18b4135807502ca0aec5fe8655349259d461a8d65128220cc6b094bd13d22fb417989cb322a11ec9cc86c8906733245f69a45276a3842451c26b03310aee135807527ba08ccba28bed093a62d4ad8962139ba117461489fd09ca59749da82bb1146) (ReplayFast.packedGroup 5 0x4e1c9c32d7a537415d852d16c6166c54d93dd0a565d145f688b31dba61d45158c3d068a0bd463e9b652cea6914c649a75166225340e1807b0ec646942e94a2b96c6737454d8a2b057614b41f987d308ba14ac3dd80750b362fb421493b5112a13949ee98b509e62ff4862966d168a31340ad85350696253447d9c650bea74f43828b3310760baa1a5c59b29ba2d8ce6e8a9b14560aec29683f30fa6117429587bb00ea5d145f68429116661d49da93dd2cda2ff444a815b0b4a6d94c648b05316a1854d3a995107aa33f4112967522ca4774000834b023a5e72295c3f315364f745158b6339ba1f4c22e8c4d1cda0aec296966d0a562fb254dca9b2e8a28ac1f98b6339ba1f4c22e84e50b360aec29694dd218a5eb42c48a9b04d528ae3e9845d16c673742ca814527ba2a6cba243f396c60fcc2cd8a2b0e0601d415d909517fa160c32247038a7205943818bd5005a042a515c7d308ba2d8ce6e82bb0e7a28acad681c5212a2fb45fe86451b4a2a6c9ee841105661c12515dc3d16c6737415d852d145669d4862967507a62fb2515c2bb16c6191451547d38b360aeca6e8a3d0fa642540fd80750d7619123e9c7d30b964f723e9c7d3244a2d8ce6e82bb0a5a53747368c4d2cda282c539982d14f601d4e1e8bf51eea185411997452f5a18b461287a9018616b45e292b113c200441654233941629ccc16823300e9282e505832304d70aecd2c4323a44a2d8ce1e8bed057614b4e6e90c534ea0f4cb3a4a0b857614b4b3687d316c6737403a989914165a9480a842127425ec430a87a92e8a69d402096748fa728f439e87d28b970aec54d984094e728f43e9d8890fa66ca254dca9b14e601d22cdc59b0576172c2964b63857614b45b182bb01720aec296823300ea56c45b1c5cb0b3508ce11986bb0b362d8c0ec85ca8d772a6c35d83231f2a09ac29646bb8b063dd454d86bb161a198c46d80e9062a2d8c19193b5112a1accd228ba301561854d3a9cb5204259d2055c895093a2c347ba93b5210274343599a45384a02aca6e8c4d288a0b0c47d96a5135a00444f087f306060db4db29d09014a0ccc42983b9122a59a246dc323153609ace6e852d11b60c2c22e48db8b2a236a159c679276a0aca2c1c6630b062d8c07483f33221160ee12849d15361aec2c1855306462e8c185845d116656b48ba81c505021c4ce6e85bd0822080c34d48b3893a23c4459430b893a489413488b387a622ca5d1c73d091a1174e788ba28b072a6c35d8ccd1cfa1f14a2282c3064631342c1967534ea70f4134894d2b5a1174e328281061673722c1cda5276a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okNeg : (runProg 6 (evenMask 217) (sNeg,get4 sNeg 0) pNeg).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def sPos : Store4 := (n4 (n4 (n4 (n4 (n4 (n4 (l 0x1d80e102b010407a035) (l 0x8003f81b80c205e02c014007c020) (l 0xe106c034419a043) (l 0xbf04d415207f030810407801f)) (n4 (l 0x16008804101b80d4048014) (l 0x1b80d005802b811804c016) (l 0x3520e90308160086037) (l 0x3fc1ec0c105401840be028)) (n4 (l 0x1d00d00580230110028008) (l 0x4d807003701900a402c007) (l 0x6a02d013809804201d00b8058022) (l 0xfd070830414409d)) (n4 (l 0xe106f83601a00cd02180e006e032) (l 0xb005701f00dc052016) (l 235) (l 235))) (n4 (n4 (l 0x6a02100d406602e016008800c004) (l 0x7f83f41f40cd) (l 0x16008803801a80c8048014) (l 0xb704b01fc0e206802c015c082016)) (n4 (l 16510754985) (l 0xbf059810007f03881a00bc026) (l 0x1600ae038014806402c014) (l 0x5b02d016609b)) (n4 (l 0x1fa0c105a827c132023) (l 0xd80500264126088) (l 0x3f81600ae03800f8064028008) (l 0x26412c08803000d403c015)) (n4 (l 2015337) (l 0xe106082dc144091) (l 235) (l 235))) (n4 (n4 (l 0x1fc0c205802b810406a01d) (l 95668787273862) (l 0x26804101b80d405a019) (l 0x3f41800b50300100032015)) (n4 (l 0xfd07801f80e006102f015c06a014) (l 0x2000fe07103401780b0057) (l 0x1520a004f8264128087) (l 0x5f810007f03d01b8082037)) (n4 (l 0x5481fc0d606802c015c06c018) (l 12282404997) (l 0xc105d02c4144091) (l 0x1d00b003801a80c8052005)) (n4 (l 12282405012) (l 0x7e035010007e03d01700b004401e) (l 235) (l 235))) (n4 (n4 (l 80273342496835) (l 0x15603f81840ae046) (l 3514711) (l 0xce83a00e2043)) (n4 (l 0x3fc1fa0f607883a81820a2) (l 0x10006802080f80700300148098040008) (l 0x4a00e204101c00dc052024) (l 0xff06082dc16a096)) (n4 (l 0x4001fc0dc068031017807c026) (l 0x6300d406102f815c098042) (l 0x29007102c015c0a0044) (l 0x3881840bc05802b8104052015)) (l 0x4600ae03801b8080032014))) (n4 (n4 (n4 (l 0x33016004001a80c205e0280138084020) (l 0xe1060826412c094) (l 0xce83600e2043) (l 0xff07e837816e09f)) (n4 (l 0x3f41e00e106c02d813207f03801600ae04101c00d405201c) (l 0x1f80e106c02d014009f04e026412005e02e015c05201d) (l 0x26803801a80c8048019) (l 0x6a02100e80580290138088024004)) (n4 (l 0x1f80e104f02640fe029) (l 3416373) (l 0x10007f038816c0b0057) (l 0x26c03e01c00dc06a029)) (n4 (l 0x3fc1fa05e02c015c06a014) (l 0x1fa0e106f02d013e09804001c40dc06802c0118082034014806402a010) (l 235) (l 235))) (n4 (n4 (l 2089176) (l 3023207) (l 0x1fa0a904e82640fe068030015c080037) (l 0xfd07503841ba09b049021c0e805802b810c06e035)) (n4 (l 0x3401600ae04602080dc04c01f) (l 0x4d825407f03500e807003701900b0052022) (l 0xc10548274132091) (l 0xd801780b0057)) (n4 (l 0x7b02a413806102c0158082035) (l 0xfd07082d013e09904001c40dc0680230104068029) (l 3498343) (l 0x1b00b50590280132085)) (n4 (l 0x33006a030817409c042) (l 0x36014009904a02100ac01e) (l 235) (l 235))) (n4 (n4 (l 0x332042011004800c004) (l 0x7083041580a204c01fc0f406e03581600ae037) (l 0x1a102c011006a014) (l 0x26c05701f00dc06a019)) (n4 (l 3514649) (l 0xff05b82c814c096) (l 0x4a00d00380148098048019) (l 0xff07e83d81dc0be)) (n4 (l 0x5f02dc16a087) (l 0x1fc0e206102f00f8052011) (l 0x1fa0f6070830416a094) (l 0xb704c825c108056)) (n4 (l 0x5b8158032015) (l 0x2fc07f038818408201f) (l 235) (l 235))) (n4 (n4 (l 0x7401800ac018) (l 0xc105f81f806c01e) (l 0xa104c81800ac040) (l 0x7e83b01c209d)) (n4 (l 0x1d40c105b8288140091) (l 3514721) (l 0x7803000fe05702000dc052019) (l 0x13401b80d4048019)) (n4 (l 16510025825) (l 0x634084037011006402e004) (l 0x1e20ea06082dc1440a0) (l 0x1f80e106c815c06e029)) (l 0x26804101c00dc06a01d))) (n4 (n4 (n4 (l 0xd802180e406e019) (l 0xfe07102b80dc052019) (l 0x7002a413006803081600ae018) (l 17114595480)) (n4 (l 0x26c10e06102b810c06e029) (l 2015321) (l 0x1570340118066026) (l 0x6b034015c06e035)) (n4 (l 0x7f03081600ae04602080e006e016) (l 0xf1060828814009f) (l 0x9401c407a03801800b4052008) (l 0x5b027812e085)) (n4 (l 0x7503041500a203080a0042019) (l 0x1fa0fb05f02a013206102f015c082028) (l 235) (l 235))) (n4 (n4 (l 0x3041680a104c8180080015) (l 0xff07b030416e0b20540280132097) (l 0xb881840bc057) (l 0x3a01700b003801a80c8048014)) (n4 (l 0x63025207403501840ae042) (l 0x26804101c00d406401d) (l 0x3f01c20d8068833414009902c015c070029) (l 0xb305201d00a903401840b0043)) (n4 (l 15100993689) (l 0x15209f04c8258128091) (l 0x1fc0c205802b810406e029) (l 0xaa01d00c204d)) (n4 (l 0xe00490218108060) (l 0x7e83d81c20c105b80d0032015) (l 235) (l 235))) (n4 (n4 (l 16913203326) (l 0x2ac07f03081600ae046) (l 0x7b02dc1520a404e826412208003a01840b805802b0140082014) (l 3449129)) (n4 (l 17114833101) (l 14698111043) (l 0xfe07082640fc036) (l 0xc105082640c001c)) (n4 (l 0x7802dc1500a204f827413209604a022410007003401840b00460228104038015) (l 0x5d02b81580a2) (l 99516809453721) (l 0xfc06082a413e099)) (n4 (l 0x15402c010c06a019) (l 0xea06d0338198093) (l 235) (l 235))) (n4 (n4 (l 0xff07e83d817c068030815c06e029) (l 0x3881840b805802080f8070011) (l 0x1fe0fd05402740c0028) (l 0x13601f00e006e023)) (n4 (l 0x2fc08003f81840b603e) (l 0xfd07503701b40c10510274136092) (l 0x1fa0c105a8288140094) (l 0x3fc1d40b705a82b0144096)) (n4 (l 0xae04101b80d403a019) (l 0x2000c205e02c015c08201d) (l 0x3f818207e03001600ae03801b00a4032014) (l 0x5200d00580230110052019)) (l 0x1fe0fd07702dc1580a2))) (n4 (n4 (n4 (l 0x3fc1fa0de03a01a80c005f02c015c08403701a8070032014) (l 0x5200d00580280118052019) (l 0x26c05701c00dc04c013) (l 0x2fc08003f81b80b6057)) (n4 (l 0x3401600ae04601f00dc04c016) (l 15570501729) (l 2810137) (l 17114734761)) (n4 (l 0x2ac0ff07e83e81e00e004e01600ae046) (l 0x7802d00fe06803081600ae034) (l 2629943) (l 0x7b03701b20c005b82a413a09904b0250112056)) (n4 (l 14631461010) (l 0x30416e0a803f81800b005701c00a0032014) (l 235) (l 235))) (n4 (n4 (l 0x1fa0e106e834419804301c00dc052026) (l 0x8003f81d008203c01b80d4060014) (l 0x7b82d413a099) (l 0xda0670330180040)) (n4 (l 0xfd07b818006c01c) (l 0x7f03881840ae03e) (l 0x6c0140086028) (l 0xfd07d82a00c205e02b810407c028)) (n4 (l 0x1600ae03801b80d4052019) (l 0xfd06082d4140094) (l 0x2ac05e02b810c06e019) (l 0xf106082e81440a0)) (n4 (l 0x2a807403501800b40580270108038014) (l 0x7f038815c04c016) (l 235) (l 235))) (n4 (n4 (l 0x63031011e02f01680ac03e01d00d804001f00e0060024006) (l 0xff05b82c813e096) (l 0x1fe0ea0608288140091) (l 0x3f01d20e106d034419809903f815c070029)) (n4 (l 0xfc07083781b009904882040fe041) (l 0x34007f03d01b80d006202f01600ae037) (l 0xb404f026003c015) (l 0x312042011004800c004)) (n4 (l 0xce81780ae016) (l 0x7e03841b00a004f8264110084) (l 3547417) (l 0x3f81a80c005f02c015c08404101b80d4032014)) (n4 (l 0xfe06102b811806a01d) (l 12953321535) (l 235) (l 235))) (n4 (n4 (l 0xfd06082d815009903f81800b005701b00d4030014) (l 0x2dc14009904a0220108056) (l 0x11a07883b81600a904001840bc05a02c00f807402000f8070024007) (l 235)) (n4 (l 0x4d007003501680a403a014) (l 0xb004e82640ac040) (l 16577372308) (l 235)) (n4 (l 0x26c03e01c00dc032013) (l 0x4d008203801a80b4052014) (l 0x1d40c105f82b014409f) (l 235)) (n4 (l 0xf10548298132091) (l 0x32a042011004800c004) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 3514697) (l 0xa804e0260050015) (l 0x7e83841b8099) (l 0x7e82000fc07103401840b805802b0140060020)) (n4 (l 0x8003f81b80c205e02e016007c020) (l 235) (l 0x8003f81b80c204101c00c004001f) (l 0x33006d02f817409c042)) (n4 (l 0x38016807f035815c082037) (l 99517748977817) (l 0x14009b03841bc0d004e026408203e01c00d4060029) (l 0x1fc0c005802b810808203701a806402c014)) (n4 (l 0xb60490218108036) (l 0x26c07f01b80d405e029) (l 235) (l 235))) (n4 (n4 (l 0x10007103701a00c205c02c0140060020) (l 0x4001fc0c205c02c015c08c020) (l 0x17f02f01600ae046) (l 0x2fc08003f81e80e205e)) (n4 (l 0xa804c01840b2028) (l 0xfd07082d413a094) (l 0x1fa0dc06082c41520a2) (l 0x1fa0dc05b0184086035)) (n4 (l 0x14803401600a0043) (l 0xff07e83d819e0be) (l 0xbe04f8264080023) (l 0xcf051024810c084)) (n4 (l 0x59021410206102e010c082037) (l 0xd8050026412c085) (l 235) (l 235))) (n4 (n4 (l 0xcc06300d406803081740b00570260110084016) (l 0x7f03c01c00b403f81c00d2057023010407c037) (l 0x3f418209801b00d4030015) (l 0x6a00e2068031018408c043)) (n4 (l 0x58010006102d816004001f) (l 0x5b828c128034) (l 0x7e83841b80d805a021c0e805802b810c06e035) (l 0x6d0338198085)) (n4 (l 0x6600d405a028813008e042) (l 0x1b00b50500264122085) (l 0x3f81600ae04101c007c032014) (l 0x4001fc0e206802f015c07c026)) (n4 (l 0x7e02dc152070) (l 0xa002000c204101f00e0052011) (l 235) (l 235))) (n4 (n4 (l 0x7e83d81c20d906082f816e0a2) (l 0x1fc0e206802c015c04c016) (l 0x2f01600ae03e01c00dc064016) (l 0xe8070836406c018)) (n4 (l 0xf105d02c41520a2) (l 0x580100071030816009a020) (l 0x15703a0160088014) (l 0x6082fc16e07103081700ac01d)) (n4 (l 17114833005) (l 0x5c010007f03881b00d0030) (l 0x3f41ec0e106c830416e0af) (l 0xff07e83d81dc0de)) (l 0xf1070036016c043))) (n4 (n4 (n4 (l 79169333698569) (l 0x1c20de06e036013a099) (l 0x15602c015c06e007) (l 0x3f41820b6054828810007f03881b80d006102c015806a019)) (n4 (l 0x1600ae03800c8058028008) (l 0xda0670330130018) (l 0x3fc1c00c105402640be028) (l 0x7802d00fe06102c015c068029)) (n4 (l 0x3841820b705a82c81600a80538288130096) (l 0x1c00b603000e4052019) (l 0xfd06e02c415c0a2) (l 0x14803881a00c2043)) (n4 (l 16912810089) (l 0x1fa0c105a01fc0d006002c015c08c03701a80c8052018) (l 235) (l 235))) (n4 (n4 (l 0xff060827c132091) (l 0x3f013e09903f01c4062029) (l 0x4001fc0b005701f00e006e01f) (l 1769655)) (n4 (l 0xfe0780380102041) (l 0x6082c013a099) (l 0x7083601a00cc0380118086037) (l 0x26c04101f00dc06a026)) (n4 (l 0x8003881b00d006102e0160082011) (l 0x70026006c018) (l 0xf005a02600e0015) (l 0x1fa0d906082dc15009d04c81c40c205002000e406c028)) (n4 (l 0xae04101b80a4032014) (l 0x7402c015c08803801b8080032014) (l 235) (l 235))) (n4 (n4 (l 0x136093030810c082021) (l 0xce81780b0057) (l 0xc802000fe06102f016808203e01d00e006002f010007c038012) (l 0xfe06d033819807e)) (n4 (l 0x2dc15209d04c82140c205802b0140082011) (l 0x7082640ac036) (l 0xa0020008203e01c00c003a015) (l 0x2cc06e034011806e029)) (n4 (l 16108085391) (l 0x4001fc0e205802b80c0032011) (l 2810185) (l 0x14807802a412807003401840b005701b0078038018)) (n4 (l 0x7b81840b005702080e006e023) (l 0x2000fe06102d816007c020) (l 235) (l 235))) (n4 (n4 (l 0x1a00b005701f00dc02c007) (l 0x3f81e80e205802b810407c016) (l 0xbc05701f00e006e029) (l 0x7f83f41bc0be)) (n4 (l 0x1f80e106f82600bc05702080e006e029) (l 16980344955) (l 0x6102f01600ae04101c00dc032014) (l 0x1fa0ea06e02c415c0a2)) (n4 (l 0xb802000e206e0340140082029) (l 0xfe07103401840b0057) (l 0x1fc0c205702080e006e016) (l 0x7e83b01b80b3)) (l 0xb605a01600ae03801a00a4032014))) (n4 (n4 (n4 (l 0x6601fa0b405482580e006a03401800b4058027011008403500f0070030015) (l 0x3a816e0b305602a414e0a2) (l 0x3a01820b0054827c122088) (l 0x1780b005702080d403e019)) (n4 (l 0x2c00710308170082019) (l 0x3f81d00e204101b80d405a014) (l 0xfd07503a01820a204c81600ae03701a80c804c023) (l 0x2dc1500a004f827413209604a0244108056)) (n4 (l 0x33006a02d0138098042) (l 0x25003801b80a4048019) (l 0x8003f81e80dc06801f00e006e026) (l 0xfc054015c06e019)) (n4 (l 0x7b02a40c205802b010406a01d) (l 0x6d0338198087) (l 235) (l 235))) (n4 (n4 (l 0x3841820b70510158042019) (l 0x26c07f01b80d403e019) (l 16980590797) (l 0xae03800c8058028008)) (n4 (l 0x19d03701a00c4057) (l 0xfd06e02dc15209d04c8254108056) (l 0x1c00d8054027c13205701c80dc06a028) (l 0xff07e826006a015)) (n4 (l 0x7e026006e029) (l 15571099801) (l 0xba05882a4144091) (l 0x1ad02f01600ae046)) (n4 (l 0xa80490218108028) (l 98966515687445) (l 235) (l 235))) (n4 (n4 (l 0xdb051024810c084) (l 0x6500d404101d00c4052022) (l 0x7e83e81b40c104d824c086037) (l 0x5b82a40e0043)) (n4 (l 0x16e09f04e8264122085) (l 0x7e83e815006002b811808203801b80a0032014) (l 0x1820a204e82640fc056) (l 0x7f02780c205f)) (n4 (l 0x1fa0fb059026c1280930310118086037) (l 0x7002600c0036) (l 15571026103) (l 0x1640940218104072037)) (n4 (l 0xc105f82dc1580a2) (l 0x19c03a01c40d406803001680b004e023011008401c) (l 235) (l 235))) (n4 (n4 (l 0x4d00e803c01c00d4064019) (l 0x7e83e80da05d) (l 0x1fa0dd060018008001c) (l 0x15403a01a80c005d02d016009c0420208084032014)) (n4 (l 0x2fc08003f817807c033) (l 0x2fc07f038818409e03e) (l 0x3481600ae03e01c00dc032014) (l 0xe106f834419804602180e006e029)) (n4 (l 0x1f80f10548274132040) (l 0xc1054828813e09d) (l 0x7082dc14e05602000e4052019) (l 0x3f81bc0b404c02100e8058022)) (l 0x1c20d804c8250110085))) (n4 (n4 (n4 (l 2089192) (l 0x10006102f01600a004101c00a4032014) (l 0x1600ae03801b80c8052007) (l 0xfd06e836019e0b204a01800b804302080e006e01a)) (n4 (l 0x3a01700b0038010006402c014) (l 0x2fc08003f81b807c03b) (l 0x19804001fc0f606f03501840bc058021010403e014) (l 0x2ac05802b811806e019)) (n4 (l 0xb705481c00c0018) (l 0xea06d0338198087) (l 0x3a01840be05701c00dc032014) (l 0x58410007103701a00a0030)) (n4 (l 0x7e830416c0a803a01600ae03801a80a0032014) (l 0xff06f02dc13e099) (l 235) (l 235))) (n4 (n4 (l 0xfd075036816409b049021810a060023010c082037) (l 0x7f83f41c209d) (l 0xd005e02c015c088008) (l 0x3f81d00c205802b810403a014)) (n4 (l 0x3040d205802b80dc06a019) (l 0xff07b02dc16a0b205702a005001e) (l 0x26809501e00e006a032) (l 0x7e03800ae03801b80c8052016)) (n4 (l 0x62006c01e00c005c024006) (l 0x7e83a81820b60598274136085) (l 0xf605f02dc16a096) (l 0x6d0338198056)) (n4 (l 0x2c810a07e0308170086037) (l 0xd804f8264122087) (l 235) (l 235))) (n4 (n4 (l 0xff06082fc1580a2) (l 0x54826412c07003000d403c015) (l 0x3f41b40c005902701360920428184086037) (l 0x7083601840b5051026412c091)) (n4 (l 0x4001fc0bc04101c00dc06402f) (l 0x35007f02b811806e01f) (l 0x7f83d81d40de05b82c81580a2) (l 0x9b83a40ae023)) (n4 (l 0x1c20b604c810006c031) (l 0x25006801c00c0052023) (l 0x3f81a80c005f02c015c08404101b80d402c014) (l 0x1840b005701c007c032014)) (n4 (l 0xae03801b80a4032014) (l 0xc1054828813e099) (l 235) (l 235))) (n4 (n4 (l 0x2ae07f03a01780b604101f00dc06a032) (l 0x15c08c03801b808003a019) (l 0xda0670330168034) (l 235)) (n4 (l 0x7802d80d2036) (l 0x5701f00dc052016) (l 0xbe05b82c813e099) (l 235)) (n4 (l 0x2f01600ae03801b8080032014) (l 3481969) (l 0x740380052023) (l 235)) (n4 (l 0x13a09b04281fc0e806102e010c082021) (l 80273342496854) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 0x7f03f41c20c105f82d816a0ad) (l 0x5b82d413a099) (l 0x2f01600ae03801b80c804c016) (l 2064473)) (n4 (l 0x15207f03801800b005702080d402c015) (l 0x26c11602b00f80700370190078030012) (l 6510288963) (l 0xff07e027c132040)) (n4 (l 0x26c04101c00dc06402f) (l 0xbe05b82d412a023) (l 0x1fa0e006e02dc13e08003f81c40c004101e00e0060018) (l 0x26803c01c00d4048014)) (n4 (l 2433305) (l 0xf60708300080018) (l 235) (l 235))) (n4 (n4 (l 0x7002600b2057) (l 0x7e024810c084) (l 0x708304132031) (l 0xe005401780b003701a80a003e01d)) (n4 (l 0x2fc07f03d01c408203e) (l 16510615704) (l 0x16c0a90408184082036) (l 0xb002000c205e02c011402a009)) (n4 (l 0x5f810007f03d015c08201f) (l 0xce81840bc057) (l 0x1e20c105b828813a099) (l 0x3841820a203f81600ac03701a80a003a019)) (n4 (l 0x15403a01700ae014) (l 0x1fe0b70540184080028) (l 235) (l 235))) (n4 (n4 (l 0x3f41ee0e0060827813207f038815807c01f) (l 0x6082d81500a7) (l 0xbf05980fe06e034017808c03e) (l 89620802109591)) (n4 (l 0x1fe0fd07b03c41820be) (l 3481929) (l 0x3081600ae04101c00dc06401f) (l 0xb604e00d8032015)) (n4 (l 0xfc070028413207f03a01a40ae020) (l 0x1820a804c81840a2028) (l 0x1fa0b50358180032015) (l 0x7803000fe06803081600ae040)) (n4 (l 16510623897) (l 0x154030816006a01d) (l 235) (l 235))) (n4 (n4 (l 0xe106e036019e0a0) (l 0xb304980d006202300d8050006) (l 0x3fc1fa0f6070036817c09e) (l 0x7f03c015006102c015c08203801b8080032015)) (n4 (l 0x16a0a804c81840ba028) (l 0x1fe0ea05f82dc1580a2) (l 12953321521) (l 0xab01840bc057)) (n4 (l 0x1ec0be05b82d4150028) (l 0x2000fe07a03881780b0057) (l 0x1d40e106082dc144091) (l 0x16c09e02b80d8032017)) (l 0xb081840bc057))) (n4 (n4 (n4 (l 0x10007f03a0104078035019009003e019) (l 80273342496803) (l 12148162693) (l 0x14807001c40d0043)) (n4 (l 0x4001d008203e01b80d403a019) (l 0x3f41b20b705481840b80560280104040011) (l 17114603673) (l 0x1f80a2050027c12006802f01600ae04001c00dc052008)) (n4 (l 3547423) (l 2548009) (l 3547445) (l 0x14903a0160088014)) (n4 (l 0x2e008003881ac0d0030) (l 0x1780ae03e01b80c804c016) (l 235) (l 235))) (n4 (n4 (l 0xff07e83c416e056) (l 0x1fc0b005702080dc06a01f) (l 0xab01600ae016) (l 1482915)) (n4 (l 2548021) (l 0xe006d0338198060) (l 0x2a807402f816c0b0014) (l 0x16008803c01c00d4064014)) (n4 (l 0x2fc08003f81b8076037) (l 0xb301a00ae023) (l 0x1b00b5050027c132093) (l 0x10007103601a00c205c02c0140060020)) (n4 (l 0x7e02d813a09904a02200ae017) (l 0x1fa0a804001fc0e205802b80d4050015) (l 235) (l 235))) (n4 (n4 (l 0x26c0b402b80dc046019) (l 0x15009804a0104072028) (l 3547447) (l 2941225)) (n4 (l 0x3f41d40dc06082b81440a0) (l 0x26c03e01c00dc06a026) (l 0x10007103581a00ae030) (l 0xfe06802c015c09e03e)) (n4 (l 0x1fa0b403f01c40c205802b8104068029) (l 0x1fe0ea06082fc1580a2) (l 0x1980aa01d00d406102c0138088042) (l 0x8c01840b004101b806402c014)) (n4 (l 3252517) (l 0x2a80dd03a015c086019) (l 235) (l 235))) (n4 (n4 (l 0x1fa0e106082a414409d) (l 0x13601f00dc06a029) (l 0x1c20dc067828013e091) (l 3547433)) (n4 (l 0xd405a027013008402200c805400c004) (l 0x15503f81c40d0043) (l 0x5f02dc14c096) (l 0x19d02c015c08c016)) (n4 (l 0x7003701b20c005b82a413a0990480220108056) (l 0x58010007f030816c0b0020) (l 0x32806a01d00b8058022) (l 0x1600ae03c01c00dc06a019)) (l 0x9a81d00b005701c006402c014))) (n4 (n4 (n4 (l 3350811) (l 0x1c20de06e036013e099) (l 0x15603081600ae04f) (l 0x30a042011004800c004)) (n4 (l 0xa004c825812807403400f007003701a80a404c024) (l 16174735529) (l 3383655) (l 0x1980c882000d406102f01680b004e02100c405a020)) (n4 (l 17114833116) (l 0xe005a02600c0015) (l 2892117) (l 3481897)) (n4 (l 0x1600ae03801b80c8052013) (l 0xb704e025c12a087) (l 235) (l 235))) (n4 (n4 (l 0x136035010807403801b80c805c02c0110064024004) (l 0x2c015c08c03801b80c804c016) (l 0x6800c205e02e01600a0020) (l 0xcd051024810c084)) (n4 (l 0x1780b005702080dc06a019) (l 0x26c07b01f00e006e016) (l 0x1fe0fd07d03d81e00b404e01800ae04101c00d4038015) (l 12282404885)) (n4 (l 0x33206a01d00b8058022) (l 0x2ac07f02b807c032016) (l 0xa8030817c05001f) (l 0x3dc1b205702080e006e023)) (n4 (l 0x2aa07f03081600ae046) (l 0x5c010007103501a00c005f02e810806001c) (l 235) (l 235))) (n4 (n4 (l 0x7102c00e00600290130080032014) (l 0x3f41f40c003001600ae04001c00a4032016) (l 0x30016409603f010006c01e) (l 0xff07d03c01bc0ce)) (n4 (l 0x5fc16c0a904001fc0c204101c80d404001f) (l 0x9b04601f80c105b015c06a019) (l 15569698851) (l 0x1c20df06602d013e034)) (n4 (l 0x5c010007103701a00c2030) (l 0x2000e206102f01700b0057) (l 16913203254) (l 0xce82a413a09903f81c40d006102b010407c03701a809c042010)) (n4 (l 0x7e83e81d40c1051028013e09d) (l 0x1fa0fa06d036413609302b810c082037) (l 235) (l 235))) (n4 (n4 (l 0x1ec0c105b82c8158096) (l 0x1fe0fd07b03c017c0ae) (l 0x6801f00e006e03201800a404c024) (l 0x3fc1ec0de05702b014409f)) (n4 (l 0x1fc0b605a01f8072029) (l 0x3f41f40e105400d4050015) (l 0x15403a01700b004d) (l 3449113)) (n4 (l 0x2e01600880380100064028008) (l 16980336797) (l 0x33a07f03881600ae04f) (l 0xe006082dc14009d04c81c40d0056)) (l 0x47823405e02d00f807402000f8070024007))) (n4 (n4 (n4 (l 0xc1050818003c018) (l 0xe005482600e0018) (l 0x3f81840b00570280104040016) (l 0xa9050026412c09404001fc0e206002c015c08203500f005c02a007)) (n4 (l 0x10007f03881780b0057) (l 0x1fc0d406002c015c08404101b80d4032014) (l 0x7402e015c02c014) (l 0x2f01600ae038010006402c014)) (n4 (l 0x7f03081600ae04101c0064028008) (l 0x3f81c40d004101c00dc06a026) (l 0x14802b8110052019) (l 0x31806a01d00b8058022)) (n4 (l 0xfc07802040c2041) (l 0x1fa0fa07083781b80d2068833016c09a03f8140086029) (l 235) (l 235))) (n4 (n4 (l 3547457) (l 0x60829c10c029) (l 0x5200d0058023011004a005) (l 0xea05f82e81620a5)) (n4 (l 0x1a103d01d00c4032) (l 0x1c20d804f826412c088) (l 0x1fa0fb07502b81580a2) (l 3383583)) (n4 (l 0x3081780b005701c007c032014) (l 0x55c1f80f105482800fe06102f01600a0020) (l 0x7f830416e0a0) (l 0xb303a40ae023)) (n4 (l 0xb304d80dc06801f00e006e026) (l 0x7e83e81c209d) (l 235) (l 235))) (n4 (n4 (l 0xfe07102c015c04c016) (l 0x15602b810c06e019) (l 3318043) (l 0xb005701c00dc064007)) (n4 (l 0x70030417e0b504c8254122056) (l 0x32206a01d00b8058022) (l 0x7803bc19c0ae) (l 16576921686)) (n4 (l 0x1f80e006082a413207f03401600ae035) (l 0xb303c016807f03401880ae034) (l 0x19d03d01d00c4032) (l 0xff05f82dc1580a2)) (n4 (l 0xb002000c205802b814008201f) (l 0x7f830016a07e02b8100032017) (l 235) (l 235))) (n4 (n4 (l 0x9b81d00b005701c006402c014) (l 0xf605b82c814c017) (l 3383639) (l 235)) (n4 (l 0xd005802b80f806e007) (l 16510615577) (l 0x2000fe07103081700b0057) (l 235)) (n4 (l 0x16603d81b80d0026) (l 0x10007402080f807803801a80c8040014) (l 0x1c20d80680334132043) (l 235)) (n4 (l 0x9c04c015806a015) (l 0x1840b5051026412a086) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 0x33015404001d00e206e03501a00b40580270118088042) (l 0x6600e206a03081680a2042) (l 0x2ac0a802f0160050016) (l 12953444519)) (n4 (l 0xfc05b02780ae017) (l 0x1fc0e806903081700ae020) (l 2892097) (l 0x15602b811806e01f)) (n4 (l 0x1c20de06c034019a043) (l 0x7e02400c2051) (l 0xff07e83781820b7) (l 0x3c016807f03a81a00b00570230110068008)) (n4 (l 0x1800b60540260080039) (l 3383607) (l 235) (l 235))) (n4 (n4 (l 0x1fa0dd067030013a040) (l 0xb303dc0e2043) (l 0x1fe0fd07b03b81c20d9) (l 0x3c41a00a9050026412208e)) (n4 (l 0x2ae0fd07d015c06a014) (l 0x5f02dc16a096) (l 16913334398) (l 16577372324)) (n4 (l 0x6c408203801a80b4052014) (l 0xce83841b00a004f827012c09204701600ae046) (l 0x5b0278032017) (l 0x3c017e0b105602a0144090)) (n4 (l 0xff07e83d81bc0be) (l 0x7e83700fc056) (l 235) (l 235))) (n4 (n4 (l 0x9e04d025007f03a01a007e03a01c00dc06a0320148090038017) (l 0x1e00e005a026010007f02c015c052015) (l 0x3f81c40bc04101f00f0060020) (l 0x1b80a9050027c13a09904a02440ac01e)) (n4 (l 15571091608) (l 0x3fc1fa0fa07b03c01c20a803a015c08203c01a80a0030014) (l 0x1a00b005701f00dc04c016) (l 0x3f81600ae04601b80c804c01f)) (n4 (l 0xab01780b0057) (l 0xb3010c06e029) (l 0x1f809f04c825c10c084) (l 0x1fc09904081c4082036)) (n4 (l 0x3f41f60b705a82b0144096) (l 0xc205802080dc06a01d) (l 235) (l 235))) (n4 (n4 (l 0x3f41ee0c105a02a013207e02c015c06a01c) (l 0xe806c02a40d2036) (l 0x3c016c07f03801780b005702080e006a029) (l 0x2000fe05802b80e006e01f)) (n4 (l 0x17007083601a00cc05b01c40d0043) (l 0x2a814803a01a80d006102c011808804201a80a4044015) (l 0x26c05701f00e006e013) (l 0x7882a40ac036)) (n4 (l 0x3701a00b005701f00e006e016) (l 0x32a06a02d0138098042) (l 0x15c08c03801b8080032014) (l 0x5f810007f038818408201f)) (l 0x7002600fc036))) (n4 (n4 (n4 (l 17114833132) (l 0x13403a01a808403c01c00d405c02c0148088028006) (l 0x1d005702080e006e023) (l 0xb403f01800b005701c00d0052014)) (n4 (l 0x2fc08003f817807601f) (l 3383679) (l 0xf00490218108070) (l 0xfd059829410007103401580a004101c00dc052026)) (n4 (l 0x3f81fa0fa07081f80b005701c00dc052019) (l 0x26c07f02080dc06a026) (l 0x33204201a808802a006) (l 0xa104e82640c0040)) (n4 (l 0xe106082a414409f) (l 0x19c03881600a0043) (l 235) (l 235))) (n4 (n4 (l 0x1600ae03801b80c8052016) (l 0x15006802b80dc046019) (l 0x7e83641820b7054027013207103081600a0028) (l 0x19d03f81a00b005702300dc06a029)) (n4 (l 0x5b82d4148094) (l 0x1ec0ef05f02dc1640af) (l 0x70830417c09802b80dc030017) (l 0xb504c825410c056)) (n4 (l 0x3f01820b605082640e806102f01600ae035) (l 0x31806a02d0138098042) (l 0x1fc0b005702080dc06a007) (l 0xfd06e02d4148094)) (n4 (l 69826572460119) (l 0x58010006102f016009a020) (l 235) (l 235))) (n4 (n4 (l 3137889) (l 0x1fa0c104c0250068018) (l 0x16c0a9038018006c018) (l 0xff05b829813e096)) (n4 (l 0xea060828813e091) (l 0x6082dc14009f) (l 0x1780b005701c00dc052016) (l 0x1fe0fd07b03a41c009c)) (n4 (l 0xe104c8250110085) (l 0x7e036819c0cc) (l 0xc105f82b014409f) (l 0x13401e00dc06a019)) (n4 (l 0x6600e206a02d014409c042) (l 0x11807083041500a104c0160050016) (l 235) (l 235))) (n4 (n4 (l 0x1fc0d606803081600ae016) (l 0x3841820a905101fc0b005601b80d403a019) (l 1900727) (l 0xe106c030816a0b2051027c132097)) (n4 (l 0x2000c205e02c015c0a0020) (l 0x4001fc0e206802c015c09e030) (l 0xaa81780b0057) (l 0x1ec0be05b82c812e087)) (n4 (l 0x1fa0e106082d414409f) (l 0x7803bc19c0a7) (l 0xea06d0338198085) (l 0x3601820a804f02640c205802b80dc06a028)) (l 0x5540d004601f00e006e026))) (n4 (n4 (n4 (l 0x3f81c40d006102c015c09e044) (l 0x5801f00e006e026010006402c008) (l 0x2c015c08c03e01b80c804c016) (l 0x1a00b005701c00dc052019)) (n4 (l 97318457368713) (l 0xf005a01fc0de034) (l 15570133046) (l 0xab01780ae016)) (n4 (l 0xb604e026006c015) (l 0x46415009e03f815c050016) (l 0xda067033016c036) (l 0x4001d00c205e02e0160040014)) (n4 (l 0x7b02dc1640a904c821c108056) (l 0x3f81840b0057023010406e029) (l 235) (l 235))) (n4 (n4 (l 0x1fe0e105400d805001e) (l 0xff07e838416e09f) (l 0x15707e830414006002c00d4030014) (l 0x1c20c105b82d006801e)) (n4 (l 0xfe04e02600fc015) (l 0x5800fe0710308170040019) (l 0xa104c818003c01c) (l 15033884824)) (n4 (l 0x1d00bc05c02c015c02c014) (l 0x10007402080f807803801a80c8048020) (l 0x4201a008803801800a804800c004) (l 0x5000e206102080f8070011)) (n4 (l 0x7003040fe071034015807003701a80c0052026) (l 0xbf04d810007f01c00dc06202f) (l 235) (l 235))) (n4 (n4 (l 0xb705a82a4128085) (l 0x3f81a00c205802b8110052007) (l 99517144998021) (l 0xc005b02a0072019)) (n4 (l 0x4001fc0e205802b80c0022008) (l 0x7b02f816e0b20540254108028) (l 0x7e83d818207e035815c032017) (l 0x1fa0c105a828814009f)) (n4 (l 0xc603fc1f809f04c81d00e206a03401840ae04201c00a404c024) (l 0x6082c013e09d) (l 0x15607e83a81c20c105b02d414405802b811806c019) (l 17114832989)) (n4 (l 0xf605b82d415e096) (l 0x4001840bc05c02c015c040016) (l 235) (l 235))) (n4 (n4 (l 0x4d80fe04101c00dc064026) (l 0xfd07b030413007e03001600ae03801b00a4032014) (l 0xb802000e206c0340140082029) (l 0x1c20b404c8100068031)) (n4 (l 0x33c1600a004f827413209704882200ac01e) (l 2892057) (l 0x16603701a00c4057) (l 0x1de0df06e8330130018)) (n4 (l 0x9e04e026003c015) (l 0x17e04001fc0d405e02d013809804202080b8058022) (l 12214394934) (l 0x9e02180dc032017)) (l 0x2f01600ae04101c007c032014))) (n4 (n4 (n4 (l 0xb605a026006c015) (l 0xbe05b829813e099) (l 0x31a042011004800c004) (l 0x5402000c205e02e0160050020)) (n4 (l 0x322042011004800c004) (l 16980566236) (l 0xe106f0340140099) (l 47832447131673)) (n4 (l 0x7f83f41bc08003a01c40d006102f815c0a004101c00c0052014) (l 0x3f41ec0b7054828013a09904882200ba056) (l 0x1fe0fc070837c0bc05702080e006e029) (l 0xd801840bc057)) (l 0x1d40c105d02c4144091)) (n4 (n4 (l 98966516727829) (l 0xfc07882a4140040) (l 0x3b41ba0da06082f813e09c) (l 0x18c03a01a80d006102b811808403e01c00dc052026)) (n4 (l 0x1f40be05d82c813e09d) (l 0x1fc0d406803001780b0057022010808203e01b80d406401c) (l 0x16007c03701a8080032016) (l 0x1fe0fa07b038417c09f)) (n4 (l 0x6002a00fe07103701840ac01f) (l 0x7e82d41620ad) (l 0xff07e83c01c207403801700b005702080e006c014) (l 0x33011f04001bc0d406102f0160084020)) (l 86865109786647)) (n4 (n4 (l 0x1fe0fd07b03c01da0c105f02e8150028) (l 3416405) (l 0x1fa0e104e82640fe07103401600ae041) (l 0x2fc08003f81c40bc03e)) (n4 (l 0x1b00a004e026410e035) (l 0xc1056028814009f) (l 0xbf05b82b014409f) (l 0x15607801c00c205e)) (n4 (l 0xfe05b02a013006102c015c082018) (l 0x4001840b805802b810403e016) (l 0xab01fc0c2057) (l 12282405028)) (l 0xe805c02b80dc032014)) (n4 (n4 (l 0xb002000c2058028013404001d) (l 0x8903701a008c03801800a402e007) (l 0x1e20c1050027413205601c00dc06a029) (l 0x13607e01fc0c004001b80d4032016)) (n4 (l 0x2f01600ae03800c8058028008) (l 0x5501c20dd06c83041740b705701600ac014) (l 0x7e03a01c2017) (l 0x7e83041740b105702a00c205e02c014007c028)) (n4 (l 0xa0020008203e01e00e005a025) (l 0x70830416e09f) (l 0xd005802b811002c008) (l 16980590685)) (l 0x1820b30568280130018))))) (l 235) (n4 (n4 (n4 (n4 (n4 (l 0x1fe0fd05a0180068015) (l 0x2d81520a004f827412808603a01a00c205e02c015c088036) (l 0x4001840b805802800d404001d) (l 0x4001fc0dc06101b80d403e019)) (n4 (l 0x60828813e091) (l 0x6d0338198093) (l 0xf106082a413a099) (l 0x1b207f03a01840b8043)) (n4 (l 0xd4829c0ae04601b8038010007) (l 0x2000fe07103401840b0057) (l 0xb001fc0e206102f0160040011) (l 0x6c40fe04101c00dc064026)) (n4 (l 3481959) (l 0x558152087030815c086037) (l 235) (l 235))) (n4 (n4 (l 0xfe05401840be028) (l 0x1fc0e806102e015c08c014) (l 0x1a103d018806e035) (l 0x4d80ae03e01c00dc06a01f)) (n4 (l 0x8003f81780b005701f00e006e016) (l 0x7f03c00fc070) (l 303139) (l 1859747)) (n4 (l 0x5f82dc14e097) (l 2023635) (l 16510681304) (l 7449468943)) (n4 (l 14161240211) (l 0x4a00d00300148098048008) (l 235) (l 235))) (n4 (n4 (l 2015464) (l 92919001325701) (l 88521357631641) (l 35738356244535)) (n4 (l 0x7f02600fc018) (l 3375433) (l 12214255651) (l 16913006656)) (n4 (l 0xd8050026412c094) (l 17046683755) (l 12148121765) (l 0xe805802a414c088)) (n4 (l 11611218085) (l 3309933) (l 235) (l 235))) (n4 (n4 (l 10201423896) (l 0x6082fc17609f) (l 98966247473176) (l 3557187603)) (n4 (l 0x7f82fc15e09f) (l 1007733) (l 22541666164741) (l 29138736029701)) (n4 (l 0x6e828413a09b) (l 47830433718291) (l 1122313) (l 0x166037018808c026)) (l 909419))) (n4 (n4 (n4 (l 1286173) (l 70925010313249) (l 0x5b82bc14e087) (l 3408255)) (n4 (l 16040730831) (l 565253) (l 7583965201) (l 1466419)) (n4 (l 0x4f808003f01d00d805c01e) (l 548871) (l 10134560903) (l 3309863)) (n4 (l 3375425) (l 62126769446929) (l 235) (l 235))) (n4 (n4 (l 53330676293649) (l 3691307015) (l 0x788304162091) (l 0x4600b0038010006402c008)) (n4 (l 16980484269) (l 5436465167) (l 69823216672815) (l 0x4780bc03e010007c02c00e)) (n4 (l 17114833147) (l 0x16c03681a809802c) (l 1335443) (l 53330676293657)) (n4 (l 12080472116) (l 0x26c03801b80c804c016) (l 235) (l 235))) (n4 (n4 (l 62126769446959) (l 0x70828413e091) (l 31339772715033) (l 1900760)) (n4 (l 17114783927) (l 0xff07d03d81dc0be) (l 3506559) (l 3691372583)) (n4 (l 52232909938719) (l 3408183) (l 0x70828413e099) (l 7584210991)) (n4 (l 958563) (l 10000375941) (l 235) (l 235))) (n4 (n4 (l 8523833403) (l 0x7e837419a09d) (l 0x6002d0080034) (l 0x6c826412e089)) (n4 (l 1925155) (l 86871082516496) (l 0x50010004101f00f0070030) (l 1974385)) (n4 (l 3416479) (l 0x15403a01700b0044) (l 1925187) (l 11074084997)) (l 0xf8074036013))) (n4 (n4 (n4 (l 0x7002600c0018) (l 15906513101) (l 31339638464533) (l 12819226791)) (n4 (l 1677860873) (l 12148170899) (l 16913399920) (l 0x1bc0be050027c12c08e)) (n4 (l 2089087) (l 0x6e8274136095) (l 548899) (l 12080300084)) (n4 (l 0x7002d00c0034) (l 0x15602f01600ae016) (l 235) (l 235))) (n4 (n4 (l 10603905054) (l 15772155968) (l 0x29006802c014008c008) (l 1499191)) (n4 (l 6510288983) (l 0x4800c00400108078038010) (l 15034163352) (l 16912613392)) (n4 (l 70927023726655) (l 6510288921) (l 925801) (l 31339370061863)) (n4 (l 98966650126366) (l 1335429) (l 235) (l 235))) (n4 (n4 (l 0x50010004101f00f0070020) (l 13087473688) (l 2064547) (l 1466531)) (n4 (l 70927023743073) (l 99516071190675) (l 3359079) (l 35736342700049)) (n4 (l 3506485) (l 1384489) (l 3187075) (l 15906250925)) (n4 (l 62128917192721) (l 1007723) (l 235) (l 235))) (n4 (n4 (l 3449251) (l 0x16603701a008c026) (l 3441023) (l 69823216672799)) (n4 (l 0x6082fc16e0af) (l 15033172054) (l 2056315) (l 16107044931)) (n4 (l 0x70834419e091) (l 0x6c826412e095) (l 12148088997) (l 35738222026805)) (l 3383707))) (n4 (n4 (n4 (l 14832738501) (l 0xe106f03701b00a0) (l 10603749406) (l 0xcc056027011a084)) (n4 (l 0x7f830417e09f) (l 35737953558553) (l 12013756563) (l 12214689846)) (n4 (l 53330676293663) (l 5839052807) (l 0xa8048022410c084) (l 11074183301)) (n4 (l 2751537157) (l 5973401625) (l 235) (l 235))) (n4 (n4 (l 3482023) (l 8523833435) (l 0x7e83e81d80dc) (l 1941613)) (n4 (l 87421443301511) (l 70927023611969) (l 22541666164743) (l 0x1bc0a004f826812c08e)) (n4 (l 0x6082f81600a0) (l 15772057652) (l 0x7f02d80fc036) (l 3342685)) (n4 (l 0x4400a00300100044018008) (l 1220629) (l 235) (l 235))) (n4 (n4 (l 0x50010004101f00e0060020) (l 8523751535) (l 0xf107703b01d00b0) (l 0x7002a00c0028)) (n4 (l 47832446984211) (l 3522835) (l 2023607) (l 12819325083)) (n4 (l 3539285) (l 3473729) (l 0xe106f03701a00a0) (l 3375385)) (n4 (l 9664380944) (l 53328528744465) (l 235) (l 235))) (n4 (n4 (l 958517) (l 876643) (l 0x4a00d00380148098048008) (l 235)) (n4 (l 860201) (l 0x60828413e09d) (l 2023603) (l 235)) (n4 (l 0x1bc0be04f826812c08e) (l 548883) (l 51131384602653) (l 235)) (n4 (l 6510321741) (l 0x1a00b0050024411c088) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 1171471) (l 69825498701903) (l 10469269532) (l 1677795333)) (n4 (l 16912908340) (l 62129722466349) (l 712775) (l 53332690001999)) (n4 (l 0x6d034c184092) (l 0x7f03800fc060) (l 3506535) (l 15101272217)) (n4 (l 2064491) (l 99516339658901) (l 235) (l 235))) (n4 (n4 (l 22542605918217) (l 69825364418591) (l 69825498701911) (l 15033262176)) (n4 (l 15906709669) (l 0x7f830417e0bb) (l 6510288983) (l 0x5b026006c018)) (n4 (l 1007667) (l 35738221912093) (l 0x7f03000fc040) (l 2751602697)) (n4 (l 16040845519) (l 62125695688745) (l 235) (l 235))) (n4 (n4 (l 0x1d80dc068033418808c) (l 69823350956087) (l 8523735087) (l 3375473)) (n4 (l 17047249022) (l 2617434119) (l 0x660314184084) (l 0x15602f01600ae046)) (n4 (l 1908905) (l 92918464454791) (l 15771828248) (l 31337759285257)) (n4 (l 14967087323) (l 0xd804c8258128088) (l 235) (l 235))) (n4 (n4 (l 0x29006802c0140088008) (l 35737953558581) (l 729175) (l 6510321693)) (n4 (l 0x1e00b105702b0150090) (l 0x67827c11e087) (l 0x70837c1b20d1) (l 0x70837c19e09f)) (n4 (l 0x1ec0be05b82c814c096) (l 51129237069845) (l 0x5b82a414e087) (l 3539273)) (l 0x15403a01700b0014))) (n4 (n4 (n4 (l 0x6002a0080028) (l 12885778496) (l 69823350956091) (l 0xff07d03d81bc0be)) (n4 (l 565315) (l 31338833158153) (l 1908841) (l 29139004465171)) (n4 (l 0x7603a01880a4) (l 62126769446953) (l 0x7f82fc16e09f) (l 6241787981)) (n4 (l 0x7802780e001e) (l 0xc805c02a009) (l 235) (l 235))) (n4 (n4 (l 3473749) (l 1237015) (l 86871619387416) (l 70926084087873)) (n4 (l 1677893651) (l 0x1bc0be050027c13408e) (l 2751668233) (l 417827)) (n4 (l 0xe006e836819809c) (l 15033720928) (l 3424615) (l 99516071190661)) (n4 (l 1794253) (l 2064451) (l 235) (l 235))) (n4 (n4 (l 35738221944865) (l 12148056197) (l 0x7802400e0010) (l 3691323431)) (n4 (l 0x5b826412e087) (l 0x7002400c0010) (l 62128917192781) (l 0x26c03e01c00dc064016)) (n4 (l 84122371432583) (l 0xa004c8258128088) (l 0x16c0ae054029c144086) (l 0xf107703a01a00b0)) (n4 (l 3288703013) (l 2064419) (l 235) (l 235))) (n4 (n4 (l 0x26c03e01b80c804c016) (l 0x67827c12208f) (l 1204357) (l 7449747535)) (n4 (l 10201251864) (l 0x4a00d003801800a4048008) (l 12953452704) (l 11879686309)) (n4 (l 0x5c010007103701b00d0030) (l 88521357598865) (l 0x6082c4152091) (l 12215148598)) (l 3408153))) (n4 (n4 (n4 (l 47832447049751) (l 35737953443865) (l 0x6082fc15e09f) (l 3539297)) (n4 (l 86321394720901) (l 0x708284132091) (l 2056439) (l 12819243183)) (n4 (l 6510288921) (l 62128917192783) (l 3408193) (l 69826438225983)) (n4 (l 13221666949) (l 0xda05d0270136092) (l 235) (l 235))) (n4 (n4 (l 83572547584016) (l 0x4600b002000c8058028008) (l 0x166034018808c026) (l 3326231)) (n4 (l 876630) (l 0x5b02a006c028) (l 16980517101) (l 1368227)) (n4 (l 0x6e827412a08d) (l 0x7883841a2091) (l 0x708304142099) (l 85772107743256)) (n4 (l 0x1a00b0050024411c08c) (l 0x7883041620a9) (l 235) (l 235))) (n4 (n4 (l 0x4580ac01e00c005c024006) (l 16107462768) (l 98967321215016) (l 1581121)) (n4 (l 15906611405) (l 18143619768329) (l 35738356211743) (l 15033172035)) (n4 (l 0xcc056027012008d) (l 0x9c04c0254124084) (l 6241869853) (l 0x50010004101f00f0060020)) (n4 (l 7315529805) (l 16980476124) (l 235) (l 235))) (n4 (n4 (l 0x6d827c13a09b) (l 35738221977645) (l 9663963152) (l 96218610196615)) (n4 (l 99517749035156) (l 13087801408) (l 0x66827412208d) (l 1677893637)) (n4 (l 0x70834419a091) (l 0x7802a00e0028) (l 1695823) (l 1433647)) (l 0x7403881880a4))) (n4 (n4 (n4 (l 12080144436) (l 2617319431) (l 3178813) (l 7583965263)) (n4 (l 17046986878) (l 3473791) (l 3408169) (l 1925347)) (n4 (l 52232641372183) (l 0x4d00e803c01c00d4064014) (l 1204359) (l 35738222026781)) (n4 (l 0x50008203e01e00e0060020) (l 0x7e83841ba0cd) (l 235) (l 235))) (n4 (n4 (l 0xea05d02b81580a2) (l 0x7f837c1b609f) (l 0x7603881880a4) (l 0x600260080018)) (n4 (l 11745419407) (l 10000343173) (l 0x15602c015c08c016) (l 704579)) (n4 (l 35737953542169) (l 0x70837c1b20a1) (l 7047094281) (l 581639)) (n4 (l 13087703092) (l 0x7f02780fc01e) (l 235) (l 235))) (n4 (n4 (l 10940022812) (l 0x7002700c001c) (l 958515) (l 0x4a00d003801800a404c008)) (n4 (l 630853) (l 12148162724) (l 1433773) (l 8523735119)) (n4 (l 1335363) (l 286727) (l 0x58010006102f01700b0050) (l 69823216705591)) (n4 (l 0x4780bc03e010007c03400e) (l 704547) (l 235) (l 235))) (n4 (n4 (l 62125695672361) (l 69825498701915) (l 0x4d00e803801a80c8048014) (l 235)) (n4 (l 12885426211) (l 10939990040) (l 0x7f82fc16e0af) (l 235)) (n4 (l 11208302727) (l 16040452263) (l 14832738445) (l 235)) (n4 (l 16175145129) (l 0x7802d80e0036) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 0x29006802c014008c044) (l 3539327) (l 1794139) (l 1859763)) (n4 (l 0x7f02700fc01c) (l 35737953558569) (l 0x7603a01c40c4) (l 92369580261406)) (n4 (l 3326271) (l 0x7603a01c40a4) (l 0xfa07b03881a40b2) (l 0x7002780c001e)) (n4 (l 3514795) (l 10469531676) (l 235) (l 235))) (n4 (n4 (l 3506487) (l 548869) (l 12886237248) (l 0x7882c4152091)) (n4 (l 0x5b826412e093) (l 6376005711) (l 0x6002d8080036) (l 7315496973)) (n4 (l 1810525) (l 0x7f02400fc010) (l 0x5d827c13a09b) (l 69827243532351)) (n4 (l 5436383241) (l 3556974613) (l 235) (l 235))) (n4 (n4 (l 2015448) (l 15033172003) (l 0xf605f02dc164096) (l 1859683)) (n4 (l 0x5b827c132097) (l 3473689) (l 9664225296) (l 0x1bc0be050027c134096)) (n4 (l 16845856923) (l 3178789) (l 16912728094) (l 97318390276241)) (n4 (l 0x70837c1b609f) (l 1335331) (l 235) (l 235))) (n4 (n4 (l 15906218149) (l 0x2b806002e816809801c) (l 16175145129) (l 0x5f82dc15e09f)) (n4 (l 0x5b024006c010) (l 0x7f02a00fc028) (l 0x5b027806c01e) (l 35737416572945)) (n4 (l 0x70830414209f) (l 3391829) (l 3457321) (l 99516339626117)) (l 0x7002d80c0036))) (n4 (n4 (n4 (l 0x60828413e091) (l 17047715966) (l 18144022470681) (l 0x5c010007103701b00d0050)) (n4 (l 70927023743041) (l 0x60828413a091) (l 1253401) (l 729113)) (n4 (l 92369177608216) (l 10603487262) (l 0x7f82fc1760b7) (l 3440961)) (n4 (l 0x7f83bc19e0af) (l 0x6082f81600a0) (l 235) (l 235))) (n4 (n4 (l 88521223381137) (l 0x6082fc1760b7) (l 0x1b00a004c8258128088) (l 34638441930803)) (n4 (l 31338833174537) (l 10200834072) (l 7583965261) (l 1613893)) (n4 (l 3375401) (l 11879702695) (l 286739) (l 1351843)) (n4 (l 11208417415) (l 35736342749213) (l 235) (l 235))) (n4 (n4 (l 0x7803000e0040) (l 10201096216) (l 0x708304142091) (l 0x2900580280118088008)) (n4 (l 7584161833) (l 12550824091) (l 0x15402e0160088014) (l 0x9e04c025c124086)) (n4 (l 15772074038) (l 13221798021) (l 86321931657349) (l 0x70828413a091)) (n4 (l 3473717) (l 16040583343) (l 235) (l 235))) (n4 (n4 (l 12148162708) (l 92919001325703) (l 0x58010006102e01600a0020) (l 0x2fc08003f81e80dc05e)) (n4 (l 16108052592) (l 1925339) (l 0x5c010007103701b00a0030) (l 2751782919)) (n4 (l 0xda04f0270136092) (l 0x6082c415a091) (l 16510681304) (l 53330676293661)) (l 16040714383))) (n4 (n4 (n4 (l 3359103) (l 0x70828413a099) (l 29140078370853) (l 13221601413)) (n4 (l 47830433718279) (l 0x7003000c0040) (l 6510223377) (l 581699)) (n4 (l 3408215) (l 4228243471) (l 12148048020) (l 3162371)) (n4 (l 0x22403200d0058028013) (l 0xb00548298148088) (l 235) (l 235))) (n4 (n4 (l 10604077086) (l 5436399685) (l 35737416605737) (l 4228259887)) (n4 (l 0x60027808001e) (l 98965710602256) (l 3375457) (l 92369446043676)) (n4 (l 1925315) (l 0x204042011004800c004) (l 0x1fe0fa07b03b81bc0be) (l 18143619768341)) (n4 (l 0x60828413a099) (l 92919001391241) (l 235) (l 235))) (n4 (n4 (l 876611) (l 1794255) (l 16912678936) (l 3375445)) (n4 (l 35738356211759) (l 1974505) (l 1368103) (l 12282405043)) (n4 (l 18144022437905) (l 0xf107703b01d00d0) (l 12953567392) (l 62126769446957)) (n4 (l 0x2fc07f03d01b80bc03e) (l 0x4d00e803c01a80c8048014) (l 235) (l 235))) (n4 (n4 (l 0x7f02d00fc034) (l 7584211023) (l 1826911) (l 33538661720085)) (n4 (l 0x70837c1ba0d9) (l 14161207443) (l 53332690001951) (l 0xd8050026412c088)) (n4 (l 7047012421) (l 88521357631633) (l 47832447000599) (l 7584161833)) (l 31338833174565))) (n4 (n4 (n4 (l 2483200005) (l 0x5b827c12e093) (l 0x4600b0038010006402c014) (l 1482805)) (n4 (l 3342715) (l 69825364451415) (l 15638225061) (l 0x7e83e81d80dc)) (n4 (l 3506497) (l 0x7083741b20d1) (l 0xf605f02dc1640a6) (l 1543675923)) (n4 (l 0x5b827c12e087) (l 12550840499) (l 235) (l 235))) (n4 (n4 (l 3350935) (l 1269787) (l 53328528777241) (l 29139809902597)) (n4 (l 12214517814) (l 3408225) (l 16980598971) (l 3277083)) (n4 (l 16912810024) (l 0x7e83841ba09d) (l 0x7803800e0060) (l 3539303)) (n4 (l 1946361877) (l 10469687324) (l 235) (l 235))) (n4 (n4 (l 0xf00688338198090) (l 3506545) (l 62129856716849) (l 10403094675)) (n4 (l 9597689991) (l 6510223439) (l 35736342732825) (l 1543626759)) (n4 (l 0x7802d00e0034) (l 3473719) (l 0x5800c205e02e01600a0020) (l 17046683715)) (n4 (l 0x24802c0140094044004) (l 12282388627) (l 235) (l 235))) (n4 (n4 (l 0xea06d03381980c2) (l 11275165736) (l 0x16603701a00c4026) (l 235)) (n4 (l 11274616867) (l 2056371) (l 3359063) (l 235)) (n4 (l 0x5c010007103601a00a0030) (l 69825498701855) (l 16912924726) (l 235)) (n4 (l 7449485359) (l 0x4d00e803c01c00d4064024) (l 235) (l 235))))) (n4 (n4 (n4 (n4 (l 11208351879) (l 35738356260897) (l 11879686285) (l 2023651)) (n4 (l 3691421747) (l 811075) (l 11275624488) (l 1450033)) (n4 (l 0x4a00d003801800a404c024) (l 52232641437727) (l 0x7083741b609d) (l 3408231)) (n4 (l 3547567) (l 5973401625) (l 235) (l 235))) (n4 (n4 (l 3244331) (l 4094009381) (l 3473761) (l 84122371432581)) (n4 (l 0xf605b82c814c096) (l 0x1880a404a0230110085) (l 0x6c8284132097) (l 11274838056)) (n4 (l 0x26c03e01c00dc064026) (l 31339772698647) (l 0x5f82ec16e09f) (l 0xc2051024810c084)) (n4 (l 10134659219) (l 53332690034775) (l 235) (l 235))) (n4 (n4 (l 53328528793625) (l 1007715) (l 69823350956063) (l 0xcc056024011a084)) (n4 (l 0x7f82fc17609f) (l 57728186064937) (l 0x1a00a00488238118088) (l 0x67824411e087)) (n4 (l 15906709731) (l 1843297) (l 3342701) (l 0x7802600e0018)) (n4 (l 0x5c010007103701a00a0030) (l 3457383) (l 235) (l 235))) (n4 (n4 (l 7047241767) (l 0x7802700e001c) (l 0x50010004101e00e0060020) (l 483363)) (n4 (l 12819325107) (l 0x7f830417e0b7) (l 53328528793617) (l 30238650327059)) (n4 (l 7046995977) (l 12885450816) (l 11342749829) (l 3457393)) (l 3959857203))) (n4 (n4 (n4 (l 0x45806c01e00c005c024006) (l 0xff07b03b81bc0be) (l 0x5b02d006c034) (l 811059)) (n4 (l 0xe106e03601a00a0) (l 0x2fc08003f81e80bc03e) (l 92368640737296) (l 16040468655)) (n4 (l 6510321755) (l 12080930868) (l 4630814725) (l 0x6082fc16e09f)) (n4 (l 1614019) (l 12953567408) (l 235) (l 235))) (n4 (n4 (l 2089207) (l 3227907) (l 30238247673875) (l 1318945)) (n4 (l 6376104027) (l 16980590812) (l 2064619) (l 12080021539)) (n4 (l 0x600240080010) (l 53328528777233) (l 3408201) (l 30239724216359)) (n4 (l 31339638497305) (l 86321931657363) (l 235) (l 235))) (n4 (n4 (l 0x2fc08003f81b80bc03e) (l 47830836387863) (l 1712209) (l 2064470)) (n4 (l 3424599) (l 1946329093) (l 31339772813337) (l 0x6c8284132095)) (n4 (l 3375413) (l 3556941829) (l 0xdc050027412808c) (l 0x608284132091)) (n4 (l 3154452519) (l 3408241) (l 235) (l 235))) (n4 (n4 (l 1564735) (l 0xda05d0278136092) (l 3557007381) (l 70922862583865)) (n4 (l 5839118407) (l 0xae054029c144086) (l 6241755205) (l 0x2480340160094044004)) (n4 (l 1351717) (l 1335403) (l 16107044899) (l 35738221977629)) (l 4228358203))) (n4 (n4 (n4 (l 2751537159) (l 1597575) (l 69826572574799) (l 4764803079)) (n4 (l 0xe106f03601a00a0) (l 0x60027008001c) (l 17046683734) (l 0x7e83841ba0db)) (n4 (l 53328528793629) (l 0x58010006102f01700b0020) (l 53332690051105) (l 12214362166)) (n4 (l 794713) (l 16912711708) (l 235) (l 235))) (n4 (n4 (l 34638441930791) (l 11274993704) (l 15771959336) (l 22541666230281)) (n4 (l 1335382) (l 16107044950) (l 34638307581975) (l 35738356260913)) (n4 (l 0xe80548298148088) (l 16980599003) (l 0x7f837c19e09f) (l 3244321)) (n4 (l 0x7f83841be09f) (l 5167947781) (l 235) (l 235))) (n4 (n4 (l 96217938927759) (l 0x60828413e099) (l 0x70837419a09d) (l 3506473)) (n4 (l 0x4780bc03e010007c034016) (l 47832446984199) (l 0x7882c415e0a9) (l 319523)) (n4 (l 0xf107603a01a00b0) (l 62125695639569) (l 3473751) (l 7315234853)) (n4 (l 0x2ac05e02c015c08c016) (l 0x26c03e01c00dc04c016) (l 235) (l 235))) (n4 (n4 (l 893035) (l 12885606464) (l 3244381) (l 16107044971)) (n4 (l 3556941843) (l 0x6082c415e091) (l 6241689621) (l 35737953542185)) (n4 (l 16577798361) (l 7315267629) (l 0x15403a0160088014) (l 0x5b027006c01c)) (l 0x2f407e03d81a80b403a))) (n4 (n4 (n4 (l 16845889723) (l 3252619) (l 0xff07d03d81dc0de) (l 35736342749209)) (n4 (l 87421443301523) (l 30238650343447) (l 17046683683) (l 3309861)) (n4 (l 0x29006802c0118088008) (l 0x2fc08003f81e80dc03e) (l 14027432133) (l 16980590828)) (l 0x7083741b20a1)) (n4 (n4 (l 1957999) (l 29139004465157) (l 0x70830414209d) (l 0x4600b003800c8058028008)) (n4 (l 12550856883) (l 2056419) (l 0xa804c022410c084) (l 69823350956079)) (n4 (l 3154436111) (l 47830836371463) (l 3539287) (l 0x7883bc1da0e9)) (l 0x70828413e09d)) (n4 (n4 (l 31339772813353) (l 0x4400a0030010004401c008) (l 16980484301) (l 0x16603701a00c4046)) (n4 (l 3457327) (l 0x58010006102f01600a0020) (l 3490135) (l 811043)) (n4 (l 7047094341) (l 7584096337) (l 0x4b80dc03e01800bc04c00e) (l 69825364418639)) (l 2056427)) (n4 (n4 (l 1106053) (l 16913268832) (l 1777753) (l 3539313)) (n4 (l 0x7e83741b609d) (l 7449894951) (l 0x4600b00380100064028008) (l 3490065)) (n4 (l 15906480325) (l 3277079) (l 13221568645) (l 0x5c00e206e03601a00a0030)) (l 0xe805802a4148088))))) (l 235))
set_option maxRecDepth 524288 in
private def pPos : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c11d800b16aa4912005c1eb0015006e0ea81eb106908ee9f294cd381a48b44b289c51e3a039411d825d047a006cc9e820d228a4af45b482132a29006ee068e6d003607ace22401ba45a25944e28f1d01ca70345b481eb0dda339400d86c4847748b44b289c5268a1f14c86913d3bfa639478e80e527ca4934e3e993d041a451495e8b6904765452131c22304f64d9405e81b303765334e06826b245a539417a8b551fda25941318865047a475489e95f500666394efe9d9d01ca4634aae9b0c84c74d9417a922d2bea1254a669c0d19ea777413181eb2079098e8c681e5237a49c434888ad1b2a6f542d29585297a11548629b0d227a475412e427ba6ca57640d981bb02fa70349069c4503d664f20ddc26b03764f9405e9365075a6a340be9185241a6a34c9683052a1a2fb413d8f1d01ca098c5b4427ba45a27144b28b553a3906eea868bed04d648b408a91fd075a48340dd9a8d325a05f48c2827b037a098402690ad0b2a578410987f884f764b490691fd245a09ec07e8b553a3a25941829b2122a909ee50092b8837704541d6920d23fa09ac91698c516aa74740dd827b050608cc5008273115a07940594283a6aa0ad414141bb837a70f45ce90ad060a2234d86833d26fa071430a91c5281a06ea141d3b1115a4bb49fa87c5160a431491280cd226a5552119d20d23fa54345f6823304f627145009345115a1f1488a93b1096a0bf47429c8d019a44d471a8cb51b6a03b213dc0fd12ca0c1441e8ced2aa909ce08a83ad241a47f42de87d5145a75e48c2904522aa08cc13989c501fa2594d90830484e74d1478e87c501ca2c14caa955d218a1e34d86913d244a12548ea80cd226a5592119dc3d173a42b4182888d12ca08ccd86426bb24a0414e0683ad241a0f94a868bed23fa4f9405e9365060a6a34c96817d230a08ec8569a1936324902131d0ad047716541094223836663b4e069925036663b4e069095179a088c9f280bd26ca52344ee9295325a05f48d28c0904a608ec16a952515e21414ac28ff1168a14b41ba84bd231a483464c922d160a4314912825b96aa04d211dd22d338a013411d4253a45a703484a8bcd115a66e416a99c5047722345aa813512ca08ec90689c4847752b478e81c501ca47146ba8755091a06b2111c1b31c2107ee92693e5255a07ea0e1d365038506ce6a281b3044665644884243a6ca058e5aa810484471af40d9822302c646949aa912536aa75e42de9365020a045491691fd255a3a14aca84b501ca1f14aae934516aa04d490692ed138a22b449e896522a1058e0b198190d7a6b349aa8d45177a1ad412193650d7a0414916823b00172d542ba424399ca4d9471e9555222a165489a8bf5302a0bf43628ad504860454076893d31ba47f4dd69d450016092ed5a90ec84874754446982d03a908ee9069c3d173a1b140ea893d19a22594119d37d138a52820b1d365359a23c4a36885d0d6a4094a7488b526ca0414daa9d792a0a49d4076877d176a058a115d3ad375a5152111c1b32b91070edaa81c30539086e8d282b932b1070e0c994748367449435e8d45036640f4cac83e5255a070c92693e5017a07ee0fd95f484272db4aaa95052bc107eea7282f51cca14d4ed69c7d157a06d45b68cf51dca0654eee81eb0cfa5554af09395127a40d466892611199070e17a920d1cca14d4ed681052bea556417a920d1cca14d4ed693f5067a4df43e281c50c2a759458291c5281a070c8629555275a06f45aa820b1fda07eca7241c38b2a76440e1420b894a71f4aaa8203854a34c20fdc965244a65f41ca891d1b6a1d54af0888d272907ce34e8d4c83d7649408a924d27ca078ee3e81db851a2db20e1d8bd21fa2334d8841b3a46a4d940d99b55053a51d40c983e503a7231484a81bd115a4d94082811523fa277490692ed067a4df40e28615238a50345aa813503a6072c9f699950385074e0de9435293a070ea4681c305a9064edaa9365387a22d41e28193039664420c9c77d176a69b426a81932829072e07d80ec83674d9435e91a507ca4ab408a810523fa71149068b550aea06cc97693f5067a4df43e281c50c2a2c148e2940d218a489456a91352aaa06f4e1e8b9d0d8a07540e1c88d0377259488841b3915a24f49d89c3d0d8906aeeea81a3a55a65b20cdc16528c23d720c9cbd50819062edca919c83075614696417b915a23420b9d34d355105aecc69004804767140114163881a50520add98d1cb9054e95693fc82974a14d5692208287575410e88d082773974cc6878c8267729487a8a5c825729f47ae4123854a305208dd2ad01c603aa089dc3502c9038e9fe8b15162101ce486807301c5042eed292fc820716f4d5a87cc81f75414ebc40f3a55a03ae6be9dd52189038e53281d881b7127489840d3a92a6c52065cc2d3baa35f4cb690c532ba0022061cfe5097902eea288c5c81676a34a7491848157765438040a3a2fa305204ddc8d0199024e18694e5065a0a54e4e408ba59a3552041c03d01ea633203dd5c516d901cea30816480d72fd4e3e4063a59a3d3202dd10535c9014e62a84fd0939012eea68b7d2431010e9669214807714340164033822a4934872402b8aea4b341064023a31a42a200ddb8d0e2a07d2009ccd538aa22f4aa2887d1a2a02743ba8aa0801748341f2847d0eba54a2001cf450fb9) (ReplayFast.packedGroup 6 0x44f46e680fd16aa022a18dd0dd243a54145c88b950eb203b403e949d34ea68549668dcd3b324c945d08d7d16f90e6e1a9843509da4534ca699593af23b946629ca518ba4b548f89505073622b480c439b98ba4b5451c921d21ba2a64de081bd172a0e6ce2c439386a610d4276914d329a6564daa936507860e4c364869d0eb20c6a1c9c353086a13b48a6994d1a0265621e1c93106a70d4c27a416bbb6a05aa1a9c35332ca0f0c8ea921d21ba237404293d5094a02f401c982d342a0c741c282a501d90f0e1e18393005a0dcc8fe835332ca23741d98e4138fa2af424a879107550ece46e83c3072600b41a9996515ca66f4c568b9535c2373405e8039164a73f408243c3837a0e4c016835332ca2374d709c7d157a12543c883c3315a0e0a1e1c37323fa0d4ccb283abaada35f41c1439386e647f41a99965243a43741c98acd07560f0c8a683b311ba13d46889555275a06f4d269ba9092a6fe44c2807d151a6854e3e8b95009a39148f892d52ada0d141c1d2cd1b990f0e1a9996507220d4ccb28d1107860dcc1c98acd075647f446e84f507060d6cc5e895d2aea685496a804d0ac10d6e1ad9554870723745ca921d21ba74f419c93ad278268548528e0d009a3734d6a834508ba0e0a1e1c373243a437427a80bd020a0eee2529c7d04160a34d9e945487672574d0a86d535aa0eac1c98acd06e647f41a9989087570d4ccb2808506a648a21c9c393048637321c9c4f506a665946be837323fa0e4c85c43a3914227121cdcb8514790e4e1a999651afa6314ca69ca906e70dcc8a6838b83d613d21c1c8dd010a3d621bdc96517290dcec548acd131a00b41a9996511ba4a34edc98a9159a2374964835389ea13045668353299a0dca1a9c4c1159a0d4c1b9c02d131a0d2c8a64353a0121304566849519ea6b541a9914d03ca46f4e0680a1324a2e5491688dd0d2248349389955193a49444e2896506850d4e7369a5d243a43749e08b45395a5554364835b18d214b4d8e85c506a50dae96690e486c71984a0a422b845634c21add21d21ba4eb4d268cf9071a03b4966807d38f90d4e98e8fe5203a3c94af684cd30c90d2ee0681ea86872d546e6433b98ba04e4cda4333b60a19c2089dbd102250cae1da8f4118d248e2191cd4d07990c6e480829c85a762b46168b7d309a03c41698164862718448f2430ba5ea71f2181ca7d1d490beea2e878c85e7366478281b285b76134cfe82da85a766c4ab082d285d70e5429a9dad0cf10b8e616919c85b71c74e268b7c85a7629496e996c859735f40c642b3bb7a263415942c3a23a4d34a7242bbab8a29141e642b3a69a6214a30866c855703d420a421b8c3a086a151c61537f9042e072810a800709d4001410b86fa55f210dcb650ca9004e942801280e72994039416ba51a05aa0a1d33d028503ce22680f2812709b404941bba50a6ef2131d2850ee906ce0ee8ca4832718f4986422399f24bc455e41d3862a2582129c25303a61af4dee98ed044668749d681d304a61af4dee98ed044644d414d81d304a61af40be82433519094e12981d3230a064c12981d3230a21348d293910365064e1299125207a4d9442691a5036644d456a8d5d02c615d20e9c1d302fa1304dee82230ad1074e12984c1207a285411199d884a762c412981d3109a064c1d641fba44a03320c9c1d3109a094c50a9a8d26ca54344a28d013af2064c0fd875904c653a20fdc8750cea72720c9c25303a6213450a9a8d36aa06d4ebc85bd1a024d94082811523fa2d54e8e922d0326543485681fb26aa0ad414e869d1a9a06ec182821b032a00e48aa41bbb6aa223411a81bb22aa124467a8ba883f707ec8aa421bb6aa6f045c8869d043507eeebc9d1d26ca04140fd830501870a3401c41fba15a4d94082922d223a223411a9d0884376cd4ddc419383a621341298a15351a4d9461681633a39074e1298d4504462c74e6281d30c32064c892821b017a07ea10dda1d020a4eb489a83951aba070e5aa8fec832768741d69a8d1c7a4eb40de8595226a42b414d804d16aa64948fe931883a7094c1119a1d1a8a6d540e98193038610a20c9c1d336aa23140c9948d378254145b6419383a64d943ac9b5529d2231412998ed0446731458e8b6d315247f44ee8243026a064c131d49d2a0a03b20c9c2d5127a26220e9c1d304a6088cd0e81931c79074e4568223398a2c74c5491fd13ba074ca468243131204d20e9d36536aa088c58e81d331522f341118d450d6a098c10d869d393a2bb4061421b84a663b411198751a8a086c08580c3a6ca68746a28bbd1bda0bb4121883d026a4e346768d5d0185074e0e99474853703346ae9d1c84a770341294293b32a4ec41769a44801730b4dca912c85174d540de93b084a7094c50a811526ca0a2a129c253324a002c5e6822332d212f46ae825a84a704549b280bd27ca64940058253142a0a2e0f595f484a7088c4ee948d252a731412940b3864a12949f68b25157109ce49683cc84670574d22400b80164242141cfed009a18b2019d4e524ba463498c4213950a357464a400bb29a088a11dc8450479006e9669c7c84c7611424286b52a5909ee0fe946d157a33d46a6426ba26a45820ddc055238a1f140e284b5067a3a14722935513e1088e11181b30376703408a8223036606ec135827b04c664b40be80bd381a)) (q (ReplayFast.packedGroup 6 0x4d941cd437387260c548329aed04464d94e069b4d27aa058c1e19bc4844762a41c943e3a6aa65b20e5c55d044a45921c9c393378a072cda69c5d34aa0f8c8fe9aed0446607405e85dd3aea2504aae86051a323ab4d4e8063259a125460a9a052b8a0dca111c39304450f8e1c99bc503961e221bdc4a500350f6e92890cc878735f41629b91298a54a42444393b5da072cda68d7d058a38e4cc081cb369a2874d2a922d32122c449169831039771741169a55039647f4e069aed126a69a4aae8b110c0a3ab41c99bc511320414916850d07850e4ead2856d07264b345aa8d550aba68f41859c7d01da2bf4dd681228397072c80081cb227a4b840e59c5d34aa094cde48253039671747568115249a321405e9d75325a038489e83db1ce1072e0e59c5d34aa4aa4c92922d204264341cc81cbb8ba1064af8893500824754300916d35da57c449a94e129fa1154ab089791e6208f4c5e9a551c3a27a40e58e1486174b3418541cb8dfa77640e5423b84763d321edc3db38ba6bb41bd822d34aa0b141209a9d1c0a53f4aae91f122622c44302920125aa6b041f199352b0a0facad2856d04f674143fe9d7526aa6734ae2870501da01b4db28c391c7a36721f5d4c5378a0b14c4a8ecd262a3674052827b3aea42345728b7c87c70b14702955d162218149009ac1298a6f1450e9a55227a495498a98951a1a74b407e9d8526aa74121eddc5d07b60dea191dcf538090f6ed768ead369a51b4ad283db00da46340f298a107b601b40f2918d369a0c8c98443db864607aa1e9cb5532490c8eda681fd28da47f4e06893512e21154aae89790c0a1d0468c806d353a3ab428695c5020a49349f28ef106450eae9668c1486e70794036437b86f63ab21e1ddc1353908ae24a885084f702f41cdd4c50447058cde2437b968271741bd926532ea2874d2a85492b4a45246ce9aed21923d047a88abd32ea4994ea488f5092a61a424a92650d0a4a34111812934aa2224eba80bd0072505428e95b4844762b4e3e92cd37890dee5a0837b044639342da851536ca2af4e3e90f884470dec0c08b412b4a33a4818806d2b4a15b45e095a50ada125467a8585369a5554db289bd0ea2493408a810523fa088a1bdc18116820decd408b351c9a76541cd437b9b3a06045a09c5d2b4a69540749c5d168206041bd8495206201b4d44437b9b3a1a241bd86e8844748b40f2822d1b4a02b45888b55091235f4de2437ba2d23674818806d03ca1fa490881e5131a08744868a1d045a3794612889502aa5114d2a88891b4a1594caa897901e244c4a188a392ae22bd40a2816535526cb40d28c5d139a3b646fa8b7138e237f4398814d1d2a6e842e8808d04c50d6e1528038873751540da892d148a06020e5d8bd3a6a00a4c524393845a695489e8ccd326a00a21c5ce250e390d4e1a98435071600b4276914d32b24d9446e921d21ba0e4c456893d15321d64d0a949d03950e4e1a98435071600b4276914d32b246e491688dd26ca04548fe8b551b9a4834daa92ed2aba4604302932507262e544b2817132fa4d5448e9475037a0a421c9c353086a0e2c01684ed229a2374cac9365022a48348fe92ed2aba18141c9839b36aa125493882039dca06d21c9c353086a0e2ccac91b9245a0e4ccb288dd26ca04545aa8dcd241a1c94cbe84f501fa25945ca909887170e4ccb28353086a487486e838b229a4cf45669365040604548fe835b020a23746e6922d2b2248f41229225241a09ac8f8925125da6c3445691d5276244549aa8bf5138a60b41bd435b86a610d41c5914d267a090c566420386a610d41c5914d267a2b34e1e9a15173a2e54101888d11b9080e1a984350716453499e8acd26ca13d408a91fd06a610d41c5914d267a2b34e1e9a15173a2e541e28e9503ca487486e88dd127a13641018495066109ae58290c487170e2c8fe826b172a0d4c21a90dd11ba0d6c56693653af21644e1e88b5342a63c449e820327590d6e1358b9511ba47f41a984352baa080caaa835b09e9080e1c999650b2a080c62c435b86a610d41c9996511ba5754c62826b172a47f490e90dd037a0044af09a15111a6964a7e95610862080c9e093ad06b6693433c822300fa0e747368c7519ea09ec818986535aa4bf498e9035001a6a92101c39332ca0d4c79c426b91ba028405e921d21ba09ac27a84a50d32080ce3e426b8726659490e90dd04d648f41a98435048a38748ea8ced0dba55541159a151dca24f42aa88cd0ac275921cdc45109e90e4e1c980bd07360f0cd004393810a0f0a1cdc3c3010a0d4c21a9959005a4d94276914d36aa0f0c8ea921d21ba4da49b68ae929a20f0e1e1802d21ba48741a98435073619041c98b9506e60d1427a8dcd07560f2e926801a8757045468e835325890ece51a867927590dcec3c849511ba13d40318dcd1afa0ee218dd2cd02c64934e3e439b86a60a220edc6b512010e4e1e1802d06a610d490e90dd07262b3499e914d017a076c27a838083b702f408284f50072076c90e90dd1cea080c0bc439387863a421a1c325173a6c84188869901661a349b843c386a610d4ca6995926ca0f0cc56834302090f0e1e1839306a610d427a994d32b213b48a69d79198a14840de9365394a487486e839b092a54145c88b95063622b433a88dd342a39148f8918125aa4c945be9d99027a) (ReplayFast.packedGroup 6 0x37d409e82230a360f748de87f5343a1e1407e9b910a466db48f09af500a212ccd2845239a7a0f748de82230f0a13cc2919cf88a370f748de878529fa47c421892d516fa3ae4cd6851a8a5773b486645238446122c23d81608a371124028851a8a276f741a9404b88ea2e843129af10f0a31745be8eb9335a1124028804b07ba146e27987d0809723f46c69a2d06ba1db4dba84828a1744745728df5147a2e141e484651be26f741a9850b0a1a44645728a3d170a64945729d4d08ea2e84a2689790c4a47c48fe804b18ba577424a851b00c6144c56e451ba3fa5774c9e851391aa2602285d11d15ca37d451e8b85079211946f89bdd06a660047aa872d0cba44745728df5147a069409e87850fea128c276822324d1140e4da958d3a0913ee3fa878515ca75548ba905d094600821d5c50d2a910fce1d583f289e70eaca1c43c387560f0a275c3ab01a1138e1d58da089b70eac78044d387560ec2265c3ab1291130e1d5940089770eac6ec44b387562dc2255c3ab38e1128e1d584d089370eacad8449387563f82245c3ab20f1120e1d5812088f70eacdb04473875609e2235c3ab30a1118e1d59a2088170eac41c43bb87567722225c5cd0b8a56e222dc79d0391000ec1a871d1bba0bca1f5c3ab29b1100ed2285e5220a39320a1c7f531aa1bc20a5d2cd00c6485460a80650295026e956809a876733d4031434387562e62169dca514ca0b4a16dc34505b50bce0ee82f285673ad415942bb8e82088e111893487570eac7b6423b9cda08ea0a5cd350325020e17e82f888a72e84a0643ab87566af4229930526ca10ac1fa8083122a13041298ab5029614f49289cf10209020e796918d0106114c982842b26ca0e9478a8d1d020a2d54ade98ad068a0aec1f6927d173a0d0c55e9c7d11026c8471e99a905fa1c342569d45347a0ecc1c6445388a624548c6808302860fb457298ad24fa56f4209c0bd02c5114e2298ab5231a020ce068143324a02841f68b5524fa08d4ade408387566af404183ed08264c1421583f537ba100c209935088574d941fdc50d0209104e04183ed07566af44c6841307ea143481c441387566af40f2808307da0eacd5e898d250a6ab41f28cb139ea44c4cd89431338235a4d6e8ff48107020c982814388a62ad479683ab357a0e9478a9aad36ba49241d59abd03ca48b4dbe9aad0a1a050c1fa80a1241a32c40be927d39ea7074a06913105e24604ce09c953619050e91683ab357a0794dbe9285355a6d7428683f5241a32c40be814311a273d4e0e940d156a0134898943105e24604e068c3523da104c48a40839e5a4d94082922d16aa56f415d808307f64b549288cb08107020c91698c50a1a0fd49068cb139ea5034cd8918108560fac9769b0d00062452041d22d07566af40f29b7d355a0bc4e0e8cb0857748b41d59abd03ca6df4d5693c5094a0bc493e9c1d05750fee9b2810516aa56f4c628abd092a0fec55a84c1122a35f4ab691b5211a4f54c5e89a12aa90fee1d59abd0d7a0fea001d99d296a35b484693d51d3a020c001445387566af49429ba105620eac09843eba50a6d7499043ab87563cb215ddb7d36ba0aea21dc5fd03250eae7b683ab07ea10ec48a83eb260a6ab4dae8453156a116c50a83ed090230d402693d51c62114c55a83ab07ea0fac982845b142a0fb42408c3508960e9478a99c524fa0eec050445b88a62ad41f5930507560fd4d569b5d08b63a94ce0804d037a30d4a449aad36ba076493e80bd0816045222dc44b36d1114e1f59305089648b41d588b888970eac1fa843b2bd10eae21d89151eda14340829925303a02f48fe927d211a4834d86955d0c0a32c4a6295c5075656f2221c50d063110ee21d844307f714341fa444388860d2c55a83eb260a4a14d569b5d224a4ab41fd91e488770d2c55a83eb08764c12221c34b156a0fac982922d087710ec1f68a65324a0414e688f6c88770d2c55a83eb260a6ab4dae8105249a649455e8f6d23fa19f4aea9555037a483482c4433b1ba4ff2215c253074a3c54ac891cd250a6d7421591e52b7a6374ad094cd156910ae6ae8d68857725948fa43eb9e5a6d540da8c1126ca6d541d28f15037a0fac5b681632a0a5714ade80ed17220fd4a4e88b524fa30d41f682350576403475a842b098224546fa998d0cba317496a8a393b3110ae616842b15690aee9b281632b7a6d5478a83a507d62db4ae283f52a0a03b445a83ed185a2e4493e8235293a30d403e81b51c1a3bc455a8915109a61f44b2920887d706f49b283c50eb26654c229a4d27da0fb461a927d07d60fd49b281632b7a08d461682bb156a61f4215c84d02ca70d4ca083351ad10aeedaa832d052a20c4211dcad04e50fae1f5842310621a7415d4423a84a1434e8243eb87d6056220ddad127f9104e9e299c1037a6d7494691bd201a3a5455a841307da1ca461c927d305a4754dc84413a20a5552205d1fd381a24547b68729020a100edbe9b5d245a2d54ade920d185a4334c988d6887f712d470c8ea52baa3db21f9d5b138e23f843988b5d1802098a13dcafd38f90e6e1cd9ae48787020463643ebb8ca2bb472a432b876a56e4195439bb6ca39321b9cee527c1088e1c98a1d34aa088c1b99c0d369a6bb41cd83eb378a0f0ce14908d27aa2c14eba906524a264e49aa90cc87d7090c1c9439b8726))) (q (q (ReplayFast.packedGroup 6 0x35f410e880b0fa61f2a405d02918ca55744688b1110151f2e1ee8e9d341a079429d87cb1b49204e906908932f1206e4868793043a75f453a881b1a4a52f422a9b2d273240a4236853b002a204c3f9481b94ea75f43c981e512f21b844bc8a753afa24343c981e507ba48344b2859916ba13cc29d8018902713cc39c44bba23a1194794908d20e235e47229c2d29fa46042189325354a04f45529c850975202e43690c4900724344c6920d12ca6cc42cc8b5d06ca1fcc29d94208fe7263410e81e504025774d588565015a2734ee291311622004c87846db9daa1b6c3829d151ca91feec0887a30f261fec74a87f303ca200caee9ab50a1a10ac08295f50f860874aea933d0b7a1ec491048038aca44c4ab0842b16a11fee3f9879322aa1d0c2b8463ba7aa1f623f9db051d5a1fcc4fe842b2bea143408280bd106a1f8e57287e28fe71e4c0f28d1d0fe63a54d8284ed085657d4aea9db13b7a2734ee281f132420d5440e84a304d23aa42f49ce5277a18ea3f9c74322a902ee788998d21ea02ea3f5d5850a7611f23a9c53d0ea61cd23f1d20d0f2608744c681e51a8a2434220898136620d945ae94fd08aa4604259913112f24c944e69dc508220f0425187db8a7654c23e9d955015a1d4e8f88b110ea51f2e3f283dd1a7a13cc24581088e770b9439d47c3b03a1f32299d3790a6512ce078943109651c4eebe853a8f57691429494d48907120c224477b85ca54623c9c7930ec630f43bd87ab0aea14348dc903d0e2646940348105324a075492691fd14b20d143228cc9241a4614d34955d2302181499287bb0d8a2234ce291108f7716543d9dc7d2aaa0a94a9c4713846a1c4a3d5c7630ef66e9439547a38a1a4a623cdc42b3519044eda28112832714348728afd242a3054a3e959d0325022e092816482270914712811331491e2e2e2991c8f2746343b187930c8a1dec28680690e566e940ea908d0f1655748c08605264a622448e8d708f1755e40ea472b8a1a15d4015806302c6607438d92152b3a1caa3c9c7630ef610ac81e8393241a1d0c8c29a6929fa55748c09561162218146f493250a1a1bec08281d5249a60743c980150f1644f439293d901fa022c52c4793abaa6ad490a98e500563b844b288a527b260d4c30891d0d2a61b463e853b01ba168a3c5d20d230a69a4aae8b1108aa25e4aea95f91b4a577400a82453a1a125407c913d15aa008c8729d350d8a45f4da895648f071434c92477b8ec608323b5d3d50ed51d6e3ad81648ee750748ae8a048ed704747ac47638a1a5714082843bb03a4f941e687cd182a193421d40a38146064a3adc0f133f91d4e814920d3722414485880151d3a1cca3a5c48b1b011d0e2868cc88e7709f4304473386ca14ea395c06503251c8e1528d408e374b343f68c1484d757441de826a82471c1409147138df60752385c9790a765772365d181174239143659b0c8e071d1404446fb8a1a01a2379d5250a091bae94a92051fd9190e8aa86433a391a4e349894c8c870dac3f692cd0c851a4ee5a86932289034e9bc80d31a811b8e4e28b0d0d551b6e9bc88788da721d433a86c08a77289429d46cbb4aa4234e6a9bcd16fa36c475c84830a11012ea1e89cd009519ee724867a8d872a748be82a50a990e2e912838a8437661410d46bbb28a6b345909dac8d6723b4a6e98e08d5734f423d46a38a4663b234ddacd32220a72349c7ed259a10b2345ddc5139a126a259cff5096617e2341d85d25d90e6e1728b8d0736691233ddb09140a1b2210dc7a5043519ced0e8e348cd70d5424d4663915a42c223dc22338ea11ea0dddd5d0375196e18294e536920c546964533941214ca225ca090895194e50483a08c972824c78420b9412082a321cafd242918ee15e89948c675614cb6462ba52a608416a4623b48a1ed4a6a44fb86da319427d461b80363fb2255c1ed1d1a12aa309ca09173a42545c8460b843a41540094603aa4a29345d2428b95020a2ccbc4523a2aa148c18245fb842a2044a7244fb944a0ef427d42ab855610922f9cc2d32d917ae9e299b48bc7295494a82d511b252322edc4952369174e1a19a908b9728442398dfc8b872d7424545bb92ca27122d9dafd205a126a241cd8504aa120a22dc7bd08b516ae2458a753afa32e22d1cd85055a63f22cdc4632199138e27184aa8b2747c485841a3909a068a2c5d9d52339160e192942d35f115eee5292ad170115ceee289cd094515ae4b285508ac76d54a3a455b84a60d4a201d46d0d6a007420141dba8ea076c88a45539d2a63f22a5d92d10b104aec96812a8a8730c4cb6453b86da13ea299d3652762445442443ebb8ea0faa23dc47b09d112ce7fa8c6d00ea012a0fdc1fb3a39148ea868bed0a460d6c6984523817a00e4228834d36421a64dec44fb89061122025c263092669f2285d5dd09e6112228dc51b23722b94232911d0a16205407881450a1a144a28dcae508ca4474285881501e2051428983508a172b946fa911d027a11941e08a3d034a142c32e851b208a0514a26804b12f20aea28dc65d0a1644745728df5147a06945c283c1027a0f24232803119b2088c4c68513009675345728df5223a04f43fa8223147a06941e0878508ca46f41ee8d3d0a3613eceaa984d093610c48b887d10925146e88e8ae51bea119409e83c1147a0694111851b36f2) (ReplayFast.packedGroup 6 0x1141298e81241a026c0b19d1d053607ec4b290c53b1a52f45828009336225e48f88975175a5774d869dfd20aa0db4ebe8a7505e511ae9b285a08ba707943cd821d0ba663b4016992d08d620cc52a9c0d241a62e4d8c995505aa1e34a928495047621940c8871531c120ce0f2920d1b522214419813488d71e6c2e9802d044663b4c96821d02fa65c40f291bd1a7a0f7452e846b20da1f8c52a91c93872703443291d52022182cd5047e387ba0874016817d32e2088c69e846b20da46f4c9681e5211a4044e3c860b843a44c4cd89431384275b430581188ba70874c3a82230f3648342e98e2906a610d4cb294cd19922d546e689650fc63d842cc47e3b2ca1c4492694cd243a013401dc7b33429174e906821d03ca42346d4894129fa1154aae91f1226266c4a1889791622181496a830b325a05f4d949c2120c265c42629d6d0c1647b42e991e486170c6c6e646439aea71449c8996c8c1763d4305479b8f36190c3cd8d4506164a5401d91b886170c2c91a87930fc61e6c6a4821b111a1c2c1b586388437483474a81e5361a11544bc821b0f190dae2159dac8e1710ac9ca479b8f260c2c74a81e50ef2086e24a8a7907f51fce74a81e53bf213622f5c21d1d2a079484685e92312136472288253ada125421e87e529fa4604a1893253a726e8444e8abd077617aa3f1cd1d246a1f8c3cc87e31d2a07946d487f28fc73a540f2933d28d24cf4aea821d1d2a3914a7e91312ac250c475298fd37424d54ac285bd0a1a1372185c30b0fc6086c3cd830b21421e6c185821b1a8a1c2c52a9c0d00766492385d20d04461e4c0f2850d199232b44b68f69237a1c2ce0a421b8f360c2c5f698ed008a06c410d86fb0609086e9068bed04461e4c0f29875399a03e41fd924d0f7642b4385c04d338a686493881a9366253f422a954d04361c2a185cd1d20821e6c3c9920d06160fec92680bd291a09b47b48eed3692686422a91f112f24b54788821506d62aa43e58a852b5a12546be8c95273a55d2185d20d0f261d841fd924d1b520c2c00d899c86171e6c3c983fb303a36a438d924d211a088c0f2830b1076013437584d9092a018c3e581348e3772d438d894c86173da409a80630616026241dc01b0c591bae1ee920d12824604992955d0c0a11544bc908d043a0794d8c99c5114a4444d9884f317fa1a84178882b1b491e6e3c9879b1a3a32a4321920d0ec210aceee8da90dd51fee3fd879303ca20ec23d98c50726202c74a82d10b8247540e5806103961d4c60641cbabaa0b4474a98c5072626340f281ca8ea757542e082151d2a26340f28cf53b621ec40f8850d3742648455e85bd103a2bf43e69ab51d51202e37d879308f61fec41d87e31e3263141c9898d043a079410a83fb249a6074405850d06d62a146be87d30ea6577408191ec86d709b41b5830b07fa2694c94480b90761e4c3fd847b060a08744c687e326223bb477283fb249a3474c628393157a71f400d849531ca2a141548d510952202c64a88ad19811f8e37d8c0d0e860c1223dc83b0c8710ac37d94e484c73a5449e8525183a0e2a41dc83b046a301413198c50726190c3c98a7104c620ec11a881b1601098e41d8235180a20ec11a8b011076190c3c98d453afa29d43cd920d0716361412a826305762ec23cdc79b08561d0c3ca483b907611ec3f1883b0ff6190c3c981e50fe710ac7f69195020a49349068885092a0daa41dc6430ff61e4c41d87f305a24834d8684550856010c7f647f39076190c3c981e508d244e410e898d121a1fca41dc47b0c861e4c41d9d61107629d4ebe847b0c861e4c6a2920d0716361412a826288f70e4cca4426389da079429d95dd0aca6554056943124a22c4423e980d092669f4e128991307a098a1c5c4ed03ca42c493894fd08aa55844bc907505766722021c1e512f21e34419c49500c520ee234881b22711fce8c48b5d06ca4834d989b0d0fe607a240dc2230c861e4cebe8a752ad22d741b2846d0fe7088c29d87f28c87190c40d8d1d0f263a54438881b10761e4c74a8223237a3b943fd87e315ca088c0f2920d372255748f891810c0a4b549928833372255745889d29232a29441409ddd272a60748829301100a6ad4021481b9036190e11a883b1601206e3c998750ff63a542349139131a087441d890d231222b4026896918a246f4e668cf510366ad4321481b8f263a548de84692272087441d890d04462be241dc83b046a42343c98e950446206c3c99875071610ac03c438b907608d4446908d0f2634f48de8e951dca4b641c588ad08f661c21c5d08d241a20ec4b28793237a223496c823514ea75f48ea8e95044607947709bb126aa64341c58f4906da000c89e9279195a70543ca86db165920ee3c98e95211a11a489c8a753afa088c1ee883b0a7652e241dc7931d2a42343fd8469227229d4ebe888d044646f4c3a8211115a2d7427980489067119428d911d061208e475c89cd07764442415c8e50a75206e3c9898d237a206a0e5dca53a62683497c82690f5a1a84c8283551842128c880430b8fda4b3418583890395208e01c8abd054a0ff4eb891908f972aa4944466bb20a19aa25dc51b139a12ea241cd850a7657740568b11002a11f495a980d0905012e2768e9503ca31b402592208d0709543d684550d0663f2131cc6d23da2734131480b8f26)) (q (ReplayFast.packedGroup 6 0x1fcc44687bb3429010e3cd85d305d6116c9b28393008500ee49e888d206a69c2329c2eb09c117ae22d936527ca49342e9879b211a17ac329914d06a6487456681b52baa3b94d3884f1317a00ea329c5eb08b64d9492685d30ca6449481e8373157a125400d8fed068a148c49e876a8a47006c7f68965068a76b48468393272a0aac3d98b85317a0cea329d08d26ca4f94926865331622af40da84951dca006c27880bb1fda4e542918205072902eeaea992d09b245b48084653a11a194c81e45eb88b64d942e9879b05d617ac56680bb374a186a05dd8751fda0a6c05d445b8ba648d43cd87eb08b620cc548823b0ab607ca11dd14d243a6d543809d791a022d64a82874883e73b040829235255a5204c6c9b550e0275e46809505051a0744cd081f2906720cc1a981e38ab630a2419c45b10664534cb28acd020a57540b181e31b9a68544b299c50b3120ce22d9235152220cc3d4810502c608ec04d948103c64e543f1c8410c59078e2ca93ad2aaa41340f1423ba26a4eb45ee81e290673b94a9086c3a07a3b24420802b3341116e74a82eb08b6398422d82eb1d2a079495681630d8675f453a824b04aa3614236840103f708b429d424b9d2a4a02361d481241a6c34a7e955d23025584302932527fa62f4aaa81bd387a44444b2862c88b70bac74a81e50cd20e4c17580439d2a079490692ad045209546c28401008675f453a853a80873a541c984e1255a08a46c2825503ca48342008a2509166c3402194fd2aba46040e1943109561814992896520aa2714888845b08c5010e956920d07263a54d8690e907f253f422a955d356a289412a8d85008618142458fed095625942de93d9322a1f32255d9b128622eb4910879d0955192e23684828ca7575499c47eb9a3a174c5f842eb8d7a0d4a05dd08d1d2a1af42789395017677745f29dad0726079429182ab092a2af47a692f5054a0baca9c84e485572594846878d32aa25e49288a3915ea2a04c44997930c255b439e81a505562062291cf65280a2f64219cf65086517aec6295d5267a0e4c2f5429b868a3fb42ba8e9503ca4234aea85e9104a13622e9c2230f36174c14d98ed005a469418d81350a4602f49b2948d252a48346d48965325a2954d948a01381a5034456804d16ba0d94004918105aa6c345789d7d14ea1faa291c31b020a1c44291948d04b712941a08abd00d6383425689550e1a6542291c71114aa1a8e18d9d1085370a6c22286a306c702f41b1429b8ba61e6c14d85230ac7158c9b2924d0036096cc5881eb381a6cf43d99555037a194c5ca94e51dda64b4019c04d0065194e90686531b521e54cb29c15325a01340b846539b9a3fb4141992d04c1096e00d9c7d229a075461e903d0056096cc9694cd02e21ecc02686c48ac704543889b3d020a55549d69a4d02c6078c12d81d483c762c467c8d4125ea39d40f145238a4610d48c28563249a4d94d46801b03d664b4e8e92c502e201343294563886a045496281633a3a25949068653111a6c34aae91810c0a4c944e29b2922224d54d4681bd0ac5194e68e8bed215a01c4dac429b92720a6c9b2924d27c271f48a681d5207a64b40158da902e2191445688208537041414d806b03a90a6e388810502c601ac12dc64518c101aea2a81b5051a01aa2e9c2230f3607942e9825b005a523405e829b241a129484a8039157a0a9424a878d32aa47c49289b0d23aa41f4c1680fd3ae26ca494a429b8f3600b469e83dd237a297405e84a5212a00e455e8495239202640b182a5026a35f464481bd3ae20a6c94a425b8ba661d4111879b04b6194c92680bd26ca2e5413694e507a2483410e992d11a20134776895d0f65194e3cd86530c960d8e3888105367200941b1464b8e222e546068163150a35f4906826d03ca192c10a8f1132aa02b48f88b11372209ecda482051929192e55486d52aaa6934a1484950f1a65543e991f113424f54dc84653b0ea1e6c8de81990f3646f41b1865284f7723407543638e22041401c834108a20d6c28e836302da12b40b4870d0d310d8e22884a50daa0ff4aaa8169294a65141b146538e2246f41ee8d3d172a09b410a8c0d15521b54aaa81bd349a50a424a920d02c62a146be829b134253949ea8653361a3254aae9c8d162203aa14dd20d03ca0874c96817d0fa665c45988da5091602541b68d813991096e2e98bed060a02f4d6480a1258a3474906835b02d21a648ea8ced21b26c32235c35b02d1174e2e9846b31da4a54260936514aa04146d4825a88d7174c0f2879b08d60a6c13d920d03c213049b29965022a04145aa94f512ca192c01286c3111a70540388b388d8732b4d8684552aba46044bc8605264a1e34aee89c522221254d5a9355037a4ec4a3a99a5065a0a5494e8dc505fa76a43608e352a020a34361464b995a6d04325427b85361e6c2e9846b03ca48346d48761110a186c24a810516aa070c4ce894d15521b54a1483c52aa90a6e3cd85d308d661d48de829b01820b843888cad0f2a6594325c96d1552555432988b5387a1d24596864b382a0a94e46888d04f6092c874429ba37a1e6c2e9846b03ca088c846920d1b526e4418584552aba25e45888343356a186c08281c316aa26744a68aa90daa555445a87490c960a9413d90ec8c3749349b2861a88d707941118bed086a6a349b2910908d6) (ReplayFast.packedGroup 6 0x34c1529c7d1e9a12ec5fa89a5053a64a448085ed171a196c622805a8237729408d401b8b5267f479e80f1336225e40b293a528ba67546d28039175a017429d8dbd01aa0a94ce845b3a7aa47544a68a850c5a02f431544d38f36144c2699d81237a34744a68a852952267405e9b9129fa44c42d984cb1fd916ce1f281c1037a7082269c79b0a260c04eea8d7d315a30b486085f50e3a1e6c6be98ad10d2088c6a89b9113aa1f9421e94fd05e61262365d08d0f3608d46169ca50d960ab4de684d308ea657412a8e2d02ca467424985b32881158e2d485ad02971d3417940a384aa4b941fc42bbb4aa1b4415d43bb957a4f141dd4823a2fa269487244cb899612944114083b4ea0a949bc8082899702f418a9821285a64e4a6e8db936411c8e97a872288e7124c34547139bc2102a27dc1e526ea55349fe87ad3aca30848f88c6d330a13ec9769b0d04aa1c4a2d5c56532aa25e4ab091f10d06168c2d59b0c877728f4cda902d0775166ec1e99850f3a166a25dccdd07fa69d21f9d92d043a6f740f2878d3182159482a98f5226270842089061320a0fca041c0831a81146e1ee8d3d02024234dee911d0a36119425d89cd3b8a3ca467e849308e6132c24d91288d273b14e5a9a8501461a4a109d3d512f21d14868479b8f36084c9168105303a53140a599dc8427084c2b1981d0f3648b40a594c50269158e109879b07ca158c9f2981d0f3648b400d814b00f61c6ea6285748037493400d94c51b99158e3cd82130ac648b49b2981d05d2052c1f44563842660743cd922d0ac66494a62814b3a3a7034a7a456384264d941c980bd303a1e6c91683e50ac629843b1814b298a4834395871b150a3fb44a081e5043a1d847b48455133a18b44bc87cb134a0ff4d8c8495065622940ce88851b4a573484283dd1055158e91694c502963732109c6810f371e6c6de8f450f0a20b4109924d017a4d946829a650ac66234d2086a5353271f40ca834b1241158e9b29a65017a341492689e50f0a3d148468b61210a1a94e3e856327c26a640c28ee5032a174c89295c513e9174e6de9d690bd20354c5e8b788ac73d144f2936534ca421435280bd27ca06d4d4c95c50ac5084e3cd82130ba662341fd855a84271e6c41685d3311a084c22d83630d49116ec4682130e220614a88876308b5084e38881852baa24f4d328df901a90d8e38881851d2a0fec22dd28113e9174e3cd882d0ba6116c682935906c6061222dc79b02c636a4cee45d38b421e6c41681b906c634123cdc79b0ba6116c0168213017a4d94a46929506364e82269d08d1c8a47c496a94fd2ac26f34c528b7d171236c49728c4d09a5084e3cd85d3246a084c22d87eb234a174c351948d1ee2116c351948d094a1e6c01685d312a2116c351948d094a42543cd802d0ba6184ceb482d50c56475405d8abc8c571a641c2813386b6674205dc4953ad20b54d3880bb026618aca6e80988c27116c351948d0ba6129455e86f514ba026464481bd00721e6c01682a50c264a54c9693188d47116c3f591a5212a174c35188ad2baa24f494a82d51532092e07d93788d47116c3cd802d0ba64a04351845b0fd646942e999008d47116c35147eb88b6174c3f5824b0ca6575449e85e28ca7116c3cd85d305d63a54940802c8497116c3cd85d305d63a540f28d9d005a4ab412582551b0a194cebe8a7508da14ec200465388b6174c74a879b05d600b4956824b1b0a09546ce81e50ca6018c09a93b92bba28942458965241a6c34a7e955d230250c42558605264a4154cbe89c5222260f423187bd18d9194e24a878d27711fae3cd85d305d63a540f2845b0fd6194ca4682ab127a0b5431583410d650aaeeb482ab23aa18aa155c4a53ad2136416a862b092a1acc8be90e48ca7116c2e98e950f360baceb487eb03ca36740168653157a006c24a8135068a0aaa329d08d278a194c0318135068a3642329ce9503ca125490688848fd71e6c2e982eb08b61384016445b8f36116c3f58653172a4874cb280bd08a2045433e820a8ca71fac22d85d30f36194c92680bd26ca3034a72855b0871194e2e992350f36194c109c55b1521194e32987eb08b6174c10981e32b820d6c26d42138ca6116c2e995d503c64a02329c7eb08b6174c91a879b1d2a0bac32989d889b70d0422884db28322e7408a870d19120f5455844dbbb5a1e540b49a5d19125162329c79b0ca6174a3f5c45b0ba61e6c3f5924d27ca02f49b28b9504da5394c96912509b60754d4c81b5003616f47729d691dda081464a82130866184420e44dba24a136a0f1cee503c62af4e3e834d054a00ec082828d28a900ee0ea8c3d1d9205a41fe8c8923d1078e5fa84a5036a0752021c3e10815136e74a81e52baa0874eb481f10f623a94d969db1374272f482a84da8bd751d4c0c81da88b7174c3cd845b249a4f942f5804303c645341a9921d32ca2af477881b503d619f4d6a8ee50f6600ecd0a41e38bd6116c9b285d30f36078c02185eb08b64d9492685d3062640f417087953b5a2af437a803b03d619f43d9939486274d949f2924d06261b0cc588abd036a07ac00d84950cfa3b9405d87b3111a1f8a361c6c30f510c4e6568645325a2af40da8b6d092a3b942de80bb111a705410287b3165a62f4c6e83130f01010e2f5845b26ca49342e9879b00864874cb28acd2baa)))) (q (q (q (ReplayFast.packedGroup 6 0xb146a84143b64a050a1cdd46d07350e2e94698e88d37651434d43eb84460faa095d125025514eedee8de08e770c5439d4423b6aa108a28dccb504b1134e18d879b09a615d48a69dd5185a146c11a8bb9345219142ad8a59241a2c048ea888d14ea1b1465091851a52388490685753baa01b435292ad045209546c284830a767062391ccf50e45146e18d84d3229a075428d8005071615d228dc31b09a645342ba838b0c8a156cc1c438b8f3614c2389d3791a820bf49f44803962237a400a85f506da0bca15dd20d0235134e3cd84d30576373411a8eb10f36134c15d8dcd046a6a744fa81e5241a53146028b0132ca75f453a8803159a130421a871307150aee269879b0a26079415d8e95237a0f74111851b1a3a1b8ce0684c1044277546168235266216aceee920d16020874c5c9d7d14ea028a2d5ddd50f3645e2371ce950f3652a407c9dd5046a33d490689651602475444693610dfa559489e85a9321a4944c5c86e33761146e15d8e9504460f748de84d3088a1e6c28981e50552246428d9dd5185a4cc42d5920d16022234ebe8a75382a1aac3ca821d3172028ecb880a28d5725949068c2d3baa3a54c6283153102720435589f88b5777543cd8c2d26623a5411185aa8a3711141548e95044646f4772851303ca2534cee94f5133a423428d83e5241a6e448cc862d08aa557418a910512f22c4469683430a8116ae9f893dd0fca10f402c844909e6256215dc4d30f36144c0f282bb1a3a16ac27d9235381a130411182b33baa30b411a93310ac61a4424a8b011006475444688512729158e3cd82353baa48d41119955147257444b298610ac50ace4ce8fed07ca483410e98b90a7a2b0227dc79b09f677546168235266248344b28b0105662234ebe8a75092a0eec1118bed399a42b4401859b351a42c49b288ad0e46665455e8f4d17ea63942c685ad26aa0e8a1ddd20d03ca1e6c956838b080209546c281fa8b571e6c67a85ab381a130442a886523aa0eec8cc45ab9a3a009467a81e50f3616aceea8c2d046a4cc4131822312ca010c5804263bbaa1e6c61682352662009468e81e5255a098cebe8a750d06695411684008d071b842b289792ac21a0c32598fc84c71e6c1ddc2353baa2c02389c255090516ae01281e50f362534cee9bc53a3a1c8c1f2920d255a7734114840104aa36141b68a250926122c2d5868b23ba1a4438989950a7a29d44944043bafa29d42b186e089f70794cee9bc5133a7474ede92ad26ea4ff43d68979224213ec34842bb8f36144c269844503ca0aa415d94f5369a6234eea8c2d12ca2c04401888d3afa29d43ca9c150ac61a4437084953b7a010ca084563985a159405694311bd237842b142bb888a1e6c154879b057642340f2920d37222214a7e9181092a1f9421e9431264a37841dd42939afa21a2269c4d305262e54cb284a517a20a4c5ca80bd094a134ccb281e50f364704d6a9dbd163265944fa879b0b82036413198488527134c3cd85130526129405e8633237a4b44319879b0a2623a474a822307ba46f405e84a518a232b4411851921624754ec499a932a218d401c82a533a275c4e0a804d0f29208e906879b29ea30b4eea988d017a12940f294fd2aba47c489886051bd2208c2658c8936422ac407e901507fa27148729bb531ca77f4c3680a38a763d22265ccad017a06f4e1084cb0f2918ce05e84a50f36144c0f2863301460fcceea8c2d0c424754ec499a932a203f40de822508a21254348856501e244c4a0482b3a41a079434892710aca6554a1892511bc24f644e2983d13ca28745608c6d23da7334ee298f51b0a118a1f9c4a503ca1e6ccee9bc5157a12541f994f8814712943cd94f5369a62344b69dd5241a11842cdd4fd08aa5574a1891210c0a37845608a250b3518ce47484a50f366d34656988d241a0a64d8691d533522af424a803907e60a94eb887948527134c3cd8513150a3034eea8c2d241a0a4c7728e95237a0c1410a9c0d0982215467a94e510ca0874c9691d520226c3445694fd216a66c431942938f36144c54284d3181a30b46829d7503ca0a4c10a80a323aa010c1829c0d26823414eba82b307e608ac7764043bb7a30b49569375045205449fe82550e7a1eb4610804281474834eea9b0d01465574e92873d0c0a2712149c79b0a262a142698c0d04da33d43919dcd014647541498305381a20a2149c79b0a262a142698c0d04da33d43919dcd0146475468292ad09c2098c11494e51dda22b437e8292814748346829d7503ca1e6cd8694fd08aa50c44bc95dd144a028c18284c129ca087499c8b5d18da0d9423940a383ca4834d86845512f2577451294fd28623784cd89561185a4ab405181ab0b46102cee284628e472af43918f4c89a7134c90e8dcd172a02f42d991d527aa04ceec499a9342a3cd409945b38f3662b42529df91aa1134e3cd851303ca134c8ea9a0d1d3a4f542d99dd51afa62b4616816b0e663a541ee8223097602f4ec499a901fa06f479a801a89773a5474e9a0d0f36144c682821509763a5411183dd03ca08743e9997109e61f6a399c79b185a62b46be9dd523aa144c0f284790f36144cc568d7d02d6775474e9a0d3aea341410a920d02361ccc25dc4bb29c91cce90681e5043a64b43e9997111a21cccaee44bbb6920c14882826d23aa63149b283150526) (ReplayFast.packedGroup 6 0xd62161d22d381a156c5ca8a85325a30b4161841d1dda12d4a9291f10cc614120e1dc0d324a1304a7281c33a3209c444693952a4a1cec282406b89a61e6c1c9855b05763b9403583b305b22024486878b399a0c6ce8e8235185a77542dd478b8f362434aea8e0087671e6c2ad8cf507663744e5c8f4d2a0a24b48be878b2baa0e6c5ca8dcd121a08d40898023050a48f4d0a91d5124a19ea3c5c3053a3a28a411a8023215a1bf4dc6953d0f1655921cdc55b07ca6162035cee515121c0422c4393872602f45208393017a0aec77284d300d604121f5c72521991cae5f686f502d90e4e15d8ee5072646343cd84d30e560faccb28c0d0f2a243450a831b29ea0aa4eea8c2d073625b42ddd3290c4a4944906992d0b750e6e3cd94f5185a775450a890d2a8206d42de9a25325a47421f5d18d0f360fac8468ae506360e6c1388dcc873746341cd918d03450fae8c6879b1dca2e5418d82a9150a35f4eea8c2d07d61b2c10a9db5331a46d42c992d48d9753943cd8a15325a1b2a1f5c79b172a30b4eea8d7d29ca341491a822338ea2d741f58215167a76d4cc6848b01a646d4e588d81341a3a74236909d141a200a1f5d4e516ba2854c3a9235004a0fac332920d325a032a395c2bb1dca1c0426946cbaa8206d42de9a250d950e4e15d92c531520e4c0229965181a1e5418d884129e90e4e96298a901221e6c2bc879b329a6564e52831b07266642365cea5186210721c9c79b329a65641c994e534ca2b343658fec87070734d8a430b83f65772069cd7d315a0ee2119d3790466034a15dd18d05761d8c3cd82bb0a1a0c2c1c1872b199206143fd94c506367472395c2bb06161cac3cd86930ff61022349c2bb061653143cd872b121a1114906831b12111cae1c1879b0e561fec280472b870614344cc998906360fa42868999258a53143cd844506360aa4286872b0d2653d40f2908d071626749068519110a11548f8849512f24b54aee857d0ee218b418a853326da020a1c1c79b0a1a0e0c5328123121a1a943c993c8870749643cd87fb237253143e9c31b1fd9064e0c9935d0ab90c2e15d850d061601a4682430b85761e6c3fd806905270c6ca628a8482472994aea95a9318a0e4ce04408381062bf497a81231a810aee26982bb05260c2ccb287d3069610d23e9c29306166594906879b0fa624341a995d52b324dd4d6a8ef119ea4f147a689a907050c2e149830a8cf733d46e88f4d2aca45f42e2867a8fa70a4c90e83530f362b349b2830b32ca130408284352a121f4cd0a430b8f364234572827106150a4e222879b0526028c50a855b06360aa4135848304e242344468795195a7054daa80aa89071e6c7f688110905028e149879b01461b4c68e831b0696243411181853a3a775461682351772052a369c79b014624341498223088a0c6c15486d3185a77545dc93310736052ec96920d07e2204c4b28171138a29d41b29c1d24a207ec4bc990d029616ac99a439ba9821e6a369d4c129e9052e0a58625289a28e44bc8c7d170a57720a5d3a502ca3234af29335015a37a42d6814b0e39028e149879b01461b4ced69a8d0e2270349f290e106363fb411a827123aa22349ca95253942219439d9a5d1cda1414a2c8b4507367222369c0a305261e6c26091b917da0c6ce8e82350da609c444686ab2159028e18d80a303471e6c22282a91fda1e54846827081471e6c222829306360aa4daa826b1022120ceea80a3195a09c44469c150157092c9f440a38146120e22282a929ea26748468dc084d70114e8e83e501450a4e3cd884d0ed21e6c42692ad06360a4c1c99a651fda775411a826b241a09c4c64896514ea361412a81fb090611f439282c916090a4e18d82930f362134a8492ad26ca6d548dc922d0da602ac616823504d64cc49068271319229d44568d8504aa07ec14e847d26aa7634cd881a2815748d44a686ab0c590a4e3cd884d2a124ab4149847101550a4e22282a9109a1e547f6908d0525036e4b299790b022054c1e80da8fa71aac369ccf53af20a347a640aba46a32b4e0a86ab195a02ac07d86d326f22a6215dc4d305761f4c0998acd241a18ec1ed84348c770d4c25280bd0f3618ec5a441338fa602f43cd81330bf664b490683e504b60a841ed8bed008a05ec856425bb25a0f9490680bd1a3a07040de8261009a096c05e8bed215a00cc31545fb8f361aa4099c133351a0f6e918825b84b601a2099ddad017a1e6c42692ad319224f49ca81330f2a05ee36e862a82671e6c4269235241a347408d92c51fda2d54ada425b8826096a31dd21d06a61e6c9d4863b23aa04ca019d4dd11da0d0451447d387261e6c5ca94e5142a1da4182834b0fa50b0ea7282c300651f4e3cd8a150ed20c1418d8a8507ca4834c968d05181a0aa46be80cb0fa65614e468c9502f60854eda998d0d2246d439283db25a905ee70680b5036a34b4d12817a8577134c3cd98c526ca02cc1368b9502c62a1415d84c1084617ece8c8c0d012666343ac86e3369275e4a82871285774d940b18a8504da0c1442682bb255a3034c6488ad127a1d6477687230d5502cedaa936530ea028405981db285a1aec1ad9d708d77631458486bb1b8a1a6a355db5526ca75e468081b52a0a35349bc869d2229028e1628da8873725541cd45ab8c623b422bdc84d0af509aec36826a8dc7)) (q (ReplayFast.packedGroup 6 0x27f4946820d043a1f4c27a992d03ca63143148d251aea30844bc9c51374247b478891e522aa3b9472e95850aa61ac22e1c20d0fa613d4245924531ea092c4fe928d043a65c40f28ead0c1a154c1b285c30026349404a8979230273046c09b9080273ab4c7a9055043a18344d88413106a75b4009455384966ba2245c20d091613d4c7a9055049627f4946821d0fa665c427a992d03ca63143148ead0c1a69e435c80b9241a455441a83650432170c24982c1115265b4e469ac501526c1433598f88917092c4fe928d041a08743e9997109ea64b40f298c50c523ab43069a790d7202e4e809155106a0d9410c848b0ab11e2e4b0951483a7092c4fe8d7d058a1ae43b8883503a654520c1ca15325a69e49069155019644140c1430b9eea4fa20d9c3351b11092e12581b32aa1092e12581e50616455474a993d23fa1e2c2a988ad1b0a095449e8ead0f160c2c8aa873b144a122ce6e8253255a183410193fd2a2a48341f281b32bea4d9468e8583106a16ec43085cb30da48940fd8a75361a09c422a823512f22b14aa686908b97058c92245bba97a2c144bc91f10d22146415e9d7d03f51ceee1894708b07160c5fa8960840748341f287ad3aca2c544bc91f11622577428c886125622a540fd4553a16249842a9424bb27a47f418591550f164ab40d995f526ca094c2599b55049642c48f89d65040663f2125d155228a22b449e94e9049654520d9c78b061613223a1c1ab18623d72185c30b246220d43c5842086170c2cc9e9231106a70348a298a9040a1d0a185d525381a0c2c08a93e539423584e069525098257d4c92922d327a06cc93c91d5246220d43c58253228a5614c08873b34610c2ee069525036608f493c8715371a34e48ae8e5d092a4754c9e878b144106cee069551381a06cc3568955327a48c441a91450e766c1410283d302e906cec9e9231106a70343c58253324a6584c9e98112a4a70343c5825325811d0eafa9b050e771e2ced0918d0e7645543a1820d11625454486878b17d254943c58253231a083410e906903ca18341b281b3231a64b41f2920d23526cc43dc8a75061506ce1b288ad231a083410e90690c1a3b9485a958507ca48344d891a9366235d453a8b1103f611f239dda790f151d0e3a1878b04a67034050883530221cecd628a4d1a1206cc1b0473bb81a1cec11a85ba8e776044e06878b0e7616ee1e992448e776e54e46835883676664a8a8ee9296206ca3a1c78b04a647541d49c0d0e8620d48ea873b0f151d0e8ea878b04a651e23c5d8110f151bce4869cf50c0a44c453686f28f171e2cc9e84f51a3a18343a191550b7649145289a612bea20d485894fd2262172c3fd879333f1172e85894fd2ac245543b1820d0b96079499e83b30b3a63f22ddd93d0f161d0c8aa84f50c1a42c4a6294fd08aa1e4ca18897903ca3a54aee9ab50a1a10ac1fd87c32bea16f4dd047438e8613d23c5c4f50a1a4fe21d9d38921611cee1e980db24890e0e88283828cc739a441a45cba2aa3a5410642bbbb6a0aea111c2230b95012e116804a8527213414942339baa08ca2a9da350aa5036e11a80da894707742514603a48a13d430189fc80170e4c1d640fb81f61d222f9c8dd0be62b72141c90d14ca0592379cad13601008e0e68aac8c0735f42d442c39afa2b944b28801101a3ca4a628089236a75540928af525aa25e451c829114d22e1426193d081b70cd450a890d325a036a259c4b304191cae37a80b38642054a035cc2d3baa1d6a0c5c0a50315134ed8481b2832762742968fe88aa71af42a941b383660524c689c8939d20e4c4484553a55a154a3add8ad0eb615422e5c21d07ba34f42e5402b817a27420d9c2dd07264512251c4a32a3a06ca40dc39339d1022e260839305ba0eb40648393075a022c1c9872081170e4c16e9365315210ac2ad83ad11ba68d495681890e9222d4ac493fd0f5a25e45fc82a51e99126e6ae815089670e4ce22411bbbaa1542061d1b9018675e2149c2c50526046a15dc4b30575170e1b285c28577366415d849b06aa022a409cc8d21aa4672259d32d03f10aee8ce81453aaa19aa3e9c17d06a51e6e18a99388b176154afe931c852777549568d7d394a30b4149858b3b1a6134079846d16f9162e07899b10b151c6ecea8bac85274ab4eea8c2d314a2c541909c5108ea162e2c58bac893771b4646849a8d1771a45be439387261d8c8c683930d161d0c1c982930d4a1e4c18d871a85270a4c345879b0fa62634486821d088a079415d8d3d07ba48d411183931a8a4834cb8849306360aa42598ae110265314c46881a89671114154898d043a65c448699dd29ea42344a08369096653f23e9c3930a1a1e6c8dc8795211a4a4413887d285270e4c37d879b1a0a0a4c3fd468ba31a0aec07c83930f361a2c67a802b17da06143fd922d0e46064ca6294a883274b340c9402b85761a2c1c98e950d4a1e4c91694c501f230f43918cf5295200ac0c9468b88860e4a259c68b09650e4e8c683930576134c03580b3246202f42528ef10f361cac404845902f617649a6804d1c01070e23a866c80d7134c3cd83930ab60aec772806b381a130408a992506364f949168273079a16f40e182c3121a180c6e6823512ca008c2cc9a15115a1bca301c90d1dca3804456804d1e1a1414ac29525149a180c141800b046a) (ReplayFast.packedGroup 6 0x3bd41819c9087970f2c2a98bc487976dc41e58965068a6014062805311ba126c1054053b6e20f2c4b2933d043a6bb4166992d04f60cd429e87351c32494451c9c5100a6138c75284b1083a479485e81ed270a13aa2a9d93d0aa62374221827a8aa70b74e00820b84163bd224dc2dd1b910f2e1e58adc88876dc429e8e1911920314db8830311ba48d416e863908850c0e99e9aed059a64b413d853d0e6a3864e2884e31891082edb8923505ba68d43c192c5137109eedd0827b08772b740b183cb879664f213dc2dd04f6122c21d925d041664f221dc27b091664b499e9aed059a10ec271448bb17a64b499e821d246a04548fe848b060603145f280350fe2126c3b2448ba55a4cf491a8d75012a714419081ab314a4ff4d0e86f91ab21fc213dd92d267a6bb4166924d36e264f42718d7538a209ec2458e3d343a06aa271d8f520aa4cf45989d6d09c5122ec5e992d267a06f44d88abd1aea025424a9c5117422b640d58bc51aba44d43b2427bb25a4cf4aaa81bd136210ee6ba9c51272206aa165c2dd24ba6dc4252846b19121decc1644e3843a3a9470484e281c7038c16544f38cea21d47f444b389e612ca075dab90965108e21184b287d716e425940fb81f612ca061c0c30965106e20d84b283d707ac259434b869612ca0add54109650aee40884b288a71c64259413b99c212ca139ccf90965032eebc84b285e754142594603ab8a12ca371ce750965198edaa84b283a772b425940f3a2b212ca199d4e909651e2e1e684b28a17302425947fb9a0212ca3b9ce0d0965188ea6e86228b1709346ea864d0b1626b43b9953c8a670ff44d2881a8ef712941a08abd0e1a206a269d1d5037a66a21a9d12506a51dce8ae8773283a3924269481b903634e2209ca1506a5170e0da84b284470874d96849d161a088a0a1c8dd072613d2085c3931de9176e9da89751742176c55e4053a54a014c8869b250286042a109c39304250a4e68e923530811e8ed2e8e6d39d104ae0de826502560312211c4233a4253a2279dd3d2aaa0dc41a584f28497749439e91f489e7084cc9e41838e0212ca109c21303061d8e3b184b28307060c279923504960c620c1c213030646543d192448307060c72e8293042645542e185c90526060c72e85c3049627f41099155014a6b1476a87e1312a1ff42099355049627f414984652a2a084c8aa9145211a6e44a7e959d0e0a44c43bd8533187257d22e1c24b13fa084c8aa928d0c1a49142e19b05298a1fea2e1c24b13fa170ca8a939d0a166b122e1c2133a81142e10992a08307092c4fe821322aa0a4ceda845d197a6c14a8a9ac51daa56b482484f38a1a084a149d155052613cc41a818303ca092c2884183849627f42798835211a0a4c3d1821322aa0794946860d0ff66c140c184b889e71e8c9229a6104250a4e3d192450526104e20988348527092c4fe908d3722092c4fe81e50f4649141498a190fca10f49468ead0c1a11544bc84f318ca0ef42ea850a89e711544bc955d049627f40f291550f464914109908d030657d41498a190fca10f49468ead0c1a33c489e8b7529da15f460c9899089257743f0800d09e61012149c24b13fa084c946860d0ff623e20c1c70904251e8e12589fd04261ae43d142138496084c0c189fd0d7249120c1c1832bea0a4c2599b55106a060cafa824b13fa4a342e190b1372222b49ea878a8b87483412589fd0b8665341098333248a060cafa84f52aba47c458892d501e6074c8aa4293849627f42e1994d04260ccc922862909ea4a34756920d1afa0a4c8aa866337221b8ca7e955d087a1f94a188b111bd2560430191d927ba275429d82f28cc7060cafa824b13fa47549ea86632a29084e0c182432be9170e0c195f526ca058c2e19245106a092c35c89fc8b876c141259841030657d492285c3041a53c412589fd251a62f436a895d3a7a3974a8a9ac5331a084c78845c3a6ca62a4daa9b81253a23020c1c24b13fa71248aa818327aa4234a8a88353422092c4fe8183211a20d42e184132489170e12589fd251a13d42e1992d389245540c1908d27aa545450a920d02823a74d0686291afa62b40659585391a6b146d682731a5a383409d8e5d0e4a6634eda90cd08a646d2139c8ad1b8a1dec05c9a2504e504ee756860d1c1a04ec72e856512f203c457a82ba830713d412589fd251a060c0ad8a152671056e12589fd251a060c722955d0c0a11544bc85c33892455427a992d0c52056c90683eb0275056ed82824b13fa4a340c18e452aba2c442e19c4922aa13d4c9686292672483470081bd316a056c07586b936324914a8a8b5502c61dec496843a81d76c1441a80a1253a55520adc15b2a2a671441a8413248a03ac13d9585358a74f4696415ba28a056a0c1c5c33892455427a992d318a18a412589fd251a45144568219241a3244dc88b0532aa557430290cd0e4a04ec0c19b0502b725746969585218a081460c4183a41a092c4fe928d329a396441a8413248a0ccc0c1815b0dc504ee7728e0d0275170e106821d0fa613d412589fd251a19442e1824b13fa4a34106821d0fa665c427a992d091649140f298c50c523ab4306855313623a9445695d504324554335908123da14f4512836d0e963242335c1e51d5a3b948de8d3d1cba124c8828251228a18346209b05139a19aa2a9c5c30496))) (q (q (ReplayFast.packedGroup 6 0x1e0c5e285db07f6144c46e834b05ea64b41bd8c7104450dee92e837b24ba6dc41a582f507f623743c18bc515ba30b408d80fd364206f44d88d751bd235f42c485f482370fec46e8add185a49742529b7106960bd410e992d0a26124c3c18bc5023667f48989aa902e63a940de80c5115a1eac311877a869765343c18bc506964974058812b00560314232819a80570c54a1699391bda00aa095c2dd06b50d2e1fd849311ba1e0c5e2834b3b6a02942328ef50eca031418a812b23fa07940b18ee506362b746be89650b523cf4c86897924a228e417d828a82c70d2418a849307f669221a5d36507f623741a58c2d02c50d2e9b283fb0a26653424988dd0f062f141a5876504862b740c18d7d12ca03142d4875b062a67f4c8681bd01e2494451c911506164ec4199828b05fa064c77a91d51a5a54d41c184031fd10d2e9b283fb0a260d2c0b1c16315b90d2e3c18bc524aa0fec46e9c8d329a060c4b280c50b520d2c18a99fd037a66c41f193b08927124cc9e8573018a36b43b291051dea25744ee98bd07f623743c18bc535da0b341f29c8d24aa0c6c56e818b0f36104c17a93650186108c92e82c3837a663432e82c28f372b74c9e88dd372a1e6c784919d10261ef40dd995d33620a8ccfe86e512fa17d4d4a8c55094506ee46e8bad0be616f4c9680cb05e91e6e56e88dd386a3594ca08de90be616a4c96896505ea030c92e418bb27a0c6c56e8783178a15cc0628dad0eca49541fd88dd391a0f9424991051dea25744ee85133b7a062ce1a8d65328237a42f985a926aa64b44b282f50f364972249c573018a25744ee8783178a176ec568ae515ba6dc40b14573b27a0c6cc9e8573317a0b2c0cdcadd07f623744ee8c2d0f062f14c56833524ba1294d7682dd1afa066c17a98a923fa0d6c07e80891392176a1adc35b0f81066e6be8c2d315a0cd4c96934d08262e040cd81650cca0174dce8625386a35942498e19328237a4d3e89b1270206ec8ec4573b17a0fec46e8783178a37d42b982f501b62b7419a8965068a060ce9e98a90eca47f492a8d5d0d15060e3c18bc512ca0fec27c40db8ae6090c17a45738f062f146fa83fb11ba67142b987653a7a277406d82228ae70fec46e8783178a088c69043fbb27a0fec111c31b15b90fee1fd9b7126ca0bd416e82231ed20314ce287830221088e11182f526ca15cc0c1866303a603ac32c457384460bd49b289dd0f062f142b991fd09421e0c5e285330eca49544ee857323fa088c17a8329327a140c11182f50f062f14299876524aa277405285731461140e11182f53a4215cc9b28495327a2b24e30822305ea15cc29984950f0616c2299c57323fa088c17a936513ba1e0c5e28ed50c923bd405a993d18f214cc56e8783178a35f44ee98ad04460bd49b2857323fa3b543248ef5016a140c77289e10692031423291b525aa28e479081aa8a0714cc56e8783178a35f44ee98ad04460bd49b2857323fa3b543248ef5016a079416e91412b3a74844f08ebd1fd2563414e82fd29921434281453384466e622b9c22307560bd21a5ce25014a1d6a111d93d13ba06ac3c18bc506362b74111834b0cba15cc77a94c5043a2634c569aed059a24344b283d318e227042999d50844712541a5831b15ba3a64a628783178a197421e87e503ca08744c698ad246a6bb4166890d12ca31c42999b251c3228e47908bc914d2088c52484c286971e0c5e2834b331a180a1a5c34b0142497418d8add0f062f14d7682cd0cba15cc1e98ef5317a11943b980f31d410d2e3c18bc506362b748fe85730c073bd4301815a8ae76bb41669db507a606ae37d925c87a724341614783b81a1e0c0d583d2864764b4486944887a727742ad88dd09820bd4c969c0d07a648c456e83e524ba259411a890d2892123419185f08357156c46e81ab381a347491a82dd0ae653340d080a105ea48b492e992d327a0d2ce0083791fd23204ac29465040a0314ce28643136106ae68e81ab03fa1ecc3e188dd0a7254d40758ef51dca0794ede9c0d07a648c456e925d185a08d44708b288f8770343e49c0d38ca193428687c329091ecee068d1d13ba46842b98e893882703416e8115249a1eccc9e41aba35a2f14e06958515da7694482819311ba156c3b283e5035627742b9882105ea0f4c07188ad325a2b7410e8d5d0a8506ae2ad88dd2b0a6e54c9e9c0d09820bd4c96996d24da12d46108e1901c61e8461c8ef511d24972071c0e3022904ae2829bd51d7a064a071d3e50f150cce61682e302ca76f40de83328a87150c75244eb872603122b9cbc5011664f2299cd7d35da0b34312853d25aa6434e6c85510b5260d43b2812511ba14cc400880d0ae514ce76a9a1d317a76d4232812d1dea03149749919198214cc1ec4573900205142b991b480e7263410e8d7d121a2594a629ca5089a01cc3ad88013aaa2034275862525aa64340a28249306a15ce2b99a0889d725942268d7d100227b4406821d298a386451c85e1096213ac2619b85301a3b74071404b978a2774c9e890d267a2594a62821d03ca3a54d1a82311dea33d45d4829128922054c12992d114a44c4a1889790bc2012caee4073b64a049403943038796058c56e933d325a09ec181853d0e6a497470c9c51025606ac245867280a70b7408a91fd00a64974235845119121e8a029c2dd3802) (ReplayFast.packedGroup 5 0xfec1d6835313ba213418d8add185a3a5409d925d05c60004c729a3503650b8e1fd83ad1d2a07944269aed059a0b8c312944d24a2308429d83c283670fec1d681b333fa55840a9413b86b62f1418d82dd08a200e43d182a502750d6e1a989dd07f60eb418d8add02860cd41ad925d12ca7294c56884d185a11346be92ad00d60b6c078956133620b8c9fe871b08350d6e1a989dd07f60eb4e52831b15ba62b40a18c2d066a0b7405091fd06b635f407e9d5901110d4e1a982f5315247f41c98323092a0fec1d683031dea2f1487a814306362b7416e85eb0fe20bac956829327fa4974ab0984d15b10d4e1c98323092a0fec1d683031dea2f1487a831b15ba050c19a82dd06a60f2c0f591fd059625941a2827b040a1d946ae870284f711140629b49338a08221e5c3fb075a1fc41e5827b022a15148fe80b287270e4c04582f486470c0c77a8143178a0fec1d690f506362b7416e8451157a497492693c512ca0d1408a91fd06461d941029b49331a0cea191d1fd068a259487a83351aba1d14cc6808886070b74e00814307f60eb496298a903d60c0c17a43eb9a8a24341fd83ad14ca2b7419a8c2d12ca08d41f583230c4a12d42f882830be62d3437940cb81960bcc33185c30ff60b748dc98a9051a4b14e3e8f4d08a633d43d1869d1ca21e2a2f5c66326ca03ec2f543c387ca31b4e08983d0f3a6614c7a83c308c614aa1f5c96524a228e42f8829082771f041929d710c6a27421c9c39305ba04ec1f584eb0f06002ce00810b206a6314a4c9a350ec60b2c0a1855b338a4ab42a5478bb9123534ca29cb50f1504ee09d83930aa6014a09dc00b0f070e4c3c1424ba84a16321e1dc1118da4154c7a983d04960f0a1fdc3fb05ea1b8c09d43fb87f62374285833508763bd406189dd09261e0cee846e388763bd406189dd05ba4d243719a1d07f61f4c46e992d0a160cd406189dd0f061b62371c43b1dea030c5f0450b88763bd406189dd09260fec46e82dd15ba524417a850b0fa647e2285c50b0dc6738221dc43b0f062f1406189dd331a15ac17a84b3371115ae1fd88dd066a04ec06189dd09261e0c5e284b3037a26c46ba8de9275a64f4d0e82cb068a15aa259c0c313ba124caaa413bb27a030c4ee849307f60b7409d9555063612cc9d682733931030e06183d31de9030e1fd80c305ea104c46e992d327a1e0c5e2843b1afa62b419a85db02b6142cd1c43d38f062f14eda998d0f062f1432e80c305ea64f421d8d7d07f6237461698ad066a6bb416683d33011030ec9e843b0bb665343c18bc535da0b3406182bb0cc6497477a9db50306031416193e88bb70fec46e83e5327a)) (q (ReplayFast.packedGroup 3 0x4ab42bd84d305a505ee1ad82f506a627740a1831b325a0fac92e9b7105ba05ec0a183fb075a0d4c4ee884d06b60bd406587a3063664b41f5925d36e232240de8add185a52643a140cb86b60bd41a989dd02860c6cc9683eb1d310d6e1ad8bc5019662f41a989dd07f60eb4da2876530fa03149ba8ef519ea46c49b282dd0e460574cca82330e2a206c8be93cd0b9a76a4086931d0d9a162c28d824b25f908cecca815d26da0b74ab282330046112c27940cb81960d6c5e2936502860fec1d6835313ba213418d8add185a04ec11a925d08a233d43d18ef5191268d4ede872b037a070a065c3fb019504ee1ad8bc50286) (q (ReplayFast.packedGroup 2 0xeb403982f51a3a4b141d5439387262f141ad876306362b7437d925d12ca0d4c1fd83ad05ba53142269829072605ea1adc6fb24ba0c6c56e8235068a27741c98bc48ec71d8c1a946fb8df60d4a0bdc3fb35b10d4e1a989dd06362b740bd8bc5315a0d6c17a8143325a0fac92e8c2d066a0fec1d6865d1afa) (ReplayFast.packedGroup 1 0x213842664f41fd83ad06362b741a986fb24ba1d8c1ad839300e6012c21582f480e71d8c1c989dd06b60c6c56e86fb24ba0d4c1669aed07f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem okPos : (runProg 6 (evenMask 217) (sPos,get4 sPos 0) pPos).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b

theorem readAllFits {f : Nat → Bool} {s : Store4} {a : List (Nat × Nat)}
    (valid : Good4 f s) (ok : fits4 s a = true) {d : Nat}
    (hd : Sat f (mkLits 64 d)) : ∀ i, Sat f (mkLits 64 ((a.getD i (0,d)).2)) := by
  induction a with
  | nil => intro i; exact hd
  | cons p tl ih =>
    rcases p with ⟨j,w⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    intro i
    cases i with
    | zero =>
      change Sat f (mkLits 64 w)
      rw [← ok.1]
      exact valid j
    | succ i => exact ih ok.2 i

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h122 h124 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have sharedGood : Claims4 f sShared := ⟨⟨⟨⟨⟨⟨Z1569,Z4164,Z141,Z141⟩,⟨(R u21 (R u1 Z836 1) 21),Z1384,Z141,Z141⟩,⟨(R u121 Z2937 121),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z141,Z141⟩,(R u21 Z1145 21)⟩,⟨⟨Z3566,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z141,Z141⟩,⟨Z2051,Z181,Z141,Z141⟩,⟨Z804,Z3323,Z141,Z141⟩,Z3939⟩,⟨⟨Z3652,Z3985,Z141,Z141⟩,⟨Z3510,(R u101 Z1933 101),Z141,Z141⟩,⟨(R Z4077 u62 62),(R Z614 u92 92),Z141,Z141⟩,Z4160⟩,⟨⟨(R Z1040 u92 92),Z1605,Z141,Z141⟩,⟨Z3424,Z3934,Z141,Z141⟩,Z1582,Z141⟩⟩,⟨⟨⟨Z3923,(R u57 Z1245 57),Z141,Z141⟩,⟨Z1599,Z3525,Z141,Z141⟩,⟨(R u101 Z1986 101),(R u57 Z2915 57),Z141,Z141⟩,Z3665⟩,⟨⟨Z701,Z141,Z141,Z141⟩,⟨Z3670,Z3522,Z141,Z141⟩,⟨(R u37 (R u21 Z2716 21) 37),Z671,Z141,Z141⟩,Z3882⟩,⟨⟨(R u101 Z1987 101),(R u42 (R u36 Z1727 36) 42),Z141,Z141⟩,⟨Z2045,(R u36 Z2030 36),Z141,Z141⟩,⟨Z1235,(R u65 Z116 65),Z141,Z141⟩,Z3614⟩,⟨⟨Z1202,Z797,Z141,Z141⟩,⟨(R u51 Z956 51),Z1228,Z141,Z141⟩,Z590,Z141⟩⟩,⟨⟨⟨Z1571,(R u121 Z3132 121),Z141,Z141⟩,⟨(R u65 Z31 65),Z796,Z141,Z141⟩,⟨Z4044,(R Z1365 u59 59),Z141,Z141⟩,Z812⟩,⟨⟨Z1402,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z141,Z141⟩,⟨(R u121 Z3038 121),(R Z3259 u128 128),Z141,Z141⟩,⟨Z3885,(R u51 Z954 51),Z141,Z141⟩,Z1187⟩,⟨⟨Z3574,Z810,Z141,Z141⟩,⟨Z400,(R u57 Z2916 57),Z141,Z141⟩,⟨(R u57 Z3118 57),Z2375,Z141,Z141⟩,Z4035⟩,⟨⟨Z4006,Z4136,Z141,Z141⟩,⟨(R u101 Z1889 101),Z1628,Z141,Z141⟩,Z2859,Z141⟩⟩,⟨⟨⟨(R u42 Z2143 42),Z3875,Z141,Z141⟩,⟨(R u42 (R Z2138 u41 41) 42),Z4092,Z141,Z141⟩,⟨(R u65 Z23 65),(R u65 Z64 65),Z141,Z141⟩,Z944⟩,⟨⟨Z3931,(R u101 Z1934 101),Z141,Z141⟩,⟨(R Z2482 u128 128),(R u85 Z1166 85),Z141,Z141⟩,⟨(R u36 Z159 36),Z2411,Z141,Z141⟩,(R Z4163 u62 62)⟩,⟨⟨Z775,Z957,Z141,Z141⟩,⟨(R Z4040 u107 107),Z4041,Z141,Z141⟩,⟨(R (R Z2193 u41 41) u59 59),(R Z3971 u107 107),Z141,Z141⟩,Z4074⟩,⟨(R Z668 u69 69),(R u36 Z1843 36),Z113,Z1341⟩⟩⟩,⟨⟨⟨⟨(R u36 Z2228 36),(R (R (R Z2271 u100 100) u106 106) u107 107),Z141,Z141⟩,⟨(R Z3916 u62 62),Z683,Z141,Z141⟩,⟨(R u42 Z2236 42),(R u51 (R u36 Z2653 36) 51),Z141,Z141⟩,Z3990⟩,⟨⟨Z3964,(R u65 Z22 65),Z141,Z141⟩,⟨Z1629,Z3927,Z141,Z141⟩,⟨(R Z4014 u62 62),(R Z2855 u115 115),Z141,Z141⟩,(R u65 Z443 65)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z3272,Z141,Z141⟩,⟨(R (R Z1339 u94 94) u122 122),Z488,Z141,Z141⟩,⟨Z3784,Z794,Z141,Z141⟩,Z3569⟩,⟨⟨Z989,Z3866,Z141,Z141⟩,⟨(R u85 Z1106 85),Z2031,Z141,Z141⟩,(R u37 (R u21 Z2720 21) 37),Z141⟩⟩,⟨⟨⟨Z1221,Z3861,Z141,Z141⟩,⟨Z3672,(R (R u51 Z2619 51) u59 59),Z141,Z141⟩,⟨Z3883,Z1572,Z141,Z141⟩,Z1584⟩,⟨⟨(R Z4124 u107 107),Z3105,Z141,Z141⟩,⟨Z4095,Z2046,Z141,Z141⟩,⟨Z595,Z3881,Z141,Z141⟩,(R Z2484 u128 128)⟩,⟨⟨Z3967,(R u121 Z2944 121),Z141,Z141⟩,⟨Z1589,Z3661,Z141,Z141⟩,⟨Z1400,(R u65 Z449 65),Z141,Z141⟩,Z3325⟩,⟨⟨Z4059,Z3944,Z141,Z141⟩,⟨Z787,(R u36 Z1774 36),Z141,Z141⟩,(R Z190 u100 100),Z141⟩⟩,⟨⟨⟨(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),Z141,Z141⟩,⟨(R u36 Z2232 36),Z3335,Z141,Z141⟩,⟨Z2344,Z3823,Z141,Z141⟩,(R u57 Z3117 57)⟩,⟨⟨(R (R Z3205 u122 122) u128 128),Z2753,Z141,Z141⟩,⟨Z543,Z3619,Z141,Z141⟩,⟨Z3274,Z772,Z141,Z141⟩,Z650⟩,⟨⟨(R u21 Z1078 21),(R (R Z1656 u94 94) u128 128),Z141,Z141⟩,⟨Z4064,Z3658,Z141,Z141⟩,⟨Z536,Z3467,Z141,Z141⟩,Z923⟩,⟨⟨Z459,Z3327,Z141,Z141⟩,⟨Z1631,(R u51 Z2811 51),Z141,Z141⟩,Z4025,Z141⟩⟩,⟨⟨⟨Z528,(R u65 Z32 65),Z141,Z141⟩,⟨(R u124 (R u121 Z3029 121) 124),(R u85 Z1487 85),Z141,Z141⟩,⟨Z3715,Z480,Z141,Z141⟩,(R Z2485 u128 128)⟩,⟨⟨Z3432,(R Z1388 u92 92),Z141,Z141⟩,⟨(R Z3908 u107 107),Z795,Z141,Z141⟩,⟨(R u57 (R u42 Z2956 42) 57),(R u37 (R u21 Z2719 21) 37),Z141,Z141⟩,(R (R Z2196 u41 41) u59 59)⟩,⟨⟨Z1013,(R u51 (R u36 Z2657 36) 51),Z141,Z141⟩,⟨Z806,(R u121 Z2938 121),Z141,Z141⟩,⟨(R u42 Z2340 42),Z404,Z141,Z141⟩,Z2390⟩,⟨(R Z1392 u92 92),(R u37 Z1959 37),Z520,Z3941⟩⟩⟩,⟨⟨⟨⟨(R Z4048 u62 62),(R u51 (R u36 Z1773 36) 51),Z141,Z141⟩,⟨Z2387,(R Z510 u106 106),Z141,Z141⟩,⟨(R (R Z2112 u106 106) u107 107),Z4140,Z141,Z141⟩,Z3791⟩,⟨⟨(R u124 Z2268 124),Z497,Z141,Z141⟩,⟨Z2401,Z2388,Z141,Z141⟩,⟨Z4135,Z1583,Z141,Z141⟩,(R u42 Z2224 42)⟩,⟨⟨Z3924,(R u57 Z2925 57),Z141,Z141⟩,⟨Z139,Z4078,Z141,Z141⟩,⟨(R u36 Z160 36),(R u101 Z1998 101),Z141,Z141⟩,(R Z722 u94 94)⟩,⟨⟨Z1560,(R u51 Z2824 51),Z141,Z141⟩,⟨Z3756,Z3826,Z141,Z141⟩,Z4102,Z141⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z2191 u41 41) u59 59),Z141,Z141⟩,⟨Z3434,Z1765,Z141,Z141⟩,⟨Z173,Z3935,Z141,Z141⟩,(R u101 Z2304 101)⟩,⟨⟨(R Z615 u92 92),(R u36 Z1844 36),Z141,Z141⟩,⟨Z1395,Z751,Z141,Z141⟩,⟨(R u42 (R u36 Z2225 36) 42),(R u42 Z2342 42),Z141,Z141⟩,Z1231⟩,⟨⟨Z344,Z2417,Z141,Z141⟩,⟨Z970,(R u42 (R Z2140 u41 41) 42),Z141,Z141⟩,⟨Z4019,Z1557,Z141,Z141⟩,(R Z3260 u128 128)⟩,⟨⟨(R u37 (R u1 Z1666 1) 37),Z2647,Z141,Z141⟩,⟨Z2230,Z1200,Z141,Z141⟩,Z1598,Z141⟩⟩,⟨⟨⟨(R u37 Z1907 37),Z3977,Z141,Z141⟩,⟨(R u37 Z1913 37),Z3712,Z141,Z141⟩,⟨Z512,Z3919,Z141,Z141⟩,(R u36 Z1824 36)⟩,⟨⟨Z3284,(R u42 Z463 42),Z141,Z141⟩,⟨(R u36 Z161 36),(R u21 (R u1 Z847 1) 21),Z141,Z141⟩,⟨(R Z2377 u106 106),(R u36 Z2022 36),Z141,Z141⟩,Z3868⟩,⟨⟨Z1219,Z4000,Z141,Z141⟩,⟨Z3787,Z499,Z141,Z141⟩,⟨(R u101 Z1891 101),(R Z4099 u62 62),Z141,Z141⟩,(R Z720 u94 94)⟩,⟨⟨Z3914,(R u51 Z945 51),Z141,Z141⟩,⟨(R u85 Z1062 85),Z546,Z141,Z141⟩,(R u121 Z3144 121),Z141⟩⟩,⟨⟨⟨Z3909,(R u42 (R Z2142 u41 41) 42),Z141,Z141⟩,⟨Z2025,(R Z1364 u59 59),Z141,Z141⟩,⟨Z172,(R Z612 u92 92),Z141,Z141⟩,(R Z2910 u128 128)⟩,⟨⟨(R u21 Z1077 21),(R Z1367 u59 59),Z141,Z141⟩,⟨Z335,(R u65 Z21 65),Z141,Z141⟩,⟨(R u37 Z1961 37),(R Z3930 u107 107),Z141,Z141⟩,Z1015⟩,⟨⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R u85 Z1103 85),Z141,Z141⟩,⟨Z2881,Z808,Z141,Z141⟩,⟨Z1225,Z3986,Z141,Z141⟩,Z3433⟩,⟨Z531,Z1411,Z1587,Z2325⟩⟩⟩,⟨⟨⟨⟨Z3764,Z284,Z141,Z141⟩,⟨Z821,(R u121 Z2935 121),Z141,Z141⟩,⟨(R u85 Z1157 85),(R u36 Z2241 36),Z141,Z141⟩,Z2019⟩,⟨⟨Z3615,Z3231,Z141,Z141⟩,⟨Z2459,(R Z669 u69 69),Z141,Z141⟩,⟨Z587,Z3524,Z141,Z141⟩,(R (R u51 Z2618 51) u59 59)⟩,⟨⟨(R u101 Z2322 101),(R u65 Z67 65),Z141,Z141⟩,⟨Z3345,Z4018,Z141,Z141⟩,⟨(R u101 Z1898 101),(R u85 (R u65 Z868 65) 85),Z141,Z141⟩,Z2057⟩,⟨⟨Z822,Z3918,Z141,Z141⟩,⟨Z1226,Z534,Z141,Z141⟩,Z4010,Z141⟩⟩,⟨⟨⟨Z4017,Z1606,Z141,Z141⟩,⟨(R u101 Z1939 101),Z1559,Z141,Z141⟩,⟨Z4085,Z3762,Z141,Z141⟩,(R Z507 u106 106)⟩,⟨⟨Z1630,(R (R (R Z3210 u94 94) u122 122) u128 128),Z141,Z141⟩,⟨Z1511,(R Z2434 u107 107),Z141,Z141⟩,⟨(R (R Z1338 u92 92) u122 122),Z4066,Z141,Z141⟩,Z3713⟩,⟨⟨Z288,Z3412,Z141,Z141⟩,⟨Z2052,Z4030,Z141,Z141⟩,⟨Z3460,Z1025,Z141,Z141⟩,Z4036⟩,⟨⟨(R u36 Z2017 36),Z4016,Z141,Z141⟩,⟨(R u85 Z1066 85),Z3884,Z141,Z141⟩,Z3509,Z141⟩⟩,⟨⟨⟨(R u101 Z1890 101),Z1223,Z141,Z141⟩,⟨Z1311,(R u65 Z25 65),Z141,Z141⟩,⟨Z656,Z1627,Z141,Z141⟩,Z2369⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z1588,Z141,Z141⟩,⟨Z3925,(R u65 Z63 65),Z141,Z141⟩,⟨(R (R Z2194 u41 41) u59 59),Z791,Z141,Z141⟩,(R Z4083 u107 107)⟩,⟨⟨Z1406,Z2468,Z141,Z141⟩,⟨(R Z1419 u60 60),Z4037,Z141,Z141⟩,⟨Z3980,Z3952,Z141,Z141⟩,(R u57 Z2918 57)⟩,⟨⟨Z1014,(R u42 (R u36 Z1723 36) 42),Z141,Z141⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R u85 Z1060 85),Z141,Z141⟩,(R u51 Z2823 51),Z141⟩⟩,⟨⟨⟨Z3991,Z2456,Z141,Z141⟩,⟨Z1566,Z748,Z141,Z141⟩,⟨Z3841,(R Z3997 u107 107),Z141,Z141⟩,Z2385⟩,⟨⟨Z1312,Z3987,Z141,Z141⟩,⟨Z3921,Z1597,Z141,Z141⟩,⟨(R u65 Z117 65),(R u85 Z1168 85),Z141,Z141⟩,Z4061⟩,⟨⟨(R u36 Z1839 36),Z3886,Z141,Z141⟩,⟨Z3960,Z1399,Z141,Z141⟩,⟨(R Z1496 u94 94),Z3963,Z141,Z141⟩,Z1517⟩,⟨Z3972,Z1213,Z3337,Z3947⟩⟩⟩⟩,Z141,⟨⟨⟨⟨⟨Z290,Z3578,Z141,Z141⟩,⟨Z967,Z3988,Z141,Z141⟩,⟨(R Z4084 u107 107),Z1227,Z141,Z141⟩,Z541⟩,⟨⟨(R u101 (R u65 Z1703 65) 101),(R u37 Z1960 37),Z141,Z141⟩,⟨Z4050,Z3454,Z141,Z141⟩,⟨Z2329,Z647,Z141,Z141⟩,(R u36 Z1831 36)⟩,⟨⟨(R u42 Z475 42),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z141,Z141⟩,⟨Z3999,(R Z1390 u92 92),Z141,Z141⟩,⟨Z2794,Z4096,Z141,Z141⟩,Z1577⟩,⟨⟨Z544,Z3436,Z141,Z141⟩,⟨Z3904,(R u85 Z1493 85),Z141,Z141⟩,(R u21 Z1130 21),Z141⟩⟩,⟨⟨⟨Z3668,(R Z3979 u62 62),Z141,Z141⟩,⟨Z1220,Z2412,Z141,Z141⟩,⟨Z830,(R u85 Z1109 85),Z141,Z141⟩,(R Z2353 u62 62)⟩,⟨⟨Z455,(R u124 Z2691 124),Z141,Z141⟩,⟨(R u21 Z1079 21),Z1596,Z141,Z141⟩,⟨Z3902,Z4033,Z141,Z141⟩,Z3965⟩,⟨⟨Z1199,Z813,Z141,Z141⟩,⟨Z3708,Z1309,Z141,Z141⟩,⟨Z3512,Z502,Z141,Z141⟩,Z4056⟩,⟨⟨Z811,(R Z4167 u62 62),Z141,Z141⟩,⟨Z778,Z3445,Z141,Z141⟩,Z2880,Z141⟩⟩,⟨⟨⟨Z3273,Z565,Z141,Z141⟩,⟨Z3922,Z3961,Z141,Z141⟩,⟨Z3610,Z1592,Z141,Z141⟩,Z1905⟩,⟨⟨Z3616,Z331,Z141,Z141⟩,⟨(R (R Z1657 u92 92) u128 128),Z814,Z141,Z141⟩,⟨Z1580,Z613,Z141,Z141⟩,Z3920⟩,⟨⟨(R u36 Z2023 36),Z1712,Z141,Z141⟩,⟨Z3508,(R u85 Z1156 85),Z141,Z141⟩,⟨(R u85 (R u65 Z862 65) 85),(R u65 Z128 65),Z141,Z141⟩,Z780⟩,⟨⟨Z4075,Z3926,Z141,Z141⟩,⟨Z823,(R u51 Z2654 51),Z141,Z141⟩,(R u85 Z1490 85),Z141⟩⟩,⟨⟨⟨(R u42 (R Z2139 u41 41) 42),(R Z560 u107 107),Z141,Z141⟩,⟨Z496,(R u51 Z2601 51),Z141,Z141⟩,⟨Z3568,(R u85 Z1170 85),Z141,Z141⟩,(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨⟨Z175,Z2461,Z141,Z141⟩,⟨(R Z3232 u59 59),Z3828,Z141,Z141⟩,⟨Z3572,(R u85 Z1171 85),Z141,Z141⟩,Z645⟩,⟨⟨Z4021,(R u51 Z946 51),Z141,Z141⟩,⟨(R Z666 u69 69),Z3742,Z141,Z141⟩,⟨Z1222,Z793,Z141,Z141⟩,(R u101 Z2000 101)⟩,⟨Z3880,Z816,Z894,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u36 Z2029 36),(R u37 (R u1 Z1672 1) 37),Z141,Z141⟩,⟨Z3718,Z785,Z141,Z141⟩,⟨Z1021,Z1217,Z141,Z141⟩,(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨⟨Z3317,Z788,Z141,Z141⟩,⟨(R Z1036 u92 92),Z3975,Z141,Z141⟩,⟨Z3319,Z1193,Z141,Z141⟩,(R u21 Z1131 21)⟩,⟨⟨Z3760,Z3966,Z141,Z141⟩,⟨Z3901,Z3758,Z141,Z141⟩,⟨Z1983,Z3943,Z141,Z141⟩,(R (R u1 Z18 1) u5 5)⟩,⟨⟨Z3564,(R u51 Z1782 51),Z141,Z141⟩,⟨Z815,Z184,Z141,Z141⟩,(R u101 Z1895 101),Z141⟩⟩,⟨⟨⟨(R Z3938 u62 62),Z3707,Z141,Z141⟩,⟨Z1558,Z936,Z141,Z141⟩,⟨(R u121 Z1265 121),Z782,Z141,Z141⟩,(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨⟨Z3491,Z1197,Z141,Z141⟩,⟨(R Z3237 u59 59),Z4049,Z141,Z141⟩,⟨Z2382,Z3519,Z141,Z141⟩,Z2462⟩,⟨⟨Z2389,(R Z616 u92 92),Z141,Z141⟩,⟨(R u65 Z26 65),(R u36 Z1821 36),Z141,Z141⟩,⟨Z805,Z522,Z141,Z141⟩,(R u36 Z2666 36)⟩,⟨⟨Z588,Z1288,Z141,Z141⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 (R u85 Z2736 85) 101),Z141,Z141⟩,Z2394,Z141⟩⟩,⟨⟨⟨(R u37 Z1969 37),Z3618,Z141,Z141⟩,⟨(R u101 Z1894 101),(R Z1389 u92 92),Z141,Z141⟩,⟨Z3746,(R u121 Z1268 121),Z141,Z141⟩,Z3328⟩,⟨⟨Z3656,Z2889,Z141,Z141⟩,⟨Z618,Z790,Z141,Z141⟩,⟨Z897,(R Z4055 u107 107),Z141,Z141⟩,Z3759⟩,⟨⟨(R u121 Z3138 121),Z3446,Z141,Z141⟩,⟨(R Z4032 u62 62),Z2371,Z141,Z141⟩,⟨Z4137,(R u42 Z472 42),Z141,Z141⟩,Z2815⟩,⟨⟨(R Z3951 u107 107),Z2869,Z141,Z141⟩,⟨(R u65 Z437 65),(R u36 Z2016 36),Z141,Z141⟩,Z789,Z141⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4046,Z141,Z141⟩,⟨Z3577,Z2457,Z141,Z141⟩,⟨Z4101,(R u121 Z1277 121),Z141,Z141⟩,(R u101 (R Z1904 u69 69) 101)⟩,⟨⟨Z4028,(R (R u51 Z2616 51) u59 59),Z141,Z141⟩,⟨Z3981,(R u121 Z2941 121),Z141,Z141⟩,⟨Z4086,Z3716,Z141,Z141⟩,(R u36 Z1822 36)⟩,⟨⟨Z2885,Z2392,Z141,Z141⟩,⟨(R Z4063 u62 62),(R u21 Z1133 21),Z141,Z141⟩,⟨Z1310,Z1609,Z141,Z141⟩,(R u85 Z1105 85)⟩,⟨(R u57 Z1251 57),(R u57 Z1239 57),(R u37 (R u1 Z1678 1) 37),Z3982⟩⟩⟩,⟨⟨⟨⟨Z1182,Z1011,Z141,Z141⟩,⟨Z3437,Z1076,Z141,Z141⟩,⟨Z3786,Z3620,Z141,Z141⟩,(R u42 Z2227 42)⟩,⟨⟨Z3521,Z2898,Z141,Z141⟩,⟨(R u21 Z1081 21),Z3761,Z141,Z141⟩,⟨Z178,(R Z1391 u92 92),Z141,Z141⟩,Z87⟩,⟨⟨(R u101 Z2311 101),Z3449,Z141,Z141⟩,⟨Z3579,Z4020,Z141,Z141⟩,⟨(R Z3261 u128 128),(R Z1363 u59 59),Z141,Z141⟩,Z1591⟩,⟨⟨(R u37 Z1972 37),(R (R u65 Z34 65) u69 69),Z141,Z141⟩,⟨(R u65 Z434 65),Z4052,Z141,Z141⟩,Z3570,Z141⟩⟩,⟨⟨⟨Z2383,Z784,Z141,Z141⟩,⟨(R u57 Z2923 57),Z1563,Z141,Z141⟩,⟨Z1595,Z4161,Z141,Z141⟩,Z401⟩,⟨⟨Z3515,Z3666,Z141,Z141⟩,⟨Z2435,Z3936,Z141,Z141⟩,⟨Z2884,Z3789,Z141,Z141⟩,Z3957⟩,⟨⟨Z1586,(R u36 Z1834 36),Z141,Z141⟩,⟨Z4065,Z3829,Z141,Z141⟩,⟨(R u57 Z1242 57),Z533,Z141,Z141⟩,(R Z3262 u128 128)⟩,⟨⟨Z4034,(R u57 Z2927 57),Z141,Z141⟩,⟨(R Z2487 u128 128),(R Z564 u107 107),Z141,Z141⟩,(R Z3234 u59 59),Z141⟩⟩,⟨⟨⟨Z3900,(R u85 Z1159 85),Z141,Z141⟩,⟨(R u42 Z2330 42),Z3984,Z141,Z141⟩,⟨Z3835,(R Z2430 u107 107),Z141,Z141⟩,(R u36 Z2024 36)⟩,⟨⟨Z1585,(R (R (R Z1654 u92 92) u94 94) u128 128),Z141,Z141⟩,⟨(R u124 (R u121 Z3026 121) 124),Z3321,Z141,Z141⟩,⟨Z515,Z777,Z141,Z141⟩,(R u37 Z2278 37)⟩,⟨⟨(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z984 u115 115),Z141,Z141⟩,⟨(R Z4159 u62 62),Z3983,Z141,Z141⟩,⟨Z3680,Z2386,Z141,Z141⟩,Z3653⟩,⟨⟨Z941,Z1408,Z141,Z141⟩,⟨Z486,(R Z3236 u59 59),Z141,Z141⟩,Z519,Z141⟩⟩,⟨⟨⟨Z2011,(R (R Z4131 u62 62) u107 107),Z141,Z141⟩,⟨Z3719,(R Z643 u5 5),Z141,Z141⟩,⟨Z1397,Z604,Z141,Z141⟩,Z3563⟩,⟨⟨(R u42 Z479 42),(R Z723 u94 94),Z141,Z141⟩,⟨Z820,(R u51 Z943 51),Z141,Z141⟩,⟨Z3827,Z1553,Z141,Z141⟩,(R Z617 u92 92)⟩,⟨⟨(R Z670 u69 69),(R u42 Z478 42),Z141,Z141⟩,⟨(R u36 Z1770 36),(R Z985 u115 115),Z141,Z141⟩,⟨(R u37 Z1910 37),Z883,Z141,Z141⟩,Z2841⟩,⟨(R u21 Z1142 21),Z1512,(R u21 Z1449 21),(R u36 Z151 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2814,Z141,Z141⟩,⟨(R Z2486 u128 128),Z3946,Z141,Z141⟩,⟨(R u51 Z2604 51),(R Z4132 u107 107),Z141,Z141⟩,Z2358⟩,⟨⟨Z781,Z2458,Z141,Z141⟩,⟨Z2439,Z4051,Z141,Z141⟩,⟨(R u42 (R u36 Z2234 36) 42),(R Z3959 u62 62),Z141,Z141⟩,(R Z4024 u107 107)⟩,⟨⟨(R Z4128 u107 107),Z1603,Z141,Z141⟩,⟨Z4029,(R Z3998 u107 107),Z141,Z141⟩,⟨(R Z4129 u107 107),Z1358,Z141,Z141⟩,Z3447⟩,⟨⟨(R u121 Z3137 121),Z2428,Z141,Z141⟩,⟨Z3955,Z2418,Z141,Z141⟩,Z334,Z141⟩⟩,⟨⟨⟨Z809,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z141,Z141⟩,⟨Z2370,(R u37 (R Z1888 u5 5) 37),Z141,Z141⟩,⟨Z747,Z532,Z141,Z141⟩,Z1215⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z1659,Z141,Z141⟩,⟨Z757,Z1201,Z141,Z141⟩,⟨Z3721,(R Z2192 u41 41),Z141,Z141⟩,(R Z1366 u59 59)⟩,⟨⟨(R u37 (R u21 Z2710 21) 37),(R Z4069 u107 107),Z141,Z141⟩,⟨Z4154,(R u42 Z469 42),Z141,Z141⟩,⟨Z3439,Z609,Z141,Z141⟩,Z1216⟩,⟨⟨(R u42 Z2135 42),(R u21 Z1080 21),Z141,Z141⟩,⟨(R u42 (R Z2141 u41 41) 42),Z3945,Z141,Z141⟩,Z471,Z141⟩⟩,⟨⟨⟨Z3854,(R Z3258 u128 128),Z141,Z141⟩,⟨Z783,(R Z4100 u62 62),Z141,Z141⟩,⟨(R u51 Z1785 51),(R u1 Z38 1),Z141,Z141⟩,Z539⟩,⟨⟨Z3582,Z518,Z141,Z141⟩,⟨Z4015,(R u36 Z1842 36),Z141,Z141⟩,⟨(R Z3233 u59 59),(R u37 Z1971 37),Z141,Z141⟩,Z694⟩,⟨⟨(R (R (R Z3206 u94 94) u122 122) u128 128),Z2474,Z141,Z141⟩,⟨Z2806,Z819,Z141,Z141⟩,⟨Z589,(R u121 Z1274 121),Z141,Z141⟩,Z1282⟩,⟨⟨Z3654,Z3724,Z141,Z141⟩,⟨Z2886,Z807,Z141,Z141⟩,Z1396,Z141⟩⟩,⟨⟨⟨Z3940,Z1214,Z141,Z141⟩,⟨(R (R u51 Z2615 51) u59 59),Z2460,Z141,Z141⟩,⟨Z3722,(R u21 (R u1 Z849 1) 21),Z141,Z141⟩,(R u36 Z1830 36)⟩,⟨⟨Z1931,(R u36 Z2028 36),Z141,Z141⟩,⟨Z2399,(R u101 (R u85 Z2746 85) 101),Z141,Z141⟩,⟨(R u65 Z19 65),(R Z1524 u62 62),Z141,Z141⟩,(R Z4139 u62 62)⟩,⟨⟨Z2223,Z3833,Z141,Z141⟩,⟨(R u1 Z90 1),Z3832,Z141,Z141⟩,⟨Z2365,(R u51 Z2607 51),Z141,Z141⟩,Z591⟩,⟨Z1314,Z2882,(R Z1041 u92 92),Z754⟩⟩⟩⟩,Z141⟩
  have sharedFinal := (runProg_sound (st := (sShared, get4 sShared 0)) 6 217 (init4 sharedGood) ((init4 sharedGood) 0) pShared).1
  have defaultValid : Sat f (mkLits 64 69823216705567) := Z1569
  have B := readAllFits sharedFinal commonOk defaultValid
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h114 : occ 114
  · have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
    have u50 := (R u114 Z2541 114)
    have good : Claims4 f sPos := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),(B 3)⟩,⟨(B 5),(B 6),(B 7),(B 8)⟩,⟨(B 10),(B 11),(B 12),(B 14)⟩,⟨(B 15),(B 16),(B 257),(B 257)⟩⟩,⟨⟨(B 17),(B 18),(B 19),(B 20)⟩,⟨(B 21),(B 22),(B 23),(B 25)⟩,⟨(B 26),(B 27),(B 28),(B 29)⟩,⟨(B 30),(B 31),(B 257),(B 257)⟩⟩,⟨⟨(B 32),(B 33),(B 34),(B 35)⟩,⟨(B 36),(B 37),(B 38),(B 41)⟩,⟨(B 42),(B 43),(B 44),(B 45)⟩,⟨(B 46),(B 47),(B 257),(B 257)⟩⟩,⟨⟨(B 48),(B 49),(B 50),(B 51)⟩,⟨(B 52),(B 53),(B 54),(B 55)⟩,⟨(B 56),(B 57),(B 58),(B 59)⟩,(B 60)⟩⟩,⟨⟨⟨(B 61),(B 62),(B 63),(B 64)⟩,⟨(B 66),(B 67),(B 68),(B 69)⟩,⟨(B 70),(B 71),(B 73),(B 74)⟩,⟨(B 75),(B 76),(B 257),(B 257)⟩⟩,⟨⟨(B 77),(B 78),(B 80),(B 81)⟩,⟨(B 83),(B 84),(B 86),(B 87)⟩,⟨(B 89),(B 90),(B 91),(B 92)⟩,⟨(B 93),(B 94),(B 257),(B 257)⟩⟩,⟨⟨(B 95),(B 96),(B 97),(B 99)⟩,⟨(B 101),(B 102),(B 103),(B 105)⟩,⟨(B 106),(B 107),(B 109),(B 110)⟩,⟨(B 111),(B 112),(B 257),(B 257)⟩⟩,⟨⟨(B 113),(B 114),(B 115),(B 116)⟩,⟨(B 117),(B 118),(B 119),(B 120)⟩,⟨(B 121),(B 122),(B 123),(B 124)⟩,(B 125)⟩⟩,⟨⟨⟨(B 126),(B 127),(B 128),(B 129)⟩,⟨(B 130),(B 131),(B 132),(B 133)⟩,⟨(B 134),(B 135),(B 136),(B 137)⟩,⟨(B 138),(B 139),(B 257),(B 257)⟩⟩,⟨⟨(B 140),(B 141),(B 142),(B 144)⟩,⟨(B 145),(B 146),(B 147),(B 148)⟩,⟨(B 149),(B 151),(B 152),(B 153)⟩,⟨(B 154),(B 155),(B 257),(B 257)⟩⟩,⟨⟨(B 156),(B 158),(B 159),(B 160)⟩,⟨(B 161),(B 162),(B 163),(B 165)⟩,⟨(B 166),(B 167),(B 168),(B 169)⟩,⟨(B 170),(B 171),(B 257),(B 257)⟩⟩,⟨⟨(B 172),(B 173),(B 174),(B 175)⟩,⟨(B 176),(B 177),(B 178),(B 179)⟩,⟨(B 181),(B 183),(B 184),(B 185)⟩,(B 186)⟩⟩,⟨⟨⟨(B 187),(B 188),(B 189),(B 190)⟩,⟨(B 192),(B 193),(B 194),(B 195)⟩,⟨(B 197),(B 198),(B 199),(B 200)⟩,⟨(B 202),(B 203),(B 257),(B 257)⟩⟩,⟨⟨(B 204),(B 205),(B 206),(B 207)⟩,⟨(B 208),(B 209),(B 210),(B 211)⟩,⟨(B 212),(B 214),(B 215),(B 216)⟩,⟨(B 217),(B 218),(B 257),(B 257)⟩⟩,⟨⟨(B 219),(B 220),(B 221),(B 222)⟩,⟨(B 223),(B 224),(B 225),(B 226)⟩,⟨(B 228),(B 229),(B 230),(B 232)⟩,⟨(B 234),(B 235),(B 257),(B 257)⟩⟩,⟨⟨(B 236),(B 237),(B 240),(B 257)⟩,⟨(B 241),(B 242),(B 243),(B 257)⟩,⟨(B 244),(B 245),(B 247),(B 257)⟩,⟨(B 249),(B 250),(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 251),(B 252),(B 253),(B 255)⟩,⟨(B 256),(B 257),(B 258),(B 259)⟩,⟨(B 260),(B 261),(B 262),(B 263)⟩,⟨(B 265),(B 266),(B 257),(B 257)⟩⟩,⟨⟨(B 268),(B 269),(B 270),(B 271)⟩,⟨(B 272),(B 273),(B 274),(B 275)⟩,⟨(B 276),(B 277),(B 278),(B 279)⟩,⟨(B 280),(B 281),(B 257),(B 257)⟩⟩,⟨⟨(B 282),(B 283),(B 284),(B 285)⟩,⟨(B 286),(B 287),(B 288),(B 289)⟩,⟨(B 290),(B 291),(B 293),(B 294)⟩,⟨(B 295),(B 296),(B 257),(B 257)⟩⟩,⟨⟨(B 297),(B 298),(B 299),(B 300)⟩,⟨(B 301),(B 302),(B 304),(B 305)⟩,⟨(B 306),(B 307),(B 308),(B 309)⟩,(B 310)⟩⟩,⟨⟨⟨(B 311),(B 312),(B 313),(B 314)⟩,⟨(B 316),(B 317),(B 318),(B 319)⟩,⟨(B 320),(B 321),(B 322),(B 323)⟩,⟨(B 324),(B 327),(B 257),(B 257)⟩⟩,⟨⟨(B 328),(B 329),(B 330),(B 331)⟩,⟨(B 332),(B 333),(B 334),(B 336)⟩,⟨(B 337),(B 338),(B 339),(B 340)⟩,⟨(B 341),(B 342),(B 257),(B 257)⟩⟩,⟨⟨(B 343),(B 345),(B 346),(B 347)⟩,⟨(B 348),(B 349),(B 350),(B 351)⟩,⟨(B 353),(B 355),(B 356),(B 357)⟩,⟨(B 358),(B 359),(B 257),(B 257)⟩⟩,⟨⟨(B 360),(B 361),(B 362),(B 363)⟩,⟨(B 364),(B 367),(B 368),(B 369)⟩,⟨(B 370),(B 371),(B 372),(B 373)⟩,(B 375)⟩⟩,⟨⟨⟨(B 376),(B 377),(B 378),(B 379)⟩,⟨(B 380),(B 381),(B 382),(B 383)⟩,⟨(B 384),(B 386),(B 387),(B 388)⟩,⟨(B 390),(B 391),(B 257),(B 257)⟩⟩,⟨⟨(B 392),(B 393),(B 394),(B 395)⟩,⟨(B 396),(B 397),(B 398),(B 399)⟩,⟨(B 400),(B 401),(B 402),(B 403)⟩,⟨(B 404),(B 405),(B 257),(B 257)⟩⟩,⟨⟨(B 406),(B 407),(B 408),(B 409)⟩,⟨(B 410),(B 411),(B 412),(B 413)⟩,⟨(B 414),(B 415),(B 417),(B 418)⟩,⟨(B 419),(B 420),(B 257),(B 257)⟩⟩,⟨⟨(B 421),(B 422),(B 423),(B 424)⟩,⟨(B 425),(B 426),(B 427),(B 428)⟩,⟨(B 429),(B 430),(B 431),(B 434)⟩,(B 435)⟩⟩,⟨⟨⟨(B 436),(B 437),(B 438),(B 439)⟩,⟨(B 440),(B 441),(B 442),(B 443)⟩,⟨(B 444),(B 445),(B 446),(B 447)⟩,⟨(B 448),(B 449),(B 257),(B 257)⟩⟩,⟨⟨(B 450),(B 451),(B 452),(B 454)⟩,⟨(B 455),(B 456),(B 457),(B 458)⟩,⟨(B 459),(B 460),(B 461),(B 462)⟩,⟨(B 464),(B 466),(B 257),(B 257)⟩⟩,⟨⟨(B 467),(B 468),(B 469),(B 471)⟩,⟨(B 472),(B 473),(B 474),(B 475)⟩,⟨(B 476),(B 478),(B 479),(B 481)⟩,⟨(B 482),(B 483),(B 257),(B 257)⟩⟩,⟨⟨(B 485),(B 486),(B 487),(B 257)⟩,⟨(B 488),(B 489),(B 490),(B 257)⟩,⟨(B 492),(B 493),(B 494),(B 257)⟩,⟨(B 495),(B 496),(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 497),(B 498),(B 499),(B 500)⟩,⟨(B 502),(B 503),(B 504),(B 505)⟩,⟨(B 507),(B 508),(B 509),(B 510)⟩,⟨(B 511),(B 512),(B 257),(B 257)⟩⟩,⟨⟨(B 513),(B 514),(B 515),(B 516)⟩,⟨(B 517),(B 518),(B 520),(B 521)⟩,⟨(B 523),(B 524),(B 525),(B 527)⟩,⟨(B 528),(B 529),(B 257),(B 257)⟩⟩,⟨⟨(B 530),(B 531),(B 532),(B 533)⟩,⟨(B 534),(B 535),(B 536),(B 538)⟩,⟨(B 539),(B 540),(B 541),(B 542)⟩,⟨(B 543),(B 545),(B 257),(B 257)⟩⟩,⟨⟨(B 546),(B 548),(B 549),(B 550)⟩,⟨(B 551),(B 552),(B 554),(B 555)⟩,⟨(B 556),(B 557),(B 558),(B 559)⟩,(B 560)⟩⟩,⟨⟨⟨(B 561),(B 562),(B 563),(B 565)⟩,⟨(B 566),(B 567),(B 568),(B 569)⟩,⟨(B 570),(B 571),(B 572),(B 574)⟩,⟨(B 575),(B 576),(B 257),(B 257)⟩⟩,⟨⟨(B 577),(B 578),(B 579),(B 580)⟩,⟨(B 583),(B 584),(B 585),(B 586)⟩,⟨(B 587),(B 588),(B 589),(B 590)⟩,⟨(B 591),(B 592),(B 257),(B 257)⟩⟩,⟨⟨(B 593),(B 594),(B 595),(B 596)⟩,⟨(B 597),(B 599),(B 600),(B 601)⟩,⟨(B 602),(B 603),(B 605),(B 606)⟩,⟨(B 607),(B 608),(B 257),(B 257)⟩⟩,⟨⟨(B 609),(B 610),(B 611),(B 612)⟩,⟨(B 613),(B 614),(B 615),(B 616)⟩,⟨(B 617),(B 618),(B 620),(B 622)⟩,(B 623)⟩⟩,⟨⟨⟨(B 624),(B 625),(B 626),(B 628)⟩,⟨(B 629),(B 630),(B 631),(B 632)⟩,⟨(B 633),(B 634),(B 635),(B 636)⟩,⟨(B 637),(B 638),(B 257),(B 257)⟩⟩,⟨⟨(B 639),(B 640),(B 641),(B 642)⟩,⟨(B 643),(B 644),(B 646),(B 647)⟩,⟨(B 648),(B 649),(B 650),(B 651)⟩,⟨(B 652),(B 654),(B 257),(B 257)⟩⟩,⟨⟨(B 655),(B 657),(B 658),(B 659)⟩,⟨(B 660),(B 661),(B 662),(B 663)⟩,⟨(B 664),(B 665),(B 666),(B 667)⟩,⟨(B 669),(B 670),(B 257),(B 257)⟩⟩,⟨⟨(B 673),(B 674),(B 675),(B 676)⟩,⟨(B 677),(B 678),(B 679),(B 680)⟩,⟨(B 681),(B 682),(B 683),(B 684)⟩,(B 685)⟩⟩,⟨⟨⟨(B 686),(B 687),(B 688),(B 689)⟩,⟨(B 690),(B 691),(B 693),(B 694)⟩,⟨(B 696),(B 697),(B 698),(B 699)⟩,⟨(B 700),(B 701),(B 257),(B 257)⟩⟩,⟨⟨(B 702),(B 703),(B 705),(B 706)⟩,⟨(B 707),(B 708),(B 709),(B 710)⟩,⟨(B 711),(B 712),(B 713),(B 714)⟩,⟨(B 715),(B 717),(B 257),(B 257)⟩⟩,⟨⟨(B 718),(B 719),(B 722),(B 723)⟩,⟨(B 724),(B 725),(B 726),(B 727)⟩,⟨(B 729),(B 730),(B 731),(B 732)⟩,⟨(B 733),(B 734),(B 257),(B 257)⟩⟩,⟨⟨(B 735),(B 736),(B 738),(B 257)⟩,⟨(B 739),(B 742),(B 743),(B 257)⟩,⟨(B 744),(B 746),(B 749),(B 257)⟩,⟨(B 750),(B 753),(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 754),(B 755),(B 756),(B 757)⟩,⟨(B 758),(B 759),(B 760),(B 761)⟩,⟨(B 762),(B 763),(B 764),(B 765)⟩,⟨(B 766),(B 767),(B 257),(B 257)⟩⟩,⟨⟨(B 768),(B 769),(B 770),(B 771)⟩,⟨(B 774),(B 775),(B 776),(B 777)⟩,⟨(B 779),(B 780),(B 781),(B 782)⟩,⟨(B 783),(B 784),(B 257),(B 257)⟩⟩,⟨⟨(B 785),(B 786),(B 788),(B 789)⟩,⟨(B 790),(B 791),(B 792),(B 793)⟩,⟨(B 794),(B 796),(B 797),(B 798)⟩,⟨(B 799),(B 801),(B 257),(B 257)⟩⟩,⟨⟨(B 803),(B 804),(B 805),(B 806)⟩,⟨(B 807),(B 808),(B 809),(B 810)⟩,⟨(B 811),(B 812),(B 813),(B 814)⟩,(B 815)⟩⟩,⟨⟨⟨(B 816),(B 817),(B 818),(B 819)⟩,⟨(B 820),(B 822),(B 823),(B 824)⟩,⟨(B 825),(B 826),(B 827),(B 828)⟩,⟨(B 830),(B 831),(B 257),(B 257)⟩⟩,⟨⟨(B 832),(B 833),(B 834),(B 835)⟩,⟨(B 836),(B 837),(B 838),(B 839)⟩,⟨(B 841),(B 842),(B 843),(B 844)⟩,⟨(B 845),(B 846),(B 257),(B 257)⟩⟩,⟨⟨(B 847),(B 848),(B 850),(B 852)⟩,⟨(B 853),(B 854),(B 855),(B 856)⟩,⟨(B 857),(B 858),(B 859),(B 860)⟩,⟨(B 861),(B 862),(B 257),(B 257)⟩⟩,⟨⟨(B 863),(B 864),(B 865),(B 866)⟩,⟨(B 867),(B 868),(B 869),(B 870)⟩,⟨(B 871),(B 872),(B 873),(B 874)⟩,(B 875)⟩⟩,⟨⟨⟨(B 876),(B 878),(B 879),(B 880)⟩,⟨(B 881),(B 882),(B 883),(B 884)⟩,⟨(B 885),(B 886),(B 887),(B 888)⟩,⟨(B 889),(B 890),(B 257),(B 257)⟩⟩,⟨⟨(B 891),(B 892),(B 893),(B 894)⟩,⟨(B 895),(B 896),(B 897),(B 898)⟩,⟨(B 899),(B 900),(B 901),(B 902)⟩,⟨(B 903),(B 904),(B 257),(B 257)⟩⟩,⟨⟨(B 905),(B 906),(B 907),(B 908)⟩,⟨(B 909),(B 910),(B 911),(B 912)⟩,⟨(B 913),(B 914),(B 915),(B 916)⟩,⟨(B 917),(B 918),(B 257),(B 257)⟩⟩,⟨⟨(B 919),(B 920),(B 921),(B 922)⟩,⟨(B 923),(B 925),(B 926),(B 927)⟩,⟨(B 928),(B 929),(B 930),(B 932)⟩,(B 933)⟩⟩,⟨⟨⟨(B 934),(B 935),(B 936),(B 937)⟩,⟨(B 939),(B 940),(B 941),(B 942)⟩,⟨(B 943),(B 945),(B 946),(B 947)⟩,(B 948)⟩,⟨⟨(B 949),(B 950),(B 951),(B 952)⟩,⟨(B 954),(B 955),(B 956),(B 957)⟩,⟨(B 958),(B 961),(B 962),(B 964)⟩,(B 965)⟩,⟨⟨(B 966),(B 967),(B 968),(B 971)⟩,⟨(B 972),(B 973),(B 975),(B 976)⟩,⟨(B 977),(B 979),(B 980),(B 981)⟩,(B 982)⟩,⟨⟨(B 983),(B 984),(B 985),(B 986)⟩,⟨(B 987),(B 988),(B 989),(B 990)⟩,⟨(B 991),(B 992),(B 993),(B 994)⟩,(B 995)⟩⟩⟩⟩,(B 257),⟨⟨⟨⟨⟨(B 996),(B 997),(B 998),(B 999)⟩,⟨(B 1001),(B 1003),(B 1004),(B 1005)⟩,⟨(B 1006),(B 1007),(B 1008),(B 1009)⟩,⟨(B 1010),(B 1011),(B 257),(B 257)⟩⟩,⟨⟨(B 1012),(B 1013),(B 1014),(B 1015)⟩,⟨(B 1016),Z4164,(R u21 (R u1 Z836 1) 21),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1384,(R u121 Z2937 121),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u21 Z1145 21)⟩,⟨(R u65 Z450 65),Z1012,(B 257),(B 257)⟩⟩,⟨⟨(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z181,Z804,Z1554⟩,⟨Z3939,Z3652,Z3985,(R Z4077 u62 62)⟩,⟨(R Z614 u92 92),Z4160,(R u114 Z927 114),(R Z1040 u92 92)⟩,⟨(R u114 Z922 114),Z3816,(B 257),(B 257)⟩⟩,⟨⟨Z3934,Z1582,Z3923,(R u57 Z1245 57)⟩,⟨Z1599,(R u57 Z2915 57),Z155,Z473⟩,⟨Z701,Z516,Z141,(R (R u51 Z2620 51) u59 59)⟩,(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨⟨Z671,Z2451,Z979,Z3882⟩,⟨(R u101 Z1987 101),(R u42 (R u36 Z1727 36) 42),(R u36 Z2030 36),Z1235⟩,⟨Z1574,(R u1 Z11 1),(R u65 Z116 65),Z3505⟩,⟨Z3614,Z1202,(B 257),(B 257)⟩⟩,⟨⟨Z797,(R u51 Z956 51),Z1228,Z590⟩,⟨(R u114 Z2797 114),(R u37 Z1962 37),Z1571,Z749⟩,⟨(R u121 Z3132 121),(R (R Z2778 u50 50) u62 62),(R u65 Z31 65),Z796⟩,⟨Z4044,(R Z1365 u59 59),(B 257),(B 257)⟩⟩,⟨⟨Z1191,Z812,Z1402,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128)⟩,⟨(R u121 Z3038 121),(R Z3259 u128 128),Z3885,(R u51 Z954 51)⟩,⟨Z2395,Z3574,Z810,(R u51 Z2813 51)⟩,⟨(R u57 Z2916 57),(R u65 Z66 65),(B 257),(B 257)⟩⟩,⟨⟨(R u57 Z3118 57),Z2375,Z4035,Z600⟩,⟨Z4006,Z3897,Z1628,Z2859⟩,⟨Z3331,(R u42 (R Z2138 u41 41) 42),Z4092,(R u65 Z64 65)⟩,Z619⟩⟩,⟨⟨⟨Z3931,(R u101 Z1934 101),Z1302,(R u85 Z1166 85)⟩,⟨(R u36 Z159 36),(R u121 Z1271 121),(R Z4163 u62 62),Z775⟩,⟨Z3211,Z704,Z3989,(R Z4040 u107 107)⟩,⟨Z4041,(R (R Z2193 u41 41) u59 59),(B 257),(B 257)⟩⟩,⟨⟨(R Z3971 u107 107),Z4074,(R u36 Z1843 36),Z1341⟩,⟨(R u36 Z2228 36),Z801,(R (R (R Z2271 u100 100) u106 106) u107 107),(R Z3916 u62 62)⟩,⟨Z3220,(R u42 Z2236 42),(R u51 (R u36 Z2653 36) 51),Z994⟩,⟨Z3964,(R u65 Z22 65),(B 257),(B 257)⟩⟩,⟨⟨Z1629,Z3927,(R Z4014 u62 62),(R u85 (R u65 Z873 65) 85)⟩,⟨Z3272,Z488,Z3784,Z794⟩,⟨Z3569,Z989,Z3318,(R u85 Z1106 85)⟩,⟨Z2031,(R u37 (R u21 Z2720 21) 37),(B 257),(B 257)⟩⟩,⟨⟨Z3333,(R (R u51 Z2619 51) u59 59),Z3883,Z1572⟩,⟨Z1584,(R Z4124 u107 107),Z3105,Z4095⟩,⟨Z2046,Z595,(R u114 Z924 114),Z1501⟩,Z3881⟩⟩,⟨⟨⟨(R u101 Z1936 101),(R Z2484 u128 128),Z3967,(R Z298 u69 69)⟩,⟨Z1589,Z1400,(R u65 Z449 65),Z4059⟩,⟨Z787,(R u36 Z1774 36),(R Z190 u100 100),(R u65 Z69 65)⟩,⟨(R u36 Z157 36),(R u36 Z2232 36),(B 257),(B 257)⟩⟩,⟨⟨Z3335,(R u57 Z3117 57),(R (R Z3205 u122 122) u128 128),Z2753⟩,⟨Z543,Z3274,Z149,Z772⟩,⟨(R (R Z1656 u94 94) u128 128),Z4045,Z4064,Z3749⟩,⟨Z379,Z459,(B 257),(B 257)⟩⟩,⟨⟨Z1631,(R u51 Z2811 51),(R Z2907 u128 128),Z4025⟩,⟨Z528,Z3410,(R u124 (R u121 Z3029 121) 124),(R u85 Z1487 85)⟩,⟨Z3715,Z3617,(R Z2485 u128 128),Z3432⟩,⟨(R Z3908 u107 107),Z795,(B 257),(B 257)⟩⟩,⟨⟨(R u57 (R u42 Z2956 42) 57),(R u37 (R u21 Z2719 21) 37),Z1013,(B 257)⟩,⟨(R u51 (R u36 Z2657 36) 51),Z806,(R u121 Z2938 121),(B 257)⟩,⟨Z776,(R u1 Z16 1),Z687,(B 257)⟩,⟨(R u42 Z2340 42),Z404,(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨Z300,Z2390,Z3941,(R u36 Z156 36)⟩,⟨(R Z4048 u62 62),Z2769,(R u51 (R u36 Z1773 36) 51),Z2387⟩,⟨(R (R Z2112 u106 106) u107 107),Z4140,Z3791,(R u124 Z2268 124)⟩,⟨(R Z4158 u62 62),Z497,(B 257),(B 257)⟩⟩,⟨⟨Z992,Z2401,Z2388,Z4135⟩,⟨(R u114 Z2580 114),Z1583,(R u42 Z2224 42),Z3924⟩,⟨(R u57 Z2925 57),Z1514,Z4078,(R u36 Z160 36)⟩,⟨(R u101 Z1998 101),Z1189,(B 257),(B 257)⟩⟩,⟨⟨Z1957,Z1560,(R u51 Z2824 51),Z3826⟩,⟨Z4102,(R u1 Z102 1),(R (R Z1760 u100 100) u106 106),(R (R Z2191 u41 41) u59 59)⟩,⟨(R u124 (R u114 Z2688 114) 124),Z173,Z3935,Z579⟩,⟨(R u101 Z2304 101),(R Z615 u92 92),(B 257),(B 257)⟩⟩,⟨⟨(R u36 Z1844 36),Z1395,(R u42 (R u36 Z2225 36) 42),(R u42 Z2342 42)⟩,⟨Z1231,Z344,Z2466,Z2417⟩,⟨Z1393,Z678,Z970,Z3660⟩,(R u42 (R Z2140 u41 41) 42)⟩⟩,⟨⟨⟨Z4019,Z4073,Z1557,(R Z3260 u128 128)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z1003,Z2647,Z465⟩,⟨(R (R u114 Z2593 114) u122 122),Z1200,Z1598,(R u37 Z1907 37)⟩,⟨Z3977,Z567,(B 257),(B 257)⟩⟩,⟨⟨Z3712,Z512,Z3919,Z3284⟩,⟨(R u42 Z463 42),Z774,(R u36 Z161 36),(R u21 (R u1 Z847 1) 21)⟩,⟨(R Z2377 u106 106),Z4000,Z3787,Z499⟩,⟨(R u101 Z1891 101),(R Z4099 u62 62),(B 257),(B 257)⟩⟩,⟨⟨Z1620,(R u114 Z929 114),Z3914,(R u51 Z945 51)⟩,⟨Z546,Z3909,Z2025,(R Z1364 u59 59)⟩,⟨Z172,(R Z612 u92 92),Z983,(R Z2910 u128 128)⟩,⟨(R u21 Z1077 21),(R Z4013 u62 62),(B 257),(B 257)⟩⟩,⟨⟨(R Z1367 u59 59),Z335,(R u65 Z21 65),(R u37 Z1961 37)⟩,⟨(R Z3930 u107 107),Z1015,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u85 Z1103 85)⟩,⟨Z2881,Z808,Z1225,Z3986⟩,Z3433⟩⟩,⟨⟨⟨Z531,Z1411,Z1587,Z3764⟩,⟨Z284,Z821,(R u121 Z2935 121),(R u85 Z1157 85)⟩,⟨(R u36 Z2241 36),Z2019,Z3615,Z3231⟩,⟨(R u65 Z70 65),(R Z669 u69 69),(B 257),(B 257)⟩⟩,⟨⟨Z3895,Z587,(R (R u51 Z2618 51) u59 59),Z3430⟩,⟨(R Z4127 u107 107),Z4018,(R u114 Z2790 114),(R u85 (R u65 Z868 65) 85)⟩,⟨Z715,Z2057,Z822,Z3918⟩,⟨Z403,Z1226,(B 257),(B 257)⟩⟩,⟨⟨Z534,Z4010,Z4017,Z1606⟩,⟨(R u101 Z1939 101),Z570,Z1559,Z4085⟩,⟨(R Z297 u69 69),(R Z507 u106 106),(R u42 Z2336 42),Z1630⟩,⟨(R u37 Z1908 37),(R (R (R Z3210 u94 94) u122 122) u128 128),(B 257),(B 257)⟩⟩,⟨⟨Z648,Z1511,Z3898,Z968⟩,⟨(R (R Z1338 u92 92) u122 122),Z4066,Z288,(R u42 Z474 42)⟩,⟨Z2052,Z4030,Z1958,Z1129⟩,(R (R u114 Z2591 114) u122 122)⟩⟩,⟨⟨⟨Z4036,(R u1 Z91 1),Z3598,(R u36 Z2017 36)⟩,⟨Z4016,Z3884,Z3509,(R u101 (R u85 Z2745 85) 101)⟩,⟨Z2188,Z1311,(R u65 Z25 65),Z1503⟩,⟨Z1627,Z2369,(B 257),(B 257)⟩⟩,⟨⟨(R u85 (R Z1075 u69 69) 85),Z2424,(R (R u114 Z2592 114) u122 122),Z3925⟩,⟨(R u85 Z1167 85),(R u65 Z63 65),(R (R Z2194 u41 41) u59 59),(R Z4083 u107 107)⟩,⟨Z1406,Z2468,(R u36 Z1837 36),(R u51 (R u36 Z1775 36) 51)⟩,⟨Z4037,Z3980,(B 257),(B 257)⟩⟩,⟨⟨Z3942,Z3952,(R u57 Z2918 57),Z1014⟩,⟨(R u42 (R u36 Z1723 36) 42),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u85 Z1060 85),(R u51 Z2823 51)⟩,⟨Z3991,(R u1 Z10 1),Z2456,Z1566⟩,⟨Z748,(R Z3997 u107 107),(B 257),(B 257)⟩⟩,⟨⟨Z1195,Z2385,Z1312,(B 257)⟩,⟨Z3987,Z3921,Z1597,(B 257)⟩,⟨(R u65 Z117 65),(R u85 Z1168 85),(R u101 Z1940 101),(B 257)⟩,⟨(R u114 Z2686 114),Z4061,(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(R u36 Z1839 36),Z3886,Z2276,(R u121 Z2943 121)⟩,⟨Z3960,Z1399,(R (R u114 Z2588 114) u122 122),Z3963⟩,⟨Z3612,(R (R u114 Z2589 114) u122 122),(R (R u121 Z2945 121) u122 122),Z3972⟩,⟨Z3763,Z3947,(B 257),(B 257)⟩⟩,⟨⟨Z3578,(R u1 Z7 1),Z3988,Z1227⟩,⟨Z541,(R u37 Z1960 37),Z4050,(R u37 Z1915 37)⟩,⟨Z2329,Z3917,Z647,Z3227⟩,⟨(R u36 Z1831 36),(R u42 Z475 42),(B 257),(B 257)⟩⟩,⟨⟨(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z3999,(R Z1390 u92 92),Z2488⟩,⟨Z544,Z3436,Z3904,Z773⟩,⟨(R u85 Z1493 85),Z3488,(R Z3979 u62 62),Z1220⟩,⟨Z2412,Z830,(B 257),(B 257)⟩⟩,⟨⟨(R u85 Z1109 85),(R Z2353 u62 62),(R u124 Z2691 124),Z1596⟩,⟨Z3902,Z4033,Z3965,Z1199⟩,⟨Z813,Z3708,Z3512,Z502⟩,Z4056⟩⟩,⟨⟨⟨Z811,(R Z4167 u62 62),Z778,Z2880⟩,⟨Z3273,Z817,Z565,(R u42 (R u36 Z2238 36) 42)⟩,⟨Z3922,Z3961,Z1592,Z3616⟩,⟨Z2852,(R (R Z1657 u92 92) u128 128),(B 257),(B 257)⟩⟩,⟨⟨Z814,Z1580,Z613,Z1342⟩,⟨Z997,Z3920,(R u36 Z2023 36),Z1712⟩,⟨Z3508,(R u85 Z1156 85),(R u1 Z15 1),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u65 Z128 65),Z780,(B 257),(B 257)⟩⟩,⟨⟨Z4075,Z3926,Z823,(R u36 Z1840 36)⟩,⟨(R u51 Z2654 51),(R u85 Z1490 85),(R u42 (R Z2139 u41 41) 42),(R Z560 u107 107)⟩,⟨Z4060,(R u65 Z71 65),Z496,Z818⟩,⟨Z3568,(R u85 Z1170 85),(B 257),(B 257)⟩⟩,⟨⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z175,Z2461,(R Z3232 u59 59)⟩,⟨Z4155,(R u101 Z1901 101),Z2883,(R u51 Z946 51)⟩,⟨(R Z666 u69 69),Z1222,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z793⟩,(R u101 Z2000 101)⟩⟩,⟨⟨⟨Z3880,Z816,Z894,(R u65 Z68 65)⟩,⟨Z521,Z4070,(R u36 Z2029 36),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z3718,(R u21 Z1143 21),(R (R (R Z1340 u92 92) u94 94) u122 122),Z3317⟩,⟨(R Z429 u41 41),(R Z1036 u92 92),(B 257),(B 257)⟩⟩,⟨⟨Z3975,(R u36 Z1819 36),Z1193,(R u21 Z1131 21)⟩,⟨Z3966,Z3901,Z3758,Z3943⟩,⟨Z4094,(R (R u1 Z18 1) u5 5),Z3263,Z566⟩,⟨Z815,Z184,(B 257),(B 257)⟩⟩,⟨⟨Z4091,(R u101 Z1895 101),(R Z3938 u62 62),Z3707⟩,⟨Z1558,(R u124 (R u114 Z2684 114) 124),Z936,(R u121 Z1265 121)⟩,⟨Z782,(R Z2906 u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128),Z1197⟩,⟨(R Z3237 u59 59),Z1313,(B 257),(B 257)⟩⟩,⟨⟨Z4049,(R u51 Z2812 51),Z2382,Z1305⟩,⟨Z2462,(R u65 Z447 65),Z2389,(R Z616 u92 92)⟩,⟨(R u36 Z1821 36),Z805,Z522,(R u36 Z2666 36)⟩,Z991⟩⟩,⟨⟨⟨(R u1 Z43 1),Z550,Z588,Z1288⟩,⟨Z3872,Z2394,(R u114 Z2571 114),(R (R Z3209 u94 94) u122 122)⟩,⟨Z3618,Z2472,(R Z1389 u92 92),(R u1 Z408 1)⟩,⟨Z555,(R u121 Z1268 121),(B 257),(B 257)⟩⟩,⟨⟨Z3613,Z618,Z790,Z897⟩,⟨(R Z4055 u107 107),Z3759,(R u121 Z3138 121),Z3446⟩,⟨(R Z4032 u62 62),Z2371,Z4137,Z3792⟩,⟨(R u42 Z472 42),(R Z3951 u107 107),(B 257),(B 257)⟩⟩,⟨⟨(R Z2060 u100 100),Z3831,Z2869,(R u65 Z437 65)⟩,⟨(R u65 Z115 65),(R u36 Z2016 36),Z789,(R u1 Z99 1)⟩,⟨Z4046,Z3577,Z2457,Z4101⟩,⟨(R Z906 u50 50),(R u121 Z1277 121),(B 257),(B 257)⟩⟩,⟨⟨(R u101 (R Z1904 u69 69) 101),Z4028,(R (R u51 Z2616 51) u59 59),(B 257)⟩,⟨Z3981,(R u121 Z2941 121),Z3716,(B 257)⟩,⟨Z2885,Z2392,(R Z4063 u62 62),(B 257)⟩,⟨(R u21 Z1133 21),Z1310,(B 257),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z1609,(R u85 Z1105 85),(R u121 Z2936 121)⟩,⟨(R u57 Z1239 57),(R u37 (R u1 Z1678 1) 37),Z3982,Z1182⟩,⟨Z1011,Z2400,Z2359,Z3786⟩,⟨Z3339,(R u42 Z2227 42),(B 257),(B 257)⟩⟩,⟨⟨Z3521,(R u21 Z1081 21),Z3761,Z178⟩,⟨(R Z1391 u92 92),Z87,Z598,Z4020⟩,⟨(R Z1363 u59 59),Z1349,Z1591,(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z434 65),Z2383,(B 257),(B 257)⟩⟩,⟨⟨Z784,(R u57 Z2923 57),Z1563,(R Z296 u69 69)⟩,⟨Z1595,Z1007,Z401,Z333⟩,⟨(R u114 Z2568 114),Z2435,Z3817,Z3936⟩,⟨Z2884,Z3789,(B 257),(B 257)⟩⟩,⟨⟨(R u51 Z2598 51),Z3957,Z1632,(R u21 Z1053 21)⟩,⟨(R u85 Z1484 85),Z1586,Z786,Z524⟩,⟨(R u36 Z1834 36),Z4065,(R u114 Z925 114),Z3829⟩,(R u57 Z1242 57)⟩⟩,⟨⟨⟨Z533,(R Z3262 u128 128),Z4034,(R u57 Z2927 57)⟩,⟨(R Z2487 u128 128),(R Z3234 u59 59),Z3900,(R u85 Z1159 85)⟩,⟨(R u42 Z2330 42),Z3984,(R u1 Z45 1),Z1585⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R Z1654 u92 92) u94 94) u128 128),(B 257),(B 257)⟩⟩,⟨⟨(R u124 (R u121 Z3026 121) 124),Z3321,Z515,Z777⟩,⟨(R u37 Z2278 37),(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z4159 u62 62),Z3983⟩,⟨Z3903,Z792,Z3653,Z941⟩,⟨Z1408,Z486,(B 257),(B 257)⟩⟩,⟨⟨(R Z3236 u59 59),Z519,Z2011,(R (R Z4131 u62 62) u107 107)⟩,⟨Z3719,(R u42 Z477 42),Z1397,Z604⟩,⟨Z3563,(R u42 Z479 42),(R Z723 u94 94),Z820⟩,⟨(R u51 Z943 51),Z3827,(B 257),(B 257)⟩⟩,⟨⟨Z1553,(R Z670 u69 69),(R u42 Z478 42),Z1613⟩,⟨(R u36 Z1770 36),(R Z985 u115 115),(R u37 Z1910 37),(R Z908 u50 50)⟩,⟨Z883,Z4007,Z4009,Z1512⟩,(R u21 Z1449 21)⟩⟩,⟨⟨⟨(R u36 Z151 36),(R u65 Z27 65),Z2814,(R u1 Z92 1)⟩,⟨(R Z2486 u128 128),Z3946,(R Z4132 u107 107),Z2358⟩,⟨Z781,Z2458,Z2439,Z4051⟩,⟨(R u42 (R u36 Z2234 36) 42),(R Z3959 u62 62),(B 257),(B 257)⟩⟩,⟨⟨Z1346,(R Z4024 u107 107),Z4029,Z158⟩,⟨(R Z3998 u107 107),(R Z4129 u107 107),Z1358,Z1608⟩,⟨(R Z1039 u92 92),(R u121 Z3137 121),Z2428,Z3471⟩,⟨Z2418,(R u36 Z1725 36),(B 257),(B 257)⟩⟩,⟨⟨Z334,Z809,Z2370,Z3514⟩,⟨Z747,Z532,Z1215,(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z2911 u128 128),Z1201,Z3721,(R u21 Z1083 21)⟩,⟨(R Z2192 u41 41),(R Z1366 u59 59),(B 257),(B 257)⟩⟩,⟨⟨(R u37 (R u21 Z2710 21) 37),(R Z4069 u107 107),Z3745,Z4154⟩,⟨(R u42 Z469 42),Z1216,(R u42 Z2135 42),Z1405⟩,⟨(R u124 Z3086 124),(R u21 Z1080 21),(R u42 (R Z2141 u41 41) 42),Z3945⟩,(R Z3129 u62 62)⟩⟩,⟨⟨⟨(R u85 Z1488 85),Z3854,(R Z3258 u128 128),Z783⟩,⟨Z539,Z518,Z4015,Z3495⟩,⟨(R u36 Z1842 36),(R Z3233 u59 59),(R u101 Z1932 101),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,Z2474⟩,⟨⟨Z2806,Z476,Z819,Z589⟩,⟨(R u121 Z1274 121),(R u121 Z2939 121),(R Z191 u100 100),Z1562⟩,⟨(R u21 Z1141 21),Z530,Z3724,Z2886⟩,Z807⟩,⟨⟨Z1396,Z378,(R u114 Z2796 114),(R (R u51 Z2615 51) u59 59)⟩,⟨Z3540,Z2460,Z3722,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u36 Z1830 36),(R u36 Z2028 36),Z1154,Z2399⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z19 65),(R Z4139 u62 62),Z2223,Z3832⟩,⟨Z2365,(R u51 Z2607 51),Z591,Z3397⟩,⟨(R u101 Z1937 101),Z3427,(R u65 Z65 65),Z2882⟩,(R Z1041 u92 92)⟩⟩⟩⟩,(B 257)⟩
    exact refute (finish_target 6 217 (init4 good) pPos okPos)
  · have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f sNeg := ⟨⟨⟨⟨⟨⟨(B 0),(B 1),(B 2),(B 3)⟩,⟨(B 4),(B 5),(B 6),(B 7)⟩,⟨(B 8),(B 9),(B 10),(B 11)⟩,⟨(B 12),(B 13),(B 14),(B 257)⟩⟩,⟨⟨(B 15),(B 18),(B 19),(B 20)⟩,⟨(B 21),(B 22),(B 23),(B 24)⟩,⟨(B 25),(B 26),(B 27),(B 28)⟩,⟨(B 29),(B 30),(B 31),(B 257)⟩⟩,⟨⟨(B 32),(B 33),(B 34),(B 35)⟩,⟨(B 36),(B 37),(B 38),(B 39)⟩,⟨(B 40),(B 41),(B 42),(B 43)⟩,⟨(B 45),(B 46),(B 47),(B 257)⟩⟩,⟨⟨(B 48),(B 49),(B 50),(B 257)⟩,⟨(B 51),(B 52),(B 53),(B 257)⟩,⟨(B 56),(B 57),(B 58),(B 257)⟩,⟨(B 59),(B 60),(B 61),(B 257)⟩⟩⟩,⟨⟨⟨(B 62),(B 63),(B 65),(B 66)⟩,⟨(B 67),(B 68),(B 69),(B 70)⟩,⟨(B 71),(B 72),(B 73),(B 74)⟩,⟨(B 75),(B 76),(B 77),(B 257)⟩⟩,⟨⟨(B 79),(B 80),(B 81),(B 82)⟩,⟨(B 83),(B 84),(B 85),(B 86)⟩,⟨(B 87),(B 88),(B 89),(B 90)⟩,⟨(B 92),(B 93),(B 94),(B 257)⟩⟩,⟨⟨(B 95),(B 96),(B 97),(B 98)⟩,⟨(B 99),(B 100),(B 101),(B 102)⟩,⟨(B 103),(B 104),(B 105),(B 106)⟩,⟨(B 107),(B 108),(B 109),(B 257)⟩⟩,⟨⟨(B 110),(B 111),(B 112),(B 257)⟩,⟨(B 113),(B 115),(B 118),(B 257)⟩,⟨(B 119),(B 120),(B 121),(B 257)⟩,⟨(B 122),(B 123),(B 124),(B 257)⟩⟩⟩,⟨⟨⟨(B 125),(B 126),(B 128),(B 129)⟩,⟨(B 130),(B 131),(B 133),(B 134)⟩,⟨(B 135),(B 136),(B 137),(B 138)⟩,⟨(B 139),(B 140),(B 141),(B 257)⟩⟩,⟨⟨(B 142),(B 143),(B 144),(B 145)⟩,⟨(B 146),(B 147),(B 148),(B 149)⟩,⟨(B 150),(B 151),(B 152),(B 154)⟩,⟨(B 155),(B 156),(B 157),(B 257)⟩⟩,⟨⟨(B 158),(B 159),(B 160),(B 161)⟩,⟨(B 162),(B 164),(B 166),(B 167)⟩,⟨(B 168),(B 169),(B 170),(B 171)⟩,⟨(B 172),(B 173),(B 174),(B 257)⟩⟩,⟨⟨(B 175),(B 176),(B 177),(B 257)⟩,⟨(B 178),(B 179),(B 180),(B 257)⟩,⟨(B 181),(B 182),(B 183),(B 257)⟩,⟨(B 187),(B 189),(B 190),(B 257)⟩⟩⟩,⟨⟨⟨(B 191),(B 192),(B 193),(B 195)⟩,⟨(B 196),(B 197),(B 199),(B 200)⟩,⟨(B 201),(B 202),(B 203),(B 204)⟩,⟨(B 205),(B 206),(B 208),(B 257)⟩⟩,⟨⟨(B 209),(B 210),(B 211),(B 212)⟩,⟨(B 213),(B 214),(B 215),(B 216)⟩,⟨(B 217),(B 219),(B 220),(B 222)⟩,⟨(B 223),(B 224),(B 225),(B 257)⟩⟩,⟨⟨(B 226),(B 227),(B 229),(B 230)⟩,⟨(B 231),(B 232),(B 233),(B 234)⟩,⟨(B 236),(B 237),(B 238),(B 239)⟩,⟨(B 240),(B 241),(B 242),(B 257)⟩⟩,⟨⟨(B 243),(B 244),(B 245),(B 257)⟩,⟨(B 246),(B 247),(B 248),(B 257)⟩,⟨(B 249),(B 250),(B 251),(B 257)⟩,⟨(B 252),(B 253),(B 254),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 255),(B 257),(B 259),(B 260)⟩,⟨(B 261),(B 262),(B 263),(B 264)⟩,⟨(B 266),(B 267),(B 268),(B 269)⟩,⟨(B 271),(B 272),(B 273),(B 257)⟩⟩,⟨⟨(B 274),(B 275),(B 276),(B 277)⟩,⟨(B 278),(B 279),(B 280),(B 281)⟩,⟨(B 282),(B 283),(B 284),(B 285)⟩,⟨(B 286),(B 287),(B 288),(B 257)⟩⟩,⟨⟨(B 289),(B 290),(B 291),(B 292)⟩,⟨(B 293),(B 294),(B 295),(B 296)⟩,⟨(B 297),(B 299),(B 300),(B 301)⟩,⟨(B 302),(B 303),(B 304),(B 257)⟩⟩,⟨⟨(B 305),(B 308),(B 309),(B 257)⟩,⟨(B 310),(B 311),(B 313),(B 257)⟩,⟨(B 314),(B 315),(B 316),(B 257)⟩,⟨(B 318),(B 319),(B 320),(B 257)⟩⟩⟩,⟨⟨⟨(B 321),(B 322),(B 324),(B 325)⟩,⟨(B 326),(B 327),(B 328),(B 329)⟩,⟨(B 331),(B 332),(B 333),(B 334)⟩,⟨(B 335),(B 336),(B 337),(B 257)⟩⟩,⟨⟨(B 338),(B 339),(B 340),(B 341)⟩,⟨(B 342),(B 343),(B 344),(B 346)⟩,⟨(B 347),(B 348),(B 349),(B 350)⟩,⟨(B 351),(B 352),(B 353),(B 257)⟩⟩,⟨⟨(B 354),(B 355),(B 356),(B 357)⟩,⟨(B 358),(B 359),(B 362),(B 363)⟩,⟨(B 364),(B 365),(B 366),(B 367)⟩,⟨(B 368),(B 369),(B 370),(B 257)⟩⟩,⟨⟨(B 371),(B 372),(B 373),(B 257)⟩,⟨(B 374),(B 375),(B 376),(B 257)⟩,⟨(B 377),(B 378),(B 379),(B 257)⟩,⟨(B 380),(B 381),(B 382),(B 257)⟩⟩⟩,⟨⟨⟨(B 383),(B 384),(B 385),(B 386)⟩,⟨(B 387),(B 388),(B 389),(B 390)⟩,⟨(B 391),(B 392),(B 393),(B 394)⟩,⟨(B 396),(B 397),(B 398),(B 257)⟩⟩,⟨⟨(B 399),(B 400),(B 401),(B 402)⟩,⟨(B 405),(B 406),(B 407),(B 408)⟩,⟨(B 409),(B 410),(B 411),(B 412)⟩,⟨(B 413),(B 414),(B 415),(B 257)⟩⟩,⟨⟨(B 416),(B 418),(B 419),(B 420)⟩,⟨(B 422),(B 423),(B 424),(B 425)⟩,⟨(B 426),(B 427),(B 428),(B 429)⟩,⟨(B 431),(B 432),(B 433),(B 257)⟩⟩,⟨⟨(B 434),(B 435),(B 436),(B 257)⟩,⟨(B 437),(B 438),(B 439),(B 257)⟩,⟨(B 440),(B 441),(B 442),(B 257)⟩,⟨(B 443),(B 444),(B 445),(B 257)⟩⟩⟩,⟨⟨⟨(B 446),(B 448),(B 449),(B 450)⟩,⟨(B 451),(B 452),(B 453),(B 454)⟩,⟨(B 455),(B 456),(B 457),(B 458)⟩,⟨(B 459),(B 460),(B 462),(B 257)⟩⟩,⟨⟨(B 463),(B 464),(B 465),(B 466)⟩,⟨(B 467),(B 468),(B 469),(B 470)⟩,⟨(B 471),(B 472),(B 473),(B 474)⟩,⟨(B 475),(B 476),(B 477),(B 257)⟩⟩,⟨⟨(B 478),(B 479),(B 480),(B 481)⟩,⟨(B 482),(B 483),(B 484),(B 485)⟩,⟨(B 486),(B 489),(B 490),(B 491)⟩,⟨(B 492),(B 493),(B 494),(B 257)⟩⟩,⟨⟨(B 495),(B 496),(B 497),(B 257)⟩,⟨(B 498),(B 499),(B 500),(B 257)⟩,⟨(B 501),(B 502),(B 503),(B 257)⟩,⟨(B 504),(B 505),(B 506),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 507),(B 508),(B 509),(B 512)⟩,⟨(B 513),(B 514),(B 515),(B 516)⟩,⟨(B 517),(B 518),(B 519),(B 520)⟩,⟨(B 521),(B 522),(B 523),(B 257)⟩⟩,⟨⟨(B 524),(B 525),(B 526),(B 527)⟩,⟨(B 528),(B 529),(B 530),(B 531)⟩,⟨(B 532),(B 533),(B 534),(B 535)⟩,⟨(B 536),(B 537),(B 539),(B 257)⟩⟩,⟨⟨(B 540),(B 541),(B 542),(B 543)⟩,⟨(B 544),(B 545),(B 546),(B 547)⟩,⟨(B 548),(B 549),(B 550),(B 551)⟩,⟨(B 552),(B 553),(B 554),(B 257)⟩⟩,⟨⟨(B 555),(B 556),(B 557),(B 257)⟩,⟨(B 560),(B 561),(B 562),(B 257)⟩,⟨(B 563),(B 564),(B 565),(B 257)⟩,⟨(B 566),(B 567),(B 568),(B 257)⟩⟩⟩,⟨⟨⟨(B 569),(B 570),(B 572),(B 573)⟩,⟨(B 576),(B 577),(B 578),(B 579)⟩,⟨(B 580),(B 581),(B 582),(B 583)⟩,⟨(B 584),(B 586),(B 587),(B 257)⟩⟩,⟨⟨(B 589),(B 590),(B 591),(B 592)⟩,⟨(B 593),(B 594),(B 595),(B 598)⟩,⟨(B 599),(B 600),(B 601),(B 602)⟩,⟨(B 603),(B 604),(B 605),(B 257)⟩⟩,⟨⟨(B 606),(B 607),(B 608),(B 609)⟩,⟨(B 610),(B 611),(B 612),(B 613)⟩,⟨(B 614),(B 615),(B 616),(B 617)⟩,⟨(B 618),(B 619),(B 620),(B 257)⟩⟩,⟨⟨(B 621),(B 622),(B 623),(B 257)⟩,⟨(B 624),(B 626),(B 627),(B 257)⟩,⟨(B 628),(B 629),(B 630),(B 257)⟩,⟨(B 631),(B 632),(B 633),(B 257)⟩⟩⟩,⟨⟨⟨(B 635),(B 636),(B 637),(B 638)⟩,⟨(B 639),(B 640),(B 641),(B 642)⟩,⟨(B 643),(B 645),(B 646),(B 647)⟩,⟨(B 648),(B 649),(B 650),(B 257)⟩⟩,⟨⟨(B 652),(B 653),(B 654),(B 655)⟩,⟨(B 656),(B 657),(B 659),(B 660)⟩,⟨(B 661),(B 662),(B 664),(B 665)⟩,⟨(B 666),(B 667),(B 668),(B 257)⟩⟩,⟨⟨(B 669),(B 670),(B 671),(B 672)⟩,⟨(B 673),(B 674),(B 675),(B 676)⟩,⟨(B 678),(B 679),(B 680),(B 681)⟩,⟨(B 682),(B 684),(B 685),(B 257)⟩⟩,⟨⟨(B 686),(B 687),(B 688),(B 257)⟩,⟨(B 689),(B 690),(B 691),(B 257)⟩,⟨(B 692),(B 693),(B 694),(B 257)⟩,⟨(B 695),(B 696),(B 697),(B 257)⟩⟩⟩,⟨⟨⟨(B 698),(B 699),(B 700),(B 701)⟩,⟨(B 702),(B 703),(B 704),(B 705)⟩,⟨(B 706),(B 707),(B 708),(B 710)⟩,⟨(B 712),(B 713),(B 714),(B 257)⟩⟩,⟨⟨(B 716),(B 717),(B 718),(B 719)⟩,⟨(B 720),(B 721),(B 722),(B 723)⟩,⟨(B 724),(B 725),(B 726),(B 727)⟩,⟨(B 728),(B 729),(B 731),(B 257)⟩⟩,⟨⟨(B 732),(B 733),(B 734),(B 735)⟩,⟨(B 736),(B 737),(B 738),(B 739)⟩,⟨(B 740),(B 741),(B 742),(B 743)⟩,⟨(B 745),(B 746),(B 747),(B 257)⟩⟩,⟨⟨(B 748),(B 749),(B 750),(B 257)⟩,⟨(B 751),(B 752),(B 753),(B 257)⟩,⟨(B 754),(B 755),(B 756),(B 257)⟩,⟨(B 758),(B 759),(B 760),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(B 761),(B 762),(B 763),(B 764)⟩,⟨(B 765),(B 766),(B 767),(B 768)⟩,⟨(B 770),(B 771),(B 772),(B 773)⟩,⟨(B 775),(B 776),(B 777),(B 257)⟩⟩,⟨⟨(B 778),(B 779),(B 780),(B 781)⟩,⟨(B 782),(B 783),(B 784),(B 785)⟩,⟨(B 786),(B 787),(B 788),(B 789)⟩,⟨(B 790),(B 791),(B 793),(B 257)⟩⟩,⟨⟨(B 795),(B 796),(B 797),(B 798)⟩,⟨(B 799),(B 800),(B 801),(B 802)⟩,⟨(B 803),(B 804),(B 805),(B 806)⟩,⟨(B 807),(B 808),(B 809),(B 257)⟩⟩,⟨⟨(B 810),(B 811),(B 812),(B 257)⟩,⟨(B 813),(B 815),(B 816),(B 257)⟩,⟨(B 817),(B 818),(B 819),(B 257)⟩,⟨(B 820),(B 821),(B 822),(B 257)⟩⟩⟩,⟨⟨⟨(B 824),(B 825),(B 826),(B 827)⟩,⟨(B 828),(B 829),(B 830),(B 831)⟩,⟨(B 832),(B 833),(B 834),(B 835)⟩,⟨(B 836),(B 838),(B 839),(B 257)⟩⟩,⟨⟨(B 840),(B 841),(B 842),(B 843)⟩,⟨(B 844),(B 845),(B 846),(B 847)⟩,⟨(B 848),(B 849),(B 850),(B 851)⟩,⟨(B 852),(B 853),(B 855),(B 257)⟩⟩,⟨⟨(B 856),(B 857),(B 858),(B 859)⟩,⟨(B 860),(B 861),(B 862),(B 863)⟩,⟨(B 865),(B 866),(B 868),(B 869)⟩,⟨(B 871),(B 872),(B 873),(B 257)⟩⟩,⟨⟨(B 874),(B 875),(B 876),(B 257)⟩,⟨(B 877),(B 878),(B 881),(B 257)⟩,⟨(B 882),(B 883),(B 884),(B 257)⟩,⟨(B 885),(B 886),(B 887),(B 257)⟩⟩⟩,⟨⟨⟨(B 888),(B 889),(B 891),(B 892)⟩,⟨(B 894),(B 895),(B 897),(B 898)⟩,⟨(B 899),(B 900),(B 901),(B 902)⟩,⟨(B 903),(B 904),(B 905),(B 257)⟩⟩,⟨⟨(B 906),(B 907),(B 908),(B 911)⟩,⟨(B 913),(B 914),(B 915),(B 916)⟩,⟨(B 917),(B 918),(B 919),(B 920)⟩,⟨(B 921),(B 922),(B 923),(B 257)⟩⟩,⟨⟨(B 924),(B 926),(B 927),(B 928)⟩,⟨(B 929),(B 930),(B 931),(B 932)⟩,⟨(B 934),(B 935),(B 936),(B 937)⟩,⟨(B 938),(B 939),(B 941),(B 257)⟩⟩,⟨⟨(B 942),(B 943),(B 944),(B 257)⟩,⟨(B 945),(B 946),(B 947),(B 257)⟩,⟨(B 949),(B 950),(B 951),(B 257)⟩,⟨(B 952),(B 953),(B 954),(B 257)⟩⟩⟩,⟨⟨⟨(B 955),(B 956),(B 957),(B 958)⟩,⟨(B 959),(B 960),(B 961),(B 962)⟩,⟨(B 963),(B 964),(B 965),(B 966)⟩,⟨(B 967),(B 968),(B 257),(B 257)⟩⟩,⟨⟨(B 969),(B 970),(B 972),(B 974)⟩,⟨(B 975),(B 976),(B 977),(B 978)⟩,⟨(B 979),(B 980),(B 981),(B 982)⟩,⟨(B 983),(B 984),(B 257),(B 257)⟩⟩,⟨⟨(B 985),(B 986),(B 988),(B 989)⟩,⟨(B 990),(B 991),(B 993),(B 994)⟩,⟨(B 995),(B 996),(B 997),(B 1000)⟩,⟨(B 1001),(B 1002),(B 257),(B 257)⟩⟩,⟨⟨(B 1003),(B 1006),(B 1007),(B 1008)⟩,⟨(B 1010),(B 1011),(B 1012),(B 1013)⟩,⟨(B 1014),(B 1015),Z4164,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 (R u65 Z875 65) 85),Z1384,(B 257),(B 257)⟩⟩⟩⟩⟩,(B 257),⟨⟨⟨⟨⟨(R u121 Z2937 121),(R u124 (R (R Z3102 u92 92) u122 122) 124),(R u21 Z1145 21),Z3837⟩,⟨(R u65 Z450 65),Z1012,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z181⟩,⟨Z804,Z1554,Z3390,(R Z352 u69 69)⟩,⟨Z3939,Z3652,Z3985,(B 257)⟩⟩,⟨⟨(R Z4001 u114 114),(R Z3932 u114 114),(R Z4077 u62 62),(R Z614 u92 92)⟩,⟨Z4160,(R Z1040 u92 92),Z1605,Z346⟩,⟨Z3351,Z3816,(R u42 Z2347 42),Z3934⟩,⟨Z1582,Z3923,(R u57 Z1245 57),(B 257)⟩⟩,⟨⟨Z1599,(R u57 Z2915 57),Z155,Z701⟩,⟨Z516,Z141,(R u57 Z3124 57),(R Z4071 u114 114)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z671,Z1218,Z979⟩,⟨Z3882,(R u101 Z1987 101),(R u42 (R u36 Z1727 36) 42),(B 257)⟩⟩,⟨⟨Z2045,(R u36 Z2030 36),Z1235,(B 257)⟩,⟨(R u1 Z11 1),(R u85 Z1112 85),Z3780,(B 257)⟩,⟨Z3505,Z2660,Z3614,(B 257)⟩,⟨Z1202,Z3501,Z797,(B 257)⟩⟩⟩,⟨⟨⟨(R u51 Z956 51),Z590,(R u37 Z1962 37),Z749⟩,⟨Z3192,Z3896,(R u121 Z3132 121),(R (R (R Z1815 u100 100) u107 107) u115 115)⟩,⟨(R u65 Z31 65),Z796,Z4044,(R u57 (R u51 Z2490 51) 57)⟩,⟨(R Z1365 u59 59),Z1191,(R u42 Z466 42),(B 257)⟩⟩,⟨⟨Z812,Z1402,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),(R u121 Z3038 121)⟩,⟨(R Z3259 u128 128),Z3885,Z710,(R u51 Z954 51)⟩,⟨Z2395,(R Z561 u107 107),Z1187,Z2567⟩,⟨(R u51 Z2613 51),Z2416,Z3574,(B 257)⟩⟩,⟨⟨Z810,(R u51 Z2813 51),Z400,(R u57 Z2916 57)⟩,⟨(R u57 Z3118 57),Z2375,Z4035,Z4006⟩,⟨Z3897,Z1628,Z2859,Z3875⟩,⟨(R u42 (R Z2138 u41 41) 42),Z4092,(R u65 Z64 65),(B 257)⟩⟩,⟨⟨Z944,Z3931,(R u101 Z1934 101),(B 257)⟩,⟨Z3948,(R Z2482 u128 128),Z1302,(B 257)⟩,⟨(R u36 Z159 36),(R u57 (R u42 Z2954 42) 57),(R u121 Z1271 121),(B 257)⟩,⟨(R Z4163 u62 62),(R Z323 u5 5),Z2053,(B 257)⟩⟩⟩,⟨⟨⟨Z1381,(R u36 Z2659 36),Z3211,Z3989⟩,⟨(R Z4040 u107 107),Z4041,(R (R Z2193 u41 41) u59 59),(R Z3971 u107 107)⟩,⟨Z4074,Z1506,Z1341,(R u36 Z2228 36)⟩,⟨(R (R (R Z2271 u100 100) u106 106) u107 107),(R Z3916 u62 62),Z3220,(B 257)⟩⟩,⟨⟨Z568,(R u42 Z2236 42),(R u51 (R u36 Z2653 36) 51),(R Z3910 u114 114)⟩,⟨Z994,Z3964,Z920,(R u65 Z22 65)⟩,⟨(R Z4088 u114 114),Z1180,Z1629,Z573⟩,⟨(R Z4014 u62 62),(R u65 Z443 65),(R u85 (R u65 Z873 65) 85),(B 257)⟩⟩,⟨⟨Z3272,(R (R Z1339 u94 94) u122 122),Z488,Z3784⟩,⟨Z794,Z989,Z3866,(R u85 Z1106 85)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z3861,(R (R u51 Z2619 51) u59 59),Z3883⟩,⟨Z1572,Z1584,(R Z4124 u107 107),(B 257)⟩⟩,⟨⟨Z3105,Z2443,Z4095,(B 257)⟩,⟨Z595,Z1501,Z3881,(B 257)⟩,⟨(R Z2484 u128 128),Z3967,Z1589,(B 257)⟩,⟨Z1400,(R u65 Z449 65),Z4059,(B 257)⟩⟩⟩,⟨⟨⟨Z3944,Z787,Z621,(R u36 Z1774 36)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R u65 Z69 65),(R u36 Z2232 36),Z3335⟩,⟨(R u57 Z3117 57),(R (R Z3205 u122 122) u128 128),(R u1 Z39 1),Z2753⟩,⟨Z543,Z3274,Z149,(B 257)⟩⟩,⟨⟨(R u21 Z1078 21),Z4045,Z4064,(R Z4042 u114 114)⟩,⟨Z3658,Z923,Z459,Z1631⟩,⟨(R u51 Z2811 51),Z2873,(R Z2907 u128 128),(R u51 Z2610 51)⟩,⟨Z4025,Z528,Z287,(B 257)⟩⟩,⟨⟨(R u124 (R u121 Z3029 121) 124),(R u85 Z1487 85),Z3715,Z3617⟩,⟨(R Z2485 u128 128),(R u37 Z1970 37),Z3432,(R Z3908 u107 107)⟩,⟨Z795,(R u57 (R u42 Z2956 42) 57),(R u37 (R u21 Z2719 21) 37),Z1013⟩,⟨(R u51 (R u36 Z2657 36) 51),Z806,(R u121 Z2938 121),(B 257)⟩⟩,⟨⟨(R u1 Z16 1),(R u42 Z2340 42),Z771,(B 257)⟩,⟨Z300,Z2390,(R u37 Z1959 37),(B 257)⟩,⟨Z520,Z3941,(R u36 Z156 36),(B 257)⟩,⟨(R Z4048 u62 62),(R u51 (R u36 Z1773 36) 51),Z2387,(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨(R Z510 u106 106),Z4140,Z1006,Z3791⟩,⟨(R u124 Z2268 124),(R Z4158 u62 62),Z497,Z992⟩,⟨Z2401,Z2388,(R (R Z4146 u62 62) u114 114),Z4135⟩,⟨(R u42 Z2224 42),Z3924,Z898,(B 257)⟩⟩,⟨⟨Z1514,Z4078,(R u36 Z160 36),Z2009⟩,⟨Z921,(R u101 Z1998 101),(R u37 Z1974 37),(R Z722 u94 94)⟩,⟨Z1560,Z3783,Z3826,Z2766⟩,⟨(R u1 Z102 1),Z606,(R (R Z2191 u41 41) u59 59),(B 257)⟩⟩,⟨⟨Z173,Z3935,(R u101 Z2304 101),(R Z615 u92 92)⟩,⟨(R u36 Z1844 36),Z1395,Z751,(R u42 (R u36 Z2225 36) 42)⟩,⟨(R u42 Z2342 42),Z2417,Z529,Z901⟩,⟨Z1393,Z3840,Z678,(B 257)⟩⟩,⟨⟨Z970,Z3660,(R u42 (R Z2140 u41 41) 42),(B 257)⟩,⟨Z4019,(R (R Z1653 u92 92) u94 94),Z4073,(B 257)⟩,⟨Z1557,(R Z3260 u128 128),(R u37 (R u1 Z1666 1) 37),(B 257)⟩,⟨Z904,Z1003,Z2647,(B 257)⟩⟩⟩,⟨⟨⟨Z1019,Z465,Z1200,Z1598⟩,⟨(R u37 Z1907 37),Z3977,Z567,(R Z988 u115 115)⟩,⟨(R u37 Z1913 37),Z3712,Z512,Z3919⟩,⟨Z3284,Z2765,(R u42 Z463 42),(B 257)⟩⟩,⟨⟨(R u36 Z161 36),(R u21 (R u1 Z847 1) 21),(R Z2377 u106 106),(R u36 Z2022 36)⟩,⟨Z3868,Z1219,Z4000,Z499⟩,⟨(R Z4099 u62 62),Z1620,(R u51 Z945 51),(R u85 Z1062 85)⟩,⟨Z546,(R u42 (R Z2142 u41 41) 42),(R Z1364 u59 59),(B 257)⟩⟩,⟨⟨Z172,(R Z612 u92 92),(R Z2910 u128 128),(R u21 Z1077 21)⟩,⟨(R Z4013 u62 62),Z335,(R u65 Z21 65),(R u37 Z1961 37)⟩,⟨(R Z3930 u107 107),Z1015,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u85 Z1103 85)⟩,⟨Z2881,Z808,Z1225,(B 257)⟩⟩,⟨⟨Z3986,Z3433,Z531,(B 257)⟩,⟨Z1411,(R u57 Z1248 57),(R Z2778 u62 62),(B 257)⟩,⟨Z3764,Z821,(R u121 Z2935 121),(B 257)⟩,⟨(R u36 Z2663 36),(R u85 Z1157 85),(R u36 Z2241 36),(B 257)⟩⟩⟩,⟨⟨⟨(R u21 Z1044 21),Z2019,(R u101 Z1941 101),Z3615⟩,⟨(R Z669 u69 69),Z587,(R (R u51 Z2618 51) u59 59),(R u51 Z2651 51)⟩,⟨(R u65 Z67 65),(R Z4127 u107 107),Z4018,(R u85 (R u65 Z868 65) 85)⟩,⟨Z2057,Z822,Z3918,(B 257)⟩⟩,⟨⟨Z403,Z1226,Z534,Z1034⟩,⟨Z4010,Z4017,Z903,Z1606⟩,⟨(R u101 Z1939 101),Z1559,Z4085,(R Z507 u106 106)⟩,⟨(R u42 Z2336 42),Z1630,(R u37 Z1908 37),(B 257)⟩⟩,⟨⟨Z2793,(R (R (R Z3210 u94 94) u122 122) u128 128),Z1511,Z3898⟩,⟨Z2863,Z3968,(R Z2802 u114 114),(R (R Z1338 u92 92) u122 122)⟩,⟨Z4066,Z3713,Z288,(R u42 Z474 42)⟩,⟨Z906,Z4030,Z1958,(B 257)⟩⟩,⟨⟨(R Z4002 u114 114),Z4036,(R u1 Z91 1),(B 257)⟩,⟨Z491,Z3598,(R Z932 u114 114),(B 257)⟩,⟨(R u36 Z2017 36),Z4016,Z538,(B 257)⟩,⟨Z3884,Z3509,(R u101 (R u85 Z2745 85) 101),(B 257)⟩⟩⟩,⟨⟨⟨Z2188,Z1223,Z1311,Z1600⟩,⟨(R u65 Z25 65),(R u101 (R u65 Z1704 65) 101),Z1503,Z2369⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1588,Z3925,(R u65 Z63 65)⟩,⟨(R (R Z2194 u41 41) u59 59),(R Z4083 u107 107),Z1406,(B 257)⟩⟩,⟨⟨Z2468,(R u36 Z1837 36),Z3980,(R u21 Z1140 21)⟩,⟨(R u37 Z2285 37),Z3942,Z3952,(R u57 Z2918 57)⟩,⟨Z1014,(R u42 (R u36 Z1723 36) 42),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u85 Z1060 85)⟩,⟨Z3559,(R u51 Z2823 51),Z3991,(B 257)⟩⟩,⟨⟨Z2456,Z1566,(R u37 Z1911 37),Z748⟩,⟨Z1447,(R Z3997 u107 107),Z2385,Z1312⟩,⟨(R u51 (R u36 Z1771 36) 51),Z3987,Z3921,Z1597⟩,⟨(R u85 Z1168 85),Z4061,(R u36 Z1839 36),(B 257)⟩⟩,⟨⟨Z3886,Z2276,Z3960,(B 257)⟩,⟨Z1399,(R (R Z4125 u107 107) u114 114),(R Z1496 u94 94),(B 257)⟩,⟨Z3963,Z3810,(R (R u121 Z2945 121) u122 122),(B 257)⟩,⟨Z3972,Z1022,Z1213,(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨Z3337,Z3947,Z3578,(R u1 Z7 1)⟩,⟨Z967,Z3988,Z541,(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z1960 37),Z4050,(R u1 Z103 1),Z3463⟩,⟨Z2329,Z3917,Z2565,(B 257)⟩⟩,⟨⟨(R u36 Z1831 36),(R u42 Z475 42),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z3999⟩,⟨(R Z1390 u92 92),Z2794,Z2562,Z1378⟩,⟨Z544,(R u85 Z1493 85),Z3488,(R Z4142 u114 114)⟩,⟨(R u21 Z1130 21),(R Z4057 u114 114),(R Z3979 u62 62),(B 257)⟩⟩,⟨⟨Z1220,Z2412,Z830,(R u85 Z1109 85)⟩,⟨(R u124 Z2691 124),Z1596,Z3902,Z4033⟩,⟨Z3965,Z1199,Z813,Z3708⟩,⟨Z3512,Z502,Z4056,(B 257)⟩⟩,⟨⟨Z811,(R Z4167 u62 62),Z778,(B 257)⟩,⟨(R Z2858 u115 115),Z2880,Z2861,(B 257)⟩,⟨Z3273,(R u65 Z441 65),Z817,(B 257)⟩,⟨Z565,(R u42 (R u36 Z2238 36) 42),Z2862,(B 257)⟩⟩⟩,⟨⟨⟨Z3922,Z3961,Z88,Z402⟩,⟨(R (R Z2537 u114 114) u115 115),Z3616,Z331,(R u21 Z1144 21)⟩,⟨(R (R Z1657 u92 92) u128 128),Z814,Z1580,Z613⟩,⟨Z997,Z3920,(R u36 Z2023 36),(B 257)⟩⟩,⟨⟨Z3508,(R u85 Z1156 85),(R u85 (R u65 Z862 65) 85),(R u57 Z2955 57)⟩,⟨Z780,Z4075,Z3926,Z1256⟩,⟨Z823,(R u51 Z2654 51),(R u85 Z1490 85),(R u42 (R Z2139 u41 41) 42)⟩,⟨(R Z560 u107 107),Z4060,Z496,(B 257)⟩⟩,⟨⟨Z818,Z3568,(R u85 Z1170 85),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z175,Z2461,(R Z3232 u59 59),Z645⟩,⟨(R u36 Z150 36),(R Z666 u69 69),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z793⟩,⟨Z3880,Z816,Z894,(B 257)⟩⟩,⟨⟨Z521,Z4070,(R u36 Z2029 36),(B 257)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3718,(R u42 (R u36 Z1726 36) 42),(B 257)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z3317,(R Z1036 u92 92),(B 257)⟩,⟨Z3975,Z3663,Z1193,(B 257)⟩⟩⟩,⟨⟨⟨Z360,(R Z3953 u114 114),(R u21 Z1131 21),Z3760⟩,⟨Z3966,Z2830,Z3901,Z3758⟩,⟨Z3943,(R (R u1 Z18 1) u5 5),Z566,Z815⟩,⟨Z184,Z4091,(R u101 Z1895 101),(B 257)⟩⟩,⟨⟨(R Z3938 u62 62),Z3458,Z3707,Z1558⟩,⟨Z936,(R u121 Z1265 121),(R Z2906 u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z1197,(R Z3237 u59 59),Z1313,Z4049⟩,⟨(R u51 Z2812 51),Z2382,Z1305,(B 257)⟩⟩,⟨⟨Z1296,Z2389,(R Z616 u92 92),(R u36 Z1821 36)⟩,⟨Z805,Z522,(R u36 Z2666 36),Z991⟩,⟨(R u1 Z43 1),Z588,Z1288,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z3255,(R u101 (R u85 Z2736 85) 101),Z2394,(B 257)⟩⟩,⟨⟨(R u37 Z1969 37),(R (R Z3209 u94 94) u122 122),Z3618,(B 257)⟩,⟨Z2472,(R Z1389 u92 92),(R u1 Z408 1),(B 257)⟩,⟨Z555,(R u121 Z1268 121),Z3328,(B 257)⟩,⟨Z618,Z790,Z897,(B 257)⟩⟩⟩,⟨⟨⟨(R Z4055 u107 107),Z3759,Z724,(R u121 Z3138 121)⟩,⟨Z3446,(R u85 Z1069 85),(R Z4032 u62 62),Z2371⟩,⟨Z4137,Z2840,Z3792,(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u42 Z472 42),Z2815,(R Z3951 u107 107),(B 257)⟩⟩,⟨⟨Z2869,(R u65 Z437 65),(R u65 Z115 65),(R u36 Z2016 36)⟩,⟨Z789,(R u1 Z99 1),Z4046,Z3577⟩,⟨Z2457,Z4101,(R u121 Z1277 121),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u85 Z1108 85),Z4028,(R (R u51 Z2616 51) u59 59),(B 257)⟩⟩,⟨⟨Z2437,Z3981,(R u121 Z2941 121),Z3716⟩,⟨Z2885,Z2392,(R Z4063 u62 62),(R u21 Z1085 21)⟩,⟨(R u21 Z1133 21),Z1310,Z1609,(R Z934 u114 114)⟩,⟨(R u57 Z1251 57),(R u57 Z1239 57),(R u37 (R u1 Z1678 1) 37),(B 257)⟩⟩,⟨⟨(R Z4133 u114 114),Z3982,Z1182,(B 257)⟩,⟨Z1011,Z1076,Z2400,(B 257)⟩,⟨Z3786,Z3620,(R u42 Z2227 42),(B 257)⟩,⟨Z3521,Z2898,(R u21 Z1081 21),(B 257)⟩⟩⟩⟩,⟨⟨⟨⟨Z3761,Z178,(R Z1391 u92 92),Z598⟩,⟨Z4020,(R Z4143 u114 114),(R Z3261 u128 128),Z3782⟩,⟨(R Z1363 u59 59),Z1349,Z1591,Z2897⟩,⟨(R u37 Z1972 37),(R (R u65 Z34 65) u69 69),(R u65 Z434 65),(B 257)⟩⟩,⟨⟨Z4052,Z2383,Z784,(R u57 Z2923 57)⟩,⟨Z1563,(R Z296 u69 69),Z1595,Z1007⟩,⟨(R u51 (R u36 Z2650 36) 51),(R u101 Z2313 101),(R u1 Z44 1),Z2435⟩,⟨Z3936,Z2884,Z3789,(B 257)⟩⟩,⟨⟨Z247,Z3957,Z2563,Z1632⟩,⟨Z1586,Z786,Z3517,Z4065⟩,⟨(R Z4144 u114 114),(R u57 Z1242 57),(R Z563 u107 107),Z4034⟩,⟨(R u57 Z2927 57),(R Z2487 u128 128),Z825,(B 257)⟩⟩,⟨⟨(R Z564 u107 107),Z3962,(R Z3234 u59 59),(B 257)⟩,⟨Z3900,(R Z2777 u62 62),(R u85 Z1159 85),(B 257)⟩,⟨(R u42 Z1729 42),(R u42 Z2330 42),Z3820,(B 257)⟩,⟨Z3984,(R Z3973 u114 114),Z697,(B 257)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1224,(R u36 Z2024 36),Z1585⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R u124 (R u121 Z3026 121) 124),Z3992,Z3321⟩,⟨Z515,Z777,(R u37 Z2278 37),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨Z2560,Z1291,Z3983,(B 257)⟩⟩,⟨⟨Z261,Z3775,(R Z2058 u100 100),Z3903⟩,⟨Z792,Z2386,Z3653,Z941⟩,⟨(R u51 Z2648 51),Z1408,Z486,(R Z3236 u59 59)⟩,⟨Z519,Z2011,(R (R Z4131 u62 62) u107 107),(B 257)⟩⟩,⟨⟨Z3719,(R u42 Z477 42),Z1397,Z604⟩,⟨Z3563,(R u42 Z479 42),(R Z723 u94 94),Z262⟩,⟨Z820,Z899,(R u51 Z943 51),Z3827⟩,⟨Z1553,(R Z617 u92 92),(R Z670 u69 69),(B 257)⟩⟩,⟨⟨(R (R (R Z2696 u100 100) u114 114) u115 115),(R u42 Z478 42),(R u21 Z1458 21),(B 257)⟩,⟨(R u36 Z1770 36),(R u37 Z1910 37),(R Z4026 u114 114),(B 257)⟩,⟨Z883,Z2841,(R u21 Z1142 21),(B 257)⟩,⟨Z4007,Z4009,Z622,(B 257)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1512,(R u21 Z1449 21),(R u36 Z151 36)⟩,⟨Z1000,Z2814,Z3946,(R u51 Z2604 51)⟩,⟨(R Z4132 u107 107),Z2358,Z781,Z2458⟩,⟨Z2439,Z4051,(R u42 (R u36 Z2234 36) 42),(B 257)⟩⟩,⟨⟨Z3353,(R Z3959 u62 62),Z2799,Z1346⟩,⟨(R Z4024 u107 107),(R Z4128 u107 107),Z1603,Z4029⟩,⟨Z158,Z3225,(R Z3998 u107 107),(R Z4129 u107 107)⟩,⟨(R Z1039 u92 92),(R u121 Z3137 121),Z2428,(B 257)⟩⟩,⟨⟨(R u42 Z1732 42),Z3955,Z2418,Z334⟩,⟨Z809,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z2370,(R u37 (R Z1888 u5 5) 37)⟩,⟨Z3514,Z747,Z779,Z532⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z2911 u128 128),Z3721,(B 257)⟩⟩,⟨⟨(R u21 Z1083 21),(R Z2192 u41 41),Z405,(B 257)⟩,⟨(R Z1366 u59 59),(R u37 (R u21 Z2710 21) 37),(R Z4069 u107 107),(B 257)⟩,⟨Z4154,(R u42 Z469 42),(R u42 Z2135 42),(B 257)⟩,⟨Z1405,(R u124 Z3086 124),(R u21 Z1080 21),(B 257)⟩⟩⟩,⟨⟨⟨(R u42 (R Z2141 u41 41) 42),Z3945,Z471,Z2333⟩,⟨(R u85 Z1488 85),Z2842,Z3813,Z3854⟩,⟨(R Z3258 u128 128),Z783,(R u51 Z1785 51),(R u1 Z38 1)⟩,⟨Z539,Z518,(B 257),(B 257)⟩⟩,⟨⟨Z4015,Z3495,(R u36 Z1842 36),(R Z3233 u59 59)⟩,⟨(R Z4087 u114 114),Z694,Z35,(R Z4147 u114 114)⟩,⟨(R (R (R Z3206 u94 94) u122 122) u128 128),Z2474,Z2806,Z476⟩,⟨Z4008,Z819,(B 257),(B 257)⟩⟩,⟨⟨Z589,(R u121 Z1274 121),Z1562,Z530⟩,⟨Z3724,Z2886,Z807,Z1396⟩,⟨(R Z1037 u92 92),Z3940,(R (R u51 Z2615 51) u59 59),Z2460⟩,⟨Z3722,(R u21 (R u1 Z849 1) 21),(B 257),(B 257)⟩⟩,⟨⟨(R u36 Z1830 36),(R u36 Z2028 36),Z2399,(R u65 Z19 65)⟩,⟨(R Z4139 u62 62),Z2223,Z896,Z3832⟩,⟨Z2365,Z591,Z3776,Z3427⟩,Z162⟩⟩⟩⟩,(B 257)⟩
    exact refute (finish_target 6 217 (init4 good) pNeg okNeg)
