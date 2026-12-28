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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s788477 : Store4 := (node (node (node (node (node (lf 155653) (lf 33538661834789) (lf 1974385) (lf 131953475846196)) (node (lf 86321931657363) (lf 106115691372703) (lf 1148553160883421374) (lf 86321931657363)) (node (lf 1318945) (lf 12396716465226540220432) (lf 3359031) (lf 1318945)) (node (lf 89464347826477860678565896) (lf 106389051217826615441096736) (lf 3285391) (lf 89464347826477860678565896))) (node (node (lf 2617319431) (lf 1499191) (lf 958515) (lf 131956428636256)) (node (lf 3691175955) (lf 35738356260913) (lf 3514795) (lf 3691175955)) (node (lf 106113677910169) (lf 6510288921) (lf 3227973) (lf 106113677910169)) (node (lf 11611185293) (lf 59930162274341) (lf 3383707) (lf 11611185293))) (node (node (lf 9740061023700435124228) (lf 35737953558569) (lf 2023607) (lf 9740061023700435124228)) (node (lf 31338296188949) (lf 1630279) (lf 3490073) (lf 31338296188949)) (node (lf 55528894308389) (lf 6241755165) (lf 3359063) (lf 55528894308389)) (node (lf 1450033) (lf 1612345847780524070) (lf 1245208) (lf 1450033))) (node (node (lf 10134659219) (lf 69823350956091) (lf 2048236) (lf 10134659219)) (node (lf 87421711769747) (lf 15906611405) (lf 3424553) (lf 87421711769747)) (node (lf 3691372583) (lf 8523604059) (lf 3490145) (lf 3691372583)) (node (lf 132503030833321) (lf 16175177957) (lf 1294366) (lf 132503030833321)))) (node (node (node (lf 1204359) (lf 33538661720085) (lf 111225898279995991999184944) (lf 123157516910646)) (node (lf 99516339658901) (lf 140200686117023) (lf 70926084087873) (lf 99516339658901)) (node (lf 53328528793625) (lf 7852466197) (lf 3506487) (lf 53328528793625)) (node (lf 163831125229612) (lf 106390194929469984315408416) (lf 3482023) (lf 163831125229612))) (node (node (lf 4764917767) (lf 11437260579666835947542) (lf 1666398940121808946) (lf 139654083887216)) (node (lf 84022336846697872777953286) (lf 96718788228421268288241696) (lf 3211529) (lf 84022336846697872777953286)) (node (lf 88521223381137) (lf 1794139) (lf 3244363) (lf 88521223381137)) (node (lf 4228259887) (lf 107598678076773038304034852) (lf 3539327) (lf 4228259887))) (node (node (lf 92919001391241) (lf 35737953542169) (lf 2015448) (lf 92919001391241)) (node (lf 84628054252200188107210760) (lf 745549) (lf 3244315) (lf 84628054252200188107210760)) (node (lf 10773348923201055662084) (lf 15101305037) (lf 3490135) (lf 10773348923201055662084)) (node (lf 35737416605737) (lf 7584161833) (lf 139648178307096) (lf 35737416605737))) (node (node (lf 1677893651) (lf 69823350956079) (lf 2089087) (lf 1677893651)) (node (lf 1286173) (lf 5436465167) (lf 3162411) (lf 1286173)) (node (lf 100616656707719) (lf 105785658228184424664121374) (lf 3391845) (lf 100616656707719)) (node (lf 1466419) (lf 15906676909) (lf 139648580960286) (lf 1466419)))) (node (node (node (lf 4630683653) (lf 93091568007182266614972436) (lf 132507192107241) (lf 1572928)) (node (lf 1237015) (lf 105015642808479) (lf 3227907) (lf 1237015)) (node (lf 53330676293661) (lf 1531287650886516756) (lf 3350935) (lf 53330676293661)) (node (lf 3288703013) (lf 1013431976714698912) (lf 3506547) (lf 3288703013))) (node (node (lf 7305658333200028598407) (lf 855784546461073558) (lf 2023603) (lf 7305658333200028598407)) (node (lf 100615582834823) (lf 12953567408) (lf 3391763) (lf 100615582834823)) (node (lf 123708011454621) (lf 12765696389844770185242) (lf 3211601) (lf 123708011454621)) (node (lf 7449468943) (lf 1044961022799544484) (lf 123154966773776) (lf 7449468943))) (node (node (lf 9961593105863934074886) (lf 4228341811) (lf 8523833435) (lf 9961593105863934074886)) (node (lf 720660063086346376) (lf 14631420108) (lf 3359007) (lf 720660063086346376)) (node (lf 125906229502117) (lf 1826911) (lf 3293533) (lf 125906229502117)) (node (lf 35737416572945) (lf 15638241449) (lf 100066027552796) (lf 35737416572945))) (node (node (lf 1946361877) (lf 69823216672815) (lf 14093889002893577273406) (lf 1946361877)) (node (lf 990878240020267148) (lf 14966989007) (lf 3309867) (lf 990878240020267148)) (node (lf 100067236438150) (lf 140202699612319) (lf 3359079) (lf 100067236438150)) (node (lf 3959873587) (lf 7584211023) (lf 1376296) (lf 3959873587)))) (node (node (node (lf 13221666949) (lf 12148162708) (lf 1085498367650955440) (lf 1867876)) (node (lf 2080579607) (lf 7084410014100092207262) (lf 3326211) (lf 2080579607)) (node (lf 53330676293649) (lf 188022394503190) (lf 3506497) (lf 53330676293649)) (node (lf 7315234853) (lf 1868003) (lf 3187075) (lf 7315234853))) (node (node (lf 13745036271621) (lf 1107989974220062870) (lf 958565) (lf 13745036271621)) (node (lf 1253401) (lf 6778626117) (lf 3375385) (lf 1253401)) (node (lf 1351717) (lf 6510321755) (lf 3391829) (lf 1351717)) (node (lf 16040452263) (lf 7449894983) (lf 92369177608216) (lf 16040452263))) (node (node (lf 44531361898505) (lf 35738221977645) (lf 2056411) (lf 44531361898505)) (node (lf 17044376608787) (lf 7315628109) (lf 3211559) (lf 17044376608787)) (node (lf 3154452519) (lf 6510338127) (lf 3375457) (lf 3154452519)) (node (lf 106114751783081) (lf 62129722662989) (lf 131951865233436) (lf 106114751783081))) (node (node (lf 1946329093) (lf 106115691405495) (lf 1148555360443678942) (lf 1946329093)) (node (lf 86441664369572614550765582) (lf 53331750412305) (lf 3391797) (lf 86441664369572614550765582)) (node (lf 26940786663433) (lf 53332690051105) (lf 3506535) (lf 26940786663433)) (node (lf 12550840499) (lf 8523735119) (lf 105565196386356) (lf 12550840499))))) (node (node (node (node (lf 141838207991812) (lf 33538661834773) (lf 62129856946225) (lf 139650057355316)) (node (lf 99516071190675) (lf 140200686117047) (lf 70927023743073) (lf 99516071190675)) (node (lf 18144022470681) (lf 132506252353743) (lf 3408183) (lf 18144022470681)) (node (lf 792726454291169416) (lf 106390194929471084095537184) (lf 3375473) (lf 792726454291169416))) (node (node (lf 4764803079) (lf 31339772698647) (lf 1007715) (lf 139653010145376)) (node (lf 2080563207) (lf 35738356260897) (lf 3547567) (lf 2080563207)) (node (lf 123705863954585) (lf 6510288921) (lf 3260741) (lf 123705863954585)) (node (lf 15906218149) (lf 107598678076773038304280644) (lf 3408255) (lf 15906218149))) (node (node (lf 92918464454791) (lf 35737953558553) (lf 17114783927) (lf 92918464454791)) (node (lf 84628054144109948558278664) (lf 647239) (lf 3522841) (lf 84628054144109948558278664)) (node (lf 55528088969221) (lf 12839366271999406604316) (lf 3408215) (lf 55528088969221)) (node (lf 35737416622121) (lf 1908841) (lf 123155503644696) (lf 35737416622121))) (node (node (lf 14161191059) (lf 35738356211759) (lf 2048220) (lf 14161191059)) (node (lf 102815008792731) (lf 1695823) (lf 3457321) (lf 102815008792731)) (node (lf 3691307015) (lf 6376087583) (lf 3514795) (lf 3691307015)) (node (lf 106114751766673) (lf 16175177933) (lf 123155906297886) (lf 106114751766673)))) (node (node (node (lf 9798992004) (lf 93089501971846011145191444) (lf 111225898279995991998988336) (lf 125356540198966)) (node (lf 99516071190661) (lf 105015911309471) (lf 3162371) (lf 99516071190661)) (node (lf 53330676293663) (lf 6241689621) (lf 3522871) (lf 53330676293663)) (node (lf 1433773) (lf 123710025179297) (lf 3359091) (lf 1433773))) (node (node (lf 4765048839) (lf 11437233557518980268054) (lf 2056439) (lf 4765048839)) (node (lf 100615582834835) (lf 96718788228421268288176160) (lf 3326217) (lf 100615582834835)) (node (lf 106113677893785) (lf 6376104027) (lf 3260747) (lf 106113677893785)) (node (lf 7449485359) (lf 130307766132901) (lf 98965710602256) (lf 7449485359))) (node (node (lf 95118293082253) (lf 31339638497305) (lf 16510681304) (lf 95118293082253)) (node (lf 84628054252200188107194376) (lf 745551) (lf 3277083) (lf 84628054252200188107194376)) (node (lf 99517413531813) (lf 15101304989) (lf 3539287) (lf 99517413531813)) (node (lf 26941055115281) (lf 62129454227497) (lf 86871887822876) (lf 26941055115281))) (node (node (lf 29139004465171) (lf 69823350956063) (lf 69827243532351) (lf 29139004465171)) (node (lf 51129237069845) (lf 6375989319) (lf 3195179) (lf 51129237069845)) (node (lf 100617059360903) (lf 140202833862875) (lf 3457381) (lf 100617059360903)) (node (lf 3691421747) (lf 1080994217999302828) (lf 98967321215016) (lf 3691421747)))) (node (node (node (lf 4630814725) (lf 93091568025196665124454420) (lf 132507192107185) (lf 123158187999296)) (node (lf 30238247673875) (lf 140200551833775) (lf 3252619) (lf 30238247673875)) (node (lf 35736342700049) (lf 188022797303878) (lf 3375425) (lf 35736342700049)) (node (lf 4094042157) (lf 1013431976446263456) (lf 3539315) (lf 4094042157))) (node (node (lf 1122313) (lf 1107989974220161190) (lf 2056371) (lf 1122313)) (node (lf 100615985488019) (lf 12953567392) (lf 3522835) (lf 100615985488019)) (node (lf 106113677861009) (lf 14967087323) (lf 3293521) (lf 106113677861009)) (node (lf 11879702695) (lf 7449944135) (lf 139647641436176) (lf 11879702695))) (node (node (lf 87420906365063) (lf 12819325083) (lf 8523833403) (lf 87420906365063)) (node (lf 972865490711134356) (lf 6241787981) (lf 3522847) (lf 972865490711134356)) (node (lf 1026915284316102788) (lf 6510338139) (lf 3342685) (lf 1026915284316102788)) (node (lf 62126769446953) (lf 16175145129) (lf 1277980) (lf 62126769446953))) (node (node (lf 1677893637) (lf 69823216672799) (lf 14093889002892771967038) (lf 1677893637)) (node (lf 990879889489035404) (lf 16040845519) (lf 3326251) (lf 990879889489035404)) (node (lf 1384489) (lf 140202699514015) (lf 3408231) (lf 1384489)) (node (lf 3691405331) (lf 7584210991) (lf 125355600674856) (lf 3691405331)))) (node (node (node (lf 13221798021) (lf 99517749035156) (lf 1085497268139327664) (lf 1966192)) (node (lf 1677910023) (lf 9371810785588751483038) (lf 3350935) (lf 1677910023)) (node (lf 88521357631641) (lf 1777753) (lf 3522881) (lf 88521357631641)) (node (lf 7315365933) (lf 1876069) (lf 3219847) (lf 7315365933))) (node (node (lf 22541666164741) (lf 35737953558581) (lf 7852564533) (lf 22541666164741)) (node (lf 18143619768341) (lf 6778560517) (lf 3408153) (lf 18143619768341)) (node (lf 29140078370853) (lf 6241869853) (lf 3473749) (lf 29140078370853)) (node (lf 12819226767) (lf 7449665575) (lf 98966247473176) (lf 12819226767))) (node (node (lf 6493974569610265067656) (lf 35738221977629) (lf 2056379) (lf 6493974569610265067656)) (node (lf 50029859676187) (lf 15906513101) (lf 3227943) (lf 50029859676187)) (node (lf 30239321546759) (lf 8523620447) (lf 3408225) (lf 30239321546759)) (node (lf 106114751783057) (lf 62129722662957) (lf 139648446742556) (lf 106114751783057))) (node (node (lf 3557007381) (lf 106115691405471) (lf 1148555360443678910) (lf 3557007381)) (node (lf 8191075032088930599054) (lf 62128917192781) (lf 3473717) (lf 8191075032088930599054)) (node (lf 89464347826477860678582308) (lf 53332555735073) (lf 3539303) (lf 89464347826477860678582308)) (node (lf 12148170899) (lf 8523735087) (lf 1474612) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 29140480991253) (lf 62129856716849) (lf 105565330604086)) (node (lf 99516339626131) (lf 106115691307167) (lf 70927023743041) (lf 99516339626131)) (node (lf 53328528793629) (lf 123709085573265) (lf 3424567) (lf 53328528793629)) (node (lf 1044928033423917192) (lf 106390194929471084095471648) (lf 3408241) (lf 1044928033423917192))) (node (node (lf 1543626759) (lf 34638307680295) (lf 1007667) (lf 131956697071716)) (node (lf 3691241495) (lf 35738356162593) (lf 3383707) (lf 3691241495)) (node (lf 106113677910161) (lf 15101272217) (lf 3162443) (lf 106113677910161)) (node (lf 1433647) (lf 107598678076773038304280612) (lf 3441023) (lf 1433647))) (node (node (lf 92919001325703) (lf 31339772715033) (lf 16510681304) (lf 92919001325703)) (node (lf 84628054252200188107210772) (lf 581639) (lf 3162395) (lf 84628054252200188107210772)) (node (lf 55528894341157) (lf 15101305051) (lf 3424599) (lf 55528894341157)) (node (lf 26941189333009) (lf 7584161893) (lf 125354526933016) (lf 26941189333009))) (node (node (lf 7748434236364146507923) (lf 35738356211743) (lf 16779149532) (lf 7748434236364146507923)) (node (lf 981886983818403986) (lf 5436465223) (lf 3506473) (lf 981886983818403986)) (node (lf 10846928735012546469894) (lf 8523604047) (lf 3539297) (lf 10846928735012546469894)) (node (lf 132504104607917) (lf 16175177901) (lf 125354929586206) (lf 132504104607917)))) (node (node (node (lf 1409359877) (lf 93091568025198314593337380) (lf 111225898279995991730552880) (lf 131953610063926)) (node (lf 99516339626117) (lf 140200551866551) (lf 3187075) (lf 99516339626117)) (node (lf 35736342732825) (lf 1531287651155116100) (lf 3277119) (lf 35736342732825)) (node (lf 1532077) (lf 123709890961569) (lf 3391859) (lf 1532077))) (node (node (lf 11208302727) (lf 11437260579666835849238) (lf 2023651) (lf 11208302727)) (node (lf 87421443301511) (lf 96718788228421268019740704) (lf 3244303) (lf 87421443301511)) (node (lf 123705863938201) (lf 8255152219) (lf 3293515) (lf 123705863938201)) (node (lf 4228243495) (lf 1062977070778040516) (lf 100065222246416) (lf 4228243495))) (node (node (lf 17043571204103) (lf 35737953443865) (lf 1900760) (lf 17043571204103)) (node (lf 119307280507029) (lf 181425459019852) (lf 3293467) (lf 119307280507029)) (node (lf 99517145063557) (lf 14832738461) (lf 3359067) (lf 99517145063557)) (node (lf 35737416605713) (lf 16175145189) (lf 92369446043676) (lf 35737416605713))) (node (node (lf 1946329107) (lf 69823216705591) (lf 14093889002893577404510) (lf 1946329107)) (node (lf 33537319477269) (lf 7449731143) (lf 3244331) (lf 33537319477269)) (node (lf 100067236446375) (lf 123710025097375) (lf 3506533) (lf 100067236446375)) (node (lf 3959857203) (lf 1957999) (lf 100066832859176) (lf 3959857203)))) (node (node (node (lf 11074117765) (lf 93091568025198314593222676) (lf 132507192074417) (lf 139650862661696)) (node (lf 1677910035) (lf 140200551833759) (lf 3260675) (lf 1677910035)) (node (lf 53328528744465) (lf 1540282755513368598) (lf 3408193) (lf 53328528744465)) (node (lf 7315267629) (lf 1013430876934635680) (lf 3252619) (lf 7315267629))) (node (node (lf 13745036271623) (lf 1107989974220161174) (lf 1859763) (lf 13745036271623)) (node (lf 100615985488007) (lf 106115624206496) (lf 3178773) (lf 100615985488007)) (node (lf 123708011454617) (lf 14967070931) (lf 3342673) (lf 123708011454617)) (node (lf 12819243183) (lf 7449944103) (lf 85772107743256) (lf 12819243183))) (node (node (lf 113810124955783) (lf 16845889723) (lf 8255135803) (lf 113810124955783)) (node (lf 972865490711134344) (lf 6241755205) (lf 3178789) (lf 972865490711134344)) (node (lf 1368103) (lf 69825498701915) (lf 3211615) (lf 1368103)) (node (lf 62125695639569) (lf 131957033566376) (lf 123155772080156) (lf 62125695639569))) (node (node (lf 3556974613) (lf 96111964126363120197550110) (lf 14093884496544365527102) (lf 3556974613)) (node (lf 86441664369572614550798358) (lf 1712209) (lf 3277107) (lf 86441664369572614550798358)) (node (lf 22542605918217) (lf 1008928926708908190) (lf 3424615) (lf 22542605918217)) (node (lf 11289668611578937106450) (lf 69826572574799) (lf 139649252048936) (lf 11289668611578937106450)))) (node (node (node (lf 1105927) (lf 99517749035156) (lf 1007733) (lf 2080894)) (node (lf 3691192343) (lf 9371806279240076607646) (lf 3416479) (lf 3691192343)) (node (lf 106113677910173) (lf 794713) (lf 3547567) (lf 106113677910173)) (node (lf 11879686309) (lf 55531981545509) (lf 3416479) (lf 11879686309))) (node (node (lf 22541666230281) (lf 31339772813353) (lf 958517) (lf 22541666230281)) (node (lf 13745439023113) (lf 1459221259950268420) (lf 3424537) (lf 13745439023113)) (node (lf 55528357437477) (lf 6510321741) (lf 3490133) (lf 55528357437477)) (node (lf 16040583343) (lf 1612349146718289990) (lf 100065759117336) (lf 16040583343))) (node (node (lf 1543675923) (lf 1564735) (lf 17114816699) (lf 1543675923)) (node (lf 10404369013426501156891) (lf 14832738501) (lf 3375401) (lf 10404369013426501156891)) (node (lf 3691323431) (lf 6510338079) (lf 3440993) (lf 3691323431)) (node (lf 132504104607919) (lf 1639371844329504812) (lf 98966650126366) (lf 132504104607919))) (node (node (lf 3556941829) (lf 140200686117051) (lf 1148555360443547838) (lf 3556941829)) (node (lf 8191210140627843104918) (lf 62128917192721) (lf 3506485) (lf 8191210140627843104918)) (node (lf 89464347826474012186542088) (lf 70925010313249) (lf 3178861) (lf 89464347826474012186542088)) (node (lf 12550856883) (lf 140203907735727) (lf 123157382692916) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 31339638464533) (lf 62129722499121) (lf 1490998)) (node (lf 86321931657349) (lf 140200686117039) (lf 70927023611969) (lf 86321931657349)) (node (lf 35736342749209) (lf 14631461010) (lf 3473719) (lf 35736342749209)) (node (lf 1044931881915941000) (lf 106390194929471083827036192) (lf 3457393) (lf 1044931881915941000))) (node (node (lf 2617434119) (lf 11437260579666835947558) (lf 811059) (lf 139653278580836)) (node (lf 3691175943) (lf 96718788228421268288241712) (lf 3178761) (lf 3691175943)) (node (lf 123708011454623) (lf 15034163352) (lf 3195211) (lf 123708011454623)) (node (lf 3288719399) (lf 107598678058756990325784612) (lf 3506559) (lf 3288719399))) (node (node (lf 92919001325701) (lf 35737953542185) (lf 2015464) (lf 92919001325701)) (node (lf 84628054252196339615170568) (lf 647245) (lf 3195163) (lf 84628054252196339615170568)) (node (lf 55528894275589) (lf 14832853149) (lf 3473751) (lf 55528894275589)) (node (lf 62126769446959) (lf 7047258153) (lf 131951596797976) (lf 62126769446959))) (node (node (lf 1220629) (lf 69823350956087) (lf 1933532) (lf 1220629)) (node (lf 981886983952621714) (lf 7449747535) (lf 3522857) (lf 981886983952621714)) (node (lf 100617059377319) (lf 8523603999) (lf 3375461) (lf 100617059377319)) (node (lf 132504104607913) (lf 15906676941) (lf 131951999451166) (lf 132504104607913)))) (node (node (node (lf 4630585349) (lf 93091568025198314593337364) (lf 111225898279994892218925104) (lf 139650191573046)) (node (lf 702645114753925252) (lf 140200551866527) (lf 3195139) (lf 702645114753925252)) (node (lf 53328528777241) (lf 1531287651155116052) (lf 3326271) (lf 53328528777241)) (node (lf 12483674284) (lf 1013431976714764448) (lf 3424627) (lf 12483674284))) (node (node (lf 11208417415) (lf 11437260579116744491030) (lf 2023635) (lf 11208417415)) (node (lf 100615985504407) (lf 96718788228420168508112928) (lf 3326223) (lf 100615985504407)) (node (lf 106113677893777) (lf 6241869851) (lf 3342667) (lf 106113677893777)) (node (lf 7449600047) (lf 1062977070778040484) (lf 1179664) (lf 7449600047))) (node (node (lf 43432789811215) (lf 4228358203) (lf 2056315) (lf 43432789811215)) (node (lf 119307817394325) (lf 1794255) (lf 3326235) (lf 119307817394325)) (node (lf 125906229469349) (lf 1008927827197264028) (lf 3277149) (lf 125906229469349)) (node (lf 62126769446957) (lf 132506789388457) (lf 98966515908636) (lf 62126769446957))) (node (node (lf 3556941843) (lf 69823216705567) (lf 14093889002893577404478) (lf 3556941843)) (node (lf 121506840682645) (lf 7449731087) (lf 3260715) (lf 121506840682645)) (node (lf 95668787273862) (lf 140202833862815) (lf 3539301) (lf 95668787273862)) (node (lf 3557187603) (lf 8523751535) (lf 105564391079976) (lf 3557187603)))) (node (node (node (lf 11074183301) (lf 12148162724) (lf 132507057856689) (lf 1835104)) (node (lf 30238650343447) (lf 140200551768223) (lf 3293443) (lf 30238650343447)) (node (lf 53330676293657) (lf 188022797303830) (lf 3440961) (lf 53330676293657)) (node (lf 4094009381) (lf 827491) (lf 3449251) (lf 4094009381))) (node (node (lf 22541666164743) (lf 1107986125593821334) (lf 1126035161941164210) (lf 22541666164743)) (node (lf 711652314142883974) (lf 12953452704) (lf 3211543) (lf 711652314142883974)) (node (lf 123708011454609) (lf 1810525) (lf 3375445) (lf 123708011454609)) (node (lf 12819226791) (lf 7047012391) (lf 86871619387416) (lf 12819226791))) (node (node (lf 113811198828687) (lf 35738222026805) (lf 2089211) (lf 113811198828687)) (node (lf 972865490711117960) (lf 7315497029) (lf 3227941) (lf 972865490711117960)) (node (lf 30239724216359) (lf 53332690034719) (lf 3318163) (lf 30239724216359)) (node (lf 62126769446929) (lf 1941613) (lf 125354795368476) (lf 62126769446929))) (node (node (lf 29139004465157) (lf 96114251527134608856825886) (lf 140204310388927) (lf 29139004465157)) (node (lf 86441664369572614550798350) (lf 62128917192783) (lf 3375413) (lf 86441664369572614550798350)) (node (lf 57727112241189) (lf 1843297) (lf 3457383) (lf 57727112241189)) (node (lf 12282405043) (lf 69826572574767) (lf 100067638165556) (lf 12282405043)))) (node (node (node (lf 1543577607) (lf 12148048020) (lf 958563) (lf 125359358771296)) (node (lf 2080563219) (lf 1581121) (lf 3449251) (lf 2080563219)) (node (lf 123705863954589) (lf 729113) (lf 3178821) (lf 123705863954589)) (node (lf 15906250925) (lf 57731139018789) (lf 3359103) (lf 15906250925))) (node (node (lf 9739988966106397196292) (lf 31339772813337) (lf 2089207) (lf 9739988966106397196292)) (node (lf 18143619768329) (lf 13691822212) (lf 3473689) (lf 18143619768329)) (node (lf 29139809902597) (lf 6510321693) (lf 3539285) (lf 29139809902597)) (node (lf 16040452239) (lf 1612349146718289958) (lf 105563317338136) (lf 16040452239))) (node (node (lf 10109040946669330530323) (lf 35738356244535) (lf 16779149532) (lf 10109040946669330530323)) (node (lf 10404369013426366930962) (lf 15906480325) (lf 3408169) (lf 10404369013426366930962)) (node (lf 2751782919) (lf 69825498701855) (lf 3473761) (lf 2751782919)) (node (lf 106114751766697) (lf 1639370194458083372) (lf 100066161770526) (lf 106114751766697))) (node (node (lf 83417800140907063963435012) (lf 106115691372719) (lf 1148555359906676926) (lf 83417800140907063963435012)) (node (lf 8191210140627843072142) (lf 12396644407632502292496) (lf 3522869) (lf 8191210140627843072142)) (node (lf 89464347826477860678582280) (lf 106390194929471084095537232) (lf 3309933) (lf 89464347826477860678582280)) (node (lf 1482805) (lf 131957436039342) (lf 125356405981236) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ae16183590625 0x8c611884310471 0x8e625e85970ab9 0x63a2aec1f70469) (w 0x15a213ec27d050e 0x15a62c282878b3a 0x7ac21e8075041d 0x18be2d085408c5b)) (q (w 0x12e4318c5a10a01 0x1d40f580c50452 0x9c40ab82268c67 0x135427681490312) (w 0x122c248848d0926 0xc7c06246358006 0xfbc2374637813a 0x18bc25c4639890a))) (q (q (w 0x8a231ec3170c77 0x16942848471084a 0x15142a4849f0942 0x2940f58228893f) (w 0x20c045800a8c7f 0x190e2d0859e8c83 0x352322c49f062d 0xa140c746478246)) (q (w 0xc9430b427b84f6 0x118a324c5c1050b 0x168429b464b88ae 0x1452327c5410c9b) (w 0x4842f146518b3a 0x16842ac4653826a 0x10a232bc59f0cab 0x151a2c5c4a50b16)))) (q (q (q (w 0x13da32cc5770b12 0xa54118465b8c62 0x110c14a82348cbb 0x19862ce85388cbf) (w 0x19542a046638ab6 0x1582332c3130cab 0x194427c45618ac6 0x199e22b84608ca3)) (q (w 0x144a334c26708e1 0x166c263466b8b42 0x2a625b80a8898f 0x63a25bc4310431) (w 0x10fc223466d83be 0x19c60f382b68cdf 0x82a339c501044d 0x160a105c2150842))) (q (q (w 0x110422542158b42 0x19d61f084668897 0x85a33bc43308c1 0x155c2964679829e) (w 0x19ee0c482cd09e2 0x118a33ec4410891 0x126c279467f866e 0x110c11a44f38312)) (q (w 0x1a0e0b482308d03 0x1a160a5827d0561 0x63a018c1690061 0x6740c7468788b6) (w 0x1a2e2ce84f88d13 0xf8e1a683e308cd 0x1a3629e856309f9 0x8ec188868f8422))))) (q (q (q (q (w 0x14ea348c43d03d6 0xc44349c56b0b12 0xa340c74695874e 0x19ae335859e851b) (w 0x17e229ec5630a79 0x178a34bc5fd026a 0x119a34cc12d0236 0x16842b8469b87ae)) (q (w 0x1a7e22884708d3b 0x622350c443046d 0x10fc22444f189e2 0x85610a859e8d47) (w 0x106a352c34b08c5 0x118a0f0c3e503c2 0x7dc10c441b8856 0x1aa609582b68d4f))) (q (q (w 0x138627085970a2d 0x142425085490625 0x1286133835b044e 0x16942a2c5970a89) (w 0x109433483130d57 0xab2250c35b0942 0x11e2356c10b04d6 0x165c28246af88ae)) (q (w 0x11c411385058b4a 0x1ace2ca84908d63 0x14a235ac00309da 0x1ace16680030d66) (w 0xc4a35bc5950a51 0x7ac11346b986b6 0x126235ec23b0d77 0x15841bf44998936)))) (q (q (q (w 0x1afe2b185488937 0x5040bd46c18a12 0x63a362c3cb0d87 0x23435346c783fa) (w 0x1af613386bc8d93 0x10f419f807b061d 0x128624384a08d97 0xe0a366c2790565)) (q (w 0x198c1c146658cca 0x83c32882a88cc7 0x1b4632a83828d9f 0x8aa22ec45d031d) (w 0x128c26146d38d82 0x1b5608e82b68987 0x173a36bc2fd070d 0x124400146d980e2))) (q (q (w 0x129433944918926 0xc3c32786b88927 0x6dc0d982b0894b 0x14e629c830e8ce7) (w 0x3f236dc1b30569 0x7dc10b40e381c6 0x139e25184e681fb 0x89c285c4a30a15)) (q (w 0x8fc0f582108dbb 0x128c27f46df80ea 0x13fe15d86188947 0x3f235ac6b50311) (w 0x13b40c446e182a2 0x14a629482cc89db 0x157c2c3c5890b0d 0x1b8e1c4840f0abf)))))) (q (q (q (q (q (w 0x13e627c859d0975 0x174a362c1d30d89 0x5c10c46e580e2 0x10f403a82108dcf) (w 0x1b6603a86d88dd3 0xeba375c2fd0b5d 0x25c11646ed87d2 0x1bbe2128470812f)) (q (w 0xa378c6610975 0x25a245c48d0916 0x127429c409784e6 0x12762c484e2891b) (w 0x18ec18c44e3897e 0xc6229cc09d0c6e 0x128c374463b8da6 0xc3c37880c48dd3))) (q (q (w 0x181412685ec8de7 0x90c12285ee8deb 0x123428145ef8dea 0x145c2cb84bc8deb) (w 0x8b228bc0c5097b 0x1b4435c46f784ca 0x115c23d46d186b6 0x13162cc84c48df3)) (q (w 0x1292032c0e100c9 0x38603d843d067e 0x140437dc5a109b9 0x8bc36083188a03) (w 0x11b410a84088dfb 0x196e32d820e8dff 0xaba380c4e702f5 0x9ac23845178a2e)))) (q (q (q (w 0x2bc11a470386ce 0x84421383a48e0b 0x14e618f85388e0f 0xadc046819d02a5) (w 0x1c260988219042e 0xadc15881270539 0x54c0ce818b031a 0x11d214ec219002e)) (q (w 0x1c361de870b8846 0x23a387c24b0bf5 0x5c03081510e12 0x7dc0c7821901fa) (w 0x8cc308827904fe 0x110438781f7046e 0x1742388c0b902e6 0xeac10b471380e2))) (q (q (w 0x10ac218871588c2 0x23a38bc44d0892 0xfa413e471980c2 0x1c6e22b84610566) (w 0x1184219819d042d 0x1c44303419d833e 0xfbc2364711848a 0x85610a840c8e3b)) (q (w 0x192a38fc5970b49 0x49c1594721871a 0x7dc37380fc8e47 0x150637d85408dcf) (w 0x193e18b864f061d 0x5ba392c03d0b5d 0x63a393c67302e6 0x864047870902a2))))) (q (q (q (q (w 0x157413c81f701fa 0x24002802f02d6 0x110405c81730e4e 0x1c261b7847c82d7) (w 0x1c44308816b0e1d 0x5b6339816c82d7 0x6340fc8153042d 0x5ac0b685ee831b)) (q (w 0x19ea0b5c1730e22 0x11220b6c3f907f6 0x22410c43fb864a 0x11d4212822e8ce7) (w 0x165c2c485a50a0e 0x1022387c5750aee 0x15e41e045698ad2 0x15262a484270ac6))) (q (q (w 0x15e622683770c91 0x7940ee86cd031d 0x152437e46cd856e 0x192422445498632) (w 0xa72388c3770dfb 0xefa14ec2170e2e 0x5cc14e470f8e1e 0x110421f8431064a)) (q (w 0x1a4c1d1429d8bf6 0x170411e829c8e4f 0xf5c230429d82d6 0x110414e86068e53) (w 0x1c7e38f8574853b 0x167a395c4410c0d 0x10ac230459f8c9a 0x15de2c485768c9b)))) (q (q (q (w 0x15c214ec29d0c21 0xa7422445718df6 0x5ae0b585c1064a 0x87a14ec5890ad5) (w 0x78c13d456b8112 0x8622c4c2b3056e 0x1cb623186fb8866 0xc34188833700ce)) (q (w 0x10cc39483a88e5f 0x1ca610f82190272 0x1cc61f5819f056d 0x118423182e1071a) (w 0x1cd613c818e8e67 0x1182355c6ab062d 0x6d4344473787c2 0x86410f81f90d13))) (q (q (w 0x10d410b4739856e 0x1cee16d8394886b 0x8ca24cc4990005 0x19f236dc27f0db6) (w 0x7542d9473d864a 0xa4c146473f8c52 0x11ec0dc8232851b 0xa4e22184570526)) (q (w 0x7dc2ae81b7046d 0x19ae3358472836f 0x1d0624283ef0556 0x10ac22d81b7031d) (w 0x1d161cb83be8e87 0x11040b582410c0d 0x97411847478892 0x147428d474982aa))))))) (q (q (q (q (q (q (w 0x110c146855c8a37 0x1d1e19287468e97 0x10da3a6c45d08f5 0x7542d7474f80c6) (w 0x192422641d58c36 0x1d4e01782328ea3 0x1c4238fc71f08e5 0x9042de87118882)) (q (w 0x5ae0b5824d0e8e 0x134a2bac5970ae9 0x70415b44d38a3a 0xb3435b85208e8f) (w 0xa3c23e4521857a 0xaca22ec45d031e 0x10ac24046b78e72 0x6840a9447f88fe))) (q (q (w 0x11042ae4015802a 0x120622084468343 0x1b7a2aec23f0c59 0xc7435c462d887a) (w 0x1c1622087048dbf 0x1bda362c2470d89 0xc7425246f7814a 0x4960928588894b)) (q (w 0xa2c4c23f0c65 0x123c0014497892e 0xe24a8002891f 0x17a24ac4b100bd) (w 0x13a40c4405f8966 0x12ce27581888963 0x7d20c4c4ef0311 0x149416641f589ea)))) (q (q (q (w 0x13ae29382cc89d3 0xb32277c52b0599 0x14bc16644f58a5a 0xcc62a68330859b) (w 0x10a2292c58d0851 0x164c21445278b1e 0x10a62c884288a57 0xcc2268c5a109a1)) (q (w 0x167424a43318b42 0x14962ce8524892b 0x1302293c5970a4d 0x147402f44c18ac6) (w 0x12c62cc84b080bf 0x123a274c59909d1 0x166c259448f8b36 0x13ae2cd84ea8967))) (q (q (w 0x136a26bc59509ad 0x160429144db8b2a 0xe2c080028a3b 0x13ba0c4c5810311) (w 0x155c26644ef8b02 0x148e2ab8532899b 0x125a296c5570aa1 0x155c27a44978aae)) (q (w 0x143e288850e89eb 0x133a257c511095d 0x144425544cf8a22 0x38618e80e08957) (w 0x1ad2288c1410e0d 0x4fc297c1ef03da 0x8a2299c20b041e 0x8a22a6c265014a))))) (q (q (q (q (w 0xa3434045518a16 0x11f40de82988aaf 0x86a14cc4570d5e 0x2a2b1c1f7029a) (w 0x196c31f458182d2 0x1636132823b03d6 0x2ae05880ab0015 0x163e30d81d70b5d)) (q (w 0x164627d829d0749 0xacc0ed81e30e69 0x13840bd4593856e 0x165600b821689c3) (w 0x63c0c6c18d03f2 0xadc159819d036a 0x139c0c041b58d6e 0xb840d183ea8b2f))) (q (q (w 0x10c42308463042e 0x198418845998856 0x118c0cf86868b37 0x57c35a459d88ce) (w 0x115c23e45a182b2 0x5c0d181528c67 0x118c21982170432 0x63410c401788ce)) (q (w 0x76c0c7418d83f2 0xd5434f41e383c6 0xbdc17d82cc8cb7 0x1a1e0ae87448d03) (w 0x16b21abc3570705 0x15fc1ef41e383c6 0xde418743df89ea 0x196c32b83828aff)))) (q (q (q (w 0x8a234fc33906aa 0x24e049870783e6 0xe0a39ac3390619 0x1a6a1aac33906aa) (w 0xce41ab4739866e 0x1d56246855a86af 0xd7c23947578706 0xb84231475984e6)) (q (w 0xe861d0840e8eb7 0xef2207c15b0455 0x16a3aec39707de 0xe22025c0530096) (w 0x9bc238405b85f6 0x9dc0c4850c84df 0x6ac2374189849e 0x15f41ee42778352))) (q (q (w 0x9b4113438989d2 0xf760ca83dc89d3 0x18ca0f8c1f109d1 0xa41e044e9852a) (w 0x6ac0d387448a1b 0xec03980ca8ebf 0x1436013850c8077 0x1d8616582c90601)) (q (w 0x1d8e29480690921 0x87610e843308c5 0x117a16cc2d90745 0xf940a9476587ae) (w 0x12fc24e817e8ecf 0x1da612e8470897f 0x11ba1d4c1390751 0xf94333476b88a6)))))) (q (q (q (q (q (w 0x70c0e484f08edb 0x98422984708edf 0x12f406547718cf6 0x19ae33582ac897b) (w 0x7940ee827d0e99 0x1a1c17683c083bb 0x7960ae8397078e 0x54a1e0c25d0561)) (q (w 0xab23a6c0fd0dce 0x138c0be44bd897a 0x63c1f284608ee7 0x15ee285857a8eeb) (w 0x1a9a249c49309b9 0x1db413e477780ce 0x1dee077808e8ef3 0x8623bec55b0701))) (q (q (w 0x6f41ff45958b2a 0x1d6e3ad86668eff 0x195e1c1865708d9 0x11ea3c0c377064d) (w 0x11223c1c3fd052e 0x1e1e2208785864e 0x1d3423081a301f9 0x9ac335478988ae)) (q (w 0x1d9c10b478b86be 0x10ac21884610b2a 0x98c0b082268ecf 0x1e3e29285a28f1b) (w 0x1be23c8c3ff08f5 0xa0c15947938886 0x1e5e2d384728f2b 0x1a8a016c02d02dd)))) (q (q (q (w 0x195418b4799864a 0x199a3cdc3830cab 0x104e37c82b10826 0x1e7610c84310891) (w 0x1b8e0eb82fd0dc5 0xd7c3cfc3ef08e5 0x1d9c2cc47a184d6 0x1e8e22487170ecf)) (q (w 0x147e245851f0579 0x111a3cbc6bf0f2d 0x1d4c0d047a5879a 0xe1a3a9c1f70882) (w 0x6e41ff46558caa 0xffe3bc84128373 0x2a3bcc02f02dd 0x8d41198061005e))) (q (q (w 0xf8432687a4805f 0xef632c83bc8c9b 0x10fc3194315862a 0x1ea631783188f4f) (w 0x1a223d5c3670c9d 0xc42344c0fd04f2 0x4dc2c947ad8e4e 0xe5c1e283a48f5f)) (q (w 0x1ece195830e8f63 0x3123dac09d0631 0x111a3dbc243022e 0x4441c147b98786) (w 0xc741ad8487067e 0x1ef6346820e8f77 0x6fe23f81bf01fd 0x1e6a23fc62f0d71))))) (q (q (q (q (w 0x416052835d020a 0x1aa23dfc07b041d 0xfa433347c183ce 0x1f1622b86a48f87) (w 0x15ba2a8c5510a95 0x115c3c147018e02 0x1f2603885388f8f 0x1f2e2c584f7041d)) (q (w 0xe3a3e6c3250899 0x1dfc23e47cf823e 0x119a3bfc43f08f2 0x1ef4188473b8e76) (w 0x1f4613382288f7b 0x11223e9c15d0459 0x74c20647d58ece 0x99c243849e8faf))) (q (q (w 0xf4c223449f86b6 0x1f6e1f7866a8fb3 0xe8e1d183370ec9 0x1d960a780830435) (w 0x1ad23eec0750c6d 0x1e34115825f00ba 0x7e410b47df844e 0x76433647e1829e)) (q (w 0x9b4138867a8cdb 0x1b5e24186d684e3 0x12623f1c067096d 0x3923f2c06f00fa) (w 0xa343c940e584a6 0x87c07782b684a7 0x1f9e297820e8f27 0x522072c0e501f5)))) (q (q (q (w 0x125c26b80a7081e 0x11c207dc4f109da 0x1d3a207c5270b4a 0x1b9c047425584aa) (w 0xf40e884bc89af 0x22c2b141d1849a 0x32e01e80ca897b 0x149e2838577077d)) (q (w 0x158e1a483eb08c1 0xaca369c6d3062d 0x1c7c1df474f8242 0xb7e16f82be8e3f) (w 0xe5202dc33d00b5 0x1a3418742f185e2 0x6e00d82be8fd3 0x1d7215fc3490e75))) (q (q (w 0x12143d0473b878a 0x1d6e22b875a8ebb 0x166a3d0c23f0fb9 0x42c3c5459b887a) (w 0x74608981d08f17 0x1952288c43b0a21 0x10fc3d2465586b6 0x7ee0fd87648fbb)) (q (w 0x1e2a343c3c70d0d 0x121c32a4765890e 0x1e2e0a580fc8cab 0x1dee00280090ef5) (w 0x1fae19c833d0599 0xe5c0a0843b074d 0x1fbe1a586748fdb 0x1ad23f8c7250b81)))))))) (q (q (q (q (q (q (q (w 0x6a4127805d0a1a 0x8ac0bd8211041a 0x142c27384a30d76 0x8320d4c15d03d6) (w 0x128c0d4817b0326 0x64e0ae81eb09ce 0x1d7c0d7849302f5 0x6a6343815d078e)) (q (w 0x44286805d092d 0x18c410883a70456 0x137c26e868b050e 0x5041cb81eb0876) (w 0x8420d7c15d078e 0x7ac2518193001a 0xb5c20183dc801b 0x342b783a7074a))) (q (q (w 0x15f40d7817d02f6 0xf1c21d84f10962 0x7ac0d4839702ba 0xe220c9c6870282) (w 0x115429541a985ae 0x100c0ca81930352 0x342b783a7074a 0x5ec34381e50876)) (q (w 0xe5c0ae83c702fa 0x6560a38210801b 0x8aa0d4c68d0415 0x10ac22341af82ba) (w 0x47c07341e588c6 0x54c07880f3000e 0xc943ce4015802a 0x11641a3846281cf)))) (q (q (q (w 0xebc16e801a81e3 0x6e1f08675075a 0x13a2079c3d30901 0x18f4062424f8886) (w 0xeb616186b285bb 0xf7618b8313012a 0xda6275855506d1 0x100e05081f30455)) (q (w 0x1fe24584b500fd 0x124e1ae835b0bd1 0x12c60528367062d 0xe3a25ac2fd0c35) (w 0x29c03f42f185e2 0x1c22274c09d0142 0xa1c288452b8512 0x85423945558946))) (q (q (w 0xb5c1ed867a842b 0x11b216bc3a7074a 0xe0a2bec45106c2 0xc0231ec38705a6) (w 0x13ac33d8531039a 0x18f420282e70603 0xe12275c1ab070e 0x10141fa84f30fd6)) (q (w 0x10160d58487039e 0x186a298c31b0899 0x1d74298867587a6 0x145415584eb0a63) (w 0x42c27e868b0ac2 0x11c4229865b08e6 0x13ae135848706be 0x42c1fc87eb0ead))))) (q (q (q (q (w 0x11cc0d584f3083a 0x121c1af847108a6 0x84c0c8853104d6 0x1b3c12385f109d6) (w 0x11c420e86ef0216 0x13ae135848706be 0x8ec298c4810c0d 0x1bbc238841d0d9e)) (q (w 0x1d0430d46b5890e 0x17c427586b507a6 0x1bbc08586cf048e 0x121c1af8471083a) (w 0x9424c44eb84d6 0x3ac03580f501ee 0x9407b406b80ee 0x1f94012c0df01ea))) (q (q (w 0x133c035806f00ef 0xe1c31e82e7059a 0x158428984d10706 0x91c2f8406b8a32) (w 0xb34267807681d7 0x15641c3863d05ce 0x1ec2a5862f09a6 0x18f4180407780de)) (q (w 0x14407b42e7870e 0x13b426980df039a 0x12442b284ad0992 0xc5c176802905ce) (w 0x1bc03d81ab0d72 0x11c4229807700fa 0xd7c08584730cb6 0x125a03bc26b090e)))) (q (q (q (w 0x13c426984cd004a 0x1dc20281cf0aca 0x42c03d806f00fa 0x6ac23884530cb6) (w 0x121c1af826b08e6 0x11cc085806b0556 0xd7c23884530cb6 0xc74275826b090e)) (q (w 0x1ae0248182804b 0x146c154823b0c0d 0x42c13580250b52 0xc2c1094077890e) (w 0x12cc20381ed070a 0x4e426c83a5074e 0x554015818302ca 0x73c1f780490e8a))) (q (q (w 0x10ec1cb873b038e 0xd7c30c861b0b1e 0x15d42d182870946 0x7042d385610b4a) (w 0xf0c123823b0556 0xaa407583d107a6 0x9ac01285a90a36 0x9242e084870216)) (q (w 0x942d4851b0552 0x1204243810b04d6 0xf1438f402580ee 0x129a03bc39707de) (w 0x10fc30741558916 0x1aba0c1c481088e 0xd9423941ab887e 0xd4c19c8756839b)))))) (q (q (q (q (q (w 0xaae04e82dc8427 0x122431442e780e2 0x121c31043018c46 0x1aca180c301090a) (w 0xae402e802905ca 0xc4c18b837f0022 0x15142b0830f061a 0x168c2d285a70cc2)) (q (w 0xb42008c35b0872 0x1be41a9c33305e6 0xe1621f83fe86bf 0xb8437c83530c65) (w 0xefa1a9c6670c96 0x142c34e822b084e 0xd4e21f8352880b 0xadc3c9838b069d))) (q (q (w 0x10fc35784490666 0x68c0cf864b05c2 0x122e333835304fa 0x11243c98733069d) (w 0xe1432582e108ae 0x1f0c33381a3033e 0xd4c245847704fa 0x193c033821e870b)) (q (w 0x170c1ae831d0872 0xcdc0528385068a 0x68c14185bd0c96 0x171414485b70cce) (w 0xa261a9827d0f86 0x2a21a9c31f062d 0x26416e40a9891e 0x17403f4385820e)))) (q (q (q (w 0x155c0b386c680ff 0x96c3df41678462 0x2741144231887a 0x1aea23bc1eb047e) (w 0x130c063448b82ba 0x9b40cd8192894f 0x1a2c0f5848b041a 0xe9426e869d0c62)) (q (w 0xe5c0a084df050e 0x1de411a4193878e 0x1c041d2419b8466 0x12b60c9817a8467) (w 0x17c2259c08701a1 0x1944153416b82d6 0x50421d84ac8993 0xfa21dc3c702ba))) (q (q (w 0x29c18c403f82aa 0x9042504155858a 0x10c410b44a182ba 0x1b0c2b88744895b) (w 0x127e24f8316899b 0xc861ad8321013a 0x1ba2267c2bb07b9 0xe0c32b8565084a)) (q (w 0xd6c24f43238646 0xc861218320893f 0x4f609e81c90301 0x50e0a182bb074d) (w 0x126226cc2e50625 0x1262275c0950136 0x98427845578056 0xd2c233457184d2))))) (q (q (q (q (w 0x1c7421183be8aeb 0x11c259458f87de 0xdbe1b7824e8967 0x732076c0ed054d) (w 0xb6418646518ae2 0x44c02042d98572 0x13bc2a783428d6b 0xb34255804089df)) (q (w 0x57420186b28d77 0x1b1e27587ea8d87 0x11b2374c02b02f9 0x3c2904701889e) (w 0x1ecc18c80c705d6 0xc3c18882d506a6 0x1d062d086c48e67 0x82a3afc3bb08e5))) (q (q (w 0x1bba3bcc259028a 0x8c35a46ef8546 0x9d628782748d6b 0x187209ec13d0ae1) (w 0x143e30385e106de 0xcb42be83b90b15 0x224353432d8c86 0xb0c0ac867a8773)) (q (w 0x16ec14485c88f3b 0x163c3a4879e8513 0x113c3b482348e93 0x9fc0c747698856) (w 0x1efe11a827f84f2 0x119c10e83d70751 0x1a860fb86a08753 0x16f430481350d6d)))) (q (q (q (w 0x71427647f38d4e 0x4ec12c820a838b 0x9be229826e8feb 0x11c417684510599) (w 0x4ec31a42ed88e6 0xe1a3fbc14103d6 0xdbc2f247f985ca 0xdbe305861f0c4e)) (q (w 0xd0c2a7851d0579 0x72c0e242bd85aa 0x185c1a585d2838b 0x69c01f817c8397) (w 0x69e24884ed038a 0x14762fc86a10c09 0x69e2d081a702f5 0x115627684550b15))) (q (q (w 0xc3c18882d50a3d 0x179639b86008a9f 0x181a350c7370c19 0x48c2e547fb849e) (w 0x1ba601186e88b97 0xc64013801f02f9 0xa0c319401f8dd2 0x8042c540278886)) (q (w 0x11ae235858a8403 0x11ac374c0a10e0d 0x7c40e241f383e6 0x5e6248803f02f2) (w 0x175202ec05d0151 0x17f20e2c12b026a 0x20c00541f18fe6 0x1c1e06c805e88d7))))))) (q (q (q (q (q (q (w 0x77c3f9c27d0565 0x5a428e47fd856e 0x147630280b10c0a 0x71634b807b0389) (w 0xa5432f843308f9 0x19b234bc443015e 0x87c10c868503f2 0x1f8422d85628d0b)) (q (w 0x7640ce866d0b3a 0x19b20ecc2b70ce2 0x9e615b82b304f2 0xe922b1c78308b9) (w 0x39407f47ff872e 0xc6202ac0ad00aa 0x1242d740238046 0x1ba42ab831881cb))) (q (q (w 0xb3413280a50dee 0x964278426586d2 0x1d42fe436984ae 0xa5c0df45578b86) (w 0x1ba61f48460837f 0x1b642da807b0b75 0x1a642e585d48b77 0x534055874a8b97)) (q (w 0x2c434140ab8296 0x17560a780fc8163 0xa2e148828b031d 0x16fa341c13104f1) (w 0x1f402e42898512 0x181435385f88b7f 0x11ae28e85f908d6 0x18cc37c82f306e9)))) (q (q (q (w 0x59e146816686eb 0xb4228ec12b0ff9 0x1e422fcc37106e6 0x197c34b843306e6) (w 0x16f2221c443052a 0xcdc325465f8e26 0x7dc05582168d2f 0x1a66009854e8157)) (q (w 0x832383c1ef0e0d 0x1aca106c259028a 0xb9416647138576 0xe1c1aa863d09d6) (w 0x2ee1ad80bb00e6 0xb9602280ad01a1 0xadc0efc1df04f5 0x2d4005474b8e9e))) (q (q (w 0x1262059c0b3016b 0xb623c8c06900e6 0x20061438661072e 0xb0c38e845109dd) (w 0xc0e18183909007 0x102213bc277054d 0x4ac366480587ee 0x186c3e085d2900f)) (q (w 0x11400547c18c22 0x59426d85289013 0x4c1ce851e82cb 0x136e188821105aa) (w 0x120228fc12b04f1 0x1a9c2fd452987a2 0x157c206480b80ce 0x176c03885c88abf))))) (q (q (q (q (w 0x203e32c873a901b 0x158418b80bb0625 0xc9c35140bb8d7e 0x204e16a84ee9023) (w 0x1d563dd833f0ea9 0x11441fb83f505ad 0x1c0c13784730846 0x150c35f82870b4e)) (q (w 0x3cc1b385c7062e 0x142137c5c50b6e 0x13bc257865500b2 0x6c417782d5059a) (w 0x3e41888473065e 0x19842d380c301ea 0x150c35f84c309a6 0x41c32783530a96))) (q (q (w 0x97413785e106ce 0x2d405b801d0ea6 0x23407e85d50272 0x202c04886a7010a) (w 0x2a00ec3b901d2 0x5a43538085011a 0x11040fb801d046e 0x1d4c146861c803b)) (q (w 0x3f40a580b5016e 0x8da028c08d010a 0x23402880598b02 0xee400e86a7010a) (w 0x112200ec44103ee 0x18426b8441019a 0x33600e80518d4e 0xe640318743086d)))) (q (q (q (w 0x3f42ea808f0296 0x5a435386410dce 0x11040fb80cd046e 0x954005401d803a) (w 0x17540a58399031e 0x5a410c86e701fa 0x18e0d081b7046e 0x9fc3a980b5016d)) (q (w 0x22407e814b0c22 0x23402c808d010a 0x7dc22086a7010a 0x1104031401d803a) (w 0x7600e805103ee 0x1afc2bb85a70b1d 0x742fd40518a8e 0x1663888616803b))) (q (q (w 0x7600e831f063a 0x7421c85290c31 0x4e40338694803b 0x18da031c2170432) (w 0x1e6a042c3110de2 0x19ea046c35d0216 0xae427740b582c2 0x3361b68302816f)) (q (w 0x198414382d905d9 0x1e42ad84230932 0xd6c00886d108e2 0x99c3aa87bb0d3e) (w 0x1cca03cc111067e 0x142433084c10d7e 0x10c02542558a06 0xf841e783ae8087)))))) (q (q (q (q (q (w 0x9be376818e8097 0x9ba16cc13503b1 0x61c0d987e1086a 0xf4c3064185830a) (w 0x1140568646830f 0x2b61e9844c808b 0x12620d9c27b0e9d 0x55631582cd02aa)) (q (w 0x9be0c781f90ce5 0x99c34f80110f3d 0x184430d833f0222 0x181c30b835b0ba6) (w 0x2c02285e085df 0x18bc30e86070962 0x118c19b830f0a6e 0xc943cc83fb0856))) (q (q (w 0x19b415b40458872 0x112410b80cf03f2 0x15ac3ec82ef0607 0xb3c02a432f895a) (w 0xd441ae877f0bc2 0x33c330855b0706 0x4443518457061e 0x185c30e800b067e)) (q (w 0x19c21c85d30c22 0x20c2b587d90606 0x11419784ad0116 0x87c03380830116) (w 0x1a4c39740558c32 0xb5a045c4390e52 0x151422984510c56 0x168c2d28525050e)))) (q (q (q (w 0x19cc23981a503d2 0xd6c1f7826704de 0x10e40a5813905de 0xfac333426f872e) (w 0xc0e30e82ef8eb6 0x52c303861104de 0x186c1fd861700aa 0x4142f0426f8fb2)) (q (w 0xcdc09581210ba6 0x185c137872d0d6e 0x12dc00e860707f6 0x18440d985e084df) (w 0x185c19f8755020a 0xbbc082c61d0ba6 0x11421c87d90c0e 0x10fc08286068367))) (q (q (w 0x22404180450366 0x52c21c826f00ce 0x11600e8055029a 0xc9402ac0ad0b31) (w 0x11602286188107 0x2022082c14f0309 0x11e0fd8105008e 0x16ba022c04507a2)) (q (w 0xf442cc406b80d6 0x185c05683fb089a 0x11418d831d020b 0x53621c87ac808b) (w 0x162c1df822508dd 0x1ec42b3869d0c86 0x8a20c2c39707de 0x1ad43da41b38a06))))) (q (q (q (q (w 0x130435f80c5018e 0x152a0fdc243013a 0x37402f4225894e 0x90c086808480bf) (w 0x1bec352426f80e2 0x19c03885d3065f 0x18e21c8062879f 0xb3431881f30931)) (q (w 0xcac1b284b9058a 0xaac31b85390de6 0x7ce04e8243021a 0x764195c38d08c5) (w 0xae415d81f30c22 0x187435285d300c6 0x1f64337842b0862 0xe5c21c83d3015a))) (q (q (w 0x1dac05a4063879e 0xfbc1b08271077e 0x2d4333861c816b 0x190c3da83530586) (w 0x6641ec862f0d3a 0x1a540a6853707ae 0x181c04e84390622 0x61205ac3cf072e)) (q (w 0x119c10b83d70272 0x1a940a6c433089e 0x6161bb85d30396 0x193c19b814d08c5) (w 0x76409385e106ce 0x10e40c281f30c22 0x186c1e78397013a 0x18bc132414d80c6)))) (q (q (q (w 0x12e4161833b0c62 0x18dc15585390de6 0x61604e8243021a 0x18440ccc72103b1) (w 0x115c35285d3030a 0xaec0a6861d0d46 0x18c30d80b50572 0x181c21c8377079e)) (q (w 0xf6c0c88408816b 0x584136827105ae 0x169c1df879f0afa 0xa1c40085770b0e) (w 0x150c2a386bf0586 0xfbc1cb8317062a 0x2b430e861b06b6 0x2d419386170d46))) (q (q (w 0x10e430385c1013a 0x189a00ec045003a 0x7430c40b58c96 0xebc00c82de803b) (w 0x10b4218821b0762 0x661e8814f088e 0x1e3c3b5401d803a 0x1e4053879a829b)) (q (w 0x10e419f806d0222 0x1424049406d86b6 0x1e6121849903f6 0xac2049c1090f35) (w 0x5841df41f384f6 0xc7c2e0426587e6 0x76022801d04e3 0x24a022c7270619))))))))) (q (q (q (q (q (q (q (q (w 0x742fd409386ba 0x10e41d1830c803b 0xac284822c85bf 0x4343e481fb00f2) (w 0xc2c16684ef0956 0x27418f82b90576 0x3e00783108057 0x1c3203cc34b0f9d)) (q (w 0x151c35f85770b4e 0xb0c1b283f90626 0x11041fd862083f7 0xc9405643a381e6) (w 0xe8e1d186090c1a 0x1214180873d0c1d 0x2ac30443af8802 0x33c13c40ab8f32))) (q (q (w 0xc9430981f10763 0x18120f8c4410892 0xebc0f8860905b2 0x742e083a30156) (w 0x23c03087428157 0x7dc353859508c6 0x186a0f8c78b0d06 0xc0a1d1c0f3090a)) (q (w 0xf4407980fd0296 0x7c2181c3a30902 0xc9c30881d9071a 0xc0c22084490172) (w 0x2ae00e80ab0c0e 0x186a0f8c72b0891 0xe8e07983038912 0xebe30a84bd08d5)))) (q (q (q (w 0x120c1d783b10d4d 0x112419383a30c36 0xe8e1bb80f30882 0x122424381870305) (w 0x177c04c864e8307 0x182c2de827b0872 0x1cdc03380cf0296 0x10ac25b84ad066e)) (q (w 0x1f6433881e50562 0x18341e981e7015a 0x181418e848306b6 0x33c193414b8306) (w 0x183c35187fd0d0a 0xe8c0c186050296 0x2ae00e80ab06ee 0xd406c804f0d65))) (q (q (w 0x30c07a80f90072 0xcec1a084c309a6 0xd9c18b864f0a96 0xd604e831f04e6) (w 0x2b201cc0890115 0x74242861b050a 0xc6c03185c0809f 0x18e30c80ad064e)) (q (w 0x12a015c3610055 0x1f642168063029e 0x2ac242804f0c36 0x19bc30e404b803a) (w 0x12c031c3d3009f 0x30e3cc861c8117 0xae40c240d98c2e 0x1a942e9826f0576))))) (q (q (q (q (w 0x18641e784570872 0x12c06c85c10c3a 0x172207ac0190156 0x52e18d831f0d46) (w 0x52c07a88110601 0x74025808b01b2 0x22e40886228097 0x185c1fd80190105)) (q (w 0x178401a85ae8107 0x4c409381370ba6 0xf3c21c81d90202 0x642e086110c32) (w 0x12c05580830c2e 0x1a8c0678684806b 0x30c31186130ffa 0x18740cc86a28107))) (q (q (w 0xd4041808b0c22 0x33c25b40358096 0x2b43ec86110ce2 0x2b2041c61b0097) (w 0x20c30d80ab864e 0x20e1bb84870906 0x30e00e80350c3a 0x30c34280cf0ff9)) (q (w 0xc0c30885990892 0xd4041801900c6 0x1542244063803a 0xddc0318019064e) (w 0x9ea01ac5fb006a 0x15623082b307d2 0x14941888205074d 0x18e21e8661050e)))) (q (q (q (w 0x9da041c1470d21 0x1de40a387e704d2 0x168c29f84a30416 0x10f4188859b0a2a) (w 0x3660e388048187 0xc4434a82010a6d 0xb0c18a40f5887a 0x14f4399414786ca)) (q (w 0x13dc27e862f0982 0x53e04e855d0297 0x1d520c1c1190dc5 0x8c20c2c43d00f6) (w 0x7ac11d86cb0d1a 0x6660a5820e830f 0x1d22072c0e501a1 0x151c35f85770b4e))) (q (q (w 0xcfc087866283b3 0x10f43de42018d96 0x38e14780e2840b 0x59e0b3818b0885) (w 0xc5a13bc1070189 0x10f40a7430386a2 0xf44223414f80ea 0xe9e1ae83848747)) (q (w 0x192430c83d10899 0xeb616283ac875f 0x11cc17481b10ee1 0x1afc26985a701f2) (w 0x23418b82d30a96 0x42c34f835b0caa 0x6b40b2408d84d6 0x163c0a3857d058a)))))) (q (q (q (q (q (w 0xfbc400873b0f3e 0xd421e8173072e 0x169c2a385770a86 0xb5a0b2c3170d7e) (w 0x114c13284f1028a 0xa1c292857709ea 0x150c2a3833d0672 0x10f418b864f028e)) (q (w 0xfbc1cb81eb06b6 0x6542288154828f 0x128c40085250a8a 0x16a42d185a50446) (w 0xd6c21e879f00ee 0x51c050839703d6 0x153c009831080ef 0x10f434586610422))) (q (q (w 0x15343608316828f 0x13520aac0a506ba 0x52419c80dd098a 0x28424a825904ae) (w 0x83c108830f0002 0x10f43458661028e 0x3760c3823b03d6 0x8c418880b7061d)) (q (w 0x2de21e868b0cc2 0xaf20a4c2b90e25 0x844188830f0026 0x140c34586610462) (w 0x4e0f5843d0452 0x11fa041c2bb0105 0xc3423985370776 0x1faa008c43d0022)))) (q (q (q (w 0x99c35e801103f6 0xd424f80a70fca 0x1b7c19e82ec8023 0x198435f85a9061a) (w 0x6b628185090a16 0x4432d859f0e69 0x1f94133843d035a 0x4601a849f014e)) (q (w 0xc5a0d6c1fb0599 0x58422a42238aa2 0x128c113820d072e 0x7ac29f85370a16) (w 0x190c3af86de82c3 0x14dc28586bd0c5e 0x99c21e83110a7e 0x5860b0830e841b))) (q (q (w 0x12a4263805f091d 0x95c25181950082 0x10f418882050a7e 0xae415d86ba8083) (w 0x31c08681130082 0x1d405b84bb018a 0x3d406140418492 0x52402fc427084a)) (q (w 0xf6406c40c383de 0x126424882cd09da 0x96412b84a3032a 0x10f418882050a7e) (w 0x161404a80d98292 0x5cc06180b70082 0x10601a824900ea 0x12ec2a18023018d))))) (q (q (q (q (w 0x204c18740238136 0x125c2b840f58622 0xc3c15d86c68293 0x14b432842058622) (w 0x89e409834307ea 0x148c10582ff0741 0x11c42b882a3054a 0xae411382cb08a2)) (q (w 0x161c2d387790622 0x43408984a30cc2 0x152c2a185470d7e 0x10f41a9864f05ba) (w 0x89e01a824900ea 0x30c05b858501b1 0x14540e782ae81b3 0x8c4367868b0ae2))) (q (q (w 0x154c1a1825b021a 0xc3c15d84eb092e 0x92403a843d0622 0x10320e7c09b012a) (w 0x83c26c81cd0542 0x128c31786430b0e 0x73c29f85370a76 0x3641fa82c7087a)) (q (w 0x92411380950136 0xf720e6c03500ea 0x11b415d85a50a8a 0xfd40e6842500be) (w 0x92403a80d9058e 0x89c04d8095006a 0x136c2b8840e839b 0xaec24b830f0ef2)))) (q (q (q (w 0xc4a0e7c43d0622 0x73c27b862f065a 0x92403a843d061e 0x996228809b012a) (w 0x1de40ca814908e1 0x14fc29b84a30c86 0x92403a843d04ca 0x526228809b012a)) (q (w 0x19ac10a811305fd 0x13c42b881c707ee 0x5141ed85908227 0x125c29a81130ef2) (w 0x7b402f82bb09d6 0xb2c1648149084e 0x89c04a809b039a 0xd41248075087a))) (q (q (w 0x44e3fc86de80bf 0xd8413380b70365 0x51611d81eb06ca 0x5260b182c50c75) (w 0x58e0f5823b0fa1 0x23601282590119 0x37c28984d101ed 0x169c3b0849a81bf)) (q (w 0x6b434f865b0232 0x121c00882b90616 0xd43f2853504ce 0xfc41de862a8023) (w 0xcf419c87eb075a 0x6b6090874a81ef 0x8ec1b082670025 0x9ac242879e8027))))))) (q (q (q (q (q (q (w 0x38c3e1818e8367 0xa341ba40e3837e 0x199c23183e9068e 0x17e242805e837f) (w 0x82a0e3c3670709 0x1a2c330859b0d32 0xbac40941cd887a 0x152c251855c844f)) (q (w 0xaac1a982230546 0x2740f5824900ea 0x8c427c87a084cb 0xa860f58249021a) (w 0x1a2c27982590ab9 0x12ec3f5825f04c6 0x1edc1ac85890de6 0x43c3794263822e))) (q (q (w 0x51400942a3867e 0x1b5a152c09d028b 0x2bc3a442bd8232 0x1afc2d385470aee) (w 0x75c2af82bc8593 0x51c2d142bd85fa 0x8ec0f5879f00ee 0x1e42db407784ce)) (q (w 0x186a165c5570b6a 0xe3a169c649015a 0xb2c2e586170396 0xd441ad83670c92) (w 0xd403d807503fe 0x11240e5841a8597 0xba603d82d78c92 0x171a17ec03500ea)))) (q (q (q (w 0x1cdc30c42ff8156 0x8ec24f80a70022 0x3cc3ec86070856 0xbf416580350c36) (w 0x181c16485e08023 0x142c2d381630eba 0x24418b854b0d7e 0xaf42d7812901ca)) (q (w 0x1ec03385d307de 0xbf424382cb006a 0xd403a85c10022 0x58e079861a8023) (w 0xa9413242c98c0e 0x4401a82d30592 0x1fac0b082cc854b 0x83424c84910572))) (q (q (w 0x121c1ad843d0106 0x127c05080a704ce 0x1d7c18941618476 0x140c2a185a30d7a) (w 0x7ec0b080dd81ba 0x121c1ad801102e6 0x29c0f5815504ce 0xd411d82a5093e)) (q (w 0x19240f842a58592 0xb14407831883e3 0x14a430c80410136 0x440e382a5090a) (w 0xd841b280350492 0x1ea425c80c48083 0x181a062c09b058a 0x1862020c1f10082))))) (q (q (q (q (w 0x181c152852900be 0xa6a020c1f10082 0x8dc0dd805303fa 0x2c05881690062) (w 0xb0407284b30102 0x16bc36f80490252 0xfbc04882bd03b2 0x186419381650ba6)) (q (w 0x181c22085290892 0xa942428469053e 0x1040c2835b06ee 0x3641d74031806a) (w 0x51404e80a70142 0x1214008836506c2 0xc401a823b054a 0x73c22880b68083))) (q (q (w 0x168c2518661028e 0x2843cf81fb0b52 0x440208223014e 0x8ec0f582a5090a) (w 0x1060188267006a 0x127c05380a100ed 0xc411d804106b6 0xd400882a5090a)) (q (w 0x18c22782de8023 0x9da018c661050e 0x2bc0b340418132 0x16c1ab83ac8093) (w 0xd742a1855b0626 0x81c10482a880a7 0x97423083d70f62 0x1594194851b06ea)))) (q (q (q (w 0xc2c3328383075a 0x14c14388010062 0xd421e806f00fa 0x115c1cb84890882) (w 0x19f419380f30092 0x14e085835d06ee 0x42c029867f0ead 0x115c02485e106ba)) (q (w 0xddc30c83270c3a 0x3cc294867d0912 0x10f430382c903e2 0x1bca024c011006a) (w 0x115c04c81070cfe 0x19f4193861d0a1e 0x1d412486070172 0x4401a843d0092))) (q (q (w 0x187421f86fc8093 0x17e008861c80a7 0x1aa031c67f061d 0xf5c0cf81a30306) (w 0x118c23082ef066e 0x12241d1845702e2 0x1ae21f87d90c36 0xdcc231834d05a1)) (q (w 0x1ac14b87a706e2 0x1ae08d845705ca 0x67c02181830b5d 0x1184177833707ae) (w 0x186c244845708c6 0x1ac04380810016 0xe8c2e985e10236 0x17c2e0843f0fb2)))))) (q (q (q (q (q (w 0x44029818702aa 0x12411d81eb0442 0x10f41314043806a 0x27413280750476) (w 0x1ecc11387b480bf 0x198435f8311061e 0x97423b85030a12 0x17c30e843f0c66)) (q (w 0x1d413282a106a2 0x10f400880490086 0x12d43be4011806a 0x1b2c2d7835d0cc2) (w 0x40409985e1067e 0x147c13c81ad0ba6 0x3cc33e83270c22 0xd40f883770c0e))) (q (q (w 0x9cc241879e8087 0x174c3e0851d0c3a 0x1afc33085a70d96 0x2941ae83170a86) (w 0x12630881ad0bc2 0xd6c05286ab0eb1 0x1de215873680d7 0x10c01a80490b81)) (q (w 0x178405287aa8103 0x118c0d6807b066e 0x1704308861d05ae 0x192437e86a30856) (w 0x116c3364087887a 0x2c609886a5056e 0xd40218081010d 0x20621586a48087)))) (q (q (q (w 0x40412e82b30c21 0x7ac03a82dd0446 0xaca043c23f013a 0x47436a80b783be) (w 0xddc408849301b3 0xa8c04385d30c22 0x2e421e809d047e 0x79c0f940e580ea)) (q (w 0xbd430685df03c2 0x156c33a83810902 0x193c33084830132 0xcfc3658201021e) (w 0x3ce1ad8075087a 0x36604c80d90bc1 0xcdc231842b0f09 0x3cc2e980d90c9e))) (q (q (w 0xddc03a80b9087a 0x366072861106b6 0xc9c351867d0c1d 0xddc05c80e501b2) (w 0x118c0b6870081e7 0x169c2ae862d032e 0xcf42a586bf0946 0xdf413683370672)) (q (w 0xaac111864f062e 0x7ac03a843d06b6 0x4a633f864e821f 0x1bd2099c075087a) (w 0x9742c4847706f2 0x10fc099835108fa 0x59603a843d08ae 0x178409380b7056d))))) (q (q (q (q (w 0x49e1b38617016f 0x10c04380f30c22 0xcac3fe4087806a 0x59e30e84570d46) (w 0x2e4043808b0c22 0x21e01a804301e6 0x1c1c01884ff0759 0xd0419d854b0a86)) (q (w 0x193c18b83150ba6 0xe5c04c83670162 0x1e1c30c83ef016e 0x10f4303852902c6) (w 0xc601a80750172 0xc2058c7870c11 0xc63088043010e 0x3cc05c81670161))) (q (q (w 0x10c04380310c22 0x1a740064031806a 0x64c10884f70087 0x8f40f5843d0282) (w 0x2c609f87f6810f 0x9b415881c102f6 0x140c26f848b04ba 0x7ac05080a7028e)) (q (w 0x2de043823d02ba 0x5f4006857b02f1 0x7ac0a0843b0326 0x122a079c23d02ba) (w 0xcc12e817f0a02 0x4ac06881c10566 0x1ec2e985c10d52 0x1b4c04880b700ce)))) (q (q (q (w 0xd6c2f8815d047a 0x4fc31a40b783d6 0x5fc0be826d0322 0x140c26f80330916) (w 0x29c329814701aa 0x7ac04880a1014a 0x356043823d02ba 0xc4400082d50a41)) (q (w 0xd843308147061e 0x18ec36985030586 0x170406a81490456 0x19240f5843d010e) (w 0x522000c23d02ba 0x1d1c0bf40d5814e 0xcc1158507093a 0x71406980d70122))) (q (q (w 0x8f400080670b82 0x2dc32485f102ba 0x60f581ff0062 0x3a05bc68f061d) (w 0x5f427e81790a7a 0x9b4058821102f6 0x51c28184df0916 0x21c0ae81eb087a)) (q (w 0x60008610801f 0x190c18b80910e91 0x1122069c62f0d3a 0x112432484410f02) (w 0xf5206bc5bd0882 0x14c430385d3100e 0x160c375840c8293 0x4ac06981c10b26)))))))) (q (q (q (q (q (q (q (w 0x174c1f784830d52 0x5241e6861b0c0e 0x182a0a4c35b0a62 0x10ac22081638d42) (w 0x40a480d682d3 0x17420b8c07b0062 0x10ac22086090d4a 0x5e4142844882f3)) (q (w 0x406b807b02e2 0x5f6229879c82e3 0xeb422880db0661 0xae409085e1013e) (w 0xf543f681430d9a 0x14ec14e86070be2 0x1b2c070864f0a6e 0xe6c1cb8149067e))) (q (q (w 0x14c41ad843d0062 0x186c24180d2813f 0x14dc3038619079a 0x14c404f81490d96) (w 0x406b835b0062 0x1cc4230409f82e2 0x404f81f081af 0x139c02140018c22)) (q (w 0x5041d2856f0ace 0x772021c1eb072e 0x174c1ea86a9082a 0x1fca04fc4470c3a) (w 0x174c3e180db8256 0x187204fc09f0c3a 0x27e04f80e1887e 0xf542eb84170d51)))) (q (q (q (w 0x9f419986328257 0x4ac3e180db069e 0x111c333875b0c96 0x10443bf40db87f6) (w 0xd3c167833308f2 0x115c333875b0c96 0x111c1fd861d0257 0x10a04fc09f01d2)) (q (w 0x38404f414387ae 0x105c1cd83d4813f 0x4ac07486a901b6 0x36e1fd84470cce) (w 0x4018809f0b81 0x11ec17986328003 0x4308409f88ae 0x142c0ae822e8003))) (q (q (w 0x9cc05283170a96 0x48430381e90bc2 0x1adc353835b0432 0x17ec14285f10c3a) (w 0x8642fd41218892 0x1ae03585e08293 0x9ec30383ef0906 0x1e940ce86890c36)) (q (w 0x18740da82b3056e 0x4842fd8285019e 0x1d9c2fd41218892 0x120c02a806a82e3) (w 0x1c5c1f78285019e 0x1cdc2fd86070c36 0x1874220842b02e2 0x170409084310292))))) (q (q (q (q (w 0x19da035c0010062 0x33e10f82190756 0x4860da838d002d 0x63c22d81f90e29) (w 0x10fc06d4149833a 0xc403584690512 0xccc3bf40018002 0x33c044834f059e)) (q (w 0x1ae22b875b08c6 0x193a000c0010c21 0xd6c04e82ab06fa 0xb7206dc075087a) (w 0x118a084c0990212 0x1afc19b85a70e02 0xdfa0bfc3170c9e 0x156c0c08511080e))) (q (q (w 0x198427384a3053a 0xc3c05f853f0a76 0x1d421e84830646 0x15542d140bf8282) (w 0x113c1eb846d0b52 0x2fc19b846308ce 0x10f4241835b02fe 0xa8c2e740bf80ea)) (q (w 0x183406d860082ff 0xe742f940db8906 0x31c316831102ea 0x10a426184a30cc2) (w 0x113c2a585430d7e 0x7ac09983170da6 0x4ce03a843d013a 0x43e04e823f021d)))) (q (q (q (w 0x8e4065c1150195 0x1a0208ac1150dae 0xdfc0ac845304ea 0x163c38e879f0afa) (w 0x198434e86430ab6 0xfbc1ad830f0a6e 0x78c13d82b482b3 0x118c233845b07d2)) (q (w 0x182c08a8159066e 0x47421e83ef017e 0x4242ef82010ba2 0x2fe1ad80750496) (w 0x1e1208ec24b0be1 0x5d61bb80010172 0x61e0b78061046d 0x3bc3bd818b011e))) (q (q (w 0x6d43a686e7002e 0x1a52077c1f70d4e 0x5043164191884e 0x64e28182550d16) (w 0x1d421e809d08ee 0x6b61128316833b 0x7ac0ddc255035d 0x70603a843d013a)) (q (w 0x21a0e2c7af0e49 0x21c30341cf80ea 0x7760e0860683b3 0x17c408e807503b2) (w 0x2641b381ac83bf 0x78e140872283c3 0xc9c0e281e10bc2 0x112408e80750172)))))) (q (q (q (q (q (w 0x11220efc5f103be 0xe3422441f38242 0x19c2fd86b70e5a 0xadc0ed814883f3) (w 0x12fc0634137826e 0x181c04e815d03aa 0x1e9409b80b90fe2 0x111c2248121018f)) (q (w 0x2e43c281f90bf6 0x182209bc5f103be 0x17c40a4c16b048a 0x1b6c2ce4137826e) (w 0xd2c09882b70866 0x1c435385cf0d4a 0x78c2ee413180ce 0x1efc2ba871883ab))) (q (q (w 0x3bc37381510756 0x7540fb86a701fa 0x111c05c81c503c2 0x54413f40ef8262) (w 0x3f409086e7005e 0x11242f581f70d4e 0xbc0b580ee805f 0x5d40ef81370f0a)) (q (w 0xbe00080b90062 0x7fc30680db017d 0x10040ec8168817f 0x47408785ed017e) (w 0x1104000803100ea 0x108436940bf805e 0x36e04e815d0c9e 0x177c08a81250b59)))) (q (q (q (w 0x1cdc08480db0c1a 0x8643b3833700ce 0x10c421585fb08c6 0x195a077c35b0882) (w 0x56402a841d0202 0xfbc241835b0bbe 0x24a08ac7370c1a 0x183424181150132)) (q (w 0x118c3b383370e6e 0x3bc12285f70fc6 0x110421580010062 0xc42f880bf005e) (w 0x4740e781c08127 0x15b429e8062817f 0xe5c23083d7074a 0x10f405f860b0282))) (q (q (w 0x40c16e406380ea 0x77205fc09906ce 0x110421580630736 0xc4000811d005e) (w 0x18da031c0310be2 0x16c4080803d0ee6 0xd9c2f1812500aa 0xcdc033813901b6)) (q (w 0x5742318219042e 0x9cc111403d8bfa 0xd9c2f040ef86ce 0xe3403380db00aa) (w 0x118c10c8717066e 0x10ac0b8803d0bf6 0x1542ef403d8862 0x1c405f8717071a))))) (q (q (q (q (w 0x5e430484630ece 0x4018803d0bee 0x24c01784410856 0x4018814900c6) (w 0x17c4049802f0882 0x15fc3d0402f8062 0x18b427e84c10a7a 0x4cc0b286270282)) (q (w 0x47403a843d013a 0x128c14e8510807b 0x422031c53f0a76 0x4ec0c4409386ba) (w 0x8a40a7862d02ae 0x24c12a814b0456 0x1d421e809d03d6 0x115c10c8602817f))) (q (q (w 0x1e4c09541098866 0xb4208ac1a3033e 0x9f41a3809f813e 0x87a095c6030db2) (w 0xfa409584470756 0x424231846105c2 0xc9c38b410980ce 0xf41cd80be8257)) (q (w 0x138c0bd403d848a 0x4942d9873f0196 0x4e403380930bd2 0x1d9c25682190e6e) (w 0x574122803d0c06 0x10fc22085f50c1e 0xc40ba842b0862 0x6ba01ec02f0002)))) (q (q (q (w 0x50431684f70c62 0x4cc1a886330c4e 0x24e0f5809d023a 0x974049839b0375) (w 0xbc04e81eb033a 0x408e8075087a 0xd1404f40938062 0xd7a04fc60904fa)) (q (w 0x192c04f80270506 0xe2c3ca409f8eb6 0x11240458607004e 0x405c80930c3a) (w 0x180a013c03d005e 0x1b0a045c62303e6 0xae415d8631058a 0x21425c82eb06c6))) (q (q (w 0x40c31b85390556 0x177435285cf0db2 0x17f42ff852b0872 0xe3408a408588ae) (w 0x6d4224866705de 0x214223801707fe 0x31c22340858116 0xb9a049c6230c06)) (q (w 0x173c319810306a2 0x14ac352827d0bba 0x1c6a05fc4570bfa 0x192c38b812b071a) (w 0x42404987c3017e 0x2e40188221010a 0x9c01e802f0002 0x24e09085f6810b))))))) (q (q (q (q (q (w 0x24c141841307a9 0x22e22484470116 0x22c30e87c3013d 0x2e401880850f0a) (w 0x9c01e802f0002 0x9c0b58784804f 0x600080b90062 0x10f40f581930455)) (q (w 0x3840004027813a 0x601885f1005e 0x128c14383d70a21 0xcdc2a5854308ce) (w 0xbe21e864f062e 0x17e2000c0010c21 0x7b42d040318eb6 0x1a742c583db0e8a))) (q (q (w 0xf61cb853700c6 0x18cc14b87c308b9 0xdc17b8762810b 0x3241c3805b06aa) (w 0x15642a584c300e6 0x16e1ad83170c5e 0x6d2013c075004d 0x4d419282d90e2e)) (q (w 0x24e3dc80008117 0x1984316839f0621 0xc5c2a585430946 0x27e03a843d013a) (w 0x18b205fc3c70be1 0x274013814b02ee 0x88a013c075087a 0x12419340c78782)))) (q (q (q (w 0x11342f8860706ee 0x110400083c70786 0x12c2cc40c98126 0x17c406482ff0bf6) (w 0x41bb83c7078a 0xf0c3a8839b0126 0x6c30c404b8002 0xf0c21683c90c36)) (q (w 0x3263c0844c8037 0x6430380490bf5 0x6c2f880c90c32 0x24c22080010786) (w 0x41e187510096 0x12605585988037 0x17b43b3810f0bd5 0x12e220843f0bea))) (q (q (w 0x10fc06c80e50c1d 0xed423a40ab8882 0xac42ee825d012e 0x16ec0bf40978daa) (w 0x2e40638425012e 0x1afc2d3854b0a16 0x25e04e835b062e 0xfb4166845108e9)) (q (w 0xbe402684190f22 0x3e42d582b905ea 0x974097830d0702 0xac415b85dd066e) (w 0x30436c86d508c6 0x79c04b81290872 0xf1421c83c30c02 0x150c330854b09a6))))) (q (q (q (q (w 0x1afc2d3862f0ab2 0x17dc04e835b062e 0x12c05580490c06 0x110421f842b06ee) (w 0x6c1e3839b0172 0x188a025c0010126 0x2fc04f812702ce 0x19c41c68048809b)) (q (w 0x17ec024c1e50b32 0x12c05f8607009a 0x41e1839b089a 0x2e40498441087e) (w 0x9c0b1404b8036 0x17fa013c173023a 0x186a026c42b0bca 0x10ac02687670e6e))) (q (q (w 0x10ac1e4802702e6 0x40429c40278882 0x8ac12e83b70566 0x7ac11f825508ee) (w 0x181c03a843d013a 0x24c00d804b0882 0x1242ff404d8002 0x19e42fd4049889a)) (q (w 0x41e185f10092 0x9c02680b90862 0x24c000801b0096 0x1fa40ca40018c22) (w 0x3ba00dc43d00fa 0x56c3694027814a 0x7ac0134049814e 0xaec0c8801a8097)))) (q (q (q (w 0x3200dc43d00fa 0x504283849d0aee 0x190c2c7400d83d6 0x18c4201404d8d3a) (w 0x354107800f09ee 0x10f40ae823d03d6 0xc3c39c8510801f 0x10f43458661050e)) (q (w 0x107c293822a8127 0x101429b40978842 0x25e04b830f0a7e 0x1a5415d849901ed) (w 0xf2421e83970282 0x2ae17686b8813f 0x72c187825b0351 0x1fe410240bf866e))) (w 0x18bc29e85610d72 0x82c16e84f709fa 0xd6c21c814100ea 0x3061238117090e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,720960),(1,220453289377796),(6,11474329708199722524713),(7,2576123537790515391476286236065812),(8,92915712589889),(9,21103522911759107427318913219397074964),(10,37887561966790434609303714521077227668),(11,125359090999464),(12,15369412777),(13,257522056942901623685327912965),(14,92917323333684),(15,846840451219170705477801902087),(17,15348087416881559011335),(18,4685909879624235917343),(19,4685869342279451688991),(21,11601795564630783076257944401487460259295891095577),(22,95668787273865),(23,2109620691080713011037521186045972),(24,17114587295),(26,11342250036),(28,54709686304309039325708356),(29,84628054252205136379322373),(30,31149614148981774640306154117089322579876208852996),(31,885524789128048197636),(32,84628054292745779295756308),(33,287234733948715480448282042409),(34,287234733948715503540509540420),(35,1044961019779424409),(36,28413003640132577544970247),(37,4685869342279451713567),(38,124826313813712613996740646),(39,1900670),(40,103670111970456603439382566),(41,8456503320),(42,1126025813877325983),(44,12281708568),(45,174245675650106051011424520144792999608341),(46,16321605477540953281576964),(47,3579064702804680941593),(49,844307751627136604152753627156),(50,63475173286816934754680979),(53,77077876487052612764868761),(54,21270224056100374855973823635758751765),(59,16577863909),(60,1013431976445862045),(63,15717068780757343856017412),(64,16577732765),(65,30528623864990575448195077),(66,1148553160279441567),(67,4685927888524717400084),(69,123708011618457),(70,316951037030894817655019266070),(73,1032473428561955780070832676884),(75,2231322575738395836056638811455508),(79,18777394204020383917014577152044187654),(84,16321605477540953080250372),(85,67798376512288981639533779657914155070),(86,16175005865),(88,51510160846303125385125643014293831686),(89,100615985488004),(90,125359090548836),(91,287229897654938547940042768404),(93,1062191244018993839566072520725),(95,4482699753513599962388957866786836),(96,2576116112871395836035525589147673),(97,11693429337541578008390916895516201113160329101318),(98,3246879176145877762055),(102,8892344074404334141599),(103,128108474048660),(105,1022593785528909978503127744600),(106,396347557225578503),(107,9224453026123362082976),(109,232760535926381816943388860436),(110,95792573088533672794420375614692052753805001514713094),(111,436969416320105756062311413913323630116878),(113,77077470609105457740226710),(115,123707206082708),(117,92363339276341),(118,6490688005465923810244328287346709),(120,1794205),(121,172882718311396300011946335917500507668484),(122,841834289105007645679914549268),(125,421966751508429429063767559281672068415492),(126,12282405028),(130,972877036656992352),(137,7140254970162571326901166078025760),(158,67132017694849138252419386616941191176),(161,586818641307416736232219516969),(162,2576103732866540072422713231327252),(163,8458012419329037948417350308085766),(166,2596462902913909939176202228424754),(170,29319698045376496163766303),(176,2576116112871395894585069658349588),(181,15100870713),(182,4685972943763988234284),(190,314473947768195985546515128359),(193,2596428236361126799469441966415889),(194,4685909892268955181085),(195,609121814252479073479851925638),(198,125356876406952),(204,19275834397737228191942799444249067540),(205,9076653868811560534184),(208,104465887043734),(211,402911603574854764242876942788473521225732),(213,17114710238),(214,28413003640116082991333384),(217,14093884491595489222687),(219,1107986125795221654),(220,131957436039335),(223,631424986976099386259324256413),(224,30226392369554521508356121),(227,38386641692486213363245076),(229,14831845404),(230,8458012419329185535882388134051846),(232,316939248823444847516824272913),(236,6715186855511847149588),(248,6442893336),(250,14757656497436332810258),(261,11363464596172608667668),(262,21270224038767098353662708866796134420),(265,38689906309192431746416660),(266,2596462900193605457090606491222064),(270,120958427103380),(273,28413003667154725400625174),(280,11363487114170745634845),(281,19275996696640531701629421660118761508),(295,140202632208543),(297,140203705950380),(306,3468384238362423631897),(311,35062095702061731427885081),(312,1245273),(325,105015642783903),(326,140200551833772),(329,140200014921903),(332,77078097798421557863170206),(334,3481957),(336,292764215905853465),(341,28413003640132576336879636),(350,21270224078386015904499766873299623953),(351,123709555318944),(361,92916249526296),(363,6442680344),(366,28413003640119931483373588),(370,6235720160275651002503),(372,52780115099669),(374,1010274529195581993108338434110),(376,1013430876934627488),(384,1144046261780881473),(385,188031454347286),(400,572010483352526873),(407,123707206115476),(436,1819489987679658030),(439,8412282806146628501534),(452,4132561614353581309996),(467,29319698045376494552948756),(468,881479805569657511539148365892),(470,405365752670076932),(476,100617461932185),(487,123707205034005),(495,4021840617514677665836),(497,16174915741),(513,1396146674501730323),(549,15571026103),(558,9408947485157673500831),(576,1900727),(581,11437260579666835972137),(582,1878064822462644244),(587,222652312633348),(588,224851335888900),(590,3481897),(591,38386973837467281044987926),(592,38386973837470030428037161),(593,3547445),(594,4685995465611489624084),(601,6235720159176139391109),(603,16577372308),(609,3547417),(612,93394242224481038057799728),(614,272378244440588174445091561510),(615,6936834176749884503041096168972294),(624,97020134199069293020495908),(627,3547433),(628,2029376050683380408324),(629,224851805790212),(632,222105241501740),(639,15301386245),(642,3137847),(645,3547447),(646,1612345847780139015),(647,123703514284062),(651,21269432945554116374103402128552935444),(653,3547457),(658,1878068122608222258),(663,1955584580685928644612),(664,1900598),(665,51177630745803016331848049086362189830),(670,3514709),(672,2810153),(674,3449175),(676,31435318252223393891139606),(679,841834289252572553682914164740),(688,3514721),(689,77078245480487479047192735),(692,107901352276055761768742960),(696,1819524072808636460),(700,15571099672),(702,1720445434923434075),(707,3481969),(709,1860053724098740274),(710,35061247115800046077206548),(715,130870057148278909912252424),(720,2140020493476518051844),(733,98966516727829),(735,16322454054790491575328774),(759,864791195288018969),(764,140202699489439),(789,188022998630479),(791,3383639),(792,3383607),(795,10330428913095199105044),(796,14093884496544566616126),(798,106390194929471083827011616),(799,11437260579666835972127),(801,3383679),(802,316951036920214351563696037910),(804,14563409944),(805,2089180),(806,1974501),(807,4280068014049029439508),(812,2941271),(814,1148518521434792086),(815,819740904289386517),(816,3416405),(819,2089196),(820,115457138711704185023766583),(821,2596462899286320620911296640319520),(823,2089192),(830,1769655),(831,2048093),(835,1612349146516611113),(837,3416373),(842,287233524912201908171026235412),(843,2089053),(845,1802349),(846,3383655),(847,38690312137562053356797984),(849,2089176),(850,16779059357),(851,12282405012),(854,792320315454780923692997541919),(855,140204243271902),(856,2596462902913098066241086680350758),(860,1540300898059354182),(862,11437553318590417379366),(863,3514711),(866,89464680070542517336350758),(868,100617461932165),(872,38690312137562603112677408),(878,15975159621799385645094),(879,188025011970118),(880,125906363785389),(882,10469187605),(883,12282404997),(884,16779092141),(887,945824880326154566981942403105),(889,287229897654938536393492840468),(891,11437274090465717960735),(892,140204243271870),(895,2596462902913799258717260348112944),(898,855784546461016217),(900,9408965512753745215647),(901,14093884489946557562942),(903,2576138397908092222693037859717142),(907,15369699509),(910,14093889002893577429086),(911,316951037510582239310199111718),(926,15100993689),(928,49183728006410635056475348046046183428),(934,1026921332502528168),(936,15570042904),(938,38387674854287123641770004),(939,316947712484917913868308840468),(946,38387453493345594139607071),(948,945862056861521402186974617694),(950,17114734765),(951,1819489987478298665),(952,63473233261624183400983841810992709676),(954,137455128232110),(955,12282404885),(961,9408965512754818834591),(964,1148543261587447976),(966,11437274090465718059055),(971,12655042965143426940990),(972,17114603673),(973,38689205319407381657157654),(975,14093889002892973293630),(977,14496997544),(978,16510755045),(979,17114579134),(984,13134604260167631282212),(989,1585336894332870685),(993,17114636461),(994,17114603677),(995,1148553161084362911),(996,2582796402137187459097),(997,302092432050233696536049893396),(998,15571099801),(1001,11437260579666835873814),(1002,125358822564008),(1003,911162558709727164256689332265),(1004,16510754985),(1005,2596462900193014985622268521349152),(1006,17114734821),(1007,51508903331955636408454958743740792836),(1010,224853684822022),(1013,224306882388046),(1015,132506520920221),(1016,83572547723273),(1018,93089686439286747905204244),(1021,140202632011830),(1023,13134604257418583777316),(1024,15385107032211924385869),(1025,63473233261629926020060007124712349724),(1030,1144000077460652053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s788477,get4 s788477 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s788477 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1d9435681b101bd 0xc3b784f10996 0x95c34f80a3092e 0x94085808d04b2) (w 0x6141ad824704d6 0x2aa046c06f00fa 0x126427b862f0c86 0x7ac21e80830422)) (q (w 0xd6c13386450142 0x94c02186068107 0x199c1eb83e50822 0x10f41e186190c3a) (w 0x17ec0008247009e 0x1d408b87568147 0x23402e40ab887a 0x14f400f8317061e))) (q (q (w 0x159c2b684e70c5e 0x2ac123843d0ade 0x14ba063c35b090e 0x694251858b0fea) (w 0xe940c7856f0ace 0xf5c1f2844f08b6 0x119c23180230576 0x2fe05f80930d2a)) (q (w 0xbc2d180910ed1 0x121c1ad82470126 0xb2064c4330002 0x1c1411b80d10522) (w 0x2342f080af0236 0x118421980c900ce 0x2ac1d285c107ae 0x91c21e801b018e)))) (q (q (q (w 0xe5c0a084410442 0x6142e9848706b6 0x1f94061402d8002 0x162c00f862b0fd6) (w 0x15bc2b384e70c5e 0x118c1eb844f074a 0xb419b833908ce 0x4123843d090e)) (q (w 0x2fa016c3970282 0x185c39e85c100ea 0x18640a08397005a 0x10f405184810786) (w 0x122a016c001048e 0x181c046c267001a 0x401682470c32 0x4f4176402d8146))) (q (q (w 0x2f424b84e70c86 0x1564034809b09d6 0x1b4415d82b90aca 0x1141c187570f36) (w 0x118423183d7066e 0x45c243835b0872 0x9440fa40458002 0x1494321800305da)) (q (w 0x1cc04d84eb1002 0x1b442ad855900d2 0x10e41c187570f36 0x17ea001c35b072e) (w 0xf1c3ff402d805a 0x127400f80a88147 0x13ec15d81ef0c5e 0xbc34a87cb09ee))))) (q (q (q (q (w 0xd6c123843d0416 0x40608141004a 0xcf42a184ce803f 0x24c34a82130136) (w 0x1d408b82dd0156 0x5040008247087a 0x28a05fc397078e 0x13ec19c829d0712)) (q (w 0x69c0f78211016e 0xaec123825904ae 0x10f40a086950572 0x28a060c3c7072e) (w 0x2dc14e83370d36 0x7c105842509f6 0x15cc286862b0182 0x24c01784df0a86))) (q (q (w 0xf1c0a08247087a 0x424380bf072e 0x196435c401f86b6 0xbe02e80290a1a) (w 0x1e34201825f01f5 0x4ec09f850b0916 0x10f418780b70a7e 0x1760ae81eb048e)) (q (w 0x1192016c64d0059 0x17c205fc459068e 0x9840b6402d805a 0x172060c47108da) (w 0x14ca061c463066e 0x1bbc3ab40c78fea 0xc3c29b864306b6 0x604010803e8193)))) (q (q (q (w 0x152c08c84e70d8a 0xd6c0a083130da2 0x18a2010c3cb03a6 0xf5c05140cb8e82) (w 0x82c12b80cb0cce 0x14ec14e84e70282 0xc3c29f84a30fea 0xf1c00d40cb887a)) (q (w 0x50405b81ef0196 0x3ac30c80cb887a 0x32405b40d98002 0xc3c29f84a30416) (w 0x5f2064c487087a 0xbec38e804d0afa 0x50431283c907de 0xd6c243837f0192))) (q (q (w 0x14dc32180d9094a 0x128c3fa86610ab6 0x3ac21e830f0a7e 0x7bc01e404d8002) (w 0x6c05b83ef084a 0x187c1e481410196 0x4075804d0c42 0x1f7a01ec43d061e)) (q (w 0xfc2cb404d87b6 0x8cc0c1856f02be 0x187433383d70146 0xe5c30d81d30912) (w 0x1f421e8001078e 0x3660a0807500de 0x19f433381430c11 0x188432486230792)))))) (q (q (q (q (q (w 0x36603a843d01b2 0xfc18b85410301 0x1d9415e82c5005e 0x186c0e983ef0042) (w 0xd6c1e38397011a 0x50403a806f00fa 0x23433e86088043 0xc04010802f8c92)) (q (w 0x1d400080d908d2 0xf5429840218c32 0xcdc010803c807f 0x8600080eb005a) (w 0x130c330803b0a9d 0x27a01ec5a90b46 0x159c0af858b03de 0xf241cb80a30466))) (q (q (w 0x115c314862303a6 0x119c23183d7089e 0x32c0a0843d0002 0x23605a800101d6) (w 0x1c7200fc087003d 0x7c1e580930b46 0x1614204401f86b6 0xf2c1f78093010f)) (q (w 0x113c00f862103a6 0xc04233846307ae 0x1bfa00fc00108d2 0x119c23183d7089e) (w 0xd6c1e4809f87de 0x7c312861f03a6 0xb404684690602 0x7e010800101d6)))) (q (q (q (w 0x18a41e58043007d 0x119c23183d708ae 0x3ac010843d007f 0x8405a802d0002) (w 0x40e9809e811b 0x186c017835b0796 0x4234830100ea 0x8400f808d0c32)) (q (w 0x7e00080eb005a 0x57402180d50099 0x862e881eb001a 0xd2c017c64b0c39) (w 0x24c1eb80868087 0x74c1f783cb08ce 0x186c026c001090a 0x10c1a5800101d6))) (q (q (w 0x21e00f802d0c32 0xfa017c337005d 0x3ac21e80cb066e 0x1042e2403f8002) (w 0x182c1b784c30e7a 0x4187805d0a7e 0x189c34b8377087a 0xfe00080eb007e)) (q (w 0x7b427383db0e81 0x6c29f806303de 0x50421e830f016e 0xcdc026401b8796) (w 0x6e000861b0036 0x31428a80950399 0x434026c2af0a2e 0x1cf4305406384b6))))) (q (q (q (q (w 0x96c03185c5001e 0x175c0e984850792 0x21c01f801b0c4a 0x7c00080eb005a) (w 0x6e021801e801f 0x53201fc5690f61 0x16842b8844f03da 0xfc1eb83db08be)) (q (w 0xfbc266815f092e 0x74c1e58485072e 0x186421e81410c36 0x3ac016834b0036) (w 0x3c037807d0002 0xf2c010401b803e 0x16ec2ec85d70e7a 0x3c03d807d0036))) (q (q (w 0x3ac21e802d003e 0xa9a007c5f10002 0xbc055401b8a2a 0x17c3fd401f8002) (w 0xd441ae861d0bc2 0x7e0008489003e 0x19741b981b90df1 0x10fc057824f052a)) (q (w 0x8402e86068043 0x10f43ab810b0bc2 0x19fc00084890736 0x7c30e85c108ae) (w 0x10fc042401f8c36 0xd441ae861d0bc2 0x1f142e9401f803e 0x415086170c3a)))) (q (q (q (w 0xa3418187a6805f 0x18bc19b845f07d2 0x26408384b90de6 0x181c28784570082) (w 0x10f401786170c3a 0x181a017c00101d6 0x170439e84570186 0x7c01786170c3a)) (q (w 0x3c1cd8001005a 0x8422b81be803f 0xddc2e085d30c0e 0xd3422f4021887e) (w 0x244111402f87ce 0x17e43d380e304ba 0x174c2f0811b005e 0x840f581550b82))) (q (q (w 0x1ec03a800101d6 0x1ba422e402188ae 0x1abc3d381bd0bc2 0x10fc010835106ba) (w 0xb42010c61d08ae 0xbc178838f06d6 0x185c2e981cb025a 0x192430e84570b82)) (q (w 0x1d4007802d0042 0x7e2f8801f00f6 0x964231844f0181 0x44c3b84021890e) (w 0x70c0e485430ab6 0xf4010804d039a 0xcf419b843d0426 0x25404d84870156))))))) (q (q (q (q (q (q (w 0xd6c000811705ba 0x142c05880a88043 0x14fc09f80290216 0x32425287570c9e) (w 0x95c2318337061e 0x4243835b087a 0x861cd80208053 0xa9c334844f0051)) (q (w 0x2840a385150b46 0x7ac133849f014e 0xa6000848706b6 0xcf419c82f707bd) (w 0x1fd418787d70812 0x34c27b85370b06 0x181c24083c307de 0x186c0e980210052))) (q (q (w 0x10f41ad84870be2 0x861cd800101d6 0xa604d80370359 0xc3c18882d51005) (w 0x9a406384fd0a7a 0x150c2d182a70626 0x662017c1cd0a2a 0x14ca01bc1ef012a)) (q (w 0x8c15387f504d2 0x14fc330851b0946 0x8e026810d01ea 0xc1404887f10359) (w 0xdb402b839101fe 0xfa4168818f0516 0x119c22c845b07ce 0x174c0e5811f0d4a)))) (q (q (q (w 0x185c05c800104b6 0x3ac21e802e807b 0x424281d30736 0xbc21e8036805f) (w 0xa401e804d021a 0x12140e981c70bc2 0x3ac1cd81c10c0e 0xfbc20540298002)) (q (w 0x14ec17a83d70b0e 0x3d408f839108ce 0x10f412d85d30396 0x8c24281d30c2e) (w 0xa41a8836506c2 0x186c2f081d3090a 0x4075843d038e 0xc4a011c0210736))) (q (q (w 0xf240af82c500a2 0x113c35285d28053 0x168c153866904b6 0x12405081470a2a) (w 0x413381eb0c8a 0x51c12d801a805f 0x1e405080a70ba6 0x178401783510026)) (q (w 0x181c0f5804b04ce 0x17040e984850e7a 0x8c324861b0c2e 0x841cd800101d6) (w 0x17c4016800f003e 0xc5c2b88796801f 0x1bc03e85bf092e 0x1d94243835b00ea))))) (q (q (q (q (w 0x122a009c3ef0052 0x99c15385130c62 0xd6c11080128037 0x1af2009c1d3090e) (w 0xfdc0ab84730a0a 0x99c024849706d2 0x80c12c80130c0e 0x121c1ad806f00fa)) (q (w 0x60406984dc8043 0x3441e1813b0066 0x19c2408013015e 0x46c0e9848706b6) (w 0x170401080250bc2 0x4e03d85d300ea 0x84009801b0c0d 0x121c075861b03a6))) (q (q (w 0x852009c5f10002 0xe3c17a826706a2 0xe541e483ef0c0e 0x74c242873d025a) (w 0x185c2e085d30396 0x4c32485f10c36 0x4007807500f6 0x1232007c01f005a)) (q (w 0x85433585a306f6 0x74c1e483ef0f3e 0x4c20f871e8027 0x65c1e481808027) (w 0xab415784970ae2 0x1464272809b017a 0x2ec034807300b6 0x424281d3022e)))) (q (q (q (w 0x3c2fd401b86b6 0x99c264820e801f 0xc7c155401f83d6 0x8e18e87548043) (w 0xb72006c23d0019 0x10cc3b44025863e 0xb618e849e8053 0x122a00fc23b003d)) (q (w 0x18411a402f847a 0x8640a8808f0516 0x7dc22080fd0dce 0x1e243e1828c8067) (w 0x7dc22082930336 0x12da01bc00f0c3a 0xfb40d5403d8112 0x27406d809706a2))) (q (q (w 0x19bc1e1869702ba 0x181c2e080010482 0xfe01b861d0be2 0x1e0c37c828f0ee9) (w 0x1bdc34385e107da 0x14fc29b850b0d3a 0xc3c0ae824108ae 0x430c83d50872)) (q (w 0x1043ee806a8083 0x19bc2f886070cfe 0x115c21f803f0f32 0xde00780370c3a) (w 0xeb2011c4390045 0x158401d86df0c7a 0x16942d384c30a8a 0xc1c21b80290b52)))))) (q (q (q (q (q (w 0xe643a681a3017e 0x97434f824d06b6 0x3f424381170342 0x1a9c05c8009011e) (w 0x8dc0b780050002 0x1622081b703ee 0xa2c2f381d30fb5 0x3f400287a502a2)) (q (w 0x24404a81a104ba 0x93408b83a7004a 0x4243835b0882 0x186401185d2800b) (w 0x34c2ac87ba8047 0x17041dc8022804b 0xf2401240298002 0x17041dc861b0ba6))) (q (q (w 0x121c00280290f4a 0x16220800106b6 0x61a00bc34b002d 0x1d34047818b0012) (w 0x7dc22086e70432 0x2e40028617002e 0x2cc14581a08013 0x178c01986c90dc2)) (q (w 0xeac23340178172 0x1784019834b01fa 0x71c00480170902 0x1400080b9049a) (w 0xdc007800500b2 0xf8c06682d0800b 0xb42004c11f01e2 0xd441c882db060a)))) (q (q (q (w 0x12140e886450b5e 0x47c23380090c36 0x99c2e981cb01e2 0xb430b81c70bc2) (w 0x260008241013a 0x18dc25c86310fa5 0x90404e8009021a 0x26000860704ce)) (q (w 0x12141e4835b0025 0x109c36e401387de 0xfbc3cf871f0b52 0xeb422886b0802f) (w 0x86427f82b903d2 0x8c05080890072 0xd6c01684870942 0x57400082670482))) (q (q (w 0x963268619078e 0x193401286490fa9 0x1400485c10c0e 0xf52012c00f006e) (w 0x4c324844d0e2e 0x186c004826702ba 0x181c0008241004a 0x17c40078037000a)) (q (w 0x261e18010800b 0x40028013809e 0x181c193844a804b 0x2429840298012) (w 0xde00280338002 0x274016814504c9 0xee00085fb0486 0x8341cf82c70105))))) (q (q (q (q (w 0x29c243835b02c2 0x4406e823b005a 0xd6c0168487014e 0x7ac013826702e6) (w 0x243a880010476 0x9401b803b0002 0x2008c5fb000a 0xbac01540138026)) (q (w 0x9bc3e480210de6 0x10e435285d3021a 0x111c00c86190856 0x274121802d0c2e) (w 0x4133800902e6 0x1f641e2861a8033 0xd40118619007a 0x242e0804703fe))) (q (q (w 0x9400c87510002 0x40048011006e 0x1a8c3114005800a 0x1c2412e802e8023) (w 0x163427b85e10c62 0x1f142e9825b0462 0x17c42fd843d03d6 0x181c30e843f08ae)) (q (w 0x440b585c10e7a 0x1418e831f0636 0x661b381b28023 0x118a010c31d0c2d) (w 0x62011c459068a 0xb4200cc63f0a0a 0xbc435282bf08b2 0x8c42e981cb025a)))) (q (q (q (w 0x99c01785030d16 0x17c42fd860703d6 0x840b585c10e7a 0xc7418f831b0022) (w 0xc740294011800a 0x12012c005063e 0x7642fd402784e2 0x9c39e80250be2)) (q (w 0xae002831d0c2e 0x142c38785a90e15 0x178401780a506ce 0xfbc159805504ba) (w 0xf0c215861b02ba 0x4d43e6844900ee 0x17c430885fb0c32 0x9c39e802b0c0e))) (q (q (w 0xc6c0088617004a 0x1e8a008c005063a 0x4600280110636 0x66133823b0031) (w 0x16ba012c0210009 0xdb40eb8393060a 0x96c2f0801f0246 0x35a00cc4850032)) (q (w 0xb4400c8611026a 0xb4c01184630692 0xb5c21583d10c3a 0x9422487cd03e2) (w 0x17ec35180ad087a 0xc7c18e831b004e 0x170200cc011000a 0x4400c801f820a)))))))) (q (q (q (q (q (q (w 0x1418d831f063a 0x46274802c800b 0xe5c001844f0089 0x182c3f58487078e) (w 0x13a4275860f0bda 0x1c4000811700e6 0xcdc18583a88007 0x10e41e3879b0ada)) (q (w 0x182c1ad84870176 0x45c033860f0bda 0x442ed40198002 0x4603880730ba2) (w 0x1afc1d68361062d 0x8b428185091002 0x10e40ae83c70a92 0x17b400d860c8047))) (q (q (w 0x414f85ef0c1e 0xc7c18e85c28037 0x9e016861c804b 0xb4417180030032) (w 0x441f1864d01e2 0x40ff829f0bde 0x6c04e80268007 0x414f85ef0006)) (q (w 0xc9c33e80250b82 0x14012800f0c2e 0x19c353800e8007 0xf0c01c4011800a) (w 0x1fc22386190576 0x8405c80e9007a 0x66053864d03fe 0x174c30c83c700d9)))) (q (q (q (w 0x43038019090e 0x662f8864d0042 0x430382410059 0x6601080190be2) (w 0x186c0ae83c9002d 0x181c1208267090e 0x17c4010800106b6 0xab200bc61d0032)) (q (w 0x5c30b401981da 0xc010800f0022 0x1c1834003800a 0x5e37285c0800f) (w 0x115c2f080310ac5 0x6e052876d087e 0x10dc0a98335000d 0x6c11181e90436))) (q (q (w 0xa6423d835104ba 0x9043ba87c707fa 0x115c3b686070732 0x10fc18e8001053e) (w 0xf540c680670f12 0x111c067843f088e 0xc74007800500ce 0x185c2f88003087e)) (q (w 0x116c0d180148007 0x1a940788467043a 0x4432f40078696 0x19c001800f000e) (w 0x1c42e64011800a 0x8c2eb40158b72 0x1cc0388069013a 0x203413380150b82))))) (q (q (q (q (w 0x19c00380e70022 0x4001816b000a 0x1a9c32f4007801e 0x8b2008c067065e) (w 0x186c0ae86390a0a 0x5ac04e861d04ce 0x17c4352844f0002 0x4400b87ef0b82)) (q (w 0x1c0078003000a 0x5639e86068023 0x74c0ae84e10031 0x17c42e9861b090a) (w 0x5430e801984ce 0xf41e1821b0272 0x1124226864d0862 0x19c0038011064a))) (q (q (w 0x4001816b000a 0x39c00b4007801e 0x1c22b86a500ce 0x1e0018005001e) (w 0x57407980a70455 0x1bc03e81eb001a 0x187430c85fb078e 0x181c2f88309063e)) (q (w 0xc7c2e0873d02d6 0x174c03d85fa801b 0xc0068004801f 0x1c18d86a3000e) (w 0x340738270801b 0x14003800300ce 0x3c0408448801b 0x1c18d8003000a)))) (q (q (q (w 0x119c1d584448023 0xd2c352842b043a 0x184409c8018802b 0xf0c30e86070436) (w 0x113432684310116 0x542e084490d46 0xc7c00680110cfa 0x1403380070636)) (q (w 0x17ea001c00302d6 0x1e00285c100ea 0xa006c0130005 0x19400540118066) (w 0x10bc21884b305ca 0xb4223811b0122 0x185c00780090bc2 0x4411d804b00ce))) (q (q (w 0x40018007000a 0x1f32005c5fb001a 0x1c000800b0012 0xba42fd400b8006) (w 0x1c05c800b063a 0xa40004007800a 0xc84009400b8006 0xc00585c10c2e)) (q (w 0xecc239400b8002 0x4442ac86d10c86 0xf433f85d30f76 0x424384470856) (w 0x74303826706b6 0x185c00984870eee 0x1400181ff0012 0x2e0058001000e)))))) (w 0x1400483cf0af1 0xc00580070002 0xc7c18e801e8003 0xc00380010636)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h122 h124 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u43 := (R (R (R Z4104 u36 36) u100 100) u107 107)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u126 := (R (R (R Z4112 u36 36) u62 62) u100 100)
  have good : Claims4 f s788477 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1293,Z2859,Z4046⟩,⟨Z486,Z1585,(R Z3262 u128 128),Z486⟩,⟨Z777,(R Z2034 u36 36),Z3572,Z777⟩,⟨Z1015,Z2457,Z3823,Z1015⟩⟩,⟨⟨(R u1 Z91 1),Z1341,(R u57 Z2918 57),Z4137⟩,⟨(R u43 Z528 43),Z1608,Z3337,(R u43 Z528 43)⟩,⟨Z809,(R u43 Z2230 43),Z3635,Z809⟩,⟨(R u85 Z1108 85),Z2560,Z3881,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1399,(R u124 (R u121 Z3029 121) 124),(R Z164 u36 36)⟩,⟨Z577,Z1765,Z3437,Z577⟩,⟨Z898,(R u42 Z2347 42),Z3716,Z898⟩,⟨Z1182,(R (R u51 Z2618 51) u59 59),(R (R Z3928 u36 36) u100 100),Z1182⟩⟩,⟨⟨(R u65 Z434 65),Z1557,(R (R u126 (R (R Z3206 u94 94) u122 122) 126) u128 128),(R u65 Z434 65)⟩,⟨Z645,(R u101 Z1939 101),Z3510,Z645⟩,⟨(R u51 Z954 51),(R u43 Z2394 43),Z3762,(R u51 Z954 51)⟩,⟨Z1221,(R u126 Z2790 126),(R (R Z3969 u36 36) u100 100),Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1305,Z2881,Z4056⟩,⟨Z497,Z1589,Z3284,Z497⟩,⟨Z784,(R u42 Z2133 42),Z3578,Z784⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2461,Z3830,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1364 u59 59),(R (R u57 (R Z2929 u41 41) 57) u59 59),Z4164⟩,⟨Z533,Z1629,Z3352,Z533⟩,⟨Z814,Z2276,Z3665,Z814⟩,⟨(R u21 Z1131 21),Z2567,Z3886,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,Z1406,(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z184⟩,⟨Z590,(R u37 Z1875 37),Z3445,Z590⟩,⟨(R Z906 u17 17),(R u126 Z2369 126),Z3722,(R Z906 u17 17)⟩,⟨Z1193,(R u51 Z2654 51),Z3939,Z1193⟩⟩,⟨⟨(R u42 Z463 42),Z1562,Z3211,(R u42 Z463 42)⟩,⟨Z671,(R u37 Z1962 37),Z3517,Z671⟩,⟨Z970,Z2406,Z3776,Z970⟩,⟨Z1235,(R u126 Z2797 126),Z3980,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1312,Z2886,(R (R Z4067 u36 36) u100 100)⟩,⟨Z512,Z1596,Z3321,Z512⟩,⟨Z793,(R u42 (R Z2141 u41 41) 42),Z3613,Z793⟩,⟨(R u21 Z1077 21),(R Z2485 u128 128),Z3840,(R u21 Z1077 21)⟩⟩,⟨⟨Z139,(R Z1388 u92 92),(R u121 Z2938 121),Z139⟩,⟨Z546,(R (R (R Z1654 u92 92) u94 94) u128 128),Z3403,Z546⟩,⟨Z819,(R Z2299 u41 41),Z3690,Z819⟩,⟨(R u21 Z1145 21),(R Z2591 u122 122),Z3909,(R u21 Z1145 21)⟩⟩,⟨⟨(R Z323 u5 5),(R u21 Z1458 21),(R u57 Z3117 57),(R Z323 u5 5)⟩,⟨(R Z612 u92 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3460,(R Z612 u92 92)⟩,⟨Z927,Z2382,Z3747,Z927⟩,⟨Z1199,(R u124 Z2688 124),Z3945,Z1199⟩⟩,⟨⟨(R u42 Z472 42),Z1571,(R Z3234 u59 59),(R u42 Z472 42)⟩,⟨(R Z722 u94 94),(R u101 Z1986 101),Z3524,(R Z722 u94 94)⟩,⟨(R (R Z988 u81 81) u115 115),Z2424,Z3784,(R (R Z988 u81 81) u115 115)⟩,⟨(R u57 Z1248 57),(R u51 Z2812 51),(R (R Z4022 u36 36) u100 100),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2910 u128 128),(R (R Z4106 u36 36) u100 100)⟩,⟨(R u43 Z519 43),Z1600,Z3327,(R u43 Z519 43)⟩,⟨Z797,(R (R u43 (R Z2194 u41 41) 43) u59 59),Z3618,Z797⟩,⟨(R u21 Z1083 21),(R (R (R (R Z2537 u81 81) u97 97) u115 115) u117 117),Z3866,(R u21 Z1083 21)⟩⟩,⟨⟨Z152,(R Z1392 u92 92),(R u57 (R u42 Z2954 42) 57),Z152⟩,⟨Z565,(R u42 Z1729 42),Z3432,Z565⟩,⟨Z883,(R u42 Z2330 42),Z3708,Z883⟩,⟨(R u85 Z1168 85),(R u51 Z2606 51),Z3922,(R u85 Z1168 85)⟩⟩,⟨⟨Z360,Z1511,(R u126 (R u121 Z3137 121) 126),Z360⟩,⟨Z619,(R u37 Z1913 37),Z3500,Z619⟩,⟨(R u51 Z943 51),(R u43 Z2387 43),Z3758,(R u51 Z943 51)⟩,⟨Z1213,Z2765,Z3957,Z1213⟩⟩,⟨⟨(R u42 Z477 42),Z1580,(R Z3258 u128 128),(R u42 Z477 42)⟩,⟨Z749,Z2020,Z3564,Z749⟩,⟨Z995,Z2439,Z3791,Z995⟩,⟨(R u121 Z1268 121),(R u51 Z2823 51),Z4035,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1294,Z2863,Z4049⟩,⟨Z488,Z1586,Z3272,Z488⟩,⟨Z778,Z2045,Z3574,Z778⟩,⟨(R Z1036 u92 92),Z2458,Z3826,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),Z1349,(R u57 Z2923 57),Z4140⟩,⟨(R u43 Z530 43),Z1609,Z3339,(R u43 Z530 43)⟩,⟨Z810,(R u42 Z2236 42),Z3637,Z810⟩,⟨(R u85 Z1109 85),Z2562,Z3882,(R u85 Z1109 85)⟩⟩,⟨⟨Z173,Z1400,(R u121 Z3038 121),Z173⟩,⟨Z587,(R u51 (R u43 Z1782 43) 51),Z3439,Z587⟩,⟨Z899,(R Z2353 u62 62),Z3718,Z899⟩,⟨Z1187,Z2647,Z3931,Z1187⟩⟩,⟨⟨(R u65 Z441 65),Z1558,(R (R u126 (R (R Z3207 u94 94) u122 122) 126) u128 128),(R u65 Z441 65)⟩,⟨Z647,Z1958,Z3512,Z647⟩,⟨(R u51 Z956 51),(R u43 Z2395 43),Z3763,(R u51 Z956 51)⟩,⟨Z1222,(R u126 Z2793 126),Z3972,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1309,Z2883,Z4057⟩,⟨Z499,Z1591,Z3317,Z499⟩,⟨Z787,(R u42 Z2135 42),Z3579,Z787⟩,⟨(R u85 Z1060 85),Z2468,Z3833,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1365 u59 59),(R u121 Z2935 121),(R u1 Z104 1)⟩,⟨Z541,Z1630,Z3359,Z541⟩,⟨Z815,(R u37 Z2278 37),Z3666,Z815⟩,⟨(R u21 Z1133 21),Z2580,Z3901,(R u21 Z1133 21)⟩⟩,⟨⟨Z287,Z1408,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z287⟩,⟨Z591,(R u37 Z1879 37),Z3446,Z591⟩,⟨Z920,(R u126 Z2371 126),Z3724,Z920⟩,⟨Z1194,Z2660,Z3940,Z1194⟩⟩,⟨⟨Z465,Z1563,Z3227,Z465⟩,⟨Z678,(R u37 Z1969 37),Z3519,Z678⟩,⟨Z979,Z2411,Z3780,Z979⟩,⟨(R u57 Z1239 57),(R Z2802 u117 117),Z4017,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1313,Z2889,Z4070⟩,⟨Z515,Z1597,Z3322,Z515⟩,⟨Z794,(R (R u43 (R Z2191 u41 41) 43) u59 59),Z3614,Z794⟩,⟨(R u21 Z1078 21),(R Z2486 u128 128),Z3841,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,(R Z1389 u92 92),(R u121 Z2941 121),Z141⟩,⟨Z550,(R (R (R Z1655 u92 92) u94 94) u128 128),Z3410,Z550⟩,⟨Z820,(R u101 Z2304 101),Z3694,Z820⟩,⟨(R u85 Z1156 85),(R u51 Z2600 51),Z3917,(R u85 Z1156 85)⟩⟩,⟨⟨Z331,(R u85 Z1487 85),(R u57 Z3118 57),Z331⟩,⟨(R Z614 u92 92),(R u37 Z1907 37),Z3467,(R Z614 u92 92)⟩,⟨(R Z932 u81 81),(R u43 Z2383 43),Z3749,(R Z932 u81 81)⟩,⟨Z1200,(R u124 Z2691 124),(R (R Z3949 u36 36) u100 100),Z1200⟩⟩,⟨⟨(R u42 Z474 42),Z1572,(R Z3236 u59 59),(R u42 Z474 42)⟩,⟨(R Z723 u94 94),(R u101 Z1998 101),Z3525,(R Z723 u94 94)⟩,⟨Z989,Z2428,Z3786,Z989⟩,⟨(R u57 Z1251 57),(R u51 Z2813 51),Z4026,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z1338 u92 92) u122 122),(R Z2911 u128 128),(R (R Z4110 u36 36) u100 100)⟩,⟨(R u43 Z521 43),Z1603,Z3328,(R u43 Z521 43)⟩,⟨Z804,Z2223,Z3619,Z804⟩,⟨(R u21 Z1085 21),Z2541,Z3868,(R u21 Z1085 21)⟩⟩,⟨⟨Z155,Z1395,(R u57 Z2955 57),Z155⟩,⟨Z566,(R u42 Z1732 42),Z3433,Z566⟩,⟨Z894,(R u42 Z2336 42),Z3712,Z894⟩,⟨(R u85 Z1169 85),(R u51 Z2613 51),Z3923,(R u85 Z1169 85)⟩⟩,⟨⟨Z400,Z1512,(R u126 (R u121 Z3138 121) 126),Z400⟩,⟨Z622,(R u101 Z1934 101),Z3501,Z622⟩,⟨Z944,(R u43 Z2388 43),Z3759,Z944⟩,⟨Z1216,Z2766,Z3960,Z1216⟩⟩,⟨⟨(R u42 Z478 42),Z1582,(R Z3259 u128 128),(R u42 Z478 42)⟩,⟨Z772,Z2025,Z3568,Z772⟩,⟨Z1011,Z2450,Z3792,Z1011⟩,⟨(R u121 Z1271 121),(R u51 Z2824 51),(R (R Z4038 u36 36) u100 100),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1296,Z2869,Z4050⟩,⟨Z491,Z1587,Z3273,Z491⟩,⟨Z781,Z2046,Z3575,Z781⟩,⟨(R Z1039 u92 92),Z2459,Z3827,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z99 1),Z1352,(R u57 Z2925 57),Z4144⟩,⟨(R u43 Z531 43),Z1614,Z3341,(R u43 Z531 43)⟩,⟨Z811,(R u124 Z2268 124),Z3661,Z811⟩,⟨Z1129,Z2563,Z3883,Z1129⟩⟩,⟨⟨Z175,Z1402,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z175⟩,⟨Z588,(R u51 (R u43 Z1785 43) 51),Z3441,Z588⟩,⟨Z901,(R u126 Z2358 126),Z3719,Z901⟩,⟨Z1188,(R u51 Z2648 51),Z3932,Z1188⟩⟩,⟨⟨Z455,Z1559,(R u126 (R (R Z3209 u94 94) u122 122) 126),Z455⟩,⟨(R Z669 u69 69),(R u37 Z1959 37),Z3514,(R Z669 u69 69)⟩,⟨(R Z957 u17 17),(R u43 Z2399 43),Z3764,(R Z957 u17 17)⟩,⟨Z1223,(R u126 Z2794 126),Z3973,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1310,Z2884,Z4061⟩,⟨Z502,Z1592,Z3318,Z502⟩,⟨Z789,(R u42 (R Z2138 u41 41) 42),Z3610,Z789⟩,⟨(R u85 Z1062 85),Z2474,Z3835,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1366 u59 59),(R u121 Z2936 121),(R u65 Z117 65)⟩,⟨Z543,Z1631,Z3385,Z543⟩,⟨Z816,(R u37 Z2284 37),Z3668,Z816⟩,⟨(R u21 Z1140 21),(R Z2588 u122 122),Z3902,(R u21 Z1140 21)⟩⟩,⟨⟨Z305,Z1411,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z305⟩,⟨Z595,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3447,Z595⟩,⟨Z923,(R u126 Z2375 126),Z3733,Z923⟩,⟨Z1196,(R u124 Z2684 124),Z3943,Z1196⟩⟩,⟨⟨(R u42 Z466 42),Z1566,(R Z3232 u59 59),(R u42 Z466 42)⟩,⟨Z683,(R u37 Z1970 37),Z3521,Z683⟩,⟨(R (R Z984 u81 81) u115 115),Z2417,Z3782,(R (R Z984 u81 81) u115 115)⟩,⟨(R u57 Z1242 57),Z2806,Z4018,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1314,Z2892,Z4078⟩,⟨(R u43 Z516 43),Z1598,Z3323,(R u43 Z516 43)⟩,⟨Z795,(R u43 (R Z2192 u41 41) 43),Z3615,Z795⟩,⟨(R u21 Z1080 21),(R Z2487 u128 128),Z3854,(R u21 Z1080 21)⟩⟩,⟨⟨Z146,(R Z1390 u92 92),(R u121 Z2943 121),Z146⟩,⟨Z555,(R (R Z1656 u94 94) u128 128),Z3412,Z555⟩,⟨Z822,(R u101 Z2313 101),Z3696,Z822⟩,⟨(R u85 Z1157 85),(R u51 Z2601 51),Z3918,(R u85 Z1157 85)⟩⟩,⟨⟨Z344,(R u85 Z1488 85),(R u57 Z3124 57),Z344⟩,⟨(R Z616 u92 92),(R u37 Z1910 37),Z3488,(R Z616 u92 92)⟩,⟨Z936,Z2385,Z3752,Z936⟩,⟨Z1201,(R (R Z2696 u100 100) u115 115),Z3952,Z1201⟩⟩,⟨⟨(R u42 Z475 42),Z1574,(R Z3237 u59 59),(R u42 Z475 42)⟩,⟨Z747,Z2011,Z3559,Z747⟩,⟨Z992,(R Z2430 u107 107),Z3787,Z992⟩,⟨(R Z1256 u17 17),Z2814,Z4033,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1339 u94 94) u122 122),(R u57 Z2915 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u43 Z522 43),Z1605,Z3331,(R u43 Z522 43)⟩,⟨Z806,(R u43 (R u42 Z2224 42) 43),Z3620,Z806⟩,⟨(R u85 Z1103 85),Z2551,Z3875,(R u85 Z1103 85)⟩⟩,⟨⟨Z158,Z1396,(R u57 (R u42 Z2956 42) 57),Z158⟩,⟨Z567,(R (R Z1735 u33 33) u36 36),Z3434,Z567⟩,⟨Z896,(R u42 Z2340 42),Z3713,Z896⟩,⟨(R u85 Z1170 85),(R (R u51 Z2615 51) u59 59),Z3924,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z408 1),Z1553,(R u121 Z3144 121),(R u1 Z408 1)⟩,⟨(R Z642 u5 5),(R u101 Z1936 101),Z3508,(R Z642 u5 5)⟩,⟨(R u51 Z945 51),(R u43 Z2389 43),Z3760,(R u51 Z945 51)⟩,⟨Z1217,(R (R Z2777 u53 53) u62 62),Z3964,Z1217⟩⟩,⟨⟨(R u42 Z479 42),Z1583,(R Z3260 u128 128),(R u42 Z479 42)⟩,⟨Z773,Z2031,Z3569,Z773⟩,⟨Z1013,Z2451,Z3810,Z1013⟩,⟨(R u121 Z1274 121),Z2841,Z4041,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1302,Z2875,(R (R Z4053 u36 36) u100 100)⟩,⟨Z496,Z1588,Z3274,Z496⟩,⟨Z783,(R (R (R Z2112 u97 97) u106 106) u107 107),Z3577,Z783⟩,⟨(R Z1041 u92 92),Z2460,Z3829,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1363 u59 59),(R u57 Z2927 57),Z4147⟩,⟨(R u43 Z532 43),Z1628,Z3351,(R u43 Z532 43)⟩,⟨Z813,(R (R (R Z2271 u100 100) u106 106) u107 107),Z3663,Z813⟩,⟨(R u21 Z1130 21),Z2565,Z3885,(R u21 Z1130 21)⟩⟩,⟨⟨Z181,Z1405,(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z181⟩,⟨Z589,(R u37 Z1873 37),Z3443,Z589⟩,⟨Z903,(R u126 Z2365 126),Z3721,Z903⟩,⟨Z1191,(R u51 Z2651 51),Z3936,Z1191⟩⟩,⟨⟨Z459,Z1560,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z459⟩,⟨(R Z670 u69 69),(R u37 Z1961 37),Z3515,(R Z670 u69 69)⟩,⟨Z967,(R u43 Z2401 43),Z3775,Z967⟩,⟨Z1226,(R u126 Z2796 126),Z3977,Z1226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1311,Z2885,Z4064⟩,⟨(R Z507 u106 106),Z1595,Z3319,(R Z507 u106 106)⟩,⟨Z790,(R u42 (R Z2140 u41 41) 42),Z3612,Z790⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2484 u128 128),Z3837,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1367 u59 59),(R u121 Z2937 121),(R u65 Z128 65)⟩,⟨Z544,Z1632,Z3390,Z544⟩,⟨Z817,(R u37 Z2285 37),Z3670,Z817⟩,⟨(R u21 Z1144 21),(R Z2589 u122 122),(R (R Z3906 u36 36) u100 100),(R u21 Z1144 21)⟩⟩,⟨⟨Z309,(R u21 Z1449 21),Z3105,Z309⟩,⟨Z604,(R u101 Z1895 101),Z3449,Z604⟩,⟨Z924,(R Z2377 u106 106),Z3746,Z924⟩,⟨Z1197,Z2686,Z3944,Z1197⟩⟩,⟨⟨(R u42 Z469 42),Z1569,(R Z3233 u59 59),(R u42 Z469 42)⟩,⟨Z710,(R u37 Z1974 37),Z3522,Z710⟩,⟨(R (R Z985 u81 81) u115 115),Z2418,Z3783,(R (R Z985 u81 81) u115 115)⟩,⟨(R u57 Z1245 57),(R u51 Z2811 51),Z4019,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2898,(R (R Z4105 u36 36) u100 100)⟩,⟨Z518,Z1599,Z3325,Z518⟩,⟨Z796,(R (R u43 (R Z2193 u41 41) 43) u59 59),Z3616,Z796⟩,⟨(R u21 Z1081 21),(R u57 (R u51 Z2490 51) 57),Z3861,(R u21 Z1081 21)⟩⟩,⟨⟨Z149,(R Z1391 u92 92),(R (R u121 Z2945 121) u122 122),Z149⟩,⟨(R Z560 u107 107),(R (R (R Z1658 u92 92) u94 94) u128 128),Z3424,(R Z560 u107 107)⟩,⟨Z823,Z2329,Z3707,Z823⟩,⟨(R u85 Z1166 85),(R u51 Z2604 51),Z3919,(R u85 Z1166 85)⟩⟩,⟨⟨Z346,Z1501,(R u126 (R u121 Z3132 121) 126),Z346⟩,⟨(R Z617 u92 92),(R u37 Z1911 37),Z3491,(R Z617 u92 92)⟩,⟨Z941,Z2386,Z3756,Z941⟩,⟨Z1202,Z2753,Z3953,Z1202⟩⟩,⟨⟨Z476,Z1577,Z3255,Z476⟩,⟨Z748,Z2019,Z3563,Z748⟩,⟨Z993,Z2435,Z3789,Z993⟩,⟨(R u121 Z1265 121),Z2815,Z4034,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u57 Z2916 57),Z4133⟩,⟨(R u43 Z525 43),Z1606,Z3333,(R u43 Z525 43)⟩,⟨Z807,(R u43 (R u42 Z2227 42) 43),Z3632,Z807⟩,⟨(R u85 Z1106 85),Z2557,Z3880,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1397,(R u124 (R u121 Z3026 121) 124),(R Z163 u36 36)⟩,⟨Z570,(R (R (R Z1760 u97 97) u100 100) u106 106),Z3436,Z570⟩,⟨Z897,(R u42 Z2342 42),Z3715,Z897⟩,⟨(R u85 Z1171 85),(R (R u51 Z2616 51) u59 59),Z3925,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z429 u41 41),Z1554,(R (R u126 (R Z3205 u122 122) 126) u128 128),(R Z429 u41 41)⟩,⟨(R Z643 u5 5),(R u101 Z1937 101),Z3509,(R Z643 u5 5)⟩,⟨(R u51 Z946 51),Z2392,Z3761,(R u51 Z946 51)⟩,⟨Z1219,(R (R Z2778 u53 53) u62 62),Z3965,Z1219⟩⟩,⟨⟨Z480,Z1584,(R Z3261 u128 128),Z480⟩,⟨Z775,(R Z2033 u36 36),Z3570,Z775⟩,⟨Z1014,Z2456,Z3816,Z1014⟩,⟨Z1288,(R (R Z2855 u115 115) u117 117),Z4042,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
