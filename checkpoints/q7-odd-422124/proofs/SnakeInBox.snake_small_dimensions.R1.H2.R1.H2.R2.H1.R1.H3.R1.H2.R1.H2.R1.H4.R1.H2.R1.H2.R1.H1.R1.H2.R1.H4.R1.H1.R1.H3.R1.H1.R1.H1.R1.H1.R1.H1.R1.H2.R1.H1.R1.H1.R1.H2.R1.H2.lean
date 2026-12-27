import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2754591 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123155772080156) (lf 57349) (lf 57349)) (lf 7315234853) (lf 186923151409220) (lf 1121531563521802424)) (node (node (lf 96216999387271) (lf 819267) (lf 96216999387271) (lf 96216999387271)) (lf 9002857884217955877012) (lf 1135030266232406172) (lf 3293443)) (node (lf 712735) (lf 12819341497) (lf 13208364209916567371846) (lf 3326269)) (node (lf 10625756950164884652056) (lf 1695939) (lf 140203773452495) (lf 3211631))) (node (node (node (lf 4630618117) (lf 10604019742) (lf 4630618117) (lf 4630618117)) (lf 7449485359) (lf 15101272279) (lf 17114816699)) (node (node (lf 936845489248256140) (lf 126458199326806) (lf 936845489248256140) (lf 936845489248256140)) (lf 8254873627) (lf 105785658223678075989245982) (lf 3375385)) (node (lf 1269787) (lf 1630403) (lf 7047274597) (lf 3244363)) (node (lf 6778298373) (lf 15906513101) (lf 132507057856689) (lf 3539321))) (node (node (node (lf 581639) (lf 819235) (lf 581639) (lf 581639)) (lf 3288719377) (lf 8255135771) (lf 1139544861982818492)) (node (node (lf 1946329107) (lf 876644) (lf 1946329107) (lf 1946329107)) (lf 11658900734477227884572) (lf 140202699514015) (lf 3309861)) (node (lf 981886983952621714) (lf 13893165191) (lf 876643) (lf 3539287)) (node (lf 3288653861) (lf 14027448519) (lf 2056437) (lf 98965710602256))) (node (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (lf 3557187603) (lf 6510321693) (lf 8523849825)) (node (node (lf 99516339658901) (lf 16912449643) (lf 99516339658901) (lf 99516339658901)) (lf 1564735) (lf 123709823844560) (lf 3211569)) (node (lf 990895282651873420) (lf 972891882010476680) (lf 139104127393965) (lf 3375461)) (node (lf 10994736881380318609442) (lf 16174948559) (lf 16712114357) (lf 123155503644696)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 186923151294484) (lf 2056315)) (node (node (lf 96217938911367) (lf 1925187) (lf 96217938911367) (lf 96217938911367)) (lf 516135) (lf 53332690001999) (lf 3514795)) (node (lf 2214797333) (lf 104466222612656) (lf 13208364209366475784230) (lf 3547567)) (node (lf 319523) (lf 1925339) (lf 9372022478413690945710) (lf 3457393))) (node (node (node (lf 9463472261) (lf 136350046027806) (lf 9463472261) (lf 9463472261)) (lf 91277957943850287122137102) (lf 14564384921) (lf 68727732019261)) (node (node (lf 172051) (lf 136353804124246) (lf 172051) (lf 172051)) (lf 12819325083) (lf 123710025162959) (lf 3490073)) (node (lf 87421711769747) (lf 6778626117) (lf 66528037642341) (lf 3178833)) (node (lf 98967590576290) (lf 15906611405) (lf 8892402629997261095088) (lf 3391869))) (node (node (node (lf 11208351879) (lf 876579) (lf 11208351879) (lf 11208351879)) (lf 7583703057) (lf 14832853147) (lf 8523604031)) (node (node (lf 29138736029701) (lf 16912449636) (lf 29138736029701) (lf 29138736029701)) (lf 16980091067) (lf 9371950412022486253726) (lf 3457321)) (node (lf 51129505521685) (lf 127008023109831) (lf 1925347) (lf 3342685)) (node (lf 7046750217) (lf 14966972615) (lf 2056439) (lf 15771762704))) (node (node (node (lf 9887797121270329483268) (lf 12080414772) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12550824083) (lf 105181121531399715726917660) (lf 8389599345)) (node (node (lf 810731505810817156) (lf 136355548954736) (lf 810731505810817156) (lf 810731505810817156)) (lf 8523341871) (lf 1053968771877191842) (lf 3424565)) (node (lf 105014032031887) (lf 1044953874766004360) (lf 69826572574823) (lf 3506533)) (node (lf 1925293) (lf 132506252353741) (lf 16712130775) (lf 15771828248)))) (node (node (node (node (lf 1335431) (lf 139648446742556) (lf 1335431) (lf 1335431)) (lf 11611185293) (lf 122610110881991) (lf 8523833435)) (node (node (lf 927837191354318991) (lf 16643981379) (lf 927837191354318991) (lf 927837191354318991)) (lf 136901614280857) (lf 53332689936415) (lf 3211529)) (node (lf 101715094446217) (lf 12752191664) (lf 9076870068535266394278) (lf 3342661)) (node (lf 1368227) (lf 6241787981) (lf 7584210993) (lf 3473779))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 136904298930329) (lf 139105067180253)) (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 123710025097375) (lf 3277083)) (node (lf 120407060603027) (lf 112163408068740) (lf 136905372803303) (lf 3391829)) (node (lf 385063) (lf 5436465223) (lf 1007715) (lf 3359103))) (node (node (node (lf 1140924423) (lf 16107044899) (lf 1140924423) (lf 1140924423)) (lf 132503030849681) (lf 16846119067) (lf 140203773386943)) (node (node (lf 1946329093) (lf 131956831289446) (lf 1946329093) (lf 1946329093)) (lf 12685058205) (lf 6510338081) (lf 3244331)) (node (lf 85837127663781805736280084) (lf 14564335815) (lf 62129722662957) (lf 3375457)) (node (lf 1333122666856742920) (lf 16040714383) (lf 2056419) (lf 85772107743256))) (node (node (node (lf 112711552868493) (lf 131953475846196) (lf 112711552868493) (lf 112711552868493)) (lf 1387141674136125476) (lf 139103322218701) (lf 1729451534465302640)) (node (node (lf 2080579591) (lf 139654620758136) (lf 2080579591) (lf 2080579591)) (lf 12819325087) (lf 55531981545509) (lf 3359031)) (node (lf 999903581552459918) (lf 745551) (lf 110621361578709332567638062) (lf 3457383)) (node (lf 1532067) (lf 1728595) (lf 2039929) (lf 139648178307096)))) (node (node (node (node (lf 873787397950718084) (lf 10603749406) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 1108007568621101266) (lf 17114833147)) (node (node (lf 82209907429028706310520840) (lf 17046683715) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228358203) (lf 69825364418639) (lf 3244303)) (node (lf 118759605084308) (lf 581699) (lf 9076870067985174806694) (lf 3293511)) (node (lf 3557138469) (lf 5167947789) (lf 132507192107185) (lf 3408249))) (node (node (node (lf 13221798021) (lf 14362001443) (lf 13221798021) (lf 13221798021)) (lf 16040583343) (lf 6376104027) (lf 1139548161054703804)) (node (node (lf 945853788618653843) (lf 136354475212896) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661785629) (lf 140202699612319) (lf 3211553)) (node (lf 837756402579759250) (lf 12027664488512300269574) (lf 136355549880550) (lf 3359063)) (node (lf 6912532487) (lf 7449731143) (lf 811059) (lf 3244417))) (node (node (node (lf 9739988966106397196292) (lf 16912449571) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1080961229026328720) (lf 8389369947) (lf 1148555359906676926)) (node (node (lf 86321931657363) (lf 16107044971) (lf 86321931657363) (lf 86321931657363)) (lf 16980091037) (lf 1013431976714764496) (lf 3522861)) (node (lf 121506572230805) (lf 15637995657) (lf 110016824868412175078228012) (lf 3514795)) (node (lf 483373) (lf 53331750395921) (lf 1859763) (lf 98966247473176))) (node (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (lf 6936804533563976614036) (lf 1135030266232520908) (lf 3195139)) (node (lf 712729) (lf 17114325151) (lf 13134550210374361710628) (lf 3359035)) (node (lf 53328528777241) (lf 1695949) (lf 132507192058031) (lf 3195245)) (node (lf 3288703013) (lf 14698602707) (lf 136905641238713) (lf 98966515908636))))) (node (node (node (node (node (lf 155653) (lf 10469802012) (lf 155653) (lf 155653)) (lf 4094009357) (lf 186923151409172) (lf 9187586568371679461560)) (node (node (lf 96217938927759) (lf 1597540) (lf 96217938927759) (lf 96217938927759)) (lf 9002857885867424645268) (lf 1826911) (lf 3326211)) (node (lf 712711) (lf 12819341489) (lf 13208364209916567371814) (lf 3244351)) (node (lf 10625756950164884619280) (lf 1794255) (lf 140203773452463) (lf 3244399))) (node (node (node (lf 2483200005) (lf 126454441230366) (lf 2483200005) (lf 2483200005)) (lf 4228243495) (lf 136904298930391) (lf 2072701)) (node (node (lf 936845489248256136) (lf 14362173526) (lf 936845489248256136) (lf 936845489248256136)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3408153)) (node (lf 10404224882845128286226) (lf 1728707) (lf 66528037642343) (lf 3260747)) (node (lf 55528894275589) (lf 14027432077) (lf 132507057660081) (lf 3187075))) (node (node (node (lf 4765048839) (lf 1335396) (lf 4765048839) (lf 4765048839)) (lf 7583703087) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 3556941843) (lf 1925220) (lf 3556941843) (lf 3556941843)) (lf 11658900734476825231388) (lf 9371954918371161194702) (lf 3326245)) (node (lf 1286173) (lf 15503909063) (lf 1007723) (lf 3359067)) (node (lf 2617548809) (lf 14966989007) (lf 2007267) (lf 13087408144))) (node (node (node (lf 9731907717) (lf 13087703092) (lf 9731907717) (lf 9731907717)) (lf 483379) (lf 8389369933) (lf 8523817073)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 4228341791) (lf 1859683) (lf 3244337)) (node (lf 990895282651824268) (lf 1044949476048404616) (lf 1080994218401956012) (lf 3391845)) (node (lf 1433773) (lf 132506252353743) (lf 16980549813) (lf 10201366552)))) (node (node (node (node (lf 1335429) (lf 131951865233436) (lf 1335429) (lf 1335429)) (lf 12685025453) (lf 1761367) (lf 8523849851)) (node (node (lf 113810124955783) (lf 1925315) (lf 113810124955783) (lf 113810124955783)) (lf 170428463464486) (lf 69825498701911) (lf 3547567)) (node (lf 1677893641) (lf 104466222612656) (lf 128108608413863) (lf 3178821)) (node (lf 417827) (lf 1053962173398220994) (lf 1974385) (lf 3482023))) (node (node (node (lf 10000343173) (lf 138549069316126) (lf 10000343173) (lf 10000343173)) (lf 11879702695) (lf 136903762043033) (lf 68727731888189)) (node (node (lf 221203) (lf 138552827412566) (lf 221203) (lf 221203)) (lf 12550824091) (lf 140202833862871) (lf 3522841)) (node (lf 102815008792731) (lf 6778560517) (lf 7584161893) (lf 3244369)) (node (lf 94569074278532) (lf 14832738445) (lf 1085498367919390896) (lf 3416479))) (node (node (node (lf 13356032135) (lf 1925155) (lf 13356032135) (lf 13356032135)) (lf 11216124826914795126800) (lf 14967070931) (lf 69827243532351)) (node (node (lf 1677893637) (lf 17046683748) (lf 1677893637) (lf 1677893637)) (lf 139100906021045) (lf 1843297) (lf 3522857)) (node (lf 33537050976269) (lf 118211393151111) (lf 2056427) (lf 3211615)) (node (lf 3288637449) (lf 16040714439) (lf 2023651) (lf 136349106503696))) (node (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 837768498751226002) (lf 139103322218715) (lf 8389599329)) (node (node (lf 810733704834072708) (lf 138554572243056) (lf 810733704834072708) (lf 810733704834072708)) (lf 8523341855) (lf 59930430972003) (lf 3473717)) (node (lf 122608365592719) (lf 647245) (lf 62129856897071) (lf 3539301)) (node (lf 1433763) (lf 16175079633) (lf 17114783975) (lf 131951596797976)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 15906218149) (lf 122609976631495) (lf 8523833403)) (node (node (lf 927837191354310790) (lf 16644595832) (lf 927837191354310790) (lf 927837191354310790)) (lf 16711622809) (lf 69825498701855) (lf 3178765)) (node (lf 119309428007061) (lf 12617973936) (lf 8781695141208057757862) (lf 3162439)) (node (lf 1466531) (lf 7315529805) (lf 7584194609) (lf 3539315))) (node (node (node (lf 13221601413) (lf 548899) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 16711884953) (lf 139104664527069)) (node (node (lf 14161191059) (lf 15033262176) (lf 14161191059) (lf 14161191059)) (lf 33539064504349) (lf 140202833862815) (lf 3490077)) (node (lf 120409073885339) (lf 1630279) (lf 16175145191) (lf 3473749)) (node (lf 6912598055) (lf 6376005711) (lf 1007699) (lf 3383707))) (node (node (node (lf 1677795335) (lf 16107462768) (lf 1677795335) (lf 1677795335)) (lf 11879686289) (lf 9224371956933029675162) (lf 1148555360443678942)) (node (node (lf 3557007381) (lf 136354877866086) (lf 3557007381) (lf 3557007381)) (lf 16980091061) (lf 6510321697) (lf 3260715)) (node (lf 85837127663781805736280076) (lf 15638077639) (lf 68726792429645) (lf 3408225)) (node (lf 1333122667527847944) (lf 8781650092566125265038) (lf 2056403) (lf 86871619387416))) (node (node (node (lf 95118293049477) (lf 136351522422836) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136125460) (lf 123709890863261) (lf 1729451534465237088)) (node (node (lf 253977) (lf 139654889193596) (lf 253977) (lf 253977)) (lf 17114325179) (lf 59930162274341) (lf 3408183)) (node (lf 122058542669966) (lf 876623) (lf 110621361574202983892762670) (lf 3506535)) (node (lf 1925307) (lf 712787) (lf 25233924200) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 13087522846) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 1108004270019068102) (lf 16980599003)) (node (node (lf 82209907429036952849072140) (lf 17047249022) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094124083) (lf 52232641437727) (lf 3522833)) (node (lf 972878684850651272) (lf 680003) (lf 1908841) (lf 3342663)) (node (lf 6778363941) (lf 7315628109) (lf 132507192074449) (lf 3449251))) (node (node (node (lf 73735) (lf 14362632278) (lf 73735) (lf 73735)) (lf 16040452239) (lf 8255152219) (lf 1139548161054572732)) (node (node (lf 1220629) (lf 138553498501216) (lf 1220629) (lf 1220629)) (lf 68723570810925) (lf 140202699579599) (lf 3244321)) (node (lf 981871590655615122) (lf 12027736546106338197510) (lf 1925227) (lf 3408215)) (node (lf 6912598055) (lf 5302181903) (lf 679987) (lf 3342721))) (node (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 1466419) (lf 6241869853) (lf 1148553160883421374)) (node (node (lf 99516071190675) (lf 16108052592) (lf 99516071190675) (lf 99516071190675)) (lf 139100905971885) (lf 123709958095064) (lf 3408175)) (node (lf 121508719730843) (lf 15638077577) (lf 139104396091597) (lf 3539297)) (node (lf 876589) (lf 12396644407632502292496) (lf 1728691) (lf 10201096216))) (node (node (node (lf 43433863667727) (lf 14362894422) (lf 43433863667727) (lf 43433863667727)) (lf 9002857885867424759972) (lf 1008927827197264028) (lf 3227907)) (node (lf 253971) (lf 140200551866527) (lf 13134568224772871192612) (lf 3178813)) (node (lf 53328528777233) (lf 1679555) (lf 140203907735759) (lf 3244397)) (node (lf 4094042157) (lf 14430134419) (lf 136904835801273) (lf 10469531676))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 7315365933) (lf 186922480205844) (lf 1121531562716496056)) (node (node (lf 113810124972175) (lf 15435874371) (lf 113810124972175) (lf 113810124972175)) (lf 516147) (lf 53332690034775) (lf 3350935)) (node (lf 10256777031044749737990) (lf 12819308721) (lf 13208337187768711561254) (lf 3277119)) (node (lf 1335331) (lf 1925327) (lf 140203773255855) (lf 3285391))) (node (node (node (lf 4630683653) (lf 15771877406) (lf 4630683653) (lf 4630683653)) (lf 7449468967) (lf 123709622509721) (lf 8389615709)) (node (node (lf 936845489248239752) (lf 15772336214) (lf 936845489248239752) (lf 936845489248239752)) (lf 12819341499) (lf 140202833862875) (lf 3424537)) (node (lf 10404368998033204142098) (lf 1859779) (lf 7584161895) (lf 3293515)) (node (lf 88255274414894044026257412) (lf 14832738501) (lf 1085498367919587536) (lf 3219847))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 3288702993) (lf 14967087323) (lf 8523735135)) (node (node (lf 29139004497941) (lf 16107044964) (lf 29139004497941) (lf 29139004497941)) (lf 12685107381) (lf 8265145767599913156766) (lf 3375401)) (node (lf 33537051025429) (lf 14430036103) (lf 1941739) (lf 3391835)) (node (lf 7046750245) (lf 16040730831) (lf 2007251) (lf 117657408552976))) (node (node (node (lf 10268778629) (lf 117659824472116) (lf 10268778629) (lf 10268778629)) (lf 12550840499) (lf 6241755165) (lf 8523817057)) (node (node (lf 99516339626117) (lf 17046683755) (lf 99516339626117) (lf 99516339626117)) (lf 8523341883) (lf 6913040483) (lf 3375413)) (node (lf 1302559) (lf 1044953874094915720) (lf 1135037413930401964) (lf 3424613)) (node (lf 1417379) (lf 15101206733) (lf 17114800375) (lf 126454038577176)))) (node (node (node (node (lf 1597573) (lf 136349911810076) (lf 1597573) (lf 1597573)) (lf 15906250925) (lf 6376054855) (lf 8389615707)) (node (node (lf 113811198828687) (lf 16107044931) (lf 113811198828687) (lf 113811198828687)) (lf 12416622745) (lf 53332690001951) (lf 3383707)) (node (lf 2214797321) (lf 12752224440) (lf 131407143297191) (lf 3227973)) (node (lf 811043) (lf 1679437) (lf 7584211053) (lf 3359091))) (node (node (node (lf 11074084997) (lf 139648580960286) (lf 11074084997) (lf 11074084997)) (lf 12819243183) (lf 16711950553) (lf 68726792364093)) (node (node (lf 417811) (lf 139652339056726) (lf 417811) (lf 417811)) (lf 16845856923) (lf 123710025162911) (lf 3162395)) (node (lf 120407194837147) (lf 11953940561512599404548) (lf 8121032805) (lf 3342673)) (node (lf 98967120789636) (lf 15906480269) (lf 1085498367650955440) (lf 3441021))) (node (node (node (lf 891803995215036551) (lf 1335403) (lf 891803995215036551) (lf 891803995215036551)) (lf 11879702673) (lf 14967070875) (lf 69826438225983)) (node (node (lf 3556974613) (lf 15435915366) (lf 3556974613) (lf 3556974613)) (lf 139100906021021) (lf 6510338141) (lf 3162411)) (node (lf 51129237020685) (lf 127008023044231) (lf 1941613) (lf 3318163)) (node (lf 7046832137) (lf 16040845519) (lf 2023635) (lf 138548129792016))) (node (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 1482805) (lf 123709890977949) (lf 8389533793)) (node (node (lf 2080579603) (lf 139654083887216) (lf 2080579603) (lf 2080579603)) (lf 69823216607263) (lf 59930162520133) (lf 3506485)) (node (lf 104464276209806) (lf 745549) (lf 69826438291503) (lf 3359079)) (node (lf 1532079) (lf 15101206673) (lf 17114783959) (lf 136349643374616)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 15906349229) (lf 9076798002144061571270) (lf 8255135803)) (node (node (lf 1187857) (lf 16912449603) (lf 1187857) (lf 1187857)) (lf 136351858458776) (lf 69825364451415) (lf 3244301)) (node (lf 101165338624136) (lf 1597507) (lf 9076843046387410583718) (lf 3211591)) (node (lf 1859747) (lf 6241755205) (lf 111225344864161882050265136) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1335363) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 1117015867454570648) (lf 139104127525053)) (node (node (lf 12013756563) (lf 15772418144) (lf 12013756563) (lf 12013756563)) (lf 68723570860085) (lf 140202699612375) (lf 3522845)) (node (lf 102815008776339) (lf 56630687948871) (lf 16712016103) (lf 3490133)) (node (lf 319495) (lf 7449747535) (lf 1007667) (lf 3408255))) (node (node (node (lf 1677795333) (lf 16643981347) (lf 1677795333) (lf 1677795333)) (lf 16174686381) (lf 1810525) (lf 1148555360443678910)) (node (node (lf 3556941829) (lf 138553901154406) (lf 3556941829) (lf 3556941829)) (lf 12684992669) (lf 12986944728738600452128) (lf 3309867)) (node (lf 85837127663781805736230924) (lf 15638143175) (lf 68726792429613) (lf 3440993)) (node (lf 1333122667527831560) (lf 1712209) (lf 2056371) (lf 10200834072))) (node (node (node (lf 918820095555379332) (lf 138550545711156) (lf 918820095555379332) (lf 918820095555379332)) (lf 1387137825643986964) (lf 139103322218653) (lf 3162371)) (node (lf 5838725145) (lf 12819226783) (lf 13134568226422340206660) (lf 3473719)) (node (lf 53328528793625) (lf 876635) (lf 140203907735783) (lf 3539303)) (node (lf 1053944579064430754) (lf 745555) (lf 136905775456441) (lf 10469269532)))) (node (node (node (node (lf 1409359877) (lf 117658348077086) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 1108007568621101254) (lf 16980598971)) (node (node (lf 97316511015049) (lf 123159664394326) (lf 97316511015049) (lf 97316511015049)) (lf 8254890043) (lf 69825364418591) (lf 3178773)) (node (lf 118759605084296) (lf 811075) (lf 62129454243941) (lf 3162443)) (node (lf 3557072901) (lf 14027432133) (lf 132507192074417) (lf 3473785))) (node (node (node (lf 4764803079) (lf 15033172003) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 6376087635) (lf 1139548160517701820)) (node (node (lf 1677893651) (lf 139653010145376) (lf 1677893651) (lf 1677893651)) (lf 68723570810909) (lf 122609976598687) (lf 3178789)) (node (lf 981886983952629915) (lf 14430101703) (lf 893035) (lf 3473751)) (node (lf 95668720124038) (lf 7449862223) (lf 1666398938913718322) (lf 83572547584016))) (node (node (node (lf 9731907719) (lf 17046683683) (lf 9731907719) (lf 9731907719)) (lf 434227) (lf 6510321741) (lf 8523849849)) (node (node (lf 99516339626131) (lf 16643981419) (lf 99516339626131) (lf 99516339626131)) (lf 139100905971869) (lf 123709958095056) (lf 3522863)) (node (lf 846763051944411276) (lf 15638143113) (lf 139104396091565) (lf 3309923)) (node (lf 385059) (lf 12396716465226540220432) (lf 9224480056518695862450) (lf 13087473688))) (node (node (node (lf 9961593105864873598982) (lf 15033172035) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 9002857885867424759956) (lf 1135030266232520860) (lf 3252619)) (node (lf 712723) (lf 140200551768223) (lf 13134568226422339960868) (lf 3244349)) (node (lf 53328528744465) (lf 1794253) (lf 140203907735727) (lf 3342701)) (node (lf 7315267629) (lf 5570600981) (lf 1121531563521933528) (lf 13087506460))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307602444) (lf 1531274456344330260) (lf 1121530463204868280)) (node (node (lf 113811198713999) (lf 15436636262) (lf 113811198713999) (lf 113811198713999)) (lf 417831) (lf 69825498701915) (lf 3416479)) (node (lf 1253401) (lf 12685090993) (lf 13208364209916567142438) (lf 3350935)) (node (lf 303139) (lf 1794243) (lf 8855513644349823500462) (lf 3342703))) (node (node (node (lf 4630814725) (lf 131951999451166) (lf 4630814725) (lf 4630814725)) (lf 7449600047) (lf 16711885015) (lf 8389615677)) (node (node (lf 1204243) (lf 131955757547606) (lf 1204243) (lf 1204243)) (lf 12685107355) (lf 123710025195679) (lf 3473689)) (node (lf 10404369013426501148690) (lf 1613893) (lf 8121032807) (lf 3342667)) (node (lf 99517413499013) (lf 15906480325) (lf 1085498367919587504) (lf 3342715))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 7583703085) (lf 16846135515) (lf 8523735103)) (node (node (lf 1946361877) (lf 16643981412) (lf 1946361877) (lf 1946361877)) (lf 12685107357) (lf 9371954918371161129118) (lf 3408169)) (node (lf 33537319477269) (lf 15503777927) (lf 1958123) (lf 3277149)) (node (lf 3288653833) (lf 14027448463) (lf 2007219) (lf 126453501706256))) (node (node (node (lf 10268844169) (lf 123157382692916) (lf 10268844169) (lf 10268844169)) (lf 12148170899) (lf 8389369885) (lf 8523751521)) (node (node (lf 702645114753925252) (lf 17047576702) (lf 702645114753925252) (lf 702645114753925252)) (lf 4228243487) (lf 106993846205060452603936802) (lf 3391797)) (node (lf 4228112411) (lf 1044953874766020744) (lf 1957999) (lf 3457381)) (node (lf 1532077) (lf 16174948557) (lf 16712130791) (lf 10201423896)))) (node (node (node (node (lf 1204359) (lf 138548935098396) (lf 1204359) (lf 1204359)) (lf 12684992677) (lf 1540282755446358086) (lf 8389615675)) (node (node (lf 927837190414786694) (lf 16107724912) (lf 927837190414786694) (lf 927837190414786694)) (lf 16711622837) (lf 69825498701903) (lf 3178761)) (node (lf 1261025489527668744) (lf 12752224432) (lf 9076870068535266394310) (lf 3293509)) (node (lf 1351843) (lf 5436448837) (lf 62129856946225) (lf 3391859))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 15101272217) (lf 14020088513050138345532)) (node (node (lf 679955) (lf 15033204832) (lf 679955) (lf 679955)) (lf 9224227824150620029082) (lf 140202833862863) (lf 3244315)) (node (lf 102814874558611) (lf 13758931077) (lf 8121098345) (lf 3375445)) (node (lf 1368103) (lf 1695823) (lf 1085497268139327664) (lf 3539325))) (node (node (node (lf 1122313) (lf 1925283) (lf 1122313) (lf 1122313)) (lf 16174686383) (lf 14698569883) (lf 14093884496544365527102)) (node (node (lf 29139004465157) (lf 15772467302) (lf 29139004465157) (lf 29139004465157)) (lf 12685058221) (lf 6510338129) (lf 3195179)) (node (lf 85835946946058649289785356) (lf 8486466157489704943750) (lf 68727060930661) (lf 3342687)) (node (lf 1333122667527847972) (lf 14966972559) (lf 2023603) (lf 139647641436176))) (node (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 33538661720085) (lf 139103053766813) (lf 8121098337)) (node (node (lf 204819) (lf 138555109113976) (lf 204819) (lf 204819)) (lf 11732696719070832476190) (lf 59930162520101) (lf 3522869)) (node (lf 122058542669978) (lf 876621) (lf 110620845065368920025317422) (lf 3408231)) (node (lf 1925295) (lf 16174948497) (lf 16577781975) (lf 138548666662936)))) (node (node (node (node (lf 1597587) (lf 98966650126366) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 999917878962176198) (lf 114248139091603012690067514)) (node (node (lf 82209907356971112272592904) (lf 16913031292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1531963) (lf 52232909938719) (lf 3211535)) (node (lf 118757524668552) (lf 565315) (lf 9076870068535266164902) (lf 3227975)) (node (lf 1351717) (lf 7315497029) (lf 132507192107217) (lf 3375481))) (node (node (node (lf 13221666949) (lf 1597603) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 1794139) (lf 1139548161054703836)) (node (node (lf 14161240211) (lf 131956428636256) (lf 14161240211) (lf 14161240211)) (lf 68723570860061) (lf 122610245099679) (lf 3178785)) (node (lf 120409073901723) (lf 56630687883271) (lf 16712081641) (lf 3539285)) (node (lf 843815) (lf 6375989319) (lf 811091) (lf 3178881))) (node (node (node (lf 1677860873) (lf 16644333688) (lf 1677860873) (lf 1677860873)) (lf 16174686353) (lf 6510321755) (lf 1148555360443547838)) (node (node (lf 83417800140907063963435012) (lf 139653412798566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16980091053) (lf 1013431976714764496) (lf 3326251)) (node (lf 103914386186389) (lf 14564253833) (lf 110016824881924623630434348) (lf 3490145)) (node (lf 385069) (lf 53331750412305) (lf 1859795) (lf 10939990040))) (node (node (node (lf 918828891648401540) (lf 139650057355316) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387141674136010772) (lf 139103053652125) (lf 3187075)) (node (lf 204807) (lf 17114325167) (lf 13134568226422340206628) (lf 3522871)) (node (lf 18143888220177) (lf 12175328519692063703106) (lf 132507192058063) (lf 3178861)) (node (lf 1417261) (lf 679955) (lf 136905641238745) (lf 10940022812)))) (node (node (node (node (lf 4630585349) (lf 123155906297886) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 1108007568553951430) (lf 17114816731)) (node (node (lf 792713258540826760) (lf 14362116182) (lf 792713258540826760) (lf 792713258540826760)) (lf 8254906427) (lf 105785658228184424664121374) (lf 3277079)) (node (lf 972878684850651272) (lf 1614019) (lf 66527500755045) (lf 3195211)) (node (lf 6778429477) (lf 14832771277) (lf 132507191877809) (lf 3506553))) (node (node (node (lf 319495) (lf 15033720928) (lf 319495) (lf 319495)) (lf 1450033) (lf 8255168603) (lf 9335178535360133824700)) (node (node (lf 29139004465171) (lf 15435874404) (lf 29139004465171) (lf 29139004465171)) (lf 68723570745373) (lf 140202699579551) (lf 3195173)) (node (lf 981886983818403986) (lf 15503843527) (lf 909419) (lf 3490135)) (node (lf 126455515504802) (lf 6375989263) (lf 2023669) (lf 10939924496))) (node (node (node (lf 10268778631) (lf 17046986878) (lf 10268778631) (lf 10268778631)) (lf 3959857203) (lf 8389402717) (lf 8523849841)) (node (node (lf 86321931657349) (lf 16644923512) (lf 86321931657349) (lf 86321931657349)) (lf 139100905906333) (lf 123709958062288) (lf 3178801)) (node (lf 990895282651873428) (lf 1044953874766020804) (lf 132507057627309) (lf 3342691)) (node (lf 483375) (lf 15101206735) (lf 16980582645) (lf 117657945423896))) (node (node (node (lf 87420906365063) (lf 15033983072) (lf 87420906365063) (lf 87420906365063)) (lf 9002839869819446395028) (lf 1135028616763637916) (lf 3260675)) (node (lf 253959) (lf 1144019321196232862) (lf 1892455) (lf 3277117)) (node (lf 10625473221738958618640) (lf 1925325) (lf 132507191861423) (lf 3162479)) (node (lf 4094009381) (lf 6241689621) (lf 1121531563521933496) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a30bc5430c2d 0xa0a47ac3350912 0x7d213cc2790b8e 0x1d8a47bc2f305ee) (w 0x170431e48f98f56 0x334139463d8c82 0xa3413e464184ba 0x12ec20a48fb85a2)) (q (w 0x1ecc39c48fd8bda 0x24063d986f091ff 0xa2a3d4c7ab0f51 0x1b440f082e90362) (w 0x240e003867b0cfa 0x194a482c23b011d 0x100a483c5cd0ba6 0x17b420c490987e6))) (q (q (w 0x1ec63d987b09217 0x105e20b85cd0839 0x9ca20ec4a9067a 0x178c47745cd818a) (w 0x172431b490d8bc2 0xbc417a81f4921f 0x244e304864e9223 0x22e248ac4e50a01)) (q (w 0x1f8248bc433085e 0x245e48b87ed085a 0x1cba48cc6190c75 0x23ca48dc7390f66) (w 0x18042e485e50c72 0x181c2df8604923b 0x181e3d2871e8c0b 0x246248fc2f902d9)))) (q (q (q (w 0x178c48c492185a6 0x246c202492385a6 0x16f2492c3f3081e 0x17f23c6c68d0f1a) (w 0x12cc26d49278bbe 0x179c29a85fc9253 0x24b645888b91257 0x2272374c79b0dd1)) (q (w 0x132497c42f0852 0xbe432b4931868a 0xa2c48086e49267 0x24de3d58730926b) (w 0x49a3abc7590ead 0x49a150c4410542 0xd0c20d412783be 0x24e62ef86008883))) (q (q (w 0x22f249dc4ad0831 0x186431c493d885e 0x25061a28416927f 0x9f24a1c5370c09) (w 0x10cc43949458b9e 0x2526378828a928f 0x20024a5c3eb09c1 0x97413a494d885e)) (q (w 0x17942f488ac929f 0x17842ef887492a3 0x171c2ea863892a7 0x1ace34486b292ab) (w 0xddc36a874d0e49 0x17a4300495783c2 0x178c2ef887292b3 0x25761a2801892b7))))) (q (q (q (q (w 0x178c4afc2d30c75 0x258e17c831092c3 0x1b5e0f086850dad 0x106a49ac935129d) (w 0x1eac3cc49658b8a 0x97449a49678dce 0x25a617c8172926b 0x18ea4b5c5b909f1)) (q (w 0x7d24b6c2dd0bc6 0xe741b3496f8c3a 0x8240fa439d86ca 0x25ce3d586e692e3) (w 0x224e42b88930031 0x18f24bac5c50c75 0x1bb24bbc4770ab6 0x9d44bcc7350eb2))) (q (q (w 0x22a24bec40512f7 0x1cca4bfc4290866 0x13e420287670f16 0x260e3ac87349303) (w 0x1fba4c2c5e50bfd 0xc844ae498788be 0x26262a6863c92bb 0x10144c5c9370f31)) (q (w 0x263e10681f4931b 0x1db24c8c2f505e2 0x11bc1c549938f66 0x265e2dd8404932b) (w 0x180236ac6d503c1 0x12cc26f49998bca 0x267622484da9337 0xe2a4cfc47512d9)))) (q (q (q (w 0x13841e48445074a 0x12cc4b449a189be 0x205440d801892d3 0x268e16c83129037) (w 0x1eb2374c6e90f59 0x19c08b47ad8f36 0x269e033811c934b 0x1b1a4d4c25d04e1)) (q (w 0x73c4d5c6e70f56 0x130e22684c2935b 0x1e024d7c5bb04e5 0x194a303c3770c0e) (w 0x1e5433d47818c32 0x26ce00386d11363 0xb2e16582db03e9 0xddc00389b10e41))) (q (q (w 0x26d63ca87209363 0x114a4dbc48b081d 0xa2a4dcc12d08de 0xb7c0fa49bb84ba) (w 0x11dc4ca42cd859a 0x26560cf84f885bf 0x13d2341c6850d05 0x1cc43b184010b6e)) (q (w 0x1d6439f46858d0e 0x1cc60cf81ce8d0f 0x1cfe23080d30805 0x18741c5856103e9) (w 0xb3431e863b0c36 0xb6418742df85be 0x64416f82330456 0x19843f742df8fd2)))))) (q (q (q (q (q (w 0xc8419f82df0ac3 0x1a34397873f0fa2 0xccc245840f0e72 0x177c2b042df87e6) (w 0x17fa16fc2df0ac3 0x1d8e2f08739851e 0x142c2f382df0fb2 0x26f633387ea85bf)) (q (w 0x1fc416f83430fbd 0x26fe11581bc85bf 0x19544e0c2330379 0x196a4e2c5c11387) (w 0xd442d649c79382 0x19b43f581bd0456 0x12c0c885e70bfa 0x6f24e4c50d0a16))) (q (q (w 0x8cc02589cb8322 0x179c4e289c8939b 0xb7c286804b0322 0x270e30c89c2938b) (w 0x1fba4e4c04b0322 0x179c16f89c9138a 0x19b445342df8a1a 0xc3a4e4c3f3138b)) (q (w 0x6440de89cf8456 0x1bb412e82730562 0x33420187350d12 0x8ac2d689c893a3) (w 0x117c0c889d1037a 0x274633688709393 0xfcc20749d3851e 0x8ac2d689d293ab)))) (q (q (q (w 0x10441a889c9037a 0x19542e085fd0bfe 0x12c0c885e7139a 0x271c16f850d0a16) (w 0x143402581910bce 0x10442e085fc938f 0x7d2208c65b0caa 0x1a2c35549c98c42)) (q (w 0xc4416a89108d57 0x31c3fc49cd8626 0x19f433d800693a7 0x19f634689488cf7) (w 0x22b2346c19f1195 0x1cd420183f30686 0x1a3413a86ed0d12 0x271c22f80cd04ba))) (q (q (w 0x67c44f468985be 0x100c48d89b68d1b 0x16ec201494987e6 0x273a4ecc27513af) (w 0x198434449cf8466 0x16b41d085648d13 0x4ac0b749db8b4e 0x1784330887693bb)) (q (w 0x1984147887693bf 0x271c34489df0bfe 0x1b2a344c50b0bce 0x1a2c37b46cb8d16) (w 0x271e066894e8def 0x782345c68b0ddd 0x1b440f046ef9366 0x26ce2dc828a8da3))))) (q (q (q (q (w 0x7d2390c72106ed 0x1e2c3c449df858a 0x1b9c3d586a28f13 0x23e436346e7821e) (w 0x83e107827c93c3 0x274a4f1c0cd04e9 0x2d413549d3819a 0x279e12d828093cb)) (q (w 0x1a8a4f4c5e70bfd 0x19d400349eb926e 0x67c46446758cee 0x27b6168880e8cef) (w 0xd0c45580f905bd 0x1b263c586c893df 0x152c4e449f18d4e 0x61c0c589e29393))) (q (q (w 0x27d602b87c493e7 0x1a92344c68913dd 0x186432a46a58f36 0x26fe0c889be8f37) (w 0x22b24f7c3f3136d 0x270e0c880f91386 0x3e44fbc667114d 0xd444e189bf0b5a)) (q (w 0xd0c34485df0bfa 0x1434285804b0bce 0x32408742df85be 0x1a263d186ac86a3) (w 0x2522356c2930bfd 0x1da427e494988c2 0x34c4a447698eb2 0x270e3d986c49293)))) (q (q (q (w 0x4b40af49f98de2 0x27f6080882a93f7 0x180a4ffc2930c09 0x277a500c2910bc2) (w 0x170435649df859e 0x10cc4ff4a038caa 0xb7e28582df140b 0x22f44ffc43113fd)) (q (w 0x281c4e08a02940f 0x22724e0c04b0322 0x10b43f08a0381f2 0x104432a85c10bfa) (w 0x12c0c881bd0466 0xb7c286850b0bce 0x8ce07c88ac837b 0x27040de87f10686))) (q (q (w 0x179c285850d05be 0x104636581ce837b 0x1d82285c4bf0831 0x13da286c6f10f66) (w 0x270613a86f18b72 0x281e2d683a10b4d 0xc44186824d13bd 0x282e23389089413)) (q (w 0xc34189825311ed 0x25662118958941b 0x18e42ea820904f5 0x20c0514a0f841a) (w 0x284e23384029423 0xd841b283eb0a71 0x14c42ff45398842 0x82c12c4a158bce))))))) (q (q (q (q (q (q (w 0x285e188830d0462 0x1d9250cc5e112b1 0x128c20a47658f5a 0x82413c47ad87f2) (w 0x238c4ef4a1b8626 0xb540fa4a1d85a6 0x12cc32b42c7858e 0x9940d5827a943f)) (q (w 0x14d43014a2183ce 0x47c016827e9447 0x93c1884a2581c6 0x11c41f284e0944f) (w 0x18bc3b284f69453 0x236a3b2c5550336 0x153431c4a2b8a6e 0xc4c12a8910945b))) (q (q (w 0x1e2c3b84a2f861a 0x28c625684de8ee3 0x1d92519c1b70a09 0x11cc2704765857e) (w 0x128c23684da946b 0x1db64e1876c946f 0x101a39ac7690e69 0x1e2c3b3476992f2)) (q (w 0x47401581188ecf 0x270e29886048f17 0x277c488822b0621 0x94c488422b859e) (w 0x8f251cc30d0626 0x8ac488824d0106 0x8ae51c82cf13be 0x8f631d85d504f9)))) (q (q (q (w 0x100420284550176 0x28f610683129477 0x18e431d83a90ac6 0x290609582ae947f) (w 0xae015802d04f1 0x238a4c5c98b0805 0xfcc4504a438c72 0x25c61168970948b)) (q (w 0x25c2523c0470a29 0xc4c13e828304ca 0x22604481728507 0x1382524c52b118d) (w 0x1a0c0034a4b8742 0x29362f585108d07 0x1452527c4ab082d 0xb841864a518bde))) (q (q (w 0x14bc29688c494a7 0x295e03f80a294ab 0x140a52cc5670ca9 0x83c13f4a5b89ca) (w 0x2976255890a841f 0x18ec10984710ac5 0x173c13d85c90c72 0x141252fc5e10c02)) (q (w 0x9243f54a6189ca 0x272432a47bd8f7a 0x1f3412488ea94c7 0xfac299836694cb) (w 0x114024809e94cf 0x29ae488831094d3 0x7d2536c2311391 0x284a537c2d70592))))) (q (q (q (q (w 0x10b44a14a7181a6 0x29d61a38a6694e7 0x196c32b857d1391 0xddc4da870c94ef) (w 0x954189470d865a 0x151431c49b5859e 0xc3413e82830baa 0x198c479428385a6)) (q (w 0x172432d4a798cd2 0x8440d546598cb2 0xf4448240318062 0xc60c780308423) (w 0x9aa0dfc191037d 0x151c2c4426b8326 0xd3e190834e8b13 0x13a22c3c5470b0d))) (q (q (w 0xc7c19844e9864a 0x1076210841c8663 0x15922b1c5450ac5 0x63c0d545658a8a) (w 0x6b60c781ac8357 0x27920d4c18f0351 0x63c4b8465b8556 0x23ee07088fa920b)) (q (w 0x155a2acc53d0ab1 0xc5c19645578a7a 0xce618c8338865b 0x15c219dc3190675) (w 0x14fc2b945718a7e 0x15be29f856e8ae7 0x692273c54109cd 0xb6c50741a5830e)))) (q (q (q (w 0x268618f89a092e3 0x28ea4f2c1f11441 0x61c4814a0f8bc6 0x1a0634080069207) (w 0x1a33cc679000d 0x1b340f040078cfe 0x1b3636781e08cff 0x81a0f0c6d303c1)) (q (w 0x1b6c11442078db2 0x8a636e82288d9f 0xdda151c6f90545 0x1c7c1bb46d38e3a) (w 0x1b6e39183768db3 0xdda36ec72506ed 0x1d0c22143778e4e 0x110e3a284428df3))) (q (q (w 0x139a38ec75f09cd 0x1e3c2de44e78eba 0x1c8e3c985bc8e3f 0x185a2dec7910b79) (w 0x1ecc15146178f4e 0x1be63d986f88547 0x1c7a221c7ab0885 0x1d64354471f8f56)) (q (w 0x1ad638486b48d53 0x81a34dc7090d35 0x1c2411442078e12 0x1c263d187128453) (w 0x19fa389c7a30efd 0x1e8c369467f8f46 0x1afe3d286be8da7 0x19e2392c7a50ef1)))))) (q (q (q (q (q (w 0x1e9436646798f4a 0x1b663d286d88d9b 0x1a38bc7950e2d 0x1e140f040078f0a) (w 0x1b6e3c286da83c3 0x1c62387c74d0e1d 0x1d3434047198e9a 0x1b763a686dc8d03)) (q (w 0x1c02361c7070d85 0x222c00c47018e0e 0xe061c080188e0f 0x62191c3230031) (w 0xc5400c431f863e 0xc861908018862b 0x62192c3250031 0xe1c00c437b86f6))) (q (q (w 0x1c9e4418018870f 0x623a1c8970031 0x223c00c47459136 0x1d6643d80188e9b) (w 0x623aec8870031 0x21fc00c475f8fba 0x1dfe43180188ef3 0x623c2c7c30031)) (q (w 0x5c1c540198ffa 0x1e3e41b838a802f 0xe2a006c00d0715 0x213c3c740138026) (w 0x1c1e42787068717 0x196a274c19509d1 0x20d418a465b8326 0xc960ca8324862b)))) (q (q (q (w 0x139a38ec18d0e39 0x210c39344e7831a 0x1d0e42d87428e4f 0x1d323a2c85f0e89) (w 0x20ec3ac474d90a6 0x1d76423875c8eb3 0x1de23afc7d70ebd 0x20c43bf4779907e)) (q (w 0x1e163df87848eff 0x25c200cc7f70031 0x67c4e0478f8bc6 0x1e4e0cf84fc8f23) (w 0x1e560cf896b04e1 0x6aa3d1c05f14e9 0x83e13f820f005a 0x1e564b988f90f29))) (q (q (w 0x3400980171125 0x12bc00947a591be 0x85431d47a7894a 0x259c13947ab8ac6) (w 0x1f0e4c685f28f67 0x14f40fe839712ad 0x21aa3eec4f709f2 0x23423fec8710ad2)) (q (w 0x18da41bc51f0a52 0xf8c26b47ab8f56 0x19641058a6c90c7 0xbe4188830d0cae) (w 0x13da43dc5ed097e 0xc4243fc6eb0ece 0x8dc04f488385ee 0xd413d409f845a))))) (q (q (q (q (w 0x222e4f28265110f 0xc343c7822d03ea 0x58a447c2830626 0x26c244bc2790062) (w 0x102244dc3f707ea 0x31c4b5c10f13d6 0x84c2b1497188c2 0x18ec13d898d8752)) (q (w 0x26c62e485cf0c72 0x25cc49b899704e5 0x18ec106896e932f 0x6e4377496f8c7a) (w 0x186432b41b38366 0xb4c2f1888e8373 0xd410981aa9383 0x18ec2ea827b04fa))) (q (q (w 0x222c13e40358c7a 0x9340fa488b84ca 0x13c052424d84a6 0x94e0cb803103aa) (w 0x140a4f2c0ef0cf5 0x27ae2728569036e 0x106a055c0ab0249 0x6dc52d4a218ba6)) (q (w 0x18741328a409477 0x74a536c30f049a 0x98c3774a758512 0x29ee0e8828b0342) (w 0x29f60c48187039d 0x186c25b83f91371 0x99c1fd80b89373 0x29d253fc0dd0252)))) (q (q (q (w 0xd0c28c4a758d96 0x2f407b86829503 0x1a0a541c10f0196 0x3bc541805500a6) (w 0x2a1e05d8404950b 0x6e2524c52f1491 0x153449f4a898bda 0xf3425a87a49517)) (q (w 0x2a362f6879b1512 0xbe4547c0f31051 0x24fc31d83a9151a 0x22a433388f10c32) (w 0x1e32546c5e30cde 0x65c1404a9189da 0x187431d4a938176 0x2a5e17c8a88952b))) (q (q (w 0x8240d54a99897e 0x2a6e1d4863a8413 0x1e9254ec33d11f9 0x2a3254fc4bd096e) (w 0x4340e84a8d85a6 0x4363658189030e 0x239c00680130e89 0x1b403180a49543)) (q (w 0x1b602e8a5680c7 0x210252bc2f9061d 0x2a8e0c3818d09ee 0x13d24f2c0f713c9) (w 0xc7444088950a9e 0x1fc3a14aa5862e 0xbbc0f08704954f 0x245446a4aa98532)))))))) (q (q (q (q (q (q (q (w 0x105a555c3330686 0x1b44494aad897a 0x19b44774aaf80c6 0x2a36546866f1563) (w 0x2ace18d83170801 0x1fc498806f14d1 0x29b43a2891100ba 0x239c3e783ef00c6)) (q (w 0x29fc16e88ed10be 0x18c036874280bb 0x172036ca7f07de 0x24fa02ec2dd14ae) (w 0x23dc5444a698aba 0x2ade49f855d156b 0x1b2c029803f03a1 0x2aee2ae88f69573))) (q (q (w 0x203c415806d0f99 0x1b60bc817502fa 0x92c2ab87250dc1 0x155a392c1fd0726) (w 0x74255ec6d30eee 0x14f455e4abf80aa 0x2b06488830e957b 0x742561c34b0025)) (q (w 0x19fc36f4ac5832e 0x9427e4ac78496 0xf7436987289593 0x2b2e172828a8e53) (w 0x2b2a566c1fd0aad 0x1b7c1254acb84c6 0x65c4f346df8cea 0x279e47c84f70e3e)))) (q (q (q (w 0x1412567c54109ed 0x87c1454ad18b72 0x6240c381d095a7 0x154c194868495ab) (w 0x2b66020850495af 0x2b6e110821d14b5 0x92c37080f70cf1 0x23cc02e881095bb)) (q (w 0x23ac2ba88d480bb 0x17417c8a890cb2 0x2b86169828095bf 0x2b7c4158ae38bc6) (w 0x154065810e95cb 0x42c5628ae495cf 0x16ec20180bb018e 0x87451d828b04b6))) (q (q (w 0x2b9c56e821f0442 0x24dc4c980ef1566 0x1e5c37b86ab0d96 0x8fc2f987a10f32) (w 0x1d9c3ce4ac58906 0x2ba627285f309ee 0x20b441288151569 0x100c0638adf1056)) (q (w 0x24dc47c84f70b6e 0x7e457485f30f32 0x2ad611f81f703fa 0x216442e8a971025) (w 0x2a5e2418ab5158a 0x100c20483291135 0xb4c55b4ac59566 0x216442e88510bc6))))) (q (q (q (q (w 0x1a0a55bc1851096 0x72c0d0810f0152 0x27b616989ec95bf 0x199426880f3152d) (w 0x2b6254bca8d0cd6 0x1ac04b4ad9807e 0x128403e836d012f 0xdac1df80968943)) (q (w 0x1d3c34a86990942 0x2acc0638a850cf6 0x3bc07b810f15ce 0x1aac34d893700ae) (w 0x2adc2f987a10f32 0x3cc12082450906 0x2a3426884cf152e 0x1b7a04bc6650cd6))) (q (q (w 0x128655a80cb017a 0x7e40e08ad30495 0x1b8c3bd8acd09ee 0x16dc19583290cf6) (w 0x3bc20184090b76 0x434559810901ee 0x13da084c6f702fa 0x72c2db838f159a)) (q (w 0x43608784030812 0x74412d819715c9 0x87c10e8adb0516 0x1b2c37b823f0942) (w 0x2acc3cb89930f42 0x2ec2f98799126e 0x17441644a1818e 0x23dc2ba879a80bb)))) (q (q (q (w 0x209c41288151046 0x1742f684bf1056 0x92c0fb81f915d2 0x20aa267c23f0e4a) (w 0x178c02e84d1897e 0x74412d81970502 0x133c10f821d0516 0x42c06384a113da)) (q (w 0x1df4370810d0176 0x2b9c5598a850cf2 0x1b2c35586f7047e 0x23e407780f7126e) (w 0x4362f987a10f32 0x16d42f182d313cd 0x23ca250c5bb0b72 0x2b0441644cf89a2))) (q (q (w 0x432268c85f11ce 0x23e433289370212 0x19ac2f987a10f32 0x7743928aa2821b) (w 0x1e6447c866b021a 0x18544f3410d8be6 0x23942f187210da2 0xb8414546df91e6)) (q (w 0x2a5e2508a890e4b 0x2a5c55aca571055 0x8fc0e084f10dbe 0xd0c52846df93da) (w 0x294647688d70a66 0x151441388151575 0x178c544893f05f2 0x138c5288ab5152f)))))) (q (q (q (q (q (w 0x1b7c0e884f7035e 0x2b5447c823f13da 0x279c14f82ee8dbf 0x279e0e084f10516) (w 0x14cc55ac5750b59 0x294425f88271046 0x74427b81af09c6 0x27b42f184a113ce)) (q (w 0x28ec1fe86df099e 0x1c0c56685710d0a 0x31c33d877d0f0e 0x8fc5738ab3150a) (w 0x3dc56a88f9126e 0xff608780bb01de 0xff236fc4e509e9 0x91412083d707b2))) (q (q (w 0x13541ea810d00ae 0x23e44c987570212 0x1bdc35586cb126e 0x1e843cc87970f3e) (w 0x426332866b0be6 0x2afa086c1a11591 0x1ddc3be867515be 0xdc41b683dc87af)) (q (w 0x25c079810887bb 0xe6c27e4097951a 0x15744884109872a 0xa042ea863a87fb) (w 0x279e2f182d30e07 0x262627a82d31311 0x14f456686d70ef9 0x238449188e48daf)))) (q (q (q (w 0x2aee2698096956f 0xdda55fc39b09e9 0x1c0a560c45708ba 0x15d432c47038bc6) (w 0x23cc46a84cf1593 0x159c51d4adf91d6 0x133c17c8adf0cb2 0x279c572c8f31056)) (q (w 0x264c08780f30176 0x17cc3d087970d56 0x72e22a81970396 0x1dec56683ff09f9) (w 0x3bc0848ab90cf6 0x1aac57386ab021e 0x17cc3d0879911f2 0xbbc0ec8adc95d7))) (q (q (w 0x13dc2dc828b043e 0x1c1eb8705159a 0x2bac02a8057038e 0x23e408480ef01e6) (w 0x1bdc35586cb1572 0x72c2f987a10f32 0x2a3404b86651576 0x2164491885c8397)) (q (w 0x2254491889885df 0x115417781cb07af 0x143a0e5c665012e 0x15d429987058686) (w 0xd0c1f783629577 0x23b446b87cf0a66 0x2b3e29e8ace95bb 0x72a575c039063d))))) (q (q (q (q (w 0x6aa04bc09708be 0x2a4c08741cb8aba 0x2ae635580531572 0x742576c6651195) (w 0x2bc2014aef8046 0x4c39340af817a 0x12d4578c00d002e 0x23dc3cd81b9079a)) (q (w 0x17b449f855b0aba 0x232446585e305a6 0x230c421866b0cca 0x25c57ac8c515e7) (w 0x14cc1b14097951a 0x1f3446a8aab07de 0x27c40ea4aab91d6 0x216c50e49f1821e))) (q (q (w 0x15d428b4a1d85a6 0x262444a4af78bda 0x7d24c4c317063a 0x2be6051830f046e) (w 0x2bee364879d0be5 0x99c0fa80810e85 0x206471885b04ca 0x1d0c079807f1055)) (q (w 0x1bc040828101ba 0x18c12980a3014a 0x203c3e683ef04ae 0x15c02789ed11d6) (w 0x1fe332805c80df 0x95c12787bf03e9 0x15142ae861d00fe 0x1fe4f6863d12da)))) (q (q (q (w 0x3cc03f866511d9 0x1b2c037891900ae 0x1fe4f685f30f42 0x246403f86651021) (w 0x1e8436589ed00de 0x29fc553407f8be6 0x94e079882a8103 0x95c03180a30102)) (q (w 0x23ac40787cd07de 0x13c02b807f0bc6 0x150415186d080c7 0xb0c2ab84f50b62) (w 0x66c0d88287024a 0x7540e980f307fe 0x1dec0318a75021e 0x1c33d86b10dfe))) (q (q (w 0x2b9c0778a7d1312 0x1aac36588f901ee 0x17cc3d087990f2e 0x117c22e846108ae) (w 0x115404b8a8d04da 0x1f3412b806c80c7 0x18a036c17d11d6 0x63c575406389a6)) (q (w 0x2060cb84fc80ff 0x134e1c783930d09 0x15741f7825715f1 0x23b442f88e70c3a) (w 0x246431d863d0f9e 0x15c02789ed00de 0x1a161698a9680df 0x1efe51d8add1556))))))) (q (q (q (q (q (q (w 0x2b141938491077a 0x264c03780c70812 0x1e643cb86cb126e 0x2b9c55b82ef0f42) (w 0x120c02b8053009e 0x248455544918be6 0xec4193850115ba 0x2b1420485b7076a)) (q (w 0x1bc26a80c70806 0x1b2c49b89930eae 0x1e843cc87970f3e 0x13c5738ab705de) (w 0x12442f9805700a6 0x23cc17c8ade80df 0x65c0db89e71056 0x1e8436581d503a6))) (q (q (w 0x43c05d80f30be6 0x1e7c2f9406f80de 0x24ca037c06f0d52 0x3cc479882b099e) (w 0x16fc2e085e305df 0x2a34335866500de 0x23b2037c063012e 0x174248c7cf04ae)) (q (w 0x1b42f189191243 0x5e4335866513da 0x2a34037817d02ea 0x1be3b8879c80db) (w 0xb6c53449898be6 0xea449f4a698bc6 0x4c00b881a94eb 0x12fc2a283a9001a)))) (q (q (q (w 0x1a1449f84450976 0x1efa342c2d30bc6 0x10242b3816b064e 0x31c2d5830f0146) (w 0x134402e83ef0aba 0x13c02b84910f9e 0x23b44168ae505a6 0xa042ec8a5080bb)) (q (w 0x2ec0cb81af036e 0x17408781d503a6 0x2b942f182d30d0a 0x24dc3d086cb0d56) (w 0x17cc3cb89930f32 0x2a34335866501e6 0x1760368063012e 0x2482031c88b03e9))) (q (q (w 0x1e5c4c98ae50d0a 0x1b4546866b0be6 0x1740be817502f2 0x5c190405d8cca) (w 0x29dc12a830e80db 0x1c5c390409785f2 0x1346006872682d7 0x176546805d15e9)) (q (w 0xff618783fd0b5d 0x1742968af314a9 0x1a1651d88a080bb 0x14b43c085670aea) (w 0x17ac2b386848f7f 0x1a1629687bf0cb2 0x5c00680130eb1 0x3cc40e47bf914a))))) (q (q (q (q (w 0x11143df84c11243 0x14b44c48684952f 0x229441d8a6911ee 0x248c49f83a9152e) (w 0x19ac45585e305a6 0x22b2342c89f114e 0x17454686850cca 0x107c2eb850e80bb)) (q (w 0x17bc29983430aea 0x5160a286f88d0b 0x18a54bc3f50801 0x23dc53b40638596) (w 0x2aae3b681d2954f 0x7ec27b85b10c5d 0x1ea447c81fd03f2 0x93c47b8a6295bb))) (q (q (w 0x27840e84a6384aa 0x2b7e27281b709f2 0x742572c24f061d 0x295c5474aeb8eda) (w 0x2bce5538255059e 0x23a442b88df0906 0x2be6483841495eb 0x22a447885ed15e9)) (q (w 0x18e430d87a495eb 0xc3c488855d00e2 0x237c42b88ef121a 0x277c330807184ae) (w 0x2940518083010a 0x15c3e5825707de 0x23a446f8857009e 0xcac065896a95fb)))) (q (q (q (w 0x215407780f70cf6 0x2bac2824aff9122 0x3dc34183390342 0x2bae0db84e501de) (w 0x23419e83e107a5 0x186c0fa87a50afe 0x18ec2ad855d0c3a 0x23646f88570c7a)) (q (w 0x224446e8aff0e41 0x15340cb87348aff 0xfc431c82810802 0xcf420f85d30bb6) (w 0x2ec40689b90f4a 0xe34194896b12e2 0x1154243848f0afe 0x124c41482d3011a))) (q (q (w 0x2baa39ac8e90906 0x25ae39083770e2e 0xa2c08780bb0941 0x1dd43b786f70d56) (w 0x6dc32486451476 0x191612b830e8943 0x18e4469854d0941 0xb4c39a85c90bde)) (q (w 0x22a433088ef121a 0xb4c04644a195ea 0x115422f88ef121a 0x95c1f783fc8c93) (w 0xf4c02489be87fb 0xf842bb85ad0a2e 0x25c440689b90f4a 0x23bc2bf838d0652)))))) (q (q (q (q (q (w 0x17bc1a186490cc2 0x128428d852111a6 0x121c249882915fa 0x231c2418af5091e) (w 0x2a3402e88e91152 0x28ec1dc8504890f 0x123e0db84e50a42 0x17b446f885715e5)) (q (w 0x15d450344a191d2 0x15d4531857f8a66 0x128425f8a8e8e6b 0x2a3402e88a911e2) (w 0xdc01c82808943 0x156c0fa833104ca 0x16bc1b185790aba 0xe629983430b5a))) (q (q (w 0x7d43d280870145 0x15742ad861d0c36 0x215c22a863d0c76 0xce2043c25711be) (w 0x2a1424785050e36 0x1d6c3a886ab1326 0x14123a8c1b709ca 0x1ca419c84d30ede)) (q (w 0x1cb41ee871b09ca 0x20a403880a489a7 0xb4c12b83af01e6 0x24dc562407191de) (w 0x1a0c54280bd0d46 0x1d4426a807109a6 0xe446981b7010e 0x1984477890d05a6)))) (q (q (q (w 0x237c46e885510ae 0x22a424388c71122 0x14c02a804f0942 0x15c3e583ef04ae) (w 0xe6546805d11d2 0xe9c19880330149 0x234c1a183630b5e 0xfbc01c851b0a42)) (q (w 0x13c02b87cb04ae 0x17445488e9118e 0x117c4774033951a 0x143c11a81f48073) (w 0x15742e8861d0a2a 0x1e92038c63d0c76 0xfe423b850f0aee 0x31c20f880d0bae))) (q (q (w 0x2a3a043c5ef021e 0x112413282af1222 0x15dc2bc87a503ea 0x16b42ae855b0c62) (w 0xb4c46f88570b5e 0x145c2cc8638814b 0x74c0fa81af0c3a 0x2f611f8255049e)) (q (w 0x1d5405283d509a9 0x1a9c35286c9017a 0xd0c0388455010e 0x237c42b85ef0a66) (w 0x98c09140bd85a6 0x1dc430884430b7a 0x141444d896b0ede 0xebc269833907b2))))) (q (q (q (q (w 0x1ac44dc84770f4a 0x31c003871b101a 0x43c0778ae71506 0x224446e885501ee) (w 0x3cc41484e51152 0x3dc53d4123836e 0x15b4323819b01de 0x264c3648a3b03a2)) (q (w 0x48c35086a71202 0x224446e885509aa 0x3dc3a84123836e 0x20a4324808d0246) (w 0xb4c05e88d301e6 0x215433088ef121a 0x23647488a91122 0x145c1e980491395))) (q (q (w 0x11242ad85990f4a 0x187413282af0c72 0x93c03181f5060a 0x13541ea80a504aa) (w 0x115404386a50eaa 0x23bc48682d300e2 0x234c2f783430cc2 0xcc046851b0a42)) (q (w 0x22a446388df10ae 0x121c546805d11d2 0xd0c1b340498942 0xf9c3d240638a66) (w 0x2a7c547408787c2 0x7d430e86390ab6 0x21c0528255049e 0x24341698071088a)))) (q (q (q (w 0x14cc1a1866111de 0x23646f88570bde 0x48c3ad8ab90ea1 0x18e431e85d508aa) (w 0x23bc48682d30ab6 0x3cc4148a9f0cc2 0xcc04688d30a42 0x124463889110aa)) (q (w 0x22a454688e9090e 0x2aba019c4a100ba 0x1f2c53f825707de 0x5d40be880d1052) (w 0x22a4474803302f2 0x19ea019ca8d00ba 0x12607880ed15ce 0x15d432985d10a21))) (q (q (w 0x1744287405d8a62 0x1742ba82df0ca6 0x1bdc3ba405d8a62 0x29633e86c4811b) (w 0x63456a89e109f1 0x5c55040bd830e 0x4c26840f191ce 0x12fc40c41239186)) (q (w 0x2aac28241759132 0xf4e29084e5036e 0x8ac504823913bd 0x93c0fa422b9472) (w 0x194c47343d984aa 0x63c13d44438a96 0x151c22144878326 0x128633088c88887))))))))) (q (q (q (q (q (q (q (q (w 0x23da268c45f11a9 0x175413f44d394d2 0x19261ec830a8c63 0x277c47b85830cb1) (w 0xccc20f467d859e 0xcf41a2806c8d4b 0x5c009874c80db 0xcc41b246a791b6)) (q (w 0x8d44e54729873a 0xf4a11ac5150a1e 0x152427443d38492 0xd9c017835e89d3) (w 0x1d46198835e805f 0x161a3aac88704f9 0x2a243c082398472 0x221e54d893e8eb7))) (q (q (w 0xc8a4b5c2b11459 0xcc41b0497187f6 0x178414786009373 0x278601984270bd2) (w 0x17f2516c57d0ca9 0x19844a84a7b8bca 0xcc14785e10bfe 0x1926445864894ff)) (q (w 0x29fe019853714fd 0x18e43aa81cb04f5 0x17fa0e5c5c90b9e 0x22ac16981cb0a6e) (w 0xa3c4f085e114fe 0x27844e28a7f8066 0x2a1617c89209507 0x221c2b1878f0616)))) (q (q (q (w 0x17841698619127e 0x199c4564a8d851e 0x2a0c4558a8d1537 0xcc4f08a7f114e) (w 0x10e021833894ff 0x143a541c4b50829 0x2aea546c5750a66 0x32c2044aa18bda)) (q (w 0x6f428840cb8656 0x6f62f286430a1e 0x2aae2f4842b0c01 0x11f6240837d08f9) (w 0x12c4240c3df09bd 0xd3e1e4834e955f 0x2ae603280e3023d 0x286e47b82cf1435))) (q (q (w 0x103a141c5e30505 0x16cc3174abb8906 0x17ac2ba8a6295d7 0x2bd6212893a95e7) (w 0x24fa523c045148d 0x15f4537830b0b32 0x264431c4afd8f36 0x26464e682d9061a)) (q (w 0xc8a04ec09d0621 0xd6420d4aff80be 0x2c0e11882589603 0x2c164da88f70619) (w 0xcb20e5c1cb1361 0xc32583c6750e16 0xb7c2884b0985f2 0x134c57e4b0b8a1e))))) (q (q (q (q (w 0x936126831295fb 0x288a586c5e50371 0x4840a84a23884e 0x2c461f585ae961f) (w 0x2c4e272851d09ed 0x108458ac3eb09bd 0x10e421e8402962f 0x6240c5828a887b)) (q (w 0xc3415489049633 0x3cc40c4b1b8626 0x2c7e4808796963b 0x113422784270831) (w 0x136c43e4b218bd2 0x112422684da9647 0x2c9e3308898964b 0x2182594c45f1565))) (q (q (w 0x18ec14782b10c82 0x1012595c5df1272 0x10b426d4b2d819a 0x31c2308408965f) (w 0x2cce07c88789663 0x10cc2fe85370f55 0xdf422884490bbe 0x2cde3998b28966b)) (q (w 0x40444c89331031 0x2ca439788ff136e 0xc6c18c8b35112a 0x1f6c43c844d08a2) (w 0x21f4499cb211666 0x2c8459987db0862 0x2cd44998b22966b 0x2062499c449089a)))) (q (q (q (w 0x119c5594b238202 0x2ce621884da966b 0xb6443089490ff5 0x2ca444a863b12be) (w 0x21f44db873b126e 0x226407c87db1672 0x21e449985bf0bca 0x114418d83191642)) (q (w 0x9ca499c449089a 0x34c39f8b2192f2 0x2cf62be86589677 0x19bc44c888d05ee) (w 0x2cec3fd4b3f8cca 0x97418d82b105b2 0x225422484510c76 0x2cec4af88609677))) (q (q (w 0x257e44a844908a2 0x223459dc55d154d 0x1994337863d1132 0x1cdc34582730562) (w 0xc6c4448835080a 0x2cfc0fa4b41862e 0xc5403988351112 0x4c409982d902c6)) (q (w 0x2d0405d80d30ff6 0x16fc2f1886104ba 0x1124226889512be 0x10bc26d40738cd6) (w 0x2244039887d0263 0x1ce22684491266 0x17b432b82f91639 0x2252099c65d1132)))))) (q (q (q (q (q (w 0x1134228813312c2 0x4ce07c88790892 0x257e1f5842109ad 0x21e44408529111a) (w 0x24dc3cc80f90be6 0xc5c18d80cd080a 0x2184224844d1683 0x224403987db0266)) (q (w 0x16fc59d40739266 0x2234537863b0c7a 0x19bc59f8899112a 0x1cc43e86650cd6) (w 0x11342288889106a 0x1ce49988910892 0x13e2099c33f0a1d 0x2cee44089338a5a))) (q (q (w 0x2d0e2f585750ca5 0x14bc293888d110a 0x17bc3824b458c32 0x2d1e25786588e0b) (w 0x40443c84ab09bd 0xc525a4c99b1032 0xf8c5a5c017001a 0x137c1e38172969b)) (q (w 0x3418684b10226 0x9cc15e889508e2 0xaa4345886104ba 0x1fec39b80e3054e) (w 0x101c18a813b027e 0x222405d80b102b2 0xf1e22a83170636 0x253c5a7c19f1101)))) (q (q (q (w 0x34c20387370d16 0x2d4622a83170636 0x2d44430828d0619 0x1fec09f82a70552) (w 0x2c6e58d827896a3 0x2d560ad8b53851a 0x19a45a483e31119 0x1cbc3c6860b1132)) (q (w 0x218412e842f1566 0x11cc44a800d16aa 0x222418a8b5108ea 0xf1c22a831d0636) (w 0x2d56591887896a3 0x5c217841d155e 0x34c1394b579112 0x11cc44a87fb057a))) (q (q (w 0x1cdc3458b5708e2 0xc5c18d840104ba 0x10bc08c4b5788aa 0x21845adc28d16b3) (w 0xf1e1e38b5116ae 0x106c1a185271109 0x295a5a8c4290bda 0x4d459f83d914de)) (q (w 0x40420788190906 0x22644468b5110f2 0x17cc332866f112a 0x20d418c80b70cd6) (w 0x1cbc47f831b1112 0x21f455989370f32 0x2d1259fc455078e 0xc6c18c840f0906))))) (q (q (q (q (w 0x2d462148116968b 0x2d160328b4510f2 0xe7c517811306d1 0x9cc09d847b0562) (w 0x2d1405d8159006e 0x146c44c888d00ca 0x17cc332866f112a 0x222441a825d0cd6)) (q (w 0x1cbc47f87370d16 0x21f455989370f32 0xb4409f4b4588aa 0x65c59d4b57854e) (w 0x38c1468b5704f2 0x2cfc18a8b4510c2 0xf1c55987330ece 0xf1e22a831d062e))) (q (q (w 0x24ca59dc5ef0835 0x24ce18e8317033e 0xf1a59fc52d1101 0xb6431e43c780e6) (w 0xb642df863a968b 0x120c30c82f90372 0x225444c87fb1032 0x26dc2308101081e)) (q (w 0x10a443e88791652 0xc6c18c8ab3085e 0x1e5c47f8799126e 0x11062f7844096af) (w 0x2d7618e83191465 0x21845afc9331101 0x23e408c828d16c3 0x2a1c3cc83c716ae)))) (q (q (q (w 0xc5c18d8799126e 0x2a1e59f85f2878f 0xfa45a643c7878e 0x19ac33283d6967f) (w 0x2d3607c8a7e87af 0x99c09f899f10fa 0x1f6c14085d504ca 0xb4c2f18073078e)) (q (w 0x2d963cc85f296c7 0xc5c29684f911f2 0x2d8c4408197063a 0xfac5798ab496c7) (w 0x1e5c4c98b5c96cf 0x2da6440851f0be6 0x21f444c853316cd 0x19a4335865d111a))) (q (q (w 0x222441a8b69110a 0x2a1a5b1cb63112a 0x101449b8b678f32 0xc5c18d8b630176) (w 0x15ec260865896c7 0x1d46017875096d3 0x101439987671265 0xc5c18d8881019a)) (q (w 0x2d8c43083c70fb6 0xc7418b8994878f 0x1ccc3b388811267 0x146c18b831b0802) (w 0x2dae208876a96c7 0xc7418d86090f19 0x58c014811696db 0x39458d402981be))))))) (q (q (q (q (q (q (w 0x2dbe16c865b051e 0x17fa5b8c28f0ea9 0x5044c885c916c6 0x20d422a830d0552) (w 0x264616c85df1112 0x2734186822d12dd 0x264431d861d0282 0xb642ef8889106a)) (q (w 0x2db439784049323 0x97418b831b019a 0x1a2c5a789e2939b 0x1f6c06684050e6e) (w 0x218412e89910526 0x222416c8b6f16e2 0x177c03983170636 0x26461e38891062a))) (q (q (w 0x1cdc3458b4f04e9 0xc5c18d80d3080e 0x2d3e12e84550ff6 0x9d45b1c68b0ed5) (w 0x18ec5a7886096db 0xaac15382ad16e2 0x1cc18a8991027e 0xaae1e388910bbe)) (q (w 0x264620c83c90835 0x3cc3ed82930619 0x4d615481351032 0x2d3e14984310231) (w 0xc34189822d131d 0x263e1498889106a 0x21e42f484271321 0x4d44c787db01f2)))) (q (q (q (w 0x18ec31c83a9002e 0x4d605b85df1112 0x9ca4c7c53714f5 0x1f6a5b7c78d0dca) (w 0x2dd61498b7381f2 0x2dd413e894910c1 0x9f24a4c5df0632 0x27343ed4b77851e)) (q (w 0x252443e8b4f16f3 0x2ddc43086191132 0x108c49d49498bbe 0x24e41498b789277) (w 0x10ac5bc4b7b8b92 0x1fec4a4887916f6 0x2c405a8b7710c2 0xa4c55540b58bbe))) (q (q (w 0x252407987da9293 0x40443c4b798bbe 0x2d4094881916f2 0x10cc08c40b5826a) (w 0x17f209ac2930253 0x1da41394b798bce 0x1da618b831b01a6 0x1da25bdc0b10269)) (q (w 0x17a449d887d08c2 0x218412e80f910f2 0xb6416987fb027a 0xac41538b7b0fb6) (w 0x1cc15580b7016a 0x1e3205ac3c71122 0x2a74593413d84ba 0x224405a8895084e))))) (q (q (q (q (w 0x17845b842ab878e 0xaae155887c9277 0x2dc638f825d10c1 0x5025bdc2a90cad) (w 0x12ec32b82a905f2 0x2c9c1fd85d30bd2 0xf1c44880730556 0x21e405a889510fa)) (q (w 0x2c9e33088948557 0x2dea5bec66d1119 0x14845ae4b7b855a 0x2df402e88851102) (w 0x2c9c44c85e9112a 0x2ca4397899310f2 0x4625bec89510fa 0x3cc3ed842b0526))) (q (q (w 0x2dfe40c81410162 0x2214284c1b70a11 0x159c336888d0aea 0x2dfc15682a90caa) (w 0x17a418e8319098e 0x21f4594872f1326 0x2c9c0ba42ad912a 0x21f45be82ad02ca)) (q (w 0x224403982ab10f2 0x13e20bac0b5078e 0x2184440819f0a42 0x17429b88851402) (w 0xaae2f2831d062e 0x2204156c52b1549 0x1ccc3b382ab111a 0x275424180f90fb6)))) (q (q (q (w 0x1cbc47f89ef1132 0x10cc18c88951652 0x21f40ba80f90fb6 0x5d605a83c71122) (w 0xc52155c889167d 0x2d3c14980b10f16 0xd6c08e40b18862 0x4f43b043158c0a)) (q (w 0x178409ecaa510c2 0x22421adc31d0636 0x2c60ba83c70162 0x2dc23c5c25d0e3d) (w 0xc7418d876f051e 0x2d724f7cb5d0c16 0x21e4207873d0ee2 0x14dc4f786050846))) (q (q (w 0x1cf6241831b0632 0x9743c687611265 0x17f42f088611102 0x22142f38531085a) (w 0x182c18e831b0e7a 0x27be2118b328e7b 0x28062f385310bf9 0xaac39e89ef09bd)) (q (w 0xd6c4ac8b328e7b 0x4f21adc8950c16 0x182c18e831b051e 0x22341ad813d912a) (w 0x5d405887db0e7a 0x224405a889500e6 0x14ac440435b878e 0x21e42568b1c8e7b)))))) (q (q (q (q (q (w 0xaac26f4b1d81f2 0x1cf639e888c8557 0xd6c58e89ef0556 0x5d41e3889100e6) (w 0x2cca039c0b10fb6 0x1f6c2fe85c514ba 0x1cc44c85e50162 0xaae1e3889102ea)) (q (w 0xd6e499819f16d9 0xaac28d80cd1102 0x1f6c430825d13de 0xf1c44881750162) (w 0x2a9429b888c8163 0xaae5ae876f11f2 0x27be28d8535110a 0x27bc552c42d0bf9))) (q (q (w 0x226405885e10bca 0x224405a817500e6 0x27843ed4073878e 0x102c211842b10fa) (w 0x974066835a8163 0x10ac05887db10c2 0xa9c31c40b19102 0x56431f40b58bbe)) (q (w 0x2d409f82dd0502 0x15342e985db07f2 0x13d420c8861032e 0x2204058893309f2) (w 0x17a4007831d062e 0x105a05ac5df0a36 0x56623880130696 0x206407982930fb5)))) (q (q (q (w 0x17a421184ad1272 0xb76149893882eb 0x2734430434b8bd2 0x4c23b8b2b051e) (w 0x17a44448819097a 0x2cc43fd893901e6 0x17a418b834b0fb6 0x1134213817510fa)) (q (w 0x1a2c49b88f9016a 0x146c5ae87750ede 0x1cc4f78535110a 0x5d621385fc816b) (w 0x106a1a5c5c50bf9 0x180c08e85c5008e 0xf1e2f4842b0526 0x2204066852106b5))) (q (q (w 0xa3c430825d06b7 0xf1c3ed84270c0a 0x5d21e3c0b500e6 0x27362ef81758bd2) (w 0x105c1e183f90025 0x109c1b3839d0836 0x22241b3c0450bd2 0x108c2fe4b27869a)) (q (w 0x198443e4b298bd2 0x2bdc2e188991652 0x225439e8b270a2a 0x1cf61a685e9139a) (w 0x1cf4058834b0835 0x2d41e38885069a 0x1ca2058c5e900e6 0xd1c2fe85c3148e))))) (q (q (q (q (w 0x2d62f380090a6a 0xc6c596434b80e6 0x14d439c43c7862e 0x2dca39cc5e10bce) (w 0xd2c43c873d8866 0x10b443e434b8162 0xf0c1f48012939b 0x291e26d84e1089a)) (q (w 0x2bde32982390cad 0x17845bb4b278bca 0x137c58e87da9653 0x2cae29b83eb13fe) (w 0x2cac44685690a11 0xc6412e85bd0ee2 0x1426305831d0636 0xa3c539865f1119))) (q (q (w 0x297a284c50910c2 0x16f614782d314e6 0x2abc5148b250025 0x2d544448509112a) (w 0xd2c442887d139a 0x2c9a284c0730162 0x18642fe8537155e 0x297e25985e50bbe)) (q (w 0x2c9a155c51b0555 0x170455784df07d6 0x12cc52f82ab0bfa 0x2d5428488990bca) (w 0x2214058887d139a 0x2dd430245098696 0x132155c2ab139b 0x5a459381bf0682)))) (q (q (q (w 0x2264586861905fa 0xc6420789b70906 0x1f6c02f834b0636 0x2c443c850901f2) (w 0x2d743b9868700e6 0xaac4e6851b0a6e 0xd2c44280b110f2 0x1cf405888791646)) (q (w 0x7d2058c0b110f2 0x222441a89110112 0x1874228813e8113 0x11541eb8b608557) (w 0x2d9c49b88f91566 0xd062e9897485fb 0xd2e05882fd1121 0xa0a1ebc599061d))) (q (q (w 0x22c0b94509851a 0x22e09f80130552 0x2064098844908e2 0xc6449284830202) (w 0x1f6c00783171112 0xb4c5a9468781f2 0x1a1c05d80d310c2 0x1fec07c87db1112)) (q (w 0x1a1e1a5887d00e6 0x2d5c47f8abb09b5 0x1cf618d83190f2e 0x2a1a3b9c52f0be5) (w 0x11d405888910e7a 0x2dcc1a5887d0d0e 0x107c1d08ac28d0f 0x11440a084ad09ba)))))))) (q (q (q (q (q (q (q (w 0x3c2e485d30c3a 0x12a41d680128e7b 0x3a45a08163089a 0x18f439e899f10c2) (w 0x3c444847505b2 0x4ea074c7db0012 0x158a39ec44d095a 0x18f418783a10b46)) (q (w 0x79c15382a909ba 0x2d0443042a9827e 0xb5c2d1c63b0bc6 0x168a044c1370112) (w 0xaa40448139054e 0x226007873d0556 0x1124238808b0275 0x2224074873d0112))) (q (q (w 0x224403987db001e 0x21e41a5887d0162 0x292c31e40898d0e 0x4c23a82a70117) (w 0x12b4254873d0282 0x10940078889089a 0x22240ac84da81d3 0x1094074899d084a)) (q (w 0x1cc34388790112 0x2502044c34b10fa 0x97413940e9895a 0x136c1f287a68273) (w 0xf7c009415989c2 0x2c940ac84731692 0x22620acc42f1112 0x3aa0acc1590cba)))) (q (q (q (w 0x56408e8117051a 0x24007805f085e 0xaa61f284d882b3 0x291c1ec815b14ad) (w 0x19a432e888d1132 0x56e0958889106a 0xa9c26f859f061d 0x4fc25982f90cb2)) (q (w 0x1974592888d1132 0x56e007815b0cd2 0x226425585ed16f5 0x50407c88790cba) (w 0x1f6c007815b164a 0x21f4044889502b2 0x2c444880730696 0xa9e1f584dc82b7))) (q (q (w 0x56c155c4211665 0x22444a81590fb6 0x2c4448834b10fa 0xb440af407380e6) (w 0x2ec06388610ff6 0x2acc20283c708aa 0x1f6a044c3170636 0x222058c2ab085e)) (q (w 0x2260398799126e 0x252a0acc52d0be5 0x24dc55940b18162 0x4c5a5415b8f32) (w 0x22040ad81588557 0xaaa058c0b108aa 0x8b42d5415b9112 0xd2e05d81168557))))) (q (q (q (q (w 0x2ec18b831b0f85 0x2204058888d0a52 0x19a42848894878f 0xf1c058888d106a) (w 0x1f6c04485f2878f 0x22344408529078e 0x24dc5b240898162 0x1ccc3b38b5e878f)) (q (w 0xc5c18d80bb080a 0x2c84202444990c2 0x128c254815a89b3 0x1a1e33488948b47) (w 0x1124039815f05b2 0x1126058888d0112 0x223422484750d0d 0x1e643b944498162))) (q (q (w 0xc6c0698405126e 0x11243fd4687862e 0x2184058888d0d0e 0xf1432c40898112) (w 0xaf43b440b18786 0x2254343c7fb0893 0x1cf622a847108e6 0x145a3b4c06506c1)) (q (w 0x11223b9c5ef0686 0x2cd2224c89504ba 0x256443c840f1236 0x112443085e10522) (w 0x11c423988950ff6 0x120c18d831908aa 0x135a18cc4e109be 0x1f6c12e873d163a)))) (q (q (q (w 0x112604488910632 0x3e443c828f12b1 0x21842f083190fb6 0xc6604488910892) (w 0x112622a846d0d0d 0x2c8a343c4a71645 0x21e4343815b0962 0xc6618c84df0b46)) (q (w 0x17f239ec3f90831 0x188c044889113de 0x1fee1ef815a8f87 0x223430285250279) (w 0x226444283eb13de 0x22444885e50bce 0x112209ec6230632 0x1784229886104ba))) (q (q (w 0x4f43e185c10b8a 0x22444880730ff6 0x11ac3fd40738632 0x1cc44a831909b6) (w 0x21e4343815a80e7 0xc6403985a30786 0x2244216831907ca 0x2d343ed40738112)) (q (w 0x226039887d0522 0x4f62f484270c01 0x56e30082d30395 0x21e407c87db0866) (w 0x24cc4308089027a 0x2d744f7876f11f2 0x146c29a88851102 0x2245028b728113)))))) (q (q (q (q (q (w 0xc640ba88788633 0x1d9c15640898112 0x2cdc04485df1102 0x1cc43e85df112a) (w 0xb840b740898112 0xab61fd844082eb 0x17a411a83670a29 0x46218cc5350686)) (q (w 0xa3c301436781c2 0x22444685370bc2 0x2212224c4270bd2 0xa4c3ed831906b6) (w 0x22242fe85c30c0a 0x17a4044888d0a6e 0x1124430825d084e 0x28143ed435b9666))) (q (q (w 0x224446853706b6 0xd6e1f085ac8113 0x105c02f83c306c1 0x114e4e585108893) (w 0x224403982fd10f9 0xfac1b440738112 0xbf602f811c8113 0x46a2d1c37d098d)) (q (w 0x12ac3294687841e 0xbc1d383308f87 0xd344b847db86be 0x1fee2f784170832) (w 0x179c21985df0c05 0x15d42f585168c07 0x4f62f0813c9033 0x220606180d50d05)))) (q (q (q (w 0x3400980170ebd 0xf9400948858fd2 0x34353488d87be 0xfe454146a791b6) (w 0xb6431c48998bda 0x1a0248dc5c30ba2 0x161a492c6d50206 0xcea499c23b07a2)) (q (w 0x10b44cc49418762 0x25d62a784f692e3 0x140a4cec4311331 0xc9c29c49cd8ad2) (w 0x27be1f783688a73 0x21722d4c3eb0b51 0x15c0874a478c16 0xa34169888e94bf))) (q (q (w 0x223e2f1884b030a 0x2102541c5ef0469 0x14dc4284a878a5a 0x6340c485030ad2) (w 0x141442245698a36 0x12b420b83330686 0x264c41c88130842 0x17cc3cb80f901e6)) (q (w 0x223c3ea818d0312 0x16f2447c8410a5a 0x223c42a884b085a 0x223e07c87d48b7b) (w 0x17a441c8ab38866 0x2aee14786050bfe 0xc4c186878f1221 0x2b0e169884b030a))))) (q (q (q (q (w 0xa4456181011025 0x1f52561c0f90faa 0x178c5558b0d94fe 0x2b0c41c85bd107a) (w 0x278441e4ac3851e 0x278641c87d50b7a 0x1e5c58ec1591081 0x1f5407c89e09647)) (q (w 0x2c9e297885093c3 0x15d4595c5eb0f35 0x278614689e0965b 0x212c0c282d30c91) (w 0x61426989e10bc6 0x2154332885d1096 0x19262de883d1586 0x21424f0c2e11631))) (q (q (w 0x16f441e86490cde 0x2aaa2decac310aa 0x1062324c5e10522 0x10ac5864aab8ba6) (w 0x178414786010816 0x256441e4ac38bd2 0x2b0e2f0828f1586 0x29f4170823f0621)) (q (w 0x2c3637b86cb1632 0x62c58cc3f30e3d 0x2acc4cc4b33831a 0x1d844c9856910ba) (w 0x2104147854f09ee 0x14d429b884510a2 0x16f442c818d030e 0x146c56188390bc2)))) (q (q (q (w 0x2b0e16788f69567 0x27360c681891399 0x2ace2f08ab31575 0x195a484c45f1211) (w 0x13c08a4abb8bd6 0x12ac33e8b04966b 0x19a442e883d10a2 0x212c0c2865d0cd6)) (q (w 0x2acc42a85bd10b2 0x19a442c467d851a 0x214455988550b7a 0xc9c02780bc966f) (w 0x10841f5835f14ce 0x2104019852d107a 0x1f541a18b370a66 0x2acc42a840b0cfa))) (q (q (w 0x45405d8a0a8067 0x1b2c49b8ad5009e 0x21542f987a10f32 0xa342de88591566) (w 0xcc41c80f90faa 0x3e43ea88fb0fea 0x20e455988550a5a 0x21042ec85c30066)) (q (w 0x38450587f4817b 0x19f62de88590176 0x8d459985eb148d 0x46408a835700be) (w 0x3e43ea828d0cfa 0x16f442c8799126e 0x14cc05e80331072 0x2acc58e88548067))))))) (q (q (q (q (q (q (w 0xce59b8033017b 0xd5e420854f1545 0x26d44ef88f7144d 0xfd438f467d960a) (w 0xce438a86d90c1a 0x20cc002818b0816 0x23e455185531092 0xee42de88590f32)) (q (w 0x1e5c4c985050a06 0x210428f818d017a 0x2acc42a8033108a 0x181c2b840058312) (w 0x20cc0ee860b0c1a 0x2a8c2a785531092 0x16f442c879911f2 0x264c28285030772))) (q (q (w 0x147c0c680bd0f2e 0x215401988451082 0x20e459981891566 0x1605e8799000a) (w 0x266a019c57b06b5 0x273442240bd87d6 0x7762f285e710ba 0x6f21adc66d1079)) (q (w 0x10cc30245bd8aea 0x146c47c83568c0f 0x4723fac53710a2 0x1b1c0e88293009e) (w 0x146c0c381890fea 0x21441ad8431140a 0x9c21adca050a6e 0x1e643458b330c4e)))) (q (q (q (w 0x61c0c585f30f42 0x2f23fac005105e 0x217441e80bd885e 0x1fd4593865d0cd6) (w 0xd6c42a81011026 0x2784187435b911e 0x29f4138823f0562 0x17cc3d086cb0d16)) (q (w 0x62c4808187150e 0x252a3fac005105e 0x85c2b14813885e 0x58e31e8163075a) (w 0x215459187f510a9 0x273429a88448feb 0x186438f885d0ede 0x146c0c6818b0c12))) (q (q (w 0x1e6c17b8a6e8e3f 0x153442e85670c72 0x2a8c2b4850303ba 0x2114586876b0eea) (w 0x14dc428871f0a6a 0x212c0c281890a36 0x1fd42ef83f3031a 0x1fd4303835b10b2)) (q (w 0x1f5414980f90faa 0x18ea0c2c7f501f2 0x15f453741dd88ea 0x15a61e184e086b7) (w 0x15d42ff85c30379 0x14c42de41bd8a62 0x20e421386048b7b 0x109c41c471f830a))))) (q (q (q (q (w 0xccc1b24833830a 0x7442828327009e 0xc64422852109f2 0x20cc2fe85c31082) (w 0x1bac4c986c90ece 0xa4c3ea89c70dca 0x61c42581890e3e 0x61441c85e9031a)) (q (w 0x20ba38fc005105e 0x1c7a41ec00513e6 0x14ac1ab48498a6e 0x21442ef884110b2) (w 0x210637587671092 0x61441c85e90bf9 0x140a419c8411066 0x14d455188450b1e))) (q (q (w 0x6340c38189039e 0x1b944c9884910a2 0x146c37587670d92 0x8fc189418d9066) (w 0x1b2c13881cf0562 0xb7442c83570ed6 0x62c0c4842b0526 0x61441c85e9030e)) (q (w 0x14417884910a2 0x1f52002c51b031a 0x1c7c0c68005107a 0x6162ad893e800b) (w 0x22a0c3c4290881 0xb644bb408b88e2 0x62e15883128313 0x139a002c0050fe9)))) (q (q (q (w 0xc7438e418d863a 0xd5e2ef893e863b 0x24e2074c42101d1 0x17ac0de44e78bca) (w 0xab621482ac837b 0x298238ec42f0f45 0x147c52d471f8a3e 0x1762f5805c8f47)) (q (w 0x288a3eac5e71615 0x179432b47f58bce 0x180e29a8602905f 0x2ba2419c52513d5) (w 0x186444348398a3e 0x21061478282907b 0x1cd2422c5bf1361 0x17b43ad47358bd6))) (q (q (w 0x72e2df81ca8eb7 0x2b7a01ac5e30069 0x172c28b48498a42 0x148451d45138a26) (w 0x172e1bf87348a2f 0x2bf239ac46315ad 0xb64536484b8bc6 0xd9401b872890a3)) (q (w 0x149c29688be806f 0x215627289948e53 0x21662f989970f31 0x1bba3d9c7b30be5) (w 0x87c14c80a915b2 0x26ec0e7827504e2 0x97437b86cb0d16 0x9c2377c005036e)))))) (w 0x1a2c37781cf03f6 0x1bbe0db825d0d96 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,35),(3,14794586003383372529668),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(20,8117540273316345094277),(21,846777897163235461),(23,1044953874766020741),(24,1351821),(25,1148550411701575856),(26,1139531664621764789),(27,1044953874094530696),(28,1135043453593067613),(33,1468220762757849127),(36,119996218070689492190355481),(46,9408961006405741690977),(49,8892371093803612373128),(54,70730204196258027511496836),(55,3088743),(56,344406634034364812308690808682165185249442),(57,67),(63,108312969494662),(64,13134824933800324931652),(67,1117025213370474616),(68,8892375602351109079176),(69,1139534415280054460),(70,2941239),(75,77078097884006443591680159),(78,855785094002106505),(79,860283745827127432),(82,163281637883942),(85,1270064574955225115),(87,186923150942227),(88,140201759989950),(90,136904701575303),(94,1148550411231420569),(101,1531279404817391621),(116,123709487833223),(120,1144034165945630846),(132,13134550210374026240036),(134,13134568226422339575813),(145,981897982155833444),(147,10404369007379187195922),(148,136901546942612),(152,123709958095001),(153,9076870068535266394319),(154,16711360660),(156,169328817643540),(158,136903627571381),(162,8376937252090876889603288491859989),(172,25233924197),(173,9335174031759163982005),(177,9335133486166498844820),(181,12064648055249806393410),(186,122056462254143),(194,9408979022454189564092),(195,127008023134361),(196,139104395829405),(197,12349472829),(198,222108194734179),(210,10773348927599370608644),(212,12081004709),(213,11544076420),(214,12080947332),(217,2150190453584585897408795909439492),(220,1148557009710989502),(222,1148554810352263352),(223,15436464295),(229,1139546508028739765),(238,9335178535359395365021),(240,14794766160564486242338),(259,130870204740245898366582796),(260,11879620740),(263,9002839869819446263945),(264,131401304367238),(276,130870278536229392593764366),(277,8633904988344181579921),(281,139652339056665),(282,9076843046387410583686),(284,1080995317645164735),(286,76473561092628550025388180),(294,8633923005492946550929),(297,138549069316121),(309,102266662445202),(316,846777897163456660),(321,1139511872942522516),(336,1270082716897075218),(337,124826092160020613624643610),(339,132506252460252),(340,1013431976714764493),(341,8892402629995650343087),(342,127008022667411),(355,1053946228331790493),(357,9335106447525834768546),(358,9335106447525364908189),(366,1139547611432943769),(367,1121523314164293729),(375,76171551115762207072157721),(382,118759605084295),(394,1121515068498313369),(396,1121524965579702487),(398,224307217989731),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(406,1459221259950268420),(408,13691822212),(412,1468220762757849094),(413,1468229558850871302),(416,139102986592444),(421,118757524570133),(423,1035950524204638342),(424,10330415389651463372805),(427,1148557009912430780),(429,77078356138432824461467810),(435,972878686729773209),(443,15053020595190753755202),(445,923326993851793540),(448,932334193106534532),(451,986377388634980484),(453,119860593524899),(462,1044953874564694152),(483,22885113960),(489,4169428086950012788744),(491,1085498917742166204),(492,1085496165540438178),(494,1513271053555212304),(510,626470506293155365481318965393),(520,1950115816477605924),(523,122060287959238),(526,15101255887),(542,186923352809492),(544,127008090284242),(545,135255702618238),(548,65289927291495658212761735),(553,74357719601440902301991046),(574,138553499295900),(576,123709958062287),(579,1098981675520925859),(583,196819494412367),(584,1144011620587798544),(592,138546988744801),(609,9371954918370892693659),(615,9298163434072474353694),(616,1135033556780458077),(617,77078356138430072796651682),(620,3025572305851933671444),(627,1148557009912266936),(628,1884387),(644,1139510222399938708),(645,9408947481861890392223),(646,2924855),(649,1071984270166769830),(651,196819964190821),(668,74961887331809042172543045),(683,13429788193594314162220),(684,13429788191944442740780),(688,9187582014187469807640),(689,131957301805228),(690,138554371571884),(692,1013432526470578383),(695,13503521126143398363182),(696,13503584177088541343790),(697,13503584176538181550126),(703,1148550411634450608),(707,1080995317645164718),(708,1144045712428351662),(721,9371954918370355814558),(724,8892402629997261234352),(734,1148554810352263394),(741,1148550411634450594),(742,11363464594523139842073),(769,1139547610426048665),(770,136904768684216),(771,136904768422041),(779,15053110685878018850874),(792,9261364504478491115668),(798,139104060407996),(800,169328817643545),(802,132503903371409),(804,136903627546777),(812,140203706269886),(813,12081062043),(826,14351864145614343290884),(827,138546787033125),(828,14499438098204019703812),(829,14647012050793696116740),(830,9408924973757277577378),(831,14352044302795457003554),(832,14942159955973048942596),(833,15089733908562725355524),(834,1148550411634589911),(835,73752444818694071368491156),(836,3186971),(837,3547445),(838,117653515968549),(845,3547409),(850,1108007568553951303),(851,1080983771162443888),(852,3514649),(853,3547417),(854,1121531563521933465),(857,3514653),(858,3547421),(863,3219749),(865,3350821),(868,3481897),(869,3547433),(870,14499618255385133416482),(871,125732343802867218601263118),(872,14610298719827390726178),(873,14352044320389790793794),(874,14905446625006743552034),(875,2515296122367639808584604935618594),(876,14499618272979467206722),(877,14794766178158820032578),(878,14942340130748496445506),(879,13134568226422474448964),(883,1391629878721413128),(884,3121461),(887,71951726636971403119211597125881462788),(888,13134568226422339821604),(891,3547447),(892,124826092304153396034289690),(896,3350845),(897,9335043396581295685780),(898,1071984270166999255),(899,129202415255684),(900,3187015),(902,262473514794756239832709087236),(903,3318085),(905,3187055),(907,3252551),(908,3318087),(910,1085494518890045575),(911,13208413748962578186278),(912,14610298737421724516418),(913,1945622115810689074),(914,170437120507942),(915,80273342496868),(916,15436030057),(920,10920940921526195453990),(922,1878069771070382157),(924,16711999669),(926,1108007568822436055),(927,1531277205123276829),(929,1134987379439861884),(930,1143994578694602878),(934,1080944183911415920),(936,1044953874766069958),(938,9002857885867424759941),(939,3514721),(940,963850593599782998),(941,77078356133924276226678990),(942,1035908187637710950),(943,684627416702812184),(945,136905708339381),(946,309521885896220999690804895773),(947,3481957),(948,7969930297429825101957),(950,2941225),(952,3481959),(953,1071984270166909094),(956,1008886589873487968),(959,810728206269186100),(960,1148557009711120606),(962,657604719426961424),(964,3481969),(965,1878068121400131637),(966,1860053722890649650),(967,1139511872942645421),(968,107605761626497342771732500),(969,13134568226422339960885),(970,15385052987364913676341),(973,1148557009711120574),(977,13208413752811003355174),(978,1117012568181407864),(979,9408893443614701092999),(980,3416445),(981,9335178535360402260172),(982,9076811514592278274246),(984,3383679),(985,4464580473187864035348),(990,1080947483116707864),(991,981902380337037398),(993,9408965512754617917655),(1002,9187550532977523703905),(1005,1067480669532848326),(1006,3969674219586581375372662935562599130225475618),(1018,1121530463137751224),(1021,8523395679932774629508),(1022,8855473082259450224692),(1033,132506252443801),(1036,9408924972660920205478),(1037,711649014467035166),(1047,1148555360644874430),(1049,1612358493171146853),(1051,1080990362527146085),(1052,544994935452770340),(1054,1148557009576632508),(1056,1139547607070425236),(1058,9335165022359006937269),(1060,463926291520061448),(1061,631425893670518145924359168162),(1064,626468389049427863518974288017),(1066,13134550211474074665013),(1068,4464580477586380333076),(1073,8892344075504718643407),(1085,1148536114828820639),(1087,11400574283493642354724),(1088,15089733919009159684102),(1089,140200082014383),(1090,981897982155882520),(1093,1098981675722277045),(1094,1053966022494265479),(1097,1116972980930379896),(1099,8117414170329366110356),(1100,1148538315999994054),(1101,262468376417292007190525165572),(1146,12618036870511105556559),(1147,1148546560659128482),(1148,3416421),(1150,9408812373322977894598),(1151,3383639),(1152,3383607),(1153,421971238626495623837598853285389619216388),(1154,1053947328648847525),(1155,140203706269907),(1156,1531292599292977172),(1157,1148539965267435730),(1158,134702322122872),(1159,1139546511787262172),(1160,1053947327709200543),(1161,14094442945646938538046),(1162,13208364209916567396422),(1163,119305065463832),(1164,1148557009576755388),(1165,139104060465309),(1166,616567892746951952956283404412),(1167,140198404112526),(1168,117658348077081),(1169,140204712886453),(1170,2150150839503328774249947171274756),(1171,1139547611433074904),(1172,1148541614803320991),(1173,136905574113496),(1174,9003020033042101878880),(1175,119307280056406),(1176,968365188880334983),(1177,131957436235919),(1178,279252316505538580),(1179,3416405),(1180,1139547611432943800),(1181,1121499673456427141),(1182,1144033612632408160),(1183,1148557009576886460),(1184,1468229559052197894),(1185,136905372663992),(1186,9113790554088039424148),(1187,977380085454536756),(1188,136905573982361),(1189,132506252443864),(1190,977366891314806812),(1191,169328347742228),(1192,136905774579798),(1193,136905640345652),(1194,139104060145843),(1195,2150158270771006118241827568320546),(1196,1121530462735098040),(1197,139104663568436),(1198,968383332164452484),(1199,1085491220154384599),(1200,139104999932085),(1201,140200082014367),(1202,1108020213004820678),(1203,3088693),(1204,140202833338510),(1205,1139548161053663293),(1206,1139548159443640477),(1207,626471412987466033258678304930),(1208,1148554810553540792),(1209,3416373),(1210,107599010140684363213062180),(1211,1139543210634739869),(1212,2793781),(1213,1535756613347213332),(1214,3025572302003441532948),(1215,119307280253014),(1216,31435797993681095894532116),(1217,3514709),(1218,1148554810553598136),(1219,1134990675491397656),(1220,24093073512),(1221,207264116523028),(1222,131957301944485),(1223,1148554810553671896),(1224,1108004270019068111),(1225,3383655),(1228,1148554810553467064),(1229,1148541614534819999),(1230,9408961008054606168217),(1231,1139548159779184797),(1232,8634089655173444591813),(1233,139100570386589),(1234,118757524668561),(1235,118759605084305),(1236,169328817643556),(1237,2531625),(1238,1391669462683664420),(1239,1387154318989631508),(1241,170430946590758),(1242,132503500660909),(1243,12618144956902162448454),(1244,7969930300728494063748),(1245,170428463489062),(1246,1080947481976250392),(1247,11879637126),(1248,1139539360934699170),(1249,1121528813870317752),(1250,1080981566702493782),(1251,169328347742233),(1252,1148555905367113890),(1253,11678310534),(1255,12617900199),(1256,1080962875004821556),(1257,98966515687445),(1258,188022797295686),(1259,186923151155220),(1260,12545173129388817154068),(1261,76171219038350535755694252),(1262,999903583431549085),(1263,1053946228801650850),(1265,1387137825643986969),(1266,1787965338231709700),(1267,1139531664151838868),(1268,1121530463204991160),(1270,103915996545052),(1271,8892375597401964159112),(1272,31433842359558615108583432),(1274,963849490866053129),(1275,1080981566836711510),(1276,2548009),(1277,8117553784115361456276),(1278,138549069316183),(1279,136904768757913),(1280,1121530463808970968),(1281,123159664394265),(1282,16712007833),(1283,1085498367650930864),(1284,8633932011592488337553),(1285,1531292598621413396),(1286,9408893423271118389393),(1287,102768029566522674045927492),(1288,7674638264415529607304),(1289,1531292598285869076),(1290,1121530463808970936),(1291,1080995314960629904),(1292,1121520016703291573),(1293,77077654936947802003226772),(1294,103915996954748),(1295,9408965512753745215647),(1296,1130538760897487046),(1298,73752444818694071368491141),(1300,139103322177741),(1301,136904970150000),(1302,9408965512754818957487),(1303,8892384589207250944159),(1304,1013428677844271263),(1305,1612345848116297798),(1306,1013428677374484637),(1307,1013430327178879133),(1308,8633923004391958503569),(1310,130304745865389),(1311,76473782561672416254722232),(1312,75564874335441879278280861),(1313,9224471044921998409852),(1314,126458199326803),(1316,16643924073),(1317,1067476821510652109),(1318,9408911461862038323366),(1319,1148541614534877382),(1320,76775128442215457117569126),(1321,12617973823),(1322,16107118697),(1323,140200350449823),(1324,1148555360443285615),(1325,13208364209916567396390),(1326,1148541614534877394),(1327,1261025489527668753),(1329,77078097884015242771832994),(1330,1135039057157390385),(1332,1148557009375109293),(1333,8633904985596073623711),(1335,1139539361270186146),(1336,1531292598286065693),(1337,136905372737720),(1338,9408979022452847386812),(1339,77078097884006443725979810),(1340,139654889152625),(1341,1148554810553598168),(1343,99512312578073),(1344,9076870067985174945958),(1345,8560329705974398500998),(1346,1148535565542146073),(1348,1148557008100319422),(1349,1148557009576493165),(1350,9408947495606859612358),(1351,136350046027801),(1352,124826092371712337643085874),(1353,9002857884217954836501),(1354,1139544860908814523),(1355,186923151482948),(1356,140204712845471),(1357,1144031960680374358),(1358,1148536666665402575),(1359,9150589481488032718968),(1360,1148550411634622679),(1362,1121531563521933537),(1363,77078097884013042943230114),(1364,311992928758700115104102629406),(1365,1130538761300148439),(1366,972895730905170079),(1367,123709555335327),(1368,1135043453593198689),(1370,9408924972660920287408),(1371,990891432280555627),(1372,972878686729740421),(1373,1148555359436914878),(1374,307042983687519092713074475052),(1375,107598235323386772811522116),(1376,15053020599040051101762),(1377,9408893424920721531042),(1378,6896281739058667942238757245206532),(1379,277330607474187983474303189008),(1380,1148550411634589886),(1381,170432825614374),(1382,13429788193594314162225),(1383,1603340298196131876),(1384,13208337187766832357414),(1385,1396143375564267558),(1388,1612345848116297735),(1389,13208337187768912715823),(1390,126035128849273411609174061),(1392,9335151479123860553876),(1393,1139510223473770644),(1394,132503903371439),(1395,153933775577093),(1397,14020088505352483135548),(1398,139646097719393),(1399,10920940886889431367685),(1400,1053962173398220900),(1401,9408924973760431661218),(1402,9076811512392851906713),(1403,77078245480486929828659406),(1404,77078097870495646589051078),(1405,19932323944),(1407,7785255666367503343748),(1408,9076847541739962646665),(1409,1080995314088116368),(1411,247610979993596671374374518788),(1412,140200350515359),(1415,85839452097665674579779604),(1416,1085497268139466928),(1417,13134590746619634556964),(1418,132506252460248),(1419,132506252460247),(1420,1878068121400172594),(1421,8633923004393233539220),(1423,3088695),(1424,1535760461839351828),(1426,123709756735643),(1428,1121499673456427156),(1429,1148557009174192318),(1430,1148557009375518910),(1431,136904298971356),(1432,1531277204183556121),(1434,101165338624009),(1436,1121520017173348505),(1437,1040450275608510662),(1438,1148550411030347951),(1441,1148555360108077278),(1442,139104060407965),(1443,1148548761964372158),(1448,118207768854664),(1452,123707407409300),(1453,123707206082708),(1457,2924853),(1460,1148550410023714975),(1461,1607842244797448228),(1463,36875853429412795251048468),(1468,1121530463204991192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754591,get4 s2754591 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754591 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b6c11380a5039d 0x29628b81b70a42 0x9456c80a90d01 0x25cc47c827509f2) (w 0x1394039825d0d8e 0x21760028521033e 0x1a2c377801d04e9 0x1c8a377c07304ba)) (q (w 0x2b34340860d07ee 0x1f7400f83970b1e 0x1bbc3b584f909ee 0x21740e881cf007a) (w 0x1cc36a867f0eee 0x6dc2908505091e 0x67c12e80a509ca 0xfde00285170a7e))) (q (q (w 0x2af4307889b0e45 0x1c8a33fc005072e 0xfdc33f861507ea 0x13e427b858f03fa) (w 0x123c03986ef0ed6 0xf40e785170a7e 0x6dc290850503a2 0x68c13a458f89ca)) (q (w 0x1f760028b068cff 0xac4201897904ed 0x221e31b863908aa 0x223e30d846f12d9) (w 0x13e247dc3a70c79 0xa2a4b6c27516c6 0x140a14cc2990536 0x886110821f1366)))) (q (q (q (w 0x29e4475865d11d9 0x25e657688ae8537 0x2bc24cac6191575 0xb6c31e49979186) (w 0x11d40b142db8aba 0x19bc46488af05b2 0x127a4d8c58b0cd2 0x107a4d9c6d90e96)) (q (w 0x10021fcc5ed07f2 0x15ca4e6c37708b2 0x1a7406b4225844a 0x6924f0c0050cea) (w 0x36c08c49eb83f2 0x15143358a4293e7 0x19ac33788ea9447 0x3400b8784944f))) (q (q (w 0x136a3c2c7c90026 0x40c4f045698ad2 0x137251dc0f901fa 0x287a521c3df095e) (w 0x12943df4a1f85f2 0x227449784db1452 0x298647c8790948f 0x1eb2533c047082d)) (q (w 0xcea536c5ef0686 0x12644ab4a798e36 0x249a4abc005092a 0x140d949278bd2) (w 0x19d600286748367 0x19e2003c005000d 0x1444d4679800a 0x1a0e00286829137))))) (q (q (q (q (w 0x1a0233dc0050cf5 0x1436a4681800a 0x1b4600286d08dab 0x782366c0050d99) (w 0x1456241e1800a 0x2a1e0028ac694fb 0x1b5a024c0050091 0x1455446d7800a)) (q (w 0x279600289e49547 0x2492440c0051101 0x37c4494005800a 0x1a0436a492581b2) (w 0x1a3e33a868e9553 0x235a559c4231271 0x1de255dc5e50bce 0x22d400b800d0026))) (q (q (w 0x2b163418376957b 0x2b1e23b846f1109 0x29f256ac2c70625 0x2b5e2478505066e) (w 0x2b7e22283cd1109 0x248c1d48aa70f36 0x134c16985e3127e 0x2ba653487e90fae)) (q (w 0x24dc4c980bb15ad 0x6843cc87970502 0x6dc41c85f3032e 0x17942f687ed0fbe) (w 0x14842728ae90b9e 0x1fa42698b2d0fca 0x248c22a87d70fce 0xb4c2f1893f0a9a)))) (q (q (q (w 0x11144424ad78fc6 0x17ac3cd81b90b02 0x178c49f89230752 0x2b7c0dc4ae985a6) (w 0x24fc49183a90f36 0x1faa56fc2d30bc6 0x2a4c2014aed8cde 0x1e643658937039e)) (q (w 0x8fc2f981b70f42 0xb4c2f183f3061e 0x1fac29185cf08aa 0x2b5c49185ed0fbe) (w 0x1f9456f85e50fda 0x19bc3f04a9395d2 0x2ba656b8aec95bf 0xa0405d898b0be5))) (q (q (w 0x262e1f985e30b9e 0x11ac3c084af1109 0x115457487e11316 0x24fc10989230752) (w 0x1fac29482d30bc6 0x2a4c47b87e315ae 0x2212109c7e90fae 0x17b43c084450976)) (q (w 0x1fb414783129317 0xea44c587df0426 0x2a4c47b820d1246 0x178c49f87e90fae) (w 0xa3c51f421385a6 0x1f4a4c5c2d30bc6 0x28fe54982f90202 0x2b7a4c5c6191315)))))) (q (q (q (q (q (w 0x14e256fc7eb08d6 0x74c27a87e1009e 0x1dbc36588f90cde 0x6dc28b87bd0eea) (w 0xf443f280a109ca 0x22142c083cb078a 0x262c3f6852915be 0x84c2b38a3f0fbe)) (q (w 0x23dc10682170fc6 0x153456b87eb1526 0xb4c491893f0752 0x84e3eb87e90bc6) (w 0x9d227ac3a511f5 0x1dd612e8539833e 0x4fa1adc35b0f35 0xc3a05bc0b7089e))) (q (q (w 0x2ae210ac215041a 0x2a44f0444f851a 0x122424287208f7b 0x262e2ec82ae91f7) (w 0x28fe4428a7f1579 0x236c31c866d11c5 0x152c3ea85310bee 0x17de2a485450a8e)) (q (w 0xc0c2fb842d1169 0x2a4e29a86048bef 0x236a2fbc3050bee 0x24dc4ec4ad78cd2) (w 0x27663d087990d16 0x237c0cf8adf8be6 0x33408c87e895d3 0xfac12c4aed8176)))) (q (q (q (w 0x2ba422a84e107da 0x237c29681ef03d2 0x2bc61828aed0bee 0x15142a383eb0b49) (w 0x2bc657888c295fb 0x237c582c52d1185 0x18f44714b078bee 0x2c2e2a2845508be)) (q (w 0x2c1c5858ae91185 0xdfc5788abd15da 0xc0c1828389070a 0x67c4614aed8bee) (w 0x14440d781cf15e3 0x238a583c5490a8e 0x18e44738b0b8cba 0x2c1c586c5bf0bd6))) (q (q (w 0x152c2f987a10d96 0x4543f44b078a8a 0x115457480cd0176 0x236c33488e30c7a) (w 0x2c1c299835d132e 0x15141c4838506fe 0xc0c182823f11be 0x17dc46f8aed160a)) (q (w 0x2ba632e88e686bb 0x151c288804b0a1d 0x3e44424aed8a92 0x11c452811d160f) (w 0xe241c2837f069a 0x1efc4b2827a963b 0x1b2c0e780f9032e 0x47444285f30f42))))) (q (q (q (q (w 0x2c7428c81af008a 0xe141bf8547047e 0x2bb428d85490712 0x14cc56b4b1d91be) (w 0x9ec56bc5e311c6 0x1e8436581cf032e 0x21bc11f81af0be6 0x1462591c8df0a36)) (q (w 0x2bb458e8b2306aa 0xd5643785490a8e 0x1c1a28ccad711bd 0x1d5413e85dd0166) (w 0x114a059c5490a96 0x15240f785470a32 0x2cc2fb835d10de 0x21bc182830306aa))) (q (q (w 0xcea059c5f706ba 0x2ca1aac7210e2e 0xc0c2a2854b161a 0x2af2059c5f711be) (w 0xdfc255835d8cd6 0x237c4718389070a 0x114c08088a488a7 0x239c22182f9104a)) (q (w 0x238c2fb88df0cba 0x152c18185c70c72 0x2ce05985cf0a8a 0x3cc41282f915d1) (w 0x10443d04453910a 0x10bc1ae441182b2 0x237c1c4838506fe 0x47c1aec8e30866)))) (q (q (q (w 0x213c01580e30506 0x152c2f186388507 0xf1c50545198a8a 0xf1e05d80e11012) (w 0x239c22182f90989 0xd72221c389070a 0x9ea1aec3030a32 0xbf438344c58356)) (q (w 0xc14141835d13e6 0x2bc449a42838606 0xb8408c80bb036e 0x21bc05988cf060a) (w 0x177c31c42838506 0x6dc4d6827486bb 0x6dc4dd45f784ba 0x17cc3d086f70e0f))) (q (q (w 0x16fc221471785c2 0x152c55e86651446 0x102c1c4838506fe 0x10a43df4443885e) (w 0xe241c2837f0886 0xa0a221c2830606 0x110c46f42838866 0x67c4ec42838506)) (q (w 0xdfc31e8455132e 0x110e2a28389070a 0xe141c4828308a5 0x110c2f9445386fe) (w 0x21bc066851f0887 0x22141818519132e 0xdfc1c283890506 0x238a3aac0b3119e))))))) (q (q (q (q (q (q (w 0x2982229c75508a6 0x3cc442475592e6 0xdfc1c283890506 0x197c47382f9104a) (w 0x15142a5835c909f 0x21bc49d84c486bb 0x2404145870704b6 0x7a40db81d30d8a)) (q (w 0x17da0f4c05705c2 0x1784437819f019a 0x236c12b878503d2 0x2214182823f109e) (w 0xdfc1c283890506 0xd7447180b3119e 0x1484181845311be 0x2ce46180b3119e))) (q (q (w 0x28720f4c5e50ca9 0xa3413d827f078e 0x10440cb819f10de 0x3e43f481ef047e) (w 0x173c2f688a5036e 0x237c29086550b7e 0x152c2a380b303d2 0x6dc0e942839186)) (q (w 0xf1e33288e68607 0x148418144538506 0x17de33188da898b 0x239c02b87c904ae) (w 0x109408e47858506 0x1e1602787850fd2 0x22d43c28afb0989 0x1efc290823f08a6)))) (q (q (q (w 0x230c1bf83850712 0x21bc066844288a7 0x148458584438a32 0xc1c461828311ce) (w 0x1e163328abc898b 0x145a262c4c508a5 0x24044c987070c8e 0x67c0e786478d8a)) (q (w 0x24d6437884f836e 0x114c26287e9051a 0x239c4618521047e 0xad436a44538506) (w 0x13dc42e80a5040a 0x25cc47c899304e2 0x67c0e786c70d8a 0x21bc0db825d11c6))) (q (q (w 0x8fc183828f06ba 0x230c29084e50a76 0xa0c32388e6814b 0x6dc0e744c59186) (w 0x148411f819f098a 0x2dac27b44c59186 0x19244ac8a3e90bb 0xe141c487bf0bc2)) (q (w 0x1314437493b86fe 0x114c46f80a51276 0x238c50e835c814b 0x28ac302445383de) (w 0xa0c47384530cbe 0x10c43308abc9277 0x114c49d80f90fd2 0x239c1c4838506fe))))) (q (q (q (q (w 0x2c6249dc0a50506 0x19ec368861304c6 0x296c282856d066e 0x6840cd899301fa) (w 0x56420887990f2e 0x1394444853b036e 0x239c461823f0a42 0x24ec46f80a50506)) (q (w 0x230c290823f126a 0x213a141c28311ce 0x2c1a19bc521047e 0xa0c262886f051a) (w 0xe241c2837f014a 0x238c50e8518814b 0x199c55e428383de 0xdfc216847a898b))) (q (q (w 0x26fc28845198712 0x15242a380b50a6a 0x14ee05288cf0bce 0x9740ea89ab04e1) (w 0x10b429d4889833e 0x151c29a87d5116a 0x14ee05288cf0a92 0x239a49ac5eb0ca9)) (q (w 0x29446789350cc6 0x236c2a585470166 0x1e1429d88df15fa 0xe141c4853b11be) (w 0x233c49a88e706fe 0x152c2a380b3014a 0xe1653f886e86ff 0x17da1c4c68314f1)))) (q (q (q (w 0x239c29d88df0a66 0x2cc05288cf126a 0x2961bf854b0a8e 0x24e2059caed1395) (w 0x2bc4138437f8862 0x2cc288453b8562 0x144629a89fe8167 0x1f0a2fbc40d0e3d)) (q (w 0x1e162a3854b0bda 0x1c6a3e1c521109d 0x162427c3390d06 0x2b44145468f8d1e) (w 0x100a49dc6f71326 0x106a1a5c3f30696 0x1db452d404b8096 0xc0432a476d8e62))) (q (q (w 0x152c1ae85470bca 0x2ce2f380b292b3 0x1b944c98833119e 0x230c062819f04ee) (w 0xb6443787e91012 0x15240f784530526 0x151c05285a711b6 0x239c1ae82b10a8a)) (q (w 0x2ca229c8e312b2 0x2ce2a481ef0a8e 0x16443b089930a2d 0x153c2728b1310ba) (w 0x6dc29288c3033e 0xa3c43780b3119e 0x179425986528167 0x114a4acc5470a96)))))) (q (q (q (q (q (w 0x2942d388db0166 0x1462059c5450a8e 0x177c1ae863705b2 0x18142a2854b11c6) (w 0x40441240b38166 0x1e144ac88a508a7 0x197c33688e7116a 0x2942d388db0166)) (q (w 0x14d4059c5450a8e 0x1b9448087068a33 0xc4417080d304e6 0x14644678809014a) (w 0x21bc12e82d90562 0x1c1a4acc35d05a6 0x28ac059450d8a1a 0x2564471866d135b))) (q (q (w 0x22d421686009447 0x2941884a239446 0x67c2868b129457 0x26b42a78a2b05c2) (w 0x17844378519119e 0x14364ac88e31446 0x1794473865f1359 0x230c4ac88e30a1a)) (q (w 0x25664c988328a1b 0x2292511c19f04e1 0x19b445a878501f2 0x26b4180835d11c6) (w 0x2cc2fa88e70caa 0x2ce28685470a96 0x17d6272819f12e9 0x146446788331185)))) (q (q (q (w 0xac432086e51326 0x2cc32f88e306ba 0x26b4286828f10de 0x2ce28682930fd2) (w 0x15142a385330b4d 0x3e41c2435d814a 0x1f2402b81d1033e 0x1b2c28d83ef1186)) (q (w 0x146c2d585f30f42 0x15142a380a50b4e 0x233c0db80b311be 0xfac45a435d86ba) (w 0x15142a385ab06ba 0x1b421aec8db014a 0xd743f4438593ca 0x143622c8a9686bb))) (q (q (w 0x13e60d0832b09f1 0x216228cc49906ed 0x2bc413b4641819a 0xac416c8809018a) (w 0x188c141886f0886 0x19ea221c0b311be 0x110a3e4c6d1036a 0x14bc2f987a10d16)) (q (w 0x2cc46f87e906ba 0x110c33488e28887 0xd7605988df06ba 0x9cc22a82b10c79) (w 0x17b432a44438806 0x9e23f4c5470a96 0x197414148598562 0x2d12461c0b311be))))) (q (q (q (q (w 0x24dc22148e388ea 0xfcc3d087990d16 0x2cc46f85450be6 0x1ecc46f444384ba) (w 0x230c437825d0166 0x16fc2e28af492eb 0xac4187863905fe 0x34c22188a512ea)) (q (w 0x7bc2a588e31012 0x190c052854503e6 0x2c2c1ae88c310de 0x7be05988df116a) (w 0x114a0f9c2f908a5 0x151c0f986590966 0x7ce0f788e7116a 0x239c0f987851149))) (q (q (w 0x236a0f7c8b503de 0x15142a3852f0b52 0x22d405988df014a 0xf1c0f7c1ef0a36) (w 0x140a0f9c0b311be 0x19c051435d8b62 0xa0e3358282878f 0x7bc05988df10de)) (q (w 0x29429d8a568887 0x20943d0868b04ba 0x237c22185f30202 0x18e2052c1f30166) (w 0x89c28141f38b7e 0x70413842238446 0x1fa447344439376 0x7bc05988df0cca)))) (q (q (q (w 0x2cc14188de88a7 0x17bc54041ef83de 0x151c0d781b7119e 0x114c17089bb0a92) (w 0x22942f987a10dee 0x237c0f7886f014a 0x1bbc0e840a58166 0x2920f7c19f09ca)) (q (w 0x29605988df160a 0xfcc20780410f79 0x1cc2f9879711fe 0x740d081d48167) (w 0xa0e3ee84008343 0xddc1968439152d 0x2afc20044538e22 0xee42b8453b8652))) (q (q (w 0x20e40e08a5b0e3e 0x2b6c3be8787159a 0x1c4419689cc8a8b 0x1b6c3a384688a8f) (w 0xd8c1f584348a93 0xdc4234443586ca 0x16a619484008a97 0x2b12377cac106ee)) (q (w 0x1d1e28b80fd0a7e 0x4b41f6888d0421 0x25a40b784dd0cb2 0x267a096c0a50966) (w 0xb4c01a42118c32 0x1e1617c899487db 0x7423f4c23f061d 0x1b040db830313d6)))))))) (q (q (q (q (q (q (q (w 0x74a404c6810712 0x2c0a412c1d113d6 0x1964428820d0b32 0xbe42f1893f061e) (w 0x210c41088cb1192 0x214605289ed1006 0x1bfa437c01f0fb9 0x1dfa0f0c2c103c2)) (q (w 0xb5453b46ff802e 0x4c37f4097812e 0x14cc21a48a5801a 0x1f4410887ee886b) (w 0x8463ec87e10fe2 0xd7a37fc00d0dfd 0x10bc45ac53307d6 0x233e1f286a69187))) (q (q (w 0x66c2b682630da9 0x139441c85170f1a 0x156c3f548db9326 0xe241d78663110a) (w 0x153407e868111b6 0x1fc431e86090c36 0x1fbc10982d312c2 0x237e02080730fb2)) (q (w 0x36c471c05f0e85 0x113c08c88e7823a 0x25d614683ed085e 0xa344ba83ed1175) (w 0x1e9c25286fe932b 0x21c42b4866310ee 0x10bc40984db1452 0x237c4ca886710ea)))) (q (q (q (w 0x1e5c47f840f01f2 0x29419583f30be6 0x4b617c812c8dff 0x1f443f881010fa6) (w 0xb4444b47a78fc2 0x2656146889781c2 0x40426d84b30fe5 0x25364ca8811129a)) (q (w 0xa344a688971001 0x12cc0808816912f 0x219c43b842f09b6 0x19743d3894d912e) (w 0x115407c86ff1416 0x1e6449b84050806 0xe224cfc3f30be6 0x15043c680ad0e8e))) (q (q (w 0x267c2a1837306ea 0xe544c980730656 0x1e6449b8403080a 0x1e5c47f840f0082) (w 0x6324cfc3f30be6 0x10ec19d878d0e32 0x9c0e8471986e2 0x26b643781b70fba)) (q (w 0xa6a4d2c42f1349 0x18244b088bb1026 0x1c641aa83b90c9e 0x9c0e88289050e) (w 0x190c22a87b10fba 0x10407e89ad10de 0x198c4384719872a 0x1c6443389cd9026))))) (q (q (q (q (w 0x103c22a87a10d96 0xfcc2f9879711fe 0x279616983128e33 0x279447989631055) (w 0x10bc4944963851a 0x258c4338877102e 0x1f7401381d5047e 0x1c6408080fd10de)) (q (w 0x11543d086cb00e6 0x23fc2078041072a 0x1c661f985f30f2e 0xd9e49e83671021) (w 0xd9c1898ac30621 0x205a1b3c0a5051a 0x219c43b87f9025a 0x19744a6412d912e))) (q (q (w 0x1c64505871908aa 0x100c20280f90fc6 0xfcc2f98799126e 0x18744824719933e) (w 0x1c6213dc27b061a 0x1e3238cc99f1182 0x84c3f8486f853a 0x203a44bc7d90fde)) (q (w 0xa3401a8905932a 0x16643cd403593da 0x40440b82f914ae 0x2d1416c863b0b7e) (w 0x21dc3fc88710c32 0xd6337803510ea 0x265440789231021 0x199401a88968b33)))) (q (q (q (w 0x118422f845501f2 0x1e6449b84030e32 0x225a01ac3f30be6 0x265440145998b32) (w 0x1c0c2a680808e33 0x119456240818c7a 0x2bba22dc0d108b6 0x8c0ea4703803a)) (q (w 0x15043c6494d803a 0x14cc40c499f8a86 0xb4c04087e29033 0x2041468a0e8103) (w 0x283e1f9808185a6 0x2412515c65d0fdd 0x3e45078a2b0cba 0xd41ff84550176))) (q (q (w 0x1e6447c893704da 0x2ec04049058be6 0x2061f983ff08aa 0x283e45d8b5b0fdd) (w 0x23e448284670102 0x3e42f98799126e 0x20613680350176 0xe241bb861111b5)) (q (w 0x20940e8832909e6 0x1a0436086830802 0x236e0db83888c23 0x23fc20788df0fc5) (w 0x24dc20080250f2e 0xfcc04085f30f32 0x1f9c311826d006a 0x90436848df81f2)))))) (q (q (q (q (q (w 0xa2c02c8263120b 0x19e4348867b0c22 0x24440fb88db00e6 0x1cc11f830f05c2) (w 0x4fc0ba4059814a 0x96c13282670516 0x236c0e781970502 0x22141d784b100b2)) (q (w 0x1f4c46f847108d6 0x1bdc3f387d70fc2 0x1ef40a187a10d96 0x1e6449b8401004a) (w 0xfcc20780410102 0xb4c2f180a900e6 0x9b401a80bb0202 0x17cc3cb88ff01f2))) (q (q (w 0x20614689e480b3 0x20411f8b3503a9 0x1641468279032e 0x9b401a80bb05a6) (w 0x1662f987a10d96 0x238209fc65d1175 0x2d6409f41758cba 0x3e402c8a2b051a)) (q (w 0x16613680350176 0x3f44a7819f0fb9 0x103c02087a10d16 0x10141ca879711fe) (w 0x1e6449b83f30806 0xee42b746118be6 0x184c145864f036e 0x15be0ef82e504c6)))) (q (q (q (w 0x28a4557846b1149 0x21b431186ff085e 0x219c3ec8101102e 0x2022348c0a501f2) (w 0x10bc1b5834b009e 0x1a0c3888691065a 0x1b2c03983ff004a 0x1043cc89370f42)) (q (w 0x17cc3cb88ff081e 0x219c3ec80a907e6 0x1ef607c8059006a 0x100422a89cd0fb1) (w 0x3e41f988670f7a 0x17cc3cc893700b2 0x253c0ce86108f7b 0x1e8434580730c23))) (q (q (w 0x26c34748a58be6 0x80c46fc1d511b7 0x193a101c07303f6 0x80c16082e50c26) (w 0x25041c483b90776 0x2736039867b0dfa 0x1f40cc820304e1 0x1c1c17482e50da2)) (q (w 0xcb41b5838f0712 0x19ec34c88810e22 0x267c03980c301aa 0x15ba34cc3f304ba) (w 0x664481456f8cc6 0x6dc4e649e584ba 0x273616081fb039e 0x267c2b789e504e2))))) (q (q (q (q (w 0x1bf4080825d0302 0x19ec38d87870d76 0x34c06a80c31102 0x1bdc07c8073114a) (w 0x1e8434d868b0d96 0x23fc20780410f62 0x188c1f985f30f2e 0x197443a47bd8f7a)) (q (w 0x1663de8059114b 0x17cc3d0868b0c21 0x19740c089cc8c23 0x1bf42b789e504e2) (w 0x19ec38d87870d76 0x184406980d51102 0x5d4080825d01fa 0x103c02087bd00b2))) (q (q (w 0x1a2c34d88ff0f62 0x1e843cb86f70d96 0x3e403983f30be6 0x5d647a870c80b3) (w 0x231202cc66500b1 0x15be45787e31026 0x151c3c683350319 0x151e1f984630c4a)) (q (w 0x1b42308c9b11005 0x1562121c2470486 0x1164390439b8736 0x914482445988c6) (w 0x22bc23a88028c4b 0x87434781d08e1b 0x1cc33d86d10c4a 0x183c15b862e8f7b)))) (q (q (q (w 0x21c4461886a856f 0x152a461c32710ce 0x236c0e9454b86d6 0x6cc3de81ce91b7) (w 0x18b42a541b380e6 0x1e4c42a87950712 0x35406988f907fe 0x236a316c8810e92)) (q (w 0x18543c648db80e6 0x73c0d886d08c2b 0x10141ca87dc920b 0x152c14149b18806) (w 0x27361c4828386d6 0x10ee21d829d0c2d 0x28ae4a7819f1361 0x28fe3f8893d022d))) (q (q (w 0x151c308c6110ce5 0x1a043cb825d133e 0x34c05d86830f76 0x1a2c3cc89371456) (w 0xfcc03985f30f42 0x1eec3084547833e 0x12308c0730d06 0x16c43078503044e)) (q (w 0x6dc38386110c5e 0x1f741b583970712 0x66413785470802 0x264c3d486f7033e) (w 0x2ec3cb825d133e 0x1e6449b8a2b01a6 0x40c2f987a10d16 0x151e1f9807301fa))))))) (q (q (q (q (q (q (w 0x184614c8243039d 0x19cc30881b71399 0x1a0c3dd87490cf6 0x1e340d9818c8c23) (w 0x184431382b50576 0x1cc340825d133e 0x20ac0b187f28367 0x23cc0b188108c23)) (q (w 0x189e187861105f2 0x1fce41584750fe5 0xbe447984751021 0xbe440f49cd8fe6) (w 0xc3c31389cd117a 0x1e342768595047e 0x19cc160858b053a 0x1ef448246278562))) (q (q (w 0xeec1018627056a 0x10041c489410772 0x9c40d9862d0b1e 0x2ec06981810a8e) (w 0x1eec35d86fd1456 0x1cc341867b0e36 0x40c08080fd01f2 0x1a6c34586cb0dee)) (q (w 0x264c3cc89370f42 0x9744cf879d0f12 0x6ce1f985f30f2e 0x151e06a819d129d) (w 0xa0e34187490505 0x18b60fd82990f79 0x6ca46fc07311bd 0x17cc3d0868b0a8e)))) (q (q (q (w 0x24162ca86728367 0x27363f3896310d9 0xdac1dc85591209 0x73c0db83891282) (w 0x1eec3be871b034a 0x3f434086c10d06 0x10bc43345598206 0x225c08a834b051a)) (q (w 0x1b2c404845b009e 0x103c3cc89370f42 0xfcc2f9879711fe 0x40c07e80b30176) (w 0xee42ca434b80e6 0x804339834b0762 0x3f408186830f76 0x23fc207855903b6))) (q (q (w 0x1b2c3ce878907e6 0x1cc2f987970f42 0xdc430b878c83b7 0x6dc1438389031a) (w 0x15640ec81db039e 0x1e743c487a10d96 0x17cc3cb88ff081e 0x3f4340868307e6)) (q (w 0x19ca0edc10300e6 0x17ac50f42018492 0x219c40b886b0697 0x182444b896310ee) (w 0x6dc143818d0f1a 0x8fc100868f104a 0x1e84365810103b6 0x23fc20781b3006a))))) (q (q (q (q (w 0x1641f985f30f2e 0x1a0436086830f76 0x40c07c807301fa 0x18bc2b8835c83b7) (w 0x73c0d281ff03ae 0xadc0db868f0c4a 0xdbc1cb83891012 0x119c20087dd06d6)) (q (w 0x1e8436581db0cd2 0x264c3cc87a9126e 0x103c0d980350166 0xfcc2f9879711fe) (w 0x1a0c3c3867b00b2 0x1cc07e86810d82 0x18520edc10301f2 0x19cc2b586d104c6))) (q (q (w 0x14fc29d819b06ee 0x6dc28b84e50822 0x1eec33d89930712 0x1b421aec0730d06) (w 0x98c14282870452 0x1fbc4d287cc8453 0x205c2df8a1e850b 0xa144b0863710ee)) (q (w 0x219c49188ba86df 0x18241b78559917a 0x13bc200878d08aa 0xfcc34781d509e6) (w 0x1e84365879700e6 0x2ec2f98799126e 0x52404d436f8a9a 0x1a4443a4149829a)))) (q (q (q (w 0x3e444b8115051a 0x103c0d980350176 0x100402c879711fe 0xfcc2f98799126e) (w 0x6cc37f414d809e 0x17cc3cb88ff081e 0x752277c05907e6 0x52420084f3029a)) (q (w 0x16542a8822906de 0xec41dc83bb0ce6 0x1b2c080835d06e6 0x23e449b87a10d36) (w 0x2cc3ce87890f32 0x23fc20781b3006a 0x1641f985f30f2e 0x40c34187bb0cf6))) (q (q (w 0x76c07e80f900e6 0xe242b885168293 0x1e320a6c6830f0e 0x13c41aec28b053e) (w 0x1a421b7c2630382 0x11ac23888850102 0xd405d80f9050a 0x1e5c47f840f0366)) (q (w 0x15ae02c83f30be6 0x1f8443380811175 0x27342b584ee8c2b 0x23fc20781b30c2a) (w 0x1641f985f30f2e 0xd2a277c0f90202 0x21dc40b886b0c32 0x13f422a819713ce)))))) (q (q (q (q (q (w 0x185414284ef0802 0x164c28b8389075e 0x8fc10086730b22 0x23e449b81010292) (w 0xd405d89930f32 0x1e5c47f840f0366 0x1eec02c83f30be6 0x3e403981030d06)) (q (w 0x18ba0a4c1db01fa 0x104430684f3028a 0x264c1c481b70e8e 0x1b420a2c8ff081e) (w 0x66c27981b1056e 0x452100c1d503a6 0xd2e4618285851a 0xd2c3f284350fd5))) (q (q (w 0xdcc19a8201009e 0x1b2c20585f1028a 0x103c19987a90f42 0x19ec05d879711fe) (w 0x1cd4039810301fa 0x2cc2338401064e 0xfcc2f98799126e 0xe2456d814c828b)) (q (w 0x10d652b87d28697 0x230c277c28d0625 0x10d621a87f089fb 0x49c0a944fd89fa) (w 0x49e0c180690496 0x98c15b860f1521 0x13f415881270c4a 0xd2c1b88373066a)))) (q (q (q (w 0x10040a2823f15ba 0x52433484670e6a 0x1e8435a810103b6 0x264c3cc87a9126e) (w 0x6cc01a80b30666 0x17cc3cb88ff081e 0x1abc34a805907e6 0x3f433d86e30d76)) (q (w 0x49e07c80730206 0x21b20a2c18302a5 0x4b43d34149956e 0x1154068810101f2) (w 0xd409380250802 0x1e5c47f840f0366 0x17cc3cc893700b2 0xb0c151412787e6))) (q (q (w 0x1e340ba818c825b 0x1c04160829d133e 0x9d4388870f0332 0xc130832d04e6) (w 0x151c3ee400391fe 0x1a2c03983ff0006 0x1e6449b873f0f42 0x1e5c47f840f0082)) (q (w 0x117422b83f30be6 0x231440c88be8007 0xe6c0d785951196 0x185c14f81d91376) (w 0xee40c6825d0f1a 0xccc37b88f50762 0x104054877d0d02 0x5d603988ff081e))))) (q (q (q (q (w 0x185c21d829f0885 0x5d40c6825d0f1a 0x1a044608ac111ea 0x101405480d51102) (w 0x1bdc03984570006 0x1e743c487a10d16 0x103c0208799126e 0xfcc2f9879711fe)) (q (w 0x11bc26081228007 0xabc0af816f04d2 0xb6418783d90256 0x231440188210c32) (w 0x48e05288cb1086 0x40438382e11192 0x2ec39f87a10dee 0x19bc1b58389071a))) (q (q (w 0x103c02080d50fba 0x100c054879711fe 0x1e6449b840100e6 0x49c00185f307e6) (w 0xe093866b00b2 0x21a44f684ef112d 0x1b2c01181d5047e 0x2cc00e85f30f42)) (q (w 0x117c001803501f2 0x5d602c812708c2 0x1a3a0d9c96110d1 0xe3c40484d502f6) (w 0x2cc03987dd06d6 0x100420780250082 0x1b2c49b88ff0eae 0x1e643cb879f0152)))) (q (q (q (w 0x3e41f985f30f42 0x5d40018035024e 0x19ec37e82c08007 0xcac102826104be) (w 0x1e4413a827708be 0x1cfc0398403080a 0x19bc2ab4175833e 0xffc3c98795040a)) (q (w 0x1cc440877d08ba 0x23fc207804102ea 0x1e8434589370f2e 0x17cc3cc88f907e6) (w 0x23c004807683b7 0x7d4095816d02ba 0x62412a824f108e 0x208c40282f914ae))) (q (q (w 0x1a9a03bc0a51032 0x202c0b1846f08ee 0xb0e17c8b2c84c3 0xcd620882990c49) (w 0x624078846f13f5 0x98403b8811105a 0x23ac40c88d480ef 0x6bc03b88f304c3)) (q (w 0x13540bf8095066a 0xe244a082b1075e 0x974080858f04e2 0x1d5c4c986f700b2) (w 0x2ec199873f0f3e 0x19ec35d88810e36 0x5d406a80c300e6 0x1e5c47f840f0082))))))))) (q (q (q (q (q (q (q (q (w 0x2b3c3d086cb0d16 0x49c0ed819f11f2 0x17cc3cc893701f2 0x49c337800307e6) (w 0x4b203bc1270cd6 0x1c0408082890156 0x1b5c3bb877d0d12 0x19bc0fe821d159a)) (q (w 0x4340e885b90b62 0x7401181a109f2 0x115c22e84610166 0xd4001812701f2) (w 0x23e43d086cb00ee 0x8e2f987970f32 0x21ac43882c3102d 0x295a086cae30157))) (q (q (w 0x43443a89fd143a 0x20b4146822a821b 0x4b643b885f0f9e 0x8fc10d8897021a) (w 0x96c13182290da2 0x9e2086c0a50202 0x2ac1698175851a 0x225c09680ab84c2)) (q (w 0x185c1b781d3035e 0x66c278810d0f1a 0x1bdc3cb83f3032e 0x4042f987a10d96) (w 0xa34188410d814a 0x2ac0c781a911ee 0x142447940ab814a 0x225c055887710be)))) (q (q (q (w 0x8740d7824b03ee 0x4340ea81d1047e 0xeec26a817b0d1e 0x25041b883730772) (w 0x1c6c19980bb0676 0x10433d86e30d06 0xcac059810100e6 0x103c01189370802)) (q (w 0x1e643cf875711fe 0xd405487a10d96 0xc03b85f30f2e 0xfcc07c8059024e) (w 0x4c53781848157 0xf3c04785bf0022 0xbe448f879b0cb2 0x29443a8871102e))) (q (q (w 0xa3450e82788167 0x4340598876821b 0x16d437c88970242 0x1a3c1458197012a) (w 0x159c11384110436 0x6dc0a68303086e 0x23d42a287470a2e 0x2ec02c81010156)) (q (w 0x264c3d086cb0dee 0xcac3418329024e 0x1e6449b80230802 0x23fc20780410006) (w 0x1cc1f985f30f2e 0x1dc01a80a901f2 0x49c33581270cde 0x8e2178b148007))))) (q (q (q (q (w 0x74201ac4751025 0x26c2020c03f0076 0xfcc081854701fa 0x1e843458799126e) (w 0xdb422940598be6 0x9744cf807786e2 0xa0c24f409587e6 0x34c03b80ab8e9e)) (q (w 0x267c08080c31102 0xa8a03bc3f304ba 0x9bc48182e50c26 0x141a059c25d0332) (w 0x4360db87070c9a 0xb040eb807d0405 0x43418e878d053a 0xe3c0598271021b))) (q (q (w 0x125424c812506ee 0x4040c080770d32 0xfcc12e899f1326 0x1bec35b888101a6) (w 0x1a5c00386b10cea 0x1de03980c30cf2 0x34c1f981010155 0x432055c0c31102)) (q (w 0x4940598271081a 0xe44055849d0302 0x100421c84690a96 0x1a6c36586f700ee) (w 0x267c4c98799126e 0x22043a480d30f2e 0x1ac433a86fb0d6e 0x30c33c8697000e)))) (q (q (q (w 0x1a2c2a3800300b2 0x17cc12e81030f42 0x1de07c807307e6 0x208446582f90245) (w 0xbe42ba89348157 0x23cc47589fd11aa 0x26ec0e085950156 0xa7414f857304e2)) (q (w 0x1e34304861703be 0x2ae3c3825d063a 0x141c113866f0ae1 0x103405581b70e0e) (w 0xe34200838f072e 0x122c24288fb1582 0x1e1c03b848d0912 0x34c06188810cf6))) (q (q (w 0xc03980590176 0x264c3cc89370dee 0x1a2c2a3879d0f12 0x40c3cb899f0f42) (w 0x1661f985f304ba 0x60437d82030c4d 0x1de03986750d6e 0xbe440f87f30c21)) (q (w 0x201423a88b08157 0x195c2df85eb0c76 0x10bc4cd40b38c32 0x2cc3f788bb13fa) (w 0x7540278a3f0156 0x1dc1ea83db0492 0x89403e86730b16 0x67c2c783f30362)))))) (q (q (q (q (q (w 0x1a5c158899304ba 0x2ae03983290cf2 0x2ce0cf862d0e61 0x1e1c39684830155) (w 0x9744cf80b30f76 0xef403b40ab87e6 0x40405583b3077e 0x2ec0cf83f304ba)) (q (w 0x30c44087bb01a6 0x10e4234407780e6 0x125428c40ab8212 0x2ac200832900ee) (w 0x67c1f9825d133e 0x1cc440874901a6 0x23ec56085a880ef 0x220433d80770912))) (q (q (w 0x67c4a782710186 0x151c4cf810300b2 0x3e403983f304ba 0x1b2c37b87970006) (w 0x24dc3d0869b0d16 0x1e743c4879911f2 0x3f43ee40598be6 0x24dc201840508c6)) (q (w 0x1e8434585470f32 0x1de1f985f30206 0x236a055c1b70a0d 0x140d889bb043e) (w 0x19d4349819900d6 0x18ac138406b80e6 0xc743c6860f00d6 0xef424d81810156)))) (q (q (q (w 0x11641db83b3077e 0x1b2c37b845f08c6 0x24dc53889930d36 0x22043cb899f0f32) (w 0x30c33a86b70cf6 0xfcc12e810300ee 0x1e84345854700e6 0x24dc04a406b8be6)) (q (w 0x22043d0868b0a8e 0x1e643cb810300ee 0x19ac24f40958be6 0xdac19641098e9e) (w 0x100408080950212 0x2204388865d00d6 0xc07c807300ee 0x151c3cc893700b2))) (q (q (w 0x17cc08187a10d16 0x87c4dd406b87e6 0x1a0436a81b10e62 0x9c406182b50576) (w 0x40c035819f129e 0x16412e8547133e 0x1e5c37b86cb0d16 0x1cc1f985f30f42)) (q (w 0x1f8415387ea80b3 0xcb438786c080d7 0x401d803f104a 0x1de011880a8003) (w 0x1f6204ac0c108b5 0x120c084c8670262 0x24dc1f9840308aa 0x232a086c5f30f32))))) (q (q (q (q (w 0xa1c0e841219246 0x1e343418027003e 0x48e1f9818d01fa 0x1a0c013801f03a1) (w 0x18244b0412581fa 0xddc09281b70246 0x126403980010dba 0x204146827a824f)) (q (w 0x267c12d82d312c2 0x178c09081270fce 0x1e5c3d086cb021a 0x10141ca8455087a) (w 0x1e6449b83f30806 0x2872040c0a50be6 0xbe44b4830d045e 0x20ac4798963051a))) (q (q (w 0x60c0a7410d9176 0x840ea81fb048a 0x1a0c4ab8027003e 0x48c07e86130542) (w 0x1ac409281b1036e 0x1b6436d83770d72 0x43424c85490dba 0x238443a87ef0002)) (q (w 0x10f41ca81010102 0x1cc1f98403080a 0x24dc3d086b50d96 0x862f987970f32) (w 0x2063f8885f0a11 0x2941468a1b0619 0xb4c14684870243 0x21a404085e3112e)))) (q (q (q (w 0x232401080bb093a 0x6d401e88248247 0x4b60818678824f 0x49438481b70675) (w 0xcb4361870b024e 0x49e1b6837508a6 0x159c2dc87250cb1 0x5360db80ab0a0a)) (q (w 0x21da093c127093d 0xdb43ee40818102 0x40c096874b093e 0x53e01280730152) (w 0xdac00080a90fb9 0x53e0128073029e 0x7d20bfc0a511ed 0x2944d04181814a))) (q (q (w 0x6360528910830b 0xb320d0c0a513b5 0x2944ef41a9814a 0x70605282c6836b) (w 0x28e20ebc0a5145d 0x29453541db814a 0x7d60528a6e83bf 0x28220fbc0a50595)) (q (w 0x2940064203814a 0x87605289c0801b 0x25ba112c0a51419 0x2940094229814a) (w 0x5e05280168027 0x1c2115c0a507f9 0x2945314071814a 0x9160528aa6845f))))))) (q (q (q (q (q (q (w 0xf62130c0a51095 0x29433e426f814a 0xa0e05284d284f7 0x1b214fc0a515e5) (w 0x29458d406d814a 0x936052824c8547 0x223215ac0a50631 0x29456a42c3814a)) (q (w 0x296052835a858f 0xb2e42685090fcd 0x186420084550365 0x1b2c1f98081029e) (w 0x17cc3cc89370f42 0x188c01080bb0246 0x20607c800300b2 0x20407c86630add))) (q (q (w 0x1e6449b840108aa 0x1e320a7c3f30be6 0x2b2c31241b384c6 0x1cc33d868f038e) (w 0x18940fd8144838f 0x1e3430982a10f7a 0x27ac0e38825050e 0x1af400386b10cf6)) (q (w 0x81a0a2c0730cea 0x1f436a88df028e 0x192c14581b10386 0x1b2c37b878d0c26) (w 0x70e03986810d36 0xa1c0e7819715c1 0x60a103c5e304b6 0x7fc03e81530132)))) (q (q (q (w 0x7540e989030362 0x1e340e186130542 0xe5c1cc8145040e 0x1bdc1658377071e) (w 0x2ec34d86b50d96 0x1c358868307fe 0x21a403980250152 0x1a0c34b86b9063a)) (q (w 0x2a40818a3b025a 0x1cc1f9814f004a 0x842f987970f42 0x188c07c80590246) (w 0xc0408499092a 0xa2c32680aa8133 0xb4c140825b081a 0xb2c0e381cf032e))) (q (q (w 0x209404080bb0bc6 0x264c08186750d7a 0x1bdc07e80730f2e 0x840128099036e) (w 0x1b2c07c800300b2 0x2a631185f30f42 0x198c091c02310e1 0x120c05488670fb2)) (q (w 0xc04080f900b2 0x254165886c8153 0x2a4200870313c2 0x2640db80fd0206) (w 0x8405d80810932 0x1cc02c800307e6 0x24dc3d086cb01f2 0x20631185f30f32))))) (q (q (q (q (w 0x1e3204cc26306b9 0x26430b8625040e 0x1a0c31188250d1e 0x1cc33a86bd0cf6) (w 0x1a3c12581d48153 0xa740d2815302f6 0x1e3430b82a103b2 0x188c05481b1050e)) (q (w 0x1af400386b10d06 0xe6433780730cea 0x2784341831d06ee 0x122424686b50dee) (w 0xc04084850916 0x4b437083ff0176 0x1e843658797004a 0x3e403980590be6))) (q (q (w 0x2a6460810307e6 0x205c43b878510d5 0x51407e80a8828b 0x122c246848300b2) (w 0xa2a054c0030102 0x14142b885b9044e 0x10340a7c1b70156 0x20424584890cde)) (q (w 0x40c09287870006 0x1cc37b87971326 0x17cc3d086cb036e 0x188c42840a98152) (w 0x3f438180d682a7 0x6dc0a9814481af 0x1b4c34e80d702a7 0x1154230845d0292)))) (q (q (q (w 0x1641f980a90802 0x1b2c24180f900e6 0x17cc3cc89370f42 0x122c244848d0c46) (w 0x2a60018081090a 0x456081530249 0x1154230845d0292 0xfcc0548403080a)) (q (w 0x1b2c241807300b2 0x17cc3cc89370f42 0x122c244848d0c46 0x21ba000c0030102) (w 0x3f4341408184c6 0x232206bc0250153 0x2092092c0010cd6 0x1f7201fc03f0076))) (q (q (w 0x9406080730206 0x9403980591476 0xc342c18a1c8293 0x35a0a9c2f90cb2) (w 0x1d2c3a786bf007e 0x21d201fc025093e 0xdb401f865d141e 0x164001814906d6)) (q (w 0x2ec00080f900e6 0x17cc3d086cb024a 0xa340a9403f8202 0x21d446a882b11e6) (w 0x26cc23284630422 0x35e21c848300e6 0x3e406b865d1191 0x49400080590006)))))) (q (q (q (q (q (w 0x1e6449b803f0802 0xd9a06bc3f30be6 0x8fc43487e31086 0x1642338a3b129a) (w 0x1b2c09280f900e6 0x1e6449b84010f42 0xc06b803f0932 0x1fba01fc3f30be6)) (q (w 0x126401f8875021a 0x407c805901ae 0x6ca01fc003024a 0x40401f40d78c1e) (w 0x8fc0e7403f9182 0x43613c8309032e 0x23ac0bd82490135 0xe6413d807d0d1e))) (q (q (w 0x7ac10d8825071e 0x1a5c35e840106ee 0x19d422d8683143a 0x1c0c086812d13c2) (w 0xa3417c80fd0206 0x1fbc41588f3036e 0x24dc33588e110ea 0x1e843cc86cb0d36)) (q (w 0x122424584850be6 0x16400183f3091a 0x2ec00080f900e6 0x120c0a6407d807e) (w 0x26c1db81268137 0x1974096874b00fa 0x278423384010006 0x3e403986cb0e06)))) (q (q (q (w 0x1e5c4c9810300b2 0x1bdc01f81b701fa 0x17cc3cc89370f42 0x24f408f409b87e6) (w 0x26c3f88877051a 0x1974412804f0202 0x40c38186750d7a 0x1cc02c81b701fa)) (q (w 0x1f401f80bb01f2 0x26e2f987a10d96 0x2094027842f023d 0x1c0c08186750d7a) (w 0x17cc3d086cb01fa 0x1fbc45d81b7051a 0xfc03e809b10ea 0x3e403980590176))) (q (q (w 0x282c38c40018002 0x1e6449b840308aa 0x1f8c00083f30be6 0x343bf403f81f2) (w 0x115401f810880fb 0x17cc3cc89370806 0x3e402c83f30cd6 0xfe00080030906)) (q (w 0x1e6449b84cd0805 0xfcc01f80210be6 0x407c80590006 0x8609187d88003) (w 0x1f8443389951001 0xc4151815c807f 0xc607082d104f2 0x100c200832b1475))))) (q (q (q (q (w 0x24dc039805907e6 0x26e00081590f32 0x84035899500ed 0xfc00184830cd2) (w 0x3e402c845f08aa 0x6c4208406b8136 0x35c03bc7bd0da2 0x1b2c3cb84ed0aaa)) (q (w 0x1cc33d81590f42 0x1e8436580768137 0x1de039867b02b2 0x1dc2d882bf0c5d) (w 0x10404d82b709ee 0x1ea447c87a10d96 0x10d203bc1590f32 0x1fc43f587e5053e))) (q (q (w 0xa14433409b8fae 0x4341428020821b 0x295c40f41238136 0x5d40104125917a) (w 0x74c11f8125024f 0x53c04d8123009e 0x18bc33482b1081a 0x1643908497087e)) (q (w 0x1e8436586f70906 0x19740cb80bb1326 0x23ec3c187a909e6 0x1b440d880030e6a) (w 0x13c406b80730cf6 0x34403b819b0f2e 0x24dc2008a130182 0x1ac23381590f32)))) (q (q (q (w 0x48e00083f301f2 0x26a086c10d0fc1 0x8414287d7036a 0x87c100804f021a) (w 0x18bc33485b50516 0x6c410d84670cba 0x494093809a8043 0x52c46d823f0486)) (q (w 0x123c01082b1028e 0x48c1d983bf0936 0x19ec47d86d10362 0xc241807300b2) (w 0x1e8434d86cb0dee 0x65c05d89930e6a 0x1e5c27880d70336 0x34403b84f30cba))) (q (q (w 0x100407c8a130182 0x1ac23383f3126e 0x40ac87990f52 0x2ec42c40218206) (w 0x201c2338a130c5e 0x2b3c14681970062 0x14f42a187e710da 0x16407c83f30042)) (q (w 0x1e643d488f9126e 0x19ea010c00102b2 0x51443a40318206 0x264c0db85f680d7) (w 0x23cc0a988d480ef 0x121c10e409b9056 0x34616985e30183 0x1ac44b828d0136)))))))) (q (q (q (q (q (w 0x5643cb848300ee 0x126c24b87208137 0xc419480730136 0x1004039832b01fa) (w 0x5641f98799126e 0xc02c80210002 0xc4390409b81f2 0x3f404d84950932)) (q (w 0x24dc200832b0652 0xc1f981590f32 0x1aa018c00100e6 0x122c23080770b32) (w 0x120c07c8059091a 0xc01884550042 0x1ae00081590f2e 0x225c00184830261))) (q (q (w 0x1154035855901f2 0x1de02c80210062 0x843f789751175 0x3e4035803108aa) (w 0xcac07e867a8137 0x1c840818095080a 0x1641f9803f08ca 0x10e422a80f900e6)) (q (w 0x5643cc89370062 0x1dc24c806b0002 0xf7c44240018006 0x137431e861b0742) (w 0x41f68961051a 0x1154241809b05a6 0x42407c80030062 0x115424180f900b2)))) (q (q (q (w 0x6001806b0062 0x34001c0170e85 0xc61f283df0586 0x3400b80130eb9) (w 0x2134146821c807f 0x16443680f90fce 0x6010800111c2 0x8600b801300f9)) (q (w 0x251202cc4e509ed 0x4c001406b8b7e 0x3344334003801a 0x63c13f40778fc2) (w 0x34c3ec407d8326 0x196204ac9d30fa2 0x4c00c409b8ace 0x13da00cc00d002e))) (q (q (w 0xb4c11e40d78a9a 0x12c401041098bc6 0xf8c26e410d894e 0x30c06a8aa88247) (w 0x49e137830e824b 0x4b640080c70fc1 0x1e92098c93302e1 0x12c43d2414588da)) (q (w 0x52625c87a4828f 0x52e3d58a4b0c6d 0x53641e856306ad 0x26120a7c2f9105d) (w 0x7c20241538bbe 0x16042f5878082bb 0x516239814482e3 0x23b20a4c4c10291))))) (q (q (q (q (w 0x6820bdc8b7133a 0x11c401041838afa 0xf943d2419388d6 0x6ce17d89dc834b) (w 0x1382098c5eb0261 0xf9c2d741c387d2 0x2c940988a1e83b3 0xe7c05887a50c3e)) (q (w 0x12cc32c84db09be 0x11cc44240b185f2 0x8062168b148263 0x9d44d880270809) (w 0x1e92103c973126e 0x28a426d8aaf08d6 0x245c5144211922e 0x129c3d2421b9172))) (q (q (w 0x84445c4227955e 0x84410d82268423 0x137a108c8b9122e 0x1a0c18e421b8862) (w 0x8f61588918844f 0xc32121c0d31021 0x264c2c7424b831a 0x25b4372832b04b7)) (q (w 0x67c272864704ea 0x1174201426384ba 0x136437689ad1306 0xa1612e83f304e6) (w 0x73c143c19d13c9 0xa14158830b047e 0x1b1c38382e105ca 0x3f408182070de6)))) (q (q (w 0x98c0db825d07e6 0x163c04681c6850b 0x67c3e1864703a2 0x252046c1b704ba) (w 0x1c1a094c0bb0252 0x13c17081d313f2 0x268c08a823f061a 0x23409482d90fc6)) (w 0x40c14280bb01aa 0x9b403981b701fa 0x253 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8121024599),(1,1135026966690889852),(2,262469584900308688262932873220),(3,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,981897982155915292),(16,981897982156111924),(17,132506252460185),(20,8117540273316345094277),(21,846777897163235461),(23,1044953874766020741),(24,1135030815786934396),(25,1148550411701575856),(26,1139543211976663193),(27,1044953874094530696),(28,1135043453593067613),(31,1035947774888738918),(32,162734700527623),(33,1468220762757849127),(36,14647975838707079176217),(37,9076770979996205637767),(44,13134568226422474448932),(46,9408961006405741690977),(49,8892371093803612373128),(53,1112492474403037332),(54,8043748802220791185540),(55,3088743),(56,42041825443648048303734247538453610658),(57,67),(59,1008905282778824725),(62,1098979476296196244),(63,108312969494662),(64,1860040527677202491),(67,1117025213370474616),(68,8892375602351109079176),(69,1139534415280054460),(70,21103644626026188297108056235780915204),(74,98966516727829),(75,631423777865780787002555490461),(76,15238406774650147659814),(77,140202632265839),(78,855785094002106505),(79,860283745827127432),(82,77078356160951919157158050),(84,1842020080779575300),(85,1612349146718330950),(87,186923150942227),(88,77078171666480789948981368),(89,3457018417709061542910018067417189728775094276),(90,136904701575303),(91,116010960257179),(94,1148550411231420569),(96,1139544858761298101),(101,1531279404817391621),(104,16980050101),(107,13135149190774271000612),(116,123709487833223),(120,1144034165945630846),(132,1139531664353304724),(134,8302039248048468779060),(144,9408686253838492180628),(145,1085491220154384591),(146,262463237744585288282276012038),(147,1085471976418918562),(148,344407131277636366413736684790917758361624),(150,1008892088639291413),(152,68010231796101449700802584),(153,9076870068535266394319),(154,16711360660),(156,169328817643540),(158,136903627571381),(159,1135030259923492960),(162,9150598491985956544632),(163,74961702855362755492569208),(164,9408956492908697215096),(165,76473782561672415651004632),(166,77078356174464370662146220),(167,1148555360644874399),(169,1148557009912398008),(172,25233924197),(173,9335174031759163982005),(174,1531268954624958469),(177,9335133486166498844820),(181,12064648055249806393410),(184,1148557008704356559),(186,846776246755074196),(189,616567892894381771112538046560),(191,140200551743650),(192,102266259734690),(193,77078319244940824859238572),(194,1013428677374435525),(195,127008023134361),(196,139104395829405),(197,12349472829),(198,105014904504479),(201,9335065932723052249140),(208,9298244511517264707756),(210,9150598490336890830968),(212,1139514621251829917),(213,11544076420),(214,12080947332),(217,1148539963320819869),(218,103915996954786),(220,1148557009710989502),(222,1148554810352263352),(223,15436464295),(224,103915527094429),(225,1085491220020134093),(227,6287861445940338426816656207560708),(229,1139546508028739765),(235,1085470876638658719),(236,1085497268139303088),(237,846777895888347281),(238,9335178535359395365021),(239,828759100003467423),(240,37480611392548597035008028),(244,1148555360645005502),(247,8783169812913723455503165806780454),(249,1139548161256030396),(250,139100905914530),(251,1139514621721690274),(256,136905372737758),(257,855785096418181265),(259,8458012417516018153876880737058822),(260,11879620740),(263,9002839869819446263945),(264,9335169481423849259032),(265,1148557005348339736),(266,15906357421),(269,1121520017173250201),(270,139100570427554),(272,108210298305266000442286118),(273,13208337187768711503919),(274,1148521271421845649),(275,30831298194880434066735108),(276,76473561092628549555568802),(277,76473450466207301819949201),(279,9408947495607328972962),(281,139652339056665),(282,9076843046387410583686),(284,1080995317645164735),(286,1148557009576755261),(289,1144000075715223573),(290,9408947495606255190178),(293,846777896559460511),(294,846778996876394641),(297,138549069316121),(301,1022627936760859761512550793220),(304,77078356160951918754439330),(305,4685941425715099901972),(309,102266662445202),(311,132503634845858),(316,846777897163456660),(317,1148550408480137378),(321,9408979020801566482594),(323,6287861445940965769256792995545094),(332,170428396429350),(333,139654890127481),(335,1148550411634221218),(339,132506252460252),(340,1013431976714764493),(341,8892402629995650343087),(342,127008022667411),(346,136904701657303),(353,123709689569415),(355,828759100137685149),(365,1139543211641315501),(366,1139547611432943769),(367,1121523314164293729),(375,76171551115762207072157721),(382,118759605084295),(385,1333122671218917384),(394,1121515068498313369),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(408,13691822212),(411,797206959945982005),(412,1468220762757849094),(416,139102986592444),(423,1035950524204638342),(424,10330415389651463372805),(426,262474119257666047147430658054),(427,1148557009912430780),(445,923326993851793540),(447,9335174032859279589529),(448,932334193106534532),(450,32038969451239472898449412),(451,986377388634980484),(452,30830486412040401280090116),(453,119860593524899),(462,1044953874564694152),(483,936845489785151630),(489,4169428086950012788744),(491,1085498917742166204),(494,1513271053555212304),(507,13208332683066888069164),(508,1148539965468762310),(523,122060287959238),(526,15101255887),(544,127008090284242),(548,65289927291495658212761735),(551,118759403757701),(574,138553499295900),(576,123709958062287),(579,1098981675520925859),(583,196819494412367),(584,1144011620587798544),(592,138546988744801),(609,9371954918370892693659),(610,8265123243004034801777),(615,9298163434072474353694),(616,1135033556780458077),(627,1148557009912266936),(628,1884387),(634,139101979844796),(636,1603338648727339013),(645,9408947481861890392223),(646,186925366075460),(648,136904701649049),(649,1071984270166769830),(651,196819964190821),(668,1387164214124494868),(669,107606942200102012205023309),(683,13429788193594314162220),(688,9187582014187469807640),(689,131957301805228),(690,138554371571884),(692,123709823844559),(696,13503584177088541343790),(703,1148550411634450608),(707,1080995317645164718),(708,1144045712428351662),(711,886454532439467931273647128580),(721,9371954918370355814558),(734,1148554810352263394),(741,1148550411634450594),(742,11363464594523139842073),(762,107599010140684363347304501),(769,1139547610426048665),(770,136904768684216),(771,136904768422041),(792,9261364504478491115668),(798,139104060407996),(800,4464580477586380333081),(802,132503903371409),(803,1337638915230441525),(804,136903627546777),(812,140203706269886),(813,12081062043),(827,138546787033125),(829,1787965337157812228),(831,11363649242107861958661),(832,1823994134176776196),(834,1148550411634589911),(835,73752444818694071368491156),(837,3547445),(838,117653515968549),(850,1108007568553951303),(851,1080983771162443888),(852,3514649),(853,3547417),(854,1121531563521933465),(857,3514653),(868,3481897),(869,3547433),(870,1769972931565568044),(871,125732343802867218601263118),(874,1819512527466643500),(875,307042983687456031321362907180),(876,14499618272979467206722),(879,13134568226422474448964),(883,1391629878721413128),(884,3121461),(887,8276064949556856490546619770060866),(888,13134568226422339821604),(891,3547447),(896,3350845),(897,1333122666856620037),(898,1071984270166999255),(899,170431215026229),(902,1139532208471277596),(905,3187055),(907,860254056261410869),(910,1085494518890045575),(911,13208413748962578186278),(912,14610298737421724516418),(913,1945622115810689074),(915,80273342496868),(916,15436030057),(920,10920940921526195453990),(922,1878069771070382157),(924,16711999669),(926,1108007568822436055),(927,1531277205123276829),(929,1134987379439861884),(930,1143994578694602878),(934,1080944183911415920),(936,1044953874766069958),(938,15385071003414905135124),(940,963850593599782998),(941,77078356133924276226678990),(942,1035908187637710950),(943,684627416702812184),(945,136905708339381),(946,309521885896220999690804895773),(947,3481957),(948,7969930297429825101957),(950,33249297426095924404682790),(952,3481959),(953,1071984270166909094),(954,169331569106964),(956,1008886589873487968),(959,810728206269186100),(960,1148557009711120606),(964,3481969),(965,1878068121400131637),(967,1139511872942645421),(968,107605761626497342771732500),(973,1148557009711120574),(977,13208413752811003355174),(978,1117012568181407864),(981,9335178535360402260172),(982,9076811514592278274246),(984,3383679),(985,4464580473187864035348),(991,981902380337037398),(993,572013784303312944),(996,262463237744553761985037221892),(1002,9187550532977523703905),(1005,1067480669532848326),(1006,30225949706249592599789572),(1012,12752224305),(1018,1121530463137751224),(1021,8523395679932774629508),(1022,8855473082259450224692),(1033,132506252443801),(1036,1148550411634393254),(1037,711649014467035166),(1047,1148555360644874430),(1049,1612358493171146853),(1051,1080990362527146085),(1052,544994935452770340),(1054,1148557009576632508),(1056,1139547607070425236),(1058,9335165022359006937269),(1060,463926291520061448),(1063,25994783133581884581265412),(1066,13134550211474074665013),(1070,32644834507279760959520804),(1073,8892344075504718643407),(1085,1148536114828820639),(1087,11400574283493642354724),(1088,1842008535035191302),(1089,140200082014383),(1090,981897982155882520),(1091,626473226745202335988230422548),(1092,3837377663882857152520),(1093,1098981675722277045),(1095,139102919237789),(1097,1116972980930379896),(1099,684616420914790424),(1100,1148538315999994054),(1101,32039596730626465721270276),(1106,1135006070667681844),(1114,8892371098751481725124),(1127,8855450585157538005104),(1137,9297848144166145523836),(1139,623987068583307903304901623932),(1148,3416421),(1150,9408812373322977894598),(1151,3383639),(1152,3383607),(1153,421971238626495623837598853285389619216388),(1155,140203706269907),(1156,1531292599292977172),(1157,1148539965267435730),(1158,134702322122872),(1159,1139546511787262172),(1161,14094442945646938538046),(1162,13208364209916567396422),(1163,119305065463832),(1164,1148557009576755388),(1165,139104060465309),(1166,616567892746951952956283404412),(1168,117658348077081),(1169,140204712886453),(1170,9150292209824074612856),(1171,1139547610493419735),(1172,1148541614803320991),(1173,136905574113496),(1174,9003020033042101878880),(1175,119307280056406),(1176,968365188880334983),(1177,131957436235919),(1178,1148555359906750654),(1179,3416405),(1180,1139547611432943800),(1181,130881457452319483045068838),(1183,1148557009576886460),(1185,136905372663992),(1187,977380085454536756),(1188,136905573982361),(1189,132506252443864),(1191,169328347742228),(1192,136905774579798),(1193,136905640345652),(1194,139104060145843),(1196,1860056472676524133),(1197,139104663568436),(1198,968383332164452484),(1199,1085491220154384599),(1200,139104999932085),(1202,1108020213004820678),(1203,3088693),(1205,1139548161053663293),(1206,257522057164172478927826354196),(1208,1148554810553540792),(1209,3416373),(1211,1139543210634739869),(1212,139653010104420),(1213,1535756613347213332),(1214,3025572302003441532948),(1215,119307280253014),(1216,31435797993681095894532116),(1217,3514709),(1219,1134990675491397656),(1220,24093073512),(1221,9224394458436411547802),(1222,131957301944485),(1223,1148554810553671896),(1224,1108004270019068111),(1225,3383655),(1227,119860593524836),(1228,1148554810553467064),(1230,9408961008054606168217),(1231,227056332455986),(1233,139100570386589),(1235,118759605084305),(1236,169328817643556),(1237,2531625),(1239,1387154318989631508),(1240,841829452885112229320869330948),(1242,132503500660909),(1243,12618144956902162448454),(1244,7969930300728494063748),(1245,170428463489062),(1246,1080947481976250392),(1247,11879637126),(1249,1121528813870317752),(1250,1080981566702493782),(1251,169328347742233),(1252,1148555905367113890),(1253,11678310534),(1255,12617900199),(1256,1080962875004821556),(1258,188022797295686),(1259,186923151155220),(1260,1697907640610619412),(1265,1387137825643986969),(1268,1121530463204991160),(1270,103915996545052),(1271,8892375597401964159112),(1272,31433842359558615108583432),(1273,972878686729740435),(1274,963849490866053129),(1275,1080981566836711510),(1277,8117553784115361456276),(1278,138549069316183),(1279,136904768757913),(1280,1121530463808970968),(1281,123159664394265),(1282,16712007833),(1283,1085498367650930864),(1288,7674638264415529607304),(1290,1121530463808970936),(1291,1080995314960629904),(1292,1121520016703291573),(1295,1148555360443572383),(1296,1130538760897487046),(1297,1387164214594281522),(1298,73752444818694071368491141),(1299,138554572218465),(1300,139103322177741),(1302,9408965512754818957487),(1304,1013428677844271263),(1305,1612345848116297798),(1306,1013428677374484637),(1307,1013430327178879133),(1310,130304745865389),(1312,75564874335441879278280861),(1313,140202833838287),(1314,126458199326803),(1315,631425892711165841506279620694),(1316,16643924073),(1318,9408911461862038323366),(1319,1148541614534877382),(1320,76775128442215457117569126),(1321,12617973823),(1322,16107118697),(1323,140200350449823),(1324,1148555360443285615),(1326,1148541614534877394),(1327,1261025489527668753),(1330,1135039057157390385),(1331,999917878961578119),(1332,1148557009375109293),(1334,1040455223679320279),(1336,1531292598286065693),(1337,136905372737720),(1338,9408979022452847386812),(1341,1148554810553598168),(1342,841831266974935051541877407748),(1343,99512312578073),(1345,8560329705974398500998),(1346,1148535565542146073),(1347,33853833920188962826453008),(1348,1148557008100319422),(1349,1148557009576493165),(1350,9408947495606859612358),(1351,136350046027801),(1353,136904701575352),(1354,1139544860908814523),(1356,140204712845471),(1357,1144031960680374358),(1358,1148536666665402575),(1359,9150589481488032718968),(1360,1148550411634622679),(1361,38085074311364760144543774),(1362,1121531563521933537),(1365,1130538761300148439),(1366,972895730905170079),(1367,123709555335327),(1368,1135043453593198689),(1369,9335174032859279843512),(1370,9408924972660920287408),(1372,972878686729740421),(1373,136905774579814),(1374,1008926177124515936),(1379,9335047910074916995096),(1380,1148550411634589886),(1383,1603340298196131876),(1385,1396143375564267558),(1388,1612345848116297735),(1391,4464580490780049965076),(1394,132503903371439),(1395,153933775577093),(1397,14020088505352483135548),(1403,77078245480486929828659406),(1404,77078097870495646589051078),(1407,7785255666367503343748),(1408,9076847541739962646665),(1412,140200350515359),(1415,85839452097665674579779604),(1416,1085497268139466928),(1417,13134590746619634556964),(1419,132506252460247),(1423,3088695),(1424,1535760461839351828),(1428,1121499673456427156),(1429,1148557009174192318),(1430,1148557009375518910),(1431,136904298971356),(1432,1531277204183556121),(1436,1121520017173348505),(1437,1040450275608510662),(1438,1148550411030347951),(1441,1148555360108077278),(1442,139104060407965),(1443,1148548761964372158),(1448,118207768854664),(1460,1148550410023714975),(1463,36875853429412795251048468),(1468,1121530463204991192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754591 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb940fc819d1205 0x13c38381d303a2 0x81c08e86f30d8e 0x9741f980fd0206) (w 0x98c3f18263036e 0x1f8a0e9c91700e6 0x30c081808d0232 0x245c0e980bb01aa)) (q (w 0x8a2094c5f10252 0xb640ee41d3845a 0x17242f3880503bb 0xa1a0fcc5df06fe) (w 0x1cdc39786f70102 0x67c4bd84028103 0x34c45f8455050b 0x28a40fc8a730f56))) (q (q (w 0x17242f387e51162 0x177c2f889170c02 0x260c39f41f984ba 0x9cc40186ed053b) (w 0x202150c2b105b2 0x9cc13a819d044e 0x20612e87370d16 0x9c189823f03a9)) (q (w 0x2044d88405003e 0x97410386c70542 0x89e3018804804f 0xc3431d82e11225) (w 0xd541dc822705b2 0x100c22a845708ba 0x1ec44c189b70e7e 0x9d437286ed11fe)))) (q (q (q (w 0x177c1f98027033e 0x40c07e848b04ba 0x1f9429a89e8804f 0x9c05d8134844f) (w 0xfcc09481f9044e 0x26f2013c0730bbe 0x1f4422a82d900e2 0x26dc39f84030666)) (q (w 0x1b9437688ff1306 0x4a63f287d707e6 0x9d4040819d1361 0x3f408181290eea) (w 0x245c12e807307e6 0x179c2ef85350bfa 0x17c401382930fca 0x1a2c3ba87e28103))) (q (q (w 0x2b1c03881628253 0x1cc1998389075e 0x22120fcc7e50fae 0x6240388451067e) (w 0x1f5c0b1815f0c76 0x35c48d42a185b2 0x2b1c19f851509c6 0x9c405981af0542)) (q (w 0x1bdc365868b11f2 0x7e420787410e76 0xb643f2825d033e 0xfcc3f180b38206) (w 0x14d42fe89170916 0x17c43f285e70bbe 0x25406180d50176 0x9c149808104da))))) (q (q (q (q (w 0x35404687e28103 0x5720fcc0c30206 0x74437681c71306 0xb941438275039e) (w 0x81c37986c70e0e 0x98c0db825d00e6 0xfcc08181f901fa 0x9e01382930102)) (q (w 0x2062f385350d59 0x1e043f184830165 0xfcc3f285810a6a 0x30c06a80bb0bca) (w 0x25416c8919158e 0x96a059c5df04da 0x13dc3b587610d96 0x57612e84e5033e))) (q (q (w 0x24fc2a680d50166 0x2543f185df05b2 0xb6448c40b384da 0x1cfc22a87d1038f) (w 0x28a42b141f98806 0x18dc18082d7014a 0x11543f089171232 0x4a439b840303f2)) (q (w 0x1f5c2ef85f107e6 0x221a094c5e50c32 0x1ccc3b38b130a9a 0x14dc0fc819f0fd6) (w 0x54c11389170fc6 0x17c41f981291332 0x2cc094c6190bbe 0xb72059c0270fe2)))) (q (q (q (w 0x167411741f98866 0x83423b8562840f 0x2474302863b0b42 0x204421982d91346) (w 0x188c0fc85c90bca 0x89e06982930bbe 0x221c195854d02b9 0x232c272819f1302)) (q (w 0x7e42e485e51576 0x2cc11385df07e6 0x240404c4027804e 0x19541e681b88167) (w 0x14dc4c641b98c32 0x1ac2ea87630c72 0xb4c08482791652 0x4262ef87d9051e))) (q (q (w 0x14dc113ca3d0ac5 0x18e44a383a90c0a 0x177c2f88b290c76 0x2abc40b425b8526) (w 0x219c0a581930202 0x14dc43b88710cce 0x96c16989470c0a 0xa4c0fc85c90b9e)) (q (w 0x177c2f880bb0212 0x14dc4de4109804e 0x17c449c85ff122e 0xb4c0e5828f0bbe) (w 0x188c44b87d9051e 0x1cbc4ac887084b7 0x251c30284030a6e 0x17c40e5886910d6)))))) (q (q (q (q (q (w 0x177c31d84550bce 0x9e614983f30b92 0xa4c13c81cb10ed 0x52c433427983f2) (w 0x24dc201845508c2 0x13943fe85030ede 0x6dc30288690a6e 0x1fe44358877128e)) (q (w 0x179c13c82d905a6 0x96c14981f90b92 0x177c2f883f30212 0x17940fc4109804e) (w 0x195411883108297 0x225a13cc17f04b7 0x188c08486430296 0x25ec39f4027804e))) (q (q (w 0x3e4013410981a6 0x52e0be8a5e804f 0x136a151c5351549 0x28a40868aaf0326) (w 0x1e42086c817085a 0x1cdc399868b0ece 0x7762ef81dc856f 0x24fc186820d02fd)) (q (w 0x1f9a106c2d91346 0x7e601381f901f2 0x24e215fc43105b9 0xa2432742cb885a) (w 0xa263b787b50a06 0xa3c03580bb0805 0x21b4169896108aa 0x122c14489370f16)))) (q (q (q (w 0x150429f854307e6 0x23342f288e50b92 0x1154597406b8bce 0xa2439784830806) (w 0x9743c580d3133e 0x150429f854307e6 0xa3c2ef80c08513 0xa2443682cd85a6)) (q (w 0x1ac45981dd100e 0x17942f388e5119a 0x9e01381f90b92 0x1ae19f85770a25) (w 0xa842958ac70fd6 0xd8a0eec51b0fc6 0x11602281f98662 0x1fac4e583e10012))) (q (q (w 0x2b1c23b82df139e 0x1f8c15081dd0a56 0x146c2ef85ff0526 0x17fc14987e505b2) (w 0x1f8a0eec51b0bbe 0x2540ee82898a42 0x17fc14987630176 0x1c20eec51b0bbe)) (q (w 0x100c16c833308aa 0x23fc4c187d1136e 0x1b9437681090fd6 0xfcc3ba819f0a56) (w 0x17fc149825d0fae 0x9c0ee851b0bbe 0x17fc14987e50fc6 0xa24013851b0bbe))))) (q (q (q (q (w 0x146c2ef85ff0526 0x1f620eec0f9004e 0xa86149828981f2 0x146c3b185df0bfe) (w 0xca0eec02703ba 0x2b1c3f287eb053e 0x1f8c48c85210a56 0x1fc4094809505b2)) (q (w 0x177c31188970fae 0x5fa094c0270a36 0x3e409442fb8aba 0x177c2ff829303ba) (w 0x4a6013851b0ec6 0x3e40eec5f1122d 0x146c2ef81290bfa 0x28143f24129804e))) (q (q (w 0x9c29085e70a36 0xa4c3f141298252 0x181421987e28617 0x4a4013830b0a36) (w 0x29cc438402781f2 0x15dc2d6412990ce 0x1e94043826f0617 0xc6642b861b0c3a)) (q (w 0x9bc287812b1315 0x1e94187833f0aee 0x18ec2ae846f031a 0x40441483190c72) (w 0x42440682d90312 0x67c12e885707e6 0x4ae000828d10e6 0x84418ec1011051)))) (q (q (q (w 0x43f6812b065b 0x21c2bb85a48257 0xcd623786330f4a 0xc3c19dca4104dd) (w 0x2d142ae818d0697 0x6240808829066a 0xfcc084880d05b2 0xa34439825d10ae)) (q (w 0x8d219ac5c70b82 0x1c7401187a50792 0x22e4409847108d6 0x4ac19ac5c3066a) (w 0x1fb41468873033e 0x4ae01385330002 0xf14004805f03f1 0x1e9419f850f046a))) (q (q (w 0x23a20fcc46f08ee 0xbe40dc43558cce 0x404414866711e2 0x203423784770f4a) (w 0x21cc0cf825d0212 0x41f987ed051a 0x5a4026435b804e 0x26ec08081af1052)) (q (w 0x85c10a816105c2 0xc9c1b083a10ac6 0x1b941a384051202 0x153413a8893056e) (w 0x44406f811301b2 0xd6c0b1863d0176 0xfcc084880d05b2 0x21cc0cf825d11a6))))))) (q (q (q (q (q (q (w 0x447487ed051a 0x234c095832d004e 0x446380270002 0xcec2d6404d804e) (w 0x15740438577031a 0x215c33388e90a66 0xb64080882911a6 0x203423b846f0f4a)) (q (w 0xfcc0cf825d0212 0x18e431d80d9804e 0xfcc084880d05b2 0x23c42e785c90b7e) (w 0x974469804d0bd6 0x1fb41468873033e 0x20a410880270002 0x231c01380010202))) (q (q (w 0xd52026c0270002 0x215c080882903ae 0x974084880d05b2 0x44601383f3033e) (w 0x44447882f90639 0x42440682d9061a 0x9c00083f304ba 0x21ca089c04d033e)) (q (w 0x442b8113043a 0xcb2026c04d004e 0x231c013804d0002 0x7e2026c0270002) (w 0x18ec06c85cf0bb2 0x62418c82d90c72 0x231c0cf8109101a 0x234c1f987ed04ba)))) (q (q (q (w 0x16fc19a40d9804e 0x234c463819f01b2 0x23a206cc0270fda 0x146c06c81139492) (w 0x231c0888027009a 0x366013832d004e 0x15d459682fb0b4d 0x23c40898111853e)) (q (w 0x215c026851b01b2 0x87206cc02711a6 0x21cc3f6828d10ae 0x1f8a06cc02701b2) (w 0x13406c81138a5a 0x5a6296870c8257 0x3f44dd82e90009 0x9cc0ff81c5033a))) (q (q (w 0x1cdc37b868b129e 0x11540b480d30806 0x93c1378229052e 0x2c42002c25d07e6) (w 0x2084457818d0aba 0x5a628d830f0a5a 0x204c2388aaf132d 0x20844578137085e)) (q (w 0x18742e382af0a5a 0x5a4182826f000a 0x2abc1c540058202 0x10bc409847108d6) (w 0x404002883f102a 0x364095866500e6 0x14b44574005809a 0x146c2d683eb026f))))) (q (q (q (q (w 0x204c31a8b1082d3 0x5a42bc81f5107e 0x146c00283070cca 0x1602680d90256) (w 0x92c095c1011041 0x210a0e2c2550a5a 0x71418941f98a5a 0x13406c81f9000a)) (q (w 0x15e43328168800b 0x1416481f504de 0x295406c804d03f2 0x13439480d9009a) (w 0x14b4465400581b2 0x146c0fc811102d3 0x160c59541c594aa 0x140e2872883ff))) (q (q (w 0x21a2002c0d9009a 0x85614681c58a5a 0x178c445826f0625 0x7e410a81c5043b) (w 0x1406c804d0226 0x44e06c804d14aa 0x13408982d30389 0x2302002c00501b2)) (q (w 0x9c46e80010a5a 0x30c0464005800a 0x6dc13181030e06 0x1fb414688730c8e) (w 0xcdc4d1404d91ba 0x2034069826281b3 0x21ca06cc04d01b2 0x13406c895b0182)))) (q (q (q (w 0x6cc137404d918e 0x4044148a570292 0x13e42c740d990ae 0x1bd447c86c90ee2) (w 0x9740cf84e50de6 0x20340c480d88227 0x40441482110212 0xa34439819f04ba)) (q (w 0x23c446387ed07e6 0x294c38340d9809a 0x72c13041098226 0x23c406c810910e6) (w 0x13642b88c7009a 0xfda06cc109118d 0x1b142a889930132 0xc3c11f873110ba))) (q (q (w 0x67c089870705c2 0xa3443983f309ca 0x23a43f688c7036e 0x26606c804d809a) (w 0x21cc4ad804d0181 0x1484463404d8132 0x1360138005009a 0x13404cc5270001)) (q (w 0xa74108404d800a 0x40413988290dda 0xac406983f304ba 0xb4c43982d9101a) (w 0x1404c8027009a 0x1cdc355814a800b 0x1361368294804f 0x12060c5330221)))))) (q (q (q (q (q (w 0x5fc0ff400581f2 0x22fa06cc1f505ae 0xc2a084c8c50a46 0x15740c0411187c2) (w 0x72e1288a108367 0x1c1a099c5770265 0x148402c41f98226 0x7fe290826280b3)) (q (w 0x102108c5e70545 0x66413840418d8e 0x8562ef883c8333 0xfe2114c42114d9) (w 0x17a45594251896a 0x1ae299806a84c3 0x4ca131c52110a9 0xc6c44d41338a66))) (q (q (w 0xa8e0fe86d6853b 0xc0a17dc3170fb9 0x14742fa43038a4e 0x5362ef814c8617) (w 0x1db20ddc1bb0441 0xbe404b42218a42 0x576290815c812f 0x44a18bc19f0b1d)) (q (w 0x177c10841138a42 0x18f430e81b28633 0xc5a0d4c1a90c76 0x264c364876709f2) (w 0x6ce37286eb04ba 0xc6e4c986c9062d 0x18da113c2270c71 0x129c0a3432d874a)))) (q (q (q (w 0xf941ef800c828f 0x1ac4df8110866b 0x12bc24043378a66 0x2419b800c8677) (w 0xd762b3851686b7 0x29ea068c28d01a1 0x2a540c043638bbe 0x211a1b3c5e303ee)) (q (w 0x29321b6c8430a3e 0x6440ca885f0aea 0x42641b810886df 0xdc62e885c30c75) (w 0xdce42985291085 0x24621bac4a50d4d 0x2b940d4437781b2 0xf0c05141a985b2))) (q (q (w 0xc4a042c08502e6 0x6020e9c30d03a6 0xae436a437f845a 0x28a444243898566) (w 0x74e16c81d28723 0xba617481b11375 0xe2405f80cf0d01 0xe6612e8a22872f)) (q (w 0x21da1cdc2930fe1 0x19fa1d8c8710cce 0x163442e43b3819e 0xede272819f0442) (w 0xee6474866711e1 0xee4332866f11d9 0x14e406783168773 0x1bd44b986c90ee2))))) (q (q (q (q (w 0x20e2067c25d0de6 0x5ca1ddc54d033e 0x20c042816d0986 0x78c0f382fe8107) (w 0xb5c0bf80a4810b 0x5fc2ae8356814b 0x14e20b9c5e5014a 0x1dac365868b0e06)) (q (w 0x14840cf815d00b2 0x288a0aec1b704ba 0x78e12e815d12d6 0x6dc0ae8593076d) (w 0x6542de884685ff 0x56e147815a876f 0x2da21dec4a51685 0xbdc5a343bf85f2))) (q (q (w 0x198c42f43c38b0a 0x2943d543cf90a6 0xf5630c85e51232 0xd9a0b8c4af02e1) (w 0x16cc32742db85b6 0x1b2c0db81ee86cf 0xbfe29582fe83df 0x7ba1ecc24f03e9)) (q (w 0x1fda1edc19f159e 0x4421f1c7d702f2 0x121c41841118a66 0xfde02a835087db) (w 0xfe61f083e70019 0xb6a1bac4af06e9 0x232a0f8c1f103da 0x10521fec8d702ba)))) (q (q (q (w 0x29ea200c4ab0842 0x171420a440d8846 0x1046017831e881f 0x1f2221ac9af0805) (w 0x1ba431744378362 0xaf4069846704e6 0x10ee162826e8873 0x77e4da81d703be)) (q (w 0x10f60698b2114e1 0x18f221fc46b09b5 0x2192221c55d05ae 0x144544451800a) (w 0x115e19e841488a7 0x115a22cc87f0a71 0x22d222bc4a90842 0x1a9c01f831f00da))) (q (q (w 0x10840098017001a 0x1176002883a88b7 0x118e454852d113d 0x26ea232c0050f7d) (w 0x17b43c04469963e 0x125e2ef8948892b 0x10fa24cc5bf121d 0x16fc207449b8946)) (q (w 0x28a433187a4881f 0x125c20e84250936 0x126c51480f10d4e 0x100224ec41d084a) (w 0x1b424e84018bda 0x4c00b838b0646 0x109424d8a29001a 0xbac4dd449d883a)))))))) (q (q (q (q (q (q (q (w 0x6dc40d8021019e 0x6425680d1132e 0x162c01a802308b6 0x1b420080f1093a) (w 0x3400b80130646 0x126c514841d0716 0x3cc40d4019884a 0x643af84ad006b)) (q (w 0x126c0368421082e 0x299c4dc40cf8842 0x33c16180130952 0x33e210849b00da) (w 0x126c067841d0715 0x172451040cf8842 0x12644b2863681a3 0x28a406740f181a2))) (q (q (w 0x126c00b800d0842 0x23ba067c41d0842 0x131a200c0050cc2 0x126620b841b0896) (w 0x127630f861908f1 0x32c087803b14f9 0x13061498872893f 0x962261c2d70319)) (q (w 0x6620f3c1e703da 0x176c20a41998576 0xc8c20a42598b9e 0x17447942bb8642) (w 0x6440ca8514898f 0x20ec2f78343099b 0x12ec25a802089a7 0x1042277c68509b3)))) (q (q (q (w 0xab4214835f0096 0x1172025c3430bde 0x14dc303426184c2 0x39e16880e68823) (w 0x2ce38a80b30d99 0x73a22ec339053a 0x1b2c0cd805903fa 0x1663cc88f90f42)) (q (w 0x1e5c0008ad908b9 0xf4056884e88bb 0x6ec11183030516 0xf636586f7036e) (w 0xaa2056c42509bd 0x13fc1b641bb88e6 0x264c0f788428447 0x88c2f987a10f2e))) (q (q (w 0x2740b64223909a 0x3ac08e830d02ae 0x543eb82930232 0x23a04ec26d0016) (w 0x440b6816f097a 0x55c186408f83d6 0x464075809d011e 0x88c42b82930856)) (q (w 0x1d6440a826d05c2 0x1f5c0058011002a 0x149c2f9408f8e0e 0x23c0898842813b) (w 0x3ae30387d6811f 0x214c0abc54f02b9 0x5407585370e4e 0x1442d80110016))))) (q (q (q (q (w 0x26442b8293011e 0x1d32047c7d7011e 0x1c9c0ae854f0822 0x17a4215893910b6) (w 0x2c00a81010eb2 0x1f5c149808f0022 0x23c1118892811f 0x23e00880150016)) (q (w 0x161c1c584470ca5 0x5be149841081d7 0x3aa111c66b10b5 0x2c5c20e84db073e) (w 0x88c41f84ab09be 0x19743a285ed0852 0x1d6427f81eb10b6 0x5400587d70132))) (q (q (w 0x178c1f640eb8022 0x217a0f5c83105a6 0x266442982238cbe 0x215c2f0843302de) (w 0xa340f5885b01d6 0x23e3eb808f1062 0x2b2075c66d10b5 0x19bc44940ad8956)) (q (w 0xa4c54988468553 0xce21f6c7d7011e 0x5ae426883502d6 0x10e28180430a01) (w 0x111e418828d03d5 0x4400a800b0551 0x23e4378867e8553 0x1d72278c1a312e6)))) (q (q (q (w 0x3e43ac82b51066 0xf8c16c814d10be 0x1a8c3b7805506a2 0x540f2858b09e2) (w 0xaa40ca80110016 0x324336885b020e 0xa3c0f5414d9086 0x216c0a6883103d7)) (q (w 0x7aa0a6c2a90cda 0xd4615481eb84da 0x1c9c1a8854f10b5 0x534008800b002a) (w 0x3e42698846829b 0x1bac36481d1036e 0x68c064825d0cfe 0x26ac0e8435180aa))) (q (q (w 0x1d7412e81b70cfe 0x68c02a83510a6a 0x5343bf80c90e4e 0xaa4008800b002a) (w 0x1b9418d86ea829b 0x14269431b84ba 0xc6c4e343518a6a 0xd443ae8843033e)) (q (w 0x2c00a81eb0efe 0x53415480eb0022 0x1f5c21983ec81d7 0x3ae15480eb029b) (w 0x54075852b0e4d 0x134a075c0110016 0xbfc3ae42a981f2 0x1dfc0a682a906a3)))))) (q (q (q (q (q (w 0x54008800b051e 0x53429a8350829b 0x44005828f0efe 0x55c42d414d802a) (w 0x181429a875d04c2 0x3ac41f842d029a 0xaa6008800b002a 0x20c42f089710445)) (q (w 0x534130885b0552 0x5439380eb107e 0x136a0a6c0110016 0x19a44494223873e) (w 0x2c00a8011029a 0xdcc000426190b6 0x54005814d1126 0x2154c58b0022))) (q (q (w 0xd43af43518a5e 0x1d6413080191532 0x44075883f0552 0x162c1e780150016) (w 0x54005814d1126 0x108c20a40eb8022 0x198c449414d8bd2 0xc84211841a84c3)) (q (w 0x13142f480eb0646 0x3ac1bd83870702 0xb64113426184c2 0x1d142c583d508f6) (w 0x3ac1bd838704c2 0xdce33687428553 0x106a154c4cb0552 0x7a42c382350bf6)))) (q (q (q (w 0xa3c13581ed05e6 0x162c2ee82a90bda 0xe041918321064a 0x9843a285ed01d6) (w 0x7b430c837283db 0xdca0f6c2610e8a 0x5320f6c1ed0bbe 0x7b455e426b8956)) (q (w 0xe04191832104d6 0x1d14075837b070e 0x19bc55e41ed84c2 0xdec1c383810956) (w 0x224c130874501d6 0x1d142f6841f03da 0x3ac191832104c2 0x7b407c87be83db))) (q (q (w 0x3ac1bd83870702 0x5743ae42618ebe 0x1c9c3bf854f0a6a 0xa4c4ce89ff0bc2) (w 0x1d143d28abd04c2 0x1d0c32f86690cda 0xe040f687bf000a 0x7b6075838706f6)) (q (w 0x23ba130c4331331 0x16c3ac42a9800a 0x340f6405b80c2 0xb0c00b80618d4e) (w 0x138425282c387ca 0xdce21684db0ad2 0x1cf21e7c2bd0879 0xf3420b43d5896e))))) (q (q (q (q (w 0x13944b643cb8796 0x31415e8276879b 0xf360cf83cc87c7 0x22d21f6c4a30e79) (w 0x14dc49344158686 0x157c0ec443d884e 0x11ee4c4891483b3 0x1b6036833d0019)) (q (w 0x4a2010c39f0041 0x4a6265858b0526 0x21c2262c65f10ed 0x1142094c1290cbe) (w 0x45a278c875092e 0x8ec04944f381be 0x140650b865489fb 0x12ac40b810110c9))) (q (q (w 0x13c409488770966 0x8e2278cb390253 0x20bc1e282398a6a 0x17944ce85c10ca6) (w 0x86c26284310c0a 0xa4c43a812910e2 0x64c20e84508253 0xa4c53984f10252)) (q (w 0x64e07987d88253 0x114454c8817092e 0x25240c944c590ea 0x13141d8419392a6) (w 0xec643a8451087a 0x219c43a81930219 0x43643a84510762 0xf0401041938cbe)))) (q (q (q (w 0x187c0a684df09b6 0x862558653120e 0x53650085c30b79 0x170419e834315ed) (w 0x1084255840d081e 0x3cc40b43b18bd2 0x1f642e08a1f081b 0x1032262c5e90252)) (q (w 0x15c1e944f185f2 0xd4c11880a30f82 0x9ac2c3833306b2 0x13c441785d308ae) (w 0x844438893310d6 0x21a42628a7b131e 0x8425581290fb2 0x1032010c4230bd2))) (q (q (w 0x21c41f582319462 0x4a43ec84230326 0x219409482888327 0x93c2c441938326) (w 0x15c181426b8b4a 0xf4e336810c86b3 0x17042f282f704b5 0x115e144886484b7)) (q (w 0xc34179826f13a1 0x115c09482c710ce 0x434418825b0382 0x81c4e8425b90e6) (w 0x434418831308af 0x21cc2f285ff0bca 0x13144b88866898b 0x25c443944c590e6))))))) (q (q (q (q (q (q (w 0x43422b83108a07 0xbdc43985e50bfe 0x219c41884c50382 0x219212dc25b0a06) (w 0x96e439825b0542 0x25a22bc0f910c9 0x296428b4097897e 0x1032262c99309e2)) (q (w 0x21cc2f2825b012e 0x281c26c440d9062 0x15d402e829f0a62 0x140e01088671062) (w 0xb1a283c427131d 0x181410385099106 0x10343ec84c10856 0x96c43985e51062))) (q (q (w 0x843368866881b 0x1034438825b0983 0x274212dc873021a 0x8443384271286) (w 0x432206c873021a 0x27ba260c8730982 0x2cc402787c1064e 0x1a84397810f0296)) (q (w 0x17042fc8869098a 0x1fe40bc80950a0e 0x103414987d904b6 0x21ac2f2802110ce) (w 0x21cc26088710a06 0xa22010c873084e 0x8443288730866 0x96c150894284b7)))) (q (q (q (w 0x96e010886510e6 0x4a43ec802108ad 0x21c41e9886710e6 0x432010c87304b6) (w 0x8443b88730cc2 0x96e13585ae8253 0x70416a85790341 0x840c988768343)) (q (w 0x86094886710e6 0x2a4a094c5c30569 0x7140004193885a 0x15fc27741c58042) (w 0x1172135c831053e 0xa26282848f007a 0x16447c899309f2 0x17cc3d087990f2e))) (q (q (w 0x21841c6886909ca 0x21ac29381b710da 0x714432887704d6 0xccc57c40598042) (w 0x17b428b871f0ace 0x1e5c4c98869036e 0x9ac43585270be6 0x71443284d90042)) (q (w 0x219443b842900b2 0x13c41884059838a 0x1643ec8877052a 0x1f02150c0210be2) (w 0xa8411f825706b2 0x21ac04e87a10d96 0x9ac01080590fb2 0x1660e2886510ee))))) (q (q (q (q (w 0x13f205cc2690171 0x16443841c587a2 0x9ae1c1847884d3 0xf04150c90711f9) (w 0x1b420b42d5878a 0xf0602f836086b3 0xcb21e8c4ab0eb5 0x17142098361074e)) (q (w 0xf4e0328afe865b 0x1f6421083e50461 0x8c606784510032 0x19bc433440d88a2) (w 0x188c0868873081a 0x104e1bc85a2881b 0x219a134c40d04d1 0x9a2118c4510462))) (q (q (w 0x188c08688730cca 0x12ec24a42318462 0x19442d542698af6 0x9162f68244881b) (w 0x2bda1a6c34d1675 0x82c1bf44518c3e 0xfec580420b854a 0x3143ff42a58bd2)) (q (w 0x115e432837f8fbe 0x1014201839505f5 0xe560f6874c85f7 0xe52202c0eb10a5) (w 0x1f7a06ec0dd01ca 0xcfc02240e5800a 0xcdc299835b00d6 0x23c5508846808b)))) (q (q (q (w 0x3cc0758853032a 0xdba035c2f9102a 0x65607588530a66 0x428d836f06d9) (w 0x214c321806b1076 0x1012035c17f01d6 0x177c22940eb876e 0xd6e1478a18866f)) (q (w 0x21021b7c4a5087d 0xfec20d41eb83d6 0x10562108414876f 0x56a16ac4bb05a9) (w 0x11d40e9415b8bbe 0xa8625d82a083a7 0x116a18bc25d062d 0x644025443f8716))) (q (q (w 0x64629083cc8097 0xf6a038c4cd00e1 0x14840f743cd8a42 0xcb62e9832c83df) (w 0x21d21edca550001 0xef222dc7ef019a 0x111440943bd8c3e 0xcc442445d8046)) (q (w 0x1ca400040338fe2 0x125629688c888f3 0x5a4260c29f1569 0x13161f581950a36) (w 0x14262865d0929 0x11e623c83db0002 0x28c425683350ff5 0x227a262c2290842)))))) (q (q (q (q (q (w 0x2b4c0e744cd800a 0x13be15e85cc89b3 0x25b2278c0e302e9 0x74418d801f003a) (w 0x9740db86471352 0x28c200ec19f09ca 0x2342111c4ad0446 0x180227ec8c503f2)) (q (w 0x4344a985038522 0x141614987ee821b 0x1eb428283530c09 0x86c1cf82d50006) (w 0x108c25585e509b6 0xb5426f43538fde 0x11b4239800305ab 0x11fc255842309b6))) (q (q (w 0x190c2f482ee8a0b 0x136c282861f06a6 0x137a177c4ab0846 0x12ac17784db073e) (w 0x166c11c42ef8846 0x194c302821b078a 0x10c44cc85c10cae 0x22aa11cc2930bca)) (q (w 0x8e2177c2ef0202 0x8e6177882b0966 0xbbe21882930629 0x64c46481ff11a9) (w 0x21d4069823911e6 0x12c40018473101e 0xbbc270821b094e 0x36c10740038862)))) (q (q (q (w 0x17c2f8890d0e86 0x17c448685cf144a 0x10c4001826d021a 0xe1498431023a) (w 0x22aa086c4310239 0x17c3a18101054a 0xc415810d00ca 0x752001c4310c0a)) (q (w 0xa4c001410d94ca 0x64e03284f28007 0x7561af83a50ea1 0x25cc29c80c9062d) (w 0x1bd43b886c90de6 0xfb40188a308193 0x3cc455882b0bd2 0xc3f7842d01f2))) (q (q (w 0xc60db82208007 0x83e001847911dd 0x86e47784950001 0x86c0b780f90fdd) (w 0x14ac464422191d6 0x199c45d42218442 0xbe44fe4239841e 0x9c41588293061a)) (q (w 0x97410d87410d16 0x23cc33b80f90fde 0xac41498b08854b 0x13c44442ef91e6) (w 0xa4c2848115047e 0x203c479885b05de 0x43218ac0bb01a6 0xd94364804f00ce))))) (q (q (q (q (w 0xc9c37585350866 0x97418a897d04ea 0xccc4fe88c90b16 0x1fbc33b82a513aa) (w 0x235411083f301f2 0xbbc3f740678436 0x97410d89c71446 0x83c45d848d1056)) (q (w 0x43603388c9033e 0x22044be832b0151 0x104377825d07e6 0x43437689731306) (w 0x122424288c9033e 0x2254470823900ce 0x88410788bb07e6 0x23418a404190ea))) (q (q (w 0x19e3f788e101aa 0x9d4046c32b0635 0x3e44fe806712fa 0x40c110821b01fa) (w 0xbea033c3f304ba 0x260c07e81d1003e 0x9d437586ed0d92 0x97408181b712fa)) (q (w 0x4d410d40a987e6 0x19c05480bb08b6 0x19dc43a80410442 0x19dc43a404190ea) (w 0x3f608988c880cf 0x40e158829303ad 0xa4c08a410d90b6 0x1bac36481d1009e)))) (q (q (q (w 0x43605d810d1352 0x744054801f062d 0x1b9437589930d92 0x1fbc086897d04ea) (w 0x88410d80f913fa 0x9740db804111d6 0x7e03383f310ea 0x22ec241848b098d)) (q (w 0x202033c21b041e 0x275419985150b86 0x1b9447f80f90fde 0x14c42f3825d04ea) (w 0x20646a80670436 0x14542e182931429 0x179c47f89d50666 0x19e033821b0a62))) (q (q (w 0x19c372810304e1 0x97410d885b13fa 0x6bc040845b035e 0xd92033c87511aa) (w 0x1b240e8804f0866 0x20419386eb05be 0x27f4086897d04ea 0x86c298822100ce)) (q (w 0x3e43f7825d07e6 0x104475801f11aa 0x19dc10788bb10ea 0x194471401f90ea) (w 0x106343811b04ce 0x10cc14880e311cd 0x17c448684330082 0x86c07c87ef0522))))))))) (q (q (q (q (q (q (q (q (w 0x12e432b401f803e 0xe5c4a740418c3e 0x170431840679352 0x2a621482fc8103) (w 0x113c05489f30e85 0x7c4558429051a 0x85c1d685648207 0x44e2f88020821b)) (q (w 0x8208ac23110e9 0x9aa010c1150cd2 0x84438411586f2 0x21cc11888a48043) (w 0x114202cc0590226 0x16401041138706 0x1661c5806c8043 0x27c05183a300f1))) (q (q (w 0x6d4167820b046e 0x95c4fb88ac80f3 0x1e41468313044a 0x38c41d80db00b6) (w 0x229a04fc0e1113a 0x40c45682570cbe 0x27c166899d0626 0x1784146883b00f2)) (q (w 0x36c02d80e301c2 0x16e146883b0406 0xc4203cc2d30619 0x87204fc30d0876) (w 0x28e14682d31076 0x6c437b86cb09b1 0x4d6146827a8237 0x6c61b7833b08c9)))) (q (q (q (w 0x165438a838f0db1 0xc3c2b3823f0086 0x10e43c88a30cb2 0x6e402185bf1515) (w 0x100c2db83f5150a 0x24dc4c987890812 0x17cc3cc87970f3a 0x22843ff8523018e)) (q (w 0x5c422a847503ea 0xebc52184af0786 0x16fc11e40439076 0x13fc29181130f66) (w 0x24820b8c46b094a 0x5c445085eb143e 0x248c010825d019a 0x1f7c02187bf08d6))) (q (q (w 0x186445381b1085e 0x1f7c25989208087 0x11c41f28a4709ba 0x10e44e804306f2) (w 0x22b20b8c0d30271 0x19a433188ab0086 0x2282021c8a70cde 0x6c641d80c18182)) (q (w 0x1c7c28b803d0ae1 0x23e44c984f9091e 0x2743d087990f2e 0x227c2728879036e) (w 0x149c0d886430b16 0x19cc3db87130362 0x132c32180430b16 0x4d4010403d8c46))))) (q (q (q (q (w 0x80e41d85ca8363 0x8409a80f30fbd 0x23e44c9883b079a 0x2743d087990f2e) (w 0x207410188a1113e 0x10c1f484dd0966 0x48e25781228407 0x48c3df84a5054d)) (q (w 0x4e2091c0430406 0xa52101c0d3057a 0xbcc13782c7125e 0x15ec1e184df0cb2) (w 0x11cc23687bf095e 0x82e26585f11076 0x82c3ff80d315bd 0x1a3413683eb08aa))) (q (q (w 0x17c4021812308c6 0x228c0db82888417 0x1e5c4c987a110f2 0xef42e5847e841f) (w 0x16dc3b2820f1142 0x1ffc06384030b66 0x115449b80cb1076 0x22ac0ac87990e6a)) (q (w 0x1efc1df8920841f 0x1f7c107847308da 0x118c1058021026a 0x17c441d889f0246) (w 0xc3a01ec03d0086 0x27d41814123950a 0x8209ac23f04ae 0x7e406041b5836a)))) (q (q (q (w 0xa0c010889f08c6 0x3062f8883b05c2 0x1f7a105c4690be5 0x227a107c0a314fe) (w 0x1e5c47c8993079a 0x842f987a10f32 0x2cb44508527041e 0x227433588ab0182)) (q (w 0x1ffa01ec043007a 0x204c3ef40c181a6 0x14e4060847513c6 0x1a340ac87a10d16) (w 0x2482060c25d113e 0x1f7c41d82db05ea 0x139456c420f8146 0x44406388a114fa))) (q (q (w 0x32c23287ff075e 0x1154235847508e2 0xb4c451830f041e 0x1192063c0a30fbe) (w 0x22842358471008a 0x31c137813503e2 0x1b2c49b899307d6 0x5643d087990f2e)) (q (w 0x1f7c41d889f08c6 0x30401085f10146 0x199432e889d1156 0xf6021803d115a) (w 0x1e5c47c89930799 0x10e2f987a10f32 0x23b2022c2d30041 0x72060c2930822)))))) (q (q (q (q (q (w 0x31e3e1823f0316 0x13f417089a70a01 0x178428d85350042 0x17944cc86050b82) (w 0x32e0b784330526 0x14d446280c711a1 0x5bc14986050a36 0x30621980cb0182)) (q (w 0x32e49c82d31089 0x446149843305f9 0x2ae408889f30729 0xa4c21980c10042) (w 0x198445b40c182de 0x2274080881e8223 0x56600f88aa826b 0x4d609a818b8cc2))) (q (q (w 0x20b20f8c2d30439 0x9ec09a88ad0202 0x7c44da809f031a 0x250c2168427051e) (w 0x39c03e409f851e 0x27c00a800b090e 0x1faa03ec5e1051e 0x109c453809f81f2)) (q (w 0x4d607c88a681cf 0x23b4475811106b6 0xa3c07389990196 0x1f43f580210bc2) (w 0x1a9a03ec0c10042 0x30404f40e788da 0xdd424086a6813f 0xf9408986a6841f)))) (q (q (q (w 0x12ac1d884df0a6a 0x86e2f4841d085a 0x86c47681ff1189 0x170c11a421b818a) (w 0x2d4108821d8686 0x8862f4842d0a6a 0x136c27084a3119d 0x11cc0734225883a)) (q (w 0x2344112821b1016 0x27c453841d0442 0x3043f5807d085a 0x39e25a8112813f) (w 0x97429c808d0321 0x12fc555814e811b 0x6462f480f3104e 0xba410dc057150d))) (q (q (w 0x32414c820503a2 0x57400e86470f86 0x644476825d036e 0x6460cf88d90a42) (w 0x14d405a821d1255 0x17a4462819111a2 0xfcc22f82848323 0x1446288eb019a)) (q (w 0x1fac0c888a704ba 0x64421381348323 0x100a09ac8b70fd6 0x27c09a419188be) (w 0x20b204fc07d0182 0x140ac40f581ea 0x63449080f50cc2 0xbe411940f582fe))))) (q (q (q (q (w 0x5fe07c8920826b 0x3d416b818b026a 0x250c21383110626 0x4d6178817e81eb) (w 0x29140c5c08d113d 0x1bb44c184031212 0x4e622f80cd0272 0x4e2013c0271211)) (q (w 0x9c2484139837a 0x19840668139115a 0xc3415882c902b2 0x109c07a826f026a) (w 0x3e441d40279286 0x9e4a18427004e 0x22b207ac68d138d 0x18bc33082b10246))) (q (q (w 0x95c1f785af0a9a 0x52c20187c50b66 0x1a2c35489830f5e 0x117c07c80f50dda) (w 0xd5a091c0cd0a6e 0x5cc052879b07ae 0x4d641d88ad12a2 0x52c40e822b0f89)) (q (w 0x271c37686a901e6 0x1441d80cd0d1a 0x13c04187c48273 0x3cc087814b103a) (w 0x1ffc37681790d52 0xc040fa82d904e6 0x190c09c82b1060e 0x1412e883b026a)))) (q (q (q (w 0x132c066812302b2 0x1f404f80270a6e 0xba414c821a8107 0x740e8853d03fa) (w 0x5743e186470192 0x6dc12e819f0a42 0x171c2e0834a8247 0x4e609184a0826b)) (q (w 0x232c0b9c0cd0119 0x86e11f803083fb 0x86c10ec0f31041 0xf9c0b989968437) (w 0x12fc2b3821b0b5e 0x170432b81e9096a 0x14dc2fe85c5153a 0x242a10dc4270bd2))) (q (q (w 0x86c18285a70ca2 0x17a429b85fd0b8a 0x142c410421b884e 0x86c2a6815d01e6) (w 0x171421e813903fa 0x17a429b84270bfa 0x295c46b4027804e 0x28433082b1038a)) (q (w 0x153408683450c5e 0xfbc2d685af0fb6 0x6443e385b304ae 0x1aa44c187af0296) (w 0x117c29c86ed0d16 0x22fc46a80cd04ba 0x170c15a843d004e 0x17a429b84270bfa))))))) (q (q (q (q (q (q (w 0x28625f814e804f 0x27c03e80270105 0x20e18381a0804f 0x4e62fe85e91141) (w 0x64606080270fc5 0x1e2c06a876f062d 0x139404686470c16 0x1f941cd83f302b2)) (q (w 0x179c2f287df01ca 0x15842fe41a18bd2 0xac43f48030838b 0xc6c0f48a230ace) (w 0x2340fc80d505c2 0x1fc40a687e50a42 0x6842fe85c1038a 0xc629b894304ba))) (q (q (w 0x2a8c314811b0e45 0x35418d81011446 0x57404681f90aaa 0xfcc0cf84e50a42) (w 0x4340b041a184ba 0xcc2d38445089a 0xa7c0de805d0106 0x6843f285750b96)) (q (w 0x1f5c12e83cf0fa2 0x1fc41f985370fce 0x1f7c07281590cc2 0x9c0c88031084e) (w 0x9e04f807d0182 0x8fc5b784eb1111 0x2542d782bd0872 0x11cc1d4804f0fa2)))) (q (q (q (w 0xf240c288850112 0x1384222826d03aa 0x182c3f1825d07d6 0x14dc07283f30006) (w 0x96a018c7df0402 0x107411088850752 0x111429b86430062 0xc610083eb09c2)) (q (w 0x1f9400181a10fc5 0x12ac26083630fbe 0x80429b80310fe2 0x1f843f3891707d6) (w 0x222018c5f10fae 0xfac0c2834f008e 0xcc0a682328067 0xfac27081d50402))) (q (q (w 0x7f446b40338a6e 0x75401983430956 0x14dc1f5820109c2 0x22c404688ae8067) (w 0xcc45e814d019a 0x11e2138a028067 0x9c0188033085a 0xce060807d013e)) (q (w 0x1acc0bb8b0f055d 0x1bb43e285c10b8e 0x95c183826f1402 0x96c15e84ef060a) (w 0xc3ff84570b5e 0xde451484730752 0x1154539853704da 0x20ec21683eb09c2))))) (q (q (q (q (w 0x1efc557892080bb 0x97432180f900ba 0x10b41f584e1088a 0xea402c405d8402) (w 0x107411081d504b6 0x804270844500ba 0x14dc321842d07d6 0x48c15a88b080b3)) (q (w 0x17a42fe88af0b86 0x1640238a030a6e 0x1f404f80270062 0x2352013c0330182) (w 0x24aa018c8c902e6 0x109c15a80338b86 0x3cc43d8826808f 0x16607c88a7080a))) (q (q (w 0x16447681231189 0x2344083826d052a 0x107404586a680b3 0x16202ec4210936) (w 0x3cc4134059804e 0x144538a9900fb 0x20e01388e9144e 0x2261a18421149d)) (q (w 0x224045c479114d 0x9c4748083116e 0x1974475408380b2 0x8a4254843f1452) (w 0x23b427f8479114e 0x256210808a8113 0x229c04fc343082d 0x22604a808908f2)))) (q (q (q (w 0x23b40448665116d 0x9c47480590106 0x9c51388e880b3 0xd0c1e083948107) (w 0xe52044c429055a 0x4360c9811700be 0x1a9c03683cb0541 0x12d439e4123880a)) (q (w 0x42427e414d8bda 0x14453834305c2 0x5de01388e90106 0x2344462810908f5) (w 0xd0c0bb879b0ace 0x229c1dc85ed0666 0x9c4748083000a 0xe7c1d080f08213))) (q (q (w 0x3c4196841681e3 0x42420d83b707a6 0x10a4202814d0246 0x1641dc85ed0fd6) (w 0x9c0418005114e 0x3c634581708107 0x17b41f280e70d4d 0xcf414d88b7015a)) (q (w 0x42645b80190686 0x424091c3db114d 0x6444c829a8213 0x1fac2178479114e) (w 0x2b41f2820e82ef 0x11e445380190536 0x1fac0848177085e 0x23a402c8083116e)))))) (q (q (q (q (q (w 0x2a41ca4059804e 0x48c041cab913e6 0x2b6010828d085e 0x426013847911d1) (w 0x1720bbc0f30fd5 0x297414d405d85a6 0x11fa0c2c05d07f6 0x24a411184c501ce)) (q (w 0x101432e88ed0bda 0xb41b040e791d6 0x9641ef828100fe 0x101403686a7081e) (w 0x11b44fd406d872a 0xb4406e81bb00da 0x61402e84ad01ce 0x8408488a700fa))) (q (q (w 0x23a402c80ad0fd6 0x5dc413405d804e 0x17404580ad01d2 0x25401388e900b2) (w 0x23a202ec02711d2 0x20a036c0270246 0x1faa03ec28d0852 0x164010807d14fe)) (q (w 0x1b4205805d116e 0x1ac4e482ae80b3 0xd0c017405d8302 0x9540ec406d8a66) (w 0x137c22284e080ff 0x22e23c88ac8107 0x134a04ac4a312bd 0x72c0fa40ad8a66)))) (q (q (q (w 0x39e08187ee81bb 0xf2074c1a709e1 0x144504109800a 0x5de002889c8247) (w 0x1fd20c2c0031175 0x1b9c29c41298252 0x17c4213892c8323 0x13820d3c8bb0bbe)) (q (w 0x144a098c0830262 0x1fc20ddc5770692 0x1620dec8ad01f2 0x7c1cd89c30cda) (w 0x140de8433020e 0x144445e41c5915a 0x11e02381bd038a 0x6f63ef89ff1139))) (q (q (w 0x1f82094c2930251 0x2a4a0e2c1290442 0x1f8414981cb83ba 0x76632f804683ab) (w 0xf94442846d06e6 0x162c1e787d10262 0x8d419f825d07e6 0x170c2f38535016a)) (q (w 0xa3c3ef80210422 0x7540e281cb0526 0x4c62f88917004e 0x71615f849702ed) (w 0x6140e283190fc1 0x140a098c5e70262 0x19b401341c58bc2 0x25fa0eac1310397))))) (q (q (q (q (w 0x17c40ac82dd000a 0x4a60ea81290bce 0x145bc84270fbd 0x75609485350bbe) (w 0x9c0ea866d0fdd 0xba094c1310252 0x4c030402f866a 0x12ec3c04061802e)) (q (w 0x1ce401041318b02 0x776213815883ab 0x138c3b380d7127d 0x54c3ea86eb0602) (w 0x1a3429a85390a56 0x142ef825d113e 0x109c2f3879b03aa 0x4a40ea8047019a))) (q (q (w 0x11140a7892081af 0xddc06c821500c2 0x177c06b8581084e 0x13fc0758129000a) (w 0x9c2c580470c32 0x14216889c808f 0x35c21181a681af 0x11e31184ff008e)) (q (w 0x9a075c58b004d 0x109c06b814f8cce 0x11dc0304047808e 0x11c495406188de) (w 0x2d411a40478bbe 0x280a05ac5350bce 0xd0c0ac80d78396 0xcc0238129016a)))) (q (q (q (w 0x11c0ec80028067 0x5fa05ac033004e 0x24ac2e080b5143e 0x4a42f380330442) (w 0x10b406b81288067 0x11c01981dd084e 0x12ac16a83d08067 0x177c0028138808f)) (q (w 0x44a05ac03311aa 0xa3c13d40d78bda 0x4e614780208253 0xcc2f284a50225) (w 0xcac0d1896c8227 0x5fe299877282a7 0x68e18883d90619 0x218a0d3c33d0891))) (q (q (w 0xaac32a41cb8952 0x38401041d58afa 0x766133802081c3 0x820eec28d0041) (w 0x9f401041e984fe 0x806162802083fb 0x82107c2cf0041 0x36c01042118502)) (q (w 0x38e071802081b7 0x8210dc5e10041 0x99401042218bc6 0x6b613681ac8447) (w 0x196a112c90d0041 0x26d4010422b84da 0xae01580208463 0x82119c78f0041)))))))) (q (q (q (q (q (q (w 0x29a401041f783ee 0x8de4918020846b 0x8211cc9ed0041 0xa0c010423d94fe) (w 0x7ae0f5802084b3 0x8212dc6490041 0x223c010413d827a 0x99e4f9802084cb)) (q (w 0x82135c44f0041 0x48401042138426 0x1de13680768243 0x82136c2cd0041) (w 0x77c010415b82b6 0x5d60ba802083bf 0x82138c35b0041 0x20401041038206))) (q (q (w 0x1f603e80208103 0x82073c0e70041 0x28c01041f183e2 0x16e02d80208147) (w 0x8203cc0790041 0x32c01040e981d2 0x7160e280208197 0x22a2010c1290041)) (q (w 0xb9c36a4129807a 0x1a0434f810505c6 0xba41c24007800e 0x9ce07a8138820b) (w 0x74412380550209 0x13a42ee4055839e 0x8ec0b6822b016e 0x85416c81f50592)))) (q (q (q (w 0x6e43cd80410f7e 0x20ec0798a85103a 0x17c419b80330272 0x106456861912a2) (w 0x4e412e80c9113d 0x15205bc0331142 0x1bac36480270a4a 0x3bc07b828704e6)) (q (w 0x10405b89bb05ca 0x6dc09c88791146 0x227a020c0331142 0x10445580270616) (w 0x228409c86eb0ece 0x271c09c40418066 0x10609c868d0082 0x156013865f12a1))) (q (q (w 0x22ac0e9837f0315 0x2284083883b00aa 0x1562df80410066 0x11a05bc0410595) (w 0xf7c16140478842 0x32411480d68193 0x35e25584df162e 0x51451b81a509c1)) (q (w 0x222077c41d0842 0x18f2044c3430ed2 0x41642b88ef01b2 0x28c20a2c3391465) (w 0x1e5a0b6c42107d6 0xe620d2c7a11276 0x12d432941cf92ce 0x7a10ac5ed0c3e))))) (q (q (q (q (w 0x173c0f4401f800a 0x6dc0d241e98b7e 0xb8404d80aa834b 0x26e3cb81a51326) (w 0x6964b989370869 0x1a6034867b0d29 0x260c3d78aeb0805 0x15a2115c6ed0d16)) (q (w 0x8ee1bc838308fe 0x1df2123c05f16a1 0x9ce2ab82c10e02 0x10602082930fbd) (w 0x68e0d184c303ad 0x9b4455865f004d 0x227c01988a1018e 0x132c0de851b0082))) (q (q (w 0x492063c8a9020e 0x2342aa82e305ce 0x20740ae81f901fe 0x7142e088ab143e) (w 0x22b44a8899909ce 0x1040de851b018e 0x41c43c88a3113e 0x10c426580331142)) (q (w 0x9418b40c79152 0x9612e853904c6 0x8cc11681e70301 0x28c022805b0626) (w 0x10441d81eb00f2 0x2714455405b9152 0x1e6063889d00b6 0x84051c6611159)))) (q (q (q (w 0x31c44e883b00f2 0x16e454805b1156 0x228402d80d30315 0x22aa03cc8a90066) (w 0x28e4d185090146 0x28a092c0271151 0x104063889d1076 0x28e45480790ffe)) (q (w 0xcc45087c3113d 0x28e051823f1152 0x22aa0c5c3370419 0x28c456818b0cda) (w 0x104063889d1076 0x49403c87ff1152 0x1e601e805b80b6 0x22f2051c0270251))) (q (q (w 0x23ca092c8bb0cba 0x49609286650cd6 0x253a0c5c66d0551 0x31a0dec5f312ce) (w 0x31e07280050212 0x108424d841d0721 0x2922063c0c70032 0x2d628d8525016a)) (q (w 0x33e06784211451 0x15405b40e58212 0x39422980c7000a 0x114c216815b019e) (w 0x68a02ac0cf01ca 0x13418940b7809a 0x33e330801e818f 0x48a072c4610fa1)))))) (q (q (q (q (q (w 0x133429084630066 0x1d5429d82a282b7 0x924120893711f2 0x1a8c2dc85bb04be) (w 0x3340a5819113e2 0x5f402b823d033e 0x15e31184cd02b6 0x28a0adc31b1351)) (q (w 0x187411340a38b16 0x11dc02b87c5049a 0x28c2f8805b0fbe 0x177c0e9889d05b2) (w 0x2a6a02bc0411076 0x74c44e80571232 0x229c2ef883b05b2 0x227a020c0410146))) (q (q (w 0x1bb435483f70636 0x1f7c01988a101ea 0x5e411e85f100b6 0x1f7c02087ff113a) (w 0x10602a85f100b6 0x22da02bc1a50f31 0x96c45c40a38cd2 0xd820bec65d01eb)) (q (w 0x77408f419187f2 0x9e445e41a381c6 0x83c0da810302fa 0xac04081e9008a) (w 0x2c0ee81a3005a 0x6c4051402b81c6 0x1e4497802a8103 0xac212826a8057)))) (q (q (q (w 0x23c3ae402b80f2 0x12ac0d8806b1592 0x8c41388893020e 0x10940ee8267072a) (w 0x5f632e87448147 0x99c08188930146 0x7741388019084a 0x88402281fc8147)) (q (w 0x197404088bc8347 0x7640d18103107e 0x28c0ee877901b6 0x28c07a80790056) (w 0x69a015c0790056 0x197445c40818662 0x3d633188b68147 0x68e0228a75046d))) (q (q (w 0x69e1d383a106c1 0x2a20d1c2210345 0xae03c802b03ba 0x211a054c65f11d1) (w 0x19ac01541c5811e 0x3a610780e883a7 0x111c0ee81f100f9 0x1f603c81d30206)) (q (w 0x74e30c81a3044d 0x7741dc885703e1 0x23c401586610206 0x104c04041d780fa) (w 0x96c0eb40818932 0x19b447441d780f2 0x19b40d888e883b3 0xac022810310ae))))) (q (q (q (q (w 0x1f403c81d704b6 0x7a642b81b083cf 0x8940e941eb84b6 0x23a433681dd0206) (w 0x75c0f381eb04b6 0xae03c802b00fa 0x203cc2070819 0x203ec7270a5a)) (q (w 0x62c45c41d3826e 0x5d40c7812083af 0x79e00f802a8243 0x22f2088c11111d9) (w 0x4440f5c65f0cda 0xc22088c1e70242 0xb410481ab010a 0x4840ba81dd023e))) (q (q (w 0xc4a016c111085e 0x2160ba81dd0412 0x77404280e90495 0xb60168175031e) (w 0x5bc33080a31179 0x23c2042c121005a 0xb40b78085024a 0xac00f86230242)) (q (w 0x10bc1358208805b 0x7740ba802d0626 0x21611d84c8805b 0x28e21781dd0231) (w 0x982074c66d11a1 0x75a088c1dd0436 0x75a08cc02b0a5e 0x44402c81190002)))) (q (q (q (w 0x4440f441198056 0x60c0da411f8232 0x486107851b008a 0x4820b7c1950389) (w 0x47c000816f04de 0x80401581070232 0x46632180a3005a 0x28c08c865f1179)) (q (w 0x19b401680450206 0x47e01680450206 0x19ac090c02711e1 0x9c45c416f917a) (w 0x5bc330865d02eb 0x28c01680450206 0x23c2016c11f0232 0x117404240a38cc2))) (q (q (w 0x11e401540858046 0x2674058831c8233 0xac2c5811903ba 0x86c50f831c823f) (w 0x46408f85bf0b82 0x132c08389170056 0xbf40f6411f8232 0x23c421880e301b6)) (w 0x7740168119023e 0x23f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8121024599),(1,138555177050236),(2,2072663),(3,2150148363623434661911939023683588),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,139103322169497),(14,4685941425715099959349),(15,1015895),(16,1148554810351697972),(17,132506252460185),(18,108211996324561212201017397),(19,2039920),(20,8117540273316345094277),(21,10268360756),(22,10268868660),(23,8560302679978654875781),(24,1135033558256492569),(25,2040039),(26,711649014467035161),(27,1044953874094530696),(28,1135043453593067613),(30,14362288214),(31,1035947774888738918),(32,139104932773974),(33,544992736429514805),(34,16980090932),(35,9408979020254428274903),(36,14647975838707079176217),(37,70126220901799928511389849),(38,136351858229301),(42,2072801),(43,1697907641080520724),(44,1966192),(45,117658012811350),(46,631406246116890438914400272505),(48,1139542661952815261),(49,8892371093803612373128),(51,762603103169222970812085280774),(52,188186834870795995242748231684),(53,140200551743609),(54,8892371093803612373125),(55,3088743),(56,5132058769976568396451934513971388),(57,67),(59,1008889885857587221),(60,5172623588276992909647320815493282),(62,657599221734514775),(63,132506722082989),(64,345767763096355802807303098725837868949636),(65,123709756735696),(66,5152356033953406758850905920209049),(67,1117025213370474616),(68,72544072545535535267479705),(69,1144038014772559993),(70,56631627259924),(71,10939588632),(74,1085491220020158679),(75,77078097884002593556127901),(76,8121016407),(77,13909993571534752243782),(78,25233924199),(79,127008492945623),(80,1148555360644817055),(81,1144050653183541345),(82,9408979023553701060770),(84,1117024657507065976),(85,1612349146718330950),(86,132506654629974),(87,186923150942227),(88,77078171666480789948981368),(89,1022637306046628744474680197158),(90,118755578224745),(91,76473708761142436547461173),(92,945858736420978835),(94,1148550411231420569),(96,16711360624),(99,1116996073493299253),(100,131956496613585),(101,9335174029560140726324),(103,8523620439),(104,138003206561990),(107,140202833805527),(108,1148557008704086178),(109,84122639949876),(110,626470505333731004570592747656),(112,86321931657268),(113,84122639835188),(114,702645111263830040),(115,138546787024920),(116,1080990362795556961),(117,2040049),(119,1117016417075699832),(120,238048294379549),(122,1080987064395047008),(126,1400758030899666997),(129,138548733771828),(130,77078171648469690242531448),(132,16980295801),(134,8855410019222028451986),(136,140204443902004),(137,1148554810285105371),(138,138553499295951),(140,123705326772276),(141,1950115816611897380),(143,1013394037254529076),(144,139646433427568),(145,139103657705574),(146,139654889996409),(147,1085471976418918562),(148,16644751446),(149,10604019799),(150,1008892088639291413),(152,9408979023553030185167),(153,1108018014988288207),(154,74055598637826859120976029),(155,123153423343712),(156,16711622708),(158,136903627571252),(159,1135030259923492960),(162,886463599420017561080559157254),(163,9150598493085333971064),(164,9408956492908697215096),(165,1261061223655571473),(166,140202431152343),(167,16711147617),(169,31435797993665151767838725),(171,563012082741321781),(172,16913186940),(173,3800484175735437950980),(174,59380540940341),(177,9335133486166498844820),(180,139646433435753),(181,49267047950581860596768774),(182,132506252402847),(184,169328817643549),(185,56631627259929),(186,123153356292192),(187,139103255052384),(189,616567892894381771112538046560),(190,9371603588666186768505),(191,1085498367583903910),(192,102266259734690),(194,138555176222816),(195,127008023134361),(196,139104395829405),(197,1116958685869645911),(198,105014904504479),(200,72845824385083929458180229),(201,118757793144965),(204,1387177408264028205),(208,38085775481317438519959605),(209,140204712763444),(210,1878051626175340564),(211,1067471872701546632),(212,76473561187221734788710557),(214,11074043957),(216,1148550407003512884),(217,11400556268545377058869),(220,1148557009710866622),(221,8892375605649576943782),(222,544992733073539092),(223,15436464295),(224,103915527094429),(225,1085491220020134093),(226,15436374040),(227,1148557009576755357),(229,8892344074404938571983),(231,207264720322613),(233,123153423269975),(234,77078245480487479987011759),(235,1117015860944183383),(236,1117024657372807265),(237,846777895888347281),(238,12416393268),(239,1085468676138983476),(240,37480611392548597035008028),(241,93096623288861797659746357),(245,139653010137201),(246,80273342496881),(247,15976492714780099649589),(249,1139548161256030396),(250,139100905914530),(251,1139514621251829812),(252,468430992873865269),(255,572013784303312916),(257,169333179719709),(261,544992733677658150),(264,9002857882567748780084),(265,1148557003401363480),(266,140203706245335),(269,16712114228),(270,10604019737),(272,16980549684),(273,12550823988),(276,127008694296791),(277,11400650846885726617620),(279,9408947495607328972962),(282,1148557009375043636),(283,140204712886324),(284,103912170749980),(286,53332085735449),(289,1144000075715223573),(290,9408924967162288111778),(291,118207768854663),(296,140202431144134),(297,138549069316121),(300,9408979020801566326836),(306,139102919041076),(308,1148557009375387855),(310,16980582452),(311,132503634845858),(312,136904298913844),(313,307042983687456032971234312220),(333,139654890127481),(334,3911083585281550499844),(335,1148550411634221218),(342,127008022667411),(347,12581165904211053289492),(349,609133602681357510002217107588),(383,62129320009781),(395,13209201878897367883780),(398,136350046027863),(399,887298196832829572),(400,896305396087570564),(401,950348591616016516),(402,124804368744580),(408,13691822212),(416,139102986592444),(422,1040450275608510599),(424,8121098327),(426,1117024657507024993),(428,8191336272207493562530),(430,196828621234277),(435,14093884489946221928510),(438,126454776930409),(440,139103456428220),(445,923326993851793540),(448,932334193106534532),(451,986377388634980484),(452,14905446626656480772125),(458,131951194325124),(460,169331569164341),(462,1044953874564694152),(473,11363649242107862032389),(476,139654621692001),(477,1067419639053328437),(483,936845489785151630),(489,950348592085876873),(490,1108005919353659551),(494,1513271053555212304),(497,11363757328497979400217),(508,132505782591621),(510,1144040757645901877),(512,1116962534630105175),(514,1966243),(522,1085494518890553540),(526,15101255887),(539,32038969451238373051219972),(540,4612235516959112183837),(542,139104932995287),(544,127008090284242),(545,139104395952301),(553,139104865665144),(556,267426484283635804529978802196),(562,1139530566855147724),(572,15100485719),(574,138553499295900),(583,196819494412367),(587,139104932782233),(588,628947897159993720095716720798),(590,1148555908722958540),(591,6896712543703828633560620225208340),(615,9298163434072474353694),(616,1135033556780458077),(627,1148557009912266936),(631,11363757328498918924313),(634,139101979844796),(646,186925366075460),(651,196819964190821),(668,1387164214124494868),(683,13429788193594314162220),(741,1148550411634450594),(770,136904768684216),(798,139104060407996),(800,4464580477586380333081),(802,132503903371409),(812,140203706269886),(832,1823994134176776196),(837,3547445),(850,1108007568553951303),(857,3514653),(869,3547433),(871,125732343802867218601263118),(879,13134568226422474448964),(891,3547447),(897,1333122666856620037),(898,1071984270166999255),(899,170431215026229),(907,860254056261410869),(910,1085494518890045575),(911,13208413748962578186278),(912,14610298737421724516418),(915,80273342496868),(916,15436030057),(920,10920940921526195453990),(922,1878069771070382157),(926,1108007568822436055),(929,1134987379439861884),(930,1143994578694602878),(936,1044953874766069958),(940,963850593599782998),(942,1035908187637710950),(943,684627416702812184),(947,3481957),(954,169331569106964),(956,1008886589873487968),(973,1148557009711120574),(977,13208413752811003355174),(978,1117012568181407864),(993,572013784303312944),(1005,1067480669532848326),(1021,8523395679932774629508),(1033,132506252443801),(1036,1148550411634393254),(1052,544994935452770340),(1054,1148557009576632508),(1060,463926291520061448),(1073,8892344075504718643407),(1097,1116972980930379896),(1099,684616420914790424),(1100,1148538315999994054),(1148,3416421),(1152,3383607),(1155,140203706269907),(1163,119305065463832),(1168,117658348077081),(1170,9150292209824074612856),(1175,119307280056406),(1176,968365188880334983),(1178,1148555359906750654),(1179,3416405),(1189,132506252443864),(1194,139104060145843),(1198,968383332164452484),(1208,1148554810553540792),(1209,3416373),(1211,1139543210634739869),(1212,139653010104420),(1215,119307280253014),(1217,3514709),(1219,1134990675491397656),(1220,24093073512),(1224,1108004270019068111),(1225,3383655),(1228,1148554810553467064),(1230,9408961008054606168217),(1247,11879637126),(1253,11678310534),(1259,186923151155220),(1260,1697907640610619412),(1283,1085498367650930864),(1295,1148555360443572383),(1302,9408965512754818957487),(1306,1013428677374484637),(1307,1013430327178879133),(1316,16643924073),(1320,76775128442215457117569126),(1345,8560329705974398500998),(1347,33853833920188962826453008),(1348,1148557008100319422),(1350,9408947495606859612358),(1351,136350046027801),(1356,140204712845471),(1359,9150589481488032718968),(1360,1148550411634622679),(1366,972895730905170079),(1368,1135043453593198689),(1374,1008926177124515936),(1380,1148550411634589886),(1388,1612345848116297735),(1391,4464580490780049965076),(1395,153933775577093),(1408,9076847541739962646665),(1419,132506252460247),(1430,1148557009375518910),(1438,1148550411030347951),(1442,139104060407965),(1463,36875853429412795251048468)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2754591 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x48608f81190241 0x6c4474821b02f5 0x23c0ee811f0242 0x47e08c84cb020e) (w 0x23a40ef842f0109 0x102c0ee802708a6 0x23c01680e10056 0x47c3218119020e)) (q (w 0x114c32f8102810b 0x214015840b0232 0x197c00140e1823e 0x47c04280e104da) (w 0x32c0f58102810b 0x2140ee81110866 0x19b445c40cb8b16 0x1494042802b0002))) (q (q (w 0x32e015801f0196 0x28a070c65f003d 0x41c04788b90362 0x7c04280590182) (w 0x32c01580990056 0x4dc335801e810b 0x23c2047c02b08f2 0x62c20080590362)) (q (w 0x28e04788570056 0xd1c0518917006d 0x224c28d810700be 0x234c01680db01c6) (w 0x47201bc085011e 0x224c02f81dd085e 0x401680db01c6 0x40eb802b006e)))) (q (q (q (w 0x162047c02b006e 0x442b808f0362 0x22e2047c02b006e 0x234c00f871d0cc2) (w 0x36c0718893010a 0x404788f1005a 0x23a2016c02b006e 0x23c478802d01c2)) (q (w 0x601580370002 0x208c0ef865f11a1 0x7744ce88d70202 0x40c08381c50436) (w 0x4019840b0246 0x40a016c02b010a 0xac20581230cc2 0xcc042802d1162))) (q (q (w 0x8407440378002 0xb4458803711ae 0xcc0e281230206 0xac20580850002) (w 0x4044114001820e 0x170433688b1143e 0xcc06084331332 0x2010c5e50526)) (q (w 0x4aa010c02102ae 0x179401088af143e 0x10cc14989990b82 0x86060866d0182) (w 0x232a015c65f1021 0x239401988d70342 0x302010c0210002 0x22c2010c0210cbe))))) (q (q (q (q (w 0x433688af02ae 0x472016c0c10066 0x153c1fe40379602 0xb406b865f1196) (w 0x16c21580010066 0x8606085f10042 0x16c24b86670309 0xb601085f1003e)) (q (w 0x266430285c5006d 0x10ac149802d11e6 0x7c02d84970bd2 0x7ba010c5f10042) (w 0x84060402d9326 0xde1cf85aa8043 0x12ec1a48907083d 0x2af2042c5eb0aea))) (q (q (w 0x15d410a80850b96 0x74c44e4085907e 0x23e01988b9010a 0x16bc31c861d04dd) (w 0x3062dc85388147 0xf4c099839d1579 0x14cc41f85d70896 0x139424781448197)) (q (w 0x12f425b8abc81b7 0x3a612a821881c7 0x1d62081c5331505 0x7ca088c0050852) (w 0x56c20d80d10562 0x574046854d01aa 0xe540888103007e 0xc840028759064a)))) (q (q (q (w 0xdec1c383810646 0xfe0008727033e 0x8f40cf80cd0379 0x1543bc41038a5a) (w 0x1c9c3af840b0206 0x4461ca843d1126 0x123c38f8ad902d5 0x1434393873509ca)) (q (w 0x1e643cb89371326 0x6dc19385270be6 0x102c1ca80ad0eba 0x9c42b4119863e) (w 0xc7c0f68119023b 0x71408381110e86 0xc7c2058395015a 0x1d6423c811c8233))) (q (q (w 0x46618f81ed0232 0x224a08fc1ed004d 0x1902090c11f00fa 0x216c27a82370562) (w 0xdb4332866b10be 0x224c09080ad038a 0xe5419883a5023e 0x4643bc831f064e)) (q (w 0x7b4332811c815b 0x4663a180550ef2 0xd63ac8a990069 0x84596806b1125) (w 0x7941ca87d7038a 0x47400f8034823b 0xd63a1811910be 0x119201fc743007e)))))) (q (q (q (q (q (w 0xe041bd83870222 0xfe01f8743006a 0xd2064c3eb0191 0x41094035802a) (w 0x46600088968223 0x38a08ec66f0315 0x17ac09840e3895a 0x27e25d809e8247)) (q (w 0x28b206bc42101ad 0x10143fd412b85ee 0x22621480888263 0x9ca06ac0d502a5) (w 0x148400e4145840a 0x1e0398006803b 0x4d2039c65d007d 0x17ac5464135831a))) (q (q (w 0xe5420a81c482a7 0x1f43ac8107015a 0x1cc255874482b7 0xaec2f6817c80e7) (w 0xfc212815b00e6 0x1de2039c07d0eb2 0x1ce01f80730cd6 0x1ce03980211125)) (q (w 0x1c9c03981730ebd 0x1054550812482b7 0x188c19280ad072a 0x1d740198893007e) (w 0x1f43ac40ad82b6 0x9c449407d815a 0x224a03ec1ed00fa 0x2c5c1ca40ad823e)))) (q (q (q (w 0xfc32e87450956 0x1f411e403f815a 0x1d7c01f87790816 0x4843ac403f80e6) (w 0x1bc3d1403f807e 0x1162037c8c90be6 0xadc20185bb0b6e 0x843f24073833e)) (q (w 0x25fc1ac407d8066 0xe0c1bc840b10ae 0x47e21181ca815b 0xe62090c4790079) (w 0x17bc28783710562 0x18f20adc5330686 0x56c2bc859703ea 0xf8424c415b907e))) (q (q (w 0x10a40b2864300da 0x59607a83430bde 0x5940c380cb0ff5 0x17bc1a182ad01ea) (w 0x58a065c429107e 0x3d616c81b900c2 0x2af205cc12f0171 0x2a640c2412f87c2)) (q (w 0x574079854f103e 0x22c40138139115e 0x23445841658066 0x16aa0b5c8af0066) (w 0x5dc09f416f86ba 0x4fe01088b90816 0x8445c80991161 0x841a888b88133))))) (q (q (q (q (w 0x22f404c808f116e 0x2144584099827e 0x5da042c8b7117a 0x61c3f0413f84a2) (w 0x171454c881f01e6 0xd0c09f8abd107a 0x20fc06c81770246 0x19a445d8663117a)) (q (w 0x3cc0884123916e 0x4460bb8a99103e 0x44409fc2ff115d 0x198c45e81231162) (w 0x44645b86691176 0x5dc54c80f3103d 0x9bc0b788b08247 0x18e4051861d0a66))) (q (q (w 0x1144578221107e 0x138c2f7813282df 0x153441c84f71162 0x65c55e83e102de) (w 0x4b4108897704ca 0x22bc11081770176 0x264c3cc88f9008a 0x107a096c5f30f2e)) (q (w 0x100c1f8855b01c6 0xf9c09740e3926e 0x18e4051812f8c36 0x14cc038845501c6) (w 0x88441f85ef0686 0x4bc0b74071808a 0x28e02282210c72 0x36c14e856d0165)))) (q (q (q (w 0x66c0db848f0a2e 0x1b7c194832b01ee 0x1c445884e51072 0x5dc00288b3025a) (w 0x1e6447c88af020e 0x1e5c4c980a30a9a 0x1c6079881f0be6 0x6340388223024d)) (q (w 0x1e5c4c980a30aba 0x3cc40f883f0be6 0x14e44574045808a 0x1e8434580cd04ba) (w 0x48c45e80450be6 0x207a022c111026e 0xd244978aad0196 0x5dc002846f157a))) (q (q (w 0x14cc0ad87da80e3 0x1c431e892f0686 0x144bb80251162 0x1e8434586cb02ee) (w 0x1e5c4c9879911f2 0x409b85f3115e 0x9608880450fc2 0x1cc40e88051150d)) (q (w 0xacc03380bf086e 0x67c29c811b0572 0x1a2c1d986cb0732 0x22bc012880104ba) (w 0x22cc43e85f30f42 0x4088858b026e 0x22ba012c0450fc2 0x4dc01280850086))))))) (q (q (q (q (q (q (w 0x40bb81110b16 0x292012c0450fc2 0x3c43d040438bda 0x200415880010be6) (w 0x1143f0802505b2 0x3fc0034025826e 0x25c40f40458e0e 0x20fc277880101e6)) (q (w 0x1e84345825d0bda 0x17b404b40518be6 0x67438181bc80cf 0x6dc3838199000e) (w 0x1a2c36586f704ba 0x3ec07f85f30f42 0x20fc4598067103e 0x1c6205808f1162))) (q (q (w 0x1a2c03882031001 0x14602885f30f42 0x195c04d85d30d49 0x3cc40f84bf05f2) (w 0x14400087e10be6 0x22ec2f6808f1162 0x26407c87e080a3 0x940928051113a)) (q (w 0x752012c111026e 0x20f431b81f7073e 0x14611086190ab6 0xd202bc0570139) (w 0x2b7a01ac00b0022 0x67c29680d308c2 0x2740a281ce80e3 0x2cb414b88051072)))) (q (q (q (w 0x67c074806b0302 0x4ac4018035035a 0x68c0c4838d0c32 0x2162ad863d0756) (w 0x1bdc0ce80f30089 0x27415c87a113b2 0x230441088bf00ae 0x29c04280d300e2)) (q (w 0x3a40358b2d08aa 0x18f41d581a3035a 0xd4021803f0ab6 0x31a022ca990bda) (w 0x3a403a83ef078e 0x11bc12a85f1035a 0x91412c84430aba 0x11400b84b51512))) (q (q (w 0x2a6409580430126 0x9a42f68619007e 0x3cc3f24045806a 0x3cc3f140579046) (w 0x264c02b83171042 0x17cc3d087970d96 0x6e00d84bf0e52 0x22fc34580cd0a71)) (q (w 0x17cc0db87a10fca 0x2a2417087290416 0x20f200dc25d0036 0x106400685c50086) (w 0x10a413485ed0e7a 0x1c44024057806a 0x262405588bf0312 0xccc03c879b0ace))))) (q (q (q (q (w 0xcbc0c883690e52 0x17b4032842907f2 0x9a425a800d0ab6 0x11401a801b00ae) (w 0x19bc3358005007a 0x12d4122401b804a 0x6c11a8051001a 0x11401a82690bda)) (q (w 0x19bc3358005007a 0xdc31e401b804a 0x342ad8043053e 0x11400d8575042a) (w 0x1401e82690cde 0x6e012866b006a 0xeac02e81ad01d1 0x62431e89550276))) (q (q (w 0x2a641be855b00a2 0x10c2f686190256 0x4c4ae82508087 0x2400782690086) (w 0xd4002803d0036 0x1e5a004c0250cd6 0x39a00dc7a1005a 0xf600f802d847a)) (q (w 0xd40ac806704a5 0x6fc02f89308087 0x19141278091008b 0x1fbc38382e1061e) (w 0x2743d086f70086 0x235401a815900ce 0xde1d480368087 0x93c2be812b093a)))) (q (q (q (w 0x85401b801280a3 0x7040218575053e 0x11f408a803d00a2 0xde0ac85ed006a) (w 0xf641580f30fdd 0x10e01a815900ce 0x19ac46a8717061d 0x14407980e680a3)) (q (w 0x16bc2d5851b0aea 0xd40ac80671056 0x4a02bc3e70cd6 0x17610a85ab07c2) (w 0x1fbc02fc1031191 0x4c25a873d0852 0x7c02b805d0af6 0x19ac00481590bda))) (q (q (w 0x7c02f4057804a 0x854009405d8cd6 0x14202fc5750b96 0x235402e81190a4e) (w 0x56401a866500be 0x5040b040518cd6 0x194c1228621042e 0x3c1c1857b0976)) (q (w 0x15c02880670bda 0x2401b8159006a 0x10a007c0250cd6 0x95c2bd8091008a) (w 0x3c127829f045e 0xd40ac80670bda 0x3e00480250cd6 0x235446483bb0b55)))))) (q (q (q (q (q (w 0x4c01a805f07ce 0x15f459e84bb042a 0x70411c824f05ee 0x56401a8143001e) (w 0x3e012866b0012 0x7c46480710059 0x24335800f101e 0x1744550400f804a)) (q (w 0xb60ac8575126a 0xb417b89cb02fd 0x2322016c1590aea 0xb446a809d0036) (w 0x1ba016c8e10232 0x15d446a8527036e 0x3cc26740358ace 0xd60ac80350cb2))) (q (q (w 0xb401a82f904a5 0x94004866b0cca 0x5c44084009801e 0x61a007c2b105b2) (w 0x82c0d78a510bae 0x167c0bf402d91ae 0x1d44170830f137e 0x14cc1a18247005a)) (q (w 0x235c05d81890852 0x1c400d85391022 0x1e84345800f12f2 0x412e88e50be6) (w 0x19bc00481250212 0x240b480250cca 0x25e2007c0250cca 0x1fc409280050206)))) (q (q (q (w 0x943328009001e 0x143378058800b 0x2602a8005804a 0x5c009800d007d) (w 0x22c32e8158801b 0x1c1a007c009000a 0x23cc46a882b05d6 0x1fbc32e87f08027)) (q (w 0x35c09040178012 0x3f446a401b800a 0x23446b40138026 0x4c32e82431196) (w 0x3423983a5082a 0x5b420e808309c2 0xa6c1f5800f0842 0x4e00d80050012))) (q (q (w 0xf432e80f31059 0x2414d800f02da 0x400d8017000a 0x26444e40058026) (w 0x2c008803e8013 0x243f0400b802a 0x3e1f4800c8013 0x1e01d810b000d)) (q (w 0x231a008c5c50c7d 0x2540074013811a 0x12ac06484d6801f 0x3a00ac4230226) (w 0x12ac00a84d710c6 0x6340d4400f8846 0x22ba00ac00b0886 0x1dc01988b103fe))))) (q (q (q (q (w 0x71c4014017829e 0x71c402401b9196 0x33400d808d11ae 0x177c019845508c2) (w 0x1fc40e380e48037 0x6e22a85df0036 0x33422f808d1191 0x6c4c3803309a2)) (q (w 0x3340b54017802e 0x22e200bc0170fc2 0xb600b801b86aa 0x110c16c81350029) (w 0x11540168a8f0016 0x22e4230880d0fda 0x2a645474015802e 0x1fb400a88f1005b))) (q (q (w 0x5c45c8039002e 0x5e32f88f0802b 0x23a400a805511de 0x252a01ac01501ae) (w 0x5401a84550842 0x119c015880a806b 0x115402a8003001e 0x322001c015006a)) (q (w 0x108c00184e1146e 0xe00a8455006a 0x47c04a81c30019 0xd4001842308aa) (w 0x1c4244003802a 0x35406183ff0aa2 0x97404681f902ba 0x67c46e840b09ca)))) (q (q (q (w 0xc205897e800f 0x69c0688010801b 0xab41a1818707a6 0x11540148131153e) (w 0xc230880d05b2 0x204098400f8016 0xd0c2f780df124a 0x4615681c7021a)) (q (w 0x17141a6892502c5 0x234c006800f0022 0xb644638a49000e 0x11544748461101a) (w 0x1e47788b90006 0x264420c844d0f49 0xd041a6892502be 0x57446985ef001a))) (q (q (w 0xb640c48b450a9a 0x1c4638461101a 0x22e4001845511de 0x23ba003c8b908be) (w 0x1c001801908ce 0x34077880c801b 0xe0018021000e 0x25cc49b89d70a71)) (q (w 0x29242a78072800f 0x1340ed400d918e 0x2c05b400f8016 0x19b401688ee8023) (w 0x1fb445c83b911d2 0x2c06e800e802b 0x59c1da8366801f 0x260c0a8849f0806)))))))) (q (q (q (q (q (q (w 0x31413b86ed0d66 0x1d9c06084fa8053 0x1ccc1c9838f0d16 0x67c24f87210e6e) (w 0x1b3a015c0070d46 0x155c03981cd0392 0xac1b583b500f6 0xa415c838905da)) (q (w 0x19c424984d507ba 0x1cac3bd87b90d02 0x3c414804901da 0x1f2c027805307de) (w 0x1ed4573814b021e 0x67c00386a30ea6 0x23740018623118e 0x3140bc858b1122))) (q (q (w 0x1fb445c8015101a 0x5540578068800f 0x1acc4c185550aa6 0x67c1f186ed0456) (w 0x52c0878053118e 0xaf40d286a315ce 0x2244001800711de 0x203406288b902f2)) (q (w 0x4454740078fda 0x2a3a007c7ed002a 0x23bc33088f100ce 0x5445c87ed001e) (w 0x23a2003c00b000e 0xc3f680cd001a 0xe003805511de 0x172a006c00b0301)))) (q (q (q (w 0x2c137400f8016 0x5600580d88023 0x77a014c00b07a5 0x5b4547400b8016) (w 0x1fb400380030057 0x34c00988d28007 0xe7c0824007901a 0x1e9427a80890742)) (q (w 0x23c404f80151132 0x188c00383430036 0x23ba00ac0030852 0x5645c801503b2) (w 0x5a00dc4bb0159 0x23a400c88ef01ae 0x18a00ac0150006 0xf5422080870052))) (q (q (w 0x5e15685ef0852 0xa2c0d781bb0931 0x231c3ba86e51202 0x203412e82eb01a6) (w 0x20a42f785330852 0x1c1a188f1002e 0x12a00bc003002a 0x206444c85d7010e)) (q (w 0xd0c00b801982a6 0x10a400a80070a66 0x1b444940178006 0xfac00382ad0e3a) (w 0xc00a8429002e 0x561dc88b8800f 0x3d446382e103f1 0x1c2f688d311de))))) (q (q (q (q (w 0x4e05d8012802f 0x23a44698525002e 0x22e400a88e90cda 0x7ec17281e0802f) (w 0x14840fc801d043e 0x50c46e88c70f86 0x22e44788661000e 0x15f4006401d91a6)) (q (w 0x2c040088a0700fe 0x45c44983fb0172 0x64c3d28013048e 0x10a4469801b029a) (w 0x1c00e85ed0006 0x3600380ef002e 0x58c1a0834d1249 0xb6400a809f00c2))) (q (q (w 0xc0038429001a 0x4645c88e91562 0x4600880ef000d 0x2d141b885970e09) (w 0x6243a8808708de 0x14cc1a1842905b2 0x1c478866111de 0x22e4001800d0022)) (q (w 0xd0c2148018800f 0xbc44940138a66 0x4c00382290e3a 0xab41a180110a66) (w 0xe001800d0852 0x1e46b82ff1195 0x61402a813f1161 0xcc00386670cbe)))) (q (q (q (w 0x208a003c0590006 0x6cc0f1400d81e6 0xcc006821d09ca 0x186405086190bbe) (w 0x188c02c8427016a 0xcc3368030801b 0x1f8a006c00d00b2 0x16401987e505fe)) (q (w 0x139c02381648023 0x22ba009c4270066 0x35c458401581ae 0x61400a854f02ba) (w 0x4402c80330026 0xc0038011001a 0xc07580030042 0xc00f88a88007))) (q (q (w 0x3647880a9000f 0xc45480f90fd9 0xc08e88a88023 0x524564401391d2) (w 0x23c2007c2f9001e 0x5600188a9019e 0x3c46981a1118d 0x190c00188a911ba)) (q (w 0x4c0038015063a 0x231a003c0031152 0x1bb44c1840709da 0x34c101843916de) (w 0x974409845507e6 0x182c40682bd1152 0x22e4006845311de 0x23c40018011000e)))))) (q (q (q (q (q (w 0x1c01188b8801f 0x28d40a340138022 0x3c1f5842f0026 0x4400680071172) (w 0x3600188a9063a 0x22e4008842f0161 0x22a2007c00d000e 0x4e41480030202)) (q (w 0x2f4009400f801e 0x22e4008800d001e 0x843f14007800e 0x22840ab889e801b) (w 0x3e00380330006 0x3603e81570019 0xc00f80411155 0x19b40044003800e))) (q (q (w 0x3e400780028013 0x1640018007001a 0xe002800701d6 0x1e00180010fbd) (w 0x86a006c0030271 0xc11e400f8006 0x4e001813c8023 0x2a00ac00304e1)) (q (w 0xc000400b8006 0xe006800a8003 0x1fb2005c18511dd 0x1445c4017802a) (w 0x6e00287ec8033 0x7600380111139 0x143f680111171 0x3400940218002)))) (q (q (q (w 0x443ef40238042 0x17c4011805b113a 0x8e06780218042 0x8e0118175004a) (w 0x8601180e10041 0x400b402388f2 0x1e0108007000a 0x132c00280550015)) (q (w 0xac010400b8042 0x8400a8005000e 0x5c4908006802f 0x5c00288a90006) (w 0x1400a88e88007 0xe00188a70042 0x43f640078046 0x3e40014007800e))) (q (q (w 0x2a001c027000e 0x1fc2001c0030cbe 0x62003c0030002 0x22a406b800b8022) (w 0x9c00288f10036 0x3e400180010b16 0x42c580270036 0xc00288f0802f)) (q (w 0x5c08e80588033 0x1400d800b1172 0x1600c80d70002 0x6c00280f90251) (w 0x5445e40018002 0xc00388ad0022 0x25c4009801c8007 0x4006800f0006))))) (q (w 0xc07c80068007 0x5c0048058800b 0x25c4001801f0816 0x4006800f000a) (w 0x301f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h11 h20 h27 h28 h32 h36 h42 h44 h58 h59 h64 h80 h96 h100 h106 h114
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2754591 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3952,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R (R (R u42 Z2138 42) u44 44) u58 58),(R Z3101 u128 128)⟩,⟨⟨Z332,(R Z4087 u114 114),Z332,Z332⟩,Z1339,(R Z2381 u106 106),Z3325⟩,⟨(R u27 (R u11 Z531 11) 27),(R u96 Z1633 96),(R Z2615 u59 59),Z3604⟩,⟨(R Z800 u32 32),(R u101 Z1894 101),Z2849,Z3820⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3973 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1133 21),(R u100 Z2254 100),(R u121 Z3144 121)⟩,⟨⟨(R Z403 u80 80),Z4126,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u21 Z1467 21),Z2408,Z3432⟩,⟨Z618,(R u101 (R u65 Z1698 65) 101),(R u20 Z2651 20),Z3665⟩,⟨(R u20 Z899 20),(R u101 Z1934 101),Z2898,Z3864⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z4001 u114 114),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u20 Z1188 20),(R u37 Z2296 37),(R Z3210 u128 128)⟩,⟨⟨(R u42 Z466 42),(R Z4142 u114 114),(R u42 Z466 42),(R u42 Z466 42)⟩,(R Z1524 u32 32),Z2428,Z3495⟩,⟨(R Z670 u69 69),(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37),Z3724⟩,⟨(R u20 Z990 20),(R u101 Z1985 101),(R u121 Z2931 121),Z3901⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R u57 Z1245 57),(R u42 Z2342 42),(R u64 Z3267 64)⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,Z1553,(R (R Z2487 u80 80) u128 128),Z3546⟩,⟨(R Z721 u80 80),(R u100 Z1866 100),Z2799,Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2043 100),(R u121 Z2976 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3105⟩,⟨⟨Z343,Z4092,Z343,Z343⟩,(R u27 (R u11 Z1358 11) 27),Z2387,Z3337⟩,⟨(R u11 Z566 11),(R u96 (R Z1653 u80 80) 96),(R Z2620 u59 59),Z3620⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1901 101),Z2858,Z3829⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3978,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1154,(R u100 Z2258 100),Z3167⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4130,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u85 Z1487 85),Z2413,Z3437⟩,⟨Z645,(R u42 Z1729 42),Z2658,Z3689⟩,⟨(R (R Z931 u84 84) u114 114),(R u101 Z1939 101),Z2908,Z3874⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4005,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u20 Z1201 20),(R u101 Z2311 101),(R u64 Z3221 64)⟩,⟨⟨Z473,(R Z4146 u114 114),Z473,Z473⟩,(R u96 Z1530 96),Z2434,Z3512⟩,⟨Z684,Z1808,(R u101 (R u85 Z2745 85) 101),Z3749⟩,⟨(R u20 Z999 20),(R u101 Z1995 101),(R u121 Z2935 121),Z3913⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4042 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1280 121),Z2353,(R u64 Z3275 64)⟩,⟨⟨(R Z509 u106 106),Z4162,(R Z509 u106 106),(R Z509 u106 106)⟩,(R u27 Z1571 27),(R Z2537 u114 114),Z3566⟩,⟨Z764,(R u100 Z1870 100),Z2811,Z3782⟩,⟨(R u85 Z1064 85),Z2051,(R u121 Z3028 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3960,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1108 85),Z2201,(R u57 Z3117 57)⟩,⟨⟨(R Z350 u69 69),Z4097,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1436,Z2391,Z3352⟩,⟨Z605,(R (R u96 (R Z1657 u80 80) 96) u128 128),Z2642,Z3641⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1907 37),(R u64 Z2868 64),Z3839⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2268,Z3192⟩,⟨⟨(R u65 Z437 65),Z4134,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1500,Z2417,Z3446⟩,⟨Z651,(R (R Z1763 u106 106) u114 114),Z2678,Z3708⟩,⟨(R u27 (R u20 Z941 20) 27),(R u37 Z1959 37),(R u57 Z2923 57),Z3880⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4009,(R u20 Z147 20),(R u20 Z147 20)⟩,Z1218,(R u101 Z2322 101),Z3257⟩,⟨⟨(R u42 Z477 42),Z4150,(R u42 Z477 42),(R u42 Z477 42)⟩,(R u96 Z1538 96),(R u64 Z2445 64),Z3521⟩,⟨Z694,(R u100 Z1849 100),Z2766,Z3758⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z2000 101),(R u121 Z2939 121),Z3918⟩⟩,⟨⟨⟨Z289,Z4046,Z289,Z289⟩,(R (R Z1310 u28 28) u58 58),Z2369,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R u11 Z517 11),Z4166,(R u11 Z517 11),(R u11 Z517 11)⟩,(R u96 Z1582 96),Z2551,Z3572⟩,⟨(R Z774 u80 80),(R u37 Z1879 37),Z2830,Z3789⟩,⟨(R u85 Z1069 85),Z2064,Z3052,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3967,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R Z2219 u75 75),(R u121 Z3132 121)⟩,⟨⟨Z376,Z4101,Z376,Z376⟩,(R u21 Z1449 21),Z2399,Z3385⟩,⟨(R (R Z614 u75 75) u80 80),(R u37 (R u1 Z1672 1) 37),Z2646,Z3649⟩,⟨(R u20 Z894 20),(R u37 Z1912 37),Z2889,Z3859⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3997,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1170 85),(R u37 Z2278 37),(R Z3206 u128 128)⟩,⟨⟨(R Z455 u75 75),Z4138,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1517,Z2424,Z3470⟩,⟨(R Z665 u69 69),(R Z1787 u36 36),(R (R Z2695 u84 84) u114 114),Z3716⟩,⟨(R u20 Z946 20),(R u37 Z1970 37),(R u57 Z2927 57),Z3889⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4013,(R Z163 u36 36),(R Z163 u36 36)⟩,(R Z1231 u84 84),(R u42 Z2335 42),(R Z3261 u128 128)⟩,⟨⟨Z486,Z4154,Z486,Z486⟩,(R u96 Z1542 96),(R Z2483 u80 80),Z3534⟩,⟨Z704,(R u100 Z1854 100),Z2778,Z3763⟩,⟨(R u21 Z1046 21),Z2026,(R u121 Z2943 121),Z3923⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4083,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1335,(R Z2376 u106 106),Z3319⟩,⟨(R u27 (R u11 Z522 11) 27),(R u96 Z1589 96),(R Z2565 u58 58),Z3589⟩,⟨Z790,(R u101 Z1889 101),Z2839,Z3811⟩,⟨(R u21 Z1077 21),(R u121 Z2102 121),Z3093,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3953 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1084 21),(R (R (R u42 Z2140 42) u44 44) u58 58),Z3102⟩,⟨⟨Z334,(R Z4088 u114 114),Z334,Z334⟩,Z1340,Z2382,Z3327⟩,⟨(R u27 (R u11 Z532 11) 27),(R u96 Z1634 96),(R Z2616 u59 59),Z3609⟩,⟨(R Z802 u32 32),(R u101 Z1895 101),Z2850,Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1140 21),Z2255,Z3158⟩,⟨⟨(R Z404 u80 80),Z4127,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1470,Z2409,Z3433⟩,⟨(R Z639 u5 5),(R u101 (R u65 Z1703 65) 101),Z2652,Z3666⟩,⟨Z903,(R u101 Z1935 101),Z2901,Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4002 u114 114),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u20 Z1189 20),Z2299,Z3211⟩,⟨⟨(R u42 Z469 42),(R Z4143 u114 114),(R u42 Z469 42),(R u42 Z469 42)⟩,(R Z1526 u32 32),Z2429,Z3496⟩,⟨Z671,(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37),Z3733⟩,⟨(R u20 Z992 20),(R u101 Z1986 101),(R u121 Z2932 121),Z3905⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4037,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u57 (R u27 Z1248 27) 57),(R u42 Z2346 42),(R u64 Z3269 64)⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,(R u27 Z1565 27),Z2488,Z3547⟩,⟨(R Z723 u80 80),(R u100 Z1867 100),(R Z2802 u114 114),Z3776⟩,⟨(R u85 Z1060 85),Z2045,(R u121 Z2979 121),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3957,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1104 85),Z2170,(R u57 Z3106 57)⟩,⟨⟨Z344,Z4094,Z344,Z344⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2388,Z3339⟩,⟨(R u11 Z567 11),(R (R u96 Z1654 96) u128 128),Z2630,Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R Z1904 u69 69) 101),Z2859,Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1156 85),Z2259,Z3168⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4131,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u85 Z1490 85),Z2414,Z3439⟩,⟨Z647,(R u42 Z1732 42),(R u20 Z2660 20),Z3691⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1940 101),(R Z2909 u128 128),Z3875⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4006,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1206 u32 32),(R u101 Z2313 101),Z3227⟩,⟨⟨(R u42 Z474 42),(R Z4147 u114 114),(R u42 Z474 42),(R u42 Z474 42)⟩,Z1533,Z2435,Z3515⟩,⟨Z688,Z1809,(R u101 (R u85 Z2746 85) 101),Z3752⟩,⟨(R u20 Z1001 20),(R u101 Z1996 101),(R u121 Z2936 121),Z3915⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1282 u91 91),Z2358,(R u64 Z3276 64)⟩,⟨⟨(R Z510 u106 106),Z4163,(R Z510 u106 106),(R Z510 u106 106)⟩,(R u27 Z1572 27),Z2542,Z3568⟩,⟨Z770,(R u37 Z1873 37),Z2813,Z3783⟩,⟨(R u85 Z1065 85),(R u100 Z2054 100),(R u121 Z3036 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1109 85),Z2207,(R u57 Z3118 57)⟩,⟨⟨(R Z352 u69 69),Z4098,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1439 96),Z2392,Z3372⟩,⟨Z607,(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2643,Z3642⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1908 37),(R u64 Z2874 64),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3989,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u100 Z2269 100),Z3201⟩,⟨⟨(R u65 Z441 65),Z4135,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1506,Z2418,Z3456⟩,⟨Z654,Z1765,(R u100 Z2679 100),Z3712⟩,⟨(R u20 Z943 20),(R u37 Z1960 37),(R u57 Z2924 57),Z3881⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4010,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u96 Z1222 96),Z2325,(R Z3258 u128 128)⟩,⟨⟨(R u42 Z478 42),Z4151,(R u42 Z478 42),(R u42 Z478 42)⟩,(R u96 Z1539 96),(R u64 Z2451 64),Z3522⟩,⟨Z695,(R u100 Z1850 100),Z2770,Z3759⟩,⟨(R (R u20 Z1014 20) u28 28),Z2009,(R u121 Z2940 121),Z3919⟩⟩,⟨⟨⟨Z290,Z4047,Z290,Z290⟩,(R (R Z1311 u28 28) u58 58),Z2370,(R u64 (R Z3288 u32 32) 64)⟩,⟨⟨(R u27 (R u11 Z518 11) 27),Z4167,(R u27 (R u11 Z518 11) 27),(R u27 (R u11 Z518 11) 27)⟩,(R u96 Z1583 96),Z2560,Z3574⟩,⟨(R (R Z775 u75 75) u80 80),(R u37 Z1880 37),Z2832,Z3791⟩,⟨(R u85 Z1073 85),(R u57 (R u42 Z2067 42) 57),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,Z1129,(R Z2220 u75 75),(R u121 Z3137 121)⟩,⟨⟨Z377,Z4102,Z377,Z377⟩,(R u21 Z1452 21),Z2400,Z3399⟩,⟨(R Z615 u75 75),(R u37 (R u1 Z1677 1) 37),Z2647,Z3651⟩,⟨(R u20 Z896 20),(R u37 Z1913 37),Z2891,Z3861⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3998,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1171 85),(R u37 Z2284 37),(R Z3207 u128 128)⟩,⟨⟨Z459,Z4139,Z459,Z459⟩,Z1518,Z2425,Z3471⟩,⟨(R Z666 u69 69),(R Z1788 u36 36),Z2700,Z3718⟩,⟨(R u27 Z954 27),(R u37 Z1971 37),(R u57 Z2928 57),Z3892⟩⟩,⟨⟨⟨Z172,Z4014,Z172,Z172⟩,Z1235,(R u42 Z2336 42),(R Z3262 u128 128)⟩,⟨⟨Z488,Z4155,Z488,Z488⟩,Z1544,(R (R Z2484 u80 80) u128 128),Z3538⟩,⟨Z707,(R u100 Z1863 100),Z2793,Z3764⟩,⟨(R u21 Z1048 21),(R Z2033 u36 36),(R u121 Z2944 121),Z3926⟩⟩,⟨⟨⟨Z320,Z4084,Z320,Z320⟩,Z1336,(R Z2377 u106 106),Z3321⟩,⟨(R u27 (R u11 Z524 11) 27),Z1595,(R Z2566 u58 58),Z3598⟩,⟨Z792,(R u101 Z1890 101),Z2840,Z3813⟩,⟨(R u21 Z1078 21),(R u121 Z2106 121),Z3098,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 Z1085 21),(R (R (R u42 Z2141 42) u44 44) u58 58),(R Z3103 u128 128)⟩,⟨⟨Z335,Z4089,Z335,Z335⟩,(R u27 (R u11 Z1353 11) 27),Z2383,Z3328⟩,⟨(R u11 Z534 11),(R u96 Z1637 96),(R Z2618 u59 59),Z3610⟩,⟨Z830,(R u101 Z1896 101),Z2852,Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3976,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1142 21),Z2256,(R u64 Z3161 64)⟩,⟨⟨(R Z405 u80 80),Z4128,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u85 Z1475 85),Z2411,Z3434⟩,⟨(R Z640 u5 5),(R u101 (R u65 Z1704 65) 101),(R u20 Z2654 20),Z3668⟩,⟨Z908,(R u101 Z1936 101),(R Z2906 u128 128),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u20 Z1194 20),(R u101 Z2304 101),(R u64 Z3219 64)⟩,⟨⟨Z471,(R Z4144 u114 114),Z471,Z471⟩,(R u96 Z1527 96),Z2430,Z3508⟩,⟨Z677,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101),Z3735⟩,⟨(R u20 Z993 20),(R u101 Z1987 101),(R u121 Z2933 121),Z3908⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4040,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u121 Z1268 121),(R u42 Z2347 42),(R u64 Z3270 64)⟩,⟨⟨Z502,Z4160,Z502,Z502⟩,(R u27 Z1566 27),(R u57 Z2490 57),Z3563⟩,⟨Z724,(R u100 Z1868 100),(R Z2804 u114 114),Z3778⟩,⟨(R u85 Z1061 85),(R u100 Z2048 100),(R u121 Z3026 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3958,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1106 85),(R u11 Z2188 11),(R u57 Z3111 57)⟩,⟨⟨Z346,Z4095,Z346,Z346⟩,(R u96 Z1432 96),Z2389,Z3341⟩,⟨(R u11 Z570 11),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2639,Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),Z1905,(R u64 Z2861 64),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3980,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1157 85),(R u100 Z2266 100),Z3178⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4132,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u85 Z1493 85),Z2415,Z3441⟩,⟨Z648,(R Z1735 u36 36),(R u20 Z2662 20),Z3696⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1941 101),(R Z2910 u128 128),Z3876⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4007,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u96 Z1216 96),(R u101 Z2317 101),Z3231⟩,⟨⟨(R u42 Z475 42),Z4148,(R u42 Z475 42),(R u42 Z475 42)⟩,Z1536,(R u64 Z2438 64),Z3517⟩,⟨Z689,Z1811,Z2753,Z3756⟩,⟨(R u20 Z1008 20),(R u101 Z1998 101),(R u121 Z2937 121),Z3916⟩⟩,⟨⟨⟨Z284,Z4044,Z284,Z284⟩,Z1288,Z2359,(R u64 Z3278 64)⟩,⟨⟨(R u11 Z513 11),Z4164,(R u11 Z513 11),(R u11 Z513 11)⟩,Z1573,Z2547,Z3569⟩,⟨(R (R Z771 u75 75) u80 80),(R u37 Z1875 37),Z2824,Z3784⟩,⟨(R u85 Z1066 85),(R u100 Z2055 100),(R u121 Z3037 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1111 85),Z2217,(R u57 Z3124 57)⟩,⟨⟨Z353,Z4099,Z353,Z353⟩,(R (R Z1444 u84 84) u91 91),Z2394,Z3375⟩,⟨(R (R Z612 u75 75) u80 80),Z1659,Z2644,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1910 37),Z2882,Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3991,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),(R Z2272 u106 106),Z3204⟩,⟨⟨(R u65 Z449 65),Z4136,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1507,Z2420,Z3458⟩,⟨Z656,Z1782,(R u100 Z2681 100),Z3713⟩,⟨(R u27 (R u20 Z944 20) 27),(R u37 Z1961 37),(R u57 Z2925 57),Z3882⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4011,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u96 Z1223 96),Z2329,(R Z3259 u128 128)⟩,⟨⟨(R u42 Z479 42),Z4152,(R u42 Z479 42),(R u42 Z479 42)⟩,(R u96 Z1540 96),(R Z2457 u44 44),Z3524⟩,⟨Z697,(R u100 Z1852 100),Z2771,Z3760⟩,⟨(R (R u20 Z1015 20) u28 28),Z2011,(R u121 Z2941 121),Z3920⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4048,(R Z295 u69 69),(R Z295 u69 69)⟩,(R (R Z1312 u28 28) u58 58),Z2371,Z3317⟩,⟨(R u11 Z519 11),(R u96 Z1587 96),(R Z2562 u58 58),Z3577⟩,⟨Z784,(R u37 Z1885 37),Z2837,Z3792⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 (R u42 Z2070 42) 57),Z3087,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3971,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1130 21),(R Z2221 u75 75),(R u121 Z3138 121)⟩,⟨⟨Z385,Z4124,Z385,Z385⟩,(R u21 Z1456 21),Z2401,Z3412⟩,⟨(R (R Z616 u75 75) u80 80),(R u37 (R u1 Z1678 1) 37),Z2648,Z3661⟩,⟨(R u20 Z897 20),(R u101 Z1932 101),Z2892,Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3999,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u37 Z2287 37),(R Z3208 u128 128)⟩,⟨⟨(R u42 Z463 42),Z4140,(R u42 Z463 42),(R u42 Z463 42)⟩,Z1519,Z2426,Z3488⟩,⟨(R Z668 u69 69),(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37),Z3721⟩,⟨(R (R Z983 u84 84) u91 91),(R u37 Z1972 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3895⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4015,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 (R u27 Z1239 27) 57),(R u42 Z2340 42),(R u64 Z3265 64)⟩,⟨⟨Z491,Z4156,Z491,Z491⟩,Z1545,(R (R Z2485 u80 80) u128 128),Z3543⟩,⟨(R Z718 u80 80),(R u100 Z1864 100),Z2794,Z3773⟩,⟨(R u21 Z1049 21),(R Z2034 u36 36),(R u121 Z2945 121),Z3927⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4085,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1337,(R Z2378 u106 106),Z3322⟩,⟨(R u27 (R u11 Z528 11) 27),Z1599,(R Z2567 u58 58),Z3601⟩,⟨Z795,(R u101 Z1891 101),Z2841,Z3817⟩,⟨(R u21 Z1080 21),(R u42 Z2126 42),(R Z3099 u128 128),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1102,(R (R u42 Z2142 42) u58 58),(R Z3104 u128 128)⟩,⟨⟨Z336,Z4090,Z336,Z336⟩,(R u27 (R u11 Z1355 11) 27),Z2385,Z3331⟩,⟨Z565,(R u96 Z1643 96),(R Z2619 u59 59),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1898 101),Z2855,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3977,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1144 21),(R u100 Z2257 100),(R u64 Z3162 64)⟩,⟨⟨Z406,Z4129,Z406,Z406⟩,(R u85 Z1481 85),Z2412,Z3436⟩,⟨(R Z644 u5 5),Z1712,(R u20 Z2656 20),Z3670⟩,⟨Z926,(R u101 Z1937 101),(R Z2907 u128 128),Z3872⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u20 Z1195 20),(R u101 Z2310 101),(R u64 Z3220 64)⟩,⟨⟨(R u42 Z472 42),(R Z4145 u114 114),(R u42 Z472 42),(R u42 Z472 42)⟩,(R u96 Z1529 96),Z2432,Z3509⟩,⟨Z683,(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101),Z3746⟩,⟨(R u20 Z995 20),(R u101 Z1988 101),(R u121 Z2934 121),Z3911⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4041,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u121 Z1271 121),(R u42 Z2348 42),(R u64 Z3272 64)⟩,⟨⟨(R Z507 u106 106),Z4161,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u27 Z1570 27),Z2511,Z3564⟩,⟨(R u11 Z736 11),(R u100 Z1869 100),Z2806,Z3780⟩,⟨(R u85 Z1062 85),(R u100 Z2049 100),(R u121 Z3027 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3959,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),(R u57 Z3112 57)⟩,⟨⟨(R Z349 u69 69),Z4096,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1433 96),Z2390,Z3351⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u96 (R Z1656 u80 80) 96) u128 128),Z2641,Z3639⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1906 37),Z2863,Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u100 Z2267 100),(R Z3183 u58 58)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),(R Z4133 u114 114),(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,Z1496,Z2416,Z3445⟩,⟨Z650,(R u100 Z1751 100),(R u20 Z2665 20),Z3707⟩,⟨Z936,Z1958,(R Z2911 u128 128),Z3879⟩⟩,⟨⟨⟨Z141,Z4008,Z141,Z141⟩,(R u96 Z1217 96),(R u101 Z2320 101),(R Z3237 u59 59)⟩,⟨⟨Z476,Z4149,Z476,Z476⟩,(R u96 Z1537 96),(R u64 Z2443 64),Z3519⟩,⟨Z692,Z1817,Z2764,Z3757⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1999 101),(R u121 Z2938 121),Z3917⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,Z1305,Z2365,(R u64 Z3281 64)⟩,⟨⟨(R u27 (R u11 Z515 11) 27),Z4165,(R u27 (R u11 Z515 11) 27),(R u27 (R u11 Z515 11) 27)⟩,(R Z1577 u32 32),Z2548,Z3570⟩,⟨(R (R Z773 u75 75) u80 80),(R u37 Z1876 37),Z2829,Z3786⟩,⟨(R u85 Z1068 85),(R u100 Z2056 100),(R u121 Z3039 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R Z2218 u75 75),Z3129⟩,⟨⟨Z375,Z4100,Z375,Z375⟩,Z1447,Z2395,Z3384⟩,⟨(R (R Z613 u75 75) u80 80),(R u37 (R u1 Z1666 1) 37),Z2645,Z3645⟩,⟨Z883,(R u37 Z1911 37),Z2888,Z3858⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3992,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2276,(R Z3205 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4137,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1510,Z2421,Z3469⟩,⟨Z660,Z1785,(R u100 Z2690 100),Z3715⟩,⟨(R u27 (R u20 Z945 20) 27),(R u37 Z1969 37),(R u57 Z2926 57),Z3887⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4012,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u96 Z1228 96),(R u42 Z2330 42),(R Z3260 u128 128)⟩,⟨⟨Z480,Z4153,Z480,Z480⟩,(R u96 Z1541 96),(R Z2482 u128 128),Z3525⟩,⟨Z703,(R u100 Z1853 100),Z2777,Z3762⟩,⟨(R u21 Z1044 21),Z2020,(R u121 Z2942 121),Z3921⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4049,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1314 u28 28) u58 58),Z2375,Z3318⟩,⟨(R u27 (R u11 Z520 11) 27),(R u96 Z1588 96),(R Z2563 u58 58),Z3579⟩,⟨Z788,(R u37 (R Z1888 u5 5) 37),Z2838,Z3810⟩,⟨Z1076,(R u57 (R u42 Z2074 42) 57),Z3092,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R Z2222 u75 75),(R u121 Z3143 121)⟩,⟨⟨(R Z400 u80 80),(R Z4125 u114 114),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u21 Z1462 21),Z2406,Z3427⟩,⟨(R Z617 u80 80),(R u101 (R u65 Z1692 65) 101),Z2649,Z3663⟩,⟨(R u20 Z898 20),(R u101 Z1933 101),Z2895,Z3863⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4000,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1182,(R u37 Z2290 37),Z3209⟩,⟨⟨Z465,(R Z4141 u114 114),Z465,Z465⟩,Z1520,Z2427,Z3489⟩,⟨(R Z669 u69 69),(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37),Z3722⟩,⟨(R (R Z984 u84 84) u91 91),(R u37 Z1973 37),(R u121 Z2930 121),Z3899⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4016,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u57 Z1242 57),(R u42 Z2341 42),(R u64 Z3266 64)⟩,⟨⟨Z496,Z4157,Z496,Z496⟩,Z1546,(R (R Z2486 u80 80) u128 128),Z3545⟩,⟨(R Z720 u80 80),(R u100 Z1865 100),Z2795,Z3774⟩,⟨(R u21 Z1050 21),(R u100 Z2042 100),(R u121 Z2973 121),Z3930⟩⟩,⟨⟨⟨Z331,Z4086,Z331,Z331⟩,Z1338,(R Z2380 u106 106),Z3323⟩,⟨(R u27 (R u11 Z529 11) 27),(R Z1605 u91 91),Z2594,Z3602⟩,⟨(R Z798 u32 32),(R u101 Z1892 101),Z2842,Z3818⟩,⟨(R u21 Z1081 21),(R u42 Z2135 42),(R Z3100 u128 128),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
