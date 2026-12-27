import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2724620 : Store4 := (node (node (node (node (node (lf 155655) (lf 9076653869361651826838) (lf 468429893160960036) (lf 155655)) (node (lf 29139004465157) (lf 4362592311) (lf 130857723298000) (lf 29139004465157)) (node (lf 810742502202318980) (lf 181425459019852) (lf 69827176546398) (lf 810742502202318980)) (node (lf 12819226791) (lf 1761367) (lf 2031736) (lf 12819226791))) (node (node (lf 11074183301) (lf 12685107355) (lf 9076843046387410583718) (lf 11074183301)) (node (lf 5838921751) (lf 140200551866551) (lf 2023603) (lf 5838921751)) (node (lf 127004935774343) (lf 1062963875027648652) (lf 3350935) (lf 127004935774343)) (node (lf 106114751783057) (lf 14967070875) (lf 100067638165556) (lf 106114751783057))) (node (node (lf 92918464454791) (lf 68723839311917) (lf 16712016101) (lf 92918464454791)) (node (lf 846764701413228684) (lf 7121298999747529801888) (lf 16577781943) (lf 846764701413228684)) (node (lf 8560118009301034123400) (lf 16040714383) (lf 3342661) (lf 8560118009301034123400)) (node (lf 3557187603) (lf 6510338135) (lf 117660629778496) (lf 3557187603))) (node (node (lf 113261375774854) (lf 139101174472885) (lf 139104127590605) (lf 113261375774854)) (node (lf 105563922071696) (lf 15369543813) (lf 16980598971) (lf 105563922071696)) (node (lf 11611185293) (lf 1712273) (lf 3342703) (lf 11611185293)) (node (lf 846777897163571348) (lf 53332690051105) (lf 138553766936676) (lf 846777897163571348)))) (node (node (node (lf 1204359) (lf 136901614297269) (lf 1062977070778040484) (lf 1204359)) (node (lf 12147925139) (lf 8523358271) (lf 130857454665904) (lf 12147925139)) (node (lf 30239724216359) (lf 14631420108) (lf 1148555360443678942) (lf 30239724216359)) (node (lf 16040452239) (lf 51682885550102) (lf 100066027552796) (lf 16040452239))) (node (node (lf 4764803079) (lf 16845856923) (lf 66527500755045) (lf 4764803079)) (node (lf 100065692762246) (lf 35738289143856) (lf 1859795) (lf 100065692762246)) (node (lf 1035923583082487942) (lf 7449747535) (lf 3227943) (lf 1035923583082487942)) (node (lf 97318390276241) (lf 53332555816989) (lf 126455917625396) (lf 97318390276241))) (node (node (lf 11342585993) (lf 68723570810909) (lf 16712016041) (lf 11342585993)) (node (lf 2214830097) (lf 869299194036617376) (lf 16712122600) (lf 2214830097)) (node (lf 1532079) (lf 53331750395921) (lf 3195211) (lf 1532079)) (node (lf 12550856883) (lf 69825364418639) (lf 136352327729216) (lf 12550856883))) (node (node (lf 7674638247921714299016) (lf 103915996946589) (lf 69826438291535) (lf 7674638247921714299016)) (node (lf 55528088969221) (lf 14430101703) (lf 2072701) (lf 55528088969221)) (node (lf 8707709976289488437388) (lf 5839151123) (lf 1179664) (lf 8707709976289488437388)) (node (lf 1499191) (lf 53332622835744) (lf 139653412798566) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 136902151184565) (lf 495453140528414790) (lf 4630585349)) (node (lf 12147925125) (lf 69823216672815) (lf 1007667) (lf 12147925125)) (node (lf 56628540203047) (lf 6241755205) (lf 1148553160883421374) (lf 56628540203047)) (node (lf 35737416622097) (lf 999917328870719638) (lf 125354795368476) (lf 35737416622097))) (node (node (lf 9597689991) (lf 68723839311931) (lf 15638257893) (lf 9597689991)) (node (lf 120409073885339) (lf 35738154827808) (lf 17114800375) (lf 120409073885339)) (node (lf 468396903785332744) (lf 5302181903) (lf 3260715) (lf 468396903785332744)) (node (lf 11879686289) (lf 68725987057693) (lf 105565330604086) (lf 11879686289))) (node (node (lf 95118293082253) (lf 106115557187765) (lf 68726792233005) (lf 95118293082253)) (node (lf 6509830161) (lf 1679557) (lf 2056315) (lf 6509830161)) (node (lf 7315267629) (lf 15101206735) (lf 3211601) (lf 7315267629)) (node (lf 32988906012708) (lf 123710025162959) (lf 126458199326806) (lf 32988906012708))) (node (node (lf 1543675923) (lf 7084401006900703232156) (lf 17114718439) (lf 1543675923)) (node (lf 99517413531813) (lf 14430036103) (lf 68727664771132) (lf 99517413531813)) (node (lf 7449485359) (lf 14698602707) (lf 1376296) (lf 7449485359)) (node (lf 34088551759894) (lf 123709957996704) (lf 34088551759894) (lf 34088551759894)))) (node (node (node (lf 11074084997) (lf 1116998273120780456) (lf 131407143526599) (lf 11074084997)) (node (lf 5838659603) (lf 140200686117051) (lf 67076786634802) (lf 5838659603)) (node (lf 10847144912193109417990) (lf 15906513101) (lf 3227907) (lf 10847144912193109417990)) (node (lf 11215841098488869093392) (lf 1794139) (lf 117659019165736) (lf 11215841098488869093392))) (node (node (lf 10134610055) (lf 35738221977645) (lf 15638257833) (lf 10134610055)) (node (lf 33537319477275) (lf 106115691323553) (lf 17114783975) (lf 33537319477275)) (node (lf 6789194545579406164104) (lf 16040730831) (lf 3211569) (lf 6789194545579406164104)) (node (lf 12953460881) (lf 69825498701915) (lf 126456051843126) (lf 12953460881))) (node (node (lf 1140973575) (lf 139100906021045) (lf 15906676909) (lf 1140973575)) (node (lf 106113677893777) (lf 1613957) (lf 8523833435) (lf 106113677893777)) (node (lf 11879686309) (lf 15101206733) (lf 3318163) (lf 11879686309)) (node (lf 103916265447573) (lf 140202699579599) (lf 126458870415456) (lf 103916265447573))) (node (node (lf 10403111059) (lf 35738356244535) (lf 17114718383) (lf 10403111059)) (node (lf 125906229469349) (lf 127557309087940) (lf 16980590780) (lf 125906229469349)) (node (lf 4058562945784431820814) (lf 1720468) (lf 1753174) (lf 4058562945784431820814)) (node (lf 7010591510958326464662) (lf 15504023779) (lf 7010591510958326464662) (lf 7010591510958326464662))))) (node (node (node (node (lf 141838207991812) (lf 9076653868811560468630) (lf 486445941139210276) (lf 141838207991812)) (node (lf 1243008891726479364) (lf 69823350956087) (lf 130857723297968) (lf 1243008891726479364)) (node (lf 1026915284316102788) (lf 1695949) (lf 69827176546366) (lf 1026915284316102788)) (node (lf 11745419407) (lf 51682885648454) (lf 2064508) (lf 11745419407))) (node (node (lf 13221666949) (lf 16845873339) (lf 9076870068535266164902) (lf 13221666949)) (node (lf 47832446984199) (lf 140200551833775) (lf 2056419) (lf 47832446984199)) (node (lf 100617059360903) (lf 1695823) (lf 3178773) (lf 100617059360903)) (node (lf 12953460911) (lf 16846119067) (lf 105565196386356) (lf 12953460911))) (node (node (lf 11342520455) (lf 68723839311901) (lf 2040041) (lf 11342520455)) (node (lf 846764701413179532) (lf 869299194305118384) (lf 16577650871) (lf 846764701413179532)) (node (lf 8560118009301034107016) (lf 8781650092566125265038) (lf 3211591) (lf 8560118009301034107016)) (node (lf 12282405043) (lf 69825498701903) (lf 123158187999296) (lf 12282405043))) (node (node (lf 114910844559501) (lf 106115557073053) (lf 139104127590573) (lf 114910844559501)) (node (lf 123156108116112) (lf 1630279) (lf 17114816731) (lf 123156108116112)) (node (lf 15906218149) (lf 15101206673) (lf 3252619) (lf 15906218149)) (node (lf 828761849185206420) (lf 53332622934096) (lf 139653278580836) (lf 828761849185206420)))) (node (node (node (lf 9798992004) (lf 106115288719529) (lf 1044961022799544484) (lf 9798992004)) (node (lf 99516339626117) (lf 4228341815) (lf 129757943038128) (lf 99516339626117)) (node (lf 30239321546759) (lf 5436448837) (lf 1148555360443678910) (lf 30239321546759)) (node (lf 8781505959783715618958) (lf 122609976533143) (lf 105563585773596) (lf 8781505959783715618958))) (node (node (lf 2617434119) (lf 9224227824150620029082) (lf 57731273498665) (lf 2617434119)) (node (lf 117657878806662) (lf 35738289143840) (lf 1859763) (lf 117657878806662)) (node (lf 1384489) (lf 5436465167) (lf 3162411) (lf 1384489)) (node (lf 11879686313) (lf 68725718605853) (lf 136351522422836) (lf 11879686313))) (node (node (lf 756683911430455428) (lf 68723570745373) (lf 1941613) (lf 756683911430455428)) (node (lf 4362346525) (lf 869298094524989600) (lf 16712122552) (lf 4362346525)) (node (lf 12483674284) (lf 1513254010252525584) (lf 3244363) (lf 12483674284)) (node (lf 12282388627) (lf 8523604055) (lf 138551351017536) (lf 12282388627))) (node (node (lf 7674638256168252850316) (lf 139100905971885) (lf 69826438291503) (lf 7674638256168252850316)) (node (lf 55528894341157) (lf 15503843527) (lf 68726792364093) (lf 55528894341157)) (node (lf 1433647) (lf 1761491) (lf 85771570872336) (lf 1433647)) (node (lf 34088551858214) (lf 53332488618016) (lf 139654620758136) (lf 34088551858214)))) (node (node (node (lf 2483200005) (lf 136901614280873) (lf 495453140528414758) (lf 2483200005)) (node (lf 810733704834072708) (lf 8523341879) (lf 811091) (lf 810733704834072708)) (node (lf 56628540137479) (lf 7315497029) (lf 9408965512754617893054) (lf 56628540137479)) (node (lf 35737416605737) (lf 1108007568553951382) (lf 138548935098396) (lf 35737416605737))) (node (node (lf 10134560903) (lf 33539064504349) (lf 1908967) (lf 10134560903)) (node (lf 119857237680274) (lf 106115691421873) (lf 16712130791) (lf 119857237680274)) (node (lf 468400752277356552) (lf 7449862223) (lf 3309867) (lf 468400752277356552)) (node (lf 106114751733905) (lf 68725718491165) (lf 117659958689846) (lf 106114751733905))) (node (node (lf 112710479126669) (lf 106115557187741) (lf 1639378441399271468) (lf 112710479126669)) (node (lf 6510092321) (lf 15369609413) (lf 8523849851) (lf 6510092321)) (node (lf 4094009381) (lf 123709085573265) (lf 3293521) (lf 4094009381)) (node (lf 32988906012692) (lf 140202833862871) (lf 136353804124246) (lf 32988906012692))) (node (node (lf 10134659219) (lf 9298023808194401632412) (lf 16040911055) (lf 10134659219)) (node (lf 95119098552453) (lf 15503777927) (lf 68726725247036) (lf 95119098552453)) (node (lf 4228243495) (lf 14430134419) (lf 1474612) (lf 4228243495)) (node (lf 105015777091735) (lf 123709957996704) (lf 105015777091735) (lf 105015777091735)))) (node (node (node (lf 13221568645) (lf 4228358203) (lf 9076870068535266394310) (lf 13221568645)) (node (lf 47832446984211) (lf 106115691372719) (lf 2056439) (lf 47832446984211)) (node (lf 100617059377319) (lf 15906480325) (lf 3252619) (lf 100617059377319)) (node (lf 11215908654132681342992) (lf 6376104027) (lf 125355600674856) (lf 11215908654132681342992))) (node (node (lf 11208351879) (lf 35738221977629) (lf 16712016101) (lf 11208351879)) (node (lf 103914654638229) (lf 106115557171361) (lf 17114783959) (lf 103914654638229)) (node (lf 8560118009301034123428) (lf 14966972615) (lf 3178813) (lf 8560118009301034123428)) (node (lf 1466419) (lf 6510338139) (lf 136351656640566) (lf 1466419))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 16980484301) (lf 113811198713999)) (node (lf 123705863938193) (lf 15369543813) (lf 8523833403) (lf 123705863938193)) (node (lf 12685025453) (lf 123709085556881) (lf 3342701) (lf 12685025453)) (node (lf 101716973625493) (lf 1008928926708973774) (lf 136354475212896) (lf 101716973625493))) (node (node (lf 7748434236364146507923) (lf 4362592315) (lf 16040714415) (lf 7748434236364146507923)) (node (lf 125905424130181) (lf 114362498449544) (lf 139105000063164) (lf 125905424130181)) (node (lf 11879702695) (lf 14094467220) (lf 1835104) (lf 11879702695)) (node (lf 9076653869361651925158) (lf 15436906723) (lf 9076653869361651925158) (lf 9076653869361651925158))))) (node (node (node (node (lf 1106053) (lf 106115288719541) (lf 130307497435301) (lf 1106053)) (node (lf 99516339626131) (lf 4362592303) (lf 1071986469257216176) (lf 99516339626131)) (node (lf 1026919682631049348) (lf 1794253) (lf 69827176415294) (lf 1026919682631049348)) (node (lf 16040452263) (lf 51682885648406) (lf 2080894) (lf 16040452263))) (node (node (lf 1543577607) (lf 16845889723) (lf 9076870067985174806694) (lf 1543577607)) (node (lf 118209782145171) (lf 1144019871287689390) (lf 2056403) (lf 118209782145171)) (node (lf 127005875364007) (lf 5436465223) (lf 3309861) (lf 127005875364007)) (node (lf 11879702673) (lf 1126021967331868826) (lf 117659824472116) (lf 11879702673))) (node (node (lf 9731907717) (lf 33538661785629) (lf 16712016041) (lf 9731907717)) (node (lf 423355958903881742) (lf 869299194305118368) (lf 9372063017957162926262) (lf 423355958903881742)) (node (lf 163831125229612) (lf 1712209) (lf 3293511) (lf 163831125229612)) (node (lf 12550840499) (lf 8523620447) (lf 125357211287616) (lf 12550840499))) (node (node (lf 6493974569610265067656) (lf 139101174472877) (lf 1135037413527748780) (lf 6493974569610265067656)) (node (lf 1351717) (lf 56630687948871) (lf 17114816699) (lf 1351717)) (node (lf 15906349229) (lf 1728595) (lf 3187075) (lf 15906349229)) (node (lf 846776247694688404) (lf 53332622934048) (lf 136354877866086) (lf 846776247694688404)))) (node (node (node (lf 1089541) (lf 136902151184567) (lf 1062975421309026468) (lf 1089541)) (node (lf 10537312389) (lf 69823216705591) (lf 1007715) (lf 10537312389)) (node (lf 56628540153895) (lf 6241787981) (lf 1148555360443547838) (lf 56628540153895)) (node (lf 1450033) (lf 135804653068439) (lf 117658213859356) (lf 1450033))) (node (node (lf 4764917767) (lf 1548349) (lf 66527500754985) (lf 4764917767)) (node (lf 1269787) (lf 292768064666468384) (lf 1728691) (lf 1269787)) (node (lf 26940786663461) (lf 6375989319) (lf 3195179) (lf 26940786663461)) (node (lf 106114751766673) (lf 68725987057741) (lf 138550545711156) (lf 106114751766673))) (node (node (lf 42333143965709) (lf 95507501207548606221221916) (lf 68726792429645) (lf 42333143965709)) (node (lf 6509830173) (lf 1613893) (lf 136905708339384) (lf 6509830173)) (node (lf 1417261) (lf 15101206735) (lf 3293515) (lf 1417261)) (node (lf 837769598330101906) (lf 123710025195735) (lf 123159664394326) (lf 837769598330101906))) (node (node (lf 7674638256168252850312) (lf 139100905971869) (lf 1648378493358686254) (lf 7674638256168252850312)) (node (lf 55528894275589) (lf 13893165191) (lf 68727664902236) (lf 55528894275589)) (node (lf 3288719399) (lf 1794259) (lf 123154966773776) (lf 3288719399)) (node (lf 34088551858198) (lf 15101313232) (lf 139654889193596) (lf 34088551858198)))) (node (node (node (lf 4630683653) (lf 136902151184553) (lf 468430992672604198) (lf 4630683653)) (node (lf 1237015) (lf 8523341871) (lf 811059) (lf 1237015)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 3162371) (lf 10846928735012546469894)) (node (lf 35737416605713) (lf 1108003719927611542) (lf 139648446742556) (lf 35737416605713))) (node (node (lf 11208302727) (lf 68723570860085) (lf 15638257833) (lf 11208302727)) (node (lf 119859250946194) (lf 106115691421857) (lf 16712130775) (lf 119859250946194)) (node (lf 101716168319113) (lf 7449731087) (lf 3326251) (lf 101716168319113)) (node (lf 12953460905) (lf 12839366271999406604316) (lf 123157516910646) (lf 12953460905))) (node (node (lf 112710479093893) (lf 139101174472891) (lf 16980484325) (lf 112710479093893)) (node (lf 53330676293661) (lf 13758931077) (lf 8389615707) (lf 53330676293661)) (node (lf 7315234853) (lf 15101206733) (lf 3342673) (lf 7315234853)) (node (lf 29140413874196) (lf 140202833862863) (lf 139652339056726) (lf 29140413874196))) (node (node (lf 10403094675) (lf 9298010295745849426076) (lf 16040911023) (lf 10403094675)) (node (lf 125905692598437) (lf 127008023044231) (lf 16980590828) (lf 125905692598437)) (node (lf 7449468967) (lf 14698569875) (lf 1490998) (lf 7449468967)) (node (lf 101717107859607) (lf 15101198496) (lf 101717107859607) (lf 101717107859607)))) (node (node (node (lf 10000375941) (lf 12819341499) (lf 9076870068535266394278) (lf 10000375941)) (node (lf 3691175943) (lf 140200686117047) (lf 2023651) (lf 3691175943)) (node (lf 100616656707719) (lf 13758931085) (lf 3293443) (lf 100616656707719)) (node (lf 106114751783081) (lf 4501428942933745877018) (lf 126455112319016) (lf 106114751783081))) (node (node (lf 11208417415) (lf 68723839311925) (lf 1908965) (lf 11208417415)) (node (lf 6936696433977169445004) (lf 106115557105825) (lf 17114783927) (lf 6936696433977169445004)) (node (lf 8560081976655523119240) (lf 16040714439) (lf 3277117) (lf 8560081976655523119240)) (node (lf 3691421747) (lf 53332690001999) (lf 138550679928886) (lf 3691421747))) (node (node (lf 95667176464518) (lf 106115557138605) (lf 16980484269) (lf 95667176464518)) (node (lf 123708011454621) (lf 15369609413) (lf 17114833147) (lf 123708011454621)) (node (lf 15906250925) (lf 1843409) (lf 3211631) (lf 15906250925)) (node (lf 103915996881045) (lf 1144036915530088654) (lf 139653010145376) (lf 103915996881045))) (node (node (lf 1220629) (lf 69823350956091) (lf 140203773452463) (lf 1220629)) (node (lf 125906229502117) (lf 127557309087880) (lf 16980476092) (lf 125906229502117)) (node (lf 12819243183) (lf 14094467220) (lf 1867876) (lf 12819243183)) (node (lf 9076653869361651925142) (lf 486445941139456068) (lf 9076653869361651925142) (lf 9076653869361651925142))))) (node (node (node (node (lf 1204357) (lf 101717107974313) (lf 1062977070778040516) (lf 1204357)) (node (lf 10537312403) (lf 69823350956079) (lf 130857723101360) (lf 10537312403)) (node (lf 1368103) (lf 1794255) (lf 69826371108926) (lf 1368103)) (node (lf 16040583343) (lf 47834259308566) (lf 92369446043676) (lf 16040583343))) (node (node (lf 2617319431) (lf 12550824091) (lf 1908841) (lf 2617319431)) (node (lf 118209782145159) (lf 1581121) (lf 2056371) (lf 118209782145159)) (node (lf 127005875298439) (lf 6376005711) (lf 3211559) (lf 127005875298439)) (node (lf 106114751766697) (lf 68725987057755) (lf 125356405981236) (lf 106114751766697))) (node (node (lf 11342520453) (lf 68723570810925) (lf 1908905) (lf 11342520453)) (node (lf 1318945) (lf 869299194305052832) (lf 2039929) (lf 1318945)) (node (lf 1433773) (lf 53331750412305) (lf 3162443) (lf 1433773)) (node (lf 12148170899) (lf 69825364451415) (lf 126456722931776) (lf 12148170899))) (node (node (lf 7674566190327676371080) (lf 139101174472861) (lf 1957999) (lf 7674566190327676371080)) (node (lf 55528894308389) (lf 1468220762757849094) (lf 16846119099) (lf 55528894308389)) (node (lf 15906218125) (lf 6107619411) (lf 3219847) (lf 15906218125)) (node (lf 846777897163456660) (lf 436900847076114464) (lf 138553901154406) (lf 846777897163456660)))) (node (node (node (lf 1409359877) (lf 106115288703145) (lf 1892455) (lf 1409359877)) (node (lf 12147990677) (lf 8523341883) (lf 1007699) (lf 12147990677)) (node (lf 56627600613383) (lf 7315529805) (lf 1148555359906676926) (lf 56627600613383)) (node (lf 35737416622121) (lf 1108007568553951430) (lf 123155772080156) (lf 35737416622121))) (node (node (lf 4765048839) (lf 35738222026781) (lf 66527500738601) (lf 4765048839)) (node (lf 120407060603027) (lf 35738289045536) (lf 1126035161941164210) (lf 120407060603027)) (node (lf 468400752277372964) (lf 7449731143) (lf 3244331) (lf 468400752277372964)) (node (lf 12953460909) (lf 53332555702301) (lf 139650057355316) (lf 12953460909))) (node (node (lf 86321394720901) (lf 95509714830349899919622172) (lf 68726792429613) (lf 86321394720901)) (node (lf 4362346513) (lf 178125984538628) (lf 16712007864) (lf 4362346513)) (node (lf 4094042157) (lf 1712335) (lf 3178833) (lf 4094042157)) (node (lf 1482805) (lf 140202833862875) (lf 125358687682646) (lf 1482805))) (node (node (lf 7674638256168252833928) (lf 139100905906333) (lf 1648386740299874350) (lf 7674638256168252833928)) (node (lf 10773348923201055662084) (lf 15503909063) (lf 68727664902204) (lf 10773348923201055662084)) (node (lf 4228259887) (lf 1728659) (lf 1277980) (lf 4228259887)) (node (lf 30239925518358) (lf 123709957996704) (lf 30239925518358) (lf 30239925518358)))) (node (node (node (lf 10000343173) (lf 1116994424628740264) (lf 495453140528185382) (lf 10000343173)) (node (lf 3691175955) (lf 106115691405495) (lf 679987) (lf 3691175955)) (node (lf 10847144907794660253702) (lf 3984911095072614285324) (lf 3187075) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 1108007568553853078) (lf 100066832859176) (lf 35737416572945))) (node (node (lf 13355786375) (lf 68723570860061) (lf 16712016103) (lf 13355786375)) (node (lf 1286173) (lf 106115691389105) (lf 16712130743) (lf 1286173)) (node (lf 101716705222793) (lf 4058707078566841466894) (lf 3178801) (lf 101716705222793)) (node (lf 11879653521) (lf 1826911) (lf 125356540198966) (lf 11879653521))) (node (node (lf 112711552966797) (lf 103916399665309) (lf 15906676941) (lf 112711552966797)) (node (lf 53330676293649) (lf 1876165) (lf 8389615675) (lf 53330676293649)) (node (lf 7315365933) (lf 1712333) (lf 3178845) (lf 7315365933)) (node (lf 32988905898004) (lf 140202699612375) (lf 125359358771296) (lf 32988905898004))) (node (node (lf 12013707411) (lf 1564735) (lf 17114718415) (lf 12013707411)) (node (lf 99517145063557) (lf 1035945575865442438) (lf 139105000063164) (lf 99517145063557)) (node (lf 7449600047) (lf 1720516) (lf 1572928) (lf 7449600047)) (node (lf 105015642742935) (lf 6913040483) (lf 105015642742935) (lf 105015642742935)))) (node (node (node (lf 11074117765) (lf 12685107379) (lf 8781695141208057757862) (lf 11074117765)) (node (lf 5838659591) (lf 140200686117039) (lf 2023635) (lf 5838659591)) (node (lf 127005875314855) (lf 15906480269) (lf 3326211) (lf 127005875314855)) (node (lf 11879702697) (lf 16846151899) (lf 139649252048936) (lf 11879702697))) (node (node (lf 13355901063) (lf 35738221912093) (lf 15638241449) (lf 13355901063)) (node (lf 720662262378037388) (lf 106115288670369) (lf 16577781975) (lf 720662262378037388)) (node (lf 8560118005452542083208) (lf 16040845519) (lf 3227973) (lf 8560118005452542083208)) (node (lf 3959857203) (lf 69825498701911) (lf 139650191573046) (lf 3959857203))) (node (node (lf 113259362508934) (lf 106115557138589) (lf 15906480301) (lf 113259362508934)) (node (lf 123708011454609) (lf 13758931077) (lf 16980599003) (lf 123708011454609)) (node (lf 12684992677) (lf 15101206673) (lf 3285391) (lf 12684992677)) (node (lf 846777897163571364) (lf 1843297) (lf 126459138850916) (lf 846777897163571364))) (node (node (lf 29139004465171) (lf 35738356211759) (lf 1144045712428351662) (lf 29139004465171)) (node (lf 125906229436549) (lf 127557309071496) (lf 2089087) (lf 125906229436549)) (node (lf 16040468655) (lf 1605780) (lf 1884262) (lf 16040468655)) (node (lf 9076626847213796245654) (lf 486445941139456036) (lf 9076626847213796245654) (lf 9076626847213796245654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x32c2f7c2810555 0xb941de83828be3 0x7e425082008be7 0x8060e181fc83f3) (w 0x17d604580f703cd 0xa4c2fbc4d30a09 0x57c0b080bc8bf3 0xa6414f814a8bf7)) (q (w 0x17f624785048533 0x17fe25d83d9071d 0x1072300c3c50bf1 0x2d2301c4a10956) (w 0x88605f80c30442 0x1816282849103d9 0xde2303c4970709 0x6f40f64609894a))) (q (q (w 0x13d2306c0a10c17 0x134c278460f89ba 0xe4424f83968c23 0xe5e1e882e90723) (w 0x184e04882d906f5 0x13e230ac3f70821 0x110c267461789ba 0x186e22a860e8c33)) (q (w 0xfb230ec5670a91 0x98430b461f86ba 0x188e2c185850c43 0x112426746258aee) (w 0xb5c22a84068893 0x15c410585768c4f 0xbbc1ca46298aea 0x18b624785008c57)))) (q (q (q (w 0x83c2bb462f8706 0xb441bb46318ae2 0x18d626e84f68c67 0x112231bc2830a09) (w 0x10a42eb46398426 0x18ee168837e8baf 0xfd231ec1b50595 0x6f40ea463f86ba)) (q (w 0x190e22a84fc8c83 0xc0429985590a99 0x4740ff4645828a 0x2240e381e08c8f) (w 0xcc419a862e8c93 0xcd60da82c28663 0x79a317c2f10015 0x98427c464b81e2))) (q (q (w 0x193e11684f88c9b 0x14d60a285210a69 0x1002328c4bd03f9 0x9b427c4653892a) (w 0x195e270814a8cab 0xdfa32cc45b09f9 0xfa232dc2d1010e 0x46c0fc465d877e)) (q (w 0x1986150814a8cbf 0x1412331c44b09f9 0x12b40ff466589b2 0x14cc0a24667893e) (w 0x10e409081408a67 0x19ae19e847e8cd3 0xe92336c31b0901 0x122a057c375015e))))) (q (q (q (q (w 0xe121bac45d0356 0x130c0ff466f8bfa 0x111c0da81408ce3 0xec412484f08ce7) (w 0x19de0de81d28ceb 0x102a33cc28303d5 0x6f40f5467b85ae 0x19fe24884f08cfb)) (q (w 0x1572340c27703d5 0x11b430ec3010c3a 0x1a16072812e8d07 0xaba343c4910c6d) (w 0x1a2e06986898512 0x1462346c4dd0a11 0x1a3e001852f0ac6 0x96612c826b0295))) (q (q (w 0xffa348c1bd03a1 0xefc1c14693891a 0x1a5e02980668d2b 0x96e12d826f0295) (w 0x1ea28fc5210a3d 0x39c0974521838e 0x1a6e0e4814a8d33 0xb1234ec2930a09)) (q (w 0x574240469f852e 0x120423286a18912 0x1a96272814a8d47 0xa259c4b30991) (w 0xb0a28cc51b0a32 0x119228dc18102f6 0x1a9e24184890632 0x77a354c31309d9)))) (q (q (q (w 0x1a3c0a246ab8386 0x14be29781448d1f 0xc02356c48d07f9 0x9440a5454b8a96) (w 0x9a412b814a8d5f 0x1ac60af81e084af 0x1aaa0b4c05102d1 0x118c20446b38412)) (q (w 0x124624885048d6b 0x145628b85150005 0x8aa28bc0950711 0x137428546b78392) (w 0x1aee03e83788d73 0x1aa35ec2e10815 0x134c33a46bf80a2 0x1b06170837e8ceb))) (q (q (w 0x1b0e1b781cb095d 0xe4a362c0cd07c9 0x89c25746c786d6 0xa2428242278452) (w 0x1b260cb82b08453 0x1aba365c48f0705 0xb341bf46af84ba 0x8a61e582288d9b)) (q (w 0x754367c49507fd 0x122418c84828da3 0x1c00280aa8633 0x1b5623e814a8da7) (w 0x130c05283730729 0xa741e9850c8daf 0x98c0a546d98986 0x11ac322425384a6)))))) (q (q (q (q (q (w 0xfe420e46db88d2 0x1b7e1e585f88dbb 0x94a370c1a30591 0x1b8e16482cb0536) (w 0x68c0a582530d3d 0xfd234fc6e3035e 0x112c27b46e386aa 0xa6c0d7814a8dcb)) (q (w 0x1b9e16282cb052e 0x52a374c12503f5 0xa740fd46eb852e 0xb3420046ed897a) (w 0x13de22a84f68ddf 0x142a378c0370841 0x1bce25c84250946 0x122237ac4ab03bd))) (q (q (w 0xa37bc43d06ba 0xf341c8451f8a3e 0x1bee09381fe8df3 0x1982152c21d0549) (w 0x6140fd46618546 0x8040c081fe8dfb 0xfdc20941818386 0x1ba626086e88dff)) (q (w 0xa92380c4c10401 0x78a0c0c2010302 0xfdc20a42a58d62 0x70c0c081e08d63) (w 0xa7425e82008303 0x1c16352850a8e07 0x78c1bd82d70205 0xd7421982fc8e0f)))) (q (q (q (w 0xd401d80648e13 0x115c169840680cb 0x99412a814a8e17 0x51c0a482748e1b) (w 0x1c4626985028e1f 0x8a2384c2f30e11 0x11e4352471389a6 0xb2a38ac5110a1a)) (q (w 0x103238bc25d035e 0x144238cc4f50946 0x17da287c50f0936 0x58408145118796) (w 0x12d4264401f803e 0x1c0e102870282c3 0xcc2334c0430cd1 0x147400143318792))) (q (q (w 0x147629581448007 0x512295c52d0289 0x151c18041458a62 0x14c62a483008a5b) (w 0x1472180c54d0601 0x1594296451d8aca 0x14ae2b3852a8a5b 0x14a2298c5670a61)) (q (w 0x158c29f45298ac6 0x5162af81448a7f 0x154a2a2c5590a89 0x156400145478ab2) (w 0xc062ac83008007 0x18322a4c0e70da1 0x39c201454d8502 0x39c32981d08aa7))))) (q (q (q (q (w 0x157e1ea83088ab3 0xdbc2b1c2d90015 0x164a2b2c37906fe 0xbfa2b3c23b047a) (w 0x194e1ae843d05ae 0x1b4614080a103d9 0x157a38dc4c10841 0x59427c455f879e)) (q (w 0x1c7e149860c8e3b 0x1394152827303c1 0x19843284273894e 0x1c8614482aa8ca3) (w 0x1c8e1ae844705f9 0x2a392c0f703c5 0xfb2333c667023a 0x1ca61ea872786a2))) (q (q (w 0x1072395c2430be1 0x1baa396c471023e 0xb2c16281a1035a 0x6b614d82c88343) (w 0x7fa375c2cd06f9 0x840ef472f80ca 0xffc24684ec8e63 0x13e40ae86568e67)) (q (w 0x1374286415d89fa 0x840b181028caf 0x13e425381df03c2 0xee433241df89fa) (w 0x1cd625283948ccb 0xf9239bc10d0dfd 0x81435543bb8776 0x1cee1eb83088e73)))) (q (q (q (w 0xde239ec4e109f1 0x1d061b5873f811e 0x17fa3a1c10d0829 0x42c0f745ff85d2) (w 0x1d1610281fc8217 0x9323a3c28f0a09 0x135c278424d8a76 0x144a29dc23709af)) (q (w 0x5c428147498976 0x5c4283474b82de 0x70c10c474d82de 0x153a3a7c1e703ca) (w 0xe3a2a7c34b0a5a 0x114a3a8c4bf05de 0x147c2a0445382a2 0x78228fc015059e))) (q (q (w 0x1c523a9c1c3040a 0x81414e82c304ba 0x1d5e24a84148eab 0x29c3acc0a50015) (w 0x1d760a784f28eb7 0x13b226bc23109ad 0xc2e226830b0d5a 0x1bfa016c02d0829)) (q (w 0xffa0b6c17102da 0xccc20846ad87ee 0x9843a9475f865a 0xb6015802c8ec3) (w 0xff23b1c4710911 0x98435543fd87ee 0xc542014765840a 0x14d42ad44038622))))))) (q (q (q (q (q (q (w 0x136c282445388a6 0xfdc016455b84fa 0x1da611682aa8ecf 0xf0c1f483290a01) (w 0x1db613e82aa8ed7 0xaaa3a2c1c30e89 0x1d7213dc23104f6 0xa14157475d82a2)) (q (w 0x1dc61e285f68edf 0x140a3a2c4c30e89 0x11dc346477389b6 0x9ac22e86348eeb) (w 0x1dde2b0846c8c6b 0x10723b6c2310ed9 0x1c523bcc475024a 0x12f414e8755035e))) (q (q (w 0x1dee25683788eab 0x1c1a3bec44d09d9 0x184c0e38089054a 0xbc40538394838f) (w 0x2241bc47078986 0xd5c16882fa8eff 0xe541eb80330612 0xdac25d85ff071e)) (q (w 0x134c31b45ff85e2 0x1e062ad86448c6f 0x7b23c1c4e109f5 0xa6438a46878d0e) (w 0x68c14c87048e2b 0xfdc2004705835e 0x97c04787528f0b 0x10cc23883188ea7)))) (q (q (q (w 0x1d4218cc4710e0a 0xca42a7475186d6 0x1e261a483ea8f0f 0x52a3c5c3b107c9) (w 0xc223c6c1af0346 0x7c05e478f85d2 0x224005479183ca 0x1e561b586128f27)) (q (w 0x1a1a3cbc2d505fd 0x6c17c46878506 0x2241bd401b85fa 0x133622184cc8f33) (w 0xbea398c73103c1 0x110c264479b8066 0x140225ac4b50f3b 0x11dc351479f89a6))) (q (q (w 0x1e8e22d860e8f43 0x1e96047825703c1 0xde2258c4b10991 0x126c24f84f903b2) (w 0x1dba3d3c4c9099e 0x5b4157476f8322 0x1d7e3af83e882db 0x10423d4c02f05cd)) (q (w 0x1d7c3d5c329064a 0x1eb608d81fa8ebf 0x1cb23d7c3d7071d 0x8f4277472d886a) (w 0x2d603c80b48f63 0xbda1a4c34907cd 0x12f435c47b38676 0x1ede22a84f48f6b))))) (q (q (q (q (w 0x954386878d0359 0x130437d42558dce 0x12e423887048df7 0x1bc601a86f08e0b) (w 0xb123dcc4570915 0x10223ddc7170532 0xfa23dec45901fa 0x1f0606987bf8782)) (q (w 0xe5237ec1870df9 0x2443c947c386d6 0x1f1e01e81288f8b 0xdda198c331066d) (w 0x5ec094433785ae 0x1f2e1ae848a8f93 0x1d76120875d0561 0xdda1f9c35d07e5))) (q (q (w 0xf0436247cd85b2 0x23416c837e8d8b 0x1f461b183f08f9f 0x142220dc2eb0835) (w 0x17c23e9c4b908e2 0x6f424c47d5847a 0x15602a82208933 0x1f5e23b83d50a1d)) (q (w 0x1e123ecc3c107c9 0xb5c1bd478581ce 0x1f6e0b1810086f7 0x13e225fc4bf0c55) (w 0x137432a462b84ce 0x1f7e1b587cc8fbb 0x12ca3f0c4430961 0x65c1574437886e)))) (q (q (q (w 0x1f8e23384108967 0x1f961c7803f0725 0x1f9e14080d3055d 0x18ca3f4c3bf0c6d) (w 0xd3c17f47eb86d6 0xfbe1aa83ee8fdb 0xde23f7c1b50915 0xdac25f47f186de)) (q (w 0x1e0e22a87828fe7 0x13d23fac36d06f1 0x1fe61bb87f7894a 0x120a3fdc34f0911) (w 0xbe23fec48b0672 0x11ec24147ff85ae 0x200e13b82029003 0x101a402c3710725))) (q (q (w 0x1f6c20348078952 0x202625487db8816 0x7fa405c35d05fd 0xf543ba480d823e) (w 0x203e29481188eeb 0x1e82408c23d0555 0x7ba3d0c30306a2 0x14c05f48138c0e)) (q (w 0x205e26081fa902b 0xbfc19e803705ed 0x12e4211481985f2 0xa44322481b88e2) (w 0x5d408a428d851a 0x1ed240ec411082a 0x8740a547b58cc2 0x207e27c84f502ca)))))) (q (q (q (q (q (w 0x1ebe25d83710f5d 0x91c0e8815509e5 0x7bc01783869043 0xa2433748238146) (w 0x24439248258796 0x191e05386468e4b 0x209e12180cb0555 0x8ac08e80790155)) (q (w 0x70c392482983f6 0x49436e4725840e 0x20ae22583fe8dbb 0x1812316c62d0709) (w 0x12e435c46058526 0x1402417c471105b 0x1862418c4d3077e 0xdbc0e342118422))) (q (q (w 0x1abc14c86e0838f 0x1fea370c7bb0e2e 0x3cc0a1447788ee 0x1eee0e481fa8e2f) (w 0x1b32331c22d0cc5 0x11e438646cd80fa 0x20ce268864e8ff7 0x1dac192848f0d29)) (q (w 0x1b7626086dc906b 0x122c41bc33908fd 0x99c32c48398906 0x20ee06e863e8cb3) (w 0x1bfa358c4290d61 0x12e439646ff8852 0x191e26186468e5b 0x9ca40ac0db1029)))) (q (q (q (w 0x33c3b7427389ba 0xc6625c83188edf 0x1cda3bec30d0ef9 0x127421147378856) (w 0xc34185441f883e 0x10b421785de8617 0x177e07386408847 0x1d92060c31d0181)) (q (w 0x182432a431d81e2 0xb43474655811e 0x7440b7821b00e2 0x19f40f7812f03aa) (w 0x742016c10d037a 0x6f4016812f029e 0x3c0ea402d821a 0x10ac09881bd005a))) (q (q (w 0xb607383f7021a 0x14fe2a5853f059d 0x7ba076c0ed03a9 0x434409483d821a) (w 0x1e9e22187a6907f 0x12ba1afc35f07e9 0x13f2420c4dd097a 0xde2421c45d04d6)) (q (w 0xa4c33748458f8a 0x15aa423c0a10796 0x10922b5c0cd01a2 0x7c236ac4b90daa) (w 0x1912424c2930142 0xf92425c3c70792 0xd2a186c3e9061a 0x14c43228551032a))))) (q (q (q (q (w 0x16dc21485b8832b 0x16de06982aa8aa3 0x564242484d8512 0xc292448582c6) (w 0x14a408a40ef81de 0x3543c541158a5e 0x14a606c82c68a4b 0x1e2e0f784950825)) (q (w 0x9dc14e860d0ae9 0x130c0528392909f 0x39c0ea485186e6 0x1fee3fd86b890a7) (w 0x19a40a080470015 0x6409d46698872 0x155c1da48558282 0x4c07743b58a5a))) (q (q (w 0x1aaa077c1d103a6 0x5c423641d3840e 0x194408d869a88db 0x1984289452d83f2) (w 0x1946260880c8aaf 0xb641bf801705f5 0x215e0868698901b 0x1f1e0fd87c703f9)) (q (w 0x142a424c10d1091 0xb8c28b48598972 0x26c1c245178406 0x8c03a800a8137) (w 0x1d624881ea8047 0x7ea0f5c6ef06f9 0x55c1ff46ef8386 0x10ac42b415382a6)))) (q (q (q (w 0x4343ab867890af 0x1d5e063863e8cf3 0x13ba42dc3b700e9 0xe9c36d485d89a6) (w 0x218607381d090bf 0x402072c0e503ad 0x6fc0e848638042 0x219e04a838490cb)) (q (w 0xf0e1e184690a01 0xa1e143827d0a65 0x1912360c08d0d81 0x181c36848698652) (w 0x1e22303c3c10142 0x5dc2094789875a 0xd1c322486b82e6 0x35c259476f8ede))) (q (q (w 0x1ac4197846e90db 0x21be22784ee8d63 0x77a438c02f0261 0x51429e487384c2) (w 0x160a0a2c14f049e 0x15cc2c2856f0fba 0x10cc1ae82f8849f 0x1f761e783088a7b)) (q (w 0x15ca407c80f0a5d 0x49c21046238c46 0xa5c14d814a90eb 0x4ca43cc1fd10ef) (w 0x206a007c00f0026 0x136c3a3481b8866 0x15cc3b085748e8f 0x136c10d85048ec3)))))))) (q (q (q (q (q (q (q (w 0x21ee25e820289b7 0x16b2432c23510c9 0x16b62d785a70c36 0x1c622d7c81b0afd) (w 0x1154321822d01ca 0xa6014887081cb 0xe1c01580250261 0xa7432b40258052)) (q (w 0x11c442c4029897a 0x12f414e850c870f 0x105e08684169037 0x40242cc4a3080d) (w 0x8142ba410188c6 0x93628e824c88c7 0x6b2438c4590811 0x6b631e870d036a))) (q (q (w 0x14b40a581c91051 0x111c3e5452d897a 0x1eb633087ac8c7b 0xa8c33082570c95) (w 0x20a606785688c97 0x21f60cf81ab0295 0x15da07cc0f903a5 0x69c29646238c46)) (q (w 0x14b614e82c3033a 0x195c35c833f07b5 0x214045800a8caf 0x111c24440858ade) (w 0x3ac0e8487f86ba 0x6ac24142398472 0x1942440c43508e2 0x5cc08b46518386)))) (q (q (q (w 0x140c23682a8822f 0xfc61a883f088db 0x1edc21f845510b1 0x2154082813a90b3) (w 0x2216151881e9107 0xbee1aa82d505f5 0x70c15288790301 0x5dc0ab824c8303)) (q (w 0x3d607a86b482af 0xb02126c4750839 0x3c40a540d981b2 0xb060f081e7038a) (w 0x94c13184790d4d 0x1ad6233841e84c7 0x122a443c0d70695 0x44c347488986ae))) (q (q (w 0x1ad617186b49117 0x14b2126c24d0295 0x13e2296c20b09ba 0x5f40ae488d84b6) (w 0x13f42258552911f 0xfdc07383fe9123 0x7ec28d87c69127 0x75c3318548912b)) (q (w 0x225e22084c88cc7 0x168a44cc45d0531 0x11cc24447a78f4e 0x101c080840a9137) (w 0x20bc44c84828203 0x102a44cc70508e2 0xc2207fc2db01fe 0x137c3c682d30ffa))))) (q (q (q (q (w 0x13dc3c184a3080e 0x11f441642db88aa 0x1e0e217857c89ef 0x13da3fec4331131) (w 0x13de38682650532 0x21da16dc43d05b5 0x46c441431d863a 0x1174440482d8416)) (q (w 0x220e1a7889a9103 0x13f444cc45d0295 0x13e425184e10ef2 0x106e239841a9137) (w 0x9bc239c4790f69 0x10ac356426f84b6 0x1ed614182aa8d5b 0x1b235ac1070d69))) (q (q (w 0x874138489d81b6 0x57e0af840c913f 0x1e12328c2070ca1 0x13043bc47858856) (w 0x106e219841a8ef3 0x155a0a8c15108a5 0x37434f4453897a 0x6b610581ac8aaf)) (q (w 0x224a325c2070c95 0x1dec0f0469f8856 0x98a3bdc26d011e 0x138444c426384ce) (w 0x96c449c4f909fa 0xd3c23d84889133 0x228e40c84809143 0x132e25b820d0995)))) (q (q (q (w 0x1cda452c0d50add 0x964160473788ce 0x166c214859c8583 0x1e0c2b8459b8846) (w 0x18d4330882e8b3b 0x167c21685e88f07 0x20bc4408660914f 0x169c21485a89103)) (q (w 0x175e2eb85d88b4f 0x119c10182770a0d 0x254210841f0956 0x130434a838505c6) (w 0x10a42bf4421877e 0x1cf40a545d98afa 0x128c27c469584b2 0x198e07386628e7b))) (q (q (w 0xc22013c0270231 0x10c4313411986da 0x841bf462787f2 0xb5c33d81011153) (w 0x1fc2080c3f90862 0xa42c247f1810e 0x682014c3b7077e 0x3442b7856904ce)) (q (w 0x12220d0c0c7019a 0x22a435e48ab88ea 0xaf445542e185c2 0x18fc219889b0e1a) (w 0xd7a35ec4c106ba 0x10cc44d435f81be 0x1c7430748a98982 0x68c163471d89ba)))))) (q (q (q (q (q (w 0xfa244cc2671132 0x1c743304835906a 0x8b445448ad905e 0x13c04680c2915f) (w 0x22ce04983789163 0x137c1b686c30f9a 0xb1444782ca916b 0x39c080857c858b)) (q (w 0x22bc2b8857303ae 0x5f40a541018aea 0x107c301851682fb 0x17f4280827708ce) (w 0x13041df8421091e 0xd9c26c839c8597 0x914299439d878e 0x13dc29643c78466))) (q (q (w 0x100600884008843 0x136622d87f70c65 0x10d444d822d0e41 0x4043ab85750982) (w 0x1406440858489ef 0x15dc2ba810109ee 0x47c21a82ca89ef 0x15ec2ba85010a2f)) (q (w 0x21da27bc10109ee 0x72c1a281fb06ea 0x6d40d086690cba 0x130421c86bd0af6) (w 0x10842c2820b023e 0x4042ba84f70702 0x68635a862c8203 0x12941b7862b0125)))) (q (q (q (w 0x108616b833706fe 0x15da27bc8470201 0x4062b981010a9a 0x40427b87fd0b09) (w 0x13de25483788203 0xc22280c0db0fa1 0x37416242dd85ba 0xc141ed42c584ce)) (q (w 0x12a437843db8606 0x10cc1bc8709093e 0x15ec080807d0aca 0x145429180828203) (w 0x26e1b4809a8a2b 0x1e1a1b4c70d1151 0xc3443685070cca 0x15dc06982890f82))) (q (q (w 0x10cc165812506d2 0xda61df85170ae2 0x4041b4871f0ae9 0x19f2080c5730b0a) (w 0x402084c2910212 0xebc3224291915a 0x1ff4368857686d3 0x15cc1488575037a)) (q (w 0x28434341018202 0x28c08542918796 0x42e11685588147 0x1baa1d7c6cf10c1) (w 0x14b6331855900fa 0x39c2ac86cd03ad 0x18b629a87768c07 0xf1c03f80810005))))) (q (q (q (q (w 0x19760de8860878f 0xb5c21e880706f5 0x204076466988aa 0x75c0e0851e81db) (w 0x1ad61b683768383 0x1fec24f86bb0ced 0x185c11682650532 0x1b360de883c8d7b)) (q (w 0x15d235ec6bd0aed 0x99414c87fb097a 0xb341fe46cf8c2e 0x1af436746d18896) (w 0x28441f46bd8aee 0xd9424981ea8d9f 0xddc2d386d083d7 0x127c30d85ad0c1e))) (q (q (w 0x9942d482990ff6 0x185c3fe84e904c2 0x6d410782c28b4f 0x16b61b684ae8b53) (w 0xfec138821f095d 0x195c1b6861b0e3a 0x13e444684dd105e 0x9c626e86b908f2)) (q (w 0x1a3a30dc4610611 0x137c16e468f81d6 0x18fa35cc7b710b2 0xb342a946d18576) (w 0x1294225837d0dd7 0x1bc611684f909fa 0x42432080a3078d 0x20ac27a43c7837a)))) (q (q (q (w 0x14b443084a5092a 0x198c03e86f101ce 0x1bc625283768a5b 0x16042be842f0a59) (w 0x1f4072471f8ae2 0x218c1be40e586fa 0x1984138440d881a 0xf3c30f4757897a)) (q (w 0x1e1e1e787d28eef 0x18c643982a70c61 0x122421988490afd 0x1a543c6835108f6) (w 0x138443984630612 0x116c318864d09be 0xd46421826109fa 0x1e8c39487770611))) (q (q (w 0x1a5223dc58508b7 0x210c2c2857508e6 0x18c6386889288e7 0x3d443e88010295) (w 0x10fc22a84a309c2 0x2403b856481eb 0x137c1b684af039a 0xf7423a83fb098a)) (q (w 0xe040f4861f10fe 0x13fc3188149036a 0x6d4223882c80ef 0x1dc2ba4149828e) (w 0x1f7203bc6310292 0x187c2c281cd8f46 0x57412d80e0898b 0xcfc43f819f036e))))))) (q (q (q (q (q (q (w 0x1ae20aec63f0c3e 0x1cc04940f581ea 0xcdc393811884b7 0xd561aa83ec8233) (w 0x138616e861b0ff1 0x3a2b2c8430d29 0x136c04d8515028a 0x28c1df8109078e)) (q (w 0x147c448400f837a 0x112c1d7409b861a 0x39c27c860f045a 0x42a051c42f09ba) (w 0x94038809b0a3e 0x198c03e81eb070a 0x26e073842f061a 0x168a051c0a30b09))) (q (q (w 0x15c405185850b4e 0x73c2d385768147 0x2182051c0a30b0a 0x13a40de85df001e) (w 0x15ba007c0e7085e 0x15d414d80cd1132 0xefc04d80c70c62 0x77a007c00f0aee)) (q (w 0x3c2b9826108c6 0x28c2bb88470ae2 0xa4c050866e801f 0x15ec007857c8147) (w 0xe044428270801f 0x165c25e84dd054e 0x34c04d40cd8b3e 0x73c2a680cd0782)))) (q (q (q (w 0x16b432b409b801e 0x1e0c33083fb0213 0x137431a84bd0386 0xe042cf8597019a) (w 0x42e3ab85a0819b 0x16e42a783f70ebd 0x12f40e18108828b 0xea40a2410989ba)) (q (w 0x20bc1fd81090b12 0xf941868277032e 0xf043e082ab0562 0x1954217838101a6) (w 0x1c7427c822d0216 0x42626e82a70702 0x1612085c0d30fb1 0x26c30380cd0212))) (q (q (w 0x4b437f409b801e 0x20cc11440cd8d5a 0x3c04d884d0213 0x220a007c57b0afa) (w 0xb5c206409b8866 0x128c252826504c2 0x4b622a87b70c86 0x1edc25282d701c9)) (q (w 0x1c640ee837c81cb 0x3942b9414585ae 0x1edc32184a5028a 0x3e00780e588aa) (w 0x4ba0a2c1a50295 0x13e2013c133004e 0xf7c00741338de2 0x21840e08558832f))))) (q (q (q (q (w 0x221c1f141a581ce 0x1d340ca41c187ca 0x1d1c144868b0cca 0x120c19c86b883bb) (w 0x115421f81b50fde 0x99613c852a83d7 0x13fc27486bd0c45 0xefc05143398c0e)) (q (w 0xce619c85850147 0x111c31883751059 0xfa41a281eb036a 0x65c2bb8029039e) (w 0x19ca014c3390aea 0x2c08e81f90066 0x1d8418e87250112 0x4ac31485770ae6))) (q (q (w 0x22619c8575032e 0x22401480c704a9 0x65c09586290aee 0x9c2014c3390aea) (w 0x185c38e826f113e 0x15d41ef8381097a 0xa40e782a70672 0xc340ee83e88113)) (q (w 0xa40448585106a 0xd9443386668113 0x65c1fd86c31082 0xce42ba84bd09ba) (w 0x9ac3d6825883bb 0x7ae25e81c3040e 0x3c408f8661102d 0x7ac07c81d303ba)))) (q (q (q (w 0x70c0cb8725040e 0xb020e9c3390aea 0x7e432f811d0f26 0x20920eec725040e) (w 0xab20eec1dd012a 0xc340ca86db047e 0x141c2f9846b07d2 0x77413b86650bfa)) (q (w 0x1dec2b780290ab6 0xce42ba8197040e 0x2242b981d30b0a 0x77428b857e83bb) (w 0x161419c8575032e 0xf04044857303a6 0x16a2014c02901a6 0x15fa044c261063a))) (q (q (w 0x10a42e241978202 0x67c45541d38b8e 0xdbc3bf41dd8aca 0x15f4296857283d7) (w 0x22841ee42558ae2 0x193431081a309be 0x9ae2cd825484b3 0x13a42bb83510c45)) (q (w 0x3c2cd8255039e 0x15d43da847a84df 0x31c10c81df045a 0x9bc13582a70c7e) (w 0x396072800f098e 0x228a0afc15f0819 0x9ae22a82d7087a 0xe04007835d04de)))))) (q (q (q (q (q (w 0x11cc084872084df 0x166c13782550213 0xd7431f80c704d6 0xe0407281e9001e) (w 0xbfc01b82f8801f 0xa6014857a806f 0x22840e680770b09 0x6d4223861f04b2)) (q (w 0x131c1c085770c62 0x131203bc029001e 0x223407040e582ba 0x134443f819f036e) (w 0xa9c283822908ce 0xa2430f83b70c7e 0x1dc153800f01ca 0x3d43db40778052))) (q (q (w 0x16e2007c077001e 0xa5c35b40778be2 0x3d6080800e81cb 0x1a720aec47b0051) (w 0x21cc26884630796 0x13a431285770c9a 0xa440ae41cd81ea 0x31c0e680f50212)) (q (w 0x772084c0290c7e 0xa4007843906ba 0x1bba014c10901ea 0x3d608f82070982) (w 0x3a084c0710a29 0xe3a007c0290c4e 0x834267402986d6 0xc9c249838282bb)))) (q (q (q (w 0xf3430f41cd8f56 0x1c343db814883bb 0x8a626f864d09f2 0x95619b83fb1169) (w 0x95212cc1dd0af1 0x193412c810106da 0xcdc38f425589be 0x966326800f0b56)) (q (w 0xcdc16683fd0b9d 0x16642e8842d06ee 0x13d422582590ba6 0x95424f84c10452) (w 0x7760ee84df0996 0x772114c3cf1035 0x18c20eec4df0c56 0x4ca0a4c0890292))) (q (q (w 0x1d9413084fd080a 0xd3419d880c84ab 0x46618181190842 0x9660ee825509c2) (w 0x132c135c00f0b01 0x81412a887284df 0x51c25f812884ab 0xdcc052887903fe)) (q (w 0x15e40e580090986 0x1f7c459427184de 0x9c4162857906d6 0x2a138c25504de) (w 0x1fac383878f0dae 0xa460ee836b0fbe 0x16941bc807d0cc5 0x173c10685d3085e))))) (q (q (q (q (w 0xb64459429786de 0x1b4427c8133094a 0xa442cc82971076 0x9be137825504e2) (w 0x13f425184a502bd 0xb74184846109ea 0x77412a826f0232 0x1c3208cc2590292)) (q (w 0x52610582b50cbe 0x153a0afc49b0e69 0x29403d41918322 0x213203dc3730396) (w 0x7243c641dd847a 0x9663e382c904ab 0x1f6a137c0730155 0xa0c28142718876))) (q (q (w 0xa5e19686448523 0xab620987a90821 0x1f9210ac2150891 0xf343f242b587a2) (w 0x81c08e81388583 0x1c0c01e86ec858b 0x5b216ec1c3040a 0x21820b6c3f710d6)) (q (w 0x35c364431d8cfe 0xfdc215875e8673 0x5640b18838869b 0x8f43484351828e) (w 0xdce34d887886cb 0x2f21bac2770c15 0x1e6205ec07300f2 0xc9c1a5437d86de)))) (q (q (q (w 0x20121a5c3eb07ca 0x33c2594385879a 0xf1e22f8888875f 0x1521efc4410ffd) (w 0x6240304055860a 0x101625b879c8313 0x1a8a206c0050125 0x11fa210c6330e6e)) (q (w 0xb0a215c4810346 0x10ac245425584aa 0x10e61ab87b88857 0x62221dc39f095d) (w 0xa2428341898682 0x6e42944341878a 0x13b40ab879e8373 0x134c2fb86110436))) (q (q (w 0x72c05281fe82af 0x24206443f8986 0xddc01183a4881b 0x207c0c3868c8047) (w 0x1fca1d2c4dd0a1a 0x732220c2d90eb6 0x56c0be41cd864a 0x44167415b843a)) (q (w 0x130417988748023 0x7840fa852082fb 0x61c101421d8386 0x112626081250dba) (w 0xcf619e870b0611 0x102418d841b0611 0xcf420e431b8816 0xdbc25784e70e36))))))))) (q (q (q (q (q (q (q (q (w 0xcf626083f90386 0x1cc38081db0635 0x139c112833d043a 0xdbc25782270446) (w 0x8760e183f90982 0xfe409287bd0295 0x76c4384223843a 0x1cc22481ff0296)) (q (w 0xfe4111821d0386 0x5940f241db8982 0x76c12680fd0812 0xfe4260821d0446) (w 0x3fc00541db8386 0x5f60ed83f902fa 0x76e26082f510e9 0x5f210ec35b1139))) (q (q (w 0x139436a417d8862 0x89605386fa8447 0x5c4199839b0d05 0xc5415485050a06) (w 0x8f430884d30f62 0x5bc187864482e3 0x135c15882ab09e6 0xc5430e416f8eba)) (q (w 0x134c30884ef08da 0xccc26984f10736 0x7ba113c7110bee 0x144a08bc1ed022e) (w 0x7b6268848d0fc6 0x9362fb81770f3d 0xb02114c4e30451 0x10f421c42c186e2)))) (q (q (q (w 0x156003805485eb 0x20b2111c4a30445 0x6440ca431b828e 0x179c21485e08323) (w 0xcf61ae8762832b 0xdc60da820b0275 0x1eea1fcc4e30f0d 0x11dc18444098cc2)) (q (w 0x19b4351440b8b0a 0x10e638287628863 0x128c352817b0839 0x554348417b8972) (w 0xc820aac24710ba 0x21dc0fd444988be 0xca43164455840a 0x1e7c1f186db02ee))) (q (q (w 0xc9c3cf44618bee 0x51c23f446b8652 0x1a8c31e833f08ca 0x10dc39183df026e) (w 0x132424f863306ba 0xdb419b433f888a 0xf7e0238716866f 0x146a07dc0fb0285)) (q (w 0x2540f8446d8e1e 0x11ce33c82e30722 0xff223bc1c30ce1 0x90415843fd8852) (w 0xc7c23241938326 0x54c42e416782ce 0x2e40ab4153889e 0xe9c1ce83e50c22))))) (q (q (q (q (w 0xefc12640b9877e 0x1bc018818882af 0x936028848700d6 0x1f1a16fc2df06fd) (w 0x6c40a2431f8dfa 0xe760238796828b 0xfaa23dc4450961 0x5be1d8824302de)) (q (w 0xeb41f1830f09d9 0x1ae029806a861f 0x147207dc04701f5 0x3540b744af84fe) (w 0x434216847282df 0x190c0ef442d8506 0xfa40a7886883bf 0x1d343328747061a))) (q (q (w 0x34c15787210682 0xf541f843418512 0x11ce357857287e3 0x10e2196c32d0821) (w 0x15ca21cc35d0866 0xc4435444b384c2 0x12de00785828623 0xad616082b50611)) (q (w 0x1cea262c0150a7d 0x9cc2b944d187b2 0x846108857284e7 0xdec33d802104e1) (w 0x20da010c44305ae 0xadc241848b030e 0x112c0c6822d058e 0x15fc34f88570cba)))) (q (q (q (w 0x8542b884370962 0x110c0ae85750c32 0x127424f802082bb 0x8440e7857d112e) (w 0x576108815d042a 0x61e22184b10b09 0x8d40b5884b0d39 0x113c226865d1072)) (q (w 0x842be869f0896 0x1e742bf849d093e 0x110c0e784d3086e 0x15d40c384ff0ae2) (w 0x85430c82bf041a 0x1b9434f402182ba 0xb6c3ce857d0936 0x73c0108583032e))) (q (q (w 0x85430c82bb0ae2 0x5842bc402182ba 0x8610884430042 0x5542fb830f0519) (w 0x2bc317415589a6 0xdfa057c4e307ae 0x222a0aec4eb0dd6 0x6f430581ef02e6)) (q (w 0x65e17682f8830f 0x3ec1ce83df08c9 0x82c0da84470f96 0xdca07dc35d0232) (w 0x130c3a281f908da 0x87c3e341ef90ee 0x22520fcc70f04ea 0x5c16f420d84aa)))))) (q (q (q (q (q (w 0xf341c5830905f6 0x4642ab81ef07a2 0xc7c0e181f883df 0xaf43e584870866) (w 0x6a0fcc35d0232 0xa200dc43305de 0x11fc335802987a2 0xba41e883428423)) (q (w 0xc241e683ec842b 0x844243845f042a 0x21dc14e829b00ba 0x1b9c10680df0572) (w 0xd7400d84c3000a 0x844243405d81f6 0x21dc14d82b302ca 0x96206fc4c306ba))) (q (q (w 0x84210ac1a3057a 0xd7424381f9028e 0x187a0fcc2c90986 0x7e20f7c16503de) (w 0x155c26180df042a 0x143c253831e83f3 0x130c14e83d30db2 0x8340f781f88423)) (q (w 0xd7400d82110986 0x37c02e41ef81f6 0x6c07d821103de 0x9242b7405d86ba) (w 0x7be124885c81bf 0x178a06ec0dd07e9 0x7e62cd859f0a92 0x7bc2c385490b21)))) (q (q (q (w 0xb7a0f7c59b03f2 0x7416f41f980fa 0x7e40f7844b0642 0x6c17a82d50b06) (w 0x187c1e6830906ba 0xd7406e857301f6 0x6e02e82050232 0xfd200ec2e90051)) (q (w 0x7402e801b057e 0xc2200dc4c306ba 0x6c1e9822906aa 0xf1a00dc4c3003a) (w 0x10cc405401d835e 0x20341bf82f7002e 0x5e16c800506ba 0x187a014c2eb0a79))) (q (q (w 0x5c01480050f66 0x6c1ae880d05b2 0x8a43eb8308800b 0x10f42be4017853a) (w 0x119c3228481089e 0x13c43cf83b30756 0x17dc2258295051e 0x39200dc4d310ba)) (q (w 0x103c3c6820d0936 0x71c31682c30166 0x9242b9879f040a 0xa5410d822d0496) (w 0xf2c2fb801b04ee 0xd7408c85830ade 0x6e2c283231076 0xb3416b83fd0af9))))) (q (q (q (q (w 0x26c40c844b0afe 0x6d4223887f0c7a 0x5c1ae83090036 0x11fc08f83708037) (w 0x18f4232814702c6 0x4640da844710fe 0x2439c88b28053 0x2a025c2fd0096)) (q (w 0x12c17984190d86 0x20ec232816302ca 0x130430f839f06da 0xcdc01481190d46) (w 0xa61ae835f060e 0x1f2c15e80e50f19 0xd741fa80170052 0xa630f83a1073e))) (q (q (w 0x11fc215814708c9 0xd7408c86a30052 0xa619b8307002e 0x11343be804d062d) (w 0x1e7c36d83b30622 0x17dc1fb828f02a6 0x15f42b4857f09a6 0x10cc2c185850ade)) (q (w 0xd7c1db8029084e 0x6c1cc83370c3e 0x15e441d8119002e 0xe143c74017800a) (w 0x6e26180a50dae 0x29c16083970611 0x6c00540298986 0x5e00280170052)))) (q (q (q (w 0x96c1ee82dd0155 0x20ec1aa863b00e6 0x18ca014c3050606 0xf74381809306de) (w 0xa441d83550c76 0x5c18183050fd6 0x9840ef4005800a 0xcd200bc2050112)) (q (w 0x1d4c2b740298416 0xc3c230404b8ae6 0x184412582370172 0x602026c3b109a6) (w 0x1c1c00587c5014a 0x15e4261836b0f2a 0xa9c02583c5009a 0x160c27f8573040a))) (q (q (w 0x1f22025c0050af6 0x13616185a90e0a 0x1a41ed80450eb1 0x121c21e816708ca) (w 0x17607183610912 0x1abc15e84790306 0x1bb4026825f04ba 0x1b843aa870305ba)) (q (w 0x70c10285dd053a 0x1d5402e870280d3 0x97412f82050dc2 0x60c09182510f1a) (w 0x14aa02ec6af030a 0x11bc2ae853108a2 0x13542098415065e 0x13cc278853b091a))))))) (q (q (q (q (q (q (w 0x17b42ca85e90762 0x1ba408d805d114e 0x41c357887702d6 0x8b403481c3040a) (w 0x175202ec25d04be 0x11541d884c30d8a 0x17437685ed0b2a 0x70c102825f04ba)) (q (w 0x134376405d80d2 0x1742c2829d05ba 0x70c10280050096 0x5e2b980170ae6) (w 0x13f2025c36101c5 0xa6c386887708ba 0x15c434f857c809b 0x1a600785d080bb))) (q (q (w 0x80c01c836100bd 0x26c255818b0912 0x13043bc8475024a 0x1742bf405f8866) (w 0x17c27e844b00bb 0xa416d86310346 0x17a014c04d002e 0x1c3402e805f8346)) (q (w 0x544087812e80bb 0x218418981bf034a 0x15f42bf80e70ab2 0x17c02e859b0ae2) (w 0x5ac116804d09d2 0x4b400b80290e1a 0x215412d8668809b 0x6b40a4811b0636)))) (q (q (q (w 0x68c026820b088e 0x73c01482670e1a 0xeb442f4029802e 0x152403e815c809b) (w 0x14d202ec0e70e66 0xa8c374405f8482 0x22606387be80fb 0x19da04dc2570185)) (q (w 0x1a4c3d840b3847a 0xa0406988108173 0x38e3fa830881bb 0x15ca072c3a709e1) (w 0x12407040fb8426 0x2ec20687b30e46 0x127c1bc84f90c7e 0x10dc0b084c90936))) (q (q (w 0x1f2a05dc639088a 0x43e0bf814708ca 0x122421881371015 0x43c23f411986ba) (w 0x18cc02186530232 0xcfc24f87b30676 0x186405d84c902c2 0x84222847b086e)) (q (w 0x3441f340bb8c3e 0x46613c84ae821f 0x1432096c25f0ae5 0x21142b9412f86ea) (w 0x3bc226854a826f 0x1fc04088230a32 0x19dc279848f09aa 0x6f4124882109e2))))) (q (q (q (q (w 0x13c419286ca81df 0x15ca0a4c24901de 0xd9c24c41518e62 0x5861e2834082bb) (w 0x15ca0b1c4330679 0x23c2b941658e82 0x5ae1d383e482cf 0x15ca047c08f0135)) (q (w 0x3c42b9409b84d2 0x6060f1857281e3 0x15ca0c5c2010ae5 0x8242b941ad83c2) (w 0x71e12e8572837f 0x15ca0efc1e50ae5 0x17d42b941e183ce 0x24e0e7809283c7))) (q (q (w 0x15ca045c08b0ae5 0x2442b941d983b2 0x79610785728123 0x15ca07bc0f70ae5) (w 0x70c2b941e7840e 0x7160e285728387 0x85a07ec0fd0ae5 0x73c08241ef839e)) (q (w 0x7e61368572820b 0x15ca100c6ab0ae5 0x95c2b942058d66 0x8261528572840f) (w 0x15ca106c6f50ae5 0x1d3c2b9420f8e7e 0x84e30985728423 0x15ca10ac7a50ae5)))) (q (q (q (w 0x1b842b942178f22 0x87e32685728437 0x15ca114c1cf1011 0x1f142b942378f2a) (w 0x94639285728497 0x15ca12ac4630ae5 0x19442b94085810a 0x3e607c857284af)) (q (w 0x15ca12cc64b0ae5 0x3fc2b9425d8ef6 0x3d607a857281ff 0x96a080c1cf0201) (w 0x7ac2b941cf839e 0x96e162857283d7 0x15ca12fc37d0ae5 0x5f42b942618c92))) (q (q (w 0x99e22a857282fb 0x15ca134c4770ae5 0xec4077408f811e 0xef40a483e281df) (w 0x3d2077c3b101de 0x8c402f40f584b2 0x6e3f5801a80bf 0x1c1c0a4c7df0015)) (q (w 0xc2200dc01b06d6 0x1f340e783970046 0x8e3f5836b0936 0x2a41c2878f0729) (w 0x1be418440a9856a 0x187a136c2f1072e 0x2c136c26d071a 0x6c1b580a90f9a)))))) (q (q (q (q (q (w 0x8c40242718fd6 0x1cc1cb8309079a 0x9c43f5800903d6 0x2c3f5826c8047) (w 0x2a401180870f9e 0x6c1b58023010e 0x6e1b583790fd6 0x8e40981a10711)) (q (w 0xb4c22b843d080d 0x68611e86028153 0x19f20d1c1a30585 0xda20bbc17502ee) (w 0xb84049426d8752 0xddc1bf84a906de 0xc22049c43d05ae 0x2c05480430fda))) (q (q (w 0x1fc4254836d0452 0x10f416b83770d82 0xd3c0cb40938126 0x97c00540a98612) (w 0x8a616b8093032f 0x2a60548357006d 0x3fe07f84a90425 0x3fc16b80a90451)) (q (w 0xb5c35a843d0126 0x2a61dc816a8127 0x149207fc3c50e8d 0x13541f5816f064e) (w 0x4520b5c3b109e2 0x22c061402f805e 0x150c156408b809e 0x1dcc281852b091a)))) (q (q (q (w 0x19f4015860a822b 0x3c01085808057 0x9920b7c01b0af2 0x45c305852704fe) (w 0x60de800100e2 0x1d62038c28b0c19 0x9640fd41178c8e 0x15da109c1c3097a)) (q (w 0x97e2c182298e26 0x11ac23483c90661 0x3c12f858484cb 0x9c604985d884bf) (w 0x79c12b8251022d 0x9c40be859d022f 0x70c08b42518386 0xa42658580822f))) (q (q (w 0x9d63b8857a84af 0x9e62c185110b09 0x9e42bc801b04e9 0x161412b858304ee) (w 0x5140b44257853a 0xedc0f986c682d3 0x15e42fb81ad0986 0x15bc0e1825f02ce)) (q (w 0x13c41168243047a 0x13fc12b857704ee 0x103c138427589a6 0x97c0b2857884f3) (w 0x90c11e856f02cb 0xed213fc4ff0aee 0x217418a83e10196 0x9d41cd827f0556))))) (q (q (q (q (w 0x9dc2fb871108d2 0x15c213ac2570aee 0x5d408b82110d0a 0x18b42bc81670e96) (w 0x8c4120825f0ade 0xccc0b8822d0486 0x131c2fb8711044e 0x15fc26984ff0aee)) (q (w 0x97c1288578822f 0x9dc13a811702e2 0x45e27f82570aee 0x21f40b185b70af5) (w 0x8f404981718b3a 0x3c4116820c8423 0x16740b881e70e5a 0x9dc138821102fa))) (q (q (w 0x198415082570aee 0x15a20b8c1170b0a 0x3e42b883af02d2 0x3e622c80fd040e) (w 0x15ec2b483630499 0x31c06980cf031a 0x3e411e82ab0552 0x3e6413856f08b2)) (q (w 0x1bc01883f100c1 0x15a41b180510d7e 0x34c067818d0af6 0x15bc15582a9018e) (w 0x2140614061904e 0xc635f806f0062 0x31c069857b06c6 0xc2037c56f00a2)))) (q (q (q (w 0x15bc028836301b6 0xfac185834a8063 0x11bc27580cc81b7 0x15ec1fb875f01b6) (w 0x158429b81990062 0xabc02f851d0aaa 0x5342b4806f02da 0xa8407c857d104e)) (q (w 0x18411e8231045a 0xa8c33081710afe 0x15dc13b81170b0a 0x79c10a403184ae) (w 0x17e0e1856f0546 0xebc2b481450061 0x18411e805f0ae2 0x95c2bb8277104e))) (q (q (w 0x161433082a10546 0xd842424031822e 0x15a40b381df0866 0x17c1168571075e) (w 0x9dc41380610ade 0x198415182570aee 0x70c08b858508e2 0x8f403040318062)) (q (w 0x161415186610062 0x95c2bb8277022e 0x17e05d85708063 0x5bc2e082830ed1) (w 0xff420d806880c3 0x126c26f82cd0612 0x1cf427c81330896 0x1364063806109fa)))))))) (q (q (q (q (q (q (q (w 0x116c2ea85cf0c7e 0x15c2030c0930b66 0x71411540698286 0x2ee25381ac80df) (w 0x15ac2c780c90ad9 0x9241d884f28193 0x36e09f8570819b 0x204a07cc6730ae1)) (q (w 0x39c05c40fd8142 0x45e04985d68173 0x182c01580130211 0x7ec08d82068057) (w 0x1aa084c1e70386 0xf3c1ea830906b6 0x4a40c281830a1e 0x12f40e182030f92))) (q (q (w 0x16040df81fe80d7 0x1ac15180310252 0x1ae2b784bd0386 0x8140df81590e5d) (w 0xc404d80510b02 0x4ce25e81c30cc2 0x19602881b100c9 0x1f5c1b186970611)) (q (w 0x1a940a5806f0162 0xec091820700ca 0x1ac0998203006a 0xd62b784bd0386) (w 0x874036835301c5 0x5fc1d184528077 0x2fc110855f028e 0x24031835b011e)))) (q (q (q (w 0x157c280406382ce 0xec031806700a6 0x15bc01c803302ce 0x93c0678569006a) (w 0x34c2bd80cb09fe 0x1440614039818e 0xd8c033403b8136 0x18e3f8800a80a7)) (q (w 0x18a027c053009e 0x1162bd804f008a 0x138c352805b0611 0x1541e98453009f) (w 0x157c22940538da6 0x2c03c8815009e 0xec022818900a6 0x31c01a8039010a))) (q (q (w 0x34c27f824f0af6 0x33c2b480cb0ade 0x2c03c806e806b 0xec0f180bb0296) (w 0x84c0c581090236 0x15bc25e808504b2 0x3c412d403983ce 0x1040fd86610352)) (q (w 0xd40f38039023a 0x70c06580cf0ad2 0x112201ac4bd018e 0x157c060805706b2) (w 0xa84284809b016a 0x109437984a30cc2 0xfe4055803d007e 0xd425e80c708e2))))) (q (q (q (q (w 0x81c2fd81e08073 0xee0f982a30cc2 0x81c05e801f03c1 0x3d40be81c300fa) (w 0xfbc184401f80e6 0x144c271822305d6 0xc2440a8828807f 0x11f401f83cf07aa)) (q (w 0x7d410b809b040e 0x1e407a803b003e 0x31c0e1803900e6 0x7e01a817d097a) (w 0x7c01cc0cb0add 0x81c23e850e803f 0x93c2b480310116 0x31c06785810016))) (q (q (w 0xf4c01a843709fe 0xe406580a7014a 0x34c2bd401f803e 0x22c4031401f803e) (w 0x80c0938125040e 0x93c06780310ad2 0x13fc06381c30b02 0xd400f8437097a)) (q (w 0xa9c0b28039016e 0x7c30c8580803f 0x7c01c40358072 0x7e01a81bf0b02) (w 0xd63b580a90f01 0x15c201dc4c31005 0xa7c0d1403f888e 0x1160e182668083)))) (q (q (q (w 0x180a027c2e504c9 0x11142b8405380ba 0x15e0d3857080ab 0x15c202dc1ab0ae1) (w 0x3c42b8405d81e6 0x1960ce857080c7 0x15c2033c1b30ae1 0x10d42b8406b836a)) (q (w 0x1be105857080db 0x15c2039c1e50ae1 0x67c2b8407d836e 0x1260248570810b) (w 0x15c2021c0430ae1 0x79c2b8408b81ee 0x26e08d8570811f 0x15c2054c1210ae1))) (q (q (w 0x11c2b840b1823e 0x2d609a8570808f 0x15c205bc11d0ae1 0x4ec2b840bb81f6) (w 0x30609c8570817b 0x15c2061c1410ae1 0x4ac09440cb827a 0x3c6095810281c7)) (q (w 0x7ba079c12b0431 0xe9c1dd40f58256 0x3ee03580c281ef 0x40e0bb81110825) (w 0x75c24a84eb07fd 0x26c129410983aa 0x69424b80248237 0x1b4065402583a2)))))) (q (q (q (q (q (w 0x2a065c07d0162 0x6600c80b5087e 0x21da05ac06f01f5 0x1bc06d881700ba) (w 0x3ee26f862a80bb 0x52a08ec0730585 0x1bb2042c05b010a 0x2a08fc0b100de)) (q (w 0x65a046c08d010e 0x10ec3c74121846e 0x2c3e183fb0396 0xb443ad84410726) (w 0xdac38384c305b2 0x1f3c05787ae8247 0x49621781a0815f 0x119c24a86810e91))) (q (q (w 0x49e08684170e86 0x2a617980a9083d 0x482094c7cd039d 0x72402e41218246) (w 0x15c03281050296 0x1b405880c301b6 0x43442d842c80af 0x1c1c049812080bb)) (q (w 0x16c034406586d6 0x96073802480b7 0x1022034c42f0d31 0x15426740db897a) (w 0x1e7c435829680ab 0xfdc36d85030c2a 0x3ac1ff412189a6 0xf407140eb889e)))) (q (q (q (w 0x1e340d780db06e6 0xa74161804100d6 0x11cc04d80448083 0x1bc0204045838e) (w 0xfc05b80b48083 0x11c405440db8086 0xf0407e40a9807e 0x3f603180bc81c7)) (q (w 0x5ea091c0930329 0x157c1f9412b8d42 0x129428541338dc6 0xf3c1848633093e) (w 0x9a209ac7d70a1e 0x4e604780b7014e 0x15d209dc7a30611 0x18c02d413d803e))) (q (q (w 0x7dc0ad80c080b7 0x36603380d88183 0x12406c811b0185 0x12a033c06f00ce) (w 0x11e435384890dee 0x4b4259821b08e6 0x11c005404b838e 0x1dd409d411b8086)) (q (w 0xac08c8522825b 0x600080130106 0xa84330808501f9 0x70c04780b1102e) (w 0xb8c093401380da 0x12ec1c98391094a 0x4aa015c6cd012a 0x11c41c381630866))))) (q (q (q (q (w 0x12ec1d2408386ba 0x3f6121816a810b 0x3f208cc7d50b1d 0x196c3c740fd81aa) (w 0x2be3e780af0c5e 0x172c2c985670be1 0x22942f741278b7a 0x4ae2c58589047a)) (q (w 0x9dc27881ed00ed 0xec412488a50556 0x208429d818680ef 0x6f433b808100fe) (w 0xec403b85b10b8e 0x170a03bc12b0492 0x49c03b85b50232 0xe3c04a82e3015e))) (q (q (w 0x2141b584bb0d8e 0x9dc305857480ef 0x2543c784e30a1a 0xfc36383c7071e) (w 0x12ec03b806b0e2a 0x2ca03bc75106d6 0x15dc1b280fd0002 0x12ec3f281368003)) (q (w 0x1de03b80b386d6 0x24c0e980dd0aa1 0x1dc08b80850246 0x1e3c271812e81bb) (w 0x741c78551012a 0x37438a80930d8e 0x1dc213836b0976 0x15ba00ec7510166)))) (q (q (q (w 0x15ec1a283eb0762 0xbfc1b080c90b06 0x2c05782d9008e 0xfc3f2838f10a2) (w 0x74042836b0976 0xac2bf401d8036 0x24c211801d0aea 0x15ba00ec01d0ea2)) (q (w 0x2a015c57701fa 0x743f288510f9a 0x76059836b0976 0xf641eb87eb0611) (w 0x22942bb401d803a 0x3640688568808f 0x15dc314857504ae 0x6ec01d849080ef))) (q (q (w 0xe943d184d08077 0x25434340858976 0x2ce0948378815f 0x17aa064c2d10611) (w 0x2b40624085810a 0x27404b8518815b 0x27625a8580812f 0x15a062c01b0af5)) (q (w 0x47c0e5806f0236 0x1b6c123886e80af 0x366269883101fe 0x107206ec0b10595) (w 0x12f423880b109ee 0x1c4c2c140fd807e 0x466049857c822f 0x2742bc88470b09))))))) (q (q (q (q (q (q (w 0x15d204ec5810fc2 0x160404e811f880a 0xbe401b82f6813b 0x10440178412806f) (w 0x48e04d81fa805f 0x49e2d9801d0b7d 0x640ed84ab0449 0x1ac03780b5017a)) (q (w 0x217200cc0b100da 0x1772036c247089e 0x1db205ac5cd003a 0xe9c3c0864507c2) (w 0x3aa05ec4d30786 0x5cc388412987ee 0x2743a5806902ea 0x23407e406989a6))) (q (q (w 0x1234196408d8152 0xa0c14881150a0e 0x207423482e68153 0x149c2998545005e) (w 0x742c6402f8a56 0x7341f440fd8b2a 0xf3c0644115877a 0xde3d0861f006e)) (q (w 0x2e418e83150049 0x2e611e809d085e 0x39c18e84030049 0x1612012c09d085e) (w 0x15ec04e801d03ba 0x18042ba40c98036 0x742c280190257 0x48200cc57b013a)))) (q (q (q (w 0x17dc226828f01ca 0x15fc2ec812910ba 0x15ec1e284d30032 0x46404e801d0b0a) (w 0x3242bb801b0126 0x21c056807a8193 0x2c2b4876700b2 0xa5406d8067005e)) (q (w 0x17dc2ba807704ee 0x15fc2ec83f70bf2 0x4642bb803f0032 0x15ec1e287cf0126) (w 0x2742bc801d0b0a 0x8f411a8247045a 0x6c06482490ade 0x21342c240198af2))) (q (q (w 0x6c2bd809d003a 0x2cc3f9402f8af2 0x3fc347405986d6 0x1fc08881130d22) (w 0x15fc33b80750102 0xf142b7811900b2 0x27400e85850526 0x18c4450830880ef)) (q (w 0x15d403b865901f6 0xbc2bb806b0052 0x15ec2c1803f013a 0xbe2bc80190036) (w 0x182c07680970a5d 0x1642bf80750222 0x15f40de83c50526 0x15dc01482db0aea))))) (q (q (q (q (w 0x15bc119823b048a 0x160c04e801d0b0a 0x15e400c801b0af6 0x193a02cc02f045a) (w 0xbf41a7830909be 0x1f3c3f8811b0c5e 0x1642c1803f0fd6 0x662bc8019005e)) (q (w 0x46c40587090ac5 0x414065402f807e 0x2fc2b480510092 0x1e406380cf0072) (w 0xa2411e82ab04de 0xc40e585770406 0x15d400284c10162 0xbc00380090dbe))) (q (q (w 0x2741c0857b0126 0x1e00c81010b06 0x3742ba80a10045 0x6401f8007077e) (w 0x1f432d80e0800f 0xbc3d083090266 0xfc1fc843902c6 0x23401540098126)) (q (w 0x15ec049858300ae 0x8e00c81010012 0x6f42bb82390001 0xe1c271840a8003) (w 0x4035884f0632 0x242bd80230aea 0x160c00385850232 0xfc00c840f0202)))) (q (q (q (w 0x12dc00282288003 0x1b7c2ba4005813a 0x15ec002c4b7000a 0xdc2c24007813a) (w 0xd740078093000e 0x641c0809d0af6 0x1842003c001007e 0x362011c23d017a)) (q (w 0x19c2b480d101ee 0xc3c2b780230aee 0x54c33a81570062 0x9e425b83f709a6) (w 0x42bf803f0232 0x1c00c83bf013a 0x15d40ae81548047 0x8c269804f07ee))) (q (q (w 0x15fc1df84b70232 0x27400c80070002 0x9ec1d681908047 0x1f0408a80f70562) (w 0x15dc11e80d30216 0x42bf8279000e 0xae00c809d096e 0x15bc245844b0199)) (q (w 0x1040448263068a 0xac035806f0592 0x401f84bd0062 0x161425b8093000e) (w 0xbe00c809d0046 0x3dc3c481150c89 0xb1c2b480c700e2 0x1ac42782630372)))))) (q (q (q (q (q (w 0x3bc081856f0056 0xfdc075802f0aea 0x4640498279096e 0x15fc00380230b0a) (w 0x27400c803f0002 0x20ec06f86028003 0x46421781250aee 0x3142bc84b70002)) (q (w 0x66a003c57b013a 0x18b4013846b021e 0x14ac293851d0a6e 0x39c432806d00d2) (w 0x10bc00383c50f3e 0xea00cc09d0002 0x2c4298107014a 0x4400680150262))) (q (q (w 0xf1400c8785059e 0x14c383844d09d6 0x1c1b581250c06 0x219403485350a82) (w 0x15f4217806d01ce 0x27400e85850002 0x1614003812b03d2 0x3604e8579003a)) (q (w 0xf1424886bb03a9 0x1c01485770512 0xdac04e801d0b0a 0x15d435d86408023) (w 0x4073836b0022 0x15e42be800d0b06 0x13142a9400d8126 0xfa42758109068e)))) (q (q (q (w 0x3443c480f707ca 0xc40dc85690782 0x2e42bb822d01ce 0x10bc01282490ade) (w 0x3425b8001000e 0x1c141614007813a 0x15fc36f8585109e 0x1c2ba80f5005a)) (q (w 0x9405c822d0aee 0x400684b7098e 0x13ea000c119013a 0x77a003c00103f2) (w 0x59c0fc820f095a 0x1824003400d8002 0x192003c00102ce 0x410740118002))) (q (q (w 0x66141805c802b 0x77a011c0010301 0x40f040258002 0xa60008166804f) (w 0x242015c00103b1 0x40e1402d8002 0xde00084b2805f 0x82201cc0010401)) (q (w 0x4139403b8002 0x12600082148083 0x87a027c00102a1 0x43d340518002) (w 0x15e000825480a7 0x98202cc00103d5 0x4125405d8002 0x5e000801680cb))))) (q (q (q (q (w 0x6fa033c00104b9 0x405d40698002 0x1be000807280db 0x7a038c0010115) (w 0x4047401f8002 0x18e000806280e7 0x12a03bc0010239 0x402d404b8002)) (q (w 0x1e6000813880b7 0x4f2022c0010089 0x4009407b8002 0xde41b585788003) (w 0xd240cc40138052 0x11a4180853904da 0x2a4299852b0cca 0x1d40a7822f0222))) (q (q (w 0xa0c34483c50be2 0x16042ec80f30ade 0x103c00980470aea 0x46c061407d8126) (w 0xfc083805d00ff 0x63400c8075045a 0xa0c34483c50be2 0x1f42ba85810ade)) (q (w 0x4e2bb8013008e 0x4c2bf80af097d 0x15dc1e2857506d6 0x2a009c57b0af2) (w 0x8a00cc05d009e 0x1732023c02d00e2 0x15dc00981610022 0x18bc0af80508023)))) (q (q (q (w 0x1f7c037803700ba 0xf403780f88027 0x1f7c08d800b0026 0x4e037803700ba) (w 0x160a013c071004d 0x11400c40138026 0x1bc01784c300f2 0x15d430080128033)) (q (w 0xb401340138032 0x4c00840198016 0x6602e80188027 0x15fa009c0130af5) (w 0x1d404a810d0fe6 0x9e1e282930c0a 0x7f405380a50291 0x15c01784c304ae))) (q (q (w 0x4c00880270aea 0x15e425a85790af6 0x4e13585828023 0x211c00840278022) (w 0x1342a381c0805b 0x11a40a9830f050e 0xfdc2fb879f04fa 0x15f426983bf0852)) (q (w 0xc40fd40378126 0x2c4260802f00e6 0x15dc01b857f0aea 0xb400880270b02) (w 0xde0368054805b 0x1174078402d805a 0x24c3e78007001a 0x363f48574800f)))))))))) (q (q (q (q (w 0xc3c0ab81930069 0x3201ac3bf09a6 0x15dc0088035003e 0x3c2006c027005a) (w 0xd44078401f8076 0x1ed43e6822d004a 0x110c3ce849f0942 0x354049843709fe)) (q (w 0x13e2003c0070ade 0x186424d80258056 0x1c08f40278f3a 0x340168583004e) (w 0x960128378800f 0x3400380530b95 0xefc31b811e800f 0x15dc003800d0022))) (q (q (w 0x160400b8574800f 0x340518010801b 0x15ec0038021000e 0x3600d8060800f) (w 0x46003801b0af1 0x1a013c0530b91 0x162c08011000a 0x203c07484010261)) (q (w 0x8a001c5330006 0x1200fc093003e 0x45a011c00700be 0x1e7424d849f004a) (w 0x4600280110c32 0x9c2e384210b61 0x110c3ce8021093e 0x131c21b811906ba)))) (q (w 0x1c00280110046 0x1600284050126 0x1612003c06d0b01 0x1c008c579003a) (w 0x7800a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,140203236188200),(1,141574414344822682226078847546045289873414),(2,127),(3,12415844392),(4,1148556458948567080),(6,1139534412997664854),(7,16979533911),(8,8456708182),(9,16644014167),(10,1720477),(11,12953510009),(12,103366442139688),(13,1843415),(15,828760197904236585),(20,1286293),(23,1499315),(24,105015642398841),(27,2039848),(28,103366442541220),(31,1908776),(32,9408969986663806894228),(33,9195020328),(35,101167016222760),(36,101167016558749),(37,9408884418820978442416),(44,147),(45,1044936280230658088),(46,12617973907),(49,11611185192),(50,1220742),(51,16980050077),(52,16711622839),(53,12953460776),(55,12953526312),(57,12416639016),(59,869299194305052712),(61,4362518561),(63,8560118009300832632872),(65,140203236532414),(66,1139547059596017784),(73,229),(77,100617059360808),(88,127005875298344),(90,1008875593884500054),(91,100616522227752),(96,472950223541218124266982146088),(113,53332152868902),(121,1116998273120780329),(123,68725987041312),(126,702630819223224348),(140,100),(145,74355948497810652570968104),(147,819724409534857270),(150,1148557009711014106),(154,140203706294462),(182,3837386693622905561120),(201,562985690569449504),(317,68723839295520),(332,140200686117036),(390,53332622811168),(412,436884902009708561),(422,3800484196078147936288),(508,140203236532443),(540,140203236532417),(614,16712122552),(661,216057927548972),(679,405368501919383568),(727,140201021456486),(760,35738154885149),(767,17114521735),(771,53332152950839),(797,1679508),(816,140200551833772),(856,906210194384828244073138995238),(865,1126035161940942995),(871,463922444504588329),(895,544996034964398118),(916,17114603727),(917,68723839262749),(951,240187571441019951737509085201),(964,563003284902903825),(965,4058752127205888016406),(973,936857587298787463),(992,53332153073729),(999,1286277),(1003,140202833731774),(1008,2089209),(1011,53330676473904),(1018,1794196),(1035,8523251547150365376678),(1043,68723839320093),(1053,15101075613),(1085,9408695262138332397718),(1106,85768417058849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2724620,get4 s2724620 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2724620 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x7600286b10dfd 0x74083803f00fd 0x5b40c6852b0aba 0x8bc11f805d0fce) (w 0x10a407e85f1045a 0x15e200ec005024e 0x72010c005010a 0x3405a401d914a)) (q (w 0x1c0338021003a 0x160c00980050232 0x360028010800f 0x1941bc40118b02) (w 0x17ac2e9836b0bfe 0x1ca42c2401d800a 0x1fd431d857b0612 0x1400880290c0e))) (q (q (w 0xa04413856e8043 0x1e2ba80070042 0x862c1800f0019 0x19400580410d85) (w 0x26c05b80490017 0xc42c284bd03f6 0x140178073008e 0xfec15380210047)) (q (w 0x960498007081e 0x1cc01782a30245 0x12f40054027897a 0x18c06080388017) (w 0x7fc0fd80330cc2 0x11c024800b016e 0x9c25e8073005e 0xfec00380250bd6)))) (q (q (q (w 0x24c00282a7081e 0x2e0028584800f 0x181c2bd80090afd 0x342ba800f000e) (w 0x181c00e800f8016 0x2200ec00f0b76 0x179425c83f9025a 0x742ed85eb000e)) (q (w 0x8a004c005001e 0x205a007c09307f6 0x8400780b10062 0x241538073005e) (w 0x17ac00085e4801f 0x140038009001e 0xa62000c577006e 0x6403b804300b6))) (q (q (w 0x1ac037803f0096 0x16ba000c00b0002 0xe24367810705c6 0x3405083c101c6) (w 0x15ec00585810002 0x1f0407b876e800b 0xce411880d70f12 0xc342a740078002)) (q (w 0x15d2004c7c101ee 0x1600587e1000a 0x1e1e080070011 0x41c0c7828502f1) (w 0x26424982030006 0xe241c18095013e 0xd341958329064a 0xf0413d87c1000e))))) (q (q (q (w 0x64c000802f03d2 0x10bc018857700f6 0x16042be8013002e 0x12f40f4857b0022) (w 0x24c000800b000a 0xc03484cc8007 0xe0058005097a 0x1f3c07984ad003d)) (q (w 0x441d8029002a 0x119c13b8134800b 0x284086878b03e2 0x1cac2bb84390afe) (w 0x4c2ba80050ade 0x6c2bc857d085e 0x24c00087e10b02 0xb443cd80aa800b))) (q (w 0x41c171830910f6 0xfdc37f8411079e 0x15fc233805907da 0xc43eb8083026a) (w 0x4c2178005005e 0xd743f085790b02 0xc005857d0036 0x930002))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h110 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2724620 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1392,(R (R Z2565 u58 58) u178 178),(R u1 Z9 1)⟩,⟨Z476,(R u15 Z1559 15),(R (R u120 Z2906 120) u128 128),Z476⟩,⟨(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1166 85),Z2170,(R (R Z3937 u12 12) u76 76),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1481 85),Z2644,(R u65 Z69 65)⟩,⟨(R u15 Z531 15),Z1592,(R u121 Z2938 121),(R u15 Z531 15)⟩,⟨Z972,(R Z1957 u110 110),Z3328,Z972⟩,⟨Z1216,(R u101 Z2317 101),Z4034,Z1216⟩⟩,⟨⟨Z173,Z1515,(R u100 Z2687 100),Z173⟩,⟨(R Z721 u110 110),Z1653,(R u121 Z3040 121),(R Z721 u110 110)⟩,⟨Z1040,(R u101 Z2000 101),Z3641,Z1040⟩,⟨(R u57 Z1245 57),(R u15 Z2389 15),Z4069,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1539,Z2796,(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z824 u76 76) u79 79),(R u106 Z1758 106),(R u121 Z3138 121),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1108 85),(R u120 (R u100 Z2056 100) 120),Z3825,(R u85 Z1108 85)⟩,⟨(R Z1337 u122 122),Z2439,Z4146,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1424,(R Z2589 u122 122),(R u65 Z25 65)⟩,⟨(R u106 Z495 106),(R u15 Z1563 15),(R (R u120 Z2910 120) u128 128),(R u106 Z495 106)⟩,⟨Z941,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3258 u128 128),Z941⟩,⟨(R u85 Z1171 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3945,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1493 85),Z2649,(R u1 Z92 1)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2942 121),(R (R Z559 u76 76) u79 79)⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),Z3501,(R Z985 u81 81)⟩,⟨Z1220,Z2333,Z4043,Z1220⟩⟩,⟨⟨(R u100 Z186 100),Z1519,(R u100 Z2693 100),(R u100 Z186 100)⟩,⟨(R u15 Z779 15),(R Z1657 u128 128),(R (R (R Z3099 u108 108) u122 122) u128 128),(R u15 Z779 15)⟩,⟨(R u85 Z1066 85),Z2026,Z3663,(R u85 Z1066 85)⟩,⟨(R u121 Z1274 121),Z2399,Z4076,(R u121 Z1274 121)⟩⟩,⟨⟨Z402,Z1543,Z2823,Z402⟩,⟨Z899,(R u100 Z1796 100),Z3158,Z899⟩,⟨Z1128,(R u57 Z2080 57),(R (R Z3895 u12 12) u76 76),Z1128⟩,⟨Z1341,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4153,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1433,(R (R Z2615 u59 59) u179 179),(R u1 Z39 1)⟩,⟨(R u106 Z505 106),Z1571,(R u57 Z2925 57),(R u106 Z505 106)⟩,⟨Z954,(R u37 Z1910 37),(R Z3262 u128 128),Z954⟩,⟨Z1190,(R Z2218 u108 108),Z3953,Z1190⟩⟩,⟨⟨(R u65 Z115 65),Z1504,(R u100 Z2676 100),(R u65 Z115 65)⟩,⟨Z654,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z3026 121),Z654⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1971 37),Z3522,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2345,Z4050,(R u120 Z1224 120)⟩⟩,⟨⟨Z287,Z1527,Z2773,Z287⟩,⟨(R u15 Z786 15),(R u106 (R u100 Z1749 100) 106),Z3105,(R u15 Z786 15)⟩,⟨(R u21 Z1080 21),(R u120 Z2045 120),Z3690,(R u21 Z1080 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2413,Z4126,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),Z1547,(R u120 Z2837 120),(R u1 Z408 1)⟩,⟨Z920,(R u100 Z1800 100),(R (R (R Z3181 u58 58) u64 64) u190 190),Z920⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),(R (R Z3922 u12 12) u76 76),(R u21 Z1133 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2485 u110 110) u128 128),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1445 u76 76),Z2632,(R u65 Z64 65)⟩,⟨(R u15 Z525 15),Z1583,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u15 Z525 15)⟩,⟨(R Z962 u17 17),(R u101 Z1934 101),Z3321,(R Z962 u17 17)⟩,⟨(R Z1205 u56 56),Z2276,Z4024,(R Z1205 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),Z1511,(R u100 Z2683 100),(R u65 Z125 65)⟩,⟨Z674,Z1640,(R u121 Z3036 121),Z674⟩,⟨Z1036,(R u101 Z1987 101),Z3546,Z1036⟩,⟨(R u120 Z1228 120),Z2385,Z4058,(R u120 Z1228 120)⟩⟩,⟨⟨(R u15 Z305 15),Z1533,(R u120 Z2792 120),(R u15 Z305 15)⟩,⟨Z817,(R u106 (R u100 Z1753 100) 106),(R u57 Z3117 57),Z817⟩,⟨(R u85 Z1103 85),(R u120 Z2051 120),Z3756,(R u85 Z1103 85)⟩,⟨Z1326,Z2425,Z4134,Z1326⟩⟩,⟨⟨(R u65 Z443 65),Z1554,(R u120 Z2841 120),(R u65 Z443 65)⟩,⟨Z924,(R (R u100 Z1865 100) u108 108),(R (R (R Z3207 u110 110) u122 122) u128 128),Z924⟩,⟨(R Z1154 u151 151),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R Z3930 u12 12) u76 76),(R Z1154 u151 151)⟩,⟨Z1388,(R u121 Z2516 121),Z1388,Z1388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1393,(R (R Z2567 u58 58) u178 178),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R (R Z481 u12 12) u42 42),Z1560,(R (R u120 Z2907 120) u128 128),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z932 u81 81),(R u101 Z1889 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1167 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3938 u12 12) u76 76),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1482 85),Z2645,(R u65 Z70 65)⟩,⟨Z532,Z1597,(R u121 Z2939 121),Z532⟩,⟨Z979,Z1958,Z3412,Z979⟩,⟨(R u120 Z1217 120),(R u101 Z2322 101),Z4035,(R u120 Z1217 120)⟩⟩,⟨⟨(R u100 Z177 100),Z1516,(R u120 (R u100 Z2690 100) 120),(R u100 Z177 100)⟩,⟨(R Z723 u110 110),(R Z1654 u128 128),(R u121 Z3041 121),(R Z723 u110 110)⟩,⟨Z1041,Z2009,Z3644,Z1041⟩,⟨(R u121 Z1265 121),Z2390,Z4070,(R u121 Z1265 121)⟩⟩,⟨⟨Z395,Z1540,Z2797,Z395⟩,⟨(R (R Z825 u76 76) u79 79),Z1765,(R u121 Z3143 121),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1109 85),(R u120 Z2057 120),Z3854,(R u85 Z1109 85)⟩,⟨(R Z1338 u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4147,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1425,(R Z2591 u122 122),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z502,(R u15 Z1565 15),(R (R u120 Z2911 120) u128 128),Z502⟩,⟨Z944,(R u37 Z1906 37),(R Z3259 u128 128),Z944⟩,⟨Z1180,Z2214,Z3946,Z1180⟩⟩,⟨⟨(R u1 Z102 1),Z1496,Z2651,(R u1 Z102 1)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2943 121),(R (R Z560 u76 76) u79 79)⟩,⟨Z989,(R u37 Z1962 37),Z3517,Z989⟩,⟨(R u120 Z1221 120),Z2339,Z4047,(R u120 Z1221 120)⟩⟩,⟨⟨(R Z188 u76 76),Z1520,Z2753,(R Z188 u76 76)⟩,⟨(R u15 Z780 15),(R Z1658 u128 128),(R (R (R Z3101 u108 108) u122 122) u128 128),(R u15 Z780 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2034 u36 36) u56 56),Z3665,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u121 Z1277 121),(R u15 Z2401 15),Z4077,(R u121 Z1277 121)⟩⟩,⟨⟨Z403,Z1544,Z2824,Z403⟩,⟨Z901,(R u100 Z1797 100),Z3178,Z901⟩,⟨Z1129,(R u121 (R u106 Z2093 106) 121),Z3896,Z1129⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4166,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1435,(R (R Z2616 u59 59) u179 179),(R u1 Z43 1)⟩,⟨(R Z506 u76 76),(R u15 Z1572 15),(R u57 Z2926 57),(R Z506 u76 76)⟩,⟨Z956,(R u37 Z1911 37),Z3263,Z956⟩,⟨Z1193,(R Z2219 u108 108),Z3959,Z1193⟩⟩,⟨⟨(R u65 Z116 65),Z1506,(R u120 (R u100 Z2679 100) 120),(R u65 Z116 65)⟩,⟨(R (R Z666 u69 69) u79 79),Z1634,(R u121 Z3027 121),(R (R Z666 u69 69) u79 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1972 37),Z3524,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1225,Z2349,Z4055,Z1225⟩⟩,⟨⟨Z288,Z1529,(R (R Z2777 u53 53) u56 56),Z288⟩,⟨(R u15 Z787 15),(R u100 Z1750 100),(R u57 Z3106 57),(R u15 Z787 15)⟩,⟨(R u21 Z1081 21),Z2046,Z3694,(R u21 Z1081 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2414,Z4130,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z434 65),Z1550,(R u120 Z2838 120),(R u65 Z434 65)⟩,⟨Z921,(R u100 Z1801 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z921⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),(R (R Z3923 u12 12) u76 76),(R u21 Z1140 21)⟩,⟨Z1373,(R (R Z2486 u108 108) u128 128),Z1373,Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1449 21),Z2641,(R u65 Z65 65)⟩,⟨Z528,Z1584,(R u121 Z2935 121),Z528⟩,⟨Z967,(R u101 Z1937 101),Z3322,Z967⟩,⟨(R Z1206 u56 56),(R u37 Z2278 37),Z4026,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z126 65),Z1512,(R u120 Z2684 120),(R u65 Z126 65)⟩,⟨Z709,Z1644,(R u121 Z3037 121),Z709⟩,⟨Z1037,(R u101 Z1995 101),Z3598,Z1037⟩,⟨Z1235,(R u15 Z2386 15),Z4062,Z1235⟩⟩,⟨⟨Z336,Z1536,(R u120 Z2793 120),Z336⟩,⟨Z818,(R u100 Z1754 100),(R u57 Z3118 57),Z818⟩,⟨(R u85 Z1104 85),Z2052,Z3817,(R u85 Z1104 85)⟩,⟨Z1328,(R Z2430 u79 79),Z4138,Z1328⟩⟩,⟨⟨Z455,(R u15 Z1556 15),(R u120 Z2842 120),Z455⟩,⟨Z925,(R (R u100 Z1866 100) u108 108),(R (R Z3209 u110 110) u122 122),Z925⟩,⟨(R u85 Z1156 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R Z3931 u12 12) u76 76),(R u85 Z1156 85)⟩,⟨Z1389,(R (R (R Z2537 u81 81) u97 97) u117 117),Z1389,Z1389⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1421,Z2586,(R u65 Z19 65)⟩,⟨Z491,(R u15 Z1561 15),(R u120 Z2908 120),Z491⟩,⟨(R Z934 u81 81),(R u101 Z1891 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z934 u81 81)⟩,⟨(R u85 Z1168 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3939 u12 12) u76 76),(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1488 85),Z2646,(R u1 Z90 1)⟩,⟨Z554,(R Z1603 u79 79),(R u121 Z2940 121),Z554⟩,⟨Z980,(R u37 Z1959 37),Z3495,Z980⟩,⟨(R u120 Z1218 120),(R Z2325 u110 110),Z4040,(R u120 Z1218 120)⟩⟩,⟨⟨(R u100 Z180 100),Z1517,(R u120 Z2691 120),(R u100 Z180 100)⟩,⟨(R (R u15 Z746 15) u143 143),(R Z1655 u128 128),Z3050,(R (R u15 Z746 15) u143 143)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,Z3649,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1268 121),(R u15 Z2392 15),Z4071,(R u121 Z1268 121)⟩⟩,⟨⟨Z400,Z1541,(R Z2804 u117 117),Z400⟩,⟨Z883,Z1782,(R u121 Z3144 121),Z883⟩,⟨(R u85 Z1111 85),Z2064,Z3866,(R u85 Z1111 85)⟩,⟨(R Z1339 u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4151,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨Z35,Z1427,(R Z2592 u122 122),Z35⟩,⟨(R u106 Z503 106),Z1566,(R u57 Z2923 57),(R u106 Z503 106)⟩,⟨Z945,(R u37 Z1907 37),(R Z3260 u128 128),Z945⟩,⟨Z1182,Z2215,Z3951,Z1182⟩⟩,⟨⟨(R u1 Z103 1),Z1500,Z2656,(R u1 Z103 1)⟩,⟨Z618,(R (R Z1630 u64 64) u160 160),(R u121 Z2944 121),Z618⟩,⟨Z990,(R u37 Z1969 37),Z3519,Z990⟩,⟨Z1222,Z2343,Z4048,Z1222⟩⟩,⟨⟨Z262,Z1521,Z2770,Z262⟩,⟨(R u15 Z781 15),Z1712,(R (R Z3102 u108 108) u122 122),(R u15 Z781 15)⟩,⟨Z1076,(R u100 Z2042 100),Z3668,Z1076⟩,⟨(R Z1282 u81 81),Z2409,Z4124,(R Z1282 u81 81)⟩⟩,⟨⟨Z404,Z1545,(R (R Z2829 u53 53) u56 56),Z404⟩,⟨Z903,(R u100 Z1798 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z903⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),Z3909,(R u21 Z1130 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2482 u108 108) u110 110) u128 128),Z4167,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1438,(R (R Z2618 u59 59) u179 179),(R u1 Z44 1)⟩,⟨Z512,(R u15 Z1573 15),(R u57 Z2927 57),Z512⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),Z3317,(R Z957 u17 17)⟩,⟨Z1196,(R Z2220 u108 108),Z3960,Z1196⟩⟩,⟨⟨(R u65 Z117 65),Z1507,(R u120 Z2680 120),(R u65 Z117 65)⟩,⟨(R (R Z670 u69 69) u79 79),Z1635,(R u121 Z3028 121),(R (R Z670 u69 69) u79 79)⟩,⟨Z1029,(R u37 Z1974 37),Z3525,Z1029⟩,⟨(R u120 Z1226 120),(R Z2351 u42 42),Z4056,(R u120 Z1226 120)⟩⟩,⟨⟨Z291,Z1530,(R u120 Z2790 120),Z291⟩,⟨Z793,(R u100 Z1751 100),(R u57 Z3111 57),Z793⟩,⟨(R u21 Z1083 21),(R u100 Z2048 100),Z3696,(R u21 Z1083 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2416,Z4132,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z437 65),Z1551,(R u120 Z2839 120),(R u65 Z437 65)⟩,⟨Z922,Z1811,(R (R (R Z3205 u110 110) u122 122) u128 128),Z922⟩,⟨(R u21 Z1142 21),(R u121 Z2109 121),(R (R Z3924 u12 12) u76 76),(R u21 Z1142 21)⟩,⟨Z1375,(R (R (R Z2487 u108 108) u110 110) u128 128),Z1375,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u85 Z1475 85),Z2642,(R u65 Z66 65)⟩,⟨(R u15 Z529 15),Z1586,(R u121 Z2936 121),(R u15 Z529 15)⟩,⟨Z970,(R u101 Z1938 101),Z3325,Z970⟩,⟨Z1213,(R Z2299 u173 173),Z4027,Z1213⟩⟩,⟨⟨(R u65 Z128 65),Z1513,(R u120 (R u100 Z2685 100) 120),(R u65 Z128 65)⟩,⟨Z718,Z1646,(R u121 Z3038 121),Z718⟩,⟨Z1038,(R u101 Z1996 101),Z3602,Z1038⟩,⟨(R u57 Z1239 57),Z2387,Z4063,(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1537,(R u120 Z2794 120),(R (R Z347 u69 69) u79 79)⟩,⟨Z819,(R u106 Z1755 106),(R u121 Z3132 121),Z819⟩,⟨(R u85 Z1106 85),(R u120 (R u100 Z2054 100) 120),Z3820,(R u85 Z1106 85)⟩,⟨Z1331,(R Z2434 u79 79),Z4140,Z1331⟩⟩,⟨⟨Z459,Z1557,Z2850,Z459⟩,⟨Z927,(R (R u100 Z1869 100) u108 108),(R (R (R Z3210 u110 110) u122 122) u128 128),Z927⟩,⟨(R u85 Z1157 85),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3932 u12 12) u76 76),(R u85 Z1157 85)⟩,⟨Z1390,(R (R Z2562 u58 58) u178 178),Z1390,Z1390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1422,(R Z2588 u122 122),(R u65 Z21 65)⟩,⟨(R u106 Z492 106),Z1562,(R (R u120 Z2909 120) u128 128),(R u106 Z492 106)⟩,⟨Z936,(R u101 Z1895 101),(R (R (R Z3236 u59 59) u64 64) u191 191),Z936⟩,⟨(R u85 Z1170 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3943,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1490 85),Z2647,(R u1 Z91 1)⟩,⟨Z558,Z1606,(R u121 Z2941 121),Z558⟩,⟨Z982,(R u37 Z1960 37),Z3500,Z982⟩,⟨Z1219,Z2332,Z4042,Z1219⟩⟩,⟨⟨(R u100 Z183 100),Z1518,(R u120 (R u100 Z2692 100) 120),(R u100 Z183 100)⟩,⟨Z777,(R Z1656 u128 128),Z3052,Z777⟩,⟨(R u85 Z1060 85),Z2020,Z3661,(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),Z2394,Z4072,(R u121 Z1271 121)⟩⟩,⟨⟨Z401,Z1542,Z2806,Z401⟩,⟨Z898,(R (R Z1787 u33 33) u36 36),(R u121 Z3150 121),Z898⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),Z3868,(R u85 Z1112 85)⟩,⟨(R Z1340 u122 122),(R (R Z2459 u64 64) u176 176),Z4152,(R Z1340 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1431,Z2594,(R u1 Z37 1)⟩,⟨(R u106 Z504 106),(R u15 Z1569 15),(R u57 Z2924 57),(R u106 Z504 106)⟩,⟨Z946,(R u37 Z1908 37),(R Z3261 u128 128),Z946⟩,⟨Z1187,(R Z2217 u108 108),Z3952,Z1187⟩⟩,⟨⟨(R u1 Z104 1),Z1503,Z2662,(R u1 Z104 1)⟩,⟨Z651,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R u121 Z2945 121) u122 122),Z651⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1970 37),Z3521,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2344,Z4049,(R u120 Z1223 120)⟩⟩,⟨⟨Z284,Z1524,Z2771,Z284⟩,⟨(R u15 Z785 15),(R (R (R Z1734 u33 33) u36 36) u42 42),(R (R (R Z3104 u108 108) u122 122) u128 128),(R u15 Z785 15)⟩,⟨(R u21 Z1078 21),(R u120 (R u100 Z2043 100) 120),Z3689,(R u21 Z1078 21)⟩,⟨Z1288,Z2411,Z4125,Z1288⟩⟩,⟨⟨Z405,Z1546,(R (R Z2830 u53 53) u56 56),Z405⟩,⟨(R Z906 u17 17),(R u100 Z1799 100),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z906 u17 17)⟩,⟨(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),(R (R Z3918 u12 12) u76 76),(R u21 Z1131 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2483 u108 108) u110 110),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1444 u76 76),(R (R Z2619 u59 59) u179 179),(R u65 Z63 65)⟩,⟨(R u15 Z524 15),Z1580,(R u57 Z2928 57),(R u15 Z524 15)⟩,⟨(R Z959 u17 17),(R Z1931 u166 166),Z3318,(R Z959 u17 17)⟩,⟨Z1199,(R Z2221 u108 108),Z4018,Z1199⟩⟩,⟨⟨(R u65 Z118 65),Z1510,(R u100 Z2681 100),(R u65 Z118 65)⟩,⟨Z671,Z1637,(R u121 Z3029 121),Z671⟩,⟨Z1032,(R Z1983 u167 167),Z3545,Z1032⟩,⟨(R u120 Z1227 120),Z2382,Z4057,(R u120 Z1227 120)⟩⟩,⟨⟨Z293,Z1532,(R u120 Z2791 120),Z293⟩,⟨Z797,(R u106 (R u100 Z1752 100) 106),(R u57 Z3112 57),Z797⟩,⟨(R u21 Z1085 21),(R u120 (R u100 Z2049 100) 120),Z3742,(R u21 Z1085 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2420,Z4133,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u65 Z440 65),Z1553,(R u120 Z2840 120),(R u65 Z440 65)⟩,⟨Z923,(R Z1817 u97 97),(R (R Z3206 u122 122) u128 128),Z923⟩,⟨(R u21 Z1144 21),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R Z3925 u12 12) u76 76),(R u21 Z1144 21)⟩,⟨Z1384,(R u57 Z2490 57),Z1384,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u85 Z1478 85),Z2643,(R u65 Z67 65)⟩,⟨(R u15 Z530 15),Z1588,(R u121 Z2937 121),(R u15 Z530 15)⟩,⟨Z971,(R u101 Z1941 101),Z3327,Z971⟩,⟨(R u120 Z1215 120),(R u101 Z2316 101),Z4033,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z129 65),Z1514,(R u120 Z2686 120),(R u65 Z129 65)⟩,⟨(R Z719 u110 110),Z1649,(R u121 Z3039 121),(R Z719 u110 110)⟩,⟨Z1039,(R u101 Z1998 101),Z3635,Z1039⟩,⟨(R u57 Z1242 57),Z2388,Z4064,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z1538,(R u120 Z2795 120),(R (R Z348 u69 69) u79 79)⟩,⟨Z823,(R u106 Z1756 106),(R u121 Z3137 121),Z823⟩,⟨(R u85 Z1107 85),(R u100 Z2055 100),Z3823,(R u85 Z1107 85)⟩,⟨(R Z1336 u122 122),Z2435,Z4141,(R Z1336 u122 122)⟩⟩,⟨⟨Z465,Z1558,(R Z2858 u117 117),Z465⟩,⟨Z929,(R (R u100 Z1870 100) u108 108),Z3211,Z929⟩,⟨(R u85 Z1159 85),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R Z3933 u12 12) u76 76),(R u85 Z1159 85)⟩,⟨Z1391,(R (R Z2563 u58 58) u178 178),Z1391,Z1391⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
