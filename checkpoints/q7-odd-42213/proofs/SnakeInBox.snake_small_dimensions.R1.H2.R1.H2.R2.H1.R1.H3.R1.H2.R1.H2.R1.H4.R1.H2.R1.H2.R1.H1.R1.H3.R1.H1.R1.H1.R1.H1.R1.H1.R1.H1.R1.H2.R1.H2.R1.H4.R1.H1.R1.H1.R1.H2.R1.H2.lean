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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 57349) (lf 57349)) (lf 8412526040113757855906) (lf 69823350956091) (lf 53332690051105)) (node (node (lf 9731907717) (lf 92369446043676) (lf 9731907717) (lf 9731907717)) (lf 1925293) (lf 15369609413) (lf 16712016103)) (node (node (lf 12147990677) (lf 123157382692916) (lf 12147990677) (lf 12147990677)) (lf 106114751766673) (lf 1062963875027648652) (lf 67076786634802)) (node (node (lf 6375612439) (lf 126459138850916) (lf 6375612439) (lf 6375612439)) (lf 136901614280873) (lf 122609976631495) (lf 1148555360443678942))) (node (node (node (lf 1335443) (lf 3342667) (lf 1335443) (lf 1335443)) (lf 100617059377319) (lf 140200686117051) (lf 8634112179769926238370)) (node (node (lf 9961593105863934074886) (lf 11275624488) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12685025453) (lf 8486466157489704943750) (lf 1941739)) (node (node (lf 3691175943) (lf 15772074038) (lf 3691175943) (lf 3691175943)) (lf 12550840499) (lf 16040714439) (lf 17114783975)) (node (node (lf 794657) (lf 17047576702) (lf 794657) (lf 794657)) (lf 12685107355) (lf 6376087579) (lf 3178761))) (node (node (node (lf 11074117765) (lf 3195245) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 106115691421873) (lf 1062975421309026468)) (node (node (lf 7674638256168252850312) (lf 15302156388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4228243471) (lf 745549) (lf 15906480301)) (node (node (lf 2147663880) (lf 14362894422) (lf 2147663880) (lf 2147663880)) (lf 846777897163571348) (lf 14027432081) (lf 8523833435)) (node (lf 123708011454609) (lf 68723839311925) (lf 12839492374438441861148) (lf 3227941))) (node (node (node (lf 10134610055) (lf 98965710602256) (lf 10134610055) (lf 10134610055)) (lf 8560081976655523119240) (lf 565315) (lf 9076870068535266394278)) (node (node (lf 12013756563) (lf 11274838056) (lf 12013756563) (lf 12013756563)) (lf 35737416622097) (lf 1925339) (lf 140203773452463)) (node (node (lf 33537319477269) (lf 17047249022) (lf 33537319477269) (lf 33537319477269)) (lf 135802505322647) (lf 14698602707) (lf 68727664771132)) (node (lf 55528894308389) (lf 106115557138605) (lf 69825364418639) (lf 3260721)))) (node (node (node (node (lf 155655) (lf 3293509) (lf 155655) (lf 155655)) (lf 1368103) (lf 4362592303) (lf 53332622835744)) (node (node (lf 1155085) (lf 10469531676) (lf 1155085) (lf 1155085)) (lf 1532067) (lf 56630687948871) (lf 1908965)) (node (node (lf 188435) (lf 15772057652) (lf 188435) (lf 188435)) (lf 12953460905) (lf 7449747535) (lf 2023603)) (node (node (lf 279240770828025870) (lf 138553766936676) (lf 279240770828025870) (lf 279240770828025870)) (lf 1116994424628740264) (lf 1108007568553951430) (lf 1148553160883421374))) (node (node (node (lf 1409359877) (lf 3293521) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 140200551866551) (lf 59930162274341)) (node (node (lf 113811198697607) (lf 12215148598) (lf 113811198697607) (lf 113811198697607)) (lf 15906218149) (lf 15638077639) (lf 1941613)) (node (node (lf 118209782145159) (lf 12885450816) (lf 118209782145159) (lf 118209782145159)) (lf 6863008549520194945170) (lf 53331750412305) (lf 16577781943)) (node (lf 2214830097) (lf 12550824091) (lf 14967070875) (lf 3162383))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (lf 468396903785332744) (lf 106115691323553) (lf 61029808365607)) (node (node (lf 1812111379) (lf 1925155) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 876623) (lf 1957999)) (node (node (lf 6107144219) (lf 15302418532) (lf 6107144219) (lf 6107144219)) (lf 1499191) (lf 1843409) (lf 16980598971)) (node (lf 303139) (lf 33538661785629) (lf 53332690034775) (lf 3227943))) (node (node (node (lf 13356032135) (lf 13087408144) (lf 13356032135) (lf 13356032135)) (lf 385069) (lf 1614019) (lf 9076870067985174806694)) (node (node (lf 1946329107) (lf 125355600674856) (lf 1946329107) (lf 1946329107)) (lf 35737416572945) (lf 6241787981) (lf 130857723298000)) (node (node (lf 3394345040695296950284) (lf 14362173526) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 9076653869361651925142) (lf 1720468) (lf 139105000063164)) (node (lf 88253503491431971867082756) (lf 139101174472877) (lf 123710025195735) (lf 3195187)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 69823216705591) (lf 123709957996704)) (node (node (lf 86321394720901) (lf 125354795368476) (lf 86321394720901) (lf 86321394720901)) (lf 4094042157) (lf 14430101703) (lf 2040041)) (node (node (lf 450583) (lf 105565330604086) (lf 450583) (lf 450583)) (lf 3691421747) (lf 5302181903) (lf 1859795)) (node (node (lf 423372451980951566) (lf 136354877866086) (lf 423372451980951566) (lf 423372451980951566)) (lf 4228358203) (lf 1108007568553853078) (lf 3195139))) (node (node (node (lf 2483134469) (lf 3277139) (lf 2483134469) (lf 2483134469)) (lf 127005338427527) (lf 1581121) (lf 486444291670442020)) (node (node (lf 26939175854089) (lf 1597475) (lf 26939175854089) (lf 26939175854089)) (lf 1433647) (lf 127557309087940) (lf 13429788191944845590572)) (node (node (lf 117659959222406) (lf 125357211287616) (lf 117659959222406) (lf 117659959222406)) (lf 32988906012692) (lf 15101206735) (lf 136905708339384)) (node (lf 53330676293661) (lf 35738222026805) (lf 68725987057755) (lf 3178773))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 101716705222821) (lf 106115288670369) (lf 495453140528414758)) (node (node (lf 3025491222364862709779) (lf 16644333688) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 16040452263) (lf 1695949) (lf 13503584176538449985582)) (node (node (lf 120409073885339) (lf 1925187) (lf 120409073885339) (lf 120409073885339)) (lf 30239925518358) (lf 1728595) (lf 9372081034554964132026)) (node (lf 1351843) (lf 95507501207548606221221916) (lf 69825498701911) (lf 3195179))) (node (node (node (lf 1140924421) (lf 126453501706256) (lf 1140924421) (lf 1140924421)) (lf 385059) (lf 1613893) (lf 66527500754985)) (node (node (lf 3557007381) (lf 136350717116456) (lf 3557007381) (lf 3557007381)) (lf 106114751783081) (lf 7315628109) (lf 130857454665904)) (node (node (lf 86322065875085) (lf 139652339056726) (lf 86322065875085) (lf 86322065875085)) (lf 106115288719541) (lf 1761367) (lf 2089087)) (node (lf 125905692598437) (lf 139100905971869) (lf 140202833862863) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 1597573) (lf 1597573)) (lf 56628540137479) (lf 8523341879) (lf 15101198496)) (node (node (lf 918828892453707908) (lf 136349911810076) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315234853) (lf 14430036103) (lf 893035)) (node (node (lf 5838921751) (lf 123157516910646) (lf 5838921751) (lf 5838921751)) (lf 3691405331) (lf 14027448519) (lf 17114800375)) (node (node (lf 4362346525) (lf 16644923512) (lf 4362346525) (lf 4362346525)) (lf 4228341811) (lf 6241869907) (lf 3285391))) (node (node (node (lf 10000343173) (lf 3293533) (lf 10000343173) (lf 10000343173)) (lf 8486322024707295297670) (lf 35738289143856) (lf 130307497435301)) (node (node (lf 2951695242168969052168) (lf 14362632278) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 7449485359) (lf 127557309087880) (lf 15906676941)) (node (node (lf 17593662603272) (lf 136352327729216) (lf 17593662603272) (lf 17593662603272)) (lf 103916265447573) (lf 123709085573265) (lf 2056315)) (node (lf 53330676293649) (lf 68723570860085) (lf 53332555702301) (lf 3277083))) (node (node (node (lf 4765048839) (lf 85771570872336) (lf 4765048839) (lf 4765048839)) (lf 128105521160357) (lf 869299194305052832) (lf 495452590436827174)) (node (node (lf 14161191059) (lf 17046986878) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715618958) (lf 1695939) (lf 17114718415)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107859607) (lf 12470404365078690807826) (lf 68727731888189)) (node (lf 1351717) (lf 139101174472891) (lf 8523620447) (lf 3326251))) (node (node (node (lf 92918464454791) (lf 138548129792016) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 13758931077) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 11879702673) (lf 14027432077) (lf 1007667)) (node (node (lf 6936696433977169445004) (lf 15772418144) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 51682885648406) (lf 69827176415294)) (node (lf 99517413499013) (lf 9298010295745849426076) (lf 1144037465621479630) (lf 3211583))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 35738356211759) (lf 53332622934096)) (node (node (lf 11342520453) (lf 98966515908636) (lf 11342520453) (lf 11342520453)) (lf 1433763) (lf 13758931077) (lf 136904835915945)) (node (node (lf 12147925125) (lf 125356405981236) (lf 12147925125) (lf 12147925125)) (lf 12953460909) (lf 1695823) (lf 2056439)) (node (node (lf 6375858209) (lf 15301697636) (lf 6375858209) (lf 6375858209)) (lf 136902151184553) (lf 135804653068487) (lf 1148555360443678910))) (node (node (node (lf 1597587) (lf 3178833) (lf 1597587) (lf 1597587)) (lf 96218610196615) (lf 106115691372719) (lf 1876069)) (node (node (lf 96216999387271) (lf 12080021539) (lf 96216999387271) (lf 96216999387271)) (lf 15906250925) (lf 14027382981) (lf 1958123)) (node (node (lf 5838921751) (lf 136351656640566) (lf 5838921751) (lf 5838921751)) (lf 12148170899) (lf 16040845519) (lf 17114783959)) (node (node (lf 4362346513) (lf 138555109113976) (lf 4362346513) (lf 4362346513)) (lf 16845873339) (lf 4501428942933745877018) (lf 3195149))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (lf 57727112241161) (lf 106115691421857) (lf 1062977070777794724)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449600047) (lf 876621) (lf 139104127590605)) (node (node (lf 2147647496) (lf 15033172035) (lf 2147647496) (lf 2147647496)) (lf 828761849185206420) (lf 15101206733) (lf 8523833403)) (node (lf 105563922071696) (lf 35738221912093) (lf 12839492372788972978204) (lf 3309861))) (node (node (node (lf 11208351879) (lf 100065222246416) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 581699) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 13087604776) (lf 14161240211) (lf 14161240211)) (lf 35737416605737) (lf 1053962173398220994) (lf 140203773255855)) (node (node (lf 51129505521685) (lf 123159664394326) (lf 51129505521685) (lf 51129505521685)) (lf 135801968320663) (lf 14430134419) (lf 563017030879117372)) (node (lf 55528088969221) (lf 106115557138589) (lf 6376054863) (lf 3309873)))) (node (node (node (node (lf 286727) (lf 3342661) (lf 286727) (lf 286727)) (lf 30239724216359) (lf 69823350956079) (lf 53332488618016)) (node (node (lf 42333143965709) (lf 13087506460) (lf 42333143965709) (lf 42333143965709)) (lf 1053944579064430754) (lf 56630687883271) (lf 15638241449)) (node (node (lf 3691175955) (lf 136351522422836) (lf 3691175955) (lf 3691175955)) (lf 11879653521) (lf 5436465167) (lf 2056419)) (node (node (lf 423355958903881742) (lf 139653278580836) (lf 423355958903881742) (lf 423355958903881742)) (lf 1116998273120780456) (lf 999917328870719638) (lf 9408965512754617893054))) (node (node (node (lf 2483101701) (lf 3342673) (lf 2483101701) (lf 2483101701)) (lf 127004935774343) (lf 140200551833775) (lf 486445941139456068)) (node (node (lf 95667176464518) (lf 12885426211) (lf 95667176464518) (lf 95667176464518)) (lf 15906349229) (lf 14027382921) (lf 68726792429645)) (node (node (lf 100065692762246) (lf 13087801408) (lf 100065692762246) (lf 100065692762246)) (lf 1482805) (lf 53331750395921) (lf 16577650871)) (node (lf 4362346525) (lf 16845856923) (lf 14698569883) (lf 3211535))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1006706695) (lf 1006706695)) (lf 468400752277372936) (lf 106115557171377) (lf 56631493189671)) (node (node (lf 3422724115) (lf 1335403) (lf 3422724115) (lf 3422724115)) (lf 16040468655) (lf 745539) (lf 69826438291535)) (node (node (lf 6107127827) (lf 15435874371) (lf 6107127827) (lf 6107127827)) (lf 34638307581975) (lf 15101206673) (lf 17114816731)) (node (lf 319523) (lf 68723570810925) (lf 69825498701915) (lf 3309863))) (node (node (node (lf 1122313) (lf 117657408552976) (lf 1122313) (lf 1122313)) (lf 368675) (lf 1630403) (lf 1908841)) (node (node (lf 3556941843) (lf 126455112319016) (lf 3556941843) (lf 3556941843)) (lf 11215908654132681343016) (lf 7315529805) (lf 130857723297968)) (node (node (lf 3394471143134332141580) (lf 15772336214) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 9076626847213796245654) (lf 14094467220) (lf 16980590780)) (node (lf 88255274378863047984037892) (lf 139101174472861) (lf 140202833862875) (lf 3227955)))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 8523341883) (lf 15101313184)) (node (node (lf 95118293082253) (lf 126454307012636) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 15503843527) (lf 16712016041)) (node (node (lf 712727) (lf 12214362166) (lf 712727) (lf 712727)) (lf 3959857203) (lf 7449862223) (lf 1859763)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 4094124083) (lf 9076798001593970114710) (lf 3227907))) (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 35738356260913) (lf 486445941139210276)) (node (node (lf 44531361898505) (lf 1335363) (lf 44531361898505) (lf 44531361898505)) (lf 3288719399) (lf 114362498449544) (lf 13429720636300764741676)) (node (node (lf 2214780949) (lf 126456722931776) (lf 2214780949) (lf 2214780949)) (lf 29140413874196) (lf 1712335) (lf 16712122552)) (node (lf 4362346513) (lf 35738222026781) (lf 53332555816989) (lf 3227925))) (node (node (node (lf 1543626759) (lf 3252619) (lf 1543626759) (lf 1543626759)) (lf 97318121808009) (lf 7121298999747529801888) (lf 4058752127208773959718)) (node (node (lf 10134659219) (lf 16912449571) (lf 10134659219) (lf 10134659219)) (lf 12819226767) (lf 1679555) (lf 17114718439)) (node (node (lf 102265051635858) (lf 1597547) (lf 102265051635858) (lf 102265051635858)) (lf 34088551759894) (lf 6107619411) (lf 2072701)) (node (lf 1368227) (lf 95509714816837451367415836) (lf 6510338135) (lf 3244331))) (node (node (node (lf 2751537157) (lf 9664552976) (lf 2751537157) (lf 2751537157)) (lf 483375) (lf 1459208065340948484) (lf 66527500738601)) (node (node (lf 3556941829) (lf 138549740404776) (lf 3556941829) (lf 3556941829)) (lf 11879702697) (lf 3984911095072614285324) (lf 129757943038128)) (node (node (lf 103914386186389) (lf 125359358771296) (lf 103914386186389) (lf 103914386186389)) (lf 101717107974313) (lf 52232641470535) (lf 69826438225983)) (node (lf 99517145063557) (lf 139100905906333) (lf 140202699612375) (lf 3195197)))) (node (node (node (node (lf 1204359) (lf 3244363) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 8523341871) (lf 1859683)) (node (node (lf 1171471) (lf 138548935098396) (lf 1171471) (lf 1171471)) (lf 7315365933) (lf 15503777927) (lf 909419)) (node (node (lf 3691175955) (lf 125356540198966) (lf 3691175955) (lf 3691175955)) (lf 3959840787) (lf 14966989007) (lf 16712130791)) (node (node (lf 6509830173) (lf 16912449643) (lf 6509830173) (lf 6509830173)) (lf 8254906427) (lf 8255152219) (lf 3293443))) (node (node (node (lf 11074084997) (lf 3342685) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 35738289143840) (lf 1062977070778040516)) (node (node (lf 97317584773257) (lf 15033172003) (lf 97317584773257) (lf 97317584773257)) (lf 4228243495) (lf 127557309071496) (lf 15906676909)) (node (node (lf 17593662603272) (lf 138551351017536) (lf 17593662603272) (lf 17593662603272)) (lf 101716973625493) (lf 14027448465) (lf 8523849851)) (node (lf 106113677893777) (lf 68723570860061) (lf 68725987057693) (lf 3293467))) (node (node (node (lf 10134560903) (lf 9663963152) (lf 10134560903) (lf 10134560903)) (lf 101716705222793) (lf 869299194036617376) (lf 131407143526599)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 1794255) (lf 17114718383)) (node (node (lf 119859250946194) (lf 16912449603) (lf 119859250946194) (lf 119859250946194)) (lf 105015642841239) (lf 1761491) (lf 68726792364093)) (node (lf 29140078370853) (lf 103916399665309) (lf 69825364451415) (lf 3178801))) (node (node (node (lf 9731907719) (lf 139647641436176) (lf 9731907719) (lf 9731907719)) (lf 1433773) (lf 1876165) (lf 16712016103)) (node (node (lf 10537312403) (lf 12080144436) (lf 10537312403) (lf 10537312403)) (lf 106114751766697) (lf 15906480325) (lf 811091)) (node (node (lf 846763051944411276) (lf 136354475212896) (lf 846763051944411276) (lf 846763051944411276)) (lf 136901614297257) (lf 47834259308566) (lf 69826371108926)) (node (lf 125906229502117) (lf 1564735) (lf 1144036915530088654) (lf 3244351))))) (node (node (node (node (node (lf 286725) (lf 3227973) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 4362592311) (lf 436900847076114464)) (node (node (lf 11342585993) (lf 100066027552796) (lf 11342585993) (lf 11342585993)) (lf 1532079) (lf 15369543813) (lf 15638257833)) (node (node (lf 810733704834072708) (lf 126455917625396) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879686289) (lf 5436465223) (lf 2023651)) (node (node (lf 6375858203) (lf 15772450916) (lf 6375858203) (lf 6375858203)) (lf 864792845495992488) (lf 122609976533143) (lf 1148555360443547838))) (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 140200686117047) (lf 59930162520101)) (node (node (lf 113809185431687) (lf 12080930868) (lf 113809185431687) (lf 113809185431687)) (lf 12684992677) (lf 15637995717) (lf 1925347)) (node (node (lf 47832446984199) (lf 138550679928886) (lf 47832446984199) (lf 47832446984199)) (lf 12550856883) (lf 8781650092566125265038) (lf 17114783927)) (node (node (lf 6509830161) (lf 139654620758136) (lf 6509830161) (lf 6509830161)) (lf 12819325083) (lf 14967070931) (lf 3244301))) (node (node (node (lf 13221666949) (lf 3342701) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 106115691389105) (lf 1892455)) (node (node (lf 1204243) (lf 15436374118) (lf 1204243) (lf 1204243)) (lf 4058562945784431820814) (lf 647235) (lf 139104127590573)) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (lf 846776247694688404) (lf 123709085556881) (lf 17114833147)) (node (lf 123156108116112) (lf 68723839311917) (lf 12839492374438441746460) (lf 3162407))) (node (node (node (lf 11208417415) (lf 105562780467216) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034123400) (lf 680003) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941055115281) (lf 1679437) (lf 9372022478413690945710)) (node (node (lf 51129237020685) (lf 125358687682646) (lf 51129237020685) (lf 51129237020685)) (lf 7010591510958326464662) (lf 14698569875) (lf 68726725247036)) (node (lf 55528894341157) (lf 139101174472885) (lf 8523604055) (lf 3326257)))) (node (node (node (node (lf 548871) (lf 3162439) (lf 548871) (lf 548871)) (lf 56628003282983) (lf 8523358271) (lf 123710025113761)) (node (node (lf 9887797121270329483268) (lf 117658213859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 12027664488512300269574) (lf 16712016101)) (node (node (lf 5838659603) (lf 138550545711156) (lf 5838659603) (lf 5838659603)) (lf 12953460881) (lf 6375989319) (lf 2056403)) (node (node (lf 423372451980984342) (lf 15435915366) (lf 423372451980984342) (lf 423372451980984342)) (lf 1116998273120764072) (lf 1108007568553951382) (lf 3162371))) (node (node (node (lf 4630585349) (lf 3162451) (lf 4630585349) (lf 4630585349)) (lf 100617059360903) (lf 1144019871287689390) (lf 486445941139456036)) (node (node (lf 113259362508934) (lf 12886237248) (lf 113259362508934) (lf 113259362508934)) (lf 15906218125) (lf 15637995657) (lf 68726792429613)) (node (node (lf 117657878806662) (lf 117660629778496) (lf 117657878806662) (lf 117657878806662)) (lf 33538661720085) (lf 1513254010252525584) (lf 2039929)) (node (lf 6509830173) (lf 9224227824150620029082) (lf 16846119067) (lf 3244303))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 468400752277356552) (lf 106115557171361) (lf 61029808136231)) (node (node (lf 5570207763) (lf 1925283) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 876635) (lf 69826438291503)) (node (node (lf 10404369013426366930962) (lf 15436636262) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 34088551858214) (lf 1712273) (lf 17114816699)) (node (lf 417827) (lf 68723570810909) (lf 6510338139) (lf 3326247))) (node (node (node (lf 1140924423) (lf 123154966773776) (lf 1140924423) (lf 1140924423)) (lf 483373) (lf 1728707) (lf 66527500755045)) (node (node (lf 29139004465171) (lf 11275165736) (lf 29139004465171) (lf 29139004465171)) (lf 11215841098488869093392) (lf 6241755205) (lf 1071986469257216176)) (node (node (lf 88521223397525) (lf 136353804124246) (lf 88521223397525) (lf 88521223397525)) (lf 9076653869361651826838) (lf 14094467220) (lf 139105000063164)) (node (lf 99517413531813) (lf 103915996946589) (lf 123710025162959) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 1204357) (lf 1204357)) (lf 30239724199943) (lf 4228309039) (lf 123709957996704)) (node (node (lf 112710479126669) (lf 10469859356) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 13893165191) (lf 1908905)) (node (node (lf 3691175943) (lf 13087719478) (lf 3691175943) (lf 3691175943)) (lf 3557187603) (lf 7449731087) (lf 1728691)) (node (node (lf 270365) (lf 139653412798566) (lf 270365) (lf 270365)) (lf 4094124059) (lf 1794139) (lf 3252619))) (node (node (node (lf 4630683653) (lf 3244381) (lf 4630683653) (lf 4630683653)) (lf 6715398561535624495238) (lf 35738221944865) (lf 130307766132901)) (node (node (lf 2951623176328392572936) (lf 1597603) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 4228259887) (lf 1044949476048404616) (lf 13429788191944845393964)) (node (node (lf 1543675913) (lf 12885778496) (lf 1543675913) (lf 1543675913)) (lf 32988905898004) (lf 14027448465) (lf 136905708339384)) (node (lf 6509830161) (lf 68723839311931) (lf 68725718605853) (lf 3277077))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (lf 128104984289445) (lf 869299194305118384) (lf 468430992672604198)) (node (node (lf 10403094675) (lf 16912769148) (lf 10403094675) (lf 10403094675)) (lf 16040583343) (lf 1794253) (lf 16040911055)) (node (node (lf 119857237680274) (lf 1925315) (lf 119857237680274) (lf 119857237680274)) (lf 105015777091751) (lf 5839151123) (lf 68727732019293)) (node (lf 1466531) (lf 106115557187765) (lf 69825498701903) (lf 3260715))) (node (node (node (lf 2751602697) (lf 15771762704) (lf 2751602697) (lf 2751602697)) (lf 876591) (lf 1679557) (lf 15638257893)) (node (node (lf 29139004465157) (lf 139649252048936) (lf 29139004465157) (lf 29139004465157)) (lf 106114751783057) (lf 14027432133) (lf 1007715)) (node (node (lf 88521223348365) (lf 126458870415456) (lf 88521223348365) (lf 88521223348365)) (lf 136901614297269) (lf 52232641372183) (lf 69827176546398)) (node (lf 125906229469349) (lf 7084401006900703232156) (lf 140202699579599) (lf 3244349)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 96114251527134608856891438) (lf 6913040483)) (node (node (lf 1140973575) (lf 139648446742556) (lf 1140973575) (lf 1140973575)) (lf 3984766962290204639244) (lf 127008023109831) (lf 876643)) (node (node (lf 5838659603) (lf 126456051843126) (lf 5838659603) (lf 5838659603)) (lf 92484965266054652776169490) (lf 16040730831) (lf 16712130775)) (node (node (lf 270353) (lf 16913358972) (lf 270353) (lf 270353)) (lf 12819341499) (lf 6376087635) (lf 3326211))) (node (node (node (lf 13221568645) (lf 3318163) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 35738289045536) (lf 1062977070778040484)) (node (node (lf 6493974569610265067656) (lf 15033720928) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3154436111) (lf 647245) (lf 16980484301)) (node (node (lf 2147663892) (lf 139650862661696) (lf 2147663892) (lf 2147663892)) (lf 103915996881045) (lf 15101206733) (lf 8389615707)) (node (lf 123705863938193) (lf 35738221977645) (lf 68725718491165) (lf 3178789))) (node (node (node (lf 11208302727) (lf 10939924496) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 869298094524989600) (lf 131407143297191)) (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (lf 35737416622121) (lf 1925327) (lf 16040714415)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 105015642742935) (lf 1794259) (lf 68727664902236)) (node (lf 55528357437477) (lf 139100906021045) (lf 6376087639) (lf 3211569))) (node (node (node (lf 11342520455) (lf 10469269532) (lf 11342520455) (lf 11342520455)) (lf 1417379) (lf 1613957) (lf 1908967)) (node (node (lf 12147925139) (lf 13087703092) (lf 12147925139) (lf 12147925139)) (lf 97318390276241) (lf 13758931085) (lf 811059)) (node (node (lf 846764701413179532) (lf 138553498501216) (lf 846764701413179532) (lf 846764701413179532)) (lf 106115288703145) (lf 51682885550102) (lf 572024230268092478)) (node (lf 125906229436549) (lf 35738356244535) (lf 1843297) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (lf 8412526040113556504708) (lf 69823350956087) (lf 53332622934048)) (node (node (lf 756683911430455428) (lf 105563585773596) (lf 756683911430455428) (lf 756683911430455428)) (lf 1925295) (lf 1630279) (lf 16712016101)) (node (node (lf 1237015) (lf 12080472116) (lf 1237015) (lf 1237015)) (lf 106114751733905) (lf 6376005711) (lf 2023635)) (node (node (lf 6375858199) (lf 136354743648356) (lf 6375858199) (lf 6375858199)) (lf 1116998273120780468) (lf 135804653068439) (lf 1148555359906676926))) (node (node (node (lf 1089541) (lf 3244369) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 140200686117039) (lf 59930430971973)) (node (node (lf 113811198713999) (lf 12214255651) (lf 113811198713999) (lf 113811198713999)) (lf 11611185293) (lf 13356277897) (lf 2056427)) (node (node (lf 118209782145171) (lf 139650191573046) (lf 118209782145171) (lf 118209782145171)) (lf 12282388627) (lf 1712209) (lf 16577781975)) (node (node (lf 6510092321) (lf 139654889193596) (lf 6510092321) (lf 6510092321)) (lf 16845889723) (lf 16846151899) (lf 3260685))) (node (node (node (lf 13221798021) (lf 3162479) (lf 13221798021) (lf 13221798021)) (lf 468400752277372964) (lf 106115691389089) (lf 57731273252903)) (node (node (lf 1543675923) (lf 876579) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 745551) (lf 9298226494919463764140)) (node (node (lf 3959660571) (lf 15301640259) (lf 3959660571) (lf 3959660571)) (lf 846777897163456660) (lf 14027432081) (lf 16980599003)) (node (lf 1335331) (lf 68723839311901) (lf 1826911) (lf 3211559))) (node (node (node (lf 13355901063) (lf 9664225296) (lf 13355901063) (lf 13355901063)) (lf 8560118009301034107016) (lf 811075) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 123156577386536) (lf 1220629) (lf 1220629)) (lf 35737416605713) (lf 5436448837) (lf 16040960209)) (node (node (lf 2213753419977885646860) (lf 126458199326806) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 9076653869361651925158) (lf 1720516) (lf 16980590828)) (node (lf 55528894275589) (lf 106115557073053) (lf 8523604047) (lf 3162419)))) (node (node (node (node (lf 548883) (lf 3211591) (lf 548883) (lf 548883)) (lf 30239321546759) (lf 4228341815) (lf 15101313232)) (node (node (lf 9887797121271134789636) (lf 123155772080156) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703013) (lf 12027736546106338197510) (lf 136904835899561)) (node (node (lf 188423) (lf 139650057355316) (lf 188423) (lf 188423)) (lf 1466419) (lf 7449731143) (lf 2056371)) (node (node (lf 423372451980984334) (lf 15772467302) (lf 423372451980984334) (lf 423372451980984334)) (lf 1531963) (lf 1108003719927611542) (lf 3187075))) (node (node (node (lf 1409392645) (lf 3195219) (lf 1409392645) (lf 1409392645)) (lf 127005875364007) (lf 1144019321196298414) (lf 468429893160960036)) (node (node (lf 113261375774854) (lf 548899) (lf 113261375774854) (lf 113261375774854)) (lf 8707709976289488437388) (lf 14027366537) (lf 68726792233005)) (node (node (lf 117659959222418) (lf 123158187999296) (lf 117659959222418) (lf 117659959222418)) (lf 32988906012708) (lf 1513262256791076880) (lf 16712122600)) (node (lf 35736342732817) (lf 1548349) (lf 1126021967331868826) (lf 3260687))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 97318121824421) (lf 106115557105825) (lf 495453140528414790)) (node (node (lf 5570224147) (lf 16643981347) (lf 5570224147) (lf 5570224147)) (lf 11745419407) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 120407060603027) (lf 876611) (lf 120407060603027) (lf 120407060603027)) (lf 34088551858198) (lf 15101206673) (lf 16846119099)) (node (lf 811043) (lf 68723570745373) (lf 53332690001999) (lf 3162411))) (node (node (node (lf 2751537159) (lf 125353990062096) (lf 2751537159) (lf 2751537159)) (lf 876589) (lf 1859779) (lf 57731273498665)) (node (node (lf 1946329093) (lf 15771959336) (lf 1946329093) (lf 1946329093)) (lf 11215908654132681342992) (lf 7315497029) (lf 130857723101360)) (node (node (lf 103914654638235) (lf 138552827412566) (lf 103914654638235) (lf 103914654638235)) (lf 9076653868811560468630) (lf 1605780) (lf 16980476092)) (node (lf 95119098552453) (lf 139100905971885) (lf 140202833862871) (lf 3309875)))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 69823216672815) (lf 123709957996704)) (node (node (lf 112711552966797) (lf 15771861020) (lf 112711552966797) (lf 112711552966797)) (lf 4094009381) (lf 15503909063) (lf 16712016041)) (node (node (lf 5838659591) (lf 117659958689846) (lf 5838659591) (lf 5838659591)) (lf 3959873587) (lf 4058707078566841466894) (lf 1126035161941164210)) (node (node (lf 2214830097) (lf 16643981419) (lf 2214830097) (lf 2214830097)) (lf 8254890043) (lf 6376104027) (lf 3260675))) (node (node (node (lf 4630814725) (lf 3277149) (lf 4630814725) (lf 4630814725)) (lf 8486285992611741450374) (lf 292768064666468384) (lf 128108474179749)) (node (node (lf 2951695233922430500872) (lf 14362001443) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3288719375) (lf 127556637982856) (lf 16980484325)) (node (node (lf 2214764553) (lf 15772155968) (lf 2214764553) (lf 2214764553)) (lf 103916265447589) (lf 15101206735) (lf 16712007864)) (node (lf 6510092321) (lf 33539064504349) (lf 68725987057741) (lf 3293461))) (node (node (node (lf 4764917767) (lf 3219847) (lf 4764917767) (lf 4764917767)) (lf 101716168319113) (lf 869299194305118368) (lf 495453140528185382)) (node (node (lf 12013707411) (lf 17046683683) (lf 12013707411) (lf 12013707411)) (lf 16040452239) (lf 1925325) (lf 16040911023)) (node (node (lf 119859250954395) (lf 16643981379) (lf 119859250954395) (lf 119859250954395)) (lf 105015777091735) (lf 6107586579) (lf 68727732019261)) (node (lf 1859747) (lf 106115557187741) (lf 6510338127) (lf 3309867))) (node (node (node (lf 9740061023700435124228) (lf 136349106503696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 876603) (lf 15369609413) (lf 15638257893)) (node (node (lf 10182836931262867980292) (lf 100067638165556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12953460911) (lf 15906513101) (lf 1007699)) (node (node (lf 103914654638229) (lf 15033262176) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 51682885648454) (lf 69827176546366)) (node (lf 125905424130181) (lf 9298023808194401632412) (lf 1008928926708973774) (lf 3277117)))) (node (node (node (node (lf 1597575) (lf 3293515) (lf 1597575) (lf 1597575)) (lf 88859811120685952352403462) (lf 106115691405495) (lf 15504023779)) (node (node (lf 5301739535) (lf 11274616867) (lf 5301739535) (lf 5301739535)) (lf 11879686309) (lf 127008023044231) (lf 1007723)) (node (node (lf 47832446984211) (lf 12214689846) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 14966972615) (lf 16712130743)) (node (node (lf 532513) (lf 17046683755) (lf 532513) (lf 532513)) (lf 12685107379) (lf 8255168603) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 35738154827808) (lf 1044961022799544484)) (node (node (lf 7674638247921714299016) (lf 15301640227) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7449468967) (lf 630851) (lf 16980484269)) (node (node (lf 1476558856) (lf 14362001475) (lf 1476558856) (lf 1476558856)) (lf 846777897163571364) (lf 1712333) (lf 8389615675)) (node (lf 123708011454621) (lf 35738221977629) (lf 12839366271999406604316) (lf 3195173))) (node (node (node (lf 13355786375) (lf 92368640737296) (lf 13355786375) (lf 13355786375)) (lf 8560118009301034123428) (lf 1597507) (lf 9076870068535266394310)) (node (node (lf 14161207443) (lf 105564391079976) (lf 14161207443) (lf 14161207443)) (lf 26941189333009) (lf 1794243) (lf 140203773452495)) (node (node (lf 33537319477275) (lf 17046683715) (lf 33537319477275) (lf 33537319477275)) (lf 135802505322663) (lf 1728659) (lf 68727664902204)) (node (lf 29139809902597) (lf 139100906021021) (lf 8523604059) (lf 3244337))) (node (node (node (lf 92918464454789) (lf 10940022812) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 15369543813) (lf 15638257833)) (node (node (lf 10537312389) (lf 117659824472116) (lf 10537312389) (lf 10537312389)) (lf 11879686313) (lf 15906480269) (lf 679987)) (node (node (lf 4228128791) (lf 139653010145376) (lf 4228128791) (lf 4228128791)) (lf 136902151184565) (lf 423386199232135190) (lf 140203773386943)) (node (lf 6641602578041397330052) (lf 4362592315) (lf 53332690051153) (lf 3350935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6644d4c4050875 0xd94384836c9357 0xdb618f836886cb 0x10644d6c73b0ef1) (w 0x1084213828a935f 0x26c637b87788843 0x16224d9c5d30af9 0x26ba4dac7230bea)) (q (w 0x16dc30349b78bb2 0x13f627e817a9373 0x26ee03780730021 0x9e420b820b0699) (w 0x1e543de87d303d6 0x443c687930f1e 0x1c243898660937b 0x26405280be937f))) (q (q (w 0x1c343c040a589c6 0x1be41a749c18e0e 0x15e24e2c7791387 0x1c342b449c78dfe) (w 0xd3a4e5c7671393 0x273e09189cd8622 0x16324e8c7450ecd 0x1cec3b049d38e46)) (q (w 0xd1412b834093ab 0x2766091857a93af 0x162e2c587070b21 0x15aa2c8c5ed0922) (w 0x277608189db88fa 0xefc4efc0f10661 0x44c4d949e18dfe 0x278e30e864e9367)))) (q (q (q (w 0x1cda4f2c7450ed5 0x1adc4e849e78d22 0x24ec49e893113d3 0x27b642b881893d7) (w 0x27924f7c5490c1d 0x1c6c39a49f187ca 0x1cda4fac68113e7 0x1adc31d49f78d2e)) (q (w 0x125c2c749f988f6 0x27f637b877493f7 0x11d42b349ff8aee 0x280e3a287689403) (w 0x1de2502c4990b15 0x1e643d74a07880e 0x1ebe1c089f68f33 0x25ca502c5ef1409))) (q (q (w 0x7b41454a098cda 0x283638483409417 0xb0616082bd0699 0x1172507c4750add) (w 0x152430c4a118612 0x285618883329427 0x285e38c871d12e1 0x1a5c50cc71f0e69)) (q (w 0x286e35b876e8d2f 0x133c3eb883d103d 0x1c743994a1d84f2 0x2886113836a943f) (w 0xd02511c71f0e65 0x289e07e8a258646 0x1456288851513fd 0x924ffc30908a9))))) (q (q (q (q (w 0xfec1b44a298932 0x28b61f2876a9457 0x1f62517c3af0ed5 0x15a23ecc2790f3e) (w 0x1c941b44a318ab6 0x28d637e862e9467 0xa2a51bc3f10ed5 0x28e6214842b0d7e)) (q (w 0x12e251dc7490515 0xa2a51ec4b709ea 0x25640124a3f853e 0x1af43b7495991a2) (w 0x11d407d856e9483 0x29162e886089487 0x291e11487290ccd 0xa2a524c22106c9))) (q (q (w 0x11ac5144a4b8852 0x2936354876e9453 0xdaa527c7410ef1 0x16ba528c7070e2a) (w 0x1f5c13c4a538e8e 0x295638c87328faf 0x295e342822b04c9 0x1ba252cc5210dc9)) (q (w 0x53c2d74a5b89f6 0x1c0c3b54a5d8aca 0x29864d8857894bf 0x22a4531c72b06d5) (w 0x992532c1d303aa 0x29a634a8a678612 0x29ae2dd83cd0ec1 0xd32536c3110661)))) (q (q (q (w 0x11ec31f4a6f880e 0x11d429f84ba94e3 0x29d6188834c94e7 0x1d8253bc3cd065d) (w 0xfec1a64a798df2 0x133c4f6884894f7 0x91a53ec6cf13db 0x1be45034a7f83b2)) (q (w 0x2a0e206843c9503 0x1d143c04a85834e 0x2a264298792950f 0xa2a545c0110fa6) (w 0x206a546c3dd07de 0x2a2626780111512 0x1d82547c6a90ebd 0x282c1a14a91878e))) (q (q (w 0x2a4e188832e9417 0x18b254ac8531035 0xc7c1a14a978dea 0x2a6e2e885769533) (w 0xf7e1ef83f30515 0x1e7254ec1e10c5d 0xc8c072479d8f3e 0x2a7e19287168f3f)) (q (w 0x91a07cc0f91449 0xc941454a2583c2 0x2a8e2038a749543 0x1de2552c7470e2d) (w 0x107c22b4aa78832 0x2aae1d784589553 0x1bac28c86c109c5 0x1ba228cc46b0de2)))))) (q (q (q (q (q (w 0x1b1c556c6f10546 0x1d341454aaf8dd2 0x174408c857c9563 0x2ad638d872e9567) (w 0x50255bc0e702f5 0x149c3054ab9820e 0x1e543c980109577 0xb341638454957b)) (q (w 0x1bc427b86c6957f 0x149c3784ac18dd6 0x2b1603a81409587 0x4f2563c7d910a1) (w 0x13bc3ae4ac9820e 0x8bc55083689597 0xc7c19f4aa183a6 0x2b3e112828a959b))) (q (q (w 0x9e2568c30708a5 0x1f4c13c4a8b9516 0x2b4e37e834c8fa7 0x18aa56ac3fb0f15) (w 0x206c2674ad78dea 0x2b661ea828a9037 0xfb61f683db0515 0x1a9c38783a31415)) (q (w 0x2b6e15283409417 0x26ea194c0e10651 0x18f23c9c7950f26 0x4441a947958d8a) (w 0x6dc0d688869377 0x2b7e37c877895bb 0x1e363c7878d0021 0x1c5a3c7c4191375)))) (q (q (q (w 0x6b430340df81be 0x2b8e212878295c3 0x2ac2572c1070af9 0x171c3034ab18d4e) (w 0x2ba603a886a95cf 0xeb2575c1150281 0x39c09e4aed864a 0xd4a578c10715df)) (q (w 0x1d143c14af3880a 0x24b41bc891695eb 0x1b3c2008ac695ef 0x2b1e3ba87790586) (w 0x15a257cc31106a1 0x1bfc1a84afb81ce 0x121431f4afd8af6 0x2c061ba873495ff))) (q (q (w 0x2b52581c0f30285 0x1cec5354ad58e72 0x2c16242856e94d7 0x2c1e2af83270e2d) (w 0xcc2584c11915f9 0x64c3044b0b8df2 0x2c3e1878342961b 0x14b2588c40514e9)) (q (w 0x1632589c83d1052 0xea438b4b158ab6 0x10343bc4b178756 0x2b661f08ad89633) (w 0x15ba58dc2a507ed 0x156c2b54b1d88e2 0xf1c0d5843e963f 0x2c662f28b189643))))) (q (q (q (q (w 0xccc591c6fd0c59 0x1bc427b86ea964b 0x2ca616780ae964f 0x2cae010801d0259) (w 0x2cb62bd86fb0c9d 0x116c22b82f515b1 0x11741808420965f 0x6744314b3188ae)) (q (w 0x2cd62a584b29667 0x51e0a381491439 0x4b20a4c5490965 0xa2a59bc0150026) (w 0x17b42c44b398dc2 0x15842f485889677 0x2cfe2b1858e967b 0x25625a0c72b024e))) (q (q (w 0x2d160328b43824e 0x1cac21285ef0f09 0xf944ce8ad8968f 0xf5c1f3828a9693) (w 0x200e42b88029697 0x80c19f4b4d904a 0x11725a7c27f0642 0x1a41b54b51837e)) (q (w 0x1b3450e4b5380ce 0x1bec32a4b558d96 0x2d6630f866096af 0x116a5adc5e5135d) (w 0x108c5a54b5d85ee 0x2aa25afc45b08ba 0xc0c17b828b1696 0x14f430c4aa996be)))) (q (q (q (w 0x14dc2f6861696c3 0x1b24243866896c7 0x2d9e2f289a696cb 0x2da6104810706d5) (w 0xd0c1a0839d1635 0x2dae163845a9637 0x108456c830108b9 0xc060e08b2f084e)) (q (w 0xa2a5b6c70f0681 0x117420f84230606 0x8bc1b34b6f88ae 0x2d5e5ab857a96e3) (w 0xd9a5b9c41f0515 0x18ba5bac725084a 0x19411a4b7788e2 0x1da25bcc2cd06ba))) (q (q (w 0x39c1a34b7b8d6e 0x28fe1648a3e96fb 0x2dfe34485490de1 0x425c0c4ff0131) (w 0x8444c8479d8f3a 0x2e1639086609707 0x19925c3c5e90b15 0x2e2630f86750e4e)) (q (w 0xd9a5c5c2f715b1 0xdaa5b5c42316d6 0x108c56c4b8d8466 0x10b25c7c45d08b6) (w 0x1b4c11b442d873a 0x1c943c183670db6 0x292e2158a4a9723 0xd9a5c9c1fd0685))))))) (q (q (q (q (q (q (w 0x10ac3c18b9585a2 0xdaa5cbc7250e8a 0x2e6618f836d059a 0x2dc25cdc61d0ca1) (w 0x1ca41b64b718e52 0xdb45cc842c973b 0x2b6e56d8342885b 0x30a5cfc5ef13a5)) (q (w 0x187432a4ba18a9e 0xc7c21683409747 0x1094392836c885b 0xc7c5cb8a8c974b) (w 0x2e9e5588782972f 0xd0c2b5847b0405 0x152433e84b89753 0x4c400d812e9757))) (q (q (w 0x1ae423b863a825f 0xfa41ec828a8263 0x9ec14283f8975b 0x2ec63878782975f) (w 0x2eaa5d9c73b0eed 0x1cec58c4bab8936 0x24941e38884976b 0x1e1436d8ab0976f)) (q (w 0xfec3c24bb98f12 0x2eee37c8739069e 0x2a562678a951009 0x2e2e5c78b8b16dd) (w 0x2e3e1f0830308b9 0x2ef63b3870b0c81 0x1e1e3c387030f11 0x80a3c4c5e51359)))) (q (q (q (w 0x2ca25dfc041054e 0x74c5bc4b2980c6 0x2efe0e88bbe96f3 0x1b923a8c6a70ea1) (w 0x11ac25046e58d46 0x188623786208943 0x8e211ac1d30469 0x74c11b423983a6)) (q (w 0x1b1e35086c6846f 0x7fa101c1d10405 0x74410241ff83a2 0x81e0e88206840b) (w 0x2962100c1d10401 0x1c743974a598d46 0xca61d483289783 0x2e921d4c71f1601))) (q (q (w 0x74451f4ba586e2 0x1ad634c86b4947f 0x1ac2359c6990d65 0x72c10d46b18d32) (w 0x87e0e5821e8437 0xc7210ec1cb0439 0x11942ac431d839a 0x1236231848c8ab3)) (q (w 0x7a2247c463091d 0x1a6c36841e98392 0x11ce23084728da3 0x7aa367c69b0d9d) (w 0x1f452b41eb8392 0x1a5e1bd869694af 0x1462550c7291541 0xa245a745198502))))) (q (q (q (q (w 0x14562f08514969f 0x2d525e1c5bb15c1 0x7c0524b558d36 0x26f60e489bc814b) (w 0x423cdc79b0021 0x1e5c00847918f22 0x1e5e3e782788023 0x9e23e7c7d104f1)) (q (w 0x1fac18e42798faa 0x1f563f6831c8fa3 0xc723f4c7e90639 0x1f9c18e47eb8fde) (w 0x1f9e40b84ce863b 0x133a3f6c819099d 0x207c26747ef903a 0x133e41084ce902f))) (q (q (w 0x156240cc8310ab1 0x20b42ac481d905e 0x1ea642a87a88ab3 0x20323e2c8550f89) (w 0x2154423480d90aa 0x1e5e42a8796903f 0x1f9a18ec8550639 0x21542ac47e790aa)) (q (w 0x1e8e42b87a28ab3 0x1fca3dfc8570f7d 0x215c42047f390ae 0x1e4642b87909043) (w 0x1fa23e7c8570f9d 0x215c3f647e990ae 0x207642b881c8fdb 0x1f023d9c8530f65)))) (q (q (q (w 0x214c3e447c190a6 0x201642988048f93 0x1f42408c8531021 0x213440347d190a6) (w 0x1e9e42687a6900f 0x423f0c84d0fc1 0x213413c4011909a 0x1fbe42687ee84f3)) (q (w 0x1eea3dbc83d0f6d 0x20f440447bb907a 0x204e41e88129013 0x20e2414c83d1051) (w 0x20f43cd482d907a 0x205e41e88168f37 0x1f923e6c7ff0f99 0x255401247e58ffe))) (q (q (w 0x136626c80248fff 0x92236c46d0049 0x22c4012446988d2 0x20c64a98024905f) (w 0x9222fc45f0049 0x11bc012446b88d6 0x134e269802488df 0x9226fc4df0049)) (q (w 0x2524012483991c6 0x21064958024907b 0x92423c95d0049 0x2504012484d92c2) (w 0x215648a802490a7 0x9242bc94d0049 0x23f401248b1928a 0x21a6434802491c7)))))) (q (q (q (q (q (w 0x138a012c88b0049 0x22d427140238046 0x6600c84e29117 0x222a00fc01f09c5) (w 0x23343ff44e3919a 0x18860eb86208fff 0x20ba194c1d50651 0x232c418482f838e)) (q (w 0x117e459845e9063 0x20e2237c1d708dd 0x230441e48399142 0x21064568840907b) (w 0x2132423c8d5108d 0x22e4429484d91b2 0x2156454885490a7 0x22c242bc8c510ad))) (q (q (w 0x2294471488b917a 0x217642e88689163 0xd92012c87f0049 0x4c05248699542) (w 0x22d60f08b24814b 0x233600f801908d9 0x238e2af89c10db2 0x18ca47ec405139d)) (q (w 0x28d4197491583c2 0x17c4466492b83c2 0x157435086bd11c6 0x23362b489cb0abe) (w 0x15bc2af847d08d9 0xf0444d48e38ad2 0xc4c5454941877e 0xcc40ef8945862a)))) (q (q (q (w 0x11ec25d4949866a 0x80a4a6c5490d12 0x254e1a18adb0076 0x6400f802312b1) (w 0x48c1a749559332 0x1ca4332495d880a 0x1ba24e5c22912c3 0x7a51ac6b90a86)) (q (w 0x1daa550c5eb0be2 0xa7c1034b258556 0x8ac3428a5704c6 0x2b6c1fb8340978b) (w 0x28ca5e3c70f0e9a 0x103421d4bc99496 0x152434a84b89797 0x2f3e1df8bca979b))) (q (q (w 0x1a6414a84ef1439 0x1baa5e8c62d0c5e 0x205a5e9c67f0da6 0x249a5eac5e30bba) (w 0xd0a5ebc40d080a 0xf1c4414bd983e6 0x14dc3074bdb8782 0x26fa5efc5f117bb)) (q (w 0x18aa5f0c6d30cfe 0xf1c4d54be388e2 0x1b4c114866097cb 0x2fa6211845a97cf) (w 0x1dda5f5c4710ad9 0xc3c1a74bed8d92 0xb2416980bc97df 0x2fce021833e97e3))))) (q (q (q (q (w 0x11ca5a7cb4f0642 0x2fd63f381e31002 0x2fde31686f50eb9 0x28ea5fcc1d90c5d) (w 0x28ee3b7876b0546 0x2fee10682131515 0x2fba5fec7450f09 0xaa41014bef8222)) (q (w 0x1c3c19f83410086 0x91a5ffc76f0ed6 0x2b341b381d90412 0x2d3c1a04c01863e) (w 0x42c55e4b4f8642 0x30161fd84529807 0x293a603ca970eed 0x1c342c74a4f8b96))) (q (q (w 0x302e07781429813 0x181a606c2111735 0xd2c1254c0f8b9a 0x4444e24c118282) (w 0x7241234c138832 0x6ec4424c158396 0xdc46004c1790c6 0x4543ce4c018e56)) (q (w 0x306e18c834e9833 0x172c3034c1d8216 0x91c5b4813c983f 0x30863918bfc96d3) (w 0x308e44e81bb10f5 0x2b32612c1090279 0x17cc4aa4c2786e2 0x30ae37f834e9853)))) (q (q (q (w 0x30b607381d90689 0x1fda617c7490ed5 0x1ed23fbc3d304f2 0x16cc60f4c318022) (w 0x126407e8468983f 0x18b40f184729867 0x39c5b44c358c56 0xdc4566834103b2)) (q (w 0x5a25b4c72b063e 0x4042b4416981d2 0x210261cc55b186f 0x3a409e4c3b8206) (w 0x1e4c3e94c3d8216 0x10f41fe84031822 0x30f460a843f0786 0x304614d87f68f27))) (q (q (w 0x187461fc2110ca9 0x3f4081845e9883 0x26d624889b49887 0x2102622c0e90f35) (w 0x311e00c801f0046 0x1632624c6f90699 0x83c1a84c4b820e 0x6400f884c989b)) (q (w 0x2040614c4f9342 0x14d406140918122 0x31461b883688a6b 0x502629c4130ef1) (w 0x262a62ac06f021e 0x18b445f4c578c5a 0x300a62cc1c9039e 0xc8c38b4c03822a)))))))) (q (q (q (q (q (q (q (w 0x263c09587450c42 0x163424b8499132a 0x213262dc55b0b12 0x4441a74c5d8252) (w 0x5040778c1898bf 0x266a60cc143187a 0x318634c869f0ebe 0x87a631c7f107a1)) (q (w 0x1a7c3ae4c658c3a 0x156c61b888698cf 0x31ae039847298d3 0x1c02636c24d0c66) (w 0x1cfc3b04c6f862e 0x1e2a1ddc3bb18e3 0x17644d24c738e46 0x2d0e0948b4298eb))) (q (q (w 0x31de15a82b90eed 0x31e615a82b90ef5 0x1bba5f6c73917d9 0x9d41774c7b8d92) (w 0x43c544426f84de 0xd1418f838a9513 0x1541244c7d868e 0x1f7263fc06f0282)) (q (w 0x13ac17786b51042 0x20fc35a4c81852a 0x1cc1244c838fce 0x320e34c8c82990b) (w 0x312463b4c87852a 0x1dd2624c2b50566 0x1bd430e8c898d9e 0xbbc136828f17a2)))) (q (q (q (w 0x322e3f687dd1092 0x323617787970fb5 0x1bba647c0350c65 0x208a5f6c76917da) (w 0x30d2648c52d0fce 0x209440187ed08ce 0x1f941374c938a5a 0x9be2968c931056)) (q (w 0x1f9639384970b11 0x9ba64ac2950d69 0x20944108c950b9a 0x9be21885070a5a) (w 0xd14384831f18b5 0x764122814301ce 0x13ac31586330c3a 0x171c2ec826f09ce))) (q (q (w 0x1e74405426f87ca 0x118401a8c5b88e6 0xc7c1b88340992f 0x326e0738a309933) (w 0x327e03a8c9d8286 0x9be305860704de 0x3254649869d1869 0x14b441288031042)) (q (w 0x328e3958b149943 0x18cc64ec2451939 0x327c65084e709d6 0x2a1a652c5070b96) (w 0x247449387270da6 0x141c2e68ca0994f 0x1cac0838b149953 0x18741228ca70282))))) (q (q (q (q (w 0x139c275862b0c66 0xd42654c5c71952 0x50a655c1410482 0x1cc3198cad806a) (w 0x42c08a879103c6 0x316461a86fd1956 0x132c4018821192a 0x132e2968ca1104a)) (q (w 0x18ac37e81111955 0x32a426584e709d6 0x1c8c58a4ca18a0e 0x50449e81071953) (w 0x3294650807505d2 0x181c2e3860b04de 0x10043ec426f8342 0x247c16e843b099e))) (q (q (w 0x1a743164ca19222 0x1c5c3698620994b 0x1d143918a87063e 0x24dc488893d0ab6) (w 0xe643e887d2995f 0x1b4c60689329963 0x24f43918a870d92 0x32d636787769967)) (q (w 0x109422a83e11771 0x1bf432a4cb786e2 0x32ac4c982411973 0x41c24384970282) (w 0x32ee2ad8b150b12 0x32f60948127108d 0x32fe2ad8b1513ba 0x171c4d38723124a)))) (q (q (q (w 0x17644d387231976 0x68430385c704de 0xad4159835284df 0x319e34c8c669977) (w 0x3306367861d0e01 0x330e0e581c90491 0x1ab4662c2910ec9 0x33261da8c70998f)) (q (w 0x20a43ae86ab0a59 0xbbc64687e30e7e 0x182c2838cc718ce 0x1fa63f487009997) (w 0x1e44046816907a1 0x14b441287a30fe6 0x1bba046c07300de 0x18ac4a586a90da6))) (q (q (w 0x1184233895f0ca6 0x1734648416988c6 0x149c0b4850718ce 0x2b5c3ae46538c16) (w 0x194a3d1c6ab09ce 0xb6c66582b90566 0x194e0d0860b0f46 0xbbc23988090fc5)) (q (w 0x7240e782710c5e 0x1e8c6638653000a 0x1f5a329c1a10c16 0x1e8c2838c671626) (w 0x14b23f9ccc90c16 0x18bc2398b13969a 0x1fcc00281c9039e 0x141c663865305ba)))))) (q (q (q (q (q (w 0x194e0d0860b0f46 0x3da5a6c6250e01 0x32a449e4c319862 0x31943174ca985d2) (w 0x2a243e581e30492 0x244a632ccc3102e 0x3194665c95f174a 0x1734088810f192e)) (q (w 0x330c08380c71952 0x1d416f81430282 0x141c2ec87a30ca6 0x319c2e381a10c16) (w 0x76463e426f84de 0x31960d086068ca7 0x329c492426f84de 0x32a602b8654994f))) (q (q (w 0x333615c82b31735 0xd1a667c61d0c59 0x29961b88a651692 0x334628685130c9d) (w 0x32b2669c80b08e5 0x31c3ce4cad80e6 0x9140f181430282 0x32be657893a99ab)) (q (w 0x335e1f283e31135 0x32a266cc3e51931 0x32043164ca980aa 0x32ac65d82450dfa) (w 0x139c2394cdb8282 0x9c46408c5899bb 0x338636986f099bf 0x63a671c61d0c55)))) (q (q (q (w 0x78c6474ce5829a 0x1e3466a8c84991f 0xd12642c83f108a 0x24ec4568937151a) (w 0x3372532c31f14ca 0xf945664cd59006 0x266c49a8ce786e2 0x339c5d289a699d3)) (q (w 0x64428580a099d7 0x1f7c177826d083a 0x10723d6c7fb0f5a 0x1f6c3fe82ef04da) (w 0x142c05087a90f32 0x2af4064818d0316 0x50409e80730f5a 0x1304296479998aa))) (q (q (w 0x10ac57a47a9898e 0x33ac49d893d0db6 0x27c449347ad94ca 0x280a3fdc9251222) (w 0x24ec49b893d1472 0xdbc1b58371066e 0x115219bc1d1063e 0x13c464147fd884a)) (q (w 0x28e65e8862d04da 0x299627684f10c65 0x20dc676c0e90b85 0x33be40d87ef157a) (w 0x33c62cc80cd0ab1 0x1dd465885091981 0x31c40f8cf10ef2 0x5040a187db0e86))))) (q (q (q (q (w 0x91467482ef191a 0x31e419581d9051e 0x1b3c66a88489983 0x1bd465687750a12) (w 0x3304667862d0c66 0x182463c8c8119be 0x45408587909983 0x78c17781410fba)) (q (w 0x33560e4828f048a 0x1dd442585090d9d 0x42c37a8cad157a 0x333c316863318fe) (w 0x320466f8cd519b6 0x16cc60b4cd59892 0xfec28484591916 0x1dac39c87790eea))) (q (q (w 0x2494488891f07ca 0xb6c66f8cd51982 0x305e30484e918f2 0xf941a2870f0ed5) (w 0x176464f8c169917 0x293260bc1a104de 0x256c494862b07ca 0x305e60b846108ce)) (q (w 0x328264fc4f1190d 0x3da650c4ed1946 0x287413c85b90f6a 0x1004650862b0d3a) (w 0x31c63e83af0876 0x5040a1810701ce 0xcac0ec824503c6 0xb740db84310476)))) (q (q (q (w 0x17542cb85c705c6 0x10044248cb49943 0x1bd434e8a1d0fda 0x3306532862d199e) (w 0x29bc073838b161d 0x8f465081430692 0x316466081d9048a 0x8ec2cb85d5193e)) (q (w 0xb740db843104de 0x2112587cc1705c6 0x1a6464a8ca18fb2 0x1a7c34d877499ab) (w 0x337e2d980f699b7 0x142461a86f50ee9 0x1ed44058cdf143a 0x100466a82790fb2))) (q (q (w 0x31c63e83af0876 0x78c0a0814301ce 0xcac0ec81c9048a 0xb8c16e84310476) (w 0x336c0db860909d2 0x327c2008a4e99d3 0x1bd45634c9f99aa 0x336c64f862d199e)) (q (w 0x1bd466a862c993f 0x14243bd87750802 0x11ca64fc4e9193e 0x18bc64a88431012) (w 0x327c00281cf18b2 0x2c3c30484e919d2 0xb8c16e81b704de 0x187461a4b0f982e))))))) (q (q (q (q (q (q (w 0x10043a187770d9e 0x206c50e8849100a 0x1d0c3bc4c358fda 0x33a464f4cf38802) (w 0x17646794c9f8c12 0x119c25f862b19aa 0xb8c58788af08c2 0x267a587cc1705ba)) (q (w 0x305e4cd893513e2 0x133c6778c250f39 0xce45cb4ce98b2e 0x24dc49e87450ed6) (w 0x1eb4675893b115a 0x30c23d6c7fb0e56 0x1ed466f84cf0b72 0x42c08a879d0022))) (q (q (w 0x1eb25cbc1410286 0x1b4c3c34cdf9572 0x33de088814099eb 0x337e0ec824519be) (w 0x16cc6348cd71931 0x201441a85c299f3 0x20d664b847301d2 0x117267dcc9b0279)) (q (w 0xcec611cba51846 0x16cc67c8c6919ae 0x335c1b88c2299f3 0x33e426785b918d2) (w 0x92403980750f3a 0x41c62a8109182e 0x308e2a680be982f 0x308c43d4cf990ca)))) (q (q (q (w 0x1ac03a8cf9174a 0x305c2818b290492 0x1eb419b820905b6 0x2efc3fd81070e56) (w 0x8ec67d81070f5a 0x325c317433799be 0x32ac09e86fd0632 0x4443d6ca6518fe)) (q (w 0x68466f83371653 0x22aa19bc26f161e 0x305e46988d713e2 0x256c49489f112bd) (w 0xcde5878c17066e 0x19f460bc4970cbd 0x18746544c238da6 0x10ec1ca818e99bf))) (q (q (w 0x315455e87d307fe 0xcdc0db8c9c872b 0x33a434e8a38993b 0x18ca51cca650b2e) (w 0x200c4108473192a 0x1824401c52d104a 0x1cc5328c7f1472 0x20b467648218282)) (q (w 0x18cc64a8843190a 0x90441084c7106a 0x31fc0a0813d00e6 0x2994401482194ca) (w 0x12d2401ca390c12 0xebc21d48358a9a 0x321608483949473 0x13242eb86090a16))))) (q (q (q (q (w 0x208463f82e31006 0x200e0db82e905ba 0x187441f87c5043d 0x924319862f192a) (w 0x29944018073195a 0x6dc1378c9d18fe 0x33da3e2c33705ba 0x316c3194803848a)) (q (w 0x29943ce8845192a 0x165c2658608993b 0x210c41685c3098e 0x50c31980ef192a) (w 0x42c64e8073195a 0x200c63f8a651042 0xba40db826f0f8a 0x1d9a19bc33705ba))) (q (q (w 0x3164263c7450d52 0x18aa265c8d311ae 0x119c4ad895f098e 0x2c3c265833708c2) (w 0x33c4067813e866f 0x1d7c31287010ab2 0x1f6c64683990722 0x180417789ad19b6)) (q (w 0x1cec63b85b1036a 0x14a464440cf851e 0x23c17780b50bfe 0x1ed440f87a70fc2) (w 0x3dc0298cdf0f62 0x5040a180c71862 0xa3c12281e3019e 0x1cec63b85bb0b6e)))) (q (q (q (w 0x175420989ac819f 0x87c3e387ed0f9e 0x18bc34c82950c3a 0x31c6188cad191e) (w 0x31dc12481410286 0x18ca263cc7f0e76 0x200417784730d5a 0x14243ba44cb8fb6)) (q (w 0x32922ffc5d50c12 0xa443af46018d32 0xd2c65a46258d5a 0x9240a084c70422) (w 0x1f6c42482ef00ea 0x6842ff87e70fda 0x16dc19580cf0c02 0x189463b85bb0b62))) (q (q (w 0xc7438040cf8e76 0x15643f382770d3a 0x30c407b81150f62 0x78c0a08143018e) (w 0x100421d44c7848a 0x330450e875b0f8b 0x6dc2ff84c70c02 0x16c42db832b019e)) (q (w 0x1cec3128c770b76 0x131e61c8888819f 0x200e2ad810117d5 0x7240e7887d0c5e) (w 0x267c5d2891e9043 0x2d429487e718d2 0x1d563aa8b4c961f 0x314256bcad70ebd)))))) (q (q (q (q (q (w 0x1d5456b4b4d863e 0x9cc18e83d108e6 0x1fd40478b0f05de 0x156440387a70fc2) (w 0x1ed43d9811500a6 0x31c07b8c310f62 0x6840a08143020e 0x33c2d885b70656)) (q (w 0xa3c2dd84c71042 0xfb2029c1e3048a 0x43c618431d845e 0x6dc0a08143018e) (w 0xcac12281e300a6 0x14e2dd84c71042 0x18222acc0c71861 0x133c2eb83950a16))) (q (q (w 0x11a21cac1b70f3a 0x4241ca47a7808e 0x208426385b10b6e 0x6dc63f86010b76) (w 0x1f1c1ff87ce872b 0x18743ad821f0876 0x32b4124862f0c66 0x20841ca860100e6)) (q (w 0xe560db8c7f0b76 0x1ec61da83ff0875 0xe560db839519f5 0x90437e83fd0699) (w 0x1e6c0a1862f0fae 0xb74300855918b6 0x10ea3dac10b05c6 0x924319834b0eb6)))) (q (q (q (w 0x1eb43da8073195a 0xb741718c7f072a 0x20842db832b036e 0xcdc02985bb098e) (w 0xadc672434b84de 0x132c2eb8273056a 0x1e743c687b9099e 0x180441081090022)) (q (w 0xbbc3e487de8023 0xacc30e8295043e 0x32b4124862f0c66 0x2d2008c01100e6) (w 0x1f1c3f68529013e 0x32b4317861d043e 0x50c0638c31005e 0x4403a82df0492))) (q (q (w 0x4630088210656 0x1f9c2eb87990c11 0x1d403986010996 0xadc0c4402f8282) (w 0x30c4064802f056a 0x440a0813d00e6 0x208419581a118fe 0x16ec4108b288023)) (q (w 0x1ab454b8624805f 0x440d0802e813f 0x208406780530696 0x16dc2d885bb098e) (w 0x2242008c26f066e 0x442dd802f9872 0x2d6117836e80a7 0x15a424c80fd1079))))) (q (q (q (q (w 0x3262ad858f13ba 0x246c39580cf820e 0x9ce57d813c84df 0x1f5a137c26f19f5) (w 0x1cc21d879b0766 0x39c4c58143080e 0x260c06485690e46 0x41c2ad8947117e)) (q (w 0x224467d81150216 0x32616e82e31872 0x133c55e80731831 0x30f42ff81151036) (w 0x1ce42d985b919f6 0x30e43b5898b1122 0x32449883e513ca 0x251c45f898304de))) (q (q (w 0x31fc61681428193 0x1bc575426f80de 0x6840648988856f 0x20f2029c01100a6) (w 0x156c094812713ba 0xbbe3958b150193 0x84419bc0330491 0x1c9c03989810286)) (q (w 0x41c0858b150f36 0xd2e15b8947117e 0x50418c80730f35 0x260c3eb834b1956) (w 0xd2e15b8947117e 0xff421d83b3005d 0x6dc177891b0696 0x181c2e382e305ba)))) (q (q (q (w 0x17644c542ef836e 0x246c0648607174a 0x6140b540c99262 0x32341a982930522) (w 0x1cc03a82411862 0x50409e83170632 0x181c0888cbb1956 0x22fc4c1832b056e)) (q (w 0x32617780c9128e 0x64011801f1079 0x14c0d080c882d7 0xa5466240118022) (w 0x31b40f18c8480a7 0x20040c386090a16 0xe4460a8a1d0f2e 0x10f4204843f087a))) (q (q (w 0x32621f83c519f6 0x1a7444a88030c55 0x16c42dd875b0192 0x202a064c43f0b6e) (w 0x333c636821f0f9a 0x78c039824c830b 0x16ec26380c88527 0xf4c0748c248193)) (q (w 0x1e5c3eb87f10f36 0x91c532818485df 0x315417781dd0536 0x10fc21e8391182a) (w 0x11c42b341858526 0x1a6434e862b0ab6 0xd2e3958cbe85df 0x1ad21cac4090879))))))))) (q (q (q (q (q (q (q (q (w 0x131c31583c31942 0x6142308467097e 0xcac06482ef072a 0x10fc21e8391182a) (w 0xbbe11f83508193 0x4421e84050191 0x50c02a85588193 0xf4e60a824b0282)) (q (w 0xd0a25fcc391109 0x4f412380e703b2 0x2d341b381070412 0x2272263c371063e) (w 0x17644d644cb9872 0x131c1fd84250996 0x16ec63484bf0e56 0x12fc66b8c00898f))) (q (q (w 0x132e26383fb18d2 0x15a42b38c330b1d 0x24442ad872b13ba 0x1cac5a64625915a) (w 0x1afc3a380a48f33 0x28043b7876b10aa 0x156c1f2810301fa 0x2494518830d0a9a)) (q (w 0x18943cc892110c6 0x1f7e08188468f6b 0x1ed43f0c10719f5 0x28c23dac06b00ea) (w 0x189409481271876 0x82412546259222 0x1cac55c831f06de 0x17fc4898cee8fe3)))) (q (q (q (w 0x1ce413781430526 0x1fec1f2876b0e1e 0x2444453891f124a 0x16cc2dc87b50fe2) (w 0x131c1fd84cb02ba 0x31a466b8b6884df 0x200e07381428997 0x132c25f48079932)) (q (w 0xf9446a8b48897f 0x1ed42118b690997 0x108c26588068f6b 0x131c31287b50fe2) (w 0x1ce42ec87788c4b 0x24943fd83e50ed6 0x12fc0ae86251222 0x32400884c704de))) (q (q (w 0x1c8c36986668193 0x12fe2e389ac84df 0x39c263c1110279 0x326064855b0ad2) (w 0x50c12680e70ca5 0x156c080856c8c4b 0x3260d080c88ca7 0x1e9a3dac3fb0ef1)) (q (w 0x171c2c547a783a2 0x8ec31247f1820e 0x201e49b8c468c4b 0x30f455e85cd1035) (w 0x182c3038507056e 0x116404984209043 0x2bae18688629573 0x10fa587c30d10f5))))) (q (q (q (q (w 0xe543f94b29878e 0x324c3f386ad1252 0x1d429688230b9a 0x181c2838011182a) (w 0x32430587a318ce 0x2a2421e89289047 0x50c06385cd030e 0x141c1498c150282)) (q (w 0x182c3d18c670c0e 0x32400888231693 0x33742738b129047 0x18cc15d8c1089cf) (w 0xe4460a82470c02 0x1f243c9821e9627 0xaec3e984670c3a 0x305412386010c5e))) (q (q (w 0x18cc589829b087a 0x39c2738c7d03b2 0x61c312813d00ea 0x10fc21e83ff075e) (w 0x141c149823b0656 0x32cc657462598aa 0x442ec86251276 0x32430385c70c16)) (q (w 0x31ec0b446259046 0x219c317830d047e 0x209435487ed08ce 0x1d4273852d1926) (w 0x332c54441698a4e 0x50408381090222 0x1e8c2ec85cd02d2 0x141c1498c1518ce)))) (q (q (q (w 0x18aa3c9c60b0c0e 0x1dda411c6990d3a 0x4441a84b138e86 0x329c673834a96d3) (w 0x18740ec823f16d2 0x13ac31586330dfa 0x1d4273882302d2 0x76467587fa8697)) (q (w 0x50412681070222 0x1e4c2ec85cd0696 0x181c28385c70526 0x4431284310c16) (w 0x1b6454340c98192 0xfbc35f8a028697 0x18965a7828a89cf 0x33ea064c1a10191))) (q (q (w 0x1e4e39180cf819e 0x8c23547fb836e 0x3243fd89309803 0x1fec206898a8ff7) (w 0x4449881b7087a 0x176430340118192 0xbe01785bb0ff7 0x304640b88430d65)) (q (w 0xbe3c9802f1315 0x33a3c9c8510d9d 0x26241f2876b0e06 0x32400881a1005e) (w 0xbe29384b88023 0x19c44c08727019d 0x1e0a008c0110ce6 0x68400840c98842)))))) (q (q (q (q (q (w 0x186c5f1856c8023 0xed43cb40cf8e22 0x11cc37a88010ebe 0x1cc12286330c5a) (w 0x245a30dc2e305ba 0x76408a8c7d063a 0x50c1248c8f0ab2 0x1984104861b0282)) (q (w 0x1b4c37686a9019e 0x25ac11d832b0cfa 0x25a449f88b71172 0x153416d888d0202) (w 0xc7649682e910d6 0x156464b81e30c5d 0x5040a18ca9018e 0x143c54a461b8c3a))) (q (q (w 0x18bc5d18b9b08e6 0x186c03982450482 0xcac18e89670c3a 0x19cc4b4893f116e) (w 0x19f43698660863b 0x333c12389670412 0x1d6c63e80cf03b2 0x40418e843f075e)) (q (w 0x16ec2db85b1111a 0x33e339892d0476 0x1b6c21d83fb15e9 0x25bc4f28a8d075e) (w 0x24b445c896b019e 0xb74161843c819f 0x1234408884b0da2 0x8446068ba30a1e)))) (q (q (q (w 0x1c944b38917056e 0xc763b886730e42 0x2a1c30dc6db1519 0xb8c3f94a9593ca) (w 0x19cc30382e905ba 0xaec53f8c7c97c7 0x1d444687f30202 0x2d2459483af078a)) (q (w 0x25bc5f1843f087a 0x33c30385c7152a 0x22e44b5823b063a 0x33e339892d116e) (w 0x1f5a18ec3b50f89 0x28723e2c2dd05c6 0x10fc21e83c50816 0x17fc40b831d0f8a))) (q (q (w 0x1fce39d85b70b62 0xb8c16e8673193d 0x19cc6438c3494ff 0x31f254ac2e305ba) (w 0x22340ec810107e2 0x2a52594c5b914ca 0x1fcc53f85970baa 0x101c205818494ff)) (q (w 0x25bc5948a7f087a 0x22dc11d832b0fe6 0x19cc4968969127e 0x1fce205843c830b) (w 0x29fe36b822f0cc1 0x33c4b881850ff5 0x1eb2067c01112ca 0x22dc0888141048a))))) (q (q (q (q (w 0x6ec55c817c830b 0xf4c03a886b061a 0x326448b81850526 0x16ec44683e30202) (w 0x25ac19589f112de 0x616339893f1172 0x4440a0807302d1 0x40464c89170b9a)) (q (w 0x141c3b8896907c6 0x61430587a30c0e 0x2343b043d38ce6 0x1d40b4873d0b42) (w 0x1e8c283843100e6 0xb7c3d4408d8ce6 0x306455e882b0fa6 0x2e945448917056e))) (q (q (w 0x50c08380c701de 0x22341dd808d0282 0x24fc45b832b07a6 0x181c283877112d2) (w 0x614663860b0f46 0x2232046c9650ce6 0xc0c5dc416987a6 0xb7e3928425196e)) (q (w 0x24fc45b882102d1 0xa4c30587a312d2 0x181c2e382df122e 0x23445c81850ce6) (w 0x7c429408d92ca 0x5a64b580230032 0x23604689f112dd 0x40464c89b7122d)))) (q (q (q (w 0x25c42dd888d07c6 0x2344b887fb011a 0x11520c2c011019e 0x16861b883d38846) (w 0x19cc0a18c8f172d 0x26401f8c8a8f53 0x30405f81bb177e 0x1d44358533014e)) (q (w 0x168448b87a900d6 0x5a414585ff05ee 0x1afc39c87490e8e 0x1dbc3b586a90d7a) (w 0x22e44b5823b0656 0x25944b4893f116e 0x6144b787fb07ca 0x44067808d12e2))) (q (q (w 0x1c4432f40118342 0x19f424b86d30b26 0xed41fe843a811b 0x33e355875c814f) (w 0x10f416e82e3143a 0x101c39d85d50b96 0x1e2a0c2ca071992 0x197c5bc87a98e16)) (q (w 0x1c9c369826f011a 0x2d0c2c6408d892e 0x2b6c5d447ad8e56 0x1fee4ee832301fa) (w 0x12642c4872318e9 0x1eb41c587fb12b2 0x156c4ee88d10b8e 0x1264094858e9043))))))) (q (q (q (q (q (q (w 0x3f42b44a898e56 0x27745448959152b 0x11d42594ab98ab6 0x17cc02d89550a7e) (w 0x1c8c4da85890b1e 0x281a594c4990ab6 0x2ca44d28b498e76 0x248c1c587fb12b2)) (q (w 0x156c4ee88211572 0x24e44b688d10476 0x292c3c248218022 0x27925bcc74509ce) (w 0x139c5258af50c36 0x1cac4d1899911a2 0x2e5e6798a1c8c37 0x1d9a312ca8d0c49))) (q (q (w 0x17cc2fa89550d7a 0x139c31286db150e 0x266446887230e8a 0x186e30d838b1346) (w 0x282312c7490ed9 0x2ae449140a18f56 0x1e3c33e8b828f57 0x21dc2a6807b0972)) (q (w 0xd3a5c1c93905d2 0x2e0c21e4a819502 0x101c3fd89590932 0x2ae44ee89230716) (w 0x208430d89a50ab6 0x25b4468823b1272 0x10845dc461b8022 0xbdc2108ba69043)))) (q (q (q (w 0x18743174ab98606 0xf8c0808c989707 0x248c16f8c74974f 0x2325d4c5c711a2) (w 0x13944aa408d8cfa 0x1e1450e86d90e96 0xfec20784150f0e 0xd4c4ab8997119e)) (q (w 0xa3408885cd0bae 0x23444cc87231042 0x269404689910422 0x25b45d4823b0b8e) (w 0x2ea630d80110bb2 0x14fc259803912a5 0x16145a2895508f2 0x2e945ba85f30bea))) (q (q (w 0x234418f837105be 0x3034287865492a7 0x2d16108861d0cde 0xc5c18c84151515) (w 0x1bc0888b6906a6 0x255c4cb88cf00e6 0x26644108211051a 0xc3c6164be391a2)) (q (w 0x4445b481390492 0x1c8c41083e117c6 0x84433788d11332 0x2f8e11d808d1322) (w 0x306633e86d3164d 0x1cf42d8814b0b45 0x1e443f689a30aae 0x1234377880f0d7a))))) (q (q (q (q (w 0x303432a8b450d92 0x13944ab8997119e 0x264433782110c3a 0x1d443b830d1832) (w 0x52e29f807300de 0x155e3698ab91831 0x156c2d1c4750ad5 0x4440a5813901ce)) (q (w 0x2f8c2f985f512aa 0x8ec4d289531246 0x186c008896d130e 0x156c3f2414b9752) (w 0x254e36487748fcb 0x1e3a5a2c8150919 0x2f8e4c88ba98422 0x199432f82d10515))) (q (q (w 0x1dac35f870b0e92 0xfec22a4c198ede 0x30b624b84b8984b 0x1b243be4c338cfa) (w 0x268c1f28c188efb 0x1c9c33e8497136e 0x1eac5f1899911a2 0x444b6861b0296)) (q (w 0x17644d340118342 0x186e00f87a68297 0x206a3d5c5bb1521 0x199a548c5d50b96) (w 0x313a5f1c6d50926 0x1eaa60cc9a10046 0x19bc6204c358e76 0x30f6295860a9877)))) (q (q (q (w 0xa2a620c5bb0c0d 0xcfa623c30305ee 0x1082627c1d503a2 0x1c443324c5189ce) (w 0x40c0124c558b26 0xc3422e4c5b8202 0x61639d818498d3 0x300624884991801)) (q (w 0x2a0263ac3c70875 0x3f42354c7b8bb2 0x31ee2028c7a98fb 0x12ea63fc55b13b9) (w 0x3f462d4c8588f2 0x2a062038a8098b7 0x199432f82d10469 0x32262a684b8990f))) (q (q (w 0x1a943104c8b80f6 0x12e401e84b0991f 0x327607e856a9927 0x91a5f9cbf30681) (w 0x32742354c9f8422 0x31fc2ad8499094a 0x3296348872e9943 0x32ae0088ca78e3a)) (q (w 0x32b624c81290b15 0x1cca657c73b0ee9 0x1b645574cb386fe 0x32de35e89d0996b) (w 0xfb608083ed0681 0x32ac00883a9122d 0x1cba1d4c0110d22 0x33060088cbf8e32)))))) (q (q (q (q (q (w 0x1574236849502d1 0x259a662c8b90abe 0x30ec4b34cc78926 0x203c02e848d17c6) (w 0x140c29987ed0972 0x214c0b48cc50092 0x157c2ae847508fa 0x16c42b4856f0e0e)) (q (w 0x6144b4893f0b6e 0x25a449f88b70202 0x259439d87ab111a 0x32ac49683a9036e) (w 0x32ac4b78cc112e2 0x15a20c2c0110d22 0x1c0c383876b0672 0x6141d4c72f0e6e))) (q (q (w 0x61600886910022 0x440c2837f0e6d 0xf845738820830b 0x1a440c24ae788aa) (w 0x32842c441858022 0x333421e4c3b8ab6 0x1c02660c4031957 0x10141a7459d8b3a)) (q (w 0x33443044cc58222 0x334602c848c9997 0x2e6c3ec80591689 0x2d1630e8cc10c9e) (w 0x330620182170699 0x1e6c601821906a1 0x193a66ec7d70fa6 0x332c672c5090a0a)))) (q (q (q (w 0x33a616d82649997 0x33ae110842b06cd 0xd9a676c2e7087d 0x8a41374cf18442) (w 0x1622137c695092e 0xa640f44cf98be6 0x308e3918c2299fb 0x2bca5f3c67f17cd)) (q (w 0x1b243284af38222 0x34061e0875e99ff 0x80a681c0db02b5 0x1840574d0588f6) (w 0x342628f84a09a0f 0x15da685c72515e9 0x1adc3b34d0d8b8e 0x2eb46238be89a1f))) (q (q (w 0x2e321eccb6f07b2 0x1b4c55c4b8d8e52 0x1aac3b14d118e42 0x345635c86f29a27) (w 0x8da68bc5d91785 0x197603482d10cba 0x115a528ca510b1d 0x80a68ccb8f0842)) (q (w 0x341268dc0470c6e 0x2b6c1014d0588fa 0x15742b64d1d8686 0x1aec0fd863c9a3f) (w 0x69c2e986089a43 0x2e5616a8b949a47 0x15ba692c55b0b1d 0x3f441c4d279a0a))))) (q (q (q (q (w 0x149c3774d298206 0x2ec45ba4d2b8d52 0x8da696c22f0dc2 0xfac4f24d2f80ca) (w 0x145628a85169a63 0x159a28bc0610259 0x2e545584d338ab6 0x34d652587870f0a)) (q (w 0xd0a69bc47b0acd 0x107c51f4d399a4e 0x34f616382369a77 0x1bca69dcd3b1599) (w 0x17243034d3f8a92 0x14c21f4d418b62 0x17b45ee4053878a 0x35162a486169a87))) (q (q (w 0x351e0e581cd0699 0x3526232846313b1 0x168622a85a116e5 0x28fa5b9c37d1421) (w 0x352e22e8457074a 0x159a6a6c61f0e2d 0x6b43054d4f88fa 0x354e078813c9aa3)) (q (w 0x6dc09e4d55835a 0x15a406a845e9aaf 0x1e1a6acc5ab1a9e 0x174c5704d5b8db6) (w 0x357e6a4893e9abb 0x358607f847d0add 0x257c39181111775 0xefc4444d638e76)))) (q (q (q (w 0x23ec07f83110662 0x39c06a8c4308be 0x16a44f74d658ad2 0x18562a786149acf) (w 0x2826b4c73b0e01 0x6241e287cf0162 0x10ec3d88cbb0282 0x253c45784c5087a)) (q (w 0x4440cf8405001a 0x35ae249865e8143 0x1e026b6c6730c5d 0x2a6a6b7c7210da6) (w 0x31ba6b8c46508c6 0x31be2338465072e 0x1c026b9c3c11355 0x35d623384650622))) (q (q (w 0x15fa60bc727182d 0x19826bbc46508c6 0x17c43c34d79849e 0x117a6bec6d91af7) (w 0x14dc6bfc0230032 0xe841f181589b03 0x36161d081569b07 0x2e0a6c3c5d30c0d)) (q (w 0x7846b64d8983c2 0x15aa6c5c46708c2 0xaa40ff4d8d88f6 0x36460718d8c9b1f) (w 0x27ea6c9c3eb0edd 0x118c61f49fb8e4e 0xfac3b54d9588ce 0x36062a18d809b2f)))))))) (q (q (q (q (q (q (q (w 0x55a6a5cd4b068d 0x25446a583a107c6 0xc8c51b815882af 0x35641a2870f0642) (w 0x35b44704d4b87ca 0x366e22f81f31b33 0x36760ec846708c2 0x3841a0837d1b31)) (q (w 0x119c23089471b3a 0x117a6ccc1d907ca 0x36646c8c1fd1b22 0x34142b54d4b9a96) (w 0xd040df8d849b33 0x35b20abc37d02ae 0x1d826b6c46708c2 0x181c49f85c71ac6))) (q (q (w 0x250c2dd81ad1a92 0xf8c44481571b0b 0x23841be8341075e 0x366c4a380e11ada) (w 0x11840ec8d91128e 0x256c4898d5908ce 0x152464940e19a96 0x252c33e8943092e)) (q (w 0x27646ca893f030a 0xd1c1be88e10ce6 0x1194231845f1b06 0x1a5412f4157928e) (w 0x8246a5c30906fa 0x19b46ca8ba311c2 0x252a6b6c94708c6 0x36c6af8d6d13f6)))) (q (q (q (w 0xd120abc15701c6 0x363438a85631b06 0x244c6ac80e102ae 0x38662189131abe) (w 0x252c4fd80db0255 0x256a0abc55b0cda 0x29b41d783cd0ed6 0xc44380873901e2)) (q (w 0x250a6b6c46708ca 0x358c2e385ef18ca 0x256c39d875512be 0x1ce46a4893f0eda) (w 0x1184315862f0d52 0x11942338701128e 0x1b6c39180c89b07 0x2d2c4ad873b12be))) (q (q (w 0x22246c183eb07ce 0x55c38087391ada 0x25444598d49127e 0x244c188846708ca) (w 0x3264a380e111f6 0x119c23287390e01 0x117a0abc3111a1e 0x3026b6c0d501fe)) (q (w 0x238443383090376 0x26c059806b0a4e 0x62c0a086090422 0x171c08881a116d2) (w 0x17bc6b1409b9ac6 0x187c4a5809b1286 0x1cec4af87230e2e 0x119c23287010e72))))) (q (q (q (q (w 0x352449f855b028a 0x3c41e683308137 0x256c04d88891b23 0xca418880c902ae) (w 0x26e48980e111f6 0x3312064c31113bd 0x187c53840e18622 0xca623d864282af)) (q (w 0x357a6cdc55b1a9d 0x26c4948d650ab6 0x35b4471409b9226 0x1c343b583a102b2) (w 0x359622f88b31a9e 0x35de09185d31aed 0x2a7623384611539 0x56a6b2cd591ac9))) (q (q (w 0x12442c74d9d8e92 0x1194231857a9b3f 0x368e38e858c9b43 0x32fa6d2c0d51461) (w 0x4642bf4da78d22 0x36ae1888c5e9b53 0x252c55ac6811569 0x35946d28d5e9b5b)) (q (w 0xc446c84d659226 0x310c5188d5e9b4b 0x256c4448da511f6 0x156c6bb893e9b5f) (w 0x117c6b689db1226 0x250c4898d651b5e 0x24fc2fa8da29b63 0x8c4db8d7712be)))) (q (q (q (w 0x36c407180db0b46 0x244c4a88daf1ada 0x256c04d89571ab2 0x502071c9431aca) (w 0xba421e4d6d8166 0x368e364864e9aef 0x1e126c0c9511b01 0x24fa1d5c3ab074a)) (q (w 0x119423185ef1b52 0x2d244af4daf8b8e 0xe0c49485c71b5e 0x1a4439b8d9511c2) (w 0x36b66c0860f1b5a 0x36b26d7c497127d 0x38c04d89571ab2 0x35966b2895b1226))) (q (q (w 0x36a623284631b51 0x24fa6d6c4191b55 0x171c6d4872f0e3a 0x36043074db18cd6) (w 0x38c6ac8d651b62 0x26e04d89571226 0x38e2c480670b19 0x1a043108b1702b5)) (q (w 0x38c2d4801b0d1a 0x26c4a8855b0e3a 0x1a060d3843c8c43 0x1adc31e4d59880a) (w 0x18863108bc09acb 0x32fa6d8c0650b1d 0x150c00f467b8cf6 0x27bc2e38da89b67)))))) (q (q (q (q (q (w 0x244c310893f1286 0x36de23d863a9b6b 0x257a6dcc2111545 0x1a4439787191ae2) (w 0x18866da8621127e 0x2d226dac30b0de1 0x35244894dbb8ba2 0x36fe2ec895e9b7b)) (q (w 0x5626e0c55b1401 0x5526e1c7490b5a 0x14cc25d4dc58b52 0x3726386876a9b8f) (w 0x322a6e5c5ab0ad1 0xdf434a8a6900d2 0x1a425c4c8b80fa 0x1824293869514d2))) (q (q (w 0x1f46458867036a 0x35240c2486786fa 0x3524699893e9917 0x322e4708c8b08f6) (w 0x34dc4a3486790ce 0x37362ad88fb1b16 0x12e43ac85270c05 0x360c3b5866b12b6)) (q (w 0x39c082833102e6 0x11ec6ba87390622 0x352449f855b0ace 0x126403e8a3111f6) (w 0x352449f8dcd11c2 0x5ce00d801310ce 0x1c8c69883ab02a5 0x35d46b1895b1b7e)))) (q (q (q (w 0x162a1d5c5c70036 0x6b424c8a3115e2 0xeac47d8c391112 0x5ce0b98d5f0b8e) (w 0x5cc49480a112b5 0x51431089570136 0x6c6ce40a19226 0xebc4d443ab8b5a)) (q (w 0x2841d581b70ed6 0x255c48981731252 0x562050c09b0c42 0x370c3b583a11ace) (w 0xeac3b541598036 0x38a0b9c15907d6 0x1daa1d0c7030e1a 0x5641d0861302de))) (q (q (w 0x2844a18dbd127e 0x10140c641598136 0x5642e38111033e 0x26c0a281731252) (w 0x56605089431226 0x22220b7c1ab0875 0x15241e3861102da 0x257c6e5819f1796)) (q (w 0x352449f80e30e46 0x5b64ad85ab0b52 0x101461c8dab11f5 0x352449f801b02aa) (w 0x2844a1815902da 0x2a820aac9130136 0x56630c86130a7a 0x250c00d8dc513dd))))) (q (q (q (q (w 0x23ea0b6c09b0142 0x257c6d681739872 0x6366a4893f140a 0x23ec1d5cdad12bd) (w 0x6fc4a88c3902b2 0x24a40b6818d025e 0x244c050894302aa 0x67c21d409b8136)) (q (w 0x11b2097c4050143 0xec258855f00be 0x253423d8d3714e2 0x34da0aac8b30a92) (w 0x7c6c041598ab6 0x63623d856e82db 0x1a240aa87111a6d 0x1e5c1c7828a82ab))) (q (q (w 0x1bb43de82ff05e6 0xa6436482bf03d2 0x18ac32786550d52 0x365447086950c5e) (w 0x24fc619894b0cda 0x254445984631a92 0x1184003894f115e 0xe3e2a4832b08ce)) (q (w 0x310c2d5c55f0ad1 0xf403e85ad88be 0x244c0aa8947071e 0x18862ad89fa807b) (w 0x5044ec8107127e 0x23843398d951296 0x118c1c7806b007a 0x64c0aa894708ca)))) (q (q (q (w 0xf648985490c32 0x19f425889d91b5d 0x23843398d951296 0xe3e2a4846508c6) (w 0x12ec03e80830b59 0x152401e838f0d2a 0xf60aa89471226 0x18920aac01f1afd)) (q (w 0x25440b6438f8d6e 0x25440aa416d8a6e 0x16b62af8d8c82ab 0x24a2312c4070871) (w 0x24fa3acc1bf198a 0x16bc2e385e90aee 0x11942318d750e72 0x18640b6855d0136))) (q (q (w 0x23ec188875916c2 0x1e1a0b6c913007a 0x15a23acc51b0a3a 0x39c0aa88678aba) (w 0xebc21083310eb2 0x27444f282ab09ee 0x256a4d4c9511166 0x26a618889a91b22)) (q (w 0x256c3b583af13bd 0xc444d4895f0e76 0xefc4d549a98e72 0x26a66ba89a91252) (w 0x352449f85ef0755 0x5b444489a90c1e 0xf6489803d11f6 0x12c20b6c0e308d5))))))) (q (q (q (q (q (q (w 0x11946b443ab8926 0x1c343b349a988ce 0x13dc502c56713bf 0x329c49f4af189ea) (w 0x244c30785c71b52 0xd3a01ec03d12ae 0x359e1888d63880e 0xcba01ec5490079)) (q (w 0x36f449f4d698782 0x2540614d7f994e 0x360629986f0812b 0xa2c31586dd0cd6) (w 0x1afc35e8155188e 0x251c3a387490d52 0x22cc50d876b0ede 0x119e233846112a2))) (q (q (w 0x360e379851d0dd5 0x32647d80c91111 0x119c1d783e507d6 0x119e494891312b6) (w 0x6843af8d2b0c11 0x20843c185c70e72 0x9ec17b84270db6 0x257c39189511166)) (q (w 0x2b645a580c89a57 0x254445983af1a56 0x250c6a4893f1252 0x3264898467007a) (w 0x34ae489803d1b09 0x4f407384fd163d 0x17d40d0811102aa 0x250c489809b0be6)))) (q (q (q (w 0x5ca27ec95f007a 0x13f40888bbb1aea 0x257c3918d2b1112 0x244c2338d49127e) (w 0x1ecc3fa41738192 0x2eec6ba80f707a2 0xa340d08111027a 0x22cc44484fd1042)) (q (w 0x24a4007800712a2 0x352449f895f0e46 0x250c0b98c6f0192 0x1bca003c913007a) (w 0x2eec3ae86a91876 0xc0c30585270222 0x254430385c71042 0x250c6a4893f0e46))) (q (q (w 0x22cc4898467007a 0x5cc1e688fb1252 0x257c00381ad0b76 0x26dc233803d1286) (w 0x244c01e894308ce 0x1b443368b44800f 0x1f1c4248947043a 0xd143e788e103ea)) (q (w 0x5041d782910482 0xc5c21e8cbb025e 0x101463d8cc515e6 0x117c19180e5020e) (w 0x22bc2628c4318fe 0x244c04d800d129e 0x1c0db8d7f12ae 0x156c2b8803d1286))))) (q (q (q (q (w 0x171c1d085ae8193 0x149c299860902aa 0x1a5403e8a3d0972 0xf44a1809b0932) (w 0x250c00381b70ab6 0x244c64580c9007a 0x244c6af803d1286 0xc446628006807b)) (q (w 0x1e489803d11f6 0x12c201ec0e714d9 0x1b74375409b88f6 0x55624d865e8193) (w 0x18ea0b9c5610b19 0x363c31d43a18e22 0x119e38883d18c7e 0x15da262c5490975))) (q (q (w 0x13f623284630ba6 0xdba3d9c22904c5 0xafc36847f58e56 0x254610486549227) (w 0x17e251ec22906d5 0x6645e74b4589aa 0xd2e2f8834a979f 0x7fa61dc7c9043d)) (q (w 0x53c0724c6f854e 0xdcc1a0414f8aca 0xdcc0fa8a988acb 0x1a1404182629533) (w 0x322e1e0843a98f7 0x32d2662c0810965 0xd4265ac4d10a6e 0xc8419f4d2b938e)))) (q (q (q (w 0xbcc3754d5f83ea 0x35d63b783df0dae 0x35fe11282f304c9 0x12826c2c72906cd) (w 0x12c425d852100be 0x3656390865e9b1f 0x36762788597099d 0x199a6d4c729153d)) (q (w 0x7fa6d7c6d30e42 0xafc10d4dbd808e 0x272a6dfc64f0caa 0x14c46d949cb8c3e) (w 0x342e5258d0a9b67 0x4646e1c9c7069d 0xaac1ce828a9b8b 0x354a6e5c76b0ece))) (q (q (w 0x25141984dcd832a 0x1c8c2b08cf8928b 0x272e33c89ca99f3 0xf2c19782990ec9) (w 0xd4402c857a9b9f 0x14142474dd1824a 0x101c2e88a609ba7 0x375e08c83509bab)) (q (w 0x1ac2438c8910b5 0x3054124865505d2 0x7240e68d689913 0x10345304dd99146) (w 0x2a6445f4ddb8bca 0x3776338866d113e 0x20ba6efc3751445 0x20ba6f0c34101a6)))))) (q (q (q (q (q (w 0x40c4174de381fa 0x37e64780de9bcb 0x1232678c42319e1 0x195436587e70aa6) (w 0x19f440688c30ca2 0x18bc35584731002 0x1a2438088bf18b2 0x2c00281cd0396)) (q (w 0x231c45781cf0392 0x2f62457c73b0cd6 0x4a451048c78206 0x2f661e3816e9443) (w 0x1224400881f0da1 0x1aac5d18b9b08e6 0x22fc62c88c30c5e 0x140e586890cfa))) (q (q (w 0x19ac13881cf0392 0x207e6508b40800b 0x156c40f8a89105d 0x22bc0e38005116e) (w 0x22dc4578004903f 0x3782002c81f18fe 0x9542d0481f97e6 0x71c1f28ce703da)) (q (w 0xdcc00288d31192 0x342c67f88c28b43 0x71c0e5867d09ce 0x234c33581cf1192) (w 0x332c2964ca1800a 0x19f442188c31052 0x73c0db86090d6a 0x72c124807504d6)))) (q (q (q (w 0x2c32135c66b0392 0x23240e383d91902 0xdc445588d304e2 0x1d4277826b1156) (w 0x924317862d0ba2 0x1a2445f8011182a 0x1a5444f8ca111ae 0x377c0e781c90396)) (q (w 0x2ffa008c0050cd6 0xdc41f285a10d12 0x1bba002c00511a6 0x19f435488c319fe) (w 0x72c34488bf0c5a 0x153c33581cf0392 0x305416d82e910b6 0x22ac00888bb0cd6))) (q (q (w 0x1a5444f4005800a 0x231c4174005800a 0xdac11380fd0023 0x98a135c373063e) (w 0x235a138c1f30072 0x34ec52588ab1bb6 0x98c132833d03da 0x20bc094805b116e)) (q (w 0x23240e3835d04e2 0x34c0838373000a 0xd9c03280108b43 0xc7c13580d30b42) (w 0xc24455426b86e6 0x20bc02d82651bb6 0x41c069836304e2 0x1c9446b8373000a))))) (q (q (w 0x9c6135872b116e 0x17442d0c1b50c11 0x15342a4885b1176 0x1b2418486ed0a4e) (w 0x72c62c86510d52 0x210e45f866d039e 0x146ef88cf03ea 0x1cac45b872511ae)) (w 0x2c3613587291186 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,128105387040803),(3,1491011),(8,55617266225361277097656355),(12,1053962173398220933),(15,1053962173398220935),(17,1053962173398220947),(18,702641815212294172),(23,127556637491281),(30,81917643251765),(41,563000535318634528),(70,1148544913472413864),(72,7674638256169058181253),(74,62871706577752443885592712),(77,127558718456006),(79,4612154448317260341284),(80,4362584124),(82,38884340957047103400135936313234882695),(83,562985691509088288),(90,74357461157846294518423702),(100,1062977069301235887),(103,563017030409355341),(111,75566940559951859085926547),(112,4362526773),(113,1108007568553951367),(124,846777897163399315),(151,4362567735),(152,127558718603469),(163,2150128559605231334346751276720155),(164,123708347285640),(165,1144052852139499615),(167,8080475631340185878675),(170,9076870068535266394247),(171,127558852845732),(172,1876183),(180,981902380337037398),(181,8634103167071704154212),(182,609133602644441524198700105860),(183,35738289143837),(185,1108007568822427798),(194,1026920227353051177),(198,1876116),(244,10773132750418941878276),(245,10773348923201055662084),(255,810742502202318980),(256,1026919682631073957),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(269,10846928735012546469894),(270,10847144907794660253702),(271,10847144912193109417990),(282,819750800968704134),(283,1035923583082487942),(284,1035927981531652230),(309,9076622342514053128227),(311,1148544913002389673),(312,6752323575429117157411),(313,14093123606),(316,14794766160564486242338),(329,468429889805295621),(347,30239321489415),(352,30239925592079),(367,9408839382824302059682),(375,2029367050631890780169),(384,631420150497895525069872185489),(398,572025876515348512),(404,129757943210148),(411,3837107435808439205893),(421,1148557009711014095),(434,855785096552431766),(438,9076653869361651949718),(455,139103590383803),(458,35737349513248),(464,1062977070777917636),(468,139104932921525),(469,1044962121103302852),(477,68725651234845),(488,70126147164355531113824388),(489,7121289990349184696495),(492,76473192036147686804832416),(495,9335106447525364908189),(502,70728949664524332602507421),(528,9408893426020367302818),(534,628947895979257966596365402260),(559,80273342496835),(563,70126147096801536703266948),(564,887298196832829572),(565,896305396087570564),(566,950348591616016516),(567,124804368744580),(569,178125984538628),(582,1468220762757849094),(583,1468229558850871302),(592,1035945575865442438),(607,122604070346814),(610,127558449922184),(611,3691249684),(613,869298644079460476),(615,15053020595190753755202),(617,923326993851793540),(620,932334193106534532),(623,986377388634980484),(625,119860593524899),(627,140204712566957),(638,6510272579),(650,38387453479846891496267846),(651,117657878806671),(652,8781695134059420057773),(666,7637744768020833730696),(683,77078097852486195143516322),(684,163423802475829896913564516356),(690,6936800029964349284500),(709,122060220711062),(712,123709488226454),(718,549493036985049138),(720,53332622835729),(721,14094540948),(725,1212563),(726,15369142419),(767,572024229395554336),(768,58830852235300),(778,123709957603473),(781,70730204155725630730969234),(784,15503909014),(786,571992890830938160),(809,118210654806173),(814,131404995559591),(829,17114800359),(832,53330676531248),(843,16711606441),(856,1639378441399468076),(857,1639370194458083372),(858,1639378441399271468),(867,1135037413527748780),(871,1648378493358686254),(872,1648386740299874350),(882,1144045712428351662),(936,1144052860663316666),(938,37782953708079925550268453),(940,140201759989950),(958,1076430138117963838),(963,140203706269886),(964,69827377684542),(966,14351864145614343290884),(967,8523276326),(968,14499438098204019703812),(969,1837529677708247086),(970,9335097462319832473764),(971,14352044302795457003554),(972,7932969250889076744342),(973,14942159955973048942596),(974,15089733908562725355524),(975,7748447747163028619411),(977,4612154448320146317389),(979,108312969494662),(980,9408947493957323702462),(981,563017030140698653),(982,74961592138865116760277112),(983,16711590057),(984,68723839295520),(985,70126220762173494038659208),(986,105011884277854),(987,3318037),(989,3318043),(991,3219749),(992,3252517),(994,122105418783587037975224354),(996,3252519),(998,3350823),(999,14499618255385133416482),(1000,14646976032994075500562),(1001,14610298719827390726178),(1002,14757656497436332810258),(1003,14905446625006743552034),(1004,15089914065743839068194),(1007,9297974246605583335548),(1008,14429642784),(1010,15503966423),(1011,14352044320389790793794),(1012,973057746731738307766518186002),(1013,14905230450026009223186),(1014,14499618272979467206722),(1015,14794766178158820032578),(1016,118210788319255),(1017,571992890025566240),(1018,7932955736241568268438),(1019,2515281252579394438835855339831324),(1021,7748461272806525780115),(1022,9408708775686396371120),(1023,129202415255684),(1025,9999482888),(1026,3252549),(1027,981897982156210240),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,14942340130748496445506),(1036,1801489334743490578),(1037,14610298737421724516418),(1038,1769964137351897106),(1039,56826302738956095549653027),(1040,77078097852481246535712930),(1041,58830852235332),(1044,3318097),(1046,3318109),(1047,80273342496803),(1048,80273342496875),(1050,1044943978355630216),(1052,756685010740740136),(1054,1026900988382969956),(1056,864771401797632064),(1057,4706083587042008039687567849480227),(1059,1134987379439861884),(1062,1143994578694602878),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1070,657604719426961424),(1075,1794196),(1076,70730683699002957085638806),(1093,1008886589873487968),(1111,128101628485667),(1112,810728206269186100),(1114,3984965149811403989012),(1123,828761849185247365),(1126,1148557008301211796),(1137,10872848518),(1150,47833118335029),(1161,1648386740299874343),(1162,3984965149812410720297),(1173,3837377668281373466665),(1184,1134992872366907445),(1186,17613609731752801004877582749682155524),(1188,17613609731752801004877586598912491526),(1190,15369773192),(1192,752158319288533062),(1193,131400163344478),(1194,1117012568181407864),(1196,1116972980930379896),(1198,47833118335026),(1200,8560329705973257527462),(1236,69827377520690),(1237,35738154885149),(1238,69827377741886),(1239,69827377741879),(1240,69825297276990),(1241,6510272582),(1242,140202162667727),(1243,69827377766455),(1244,563003286044123168),(1245,4161200166),(1246,1416241616446957777358985134688689933623803908),(1247,1071984270166614182),(1248,140203706269907),(1249,67624126308374),(1250,572008833883758614),(1251,51682885394454),(1252,2056340),(1253,1040457421293019305),(1254,34088551882774),(1255,47832917008437),(1256,17114833132),(1257,1148539965200285846),(1258,69827377725500),(1259,6936791021115222950025),(1260,47834259308599),(1261,14094073989),(1262,14094344325),(1263,16980476115),(1264,45634095063069),(1265,495453140528439366),(1266,17114833084),(1267,2039992),(1268,17114833125),(1269,864760406010003520),(1270,13540387581146570522690),(1271,1843422),(1272,140204712665269),(1273,136904768807096),(1274,16711999672),(1275,16711614633),(1276,139103792046306),(1277,127008023134358),(1278,69826371108947),(1279,869299194305118377),(1280,1720525),(1281,140204713017532),(1282,16980476100),(1283,572024229194113079),(1284,8412724170455587283040),(1285,621503028255454755554388623508),(1286,1112492474403037332),(1287,1679508),(1288,869298094524932256),(1289,1843360),(1290,30240126828564),(1291,136905774579798),(1292,136904768422071),(1293,16980418748),(1294,2150158270771006118241827568320546),(1295,16711868600),(1296,74356870835014338048499847),(1297,16711614647),(1298,3837377660034230853670),(1299,103366442524819),(1300,968383332164452484),(1301,9076626847213796114495),(1302,139104999710901),(1303,16980590653),(1304,1761428),(1305,9408695262688423854230),(1306,1071984270032773325),(1307,139104999612573),(1308,103908211408928),(1309,9335106446975810519202),(1310,74357461130824696754151574),(1311,1053947328648847525),(1312,16980222140),(1313,13758603411),(1314,572010484829126688),(1315,8781695141206178586793),(1316,7010591510958125162646),(1317,9408893424920318804130),(1318,16980082797),(1319,69825498669118),(1320,74356870898065282923020438),(1321,1139532766213980314),(1322,17114800312),(1323,1040432680804884615),(1324,1144045712428294318),(1325,1071984268623323333),(1326,1126021967331434643),(1327,16980566204),(1328,572008835561537558),(1329,7932928714643804045462),(1330,468429892825489444),(1331,8560158546095726968968),(1332,869295894495019144),(1333,572025878662783005),(1334,32989040254996),(1335,571992890495352870),(1336,127558718603428),(1337,15570935944),(1338,34088551882790),(1339,562979093835186205),(1340,68725651243059),(1341,105007051849766),(1342,274854729019115366590001463342),(1343,9076843046387410460847),(1344,572008834085085206),(1345,69823350833184),(1346,69825498456112),(1347,1148557009711120606),(1348,118211594346631),(1349,2150098843603384418178676142686212),(1350,9335106447525834768546),(1351,130300517498940),(1352,119688342092277903713206338),(1353,32989040255012),(1354,14094344339),(1355,554002134774620196),(1356,1031424932129874068),(1357,572010484829143110),(1358,468429891080462377),(1359,9224480046622017282231),(1360,9408893443614701092999),(1361,571992890495377446),(1362,9335160511064878760114),(1363,69827176415287),(1364,70729281719431206230294685),(1365,869299193499615293),(1366,130857454665901),(1367,76171108339870595209101516),(1368,1148555905367113890),(1369,572010484829044791),(1370,2040039),(1371,846763051944345621),(1372,77078097870502242115002530),(1373,114905475416096),(1374,14647012050793696116740),(1375,869298094524981415),(1376,76171108339870595208839340),(1377,130857454403665),(1378,22542136033297),(1379,2576168109073645555588336466624546),(1380,10133700628),(1381,563017029805252677),(1382,846777897297813668),(1383,70730683680981960566825122),(1384,58337681405931763667304593),(1385,54429986775078),(1386,9408947493956987347007),(1387,4612172464368527114300),(1388,8633945525140149616802),(1389,828761849185280148),(1390,105563586043937),(1391,69825297104947),(1392,53332622934045),(1393,9408965512754617655479),(1394,83019436843078),(1395,2843679889545538506228978289865411972561600544),(1396,963849490866184201),(1397,869294795519344656),(1398,9224227824150620070042),(1399,9999482902),(1400,16980254925),(1401,4362526758),(1402,1148557009711120574),(1403,9187442420738211446838),(1404,30240126844950),(1405,1720341),(1406,391851654179504150),(1407,1044961022799282309),(1408,1121531562716225717),(1409,29139205685253),(1410,15369142405),(1411,1126035161940942995),(1412,47833453879334),(1413,67623992074260),(1414,58337423119981287736254499),(1415,1144020420103487504),(1416,35737819324454),(1417,69826370846779),(1418,135254830145686),(1419,1108009767241474203),(1420,69827176357953),(1421,623979815286658158755778363540),(1422,1212485),(1423,14430011540),(1424,68723839205405),(1425,486445941139071012),(1426,139105000071341),(1427,130857454641328),(1428,1148554258850832504),(1429,14362632343),(1430,4058752127208035762198),(1431,579414276066945884368210755729),(1432,631420149317281386353048944785),(1433,100065222246433),(1434,1013418780964036744),(1435,14362534021),(1436,77077839598069161934553250),(1437,9076811512392852299974),(1438,1108009218089869510),(1439,1108003719121911955),(1440,118210789040275),(1441,9150553435095270719608),(1442,1144037465621381325),(1443,9408965501208202059959),(1444,572025878461554743),(1445,8633945525139679756445),(1446,9076667383459068944534),(1447,8412562077158187901096),(1448,8301904131263823216797),(1449,9076694401758298259591),(1450,2576140873485644109582156943425570),(1451,3837386685926659637270),(1452,9076870068535266418854),(1453,69827377684535),(1454,869299194036609184),(1455,579414275845580449135289696413),(1456,15101173920),(1457,123709488226464),(1458,9076838540034976899143),(1459,1144052852139483223),(1460,3691397158),(1461,74356059178275094828277920),(1462,1130506872912519316),(1463,70729281737446155904893088),(1464,8523251547150365376687),(1465,869298094323605664),(1466,9408708773487305965734),(1467,887266307975430180),(1468,631425893670486614129830699170),(1469,139105000005820),(1470,846777897163456533),(1471,130857253478576),(1472,1067447680156934276),(1473,468430992873914404),(1474,9408911461862038323366),(1475,1013430327111630998),(1476,1040457422433992870),(1477,70729281719431207505379488),(1478,8523224525002509566087),(1479,869295895300382880),(1480,5172633476381584306014609172873350),(1481,8449437547608159715461),(1482,9076874545743393079471),(1483,172881056573550245101896349177195809570850),(1484,9076626847213997645974),(1485,495453140528439334),(1486,8523251547150365401238),(1487,1148541614467727510),(1488,8301827554674377588872),(1489,468430992873930790),(1490,1148524020133961878),(1491,106115154485405),(1492,69825901027369),(1493,127008693616775),(1494,9335106449725394895010),(1495,1135011022027219100),(1496,1148553160883159219),(1497,69827377872958),(1498,69827377684545),(1499,9297978754048064987190),(1500,9408947485158747242658),(1501,9408947485154249990166),(1502,1139540463466348708),(1503,125355601207437),(1504,16712007895),(1505,68725987065885),(1506,571997213710776280842255786116),(1507,631425591623309979134427627668),(1508,631420148985217471730276384918),(1509,69823350931488),(1510,123708347064456),(1511,69823350874141),(1512,141574248130456179305083031190782160961570),(1513,1148547662855143593),(1514,14942340133497879494722),(1515,139650191073343),(1516,68723839320093),(1517,810733703222796349),(1518,15101313231),(1519,17114603727),(1520,1148544910586355878),(1521,1108013067185807526),(1522,68723839262749),(1523,9408947490108965576873),(1524,7121271975400449630368),(1525,14094073925),(1526,76473265890680174606803006),(1527,12012994615),(1528,7047444454062500708488),(1529,846777897163571333),(1530,2150185509078721687470102641188901),(1531,4612172464368527310884),(1532,743151119899574340),(1533,17614360195764927671581866039235985412),(1534,1148557009710989502),(1535,9335079425378516115624),(1536,70730204196258027511496836),(1537,14647012062339642089476),(1538,7121289990348714803263),(1539,38387453542906633537437732),(1540,1130538760830238870),(1541,17594132267013),(1542,4058752127208975163433),(1543,53332488708128),(1544,269902968788186869195566759980),(1545,8523595831),(1546,57177826205731),(1547,1071984270166999255),(1548,1144034165945630846),(1549,34088551628819),(1550,4161200147),(1551,572010485097168925),(1552,1148557008100319422),(1553,140203236540631),(1554,869298094524989503),(1555,869298094457921700),(1556,77078171589914098054824056),(1557,45633893752854),(1558,1044962121573073032),(1559,16980082875),(1560,163423802475829895813851561988),(1561,127008023117960),(1562,572025878662881309),(1563,14094344349),(1564,14429888669),(1565,14647174191377277050886),(1566,436899746557460497),(1567,3837386691973973729321),(1568,563003286043754525),(1569,99515802632259),(1570,122406174359337265258348548),(1571,1053948428160475298),(1572,69822679752751),(1573,1108007568553951255),(1574,247725470047715335),(1575,103366442524835),(1576,77078356106882335416688802),(1577,69827176415291),(1578,609136625549340423124380074134),(1579,76775201828339497806086180),(1580,125351574175779),(1581,99515802632220),(1582,76774722469722402436710526),(1583,4161200178),(1584,16912310332),(1585,117268165960611931365933084),(1586,6510329948),(1587,8389484636),(1588,869298094524858513),(1589,1459208065340743689),(1590,802217790291433685800964136996),(1591,810740302977540228),(1592,68725651243067),(1593,9408965508355497582782),(1594,562985691710226461),(1595,69827176046639),(1596,69825296998447),(1597,8523224517305122979973),(1598,7342619381939397771396),(1599,14429888645),(1601,37480722203628425615786028),(1602,1044949476517675141),(1603,609136625549358428175966994566),(1604,4705776550708814607124607954878499),(1605,562985691710398496),(1606,262462633281657466569179283472),(1607,15436906723),(1608,32039854998555396720312336),(1609,127557309087877),(1610,1639378441399271473),(1611,2804215866271247515654),(1612,869298094457921684),(1613,1761301),(1614,115461875736723),(1615,3837386668332997222436),(1617,122060220588182),(1618,2040054),(1619,2040023),(1620,468430992672219143),(1621,31435871794158843363450912),(1622,122060220588167),(1623,69827377872990),(1624,2150091414754444278743078294274066),(1625,136905708019893),(1626,77078319213415630957715663),(1627,17114833101),(1628,468430990793400358),(1629,30239858483222),(1630,9298127387684947132540),(1631,17114800360),(1632,463906499438460975),(1633,57177356394504),(1634,936857587298738309),(1635,963884133066260566),(1636,68725651284027),(1637,3837386691975785865248),(1638,468430992873758767),(1639,486445941273698340),(1640,1468220762757849127),(1641,224305472905220),(1642,307042075775525141743355133986),(1643,869298644079050780),(1644,1139516820879220884),(1645,8523702366),(1646,144296838723706290810476723457674218455044),(1647,468430992873545735),(1648,1148545463832150192),(1649,486445941273698372),(1650,468430992672694351),(1651,1139516820879220900),(1652,8560118005452541853745),(1653,77078097627279823683838121),(1654,292766964148076561),(1655,168797668150216573936684183447023231483908),(1656,74356059178275094828277929),(1657,69825297129531),(1658,140203236507838),(1659,3691249672),(1660,140202431144134),(1661,14428667926),(1662,10773389459995748507652),(1664,563017030878896181),(1665,119859250946199),(1666,108313439436965),(1667,113261375840399),(1668,1035950524204638342),(1669,77078356124919273377595554),(1670,122601385640006),(1671,16980590821),(1672,9408893446911222489250),(1673,4612235513113438953532),(1674,1044961021591658672),(1675,69827377766429),(1676,631420149317281386354324029600),(1677,1049447026616762533),(1678,68915560935102388437680260),(1679,14698446996),(1680,1044961022799421613),(1681,53332153073729),(1682,135254360244374),(1683,94569275629716),(1684,815243901531111464),(1685,423386197419933718),(1686,631423777496715301140647305391),(1687,1035923583082487959),(1688,140204712665245),(1689,1761476),(1690,5172623586160855995789281905180834),(1691,1876178),(1692,6789217068525748027540),(1694,1035925232349929606),(1695,129757943177392),(1696,563003285842878496),(1697,15101255887),(1698,15101313184),(1699,4161200163),(1700,5839020087),(1701,869294245227577508),(1702,9224480049372071608498),(1703,1720453),(1704,53332488618013),(1705,29139205857302),(1706,53329870954518),(1707,53330676203540),(1708,53330676473904),(1709,140202632265903),(1710,53332488675357),(1711,8449455565305607004329),(1712,1286277),(1713,571992890495352854),(1714,1139538264443338916),(1715,571992890495377430),(1716,562985691106394148),(1717,9076870068535266394319),(1718,364809163479588879),(1719,140204511650014),(1720,69825498636355),(1721,562985691240636445),(1722,626468995135880870834820366493),(1723,292768063391268881),(1724,609138438975003871658112262309),(1725,1148548761964372158),(1726,140202833731774),(1727,8560329682881969725576),(1728,130857454657712),(1729,129757943029936),(1730,8523251547150365376678),(1731,53332488675360),(1732,3837386693623106936873),(1733,544991084745760809),(1734,15369650324),(1735,8818588628804915822788),(1736,68723033915421),(1737,139104060186781),(1738,9408911461862038323398),(1739,139104999710877),(1740,945850491023433876),(1741,1761413),(1742,123314455468334038047637570),(1743,1108003719927685270),(1744,5839020054),(1745,1076417492459208774),(1746,68723168157725),(1747,2089209),(1748,9224412492627606724791),(1749,4161200181),(1750,8523276341),(1751,1148545463832068262),(1752,9076766473646993891463),(1753,1053966022494265479),(1754,1071984268623028369),(1755,129757943210210),(1756,4685936901221664596009),(1757,4686035998007800373303),(1758,887308094182588581),(1759,727940178971584252433408524294),(1760,1761485),(1761,423386197889835030),(1762,51682885484599),(1763,127557241962632),(1764,16980271292),(1765,9335178529859555410082),(1766,3557007382),(1767,563000534513369133),(1768,391858251249369095),(1769,1468229559052197894),(1770,4685909891719199383574),(1771,47832447205414),(1772,98964435640355),(1773,69824827367446),(1774,55315034635323239952080931),(1775,16711606453),(1777,815233455163998243),(1778,815233455969320995)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc56c84231491 0xc7c46481c7161a 0x376a138c27106e6 0x32064558b0d8226) (w 0x1cac46b88b704e2 0x4b2135c26b0e4a 0xd9c032822901be 0x282c21d83fb1466)) (q (w 0xdcc18f81c7075e 0x67c2b8826b1532 0xd0458688d70e4a 0x33ac1358373063e) (w 0xc7c58688d70e4a 0x7cc12f40df86e6 0xd9c09382c9105e 0x288400282211732))) (q (q (w 0x9c618f872b06e6 0xdcc51081270021 0x37c45b831f0e56 0xdcc18f88c68023) (w 0xe9456d828a9417 0x282c417856301ca 0x2884138801106da 0x71c06f88b70e56)) (q (w 0x9ac1b9831f1192 0x71c56c83408023 0x9ac1b9831f1192 0x235a06fc0111156) (w 0x2dd445b88c31086 0x108c11082711b0a 0x2a6400888ab01be 0x233c18f837304d6)))) (q (q (q (w 0x3664008c0051bbe 0xc7c1a1870701bf 0x18e45df426b84f6 0x153405f86ed096a) (w 0xba4035848710b6 0x72c60a82490caa 0x9c644f81cf0392 0x10ac46b85e514c1)) (q (w 0x171c2bc436d87f6 0x216c2a684ba874b 0x18bc035807508e2 0x67c0e781c90282) (w 0x152437648438ce6 0xb1c4618ccf0d52 0x22ac2118367045e 0x2e5400281c91086))) (q (q (w 0x22ec45f8673020e 0x49c4178b93030a 0x9ac5cc88b70252 0x233c008889f063e) (w 0x8bc5ac48439bbe 0x2e5413888aa9467 0x9ac60a82db000a 0xc7c1a18011113e)) (q (w 0x16ec0d68ae684e3 0x23240e383011176 0x1544380430185b6 0xc0446b873b01be) (w 0x33641f188d310fa 0x7341a0834304e2 0x216c60a831f04f6 0x73c0e4824900ea))))) (q (q (q (q (w 0x72c1358011113e 0xd9a06fc2cf059a 0x37c461427186da 0x41c18f8271045e) (w 0x37e421826b1732 0x19cc4618a33117d 0x9ac5ca80df0ce2 0x146ef88cf063e)) (q (w 0x2f2a06fc011113e 0x9c61d7826b833e 0x19c45588d7103e 0xd9c33384230856) (w 0x1ca41178b951732 0x3792180c005063e 0x2e6406f80d3045a 0x207e0cf813c86db))) (q (q (w 0xdb41b384231156 0x39c18f8b99020e 0x145c16c436d81be 0x305432882db0d92) (w 0x73c0e5836101a6 0xc04461867101be 0xdb43958011113e 0x3202180cddf119e)) (q (w 0x235c18083650846 0xdb439588b70e4a 0x8b40818de28603 0xdba06fc0df0602) (w 0x235c392842b1592 0x20bc0d5822d161a 0x40c08080fd10fa 0x39c1b888ab063e)))) (q (q (q (w 0x1aa4316430181be 0x28cc37688bf06db 0xba442d86d70a9a 0x73c0e48c1505b6) (w 0x1b5c51945178e52 0x1ca428b8673117e 0x125c5c448439186 0x2d6633988bf15cf)) (q (w 0x377c467822f0a2e 0x22ac008889f000a 0x145e45b80df06e2 0x32225c4c5ef1629) (w 0x2e660e781c90396 0x1446786711156 0x4444f8ddf06e2 0x37c18085171186))) (q (q (w 0x145e2ad8d8c8603 0x227c0028ddd1731 0xdc445583010022 0x210c6ef88cf01be) (w 0x233c06f83711156 0x4444f80051bbe 0xc064fc88d281bf 0x11dc2b18aa50045)) (q (w 0x1adc31e863b0f4e 0x15442e385889087 0x234c39d87010eea 0x235c36486d51086) (w 0x125c61182330cbe 0x73c46481cd16b2 0x19cc45f861f0e52 0x34da421c6711186)))))) (q (q (q (q (q (w 0x235c39d87010aa2 0x27e60e781cd0da6 0x20bc145874f0045 0x18ec0fe81fb0d72) (w 0x23240e3847b14e2 0x124c330823301be 0x19cc45f861f0cbe 0x19c44618729000a)) (q (w 0x4444f8ddf119e 0x171c4e088d681bf 0x154438085770e76 0x197c24380df0e2e) (w 0x1ca40e781cd13f2 0x22dc33888c30c3e 0x227c33988bf1086 0x377c46780050022))) (q (q (w 0x187c0028301063e 0x19c44618673117e 0x377c4678011113e 0xc064fe857881bf) (w 0x11c423d862f117d 0x15340e781c90976 0x1d442d806b000a 0x37c0e481cb0492)) (q (w 0x308a002c011113e 0x152c25d40118c3e 0x125c5d188c281bf 0x210e25c81cb090e) (w 0x9224fcc0750285 0x1c541a149fd80ea 0x7c011882e954b 0x15442b4482f8032)))) (q (q (q (w 0x2e663838d8c96b3 0x2efe0e681cb1bad 0x17644e2c4191389 0x72c5b44c818222) (w 0x1600288a7039a 0x1b4c644c72115e9 0x20663f788189943 0x1e1a675c6711185)) (q (w 0x34ee3648cff8b8e 0x375e39d85d10ee9 0x229a6eec37f13cd 0x157c3fd4de19a8e) (w 0x378e3698ac08ff7 0x357e1be83d51abd 0x2e3c56c842116b9 0x146ec4b5d9a32))) (q (q (w 0x37666c688be9a33 0x39c0e78b590e01 0x228c0e481cd0666 0x19cc6ec4de5800a) (w 0x37a60d08d869bcf 0x1e126c0c6d91b01 0x109439285790b8e 0x1ce45df88a70226)) (q (w 0x22ac39d88d70dee 0x99a5dfcde51a32 0xc941b34de583de 0x1c7c1bd87349bd7) (w 0x29361d78a4c9bdb 0x37be0e481cd0665 0x2c726f8c0051146 0xebc1974b1d81ce))))) (q (q (q (q (w 0x2eb26fac4591be7 0x37242b44df78db6 0x37e628d86189b93 0x181a6fdc4e90b85) (w 0x28ba6fec5d1036e 0x2d643808a2f8e72 0x39c5df88d3039e 0x37c40e681c9065e)) (q (w 0x227a5dfc0051146 0x6843044dff86ee 0x141437b8a9a9c03 0x1ca45194e038bfe) (w 0x381629386089467 0x22da703c1b7087d 0x20ba704cbbf194e 0x1474372482f9192))) (q (q (w 0x20ba28ec6eb0de6 0x1bac37986dd09ea 0x18ec02381ff05e6 0x1d1c1f983df0c7a) (w 0x1adc6878a1b0e16 0x13d600288c9038e 0x228c0e481cd1be5 0x11c4318482f800a)) (q (w 0x37c4073855b0ada 0x2efc45b81cf0392 0x22fc417876f0d52 0x3c46f744f589ea) (w 0x1445184f510fa 0x143c406848c89eb 0x325432a8651107e 0x230c123862f09de)))) (q (q (q (w 0x19f444f88bf18b2 0x2c0e586950d12 0x19ac5df81cf0392 0x2902005c8d309ea) (w 0x346400544f587d6 0x234e0df8a12905f 0xf3443e882f1156 0x2c0e681c9065e)) (q (w 0x378262cc0051146 0x116422e83fb06ee 0x325641788ab0612 0x22dc6c68843117d) (w 0x216c457854d177e 0x379c661806b00ea 0x233c0e787010aa2 0x210e0e6873b1c12))) (q (q (w 0x229c4d683771849 0x227c184878f0bb2 0x20bc45581cb1086 0x22ec0e4832f075e) (w 0x2c00288a318b2 0x210e6f880e7039a 0x344444f8ceb1829 0xebc22c8c9505b6)) (q (w 0x7346a3832f07f6 0x233c0e488c9038e 0x22ac00288a31c12 0x22be42188d7105e) (w 0x7343a68c471be9 0x228c0e488c9038e 0x22bc4538425000a 0x210c46b882f1156))))))) (q (q (q (q (q (q (w 0x2aa43388dfe9177 0x37c4078887d0ca2 0x1e0c36486d31186 0x22bc45384251176) (w 0x73c46481c70396 0x235c391882f1156 0x233c5df88b71086 0x22be00288a31c12)) (q (w 0x19442ad866d1bb1 0x1b4c4618df101ce 0x73c0e587830d92 0x22dc42188d70e46) (w 0x73e70488cf177e 0x72c2128b69114d 0x379c4fe48b7839a 0xebc22a8377113e))) (q (q (w 0x2da407388a7065e 0x7240e681cb1be2 0x144518e09119e 0x29dc43e81bb10b6) (w 0x73c386874d188e 0x210c46b88af116e 0x72446481c7039a 0x22ac00580051146)) (q (w 0x20344004005905e 0x71e3368ba28017 0x337a0e4c66d1735 0x1c845f341cb8cda) (w 0x73e3958a20839b 0x3672417c67f1afd 0x1d145e348438d32 0x21f63368cce90b7)))) (q (q (q (w 0x32d23fdc0210ff5 0xdc45c5489f89ba 0x229e0098bc49147 0x155a455c72516f1) (w 0x13a406745578e42 0x22be3948d2c819f 0x2e0a45bc66f1819 0xa3c04f48bb8cde)) (q (w 0x22fe3928d34813f 0x35d2461cadb1a71 0x1c1433348c98cfe 0x1f445346638cc6) (w 0x155e26b85568ccf 0x1e8a453c42b115d 0x19cc4c047a389d2 0x1f44ac48af8ce2))) (q (q (w 0x34c59f48cf91e2 0x27f60f08a1491af 0x3112510c1ed19cd 0x186a53bc00501de) (w 0x272451b461b8046 0x19b46c44a378202 0x31c6548a8a967f 0xccc19782b50722)) (q (w 0xc4453a8351048e 0xcba545c0050422 0xc4454582470522 0xa41994a8b8422) (w 0xd2400383111516 0x2de627784729517 0x2a2c1244b8b805a 0x78430e82110cde))))) (q (q (q (q (w 0x2e8e40284729517 0x79c1994bbf9036 0x84c0378248978b 0x1afc18286f2978f) (w 0x3036108835097cf 0xea260ac4fb0edd 0x152c30c43a98d22 0x1554086857a984b)) (q (w 0xe441c9834c988b 0xad456986508727 0x46409f4ad38572 0x5ae4c2816a98b3) (w 0x325635f83ef0edd 0x50c0a080c7192d 0x4342bc4cb5800a 0x33ae33988f49987))) (q (q (w 0x15a463ec10318f9 0x1c8c2b085929a33 0x47c18c83509a5b 0x34e608c8d2a9a6b) (w 0x351e2ec85d312e1 0x48c2f2841914c1 0x66c0d288589aeb 0x19a43518b388337)) (q (w 0x37e43094b398e42 0x159618f85649aff 0x2cf2676c1b319d9 0xd4a59ec727092e) (w 0x33126cec4190246 0x176c3ba4cc588fa 0x17941804dd98e82 0x17742bc4de18226)))) (q (q (q (w 0x270c3bb4de78226 0x37be40a848e9387 0x142ed85e11439 0x37ce388856c9be3) (w 0x44c6fac19f0281 0x182427486069bf3 0x2b1e0028ac69bff 0x2d520a3c005028d)) (q (w 0x144a44b55800a 0x2fee0028bfa9293 0x1e325e8c00517a1 0x143c8478d800a) (w 0x1e76002879c8f23 0x1e6a55ec0051579 0x143eb479b800a 0x1f6600287d88faf))) (q (q (w 0x1e5a3e9c0050fa5 0x143e74797800a 0x9e600282788f9f 0x28725cbc005172d) (w 0x146584a1d800a 0x1f1600287c49963 0x1fda646c0051919 0x1464b47f7800a)) (q (w 0x33be0028cee992f 0x1562618c0051861 0x1466a4559800a 0x300e0028c0299ab) (w 0x251266ec00519b9 0x2f044724005800a 0x382607d8838928b 0x287441282e70a59)))))) (q (q (q (q (q (w 0x1c6c48e42e78fda 0x1e6c3e5821c904b 0x246c336891c9c17 0x20de3f788369c1b) (w 0x69c21d4dfb9bf6 0x259a708c40d1c1f 0x29c20abc96502ae 0x11ec4b24e138d12)) (q (w 0x385e3cd87d69c2b 0x239270ccabd1095 0x5ea70dc96503c2 0x54021804102b6) (w 0xaa414f86ec802b 0x1dc3c687a082b7 0x1f4c3e4821a80ef 0x1c6438d89948f43))) (q (q (w 0x6400f888a9c3b 0x1ba270fc9790046 0x133a710c6bd0a7e 0xff43e24e238f3a) (w 0x3102712c43b087e 0x2d2c5a84c418362 0x389e0dd845896a3 0x38a61a886fd0ca1)) (q (w 0x158c39581270b19 0x38b60f083329c57 0x97a6fbcdf715e9 0x2b3a717c2650076) (w 0x20cc2df4acf83a6 0xdcc56645bf8fce 0x173c2e4881a9067 0x38ce15c86ce9c63)))) (q (q (q (w 0x28f271aca4b0f15 0xe42594a3d8e52 0x15e271bc47d0ade 0x23ba71cc5e50226) (w 0x38f63398e3b8612 0x1a8435185490dd1 0x1a8435387689c7f 0x1a8433b8db69c83)) (q (w 0x351c4d64e438d4a 0x15c41fd84251342 0x39144e789209c8b 0xc3443a4e4587f6) (w 0xd3c08386209c8f 0x17e43f24e498622 0x392e27084dd084a 0x5a47258e491241))) (q (q (w 0x137470f83fb1c8a 0x39044ce84e109ae 0x19f471f4e458882 0x390c4c24e459c8a) (w 0x1e5c4004e3d9c7a 0x392e33a86609c93 0x1a9435182551af1 0x95468d815484ab)) (q (w 0x1c54191856b0f4e 0xa041a383410e12 0x55268dc6a50d46 0xd320aac6a50d46) (w 0x126c33483fb0412 0x1a943518709061e 0x55433b82029af3 0x80a0aac28104aa))))) (q (q (q (q (w 0x6a47218875060e 0x1c9c4b58119027a 0xa046bc833f02aa 0x3f408187ff01ce) (w 0x110468d8101112e 0x5567228909088a 0x1ca41198b530cd1 0x1ffc0aa8921063e)) (q (w 0x1a8c68d810301fa 0x242422084450d4a 0x204424741559c8a 0x8441a642559036) (w 0x8444dd43078622 0x111603a8e46869b 0x38ea3ffc4411c81 0xfec2128921069a))) (q (q (w 0x25e20aac155131e 0x26b42e385d91a8a 0x11241fd81551342 0x36da0aac7ff133a) (w 0x92a3ffc6a50d42 0x177c5aa49bb8422 0x50268dc777135a 0x1a243ff4d79833a)) (q (w 0x8441b389208fff 0x1ffc4c24db78412 0x38ee1088d388fff 0x1c942e3896b1242) (w 0x23bc3c187870e46 0x390635386a302aa 0x23ba722c0eb192d 0xc7c6db4e4d888a)))) (q (q (q (w 0x26ec4904db78e56 0x92c0f089091b6e 0xb6c726866f049a 0x13840b488ef02aa) (w 0x36de3ff84d709ba 0x24840f083711211 0xb6c72689bb049a 0x36dc3ff88ef0cde)) (q (w 0x39361088a249b6f 0x393e1b38d2f06d1 0x84433780750495 0x2d3469783669ca3) (w 0x1dcc1a94d2f863e 0x36761088d9c9ca7 0x24846db8e411342 0x1c1c6a74e5591de))) (q (q (w 0x16ec50989789caf 0x113c1f189d5112e 0x339c19f899d075e 0xc7c6978e570406) (w 0x55414382811caa 0x26843ff86230c8a 0x155464b42819c82 0x17944e385790666)) (q (w 0x8241098365020e 0x2cfc43e84ef048e 0x2684337815505b6 0x1ffc0f08db71c82) (w 0xa1e140890911de 0xa1e1438a231331 0x7841438c9f1241 0x19bc16d82811212)))))))) (q (q (q (q (q (q (q (w 0x932140c8ef0ffe 0x19bc16d81e1088a 0x391a143c7ff11de 0x24241b889211ca2) (w 0x23bc3ff8281050e 0x263a140c30905b6 0x1e0a143c281156a 0x28940b544458e42)) (q (w 0x2d3472189091c7a 0x121c477857d020e 0x198432f82090452 0x137426b82db0e52) (w 0x1744143899909c2 0x1a9c0aa84451342 0x1a8c3528c1712d6 0x198a0b5c281131e))) (q (q (w 0x15f41048287890e 0x5ac49081191a56 0x25ac71f8e1f0ba2 0x137427086a5182e) (w 0x263c22289a109ae 0x1a9c35181550502 0x5ae0c2890882ab 0x1d7226bc79d1bdd)) (q (w 0x19f44c744dd8e76 0x2b920aac1550502 0x19a4140c36f090e 0x36f431d44e18e52) (w 0x47c2bc46a58c7a 0x266603282348fff 0x11aa511c1991505 0x2a0a022c04501aa)))) (q (q (q (w 0x1a9c3b340d5833e 0xfec3404ae58d42 0x46461589d88d03 0x2dde5bb856c982f) (w 0x30ae39284051241 0x7a264fc31f06cd 0xa6c3164db78066 0xb0c50e4def852e)) (q (w 0xec41de87d89c7b 0x39060d9843c9c7f 0x2fea721c66f1c99 0x29ba5fdc313062a) (w 0x1a02537c2111972 0x1a060aa893705b6 0x55449b82db1ab1 0x122c0928b569973))) (q (q (w 0x1c9465c892096af 0x32e434087829973 0x1f4a340c6a30d4e 0x1e0a65cc1e90f82) (w 0x1a8c35383fb1856 0x35660c98a129857 0x24dc61582db087a 0x1a06340897902aa)) (q (w 0x10f2615c21106a5 0x393616d8e47833e 0x24dc2068155126e 0x55634089a102aa) (w 0x2142340c0691b61 0x1c7c3974db18fb2 0x395639d875e9ca3 0xcba72bc5b116a9))))) (q (q (q (q (w 0x76419a4e5983c2 0x1a8c33e86ea9cb7 0x2b8a72ec1550d42 0x2b8e35186a70e4a) (w 0x1baa67fccff0c11 0x55435086a30d2a 0x78408c816a9cbf 0x1d40da82490282)) (q (w 0x1a242a6898510ea 0x55437586ef0cd6 0x23bc10886a10d46 0x263c57189211cbe) (w 0x15244bc416b9cba 0x1a8435186ef02d6 0x3ac66e416b82aa 0x25aa4c2c0f31243))) (q (q (w 0x41c2e385d10b16 0x1d40da81410c12 0x12a42a688ef10ea 0x1bbc29386eb0d2a) (w 0x12a60aa86a10d46 0x24dc0b589a112f2 0x21d660187d282d7 0x5aa477c04303fd)) (q (w 0x1a8435186ef0a92 0xdc4697416b82aa 0x18bc67e862a926f 0x2b8e189832e931f) (w 0x17562ea86cb0ee9 0x1562601cc771919 0x1e5c41f4559806a 0x774171824c99fb)))) (q (q (q (w 0x24241fd8c8a9a5f 0x1a9c3918c390f16 0x348c4b546a78d46 0x16ec2e388970d4e) (w 0x1a9e0db860b0c12 0x225e109848b038d 0x25e435384a91341 0x1a8c37785270a92)) (q (w 0x5560b581550d42 0x5560aa8ae51339 0x2af20b5c20906cd 0x1d72254c7d3041e) (w 0x1e72350c73d0b2e 0x1d7a351c10d022e 0x322a353c73f0772 0x13c57e4909836e))) (q (q (w 0x25e608c896b80a2 0x267610e87cf0f8d 0x268620584010fad 0x190a572c0ff1609) (w 0xd4a256c4ad094e 0x1bd432846438412 0x39762848a1c960b 0x174c09189c712b9)) (q (w 0x30f62db8c3c92bb 0x19425abc21916ad 0xcba72fc2bb0586 0x8f621c8a75047a) (w 0x4fa730c5270965 0x92a731c06f022e 0x92e247805100b2 0x67c732c1130279)))))) (q (q (q (q (q (w 0x39a614b87d69ccf 0x1a8c3ce848b0af5 0x1f563ea87009cd7 0x39b60e3850f0da1) (w 0x32ba737c59b0e01 0x17842bb8e718a1e 0x15ec286824a9ce7 0x39d6356875e8497)) (q (w 0x2ffa73bc0590491 0x1cfc3af4e7987ca 0x39ee32683528e7f 0xdac39487251329) (w 0x7841df83349cfb 0x1fae3cd87ea9cff 0x3a061de81e50669 0x12c273ac3c51ce9))) (q (q (w 0x3a1633e8e838a92 0x1f4a39fc3b50e7d 0x8cc3324c3b9876 0x108c0e9828a9d0f) (w 0x5541b4836b083e 0xcde01483369d13 0x3a2e34f869d0e01 0x260a746c67d1b5d)) (q (w 0x1d0c6294e8f9046 0x3a4634484b098a7 0x78418881db1379 0x1d0c1c88778937b) (w 0x3a4e28286088e87 0x19d4369861f1b29 0x3a5e392836e9d2b 0x3a6644283eb1221)))) (q (q (q (w 0x2bd468584251159 0x2b8a74dc1550e4a 0x10243e94ae38772 0x100c3e94e9d87fe) (w 0x3a861cd87009d3f 0x264a751c6f90eb9 0xc4c3e24ea59d1a 0xebc72d8bbc9d4f)) (q (w 0x39da754c6b71436 0x1341244e7780a2 0x39de73b857b00aa 0x2ff2637c04118dd) (w 0xd9a755c725084a 0xcd2756c1d503a6 0x342757c1db0792 0x1b4c22240d1823e))) (q (q (w 0x187c3698e4a9d63 0x10943c24e4b8e42 0x84432b4eb38e4a 0x22ae455899e8caf) (w 0x247a75ac2990499 0x22ae0aa88cb1156 0x18ea75bc70b0c75 0x47c60d4eb98cea)) (q (w 0x243c7258904823f 0x1b140ff4c1b9206 0x3aee108848e8d8b 0x108275cc61f1d71) (w 0x554145442182aa 0x2960aa80a48517 0x2b02434c15510d1 0x5541ef4ac182aa))))) (q (q (q (q (w 0x2b660aa8ad887bf 0x2aba5a5c1551695 0x5545af4aaf82aa 0x228e0aa88a296bf) (w 0x292a51fc155147d 0x5545b74a4b82aa 0x2eb60aa8bac96df 0x2cba546c1551519)) (q (w 0x5545e44b2f82aa 0x660aa80189793 0x28ea598c1551661 0x55400f4a3b82aa) (w 0x8e0aa8022803f 0x2ae2550c1551541 0x5544104ab982aa 0xfb60aa83ec9043))) (q (q (w 0x2d72623c155188d 0x5546284b5d82aa 0x34460aa8d1098a3 0x2aa21ecc15507b1) (w 0x5546004aa982aa 0x22fe0aa88be9803 0x342a6e5c1551b95 0x5544644d0b82aa)) (q (w 0x36ce0aa8db29193 0x378a30dc1550c35 0x5545a84de382aa 0x38d60aa8e3496a3) (w 0x37da567c155159d 0x319c4cd415582aa 0x10945b58e4e9bef 0x22c25b5c31f0e4a)))) (q (q (q (w 0x100c3eb4ebd8032 0x318e3cb8c629d7f 0x64760c023108d 0x3b0e29e85311b66) (w 0x64011801f10ad 0x115436d8ad89d8b 0x11741f084209d8f 0x108422b4ec988b6)) (q (w 0x3b2417882fb15b2 0x3b2e1108ad89d93 0x3b36011801f1d79 0x114a767c6bb0c79) (w 0x31444ff4ed18612 0x64011883898a3 0xf946278c509da7 0x2eb41848be898a3))) (q (q (w 0x32a46df4be99422 0x3b5e37c832e9dab 0x3b0600c801f1d81 0x3b661d883bd0fad) (w 0x1d8276dc3c71101 0x7441a14edd9dae 0x1b243c34edf83aa 0x3b8e34a8d3e9dc3)) (q (w 0x3b96185869504c9 0x2cae0e98b2b06d5 0xa2a773c06d0281 0x984774c2f305fe) (w 0x44c6e64eeb8d2a 0x3bbe0ca813c9ddb 0x7d44194ef18226 0x3bce30e8dbe9067))))))) (q (q (q (q (q (q (w 0x50c304806b1cc1 0x147c29087809cc3 0x148c2fb4ef58942 0x278a77bcbfd15ea) (w 0x1b6c3774ef98d92 0x8c00f80249df7 0x2a644b94efd8032 0x1a543784eff9202)) (q (w 0x2eb422a4f018a92 0xef40f2832e9e07 0x1b4c17f86ea9e0b 0x7c7694f078cfe) (w 0x3c2620f828a9da7 0x87251ec31f1479 0x34d408f8f0b8576 0x3c3e0ec836c9e1b))) (q (q (w 0x3c02788c2291b09 0x3c4e18486951b1e 0x3c560e88ce711a9 0x28b278bc07d14d1) (w 0x3c225b6c3e516da 0x3bfc48c4f098846 0x3c6614c832e9dff 0x38ce3bb8e330871)) (q (w 0x3ada78dcc770871 0x3ade687868b0d6e 0x3c76717820704bd 0x263278fcc4708b1) (w 0x1a6c10482290ca2 0xbc45a54f218d3a 0x372a508ca1116be 0x351c4bf4f238856)))) (q (q (q (w 0x9741508a4a9e4b 0x1e6a793c72506ce 0x11e42594f29822e 0x3a242164f2b8a7a) (w 0x318a796c31f15b6 0x2b62797c2c30536 0x12240a34f3199e2 0xd9c1fd8788828f)) (q (w 0x3cd67848a489e67 0x27ca798c31f1e61 0x7c43ca49f38d06 0x3b960428ee48f2b) (w 0x4f279bc6d70cc1 0x3b1c3c34f398232 0x1a2c31e4ec78612 0x13542fd4f3b8d6e))) (q (q (w 0x1ddc36486609e7b 0x3d0637c87769e7f 0xd1c19081ed0515 0x12242be4f438682) (w 0x3d1e0278e0a9e8b 0x2a1a7a4c1bf1421 0x25527a5c6df0e42 0x2b027a6c5eb0be2)) (q (w 0x3d3e5a583e70db6 0x198a78dc40b1e35 0x17847a24f518d92 0x3d4e382863e9e8b) (w 0x1eca7aac1b90a59 0xebc60247b38cf2 0x33f667e86b2980b 0x3d227abc53f0de5))))) (q (q (q (q (w 0x1a3c3984f4986ee 0x7440e9825e8d1f 0x122c2448e228e63 0x3d6e10c8e169eb3) (w 0x7aa7a8c4871ea1 0x3d761988333077a 0x3afa7afc2e10879 0xf7c4f24ebf87fa)) (q (w 0x3cde79b828a9ec3 0x2aaa7b1c02b0669 0x3c2422a4aab87f6 0x3d961bb83090d7e) (w 0x3cea7b3c3df0ed5 0x77c4de4f3b83a2 0x3da61648a3a937b 0x3dae3b786a91229))) (q (q (w 0x18747b6c1e10c59 0x1e0c2918bfc9edf 0x6d45624bfd8e8a 0x27e60da89f89ee3) (w 0xcd27b9c54d0de5 0x2afc7274f75875e 0x3abc4a44f7786ce 0xdfc1bc88f69d5f)) (q (w 0xcd452688b49ef3 0x3dee346872e949b 0x10827bec6d50cc5 0xea447c4f7f8d7e) (w 0x3e0636a86f08753 0x1b1631d86c50c7d 0x1b4c6508f7f0dd5 0x7f431f4f7f9a22)))) (q (q (q (w 0x194332447f88fe 0x11dc6c1861a9f07 0x18f431d8747188e 0x239c33989729b07) (w 0x19cc6b288c09f0b 0x19ac0e881d71142 0xe3c3858d829acb 0x262a6c1c6b716f6)) (q (w 0x1b846444ceb99d6 0x3e1e37086609913 0x3e26481867311b5 0x3dfa7c5c1d91429) (w 0x10846444f7f8cfa 0x360a644cbad07d2 0x28847844d838d12 0x3e366c189729443))) (q (q (w 0x3c761bb82211e39 0x3df21c7c38f188d 0x1afc7834f7d8926 0xa2c5678f869e0f) (w 0x14cc7c04acf8e42 0x3e1e35e86f29f03 0x3e3e36986d51831 0x1dbc7c8c6bf0515)) (q (w 0x1dac385874914fe 0x1afc15086ea9f27 0x35ae36a8d6a9f2b 0xfcc7cbc6db1a15) (w 0x19bc66743f387be 0x1a94152863c999f 0x1adc381870516f6 0x8247a84f998d0e)))))) (q (q (q (q (q (w 0x1d2453f828a9ea3 0x1b846854f9b8e16 0x1d40d981429f3b 0x3e863cd8ed89f3f) (w 0x1a927d1c6c30ecd 0x502352c7670e16 0xa943204fa580de 0x3ea63708a329f4f)) (q (w 0x34b27d5c1db065d 0xdcc51e4d2d8be6 0x3df633e8f7c947b 0x36227d6c4ed192d) (w 0xdf46284d898cde 0x3cee0eb8f3a98a3 0x35aa53fc72914fd 0xa5466a4d6b8cfa))) (q (q (w 0x379e2a98de699ab 0x38d24ddc6711375 0x1c9c62a4e358e4a 0x135e23184d698ab) (w 0x2caa068c31901a1 0xdf47984b2b83aa 0x3b261be8ec89e63 0x2842554c1bf1551)) (q (w 0xddc5f44a1186ee 0x3d0e6278f4297d3 0x952522c1a71489 0xdf4763425588c6) (w 0x2dae1b88b6a9d8f 0x2b4a7acc4631eb1 0x247864ad3842e 0x3ebe3378f6e9e1b)))) (q (q (q (w 0x342563ccdb158d 0xfac7a740d18aaa 0x1dbc3a48f909e9f 0x3ec61ef8f918ed6) (w 0x3ece38f83790e65 0x4f2734c79b1cd1 0x77c1994fb58356 0x50403584b49f6f)) (q (w 0x3eee36488b69f73 0x17ac55080231d79 0x23aa75ec5f11543 0x3ef645788e90cda) (w 0x3efe2738a4b1941 0x3f0647a86711329 0x292c35f8f950ed1 0x3e563a28ca10da6))) (q (q (w 0x3c1e6508f071495 0x73678381d70399 0x3c1e4c5866d1329 0x3f0e481866d1209) (w 0x1dea504ca0912e9 0x1c4c364836f07f6 0x121c08386650cc6 0x17443948a9b0af2)) (q (w 0x2a34617828a9537 0x230433688c4985f 0x23643698b849f8b 0x1daa5c2c1d303ae) (w 0xc945674fc78e16 0x292c6c28fc98e26 0x374c3044fcb8452 0x3f362828c909ba7))))) (q (q (q (q (w 0x29327e7c3b119a9 0xc541994a4d83c2 0x2b1e2ff8ac69fa3 0x127e9c10d0279) (w 0x3f56740833503ce 0x255210fc04f043d 0x10c2b74fd78aba 0x11ec53886c51fb3)) (q (w 0x201a362c61f0cee 0x3ec2d5480788ea 0x23dc7d988f88b57 0x2d7e0dd8b5e9fb7) (w 0x39927eec6d70de1 0x3f6457f4fdf8342 0x113c7ee4aff890a 0x284c33e8f93175a))) (q (q (w 0x30927eec7290a92 0x1d443b8fe18382 0x25ec47881130272 0xbd451d4fe39272) (w 0x152c43b42f588b2 0x64c4bd8619033a 0x35ac35e84e28a97 0x3f1c394867d1f26)) (q (w 0x28ee3b587470ede 0x2c963a28b2513a1 0xdaa7c9c3b10f89 0x18227f2c1d503a6) (w 0x143c26b4fe79c06 0xe440158e689fd3 0x3fae5928a4a9cd3 0x154c4d8850f1c79)))) (q (q (q (w 0x37fc2bc857d0602 0x22d271ec5d119e6 0x30944324fed8ce6 0x3f7c0c98e67125e) (w 0x44c09f80751cca 0x15ec28684d69fdf 0x3fc637f8315138e 0x237a7f9ce6711f1)) (q (w 0x29c27f7cfef1cce 0x15a27fac61f0cee 0x2c1c6a78ff7820a 0x25ca7fcc7470aba) (w 0xccc0ec81e11fea 0x191409f80731fe2 0x239c48081131cc6 0x1b144374fdf9fbe))) (q (q (w 0x3fc419981e1184a 0x44c09f807500e6 0x2182362ce630c8a 0x44c09f8075184a) (w 0x14426b46c58d8a 0x26c41fd82f49cc7 0x217c440857907d6 0x4f40ce81950bca)) (q (w 0x22847bf88f50226 0x64c73242f58d8a 0x3fbc7ef82f50d8b 0x115c7b4845c85eb) (w 0x38bc154820690bf 0xb241454f6984be 0x1d1c50089549fbf 0x1a0c3974fef8e1a))))))))) (q (q (q (q (q (q (q (q (w 0xe0c4f946838e36 0x198c4df82808e37 0x26c43ba83fb0d92 0x1ca42e88a9b0dee) (w 0x3d845928f9c8503 0x1b24143857c93e7 0x27cc49e8de10bca 0x22b40898eed110e)) (q (w 0xbd41148e6711f2 0x3d8634282f49537 0x3e761d983c30fad 0x1254dcf611535) (w 0x2fa27b0c33503ca 0x2a6c1bb8b2b0d8a 0xbd617a85710e52 0x2802362c02d0c5d))) (q (q (w 0x24424efc6bd13be 0x2cca54dc2f51cce 0x44c09e8193184a 0xccc1618e689667) (w 0x15544d880510662 0x15e42be89c70602 0x221469889270ba2 0x1c09e813f035a)) (q (w 0x2ccc48c8113123e 0xbd617a88f71536 0x2a6e114867f0501 0x3612599c3130661) (w 0x1b241fd86690e26 0x15f418089b1090e 0x305a734c7290af2 0x4644e186c9050e)))) (q (q (q (w 0x98a143c1190c86 0x3164104806b0d0a 0xc4450a81d906a2 0xd241c38ff30232) (w 0x382a321c2f50e5a 0x3a2c3e749c38aaa 0x87470587c70aaa 0xac4bc82970722)) (q (w 0xd4462c8a6d0576 0x1c1888a15139e 0xc0210ec1190692 0x2acc6958f519ea2) (w 0x157c6cb81049fe3 0x11ec69b856f0e1a 0x3fee07d88b09fe7 0x243a7fecd7505e9))) (q (q (w 0x8744528ffd1efe 0xbd4322823b0c86 0x2854177821c8c87 0x2cc2177c1190622) (w 0x23e46ba890f1912 0x229403a88611cce 0x4f40c982ef11b6 0x1cb4321838918b2)) (q (w 0xbd408c83490c8a 0x190e07d895885df 0x359a341c6831271 0x105c4e14b318232) (w 0x1c6e28d2b0af2 0x1a0a4e1c1190692 0xa3c21f46839cce 0x1a0a644c3bd066a))))) (q (q (q (q (w 0x4647f8468385de 0x152c09e4ff18ba2 0x152e08c85fd0e36 0x25ec08c81a10279) (w 0xbbc341871b0a96 0x10644e7454b85ea 0x1c6e7bf89a50d07 0xe144fa88fd1271)) (q (w 0x152c17782f50692 0xbbc468871a8a97 0xbd655a854b05ea 0xbbc17a8ab51215) (w 0xbd602c857c85df 0x22122a5c12506a2 0x74c11482251f62 0x1c2c39c8f3e8e37))) (q (q (w 0x171c4f749f58e06 0x3ff638885689e7f 0x223c33f8fb114fe 0x13827ffc919117a) (w 0x1c2c387873912a6 0x3cf2270c7390f6a 0x2c3444347b589a2 0x15a42ae85fa92a7)) (q (w 0x1dc479ec9ef1efa 0x3c4073871b0ae2 0x3c40738fff05de 0x6f430a4fff85de) (w 0x7c01184688c2b 0x1206242848109c6 0x39a4242c22f1f61 0x44c5868911115a)))) (q (q (q (w 0xe3479f89532003 0x24ba4a9c2ef01e2 0x3ffc4a99003961a 0x3ffe114828092a7) (w 0x1c6c35b82f31ed1 0x22141c388c91f62 0x19fc7ff867f1152 0x1c6e4a982ef01e2)) (q (w 0xb8c3e28f291c79 0x33cc51d83af087e 0x22044438add1112 0x23262e88cdb110a) (w 0x2322242c1d30909 0x1c6c1c685d12002 0xbbc07580f301e2 0x1bc26b471b92a6))) (q (q (w 0x15f4180850f0282 0x44c2f28e689193 0x37224a9c22906ee 0x6fc42f4e3d87d6) (w 0x246474c83891e53 0x3722800c8a9110a 0x254e21889531d32 0x38f4447887f1fb9)) (q (w 0xbbc07380f10e36 0x3c407389532002 0x254e38d843105de 0x28ec140822f1759) (w 0x38f4442887f0cfa 0xbbc07880e712a6 0x2d642bc471b8e36 0x28ee2a8857892a7)))))) (q (q (q (q (q (w 0x29dc5acc1171f49 0x38f658688f89b93 0x2a6c4804e998e36 0x3f7254dc8a51fba) (w 0x44c4644fa5914a 0x236c07480ef035a 0x232632285d31536 0xfac3b5848509c1)) (q (w 0x24042e988c91106 0x1c6c47b8e991f4a 0x4646ea448585de 0x1c6e33e828689c3) (w 0x270a464c3eb1e51 0xbd608c8d2b05ea 0x121655a8d750909 0x10fc21d84010f89))) (q (q (w 0x1af42f58efc9387 0x1c844e88d6f0696 0x2a6e44e888f0e8a 0x34c448c80e1125d) (w 0x27ce45e897f13e6 0x238c7d882311e79 0x138c471423191b2 0xd2c35e85eb003e)) (q (w 0x1d1439089d11ade 0x15c454d89f30462 0x121417780f101ce 0x27464bc8e0a8463) (w 0x15e42bd85cf1cc5 0x1442828cee93e7 0x37a40a086091bfe 0x44c0d089b31bce)))) (q (q (q (w 0x15c44cf895f1a8e 0xe345958dca9537 0x32840e684250856 0x15c43948a9b0e8a) (w 0xbbc07984850ea6 0x28e44884dd58462 0x221469881a10ed6 0x1d1465083fb139e)) (q (w 0x12143a98dd51536 0x8c417780f301e2 0x13542fb4231956a 0x39c4664dd589a2) (w 0x121448788a505de 0x28e447c42ef8462 0x1d144528f7f0ed6 0xfec17789010342))) (q (q (w 0x1214118890f1942 0x12162a9857885df 0x15543ff48cd8bb6 0x105c1058a748fff) (w 0x1dec5b285769cc7 0x49462649b19362 0x2d961d7892a824b 0x1aa40f08b231cb1)) (q (w 0x2c8e687876712e6 0x293449580e717d5 0x3136073856e97d7 0x7844958b1d0669) (w 0x1e4e3ec8792963b 0x3962434cf0910d1 0xe846c64e998622 0xe8635b847b0d12))))) (q (q (q (q (w 0x325a794c0f51789 0x159a79ec335062a 0x3c479c4fa58aba 0x40060898d549fbb) (w 0x4016188821116d1 0x982803cafb14d9 0xc4460650098d2a 0x4f40738952a017)) (q (w 0xebc01e49538342 0x174c0898952807b 0x403633e8b8492a7 0xd9a807c1131aa5) (w 0x2922808c7070e2a 0x2141324ac99592 0x3ce2809c221038a 0x4648055015835a))) (q (q (w 0x154437d8b76a02f 0xc241be845496ef 0x406e1fd8dc4a033 0x3dc280ec6890dd1) (w 0x7b419f501f8232 0x1e4052502186fa 0x9ec13f842ea047 0xfa42108154a04b)) (q (w 0x409e2ae871682ab 0x40a60ea81d709c6 0x323c1fa839f0e2d 0x3bdc2ae89e9164a) (w 0x1dac7b387451942 0xfd63a28af50db6 0x15b2347c3830d1d 0x6400f846d020a)))) (q (q (q (w 0x1b0c24084e30046 0x40ae0788e2c9ecf 0x355a412c71f1049 0x1d1c240502d81e2) (w 0x284a75bcd0f1d6e 0x1c34591502f889a 0x11c448a4b2397d6 0x1c34354856d2063)) (q (w 0x40ce1d7876b0ede 0x2c8e52680e71646 0x1c3437e836d0ecd 0x40cc0f08beb1cb2) (w 0x24621b6ca4d01ce 0x1c342b34beb9526 0x23247768880a067 0x19cc1b650359142))) (q (q (w 0x40dc7768890a06f 0xdb4460503987d6 0x273c48d436d9aca 0x11541fd8f09206e) (w 0x1dac35f8749188e 0xdb61b690390ede 0x3f8a7bac0f11ee9 0x3c47ba885f0326)) (q (w 0x261c46481e11132 0x10c481a836d11a2 0x1adc34486a486db 0x188c45e8f8d07d2) (w 0x15b40738ea88d4b 0x1904477856c90bf 0x1c9452583f48c83 0x2fac754c8bd11df))))))) (q (q (q (q (q (q (w 0x24040f08571164a 0x3dd62f589ee97d7 0x9ca81ac5eb1add 0x28dc44781ab0232) (w 0x139c36d8d0b1232 0x38ec4ba4273917a 0x171c28f82cd1672 0x15744e08af51c3e)) (q (w 0x32dc13987070e22 0x1b6c685891907ba 0x279445e84e7151a 0x9ce47389f1125e) (w 0x6541eec0e71cc9 0x3e3266cccd91673 0x3e3631188bd07ca 0x2bba81bcd7511b9))) (q (q (w 0x40ee2b490398326 0x3e5c617503d9426 0x3254392834b2052 0x15e27cbccb70e8a) (w 0x40a62a881131e7e 0x2fa81fc0e71ccd 0xbe403d80a38146 0x3e465d68f90a083)) (q (w 0x410e19883111231 0x1c346cb8eed111d 0x410a822c9010ad2 0x279436d83af1d36) (w 0x22f47c8827b0862 0x3c240ca8ac8a087 0x9ec341891906ee 0x410c4bf88bd1f22)))) (q (q (q (w 0x35d448c4ac99202 0xfac6c98f65208f 0x410c4bf8ac9111e 0x22f4480904501ce) (w 0x14ec811888a9593 0x1af407e81031c3e 0x1dbc5b68747038a 0xf941be8a2d16e6)) (q (w 0x3e4413d8ac9146e 0x2402564c309117a 0x24bc754891901c2 0xe944e040e1964a) (w 0x4f407385690aa2 0x6ac68589190232 0x28dc617888f0db6 0x22f42b88b2501c2))) (q (q (w 0x32414540e1925e 0x1c2c3a487951dd2 0x35ea064c68b0d6e 0xc247804795884e) (w 0xc2434a8f1c96db 0x1a543984b7384f6 0x35ee18483770e63 0x2c22064c0c91d6d)) (q (w 0x1b8c3ca4ea98422 0x2cb41fd8ee08dc7 0x4123cac119182e 0x2f747eb4eb781a6) (w 0x14f43074ee19a6e 0x3d961b88e789dd3 0x1d143b583af17d5 0x12047b38a0497d7))))) (q (q (q (q (w 0x3d9e271846c940b 0x2b943868fa3003e 0x120450285670b56 0x1ff61bb87fc940b) (w 0x5027a5c5f11e95 0x32546174fa38232 0x1e542e3857c9faf 0x3cf472c47958232)) (q (w 0x13bc3548a03075e 0x78444b8d890c5a 0x9cc4804a038c3a 0x34ee1fd8d3aa047) (w 0x3892821c1ad1125 0x16e43054e259f3a 0x412616e843ca08b 0x3daa712ce250806))) (q (q (w 0x2d927b5cdff192e 0x39dc0638f6b192e 0x29340738b770af2 0x2d960f086731bfe) (w 0x29825bbc6a9199d 0x25d2530c4190246 0x22f47bf90231406 0x280e7c2897311ce)) (q (w 0x25cc7c28b2311cd 0x33648234b2392a6 0x2c8c4808a37111e 0x254c4978a0312fe) (w 0x15c479183f49407 0x1c943a288a10862 0x2d92591c8f511ba 0x23f459185d3034e)))) (q (q (q (w 0x3bda5b2ca030656 0x292c6478cd9a04e 0x139c392831f1f7e 0x23d446e8b230e8a) (w 0x23da591c5711142 0x332a477c8a511de 0x247c48e8c910c3a 0x1c9418f8cd89def)) (q (w 0x16cc77b4cd98e8a 0x32846478cd9110a 0x181c6ff83fb05d2 0x174c691843b087e) (w 0x19cc2b884fd034e 0x1dac1d788ef146e 0x1d142188571164a 0x33660d38d8691df))) (q (q (w 0x227473380ef1535 0x1d4c477890f146e 0x280c5b2895d1646 0x38445178b1891df) (w 0x28741e18cec945f 0x34ba54dce031922 0x1d0458c4b2380e6 0x28bc4774b659bf6)) (q (w 0x1c9448d48ef9406 0x10c42b883f512ba 0xefc21d83fb1182 0xfd6501832b11de) (w 0x1dac1f988fd1235 0x23bc46083f51122 0x246a1faca030e8a 0x3f5c36d8d0b12ba)))))) (q (q (q (q (q (w 0xfd448184e71182 0xfd650188ef034e 0x307c21f82e91921 0x37fc7018b65077e) (w 0x260c3a986070c12 0x17440d388e9128e 0x37fc60f8a9a89cf 0xac42e88cf30c12)) (q (w 0x251c46089831fae 0x240c0d38a371122 0x23bc1fa898b09ce 0x9cc5f543f59406) (w 0xfd44b988e70862 0x2c3450142739406 0x9ce1fa827312fe 0x41221fac67d1f01))) (q (q (w 0x66444744e78816 0xf9423d86408333 0x286c385870d07d2 0x280e35b88ef9a1e) (w 0x188c3a988ef13d5 0x11ec42f48ef8d6e 0x407242fcd0f0e1a 0x28dc56e86090a4e)) (q (w 0x1b2442f8a0311f2 0x1adc68787390eea 0x23be13988ef0ba2 0x11ec5de833d0ad9) (w 0x27a435b890f067b 0x27ae50d8d0f0e1a 0x10fc16d8e050ddd 0x1adc3ba86c9036e)))) (q (q (q (w 0x286c1d78d0f0e72 0x23bc42f89eb0ba2 0x3e3435248ef84e6 0x9ca352c8ef04e6) (w 0xbe414549eb93d2 0x217e42f8272945f 0x1c3442f833d1201 0x23bc13986b71a1e)) (q (w 0x2dec39c8b18867b 0x24bc4f5897f067a 0x9ce13988ef0d4a 0x229219ed0330ed5) (w 0x84471446a5989e 0x20de41b85c290bf 0x78472c8f3d1255 0x1a8e03986a291df))) (q (q (w 0x2c0a4f5c0731815 0x336c4cf4a9b80e6 0x181c7aa860296cb 0x2fae2e88fe6977b) (w 0xf0e1e182e3087d 0x159a605c6c90dd9 0xb0c3674c4f88ce 0x15c12a46cf8eea)) (q (w 0xcba697c5770af2 0xb747ce4d879d4e 0x121c2ba8fb89bf7 0x380e20d877a8aeb) (w 0x38164cf8ca11319 0x3a9e07980eb0f39 0x376a77bc52b2089 0x79c3624ddb820e))))) (q (q (q (q (w 0x288480c46c59606 0xdc3154f2387ca 0x27464e881408c57 0x3cf669586470af9) (w 0x3d56499866d1261 0x11b254ac55f1529 0x3d8c0a14f6b8032 0x171c51d903c9ec7)) (q (w 0x9cc51dc11313de 0x19067d3864084e7 0x17e25d805f0961 0x254c1398ac9125d) (w 0x3844bf42739476 0x28ec58689530862 0x122c2be40e184e6 0x15546614273822e))) (q (q (w 0x3cec0648d0e92a7 0x28ee4d5891c8193 0x44c564c1950281 0x107e20f8aec9987) (w 0x3ed471282b714ed 0xecc21d4aed8356 0x2a9e2f28aa68767 0x327a79dc4e70fa5)) (q (w 0x327e11483730e52 0x3e0647a840711b9 0x267c4c6826f12d1 0x9be33988ed123e) (w 0xa2a7c2c5ef0b11 0x1d3453f865f0a32 0x3444222870b0e96 0x2252222c4250da6)))) (q (q (q (w 0x34041e389071872 0x1a64702899b18c2 0x146649a89690d3e 0x340448381fb1599) (w 0x392c4f483551336 0x232c525869f0d32 0xfec0d3843b075e 0x35bc3858c2286ab)) (q (w 0x308e4cf85ef131a 0x34444538ad908a9 0x2634465842506e2 0xd1a453c91f133e) (w 0x8a40f983731e4e 0xd540c24e05863e 0x23b461189770a32 0x26345d28a3d126a))) (q (q (w 0x260a51ec969133e 0x25dc28c83551eda 0x1a7434c89351846 0xd564b4899f131a) (w 0x14664c181e10c01 0x232c1aa84450cea 0x25a44cf898d0e56 0x1dfc3314355923e)) (q (w 0x19ec4cf4c5598aa 0x2e4e0818b928cf7 0xc7c09381291062 0x3c9e2f78ca29c97) (w 0x267c4c680111305 0x19fc222401192d2 0x25a44cf872b1196 0x266a7b6c98d123e)))))))) (q (q (q (q (q (q (q (w 0x3db449a8d01039a 0x1a7c34c835511da 0x7364c6891f133e 0x263433d826f132d) (w 0x3814476426f8022 0x39c4bb806b030a 0x67c09e8c230282 0x41c09381291062)) (q (w 0x241c4538a3d126a 0x44311826f039a 0x267c4b4891f1196 0x19c43274011931a) (w 0x9be6808934839b 0x23b471782ff1495 0x824121866b06ce 0x232c0a086590c9e))) (q (q (w 0xd6c121c69d0d36 0x24d40cf81070f0a 0x20c42c48487168e 0x17bc715872b01c6) (w 0x67c1214355973e 0x1a546f242438e1e 0x22fc32e82fb0106 0xd6e2128b750f0e)) (q (w 0x1c3c1ad82431269 0x121c08388cb06aa 0x1cac07188310b12 0x156c5cf85ef1c56) (w 0x8240e44243923e 0xd5634d831f06d6 0x278c790848714a1 0x241c43e81e111da)))) (q (q (q (w 0x1a6c34c866d06aa 0x5644c143558e56 0x22521aac35506b7 0x241a32ccdcd15ca) (w 0x20c408386591c96 0x23b232cc1270252 0x20c418f8185118e 0x19764b481270252)) (q (w 0x208c4f18051192d 0x241c09e80eb0282 0x19644c1866d0cba 0x25dc1aa81070342) (w 0x247c34d84c30486 0x90e008899f12d2 0x25a41218a1f132d 0x6401188308487))) (q (q (w 0x1a3428c4355803e 0x23b44838bc10cd6 0x23b228cc37b06ea 0x34040f0893506ee) (w 0x208c2388653120e 0x1a7c34c866d10fa 0x37dc2dd889506b6 0x90c28c89971336)) (q (w 0xd6e008891f12d2 0x1e4440e80f30fd1 0x1a7c7b889f9018e 0x253c34e84cd04ee) (w 0x3aac455838c899b 0x133429686090b8e 0x1f34413821b0476 0x123440788151022))))) (q (q (q (q (w 0x1324327865100b2 0x1a7434d84c304ea 0x25a44cf851906b6 0x13361218011123e) (w 0x133433689e91305 0x267c28c899706b6 0x90c008891f12d2 0x121c7c2435b8342)) (q (w 0x23b438686710c9e 0xde41bb8b47132e 0x1336395869d0d36 0xdcc4cb81cd11d9) (w 0x146634e869b06ea 0x194e48f8f2712ed 0x121c28c8d01120d 0x133449a869f0d32))) (q (q (w 0x14662ad8588899b 0x247c2f7872b099a 0x1334610899a899b 0x25dc2f7865306ae) (w 0x25a448f824306b6 0x241a008c011133e 0x19c4328424384de 0x4f2137c69d0d36)) (q (w 0x20c20c3c183030e 0x328c09481271b36 0xd521abc91f12d2 0x103464543559b82) (w 0x17a41aa435b833e 0xd564b483570bda 0x25dc3b885d916c9 0x12a2008c01106aa)))) (q (q (q (w 0x1a411a43558416 0x54a1abc6610cbe 0x38449641538512 0x424087879c8953) (w 0x2922266cb03099e 0x75c38b465386ee 0x674432465983aa 0x840a9465d833e)) (q (w 0x19ee034836e82a7 0x2d678480b50515 0x1dba3e6c5e913dd 0x81a3f4c6bf07d2) (w 0x18d6132825d0c6a 0x1dac5d68d0f16e5 0x4b240ec747145a 0x2cdc193863500fa))) (q (q (w 0x2eb41108a4906ce 0x1d9c1f48443089e 0x4e231aca2d0ed6 0x21a64348823820e) (w 0x34dc453cc8f1ff1 0x21a44f785a51157 0x21ac47280f100ea 0x64c51688ff111a)) (q (w 0xfa43e686350382 0x22aa1f4c7470ed6 0x28b41f482ef0aba 0x34dc1b643e98e8e) (w 0x28b42fe80e11216 0x11c4671896486db 0x259c33885671a6e 0x1aa41b6896d11ca)))))) (q (q (q (q (q (w 0x1c1c394881d0ece 0x1f343a38fb307d2 0xfa62f58eb286db 0x234431ac0e11171) (w 0xdb63e68fb306da 0x1d1c1b6844d0ed5 0xdb63a38d971426 0x20767ed80e11215)) (q (w 0x21a60708fb311a1 0x22ae7918b731f21 0xf943b786390679 0x147c71b463999ce) (w 0x13447708ff30a62 0x3ecc1b68639140a 0x22ac7f148bf81c2 0x22641a4881d01e2))) (q (q (w 0x17f421888bf037e 0x3844348a130326 0x28844ff481d9f66 0x20741b88f6507ca) (w 0x39e240ec869117e 0x8da31cc3710c72 0x3a241b5827b13f6 0x6c3958563024e)) (q (w 0x3c45264869864e 0x22fe4b6888d0ce6 0x23944b28fb31192 0x18e440e886911fe) (w 0x2886248858890d3 0x28f62ad8d9b1fed 0x23fc47288bf12c9 0x21a47d988c9147a)))) (q (q (q (w 0x138a434c639103a 0xfac0df8c151afe 0x8445c8d33147a 0x30045a08468917f) (w 0x34cc6cd8dc11512 0x2932464c36d0ab6 0x19cc47f856901ce 0x157c4b2837912da)) (q (w 0x1c3423e8ff694a3 0x234c817876b067a 0x21a446488e514a2 0xdb440e8639117e) (w 0x1464715816c90d3 0x156c6cd8a050bda 0x38dc7f9416d8e56 0x146e5ee851f0a36))) (q (q (w 0x1dbc385870d0c81 0x12040b486c30ece 0x22fc434816d0a36 0x5b640e836d0c72) (w 0x22e445540c98192 0x326064881d02da 0x12063a98f151e45 0x17b42218c150045)) (q (w 0xc9c0938e2b06d2 0x22fc7a48be9147a 0x3243958d330902 0x5b41bb881d06da) (w 0x5b60358a688193 0xddc2218a491759 0x146e582877686db 0x11b231cc5ed1441))))) (q (q (q (q (w 0x18e46568e2b1926 0x17b439585310922 0x1b0e03a8d788c83 0x23944b6867312c9) (w 0x20763818c088ecf 0x162c2c785a50bf1 0x1b7c24e8d948b4b 0x4a409384688dbf)) (q (w 0x504014813c90d3 0x8642458b088053 0x14c66487d29157 0x11ec3448574917f) (w 0x153418280c29193 0x28f61e58faa9443 0x26cc6918dff1f99 0x133a528c5d31bce))) (q (q (w 0x14432a4b098b62 0x72e0e58141009e 0x392170c2e11921 0x3962b18327024e) (w 0x385a2b1ccbb0879 0xa40a08317009e 0x30742b1834f06a6 0x2dce33f86f296cb)) (q (w 0x3026073901518b5 0x384260ac3bf1c21 0xc946234c238782 0x32b6727845b1947) (w 0x339e1be8ad91e85 0x1992687c18511c9 0x1c9c24b81d303ae 0x17cc7664d799172)))) (q (q (q (w 0x38447f4df78bea 0xf4634383d09c0b 0x7746678295048d 0x392e20387768d0f) (w 0x19663a2855b0cb1 0x196273cc67d1af1 0x17d427146598e46 0x1d145bd4eab8be6)) (q (w 0x75c0e88e1296f7 0x229462d83449c27 0x1944668864e9d67 0xe0e1c189f699a3) (w 0x1a941a1810107ed 0xa240e881d504fa 0xf1c75943f7914a 0x740ea83af0782))) (q (q (w 0xfec05046a583a2 0x3b86027813e9d67 0x3c562dd8c5b0ad9 0x38a790c5ed01c5) (w 0x1bdc2bd4f238bd2 0x5042ac81429e4f 0xdcc113825c8ab3 0xb9475a875e9e93)) (q (w 0x1945ba4eb5879e 0x3d9618f8371174a 0x10da7b6c0eb0f21 0x3e1630e8e5f199a) (w 0x1c08f89cf1861 0xa3c65c411f8692 0x10ec1cd8bd1048a 0xc0078f85087e))))))) (q (q (q (q (q (q (w 0x1b445cd439b8c3a 0x21443de81e9047e 0x1fdc3ec87970e76 0x32aa001c3970006) (w 0x18b20f4c61d1cbe 0x7a43fb80030eae 0x167c1cd83971bde 0x3ac06587011d16)) (q (w 0xe30e8141027a 0x332a1cbca791cb1 0x243a1cdc61d0cde 0x56a2cfc9a50f5e) (w 0x186e30d8f8f0a66 0x1d5e25d854d10f5 0x14723fbc06b00ea 0x2f4613d829f0552))) (q (q (w 0x262a655c7071b31 0x15ac6c684711176 0x1cbc47a87071c3a 0x1a444f381d90676) (w 0x167e4d2890f0b3e 0x15bc0c680470409 0x1a3423d8c4e9973 0x313e65c8043040a)) (q (w 0x32e607883cd0669 0x366607883bf1cb5 0x313a70ec0471fb1 0x14d2627c9a50656) (w 0xf0454945358376 0x1cba7c6c9271cb7 0x3ac7054f8f8d26 0x11c021856a9f3b)))) (q (q (q (w 0x9645e04fa78ab6 0x2f5c4e74259943e 0x25c43498ded124e 0x54103425984b2) (w 0x1d243a382a90d1e 0x365c1f58d930e06 0xcac4d28259127a 0x1a5c7c64015989e)) (q (w 0x269c1c1893d03b2 0x5662789a5002a 0x22746cc83831279 0x26942cf8c4f002a) (w 0x3a24192828a802b 0x39843f8813c84b3 0x49c62e459f835a 0x1d267c18c868d1f))) (q (q (w 0x15c40c28e1d0409 0x127459d47f191ea 0x2cf460c4a1f8e4e 0x1fc44bf8a1f1b82) (w 0x11c445d47f18ab6 0x7644c5855b0ace 0x1fc63f8899511ea 0x1fc245dc047163d)) (q (w 0x3c1c5c147f182b2 0x7644fd8b3b932a 0x2f5e238898b0ab6 0x262a627c6c71dc5) (w 0x5645eb4b3b9676 0x65467d4bd7802a 0x3e2c4878101113a 0x2f5c0838869124e))))) (q (q (q (q (w 0x23640238a3101ce 0x3176626814297af 0x12c42a4897f036a 0x9ec52c815a990f) (w 0x56c64e820682b7 0x213464384970956 0xec042807d10f6 0x56e34a855b00d6)) (q (w 0x213464e8bd1040d 0x12dc24b84991c3a 0x2f5c2ad869502b6 0x10fa0adc1590fe2) (w 0x2732255c29b052a 0x89c42647f187f6 0x3cc41b38bd1944e 0x5025ebc31f11b2))) (q (q (w 0x2f5c1b1819502da 0x23640f681f31e12 0x2e9c44e8371020e 0x3bc40738d1c82db) (w 0x22741b8831f166e 0x56c4b8816d174e 0x1945cc836682db 0x3bc407385ad109a)) (q (w 0x5b40fd81fd1e12 0x22741b8831f11b2 0x5b60ad8971174e 0x21325ccc61f12c1) (w 0x3c240338f1101ba 0x23640f883771396 0x34c06d817881bb 0x16c03080bc82f3)))) (q (q (q (w 0x21ec0dd8179109a 0x7fc361829f054e 0x3bb444e80dd11ea 0x341a0bcc90f020e) (w 0xa7c15380bd0a6a 0xddc56840bd84f6 0x21ec05e8f0903fe 0x64c0358b37033a)) (q (w 0x41c46c813d027e 0x269c4878cb9113a 0x2f60ec897101c2 0x14d61bb8f091da1) (w 0x21ec61e8f591365 0x64c0df81bb12fe 0x7fc0bc89950a6a 0x22744cf88d9040e))) (q (q (w 0x76407089a71972 0x206a0bcc90f1bce 0x26cc55e86090a0a 0x21ec0368d47187a) (w 0x6fc0dd814112fe 0x379c4af899f0326 0x5e4153817d12e2 0x269c65c889d020e)) (q (w 0x39c0ec897101c2 0x243c05e80f301d6 0x122c7d640bd966e 0x3c444ca8b3b1dba) (w 0xc3c19a81f706ee 0x5e60ec832f062a 0x14d676e88430ebd 0x5e447a8e770f3a)))))) (q (q (q (q (w 0xc544e3857b0a1a 0x257c19786f90dfe 0x25c407089a703b2 0x3c241d7890f020e) (w 0x540b680bd054a 0x5e60ad802711b2 0x29fc18a8e6b1329 0x2d2c2bd850d0a6a)) (q (w 0x1be437f89c71be6 0x19ac65c832f113a 0x9c023804302f2 0x269c0ec895f11b2) (w 0x243c083897101c2 0x56c0b680bd075e 0x143429a4047802a 0x271c079857b1cd6))) (q (q (w 0xcd437c86ff062a 0x3744ca8179865e 0xa94023820703fe 0x5b448780bd075e) (w 0x269c0ec895f020e 0x540ad897101c2 0x18246b68190808f 0x351c1fd887b0226)) (q (w 0x284422a8b5f0326 0x2aa44bf830912e2 0x32e444e837711b2 0x25c407089a7121e) (w 0x3cd45a540bd83b2 0x23641bb80bd054a 0x269c4878cb9113a 0x2f60ec897101c2)))) (q (q (q (w 0x2654124813502f1 0xdbc05a866b0412 0x15b435487070c76 0x1be40738df30ebe) (w 0x3c241008dbd061e 0xa941eb832f066a 0x22744af88d9075e 0x3844d3890f1972)) (q (w 0x1b0a05ac8f503b2 0x6ec43d80dd8226 0x7fc021817c82db 0x5b40be417998de) (w 0x3844d38cb9113a 0x6740a1420183b2 0x25fa1ebc8f500ea 0x4fc6a3806b1742))) (q (q (w 0xf5c43d8113138e 0xa7c10080e70666 0x31bc05a816d02f2 0x32e444e80bd11ea) (w 0x3844d381d9121e 0x2b6c65540b592e2 0x65409e80e71e5a 0x22741b8831f0226)) (w 0x2f605a8971174e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,141574580498314734954767695205386514776083),(2,2150098844208105591415719610859524),(3,1491011),(5,2679109),(8,7181353014),(10,139649050722424),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,2147663877),(23,127556637491281),(30,103913848496181),(34,7342691439533838475398),(35,9371815284788922867838),(41,563000535318634528),(47,127557309071495),(59,19948751844240868136501252),(70,1148544913472413864),(72,7674638256169058181253),(74,62871706577752443885592712),(77,127558718456006),(79,563007134804353069),(80,4362584124),(81,62870636662084321626095751),(82,4422080338314117699579800034803847),(83,562985691509088288),(90,5152261936001761545915746730623097),(94,5152261936001761491872551202177145),(100,139103321989303),(103,563017030409265229),(104,391843405895991315),(106,8523358256),(110,5838807057),(111,1044958821762605192),(112,16979533911),(113,1108007568553951367),(114,968374535534575763),(124,846777897163399315),(143,26296424220596698611761156),(146,391843407506776071),(151,4362567735),(152,127558718603469),(163,17614360247763850483992877236247306267),(164,123708347285640),(165,1144052852139499615),(167,8080475631340185878675),(169,10940022939),(170,9408979023550479835298),(171,8560253110688288637014),(172,1876183),(173,139652406485118),(180,981902380337037398),(181,9076653869361651925031),(183,35738289143837),(185,1108007568822427798),(194,1026920227353051177),(195,6375858196),(198,1876116),(204,1008892084880941089),(205,85771571437601),(227,544992186539229222),(228,544996034964398118),(229,36573843430036157654892551),(230,4464607518428148318249),(231,7932928714643804070023),(244,3837386693622905561120),(245,10773348923201055662084),(255,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(269,10846928735012546469894),(270,3763527634444456624148),(271,10847144912193109417993),(280,1139537711398051893),(282,819750800968704134),(283,1035923583082487942),(284,1035927981531652230),(286,19647332235249081842548777),(289,7084360440965059412075),(293,6612323053149729590709282486427670),(298,32040297760945562395926534),(300,609124836788429574634028155030),(309,8523358268),(311,544994385696464934),(312,12684615745),(313,56631157776391),(316,1806001728584532012),(320,70126220757660545743331415),(323,8560329651539981877303),(325,102266259734690),(329,468429889805295621),(347,30239321489415),(352,30239925592079),(367,9408839382824302059682),(368,2150158271677774314969489882882095),(371,17614096561584327188230061121174118446),(375,139103724535895),(378,38387158331941710465400836),(384,572017632124526614),(387,463904850171043881),(398,572025876515348512),(404,129757943210148),(411,468396903785209861),(414,16980148412),(421,1148557009711014095),(422,56629010030633),(426,2150098843603716459575852614696964),(427,609138438975003871658447847592),(429,69827377504309),(434,855785096552431766),(438,626455997522892336470261244054),(449,16711688361),(455,9335083931727190958242),(457,33539064520742),(458,35737349513248),(459,4612140932571314167849),(461,3800484196078147936288),(464,16980418708),(466,122601385639958),(468,1139547607807819828),(469,1044962121103302852),(473,292768064599228445),(477,68725651234845),(481,292758717542432797),(488,75264081897717705106325636),(489,7121289990349184696495),(492,9334921797192467628192),(494,9999933472),(495,1139514621251829917),(500,9408965501208470495415),(502,6789217068525882196125),(505,9408978992213727133853),(506,15503843504),(507,1135012671562997812),(527,9224241334949502181530),(528,1148524020670759074),(534,628947895979257966596365402260),(546,77078097843478995083387042),(559,80273342496835),(563,70126147096801536703266948),(564,887298196832829572),(565,896305396087570564),(566,950348591616016516),(567,124804368744580),(569,178125984538628),(575,1044961022799421573),(576,1139516820879220905),(578,51683154124822),(582,1468220762757849094),(583,1468229558850871302),(592,1035945575865442438),(596,1139528366354800704),(597,59927746158624),(598,1062975419496824969),(607,122604070346814),(610,127558449922184),(611,3691249684),(613,869298644079460476),(614,2150158270771006118239077849554952),(615,15053020595190753755202),(617,923326993851793540),(619,3763487110841554223108),(620,932334193106534532),(622,69827377856604),(623,986377388634980484),(624,572010484829003831),(625,119860593524899),(627,571992889958408224),(634,139101979811997),(638,6510272579),(650,38387453479846891496267846),(651,15369691284),(652,135254830145734),(653,4685968447862754230310),(654,9372008966515296960686),(677,423386197420032007),(683,1148544912331382946),(684,20856405592774857612918790),(689,2398355982998862823446),(690,846777347407683732),(698,70125372265940914912419872),(709,122060220711062),(712,123709488226454),(718,549493036985049138),(719,7932991772179975872532),(720,53332622835729),(721,14094540948),(722,76775866352537745550262422),(725,1286291),(726,15369142419),(735,262472305979671133941301526556),(746,572024229798355023),(767,572024229395554336),(768,58830852235300),(778,123709957578897),(781,574474001738198451162887528574),(784,15503909014),(786,571992890830938160),(789,3984965149814423855109),(794,139102583545977),(796,1108009217821393103),(800,8560302678328783331490),(801,9150292207624044707960),(809,7121298996998146695318),(811,4058752127206894788649),(812,140204712845475),(814,12886081569),(817,1071984270166769830),(819,8523422683936004055175),(829,74356280566225577106915463),(832,1108003719927357575),(833,69824827285557),(835,3837386693621563334694),(839,9371914363979785339006),(843,16711606441),(848,68726725271643),(849,15089828501748629823497),(850,89618586804285),(851,68726724976693),(856,1639378441399468076),(857,1639370194458083372),(858,1639378441399271468),(865,2751643665),(866,3837377684773577949189),(867,1135037413527748780),(871,110621398517228527652814911),(872,1648386740299874350),(879,9408884439714182652111),(881,1148541613930717359),(882,1144045712428351662),(909,1040401338749927479),(920,101166882300067),(927,68726725025851),(929,69825297096763),(932,609136625549358428175966994583),(936,1144052860663316666),(938,37782953708079925550268453),(939,9371990932319269535760),(940,140201759989950),(947,9150611998933997396054),(958,1076430138117963838),(963,140203706269886),(964,69827377684542),(966,1751936540138848260),(967,8523276326),(968,1769950938648330244),(969,33551602663459632861003820),(970,9408307908583805730871),(971,1751958533056086060),(972,7932969250889076744342),(973,1823994134176776196),(974,1842008532686258180),(975,7748447747163028619411),(976,262460819745340580137078677510),(977,563007134804615245),(979,108312969494662),(980,9408947493957323702462),(981,563017030140698653),(982,74961592138865116760277112),(983,16711590057),(984,68723839295520),(985,69823915520293541906776200),(986,139652943757517),(987,3318037),(989,3318043),(991,3219749),(992,3252517),(994,14905446628855839596585),(996,3252519),(998,15101288663),(999,1769972931565568044),(1000,14646976032994075500562),(1001,1783483730447679532),(1002,990388907281733631615105925138),(1003,1819512527466643500),(1004,1842030525603495980),(1007,9297974246605583335548),(1008,14429642784),(1010,15503966423),(1011,14352044320389790793794),(1012,16980123821),(1013,163425616602537183589726994436),(1014,14499618272979467206722),(1015,14794766178158820032578),(1016,105007051874326),(1017,571992890025566240),(1018,7932955736241568268438),(1019,9371990932318597750793),(1021,101167217836179),(1022,9408708775686329204905),(1023,51682885427219),(1025,9999482888),(1026,3252549),(1027,981897981686448192),(1028,3318085),(1030,3187015),(1032,3252551),(1033,3318087),(1035,14942340130748496445506),(1036,262470492332655769768214151186),(1037,14610298737421724516418),(1038,138003139313814),(1039,4362256404),(1040,9408947485158948569250),(1041,83015275544584),(1042,136905774383158),(1044,3318097),(1046,3318109),(1047,1040432680737775752),(1048,80273342496875),(1049,1031427681043259561),(1050,1044943978355630216),(1051,307041169708493860410606764060),(1052,756685010740740136),(1054,1026900988382969956),(1056,864771401797632064),(1059,1134987379439861884),(1062,1143994578694602878),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1069,77078282130749907755303060),(1070,657604719426961424),(1071,4058752127205888040982),(1075,1794196),(1076,7932987261437885997188),(1082,262463237744594295481530769412),(1086,544994935452770340),(1093,1008886589873487968),(1099,4464575992130506661895),(1103,9408974512256620175567),(1105,869295345544478880),(1107,626472017302837933823441141916),(1109,56630687752199),(1111,1035953266741813289),(1112,810728206269186100),(1114,3984965149811403989012),(1115,495452590638030889),(1117,118208574161029),(1119,119688268305298858082418720),(1121,828761849185239188),(1123,828761849185247365),(1124,8449545586714109075488),(1126,69825095983126),(1127,9150242661430939549736),(1129,15101075613),(1131,1108003719121903763),(1137,10872848518),(1143,31435797894589808457883654),(1150,47833118335029),(1156,563003284097843253),(1161,1648386740299874343),(1162,3984965149812410720297),(1168,144296838723706290810587421937615167987716),(1173,3837377668281373466665),(1179,609136019684333933426464112808),(1184,1134992872366907445),(1186,1121523861839069224),(1188,2150098844208105591415721020260358),(1190,15369773192),(1192,752158319288533062),(1193,6308945939),(1194,1117012568181407864),(1196,1116972980930379896),(1198,53332152950839),(1200,8560329705973257527462),(1205,391843405627465735),(1212,47832446869511),(1218,17614360195764928077464284904494039061),(1223,722988418740655753939327975428),(1228,819750800968704151),(1230,262474118076930293647676858374),(1232,14905541226988472623148),(1236,69827377520690),(1237,35738154885149),(1238,69827377741886),(1239,69827377741879),(1240,609136323133165828765366542398),(1241,6510272582),(1242,140202162667727),(1243,69827377766455),(1244,563003286044123168),(1245,4464575966839121977352),(1246,21103644531929143198848045331077283846),(1247,1071984270166614182),(1248,140203706269907),(1249,122106193731489567527477280),(1250,69825297047574),(1251,51682885394454),(1252,2056340),(1253,1040457421293019305),(1254,34088551882774),(1255,47832917008437),(1256,138849662396972275202629149296810870849540),(1257,1148539965200285846),(1258,69827377725500),(1259,6936791021115222950025),(1260,47834259308599),(1261,14094073989),(1262,14094344325),(1263,2072781),(1264,45634095063069),(1265,495453140528439366),(1266,17114833084),(1267,2039992),(1268,17114833125),(1269,22542136090629),(1270,13540387581146570522690),(1271,1843422),(1272,140204712665269),(1273,252569087675446006927650267140),(1274,9261310487120478986302),(1275,16711614633),(1276,53329065574417),(1277,127008023134358),(1278,454893802491289620),(1279,869299194305118377),(1280,1720525),(1281,139103590424744),(1282,1139536614437535924),(1283,572024229194113079),(1284,8486529217774857560160),(1285,100617462030469),(1286,1112492474403037332),(1287,1679508),(1289,1843360),(1290,30240126828564),(1291,136905774579798),(1292,136904768422071),(1293,16980418748),(1294,262470492037476332793191841836),(1295,1040455223410835663),(1296,779210706197250184),(1297,69823350833181),(1298,3837377660034230853670),(1299,103366442524819),(1300,968383332164452484),(1301,9076626847213796114495),(1302,139104999710901),(1303,837766849014022289),(1304,1761428),(1305,8781695141208258961583),(1306,1071984270032773325),(1307,16980025501),(1308,103908211408928),(1309,8486321985118030757917),(1310,562979093835259945),(1311,105015844151461),(1312,16980222140),(1313,13758603411),(1314,572010484829126721),(1315,8781695141206178586793),(1316,7010591510958125162646),(1317,1148522920622260386),(1318,9334520931187173957652),(1319,69825498669118),(1320,32040113279987428610015248),(1321,1139532766213980314),(1322,17114800312),(1323,1040432680804884615),(1324,1144045712428294318),(1325,1071984268623323333),(1326,1126021967331434643),(1327,16980566204),(1328,69825297309751),(1329,7932928714643804045462),(1330,468429892825489444),(1331,8560158546095726968968),(1332,869295894495019144),(1333,572025878662783005),(1334,32989040254996),(1335,38387232159441056772317225),(1336,127558718603428),(1337,15570935944),(1338,34088551882790),(1339,1823994134915096582),(1340,68725651243059),(1341,105007051849766),(1342,274854729019115366590001463342),(1343,1044962122311065775),(1344,572008834085085206),(1345,69823350833184),(1346,69825498456112),(1347,1148557009711120606),(1348,118211594346631),(1349,3911173669917072728105),(1350,1139514621721690274),(1351,130300517498940),(1352,119688342092277903713206338),(1353,32989040255012),(1354,1482899),(1355,554002134774620196),(1356,1031424932129874068),(1357,29139809861637),(1358,468429891080462377),(1359,9224480046622017282231),(1360,77077323039681759478710324),(1361,571992890495377446),(1362,950360688592978068),(1363,69827176357943),(1364,8301904129064732737693),(1365,869291495843684413),(1366,130857454665901),(1367,9298230997419579539660),(1368,1148555905367113890),(1369,572010484829044791),(1370,2040039),(1371,846763051944345621),(1372,9408947493955041632418),(1373,114905475416096),(1374,1787965337157812228),(1375,869298094524981415),(1376,9298230997419579277484),(1377,130857454403665),(1378,22542136033297),(1379,314473645979557527896218501152),(1380,1946337288),(1381,563017029805252677),(1382,846777897297813668),(1383,631419546256495266526410383522),(1385,468430989786751023),(1386,9408947493956987347007),(1387,4612172464368527114300),(1388,869298644079460514),(1389,828761849185280148),(1390,105563586043937),(1391,69825297104947),(1392,53332622934045),(1393,68723436593188),(1394,15369216133),(1395,127008962699430),(1396,963849490866184201),(1397,869294795519344656),(1398,32038969482769617891074070),(1399,9999482902),(1400,16980254925),(1401,4362526758),(1402,1148557009711120574),(1403,9187442420738211446838),(1404,30240126844950),(1405,1720341),(1406,391851654179504150),(1407,127558718603397),(1408,1121531562716225717),(1409,29139205685253),(1410,554003234286264358),(1411,1126035161940942995),(1412,1010196854899879905402200621122),(1413,67623992074260),(1414,8523538497),(1415,1144020420103487504),(1416,35737819324454),(1417,69826370846779),(1418,135254830145686),(1419,1108009767241474203),(1420,69827176357953),(1421,623979815286658158755778363540),(1422,468429890610700329),(1423,14430011540),(1424,68723839205405),(1425,3837377666631099293701),(1426,17114833069),(1427,130857454641328),(1428,1148554258850832504),(1429,1108003168426844323),(1430,4058752127208035762198),(1431,58337681387915715420618897),(1432,572004985794388021),(1433,32989308690452),(1434,1013418780964036744),(1435,14362534021),(1436,9999933469),(1437,76775276074692851381338148),(1438,127008694296791),(1439,4464575992129231691817),(1440,118210789040275),(1441,9150553435095270719608),(1442,1144037465621381325),(1443,9408965501208202059959),(1444,572025878461554743),(1445,869298643609600157),(1446,9076667383459068944534),(1447,8412562077158187901096),(1448,68009198625294443101831325),(1449,9076694401758298259591),(1450,314470321470415540720478142508),(1451,468430991934283783),(1452,47831507533831),(1453,69827377684535),(1454,9408708773487171616928),(1455,58337460022480482499534993),(1456,15101173920),(1457,123709488226464),(1458,262463238002880242658658484246),(1459,1144052852139483223),(1460,3691397158),(1461,77077507372001861825790112),(1462,130856984780969),(1463,7121289990349184581792),(1464,8523251547150365376687),(1465,1062976519612530857),(1466,9408708773487305965734),(1467,1067409743313969188),(1468,178128199131140),(1469,140204712960188),(1470,846777897163456533),(1471,130857253478576),(1472,1067447680156934276),(1473,468430992873914404),(1474,127558852305022),(1475,1013430327111630998),(1476,1148553160010948758),(1477,178128199131145),(1478,8523224525002509566087),(1479,869295895300382880),(1480,5172633476381584306014609172873350),(1481,1031425481885761669),(1482,9076874545743393079471),(1483,21103644601263457654040081686669410348),(1484,8560329707622524969126),(1485,495453140528439334),(1486,8523251547150365401238),(1487,1148541614467727510),(1489,218258158952452),(1490,1148524020133961878),(1491,106115154485405),(1492,69825901027369),(1493,127008693616775),(1494,1139516821281816738),(1495,1135011022027219100),(1496,1148553160883159219),(1497,69827377872958),(1498,69827377684545),(1499,9297978754048064987190),(1500,9408947485158747242658),(1501,9408947485154249990166),(1502,101553347939368098071150657),(1503,32039854985043497856811012),(1504,16712007895),(1505,68725987065885),(1506,454892702778163205),(1507,468430988847120391),(1508,77075810226508334890238102),(1509,69823350931488),(1510,123708347064456),(1511,69823350874141),(1512,5152197560399635616514336124600446),(1513,1148547662855143593),(1514,14942340133497879494722),(1516,68723839320093),(1517,810733703222796349),(1518,15101313231),(1519,17114603727),(1520,1148544910586355878),(1521,1108013067185807526),(1522,68723839262749),(1523,1139538263033618577),(1524,9334921796641772290208),(1525,572010484829118496),(1526,76473265890680174606803006),(1527,12012994615),(1528,7047444454062500708488),(1529,846777897163571333),(1530,2150185509078721687470102641188901),(1531,4612172464368527310884),(1532,743151119899574340),(1533,2150190453584401461496005454520324),(1534,1148557009710866622),(1535,9335079425378516115624),(1536,8043748802220791185540),(1537,314473646126982841905908645904),(1538,7121271971551084273725),(1539,38387453542906633537437732),(1540,6678392464701125222455),(1541,1062977069368344687),(1542,463901001544704022),(1543,53332488708128),(1544,269902968788186869195566759980),(1545,8523595831),(1546,572010483352510493),(1547,47833453936695),(1548,1144034165945630846),(1549,6641575533349660557364),(1550,4161200147),(1551,572010485097168925),(1552,1148557008100319422),(1553,572025878662881333),(1554,15100805265),(1555,869298094457921700),(1556,77078171589914098054824056),(1557,463904850170945558),(1558,1044962121573073032),(1559,1139510223205400738),(1560,19949194611137382822494212),(1561,127008023117960),(1562,572025878662881309),(1563,14094344349),(1564,14429888669),(1565,262474118076966323544475885574),(1566,563003284902903825),(1567,3837386691973973729321),(1568,563003286044024861),(1569,99515802632259),(1570,5839044627),(1571,106115355779234),(1572,69822679752751),(1573,1108007568553951255),(1574,1605653),(1575,76170739364441327718989993),(1576,1148557006153883817),(1577,8523595835),(1578,631419546256445733528854118550),(1579,76775201828339497806086180),(1580,47832446959624),(1581,99515802632220),(1582,13153599496),(1583,4161200178),(1584,16912310332),(1585,262462633392378466706752110620),(1586,6510329948),(1587,8389484636),(1588,869298094524858513),(1589,1459208065340743689),(1590,802217790291433685800964136996),(1592,68725651243067),(1593,9408965508355497582782),(1594,562985691710226461),(1595,69827176046639),(1596,69825296998447),(1597,8523224517305122979973),(1598,896315842521899142),(1599,14429888645),(1600,8523620407),(1601,37480722203628425615786028),(1602,1044949476517675141),(1604,292763115857379348),(1605,562985691710398496),(1606,32038895664264827462058000),(1607,15436906723),(1608,32039854998555396720312336),(1609,127557309087877),(1610,16980025517),(1611,342311506240749574),(1612,869298094457921684),(1613,1761301),(1614,115461875736723),(1615,1040435979809628329),(1616,140204712976574),(1617,869295345410384034),(1618,2040054),(1619,2040023),(1620,468430992672219143),(1622,40878426302497288905804129493987901600),(1623,69827377872990),(1624,262462330902642123870004674578),(1625,136905708019893),(1626,342311506978865158),(1627,17114833101),(1628,68723033800733),(1629,30239858483222),(1630,9298127387684947132540),(1631,17114800360),(1632,463906499438460975),(1633,5838708744),(1634,114362498031749),(1635,963884133066260566),(1636,68725651284027),(1637,3837386691975785865248),(1638,468430992873758767),(1639,486445391383175204),(1640,98531513050719486512644174),(1641,224305472905220),(1642,4575283464424686755886),(1643,869298644079050780),(1644,53332488675393),(1645,8523702366),(1646,17614360195764928077450771906454241284),(1647,468430992873545735),(1648,1148545463832150192),(1649,486445941273698372),(1650,468430992672694351),(1651,7121258459653295325332),(1652,8560118005452541853745),(1653,9371972902526926135401),(1654,35738154803217),(1655,20605184100368234123130393486312914948),(1656,74356059178275094828277929),(1657,69825297129531),(1658,140203236507838),(1659,3691249672),(1660,140202431144134),(1661,14428667926),(1662,32947139744644019507281964),(1663,9408911438763300356128),(1664,563017030878896181),(1665,119859250946199),(1666,108313439436965),(1668,1035950524204638342),(1669,9408979019151762096290),(1670,122601385640006),(1671,8412679167448890220630),(1672,1148544911525945506),(1673,4612235513113438953532),(1674,1044961021591658672),(1675,69827377766429),(1676,945865335302799494),(1677,2576175541549621358745259415650348),(1678,68915560935102388437680260),(1679,14698446996),(1680,1044961022799421613),(1681,53332153073729),(1682,135254360244374),(1683,94569275629716),(1684,815243901531111464),(1685,423386197419933718),(1686,1148538315932745878),(1687,262474119405294048980687765580),(1688,140204712665245),(1689,1761476),(1690,47832447107091),(1691,1876178),(1692,51682885427238),(1693,140195182403647),(1694,1035925232349929606),(1695,129757943177392),(1696,563003285842878496),(1697,15101255887),(1698,15101313184),(1699,139652338819167),(1700,5839020087),(1701,869294245227577508),(1702,9224480049372071608498),(1703,1720453),(1704,53332488618013),(1705,29139205857302),(1706,53329870954518),(1707,53330676203540),(1708,1843233),(1709,140202632265903),(1710,53332488675357),(1711,1031430430090764457),(1712,1286277),(1713,571992890495352854),(1714,1139503075641204841),(1715,571992890495377430),(1716,562985691106394148),(1717,135255434215631),(1719,140204511650014),(1720,69825498636355),(1721,562985691240636445),(1722,8523538487),(1723,292768063391268881),(1724,127558852304982),(1725,106115154387107),(1726,140202833731774),(1727,15101190304),(1728,140203303493808),(1729,1139536612759666850),(1730,8523251547150365376678),(1731,1000287590675154024491852832804),(1732,463926291520200745),(1733,544991084745760809),(1734,15369650324),(1735,8818588628804915822788),(1736,68723033915421),(1737,139104060186781),(1738,9408911461862038323398),(1739,139104999710877),(1741,1761413),(1742,572013783363805225),(1743,1108003719927685270),(1744,5839020054),(1745,1076417492459208774),(1746,68723168157725),(1747,2089209),(1748,9224412492627606724791),(1749,4161200181),(1750,8523276341),(1751,1148545463832068262),(1752,1652879341253935148),(1753,123709689569415),(1754,1071984268623028369),(1755,10773132750418941878293),(1756,4685936901221664596009),(1757,4686035998007800373303),(1759,727940178971584252433408524294),(1760,1761485),(1761,423386197889835030),(1762,51682885484599),(1763,127557241962632),(1764,122406949266710146943524885),(1765,1139548157497426082),(1766,3557007382),(1767,563000534513369133),(1768,391858251249369095),(1769,98531217871284160153518086),(1770,123160269340877),(1771,572025879535558743),(1772,69826371084375),(1773,83021651435585),(1774,16711688373),(1775,16711606453),(1776,8523726935),(1777,77078319204407881946759340),(1778,70124486732196270763475077),(1779,745559),(1780,6510313559),(1781,9076653871010986516646),(1783,468429893160902701),(1784,2576128491667288936085707345477676),(1786,4362256392),(1787,9408843898519966613556),(1788,5839003656),(1789,122105418783588687242666013),(1790,572010485164728385),(1791,53332622811168),(1792,6510329936),(1793,69826371108911),(1794,1139528365549494324),(1795,53330676514864),(1796,6198813155830516449320),(1797,252559716987521837668862312452),(1798,8486529194685113376822),(1799,53330676531260),(1800,69825498456124),(1801,1876131),(1802,117660965437526),(1803,262463237744553761983627837444),(1804,1652857348336697348),(1805,8412679160296561352741),(1806,1351813),(1807,1008926177124515936),(1808,139104194724045),(1809,262470492037476332790507159556),(1810,122105418783585388170838045),(1811,7121298999746992775313),(1812,4058752127205888016406),(1813,122060220588179),(1814,454892702778335252),(1815,8560118009301034123397),(1816,119687567288493311217205314),(1817,906210496653136089734894305340),(1818,77078245444448234050519202),(1819,13960265861),(1820,8523538514),(1821,463922444504588329),(1822,864790093025173556),(1823,15089914069593136472110),(1824,35738289045521),(1825,3800484172986658979881),(1826,342311508388257798),(1827,4362584112),(1828,1463728156904374316),(1829,572024230267854903),(1830,11878801470),(1831,609136019573626447386241253544),(1832,16712007863),(1833,4685972946511357853718),(1834,69827377856572),(1835,21104030009139818081447655068085469228),(1836,454896551270432809),(1837,562985691240636452),(1838,2251609936497483573855380341899308),(1839,468430992672546863),(1841,571987392802971689),(1842,5838733332),(1843,5839003668),(1844,571983915489803958286568579094),(1846,906210194384828244073138995238),(1847,441403896880578610),(1848,572025878461669447),(1849,572025877991931983),(1850,563017030409134125),(1851,3837314625581896466439),(1852,15503482966),(1853,4095641094161963606038),(1854,55617340012335922936791142),(1855,3726535066004918345748),(1856,454899300049461268),(1857,127558449938628),(1858,127008694124740),(1859,74357498236005667501957255),(1860,74356059178275094828253334),(1861,7181320242),(1862,140203236311206),(1863,125351507066948),(1864,125908041646276),(1865,436900846203625504),(1866,140203236565190),(1867,9408695262138332397718),(1868,454896551404675113),(1869,9408979019151762096192),(1870,1783483730917580844),(1871,119687567144360529008975916),(1872,441397847687389234),(1873,68726725247027),(1874,9408974493560760926310),(1875,1842008535035191302),(1876,463918595073040425),(1877,1148540514956050595),(1878,1107989974287311011),(1879,2150098844208105591414070947512326),(1880,140204511649982),(1881,12818325564),(1882,309521885895968766771362668552),(1883,810733704968315012),(1884,129757876101316),(1885,98530332310453589293457414),(1886,9408852910117267865652),(1887,14905446628856175190060),(1888,1135026966690889852),(1889,1135030815786934396),(1890,1035947774888738918),(1891,77077212224100530763669666),(1892,9408708771837098868896),(1893,58337644489923968843964578),(1894,981897982156111924),(1895,1044961022799356068),(1897,981897982156013608),(1898,727940178971584252433408524311),(1899,67623992074276),(1900,14905446628856040955950),(1901,6198808639032118452264),(1902,563000534983155748),(1903,101167217795220),(1904,21441953300487),(1905,129757473013929),(1906,101166412513425),(1907,17593662578695),(1908,15101313229),(1909,6862949995027451101320),(1910,5838905373),(1911,1946337300),(1912,5838708756),(1913,727940178971597763232290635782),(1914,77078245480481431196590214),(1915,436891497200328721),(1916,1076417492459233350),(1917,1148547661311639727),(1918,981897982155915292),(1919,67706081564503874487107636),(1920,130856984641705),(1921,76471679389622843269824674),(1922,454899300049502253),(1923,9371981942711529709673),(1924,869299743725289634),(1925,10847144917140509089798),(1926,10847144930335655264275),(1927,1067443828376248418),(1928,8523251547150365376681),(1929,69521536626559029465325737),(1930,63475837468670134038831197),(1931,869295894495019143),(1932,490925348289396781),(1933,572024227247915055),(1934,4706083587042524787242653369860265),(1935,7121298999747663904928),(1936,9076811512392852299911),(1937,9076811514592211124359),(1938,1144037465016746079),(1939,67625804152854),(1940,454892702778236933),(1941,1013422629388877957),(1942,76775866172376166591283348),(1943,2251617368972795316747496375877660),(1944,74356059200793093166407842),(1945,609122116668419431171762397271),(1947,609136625549358421578226122914),(1948,47832447057940),(1949,980486898419796451687397662752),(1950,3874280177923510427670),(1951,1843295),(1952,69826370846771),(1953,6936804533563708219540),(1954,572013783364001814),(1955,252559716987521837668862337028),(1956,55315034761450421757214855),(1957,1148557008704381135),(1958,9408956494009484279928),(1959,631419546145666184945985667229),(1960,574473998380395573308752715798),(1961,1112516666678870180),(1962,8486529200182671515712),(1963,129757943013552),(1964,262474421489161483201370275844),(1965,17614360195764928077432756408097587204),(1966,722987208486467894123423760388),(1967,292768063793922065),(1968,2150185501824502583400235148558340),(1969,270245116848013317),(1970,1148524020133961863),(1971,65894242622850078675615876),(1972,586853704731351957705168593062),(1973,65894242622850079749456006),(1974,14499438108649581494276),(1975,3984965150914136940585),(1976,53329065590801),(1977,129757942775953),(1978,17114603739),(1979,4990042273254063605149242020479144),(1980,1121502422502916148),(1981,16712122597),(1982,15503843494),(1983,1148557008704118946),(1984,9371765736939972976680),(1986,31435871794158843229233184),(1987,1139538263033880752),(1988,8412526037911579992116),(1991,16712122537),(1992,139101174349986),(1993,122105418783588687511167017),(1994,9408979015856448528546),(1995,1148557008301383861),(1996,9335174033409303806120),(1997,626473529050426283464194359458),(1998,2068969203677620443952951140073476),(1999,35736879530001),(2000,2150098845719558045365482201071620),(2001,47832447057928),(2002,1794244),(2003,14429757573),(2004,9408884439714383716527),(2006,418872699906048006),(2007,486445391383273513),(2008,139099899183261),(2009,16711688375),(2010,35736074240020),(2011,238718270792957957),(2013,1076416942568824873),(2014,1035953269896061033),(2016,9371981909726180876393),(2017,8486529193585601749044),(2018,1035953269560516713),(2019,16980402364),(2020,631419546256301607894142754978),(2021,631419546256306113692793381026),(2023,307042075775556673538286297134),(2024,29139474219027),(2025,47830903455763),(2026,2150185501824687082370019671310342),(2027,139100369043618),(2030,391843407708028957),(2031,860289795288826018),(2032,15101075601),(2034,1107986675685154966),(2036,4095636590559383044100),(2037,1148557006019682466),(2038,4464598510126361813012),(2039,1139548711078707320),(2040,8560329651540653170743),(2042,15504023716),(2043,945854888264482948),(2044,76473634906643484990931100),(2045,6641535013599545688116),(2046,1859732),(2047,70126220757662195010773079),(2048,53332152852509),(2049,1008911878170869847),(2050,56628540252201),(2051,115452747898933),(2052,792726454291169416),(2053,463901001746030614),(2054,15503483006),(2055,47832312840221),(2056,950363987329343654),(2057,4706073680802127392052589865738396),(2058,436896996301971476),(2059,463918594066391081),(2060,869299194305093801),(2061,105009669398583),(2063,436896996302069777),(2064,7121289988699581685929),(2066,139650796011693),(2068,15101222999),(2069,454892702778335261),(2070,436884901539848214),(2072,7268503610982702424105),(2074,1148555359436939483),(2075,819747499681701928),(2076,10805747734),(2077,14094180374),(2079,9999933505),(2080,936844939492425863),(2081,1035913683048079393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29241b28ad917a1 0x2f40f681f31e12 0x236402380b506e2 0x3d0a023c15b002a) (w 0x93c11184532072 0x3c944a940b586fa 0x46405a8f16817b 0x11c493815b12e2)) (q (w 0x7cc1be8a27109a 0x404778889c816b 0xd3c187834101ce 0x25c405a83fb0232) (w 0xdf4023892702b6 0x5b63358ac0816b 0x133c37c8a651a25 0x3a4028879d069e))) (q (q (w 0x305c2f185dd01de 0x5b46e18ef10282 0x267c1fd82d5032a 0x262c08c89a712be) (w 0x13bc64b40ef875e 0x265459d887d02db 0x3a40358979105e 0x4640ec813d0282)) (q (w 0x540ad89711316 0x5e40c9845a82f3 0xf8c44e80ef06fa 0x2d446c8ad905e2) (w 0x11c49381f503da 0x540ad897101c2 0x157c64e40b583b2 0x68415d89d081df)))) (q (q (q (w 0x285407589cf06a2 0xf3444e88d312fe 0x8ec188811912be 0xee466e80e1134e) (w 0xaec07580f30796 0x273c1a88a151526 0x3844d3895f133e 0x243c0ec83110232)) (q (w 0x60e0c1857c82f3 0x56c4b880b502f1 0x2d600a8047124e 0x3ac07983b906a9) (w 0xd4450a8a93147a 0x267c48781798622 0x3844d381d912be 0x1d92100c8f50232))) (q (q (w 0x50462c816102c6 0x269c469889d0fee 0x12d20b0c11901c2 0x16b20b1c49b00f6) (w 0x15340b1884d1812 0x5844bf8f7110f6 0x187c23d863b0d52 0x19ac7e08ceb03fa)) (q (w 0x93e10088f50232 0x1b4214fc47b01dd 0x38a465d80731c32 0x122469a82470492) (w 0xf5e08c8ea90422 0x25fa0b1c54d02c5 0x58c43d81611ee2 0xf5c4ca8eb90d52))))) (q (q (q (q (w 0x11ec14f884d0092 0x7644af81fd0d12 0x25fa0b0c9710232 0x58c43d8f711d0a) (w 0x95225ac49b0cfa 0x15e42bd85358a1a 0x1bec35585950adb 0x11d431786330c36)) (q (w 0x12410184b508e2 0x23d40ec899f0026 0x16b633e86451316 0x1aac2ca81250ad9) (w 0x18cc30d86fd0df6 0x11c468284750c5e 0x15b633e864503b2 0x7e60fc80ef1099))) (q (q (w 0x1d5c7b884c512fd 0x15b40fc82030076 0x269c4cf867d0b5a 0x5844c5811901c2) (w 0x23d44b88201049e 0x265444b83d683f3 0x257c0b0898b03f2 0x93c10088f503b2)) (q (w 0x18bc4c5416192e2 0x1bec2b58d8d08e2 0x2d40b041f98aa2 0x540ad8047124e) (w 0x2d653b8e24808f 0x11c0b0c95d1279 0x262a127c15b12e2 0x2654742847b0ada)))) (q (q (q (w 0x7644af899f07ae 0x8ec08c80e1134e 0x7e42bd8e77090e 0x464073824f12fe) (w 0x540ad897103b2 0x464023893d103e 0x21320fcc15b12e2 0x7f423d84b5053e)) (q (w 0x4640fc8fc119d6 0x56c4b8823b0402 0x7d462b41f9802a 0x2a4c3af890f0dea) (w 0x374429a41fd83b2 0x1bdc2cd8f270af2 0x189c3b2875f09da 0x1d7c37a86308403))) (q (q (w 0x6ac78680f687af 0x44bc814118b2 0x1f3c3db87c71e16 0x100c1fe83511d7e) (w 0xf5a07bc119069e 0x3dc1e286ad0402 0x8063368e5b0232 0x287475f81a10ac5)) (q (w 0xf141e388170b7e 0x1d7c31886a109da 0x262c4af899f1d46 0x76472d890f03ea) (w 0x1bf437c81f911ea 0x1bfc2bd850d062e 0x3844d38119138e 0x11c49e815b12e2)))))) (q (q (q (q (q (w 0x68455d43d7802a 0x9445e6897f16e6 0x227408089d70682 0x269c1d7875b078e) (w 0x4bc354890f127a 0x1bfc2bd848707ae 0x267c7838201061e 0x243c0fa898b0232)) (q (w 0x269c023893d1cb6 0x540ad897101c2 0x8060fc88f503b2 0x13146c782530dd9) (w 0x15243228b3b08e2 0x1aa435680f70d2a 0x243c0fa898b133e 0x269c023893d1cb6))) (q (q (w 0x540ad897101c2 0x25fc0fc88f503b2 0xf1407b4251849e 0x267c12881fd10fa) (w 0x396c48781f51316 0x3844d38047127a 0x76400a815b12e2 0x3de10081f911ea)) (q (w 0x11c424386951d05 0x1bf437f862f0af6 0x804127897f01ee 0x396c48781f51316) (w 0x76408c81f911ea 0x56c4b880e1134e 0x3de00a8047127a 0x21340fcc55f0ad5)))) (q (q (q (w 0x1314258807d18fa 0x7f634a88d90a92 0x10fc1f683c71139 0x80646c82db05e6) (w 0x1bcc2938d470c11 0x7f44bf81a10402 0x25c407089a70d2a 0x11c44878373127a)) (q (w 0x1bf4187862f03fb 0x3b9432e843a8403 0x3c1c64f822907f6 0x40fc2b283af0402) (w 0x764487837303e6 0x806311893d12e2 0x1f7408b8ee705d9 0xad43eb87cf0f36))) (q (q (w 0x67c127c43f0876 0xc54189833501e6 0x267c47a82010782 0x3844d381d912be) (w 0x23ba100c93d12e2 0x3922128c6730782 0xa4c23982bb0732 0x1e32129c2470872)) (q (w 0x11cc40087970636 0xd40cf81428637 0x257c4cf831b00e6 0x7640ad89711cee) (w 0xb7437f8047127a 0x1bf4317899f04a6 0x54023893d0ce6 0x2024635425383b2))))) (q (q (q (q (w 0xf5e21a87c50ab2 0x4344a9880d0495 0xc6c3f58801041a 0xf5c123829308e6) (w 0x94412983b5078e 0x804339862f1cee 0x257c4cf86ad0d56 0x25c407089a703b2)) (q (w 0x54023893d02b6 0x1bfc37e80f7124e 0x32c73342018d52 0xe6415d87d70f36) (w 0x93412380731c8e 0x7644af899f1cee 0x11ec75c424b8dfe 0x282128c23b1f82))) (q (q (w 0x20fc3cb83b50732 0x3844d3899f0d66 0x11c49e815b12e2 0x15ea050c201002a) (w 0x1a2408689530aea 0x10d43e8847b0a9a 0x33243b087d30782 0xb7443d80a109e2)) (q (w 0x269c4cf824b05d2 0x24f40ad897101c2 0x1bfc37c80f7008e 0x1aa4100898b04a2) (w 0x25344bf40a1802a 0x12ac12681b700d6 0x76412880a105c6 0x1aa400a8047127a)))) (q (q (q (w 0x271a050c2011316 0x1f5c3cd811717aa 0x12ac21f843b056a 0x3b7407984f1033e) (w 0xf0418a8313066a 0x28447a81f5121e 0x257c4cf82011316 0x25c407089a703b2)) (q (w 0x54023893d02b6 0x434065813c8143 0xb7421a87d30fa2 0x1ae468f8c188197) (w 0x187c128847b1ad6 0x92c7e08ceb0e52 0x4042b288f50196 0xed41e3890f113a))) (q (q (w 0x1d7c68083af078a 0x269c4cf86f90142 0x24f40ad897101c2 0x3dc4938015008e) (w 0x15940fd8d268143 0xebc1e3889d0202 0x7646b4890f124e 0x1e5a065c0e1134e)) (q (w 0x11cc72388010576 0xa4c53282470c66 0x1d74065898b19d6 0x23d41da83c5133e) (w 0xf1c44e81010aca 0x243c07b8927075e 0x269c0ec80a11ad2 0x25c4023893d01c2))))))) (q (q (q (q (q (q (w 0x18b2065c01502b6 0x1bd40c6898b19d6 0x227408085650196 0x3dc49383af078e) (w 0x7640508d69121e 0x11c49e80e1134e 0x32e00a815b12e2 0x32c100c19f087d)) (q (w 0x802065c047127a 0x80681f8565075e 0x28843cd81bd0179 0x1d415d887b0fae) (w 0x934123806b00de 0xa9c4c58ceb0526 0x25c44af899f03f6 0x33aa05ec1d911ea))) (q (q (w 0x349a123c8f504a2 0x2f2125c9270402 0x92c255843f076a 0x249c1008e47033e) (w 0x3844d38b21113a 0x2c8444e810112e2 0x35a448780f70196 0x3844d381d90142)) (q (w 0x56c4b88047127a 0x141c29640bd802a 0x5f2065c60b0c0e 0x1aac065897f037a) (w 0x4040fd82a71316 0x20a40808d2710f6 0x159447a82e90f8a 0xebc1da875b086a)))) (q (q (q (w 0x40407b8927133e 0x7640508d69121e 0x11c49e80e1134e 0x2f400a815b12e2) (w 0x1aac6f382548403 0x2324286898b0006 0x30c44a985550af6 0x1bc0398113027a)) (q (w 0x91c43d854d1bf2 0x257c4cf823b05d2 0x2f40ec80a11ad2 0x25c407089a70d52) (w 0x11c49e801502b6 0x7f459d400382ba 0x23d40fa81f3193e 0xc7c21d83fb0006))) (q (q (w 0x7640508d69121e 0x11c49e80e1134e 0x249c00a815b12e2 0x67c10086a901ee) (w 0x1842001c047127a 0x25fc2e381fd837a 0x30c452889530a9a 0x67c733806f00e6)) (q (w 0x23d4174887b1bf2 0x2846b4895f133e 0x24f407089a703b2 0x540ad8971008e) (w 0x20ba100c15d017a 0x21f46fc899500d6 0x7d41b9898b07da 0xc7c46c80030402))))) (q (q (q (q (w 0x7640508d69121e 0x11c49e80e1134e 0x249c00a815b12e2 0x27c127400381ee) (w 0x7d464f898b1e0e 0xfec4af899f0476 0x1f12100c9a70876 0x80447a806f14ee)) (q (w 0x1ec4733802901d2 0x257c4cf81131bf2 0x22744d383c70356 0x35a448780bd0006) (w 0x24f407b89270142 0x3844d381d9008e 0xe00a815b12e2 0x561e381af087d))) (q (q (w 0x97a023c5e902e5 0x2f61be80a18612 0x362207bc4971d09 0xa3c19a415b88e2) (w 0x68c6bb41af8522 0x91e3608f568403 0x234c2b78b391105 0x1a44379424b88ea)) (q (w 0x3e140a342518a86 0x2f6c0e683c302ce 0x39c0ba861d1106 0x15bc0c989030112) (w 0x11d450986890a02 0x92c48688db11f2 0x9444858e051dc6 0x139448388fb0ae2)))) (q (q (q (w 0x2414379866b0d92 0x51e2a186ef0da6 0x620b3c68d0135 0x3b320bacc010922) (w 0xa2a125c5450a72 0x1c7c652425185aa 0x241212ac38504a7 0x9547bc8ab51752)) (q (w 0x279c46d8da7121e 0x1a5c53088f684ab 0x329c47f85e504aa 0x3e1a12acda7121e) (w 0x4c082431b8a8e 0xf5e0dd8c688733 0x10d629b85431d99 0x10e609481271161))) (q (q (w 0x184c30c85e90495 0x3de450c424b837a 0x8443c784b591ee 0x241446d8691096a) (w 0x3eec55744b58706 0x37443045399402 0x236c50980dd8382 0x1bc415582508a8b)) (q (w 0x32ba128c39d0de6 0xc2478085478d92 0x381448685450bca 0x156625a890b0ae2) (w 0x159637482f70dc9 0xd522b6cd431d99 0x328c22a4575862e 0x16b66d3890a8b37)))))) (q (q (q (q (q (w 0x18ba2b2c5650de5 0x2ad425a45bf847e 0x12d62d6890f1216 0xe3a2eec53f1a29) (w 0x3b321c7c2f7175a 0x287c07b8b3d08ea 0x5647e140f78ab6 0x169c38b40f781ee)) (q (w 0x34c06b858d0bc7 0x186e35c8eb881af 0x2184311c1b50281 0x41c619806b010a) (w 0x2182313c55b13f6 0x189c293854d0b42 0x3f0c7c487e50b8e 0x3dc480462782b2))) (q (q (w 0x37dc4e940f78c4e 0x23e40db860a8c4f 0x197635d8eb88c63 0x1a862ec840d0ef5) (w 0x242c70287cd1201 0x3dc70246e984aa 0x38123abc2551216 0x1ede12a890b02b2)) (q (w 0x189a3f5c5d91c01 0x242c702855b1b82 0x3704702462784aa 0x2d123fbc2551216) (w 0x1c8c543480d89a2 0x210e6e08174903f 0x294a44bc9ef1201 0x37042b38175008a)))) (q (q (q (w 0x381424c88a50ab6 0x232651882551216 0x2404e814d0315 0x2632a821b1daa) (w 0x1aa46c9843f11f1 0x240ee82e50c5a 0x1ee43e488a702ba 0x2d543f7881b1bde)) (q (w 0x314c6ff86cd11ee 0x16544f18ccb1826 0x23ec2fe81a50bf2 0x12442438757120e) (w 0x240c24b89050c3a 0x160c2e388610f6e 0x1dc412a890b1c0a 0x2437488428013))) (q (q (w 0x9544858e05114a 0x24313890e8013 0x9544858e050b0a 0x9544858e051192) (w 0x2767d281748013 0x1bbc37886bd094a 0x242a688a5061a 0x1edc48189e30d92)) (q (w 0x125c4828757090e 0x62e12a890b1c0a 0x36d20d2c2db1509 0x50210dc54d0d2a) (w 0x41c0d380d50482 0x242c702872b02e6 0x29bc47b884304aa 0x187432a88a511b6))))) (q (q (q (q (w 0x278c364881f121e 0x121c3db8903112e 0x381424b89050eae 0x62c47c82551216) (w 0x1bb478782608317 0x62c34a830b010a 0x278c32a86c90412 0x241430e84870eae)) (q (w 0x9544858e05092e 0x242a687b71206 0x1a545fc82608317 0x71a172c0850616) (w 0x11c430e82e50412 0x1d5c34a80850976 0x241424387b71206 0x3814004854d092e))) (q (q (w 0x288a172c2551216 0x220c18d88f905b6 0x92c0ba8fe1121e 0x229448086e9173e) (w 0x62c2c285810012 0x62e12a890b1c0a 0x23dc0d28d0b121d 0x73436486550422)) (q (w 0x2294186830511f2 0x241430e84870eae 0x9544858e05092e 0x236c00487b71206) (w 0x3be437841a585ca 0x121c3db89030eae 0x242c7028497120a 0x694004854d04aa)))) (q (q (q (w 0x229404e40098316 0x242c7028009094a 0x242c7028dc104aa 0x1fdc2b6400984aa) (w 0x242c70289010dd2 0x22946e5409d84aa 0x381440f8c2105aa 0x954485890f0e8a)) (q (w 0x62c6e08df68317 0x9544858e05121e 0x18242938e368317 0x169409488b10342) (w 0x304c47b872b1682 0x1dc42fe80091c0a 0x954485818b013a 0x7361868e26834b))) (q (q (w 0x2740c585d90349 0x69636c881e8317 0x62c0d28c81121d 0x27412a890b1c0a) (w 0x23dc3958588834b 0x9544858e05034a 0x38dc45841a58012 0x14cc0048b411512)) (q (w 0x954485818b1c0a 0x92e64088f68013 0x6942fa890f0012 0x27412a890b1c0a) (w 0x17d440f40098316 0x156c004409d8db2 0x2612a890b1c0a 0x32ba0c5c6cf0ef1)))))))) (q (q (q (q (q (q (q (w 0x27541c8875d1e5e 0x24320d2c73b135a 0x16ec6ae42e58012 0xe4639188208637) (w 0x1cac193812706d5 0x156c544824a8adb 0x171c4d7890e8497 0x24342c7858b0e46)) (q (w 0x2a2447b84990012 0xd3446d45818ab6 0x10641258901179a 0x1c8c393890f120a) (w 0x156c54488f70932 0x23da125c58100b6 0x38c2e38a891826 0x37da2c0c55b0496))) (q (q (w 0x38c2c0890f1402 0x184a125c55b0496 0x3fc7fd45818bde 0x169645281748b07) (w 0x6922fcc2970c65 0x176463241a5835a 0x92e12585828c4f 0x16ec30381b70349)) (q (w 0x92e1258a30834b 0x16ba1ccc01b0731 0x1694022c567008a 0x22942c5858d0e06) (w 0x4f40838dc10ab6 0xe640738883035a 0xb922c1ca310496 0x220c2c185c7034a)))) (q (q (q (w 0x3b322c1c9070496 0x370430785e90bda 0x24042a485831202 0x101c70745838b06) (w 0x1694148843c8b4b 0x243a319c40716ca 0x24022c0c5830b02 0x16060c985810342)) (q (w 0x1b3e44185bb05c9 0x243c374c5ef13dd 0x92c36747578b06 0x2a1a367c7571202) (w 0x1d143c28dcb05aa 0x10ec3648ad48f6f 0x240c5ed89e30ec2 0x243c39181590496))) (q (q (w 0x2448686cf0b06 0x92e07b87e5120a 0x1ee623e88690c41 0x187466681cb1c2d) (w 0x1fbe0798f6c8f93 0xa861ce82a11fbd 0x2c0c079802b1429 0x1fde078888c873b)) (q (w 0xb0c6d8481f91fe 0x37644d6818b0e86 0x11ca3a1c73b0bb6 0x20fc3584843805a) (w 0x43c55e46b18f2e 0x6f461241098212 0x171426085c0837b 0x1706070895a8983))))) (q (q (q (q (w 0x1716394849b1d0d 0xc7c1a083590f3d 0x28cc16a836e86b3 0x8a3cfc729045e) (w 0x8a098c5210262 0x18fc31e84fb1ad6 0x2584098866089f7 0xc7c2af87170e9e)) (q (w 0x13ea098c7290c3e 0xd640698b9d0676 0xe8c3a783a70262 0x1ca42af8717162e) (w 0xa2a098c31f0c3e 0x8430f822f1a42 0xcec76743598262 0x34c3cf836b0516))) (q (q (w 0xd640988021063e 0xd121d1c7290c3e 0x3cdc0fd863d0556 0x8409883590746) (w 0x4c618f861f0e52 0x74c119847f08d5 0x187c39486610cbe 0x1b9c25843598262)) (q (w 0x11fc23d846b0c76 0x187c70983590b8a 0x127c74341318262 0x19dc09843598e52) (w 0xe8e0948b8c8263 0xc7c56d8bc90859 0x10b61928a3e874f 0x197200ac2e90029)))) (q (q (q (w 0x13ac50e449f88f6 0x10fc21d8765056a 0x2af227dc0531992 0x27b22e2c9eb16b2) (w 0x27543af8e3309e2 0x1cec3b085970e76 0x19765d989ad0a26 0x1b9e385874d159d)) (q (w 0xd344528d4b1141 0x4440e981d1139a 0xfec3b8900d118a 0x1c5e21284211152) (w 0x22f43a6c6a51c1d 0x1e7e32c88d50dd2 0x23543528eb31159 0xfec3cf88b901c2))) (q (q (w 0x1a2431e479f915a 0x75e0eb81d10d6e 0x18f60e3891313c5 0xd4c0148059023d) (w 0x47e08c8c171e72 0x33846b782c91561 0x1ade099843a8593 0x33c244bc7231711)) (q (w 0x37d447c48a786ee 0x1bd46d1878a9193 0xb0c65749138e72 0xb3c11a4961935a) (w 0x198c292872900c6 0x108c32940638cbe 0x194e1f09020846b 0x3c8a1f4c74b07d1)))))) (q (q (q (q (q (w 0x1a242ee49d18ac2 0x58e33e81628bbb 0x942222c7250889 0x1a6435842518542) (w 0x1e4e34d87928d63 0x3c724ebc7031f35 0x19bc3434a1184f6 0xe9e76f83a68d0f)) (q (w 0x158a50cc0eb1fa1 0x9d417045638806 0x319c45f42e185ce 0x72e33681ca85cf) (w 0x1f2227dcc6709f5 0x19b44c447c98cda 0x152467048bf9326 0x3c241bb8f10943f))) (q (q (w 0xc241bb825e9447 0x2d2c0a8841e9467 0x1a6412141518e9e 0x186e23b861a8487) (w 0x53a51fc74b2069 0xf145b2414f864e 0x29465258bb89493 0x2942529ca4b1bd5)) (q (w 0x1e7c5254a518e4a 0x19cc4794a618e2e 0x296c5574a6f9312 0x2a166888ce094b7) (w 0x1c2c55882c70cc1 0x36244ba42c78e42 0x165c3b04a8792e6 0xa3c31645978e7a)))) (q (q (q (w 0xdc478483669577 0x276429a8578959f 0xf8c22b45358232 0x68c5e54ad186fe) (w 0x265449983af0347 0x1d1c7ba8d970ed6 0x6f44388d7f1d8a 0x2b5430689ee95ab)) (q (w 0x2c644ca4ad595e2 0x5dc3b589e50e72 0x2b5430c81bf1266 0x1c1c6524ad592ce) (w 0x3844c88ad50ad2 0x68c4994ad592ce 0x265452083af07d6 0x2b540de88710bde))) (q (q (w 0x350c76241a39dd2 0x68e56a87cd0346 0x32ba56ac50d1ce1 0x16fa284c5090a0e) (w 0x1bec0668351192e 0x1bc08c85350dfe 0x4f43ff8c308a6b 0x6840a0896b0052)) (q (w 0x226a2dfc5bb0ba6 0x384479496b81c2 0x1b1c13d86e49607 0x96c5578ee30a46) (w 0x152455a8bcd02ce 0x1a4c39787071402 0x2c5e6d6890c82cf 0x269a4fbc9f711e5))))) (q (q (q (q (w 0x24941c08cbf162e 0x23cc34989f706f6 0x264c2038c2a93ef 0x4646d38ab5134e) (w 0x329c4b74b1793ee 0x32cc12a4b17962e 0x2c5c49d8af91677 0x27da58bc9f70422)) (q (w 0x269c653896f1b3a 0x27de0888b170e32 0x27de4fb8ab51325 0x27de4fb82531249) (w 0xc5c0668ea11839 0x263c3de87970f1a 0x2e0c67180330532 0x39c0c6478d8c3a))) (q (q (w 0x2cf62ae8d36962f 0x2c5c4a6806b18b1 0x1e544d34b1792de 0x305c596857d0ee6) (w 0x19142438b17117e 0x25bc4fb89a30232 0x371420c89a68f2b 0x184258bc5c70bd6)) (q (w 0x4642ae8b172076 0x148c76046118a92 0x1a54258847514b6 0x27bc2e38e3b11e6) (w 0x3a42308c5490c22 0x184423d8b3d1d86 0x282308c96f0f2a 0x21e2050c37d03ea)))) (q (q (q (w 0x1ac0428141036a 0x2c5e32683008f2b 0x18145328d8d1311 0x39c03b8f590a56) (w 0x68409e81410052 0x15e42be85510aa6 0x256c4cd85d30ffe 0x2e0a295c8ab0232)) (q (w 0x1a2c050416d82da 0x2d160418de48c0b 0x2afa0fbc1f704cd 0xb5c05f4abf975e) (w 0x211c14f81fe96e7 0x58c24f8ff50102 0x19c44c98a6f08f6 0x31f468f416391e6))) (q (q (w 0x12ea14fc47b11aa 0x29bc335847b02c6 0x10c6c641638a9a 0x3b042ae8ff51713) (w 0x24925c6c61b0a66 0x2e340ff8131203e 0x127c7fa854912fa 0x19c44c9816310f2)) (q (w 0x35320b1ca6f11e6 0x3b04192874f0aba 0x1ca453f8d6b0516 0x186c24f861f11aa) (w 0x2cf41d58ec08e9f 0x19ac23d861b02c6 0x23cc338899314de 0x18843a7874882c7))))))) (q (q (q (q (q (q (w 0xeae39384970c3e 0x19c44c9816312de 0x58e479866b14de 0x18c10485c71a55) (w 0x18e7be85330daa 0x4640318b3d1d81 0x24941d5896f0c36 0x7fa031c61f0e9e)) (q (w 0x3b042ae829f1712 0x126c7fa849f0c36 0x309a031c0630926 0x7647fa41ff8996) (w 0xeae18f8a62853f 0x8d4423805b1e91 0x1c9e11682d88c37 0x317a3a4c66d19c5))) (q (q (w 0x171c58a474f8832 0x6dc39586cf0c0e 0x4f4351814294c7 0xb8c1e2843e8d47) (w 0x2e262c1890e94df 0x240c31e81e91b61 0x121c09e80e70a2e 0x274c2c48905020e)) (q (w 0x181c2e385070fca 0x3dc31880531992 0x160c48785ad0e46 0x10c448386cf0ab6) (w 0x37a447f4053836e 0x13fc36345ad80a6 0x37bc72a4631855a 0x17444b049d38d5a)))) (q (q (q (w 0x2e762e38c64971b 0x205c427863d1821 0x1d843ae829b09d6 0x3dc2c188fb120e) (w 0x109462f88f6973f 0x2e7c37c891307f6 0x162448284870b9a 0x181c30585070fca)) (q (w 0x3dc2ad86cf173a 0x16042c1890f0e46 0x184a07bc2e5096a 0xb2225acb611d7a) (w 0x28fc3c38435155a 0x210a164c8a50da6 0x325c65a86a31016 0x120c2b7458196b2))) (q (q (w 0x17365ca8e4e8907 0x12ea517c305145d 0x20c6424b958106 0x2e863498cbe973f) (w 0x39525d4c1ef18f5 0x1cec0c54bc98956 0x17fc40b884f0ba2 0x1cec32288fb120e)) (q (w 0xbbc48685b70b62 0x243c0d085d10c0e 0x2f463648de0909f 0x26fe114867f137e) (w 0x23e44418bdb02dd 0x38f41bb8f329107 0x24343948229137e 0x151448049bf85de))))) (q (q (q (q (w 0x243c42789bf1c7a 0x213e2c188fe8a8b 0x39f22a2c90f0a8a 0x1514322877117c2) (w 0xa8c25649bf8452 0x3f2c0f8825f0f66 0xa8e11489cb0cf2 0x232421e806b19d1)) (q (w 0x3c4447c83fb033e 0x2ea4458832716ea 0xa8c34286671f96 0x151445289bf020e) (w 0x2f6c12742a38452 0x98415382a502f6 0x1a1411d88fb120e 0x1ec4464806b051a))) (q (q (w 0x67c004890d0052 0x2af2333c8ff11f2 0x10f44308e9d00da 0xa433382db05fa) (w 0x34c06d819f1192 0x23ec4838107024e 0xa8c1bb88f90452 0x1da17ec0c5051a)) (q (w 0x5140c480b10096 0xa9c15280e702f6 0x9844418029027a 0x50421e806b05b6) (w 0x8ec47d88ff0226 0xfec004890d0d0a 0x3152025c8f9033e 0xbf474b804b092e)))) (q (q (q (w 0x8a42a280c5064e 0x12e34282a306ee 0x1514114849b1d19 0x7bc0418eea8163) (w 0x9fc02580b11162 0x23fa025c229114a 0x171c2c284870afa 0x41c3738e35148e)) (q (w 0x8a43428fc91d2e 0x1514452804b1496 0x30c2025c5450da6 0x1c4c5c840b18052) (w 0x3a346ca82330e16 0x10c41c686d3114a 0x12c2a282550cfa 0x171c16489008467))) (q (q (w 0x45c5ac857d036e 0x23ec6188e668547 0x1aa439f42a591fe 0xb6c3e2854d0dda) (w 0xa9400a8b2110c2 0x1b4c47d89070f36 0x242c702890d0cfa 0x12c46d854504aa)) (q (w 0x924193816a802b 0x9c03981e31162 0x126c62282a3002a 0xe3433e8233090e) (w 0x19cc21885450e52 0x95448588ff11b6 0x34343c540158096 0x11120b5c70d0aa2)))))) (q (q (q (q (q (w 0x5447c81e38cfa 0x354200ac545114a 0x2ac46d442338b76 0x187c24f82a38516) (w 0x121c0b586771f52 0x1ca445286d31d2a 0x5448188ff0a8a 0x37dc29f8c92802b)) (q (w 0x1514046867d092e 0x23e20b5c0150096 0x225c48080f714c6 0x151400a816b0872) (w 0x1b3c5ce808c802b 0x17bc21a860e811b 0x2360468901147e 0x21820b5c67d0591))) (q (q (w 0x1b040a383050402 0x28fc0b585f11d9a 0x4740a6414791fe 0x32442858191031e) (w 0x37fc3eb85b10f76 0x1ec43038d231882 0x174c21e82e905ba 0x24340a38901034e)) (q (w 0x241c04688ff1c0a 0x242c46d828d11f6 0x109453088f904aa 0x1514025801507f6) (w 0x243200ac2551216 0x9544858e05176a 0x2c2025c58311fe 0x399c24589531882)))) (q (q (q (w 0x6dc4d985d30226 0x23402988fe811b 0x2414004890d11f6 0x23627d860a80a7) (w 0x14a058c5bb078e 0x3cfc029c901002a 0x954125890a823b 0x17bc0cf8589090e)) (q (w 0x14c025890f0e4a 0x5364f78052828f 0x15f40c7c0291eb1 0x67c0898de709ca) (w 0x5342f585f11d9a 0x241c0a388ff12a6 0x12c4878015120a 0x23fa08ec11d00a6))) (q (q (w 0x14c08e855b2052 0x180c275875c80a7 0x254c0c7411d8b6e 0x174c0d089b30226) (w 0x37a42db85b1028f 0x243400a8905120e 0x95448585711c0a 0x53407b88fe829b)) (q (w 0x7da0a6c05311f2 0x156448741f78106 0x23e400a87250497 0x240439588ff00a6) (w 0x1bdc1d242a5829a 0x1aa4155875f1042 0x10d41d786f30226 0x156448783e90ffa))))) (q (q (q (q (w 0x5445283090d2a 0x14c47c80c9121a 0xa960a68901054a 0x14c47c80dd0969) (w 0xa9446d814d1202 0x14c47c80150496 0x213c00ac14d1202 0x1b647748ecc81bb)) (q (w 0x23fc2f784250f0e 0x37448783e9002a 0x534480805311f2 0x14e089857c802b) (w 0xb601680370499 0x4642df8de91201 0x243400a88f711f6 0x95448585711c0a))) (q (q (w 0x6c405840dd9202 0x242d6890c8163 0x23e406e88ff0d9e 0x23fc48080f71202) (w 0xab45c0400981ba 0xc2433f8ce081bb 0x12e02588f881ef 0x171c2f78dc511fd)) (q (w 0x536004801511ee 0x12c487800902d6 0x5420288f682d7 0x5ae47c816b0497) (w 0x5447b821115e5 0x23e446d816b120a 0x4440cf8a4882d7 0x2ee41fd812f825e)))) (q (q (q (w 0x23dc47d8907114a 0x1c8c00485ef002a 0x17411c42a591f2 0x1a2c0f8825f04ce) (w 0x121c28c423985fe 0x8e44818fc313c6 0x9541c3890b054a 0x1b6c364816b002a)) (q (w 0xb9439180090bde 0x11d455042a5920a 0x152434a8d8f13de 0x240b586d9054a) (w 0xb6c7208860854b 0x92c0b58f010436 0xa9647c82a50012 0x39ec60b42c99712))) (q (q (w 0x381408c890d1766 0x23dc12a890b11fe 0x243c20382c9002a 0x23e447b8905054a) (w 0x393437842a5802a 0x28fc36984350496 0xa9433f804b121e 0x12e00488f902d6)) (q (w 0x220b5c7570011 0x27bc004424b97be 0x3c2c29a8c1a854b 0x154c27287c71eb2) (w 0x15e476687910412 0x5343ff8d2b0afa 0x25e415285c70bd6 0x241c09e81410052))))))))) (q (q (q (q (q (q (q (q (w 0x464125800911f6 0x23dc487816b11fe 0x5360048d59002a 0x11d47e18d8f1469) (w 0x27bc2f58ecd0aae 0x92c0a6866b0a92 0x243c0b58009114a 0x2612a890b0096)) (q (w 0x2400a8d7511ed 0x34e2004c009109e 0x5d200ac1191ca6 0x13e404c404b89c6) (w 0xa841698bf10182 0x311a0a6cad907c2 0xc241f2838f169e 0x92e50d8bfe82d7))) (q (q (w 0x20fc5278e5f0f2d 0x187443e86b51906 0x18241488e5c84ab 0x31e45278c531bfe) (w 0x69c21e8bcb0d42 0xfec62f41a7881a 0x1dbc15086ee854b 0x103c49042c98d7a)) (q (w 0x187c33a835685cb 0x26ea17ec7210da6 0xc1616d830d15d2 0x259a1abcad90011) (w 0x245c47282fd069a 0x1bc436a8966871f 0x193a21ac66b0cda 0x19f454244398a1a)))) (q (q (q (w 0x357c004449f8a92 0x13962a48f12896b 0x35bc0b4860d0591 0x328451f86d31e96) (w 0x22164c7451172 0x13b456544fb87ca 0x2440f8a6c8a17 0xebc45c8ad91696)) (q (w 0x17ac2f881688a6b 0x7fc07e861a8a8b 0x7fe1848a991416 0x132c07e8223108d) (w 0xc3c19f8343118e 0x464302820906a2 0x15660fa837d01c2 0x2b646738a270fbd))) (q (q (w 0x7e22c1c37d11aa 0x198c4238c7d094e 0x20bc11286d70106 0x22fc1848a570b06) (w 0x129e1be88d50cd6 0x2140a081a910f1 0x16b63428a6700d6 0x1e540ec830904b9)) (q (w 0x1844253897d0a56 0x8ec2b881190ab2 0x313a295c37d01c2 0x28422d81c51402) (w 0x3b945d386950612 0x194c7848acf0e0e 0x24941be88d5063e 0x14ae07089930a56))))) (q (q (q (q (w 0x7d42ac81ff1249 0x3845b341f581c2 0x8ac112858283ff 0x40459c889a844b) (w 0x156607088d519ce 0x16fe18f86531445 0x335a301cef11135 0xa40c984530b5a)) (q (w 0x1ffc1fd80591c16 0x256c6e1857d1a72 0x464322837d0476 0x1e2c34286e68b5b) (w 0x7fc39084270dc2 0xac417885ad0b8e 0x16fc492855904f6 0x7fe07088d5044a))) (q (q (w 0x34e44d385c71d8d 0x23542538e29002a 0x38408c82091326 0x7d40ff852b059a) (w 0x89c2c141f58ab2 0x14ac0fa89250442 0x180a0fac0e103fe 0x2ce464c41ff974e)) (q (w 0x2e9c44d88d515b2 0x7fc4924225924a 0x21f45e3816c83ff 0x7646c684a79312) (w 0x7fc07380e90686 0xdc446a8acf0e0e 0x24945d3889b063e 0x2e4c0fc884683ff)))) (q (q (q (w 0xd0c0ec8d05094e 0x2e9c44d80e701d2 0x2dc44c981ff045a 0x24942118371063e) (w 0x894479816304f6 0x7fe07e87de83f3 0x2e9c44d81f91de1 0x3ecc4d141f9924a)) (q (w 0xd0a0fcc92503f2 0x4a465e81ff1176 0x7fa112c96f063e 0x2e941b58f2d0d02) (w 0x25bc2ad872b044a 0x24941b8831f03f2 0x8960888eee83f3 0x129e07381011136))) (q (q (w 0x1ac5f880410299 0x2354361814110f2 0x44422184cb07c6 0xd041a18cd7032a) (w 0x7e425381f911e6 0x53607382248083 0xa92112c9dd108d 0x1060fc8041061e)) (q (w 0x89638a83230449 0x1602253c10b19b9 0x132e317862d09de 0x14ae08c85d30af1) (w 0x14aa031c67700c5 0x230a295cd390ae6 0x7a112c1ff044a 0x34722acc9d11e42)))))) (q (q (q (q (q (w 0x3bbc03580e7129a 0x4c088819519ee 0x7e43848c391136 0x5342d14573844a) (w 0x30e444d85730ab2 0x5362ad822503f2 0x226c24c847b0b3d 0x25f40c280e70202)) (q (w 0x25f40c285170ae2 0x8944798571029a 0x8442958ea8829b 0x132a295c97d0a2f) (w 0xc3c37d8351047e 0x39c0748d1d13e6 0x26240a0813d00e6 0x6b4295899300c6))) (q (q (w 0x58c479895b12fa 0x70459740638232 0x330c46a807510f2 0x25bc031804111e6) (w 0x7e41128013029a 0x2354623845280c7 0x6ec562887882c7 0xd0419081630326)) (q (w 0x18c66b889b0202 0x1040a6896f0232 0x30c2020c1f911e6 0xd45df4063866e) (w 0x58e6ba896e829b 0x12da112c5f51851 0x3d1a19bc4970f72 0x216c0044453882a)))) (q (q (q (w 0x15ce18c85748a57 0x15d62e88e731a5d 0x15a42b7855d100d 0xf940b5845c8b03) (w 0x167e3268ab282d7 0x32322d1cddd0011 0x142c64b45ad80ea 0x180e07f89da8b7f)) (q (w 0x25c44ca901711e9 0x10c1e84605924e 0x1a4423d8d8d14e2 0x246c80b89808087) (w 0x1c143838043156a 0x15aa1e8c32b194a 0x271c71680e702b6 0x2bac7b9460d8ba2))) (q (q (w 0x132c35481b510c6 0x18743378007199e 0x18460d78c8c8997 0x183408681e10995) (w 0x18141e88707202e 0x1a4455a8cbf194a 0x168c1c189e706f2 0x132c6d688248997)) (q (w 0x2ad465f8ca50c0a 0x1a441c189e706f2 0x36b446e44cb8b46 0x2ad465f86050996) (w 0xe0c34889e706f2 0x2aac74c44cb8b46 0x8447218a7505b6 0x25944728af712ce))))) (q (q (q (q (w 0x1c1438380430996 0xcac2188ab5194a 0x132e2d189e70706 0xa5473183930b59) (w 0x390c74c82490d32 0x8440f0866f1f5e 0x1a445e084ca8727 0x1cbc38e89668997)) (q (w 0x1c1c021461b956a 0x2462021cf7b0e0a 0x194e2658fb31426 0x239a333c19d0271) (w 0x25d233ac1192016 0x329c4b18675156a 0xe0c3298a130ceb 0x224a265c5a30996))) (q (q (w 0x194e1888faf2056 0x7843298ccf1239 0xf444b246539f66 0x3ecc6538ab50ca6) (w 0x194e65287031b2e 0x251446e8fdd1101 0x1da46cb86a90ca6 0x279c652844d0e06)) (q (w 0x194e7d986910326 0x3e646c1844d0e65 0x194e195865303ae 0x2212021c32b0085) (w 0x19de0f081bf1972 0xf446ba860d1239 0x1c1c4f38379156a 0x19d448c43d1994a)))) (q (q (q (w 0xde41e890368ceb 0xe4c44943d193ce 0x19e64488881110a 0x186a340c11307a1) (w 0x245c47289650726 0x19e40df86750d02 0x32fc3028431079a 0x279c1bc8bc1156a)) (q (w 0xe4c492461b8d22 0xe4e47989891326 0x25940898c0d1301 0x2f0455a83111d32) (w 0x183230dc61b0d22 0x2bdc33b86750226 0x10c430d891b123a 0x329465f86050e0e))) (q (q (w 0x279c1bc8bc1156a 0x6fc33a460d8d22 0x1814218867907a2 0x239408c8ab5197e) (w 0x183446e86911782 0xc446c889e706f2 0x18141c9860d11ba 0x2ad465f8bc106f2)) (q (w 0x10c4329804313ce 0x10e1c186910996 0x168a1bcc6c91581 0x4d412440438086) (w 0x42c08a89bd142a 0x84453a900b0822 0x85c56982c48707 0xb0620b82c10d9a))))))) (q (q (q (q (q (q (w 0x1d2c2f98a5d1451 0x5e60f08178858b 0xe4e3ad90310add 0x27341a882bb1eb5) (w 0x17cc0b943d18622 0x2bbc2b744cb8e46 0x12c2302c4750b47 0x2ac41d6460d892a)) (q (w 0x2821d6c28b0e2e 0x113c80940a19d96 0x186e1b883e315b2 0x36441e685bb14f1) (w 0x1440a384d68ca7 0x26cc3048dff0a0a 0xa40a085d31a82 0xdc400444d78342))) (q (q (w 0x1a402e84b28ceb 0x2e7c5a286c680d3 0xc2434a8d3f03ee 0x7de2a480c906ee) (w 0x1e641b28abf04b1 0x393a33bcf090e56 0xe7e5d783f9073e 0x120a1fcc59b1eed)) (q (w 0x161400c8f2b0072 0x2aa433b85ed0bd2 0xe7a2c2c0c9002e 0x1bbc33e85cd063e) (w 0x1524064844f1a7e 0x19f424b8c92873f 0x14662f685188b37 0x149233bc6e514b2)))) (q (q (q (w 0x183a292c4910bda 0x1b0429280190bd2 0x108c05586770dde 0x7042248f09084a) (w 0x1cac0098b6f07f2 0x7dc2a4859b002e 0xaac33b86ee8157 0x152478484230882)) (q (w 0x113c65644418e56 0x9ec33b452585ee 0x1cac2a486ef073e 0x16144f7439f88b6) (w 0x14941cf45858556 0xe7e554872b0882 0x2d1c3c3870f0b99 0x149639584250bde))) (q (q (w 0x1cac1fc8585073d 0x15242cd8525002e 0x1104055439f83ee 0x7dc00b8525073e) (w 0x3952055c5490b36 0x6fc30c439f879a 0x23d445a898a87f3 0x1aa445a44419f7a)) (q (w 0x3c4241803f0a02 0x11e4479889b1312 0x22d444845259f7a 0x3ef4220839f1102) (w 0x11060738482873f 0x1aa4280803f0905 0x11e42928441073e 0xfe2a4859b0bba))))) (q (q (q (q (w 0x23d44c580f11169 0xfc00c439f913a 0x240fb89ef0bd2 0xdc4064854907f2) (w 0x124428c403f8156 0xfc228861883ef 0x1cac2a481f70156 0xfa47748018807f)) (q (w 0x1cac0fb803f0bde 0x2ae1818246807f 0x128401c867d0989 0x4c2a48e370ade) (w 0x124c742403988fa 0x4c68489ee83ef 0x38dc23e803903ee 0x2201cc03f0a92))) (q (q (w 0x21c0e08b6b1dda 0x11a423584e50966 0x7c0118efd093e 0x10941f48d7d09c6) (w 0x1ac661403f8a92 0x3bf4234846b0966 0x1524271801f0046 0x228c00441f791a6)) (q (w 0xdc418f8d1c87f3 0x44c36188808883 0x24078847990b2 0x1a2473280e70882) (w 0xd92241c1930d2a 0x3c244a6805d00b6 0x3b7c56d844109b2 0x11061b8831f0ff6)))) (q (q (q (w 0x124655786d51f79 0xf74220900f0011 0x234c0e0819308f2 0x3c0429189ee87bb) (w 0x7dc1ee84418612 0x26c24841f79426 0x8a4519409b8cd6 0x1b1c13d82a90dca)) (q (w 0xc2434a8f011dc6 0x309c7fb43dd8192 0x11e625c80870036 0x126c32d8b0709bd) (w 0x9f415482ab08f2 0x169c2ae88d30d8e 0x324557872913de 0x3f8426d8b3d07ba))) (q (q (w 0x2cac62344798a92 0x34fc2278451083e 0x234c01f872908f2 0x16a42d385490c32) (w 0x9ec363441f93de 0x2abc20f86e50aca 0x234c01f85490192 0x13ca01fcb3d09b6)) (q (w 0x142c35580cf0116 0xfa045cb550b7a 0x7dc30c8fe10906 0x259a01fc8d30a92) (w 0x1b24557867d0116 0x26b42098eb5195e 0x21ac472876700ea 0x25941ee873b0b8e)))))) (q (q (q (q (q (w 0x2cf44b889ef1fc2 0x152426d859507d2 0x25bc469888d127e 0x16d45fa408b8192) (w 0x13746678ce30b7a 0xfec3648bb2819f 0x16c16d83650dde 0x1a403a84b3049a)) (q (w 0x704429886b092a 0x241b888a30ff6 0x152423886291972 0x223445c80c912de) (w 0x1a635488e511a6 0x113c36e80a90e4d 0x2b34429844315b2 0x7641b888a30ff6))) (q (q (w 0x22e46c48b830012 0x38546c740a991ca 0xc2478083f5086a 0x19c466341f78a92) (w 0x15240fb88e50136 0x21c4a68aae8137 0x7de2a484950a42 0x25947be80a912cd)) (q (w 0x11c423d808700ba 0x3240fb84b10972 0x32404d84410a92 0x33a02eca130382) (w 0x25944b380a900d2 0x1a54344867d11ca 0x444b8805d0cd6 0x234c446893f0692)))) (q (q (q (w 0x17628180c912de 0x5a402e84251af9 0xe4021803f0116 0x21a423584b0807f) (w 0x12c202ec129024e 0x5d400f802308d2 0x1cac320805d008e 0x2d04023817480d3)) (q (w 0x7a045c72b024e 0x1cac09489d10b22 0x5247f080868137 0x22c234869508d6) (w 0x1a604d854900d2 0x156c31c87cd09c5 0xfc39580690137 0x49c269403f8072))) (q (q (w 0x17ec7b2812c80d3 0x3ba450780d31d6e 0x2a626a84d111a6 0x2802067c2df0011) (w 0x17ec5d281050abe 0x2a44698ee9141e 0xfc26884d51b82 0x274c50e40398072)) (q (w 0x3d1420985bd0b6a 0x12041f2824a807f 0xddc4ff40a986e2 0x28605088328293) (w 0x156c5448c5b0ad1 0x2a5470e846c83ef 0x316c1a1824b8ad2 0xf762dd831f06e2))))) (q (q (q (q (w 0x16c6c68a690405 0x2b6411683652022 0x2b6c1a083431e12 0xf96009831f06e2) (w 0x44c0d08fd309ad 0x22341ee83e501ce 0x2e9c44a887f03ee 0x7de00486270b76)) (q (w 0x1064b781f50081 0xc7c0e788a70b05 0x7e41b880410e56 0x73e00481f70692) (w 0x7d64d68c0513a9 0x7de23e81030add 0x34c1a08f310ff5 0xc7c1b881f71116))) (q (q (w 0x22f45678065117a 0x34c1a041f7863e 0x258a0fcc31f06e2 0x222c09480651e66) (w 0x7e45f9831f06e2 0xc7c1b881f707c2 0x3bc45d3888e83ef 0x258c1b88a0d01ce)) (q (w 0x151c16c41f98e56 0x363468e43dd80c2 0x7d401f89ac87cb 0x3bfc30d8a090c3a) (w 0x34c1f286950142 0xd242f283dd1116 0x25dc4a1831f06e2 0xf546238975020e)))) (q (q (q (w 0x223c45e8ad90562 0x7e44ee800907c6 0x1ca41b0836312c6 0x240fb87070e56) (w 0xf9407e888a807f 0x1c1c1b2822d13ba 0x2b647448f09046a 0x22f418f837107c2)) (q (w 0x179458a89628143 0x2d341fd89ad0b8e 0x25f401f80a103f2 0xfe0048039039e) (w 0x115480c8d111a79 0x204093888a8143 0x18c436380bf1baa 0x153437886ef0d12))) (q (q (w 0x113c36d82cf038a 0x2841f183e115b2 0xb7c5d28f6516ea 0x22f44bf842516ba) (w 0x1a20e7c31f06e2 0x1b1c05f8dd50102 0x1bc437786890c62 0xb7c5d281c50a9a)) (q (w 0xf841f1837116ba 0xb3c11683d5188e 0x1a60e98ad905a2 0x21243f686af0f9d) (w 0x194432a850f0da2 0x1d841dd86f50e7a 0x22744ca85bb0eca 0x267c4af8fc1134e)))))))) (q (q (q (q (q (w 0xac45b8822100d2 0x8240e98ad91e12 0xebc0e7831f06e2 0x25c2034c3e107c6) (w 0x2b3c2dd872b1aba 0x2dd446c89a7113a 0xdc41f183e100d2 0x309a034c1cf063e)) (q (w 0x73e01c80690006 0x3d945ba8ead0141 0x1a40e78725084a 0xc7c1b88039007e) (w 0xfe00480a90012 0x1dba034c54d0389 0x38b2050cf090d7e 0x189c6ff839b19de))) (q (q (w 0x2f1c3628a4f15be 0x39e442b861d0342 0x3846b281e10bb2 0x35ec45088c111b2) (w 0x22cc46581d7117a 0x1d4c0108017003a 0x2eb405041cf87f6 0xfc01c8423039e)) (q (w 0x73e6ff88368143 0x258a0fac0e112cd 0x13bc72241f781c2 0x2f1c66789f903f3) (w 0x259470d886b1b12 0x7dc070822d91ca 0x2b211acfbd03ea 0x1bc41b780610a9a)))) (q (q (q (w 0x8bc1fa871305b2 0x19f43948a7f0dae 0x259440f8fec80c3 0x25d2056c32b11ca) (w 0x189c47389731ede 0x1aa401c8fbd073e 0xbdc6c180610ede 0xfc05081491f22)) (q (w 0xdc6658bbe859f 0x187467185b90b66 0x23ac474888110fa 0xb667de88ed11c2) (w 0x293443e80f11125 0x235c41e42df83c2 0x28c46a78a8902ea 0x1dac381870d0e8e))) (q (q (w 0xb7c07080ad06c3 0x64c01f82cf05b2 0xa1478f80611f7a 0x2840a48f9105ee) (w 0x1dbc35e86a91b06 0x5d446b888a859f 0x3fe45188d4f1512 0x3844b1872b0ab6)) (q (w 0xfc1958039059e 0x3e4417b8061191e 0x1dbc35e8d830142 0x314c5d187d2859f) (w 0x23d431385d909da 0x338c36281e103ca 0x3ef4008861d10fa 0x23ac64d8a4c85b3))))) (q (q (q (q (w 0xb662b88fbd05b2 0x353c2d58a891115 0xd841a482d90ab6 0x1af416781cd046a) (w 0x64c030876f0d52 0xa1415882f71e3e 0xe40a48d831f22 0x3aba030c0a1007e)) (q (w 0x3c46a98143009a 0x25cc4748891035a 0x325a0a4c9471306 0x18b444984ef178e) (w 0xcd437e831501e2 0x8d60f08e591256 0x3c40e586c51ec1 0x23ac440861d035a))) (q (q (w 0x8d611a88ed11c2 0x223c0f080f10669 0x3ef40a4823511ce 0x2eb415883eb075e) (w 0x1aa424b80ac8293 0x8bc17786eb0cc6 0xcac0a4867d0dae 0x2b65d682f707d6)) (q (w 0x2b20a4c0e112c9 0x280c01f80610072 0x38bc75b83a0815b 0x2fa41b682211422) (w 0xbdc05683770d2a 0xcac03083eb175a 0x3ac7d64061807e 0x2f1c6c48627027a)))) (q (q (q (w 0x1fd446281070342 0x35940f088b91cf2 0x228446088d901c2 0x74c0eb88bd1af6) (w 0xe4050806103aa 0x2e2c5c14061807e 0x6ec04840a190fa 0x215c048c30d0a9a)) (q (w 0x21f2056c89310e2 0x21ba0b6c1e102da 0x5b4448883d0122 0x3ac7b8806f015a) (w 0x22046b08838815b 0x355409e8141015a 0x21b2056c1a11f7a 0x3734361888f0122))) (q (w 0x49c05688e71116 0x5b2048c1070252 0x2b607581e1178e 0x38b407383930c4d) (w 0x16d9cb2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17047003262),(2,2150098844208105591415719610859524),(3,1491011),(4,1474612),(5,2679109),(8,7181353014),(10,572018181410316326),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,702641815212294172),(20,2147663877),(22,468412297619251205),(23,127556637491281),(28,123708011634809),(30,103913848496181),(31,106115153993780),(32,76170222711481080994562169),(33,2040001),(34,619037123106298518987569537158),(35,1108009218089869462),(37,981902930092851399),(41,6308945990),(46,70125630574449525920030852),(47,127557309071495),(48,1144053406526529657),(49,2109534022582507853443204684857350),(52,123159329382556),(59,19948751844240868136501252),(69,8302003219251651166355),(70,2535541388632694783153534759567392),(72,38219929822868088410763225982108114997),(74,62871706577752443885592712),(77,1108009217821343907),(78,140204712845519),(79,563007134804353069),(80,97927455969281793736343561),(81,62870636662084321626095751),(82,4422080338314117699579800034803847),(83,562985691509088288),(84,139101174423733),(85,127557107720365),(86,36573843430036154635067413),(88,37782510936674313209126941),(90,2150098845719336630385706314932230),(94,8560158544446459527332),(100,139103321989303),(101,12396648917279309037584),(103,9408839382824301903924),(104,391843405895991315),(106,8523358256),(107,74357276821027540949966995),(110,130302598029444),(111,1044958821762605192),(112,16979533911),(113,1108007568553951367),(114,968374535534575763),(119,13154820243),(123,1148544912532709545),(124,846777897163399315),(132,218257487486980),(142,563017030140936269),(143,391847256132943900),(146,391843407506776071),(151,4612163436276135477303),(152,127008962437301),(163,3911173667720398561356),(164,1139536064412590180),(165,1144052852139499615),(166,32039854985043497856811029),(167,8080498149338322731155),(168,66195809909387146512580765),(169,10940022939),(170,9408979023550479835298),(171,8560253110688288637014),(172,1876183),(173,887265758219247657),(176,9371810749848650178615),(177,1135024762365378615),(179,628949711471100882519112229033),(180,981902380337037398),(181,9334921797192333410464),(182,314474552747727231209909403689),(183,35738289143837),(185,1108007568822427798),(186,981902929958592674),(188,309517050082104427102773518358),(193,391851654716334102),(194,1026920227353051177),(195,6375858196),(197,13503588686185123004494),(198,1876116),(199,2150190460839210870385626239385618),(204,1008892084880941089),(205,85771571437601),(209,1139537164662710374),(210,38388006936217796808704029),(211,4685950429615350104129),(215,29140346839060),(222,15100780689),(227,544992186539229222),(228,544996034964398118),(229,4464575992131244785671),(230,869299194304897169),(231,20605184110272963916698429520840228892),(235,16980418723),(241,1148544911525994658),(244,3837386693622905561120),(245,10773348923201055662084),(250,1139537163924217958),(251,1139533865389334624),(252,490930296091484166),(254,1013431975908974737),(255,1135006621899997308),(256,35738288988177),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(269,15973294225),(270,3763527634444456624148),(271,10847144912193109417993),(274,9408956492909435781240),(278,4624919278749592553956276412530741),(280,1139537711398051893),(281,68725986951197),(283,1035923583082487942),(284,69521684065389335192903849),(286,19647332235249081842548777),(289,864790092891242603),(291,127557107581101),(293,815242253136199814),(295,144294180267732053650733324581469654499332),(296,1044949475578585250),(297,2039991),(298,95044010452833327367622942577706299202300627768410148),(300,609124836788429574634028155030),(309,8523358268),(311,544994385696464934),(312,12684615745),(313,56631157776391),(316,1806001728584532012),(320,70126220757660545743331415),(323,8560329651539981877303),(325,102266259734690),(329,468429889805295621),(335,15504023589),(336,105016045478050),(337,631419243840500862888850063522),(338,12818243634),(347,30239321489415),(352,4685941425712012869679),(354,77077101642720226835669124),(355,631425288912419899384035377314),(356,77078356093389130263961686),(368,2150158271677774314969489882955825),(370,144296838723718670210980275740364159229956),(371,14610384306913283522592),(378,38387158331941710465400836),(382,9408879935012090527912),(384,572017632124526614),(386,529896674015631557793218486313),(387,463904850171043881),(397,68725987008541),(398,572025876515348512),(404,129757943210148),(411,8560329699924936769672),(414,16980148412),(421,1148557009711014095),(422,56629010030633),(426,2150098843603716459575852614696964),(427,869298643609600052),(428,8560329705974398378119),(429,69827377504309),(434,855785096552431766),(444,9298203973619302105199),(449,314468810350093051878288302121),(455,631418638934743092067461414974),(456,9408839394919600980130),(457,366468034397713200557186261033),(458,35737349513248),(459,4612140932571314167849),(460,98966516703367),(461,3800484196078147936288),(462,30240126795781),(465,8523364137141049639047),(466,122601385639958),(467,74356022284786947610296468),(468,1139547607807819828),(469,7932928714644005372054),(470,631407757643117854173751951514),(473,292768064599228445),(477,68725651234845),(481,292758717542432797),(488,17614360195764928077464281604348329988),(489,7121289990349184696495),(491,869298094524833937),(492,9334921797192467628192),(495,1139514621251829917),(502,6789217068525882196125),(505,9408978992213727133853),(506,15503843504),(507,1135012671562997812),(508,869295344269393972),(528,1148524020670759074),(534,860288146155643045),(540,4058752127208774164559),(544,123708951240873),(546,9408884439711967797410),(553,2068969206700267034382850647465988),(559,80273342496835),(563,70126147096801536703266948),(564,887298196832829572),(565,896305396087570564),(566,950348591616016516),(567,124804368744580),(569,178125984538628),(575,1044961022799421573),(578,51683154124822),(582,1468220762757849094),(583,1468229558850871302),(591,1148544913673560226),(592,1035945575865442438),(595,17614360195764928077450771906454282244),(596,1139528366354800704),(597,59927746158624),(598,1062975419496824969),(602,1031430430090666036),(607,122604070346814),(608,1567320846489067548),(610,127558449922184),(611,3691249684),(613,140202431144086),(614,2150158270771006118239077849554952),(615,15053020595190753755202),(617,923326993851793540),(619,4612163453320041775122),(620,932334193106534532),(622,69827377856604),(623,986377388634980484),(624,572010484829003831),(625,119860593524899),(627,571992889958408224),(634,139101979811997),(637,139101174472756),(638,6510272579),(644,69827377635407),(645,68727664648261),(650,38387453479846891496267846),(651,463924093772029993),(653,4685968447862754230310),(654,9372008966515296960686),(661,77078282130749906077515828),(666,7896075762191297069111),(668,5111741693214969650632435607986217),(674,9408852910117939150934),(677,423386197420032007),(683,1148544912331382946),(684,9076811512392852275335),(689,292764215503224854),(694,968375087236694163),(697,262463237633895815541051154436),(698,2576175536713881281387383289954380),(704,113262583775296),(709,122060220711062),(712,123709488226454),(715,68725852823612),(717,127008023117957),(718,549493036985049138),(719,38387490413872933589409831),(720,53332622835729),(721,13153599510),(722,572010483352567863),(725,1286291),(726,262462633281657466569179340809),(735,4612235495516487696390),(736,68177841807427),(738,119989097627480888594112530),(746,572024229798355023),(750,15369609392),(753,9076816020391130185906),(764,3984965149812410785837),(767,572024229395554336),(768,58830852235300),(769,14094147717),(770,13757579286),(774,1044949476652384391),(776,262462633281675482617090310160),(778,123709957578897),(784,15503909014),(785,53327790481416),(786,571992890830938160),(787,8523620444),(789,3984965149814423855109),(792,138554371768461),(793,314468810091672001110385885206),(794,139102583545977),(796,1108009217821393103),(798,906210194384796718875747663942),(801,9150292207624044707960),(809,68725986730013),(811,4058752127206894788649),(812,140204712845475),(814,314474552821518694062750154812),(817,1071984270166769830),(819,12095970222088),(826,106115288719412),(829,74356280566225577106915463),(833,69824827285557),(835,463926289976598566),(839,9371914363979785339006),(843,16711606441),(849,15089828501748629897236),(850,89618586804285),(851,68726724976693),(856,4575283477618826264620),(857,1639370194458083372),(858,1639378441399271468),(859,292768064666263573),(865,2751643665),(866,3837377684773577949189),(867,1135037413527748780),(879,9408884439714182652111),(881,1148541613930717359),(882,1144045712428351662),(884,17114603735),(907,140200686117036),(909,1040401338749927479),(920,101166882300067),(929,2576175536713881254364135654137900),(932,544994935452770372),(934,734155465248219198),(935,8523276338),(936,1144052860663316666),(938,37782953708079925550268453),(940,140201759989950),(947,9150611998933997396054),(958,1076430138117963838),(963,140203706269886),(964,69827377684542),(966,1182081070102621274382749162847808696671707142),(967,8523276326),(969,4095636594410358423596),(971,1751958533056086060),(972,7932969250889076744342),(973,1823994134176776196),(974,1842008532686258180),(975,1148523470914871417),(976,262460819745340580137078677510),(977,563007134804615245),(979,108312969494662),(980,9408947493957323702462),(981,563017030140698653),(982,74961592138865116760277112),(983,16711590057),(984,68723839295520),(986,139652943757517),(987,1148557009710989474),(988,1040449724644516002),(991,3219749),(992,3252517),(994,14905446628855839596585),(996,164714279950016639465063052577125869699076),(998,15101288663),(999,1769972931565568044),(1000,14646976032994075500562),(1001,1783483730447679532),(1002,990388907281733631615105925138),(1003,1819512527466643500),(1004,1842030525603495980),(1008,14429642784),(1010,15503966423),(1011,14352044320389790793794),(1012,16980123821),(1013,8523620432),(1014,14499618272979467206722),(1015,1769950940997263366),(1016,105007051874326),(1017,571992890025566240),(1019,963856087936049173),(1022,9408708775686329204905),(1023,51682885427219),(1025,9999482888),(1026,3252549),(1028,3318085),(1030,139653010940109),(1032,3252551),(1033,3318087),(1035,14942340130748496445506),(1036,262470492332655769768214151186),(1037,14610298737421724516418),(1038,138003139313814),(1040,9408947485158948569250),(1041,83015275544584),(1044,3318097),(1046,3318109),(1048,80273342496875),(1050,1044943978355630216),(1052,756685010740740136),(1054,1026900988382969956),(1056,864771401797632064),(1057,178125984538633),(1059,1134987379439861884),(1062,1143994578694602878),(1065,963850593599782998),(1066,819735405523927094),(1067,1035908187637710950),(1070,657604719426961424),(1071,4058752127205888040982),(1075,1794196),(1076,7932987261437885997188),(1082,262463237744594295481530769412),(1086,544994935452770340),(1093,1008886589873487968),(1103,9408974512256620175567),(1107,9076667379610442653865),(1109,56630687752199),(1111,1035953266741813289),(1114,3984965149811403989012),(1115,495452590638030889),(1119,9298194966416557285481),(1126,69825095983126),(1127,9150242661430939549736),(1129,15101075613),(1137,10872848518),(1143,31435797894589808457883654),(1150,47833118335029),(1156,563003284097843253),(1161,631423777164660360175984369734),(1162,3984965149812410720297),(1173,3837377668281373466665),(1179,609136019684333933426464112808),(1184,1134992872366907445),(1188,2150098844208105591415721020260358),(1190,15369773192),(1192,752158319288533062),(1193,6308945939),(1194,1117012568181407864),(1196,1116972980930379896),(1198,53332152950839),(1200,69827377741871),(1205,702629719711604764),(1212,47832446869511),(1218,17614360195764928077464284904494039061),(1223,722988418740655753939327975428),(1228,819750800968704151),(1230,262474118076930293647676858374),(1232,14905541226988472623148),(1236,69827377520690),(1237,35738154885149),(1238,69827377741886),(1239,69827377741879),(1240,609136323133165828765366542398),(1241,6510272582),(1242,140202162667727),(1243,69827377766455),(1244,563003286044123168),(1248,140203706269907),(1249,122106193731489567527477280),(1250,69825297047574),(1251,51682885394454),(1252,2056340),(1254,34088551882774),(1255,47832917008437),(1257,4686036001857030864941),(1258,69827377725500),(1259,76473819401112416920371362),(1260,47834259308599),(1262,14094344325),(1263,2072781),(1264,45634095063069),(1265,495453140528439366),(1266,17114833084),(1267,2039992),(1268,17114833125),(1269,22542136090629),(1270,13540387581146570522690),(1271,1843422),(1272,140204712665269),(1274,9261310487120478986302),(1275,16913473660),(1276,53329065574417),(1277,127008023134358),(1278,454893802491289620),(1280,1720525),(1282,1139536614437535924),(1283,572024229194113079),(1284,8486529217774857560160),(1287,1679508),(1289,1843360),(1290,30240126828564),(1291,136905774579798),(1292,3557064723),(1294,262470492037476332793191841836),(1295,1148545463832289456),(1296,779210706197250184),(1298,3837377660034230853670),(1299,103366442524819),(1300,968383332164452484),(1301,9076626847213796114495),(1302,139104999710901),(1303,102266460979345),(1304,1761428),(1307,16980025501),(1308,103908211408928),(1309,8486321985118030757917),(1310,562979093835259945),(1311,140203236532443),(1312,16980222140),(1313,13758603411),(1314,572010484829126721),(1317,1148522920622260386),(1319,69825498669118),(1320,1148539963052490914),(1321,631423775873361286408464285858),(1322,17114800312),(1325,9298230997419579539653),(1327,16980566204),(1330,468429892825489444),(1332,869295894495019144),(1333,572025878662783005),(1334,32989040254996),(1335,562985690569449504),(1337,15570935944),(1338,34088551882790),(1339,1823994134915096582),(1341,105007051849766),(1342,274854729019115366590001463342),(1344,572008834085085206),(1345,69823350833184),(1347,69521647351997886754103337),(1348,118211594346631),(1349,3911173669917072728105),(1350,1139514621721690274),(1351,130300517498940),(1352,119688342092277903713206338),(1353,32989040255012),(1354,1482899),(1355,554002134774620196),(1357,29139809861637),(1358,468429891080462377),(1359,9224480046622017282231),(1361,571992890495377446),(1362,950360688592978068),(1363,69827176357943),(1366,130857454665901),(1369,572010484829044791),(1370,2040039),(1371,846763051944345621),(1372,9408947493955041632418),(1373,3984965149814423953453),(1374,1787965337157812228),(1376,9298230997419579277484),(1377,130857454403665),(1379,314473645979557527896218501152),(1380,1946337288),(1382,846777897297813668),(1383,609124836751527081486377599138),(1384,9187347847901191864477),(1386,69827377619015),(1387,4612172464368527114300),(1389,828761849185280148),(1390,105563586043937),(1391,69825297104947),(1392,53332622934045),(1393,68723436593188),(1394,15369216133),(1395,127008962699430),(1398,32038969482769617891074070),(1399,9999482902),(1400,16980254925),(1402,1148557009711120574),(1404,30240126844950),(1405,1720341),(1406,391851654179504150),(1407,127558718603397),(1408,1121531562716225717),(1409,756672915240050728),(1410,554003234286264358),(1411,1126035161940942995),(1412,1010196854899879905402200621122),(1413,67623992074260),(1414,8523538497),(1415,1144020420103487504),(1416,35737819324454),(1417,69826370846779),(1418,135254830145686),(1419,38387195225429858958237718),(1420,69827176357953),(1421,623979815286658158755778363540),(1422,468429890610700329),(1423,14430011540),(1424,68723839205405),(1425,3837377666631099293701),(1426,17114833069),(1427,130857454641328),(1428,1148554258850832504),(1430,4058752127208035762198),(1432,572004985794388021),(1433,32989308690452),(1434,1013418780964036744),(1435,14362534021),(1437,136905708019764),(1438,1876187),(1439,4464575992129231691817),(1440,118210789040275),(1441,9150553435095270719608),(1444,572025878461554743),(1445,869298643609600157),(1448,68009198625294443101831325),(1449,9076694401758298259591),(1450,314470321470415540720478142508),(1451,468430991934283783),(1452,47831507533831),(1453,69827377684535),(1454,9408708773487171616928),(1455,58337460022480482499534993),(1456,15101173920),(1457,123709488226464),(1458,262463238002880242658658484246),(1460,3691397158),(1462,130856984780969),(1464,8523251547150365376687),(1465,72240992360238507778736264),(1466,9408708773487305965734),(1467,1067409743313969188),(1468,178128199131140),(1469,140204712960188),(1470,846777897163456533),(1471,130857253478576),(1473,468430992873914404),(1474,127558852305022),(1475,1013430327111630998),(1478,572025878663061551),(1479,869295895300382880),(1482,1044949475913965701),(1483,21103644601263457654040081686669410348),(1484,8560329707622524969126),(1485,495453140528439334),(1488,17114800297),(1490,1148524020133961878),(1493,127008693616775),(1494,1139516821281816738),(1495,1135011022027219100),(1496,1148553160883159219),(1497,69827377872958),(1498,69827377684545),(1499,9297978754048064987190),(1501,9408947485154249990166),(1502,101553347939368098071150657),(1503,32039854985043497856811012),(1504,16712007895),(1505,68725987065885),(1506,454892702778163205),(1507,468430988847120391),(1508,4686035980413802225696),(1510,123708347064456),(1511,69823350874141),(1512,16040058967),(1513,1148547662855143593),(1516,68723839320093),(1518,15101313231),(1519,17114603727),(1521,1108013067185807526),(1522,68723839262749),(1523,1139538263033618577),(1525,572010484829118496),(1526,76473265890680174606803006),(1527,12012994615),(1529,846777897163571333),(1531,4612172464368527310884),(1533,2150190453584401461496005454520324),(1534,1148557009710866622),(1537,314473646126982841905908645904),(1539,38387453542906633537437732),(1541,1062977069368344687),(1543,53332488708128),(1544,269902968788186869195566759980),(1545,8523595831),(1546,572010483352510493),(1547,47833453936695),(1548,1144034165945630846),(1550,4161200147),(1551,572010485097168925),(1553,572025878662881333),(1558,1044962121573073032),(1559,1139510223205400738),(1560,19949194611137382822494212),(1561,127008023117960),(1562,572025878662881309),(1563,14094344349),(1564,14429888669),(1565,262474118076966323544475885574),(1566,563003284902903825),(1567,3837386691973973729321),(1568,563003286044024861),(1569,99515802632259),(1570,5839044627),(1571,106115355779234),(1572,69822679752751),(1573,1108007568553951255),(1574,1605653),(1576,1148557006153883817),(1577,8523595835),(1580,47832446959624),(1581,99515802632220),(1582,13153599496),(1583,4161200178),(1584,16912310332),(1585,262462633392378466706752110620),(1590,802217790291433685800964136996),(1592,68725651243067),(1593,9408965508355497582782),(1594,562985691710226461),(1595,69827176046639),(1598,896315842521899142),(1599,14429888645),(1600,8523620407),(1604,292763115857379348),(1605,562985691710398496),(1606,32038895664264827462058000),(1607,15436906723),(1608,32039854998555396720312336),(1610,16980025517),(1611,342311506240749574),(1613,1761301),(1616,140204712976574),(1618,2040054),(1619,2040023),(1620,468430992672219143),(1623,69827377872990),(1624,262462330902642123870004674578),(1626,342311506978865158),(1627,17114833101),(1628,68723033800733),(1630,9298127387684947132540),(1631,17114800360),(1632,463906499438460975),(1633,5838708744),(1634,114362498031749),(1637,3837386691975785865248),(1638,468430992873758767),(1639,486445391383175204),(1640,98531513050719486512644174),(1641,224305472905220),(1642,4575283464424686755886),(1644,53332488675393),(1645,8523702366),(1647,468430992873545735),(1648,1148545463832150192),(1649,486445941273698372),(1650,468430992672694351),(1651,7121258459653295325332),(1654,35738154803217),(1657,69825297129531),(1658,140203236507838),(1660,140202431144134),(1661,14428667926),(1662,32947139744644019507281964),(1663,9408911438763300356128),(1664,563017030878896181),(1665,119859250946199),(1668,1035950524204638342),(1671,8412679167448890220630),(1672,1148544911525945506),(1675,69827377766429),(1676,945865335302799494),(1677,2576175541549621358745259415650348),(1678,68915560935102388437680260),(1681,53332153073729),(1682,135254360244374),(1684,815243901531111464),(1685,423386197419933718),(1686,1148538315932745878),(1688,140204712665245),(1689,1761476),(1690,47832447107091),(1691,1876178),(1692,51682885427238),(1693,140195182403647),(1695,129757943177392),(1696,563003285842878496),(1697,15101255887),(1698,15101313184),(1700,5839020087),(1703,1720453),(1705,29139205857302),(1706,53329870954518),(1707,53330676203540),(1708,1843233),(1709,140202632265903),(1712,1286277),(1713,571992890495352854),(1715,571992890495377430),(1716,562985691106394148),(1717,135255434215631),(1719,140204511650014),(1720,69825498636355),(1721,562985691240636445),(1722,8523538487),(1724,127558852304982),(1725,106115154387107),(1726,140202833731774),(1728,140203303493808),(1729,1139536612759666850),(1730,8523251547150365376678),(1731,1000287590675154024491852832804),(1732,463926291520200745),(1733,544991084745760809),(1734,15369650324),(1735,8818588628804915822788),(1736,68723033915421),(1737,139104060186781),(1739,139104999710877),(1741,1761413),(1743,1108003719927685270),(1744,5839020054),(1746,68723168157725),(1747,2089209),(1749,4161200181),(1750,8523276341),(1751,1148545463832068262),(1753,123709689569415),(1755,10773132750418941878293),(1756,4685936901221664596009),(1757,4686035998007800373303),(1759,727940178971584252433408524294),(1760,1761485),(1763,127557241962632),(1764,122406949266710146943524885),(1766,3557007382),(1767,563000534513369133),(1769,98531217871284160153518086),(1771,572025879535558743),(1772,69826371084375),(1773,83021651435585),(1775,16711606453),(1776,8523726935),(1777,77078319204407881946759340),(1779,745559),(1783,468429893160902701),(1784,2576128491667288936085707345477676),(1788,5839003656),(1789,122105418783588687242666013),(1790,572010485164728385),(1791,53332622811168),(1792,6510329936),(1793,69826371108911),(1795,53330676514864),(1796,6198813155830516449320),(1797,252559716987521837668862312452),(1798,8486529194685113376822),(1799,53330676531260),(1800,69825498456124),(1801,1876131),(1803,262463237744553761983627837444),(1806,1351813),(1807,1008926177124515936),(1808,139104194724045),(1809,262470492037476332790507159556),(1810,122105418783585388170838045),(1812,4058752127205888016406),(1813,122060220588179),(1814,454892702778335252),(1816,119687567288493311217205314),(1819,13960265861),(1820,8523538514),(1821,463922444504588329),(1823,15089914069593136472110),(1829,572024230267854903),(1832,16712007863),(1834,69827377856572),(1835,21104030009139818081447655068085469228),(1837,562985691240636452),(1841,571987392802971689),(1843,5839003668),(1844,571983915489803958286568579094),(1846,906210194384828244073138995238),(1847,441403896880578610),(1849,572025877991931983),(1850,563017030409134125),(1851,3837314625581896466439),(1852,15503482966),(1855,3726535066004918345748),(1856,454899300049461268),(1857,127558449938628),(1861,7181320242),(1862,140203236311206),(1863,125351507066948),(1865,436900846203625504),(1867,9408695262138332397718),(1868,454896551404675113),(1869,9408979019151762096192),(1870,1783483730917580844),(1871,119687567144360529008975916),(1874,9408974493560760926310),(1875,1842008535035191302),(1877,1148540514956050595),(1880,140204511649982),(1883,810733704968315012),(1885,98530332310453589293457414),(1892,9408708771837098868896),(1897,981897982156013608),(1899,67623992074276),(1900,14905446628856040955950),(1901,6198808639032118452264),(1904,21441953300487),(1905,129757473013929),(1908,15101313229),(1910,5838905373),(1912,5838708756),(1913,727940178971597763232290635782),(1914,77078245480481431196590214),(1915,436891497200328721),(1917,1148547661311639727),(1920,130856984641705),(1921,76471679389622843269824674),(1922,454899300049502253),(1923,9371981942711529709673),(1924,869299743725289634),(1930,63475837468670134038831197),(1932,490925348289396781),(1933,572024227247915055),(1939,67625804152854),(1940,454892702778236933),(1944,74356059200793093166407842),(1948,47832447057940),(1949,980486898419796451687397662752),(1950,3874280177923510427670),(1952,69826370846771),(1958,9408956494009484279928),(1959,631419546145666184945985667229),(1960,574473998380395573308752715798),(1961,1112516666678870180),(1962,8486529200182671515712),(1964,262474421489161483201370275844),(1966,722987208486467894123423760388),(1967,292768063793922065),(1969,270245116848013317),(1970,1148524020133961863),(1971,65894242622850078675615876),(1972,586853704731351957705168593062),(1973,65894242622850079749456006),(1976,53329065590801),(1978,17114603739),(1983,1148557008704118946),(1984,9371765736939972976680),(1986,31435871794158843229233184),(1991,16712122537),(1992,139101174349986),(1993,122105418783588687511167017),(1994,9408979015856448528546),(1995,1148557008301383861),(1998,2068969203677620443952951140073476),(1999,35736879530001),(2000,2150098845719558045365482201071620),(2001,47832447057928),(2002,1794244),(2003,14429757573),(2004,9408884439714383716527),(2008,139099899183261),(2010,35736074240020),(2011,238718270792957957),(2014,1035953269896061033),(2018,1035953269560516713),(2019,16980402364),(2023,307042075775556673538286297134),(2025,47830903455763),(2026,2150185501824687082370019671310342),(2027,139100369043618),(2032,15101075601),(2034,1107986675685154966),(2036,4095636590559383044100),(2037,1148557006019682466),(2038,4464598510126361813012),(2039,1139548711078707320),(2040,8560329651540653170743),(2042,15504023716),(2046,1859732),(2047,70126220757662195010773079),(2048,53332152852509),(2049,1008911878170869847),(2050,56628540252201),(2051,115452747898933),(2052,792726454291169416),(2053,463901001746030614),(2054,15503483006),(2056,950363987329343654),(2058,436896996301971476),(2059,463918594066391081),(2061,105009669398583),(2063,436896996302069777),(2066,139650796011693),(2070,436884901539848214),(2079,9999933505),(2080,936844939492425863),(2081,1035913683048079393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22443018a891079 0x38b20b6c65302da 0x264c4c480ad815a 0x262c0568994845f) (w 0x2d52056c22f02da 0x32bc0b6cc5313a6 0x176430e85b70b62 0x238447588e90c4e)) (q (w 0x3ef405688f511e6 0x2a1c06685be815b 0x18743808bc71c5a 0x25cc4ba873b03c2) (w 0x2b44be897f11ce 0x3ef41878715064e 0x2b8c63b85ac815b 0x7843438a250492))) (q (q (w 0x239c4b989750e76 0x3367de897d12fe 0x2b8c04f873b1805 0x314c1cd8254845f) (w 0x684343887d09e2 0x8bc4c986270296 0x1d45128a9d0022 0x8be7de81e10492)) (q (w 0x2b8c04f8ccd1919 0x1d411789a7132a 0x440f08a250492 0x76c124422f9f7a) (w 0x314c6488b5500ea 0x17542db85b1195e 0x1cec31385d90fd6 0x251c4c4898b1302)))) (q (q (q (w 0x3ef400880cd045e 0x16dc2d8816c83b7 0x189c2ec861d0392 0x23cc47088eb11d2) (w 0x4406681db11ea 0x2b41b782091f7a 0x18401c84310122 0xd242b8872b007e)) (q (w 0x2b62db8e568123 0x3362738ed91385 0xe4a0b6c6f91a01 0x7845fb88b501ce) (w 0x8be1e287d883b7 0x2dc211ac16d0661 0x61400442558846 0xa166208884830b))) (q (q (w 0x27ea158c50f0f25 0x78465c405d80ba 0xaae15586c6859f 0x29b216cc5c90909) (w 0x15cc1a942df8782 0xbbe1a48007069e 0x340211ec3110479 0x10144844361952e)) (q (w 0x14c46d98f6a86c7 0x647b3436d8a7a 0xdc676d88f286df 0x27740818e1d1549) (w 0xdc61b888de8727 0xe7e49683c71119 0x2af21d0cd0f12c5 0x7c1b743d5983a))))) (q (q (q (q (w 0x223461a892c86df 0xf961048dae87bb 0x1d7a1f4c0eb0279 0x2220fc3cb1e32) (w 0x2140e143818702 0x5dc1cc8d09179a 0x1c1c2b4876b1426 0x2ad45e0872f0e06)) (q (w 0x34fa0bbc7af0d26 0xb2e165827b0d8e 0x1bc452d825b0989 0xb2c372425b8a92) (w 0x280403e894d04b6 0x59c3838d090a3e 0x279c0bb872f1782 0x10c3498ba1156a))) (q (q (w 0x101c645416793de 0x12ec2af836c82ef 0x96e23d8b3d1a6e 0x15a2165c5e91da5) (w 0x221b6c747008a 0xdfc004442387c6 0x10d677a8e3686ff 0x1c8c0aac1550ed5)) (q (w 0x22843a280e111ca 0x2b8223cc04311e2 0x120647985bb0b8e 0x23ca241c7f10f09) (w 0x34a42b444858ca6 0x38c23c84850012 0x11e4240855b0e46 0xc6c479448191ea)))) (q (q (q (w 0x23d424088e508f2 0x1d7c18b8c6288f3 0x41c5dd834f139a 0x278c10b84871a5a) (w 0x1aec4748fbd0392 0x23c421888ed0d52 0x22841c8828d0086 0x35bc475878507f6)) (q (w 0x1c8c3a587810d92 0x72c15e8e168903 0x6240148e29062e 0x6840888c5f183a) (w 0x23b4470866d0c3a 0xd120c4c04311e2 0x7ec157817117de 0xf9c146818911d2))) (q (q (w 0xe4400481450606 0xfec2b085af1142 0x1b246b788eb0f0a 0x1204391874b0f02) (w 0x5164408d3111e6 0xfec0a28c4b1399 0x1c8c2b0874b0f0a 0x5ec6818b14828b)) (q (w 0x4440d0813d01ce 0xf9c04b827f0e46 0x26d204bc8a10722 0x25c76986d91382) (w 0x25204bc881028a 0x181204ac1bb061a 0x17cc76981a10222 0x2204bc0970bea)))))) (q (q (q (q (q (w 0x11e404b41459e2a 0x1ffc26b409791ea 0x23cc47685d30246 0x23d404b88e51a62) (w 0x55204bc4791102 0x48e39287451142 0x5564a9811309ad 0x237409188f311da)) (q (w 0x132c0ba41718ba6 0x20e40938b411486 0x22842ad8a891ac2 0x31fc41c418991ba) (w 0x243cc81271eca 0x23cc21288810ca6 0x48e46e81890246 0x23920c4cbf30011))) (q (q (w 0x23d404b812302e2 0x116c1f18388812f 0x29dc3eb412388b2 0x3b4c2f5861282e3) (w 0x7ee5b086190a6e 0x131c1548b7d0011 0x110c22386ef139e 0x1b641fd84210892)) (q (w 0xaf60c985491afa 0x27bc2f586051da5 0x44437488e5057a 0xe446e81fb0326) (w 0x228447a809711ce 0x2c0a04bc04311e2 0x237404b88e516b6 0x7ee02188f10072)))) (q (q (q (w 0x277c77484bf11e5 0xe446e80970832 0x27ba15ec04311e2 0x350c0fd82bd0596) (w 0xf400441fb83f6 0x28b446e876b1462 0x2c0c39c806111ca 0x1dc44d6877911e6)) (q (w 0xaf604b804311e2 0x24433e859b00b9 0x1fac1fd88dd0a4e 0x1dc445082bd1902) (w 0x239c2ec804311e2 0x5642ad809703f6 0x23940aa8b0280bb 0x10c47888ed00ba))) (q (q (w 0x25c0fd88e70bb2 0x2460848dcc80bb 0x26820d3c5d9034d 0x3fc70441fb9792) (w 0xb2e2e98154857b 0x12942518c0b13c5 0x19f450f43e3890e 0x26d45008ed287cf)) (q (w 0x1232221ccf90ab6 0xdc40b744478a06 0x5dc00481011102 0x67c21884190ea6) (w 0x5de61c800882df 0x5bc224c05d11bd 0x4be202812e82df 0x4ba23ccda711e9))))) (q (q (q (q (w 0x25c46f88ed11c2 0x404004416f82de 0x1d4c1b883c10203 0x9ac46f448191be) (w 0x11e402184810086 0xc8c004448191e6 0x12161e089d48647 0x2a9439a86371a39)) (q (w 0x1c54383856f0726 0x16c430344918ad2 0x23741ba84908927 0x10c46f800912ba) (w 0x237c61184788923 0x329c47284910086 0x1d9223cc8f30902 0x2c2c3d544818d56))) (q (q (w 0x399c4724491877e 0x25c30788df0bde 0x3844cd44958ee2 0x6ac0788c888947) (w 0x34041478ed6894b 0x12ae1de84ab087e 0x220f6c1ed0011 0xd0c004433f867e)) (q (w 0xd061a080088687 0x221bac3750011 0xd1400443e187c2 0xd1e1a38008868b) (w 0x22082c32b0209 0xce400440fd81fa 0x40e08180088673 0x2219dc33b0011)))) (q (q (q (w 0x7cc004437d86fa 0xdce1b9800883e7 0x2218fc31f0011 0xf6c00443218642) (w 0xe36195838c87b7 0xe121c4c32b0711 0xcac1c343858656 0x8161958204870f)) (q (w 0x22103c32b040d 0xfbc00443f187e2 0x12fe566800887df 0x22265cb8f0011) (w 0x2b6c00444d1974a 0x139658d800889af 0x2eba276ca8d0011 0x30dc00445018656))) (q (q (w 0x14664ee80088a1f 0x2228fc9f10011 0x316c00443ed87da 0x148e5ae80088a43) (w 0x22292ca2d0011 0xcac23345319886 0x14de63f800888cf 0x2229ecc950011)) (q (w 0x28dc00445479a32 0x15ce63e80088acb 0x222c1c9370011 0x3b2400445859e62) (w 0x166e62880088b2b 0x2207cc0f90011 0x3e5c004447f88fe 0x8c619582308b5b))))))) (q (q (q (q (q (q (w 0x3da22d9cc2f0011 0xcac50245b58656 0x17367eb80088b7f 0x222f6cce70011) (w 0xcac75b46059bbe 0x186e54a80088c27 0x2205ec0bd0011 0x289c00440ef81de)) (q (w 0x18de7b280088c53 0x22121c32b0485 0xcac1cc43a7874e 0x4c609880088657) (w 0x221cccad10011 0xeac0044641959e 0x196e58080088757 0x220b5c16b0011))) (q (q (w 0x7fc00440418082 0x92e125800883ff 0x22054c0a90011 0xe4c00446779a1e) (w 0x261d080088727 0x259a1d0c4c7122d 0x112c77d42fd85fa 0xb442f6444b9696)) (q (w 0x1ac0738f0114d2 0x22e40a0813d1b9a 0x6fc44681110612 0x284c01c89170326) (w 0x6fc3fb83a08bdb 0x17b41be8a130326 0x3eda2f6c03911ca 0x1fdc198467981e6)))) (q (q (q (w 0x8ba340c3af07d6 0x156c301422f876a 0x190e6b086428d0b 0x1712350c0e91fa5) (w 0x2e52350c6a112ae 0x358444c46af88fa 0x846e0808a8d7b 0x34cc04d84688117)) (q (w 0x156c544872b1b36 0x8a045cdc10116 0x16442c58021008a 0x1c0c6a78613020a) (w 0x163a022cdc10ab6 0x156409580470096 0x17a42d740478c72 0x11a42c8815309c6))) (q (q (w 0x12e02387030256 0x12642c88b87003d 0x26c2c389ee8137 0x353c2b3804b0137) (w 0x3704045855b008e 0x17a402281728097 0x186c06985910046 0x6e0258dc10036)) (q (w 0x1cc2022cdc10135 0x38b406a88a105b6 0x234c18883871082 0x20f442a8469109a) (w 0x1c743918567008a 0x39c04581590ab6 0x6c07d81771ac2 0x156c00d80fb008e))))) (q (q (q (q (w 0x156c2b48dc10116 0xc5c39d8d1a8037 0x11e1848ee2808b 0x12e6958f510af9) (w 0x12a00ac0151c51 0x22e08c82870ee6 0x25204dc2951575 0x17cc3c040958a7e)) (q (w 0x1622069c7230e96 0x37fc40d412b895a 0x54e0798133157a 0xd420b9c01b122d) (w 0x18ea090c20f0242 0x83e23b86b90d12 0x1ad41e081e31259 0xafc15d877712e2))) (q (q (w 0x1e744b38c3b108a 0x2894016804f17f6 0x24fc45c8969049a 0x37bc18983150df2) (w 0x13bc50a8917066a 0x78471686fd0c5e 0xb64728fed0ce6 0x25c2143c3090ff9)) (q (w 0x1cda19acda71c22 0x3d4c39744778d1a 0x1a340c684770676 0xf0458e447788f6) (w 0x156627886b2895b 0x11522c3c5ff1439 0x10c496459185ee 0x17a6021896c8b5f)))) (q (q (q (w 0x1cb433882fd0ecd 0xb0c53a42fd91ca 0x7842ac4639857e 0x15661368ae30d4e) (w 0xede1db83c910e9 0x2f422a81ed0e2d 0x2f6184837d06ae 0x18b450a81f91705)) (q (w 0x23a0fcc61d0cda 0x144405c80b70352 0xbac66884bd19ca 0x1e743f187a5102a) (w 0x214c062879b157a 0x20c042807d10d6 0x7940f3826100d6 0x1a5405e81f903b2))) (q (q (w 0x278c10482170432 0x22e4336861d0392 0xc2411d8917127e 0x259c36d86c9125a) (w 0x15746c6408f8da6 0x2de2ee80e702d2 0x11640c98111027a 0x245c18882a50a6a)) (q (w 0x12d411c828a8173 0x23c4b280b906fa 0x22e436c86d30db6 0x33fa047c92d0612) (w 0x1aec29389630e2e 0x1a2c37586f10bda 0x16540c983090476 0x1a5456040b99172)))))) (q (q (q (q (q (w 0xe8205ec59b0612 0x7b41f0834701ce 0x16540c9837d017a 0x168205cc0b91172) (w 0x86c378886b0a4e 0x149c70040bd8d2a 0x171c05e421b8b8e 0x2e418882a50f0e)) (q (w 0xc2404785ed12c6 0x23e48b892d0476 0x6ec34085010a69 0x1cb41c4845b08aa) (w 0x1a2400440b9922e 0x16c40a940bd8bfa 0x3dc4294896f01d6 0x2e4435868113f2))) (q (q (w 0x1154472893f12d2 0x2f4188872d0712 0x1e1c2e386090c0e 0x2e648b88e5056e) (w 0xa9435d83110ced 0x48c44640bd8e2e 0x2f405c8193035a 0x1bc448b86ef0e5a)) (q (w 0x22340358ac88173 0x21ac0e081230186 0x151408884ff0d86 0x1bbc472872d0f0e) (w 0x2e605c8963122e 0xbbc4b2862b0c59 0xa3435d86fd0222 0x2e41fd8717054a)))) (q (q (q (w 0x19ac472891712d2 0x2e637786a90de2 0x86c4b185430a89 0xe3c00440bd8f0e) (w 0x1b0c435854f1b56 0x2f41fd84270222 0x259a004c8e5122e 0x245c45c8d11060a)) (q (w 0x2405c40bd91ca 0x4447144009817a 0x1b6c4b382fd0422 0x239400486c90da6) (w 0x264968917011e 0x2232047c0b713f1 0x73405bc96f0ca6 0x2d2c05b40b996f6))) (q (q (w 0x21aa05bc8b9175a 0x23e05b808f0172 0x2e647286710459 0x1fdc0a182410059) (w 0x25945cd80b9039a 0x2dc22c8193011e 0x1b4c4b385830ce2 0x1c9421286c90db2)) (q (w 0x13347b8402d91ca 0x21ac29485b100ea 0x73408e86090c0e 0x194c22c888d0326) (w 0x24fc4b48583016e 0x78c4728725084a 0x1e0c2e3896f0e72 0x22e4016878715ea))))) (q (q (q (q (w 0x17da016c725084a 0x1b6405b83ad0b52 0x2ae4192858314a2 0xb46238d110606) (w 0x258c39284251172 0x39c6c6822c805b 0x2394338886b13f2 0xebc547844a811f)) (q (w 0x22e40e6821b16be 0x171c5e1888d084a 0x2e4047803e8173 0x1c346ad82f712c6) (w 0xb436d87830e72 0x23e39284250072 0x25bc04781e312cd 0xb413d86db1d36))) (q (q (w 0x2449680391172 0x1b6c5d888a6805b 0xb41438585016e 0xe4212872512c6) (w 0x17a449688b90012 0x32044b14009925a 0x23e6d68916805b 0x1bc205bc1930285)) (q (w 0x41205cc6170176 0x15bc388855f15fe 0x2ee344847b0ace 0x83c03e8dc7003d) (w 0x1c442ae846708da 0x384c2b38ae50b56 0x2ee05d868908f6 0x2f600f85330c19)))) (q (q (q (w 0x3bc709846d0acd 0x17a091c47b0176 0x146205ec0bd0a7e 0x48a0f1c47f0e22) (w 0x2ec0f1847b017a 0x44448b40bb8d12 0x3e9405d40bd8226 0x15741b740bb88f6)) (q (w 0x19c33d41238abe 0x2acc58b82f480cf 0x3cc2e881191a72 0x19c4108801483c7) (w 0x1c143d440158232 0x86e5258782841f 0x1a8a116c1190271 0x3a9a11cc5c501d2))) (q (q (w 0x51a143c6a316b2 0x174418041479bce 0x7ee0fd843a854b 0x23d2175cb0d0891) (w 0x2ed446f42f597be 0x2394581805d05ea 0x2c6446f42f58036 0x2394581873b00ba)) (q (w 0x39c24a42fd8036 0x27bc2f58ed3141e 0xbd417e88f50a92 0x23b42e7815485eb) (w 0x55617a88e71606 0xa40a080510f39 0x16c426781130afa 0x23b44a986071bfe)))))))) (q (q (q (q (q (q (q (w 0x237c0db8b0311c2 0xbd447382eb012e 0xbd447385d302aa 0xbae29482ec82ab) (w 0xbf617a865311cd 0x23a2180c7b111bd 0xa46c680c50f92 0x23ac08382bd1072)) (q (w 0x1f943428b1501c6 0x23942ad88e111da 0xbac17040c582aa 0x171c24986091bfe) (w 0xc043cb87db018a 0x242421f82b50956 0xf0417e8881036e 0x23d404b872311be))) (q (q (w 0xbd447388e111da 0x161a04bc15511ca 0x16dc2d88295063a 0x34040db8f1b087e) (w 0x31639d83c113aa 0x314a15ec5cb0925 0x308c46f42e18bb2 0xbd4473809700ba)) (q (w 0x5540bb88e4812f 0x141c6204097812e 0x1d8439e860b0162 0x22041b882eb8b76) (w 0x17446f81b7012e 0x1d4c17a88e711c2 0x238447681a6812f 0x17446f82f511ce)))) (q (q (q (w 0x5d42f9836c80bb 0x280445084430932 0x23942ad809711e6 0x17447a409782aa) (w 0x329c478405d812e 0x1c643db409780ba 0x27bc47384791142 0x23720aac05d11e2)) (q (w 0x25c47284e104a6 0x174478804311be 0x27bc473815511ea 0x1dac19c8568812f) (w 0xbd6381870702ab 0x10c4f38ca5070a 0x329438f805d11e2 0x26b217ec05d11e2))) (q (q (w 0x25c2e388f51f02 0x174478804311be 0x283a180c2fd11e6 0x17c42f58ed302de) (w 0x23cc04b88dd0602 0x23c417e847911ce 0x174478825300ba 0x25e02c87a080bb)) (q (w 0x2a4a0b7c3b11665 0x203c66842fd851e 0x2c4c3bb87cf0dea 0x31dc1598b048603) (w 0x105c10a8a748567 0x29d402a89cc842b 0xc1614d85f880ab 0x1f345b18b611831))))) (q (q (q (q (w 0x38402189a486db 0x11b21b7c01b12e2 0xcac383855f086a 0x25545788a0f1402) (w 0x3dfc5d68f750dc6 0x23444f28d310a3e 0x22195c0430e8a 0xdbc19580e10862)) (q (w 0x2a9c4b6432b8036 0x2cec39c801b0656 0x27121b8c5250e06 0x5a45ee85c7017a) (w 0xcac1a4837101c2 0x11d429287470036 0x16fa1b8c4fb067a 0xb442da438f967a))) (q (q (w 0x1dac010844d175a 0x1abc3a38569020a 0xc245b685fb0246 0x284c4ef8695008e) (w 0xe3c4f7854911a6 0x6c19587710882 0x402c4c842d186e2 0x23c05e80e10462)) (q (w 0x6c19583490086 0x23e168805d06e2 0x273a168c79d19a5 0x1e6c066432b881e) (w 0x178428a40cd9536 0x1cba1b8c5090d96 0x259c18389e705ea 0x24b42038691156a)))) (q (q (q (w 0x285c39742f5811e 0x17217ac69105ea 0xbd617a830782ce 0x1a4417a8e51122d) (w 0x1cdc38f838485eb 0x8ec348838f8e5e 0x1cc0a143a18862 0x3365e380cc80e7)) (q (w 0xbd44b184770309 0xebc19a43a18742 0xbd44b187030ed6 0x16bc1d0805d1f1e) (w 0x23c064891685eb 0x32dc2a289ee866b 0x24b42038a388743 0x35ac0fa43ad866a))) (q (q (w 0x1d1c23881690e92 0x1dac19e86a90e06 0x64c1d6876f1f8e 0x25c44b28a1313be) (w 0x5a605d89170742 0x7ec1178c770fe5 0x30f415e8817099e 0x25c20dcc73b0372)) (q (w 0x99c02e41fb8012 0xcf6211834684cf 0x21b217bc2f708b9 0x65e0cd888f032e) (w 0x1720cdc26300b9 0x1c2c6b7426394d2 0x387c1d0c5f50dbe 0x2f4c07b867f09ee)))))) (q (q (q (q (q (w 0x1b4c06988bd1a22 0x164c4cc866881ef 0x270421384250e16 0x17d424e8cf51ade) (w 0x387a1d6c7210da6 0x3dc06983ad0aae 0x258a07bc8bd0da6 0x171c21289192036)) (q (w 0x387c3a58d6f01ee 0x22f42ab8d1107ea 0x33843ac8e1e81ef 0x1d2c45e8d11164e) (w 0x1b4c39080f70f06 0xff443a40f78cfa 0x82457e43ad8806 0x46432f8661090e))) (q (q (w 0xd4c24383e48793 0xf2410783fb182e 0x83e39086d30232 0x28221b0c1e106c1) (w 0x108422c43e58176 0x10d67f7876a8843 0x392c220c5130f25 0x12221c6f915be)) (q (w 0x13421d84a5056a 0xefc0a1813d087e 0xdd452a400581e2 0x5f6049817c86eb) (w 0x22620ccc1b70331 0x38444644498356 0x1aac28587488897 0x116600d897e889b)))) (q (q (q (w 0x133a22ec0e1122d 0x173c11cce310472 0x1cf43b2860709d6 0x6b402e860b0ec2) (w 0x6c44544678b76 0x11e66c4818488ef 0x11fe08c8d590281 0x21747f0838b07ed)) (q (w 0x20f40bc847f00ea 0x117c418872d1c26 0x1d4c1a4846900ba 0xd4a23fc8530232) (w 0x8446d3884d080e 0x2ad40218857115a 0x214c08c847f11a2 0x35f223fc46900ba))) (q (q (w 0x23c42a44958f3e 0x11fc42a44998192 0x11c02189590072 0x1264423847b0d8e) (w 0x11d400d846904fa 0x6c5da8852808f 0x9f62348047115a 0x27bc5ef85eb09c5)) (q (w 0x55223fc47508d2 0x59c3818707071e 0x234465289e70d22 0x213413e88d501c2) (w 0x11c00d885308fe 0xebc3b7404788d2 0xc2445681b7087e 0x11a4023888b05b6))))) (q (q (q (q (w 0x55434a851c82ab 0x215c3a486a90506 0x235441e847108d2 0x215c23c805d08d2) (w 0x214c32c883d08e2 0x11a446a80471116 0x3f120aac4691cf2 0x11a20b3c66b1af2)) (q (w 0x165c249427d9cf2 0xbb43ee87ed0507 0x6dc0f486a5087e 0x42c019879c871f) (w 0xaf40a08143099e 0x98425786f288ff 0x1a540e987a70612 0x3aac2c4449988d2))) (q (q (w 0x6e41f188d90e46 0x332c21f838f05b6 0x126445681b70d4a 0x17435486ab08ea) (w 0x2e0c23c8ce30532 0x59c13e88570c3a 0x11c422f883102aa 0x20f4023888b08d2)) (q (w 0x2f020aac8530ab6 0x11e402e427d8d26 0x11c445847104fa 0x234455a8857107a) (w 0x556234885302aa 0x40342ba8e730e85 0x231414d86ab0df6 0x2cfc49589150c5e)))) (q (q (q (w 0x4054290427d83c2 0x119c012429981ce 0xa641a283af0846 0x211c13e803f10aa) (w 0x20c4021895901c2 0x7543d3847108be 0x11c445883d08d2 0x2e5a13ec23b02aa)) (q (w 0x174414cc5ff057a 0xb2c423429b8e76 0x222c0aa883101c2 0x362432d42bd808e) (w 0x213427088a90e3e 0x2ad43488da710ae 0x9f445682bd11a2 0x222c41e846908e2))) (q (q (w 0x217213ec155008e 0x1ac04281190c46 0x1a546bd826110aa 0x11a40e987a70612) (w 0x222c0aa827d00ba 0x3a5c45442bd808e 0x74c0ea81070232 0x504035900883ab)) (q (w 0x1aac14d88d903aa 0xfec16d8295056a 0x1a943a68e0715ae 0x211c15e88ad036e) (w 0x11c422f883101c2 0x20f423481d30f4e 0x1740aa80471116 0x369c46c429584fa))))))) (q (q (q (q (q (q (w 0xa6e234829511a2 0xaf642a84e11159 0x11c44586970086 0x234413e805d02aa) (w 0x9f614d8469052a 0x2e147e28da711a1 0xaf214ac66b11b2 0x19bc021805d0d2e)) (q (w 0x11c4458ab510ae 0x9f414a8155107a 0x3ffc454429b88d2 0x3f14339805d1fe2) (w 0x19ac14a829b12b2 0x11a441e815504fa 0x11e23d80471116 0x1c1c2b341559a66))) (q (q (w 0x11c31a88d1194a 0x2c7a13ec84702aa 0x11c2b3429581ce 0x17213ec27d08da) (w 0x17bc2a2429b8d2a 0x75e0eb8d82857b 0x90a0a8c28902a1 0x6fc1cc42438d3e)) (q (w 0xe3e21385908513 0x92a1ccc31f0c81 0x3f9412c424b83a2 0x86e392821a84b3) (w 0x35a1f1c69919f9 0x1a6c53e40d781b2 0x109e34c8c1081b3 0x532233c461177d)))) (q (q (q (w 0x384c12d414d88c2 0xace15c82b284b7 0x69211ac3c10469 0x19b431e41a58ca6) (w 0x2e62a780b88573 0x72a1b8c48906e1 0x76c58e41cb8c3a 0x1186349805c83b7)) (q (w 0x17217dc2fb00b9 0x7bc02e42ff85fe 0x7b60f6805c83df 0x172178c2f100b9) (w 0x1a2c02e43098612 0x11c633f805c88d3 0x1721bdc37b00b9 0xdf402e437786ee))) (q (q (w 0xc2e185805c86fb 0x172179c2f300b9 0x1fc02e4085810a 0x1e603c805c80ff) (w 0x17203ec07d00b9 0xdcc02e41f383e6 0x886110805c86e7 0x172111c22300b9)) (q (w 0x8a402e422b8456 0x7c60f8805c8453 0x172041c08300b9 0x89c02e425784ae) (w 0xe061c0805c844f 0x17212fc25f00b9 0x99402e425d84ba 0x176130805c84cb))))) (q (q (q (q (w 0x80a11bc23b046d 0x8ec10242038476 0x98611d838a840b 0xe32043c23b010d) (w 0x8ec1c4438b8476 0x8ee11d83848713 0xfa21c2c1b70d41 0xa445b2438d8216)) (q (w 0x303a148c43d0876 0xc2413243e98b62 0x11ee114866488f3 0x12660238803163d) (w 0x127614d80851069 0x6d425b806b0931 0x3a0c70f849d10ba 0x134c23580470536))) (q (q (w 0x18fa24cc4d909be 0x5b46b444af88d2 0x2c4290856a82db 0x6dc30385cf0b92) (w 0x9f4236814508be 0x20f2058c88b008e 0xb2c42941458176 0x20c405d82050932)) (q (w 0x81613e888b03a2 0x11b63928bb106cd 0x12d631c82170ca1 0x11ea0a2c6730289) (w 0x59c24c447b8e52 0x11ac32f44b78ae2 0x213423786d3170a 0x1d441380ca897b)))) (q (q (q (w 0x2f1c2398cb5100a 0x171c3f28857167e 0x784355875b0c0e 0x2ec41e8b1d03b6) (w 0x256413e81451536 0x123415c40cb994e 0x7e4407884908fe 0x4543f78c3d1996)) (q (w 0x21540a1814110ba 0xddc03580850c3a 0x20f412f805d10ae 0x7440e981671af2) (w 0x117c24c80bb0536 0x256413e85711062 0x6840658309194e 0x11c425e405d9082))) (q (q (w 0x3ac2db8e22822b 0x332c3628fd5011a 0x45442b861d0396 0x10fc70782b50506) (w 0x814257883d096e 0x32c062884d0e46 0x17f402e81b70782 0x11bc023883108be)) (q (w 0x11dc653895904fa 0x174776885280bb 0x15ba012c8d3004a 0x11c0128841207e) (w 0x116a012c05d10a6 0x1bfc73b40c586ee 0xb2a065c32f11de 0x174429827d1062)))))) (q (q (q (q (q (w 0x2c72012c0251116 0x1564173405d8cde 0x3ac3cd8abd0f8a 0x2d6454d88451292) (w 0x4520b3c3c1050e 0x342405c41158e42 0x12ec6c784b1010e 0x1a444f385490702)) (q (w 0x21e55a8025008e 0x21046d38dbb1099 0x222a05cc27d0086 0x21e2b880b9010e) (w 0x21c42a80250c09 0x329c429408792b2 0x110a043c959010e 0xd3c1a98317057e))) (q (q (w 0x45608a884c8173 0x7460aa8d7510a5 0xdcc23d83f708d5 0x7460e88855007e) (w 0x5143368857022a 0x9f43a9846f0cd6 0x7420a2c087004a 0x9413e875308de)) (q (w 0x74608a8471010e 0x21020e9c467131d 0x316442a803f033e 0x36dc0158143040b) (w 0x21c0aa8853004a 0x5341028cb48507 0x41418b830142 0x1f9c3e1880103a6)))) (q (q (q (w 0x94418845f102e 0x1cec226861d13a6 0x5140e8885706e2 0x21c0aa885304fa) (w 0x254c08c8cb08003 0x1c043668579135a 0x42a98dd90bb6 0x94418873b13a6)) (q (w 0x5140e888570c3a 0x60aa885304fa 0x74e0aa8de710a5 0x222c0da844d031d) (w 0x121c24e885d1d06 0x1be437f831913b2 0x74c14d80471062 0x21c13e81d110ae))) (q (q (w 0x63e0aa88530232 0x3ce461e814d0f19 0x3a0c42e888b036a 0x117c2438489093a) (w 0xa6c01280471062 0xd4410b8b5703a6 0x74442b8119031e 0x554429827d028a)) (q (w 0x11344f682b8829b 0x2cb4793857d0a26 0x20c422f8119029a 0x74442b800103a6) (w 0x554429827d028a 0x3a0c0584001810e 0xdcc42083f708d6 0xa6c0008855007e))))) (q (q (q (q (w 0x9413e8753008e 0x60aa8853010e 0x53644f84a11d05 0x20c40a682cb1115) (w 0x214c13e8753008e 0x213439284bd02aa 0x37e4420414d90aa 0x214c012812d09a2)) (q (w 0x119c5c1412d82aa 0x10fc04682450b6e 0x1a9416c81410052 0x2c41cd879f03aa) (w 0x94418845f1116 0x554429827d028a 0x2364208001010e 0x21c23584950941))) (q (q (w 0x1ac09640b182aa 0x2342a480b10966 0xfc42b8841033e 0x11c426814d0cfa) (w 0x215441e8087004a 0x154c4a987d4811b 0xdc422688171be2 0x9e43eb873b0c3a)) (q (w 0x13140358c5c8163 0x62a023c67d008e 0x11c44585d117d6 0x1f6442880b110ae) (w 0x67c273831d1cea 0x20c422f803f1082 0x21c0aa8853004a 0x9f439d88550002)))) (q (q (q (w 0xd4a023c83d011a 0x22dc046ce3b1a76 0xf22058c1190422 0x215c36987210cfa) (w 0x214c000846f0162 0x39d405c40b182aa 0x2e639d84071c96 0x213400a871b10ad)) (q (w 0x21c0aa88530162 0x19f4045412d8002 0x22e42b815510a6 0x39542de830518c5) (w 0x1cec355850b09ba 0x7744008c6c829b 0x37c43f386ad013e 0x376465785e1029a))) (q (q (w 0x4b420b84110116 0x2c442680150172 0x51400080470232 0x9f4012883108be) (w 0x20f4043815510a6 0xdf402040018176 0x22e50c80cc808f 0x2c6184829b04cd)) (q (w 0x1d443c81c10c31 0x234c44d8cc30a92 0x268c023896f12fa 0xac199412d93ee) (w 0x5520a2c0f3027e 0xee01d82570ada 0x30b20a6c37708f1 0x7bc78441558a92))))))))) (q (q (q (q (q (q (q (q (w 0x63e1bb819b1b0a 0x3c41df8f630009 0x256c4cd80058356 0x7463a38d96836b) (w 0x190a0e9c37d08a9 0x7562ad85691512 0x816114837716e9 0x2be2122c1010679)) (q (w 0x1bec08c89d90c96 0xfec38989b084af 0x39a4083836506d6 0x7aa13cc7290452) (w 0xc4c57183310066 0xce3df87cf0772 0x3fe07f80fb0001 0xb420f7c1ef04b9))) (q (q (w 0x4fa13ec6730526 0x31202bc05100ae 0x3bc44540c5884a 0x178c0ba40ef8a6e) (w 0x222c6928c8f064e 0x11d443487b90b1a 0x2a2439588bd08fa 0xb1467c42838ab6)) (q (w 0x3dc49742939ac2 0xae633984ac81ef 0x31ca162cda712f5 0x30fc36486fd14f6) (w 0x198a168c2110cae 0xcda173c49b0456 0x3d0462f430588e2 0xa0c077432f8832)))) (q (q (q (w 0xa2c192818e81df 0x66c17d82f1040e 0x63e238822904ca 0x3ba08dc11b1f41) (w 0x3be2ad8a890176 0x15b41b482cd046d 0x99217dc327024e 0xc961b2836b085a)) (q (w 0x32a199c2ff04cd 0x11c413240cb83c2 0x19cc51243378452 0xdc01a8a14867b) (w 0xde1dc8b32806b 0xda62bd850d0af1 0x66a1cdc72514a5 0x118439b419b864a))) (q (q (w 0x1ab40f2862c864b 0x18b419687628793 0x387a1fbc6fb0dee 0x18448c44118be6) (w 0x9640328236885b 0xc2462383030736 0x8de2128455071e 0xf841ab82210731)) (q (w 0x32dc20887b684b3 0x7dc391809d117a 0xddc11b409d92fa 0xc0e21281cc846f) (w 0x1f414d82270299 0xa6c36982e68733 0x33541898e2c85cf 0x1b6c110846c8823))))) (q (q (q (q (w 0x116e05d88be8887 0x1bba1c7c501071d 0xabe36082af09f2 0x131a22fc0bb1315) (w 0x2ab4163446b8342 0x264c6d28892858f 0x7c00c800088db 0x1b0437740198046)) (q (w 0x17ac00c401f8a86 0x2d846a280238be2 0x11de0f684be88df 0xeaa23cc1f30685) (w 0x4a61b982270252 0xeae1b983ef08ed 0x1c20281110521 0x32dc00c42918692))) (q (q (w 0x11de64484a687df 0x226a23fc5991cdd 0x67c14841b5836a 0x2d2a24ac98d0913) (w 0x8de21282370886 0x8d601b83e30469 0xf8c3e081eb02d9 0x3cc25587b11d3a)) (q (w 0x1f741768c3d046a 0x381c21d82b50066 0xce1e081b70956 0x348c66c84e9028d) (w 0x7ae6768e9c82db 0x18740e5848d1b7d 0xcce0f68332846b 0xa861ae82a104b9)))) (q (q (q (w 0xc4462f82e508d5 0xf8e6ff814685cb 0x7c435d812b04cd 0x642f985610722) (w 0xa6c1848d810bba 0x18c4379412b8e46 0x7142a68085017e 0xc246c0812b015e)) (q (w 0x2dfc03440af8536 0xd5c36d8ac10de2 0xf8421184fb0a46 0xaf417f801e80d3) (w 0x198438587810436 0x11c436987210452 0x814389847a803f 0x34c1d080188257))) (q (q (w 0xc8419f421b8da6 0x1f4041811485ff 0x11c4593821a822b 0xfba10dc3090da6) (w 0x3ac229433f8696 0x4445b480290282 0xc440d0846b1b56 0x10f47c9843a8697)) (q (w 0x1c3424382d08723 0xb46391858d0b16 0xb421d0c4891275 0x8f2168d00b020e) (w 0x101410589cd0236 0x46e18881211622 0xbbc20784150fa5 0x25d409889728243)))))) (q (q (q (q (q (w 0x87a098c6710ce6 0x784512824d0576 0xc6406383508417 0xf9c33e82c6818f) (w 0x87e2a486d31d62 0x93649284251275 0x59a163c3b918e1 0x6dc70384ab05ba)) (q (w 0x330423b8d5682cf 0x1eda177c1b70622 0xf1c17543518e46 0xfbe6b9888e85d7) (w 0xe7453683b105dd 0x7400042ef836e 0x221200bc021002e 0x262200ec9190ca6))) (q (q (w 0xbaa010c99313c6 0x1ac12e41b18362 0x122448c42eb85b6 0x290c0ba444392ee) (w 0x5c6b082931452 0x226c4a089aa88a7 0x2212235c9251276 0x28ea23bc88706c6)) (q (w 0x10ec1fd87611226 0x11ee2dd83cd036e 0x3b46e783bb07a1 0x24cc1888a6d01ea) (w 0x16ec23d8911126a 0x3b60038477079a 0x3b448c83ef125d 0x41c243845308d6)))) (q (q (q (w 0x156c3918b150b12 0x72076c01706a2 0x1b241fd8021139a 0x114c3a580d30f0a) (w 0x16240838175090e 0xa6c05d8b15048e 0x1c8c07683091042 0x1f9400b83510ab6)) (q (w 0x38c2a385888043 0x34e00b855b0e46 0xd8c70640218042 0xd4422d80bb1eaa) (w 0x3b600b802107ca 0x41c0ba874b0905 0x2c5405585891c1a 0x1c8c07688210176))) (q (q (w 0x5c010866b0ab6 0x1a9a010c7e501a6 0x168a055c26d084e 0x20c25d854d032e) (w 0x41c012845308fa 0x2c5407185891c56 0x842ad87230536 0xe9c2b9859281db)) (q (w 0x11e207ac0170ab6 0x3d409380010206 0x33c18f83730252 0x5c391802101da) (w 0xb4423640218036 0x24941688992819f 0x3b4067801c81db 0x114c00b802106a2))))) (q (q (q (q (w 0x1f9405d8589115e 0x76010855b0e46 0x38c7158d4f0049 0x762ad8723003a) (w 0x34a010c1111591 0x54a00ec01b003a 0x50c0a080eb021e 0x370400c40258342)) (q (w 0x7600e85f50be6 0x62067c2291b5d 0x392c00840d38a76 0x1dea071c69f0d36) (w 0x2eb2076c4170c72 0xbec42640f58442 0x380c50e410f8e56 0x1547d0415396aa))) (q (q (w 0x65e7318407047a 0x1c8c3db8cb70449 0x14cc21a423d802e 0x248c53684b9075e) (w 0x16ac07388cf1452 0x28c46b0829b03aa 0x11843974247802e 0x30544d2426d8e3a)) (q (w 0x6464780d685a3 0x4146cf8dc102b2 0x255206bc55b0c26 0x26d41498643141e) (w 0x41600b855b1652 0x25d20acc37b0e6d 0x36b448841a38346 0xd8e23a80188527)))) (q (q (q (w 0x159c6a787b901ad 0x5c395855b1462 0xbc41bb83d281af 0x7546d6892285e3) (w 0xdee06b892283ab 0x75665381d51b5a 0x329c0ea823d1349 0x268c2dd86bc83ab)) (q (w 0xeec5a18b148777 0x25ec6d689230e56 0x5d21ddcca703aa 0x2a243218a29029e) (w 0x20346b08b430b1e 0x36b4491872b0776 0x1dc42ad85bb1132 0x329c4bd81d51346))) (q (q (w 0x41444c43bb802e 0x25ec0ea89a30b76 0x75665383bb134a 0x23e04780c91245) (w 0x2552064c01b03a9 0x7566cf858d0b52 0x36b44d2822506a1 0x268a112c0171b82)) (q (w 0x226418882251b22 0xd9407a8454844b 0x3c2207ac01706ee 0x5c18480f50fd2) (w 0x8847d3825c81eb 0x1fc1bb8309175a 0x97600b80f51686 0x1154784835d03dd))))))) (q (q (q (q (q (q (w 0x3d45a1807f04ba 0x71400b83770612 0x1fe00b837707b2 0x2f9c1108f091e05) (w 0xa6c2a68085029a 0x3d600b83770612 0x2694062838f015d 0x1fc4d1839914d6)) (q (w 0xc24112892306ee 0x1fe00b889912f6 0x2be1dc83cb0fa5 0x1fc6d681051349) (w 0x1cac10d8236818b 0x1eb20f7c01706ee 0x86e2ad880d1ac2 0x21c0ea80fb01c9))) (q (q (w 0x156c10d8d611686 0x248c39581ef0732 0x268a03fc07f018a 0xb444bd40c58922) (w 0x3120f7c07f1272 0x24e407881ef047a 0x268a062c97b00fe 0x4144d28247090a)) (q (w 0x24e406480c51132 0x4441bd407f80fe 0x2644805837a818b 0x1d443b854d1866) (w 0x1fc062813900d6 0x2264078897b035a 0x190c072808680ff 0x86c39581d51ac2)))) (q (q (q (w 0x2d0a043c55b1512 0x36b449180871ac2 0x1fe03f8105134a 0xf7a043c0170515) (w 0x5c1ab40c5802e 0x39600b8b4a8193 0x292a082c01707f1 0x5c27641d5802e)) (q (w 0x86e00b88e283df 0xfb2112c0170aad 0x5c6234237802e 0x97600b8d10848f) (w 0x5d2145c01707b1 0x5c5a84175802e 0xd4600b8f0885a3 0x275a1abc0171e9d))) (q (q (w 0x5c7d8435d802e 0xe3e00b83f286f7 0x3e421dcc0170b65 0x5c2e643bb802e) (w 0xf4600b8444879b 0x1ee2128c01704a1 0x5c15143d3802e 0xf6600b8a2e8547)) (q (w 0x127a0b5c01702d5 0x5c7f543df802e 0xfbe00b8a2887db 0x3e521f9c0170841) (w 0x5c03443f9802e 0xa8600b82a080d3 0x63a182c0170609 0x5c24c418f802e))))) (q (q (q (q (w 0x96600b82588843 0xe6a00fc017003d 0x5c10f439b802e 0x87e03a8666802f) (w 0x131203fc01b00fd 0x404182670f4e 0x28ac56f44278536 0x21406f4435861e)) (q (w 0x1fe653807e81bf 0x63a095c4710255 0xc9c08ac377022a 0x25ea102c771040a) (w 0x34c404788992002 0x1fc4b689391346 0x7c60f882a2888b 0xdea0a8c151010d))) (q (q (w 0x2692151c3eb05e2 0x1fc4b684451aea 0x16dc35583f685e3 0x174c79e81470af2) (w 0xbc40d08113027a 0x26444cb80bb130e 0x7120a3c07f12da 0x268c151828b01ea)) (q (w 0x2262145c93906ee 0xa2c4b685d31786 0x2882151c07f0bfa 0x21dc10381bb054e) (w 0x4ec035807104ce 0x26e47ac802701e6 0x26cc6f389530546 0x174c0d08113132e)))) (q (q (q (w 0x25b44c883090536 0x248c145893906ee 0x2ec03f85fd028e 0x16a455b813c804f) (w 0x1bac156874b1ade 0x36046f1835712aa 0x226405d82250da6 0x248c6d69001134a)) (q (w 0xc2414d81a10226 0x25b401382311272 0xa9c0bd413b80fe 0x3ec072835101b6) (w 0x226412a8d8506d6 0x20c4678d17064e 0xf4419b825f134a 0x4ec1bb87290452))) (q (q (w 0xc2401382311346 0x1fc4b689390536 0x36e5bb8d92804f 0x73437782d701c9) (w 0x24c3188351061a 0xc340dd80c30182 0x1b0c03588770a9a 0x3bb444c80db0282)) (q (w 0x261c80581e11246 0x44c49c89910176 0x9c03f896d0342 0x21dc03a8fa28183) (w 0x2ec12e835707ae 0x36b480089a51132 0x68449c89230712 0x25b4060867d004e)))))) (q (q (q (q (q (w 0x1b5c0a840db80fe 0x255404986310dda 0x6ec04a85030186 0x21dc267854d061a) (w 0x504361828700d6 0x350444c80bb1372 0x36c1e889a51a2e 0x304118867d1346)) (q (w 0x255c0d085d3004e 0x25b40898939132e 0x3694491402780fe 0x136c3a88b068127) (w 0x109c212835f0dca 0xddc1cc845504be 0x9ec13f82a90126 0x323c23a86c70556))) (q (q (w 0x2ec04789a31b1e 0x1bc469f88d31132 0x9c4bd85490612 0x24e03f829b1272) (w 0x248c1bb822904bd 0x135436382a90d06 0xfd44d289ef0bf6 0xc2469f809307be)) (q (w 0x1fc4b680bb0536 0x24e4013897b011e 0x234c4c38899059e 0x25ec04789a30176) (w 0x2792013c939004e 0x174c4bd4093871e 0x171c03f896d13de 0x2264089902c812b)))) (q (q (q (w 0x30603f896d004e 0x45c09c80510afd 0x10ec20589e11faa 0x2544cb8957134a) (w 0x3c401383bf0892 0x25b405d89871132 0xa6c06f405180fe 0x3d340e184751cfe)) (q (w 0x261c028846f13de 0x3c4060897b0176 0x14601384311132 0x1e6c3e989a11ebd) (w 0x25b2060c071157a 0x36e013807f1cce 0x3360f0866f0199 0x37e21d8ced1341))) (q (q (w 0x332036c06d0181 0x1da060c1b701d6 0xef41d8806d04e6 0x3040898e110282) (w 0x265c4ab82311322 0x261c07580f3012a 0x25b44d280db0176 0x1b601381b700fe)) (q (w 0x268a060c2290501 0x269403680cd976a 0x1b603f896d004e 0x1e6c43b83af01bd) (w 0x86c02481bd0ed6 0x3344e4899712ae 0x2694036897b033e 0x144013807f12da))))) (q (q (q (q (w 0x36c07580f301ce 0xe3c47e892280db 0x9c03f896d13ca 0x1982028c06d00a2) (w 0x1c9436982291ffa 0x26e47ac40df8536 0x265c24380cf1322 0x3cc14d857d0926)) (q (w 0x6dc04a806d01d6 0x23f4491811301b6 0x25b401380511346 0x14144d940cf80fe) (w 0x16dc14384cf0c12 0x6dc24980cf0c0e 0x1fc4b6899712ae 0x9c02889a3012a))) (q (q (w 0x1467a689ee804f 0x9c4bd8095941e 0x9e06d80e700da 0x2c946478a9f010d) (w 0x2bd409186db13d2 0x1d143928ca117fa 0x25ba036c3ed196e 0x73c30340cf85ea)) (q (w 0x20c03e800081b7 0x9c03f85ae81cb 0x1c7c8038916822f 0xf04230872f0e0e) (w 0x1fc08b8027019e 0x4ee05d89648273 0x2ad44b3805d00fe 0x9c06783c10272)))) (q (q (q (w 0x34aa02ec11700fe 0x1fe2e882a50b3e 0x9a08bc9110232 0xa4c49e41398086) (w 0x4e43978cbf0e3e 0x1daa09cc02708c2 0x1c1c3818569007a 0x9c23089f70e5e)) (q (w 0x1c1c57d82de807b 0x9c09c84610e5e 0x9c43b5403d807a 0x1cbc3818139028f) (w 0x9c2308cbf124e 0x5445da89f682a3 0x32fc493813900ba 0x56401e802708c2))) (q (q (w 0x244201ec02708c2 0x2ad40218933202e 0x17601e805d004e 0x10c411d89e7004d) (w 0x9c129803d00ba 0x12c402f84a0804f 0x1760f1821c807b 0xcc202fc0551339)) (q (w 0x7d44c941398d6e 0x566225889a82a3 0x9c00e80e10011 0x736626803682f7) (w 0x73e4b78d311259 0x65a0f1c3351259 0x1942085cd670216 0xd9a04bc64f012e)))))))) (q (q (q (q (q (q (q (w 0x78c4b741978442 0x7d607089a683c7 0x4fc0bf81811359 0x74493417f8286) (w 0x1c4c1d14207922e 0x53412f803b06b2 0x8a4238830906ee 0x5362d580008077)) (q (w 0x8964ca801d12cd 0x8ee4d3801d12dd 0x54402e80c11249 0x1faa02ec0270ae2) (w 0xeec00c86dd1586 0x362060c1d109ea 0x26b42d885090586 0x189c3f5811d195e))) (q (q (w 0x1d5206cc73b0bb2 0x1ab472a41d19032 0x2a440c542558796 0x375c4bb425d9096) (w 0x35c44a142718d36 0x24f400e892c84e7 0x258c00e897e84f7 0x2634165897484ff)) (q (w 0x2612149c0f70517 0x74405542a38622 0x2b8c35382c70b62 0x106c5d940ab8626) (w 0x3e8409c41d18d9a 0xb042038d6300aa 0xa9e07580f30622 0xaa61888cc1094d)))) (q (q (q (w 0x276013809d12fd 0xaae4b4801d133d 0xab649f801d12bd 0x2492161c0e112f9) (w 0x12a449d42cf88ba 0x844137838285af 0xa5c50a426f804e 0xbf4312429794da)) (q (w 0x18741e442df877a 0xafc15d8bb285e3 0x1cec0138c77067a 0x264c0d1889285fb) (w 0x3ca41db8a6c8347 0xc9e18880f11aaa 0x3c46a9804d0285 0x78e0f18962809b))) (q (q (w 0x8545e283d51521 0x85618880ed082e 0x25c208ac56d0229 0xdbc4bf43359462) (w 0xd4611d81e3003a 0xd660a1839d00ed 0x17e203805f1545 0xd7e4c5801d12c9)) (q (w 0xd621b7c19f0729 0x1341c682151dee 0x224c82180f1064e 0xa6c05d80c11302) (w 0x24cc030891d0612 0x13601387711326 0x3064968061122d 0x188408381a119f5))))) (q (q (q (q (w 0x1dc46d680c1042b 0x2492193c04d004e 0x1f9401d85c71826 0x134193896f1276) (w 0x24cc030891c809b 0xec48c43279326 0x36b4193801b125e 0x9c3b8804d03c6)) (q (w 0xd441a58206809b 0x8940fd827b0076 0x188201dc027009a 0x3514436404d8fc2) (w 0x28540ec825f0616 0x10f40c981b30266 0x17c0768c490b8e 0xe1c09c82090762))) (q (q (w 0xc442038aa31ace 0x10c4013872d0692 0x8a44fa876a80bf 0x10341d7801b1232) (w 0x25f2076c47104d6 0x312076c0ed0036 0x3165208e210dae 0x31400c8747028d)) (q (w 0x245c114872917c6 0x17c076896f111a 0x140d381a308e2 0x6dc026405f8076) (w 0x2792026c027044a 0x32841fd8e0f075e 0x9c112804d12e2 0xdb403580b6809b)))) (q (q (q (w 0x27400e8c9b02aa 0xb2423740b7804e 0x13404e80b712e2 0x17c112823b08e2) (w 0x1f9201dc0270076 0x25a415587750b8e 0xec34f869b131a 0x394182403b804e)) (q (w 0x252c49f84971682 0xee01d804d800e 0x17e0c7856d01c9 0x35d404ec039059d) (w 0x11c402e82c31276 0x2c34013857102a2 0x1640c1814080bb 0x31670580b792f2))) (q (q (w 0x3cc0758af90576 0x170410e8119139e 0x3fd2076c0270076 0x404430f8fa903e2) (w 0x9341148377040a 0x11c449d80ed059e 0x15c40a8805d134e 0x3b6013803b01c2)) (q (w 0x171c43c86150585 0x5042be81b3036e 0x100c705897900b2 0x273c07980eb15f2) (w 0x140ac821d0232 0x9c2b884a30b82 0xb9c07f80de80b3 0x56402c82cf01bf)))))) (q (q (q (q (q (w 0x1744d380ed000a 0x128c2e080e102a2 0xee013803b0ae2 0x166013801d064d) (w 0xef42528e070345 0x326c14b81af00b2 0x39c6d6833480b3 0x9c00e8571052e)) (q (w 0x68448c40ed8076 0x4f409f806b060a 0x2bec31081070036 0x3b401d80590ab6) (w 0xc14041868e80b3 0x36b411d40838c42 0x55a076c0270ae2 0xef47828a9303b2))) (q (q (w 0x1fdc6d68971039e 0x8c4238803b052e 0x9c188805902a2 0x4ce060802681ff) (w 0x1dc409983bd04d5 0x75465041338462 0x3fc48b813312e2 0x54401d828d0462)) (q (w 0x2be207fc02700b2 0x273c07980eb018a 0x256c134821d0232 0x3ea404340c592de) (w 0x11c41bb82050736 0x37c0da41338452 0x31416781331276 0x3fc4b7805d134e)))) (q (q (q (w 0xec146805902a2 0xebc0eb403b804e 0x77c08583311266 0x326c4fe8a151302) (w 0xc442b8898d044a 0x1661a48007004e 0x7449e821506a1 0xaac24480270ae2)) (q (w 0x15c401d80591b5a 0x16ac06b4059804e 0x156c6cd8a890002 0x159a02ec059123a) (w 0x6c10a891907a6 0x150406940c58ab6 0x164062805c81a7 0x246c030893080b3))) (q (q (w 0x21e42938cc480bb 0x32f44be8f710fd6 0x125c310801b020e 0x249401385710476) (w 0xec02c899301da 0x285414f896480b3 0x1dc406040c593fa 0x5441188dad0183)) (q (w 0x69a076c02700b2 0x21aa07fc93f12d2 0x22347cf810b837a 0x4ce49f8969000a) (w 0x283c3888d6b0245 0x1ca409980e70ad2 0x245c07680ff12c6 0x544118803b1b5a))))) (q (q (q (q (w 0x46a076c02700b2 0x25a449f80c501e6 0x2611889710012 0x2448b867d07f1) (w 0xec076823112e2 0x26013805902a2 0x2acc33c8fe90549 0x254c18881250232)) (q (w 0xad430840c58ba2 0x38b419e831315be 0x2ec14089890412 0x9c4cd89f90cfa) (w 0x170a076c96f0ba2 0x23343038dff1076 0x1bc09a81371d4e 0x8240f086730492))) (q (q (w 0x19f405d82811312 0x31416780ed01e2 0x256c0a8803b0ba2 0x24013805912de) (w 0xb0c0b1809c80df 0x244b7893b00de 0x25bc586802700b2 0x2622037c0590012)) (q (w 0x2a4c74c81d91fea 0x2741d78456813b 0xfec43c81590376 0x273c80f83891aaa) (w 0xec39683490232 0x9c02c896f02a2 0xf42062c0091276 0x54406282cf0cfa)))) (q (q (q (w 0x1bc4d3802700b2 0x226a062c0091276 0xb0c23781bf1dda 0x1644b7893b018a) (w 0x2403789a7004e 0x3ac1de8354818b 0x355c04e8af907fa 0x266c4ad8119139e)) (q (w 0x361a04ec1b71536 0x1f2c1c8820b0866 0x7843398a190f36 0x2a6c04e80bb1312) (w 0x54401d81b716b2 0x244b7899b12b6 0x276062802700b2 0x21e450780230c29))) (q (q (w 0x44c73386c301ce 0x140ac809d0586 0x25bc03789a7018a 0x164004895b1336) (w 0xb92004c0270076 0x18740fc81e5096a 0x68422f839d0396 0x9c3228dad1e0e)) (q (w 0x3342011c349000e 0x19b40f384730016 0x1a744c1887d0e92 0x1a6426484c30d36) (w 0x9c00e80bb0046 0x8e06b88848017 0x189c04885b91035 0x332c36281ad183e))))))) (w 0x18743368011035a 0x9c00e80bb00ba 0x77 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,17047003262),(2,477417848747499549),(3,1491011),(4,8322334773),(5,7932563875788812116021),(8,7181353014),(10,4686017986907825692713),(11,140203236532414),(12,14631420108),(13,1843415),(14,17114521721),(15,9408879932813133660200),(16,3691225096),(17,968359685415936028),(18,262472608248019525745343111176),(19,983093),(20,2147663877),(22,1008923972798693431),(23,127556637491281),(25,37782843023114081548017704),(26,37936842579973),(27,68723436593172),(28,123708011634809),(29,344401480902497509270498587621823529525277),(30,8560325195777231667396),(31,106115153993780),(32,76170222711481077169332276),(33,2040001),(34,2576175535806227546357594753228844),(35,76170222711448091618607144),(37,70126220505419381507285014),(38,56080864927784),(40,1148554259522486392),(41,6308945990),(42,34088551882759),(43,4764893191),(46,76776124624917491832324150),(47,4685801184088334077598886965714984),(48,1144053406526529657),(49,2109534022582507853443204684857350),(51,9076694405056833142919),(52,77077581158981455400271924),(54,17114833079),(57,22542136016901),(59,19948751844240868136501252),(60,79723788034088),(62,9195020328),(63,4685936918815998140438),(65,9371986439168156745768),(66,9731907624),(67,12483674284),(69,21103644626026187005890030216103100448),(70,631382971527459368749221855254),(71,1139547060267655288),(73,140204712583325),(74,1148554259522027640),(75,18279035134983241956529536283118501928),(77,468429893160804397),(79,563007134804353069),(80,97927455969281793736343561),(81,62870636662084321626095751),(82,4422080338314117699579800034803847),(83,562985691509088288),(84,139101174423604),(85,20771337609743659995706796941416767506),(86,2576175538225075449395465035399212),(87,14610384314609596538926),(88,869295894159228968),(90,2150098845719336630385706314932230),(91,3210017225841173512199),(92,38388006918205595376345110),(93,229),(94,14362787863),(96,76472453869112521889677366),(99,30239120072723),(100,106115557081140),(101,31435797944138200921841705),(102,9298275975684244037697),(103,136903559970902),(104,391843405895991315),(105,14631444625),(106,8523358256),(107,118209782186037),(108,572025878998687810),(109,2515281263461055152095204502405148),(110,130302598029444),(111,1148544910854692904),(112,16979533911),(113,69826169716801),(114,9799016488),(119,1008924526312685620),(122,1139516820878925864),(123,1148544913605656640),(124,846777895552704564),(126,10000425012),(128,10537312308),(129,10000310324),(130,106115154313268),(132,218257487486980),(133,1013427574439329808),(135,5152301556732147592946906626506793),(138,38386083300051632763690082028036202536),(139,58035154528358814697840704),(142,563017030140936269),(143,391847256132943900),(144,119687567099314086233686020),(145,14161658060),(148,968374534258720808),(149,9408879917970398568488),(150,9298122889581065666612),(151,563008231967301687),(152,67706597951743497194602537),(157,14362116182),(162,29140413759493),(164,1139536064412590180),(165,1144052852139499615),(166,10537189508),(167,8080498149338322731155),(168,1035945570361876582),(169,21103644623547587729727411729937678380),(172,963856090486743068),(173,887265758219247657),(176,9371810749848650178615),(179,2535563673064448460008581535014953),(180,9335065928873150455894),(181,1139516820946157620),(182,477438191860375617),(183,35738087759892),(184,262463237744553761984366157830),(185,123707272642614),(186,119861197504711),(187,14429691956),(188,309517050082104427102773518358),(189,140204711608373),(190,6936754982421794029713),(191,69827377135624),(194,1026874047126208553),(195,6375858196),(196,846777896961876020),(197,13503588686185123004494),(198,1876116),(203,74355948497810652570968104),(204,123155771826209),(205,609136623815170812868958421032),(210,4686036002956274024477),(211,572015433302425665),(215,29140346839060),(216,563003284164976669),(220,314474552821496182661750202385),(222,15100780689),(227,544992186539229222),(228,544996034964398118),(229,544992186538917895),(230,107760528613429),(232,69827377815599),(233,7121298999746991915048),(234,140200551833772),(237,4612172464368526991401),(241,963838496421363776),(244,3837386693622905561120),(245,14610298723676822405137),(246,95118829191208),(247,139100905914420),(249,90718635196456),(250,1143983582907146327),(251,1139533865389334624),(253,117656200593472),(254,1013431975908974737),(255,1134989028707237940),(256,35738288988177),(257,1026915284114505769),(258,77077544423121493894275112),(259,819724409534857270),(263,9408884439713913167927),(269,1212550),(270,3763527634444456624148),(271,22541464928273),(272,100617059360808),(273,96218475716648),(274,1035897191648772182),(275,100616522227752),(276,127005875298344),(277,127004801294376),(278,391843406298644488),(279,15089999660526313381934),(281,68725986951197),(282,443777058048177936718159668127330583511072),(283,828760199649271860),(284,144295842390978568464424461939687890878493),(285,1134976383652405334),(286,1148557009845149816),(289,105561505751093),(290,869295894159401012),(291,12953534641),(293,90719642501172),(295,144294180267732053650733324581469654499332),(296,127557309030589),(297,2039991),(298,572025878931218477),(299,463925193283657781),(300,9076667382909312073768),(301,127558718595208),(302,8032148676692188641883245681147970),(304,1116998273120780329),(305,869295894293446696),(306,8560118009300832550952),(307,8560118009300698333224),(309,8523358268),(310,16711868456),(311,38387232159438857077956649),(312,1008876143908839511),(313,123153825849411),(316,69822255308792517060386856),(317,864760405808562240),(318,2454421648901924288737239703371782),(319,1008875593884500054),(321,8412724222138808459360),(322,55011880739619910873260086),(323,15089828501749435277344),(324,9187491964739139117108),(325,1035951067986968663),(328,58278478798880),(329,77077285704783666724134976),(330,14430011413),(332,1416267481563032150045984118791972550156320800),(333,1908776),(336,472950223541218124266982146088),(337,2150190453584585946956089197428757),(339,2576128494387962280992435463430165),(340,17614360195767043808338083796194877444),(341,69277353599062),(342,69277353427011),(343,8781573520375263109284),(344,4095636590562067726380),(345,572014334193311791),(347,30239321489415),(348,4612231009511999447081),(350,1148541615004549206),(352,4685941425712012869679),(353,1008874494372872279),(354,140202765910112),(355,68725651234869),(357,68726591070295),(359,963870384137904182),(360,8301904129064263073949),(363,963875881696043072),(364,53332421566486),(367,571992890495377453),(368,8523620411),(373,6789149506826500636681),(375,262474421747321318592741810196),(376,4612154449420261695533),(377,11879702568),(378,139104932773974),(379,869298094524981408),(381,609136020495963651069638131753),(382,4686036000204541780009),(383,846779546632224820),(384,21103725760616665366321801553984733228),(385,9408708775686329049233),(387,16711950376),(388,12953460776),(389,11879456808),(397,68725987008541),(398,572025876515348512),(399,12282388532),(400,12550823988),(401,12013690932),(402,16711614504),(404,129757943210148),(405,47832715681845),(407,8523726903),(409,8560118007649551155240),(410,139647909871702),(411,8523224525002375233576),(412,103916265185332),(413,101715899752500),(415,1148557009711014106),(416,846777896961998900),(417,828760198978109492),(418,846774597487591476),(419,846777896022474804),(421,3763572676488178606120),(422,56629010030633),(424,58335319934425313177157696),(427,77077581316609641717039261),(429,69827377504309),(430,9335183032362355581100),(431,1026889992394014806),(432,37782916828106973918961705),(433,14631420101),(434,855785096552431766),(436,47834259382294),(439,4362469423),(440,572025879065714767),(441,101717106917416),(442,140204444147764),(443,106115288719400),(444,9298203973619302105199),(446,106115287646248),(447,136902151184436),(448,136901613223976),(450,982999349021063519966001963037),(451,1116998273120780341),(453,1116998273119723561),(457,12349120564),(459,4612140932571314167849),(460,106115154108456),(462,30240126795781),(463,7896071240446439505981),(464,1135012667535999031),(466,122601385639958),(467,74356022284786945529905204),(468,1139547607807819828),(469,1139511322648936488),(470,262463238002884746258285780996),(473,292768064599228445),(476,139099899265076),(477,16980123822),(481,292758717542432797),(484,4612154448320548741165),(486,16979968052),(492,12483698833),(493,103916399468596),(494,64684615601738334562164822),(495,140203236532417),(496,106115557072948),(497,3911173667720666996768),(498,1035951067718557792),(499,140203236532400),(500,68725987041312),(503,118210855846020),(504,139100905775156),(505,9408708775685859410080),(520,2515288692309552434555699054583828),(527,563017027187785773),(528,968354193227153448),(529,106115556941876),(534,76776124606942677150990390),(538,74355727132360023063904307),(540,4058752127208774164559),(544,4095636603756207259692),(545,123157516910657),(547,1468287283748200454),(550,4612235524109293625421),(556,139652406165600),(557,1135033558257049705),(560,16712015912),(563,3911115110478942609412),(564,15638241320),(567,17114603680),(568,15638257704),(575,53882311630898),(576,563005484933161020),(580,7114072119),(582,1468220762757849094),(583,1468229558850871302),(586,126450682830903),(593,68177841971287),(597,562985691106353184),(607,846777897297674292),(608,1567320846489067548),(610,127558449922184),(613,869295894763405364),(615,15053020595190753755202),(616,1148524020133707828),(619,828760199582089268),(624,572010484829003831),(626,623979815286658157105034461236),(627,571992889958408224),(637,139101174472756),(638,6510272579),(644,69827377635407),(647,14094147636),(651,463924093772029993),(653,4685968447862754230310),(655,140204712665140),(658,139104999710772),(661,77078282130749906077515828),(664,81922609406004),(668,5111741693214969650632435607986217),(670,16979959860),(677,423386197420032007),(689,292764215503224854),(690,16979828788),(704,113262583775296),(718,549493036985049138),(722,572010483352567863),(725,1286291),(726,1148557008301383732),(727,136903559659584),(736,68177841807427),(738,119989097627480888594112530),(746,572024229798355023),(767,572024229395554336),(768,58830852235300),(769,14094147717),(781,1204276),(787,8523620444),(788,103366442246196),(793,314468810091672001110385885206),(795,1148524020133584948),(809,68725986730013),(814,314474552821518694062750154812),(826,106115288719412),(835,463926289976598566),(839,9371914363979785339006),(851,68726724976693),(856,4575283477618826264620),(865,2751643665),(867,1135037413527748780),(907,140200686117036),(935,8523276338),(958,1076430138117963838),(964,69827377684542),(967,8523276326),(969,4095636594410358423596),(971,1751958533056086060),(973,1823994134176776196),(974,1842008532686258180),(976,262460819745340580137078677510),(977,563007134804615245),(984,68723839295520),(986,139652943757517),(994,14905446628855839596585),(999,1769972931565568044),(1000,14646976032994075500562),(1001,1783483730447679532),(1003,1819512527466643500),(1004,1842030525603495980),(1010,15503966423),(1013,8523620432),(1015,1769950940997263366),(1026,3252549),(1028,3318085),(1032,3252551),(1033,3318087),(1037,14610298737421724516418),(1038,138003139313814),(1041,83015275544584),(1044,3318097),(1046,3318109),(1057,178125984538633),(1071,4058752127205888040982),(1075,1794196),(1086,544994935452770340),(1103,9408974512256620175567),(1109,56630687752199),(1119,9298194966416557285481),(1126,69825095983126),(1129,15101075613),(1143,31435797894589808457883654),(1156,563003284097843253),(1192,752158319288533062),(1193,6308945939),(1198,53332152950839),(1200,69827377741871),(1205,702629719711604764),(1232,14905541226988472623148),(1236,69827377520690),(1237,35738154885149),(1238,69827377741886),(1239,69827377741879),(1241,6510272582),(1243,69827377766455),(1251,51682885394454),(1252,2056340),(1255,47832917008437),(1257,4686036001857030864941),(1263,2072781),(1267,2039992),(1269,22542136090629),(1271,1843422),(1275,16913473660),(1276,53329065574417),(1283,572024229194113079),(1287,1679508),(1289,1843360),(1290,30240126828564),(1292,3557064723),(1294,262470492037476332793191841836),(1310,562979093835259945),(1311,140203236532443),(1313,13758603411),(1314,572010484829126721),(1319,69825498669118),(1327,16980566204),(1330,468429892825489444),(1334,32989040254996),(1335,562985690569449504),(1337,15570935944),(1339,1823994134915096582),(1344,572008834085085206),(1345,69823350833184),(1348,118211594346631),(1349,3911173669917072728105),(1353,32989040255012),(1357,29139809861637),(1361,571992890495377446),(1370,2040039),(1374,1787965337157812228),(1376,9298230997419579277484),(1379,314473645979557527896218501152),(1386,69827377619015),(1390,105563586043937),(1393,68723436593188),(1395,127008962699430),(1398,32038969482769617891074070),(1399,9999482902),(1404,30240126844950),(1411,1126035161940942995),(1412,1010196854899879905402200621122),(1414,8523538497),(1415,1144020420103487504),(1422,468429890610700329),(1424,68723839205405),(1425,3837377666631099293701),(1428,1148554258850832504),(1432,572004985794388021),(1434,1013418780964036744),(1435,14362534021),(1439,4464575992129231691817),(1440,118210789040275),(1444,572025878461554743),(1449,9076694401758298259591),(1451,468430991934283783),(1452,47831507533831),(1460,3691397158),(1465,72240992360238507778736264),(1468,178128199131140),(1473,468430992873914404),(1478,572025878663061551),(1484,8560329707622524969126),(1493,127008693616775),(1497,69827377872958),(1498,69827377684545),(1499,9297978754048064987190),(1502,101553347939368098071150657),(1505,68725987065885),(1506,454892702778163205),(1507,468430988847120391),(1511,69823350874141),(1512,16040058967),(1516,68723839320093),(1519,17114603727),(1522,68723839262749),(1525,572010484829118496),(1526,76473265890680174606803006),(1539,38387453542906633537437732),(1545,8523595831),(1550,4161200147),(1553,572025878662881333),(1560,19949194611137382822494212),(1565,262474118076966323544475885574),(1568,563003286044024861),(1570,5839044627),(1574,1605653),(1577,8523595835),(1580,47832446959624),(1583,4161200178),(1584,16912310332),(1594,562985691710226461),(1595,69827176046639),(1600,8523620407),(1606,32038895664264827462058000),(1607,15436906723),(1608,32039854998555396720312336),(1611,342311506240749574),(1613,1761301),(1618,2040054),(1620,468430992672219143),(1623,69827377872990),(1624,262462330902642123870004674578),(1627,17114833101),(1628,68723033800733),(1630,9298127387684947132540),(1632,463906499438460975),(1637,3837386691975785865248),(1639,486445391383175204),(1642,4575283464424686755886),(1645,8523702366),(1647,468430992873545735),(1657,69825297129531),(1675,69827377766429),(1690,47832447107091),(1692,51682885427238),(1695,129757943177392),(1696,563003285842878496),(1700,5839020087),(1706,53329870954518),(1707,53330676203540),(1712,1286277),(1715,571992890495377430),(1722,8523538487),(1730,8523251547150365376678),(1732,463926291520200745),(1733,544991084745760809),(1734,15369650324),(1741,1761413),(1744,5839020054),(1747,2089209),(1750,8523276341),(1756,4685936901221664596009),(1757,4686035998007800373303),(1759,727940178971584252433408524294),(1764,122406949266710146943524885),(1769,98531217871284160153518086),(1772,69826371084375),(1773,83021651435585),(1776,8523726935),(1777,77078319204407881946759340),(1779,745559),(1783,468429893160902701),(1788,5839003656),(1789,122105418783588687242666013),(1790,572010485164728385),(1791,53332622811168),(1795,53330676514864),(1797,252559716987521837668862312452),(1810,122105418783585388170838045),(1814,454892702778335252),(1816,119687567288493311217205314),(1820,8523538514),(1821,463922444504588329),(1823,15089914069593136472110),(1829,572024230267854903),(1832,16712007863),(1834,69827377856572),(1837,562985691240636452),(1843,5839003668),(1846,906210194384828244073138995238),(1850,563017030409134125),(1856,454899300049461268),(1861,7181320242),(1862,140203236311206),(1863,125351507066948),(1865,436900846203625504),(1867,9408695262138332397718),(1870,1783483730917580844),(1871,119687567144360529008975916),(1874,9408974493560760926310),(1885,98530332310453589293457414),(1900,14905446628856040955950),(1904,21441953300487),(1910,5838905373),(1912,5838708756),(1913,727940178971597763232290635782),(1948,47832447057940),(1949,980486898419796451687397662752),(1958,9408956494009484279928),(1962,8486529200182671515712),(1966,722987208486467894123423760388),(1976,53329065590801),(1986,31435871794158843229233184),(1998,2068969203677620443952951140073476),(2010,35736074240020),(2023,307042075775556673538286297134),(2049,1008911878170869847),(2050,56628540252201),(2058,436896996301971476),(2063,436896996302069777),(2066,139650796011693),(2080,936844939492425863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3941f7802f0fd5 0xec01185ab1ac2 0xbe004800b0536 0xbc00380611251) (w 0x35a017c027003a 0x184103403b82ba 0x2c017805984f6 0x2e013801d0012)) (q (w 0x9a017cc8103f5 0x7ec005802f0182 0x2e01380e10016 0x38b415983131919) (w 0x325c13e8def13f2 0x286466784ef11de 0x7846c4861d178e 0x19c405d805d1b16))) (q (q (w 0x2c0bd90050022 0x16401380e10012 0x5ec802802701c2 0x42005c0090016) (w 0xec4154402f8946 0x101c6b382df0876 0x1661a4800701c6 0xaac17780e70669)) (q (w 0xd241ce800700b2 0x9c00e8571036e 0x1874665823480bb 0x8c6b0814c80c3) (w 0x69c003803b1512 0x2c02e802f0ab6 0x1082011c0270012 0x156c3018a890b56)))) (q (q (q (w 0xab41038005113a 0x7402e802f0046 0x2c01380090ae2 0x13841ce80588077) (w 0x24fc0d34059836e 0x2c01380e100df 0x9c02c802f0076 0xa8a02cc00b0012)) (q (w 0xd2400383bd0762 0xa8a048c3111982 0x10ec549828f07fa 0x6dc1778091087e) (w 0xc446608349000e 0x27625189688123 0x3840ac809312e1 0x2740028091059e))) (q (q (w 0x38449f80270127 0x24013803b00b2 0x19c4045403b8016 0x2ec0a44059804e) (w 0x6dc02c81e10117 0x1660138db9005e 0x8c02c85c1127d 0xec0058009004e)) (q (w 0x180c544810e8047 0x81c002889d0ab6 0x15c400e805d0556 0x9c04980270c8a) (w 0x1642e082ac80b3 0x10c401d838b0046 0x24013872d0016 0x24bc6d6842c8017))))) (q (q (q (q (w 0x8e3b880270036 0x8c01dc0e103c5 0x106c28d4023804e 0x16633886cd041a) (w 0x15c4011835104f5 0x281a011c0270076 0x13cc26787410b3a 0xc4436586490a5e)) (q (w 0x1bd421c405d9546 0x38c72583010ef6 0x6cc1ce4093880e 0x130404986b100ba) (w 0x20b401a8bc50062 0x3b6471f879b1052 0xb0460e805502de 0xb7c1538a1514da))) (q (q (w 0x15c40718311080e 0xbb406a40318046 0x123201ac14300e2 0x15604b8dbf0d96) (w 0x1f3c3ee819f0069 0x195201ac0e302de 0x1e6c02b8ca91dc2 0xd47ae86fd062a)) (q (w 0x38c3eb87970f7a 0x6bc06a403582de 0x204c02a4035806a 0x1563e787c70fae) (w 0x326c01185710069 0x4fc02781c6806b 0x15466f804f80ae 0x15c4071816f1d02)))) (q (q (q (w 0x15e30e80270046 0x20245c18b790c59 0x17630e8ed9065a 0xd402b80f304d6) (w 0x15c45e7803101c6 0xc6004800b0046 0x15201ac2b301a9 0xd401840579d02)) (q (w 0xc6004800b0046 0x9c1a48b3102d1 0x24e234825a80e3 0x15e30e816f00ad) (w 0x203c09184471de5 0x1fbc2b48a0f0f8e 0x24c4b2805701ce 0x358407280010092))) (q (q (w 0x2745e7888d0b56 0x8c01381f700e2 0x8c01a802701c2 0xc6004800b0062) (w 0x2c322801b07c9 0x22c00480270062 0x2401380310cda 0x250c00d893e8063)) (q (w 0x201ac0270b82 0x2a24447860305f6 0x2464002855b0e56 0x36e4017801b0c8a) (w 0x22c0118027006a 0x3f3c13e4005804e 0x286466784ef11de 0x140f08d89178e)))))) (q (q (q (q (q (w 0x19c402c80350046 0x1cb4018838b004e 0x2c01a80230862 0x1162002c0270012) (w 0x32dc15e4023803a 0x3844b885490c1e 0x14013802303ee 0x25440cd40058016)) (q (w 0x163c035829b090e 0x35540d681070286 0x10d2005c72b01e2 0x36c23f8d61197a) (w 0x684665814b0c4e 0xddc395800b1136 0x262430e8c81124a 0x191449d80bb117e))) (q (q (w 0x243b8899b12b6 0x2e002855b004e 0xc64cd895b034d 0x9f464b82b30821) (w 0x2f1c50c8ccf09de 0x2ec4c481e11b12 0x256c018800b0ce2 0x2e00280270012)) (q (w 0xc64cd81a107c5 0x14005896f0ba2 0x34403b400b8012 0x2d5c0af81a90056) (w 0x28545368f3918b2 0xe4492402b81e2 0x9c4be895b0056 0x116c4be801b12de)))) (q (q (q (w 0xae49d80270c8a 0x24ec01588d31135 0x6c4b78b0d12fa 0xe449d402b92fa) (w 0x191422d826f124a 0x9c4be802b12b6 0x2400d896f161a 0x2e002800b12fa)) (q (w 0x8ec015c5d30061 0x1401380090016 0x6fc776896a8063 0x25f4013893b08de) (w 0x1dc0f5843a806b 0x72c0f4805d157a 0x1ac07580931312 0x37e40cf8e670052))) (q (q (w 0xc44be80350226 0x269c22d899b12b6 0x14005823b0c8a 0x2622024c0270012) (w 0x39c0c6856f02b6 0x12401880351cce 0x14005823b134e 0x362002c0270012)) (q (w 0xb2a004c005009a 0x17f4004800b84e2 0x744464009800a 0x1341a54031913a) (w 0x8a45738114806b 0x2ec102404986ee 0x81c024897100af 0x24112827b006a))))) (q (q (q (q (w 0xeb40a04035804e 0x99c0358909073a 0x381c0ec82db051e 0x1cb41a48e5b070e) (w 0x141e08431004e 0x37c4b84049836e 0x16400e808280b3 0xc401a8049040e)) (q (w 0x13411282ab08e2 0x2401380050ca6 0x382c2e9854a806b 0x3cc0758af90576) (w 0x8746a489cf0232 0x121c09540498622 0x26cc121891f133e 0x17f402482cb0516))) (q (q (w 0x260048035000a 0xd621882430595 0xd7a024c4690651 0xf2c54981e50176) (w 0x103c09e82170546 0x6840888b6918be 0xaac1a480070622 0x5d2026c027136e)) (q (w 0x1e840e34059829e 0x54c231800d128e 0x1aa418486ec801b 0xf2c12a8e551262) (w 0x1b2414d80bb001a 0xfa42db8caf0a4e 0x7442ec87eb05c2 0x13400881a10c4e)))) (q (q (q (w 0x2439d80270baa 0x1645a0400d800a 0x10843478a4301f6 0x7ec00e83991ac2) (w 0x34018827b040e 0x240028653009a 0x332c055400d804e 0x1241af866d0c3a)) (q (w 0x3ac2db81d90d52 0xdc1638ae30d4e 0x18201bc027055a 0x204c3e380330cda) (w 0x308c01b87d70f9e 0x381c2558091056a 0xf040db89090486 0x24002800d0862))) (q (q (w 0x17f4005400d804e 0x325c6c68e8e8067 0x191c4a9855101ce 0x174c2618e8b1e72) (w 0x86416581a11366 0xde188811915f2 0x512024c5b71611 0x10740c8404d938e)) (q (w 0x1dc3f780b30ff2 0x4f424589530c12 0x9dc13a81410052 0x6844d984fd0ba6) (w 0xcc01b82cb0226 0xd40028009001a 0x2462004c005001a 0x25d4497897f00ae))))))) (q (q (q (q (q (q (w 0xce00d8968801b 0x8a41bb8b9900bd 0x258c48c8471092e 0x1bc201ac975125e) (w 0x6c49640378612 0x15c01c817280af 0x9c6d6803500af 0x313402740358012)) (q (w 0x1874178805519be 0x2ec1418973039a 0x7444b1864507ca 0x13e0138dad1232) (w 0x13c02acdad00ad 0x240028027006a 0xd401181fa806b 0x25da01ac009004e))) (q (q (w 0xce00480350066 0x21443cd848b0315 0xd63ec87d715aa 0x336c029804d083e) (w 0x11942aa84130836 0x38e43c485e50dfe 0x11ba027c1130e76 0x249c4428057837e)) (q (w 0x17608980b680b3 0x17e6a48f9d0439 0x61c0ce895300ed 0x162030cf3918b2) (w 0x37c44340598072 0x164499893d1222 0xd8a006c027001a 0x227c4f7803d0bd6)))) (q (q (q (w 0x152405d8059127a 0x2ec1ab40718ae2 0xc24212837708aa 0x24bc4bf888f1232) (w 0xa6c006864500e2 0x19b41e4400d804e 0x9c44a88910546 0x3d541e482a280e3)) (q (w 0x1c446989351262 0x352432280270176 0xf244b9407184ae 0x25dc1f282a30176) (w 0x184322825700e2 0x51420a805d00be 0x35244e7832b16d2 0x3bb4027800d0622))) (q (q (w 0x1d4c01380330226 0x93a006c009000a 0x1ec408984ab1b42 0x10c412183c1033e) (w 0x1400680eb01e6 0x27ba019c00d1cce 0x8c4b88a0f057a 0x141ad800c809f)) (q (w 0x24013804f00bb 0x9fa027c0e70066 0x14013804f06b6 0x13e019800d0012) (w 0x7c01e84750579 0x152405d889f13de 0x29b4103801b0536 0xf043a9801b12e2))))) (q (q (q (q (w 0x13c02e827f004e 0x9c004800d0066 0xae409d4009800a 0x9a006c01b004e) (w 0x14004800d00aa 0x1bf4421862e801b 0x19cc0f08e2d02fe 0x1aac4028295004e)) (q (w 0xbf458e81db015e 0x2ec4b982830ce6 0x258c0138dad1232 0x36200fcdad0022) (w 0xce0138d8b167e 0x251c64880750049 0x119c2ec80bb0066 0x16dc0d08a9b0b62))) (q (q (w 0x7c3f585090c4e 0x340048dad0022 0x2ec4a3400d800a 0xd200fc0271b16) (w 0x106c66d8053147a 0x1344e385550826 0x44c71c87890bca 0x24002873b003e)) (q (w 0x19cc58e400d801a 0xf0401380bb06be 0x24002802303f6 0x7e2fe8027001a) (w 0x206c64881091ee1 0x1aac303860b0bae 0xfa458e81db0eb6 0x2ec1af86731536)))) (q (q (q (w 0x68401382ad0556 0x14013801f04fe 0x221a00fc00d0012 0x1b0c02c8865037a) (w 0x180465c811302f2 0x362c0f086730572 0x6f44374023804e 0x3bb436180bb1122)) (q (w 0x32a011c0230226 0x961b0839709e2 0x7c00480230009 0x7042374023801a) (w 0x221c44e88590067 0x9c3398024806b 0x251c0b340258782 0x9405d83c112e6))) (q (q (w 0x8c00f8009000a 0xe5c53280ca804b 0x9e013867303c2 0x9c48c83af0605) (w 0x2ec14989731516 0x25fc436888f125e 0x3400280250596 0x44c3618eed0046)) (q (w 0x14b2002c009003e 0x68430482871056 0x130c4a789770ba6 0x44c36180050992) (w 0x16011801f0012 0x13145d5847d0001 0x70a004c29b01ca 0x64237830b1486)))))) (q (q (q (q (q (w 0xf7c1f38009113e 0x2605d829b147e 0x3600283f10ed9 0x7e0db81190c65) (w 0xfc428787150689 0x32011c0050202 0x3600281011392 0xd0a012c22f0091)) (q (w 0x912013c32301fa 0x47a01ec00506fa 0x9a026c19f080a 0xda475d4027800a) (w 0x2af42aa8d35188a 0x4641a480071022 0x1560028062809f 0x24cc449805712e9))) (q (q (w 0xcc4384057932a 0xce4ca893312ea 0x50a02cc5510749 0xdcc0cf8b2105d6) (w 0x6c077405d800a 0x1ec40b8405f800a 0x1428740619cce 0x141ed82fe80c7)) (q (w 0x1ec040800080e3 0x206002834280ef 0xdfa041c0050681 0x1433a408b800a) (w 0x24e00283e08123 0x40204bc005068d 0x1407e40ab800a 0x2ce0028338815f)))) (q (q (q (w 0xcea05bc0050205 0x1418f40c1800a 0x32e0028320818b 0x12fa068c00509f5) (w 0x1406440d7800a 0x36600284ca8193 0x41206fc00509a1 0x1426b40e3800a)) (q (w 0x3b600284e481d7 0x14aa077c00503dd 0x143e840f1800a 0x3ee0028cb081e7) (w 0x30c207ec0050a3d 0x140c240ff800a 0x40e00282368203 0x5da082c0050311))) (q (q (w 0x142924109800a 0x4460028530821f 0x159208ac0050a79 0x141d4411b800a) (w 0x3e600280f8824b 0xee2095c0050b59 0x141e64133800a 0x4de002861a826b)) (q (w 0x18da09cc0050c51 0x141d3413b800a 0x50e0028288827f 0x1020a2c00502d5) (w 0x1401f4041800a 0x51e00281fe807f 0x2a20a5c0050495 0x141c940a9800a))))) (q (q (q (q (w 0x53e0028422829b 0xdf20aac0050701 0x140f94157800a 0x56e002837482b3) (w 0x7b20afc00506e5 0x140964163800a 0x11e0028046825b 0x1a20b3c00503a5)) (q (w 0x141d54069800a 0x5be002833282d7 0x962094c0050251 0x140984171800a) (w 0xed41e28440800b 0x4c632e89ad1766 0x268a0bac14f0105 0x3cc4d4417793ee))) (q (q (w 0x34c05f400f801e 0x34e6408924817f 0x1c640891f034d 0x3cc640891081e7) (w 0x3cc221892e81e7 0x4e4082800081e7 0xd2400881a682f3 0x4a4088856882f7)) (q (w 0x2ec2ad817b0202 0x41608282028223 0x5ee05780b70001 0x5fe05b81590101) (w 0x44037811101e5 0x4fa037c0f30692 0x5fc00080af024e 0x1cac062815f0252)))) (q (q (q (w 0x1bc02f8962815f 0x404057406f81e6 0x3cc037892f125a 0x414038406f8176) (w 0x43a038c0bb0196 0x34409c83ef103a 0x98a079cd9b02ae 0x3cc032810582ae)) (q (w 0x4e46cd80e50002 0x59a032c15701a2 0x25a079c0d10612 0x88c082409782b2) (w 0x5c40bc411180fa 0x55c062872b0252 0x49c03280d2824f 0x405b809680cb))) (q (q (w 0x196032806e812f 0x32c0b18111010d 0x56400080ab0106 0x55c0a780f9007a) (w 0x49c6408885007b 0x19603780651a2e 0x412043c0ab02e9 0x21c447802100d6)) (q (w 0x1d3c3c7830f0412 0x4e404b408782ae 0x49c0438918812f 0x404032c06f00ca) (w 0x1f944ba40878176 0x1064609834d0b8e 0x246205bc065010e 0x17e04380b700be)))))))) (q (q (q (q (q (q (q (w 0x21e03e822b0209 0x245a016c05f0059 0x1bc02f802d007e 0x248c4db89a2805b) (w 0x25b4037897b024e 0xb44bd8101005a 0x4244b640b78176 0xb3409940d3805a)) (q (w 0xa6c042902504ca 0xc240ab877101ea 0x37405f408581e6 0x43c3b782d30e8e) (w 0x25c00980790776 0x3cc184815701a2 0x2dc0ab8145038a 0x25ec08080d300de))) (q (q (w 0x18a016c0bb005a 0x11840aa87350e0e 0xf74067406f805a 0x196016806f00ca) (w 0x194016826d12c5 0x258a016c02d0086 0x2ec02f802d0202 0x128c00f82d6805b)) (q (w 0x7e1a480070ae2 0xb202fca811271 0x20a45de40659aea 0x274c08e89a1015a) (w 0x32bc200869b0d96 0x1744336861d135a 0x2c3449d406f8e76 0xb54378407981c2)))) (q (q (q (w 0xd9414d813505e6 0x3bc04b40ad82be 0x2de0af8221044e 0x24e452285270159) (w 0x392056c02d016e 0x4d41798265026e 0x376c05640bf8536 0x268c491802d1272)) (q (w 0x1e6016806500f2 0x6dc0378e75158d 0x174400389111236 0x3242037c0bb0e76) (w 0x37f430481b90b62 0x47413982710bfe 0x1cec01685d1036e 0x3ac1798ac0815b))) (q (q (w 0x221c36480ab0206 0x17440d28caf0536 0x24d40af80c50ea6 0x1bc056802d0176) (w 0x1be03c802d00ca 0xa6c132807d0295 0x8840af80c50102 0x314055810305e6)) (q (w 0x248c620889902be 0x19403c806f1272 0xc92037c02d0ba2 0x1be037807982aa) (w 0x80a056c4e11275 0x358400680230d7e 0x46402f400d8176 0x3ea00fc5d1003e))))) (q (q (q (q (w 0x11fc2bb864d0d0e 0x17442a98a4f1bb2 0x171440d40238c3a 0x17e0db8dff01b6) (w 0x9743c98b231579 0x17c3a08dd90046 0x33cc5f58dfd1bfe 0x19cc2738b5912a6)) (q (w 0x268c4c4899b12b6 0x8e05d81b70ba2 0x1f4a02fc1b70785 0x3cea067c40b0802) (w 0x33c02f81b70766 0x17e4cb838500be 0x38402f800d1131 0x24ea011c02d0046))) (q (q (w 0x8c02fc93901c2 0x7e037802d003e 0x4745c68a6f0531 0x9cc13885d10e76) (w 0xb2a011c1b7005a 0xb40378023126a 0x3ac101401f803e 0x1be059876a8047)) (q (w 0x169465283af14bd 0x1bc2b440ad815a 0x279c381870700df 0x39440568925194a) (w 0x2b600f802d0d22 0x7c05681251275 0x181c012843a815b 0x1f640248606804b)))) (q (q (q (w 0x6428180250802 0x2ac50788671cea 0x1c142891b123e 0x6dc4b08dbb0e76) (w 0xb412980bb0ba2 0x45a012c0ad003e 0x2ad449986911ca2 0x7e00f802d004a)) (q (w 0x55c0a280850389 0x9402389a2804b 0x960168571007a 0x564d180151325) (w 0x54070807f1321 0x19f402540158232 0x562e88119002a 0x268a01ec2cf1245))) (q (q (w 0x5401e803f0152 0xb400f8571004a 0x9602089a2802b 0x10c016800b0029) (w 0x5244c4400b803e 0x400a00ac0bb130e 0x123a00fc02d0016 0x4342aa8c4506d2)) (q (w 0x154039402d96b2 0xadc014804e8083 0xfc48c40478232 0x7c005897b00ca) (w 0x6c005c01f0086 0x12605d8965003f 0x35d4024404b961a 0x12401c891a8093)))))) (q (q (q (q (q (w 0x2ec005804b1262 0x12c02189308093 0x12605d8049130e 0x4c4025c44d1439) (w 0x26b463b85130bbe 0xc742068a831766 0x13e024873b1cea 0x2e41a7844d0089)) (q (w 0x1cec73a804f0302 0x1160248b49080e 0x196049902502cd 0x13c63b800f0fa5) (w 0x39d40cf80d50f62 0x1e4a007c0490e76 0x1bf418b89d30096 0x1a6c2f385df057e))) (q (q (w 0xcbc4d7878f0e9e 0x1cec0248349000e 0x53c17b82d08097 0x13e1848157037e) (w 0x7c005816912dd 0x24fc02240738692 0x7c039892d12d2 0x21c0648096808b)) (q (w 0xdc4b381570dae 0x12c335866d0ce6 0x10c40f180490a92 0x7c00585fd008a) (w 0x1b240ec8c06806f 0x34fc37880d70d52 0x35413582db075e 0xa6c0058549081a)))) (q (q (q (w 0x5ec10d404582be 0x1ec2d380a48097 0x12c35f89ef0ed6 0xebc4358bed13be) (w 0x354135820105b6 0x46c0058549081a 0x11648b804512de 0xd746c282510ed5)) (q (w 0x5440b5815f0452 0x114335866d0ce6 0x25bc48b80c50a92 0x7c01b80490016) (w 0xdc4b4800e808b 0x3e00f892d008a 0x10f403582db066d 0xdac083819f0282))) (q (q (w 0x1ca4114836707f6 0x3a022c0c502be 0x7c01b89170072 0x49449c400f8016) (w 0x7c17a896c806f 0x2f62039c00f02ee 0xc1c4b6407f8832 0x216005800f003e)) (q (w 0x21421e82e90215 0x106400f800b033e 0x364038842e810b 0x53c027814305ee) (w 0x214496808b037e 0x3c4b68771122e 0x25b4129801f0016 0x16ba027c01f001e))))) (q (q (q (q (w 0x94c48b807300fe 0x13c446800f12da 0x35d4488400f803e 0x55c00fc00f161a) (w 0x2c34007404f82be 0xec012805e80e3 0x3a012c5710bfa 0x314c50e40739aea)) (q (w 0x1cc48f85e503a2 0x1874226837113a6 0x12446680070e76 0x11c41bc4073801e) (w 0x1cc6ba891d1bc2 0x19400781130ea6 0x2ec3b8801f0612 0x19ac5e88ac080e7))) (q (q (w 0x7c184806500e6 0x2ec3a9800f0ee2 0x379c6298152803f 0x38e2039c00f0bca) (w 0x1a6c6f0407f88ca 0xdc44e98072810b 0x1fc39d861d089a 0x1ce0078049010a)) (q (w 0x14c62989610561 0x14e00785e51bc2 0x38e402986fb13a5 0x14e024800f00e6) (w 0xe42f282791265 0x2c00f80530cda 0x940388049001e 0x3c005804f00e2)))) (q (q (q (w 0x70c06e8b72803f 0x34fc378801300fa 0x152414d804b1426 0x55c09a811b05e6) (w 0x1ce5da800e804b 0x4d40258223017d 0x1cc042c17700ff 0x27ba039c01f009e)) (q (w 0xa6c37986c70f6a 0x2ec00587710a92 0x1dc41a48065010f 0xc2404287530ae2) (w 0x21c049809680cb 0x19449183090732 0x2143a980731272 0x3c2b8801f009e))) (q (q (w 0xb40208abc803f 0x1f643e98c3b102a 0x4b402f402d96b2 0x15c42fe803b0083) (w 0xee038800f0016 0xec024867300a5 0x264820403b803e 0x12c509814d0386)) (q (w 0x45408d854913be 0x984066804f826a 0x2c0078431003e 0xd344c840538076) (w 0x2a039c67d00cb 0x1cc37840859426 0x20c073822c80e7 0x91c22784510196))))))) (q (q (q (q (q (q (w 0x1df403a819500e6 0x179404789a30e76 0x22644918419001e 0x21dc2a4801f11a6) (w 0x24e400580850382 0x332029c03b00a6 0x1dc051400d801a 0x4c0e182f90132)) (q (w 0x186409a8115026e 0x3342a489df0096 0x3649c800b001a 0x4e05d80230101) (w 0x4c011c0e7043d 0x21dc0488113029a 0x31400680e30382 0x3c01d8053003e))) (q (q (w 0x2c183800d8016 0x24cc29c8910801f 0x32940218707006e 0x2ad402485490d22) (w 0x34038800f0e5a 0x3412980bb0016 0x2ec4c1812e8017 0x246c4c5801d002a)) (q (w 0x2c05d8007130e 0x2c73681c8801b 0x81c1558488801f 0xe8401e401f8016) (w 0x7c2b880e10946 0x8f44d1401f8862 0x2c00f89a512da 0x25ec012807e806f)))) (q (q (q (w 0x7c49189a312ba 0x6dc148401f806e 0x9600582ab040e 0x18c5078bdf0245) (w 0x25c401dc0ab006f 0x26aa024c00b0036 0x6c0248031073e 0x81c00f800b0862)) (q (w 0x96005802504fe 0x156c594817b0ad1 0x9400589a512da 0x1265f2804c8063) (w 0x12e024891f02d9 0x2c0558037124d 0xde024804b1232 0x3e140e5809b00c1))) (q (q (w 0x22145db81ab1642 0x19b4024891f006e 0x7c3a9861d000e 0x3102006c031001a) (w 0x25744bd40378b9e 0x3449189a50076 0x2262024c00b0062 0x248c00f804917ca)) (q (w 0x3c4583400d801a 0x7541b340018002 0x25c40b580b70e4a 0x2c0af80c50476) (w 0x4fc1138146803f 0x1c940af80c506d6 0x3352024c00b134e 0x10ec21f84ef07fe))))) (q (q (q (q (w 0x7641d7887d0c5e 0x4f407380810106 0x7c0708049020e 0x5430e866d03d2) (w 0x57c21880af033e 0x65a00ac00d018a 0x1c940af80c50856 0x60bd8000803f)) (q (w 0x5ec44e822700b9 0xc04080e70156 0x126005815f018a 0x3b2000c7250001) (w 0xdac1b3810715de 0x7c0818001044e 0x543a980490e4a 0x1914647843102fe))) (q (q (w 0x340cf815f018a 0xa8406b40158176 0xd9c02d81d502c6 0x40c000822706d6) (w 0x1c940af80c502fe 0x544d28001803e 0x10c43228c8f001a 0x1222006c0bb0016)) (q (w 0x2c493800b133e 0x8242438e8c802b 0x83c2e38d390afa 0x1254238801f8232) (w 0x2416589188093 0x247401e891f01c2 0x9400e800d0092 0x25740184015802a)))) (q (q (q (w 0x22012c0151246 0x26443908a3f067e 0x944bd89a5001a 0x2652004c00b002a) (w 0x2ec0058c8f0002 0x24218800d008a 0x55c058400180f2 0xc0ab802701ca)) (q (w 0xe0058001127a 0x2649a82cb00bd 0x5bc38b400d8002 0x1a404b816700fa) (w 0x5618481570536 0xc00e81fb001a 0x24e2006c00b0002 0xc000800d002a))) (q (q (w 0x4dc0728a72801b 0xa6c2f885eb0032 0x54000892f13de 0x7f2000c003001a) (w 0x2001c06300b2 0x1c54009400180f2 0x2ac0318d6104c2 0x1f4a006c00111a6)) (q (w 0x29c2b1804714de 0x40808119036e 0xb2c4d340158176 0x2c080899f01c2) (w 0x58200cc0bb0002 0x40400c89a50086 0x9605d800b0002 0x9e11987a31c61)))))) (q (q (q (q (q (w 0x64018c2531349 0x660058025124e 0x44af899f15d9 0x22414e40258016) (w 0x1ab40ee83cf013e 0x1ac09081c10186 0x27ac023887b161e 0x24f40ca86c30042)) (q (w 0x7d4006889d004a 0x262c4cf872d0ce6 0x25c449381190a92 0x2ec00580010036) (w 0x1c1c03785388043 0x329434889950e06 0x844d28ab513ce 0x25fc2a4898b124e))) (q (q (w 0x2c05d80010032 0x1b0c001887a8043 0x6c4b885490226 0x182001c0010016) (w 0x227463a8b21056a 0x67c5378b590006 0x267c0fa8039127a 0x2c00d897112be)) (q (w 0x25fc01080310002 0x3a92001c00b0032 0x121c1048211002a 0x155462280c71d16) (w 0x2d6401480ff0632 0x40408c81b71aae 0x36a00ac0bb0002 0x6842e989b31d26)))) (q (q (q (w 0x145c14540199336 0x4080867d0043 0x7c01040258176 0x46416c8019004a) (w 0x57408080e1000e 0xf200cc0bb0002 0x1cb400c891f0596 0x2ec000801d0202)) (q (w 0x6c44cd8e248033 0x355c00a8b5914ee 0x40808119036e 0x19cc01340158176) (w 0x24d444380471786 0x1cb456e805f1262 0x8605d80010202 0x174c0158dd31365))) (q (q (w 0x1e7440a800116b2 0x40545ac802781d2 0x40444d81ad13d6 0x217a015c0bb0002) (w 0x7c37888930d92 0x94339854d061a 0x407c08c889110b2 0x40407080210056)) (q (w 0xc6c05d8001000e 0x38400380150056 0x400180190202 0x172411c40158176) (w 0x8cc5e187a30a0e 0xf44428673035a 0x6400a891f1236 0x7439680070202))))) (q (q (q (q (w 0x5605d80010006 0x34d41a98055030d 0x15c10888ab1c76 0x1c0ae844301ee) (w 0x19cc00e89630232 0x2c00089731232 0x37247da40198176 0x408c81991c4a)) (q (w 0x844046885e803f 0x223c00f80f712ea 0x258c08c86730032 0x5448c897312ee) (w 0x4001801d000e 0x2ec08040158176 0x764ae80198002 0x6ec186817d07e5))) (q (q (w 0x53c055901f10ee 0x268a00fcda70002 0x378a010c93901fa 0x2642012c0bb0cfa) (w 0x1ab40ee8025199e 0x44c38753051a 0x4644cb81210176 0x840008877061a)) (q (w 0xa409e80e90b8a 0x22640d68119203e 0xc6d38939003e 0x64003801d0002) (w 0x540018da71246 0x560018015058a 0x399c014895301fd 0x2d6408980198ba6)))) (q (q (q (w 0x40400ec001036e 0x13f400080bb02ba 0x7e05d80010202 0x433981e9001d) (w 0x40898100801f 0x8fc05040218176 0x960008673001e 0x27ac01080270279)) (q (w 0x3840db8b591136 0x2ec000801f0202 0x4040d8801c803f 0x13f400f80bb0002) (w 0x2405d80010202 0x40400a803f0e5a 0x92004c0bb0002 0x1f3c3ec88491016))) (q (q (w 0xb741b7401d83d2 0x37e43d8801d005a 0x57400ec00114de 0xb0c4a189770692) (w 0x24bc0cf8973000a 0x2413f8015007e 0x1605d800b0002 0x2c8400fc2dd00c1)) (q (w 0x29bc5ac8005111e 0x9fc161892f033e 0xfc00489771286 0x16000800b002a) (w 0x266d3806d1345 0x255c0db8b590031 0x40408980031b4e 0x660ae80bb0002))))))))) (q (q (q (q (q (w 0x16ec01b84811035 0x862e283c71a82 0x261c4ab8997021a 0x40db8da70202) (w 0x3a401040258176 0x255c4cb8025027a 0x369c0db8101130e 0x6444c80bb0002)) (q (w 0x1400180091b4e 0x366c59b4009802a 0x37c09d817b0026 0x3146d389390122) (w 0x2416240138002 0xc00a80050026 0x22345f2823a800b 0x6c0b9896d02d2))) (q (q (w 0x2d479c40098016 0x1c492809d1136 0x11c74f40158002 0x221444a811f014e) (w 0x318400f40198002 0x29bc00c83c71642 0x1c0708b59002a 0x11bc0c980090036)) (q (w 0x260008da7001a 0x101416d83e700c9 0x64c20284370002 0x13c4d183c708de) (w 0x248c6d388990862 0x369c130800d0012 0x421880050006 0xa740b287648013)))) (q (q (q (w 0x1ab40ee83cf013e 0x24c449a86730242 0x48200ac0bb0002 0x21bc43982110d0e) (w 0x541ef81c10066 0x2ec000846f0bfa 0x70448840158016 0x3a42e2801510c6)) (q (w 0x5040148075006a 0x3400380bd027a 0x384020846f0326 0x42fe801b1b4e) (w 0x369c04a40078016 0x4640e088770046 0x11bc00389231272 0xc00481fb1b4e))) (q (q (w 0x2c00080050036 0x3a5c53b8822800f 0x3c10482130482 0x5c3e789671092) (w 0x10241ff82e30f8a 0x3145ec843f07f6 0xd2400882ad033e 0x2c05d800112ca)) (q (w 0x8ec218839f111a 0x37ec21e40098016 0x29dc2e28e9d0876 0x226c1e18e6701d2) (w 0x2d641a485c1005e 0x72006c001033e 0x224444a80010ce6 0x182007c0bb1112))))) (q (q (q (w 0x2c8463082dd1b42 0x2d64089800f078e 0x24006800114de 0x4ac0cf83490036) (w 0xc00280070076 0x260ad80948003 0xaba006c47500a1 0x3047a6877f07b2)) (q (w 0x27bc21481d50166 0x3459a806716a6 0x4004817b00f6 0x314237803b0386) (w 0xc003815b0e4a 0x1602000c431000a 0x221c77880e717be 0x4c0fd803b0072))) (w 0xc00d80070002 0xb000a 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h110 h120 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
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
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R u1 Z3 1),(R u1 Z3 1)⟩,Z931,Z1557,Z2439⟩,⟨⟨(R u100 Z180 100),Z3943,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1064 85),(R u106 Z1755 106),(R u100 Z2681 100)⟩,⟨⟨(R u106 Z504 106),Z4041,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1222,(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u15 Z731 15),Z4141,(R u15 Z731 15),(R u15 Z731 15)⟩,Z1435,Z2207,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,Z1583,Z2537⟩,⟨⟨(R Z323 u5 5),Z3982,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1104 85),Z1817,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u15 Z529 15),Z4060,(R u15 Z529 15),(R u15 Z529 15)⟩,(R u121 Z1268 121),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨⟨(R u15 (R u12 Z784 12) 15),Z4161,(R u15 (R u12 Z784 12) 15),(R u15 (R u12 Z784 12) 15)⟩,(R u85 Z1481 85),(R u37 Z2291 37),Z3351⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3811,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,Z1634,(R Z2592 u122 122)⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,(R u21 Z1143 21),(R u37 Z1875 37),(R u120 Z2795 120)⟩,⟨⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z4084,(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140)⟩,(R Z1337 u122 122),(R u100 Z2050 100),(R u57 Z3117 57)⟩,⟨Z823,Z1513,(R Z2352 u42 42),Z3491⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3901,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,(R u37 (R u1 Z1666 1) 37),Z2642⟩,⟨⟨(R u65 Z449 65),Z4020,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1190,(R u101 Z1901 101),Z2850⟩,⟨⟨Z683,Z4102,Z683,Z683⟩,Z1386,(R u121 Z2102 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z898,Z1537,Z2399,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R u1 Z9 1),(R u1 Z9 1)⟩,Z936,(R u15 Z1561 15),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z247,Z3947,Z247,Z247⟩,(R u85 Z1069 85),Z1782,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4045,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,(R u120 Z1226 120),(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨⟨(R (R u15 Z745 15) u143 143),Z4146,(R (R u15 Z745 15) u143 143),(R (R u15 Z745 15) u143 143)⟩,(R Z1444 u76 76),(R Z2217 u108 108),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3694,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,Z1592,Z2560⟩,⟨⟨Z345,Z3986,Z345,Z345⟩,(R u85 Z1109 85),(R u100 Z1850 100),Z2753⟩,⟨⟨Z558,Z4065,Z558,Z558⟩,Z1282,Z2020,(R u121 Z3040 121)⟩,⟨(R u12 Z788 12),(R u85 Z1490 85),(R u101 Z2317 101),Z3382⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,(R (R Z1013 u28 28) u148 148),Z1640,Z2607⟩,⟨⟨(R u1 Z411 1),Z4006,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1157 85),(R u37 Z1880 37),Z2806⟩,⟨⟨(R u15 Z622 15),Z4088,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1341,(R u120 (R u100 Z2054 100) 120),(R u121 Z3138 121)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1517,Z2383,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3905,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1044 21),(R u101 (R u65 Z1692 65) 101),Z2646⟩,⟨⟨(R u12 Z460 12),Z4026,(R u12 Z460 12),(R u12 Z460 12)⟩,Z1199,(R u37 Z1907 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R Z693 u142 142),Z4127,(R Z693 u142 142),(R Z693 u142 142)⟩,Z1390,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨Z904,Z1541,Z2409,Z3555⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3645,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z1566,(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z284,Z3953,Z284,Z284⟩,(R u21 Z1078 21),(R u100 Z1796 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4050,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,(R u57 Z1239 57),(R u37 Z1971 37),(R u121 Z2942 121)⟩,⟨⟨(R (R u15 Z749 15) u143 143),Z4151,(R (R u15 Z749 15) u143 143),(R (R u15 Z749 15) u143 143)⟩,(R u21 Z1449 21),(R Z2221 u108 108),Z3319⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R u1 Z41 1),(R u1 Z41 1)⟩,Z981,Z1606,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z359,Z3990,Z359,Z359⟩,Z1129,(R (R u100 Z1865 100) u108 108),(R Z2775 u56 56)⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4071,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2042 100),(R (R Z3100 u122 122) u128 128)⟩,⟨Z793,Z1501,Z2332,Z3412⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1026,Z1649,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z429 u137 137),Z4012,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u85 Z1168 85),(R u101 Z1889 101),(R Z2830 u56 56)⟩,⟨⟨Z654,Z4092,Z654,Z654⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2064,Z3155⟩,⟨(R u85 (R u65 Z862 65) 85),Z1521,Z2388,Z3519⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3911,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u21 Z1049 21),Z1712,Z2656⟩,⟨⟨(R u12 Z471 12),Z4031,(R u12 Z471 12),(R u12 Z471 12)⟩,Z1213,(R u37 Z1913 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z702,Z4132,Z702,Z702⟩,Z1421,Z2170,Z3211⟩,⟨Z922,Z1545,Z2416,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R u65 Z23 65),(R u65 Z23 65)⟩,Z956,(R u15 Z1572 15),(R (R (R Z2487 u108 108) u110 110) u128 128)⟩,⟨⟨(R Z298 u69 69),Z3958,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1083 21),(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u12 Z522 12),Z4056,(R u12 Z522 12),(R u12 Z522 12)⟩,(R u57 Z1251 57),(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨⟨(R u15 Z780 15),Z4157,(R u15 Z780 15),(R u15 Z780 15)⟩,(R u21 Z1458 21),(R u37 Z2281 37),Z3324⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,(R u65 Z63 65),(R u65 Z63 65)⟩,Z988,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2586⟩,⟨⟨(R Z378 u136 136),Z3998,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u21 Z1133 21),(R (R u100 Z1869 100) u108 108),(R u120 Z2791 120)⟩,⟨⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z4076,(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R u12 Z586 12) u28 28) u140 140)⟩,Z1326,Z2046,Z3105⟩,⟨Z797,Z1507,Z2344,Z3446⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3896,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1030,(R Z1656 u128 128),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u65 Z441 65),Z4016,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1180,(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1375,(R Z2086 u42 42),Z3168⟩,⟨Z883,Z1530,(R u15 Z2392 15),Z3525⟩⟩,⟨⟨⟨Z173,Z3916,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1751 100),Z2677⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,(R u120 Z1218 120),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨⟨Z718,Z4136,Z718,Z718⟩,Z1427,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z926,Z1551,(R Z2432 u79 79),Z3608⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,Z1558,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u100 Z183 100),Z3944,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1065 85),(R u106 Z1756 106),Z2682⟩,⟨⟨(R u106 Z505 106),Z4042,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u120 Z1223 120),Z1958,(R u121 Z2935 121)⟩,⟨⟨(R u15 Z734 15),Z4142,(R u15 Z734 15),(R u15 Z734 15)⟩,Z1438,Z2213,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R u65 Z32 65),(R u65 Z32 65)⟩,Z968,Z1584,Z2541⟩,⟨⟨Z332,Z3983,Z332,Z332⟩,(R u85 Z1106 85),(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u15 Z531 15),Z4062,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R u121 Z3037 121)⟩,⟨⟨(R u15 Z785 15),Z4165,(R u15 Z785 15),(R u15 Z785 15)⟩,(R u85 Z1482 85),(R Z2299 u173 173),Z3373⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,Z999,Z1635,(R Z2593 u122 122)⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,(R u21 Z1144 21),(R u37 Z1876 37),Z2796⟩,⟨⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z4085,(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140)⟩,(R Z1338 u122 122),(R u120 Z2051 120),(R u57 Z3118 57)⟩,⟨(R (R Z824 u76 76) u79 79),Z1514,(R Z2354 u42 42),Z3495⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3902,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u37 (R u1 Z1672 1) 37),Z2643⟩,⟨⟨(R u65 Z450 65),Z4021,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1193,(R u101 (R Z1904 u69 69) 101),Z2852⟩,⟨⟨Z684,Z4124,Z684,Z684⟩,Z1387,(R u121 Z2106 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z899,Z1538,(R u15 Z2400 15),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,(R u1 Z10 1),(R u1 Z10 1)⟩,Z941,Z1562,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z262,Z3948,Z262,Z262⟩,(R u85 (R Z1075 u69 69) 85),Z1785,(R u120 Z2686 120)⟩,⟨⟨(R u12 Z515 12),Z4047,(R u12 Z515 12),(R u12 Z515 12)⟩,(R u120 Z1227 120),(R u37 Z1962 37),(R u121 Z2939 121)⟩,⟨⟨(R (R u15 Z746 15) u143 143),Z4147,(R (R u15 Z746 15) u143 143),(R (R u15 Z746 15) u143 143)⟩,(R Z1445 u76 76),(R Z2218 u108 108),Z3263⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3696,(R u1 Z38 1),(R u1 Z38 1)⟩,Z972,Z1597,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3987,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1111 85),(R u100 Z1851 100),Z2770⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4066,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,Z1288,Z2026,(R u121 Z3041 121)⟩,⟨(R u12 Z789 12),(R u85 Z1493 85),(R u101 Z2320 101),Z3384⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1014 u28 28) u148 148),Z1643,Z2610⟩,⟨⟨(R u1 Z414 1),Z4007,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u85 Z1159 85),(R u37 Z1882 37),Z2823⟩,⟨⟨(R u15 Z631 15),Z4089,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1358,(R u100 Z2055 100),(R u121 Z3143 121)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1518,Z2385,Z3505⟩⟩,⟨⟨⟨Z141,Z3908,Z141,Z141⟩,(R u21 Z1045 21),(R u101 (R u65 Z1698 65) 101),Z2647⟩,⟨⟨(R u12 Z462 12),Z4027,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1204 u56 56),(R u37 Z1908 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R Z695 u142 142),Z4128,(R Z695 u142 142),(R Z695 u142 142)⟩,Z1391,(R (R (R u106 Z2167 106) u108 108) u122 122),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z906,Z1542,Z2411,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,(R u15 Z1569 15),(R (R (R Z2484 u108 108) u110 110) u128 128)⟩,⟨⟨Z287,Z3954,Z287,Z287⟩,(R u21 Z1079 21),(R u100 Z1797 100),(R u120 Z2691 120)⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4051,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,(R u57 Z1242 57),(R u37 Z1972 37),(R u121 Z2943 121)⟩,⟨⟨Z777,Z4152,Z777,Z777⟩,(R u21 Z1452 21),Z2222,Z3321⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,Z1608,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z360,Z3991,Z360,Z360⟩,(R u21 Z1130 21),(R (R u100 Z1866 100) u108 108),(R Z2776 u56 56)⟩,⟨⟨(R u12 Z566 12),Z4072,(R u12 Z566 12),(R u12 Z566 12)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 (R u100 Z2043 100) 120),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R u12 Z794 12),Z1503,Z2333,Z3415⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,Z1653,(R Z2617 u179 179)⟩,⟨⟨(R u65 Z434 65),Z4013,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1169 85),(R u101 Z1890 101),(R u120 Z2837 120)⟩,⟨⟨(R (R Z665 u69 69) u79 79),Z4093,(R (R Z665 u69 69) u79 79),(R (R Z665 u69 69) u79 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u57 Z2076 57),Z3158⟩,⟨(R u85 (R u65 Z868 65) 85),Z1525,(R u15 Z2389 15),Z3521⟩⟩,⟨⟨⟨(R u12 Z155 12),Z3912,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u21 Z1050 21),(R (R Z1734 u36 36) u42 42),Z2662⟩,⟨⟨(R u12 Z473 12),Z4032,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u120 Z1215 120),(R Z1931 u166 166),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z703,Z4133,Z703,Z703⟩,Z1422,Z2181,Z3231⟩,⟨Z923,Z1546,Z2420,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3665,(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R u15 Z1573 15),Z2488⟩,⟨⟨Z300,Z3959,Z300,Z300⟩,(R u21 Z1085 21),(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u15 Z524 15),Z4057,(R u15 Z524 15),(R u15 Z524 15)⟩,(R u57 Z1254 57),(R u101 Z1986 101),(R u121 Z3027 121)⟩,⟨⟨(R u15 Z781 15),Z4158,(R u15 Z781 15),(R u15 Z781 15)⟩,(R u21 Z1462 21),(R u37 Z2284 37),Z3325⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3749,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2588 u122 122)⟩,⟨⟨Z396,Z3999,Z396,Z396⟩,(R u21 Z1140 21),(R (R u100 Z1870 100) u108 108),(R u120 Z2792 120)⟩,⟨⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z4077,(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R u12 Z587 12) u44 44) u140 140)⟩,Z1328,(R u120 Z2047 120),(R u57 Z3106 57)⟩,⟨Z817,Z1510,Z2345,Z3447⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3898,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1032,(R Z1657 u128 128),Z2632⟩,⟨⟨(R u65 Z443 65),Z4017,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1182,(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4099,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1379,(R u121 (R u106 Z2093 106) 121),Z3178⟩,⟨Z894,Z1532,Z2394,Z3545⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3917,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1060 85),(R u106 (R u100 Z1752 100) 106),(R u120 Z2678 120)⟩,⟨⟨(R u106 Z492 106),Z4036,(R u106 Z492 106),(R u106 Z492 106)⟩,Z1219,(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨⟨(R Z722 u110 110),Z4138,(R Z722 u110 110),(R Z722 u110 110)⟩,Z1429,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z927,Z1553,(R Z2434 u79 79),Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3635,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,(R u15 Z1559 15),(R (R Z2457 u44 44) u176 176)⟩,⟨⟨(R u100 Z186 100),Z3945,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1066 85),(R u106 Z1758 106),(R u100 Z2683 100)⟩,⟨⟨(R Z506 u76 76),Z4043,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u120 Z1224 120),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨⟨(R u15 Z740 15),Z4143,(R u15 Z740 15),(R u15 Z740 15)⟩,(R Z1441 u76 76),Z2214,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z969,Z1586,Z2548⟩,⟨⟨Z333,Z3984,Z333,Z333⟩,(R u85 Z1107 85),(R u100 Z1847 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z532,Z4063,Z532,Z532⟩,(R u121 Z1274 121),Z2009,(R u121 Z3038 121)⟩,⟨⟨(R u15 Z786 15),Z4166,(R u15 Z786 15),(R u15 Z786 15)⟩,(R u85 Z1487 85),(R u101 Z2313 101),Z3375⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3817,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,Z1637,Z2594⟩,⟨⟨Z406,Z4004,Z406,Z406⟩,(R Z1154 u151 151),(R u37 Z1878 37),Z2797⟩,⟨⟨Z618,Z4086,Z618,Z618⟩,(R Z1339 u122 122),Z2052,(R u121 Z3132 121)⟩,⟨(R (R Z825 u76 76) u79 79),Z1515,(R Z2355 u42 42),Z3498⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3903,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1040,(R u37 (R u1 Z1677 1) 37),Z2644⟩,⟨⟨Z455,Z4024,Z455,Z455⟩,Z1194,Z1905,Z2858⟩,⟨⟨Z689,Z4125,Z689,Z689⟩,Z1388,(R u121 Z2109 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z901,Z1539,(R u15 Z2401 15),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,(R u1 Z11 1),(R u1 Z11 1)⟩,Z943,(R u15 Z1563 15),Z2470⟩,⟨⟨(R Z270 u5 5),Z3951,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R Z1787 u36 36),(R u100 Z2687 100)⟩,⟨⟨(R u12 Z516 12),Z4048,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u120 Z1228 120),(R u37 Z1969 37),(R u121 Z2940 121)⟩,⟨⟨(R (R u15 Z747 15) u143 143),Z4148,(R (R u15 Z747 15) u143 143),(R (R u15 Z747 15) u143 143)⟩,(R Z1446 u76 76),(R Z2219 u108 108),Z3317⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R u1 Z39 1),(R u1 Z39 1)⟩,Z979,(R Z1603 u79 79),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3988,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1112 85),(R u100 Z1854 100),Z2771⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4069,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1305,(R (R Z2034 u36 36) u56 56),Z3052⟩,⟨(R u12 Z790 12),Z1496,(R u101 Z2322 101),Z3385⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1015 u28 28) u148 148),Z1644,Z2613⟩,⟨⟨(R u1 Z415 1),Z4008,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1166 85),(R u37 Z1885 37),Z2824⟩,⟨⟨(R Z643 u5 5),Z4090,(R Z643 u5 5),(R Z643 u5 5)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u120 (R u100 Z2056 100) 120),(R u121 Z3144 121)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1519,(R u15 Z2386 15),Z3506⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3909,(R u12 Z146 12),(R u12 Z146 12)⟩,(R u21 Z1046 21),(R u101 (R u65 Z1703 65) 101),Z2649⟩,⟨⟨Z465,Z4028,Z465,Z465⟩,(R Z1205 u56 56),(R u37 Z1910 37),(R u120 Z2908 120)⟩,⟨⟨Z698,Z4130,Z698,Z698⟩,Z1392,(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩,⟨Z920,Z1543,Z2413,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R u65 Z21 65),(R u65 Z21 65)⟩,Z953,(R u15 Z1570 15),(R (R Z2485 u110 110) u128 128)⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,(R u21 Z1080 21),(R u100 Z1798 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u12 Z520 12),Z4052,(R u12 Z520 12),(R u12 Z520 12)⟩,(R u57 Z1245 57),(R u37 Z1974 37),(R u121 Z2944 121)⟩,⟨⟨(R u15 (R u12 Z778 12) 15),Z4153,(R u15 (R u12 Z778 12) 15),(R u15 (R u12 Z778 12) 15)⟩,(R u21 Z1455 21),Z2276,Z3322⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3745,(R u1 Z44 1),(R u1 Z44 1)⟩,Z983,Z1620,Z2580⟩,⟨⟨(R Z375 u136 136),Z3992,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u21 Z1131 21),(R u100 Z1867 100),(R Z2777 u56 56)⟩,⟨⟨(R u12 Z567 12),Z4073,(R u12 Z567 12),(R u12 Z567 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2044 100),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u12 Z795 12),Z1504,Z2339,Z3417⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1028,(R Z1654 u128 128),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u65 Z437 65),Z4014,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1170 85),(R u101 Z1891 101),(R u120 Z2838 120)⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4094,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1372,(R u57 Z2080 57),Z3166⟩,⟨(R u85 (R u65 Z873 65) 85),Z1527,Z2390,Z3522⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3913,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u21 Z1052 21),(R u106 (R u100 Z1749 100) 106),(R u120 Z2674 120)⟩,⟨⟨Z476,Z4033,Z476,Z476⟩,Z1216,(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨⟨Z708,Z4134,Z708,Z708⟩,Z1424,Z2188,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z924,Z1547,Z2425,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,Z959,Z1575,(R u57 Z2490 57)⟩,⟨⟨(R u15 Z305 15),Z3960,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1102 u150 150),Z1808,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u15 Z525 15),Z4058,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1256,(R u101 Z1987 101),(R u121 Z3028 121)⟩,⟨⟨(R u15 (R u12 Z782 12) 15),Z4159,(R u15 (R u12 Z782 12) 15),(R u15 (R u12 Z782 12) 15)⟩,(R u85 Z1475 85),(R u37 Z2287 37),Z3327⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2589 u122 122)⟩,⟨⟨Z400,Z4000,Z400,Z400⟩,(R u21 Z1141 21),(R u37 Z1873 37),(R u120 Z2793 120)⟩,⟨⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z4078,(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140)⟩,Z1331,(R u100 Z2048 100),(R u57 Z3111 57)⟩,⟨Z818,Z1511,Z2349,Z3488⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3899,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R Z1658 u128 128),Z2639⟩,⟨⟨(R u65 Z446 65),Z4018,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1187,(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,Z1384,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z896,Z1533,(R u15 Z2395 15),Z3546⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3941,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1061 85),(R u106 (R u100 Z1753 100) 106),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u106 Z495 106),Z4037,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1220,(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨⟨(R Z723 u110 110),Z4139,(R Z723 u110 110),(R Z723 u110 110)⟩,Z1431,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3237 u59 59) u191 191)⟩,⟨Z929,Z1554,Z2435,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,Z934,Z1560,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R Z188 u76 76),Z3946,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u85 Z1068 85),Z1765,(R u120 Z2684 120)⟩,⟨⟨Z512,Z4044,Z512,Z512⟩,Z1225,(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨⟨(R u15 Z743 15),Z4145,(R u15 Z743 15),(R u15 Z743 15)⟩,(R Z1443 u76 76),Z2215,(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z35,Z3691,Z35,Z35⟩,Z970,Z1588,Z2553⟩,⟨⟨Z336,Z3985,Z336,Z336⟩,(R u85 Z1108 85),(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z554,Z4064,Z554,Z554⟩,(R u121 Z1277 121),Z2011,(R u121 Z3039 121)⟩,⟨⟨(R u15 Z787 15),Z4167,(R u15 Z787 15),(R u15 Z787 15)⟩,(R u85 Z1488 85),(R u101 Z2316 101),Z3376⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3818,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1011 u28 28) u148 148),Z1638,Z2604⟩,⟨⟨(R u1 Z408 1),Z4005,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1156 85),(R u37 Z1879 37),Z2804⟩,⟨⟨(R u15 Z621 15),Z4087,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1340 u122 122),(R u120 Z2053 120),(R u121 Z3137 121)⟩,⟨Z830,Z1516,Z2382,Z3500⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3904,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1041,(R u37 (R u1 Z1678 1) 37),Z2645⟩,⟨⟨Z459,Z4025,Z459,Z459⟩,Z1196,(R u37 Z1906 37),(R u120 Z2888 120)⟩,⟨⟨(R Z692 u142 142),Z4126,(R Z692 u142 142),(R Z692 u142 142)⟩,Z1389,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z903,Z1540,(R u15 Z2402 15),Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R u1 Z16 1),(R u1 Z16 1)⟩,Z944,(R u15 Z1565 15),(R (R (R Z2482 u108 108) u110 110) u128 128)⟩,⟨⟨(R Z272 u5 5),Z3952,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1077 21),(R Z1788 u36 36),Z2688⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4049,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,Z1235,(R u37 Z1970 37),(R u121 Z2941 121)⟩,⟨⟨(R (R u15 Z748 15) u143 143),Z4149,(R (R u15 Z748 15) u143 143),(R (R u15 Z748 15) u143 143)⟩,Z1447,(R Z2220 u108 108),Z3318⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3699,(R u1 Z40 1),(R u1 Z40 1)⟩,Z980,(R Z1605 u79 79),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3989,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1128,(R u100 Z1857 100),Z2773⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4070,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2036 u36 36) u56 56),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z791,Z1500,(R Z2325 u110 110),Z3386⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1016,Z1646,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u1 Z421 1),Z4011,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u85 Z1167 85),(R u37 (R Z1888 u5 5) 37),(R Z2829 u56 56)⟩,⟨⟨Z651,Z4091,Z651,Z651⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u120 Z2057 120),(R u121 Z3150 121)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1520,Z2387,Z3517⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3910,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u21 Z1048 21),(R u101 (R u65 Z1704 65) 101),Z2651⟩,⟨⟨(R u12 Z470 12),Z4029,(R u12 Z470 12),(R u12 Z470 12)⟩,(R Z1206 u56 56),(R u37 Z1911 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z700,Z4131,Z700,Z700⟩,Z1393,(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z921,Z1544,Z2414,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R u65 Z22 65),(R u65 Z22 65)⟩,Z954,Z1571,(R (R Z2486 u108 108) u128 128)⟩,⟨⟨Z293,Z3956,Z293,Z293⟩,(R u21 Z1081 21),(R u100 Z1799 100),(R u100 Z2693 100)⟩,⟨⟨(R u12 Z521 12),Z4055,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u57 Z1248 57),(R Z1983 u167 167),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u15 Z779 15),Z4156,(R u15 Z779 15),(R u15 Z779 15)⟩,(R u21 Z1456 21),(R u37 Z2278 37),Z3323⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3746,(R u1 Z45 1),(R u1 Z45 1)⟩,Z985,(R (R Z1627 u28 28) u160 160),Z2583⟩,⟨⟨(R Z376 u136 136),Z3997,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u21 Z1132 21),(R (R u100 Z1868 100) u108 108),(R u120 Z2790 120)⟩,⟨⟨(R u12 Z576 12),Z4074,(R u12 Z576 12),(R u12 Z576 12)⟩,Z1325,(R u120 Z2045 120),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u12 Z796 12),Z1506,Z2343,Z3418⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3868,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1029,(R Z1655 u128 128),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u65 Z440 65),Z4015,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1171 85),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4097,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1373,(R u57 Z2083 57),Z3167⟩,⟨(R u85 (R u65 Z875 65) 85),Z1529,(R u15 Z2391 15),Z3524⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3915,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1057 21),(R u100 Z1750 100),(R u100 Z2676 100)⟩,⟨⟨(R Z484 u42 42),Z4034,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u120 Z1217 120),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨⟨Z709,Z4135,Z709,Z709⟩,Z1425,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z925,Z1550,(R Z2430 u79 79),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3668,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,Z1580,(R u121 Z2516 121)⟩,⟨⟨(R u15 Z309 15),Z3981,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1103 85),Z1811,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z528,Z4059,Z528,Z528⟩,(R u121 Z1265 121),(R u101 Z1995 101),(R u121 Z3029 121)⟩,⟨⟨(R u15 (R u12 Z783 12) 15),Z4160,(R u15 (R u12 Z783 12) 15),(R u15 (R u12 Z783 12) 15)⟩,(R u85 Z1478 85),(R u37 Z2290 37),Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122)⟩,⟨⟨Z402,Z4001,Z402,Z402⟩,(R u21 Z1142 21),(R u37 Z1874 37),(R u120 Z2794 120)⟩,⟨⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z4083,(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,(R Z1336 u122 122),(R u120 (R u100 Z2049 100) 120),(R u57 Z3112 57)⟩,⟨Z819,Z1512,(R Z2351 u42 42),Z3489⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3900,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z1659,Z2641⟩,⟨⟨(R u65 Z447 65),Z4019,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1188,(R u101 Z1898 101),Z2849⟩,⟨⟨Z674,Z4101,Z674,Z674⟩,Z1385,(R u121 (R u106 Z2100 106) 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z897,Z1536,(R u15 Z2398 15),Z3547⟩⟩,⟨⟨⟨Z179,Z3942,Z179,Z179⟩,(R u85 Z1062 85),(R u100 Z1754 100),(R u120 Z2680 120)⟩,⟨⟨(R u106 Z503 106),Z4040,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u120 Z1221 120),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨⟨(R u15 Z730 15),Z4140,(R u15 Z730 15),(R u15 Z730 15)⟩,Z1433,(R (R Z2196 u59 59) u171 171),Z3257⟩,⟨Z930,(R u15 Z1556 15),Z2437,Z3613⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
