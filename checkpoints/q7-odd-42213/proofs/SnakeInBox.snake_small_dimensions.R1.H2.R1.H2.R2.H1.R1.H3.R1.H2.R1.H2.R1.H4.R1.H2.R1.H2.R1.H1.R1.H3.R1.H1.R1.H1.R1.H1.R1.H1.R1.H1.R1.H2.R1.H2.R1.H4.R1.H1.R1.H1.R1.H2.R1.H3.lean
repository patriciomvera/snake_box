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
private def s2728058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874328) (lf 57349) (lf 57349)) (lf 127005875364007) (lf 106115691421857) (lf 9076870067985174806694)) (node (node (lf 9731907717) (lf 136350717116456) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 876621) (lf 15906709681)) (node (node (lf 47830433718291) (lf 139652339056726) (lf 47830433718291) (lf 47830433718291)) (lf 32988905898004) (lf 15101206733) (lf 69827243532351)) (node (lf 35736342732817) (lf 68723570860061) (lf 6510338127) (lf 3342661))) (node (node (node (lf 1597587) (lf 125354795368476) (lf 1597587) (lf 1597587)) (lf 92919941079177) (lf 581699) (lf 15638241449)) (node (node (lf 113259362508934) (lf 105565330604086) (lf 113259362508934) (lf 113259362508934)) (lf 11745419407) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 18143619768341) (lf 136354877866086) (lf 18143619768341) (lf 18143619768341)) (lf 105015777091751) (lf 1613973) (lf 3195139)) (node (lf 417827) (lf 103916399665309) (lf 1008928926708973774) (lf 3342673))) (node (node (node (lf 11074183301) (lf 1597475) (lf 11074183301) (lf 11074183301)) (lf 876589) (lf 15369543813) (lf 68726792429645)) (node (node (lf 3422724115) (lf 125357211287616) (lf 3422724115) (lf 3422724115)) (lf 11879702697) (lf 15906480269) (lf 17114783927)) (node (lf 981886983818403986) (lf 136901614297269) (lf 1108007568553853078) (lf 3293461)) (node (lf 99517413531813) (lf 35738356211759) (lf 1876069) (lf 3219847))) (node (node (node (lf 11208351879) (lf 16644333688) (lf 11208351879) (lf 11208351879)) (lf 4094042157) (lf 14027382981) (lf 69826438291503)) (node (node (lf 15944596496389) (lf 1925187) (lf 15944596496389) (lf 15944596496389)) (lf 3557187603) (lf 16040845519) (lf 16980599003)) (node (lf 279240770828025870) (lf 4228341811) (lf 1843405) (lf 3211569)) (node (lf 56628003282983) (lf 140200686117047) (lf 61029808365607) (lf 15771762704)))) (node (node (node (node (lf 286727) (lf 16912449560) (lf 286727) (lf 286727)) (lf 8486322024707295297670) (lf 106115557171377) (lf 66527500754985)) (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (lf 3288719375) (lf 745539) (lf 1071986469257216176)) (node (node (lf 30238247673863) (lf 15772418144) (lf 30238247673863) (lf 30238247673863)) (lf 846777897163571364) (lf 1728595) (lf 69827176415294)) (node (lf 53328528744465) (lf 35738221912093) (lf 8523604059) (lf 3293511))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 128104984289445) (lf 1630403) (lf 16712016041)) (node (node (lf 44531361882121) (lf 123157516910646) (lf 44531361882121) (lf 44531361882121)) (lf 16040452239) (lf 5436448781) (lf 2056403)) (node (node (lf 17593863946260) (lf 16644923512) (lf 17593863946260) (lf 17593863946260)) (lf 105015642742935) (lf 52232641372183) (lf 3293443)) (node (lf 1466531) (lf 139101174472885) (lf 6510329936) (lf 3178861))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 10994736881380318609442) (lf 12027664488512300269574) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 106114751766697) (lf 7449747535) (lf 2039929)) (node (lf 33537051025429) (lf 106115288703145) (lf 6376087579) (lf 3309861)) (node (lf 125906229469349) (lf 69823350956079) (lf 486445941139456036) (lf 10939924496))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 14027382921) (lf 16040911055)) (node (node (lf 10182728842672787832836) (lf 16644595832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 92484965266054652776169490) (lf 1712209) (lf 16846119099)) (node (lf 2214830097) (lf 16845873339) (lf 2072781) (lf 3227955)) (node (lf 56628540203047) (lf 864796144299327662) (lf 495453140528414758) (lf 10469212184)))) (node (node (node (node (lf 1106053) (lf 92369446043676) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 7121298999747529801888) (lf 128108608659625)) (node (node (lf 918820095555379332) (lf 123157382692916) (lf 918820095555379332) (lf 918820095555379332)) (lf 7449468967) (lf 1679555) (lf 1007715)) (node (node (lf 47832446984211) (lf 126459138850916) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 12470404365078690807826) (lf 1148555360443678942)) (node (lf 123705863938193) (lf 68723570810925) (lf 8523604047) (lf 3244363))) (node (node (node (lf 4630683653) (lf 11275624488) (lf 4630683653) (lf 4630683653)) (lf 128105521160329) (lf 1459208065340948484) (lf 909419)) (node (node (lf 6493974569610265067656) (lf 15772074038) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941189333009) (lf 1712333) (lf 1728691)) (node (node (lf 1269787) (lf 17047576702) (lf 1269787) (lf 1269787)) (lf 7010591510958326464662) (lf 51682885550102) (lf 3211529)) (node (lf 55528357437477) (lf 103915996946589) (lf 53332622835744) (lf 3162479))) (node (node (node (lf 2617434119) (lf 15302156388) (lf 2617434119) (lf 2617434119)) (lf 1925293) (lf 13893165191) (lf 15906676909)) (node (node (lf 14161207443) (lf 14362894422) (lf 14161207443) (lf 14161207443)) (lf 11879686289) (lf 7449862223) (lf 16712007864)) (node (lf 10805813403) (lf 864792845495992488) (lf 2056411) (lf 3326247)) (node (lf 125906229436549) (lf 8523341883) (lf 128108474179749) (lf 105562780467216))) (node (node (node (lf 13745036271621) (lf 11274838056) (lf 13745036271621) (lf 13745036271621)) (lf 12685025453) (lf 114362498449544) (lf 16040714415)) (node (node (lf 12147925139) (lf 17047249022) (lf 12147925139) (lf 12147925139)) (lf 12550856883) (lf 15101206735) (lf 68727664902204)) (node (lf 4362346521) (lf 16845856923) (lf 1826911) (lf 3195197)) (node (lf 88859811120685952352403462) (lf 35738356260913) (lf 495452590436827174) (lf 12080021528)))) (node (node (node (node (lf 1204359) (lf 10469531676) (lf 1204359) (lf 1204359)) (lf 468396903785332744) (lf 869299194036617376) (lf 16712016103)) (node (node (lf 9961593105863934074886) (lf 15772057652) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879702695) (lf 1794255) (lf 811059)) (node (node (lf 118209782145171) (lf 138553766936676) (lf 118209782145171) (lf 118209782145171)) (lf 34088551858198) (lf 14698602707) (lf 1148553160883421374)) (node (lf 123156108116112) (lf 95509714816837451367415836) (lf 140202833862871) (lf 3178833))) (node (node (node (lf 13221568645) (lf 12215148598) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 1876165) (lf 1958123)) (node (node (lf 7674638256168252850312) (lf 12885450816) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681343016) (lf 15906480325) (lf 16712130775)) (node (lf 120407060603027) (lf 9076653869361651826838) (lf 1108007568553951430) (lf 3211535)) (node (lf 55528894341157) (lf 1564735) (lf 123709957996704) (lf 3309935))) (node (node (node (lf 10134560903) (lf 1925155) (lf 10134560903) (lf 10134560903)) (lf 1532067) (lf 127008023109831) (lf 139104127590573)) (node (node (lf 1220629) (lf 15302418532) (lf 1220629) (lf 1220629)) (lf 12953460881) (lf 14966989007) (lf 8389615675)) (node (lf 6375612439) (lf 1116998273120764072) (lf 1843419) (lf 3260715)) (node (lf 8412526037914533249156) (lf 8523341871) (lf 1044961022799544484) (lf 123154966773776))) (node (node (node (lf 92918464454791) (lf 125355600674856) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 127557309071496) (lf 16040960233)) (node (node (lf 810733704834072708) (lf 14362173526) (lf 810733704834072708) (lf 810733704834072708)) (lf 33538661720085) (lf 123709085573265) (lf 16980599021)) (node (lf 6510092321) (lf 35738222026781) (lf 53332690001999) (lf 3178821)) (node (lf 100616656707719) (lf 35738289143840) (lf 9076870068535266394278) (lf 1597464))))) (node (node (node (node (node (lf 286725) (lf 876568) (lf 286725) (lf 286725)) (lf 127005875298439) (lf 106115691389105) (lf 1908841)) (node (node (lf 11342520453) (lf 138549740404776) (lf 11342520453) (lf 11342520453)) (lf 1433647) (lf 647235) (lf 15906513073)) (node (node (lf 1677910023) (lf 125359358771296) (lf 1677910023) (lf 1677910023)) (lf 103916265447573) (lf 1843409) (lf 69826438225983)) (node (lf 53328528777233) (lf 35738221977645) (lf 8523620447) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716168335497) (lf 680003) (lf 16712016101)) (node (node (lf 113261375774854) (lf 12214362166) (lf 113261375774854) (lf 113261375774854)) (lf 16040452263) (lf 1679437) (lf 2023635)) (node (node (lf 13745439023113) (lf 138553901154406) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091735) (lf 14094467220) (lf 3227907)) (node (lf 811043) (lf 139100906021045) (lf 1144037465621479630) (lf 3195219))) (node (node (node (lf 13221666949) (lf 1335363) (lf 13221666949) (lf 13221666949)) (lf 385059) (lf 1630279) (lf 68726792429613)) (node (node (lf 5570207763) (lf 126456722931776) (lf 5570207763) (lf 5570207763)) (lf 106114751783057) (lf 1695823) (lf 16577781975)) (node (lf 119859250946194) (lf 106115288719529) (lf 9076798001593970114710) (lf 3178789)) (node (lf 95119098552453) (lf 4362592311) (lf 59930430971973) (lf 9663873040))) (node (node (node (lf 11208417415) (lf 16912449571) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 15637995717) (lf 13503516619794991923246)) (node (node (lf 29139004497941) (lf 1597547) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 14966972559) (lf 16980598971)) (node (lf 423355958903881742) (lf 8254906427) (lf 2072801) (lf 3309873)) (node (lf 30239321546759) (lf 140200686117039) (lf 56631493189671) (lf 136349106503696)))) (node (node (node (node (lf 548871) (lf 17046683672) (lf 548871) (lf 548871)) (lf 1384489) (lf 106115557171361) (lf 66527500738601)) (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7449485359) (lf 876635) (lf 130857723101360)) (node (node (lf 47830433718279) (lf 136354475212896) (lf 47830433718279) (lf 47830433718279)) (lf 846777897163571348) (lf 6107619411) (lf 69826371108926)) (node (lf 53330676293657) (lf 68723839311917) (lf 69825364418639) (lf 3342663))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 101716168319113) (lf 1728707) (lf 1908905)) (node (node (lf 2951695233922430500872) (lf 125356540198966) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 8781505959783715618958) (lf 7315497029) (lf 2056371)) (node (node (lf 13745371906056) (lf 16912449643) (lf 13745371906056) (lf 13745371906056)) (lf 135802505322663) (lf 51682885648454) (lf 3326211)) (node (lf 1859747) (lf 106115557073053) (lf 53332622835744) (lf 3195245))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 12027736546106338197510) (lf 13429788191944845393964)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 6375989319) (lf 16712122600)) (node (lf 33537319477269) (lf 136902151184565) (lf 549490837693284378) (lf 3211559)) (node (lf 125905424130181) (lf 8523358271) (lf 468429893160960036) (lf 92368640737296))) (node (node (node (lf 13745036271623) (lf 98967321215016) (lf 13745036271623) (lf 13745036271623)) (lf 7315365933) (lf 15637995657) (lf 16040911023)) (node (node (lf 10182836931262867980292) (lf 16912449603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 12282405043) (lf 53331750395921) (lf 9372081034554964132026)) (node (lf 4362346525) (lf 12819325083) (lf 1679517) (lf 3277107)) (node (lf 56628540137479) (lf 1144019871287689390) (lf 4058752127208773959718) (lf 286744)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 57727112241161) (lf 869299194305118384) (lf 16712016103)) (node (node (lf 918828892453707908) (lf 125356405981236) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 1794253) (lf 1007699)) (node (node (lf 3691175943) (lf 15301697636) (lf 3691175943) (lf 3691175943)) (lf 1499191) (lf 1761491) (lf 1148555360443678910)) (node (lf 123708011454621) (lf 68723570810909) (lf 123710025195735) (lf 3260747))) (node (node (node (lf 4630814725) (lf 12080021539) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 1679557) (lf 876643)) (node (node (lf 7674566190327676371080) (lf 136351656640566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416605737) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 3959660571) (lf 138555109113976) (lf 3959660571) (lf 3959660571)) (lf 9076653869361651925158) (lf 423386199232135190) (lf 3195149)) (node (lf 29139809902597) (lf 139100905971885) (lf 6510215200) (lf 3211631))) (node (node (node (lf 4764917767) (lf 15435874339) (lf 4764917767) (lf 4764917767)) (lf 1433763) (lf 15503909063) (lf 16980484301)) (node (node (lf 12013756563) (lf 15033172035) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 7449731087) (lf 2056315)) (node (lf 10805813397) (lf 1116998273120780468) (lf 1794203) (lf 3162411)) (node (lf 6641602578041397330052) (lf 4228309039) (lf 130307497435301) (lf 9664225296))) (node (node (node (lf 22541666164741) (lf 13087604776) (lf 22541666164741) (lf 22541666164741)) (lf 11879686285) (lf 1044949476048404616) (lf 140203773452495)) (node (node (lf 10537312389) (lf 123159664394326) (lf 10537312389) (lf 10537312389)) (lf 12282388627) (lf 1712335) (lf 8389607484)) (node (lf 6509830169) (lf 9224227824150620029082) (lf 53332690034775) (lf 3244349)) (node (lf 100617059377319) (lf 35738221944865) (lf 131407143526599) (lf 12214255640)))) (node (node (node (node (lf 1335431) (lf 13087506460) (lf 1335431) (lf 1335431)) (lf 468400752277372936) (lf 869298094524989600) (lf 15638257833)) (node (node (lf 113809185431687) (lf 136351522422836) (lf 113809185431687) (lf 113809185431687)) (lf 12819243183) (lf 1925327) (lf 679987)) (node (node (lf 118209782145159) (lf 139653278580836) (lf 118209782145159) (lf 118209782145159)) (lf 30239925518358) (lf 14430134419) (lf 9408965512754617893054)) (node (lf 1335331) (lf 106115557187765) (lf 140202833862863) (lf 3211601))) (node (node (node (lf 10000375941) (lf 12885426211) (lf 10000375941) (lf 10000375941)) (lf 8560118009301034123400) (lf 1613957) (lf 1925347)) (node (node (lf 7674638256168252833928) (lf 13087801408) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215841098488869093392) (lf 13758931085) (lf 16712130743)) (node (lf 102265051635858) (lf 9076653868811560468630) (lf 999917328870719638) (lf 3178773)) (node (lf 55528894275589) (lf 35738356244535) (lf 6913040483) (lf 3342703))) (node (node (node (lf 11208302727) (lf 1335403) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 118211393151111) (lf 9298226494919463764140)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 1466419) (lf 16040730831) (lf 8523833435)) (node (lf 6375858209) (lf 4228358203) (lf 16980386011) (lf 3309867)) (node (lf 8412526040113556504708) (lf 106115691405495) (lf 1062975421309026468) (lf 125353990062096))) (node (node (node (lf 9731907719) (lf 126455112319016) (lf 9731907719) (lf 9731907719)) (lf 15906218149) (lf 647245) (lf 16040960209)) (node (node (lf 1237015) (lf 15772336214) (lf 1237015) (lf 1237015)) (lf 32988906012708) (lf 14027448465) (lf 16980484285)) (node (lf 18143888220177) (lf 68723839311931) (lf 69825498701911) (lf 3195205)) (node (lf 127005875314855) (lf 35738289045536) (lf 8781695141208057757862) (lf 14362001432))))) (node (node (node (node (node (lf 548869) (lf 1925144) (lf 548869) (lf 548869)) (lf 6715398561535624495238) (lf 106115691389089) (lf 66527500755045)) (node (node (lf 11342585993) (lf 139649252048936) (lf 11342585993) (lf 11342585993)) (lf 3288719399) (lf 745551) (lf 130857723298000)) (node (node (lf 3691192343) (lf 126458870415456) (lf 3691192343) (lf 3691192343)) (lf 101716973625493) (lf 1712273) (lf 69827176546398)) (node (lf 53330676293661) (lf 35738221977629) (lf 69825364451415) (lf 3211591))) (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 101716705222821) (lf 811075) (lf 15638241449)) (node (node (lf 26939175854089) (lf 13087719478) (lf 26939175854089) (lf 26939175854089)) (lf 12819226767) (lf 5436448837) (lf 2023603)) (node (node (lf 18143619751945) (lf 139653412798566) (lf 18143619751945) (lf 18143619751945)) (lf 101717107859607) (lf 1761367) (lf 3252619)) (node (lf 1351843) (lf 106115557138605) (lf 1144036915530088654) (lf 3277139))) (node (node (node (lf 13221798021) (lf 1597603) (lf 13221798021) (lf 13221798021)) (lf 876591) (lf 56630687948871) (lf 68726792233005)) (node (node (lf 3025491222364862709779) (lf 12885778496) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12953460911) (lf 5436465223) (lf 16577781943)) (node (lf 1286173) (lf 136902151184567) (lf 1794139) (lf 3195173)) (node (lf 125905692598437) (lf 69823350956087) (lf 59930162274341) (lf 85771570872336))) (node (node (node (lf 13355901063) (lf 16912769148) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 13356277897) (lf 13503584176538449985582)) (node (node (lf 29138736029701) (lf 1925315) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 16040714383) (lf 17114816731)) (node (lf 1318945) (lf 12819341499) (lf 1843357) (lf 3326257)) (node (lf 56628540153895) (lf 140200551866551) (lf 61029808136231) (lf 138548129792016)))) (node (node (node (node (lf 548883) (lf 10469269532) (lf 548883) (lf 548883)) (lf 26940786663461) (lf 106115557105825) (lf 15638257893)) (node (node (lf 9887797121271134789636) (lf 13087703092) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228243495) (lf 12175328519692063703106) (lf 130857454665904)) (node (node (lf 47832447000599) (lf 138553498501216) (lf 47832447000599) (lf 47832447000599)) (lf 828761849185206420) (lf 5839151123) (lf 572024230268092478)) (node (lf 53330676293649) (lf 68723839311901) (lf 6376054863) (lf 3162443))) (node (node (node (lf 2483134469) (lf 139648446742556) (lf 2483134469) (lf 2483134469)) (lf 128105521160357) (lf 1859779) (lf 16712016041)) (node (node (lf 2951695242168969052168) (lf 126456051843126) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 1450033) (lf 486432745389064204) (lf 1859795)) (node (node (lf 17593863946248) (lf 16913358972) (lf 17593863946248) (lf 17593863946248)) (lf 135802505322647) (lf 51682885648406) (lf 3350935)) (node (lf 1351717) (lf 139101174472877) (lf 6510329888) (lf 3309933))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 1417379) (lf 14430101703) (lf 16980484325)) (node (node (lf 10403111059) (lf 139650862661696) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 7449731143) (lf 16712122552)) (node (lf 144131132739452940) (lf 136901614280873) (lf 1827035) (lf 3227943)) (node (lf 99517413499013) (lf 4228341815) (lf 486444291670442020) (lf 98965710602256))) (node (node (node (lf 22541129293831) (lf 100066832859176) (lf 22541129293831) (lf 22541129293831)) (lf 3984766962290204639244) (lf 14027366537) (lf 17114718415)) (node (node (lf 99516339626131) (lf 16913031292) (lf 99516339626131) (lf 99516339626131)) (lf 12550840499) (lf 1513254010252525584) (lf 2072701)) (node (lf 6509830173) (lf 16845889723) (lf 2072733) (lf 3309875)) (node (lf 88858040197222780681601030) (lf 1144019321196298414) (lf 468430992672604198) (lf 1335320)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 869299194305118368) (lf 1908967)) (node (node (lf 1171471) (lf 126455917625396) (lf 1171471) (lf 1171471)) (lf 7449600047) (lf 1925325) (lf 1007667)) (node (node (lf 5838921751) (lf 15772450916) (lf 5838921751) (lf 5838921751)) (lf 34638307581975) (lf 1794259) (lf 1148555360443547838)) (node (lf 123708011454609) (lf 68723570745373) (lf 140202833862875) (lf 3293515))) (node (node (node (lf 10000343173) (lf 12080930868) (lf 10000343173) (lf 10000343173)) (lf 8560118009301034123428) (lf 15369609413) (lf 1007723)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 26941055115281) (lf 14027432077) (lf 17114800375)) (node (node (lf 6107144219) (lf 139654620758136) (lf 6107144219) (lf 6107144219)) (lf 9076653869361651925142) (lf 135804653068487) (lf 3244301)) (node (lf 55528894308389) (lf 9298023808194401632412) (lf 15101321377) (lf 3244399))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 14430036103) (lf 16980484269)) (node (node (lf 14161240211) (lf 15033983072) (lf 14161240211) (lf 14161240211)) (lf 12953460905) (lf 4058707078566841466894) (lf 8523849851)) (node (lf 6936696433977169445004) (lf 1116994424628740264) (lf 16846151899) (lf 3195179)) (node (lf 8412526040113757855906) (lf 69823216672815) (lf 1062977070778040516) (lf 13087408144))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 15906250925) (lf 127556637982856) (lf 140203773452463)) (node (node (lf 12147990677) (lf 125358687682646) (lf 12147990677) (lf 12147990677)) (lf 6863008549520194945170) (lf 14027448465) (lf 68727664902204)) (node (lf 4362346513) (lf 1548349) (lf 69825498701915) (lf 3277117)) (node (lf 96218610196615) (lf 292768064666468384) (lf 131407143297191) (lf 12885426200)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 468400752277356552) (lf 1597507) (lf 16712016101)) (node (node (lf 113811198713999) (lf 138550545711156) (lf 113811198713999) (lf 113811198713999)) (lf 16040468655) (lf 1794243) (lf 67076786634802)) (node (node (lf 100065692762246) (lf 15435915366) (lf 100065692762246) (lf 100065692762246)) (lf 34088551759894) (lf 14698569875) (lf 3162371)) (node (lf 303139) (lf 106115557187741) (lf 140202699612375) (lf 3244369))) (node (node (node (lf 11074117765) (lf 12886237248) (lf 11074117765) (lf 11074117765)) (lf 8560118009301034107016) (lf 15369543813) (lf 2056427)) (node (node (lf 1204243) (lf 117660629778496) (lf 1204243) (lf 1204243)) (lf 11215908654132681342992) (lf 1941709) (lf 17114783975)) (node (lf 119857237680274) (lf 106115288719541) (lf 1108007568553951382) (lf 3227925)) (node (lf 88253503491431971867082756) (lf 4362592315) (lf 15504023779) (lf 3252619))) (node (node (node (lf 13355786375) (lf 1925283) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 127008023044231) (lf 1957999)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 14966972615) (lf 8523833403)) (node (lf 6375858203) (lf 4094124083) (lf 2072795) (lf 3326251)) (node (lf 1368103) (lf 140200686117051) (lf 1062977070777794724) (lf 126453501706256))) (node (node (node (lf 11342520455) (lf 11275165736) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 630851) (lf 16040960177)) (node (node (lf 1677910035) (lf 136353804124246) (lf 1677910035) (lf 1677910035)) (lf 32988906012692) (lf 15101206733) (lf 139105000063164)) (node (lf 35736342732825) (lf 33539064504349) (lf 6510338135) (lf 3227973)) (node (lf 127004935774343) (lf 35738154827808) (lf 9076843046387410583718) (lf 15033171992))))) (node (node (node (node (node (lf 155655) (lf 16643981336) (lf 155655) (lf 155655)) (lf 8486285992611741450374) (lf 106115691323553) (lf 57731273498665)) (node (node (lf 756683911430455428) (lf 100067638165556) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 876623) (lf 130857723297968)) (node (node (lf 5838675991) (lf 15033262176) (lf 5838675991) (lf 5838675991)) (lf 103915996881045) (lf 15101206673) (lf 69827176546366)) (node (lf 35736342700049) (lf 68723839311925) (lf 6376087639) (lf 3227975))) (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1614019) (lf 2040041)) (node (node (lf 44531361898505) (lf 117659958689846) (lf 44531361898505) (lf 44531361898505)) (lf 16040583343) (lf 7315529805) (lf 2056419)) (node (node (lf 144128933447761928) (lf 16643981419) (lf 144128933447761928) (lf 144128933447761928)) (lf 105015642841239) (lf 52232641470535) (lf 3260675)) (node (lf 1368227) (lf 106115557138589) (lf 1843297) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 876603) (lf 56630687883271) (lf 13429788191944845590572)) (node (node (lf 10134659219) (lf 15772155968) (lf 10134659219) (lf 10134659219)) (lf 11879702673) (lf 6376005711) (lf 16577650871)) (node (lf 33537319477275) (lf 136901614297257) (lf 6376087635) (lf 3227941)) (node (lf 99517145063557) (lf 4362592303) (lf 486445941139456068) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 17046683683) (lf 13356032135) (lf 13356032135)) (lf 4094009381) (lf 15638077639) (lf 17114718439)) (node (node (lf 29139004465157) (lf 16643981379) (lf 29139004465157) (lf 29139004465157)) (lf 3959840787) (lf 8781650092566125265038) (lf 17114816699)) (node (lf 2214830105) (lf 12685107355) (lf 16980385949) (lf 3195187)) (node (lf 56627600613383) (lf 140200551833775) (lf 495453140528414790) (lf 139647641436176)))) (node (node (node (node (lf 9518817198302440767492) (lf 10940022812) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 106115288670369) (lf 15638257893)) (node (node (lf 95118293082253) (lf 117659824472116) (lf 95118293082253) (lf 95118293082253)) (lf 3154436111) (lf 1695949) (lf 129757943038128)) (node (node (lf 3691175955) (lf 139653010145376) (lf 3691175955) (lf 3691175955)) (lf 846776247694688404) (lf 6107586579) (lf 140203773386943)) (node (lf 106113677893777) (lf 33538661785629) (lf 8523604055) (lf 3195211))) (node (node (node (lf 2483200005) (lf 11274616867) (lf 2483200005) (lf 2483200005)) (lf 101716705222793) (lf 1613893) (lf 893035)) (node (node (lf 97317584773257) (lf 12214689846) (lf 97317584773257) (lf 97317584773257)) (lf 35737416622121) (lf 14027432133) (lf 1859763)) (node (node (lf 17593863929864) (lf 17046683755) (lf 17593863929864) (lf 17593863929864)) (lf 135801968320663) (lf 47834259308566) (lf 3178761)) (node (lf 29140078370853) (lf 139101174472861) (lf 53332622835744) (lf 3342701))) (node (node (node (lf 4764803079) (lf 15301640227) (lf 4764803079) (lf 4764803079)) (lf 1532077) (lf 15503843527) (lf 15906676941)) (node (node (lf 12013723795) (lf 14362001475) (lf 12013723795) (lf 12013723795)) (lf 12953460909) (lf 5302181903) (lf 136905708339384)) (node (lf 270233571774644236) (lf 136902151184553) (lf 1794259) (lf 3309863)) (node (lf 125906229502117) (lf 69823216705591) (lf 486445941139210276) (lf 100065222246416))) (node (node (node (lf 22541666164743) (lf 105564391079976) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 127557309087940) (lf 17114718383)) (node (node (lf 10537312403) (lf 17046683715) (lf 10537312403) (lf 10537312403)) (lf 12148170899) (lf 1513262256791076880) (lf 8389607532)) (node (lf 2214797329) (lf 12550824091) (lf 1135030266031079580) (lf 3178813)) (node (lf 88859811084653856798556166) (lf 1581121) (lf 495453140528185382) (lf 11274616856)))) (node (node (node (node (lf 1597573) (lf 105563585773596) (lf 1597573) (lf 1597573)) (lf 468400752277372964) (lf 869299194305052832) (lf 15638257833)) (node (node (lf 1140973575) (lf 12080472116) (lf 1140973575) (lf 1140973575)) (lf 4058562945784431820814) (lf 1695939) (lf 811091)) (node (node (lf 47832446984199) (lf 136354743648356) (lf 47832446984199) (lf 47832446984199)) (lf 34088551858214) (lf 1728659) (lf 1148555359906676926)) (node (lf 105563922071696) (lf 95507501207548606221221916) (lf 123710025162959) (lf 3342667))) (node (node (node (lf 11074084997) (lf 12214255651) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 13758931077) (lf 1941739)) (node (node (lf 7674638256168252850316) (lf 139650191573046) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416572945) (lf 1679557) (lf 16712130791)) (node (node (lf 6107127827) (lf 139654889193596) (lf 6107127827) (lf 6107127827)) (lf 9076626847213796245654) (lf 122609976533143) (lf 3326221)) (node (lf 55528088969221) (lf 9298010295745849426076) (lf 15101206689) (lf 3285391))) (node (node (node (lf 9597689991) (lf 876579) (lf 9597689991) (lf 9597689991)) (lf 1925295) (lf 15503777927) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 15301640259) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879653521) (lf 14027448519) (lf 8389615707)) (node (lf 4228128791) (lf 1116998273120780456) (lf 14967070875) (lf 3244331)) (node (lf 8412490009117514285188) (lf 8523341879) (lf 1062977070778040484) (lf 117657408552976))) (node (node (node (lf 9740061023700435124228) (lf 123156577386536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12684992677) (lf 127557309087880) (lf 9372022478413690945710)) (node (node (lf 12147925125) (lf 126458199326806) (lf 12147925125) (lf 12147925125)) (lf 1482805) (lf 15101206735) (lf 8389492796)) (node (lf 6509830161) (lf 35738222026805) (lf 6510338139) (lf 3350935)) (node (lf 127005338443943) (lf 35738289143856) (lf 9076870068535266394310) (lf 548888)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 565315) (lf 1908965)) (node (node (lf 113811198697607) (lf 139650057355316) (lf 113811198697607) (lf 113811198697607)) (lf 12819226791) (lf 1925339) (lf 2056439)) (node (node (lf 117657878806662) (lf 15772467302) (lf 117657878806662) (lf 117657878806662)) (lf 101717107957911) (lf 1728709) (lf 3187075)) (node (lf 319523) (lf 139101174472891) (lf 140202699579599) (lf 3293521))) (node (node (node (lf 13221601413) (lf 548899) (lf 13221601413) (lf 13221601413)) (lf 368675) (lf 15369609413) (lf 1941613)) (node (node (lf 1543675923) (lf 123158187999296) (lf 1543675923) (lf 1543675923)) (lf 106114751783081) (lf 1679501) (lf 17114783959)) (node (lf 119859250954395) (lf 101717107974313) (lf 1108003719927611542) (lf 3277077)) (node (lf 88255274378863047984037892) (lf 69823350956091) (lf 8634112179769926238370) (lf 3187075))) (node (node (node (lf 10134610055) (lf 16643981347) (lf 10134610055) (lf 10134610055)) (lf 3288703013) (lf 8486466157489704943750) (lf 69826438291535)) (node (node (lf 29139004465171) (lf 876611) (lf 29139004465171) (lf 29139004465171)) (lf 3959857203) (lf 16040714439) (lf 17114833147)) (node (lf 6375858199) (lf 8254890043) (lf 1794205) (lf 3178801)) (node (lf 30239724216359) (lf 106115691372719) (lf 1892455) (lf 9664552976))) (node (node (node (lf 92918464454789) (lf 15771959336) (lf 92918464454789) (lf 92918464454789)) (lf 15906218125) (lf 745549) (lf 16040730801)) (node (node (lf 30238247673875) (lf 138552827412566) (lf 30238247673875) (lf 30238247673875)) (lf 29140413874196) (lf 1712333) (lf 2089087)) (node (lf 53328528777241) (lf 68723570860085) (lf 69825498701903) (lf 3293509)) (node (lf 100617059360903) (lf 106115691421873) (lf 9076870068535266164902) (lf 15301640216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ac49cc3c307f1 0xcc435283389277 0xce617583348663 0xf5c49ec6d50e11) (w 0x9dc13c8154927f 0xf741f1825a9283 0x250e349870887bb 0x14e24a2c57d0a61)) (q (w 0x24fa4a3c6bf0b3e 0x1cc00749498b06 0x77c18b494b80de 0x1d5c0df824907aa) (w 0x1c8c38f87250e86 0x17e24a6c00f0e3a 0x2d24a7c6a50d5e 0x26e25080930136))) (q (q (w 0x254635186a90e21 0x1c244a9c6950631 0x255e34d852c92ab 0x4544acc2dd0631) (w 0x257635f853c92b7 0xc2a4afc6d50de5 0x14ba4b0c30f0456 0x1a8c2a04963822a)) (q (w 0x165c226853b8a76 0x259621d85228a83 0x38c17e496781ee 0x1a6c4b5c38512d3) (w 0x2516083894492db 0x1b424b7c5bb0bcd 0x1f043c749718c4e 0x25d631686d092e7)))) (q (q (q (w 0x10e44bbc64d0ba9 0x1fbc1a187f492f3 0x114c29f497b8fe6 0x25fe349870492fb) (w 0xd243fa49818a56 0x1b7c37e49838fde 0x261e22a853a930b 0x25d24c4c3c50e11)) (q (w 0x1814481498b869a 0x263e0e0825a931b 0xc5a4c8c6a50615 0x106a147c293051e) (w 0xb7417f429385aa 0x1ad435c89009327 0x265e35d86ce932b 0x1e9c3ca49998c5a))) (q (q (w 0x266e124848d0eb6 0xcda4cec6b90d99 0x1aec366499f83f2 0x268e177830a9343) (w 0x134c4c049a581e2 0xb5420944d3899e 0x269e22a80229303 0x1d76124872d0eb9)) (q (w 0x104a4d4c6c10669 0x26ae1d481c107ba 0x96a4d6c6990b95 0x23a401149af84de) (w 0x1b142ff48e990c2 0x7cc19849b183f6 0x26d61f2825a9367 0x1c224d3c429134d))))) (q (q (q (q (w 0x1ac419b49b78db6 0x1d6c12449b98d46 0x26ee35a86cc8eb7 0x26f630d81fd0475) (w 0x1a124dfc4df0ced 0x12dc25049c18972 0x270e2dc84dd0a9a 0xcda4e2c9430a59)) (q (w 0xb5411d49c78d8e 0x1bca4e5c62b1393 0xb7417e49cd8726 0x27460da8300939f) (w 0x11e24e9c5510d65 0xc5a4eac4e900d2 0x10e42ec49d7878a 0x10cc27f847893b3))) (q (q (w 0x277616e831693b7 0x1bca4efc39305f5 0xee418b49e18d2a 0x12344b987b293c7) (w 0x27960d6821692e7 0xfea4f3c6951311 0x1b7c38849e98796 0x27b63de872293d7)) (q (w 0x96a4f7c00f0eae 0x1e424f8c3a30766 0x27b6246800f13da 0x1bca4f9c63f0de1) (w 0x263c18649f5871a 0x27de16e82fa931f 0xc324fcc6910b91 0x15ec29549fb85d6)))) (q (q (q (w 0x1cae396872a93fb 0x1aca396c2ef01ad 0x3b44d149ff85e2 0x268e0da821681db) (w 0x1aca500c3c513b9 0xf5c3844a038dc2 0x281e1ed8414940b 0x1282504c375082d)) (q (w 0x1a3434384d70cae 0x9d43424a0b8852 0x1a1432d8a0d8d1a 0x2846373825a941f) (w 0x284e2bd810d0a61 0x16ca50ac6b70d95 0x1c8c0074a1789d2 0xa642094a198e4a))) (q (q (w 0x12cc32d4a1b853e 0x1bca50ec6870d1a 0x1d40964a1f86ea 0x288e3ae87ba9443) (w 0x1bba512c0fb0251 0xbac1844a278956 0x28ae0fb825a9453 0x922516c2d30821)) (q (w 0x18fc37749ef93de 0x1d5e3ab8248945f 0x171a518c699062d 0x1e442464a338d22) (w 0x28d61cd825a8f23 0xe861d883a104b5 0x18f43558369131d 0x263e13b830a8763)))))) (q (q (q (q (q (w 0xa0217ac0d305e9 0xb6c1874a37811e 0x1c94391894a9473 0x1c96082831c8e47) (w 0x252e0c5817f102d 0x3a51dc6950e11 0x1c9238ec71f0e3a 0x344359471f87ae)) (q (w 0x28f60bf85ac81a3 0x1c4a51fc10d0a5d 0x3ec2984a4187c2 0x284631e8a109487) (w 0x1f5a522c5710b59 0x4240964a4780ea 0x292e17883729493 0x3ec526c0d90251))) (q (q (w 0x29461e1831c949f 0x229a529c6df0e25 0x288a52ac8bd068a 0x1c2414a8663077e) (w 0xb7418d4a238e0a 0x14bc34d831a94af 0x296e22085d894b3 0x4ba52ec3410d9d)) (q (w 0x23c05b4a5f81ca 0x298e4f082fc94c3 0x1aca532c6d51399 0x2962533c51705e6) (w 0x1a5417e4a59821a 0x29ae0b285b094d3 0x13b2536c3c313b9 0x16b2537c7a70f3e)))) (q (q (q (w 0x144c29e4a7182da 0xdc41b786b294e7 0x29de1e5870894eb 0x28d253cc6930a55) (w 0x9dc1da4a35874a 0x29f62b2882c94f7 0xff253fc5130a45 0x29da540c38d02fa)) (q (w 0x1a642e44a778b1e 0x12cc3434a8385fe 0x6c08f4a858d1a 0x1a5c2f34a87803e) (w 0xb0c51a4a898a5e 0xf72161c419082a 0x2a2e20a841b059a 0x4ce09981351335))) (q (q (w 0xa0209ac50308e1 0xfaa546c2cf0cf2 0x47a547c24b049e 0x14e2548c0130022) (w 0x164c29c4a938b2e 0x146c29f4a958a32 0x2a663638119152f 0x18c54dc11911d1)) (q (w 0xf842cc8714953b 0x24b451a4a9f8d8e 0xeac12d4aa18752 0x1f043bd439d873a) (w 0xc22551c79b0ef7 0x2a9612782ed03ae 0x2a9e0328067066d 0x2aa632f86611335))))) (q (q (q (q (w 0x17e2555c6970bd9 0x163c49f4aad8b7a 0x2ac61628418955f 0x106420d83df0739) (w 0x96c1ce8a069567 0x281e55982cf058a 0x1bf255ac6430de9 0xe5455a4ab78c7e)) (q (w 0x13dc2cb85b89573 0x197422186009577 0x2afe2c78936957b 0xc34185836514f5) (w 0x2b0614c841894f7 0xf7451a82cd0835 0xb360ca82c307c6 0xf6c1ef82cf04b5))) (q (q (w 0xcca561c4150836 0x2aac2974ac58402 0x1b041f083329557 0xd401b8310958f) (w 0xca403182049593 0x193437e4acb853e 0x2b3e06c8310959b 0xc224d7c29b135d)) (q (w 0x140c3464ad18d5e 0x1cac0074ad38c3e 0x2b560f289208e57 0x14ea56bc6bd0bf1) (w 0x1b0c2fe4ad98b32 0x28d256dc5bd0c1a 0x2b041994add858a 0x80c19b4ac187be)))) (q (q (q (w 0x10641ef8a3495bf 0xd941f54ae18836 0x19bc333820695c7 0x2b9636087130666) (w 0xc324dac3e71369 0xa8c1994ae783a2 0x1b7c1f3871315d3 0xa7c19b4aeb8d82)) (q (w 0x17a2576c2eb0672 0x1b145624aef8b76 0x2bc63628338958b 0x2b8e19c8aed15c5) (w 0x25724c7c98f0619 0x16ec2f64af38b32 0xbac571830a95eb 0xf84360833895c7))) (q (q (w 0x2be6508871295ef 0xc34291843903ad 0x193c21a85d495f7 0xeb41cf825a95fb) (w 0x92c12a83b695ff 0x2c063558712876f 0x29da581c6d50e0d 0xe3440a4b058daa)) (q (w 0x19bc5084b07916a 0x208a584c7190e2a 0x1c52585c923071a 0x1b4c18c8b0d8772) (w 0x2b745614b0f8d2a 0xb3c20d4add95c2 0x1a7c38c4ae1874a 0x45445647178e2e))))))) (q (q (q (q (q (q (w 0x2c462c7893c8e33 0x2c4e01e827903ad 0x2c4a565c1a71595 0x18f43754b13834a) (w 0x19de31c86768dd7 0x16fa22fc42908bd 0x69c10245bf885a 0x8260d38208840b)) (q (w 0x196a103c1a7040d 0x6940eb465b8c6e 0x74e0d281d283af 0x76a0ecc1a503b1) (w 0x6940ea41db834a 0x26fe31c89be83ab 0xbd258ac6b90d95 0x1aec52e42f586de))) (q (q (w 0x2bde19e8af694bb 0x192a4d7c1a5135d 0x18bc324464b8c5e 0x191e31786468c93) (w 0x7c20f6c19f03d9 0x67c0f741f1833e 0xba60d082e883df 0x1122288c4230a21)) (q (w 0x108422544498842 0x6f60ce81bc8897 0x10c2332c6310cc9 0x18c43314431883e) (w 0x6fe0ce81be8cc7 0x26624dec07d1379 0x4545284999868e 0x270e21389c2962f)))) (q (q (q (w 0x2a92505c2511415 0x162c2694aa584b2 0x2aa63188aa889a7 0x26a4d5c1a51355) (w 0x6744a6409b803a 0x1ca6394800e929b 0x3a390c721001d 0x1d4c124400f8e4e)) (q (w 0x1d4e3aa82488e4f 0xba2124c7590491 0x1dac17447558ed2 0x1d9e3b382e88eb3) (w 0x1232174c76d05d1 0x1e3c24647698f1a 0x1db63c9848c8ed7 0x12323c6c7950919))) (q (q (w 0x1e94288448d8f2e 0x14463d185108f1f 0x1ec23c1c7bf0f05 0x1efc39347938f7e) (w 0x1da63df87688e4f 0x1d12399c7c10e65 0x1f043b847458f82 0x1e563e087aa8ee3)) (q (w 0x1d4a390c7c10e41 0x1f043b347538f82 0x1dae3e0876a8ecf 0x1cf2288c7c10a21) (w 0x1ef43a3473d8f7a 0x1d363de874c8e8f 0x1e1a3bec7bd0ef9 0x1ef43aa47878f7a))))) (q (q (q (q (w 0x3e3db800e8eab 0x1db2124c7b70491 0x1e9c3a0476d8f6e 0x1dfe3d3877e8e83) (w 0x1e7a3c4c7a70f11 0x1e9c39447978f4e 0x1e363d3878c8e53 0x1cda3a8c7770ea1)) (q (w 0x1ddc3b247378eee 0x1dde47280228ecb 0x8a24bc4970045 0x109c011442b8856) (w 0x1e7e4208022884f 0x8a3d1c8e30045 0x10a4011441d883a 0x10b621680228853))) (q (q (w 0x8a248c4910045 0x21cc011449d893a 0x1e9e46c80228f4b 0x8a3d5c8bb0045) (w 0x23c401147b191da 0x1ef646880228f6f 0x8a3dfc8a50045 0x1fe401147c191ba)) (q (w 0x210646a80228ff3 0x8a439c88d0045 0x206c01147d58faa 0x8601084a08047) (w 0x128240dc8450941 0x742504017802e 0x128642e881a803b 0x16fa3bbc85d0eed)))) (q (q (q (w 0x6a417a45bf8356 0x1e7e0cd879e85eb 0x10723d1c85b0f45 0x6ac216441d9086) (w 0x1e9641887a4885b 0x1eaa3d3c8510f4d 0x21943d847ab907a 0x1ede43487b68f63)) (q (w 0x1efa3dec8490f79 0x21543e047bf9072 0x1fe63f687f88f83 0x21ca40dc84d1081) (w 0x1f243ea4841906a 0x8e40780228f93 0x26a3eac3491355 0x6d4541409b8022))) (q (q (w 0x21761e1895a908b 0x21ce0da89ad05f5 0x22361c283871055 0x229617082df13dd) (w 0x22ee18082fd0366 0x140c30f843908f1 0x263c01b81d691a3 0x8447448d5861a)) (q (w 0x23664948017003a 0x23761e181150631 0x7ec471c6c50bf9 0x16542cd801c91cb) (w 0x8e413781da91db 0x23c60fe861b137a 0xc2a4d5c3d712b5 0x1aac373898f076a)))))) (q (q (q (q (q (w 0x2a0e177830c935b 0xfe258cc9b51351 0xe141fe4b1b8796 0x140c3158476963b) (w 0x994255899a963f 0x2c862e485cb0c5e 0x2c8e30b86670d0d 0x204a592c1c70619)) (q (w 0x253a593c387071a 0x24ea594c6670c2e 0x7ec2fc4b2b871a 0xf7c20c4b2d8cce) (w 0xa6c15280b0965f 0x2cce02083089663 0x1bba552caa505da 0x27ba59ac5c90d22))) (q (q (w 0x1c5259bc1e103ce 0x2a941854b398dbe 0x3fc50c4aa585da 0x26de2ba89b69677) (w 0x2bba59ec0e1025d 0x15dc2d64b3f83ca 0x4b418a821a9683 0xf5c0828954862b)) (q (w 0x67c0ce82169687 0x2d1e084872a968b 0x3fc5a4c2e50631 0x2d362ba85ac9697) (w 0x28a25a7c6bf1671 0x167446c4b51867a 0x1afc5298b4f09c2 0x2d5634d831896a7)))) (q (q (q (w 0x2d5e06c81ad061d 0xe661cc82490ee9 0x75a007c00f0e7d 0x12ec049473f84de) (w 0x17240db84308977 0x36c0a647758b8e 0x3fc06d812896b3 0xc54391875696b7)) (q (w 0xe241fd83bb0782 0xc565ad8b4507fa 0x17b21ccc26b0731 0x3dc20e472383ca) (w 0x11442384b5d81e2 0x2d8625b88d896bf 0x2d4e4c284bd16a5 0x1ca25b1c44d128d))) (q (q (w 0x843d54b6581b6 0xc6a5b3c017003a 0x743db4b6983c6 0x2ea5b5c931002e) (w 0xcf419a44f589ea 0x2dbe1e8870896db 0x2dc603781030259 0x213a5b9c5c91235)) (q (w 0x2dd60ce81a30b92 0x1aca59dc1091675 0x47436f85bf05de 0x114c22a8925123e) (w 0x2dde28985390a7a 0xc625bcc11b0f6d 0x3845a34b7b820a 0x2d1e0978b5b025a))))) (q (q (q (q (w 0x18bc31a86f11255 0x1dbe3b7839696fb 0x105a5bfc5bb03e1 0x18d43774b818772) (w 0x2e1603984309707 0x1a725c3c21d0b9e 0x1b643794b8985c6 0x1c6a5c6c3811717)) (q (w 0x160c49a4b8f8d7e 0x2a6e08d8a9a9723 0x2e4e143828b0e0d 0xaf25cac65d0d15) (w 0x27b2120c241048a 0xf745a74b978206 0xd5a5ccc9850caa 0x2e6e188830f05d6))) (q (q (w 0xaf432587950ec1 0x192a5cec265094e 0x2e7e31787690f52 0x2e8615e87270ebd) (w 0x1e625d1c0310b9d 0xc5a5d2c4ed0ed2 0x10943ba4ba7879e 0x13b43cd877b0ed6)) (q (w 0x1a6410683169753 0x9025d5c5c70b9e 0x13b45d487a10eca 0x1d961e78ba08483) (w 0x2eb636184530a71 0x9025d7c2650c95 0x1e6c3ca8baf0aee 0x9061f784c709da)))) (q (q (q (w 0xc3c35282eb16ed 0x6b410a812f01b2 0x129c2e385cf0b76 0x15c42c18241094a) (w 0x8421342418752 0x14ec2ae8455089a 0x144c4b385690a46 0x2e9a5bbc8b11072)) (q (w 0x172c393820d05c6 0x20fc20f84250f52 0x2e9e3178b9f0c96 0xc4218872b0f01) (w 0x6dc4f64bb1883e 0x171c2e78633084a 0x4245d38b751762 0xcf418549ed817e))) (q (q (w 0x15d44f64ba785d6 0x2e9c0828b7693db 0x4bc09680d901f6 0x15c41d4824100ea) (w 0x1dd2120c5b30b5a 0x1e545d78ba90c66 0x2ece276879b0ef6 0x2eaa5dac6c714e5)) (q (w 0x2ed45bb89d70eca 0x4bc09680d901f6 0x97c10a820d1726 0x173c5ba86990d22) (w 0x120425284a70b8e 0x1b1c5bb47659766 0x36407d89ed14e6 0xac4275812f025a)))))))) (q (q (q (q (q (q (q (w 0x15d43b28075056a 0x27aa15ac4c70ae2 0x22b445b86c30cce 0x131c2bb8bb28ecb) (w 0x1b1c07d8a7293db 0x16ec10a8765025a 0x129425385c70b9e 0xc6a4f6c57113da)) (q (w 0x4ba5bbc12d0422 0x6dc03985cf0062 0x2ddc07f81090e42 0x2ebc5ba87750d32) (w 0x1e6c244877b0f2a 0x2dda244c4ed1766 0x129c2e38699020a 0x131c4f68489094a))) (q (q (w 0x1dd635f8a728913 0xadc09688cd01f6 0x90415a848900ea 0x5cc2d685710b66) (w 0x22c441c8b988483 0x6b451c42b5916e 0x1e5631985c88913 0xbac35986670b7d)) (q (w 0x144c36f86bf13d6 0x27b646388a1119a 0x28e61b087550ead 0x19743338b3f1185) (w 0x2eae46686bf13d6 0xf8420983a51611 0x1a642f64bb3867a 0x2ddc4918211176f)))) (q (q (q (w 0x3ec2218453025a 0x2ee62898a730a72 0x2eee08d81190f61 0x2ef62898a7312ce) (w 0x15c449b86bf116a 0x160c49b86bf1772 0x5cc2d685710482 0xa1c142831c8483)) (q (w 0x2efe14383169773 0x8625c1c62f1705 0x1bda5e0c19f033a 0x2f163218bc384c2) (w 0x13b25e3c37b1715 0x1b643cb86ef0c82 0x2e0c15e8ba10ec6 0x2f262d984c7178a))) (q (q (w 0xe5a3b3c7670d39 0x1dc4390808b16b2 0x1bc276879b0e66 0x199c345473380e6) (w 0x17ac2e388db0c7e 0x108420f842511de 0x2e0c2bb8ba48bd7 0x16cc27485eb098e)) (q (w 0x129451986ee8ee3 0xa143b84a338c82 0x28cc1568bc90516 0x1d8a3b8c1730b66) (w 0x172c15e84310efe 0xc0ce81a30486 0x16cc5198bc50ee2 0x29bc3ad477182e6))))) (q (q (q (q (w 0x16cc51984c71706 0x2a8c2764a6f978e 0x68c2e584311547 0xabc5378003033a) (w 0x28cc2638bc50ee2 0x3aa3b8c1730b66 0x1dd4466400f801e 0x2dfc2e54775856e)) (q (w 0x2e5c3a781b70432 0x228a5accbc10f1a 0x2d645bfc8ef15ee 0x15dc08281031762) (w 0x2f0407d80bf0eea 0x1d4158812f025a 0x131c2c18a330ee2 0x2e0c2b881730b66))) (q (q (w 0x6b45cd42418482 0x1dd60b985ac8ee3 0x1d9445a42418482 0x2d6602985ec8ecb) (w 0x2f26145828515dd 0x2e625e5c5bb0b91 0x13442f34b998752 0x1e042184bcd8996)) (q (w 0x27b64f688ca979f 0x2f461d483a71055 0x2d625e9c3a9174d 0x2e742e44b5980a2) (w 0x2ddc5dc82150d32 0x12942184215825a 0x2f5e333868c97ab 0x2e8a5ecc5bb0b8d)))) (q (q (q (w 0xea45144ba3836e 0x2bdc49b4bdb867a 0x1d8415e4bdd97b6 0x121423f84ec97bf) (w 0x7401087be88ff 0x153425e859f002e 0x22c41d48985056a 0xad645a88a1116e)) (q (w 0x852242c3e10825 0x1d743d7421580ea 0x1c125d7c62f175e 0x1c225f0c6350c62) (w 0x1c5a5f1c3bf0dba 0x4140964be58cce 0x2fa622985f697cf 0x2d625f5c6670c2a))) (q (q (w 0x14142394bed8b76 0x16c4264870497df 0x18bc3ca4bf18afe 0x190c13086f08f2b) (w 0x2fd61df83f897e7 0x3a5b6c2eb16d9 0x1142134bf7817e 0xdec1de83f897f3)) (q (w 0xa26144816097f7 0x27e632189f917e5 0x29225f9c65503ad 0x259c3d34a4980de) (w 0x2ff6289811b0232 0x8625ffc6c714e6 0x4bc0f28c01805e 0x1ca436180731222)))))) (q (q (q (q (q (w 0x213c07d80ff14e6 0x1ca2601ca4911ae 0x2ddc09682e500e6 0x213c489875b1806) (w 0x2082601ca4911ae 0xdec1bc89190ada 0x22ac60183bb07f2 0xacc157818b17fe)) (q (w 0x2ffe0c585ad0ae2 0x16b457b85831235 0x300e46088ab17fa 0x98c130815d029d) (w 0x8440078ba1063a 0xb8c172807300ea 0x2ee45bb812d0252 0xbdc52485ad020a))) (q (q (w 0x300c46b884f1226 0x743d3414f97fe 0x53a0aec0170042 0x2f0a0a7c24102e6) (w 0x1cc10e424184ca 0x1b1c5de4263836e 0x2ef61e383fa96ef 0x24f25e1c20f0635)) (q (w 0x1b1c5b64bff8b06 0x301607b87b09807 0x2a82603c0d9025d 0x17fa550c3a910ca) (w 0x4a2604c6bf0cce 0x3643b84c0b820a 0x2fe23b8c12f043a 0x15c429d4bf9834a)))) (q (q (q (w 0x303e2d68c0d81f6 0x2d9a3b8c20b0ee1 0x15dc3c84b67918e 0x131c5248b5b1432) (w 0x1f3a5adc5b30b5a 0xb643f34c1185b2 0x30561c683fc9827 0x190c45c8bbd14dd)) (q (w 0x1e642bb8ba90ed2 0x53c5a2807509da 0x28cc5c185ad098e 0xfec45c47998b66) (w 0x2fc2bb815f172e 0x98c5a2812d025e 0x28cc5c185ad098e 0x53c3cc8c178b66))) (q (q (w 0x2f542528aa28f33 0x173c1468398894b 0xd6c5a282170f2a 0x1d3418a81f08733) (w 0xa343ab84250b76 0x2d1410b87950b96 0x1cdc3d0431587f6 0x12a6254808b09da)) (q (w 0x173c1cc826b0629 0x3642528b9b035a 0x57c3b8812900ea 0xff41fd83bd06ea) (w 0x131c131820b05ee 0x2eac4f6431596e2 0x53c2c183151196 0x1e642d685710b66))))) (q (q (q (q (w 0x83c5ca85ea862b 0x10943e985cb05b2 0x2ea43cd863f0ed6 0x13a403a84a509da) (w 0x4145bf8b968733 0xe6409680fb01fa 0x2e0c51985830aee 0x16b42638263168a)) (q (w 0x18cc2e345eb8b66 0x1b7438347378c5e 0x1e66082831a8ee3 0x1e643b28bdb16ed) (w 0x1a642dd81ad041e 0xe6425385c70b9e 0x129603a84a50e6e 0x4140d68bdd0569))) (q (q (w 0x1294096821d01f6 0x98c2f585830aee 0x16cc2d684c70ae2 0xad60a7831507de) (w 0xc5610b84890f31 0x122629184b70add 0xecc252c6551309 0x17ae552825a896f)) (q (w 0x10a215ac1730569 0x14e400e87658042 0x157c2b5896716c6 0x214460a88210a26) (w 0x16b42b886bf122a 0x2d3c48c479b8316 0xee42d685710f36 0x23040a7818b07f6)))) (q (q (q (w 0xf2c48d479b856a 0x23040c583fb0f36 0x148a0a7c2b5029e 0xb64347853908c6) (w 0x1d437787db0c7e 0x4a40968b0f01b2 0x15c42d984e9020a 0x1e6e35f85130b5a)) (q (w 0x1e6c4558bfd15ed 0x1e6c5cc89188f37 0x245442885ad0ae2 0x27b62c185ac8f37) (w 0x2a8e3c687ad0c91 0x246a5b8c7bb0cc5 0x53c0b9879b13da 0x291429c414f856a))) (q (q (w 0xad622986c30a26 0x53c30586091222 0xa541fd414f82e6 0x1e1c3da8665055e) (w 0x2cfc57a84cd0892 0x23dc4538a4903ca 0x1bfc30586bd0d82 0x2dde33789f08f37)) (q (w 0xadc15782b314dd 0x2e6a5bfc60b0b5a 0x29bc07a828d13ca 0xdd41c58075103a) (w 0xff41fd8c17182a 0xdec5fa49e596fe 0xabc159875a94df 0x2e661e483fa96ff))))))) (q (q (q (q (q (q (w 0x2e6e33582010bf1 0x16b4423820b13c9 0x23da4f2c60b117a 0x199c4538ba9967e) (w 0x2ce44f589b50cba 0x2eae305884911f6 0x279447f84b70f36 0x23d445e85ad0ae2)) (q (w 0x27b4480479b829e 0x1e6e0a7879b13cb 0x41409680730731 0x3d45d388a70aee) (w 0x131c37f88f9074e 0x182c2d98a330b5a 0x152439986f297bb 0x1cc03a83990dae))) (q (q (w 0x182c51984c707de 0x1d5c158847e8733 0x29245a38a190f42 0x38457b8b97114e) (w 0x4b409780fb017e 0x2f7440e8b8d0732 0x23e4467884705ee 0x28cc2d684c70dfe)) (q (w 0x23d43058bc50b66 0xe665ee881c8563 0xf845d982cf1611 0x2d6c1cc447f8d82) (w 0x28cc47c88cf108e 0x11fc45382630b66 0x212430585ad0ae2 0x2ea2158c8f50562)))) (q (q (q (w 0x2eac38b86bd0cba 0x743de43998c16 0x152647d8021002e 0x16ac08282150259) (w 0xcf445383990ae2 0xfbc30582ad0826 0x23ec42484b707ba 0x229a10ac8ff0752)) (q (w 0x12dc1ee847f0732 0xc521ccc8fb1092 0x794082812901b2 0x1af436088f7114e) (w 0x15342a4866d0e26 0xf7425e82150732 0xea436f84b7130a 0x212447d82b111fe))) (q (q (w 0x1e6c4f288f50c16 0xf7c209414f829e 0x5cc0a74215867a 0x150c35685f6829f) (w 0xac630a84530cce 0xc561bd83bb07f1 0xacc4cd86410ddd 0x15fc2ba83fb055e)) (q (w 0x26245e383c50daa 0x1cce353871a8733 0x302415885f71596 0xac622986c30cce) (w 0x1e6e3638a9b0a79 0xbbc078898f15f5 0x1afc5c849e592ce 0x279447484550a72))))) (q (q (q (q (w 0x21842b8879b06ae 0x14fa565c51312ce 0x2bee36384550236 0x148c2ab844d16c1) (w 0x46407880d71532 0xbac3cd8afb11d2 0x11c25a3c51312ce 0x16446c84ff0866)) (q (w 0x2d8c29c853f0b3a 0x2d6e22a85130d7e 0x24d45b0c6d51311 0xd5c4f288e916b6) (w 0x259c5658b471166 0x23f4430820b0a26 0x1c52565c14f1192 0x2e5e36f84b7136a))) (q (q (w 0x26d45298b7716a5 0x24cc4948861096e 0x2f8c4cd4b538d8e 0x17ae4f885ea96ef) (w 0x236432984b10d15 0x1c4c2ce859f0536 0x12dc2f5866f13d6 0x24a443086bf0dbe)) (q (w 0x17ae5a983571266 0x22ca04cc7390131 0x185456a4739968e 0x141403d84770e3e) (w 0x2b5646482b70fc6 0xfea4f3c9e70631 0x2794474845515aa 0x259c4598357078a)))) (q (q (q (w 0x17ac49a8513168e 0x218410588c91596 0x2c222f5c14f11fa 0xf7457c4acb87ba) (w 0x172a56ac2cf058a 0x3d45d34af98b76 0x11fc5c84b47874e 0x2d4e2b888611166)) (q (w 0x2362158c6150561 0x266c33686e50946 0xf341e987170e2a 0x239c493885f0772) (w 0x4142bb8581063a 0x24a435f8acb04ba 0xac449081e510c2 0x2d4c1058571126a))) (q (q (w 0x17ac0a7858311fa 0x11c401a88d496a7 0x2a7446c843709fe 0x2b1c2ce859f0a6e) (w 0xbac19e847f15ee 0x13342f648d590c2 0x7942dd8607167e 0xb941e989ee953b)) (q (w 0x4143cc831d05c6 0x249c42f807300de 0x2b2c0f2825d11ce 0x2d5a5c8c8611252) (w 0x1e64093821905b6 0x2b2c1d28b91020a 0x181c43089290d7e 0x82c158892103ca)))))) (q (q (q (q (q (w 0x18543338a8496af 0x1b5c09b854a9723 0x1c843b589330a1e 0x112434587850ca6) (w 0x2cfc2f68a9d0cba 0x128c473892710be 0x248430381e50b76 0x1d43f182d91722)) (q (w 0x4de27f807300de 0x143e3338ad51721 0x144c54ec4330a45 0x41409b812701b2) (w 0x2d5c2ce859f11b2 0x82c49a88d51166 0x17ac0a788fd122e 0x144c5d6413796a6))) (q (q (w 0x2d4e3c5844891ab 0x24845abc1e50e3d 0x23f439c88d51723 0x1bf25d4c137029e) (w 0xee42094bab8cfa 0x18542298476975b 0x1c3632e870c9767 0x2f1627984ff11b1)) (q (w 0x16434682d9010d 0x2f142d18bb309c2 0x14fc4a489330aba 0x169c361861508a6) (w 0x2e4428989670dfe 0x17ac09b8ba90e72 0x5cc0a788fd0416 0x53e37186fc826f)))) (q (q (q (w 0x1bf22f5c66b0bfd 0x96c4f887398caa 0x2ea600e8bf89723 0x2f762bf85750f19) (w 0x2fd6334844f0bfd 0x2dae498802116d5 0x1c2a5fec6d513e9 0x13ac2d94c158cba)) (q (w 0xb3c162825a982f 0x6a40d283089833 0x307625b83dc9837 0x307e2a186ad0bf9) (w 0x308607a80f70045 0x1d921ccc6d50731 0xfe23b2c44d08aa 0x160c4f34c23871a))) (q (q (w 0x309e0788428984b 0x259a612c3c31849 0x10dc23c4c298a26 0x30860788c20886f) (w 0x8124f3c3c513cd 0x30ae2fe85f70546 0x16fa616c50508ed 0xe423745bf8c76)) (q (w 0x3c42914c2f88ee 0x30ce31386ce9863 0x85a599cb330615 0x30c42144c3583ca) (w 0x30a4289845508c6 0x30e602c8470986f 0x1ae461dc6270d95 0x14ea61fc137187b))))) (q (q (q (q (w 0x1c12620c4550236 0xd2c3664c438daa 0x311e3368a0e988b 0xc2a624c66f0e25) (w 0x229a625c0f50742 0x189c61f813714ba 0x1ad43654c4d826e 0x23da628c137189f)) (q (w 0x211c1cc4c53889e 0x62c47a88f9119e 0x240461f88bd189a 0x189c61f88ff18a2) (w 0x14841874399826e 0x1bec26f81d708de 0x1a94347868d0caa 0x13cc36586a312ce))) (q (q (w 0x314415683fa98a3 0xf142b4855d0a92 0x62c1058c4f1202 0xe646268c3f117a) (w 0xe6609b8627026e 0x4dc1cc834b0da1 0xe945228aca8733 0x189c1cc4c3f8826)) (q (w 0x2fcc1844399826e 0x1a7c35286fd1666 0x144c61b853897e7 0x31465e483fa989b) (w 0x151c34e4c558782 0x4141e183188a8f 0x2f365e685b098af 0x2d4a62cc0550891)))) (q (q (q (w 0x179c577875d00aa 0xc5a5a9c5bb18aa 0xc6a62ac3c103d2 0x1d5c3948b3b03d6) (w 0x13142f34c5b8eb6 0x2f365e68c5d8992 0xcca62fc2ad0475 0xcca630c1f307ce)) (q (w 0x7ec6044c6383e6 0x14e2604c62b08a6 0x9a40de4c658b3a 0x2fae35f8bea98cf) (w 0x2942596c6171659 0x19742f44a51820a 0x31ae1c386f098d3 0x16ba636c43903ad))) (q (q (w 0x17c05144eb89d6 0x117a638c4e318df 0x1b045294c7389ba 0x31de2b8852a98eb) (w 0xe7c57f8c19165d 0x1b1456f4ac39586 0x1af43338ad495bf 0x31ee32086f498f3)) (q (w 0x296a63ec64f0d1d 0x19f44c24a5b806e 0x294c3378aff0826 0xa8c2fa82068cfb) (w 0x26e429f45f580ce 0x2b841ee84149373 0x1142e881d698ff 0x31b621d8c6c8ba3))))))))) (q (q (q (q (q (q (q (q (w 0x3206186898f03ad 0x320e32881cf0bad 0x175a642c57d0b61 0xa9c5744c878b7a) (w 0x3226289853e95d3 0x322e07b80f10f49 0x80433a8b01158d 0x323e0318206991b)) (q (w 0x47a269c4d309a9 0x2ba450844d580be 0x32464da87170e2a 0x81a649c3db135d) (w 0x325e1988c958532 0x1a3a649cc931451 0x15cc2d64c998a06 0xe2c12083fc9937))) (q (q (w 0x327628185b88483 0x327e0cf81a1062d 0x32862118421147d 0x106c20a836b135d) (w 0x328e2de86b2935f 0x2fe2652c17f0b65 0x329e188830b05de 0x5fc654c0e30251)) (q (w 0x32b60c581289957 0x29c2657c66f0e2d 0x32844674cb18afa 0x1afc0828b0e9967) (w 0x1a7265ac6d511de 0x29404c4cb78daa 0x4b40b0838b0ea6 0xfec1fc8bfb1772)))) (q (q (q (w 0x2c46f883f0906 0x26608281710786 0x296211842112c5 0x172a4b1c44f0bed) (w 0x199c3884cb98c16 0xd7c5c44cbb8d7a 0x24ea1afc4250846 0xb7434e4cbd870e)) (q (w 0x33062128423197f 0x2fa2661c261175d 0x10842994be98d86 0x87c2fc4cc58846) (w 0x19b42cd8716998f 0x8400b841c9993 0x502666c4f71997 0x4fa667c367074e))) (q (q (w 0x15f42d64cd186ce 0x33560da8af899a7 0x32e266bc6c30a7d 0x3366212841f036a) (w 0x1b0c22985bd1855 0x182430588db11ae 0x148a66dc8710c06 0x9ec0e94cdd8872)) (q (w 0x338606a8cdc99bf 0x1c8a4bec6c312f9 0x3332671c4250842 0x26bc1884ccd8a02) (w 0xd9c1d3813e935f 0x236a4d7c8e1135e 0x10f467185d90c1e 0x228c65088cf19b6))))) (q (q (q (q (w 0x28fc1cc4cdb90e2 0x10742b388d319b6 0xbb417788710282 0xc4418783490d5e) (w 0x154c3fb84230842 0x21c266dc3a91146 0x10740e38ce59972 0x6b4212841f19cf)) (q (w 0xc2c1a48ce499d3 0x107c46b8ce901a6 0x33960d683a9084a 0x33860e88ce10839) (w 0x148a66dccdb19ca 0x64c6684ce598da 0x26be1a489af0616 0x32e6212841f1971))) (q (q (w 0x233c2b88cb50de5 0x234c0bf8ca10b5a 0xe9c40c89af19a3 0x21c41a4830b06ea) (w 0x339c46b80d31972 0x107c0d68ce111ae 0x228c2a987f7084a 0x30ba4d7ccdb11d6)) (q (w 0x185446984530a06 0x338c467839911b6 0xd24438860b147e 0x108420e8ccf0622) (w 0x8d265cc8d70846 0x336e16a83490c56 0x338c57a887103ba 0x338646b84210c0a)))) (q (q (q (w 0x3384673c97d11b5 0x32e406a80cd1966 0x146c667830e9973 0x26bc65c8cdd0d62) (w 0x32cc3fb88a30aa6 0x26be5ae88a30fee 0x5342d980a90951 0x5fc4c981b9025e)) (q (w 0x14241856311a6 0x273c1c988eb11ae 0x1dd446944a981c6 0x23bc65a85710b32) (w 0x233c2b688eb0daa 0x108c212869d1942 0x1fdc09884a91032 0x26bc44588a305ba))) (q (q (w 0x32e61d686fc8953 0x8232cc6590dbe 0x2d3c2cf813d0ad2 0x210c32c856d07ba) (w 0x1d1c0df465991c2 0x22c4ee8735041e 0x16cc1c780a90e02 0x4bc17e814d0b5a)) (q (w 0x234c0bf89930d3a 0x109400284230ac6 0x23bc2e0813108fa 0x38c65088cf0cb2) (w 0x1072045c2dd1032 0x22a054c0c901e6 0x63c05c408b8ada 0x13a443887d305aa)))))) (q (q (q (q (q (w 0x79404a80a700d2 0x1e640b1812d0b62 0x32d42b8810502e6 0x234c2cc8cb4814f) (w 0x1acc2de88db014e 0x1b4c36a88ef0d7e 0x4c421284230d3a 0x29e65088cf0a26)) (q (w 0x536071839305f9 0x22c47580a71032 0x222c17a82dd0952 0x228c3fb8553135e) (w 0x29e16e89688117 0xbd644582dd18ad 0x228c3fb81310131 0x266475808b1172))) (q (q (w 0xfe42e6835f1985 0x109420f883f07f6 0xa241fd447d88fa 0x6b40e488d708fa) (w 0xd9c185830f06ae 0x4c409f83c3020a 0x34c06488a30d92 0x1fdc45c881902fa)) (q (w 0x1bb404585530ada 0x228c3fb82f50132 0xd5a064c08b1172 0x2d74185830f038e) (w 0xa2616e896a81a7 0xdbc1b380d31116 0x1b242a981450282 0x32420e87f71172)))) (q (q (q (w 0x2062045c8a30116 0x22e04c808b0ada 0x331204cc56d0279 0x262064c1150afa) (w 0x113429f40998aa6 0x108c210852e81a7 0xbd635c853c8283 0x35447080d30041)) (q (w 0xd9e2b486b9019a 0x14ca1b7c627189d 0xb745bd447d821a 0x186630c8a148953) (w 0xd9c659465991b6 0x154c45180990fee 0x53204cc08b11ce 0x144c244436785ba))) (q (q (w 0xd9c4458b5d1966 0x1c063fb88eb1032 0x228c28980c9119d 0x1f4e20e80a912ca) (w 0x25a646d8ce310e1 0x154c04c87d30e01 0xbd23e9c8d31146 0x32447788cf0b3e)) (q (w 0x33454e80211292 0x1c0405487d301aa 0x239c2a988a311c2 0x234c04c88eb0116) (w 0x32615b83fa8153 0x333206ac65d0bcd 0xdac38a470191c2 0x1b54660437186e2))))) (q (q (q (q (w 0x233c08a85328fa7 0x15c421184210b32 0x25ac5b088ee92d7 0x21c41a788b90ae2) (w 0x196431386d119c6 0xd2c5fe88b88cb3 0x54440c83671116 0x19644b881518b72)) (q (w 0x22c47385530e02 0x23ac45187f70152 0x108423e46598132 0xf5c254447d8846) (w 0x1b2c35c88ce92d7 0x11f6301857108fa 0x1b4423e870102a1 0x26447586590c06))) (q (q (w 0x228c05487f70aa6 0x23ba04cc08b11ce 0x22c4738099189e 0x22e04588e70c4e) (w 0x26629c80650a79 0xfea054c45b0a75 0x116e1e1815182f2 0x11f635c85130131)) (q (w 0x14fa32cc64d0bad 0x184c62749af80c6 0x2856280801c8c27 0x2802661c4390ba9) (w 0xb5c3464cc583ca 0x333e2bd8b60999b 0x2d8c674c58311dd 0x2a742a985ad003a)))) (q (q (q (w 0xe62675c51311c2 0x5cc6754ced9942 0x33c63ba87f699df 0x1afc2b683710275) (w 0x330465a88eb19d2 0x33ba09dc5710032 0x293c29d437181ea 0x20640bf845519d6)) (q (w 0x15c409d888b06e2 0x22c3fb8cf11966 0x2c14475413b9146 0x293e06c8cdc86e3) (w 0x4f265ac17d07f1 0x234c2a980190aca 0xfe2045c08b0276 0x33a61e1813b82e2))) (q (q (w 0x1c02675c2d50d1d 0x144c4be4701803a 0x1594595881899df 0x236a678c56311d6) (w 0x33c445c8ce111aa 0x172c05281ad119e 0x17042da8425083e 0x328446a88ce99c3)) (q (w 0x236c3fb88a30b6a 0x33864518ce10c0a 0x594096806911a1 0x338446b87f7020a) (w 0x746654ce19146 0x183431089689997 0x19340a749698c06 0x13dc4708700829f))))))) (q (q (q (q (q (q (w 0x2aec66547018962 0x16e42b8852b119e 0x33842ac85610e02 0x1c0621188e10842) (w 0x1a2a665c8e11995 0x145c66e4ce18536 0x33ce1e283f699e3 0x33d626c84db0e2d)) (q (w 0xe4c17e80e30fed 0x159440c856311d6 0x1c0444588a305ba 0x33de227846e8e03) (w 0x32de2128423196d 0xb7467cc3c50631 0x233c2b1837099f7 0x189c6278b1511de))) (q (q (w 0x23ba1b8c34b1172 0x158c62788eb0fa6 0x228c445870111ce 0x1c0447383710c4e) (w 0xdc638088e712e2 0x228a380c38705f5 0x1fdc61e88cf1942 0x197416a868a8fa7)) (q (w 0x338c2f3863f10e2 0x107c21086050b8e 0x228c3e988e7084a 0x53c60c868e99c7) (w 0x338c46b89690c9a 0x13a42b888d511b6 0x20640bf85b30b5a 0x233c47088430ada)))) (q (q (q (w 0x228c1b888d31942 0x33f6279868c99c7 0x1a3c67fc4db0d0d 0x222c05388189a03) (w 0x338c1ba83a9075e 0x29e45c88a311d6 0x3346451837119a1 0x16742cf856b1995)) (q (w 0x2c3c3794ccb91de 0x334440c8ccb020a 0x328446788ef0d7e 0x1dca668c8a3014e) (w 0x330407583970e7a 0x5cc0828129161e 0x20646658acb04ba 0x3400288e11086))) (q (q (w 0x233c47786bf1172 0x234c668835f1942 0x1a3a002c8a306e2 0x2c3c377863f189a) (w 0xb3c2d984e9020a 0x23842d685711596 0x234c65088cf0d7e 0x210c45180a706e2)) (q (w 0x33441c9888b1172 0x234c477800502fe 0x29c4a480a706e2 0x16451837111a6) (w 0x7bc332860516a5 0x7243a587b311ae 0x844187875310e2 0x33a4096837504c2))))) (q (q (q (q (w 0x294417183fb1772 0x3ec1e18c2518ae 0x30a420e82ef01ae 0x237c41f848316ba) (w 0x239c451808b0016 0x234c002818b0fa6 0x2e289852506e2 0x2a745fa854d0039)) (q (w 0x236c36188d503fa 0x235c2e586030c0a 0x109420f88e10392 0x6b428987d311ce) (w 0x21c466e8cec8117 0xdc446988a30116 0x11d2045c00b0a26 0x25a40e78c6d08aa))) (q (q (w 0x234c451887119da 0x339a053c00b06e2 0x72446b85cb0c0a 0x4bc07d8069014e) (w 0x6b404580d9195a 0x1f4c4738425083e 0xdc446980050316 0x285c23b408b8a26)) (q (w 0x234c22a862b00fa 0x234c002818b06e2 0x262053c00b06e2 0x27642d686a10ae2) (w 0x29c4388ced12d2 0x140c588a30116 0x2c289837111a6 0x12005c8a31966)))) (q (q (q (w 0x2c44582dd18ae 0x10e423740059146 0x1134279861f0017 0x29e26c84708117) (w 0x1a2a002c0050fed 0x144c5b1435f99ea 0xe5e22b85f686e3 0x14f2212c3b90675)) (q (w 0x1ab42ea44838a32 0x176466f85d48e7b 0x11e23e9c6ad0ee7 0x7ec11c48438a06) (w 0x22e6363833a9147 0xcda470c2910cc9 0x124c2d1496983f6 0x2d763a681f096a7))) (q (q (w 0x4e628e813901ad 0x27ea612c33f0615 0x8e24fdc33f0392 0xfe2626c61b0106) (w 0x2042384ca1870e 0x123c27b8c469967 0x33064ab831a988f 0x332e0e482ed0611)) (q (w 0x33460fb82c10475 0x117a66fc6c50665 0x11bc23c84df00ba 0x339e35e85f699c7) (w 0x17fa4ffc6c513fd 0x266a676c6670d7a 0x74a681c3cf07aa 0xa440f64d05808a)))))) (q (q (q (q (q (w 0x2392683c5e70bda 0x843fc4d098b7a 0x342e4028017003a 0x31d250ac4f11429) (w 0x255c18c4c75936a 0x32a2687c10d1a1b 0x229417e4d1182ce 0x1afc28c8c64914b)) (q (w 0x344e1c886f298cb 0x1bf2684c6111a11 0x1bda68ac6a7075e 0x345e1c882fb04d2) (w 0x45c18d80550a5d 0xf142bd89c49a33 0x3476086831a9a37 0x1a42218c2d0f8d))) (q (q (w 0x2d1410c85ed056e 0x6740d08700985b 0xf2c4e24d1f9066 0x27ec4274d218b1e) (w 0x348e3048605105e 0x1e7a692c3411341 0x1e7a693c30b018e 0x3dc3cf4d2981e2)) (q (w 0x3462df80d09a57 0x1122631c3df18c5 0x17b432f87690a16 0x18543c188530bd2) (w 0x172c32084310ef2 0x187c34e884f16ea 0x2400181a1033e 0x215c41f81a3033a)))) (q (q (q (w 0x2c92004c6d50c06 0x46c4cf4b2581ee 0xe340b583f8933f 0x1de43c986649a5b) (w 0x2bd45778431088a 0x2dd442985cb0c82 0x67c30f8615109e 0x90c0d1819d0006)) (q (w 0x30dc54c47938c06 0x30dc57d879e986f 0x66c3c988470a26 0x243c94c378012) (w 0x1e4e61b8c29108e 0x214a61bcb331a4d 0x185425b8c7518d2 0x68c42c819b033e))) (q (q (w 0x31a63c988630c06 0x214c3cb8bcd09d9 0x16c432586150f5a 0x1d411f81a30316) (w 0x180c0ce819f0432 0x2b0c5ce8a6a9a4f 0x218c12188590336 0x349c41d833d1076)) (q (w 0x17242bd80750956 0x4dc5a282190b96 0x31a4433861f109e 0x67c315882f0fd6) (w 0x180c69281a3033a 0x158c43141378f26 0x4de09b884b0f26 0x3c43c9cb250f3d))))) (q (q (q (q (w 0xcfc175833703f2 0x71c01a823894d7 0x20ec6908866973b 0xc1c0e08c93136a) (w 0x16442382390476 0xca45ce879f0236 0xcfc09b88590336 0x1e4a634c0c701f6)) (q (w 0x31c634833300c6 0x29ae19f82eb14d6 0x8ec69082d51075 0xcbc5ce879f00b2) (w 0xcfc09b80fb018e 0x1b1c42386c110ce 0x6242d84b9d94d6 0x1f1c425857b18d3))) (q (q (w 0x1a2427485050a06 0x17a431f865d05aa 0x18140d1819f16ea 0x217c0e48c93909e) (w 0x219c3f581371a4a 0x214c36388470d82 0x26ca693ca6b0d8a 0x349c1848a3507be)) (q (w 0xcfc17588590336 0x41c6904b9d973a 0x2e74693c83b1a43 0x1b043638867108e) (w 0x47a535c7eb14d6 0xccc03181fb01a2 0xec41fc83b91352 0xcfc175819b06ea)))) (q (q (q (w 0x5c42928a6b13f6 0x1fac69088670d82 0x29ac19f82eb0616 0x348443386c118c2) (w 0x3463f5833f05d6 0xa6c3cf81c70469 0x7cc57683330232 0x1b1c19f899f026e)) (q (w 0x4643c943b185d6 0xbac363833f133e 0x2c923c9c0d1108e 0x96a4d4c33f05d6) (w 0x146c06b836b131e 0x1e4c19c89a90f3e 0x211c363899f0762 0xbac42c819b01a2))) (q (q (w 0xc2a068ca6b067e 0xbac42c819b146a 0x34441d8a6b067e 0x214c64988668673) (w 0xec466f8ac7108e 0x20ec19c83df03e6 0x1fac53589fb01a2 0x349442f82eb067e)) (q (w 0x257c43140d1826e 0x1b04433833997a6 0xdae175830b06ea 0xdac41d8d210fd5) (w 0x1b1c42386c110ce 0x11cc2e98b1286d7 0x1f1c28280b50d12 0x17b415b80690886)))))))) (q (q (q (q (q (q (q (w 0x6740cf8b450432 0x20ea1d8c82f0346 0x34409b83b10672 0x349442f8d2306ea) (w 0x219c2c789c48673 0x14b22e9c3b907ce 0x141423c47938ae2 0x1a403a842f0f8e)) (q (w 0x68c0ce812d0b96 0x1a224cfc60b02e2 0x214c5e5863f0a06 0xf7c19982010532) (w 0x4dc0ce899f1076 0x213c30580fb15d2 0x1e7c57383991096 0x2bb4423811b0232))) (q (q (w 0x34441782eb06d6 0x267e3f58d2510be 0x20ea535c2011559 0xab409b8ae90762) (w 0x344417836b168a 0x30fa1d8c2eb061a 0x66c166884b02fe 0x219a166c2ad10b2)) (q (w 0xe9c40682cd0672 0x2ba4185830d0762 0x1f1c5a282ad05d6 0x20bc0ce821900ea) (w 0x67c1b587eb01a2 0xcca166c2a1053e 0xb3442943398ba6 0x3ec17583390402)))) (q (q (q (w 0xb364cf836b15da 0x182c4298a6b109d 0xdac57482cd0c12 0x4dc692885f05d6) (w 0x2c6a166c0d1105e 0xdd43f5833982e2 0x19441d8867186e 0xccc2ff83df07ce)) (q (w 0x1b141008ae915da 0x34aa1b5c13705d6 0x2bb416680c703fe 0x174e0b881288763) (w 0xec419983df1076 0xbac57680fb0fd6 0xaaa1d8c2cd01b2 0x17a4156865d09aa))) (q (q (w 0x67c19680c7168a 0x214c30482cd0346 0x1b1c068882f06d6 0xcb6692885f0762) (w 0xcb419883df1a4d 0x1b1c42386c110ce 0x34a2196c7eb0762 0xb3419681ff01ee)) (q (w 0xf9c512833a859b 0x7fc69088670d82 0x3c4406879f02fa 0x20ec17580f701ea) (w 0xb343f580d9067a 0x213c31f85c8865b 0x19ac2828a6b0d12 0x2d1415682b70f8e))))) (q (q (q (q (w 0xdae36281a3033a 0x182c427866b14d5 0xec642986c506d6 0x213c26ac45315b5) (w 0x8041b5899f8c16 0x20bc09b8d2510be 0xb3419e883b01a2 0x1664539436b908e)) (q (w 0x6740cf8c2c944b 0x182441d8aad8346 0x349419e813710be 0xdac42980d1105e) (w 0x3372196c2cd065a 0x348c556436b8a26 0xcb4068882f026e 0x217c166833d1076))) (q (q (w 0xcf441d83b11a4a 0x4dc692885f059a 0x218a166c0d1105e 0x280c010432d92f2) (w 0x17545fc84350a36 0x14e21d8c64d0bae 0x1a7438285090ae2 0x19a41d888630daa)) (q (w 0x80c2fb88670cba 0x6844cf845317d6 0x16f436281a310b2 0x1824429860b109e) (w 0x267e51785d48763 0x219c36a8a038872 0x82556c5bd0cce 0x193c3cf825b0dd2)))) (q (q (q (w 0x27642ea81d1039e 0xb3442c819b0872 0x17dc22785f90406 0x4dc305884f0b7a) (w 0x217c30488530d8a 0xb36068882f1a4a 0x1b542b8895110cd 0x1acc284869d0a56)) (q (w 0x2ab42fb8443059a 0x16f436281a30342 0xec4423860910a6 0x344417860b109e) (w 0xbac692885f026e 0x213c2de8137065a 0x20bc30488530c16 0xb36692885f01a2))) (q (q (w 0x213a196c97f0a59 0x11e421784390b96 0x4dc28281a3033a 0x1fac03a87c700d2) (w 0xb340ce819f0432 0x2faa068c0d1105e 0x2bd442941378b7a 0x11dc0cf844308a6)) (q (w 0xec603a812e859b 0x1e7a4bfc0750431 0x1e7e00b801d0042 0x3472556c6a319b9) (w 0x255256dc1a1033e 0x4142c1895587ae 0x6840cf879895d3 0x3463f580d1106e)))))) (q (q (q (q (q (w 0x199c576c6bd14a5 0x2e7630488529637 0x1974616c5710e2d 0x1b542bd8704986f) (w 0x31861a58970987f 0x20da2f5c1f70bd5 0x145c4f24c93993e 0xd241cd8cca93cb)) (q (w 0x348e0bd812e9997 0x2b8451a83dd1561 0x19042184ab198fe 0x67400185cb0b92) (w 0x34468f40038346 0x104c1568b4495c3 0x219c1f0862b105e 0x2b8441d86030012))) (q (q (w 0x34441982fb06ea 0x213a63fc1a1033a 0x1dec0018d1f99ba 0x3640d1869d0a12) (w 0x20cc0ce81a105fe 0x142466e477b81a2 0x15ac2af879e9a4f 0x1da4261879f90b2)) (q (w 0x2dd432080030ef2 0x215c41f8d27109e 0x3640d1869d0a16 0x68417f80e3101a) (w 0x1fac0688833033a 0x20bc0fd8bf48007 0x20fe302860b10a6 0x214c3048ceb105d)))) (q (q (q (w 0x213c21c85d50b7a 0x13cc377863f107e 0x2b8441d80030f3e 0x68417f80e3101a) (w 0x31fc0688833033a 0x1e7e3f589a110be 0xc3028a03109d 0x1a84362885318fe)) (q (w 0xe4d0885f0f3e 0x213c21c85bd133d 0x180c304860b10a6 0x8fc3bd8bde8f3f) (w 0x86403a8b450486 0x67c1a2885f0f3e 0xc1a1882f033a 0xe3f58ae11076))) (q (q (w 0x1fac0018d1d106d 0x334a001c1a1033e 0x19b467e423f82e6 0x14b42b887148487) (w 0x20dc08383e10d82 0x1a4c36987eb15b6 0x2b8441d86d510ce 0x70c11e40038006)) (q (w 0x20fe17883328ef7 0x215e0ce81a105fd 0x20324cfc0d11066 0xdd417d4a038ada) (w 0x19bc57f4adb882e 0x2f7e2bd85ac96eb 0x15ec5fac18b0b59 0x33f61a1882e98ff))))) (q (q (q (q (w 0x16c268ec57b0ee9 0x1a4c4fe4d2782e6 0x29aa694cbf1098a 0x38c5014a6b8d8a) (w 0x6740d087eb05fe 0x344419800310c6 0x280e0c583fc8007 0x34ae0018c3d108d)) (q (w 0x1a3c697c4db0ced 0x38c42b4d318d0e 0x344419856d101a 0x141c2dc48578fd6) (w 0x215e42b88629a67 0x1594406486395c2 0x6840ce82fb0726 0x2b86068883310ae))) (q (q (w 0x106c1dc83431925 0x218c41d82d5082e 0x3374166884e9927 0x242828003108e) (w 0x2f0403480750f8e 0x68c34e85090f3e 0x68436a8d2b10be 0x24f41a18bac8013)) (q (w 0xb5438f8583106e 0x20ec0cf8009105e 0x67417d837510c6 0x3444198ae11096) (w 0x3643f581a110ae 0x2e745a24009933e 0x324c1568c79105e 0xbec1dc8375082e)))) (q (q (q (w 0x21640cd81a1193e 0x20cc695885f033a 0x219c431883b01a2 0x306456d42cd8012) (w 0x21640cd81a10dce 0xf840688833033a 0x218c41d82cd106e 0x33f2425c00910ce)) (q (w 0x20342f48a070c12 0x199c429899f01c6 0xf8442587130cba 0x66c0cf82cd106e) (w 0x218c41d81a310b2 0x211c00488670d7e 0x34ac42f87eb0006 0x347a166c0d11066))) (q (q (w 0x3642f485130c0a 0x19743338853133e 0x1afc0d1819f0e26 0xc423800910ce) (w 0x20da001cd2b10be 0x6840cf83e10f32 0x20bc3cf897e8347 0xbec1ba84130686)) (q (w 0x6840cf8799106e 0x34ac42f8857033a 0x63c3e380d11066 0x1b9c60c89df101a) (w 0xb340d180030da6 0x68400488670fd6 0x20cc0ce88590336 0x218c41d885701a2))))))) (q (q (q (q (q (q (w 0x263c187788007 0xbd2068c513149d 0x181457a419b8a26 0x67e3028aee833b) (w 0x2cb20d0c60517d9 0x185c66841a38d7a 0xbd630b85ea859b 0x2f2a2f5c6df1359)) (q (w 0x7c4f2479f8c0a 0x1fae24d8c468f8f 0x23c2406c33d15b9 0x1b045cb482f8022) (w 0x143e35e850e9067 0x2cfa41bc6c51919 0x181c57c483b8c0e 0x212e12f89f8908f))) (q (q (w 0x17fa427c6c11921 0x20ba2fdc5fb0d42 0x125428745ff80fa 0x20be1f388368a1f) (w 0x20de304860b1221 0x264a429c0c7152d 0x7045ed4857836a 0xc0708b6490b3)) (q (w 0x218e0108ba890bf 0x27ba433c60519a9 0xa1c1ad80bf16b2 0xc6c10b82ff05f6) (w 0xc0f282dd13ba 0x85c13082fa91e3 0x23c60f282dd11e2 0xb74478802705fd)))) (q (q (q (w 0x10c2478c313000a 0x267e015897f8956 0x79430388f10431 0x10c2478c1b50b76) (w 0xbfa4d6c7910efa 0x1bc10c49df8376 0xb4434749e583ce 0x79418d49ef8caa)) (q (w 0x281e0f28cc093f3 0x21bc36586b71186 0x4342b188bf0afa 0x22843fa8b15117a) (w 0x293e4c5862714ba 0x297628681010a5d 0xd761ad835d062d 0xa2c1438a310bd1))) (q (q (w 0x2a5e086812a9463 0x1aca0aec91502b9 0x2ec256dc6df0d82 0xc097812d017e) (w 0x2b86080852c95bb 0x309a57ac60b1109 0xb9418d4b2d81ee 0x4346604b3f8222)) (q (w 0x160c2be8900968b 0x163c1eb89c496cb 0x5dc3e24b97822a 0xbac6124b9d82da) (w 0x16402e853a9753 0x1b0c2298a94975b 0xf5c08a831c952b 0x309621d8cb29783))))) (q (q (q (q (w 0x309e36d85850e09 0x311e083858f0659 0x323608385870a59 0x112a4a9c9530e0d) (w 0x162c4cd4c918f16 0x4b2649c0030b0a 0x32ce0838c9f82e2 0x4ca511c0031445)) (q (w 0xc55441338006 0x22ee00188ba9553 0x2c8259bc003166d 0xc38e4b218006) (w 0x1c8600187208e3b 0x2862395c0030e55 0xc3944a198006 0x1d6e001875a8e53))) (q (q (w 0x1d5a3aec0030eb9 0xc39347578006 0x1d4e00187528e4f 0x2dda124c0030491) (w 0xc4cd4b778006 0x28e60018a389337 0x2e825bfc00316fd 0xc5d84ba18006)) (q (w 0x3e001800e9763 0x2eba5fbc00317ed 0xc59d4baf8006 0x316e0018c5a9677) (w 0x2292668c0031a05 0x15342d040038006 0xab4274868e914b 0x340e58a887499fb)))) (q (q (q (w 0x7ba68fc6b71159 0x22b2695c7290e9e 0xfe269ac8ab0c0a 0x34e61e58d3782f2) (w 0x276269dc54d0b45 0x10e447a4d3d8c3e 0x3506394875a9a7f 0x21d23daca190f69)) (q (w 0x1a226a1c8f5036a 0x1cba6a2c27b04de 0x1d22397c0770e3a 0x7b26a3c1bf0e52) (w 0x24923a6c7570e9a 0x206a35bc6b50d6e 0x24240108017003a 0x352e395848c9a93))) (q (q (w 0xfe41fe83bb16fd 0x353e0c285ac9a9b 0xfbc3f789831301 0x1ff45ea85aa9aa3) (w 0x1c742b885b50ef2 0x17b432e84470e2e 0x1afc3fd8b3f1076 0x5942dd86070fee)) (q (w 0x138468545ab83ca 0x12f45658a530a9a 0x1fb460e83a9130a 0x11ba2dac4b7100a) (w 0x110c20b86810d06 0x14842e385ed0b56 0x1e7c0d681b7061e 0x1b0440387f303ca)))))) (q (q (q (q (q (w 0x16ec2da86a50d6a 0x2c6c6a888010c0e 0x18fc3f68805183a 0x2b343ff83a9130a) (w 0x105a2d5c3a90dbe 0x1a642f445b5831e 0x256c3f946818636 0x14f25eac3b907c2)) (q (w 0x354628d86c70232 0x294a6a9c1b505fd 0x19044cd4b7596ea 0x8ec01b82349aab) (w 0x28ae0d38a2a9aaf 0xbec17e802f1a8d 0x356619f8a289a8f 0x356e2bc85730f21))) (q (q (w 0x25a26aec9b50e35 0xd423849698d8a 0xb7408683189abf 0x163c083852c9ac3) (w 0x359616a887e9ac7 0x140c3424d678c16 0x1bf26b4c6370c72 0x330a6b5c6370c7a)) (q (w 0x35b631d86370c1e 0xf844988b651279 0x22c26b7c5250772 0x35be1dc8d6f12b6) (w 0x33ba6b8c2d90fc1 0x35ce16e831901f6 0x126c1f085a311a9 0x35cc4584d75893e)))) (q (q (q (w 0xee46b785491aea 0x127c24a849b1a92 0x35be1ff8d6b125a 0x35be6b786151ad1) (w 0x359e6b38d6d1229 0x17e26b9c7270ef1 0x8a46634d758c1a 0xe5a114c63b0c72)) (q (w 0x148c5fc82290ba2 0xc2c35286b105de 0x18ec31c82510622 0x18ec31c83968ba3) (w 0xee40ee8316872f 0x1a9416d84570c02 0x75a663c63b0c72 0x94411483970c1e))) (q (q (w 0x1f8416981d68453 0x434094817b1ada 0xc2411486c311f6 0x127c6858251198e) (w 0x1ddc06c84950936 0x3d441380f101ee 0x226420183ff0ba2 0x2a9c30042299ade)) (q (w 0x22c417586c50406 0x3dc07887770452 0x100c31d86390ba2 0x8a66b7889907fe) (w 0xe5e3c887870895 0x1c922e8c6a51665 0x1d46b8472583ca 0xffe1ff8d6a8eef))))) (q (q (q (w 0xf8445887251ac9 0x126c24f8d0b0772 0x8a6114891f092a 0x15c42c18c9d1211) (w 0xee41148931127a 0x8a61ff892d080e 0xffe31d86371985 0x2aa2661c1e50435)) (q (w 0x331e383893d0b12 0xffa6b2c16f0259 0xccc45843ff8c3e 0x24526b5c1dd03ca) (w 0x2d1440243ff87fe 0x15c447d88b103ca 0x1c4c38b86bf0d82 0x18f431c822910fe))) (q (q (w 0x35de0f28b449adf 0x2ec26bcc3d70639 0x1ddc43f4d7b81ba 0x1b1c1758d6a9afb) (w 0x35ac66188b09ad7 0x87410d81b51132 0x35f44024d6b8c0e 0x21fc11482ad1ad6)) (w 0x125424d849f0a92 0xd6b87fe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,1491011),(4,2679109),(5,127558718456006),(7,19949194611137382822494212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(69,15369691343),(76,1108007568553951367),(77,38884340957047103400135936313234882695),(82,5839020087),(83,1004416529646256264),(84,999917328668999815),(100,292768063391268881),(104,15369691157),(105,1108003719927685270),(106,1076417492459208774),(118,846777897163399315),(153,262466865186185465618499870747),(154,123708347285640),(155,140203236565207),(156,8080475631340185878675),(157,35738289143833),(160,5839020054),(166,562979093835128857),(167,139103590383803),(168,53330676531248),(174,1026940575633997924),(205,136904097587350),(206,544992186539229222),(207,544996034964398118),(208,544992186538844167),(209,1148544913740587177),(222,10773132750418941878276),(223,10773348923201055662084),(233,810742502202318980),(234,1026919682631073957),(235,1026915284316102788),(236,1026919682362613892),(237,1026919682631049348),(246,10846928735012546469894),(247,10847144907794660253702),(248,10847144912193109417990),(258,819750800968704134),(259,1035923583082487942),(260,1035927981531652230),(266,7121289989799294664879),(276,129205569839281),(287,6510272537),(288,68723839180832),(289,140203303493808),(292,1806001728584532012),(305,3837377657284981891077),(324,292764215905853465),(327,30239925592079),(329,869298094524932256),(344,1148544913472413864),(346,127008022208544),(353,579414276066945884368210755729),(358,1040432680737775752),(372,14905230450026009223186),(378,1108012515215138985),(394,562985691509088288),(406,572017632124526614),(408,855785096552431766),(412,69823350931481),(430,33539064520742),(431,9408911464059450671280),(435,562980193548083225),(437,15369691284),(439,2089209),(440,17114521807),(459,262474119257666047147430658054),(460,8412530502476195242009),(462,8633945525139679756445),(464,8633927506343123763357),(472,184665178586120209),(475,1135011022027219100),(494,9408893426020367302818),(511,1925220),(526,80273342496835),(530,9076622340864584368191),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(536,178125984538628),(539,1044949476517675141),(548,1468220762757849094),(549,1468229558850871302),(557,53330676473904),(559,1035945575865442438),(574,136904097587335),(575,9408839382824302059682),(577,1108007568822427798),(578,9408708775686396371120),(580,9298167939327006572692),(582,15053020595190753755202),(584,923326993851793540),(587,932334193106534532),(590,986377388634980484),(592,119860593524899),(594,140204712624301),(596,34088551882777),(603,140204712566957),(605,887303695062114436),(617,38387453479846891496267846),(618,127008962699430),(629,436900846069088273),(634,7637744768020833730696),(647,1148544912331382946),(648,1769964137351897106),(669,122060220711062),(672,123709488226454),(675,549493036985049138),(676,981902380337037398),(725,1148557006153883672),(730,7121298999746992775313),(735,15436906723),(744,1112492474403037317),(745,35735805804564),(757,77078282130749907755303060),(762,131404995559591),(765,1071984270166769830),(767,8523422683936004055175),(777,17114800359),(780,2040039),(803,1639378441399468076),(804,1639370194458083372),(805,1639378441399271468),(812,1139538264443338916),(813,1135037413527748780),(817,1648378493358686254),(818,1648386740299874350),(827,1144045712428351662),(830,631425893670486598187381883042),(832,4058752127205888016406),(859,136905774579814),(885,1144052860663316666),(896,562985691106394148),(902,1076430138117963838),(907,140203706269886),(908,1035927976699158551),(910,1751936540138848260),(911,69822679662617),(912,1769950938648330244),(913,3837386691973973729321),(914,463904850170945561),(915,1751958533056086060),(916,1823994134176776196),(917,1842008532686258180),(918,7748447747163028619411),(919,19948751844240868136501252),(921,9408947493957323702462),(923,58830852235332),(924,139104999669933),(926,1062977070777917636),(927,1026918033095172228),(928,3318037),(930,3219749),(931,3252517),(934,262460819745340580137078677510),(936,3350823),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,14757656497436332810258),(941,1819512527466643500),(942,1842030525603495980),(946,70730204196258027511496836),(947,973057746731738307766518186002),(948,14352044320389790793794),(949,14499618272979467206722),(950,14794766178158820032578),(951,117268165960611931365933084),(952,69826370846779),(953,70126147164355531113824388),(954,6510329881),(955,8670839006681102491657),(957,70124486732196270763475077),(958,3252549),(959,3318085),(961,3187015),(963,3252551),(964,3318087),(966,14942340130748496445506),(967,1801489334743490578),(968,14610298737421724516418),(969,122601385639958),(970,58830852235300),(971,3318097),(972,30239925518361),(973,74961592138865116760277112),(975,544994935452770340),(977,80273342496875),(978,756685010740740136),(979,1026900988382969956),(981,864771401797632064),(984,1134987379439861884),(986,1652857348336697348),(987,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(995,101167217836179),(996,657604719426961424),(1001,70126147096801536703266948),(1002,631425893227580086235621040293),(1013,9408974512256620175567),(1020,80273342496792),(1030,8633945521841614635168),(1037,1008886589873487968),(1047,9408879915221015519407),(1049,77078356106898277798420642),(1051,1035953266741813289),(1053,495452590638030889),(1055,9076653871010986516646),(1056,810728206269186100),(1057,127558449922184),(1058,3984965149811403989012),(1059,463926291520102436),(1061,563007134804353069),(1063,631420150387174527681011482786),(1065,1108003719121903763),(1067,454893802491289620),(1068,9334921796642577686697),(1070,47833118335029),(1071,14942159953224739758086),(1073,8634058124478226407589),(1075,4464575992129231691817),(1081,3837377668281373466665),(1094,1134992872366907445),(1105,70126220762173494038659208),(1106,123160269340878),(1116,7932955736241568268438),(1117,2150098844208105591415721020260358),(1128,15369773192),(1130,15503966423),(1132,1117012568181407864),(1134,47833118335026),(1136,1648386740299874343),(1137,8560329705973257527462),(1138,8560329705973257527465),(1140,1116972980930379896),(1142,9408893443614701092999),(1144,3911173669917072728105),(1180,35738154885152),(1181,35738154885149),(1182,69827377741886),(1183,69827377741879),(1184,6383316631413488566420),(1185,69825297276990),(1186,53332152991769),(1187,1148536116574019782),(1188,69827377766455),(1189,864776896871931929),(1190,1416241616446957777358985134688689933623803908),(1191,1071984270166614182),(1192,140203706269907),(1193,572017629976780822),(1194,69825297047574),(1195,51682885394454),(1196,34088551882774),(1197,47832917008437),(1198,1148539965200285846),(1199,8523849788),(1200,6936791021115222950025),(1201,9076870068535266394319),(1202,14094073989),(1203,14094344325),(1204,8523224525002509721750),(1205,69822679785497),(1206,373834506756661273),(1207,495453140528439366),(1208,2039992),(1209,13540387581146570522690),(1210,16711614633),(1211,1139538264443338948),(1212,139103792046306),(1213,833201119059836952),(1214,127008023134358),(1215,178128199131140),(1216,869299194305118377),(1217,833265441161150488),(1218,140204713017532),(1219,122060220317831),(1220,572024229194113079),(1221,16711590057),(1222,8412724170455587283040),(1223,828761849185280148),(1224,1112492474403037332),(1225,30240126828564),(1226,136905774579798),(1227,136904768422071),(1228,16711606441),(1229,262470492037476332793191841836),(1230,16711868600),(1231,178128199131145),(1232,16711614647),(1233,3837377660034230853670),(1234,103366442524819),(1235,968383332164452484),(1236,100617462030469),(1237,69824827285557),(1238,32039854985043497856811012),(1239,9076766473646993891463),(1240,8781695141206178586793),(1241,7010591510958125162646),(1242,9408893424920318804130),(1243,69825498669118),(1244,74356870898065282923020438),(1245,17114800312),(1246,1040432680804884615),(1247,1144045712428294318),(1248,1071984268623323333),(1249,8634089650774794084512),(1250,572008835561537558),(1251,7932928714643804045462),(1252,8560158546095726968968),(1253,869295894495019144),(1254,68727664451613),(1255,32989040254996),(1256,454896551270359060),(1257,1108009767845642418),(1258,127556502822921),(1259,571992890495352870),(1260,127558718603428),(1261,15570935944),(1262,34088551882790),(1263,454892702778163205),(1264,8389099571),(1265,105007051849766),(1266,3837386660635610390535),(1267,572008834085085206),(1268,69823350833184),(1269,1148557009711120606),(1270,8523620384),(1271,1139538263033618577),(1272,9335106447525834768546),(1273,130300517498940),(1274,68727664549917),(1275,32989040255012),(1276,463901001544704022),(1277,1031424932129874068),(1278,572010484829143110),(1279,9224412492627606724791),(1280,571992890495377446),(1281,436884902009765913),(1282,69827176415287),(1283,3800452665381587591190),(1284,869299193499615293),(1285,8781695134059420057773),(1286,130857454665901),(1287,76171108339870595209101516),(1288,1148555905367113890),(1289,4685909891719534927897),(1290,1053966022494265479),(1291,14026547232),(1292,1787965337157812228),(1293,869298094524981415),(1294,76171108339870595208839340),(1295,12684599418),(1296,184665178586136593),(1297,314473646127153998484904353836),(1298,1148553160010948758),(1299,68727664648261),(1300,846777897297813668),(1301,8634116660276118233255),(1302,58337681405931763667304593),(1303,15905824890),(1304,3837386668333064380454),(1305,563007134804615245),(1306,8633945525140149616802),(1307,71333560125763489279221905),(1308,262462330902642123870004674578),(1309,69825297104947),(1310,53332622417945),(1311,391858252256043033),(1312,9408965512754617655479),(1313,83019436843078),(1314,14966071328),(1315,7895855029175781105673),(1316,247720521641435143),(1317,9224227824150620070042),(1318,81915763957782),(1319,1139547607808778304),(1320,35737819201561),(1321,1148557009711120574),(1322,9187442420738211446838),(1323,30240126844950),(1324,391851654179504153),(1325,1044961022799061125),(1326,47833453633555),(1327,238708374114467845),(1328,62870636653085369849487502),(1329,68723503702036),(1330,69827377405981),(1331,1126035161940942995),(1332,67623992074260),(1333,8781695141208258961583),(1334,35737819324454),(1335,572025876515348512),(1336,6510329885),(1337,135254830145686),(1338,1108009767241474203),(1339,69827176357953),(1340,67626274054214),(1341,623979815286658158755778363540),(1342,139653077254172),(1343,14430011540),(1344,562985690770677785),(1345,828761848245551251),(1346,130857454641328),(1347,14362632343),(1348,4058752127208035762198),(1349,631420149317281386353048944785),(1350,72241914774010535626440844),(1351,139650863194285),(1352,14362534021),(1353,9076811512392852299974),(1354,127008694296791),(1355,391843405828882440),(1356,118210789040275),(1357,9150553435095270719608),(1358,14094540948),(1359,9408965501208202059959),(1360,869298644079460476),(1361,269902968788186869195566759980),(1362,8412562077158187901096),(1363,9076694401758298259591),(1364,314470321470415540720478142508),(1365,3837386685926659637270),(1366,16577765524),(1367,69827377684535),(1368,77077654945955001257967776),(1369,579414275845580449135289696413),(1370,563017030409093165),(1371,139104999669869),(1372,563017030408970269),(1373,123709488226464),(1374,9076838540034976899143),(1375,1144052852139483223),(1376,74356059178275094828277920),(1377,76473192036147686804832416),(1378,8523251547150365376687),(1379,9408708773487305965734),(1380,846777897163235461),(1381,77078097852481246535712930),(1382,139105000005820),(1383,846777897163456533),(1384,1022420481855627428),(1385,130857253478576),(1386,77078097870502242115002530),(1387,9408911461862038323366),(1388,1148541614467629206),(1389,9408979012556504359090),(1390,2804215865172004241414),(1391,8523224525002509566087),(1392,423386199231766547),(1393,628947895979257966596365402260),(1394,5172633476381584306014609172873350),(1395,8449437547608159715461),(1396,69825498374169),(1397,9408978989464948195503),(1398,1148557009174192318),(1399,495453140528439334),(1400,8523251547150365401238),(1401,1148541614467727510),(1402,9371702663459204046949),(1403,1148524020133961878),(1404,468430992873914404),(1405,118211594346631),(1406,127558718603469),(1407,9335106449725394895010),(1408,1148553160883159219),(1409,69827377872958),(1410,69827377684545),(1411,9297978754048064987190),(1412,9408947485158747242658),(1413,9298194926832661831741),(1414,1148555360443547711),(1415,9408947485154249990166),(1416,69827377684542),(1417,125355601207437),(1418,16712007895),(1419,47833118335014),(1420,631420148985217471730276384918),(1421,140204712976574),(1422,292763116058705949),(1423,123708347064456),(1424,17282012711237326575327518455906025508),(1425,1148547662855143593),(1426,828761849185247365),(1427,810733703222796349),(1428,1148544910586355878),(1429,68723839262749),(1430,896315842521899142),(1431,7121271975400449630368),(1432,7047444454062500708488),(1433,846777897163571333),(1434,563009334029361188),(1435,2150190453584585897409895756611588),(1436,1148557009710989502),(1437,14647012062339038109700),(1438,144131132672245765),(1439,47832447107091),(1440,6510305312),(1441,69825297047577),(1442,423386197419933721),(1443,106115154485405),(1444,34088551628819),(1445,34088551653395),(1446,69825498669088),(1447,1148557008100319422),(1448,869298094457921700),(1449,1144037465621381325),(1450,45633893752854),(1451,572013781216206873),(1452,468430992672219143),(1453,1148554258850832504),(1454,14647174191377277050886),(1455,936862535100989575),(1456,572025878461554743),(1457,140202162667727),(1458,139652338819167),(1459,981897982156210240),(1460,247725470047715335),(1461,1144034165945630846),(1462,9076667383459068944534),(1463,69827176415291),(1464,1837529677708247086),(1465,76775201828339497806086180),(1466,631425893670486598187381924002),(1467,21103644601263457654040081686669410348),(1468,76774722469722402436710526),(1469,34088551858201),(1470,16912310332),(1471,14905446628855839596585),(1472,869298093987987519),(1473,1024107),(1474,11953832471271372431369),(1475,6571768138067424754081498210271257),(1476,549493036112371767),(1477,8389099579),(1478,8389091357),(1479,9408965508355497582782),(1480,76473782516606729610182818),(1481,69827176046639),(1482,129756332163183),(1483,8523538487),(1484,571992890025566240),(1485,9076843046387410460847),(1486,85771571437601),(1487,37480722203628425615786028),(1488,32038895664264827462058000),(1489,3984965149810598518789),(1490,32039854998555396720312336),(1491,869298094457921684),(1492,846777347407683732),(1493,1139548160718766257),(1494,122060220211335),(1495,37480722140567033904218156),(1496,342311506240749574),(1497,127008023117960),(1498,122060220588182),(1499,468430990793400358),(1500,30239858483222),(1501,9298127387684947132540),(1502,35737349513248),(1503,247725470584791078),(1504,69824827285542),(1505,2029367050631890780169),(1506,136354073288824),(1507,8389140539),(1508,468430992873758767),(1509,486445941273698340),(1510,3837386691975785865248),(1511,224305472905220),(1512,869298644079050780),(1513,1139516820879220884),(1514,9408708777329153187864),(1515,1148545463832150192),(1516,486445941273698372),(1517,1139516820879220900),(1518,122408425186410819356295234),(1519,69825498636320),(1520,8523702366),(1521,69825297129531),(1522,140203236507838),(1523,30238717452296),(1524,1071984270166999255),(1525,140203236540631),(1526,468430992873545735),(1527,1044943978355630216),(1528,572024229395554336),(1529,76473671809121789301661864),(1530,53332622712857),(1531,19949194611138482535448580),(1532,108312969494662),(1533,68723839295520),(1534,69827377504285),(1535,69827377766462),(1536,3837107435808439205893),(1537,7932969250889076744342),(1538,9297974246605583335548),(1539,81915763957768),(1540,1148544913002389673),(1541,30238717452308),(1542,118210788319255),(1543,968382778045628439),(1544,869294795519344656),(1545,1144020420103487504),(1546,131400163115070),(1547,53331481591825),(1548,1053948428160475298),(1549,103366442524835),(1550,77078356106882335416688802),(1551,609136625549340423124380074134),(1552,99515802632220),(1553,562985691710226461),(1554,114362498031749),(1555,69826371084375),(1556,14429888645),(1557,609136625549358428175966994566),(1558,140203706007647),(1559,127557309087877),(1560,115461875736723),(1561,16712122552),(1562,3837386668332997222436),(1563,140200484135007),(1564,936857587298787463),(1565,2040054),(1566,2040023),(1567,572025879535558743),(1568,122060220588167),(1569,69827377872990),(1570,136905708019893),(1571,69826371051545),(1572,1148555360443285679),(1573,70728949664524332602507421),(1574,8523224517305122979973),(1575,17114800360),(1576,31435871794158843363450912),(1577,963884133066260566),(1578,463906499438460975),(1579,35737819299865),(1580,1468220762757849127),(1581,144296838723706290810476723457673614475268),(1582,468430992672694351),(1583,8560118005452541853745),(1584,16711688373),(1585,74356059178275094828277929),(1586,140202431144134),(1587,10773389459995748507652),(1588,436900846270357521),(1589,563017030878896181),(1590,108313439436965),(1591,113261375840399),(1592,122607224676495),(1593,1035950524204638342),(1594,77078356124919273377595554),(1595,122601385640006),(1596,9408893446911222489250),(1597,563017030409232444),(1598,1044961021591658672),(1599,572010484829003801),(1600,68915560935102388437680260),(1601,1044961022799421613),(1602,53332153073696),(1603,1062977070912282788),(1604,135254360244374),(1605,815243901531111464),(1606,50033618206745),(1607,1035923583082487959),(1608,1837524728295251974),(1609,2576128491667288936085707345477676),(1610,1035925232349929606),(1611,569509848836932696514374058118),(1612,129757943177392),(1613,53332421566496),(1614,15101313184),(1615,35735805804552),(1616,562985691710398496),(1617,9224480049372071608498),(1618,53331682893849),(1619,7268863942938726662278),(1620,238708374383042582),(1621,436878302859436054),(1622,436884899660742676),(1623,140202632265903),(1624,6510272541),(1625,47833118089224),(1626,292768064666312729),(1627,69827377520690),(1628,1139548160517480621),(1629,140204511650014),(1630,562985691240636445),(1631,549493036112338997),(1632,423386197419933718),(1633,3837386668332997222408),(1634,4685936901221664596009),(1635,2576175541549621358745259415650348),(1636,140202833731774),(1637,1031430430090764457),(1638,1071984268623028369),(1639,4686035998007800373303),(1640,2576128490155799620174094440783916),(1641,6510272544),(1642,3837386693623106936873),(1643,1040449725517054102),(1644,544991084745760809),(1645,869294245227577508),(1646,15369650324),(1647,8523251547150365376678),(1648,1071986467646464175),(1649,8818588628804915822788),(1650,945850491023433876),(1651,9408911461862038323398),(1652,35738154885145),(1653,1062977069368484009),(1654,1148545463832068262),(1655,15503909014),(1656,15369142419),(1657,571992890830938160),(1658,140201759989950),(1659,1044962121103302852),(1660,571992890495352854),(1661,571992890495377430),(1662,129757941997617),(1663,1062977069435707568),(1664,129757943029936),(1665,1121523861839069224),(1666,887308094182588581),(1667,727940178971584252433408524294),(1668,1040457421293019305),(1669,119860593524760),(1670,423386197889835030),(1671,423386197889835033),(1672,29139004497942),(1673,68727664451629),(1674,1139540463332106397),(1675,68723033915437),(1676,391858251249369095),(1677,4685909891719199383574),(1678,69825498636313),(1679,1121532109115932726),(1680,69824827367449),(1681,130618134431408136),(1682,16711606453),(1683,53332622835737),(1684,4685909891720273322016),(1685,252559716987521837668862312452),(1686,68723839320093),(1687,1144045712428376238),(1688,9372008966515296960686),(1689,123709957603473),(1690,8486529194685113376822),(1691,53330676531260),(1692,69825498456124),(1693,139653010940110),(1694,15369781412),(1695,117660965437526),(1696,262463237744553761983627837444),(1697,8412679160296561352741),(1698,1071984268623061157),(1699,2028404386586195586886435954900998),(1700,1008926177124515936),(1701,262470492037476332790507159556),(1702,122105418783588137889505312),(1703,53332622712861),(1704,122060220588179),(1705,454892702778335252),(1706,20771398479259925572409333558976823340),(1707,8560118009301034123397),(1708,846777347407683748),(1709,119687567288493311217205314),(1710,5172633493308538258687149508755618),(1711,936857587298771077),(1712,391847256133115929),(1713,69824827506713),(1714,13745371881480),(1715,8671010152272163184745),(1716,15772483809),(1717,71031513174331565391274070),(1718,15772475621),(1719,9408897929619055116391),(1720,129205569724432),(1721,1463728156904374316),(1722,9076870067985376362662),(1723,3800452665381587591193),(1724,69822679662614),(1725,2804215876716876439558),(1726,8670839006689625317385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728058,get4 s2728058 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728058 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c40da833d1131 0xab46be8cc3043a 0x35ac1ff887f0c0e 0x35f60f289a29ad7) (w 0xcd26b5cd6b1009 0x342a6bfc333191e 0x1d410d47778eee 0xcca6c0c1e50c0e)) (q (w 0x323e1758b6d191e 0x2f026c1c7030639 0x35bc4988bc183ca 0x361643f88b11ad6) (w 0x17441ba895f1541 0xdd44af45d184ae 0x2f6c184892d1b0f 0xbac64785d103ae))) (q (q (w 0x8a412b82511b0a 0x24c41ff85c10bbe 0x14345d842519ade 0x163c4ab852d05fe) (w 0x7740f3833101f6 0x219c3cf84ab042e 0x24c43038229055a 0xffc0da8d6b1ade)) (q (w 0x95e128889910fe 0x95e12b89a11251 0x6d412b8c351161 0x181c15682511132) (w 0x872128c87f07fe 0x125415681b50eee 0x21fc303849f0936 0x36046b8425787fe)))) (q (q (q (w 0x226419e8d0b1162 0x21fc1ff825104ae 0x127c24d8495055a 0x186448f425185aa) (w 0x1af4389425784a2 0x359c4d1815c87ff 0x3ec5b68d6d1132 0x7ec221887f0a62)) (q (w 0x1b142fc85f703ba 0x127c24d8495055a 0x24c42bd82571252 0x23ec31e822907fe) (w 0x247c31c863b17d2 0x110c2fd425784a2 0x330429881dd0ba3 0x15ec12b88b1021a))) (q (q (w 0x2fa447d8d691a92 0x126c24f8d0b0c76 0x247c1ff8931092a 0x18f431c822904a2) (w 0x95e1cc88988453 0x1bba24ac72b1921 0x185448f449b8daa 0x290a114c22904a2)) (q (w 0x28fa128c33b0886 0x175224fc31b0d36 0x14b231dc5d71a0a 0x18c10247778222) (w 0x24a60b589e89133 0x27a2413c565104d 0x28ec18b492d82e2 0x5461dc81509343))))) (q (q (q (q (w 0x290e0868b55147d 0x2d5636083c31161 0x6f25f4c2eb0665 0x9ac2e441bd805e) (w 0x5c44024c3584ce 0xddc1c1875c9923 0x35a60c383fa9acf 0x2cda6b5c6071af9)) (q (w 0x275a6b6c2df05c2 0xcea4ebc1e5176e 0x5425dbc3b901f6 0x54611488c7055a) (w 0x8a446382ad08b5 0x111c08b8aaa9adf 0x35c60c583fa9557 0x35be3608d6f1161))) (q (q (w 0x18f46b781510e25 0x2d5438941518c72 0x2d5631c863d0772 0xab41fd817d104d) (w 0x201411488c716aa 0xc220a8c1511212 0x15c44d048278d4a 0x35be0f2831c96ab)) (q (w 0x231c1568c9107f5 0x8a446383cb0452 0x26ba0a8c1511262 0x1d743dd422980ce) (w 0x324635d86ca935f 0xbea6bec6d50de1 0x6b41804d81836a 0x18e430a86869b0b)))) (q (q (q (w 0x29026c4c1510c6e 0x18f631c863d0d82 0x1a1a520cc2d0b61 0x54431b86390c56) (w 0x6d40868256985b 0x1d40c48219025a 0x187c28289150fc2 0x544343868b0c06)) (q (w 0x21fc0f286370c72 0x247c31e88b1185a 0x140c48442579b12 0x18dc31c868b04ae) (w 0x37462d425782a2 0x23ea458c0e50c7b 0x3ec2b8857b0a76 0x1d40c4812d0b62))) (q (q (w 0x119c282887f0fc2 0x1a2c27486870c56 0x24240a886370c72 0x95e46382571262) (w 0x95a233cb3b0ead 0x18dc31c868b0a06 0x323a12bc80502a2 0x319c2e347e1867a)) (q (w 0xb7c17d487f8b96 0x15fc32f8704918f 0x24560188bf691f7 0x16ca48fc7270f51) (w 0x111c0ce49318316 0x24c44844bf783ce 0x18e434584e90a06 0x201412b81510c6e)))))) (q (q (q (q (q (w 0x95e0ee833282a3 0x18de3ab81e31431 0x18e6080810b0e55 0x127a402c18b1941) (w 0x2426086804f009a 0xefe1e483bf0eb5 0x30b623584650bb9 0x1a2a633c1dd0639)) (q (w 0x1a442f44d898a0e 0x4544ab88dc9b17 0x7ac5554d8d8afa 0xa3414a85e89557) (w 0x277410682fa9b1f 0x13a4238420d87ee 0x1bc085812a9b23 0x13c02a821a9b27))) (q (q (w 0x41c094421b8896 0x1a726cbc1711b2b 0x133433247598eb2 0x13346214d99833a) (w 0x14bc265821a9b37 0x367602a82188437 0x2c5a6cfc6d90de1 0x179418e4b1783ca)) (q (w 0x1b1436089249b43 0xe141804da3866e 0x1ca41744da5836a 0xe0c0dc830085d3) (w 0x36a61c58ab49b4f 0x18546d5c50308dd 0x36be30a846e9b5b 0x17ea6d8c61f0d1d)))) (q (q (q (w 0xdec6cf4c15982a 0x2d765ae87569b3f 0x1fc440485ab1015 0x24dc57b88b48b57) (w 0x36d610185fc9b67 0xf6c1ef81a704b5 0x36de0a88335066e 0x1a72600c0271801)) (q (w 0x33b26dcc6350c66 0x126c4954dbb8c2a 0x1b745b74dbd8c5e 0x2dbe30f846e8dbb) (w 0x6d416e81af1299 0x199c2de8ce6929b 0x1b0419d4dbf8c1a 0x31d41f0883c9b83))) (q (q (w 0x370e0a886c114a6 0x5441f0883d1369 0x17726e3cdc11b8b 0x231a6e4c64d0c3e) (w 0xf1c3ab48c786fe 0x1bec2ed4dcb877a 0x373e1e087569b9b 0xc5c1b1c3630d39)) (q (w 0x374634a86ee862f 0x2dfa6e9cdbb1001 0x13c6ce4dd585be 0x14402582189b3b) (w 0x2ce26cecd9d0a5e 0xcca6ebc6c107c2 0xc026ecc1a9034e 0x3126edc1af071e))))) (q (q (q (q (w 0x199c1ff40c58222 0x16f43338d749bbb 0xf8438a4d758d7a 0x7942f74ddf8d82) (w 0x22bc419892e8bdf 0x17526f0c15110b6 0x4445a44de38c1a 0x2d260f2844a8223)) (q (w 0xf726f1c5bd1bc5 0x54412d43dd82a2 0x26e0a8809a84b7 0x1f524e1c1511385) (w 0x54450e47d582a2 0xe860a883a0943b 0xe7251ac1511469 0x544507439d82a2))) (q (q (w 0x2ace0a88ab2941f 0x26d2406c1511019 0x54457f49b582a2 0x27c60a889f095ff) (w 0x2c62161c1510585 0x54400b4b1982a2 0x2a2e0a88a8a802f 0x8200ec1510039)) (q (w 0x544476402182a2 0x20ce0a8883291db 0x2e4256ac15115a9 0x5445654b9182a2) (w 0x312e0a88c4a9597 0x306233ec1510cf9 0x5445584c1982a2 0x30760a88c1c9563)))) (q (q (q (w 0x2b0a63cc15118f1 0x5443b24ac382a2 0x213e0a8884e8ecb 0x285263ac15118e9) (w 0x5444314a1582a2 0x35760a88d5c90c7 0x2dd2515c1511455 0xb8c18b415182a2)) (q (w 0x2dd65c1892a862f 0x2e226f2c33d0fe5 0x2b046bf46d98db2 0x2b0617586c107c2) (w 0x1d6a5c4c0171081 0x1c9c3b74de78782 0x5c01087be8edf 0x37ae01087b09bd3))) (q (q (w 0x13f42788a15002e 0x13f42788b6a942b 0x8400e87c09bdb 0x19bc51a4def802e) (w 0x37ce0ca8d329be3 0xf726f8cdf10825 0x37d620c841b074a 0xb2451a83dd0829)) (q (w 0xf726facdf5057e 0x745c44df78ca2 0x19442eb4df98042 0x37f616a84109bf7) (w 0xea418882d50fa9 0x37fe60e89808fab 0x380600b80210f49 0x37fe1d48c1b1bfd))))))) (q (q (q (q (q (q (w 0xa4c57f82d5165d 0x2cbe1c386f68527 0x37aa701c69505f5 0x1d6a6f5c017003a) (w 0x2042702c3770706 0x380c3794e07871a 0x6a40d2830c9c13 0x383632e87169c17)) (q (w 0x8ea707c62b1931 0xcda708c2d70c56 0x4b2709c1a7150e 0xb2c12d4e1580d6) (w 0x18ac11b8e178582 0x386e0838d109c33 0x41c70ec1670251 0x35660e48d589c3f))) (q (q (w 0x3642710c5ab0fe9 0x364609785b100d2 0x2ce452984e10b41 0x3896337868a9c47) (w 0x5c010801d0045 0x37165068dc49c4f 0x1a32714c6d70a95 0x38b62818e2b8c56)) (q (w 0x38be1c181b905f5 0x185c33382cb0d0d 0x380600e8e009c63 0x96a6f4c01d1bd1) (w 0xbac4b44e3387b6 0x38d614681ee92d3 0x337a71bcb3f0222 0x338c7164e3983f6)))) (q (q (q (w 0x219271dc2d50c56 0x272a71ec1a517b6 0xf7c7194e3f80fa 0x27c414d82329c67) (w 0x390e13482fa9c83 0x39166ab81db0469 0x2472723cc19082d 0x18c40ee81fb0bd2)) (q (w 0x9c44da4e498c66 0x392e36083330466 0xbac4c78db715c5 0xa54135876e9c9b) (w 0x393e6318a348edf 0x2c42183c3071c81 0x393a720c3330772 0x2147084e4f85d6))) (q (q (w 0x394633585f89c23 0x1c5a729c10d0251 0x1a2a6f8c2d51be2 0x1bec1608e558ce2) (w 0x18842eb4e5793e2 0x63c2084e598c9a 0x39763d6864a9cb7 0x96a72fc6950e0d)) (q (w 0xc2c18882ed0382 0x398e0268d2a9cc3 0x399632784350bb9 0x399e2ca859b11b1) (w 0xe741d5866f1439 0x11e426b845e9cd3 0x19742fd4e6b88ea 0x39be35085d89cdb))))) (q (q (q (q (w 0x10a2738c18d09d9 0x18444514aa7954e 0x247e48f86489147 0x8d2739c4ff0d1d) (w 0x352a73ac1a5034e 0x35026a5c447088a 0x110c7364e7783d6 0xbfc1c181be9cdb)) (q (w 0xeec6f34e7985fa 0x3946728825a9bcf 0x282273dc0290601 0x38cc2094a098772) (w 0x39f61a182d50caa 0x253273fc1a51cb1 0x6d42e4494d8366 0x2ce2741c5bb1d03))) (q (q (w 0x2ce636f871309c2 0xec2742c1891441 0x141434743b18312 0xccc50d8d7e9d0f) (w 0x35fe6ed88ba9437 0xd2e1a58345110d 0x17ea744c6230d95 0x19541ee4e8b8cd2)) (q (w 0x293e52788889d1b 0x1a1a747c6690d19 0x31e43338b1b1d1a 0x10f40e885d89d23) (w 0x3a4e03185fc887b 0x1a1c370866910c5 0x34141d682cf159a 0x19342eb85d5086a)))) (q (q (q (w 0x1fbc30587ff0b7a 0x34044314d058c06 0x17543708c19086a 0x182c4814d018bae) (w 0x19644284e9590ee 0x6940d588310c16 0x1a9c68046598c06 0x34063268acd029e)) (q (w 0x2bb257acaf51235 0x19d42fc4aed8cea 0x3a6630587fe9d2f 0x3a6e449860b10d5) (w 0x2bb2748c6151d21 0x2bb657f83ad07ba 0x340274ec0751a45 0x2bac6474d018c3e))) (q (q (w 0xcf417586c107c2 0x216642c8e3295d7 0x2e02647cd011205 0x7cc7224b8182ca) (w 0x53c60c4e458686 0x3a2e2278e8a9d3f 0x3a5a718c6551c61 0x28ae35e825b1456)) (q (w 0x2daa747c4f31d1d 0x1a1a74bc6670cd2 0x258a750c65504e2 0xa6434349638cd2) (w 0x2f2e3038bca9d47 0xfe2751c2a31d45 0x9dc2eb4ea5878a 0x1a7c3508acd0c76)))))) (q (q (q (q (q (w 0x39b2753c61d0c9a 0x2e6c12d4e6d83ba 0x321a754c6a70dc6 0x1ca47024c878c1a) (w 0x3ab6037812c9d57 0xbea757c67514d5 0xfc25d41af835e 0x12ee19f8968807f)) (q (w 0x3a2a4b4c61f1cc9 0x181c66a4e658c2a 0x1f561a487d499ab 0x39fa6ffc3491bfd) (w 0x1b145cd4e7f8356 0x258e30a89629737 0x32325d7c265175d 0x18246614c8d8a16))) (q (q (w 0x35763608d5c9987 0x125260fc6c3183d 0xb9406244958842 0x384e0d48e12818b) (w 0x37d2727c3491c9d 0xd0c1494df58692 0x398660d8e608527 0x37c21cbc421072d)) (q (w 0xcf45604df18692 0x10862108d4a9583 0xc1a518c1e91461 0x1c71b43038606) (w 0x352e3038e82860f 0x312511cbe11445 0xebc73440c58a1a 0x13cc338868c9c6f)))) (q (q (q (w 0x39660e48e589cd3 0x1b32745c3470fe5 0x25da758c6bb068a 0x13c400b49778c3e) (w 0x12f44c244fd89fa 0x3ad60be81289d67 0x1fa275bc1b305fd 0x11ca75cc1850316)) (q (w 0x20ea75dc12d00d2 0x845c44ebd8cba 0x23b62cd859511da 0x27c470b81f30475) (w 0x39821d1cba90746 0x181443d4b8993e2 0x1fba75fc83710f2 0x18244924e999d32))) (q (q (w 0x3a8437e4ec1910a 0x2c6c33389b50caa 0x9dc31d4ea18dbe 0x26d213bc5bd190e) (w 0x68a718cb1b1c62 0x2492718ce310356 0x2252761c91b0c0a 0x2412762c8930c0a)) (q (w 0xee4385498d931a 0x17ec357865d0676 0x14b422180fb0bfa 0x3b1e2bd86c513fa) (w 0x3b263ff86051001 0x3b2e428860510a9 0x6ac434866715ad 0x5c2164ad7834e))))) (q (q (q (q (w 0x28aa766c01d0042 0x337c767c6af05e2 0x2eba768c1fb136a 0xb8417f4ed386ee) (w 0x288e5f88a229dab 0x369c18081bb0005 0x7c602681f09daf 0x25e62de860f12f1)) (q (w 0x3b662ae85691c01 0x202a76dc3e11671 0x3b762b8857b1bae 0x3652559c18f1565) (w 0x158c4854edf82e6 0x3b8e2b6880e9dc3 0xcda772c37716fd 0x16c2773c1a9034e))) (q (q (w 0x133424a4d299a52 0x3bae5ef880a9dd3 0x3bb636f8a451975 0x3baa777c56d0fd1) (w 0x3bae3fa81791dda 0x3bac76ecedd0b59 0x3bc60b687e89dd7 0x15a46854ef38ada)) (q (w 0x3bde76d8ef58aba 0x3b7c3f98ef31dd5 0x3bae30588449dbf 0x255c29784cb0929) (w 0x2762779c69b05c2 0x240c77cc5bd0c1e 0x3bcc17f81ad036a 0x364c2ef812b00e6)))) (q (q (q (w 0x3b7c43b8891020e 0x3bce02784949b27 0x364a77dc1651b29 0x158c3fe4d938ac6) (w 0x364e6c98edf1dfb 0x8d46ab827b03b5 0x15742b488d89dbf 0x3c0614d825a9dff)) (q (w 0x39f616a8e7d0d1d 0x3c0e2ae85691c4d 0x3c1e7328f058ada 0x227a784c1fb070a) (w 0xfe2785c89118fe 0x3c1c0be8eb5176e 0x3c2c78482fd05b6 0x2ede71881fb0d8a))) (q (q (w 0x15ec2b6894b0b59 0x38c45db88bf119a 0x17ec4a78250976f 0x250c38283b90cba) (w 0x1b142bd8ec70d26 0x253e5db8d9284a3 0x2396216842911c9 0x1d6a4a7c563129d)) (q (w 0x152a5dbc3790712 0x3b1e2c2850b0db6 0x3c1e1be838f0eb5 0x3c2618081b90005) (w 0xd0c7098efb0525 0x364c29286c5129e 0x384e01585ca929f 0x4a40bf856d1029)))))))) (q (q (q (q (q (q (q (w 0x253c2b188a9020e 0x3bee718880a929f 0x3c2e0fd861704a1 0x3bea786c2df05f9) (w 0x158c3fe87f31e16 0x337a4a7c94f1b26 0x19741dc86010d5e 0x14c419689430886)) (q (w 0x290a6c9c6c50a5a 0x4344a9865d0ba2 0x34aa2e8c10d18ce 0x36e43a949538a1a) (w 0x7bc695874b0a1a 0xa4484826706b6 0xc6c54b89cf051a 0x1416e89931ac2))) (q (q (w 0xcb20f7c10d0626 0x284c66082679cda 0x36e6077884098cf 0x3652736cb97129d) (w 0x204c2b1889102fe 0x177c10581ef0ada 0x2f0c0f74efb929e 0x2f0e08682dd1326)) (q (w 0x2e5c44f8aed1515 0x1d43e68d971112 0x5945e1886b106a 0x3bec1aa8a970252) (w 0x43418985df0d92 0x43467d4a8b929e 0x14b41ea895295db 0xc4c0028d0f1982)))) (q (q (q (w 0x97c1fe4953821a 0x319a5e1c3830602 0x4a2633c57b021a 0x4342b1890b02e6) (w 0x2a2e30c894f1516 0x1fd277dcef90ffd 0x2a2c3f8894f10ba 0x2f5459c8ef4929f)) (q (w 0x39b44058f0f8d7a 0x253e54587f1129e 0x207a545c0550a61 0x38c2b18e6d8ada) (w 0x84213494f929e 0x110421f84a1003a 0x11060c583f8887f 0x3ab24a7c23f129d))) (q (q (w 0x3c4642f8ead8216 0x346a789c56d1025 0x18542e84d1b821a 0x330454589529e2b) (w 0x24246954953821a 0x14bc2bc8ef29517 0x124c2d04ef38a5a 0x15a46fc4f17891e)) (q (w 0x158c11f88909e33 0x157478c4f1b929e 0x3c76285852c9e33 0x3c6c77e4f1f8b0a) (w 0x1c7439d80e89dfb 0x6d477d4f218fee 0x14343bb4efb835a 0x15a47478d0a8eef))))) (q (q (q (q (w 0x341410b82ad0aba 0x1fc43f78efb0c2a 0x3bee0bc85ac9a0b 0x9440ee8d050fea) (w 0x3c6c4038f0b0c2a 0x26ac3f94d058af6 0x1fc44058efd1a0a 0x77c4ee49ab9e36)) (q (w 0x18644d54d0587aa 0x3bde35e8ef69357 0x3bdc3fa81791dd9 0x3c6c2b187fd1356) (w 0x3c3c46e87f49ddb 0x1fc477687f305ba 0x14aa46ec9ab1e36 0x250e4a1870b157a))) (q (q (w 0x12be25784db0039 0x2dc208bc11716d1 0x39c39449ab8eba 0x360255ecf0701be) (w 0xf8433e4b6985ba 0x2dc63608eda8cfb 0x10e430f873d19b9 0x75c187473d8c9a)) (q (w 0x3bb607389de9db7 0x3bde18082e11761 0x32aa77ec0e31ca5 0xbe40944f0b820e) (w 0x2614410863f0f3e 0x3c3e36f8375159a 0x1884781866d0d0d 0x6e462d4f1b8c9a)))) (q (q (q (w 0xbec6c783cd1e47 0x208430285bb1a1e 0x4a407280dd1e36 0x20942be81731e1e) (w 0x15b400282dd1e16 0x3c3e16a8313020e 0x204278dce1b1045 0x15b478d8f0b1e1e)) (q (w 0xb740f287989e1f 0x3c3e2b68f0f1e36 0xf743368cf51c55 0x26142ae86551a16) (w 0x342a715c2d50ad2 0x19bc2ae86fb06be 0x38ac1d68aff07ba 0x1fba715c56905aa))) (q (q (w 0x15f408a8e2b140e 0x3b2a715cf0f1002 0x203a32cc6591cfe 0x15b471587ed1c36) (w 0x3c3e16e89f89c57 0x3a364c28e8d0825 0x386c78dc56d102d 0x13cc3454f258fea)) (q (w 0x38ae7158f249e4f 0x1b043f980e31029 0x3ca61ba815105fa 0x371a795ce1b1029) (w 0x6a40d38839150e 0x41c3f94a87849a 0x19bc7948c7512ae 0x371e1d68aff07ba)))))) (q (q (q (q (q (w 0x388c3608f2b0fe5 0x26142ae865507ba 0x15f42b685251b8e 0x2a1e2928a870b4e) (w 0x157437d835f0b41 0x38ac543435f8e2e 0x185456b4a879e4a 0x2c6c1dc895a9b8f)) (q (w 0x183413b4e2b950e 0x41c65442778c9a 0x1a8c35883329e4b 0x281e08a8a069e53) (w 0x3a32795c17f1ca5 0x371c7484e8d85aa 0x4347874f2d8dfe 0x19546ff8eda9e5f))) (q (q (w 0x6a400a8835130a 0xc3c0d6879e9db7 0x1a9444388ad1156 0xf74337835e9e63) (w 0xe7c41a8c1904b6 0x148a799c3a9075a 0x4a405a80d9007e 0x105c34681990462)) (q (w 0x21ac16a8e8d1c42 0x33d438b84e3140e 0x37e408a816d0cda 0x15a42b686ed1026) (w 0x19541ee8e230d46 0x169c799855d130a 0x5cc526403f8a4a 0x41c3cf81ad061e)))) (q (q (q (w 0x8c450388788463 0x1a9401f8dff1c42 0x2b3437683dd1c46 0x195431f855d0dbe) (w 0x14942d38f33130a 0x37fc5038c8a807f 0xfc00d88351db6 0x14942d38f33159a)) (q (w 0x2e8c24a403f8dbe 0x292409485310eee 0x130c43d8ebf1002 0x24446f78dff02da) (w 0xfc44a88230e32 0x2b3479685690ada 0x261431f855d0dbe 0xc4c29285a71e66))) (q (q (w 0x36546f2403f8afa 0x37fc5f980d902da 0x1b044438f31102a 0x18fc36f8acd1e5a) (w 0x20e41ee4231930a 0xfc1188e2307c2 0x3ccc4c2855d0caa 0xfe2b685a70a4a)) (q (w 0x8c616a83490825 0x8c440583b91a1d 0x1c661d48a07110a 0x15742b48e6516d5) (w 0x1c644928cc103ba 0xd7a38cc89f022a 0x21bc160866f0a4a 0xd7e41e89f1140e))))) (q (q (q (q (w 0xd7c5d1c3b91a19 0x222408a857d0b4e 0x230c5d18b1a86bf 0x4542be835f1d1b) (w 0x364094898286bf 0x1e7c0d6830f104e 0x2e8c52948278d4a 0x18fc08a8a07104e)) (q (w 0x1b7c56688c1130a 0x22242ae8b670cda 0x4541af8e8d0ad2 0x15b440b816d0afa) (w 0x209e0868e8486bf 0x260e1a481c10611 0xfb6125824f07d9 0x5461d683dd02a1))) (q (q (w 0x6ac25085150d65 0xbc456d4e8d8352 0x1954138868a95b7 0x388e2ae8e229db7) (w 0x354a76dc4d91db5 0x1aec68f4f3181c6 0x3cce0dc8d409a3f 0x3c9a79ac0e31959)) (q (w 0x15742b48d490ce2 0x21341cf8aff1832 0x17044268c8f0c9a 0x3c9e270868a991f) (w 0xe7c57f8c191ca9 0x1b044da8e22873f 0x3b6c4f54e23909a 0x3b6e33686c118ea)))) (q (q (q (w 0x1ff279bc5951975 0x19b438b85711aee 0x2bac4828d491152 0x213460e8f2d0aba) (w 0x2412575c56910ee 0x13cc3428615162e 0x22a42ae86fb1a92 0x21344f8866f18ea)) (q (w 0x343a58bc4b70ad2 0x27ac79cc3b90ae2 0x1ff41ab8bf314a6 0x35243368c751152) (w 0x2bac45f8b170aba 0x21dc4268569096e 0x2c5e06c8d9495d7 0x3cf65e98f3b82ce))) (q (q (w 0xadc34584fb0fb1 0x5945264f3f855a 0x3d0e06c8d969e83 0x4a27a2cb971151) (w 0x2e060868d611702 0x21347118edb0949 0x38c72988a89c47 0x5f429288911c46)) (q (w 0x97c3ad4f47917e 0xfd434c82e31642 0x2edc1e18c57191a 0x5f448388d30506) (w 0x136465d4b218986 0x8943cf868d120a 0x18fc18781ad045a 0x2e245c8898505da))))))) (q (q (q (q (q (q (w 0x242442f8b2113e2 0x234c09480d9025a 0x22a4086817d0dbe 0x19b442684b718ea) (w 0x15742b48d48845b 0xea41a483089643 0x29625c8c1a50352 0xee47064c5783ca)) (q (w 0x31d60868a431512 0x1a2a706c0c701f1 0x12842154f498cee 0x12161a184849e97) (w 0x14c27a6c10d0259 0x31d60868c750ae2 0x26141ba8ef71b01 0x33542e484ab0c7e))) (q (q (w 0x3d3e2dd81b517ee 0x30da575caeb1121 0x15b44164c378772 0x256c1e98abd1ea3) (w 0x3d4e3ca80a5172e 0x1c627aac2911335 0x16aa38cc52516ca 0x16ae37688cd047e)) (q (w 0x3bc27abc23f0fdd 0x3532778c5ad047e 0xabc1fd4d4d976e 0x35366a683c11eb3) (w 0xfa7adcd210ff9 0x22147aece91150e 0x3d7e5ef886f1062 0x3d7e7af81730fdd)))) (q (q (q (w 0x6d43058e2b1ea5 0xb746c0811710ae 0x199c6e288a09ea7 0x2a1c30a8f2d1636) (w 0x202a6e2c5a909d2 0x15f46e285ad02e6 0xfc4444dc59ea6 0x3d7c6e28f2d8b56)) (q (w 0xbdc01f835e9b8b 0x26d459c88a486bf 0xd7c45086c11066 0x16ac25b803f107a) (w 0x12de2928dc505ee 0x16ae2bd856d1de1 0x20ce3f6817f101d 0x246a25bc5ab096d))) (q (q (w 0x16ae46088511eba 0x16ac5ef81730ffd 0xf5c08a89c48b57 0x12de25b85aa90a3) (w 0x3a445758f4f1209 0x240c43b884d0d92 0x386c3fe45ab9d2a 0x229625b856d103e)) (q (w 0x207c3fe8f3d1e89 0x243c45288910ada 0x12de25b88bf0b56 0x12dc2d5c17919a5) (w 0x271611f880a914b 0x2c8442e8e231151 0x2294364852515d6 0x3d6c25b485d896e))))) (q (q (q (q (w 0x12de452885d121e 0x3d6242ec6151d1d 0x5ac40f48a58792 0x37162198d4895d7) (w 0x19344c28277150d 0x9dc0b6882c84ef 0x5b67968cd30ada 0x20f45b38edb1141)) (q (w 0xbdc01f835f130a 0x8540e7825a807f 0x22dc0a78e9f17b6 0x233443487190752) (w 0x5b432682f7007e 0x1fd201fc55d0ad2 0x5fc3fc414f9296 0x3c0c00e80170042))) (q (q (w 0x15a42ae856d073e 0x1f220b6c56d1066 0x5400d880f0306 0x1a2c16c8e9f003e) (w 0x2b3436987050cba 0x15b42bd864d02da 0x16a4274856d029e 0x12dc01f857b0b5a)) (q (w 0x323c25b403f8b56 0xdd449d416d807e 0x207c4268edb1152 0x19344c2856d1642) (w 0xfc0b688bf096e 0xb1e163825a84ef 0xab479f84db1b61 0x22440b5881f163a)))) (q (q (q (w 0x207c45f88770c9a 0x19c479f892886bf 0x2c8440f835f13e2 0x213425b864d0ada) (w 0x243c0b688bf10ee 0x29da1afc03f04ee 0x243c1af8acd0da6 0xfc0b688bf04ee)) (q (w 0x7c410b403f896e 0x60c3e1416d843a 0x10b46e642778fd2 0x7400b843f0042) (w 0x20d21afc5690aba 0x79434044b79836 0x203e2d3803e8e33 0x6d46c08ef710e5))) (q (q (w 0x18e603986389067 0x297a494c0731679 0x2f844974a7780e6 0x16b473885a8950f) (w 0x2cf62bd8d28963b 0xff260dcd210ffd 0x1a22647c3890566 0xa543314d298cba)) (q (w 0x375417d46638e0a 0x2ede1578bb685f7 0x14a622185291d75 0x24726d8c3d90e15) (w 0xff26e6c92f1636 0x2b341ba85b319fa 0x1d4a67ec64d0dbe 0x3743954dd58776)))))) (q (q (q (q (q (w 0x1f5444b4e2381ca 0x305c6ad4e71918a 0x1c8439880770b5a 0x1de01380db1432) (w 0x1dc78d87d51e25 0x4b406c89091ce2 0xc4c002820b0252 0x38ac7108173021a)) (q (w 0x363437f880f0dda 0x1cc62bd885080ef 0x16b23eac0771016 0x1dc2928d5b96ca) (w 0x1fd203bc7d502e6 0x1f5603b87f31dba 0x1fd43ea81651585 0x1fb4407820b12f6))) (q (q (w 0x11ca03bc0770fe6 0x1da3eac6250872 0x6ec70940778b56 0x2164118480f94be) (w 0xcc2e348598752 0x1de11f80768b8f 0x4b2709c8dd1001 0x13644f54a8b9516)) (q (w 0xd7c3508e570cda 0x72472c8e7f159a 0x3ce465d435f8dbe 0x2302710c6df1636) (w 0x1fd2715c8c30c0a 0x3aa45d54e57847e 0x17ec11d83a30606 0x23940328059151e)))) (q (q (q (w 0x337c25d8e310d8a 0xc0e0fd833f05d6 0x2e2417a84650a45 0xc0c28b80f10746) (w 0xbd64d4833f0d8a 0x1d0c38e88df0e4d 0xb7c170810b037e 0x4a45e18301050e)) (q (w 0x38c1fe83f905fa 0x39ec0974303870a 0xe1407183030747 0x23962b1803e8607) (w 0x2a3e23c805d08dd 0x2e262b180770ff9 0x37fc4548b97121d 0x22a25d5c84d10b2))) (q (q (w 0x1a3c37d8b811cfa 0x2244071862b09e6 0x15b4590881f1756 0x239442688bf05aa) (w 0x158c5c0c0771712 0x396607b87f89757 0x2c8440f822d1e8d 0x240c1f7890f0ada)) (q (w 0x13fc00b422d80ee 0x34841164e7189e6 0x23945d58b890ac6 0x2eac2b1898c9757) (w 0x14345704bab80ee 0xc0e0be830295c3 0xb546758cff1641 0x1dc45f86210c9a))))) (q (q (q (q (w 0x17041818e6c99d7 0xc0e03b820b19d6 0x224267fcd21121d 0x33fc03b830306be) (w 0x11e2181c07719d6 0x158c181435f8456 0xc0e4728bab1712 0x4b2472c93b1159)) (q (w 0x2eae0838b8982ce 0x217a525c3db1495 0x5f475a8d4d1492 0x2e0411687fc99d7) (w 0x2e047ad8077007e 0x3884487403f80ee 0x8b41e285d0845b 0x2e041f782f51152))) (q (q (w 0x180c74a87fd11ba 0xc0c03b884d007e 0x2e4441e403f8ac6 0xcfc3628be880ef) (w 0x2fc790422d83f6 0xfc4bc830285eb 0x247460488f8807f 0x182c43e88af125e)) (q (w 0x2e062cc853892f3 0x2e6c2fb8a0b04b5 0xffc35386e50dce 0xffe1f0866718f2) (w 0x28a2505cdcd16e9 0x24ac6358897039e 0x18346ba8cfd0642 0x216c4da86350c5e)))) (q (q (q (w 0xee40bc83f906ea 0x32ec3538bea8643 0x2e464978599123a 0x31e44178a350825) (w 0x247442d83e1067a 0xc42417c8af125e 0x7ec0e3833f1c96 0xe644014be985d6)) (q (w 0x2e444838a0b0642 0x2bdc25d88c510fa 0x12ee47c892f123a 0x282c1908e811225) (w 0x18bc4628b91120e 0x23e4497891d0c66 0x244c0da87948643 0xc841ff860d1417))) (q (q (w 0x24bc48e86c710b6 0x17ea190c8af11f2 0x24ba387cc1f0e1e 0x3dc57346138c26) (w 0xbac08c811b0f46 0x2ed62cc8bb495cf 0x24bc48e81371225 0x185c1ff413791f2)) (q (w 0x23e449786c710b6 0x24aa5f5c91d115e 0x2fac4628c6b1c62 0x18d4317832110fa) (w 0xc8648e88af125e 0x24743098979124d 0x2fa443e4613826e 0x36448380690732))))))))) (q (q (q (q (q (q (q (q (w 0x5c40948b91025a 0x46408d88030f46 0x20bc25d88c501f6 0x17043098321112e) (w 0x23e4457885b026e 0x179a09bc91d125e 0x31ac46243218c12 0x355c16589b48977)) (q (w 0x84c301833310fa 0x4b42f885e703ba 0x84e319863110b6 0x5c407d8715064e) (w 0x14e42218a9f118a 0x354436380990f46 0x84a193caf30b32 0x1dea109c6ab02e2))) (q (q (w 0x17d416480830c56 0xf845638717109e 0x17c410988c48be3 0x3ec42d83270d56) (w 0x2643d185390886 0x2bcc2cc8d510d8e 0x2312109c8af0a26 0xc9e497885b0cfa)) (q (w 0x67a2f8c60319f9 0x18c4175833703ba 0x392422189b88beb 0x1e7c0da887d12de) (w 0x18bc30285f5112e 0x26e22fac6c70c62 0x179c2f4844303ba 0x2dd4193818b0be2)))) (q (q (q (w 0x18cc31885f51226 0x2dd2193c92f0d8e 0x17c668888250ada 0x3ec2f88ae7112d) (w 0xe64592887c8be3 0x46408d87a305d6 0x13c5d845f591f2 0x374096873712de)) (q (w 0x18142fa88970252 0x3ec0b985f11226 0x12041098907064e 0x24bc47c88af0c62) (w 0x26744934213826e 0x282a109c8f90426 0x225c58a86030c46 0xc9e1a3834110fa))) (q (q (w 0x1c8428880e50ecd 0x18d474283b1017e 0x237c319848b048e 0x375c6f08358848f) (w 0x91c27685b10ae2 0x1d443ce81ed0416 0x11243c2878b0f0e 0x121c2f385e900aa)) (q (w 0x18cc3188481048a 0x23e4497832716ea 0x200c1098137115e 0xd0c67e88c483db) (w 0x1824302887d1226 0x249c5ba81ed0c06 0x22bc47c892f064e 0x5cc4018213026e))))) (q (q (q (q (w 0x110c5c041ed9006 0x21f435486090bce 0xd141a18a9f124e 0x91636386330c62) (w 0xcfc493832110f9 0x91e31986310682 0xc9e4578bb5120d 0x110c1238c6b112d)) (q (w 0x91446286350c5e 0x91e2898538848b 0x22bc2cc86c7048a 0x9145a7892a848b) (w 0x241c2cc83270646 0x22bc401821303da 0x4de09b892f11f2 0x17a20f6c4bb112d))) (q (q (w 0x84e31986310c12 0x57e0ad815f0251 0x9162b18dbd026d 0xc9e0b883cb1941) (w 0x241c37f8583150d 0x1b4209bc137048a 0x19dc6a24245868a 0x122e125848f09fe)) (q (w 0x31aa25dc1df0c6d 0x234448c45118c7e 0x1a5c29545f1921a 0x812295cc5d098e) (w 0x17d62fc85f700ce 0x1aca309c3431365 0x1f4231bc1a90356 0x49a33ec17102de)))) (q (q (q (w 0x16546ef473781f6 0x1d9e01f88488ea3 0x21623e8c44d0a71 0x272a417c6ed1c7a) (w 0x26cc57f484f80d2 0x1c1a42cc3430802 0x137c345485b9b16 0x1f462cb87d092f3)) (q (w 0x31046a88c2f0855 0x1b1c278844d0fa2 0x34443e2499d8b2e 0x35924dcc12902de) (w 0x1d946d64a0b80ea 0x8400b8def084e 0x182c47a4a87803a 0x2e0254fc87511fa))) (q (q (w 0x15343b24ae78d7e 0x339a429c85314e6 0x109a339c67308b2 0x4a2579c11b0232) (w 0x2962013c12d004e 0x1d5a52cc1eb088e 0x2e25a7c241178e 0xe440d74b75832a)) (q (w 0x2e063588a9c835f 0x4b4026804f0bd9 0x46406b41a18342 0xfea5c8c51b05e6) (w 0x1346a04bb59772 0xc74013812d05c6 0x2ed65a58bb50632 0x2fa635286b10a71)))))) (q (q (q (q (q (w 0x2fae214842b0a71 0x3082604c6170d1d 0x34e2620c0d91e56 0xbc460c4cfd870a) (w 0x1a5428885dc99ff 0xe1c18082fd035a 0xd2451a8e608a23 0x35961cc88749a83)) (q (w 0x114c0d381ab0bf9 0x37e26bac8490d86 0x223a6dec59f0b3a 0x18743b94dcd807e) (w 0x1dce16a8e748c3b 0x375e22487870ead 0x6c45e58265042d 0x38861e287069bc3))) (q (q (w 0x257a31bc5130c6d 0x1b7c31b4e31964e 0x38f63728e8c8c6f 0x18da724c6151ae9) (w 0x167c25046378d7e 0x1b7c5664e4b8b3a 0x69432685da959b 0x69469e45db8356)) (q (w 0xea425b4d3d8356 0x30841874e75906a 0x124c71e4e7b906a 0x31642f344938932) (w 0xd3c4ba4c598bd2 0xc3407a83b49c7b 0x6940d4824d096e 0x39ea1dac83504b2)))) (q (q (q (w 0x6a41ba8387071a 0x4ea25bc1a50036 0x1564250413b8772 0xf5c18c4e7b8ac2) (w 0x1340954e7f85ba 0x3a362cb80989d03 0x14ba747c5930131 0x24540974e918d26)) (q (w 0x7e41194915825a 0x18c5634e95867e 0x3aee175833d15ee 0xfd2390c0dd0e41) (w 0x2f262dd8d8f1792 0x140888d61001d 0x363c62841118626 0x27846c04c518b76))) (q (q (w 0x3b761cc880a9b1f 0x3bde2dd86071799 0x3c0e49a898b113d 0x3512789c36b0731) (w 0x3a5e4318e9709e6 0x3c6e23c85050fcd 0x34c2790c06900ea 0x3cae125826f04f6)) (q (w 0x246a672c6a319c9 0x148c66e842f108e 0x1b2c44286a30d6e 0x189c4b881ad060a) (w 0x1ade49a889f1e06 0x3c0e07183930601 0xc6c08689951875 0x22dc49282dd03ca))))) (q (q (q (q (w 0x202c4428eb10c32 0xe146c24995919a 0x202c4168d8581c6 0x3ce61c38e089e5b) (w 0x2654796856d126e 0x1f4a4cac935035a 0x63c27a4f2d8872 0x3cb67968cdc9e7b)) (q (w 0x11e279fc38713ed 0x3cfc45b4f459ce2 0x3d3e06e8d2a9e8f 0x1147a9c0410a45) (w 0x3d1a7aec5131eb3 0x38f446681ad1332 0x265449a856d126e 0x361471e88cc9e8f))) (q (q (w 0x26547a3882d1016 0x96a35bc9350d6e 0x4724cacdb705e2 0x11c406386c700b2) (w 0x2dac6f685410fa2 0x21a42b085590eca 0x30340944d858a26 0x24da606c17f1b22)) (q (w 0x214c41685690726 0x2bec3db80c701de 0xc044c988b70d8e 0x214e06c851310d2) (w 0x20b43db84551819 0x214c44f80f501e2 0x6b44058d85121e 0xdac02080d90872)))) (q (q (q (w 0x2de608c8b7890a7 0x5a6c8ce931855 0x2c26dbc56b0abe 0x3a142d687e702ca) (w 0x144c29c857118e2 0x9bc229803701f6 0xe640ec81d50496 0x1b0c58988850a4a)) (q (w 0x116454941d59016 0x156400b4a938d86 0x158454a8b6a9627 0x144c0ea890f1526) (w 0x211e217884683ab 0x148a638c5211b09 0x144c0d68c71108e 0x75449288851236))) (q (q (w 0x29fa0eac5131eb2 0x3b740ec4847808a 0x7544878f5d18e3 0x31c20eac8850a4a) (w 0x3d7442988850a4a 0x36162898f5298e3 0x2dac3db85970151 0x148c2b0855901e2)) (q (w 0x2a62898d8503b2 0x165c2c9856110c5 0x76407887b7130e 0x31c448780a9008a) (w 0x218a4c3c85303aa 0x261c54e85590a82 0x754638890f0152 0x1eda054c8530a26))))))) (q (q (q (q (q (q (w 0x14f422a86a501ae 0x7562a685530a76 0x261e4928ec315f1 0x31c648d854d11aa) (w 0x261a6c2c65b1c1d 0x17ea6f6c91b035a 0x136427084770442 0x218c6f688d50c36)) (q (w 0x21a42198c710eca 0x886022842f035a 0x1ada431c9871235 0x88605488530442) (w 0x13cc27f854d16d5 0x3b0c22988d508de 0x3640ea49878c06 0x624096812f01f6))) (q (q (w 0x140c27f8b6b121e 0x756289846f09e6 0x26fe12589bf1a89 0x11a44df8c3103b5) (w 0x1f9c3db81d508a6 0xdc042807d1016 0x756315851300d2 0x1edc6188f2b03b5)) (q (w 0x3824783882c937f 0x10c444f855f0efe 0xa444df8025038e 0x17242f6896f0956) (w 0x16ec2ae89370b96 0x115427f892516d6 0x11e4221844d08a6 0x24bc31581d508ea)))) (q (q (q (w 0x261c48d8513035a 0x1adc42980a90442 0x9ac13283fc8153 0x8861dc895883ab) (w 0x214e4d281f90f6d 0xbac4348e4f0666 0x59c427812c930f 0x71c7198987065e)) (q (w 0xcf407d88690382 0x3202197cb47105a 0xbac5488e1f01b2 0xcbc5a3882d067a) (w 0xcca197c0a91202 0x33c43db8063155a 0x7447198e1f01b2 0xbac434832f039e))) (q (q (w 0x24045a3882d067a 0x16f4471432f8152 0x38e406787b6909f 0xd0c6848e3300ca) (w 0x552032c869038a 0x2c2067c0c7019a 0x33c3db805900be 0x9bc13c87e7031e)) (q (w 0x19444281d31416 0x227c07d8e1b105a 0x2c479e8c6e80cb 0x2c6125826f04f2) (w 0x38cc0e983431459 0x2a440b787e70162 0x4a4095816500d2 0x3c0c41680fb10d2))))) (q (q (q (q (w 0x240401f8937113e 0x38cc6fe40b1835a 0x10844a241558686 0x63c48787e7182e) (w 0x24940aa81650326 0x21a40ed81d300ca 0x24dc781882d125e 0x227c64681ad007e)) (q (w 0x16c4262879080cb 0x2d9460b89451432 0x4b448787e700d6 0x24bc0b28193031e) (w 0x1ae4808c8d11de 0x250406785530285 0x194127827900d6 0x24dc781882d01f6))) (q (q (w 0x3640d68901007e 0x227c05880e501ba 0x6b470440659522 0x227c480803f126e) (w 0x1adc197806506ea 0x41c50540658152 0x159411f890e80d7 0x6b444f8f03105a)) (q (w 0x2c6480803f126e 0x364726898f19c9 0xbac08381670252 0x24045a3882d067a) (w 0x28d442940cf8162 0x71c71989b30662 0x2c419e80cf0382 0x2a435b886900ca)))) (q (q (q (w 0x10447a08e6080cb 0x38fc1a4821f03ea 0x22dc0548901021a 0xd244d287b700ca) (w 0x387c41640b1838e 0xb6c18580d901ea 0x2c41dc810d0632 0x19445b80a91202)) (q (w 0x1a5463d40b18692 0x13c3958319091a 0x16342c380e101b6 0x343470f812d1486) (w 0x23bc49783b902ce 0xdd448d810d126e 0x50e2558bb0819f 0xb3449288630f3e))) (q (q (w 0x4b406d80691212 0x246c08681ad0252 0x55635b80a91202 0xd240aa81650831) (w 0xafc1d3882d019e 0x7240588869146a 0x240401f8065116e 0x30c2058c6b70152)) (q (w 0xa3454540cf8a2e 0x3746b0831b02e6 0x20b42b2890f1326 0xb7408688ef0726) (w 0x316c01f89370416 0x374072839106fe 0xc6c4c989f7051a 0x24dc477892f1ac2)))))) (q (q (q (q (q (w 0x6b416e810d007e 0x56c2984155913e 0x2404058815482b7 0x1adc03288b70152) (w 0x3941bf84ba8163 0x264c4fb81af01ba 0x227c0aac2dd0636 0x24dc0d688ef125e)) (q (w 0x87e442810d007e 0x4b454b814b0ded 0x24dc2b2882d1e42 0x11ca0a5c10d007e) (w 0x33c2137c45700f6 0x141413787b71882 0x52c4878e850fce 0x16f421c85d50c7e))) (q (q (w 0x180c7608af503a2 0x9e610f8885021a 0x1992197c439019d 0x1a045dc80730f6a) (w 0x111459f82170432 0x11ce0868c5703ca 0x243a137c50504dd 0x9bc3f3814b1d0a)) (q (w 0x11cc4928de30c7e 0x10e419787b70092 0x6b447781d10c3e 0x243a0a5c901021a) (w 0x9bc3f38e851b5a 0xe5a2c3c4570c2a 0xe5e296852f0996 0x3a5c34b86410a8a)))) (q (q (q (w 0x10bc21985cb0b9e 0x4402481d70b0e 0x246c44281ad125e 0xe5a2c6c6150bbe) (w 0x1a5c3208545022e 0x172c2e78e970d32 0x6b42178c6d0866 0x1eda1cbc6150bbe)) (q (w 0x243a0e6c1cd019e 0xdc78d8e851086 0x16341cb81cd03ae 0xfc49b892f0c2a) (w 0x9e40a5891b021a 0x7364428901043e 0x7344928bf708e5 0x6b4477814b1236))) (q (q (w 0x240413c821f110a 0x10bc2e5891a8297 0x142434b852319ba 0x22dc058814a839b) (w 0x19635b80a900ca 0x2332058c85f1a99 0x2a448080651b1a 0x10e41cb891a8297)) (q (w 0x24bc23989251b5a 0xfc49b81ad11de 0x3674221820b021a 0x52c48781cd0a5e) (w 0x24040d6810d01b2 0x23342e986b70152 0x2a4480810d00ca 0x26941ba86f6839b))))) (q (q (q (q (w 0x378c2c3863f0f6e 0x3b0457a81d10872 0x43401f8937039a 0xc4c03286c906ae) (w 0x2a4480820b043e 0x7245b941cd8d6e 0x27dc378889f0d22 0x170c37b421f835a)) (q (w 0x1bc434885cc84f3 0x5f418380ea872f 0x4484812d152e 0x1d4c3a0874b1c6a) (w 0xf041dd831b1bce 0xe5a075c10d0632 0x3ac1c5864304f2 0x24da13cc6051e7e))) (q (q (w 0x2a4480803f1ba2 0x5cc50b43078d6e 0x89458f890f1812 0x20b407a89610616) (w 0x233449b8375071a 0xc1c674863f113e 0xb6c34d852f0886 0x4344978ec304f2)) (q (w 0x3cfc44f81c91236 0xfc49b8065119a 0x6b435b80a91202 0x1a22112c1cd110a) (w 0x10bc4218ce3044e 0x18ac28185df10c6 0x24bc31f864301d6 0x3cfc44f81c91236)))) (q (q (q (w 0xfc49b8065119a 0x6b435b80a91202 0x52c48781cd110a 0x1e7c1c580ea84f3) (w 0x246c4978279043e 0x233479f889f0392 0x240401f893700ca 0x22140d686b70152)) (q (w 0x36aa075c225039a 0x14bc21784430c56 0x3ac34c869b0b96 0x246c112814b121e) (w 0x221479f889f0392 0x24dc0d6810d039a 0x23340548901007e 0x148a075c6b700ca))) (q (q (w 0x2cb43db814b8a2e 0x140c421846f00fa 0x20b20e6c62b10d2 0xb041fe8c4b071a) (w 0x16c210fc869055a 0x87c34784e916ca 0x18ac0e6890f02e6 0x2334480803f126e)) (q (w 0x172c217889f067e 0xfe20e6c69905b6 0x7ec1dc8e110cfa 0xdd40e68ec3045a) (w 0xcfc0e38f431752 0x233448081ad113e 0x385415d41cd8b82 0x1d4c39487610216)))))))) (q (q (q (q (q (q (q (w 0xff41fc82870eb6 0xc040728171043f 0x7341c382e105be 0x6b4477892f110a) (w 0x2334480803f126e 0x182c1c38832839b 0xa341b08d72844b 0x85c1fb82630862)) (q (w 0x1c9c173871c84f3 0x4ba173c4310ef2 0xb9c039803102e2 0x24046ce88ef125e) (w 0x19446681ad0152 0x24bc13c82af0d36 0x233430586990b96 0x9e60d686b700ca))) (q (q (w 0x2dfc48a877f1709 0x1e0c10d430787e6 0x1de40f0810115c2 0x98c21882e705d2) (w 0xdec1c68307042e 0x172c6ce822504f2 0x190c32081cd0c16 0x24dc0d688ef125e)) (q (w 0x23340548901007e 0x3ac45b86b700ca 0x73631f869b0d32 0x365a10dc17107f5) (w 0xa343ad87290182 0x85c039821b06c2 0x23bc4978d9d043a 0x378a060c69b035a)))) (q (q (q (w 0x8961058ec10872 0x40457085290a5d 0x1d5421c85050c3e 0x1bcc3ab838707e6) (w 0xadc15787e7178e 0xfc49b892f0182 0x19446680a91202 0x89434d869501d6)) (q (w 0x1adc31f81cd1236 0x1a4468890e8183 0xacc0ea821d0316 0x23340d682250182) (w 0x246c31f86b700ca 0x3ce444f40c1839a 0x246c06088850392 0xfc49b81ad039a))) (q (q (w 0x19446680a91202 0xfc49b8dd10d6e 0x30635b80a91202 0x16ac0e6c565121d) (w 0xfc49b838d105a 0x2a44808065119a 0x5c41fe42258d6e 0x89603288cd044a)) (q (w 0x16cc2d684c709d9 0x5c466981cc84f3 0x2a44808065119a 0x3b0c425821e839b) (w 0x82c0e4822d1236 0xfe41dc88ef125e 0x217c5bf422d926e 0x36c116888500de))))) (q (q (q (q (w 0x32cc5fd8d97004e 0x5f4477892f020e 0x7344168937071a 0x304380889f044a) (w 0x19446680eb116e 0x240401f8937035a 0x19640586b70152 0x2a61c6818107f9)) (q (w 0x8d2060c5930905 0x7361a480eb85aa 0x3352112c4531b59 0x1ab42ec422d885e) (w 0xba621c862319ba 0xc1e130825f0601 0x32e02080cb0851 0x3221b0c38d1d49))) (q (q (w 0x195c73940c982ea 0x193c310868e872f 0x123c24c856e87e7 0x120e311800a88e7) (w 0x14a63b2844d002d 0x153426c84b11bf1 0x15162ac8df889b3 0x14fa154c2a90145)) (q (w 0x1aec61d45878a52 0x22522c9c3510b1b 0xd2c30c87f116ae 0x21ac1b7889f0b26) (w 0x2144443459392e2 0x223c2c785931332 0x164e1b7889f187a 0x37e22e1c01101f1)))) (q (q (q (w 0x21022e7c4f70a02 0x1c922e9c11b0232 0xd2c4cb46b78772 0x1c7c3f8434b910e) (w 0x189c1a581e50696 0xd2e71e889510d6 0x1d062b08ebd141d 0x6543f8806b0f99)) (q (w 0x310c2b885b880d7 0x19742928dcd113a 0x18fc24d47658d0a 0x1ac28187650f07) (w 0x14946e6889d10d6 0x310a3b2c34b1136 0x163c16a8e2d0cba 0x14946e6889d0eca))) (q (q (w 0x12ea3b2c34b1136 0x33fc20947b585c6 0x214e1b7889a90a3 0xe741d5866b1439) (w 0x226c30c834a8757 0x31f21a5c853113e 0x2bfc74f486389fe 0x10cc6fc4915858a)) (q (w 0x144c5498225152a 0x15162b08544844b 0x8961128ec50116 0x378a2aac5550d65) (w 0x136423749418c9e 0x16ca26cc8d508a6 0x37e42af88130306 0x13a428284ff0f9a)))))) (q (q (q (q (q (w 0x62409741838116 0x2143f887cd130f 0x3640c1847900d2 0x1824435843906d6) (w 0x180c21c84d9112a 0x1f340c4812c8307 0x2ecc03480850fe2 0x1366289897d01f6)) (q (w 0x1f344cbc1770b61 0x15c426c84e90a0a 0x60c7628e9b11aa 0x60c11288908307) (w 0x89627282a88307 0x16ca154c9311111 0x140c3e6889102ee 0x16ca26cc4e90a0a))) (q (q (w 0x25444a344e58312 0x91a26dc4db09ae 0x19446f149318d72 0x26fe5a187f09367) (w 0x349a516caff1a01 0x123c5a94a8b8b06 0x2bd635f89ea955b 0x33325a9c55d0a51)) (q (w 0x2d4a5b9c5050c56 0x164c44d8dcd106a 0x158c4484b538ad2 0x16d616c85b4970b) (w 0x1fc25d4c66d15e9 0x2ea444f8bb995d2 0x164c44d8dcd1e32 0x1b1c29c4ba9970a)))) (q (q (q (w 0x226c6e68ba9110e 0x1dd25a9cb530b26 0x2e145a98ba98ae2 0x2ee44434b538fe2) (w 0x19b42cf8af4970b 0x37342898b5295eb 0x1c225a9c5931136 0x1dbc62146638cc6)) (q (w 0x24f44af835b0dde 0x2d4c44e47098daa 0x2ee626c85b88edf 0x335a5fbc6bf1595) (w 0x46419b4c0988ba 0x1f52618c6c705e6 0x36223eac07d08a2 0x2bec5c24c4185b2))) (q (q (w 0x24fc44f4b858a26 0x14fc29d86bf0ae2 0x221c22a8b53113a 0x21aa29fc51315f6) (w 0x2e144488b1f0e4a 0x1b0c44f889507ae 0x2bec44384550d7e 0x14fc02c87f10a26)) (q (w 0x2bec4df8886970b 0x144c5c280990ae2 0x10cc26c8470937f 0x2644df889f1b7a) (w 0x115429f8059170a 0x16645dc453f8a26 0x2e160798db8937f 0x10a2637c8350a51))))) (q (q (q (q (w 0x24c423e819b018e 0x15ac51e881288fb 0x31c62b08df89263 0x2d8463dc17f0e11) (w 0xb8c7aa4c7d8b5a 0x33445818319063a 0x1dd2666cc7d0aea 0x1fc44488cd38b06)) (q (w 0x19841358d5499af 0x2f643798b8d0b12 0x10bc1eb893d1606 0x1b1c4498523110e) (w 0x2a4c44a87d106d6 0x15644098df90986 0x60c44b888b0aca 0x227436a8c3d1136))) (q (q (w 0x335e2898cd70ac6 0x158444885831261 0x1b62498c7f119ae 0x225455486490b76) (w 0x3fc3618b030f1e 0x14f43b68cd10f5a 0x15c42ba8bdd199a 0x222c24d8c7d04d6)) (q (w 0x1fc42898525112e 0x14fe29f8b848c93 0x19244af46d99026 0x16b40c58c7a8c93) (w 0x1b1c29e85710edb 0x144c44b8649110e 0x1e3e44887f10946 0x22544098c091709)))) (q (q (q (w 0x1e3c5f888fb02fe 0x1fc449885130daa 0x1e3e2b0876f1122 0x224409481730fe1) (w 0x1fc43c780fb0ac2 0x24c23c7c93101b2 0x642e1453f8a7e 0x126c25386488b87)) (q (w 0x16b4652889d0afe 0x221c63784991e32 0x14ec289853d0d8e 0x24c406c812901f6) (w 0x1e3c29f881302fe 0x1db43b7453f8fe2 0x1fc444b853f0ae2 0x38340218d5e8a7f))) (q (q (w 0x37e4294854109e2 0x14fc4488931106a 0x22442ac81450f1e 0x10e49886d90a7e) (w 0x14fe02189bf113d 0x59429f81731121 0x2bcc677453f8fe2 0x394390457f8876)) (q (w 0x14ae262852a8c93 0x9c61b282711e01 0x297c07280291325 0x1fec071881c86cb) (w 0x10c2390c88f0db3 0x1ea4323478f8056 0x40c50c46478e4e 0xfc47540fd81fa))))))) (q (q (q (q (q (q (w 0x1b1422b8db48207 0x147628e89d28f5b 0xbac18583250e59 0x29ac153833a864b) (w 0x82396c6c50402 0x8247dc4df15fa 0x17642eb84b912c6 0x238c47d85f88973)) (q (w 0xbac28b86b30dd2 0x12e247dc6c50b7a 0xc940638af1060a 0xda4374836d11f6) (w 0x1b1428b86b314ea 0x96a192c2eb0b7a 0x7c2de82011906 0xc146fd4369864a))) (q (q (w 0x31c396833704b6 0xda4192801f05d6 0xc3a1b6c6c50b7a 0x39440e785d704fa) (w 0x7c192836906da 0xc9617585bd0d8a 0x69c101843d0851 0x16f436285f90bee)) (q (w 0x19ec2374369864a 0x10f421c84290baa 0x16f469e83690f5a 0x11746da4325864a) (w 0x183c19243698d8a 0xdb608d8ade864b 0xbac4c78b1915c5 0x10fe21f85d488bb)))) (q (q (q (w 0x1454291855f0b85 0x1cb61c3895e8973 0x1eb62ac85611c01 0x2a247dc0f11cb1) (w 0x10e44d940a9856e 0xa1c253899a856f 0x2f1c1fe83f90dee 0x38c69149318482)) (q (w 0x24a47568a189367 0x1a9c3738a2a937f 0x20d466d883093a7 0x69c0d289590e4a) (w 0x1bfc6e38855020a 0xf7441c83b90fda 0x2d8c73d4a2b87c2 0x12dc2204a5f8a26))) (q (q (w 0x18dc4328a5f109a 0x1fb409d883c94bf 0x212401f8865096e 0x1fb441e83b914be) (w 0x193430f85d68277 0x25ba0d5c1ab034a 0x442470c19d11c2 0x394c18e802700aa)) (q (w 0x2842088c10d1486 0xa6e5eb8cbb0536 0x2892090c12107f1 0x38d418d4a258d7e) (w 0xd0c6314a5f8632 0x29d664f888894d7 0x1b4c34880d50e35 0x24f414a8c4281ab))))) (q (q (q (q (w 0x15642b088d895bf 0x184150820495c7 0x17dc2fd84e70d8a 0x8162b18b2080c3) (w 0x32a181c5df0605 0xf7c30940cb834a 0x260e1d289828c27 0x3a3a3a8c6e50ea1)) (q (w 0x187c4314af18a32 0x9be30a826e90c7 0xffa26dc59f09b5 0x18bc32343ff8d82) (w 0x26ae31889aa8c8f 0x391257ec69f1d51 0x12845434b198496 0x2c863038de0950f))) (q (q (w 0x3b5222ece0b08b9 0x15f47784b8581ba 0xb9e20f82e697bb 0x6825a7cb83169d) (w 0x2e0c49841a18c0a 0x248c30289189263 0x30262818bd69707 0x318e71983431c71)) (q (w 0x25020f6c62f03d9 0x1b9479b4941886a 0x4e6179813898df 0x2c2263dc38b1769) (w 0x26d441f4b09936a 0x202c1218d0a907f 0x2c263608b0898fb 0x327e48c860b1105)))) (q (q (q (w 0x2f5a4e0c9c1141d 0xa642fc4ca598f2 0xa6635e86a71422 0x27da666c4f709cd) (w 0x335e1c88d7d04d2 0x24944428cd51235 0x339636b86f299b7 0xcca67fc25f0b91)) (q (w 0x85a691c33d1c66 0x13244d54bbf977e 0x310c2d48aa9052a 0x132c6cd4d55927a) (w 0x13242638c429abf 0x35ce08d88b88993 0x220a181c3031055 0x92c33b4d89807e))) (q (q (w 0x283c70784e10cb6 0x186458f8483045e 0x366e31485610a06 0x3676404896b1139) (w 0x24da6dac9751105 0x22d41a68c4f1b3a 0x220c3148db5068e 0x248c1e28d6e9b3b)) (q (w 0x4341b78619126e 0x23fa6b7cd9d1012 0x164a6b7cd6f187a 0x35bc4658a57188a) (w 0x3672622cd9d03ca 0x24dc61e88ff1782 0x20240828c450d6a 0x2f0430c89229783)))))) (q (q (w 0x2f042c688b49783 0x311603a87e49783 0xb8c06183631695 0x21fc3a187270e3a) (w 0x2be45ec802f04d2 0x187c21e40c38b76 0x114407187b1113a 0x15943568deb1056)) (q (w 0x15846788cdd0ab2 0x1a454b436381b2 0xd8e47f836311a2 0x14c43818c75126d) (w 0x2e0c38eca431512 0x4342ef844306c6 0xd8e47f8bc11266 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,1491011),(4,2679109),(5,127558718456006),(7,19949194611137382822494212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,17593863946245),(31,16979533911),(33,118209580621876),(48,4827787959671130988326630935019688),(50,17047003262),(53,68009198607271792415768617),(59,1139510222869782592),(69,15369691343),(76,1108007568553951367),(77,4422080338314117699579800034803847),(82,5839020087),(83,1004416529646256264),(84,562985690300915729),(88,17613609744132805676119706132193386502),(96,1108009218089869462),(97,9683608126280673479743481142049248843134893465606),(98,391843405895991315),(100,35738288988177),(101,896314743211597958),(103,13154820243),(104,15369691157),(105,1108003719927685270),(106,631423777164660360175984369734),(117,8560158546095726968996),(118,846777897163399315),(126,1787965337627713540),(129,68177841807427),(136,3210012722241076428825),(139,391843407506776071),(144,2398355985746165424149),(153,262466865186185465618499870747),(154,123708347285640),(155,7181353014),(156,8080498149338322731155),(157,1148523470914871417),(160,5839020054),(161,490930293943975942),(165,13154549907),(166,562979093835128857),(167,864776896872185889),(168,9408979023550479835298),(170,2535563663694092707814497113546774),(173,391851654716334102),(174,1026940575633997924),(175,52231030382612),(182,727940178934492593807220351012),(193,968372884052189236),(205,136904097587350),(206,544992186539229222),(207,544996034964398118),(208,36573806527539157284364295),(209,1148544913740587177),(213,16980418723),(215,562979093835259945),(222,10773132750418941878293),(223,10773348923201055662084),(230,8560158544446459527332),(233,810742502202318980),(234,59927746158624),(235,1026915284316102788),(236,1026919682362613892),(237,1026919682631049348),(246,864790092891242603),(247,30830818381368988665061396),(248,10847144912193109417993),(258,16980230240),(259,1035923583082487942),(260,1035927981531652230),(262,19647332235249081842548777),(265,544994385696464934),(266,7121289989799294664879),(269,35738289045529),(271,1182057924753260983506807394971399410128404484),(272,105007051874326),(274,16040190086),(276,1108003719927357575),(278,887265758219247657),(280,869299194305093801),(287,6510272537),(288,68723839180832),(289,140203303493808),(290,136904768495799),(291,135254830145734),(292,1806001728584532012),(296,70126220757660545743331415),(299,9076653869361651925031),(301,102266259734690),(305,3837377657284981891077),(307,574473998380395573308752715798),(311,127006747533447),(312,105016045478050),(315,702640713216827416),(316,1513262806210969616),(324,292764215905853465),(327,30239925592079),(329,9334921796641772290208),(332,631425288912419899384035377314),(333,631419546256477264223803900066),(340,7084360425569077592089),(344,1148544913472413864),(346,127008022208544),(347,15504023725),(353,58337681387915715420618897),(355,837766849014022289),(358,1040432680737775752),(371,262466260464953687277568049156),(372,136904566931604),(378,1033125767164584837124),(381,1000287590675154024491852832804),(385,5755942663878540451868),(387,29140346839060),(394,562985691509088288),(395,441397847418920998),(400,4464607518428148318249),(402,127008962437301),(403,572025876515299353),(406,572017632124526614),(407,15369412755),(408,855785096552431766),(412,69823350931481),(421,106114952658996),(430,33539064520742),(431,8560226106688281059493),(432,4686035980413466574877),(433,623989789773287729490404237337),(434,247727118711201797),(435,562980193548083225),(436,8560329705974398378119),(437,15369691284),(438,8523364137141049639047),(439,2089209),(440,17114521807),(459,127557107581101),(460,8412530502476195242009),(462,869298643609600157),(463,76473265890690621108625570),(464,851279847053607069),(465,2213847997219260760069),(469,5111741694122328030623350656352413),(472,436871705521192977),(474,1135012671562997812),(475,1135011022027219100),(479,14905541226988472623148),(494,1148524020670759074),(502,139650796011693),(505,1031438677635891369),(511,9408884439711967797410),(526,80273342496835),(528,262474421489161483201370275844),(530,9076622340864584368191),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(536,178125984538628),(539,1044949476517675141),(542,1044961022799421573),(543,8707908163813708087502),(544,436884902144081945),(548,1468220762757849094),(549,1468229558850871302),(557,53330676473904),(558,74356022284786947610296468),(559,1035945575865442438),(563,2150098843603716468584700197396484),(569,138553499181212),(574,9187478466033005797508),(575,9408839382824302059682),(577,136904567292102),(578,9408708775686329204905),(580,9298167939327006572692),(581,9371990951015598104741),(582,15053020595190753755202),(584,923326993851793540),(585,140204243116195),(586,3763487110841554223108),(587,932334193106534532),(589,8523849836),(590,986377388634980484),(591,3210048751038498021398),(592,119860593524899),(594,140204712624301),(596,34088551882777),(599,1076480171736342663),(603,89618586804285),(604,120409678053511),(605,2150098843603716459575852614696964),(612,69827377635407),(617,38387453479846891496267846),(618,127008962699430),(620,14027227188),(621,140202162659535),(626,53331682861073),(629,436900846069088273),(634,7637744768020833730696),(638,123709689569413),(647,1148544912331382946),(648,70126147029208501911461908),(654,1108009767845380243),(660,981902929958592674),(661,468430991934496847),(669,122060220711062),(671,118209580007457),(672,123709488226454),(674,123708884025396),(675,549493036985049138),(676,981902380337037398),(682,9076816020391130185906),(703,1040449724644516002),(707,74356981655105213906043030),(710,2039991),(713,16711581748),(725,6510272577),(730,869299194304897169),(735,15436906723),(737,98966516703367),(739,3984965149814423855109),(743,1013429776953016372),(744,70126220505415531538866201),(745,7932924209393097015348),(749,139103590449315),(757,77078282130749907755303060),(759,4058752127206894788649),(760,1134981881210372192),(762,609138438975003871658447847592),(765,1071984270166769830),(767,8523422683936004055175),(777,869295345141883030),(780,2040039),(782,75264081897717705106325636),(795,140204712845475),(796,123615875086324775648419849),(797,71335183677961894102401192),(798,1182079702824601934320332160512943456423944196),(803,4575283477618826264620),(804,14499438108649850052614),(805,1639378441399271468),(812,1139537160501665897),(813,1135037413527748780),(817,13503588686185123004494),(818,1648386740299874350),(825,9408884439714182652111),(827,1144045712428351662),(830,105562780213273),(832,4058752127205888016406),(859,860244157367918617),(876,963856087936049173),(878,8523595835),(885,1144052860663316666),(896,562985691106394148),(900,38388006936216145527996444),(902,1076430138117963838),(903,631419546256445733528854118550),(907,140203706269886),(908,4058752127205888040982),(910,5111474260685835452254079196274710),(911,69822679662617),(912,963869286773473301),(913,3837386691973973729321),(914,463904850170945561),(915,1751958533056086060),(916,1823994134176776196),(917,1842008532686258180),(918,69827377504309),(919,19948751844240868136501252),(920,69825498636343),(921,9408947493957323702462),(923,680061137596874760),(924,139104999669933),(926,16980418708),(927,1026918033095172228),(928,5111741693215523052954646894534697),(930,3219749),(931,3252517),(934,262460819745340580137078677510),(936,1148541614736023735),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,990388907281733631615105925138),(941,1819512527466643500),(942,1842030525603495980),(946,574473699764948415592690016308),(947,139102583545977),(948,14352044320389790793794),(949,14499618272979467206722),(950,38388006936217796808704025),(951,12080611380),(952,69826370846779),(953,1044941228771451043),(954,6510329881),(955,51682885427219),(957,70124486732196270763475077),(958,3252549),(959,3318085),(961,15905841277),(963,3252551),(964,3318087),(966,14942340130748496445506),(967,178125984538633),(968,14610298737421724516418),(969,122601385639958),(970,58830852235300),(971,3318097),(972,30239925518361),(973,74961592138865116760277112),(975,544994935452770340),(977,80273342496875),(978,756685010740740136),(979,1026900988382969956),(981,864771401797632064),(982,123708883927080),(984,1134987379439861884),(986,2150098842696874520912291057254404),(987,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(995,101167217836179),(996,657604719426961424),(1000,1108009217821393103),(1001,70126147096801536703266948),(1002,1031438677770051719),(1008,609136019684333933426464112808),(1013,9408974512256620175567),(1020,80273342496792),(1026,4612122903329531928601),(1030,869295345544478880),(1031,31435797993665150559920133),(1037,1008886589873487968),(1043,3579060193706555678737),(1047,1139516820879220905),(1049,31435797894589808457883654),(1051,1035953266741813289),(1053,495452590638030889),(1055,631423775873361286408464285858),(1056,810728206269186100),(1057,127558449922184),(1058,3984965149811403989012),(1059,118208574161029),(1061,563007134804353069),(1063,8560329707622524969126),(1064,58337681405931764606984354),(1065,140199813120052),(1067,454893802491289620),(1068,626455997522892336470261244054),(1069,4685968447862754230310),(1070,15503843504),(1071,14942159953224739758086),(1073,15369609392),(1075,4464575992129231691817),(1081,3837377668281373466665),(1087,722988418740655753939327975428),(1094,1134992872366907445),(1100,819750800968704151),(1105,69823915520293541906776200),(1106,571992889958408224),(1112,144296838723706290810587421937615168020501),(1116,7932955736241568268438),(1117,2150098844208105591415721020260358),(1123,68723436593188),(1128,15369773192),(1130,15503966423),(1132,1117012568181407864),(1134,139103724535895),(1136,906210194384796718875747663942),(1137,8560329705973257527462),(1138,8486321985118030757917),(1140,1116972980930379896),(1142,9408852910117267865652),(1144,3911173669917072728105),(1149,99515802632216),(1156,391843405828792327),(1162,1139536612759576738),(1167,32947139744644019507281964),(1172,184665178854596613),(1174,69823350833177),(1176,309512213641010254881340489760),(1180,35738154885152),(1181,35738154885149),(1182,69827377741886),(1183,69827377741879),(1184,15504023757),(1185,609136323133165828765366542398),(1186,53332152991769),(1187,1148536116574019782),(1188,69827377766455),(1189,864776896871931929),(1190,21103644531929143198848045331077283846),(1191,9335092931772841107481),(1192,140203706269907),(1193,314467601055266492132563820548),(1194,69825297047574),(1195,51682885394454),(1196,34088551882774),(1197,47832917008437),(1198,1148539965200285846),(1199,8523849788),(1200,6936791021115222950025),(1201,135255434215631),(1202,14094073989),(1203,14094344325),(1204,15369609380),(1205,69822679785497),(1206,373834506756661273),(1207,495453140528439366),(1208,2039992),(1209,13540387581146570522690),(1210,16711614633),(1211,139103590695108),(1212,1062963875161890992),(1213,833201119059836952),(1214,127008023134358),(1215,178128199131140),(1216,869299194305118377),(1217,869294245831614633),(1218,140204713017532),(1219,436862909092601864),(1220,572024229194113079),(1221,16711590057),(1222,8486529217774857560160),(1223,828761849185280148),(1224,1112492474403037332),(1225,30240126828564),(1226,609124836788429574634028155030),(1227,53332622835729),(1228,16711606441),(1229,262470492037476332793191841836),(1230,8560302678328783331490),(1231,178128199131145),(1232,572008833883758630),(1233,3837377660034230853670),(1234,103366442524819),(1235,968383332164452484),(1236,100617462030469),(1237,4095636594410358423596),(1238,32039854985043497856811012),(1239,1652879341253935148),(1240,8781695141206178586793),(1241,238706724847099912),(1242,1148522920622260386),(1243,69825498669118),(1244,5756032698482457493524),(1245,17114800312),(1246,1040432680804884615),(1247,982950687764323439362969903122),(1248,9298230997419579539653),(1249,1013424278723928224),(1250,139646433239127),(1251,7932928714643804045462),(1252,8560158546095726968968),(1253,869295894495019144),(1254,68727664451613),(1255,32989040254996),(1256,454896551270359060),(1257,77078282310919730769502370),(1258,127556502822921),(1259,38387232159441056772317225),(1260,127558718603428),(1261,15570935944),(1262,34088551882790),(1263,454892702778163205),(1264,8389099571),(1265,105007051849766),(1266,3837386660635610390535),(1267,572008834085085206),(1268,69823350833184),(1269,1148557009711120606),(1270,8523620384),(1271,1139538263033618577),(1272,1139514621721690274),(1273,130300517498940),(1274,68727664549917),(1275,32989040255012),(1276,463901001544704022),(1277,1031424932129874068),(1278,572010484829143110),(1279,9224412492627606724791),(1280,571992890495377446),(1281,436884902009765913),(1282,69827176415287),(1283,463922444504588329),(1284,869291495843684413),(1285,22541666271249),(1286,130857454665901),(1287,9298230997419579539660),(1288,1148555905367113890),(1289,4685909891719534927897),(1290,1135030815786934396),(1291,14026547232),(1292,1787965337157812228),(1293,4990042273254063605149242020479144),(1294,9298230997419579277484),(1295,12684599418),(1296,184665178586136593),(1297,314473645979557527896218501152),(1298,140202833797270),(1299,68727664648261),(1300,846777897297813668),(1301,140200686117036),(1302,1139536612759552162),(1303,15905824890),(1304,468430989786751023),(1305,563007134804615245),(1306,869298644079460514),(1307,71333560125763489279221905),(1308,262462330902642123870004674578),(1309,69825297104947),(1310,53332622417945),(1311,391858252256043033),(1312,9408911438763300356128),(1313,391851654649405465),(1314,14966071328),(1315,7895855029175781105673),(1316,247720521641435143),(1317,9224241334949502181530),(1318,81915763957782),(1319,1139547607807819828),(1320,35737819201561),(1321,1148557009711120574),(1322,9187442420738211446838),(1323,30240126844950),(1324,463918594066161671),(1325,1044961022799061125),(1326,47833453633555),(1327,88859811125191751070040070),(1328,62870636653085369849487502),(1329,68723503702036),(1330,69827377405981),(1331,1126035161940942995),(1332,67623992074260),(1333,9076667379610442653865),(1334,35737819324454),(1335,572025876515348512),(1336,6510329885),(1337,135254830145686),(1338,7084360400826374733832),(1339,238713322386694149),(1340,67626274054214),(1341,623979815286658158755778363540),(1342,139653077254172),(1343,14430011540),(1344,562985690770677785),(1345,828761848245551251),(1346,130857454641328),(1347,8302016736099391078502),(1348,4058752127208035762198),(1349,69825498578969),(1350,72241914774010535626440844),(1351,127557309071495),(1352,14362534021),(1353,1040455223410835663),(1354,127008694296791),(1355,391843405828882440),(1356,118210789040275),(1357,9150553435095270719608),(1358,14094540948),(1359,9150611998933997396054),(1360,869298644079460476),(1361,269902968788186869195566759980),(1362,8412562077158187901096),(1363,609126650177158998776142250116),(1364,314470321470415540720478142508),(1365,468430991934283783),(1366,139653010940109),(1367,69827377684535),(1368,9408708773487171616928),(1369,58337460022480482499534993),(1370,563017030409093165),(1371,139104999669869),(1372,563017030408970269),(1373,123709488226464),(1374,262463237855265752723526688774),(1375,1144052852139483223),(1376,77077507372001861825790112),(1377,9334921797192467628192),(1378,8523251547150365376687),(1379,9408708773487305965734),(1380,846777897163235461),(1381,9408947485158948569250),(1382,140204712960188),(1383,846777897163456533),(1384,1022420481855627428),(1385,130857253478576),(1386,9408947493955041632418),(1387,127558852305022),(1388,1148541614467629206),(1389,9408979012556504391863),(1390,2804215865172004241414),(1391,69827377741871),(1392,51682885181459),(1393,136354543026296),(1394,5172633476381584306014609172873350),(1395,1148541614467727558),(1396,69825498374169),(1397,1008892084880941089),(1398,4685864843627626668057),(1399,495453140528439334),(1400,1108009218089869447),(1401,7932987261437885997188),(1402,140204712845519),(1403,1148524020133961878),(1404,468430992873914404),(1405,118211594346631),(1406,76473819401112416920371362),(1407,1139516821281816738),(1408,1148553160883159219),(1409,69827377872958),(1410,69827377684545),(1411,9297978754048064987190),(1412,1148539963052490914),(1413,9298194926832661831741),(1414,1148555360443547711),(1415,9408947485154249990166),(1416,69827377684542),(1417,123708884222085),(1418,16712007895),(1419,81919455002649),(1420,574473094121401951567706710185),(1421,140204712976574),(1422,12396648918378955243585),(1423,123708347064456),(1424,463926289976598566),(1425,1148547662855143593),(1426,828761849185247365),(1427,810733703222796349),(1428,1148544910586355878),(1429,68723839262749),(1430,896315842521899142),(1431,68726725025845),(1432,7047444454062500708488),(1433,846777897163571333),(1434,563009334029361188),(1435,2150190453584585897409895756611588),(1436,1148557009710866622),(1437,14647012062339038109700),(1438,572010484829118496),(1439,47832447107091),(1440,6510305312),(1441,69825297047577),(1442,423386197419933721),(1443,106115154485405),(1444,98530332310453589293457414),(1445,34088551653395),(1446,69825498669088),(1447,1783494176277905440),(1448,869298094457921700),(1449,16980017204),(1450,1004372540053184550),(1451,572013781216206873),(1452,468430992672219143),(1453,1148554258850832504),(1454,262474118076966323544475885574),(1455,936862535100989575),(1456,572025878461554743),(1457,140202162667727),(1458,139652338819167),(1459,981897982156210240),(1460,454896551404675113),(1461,1144034165945630846),(1462,9076667383459068944534),(1463,125908041646276),(1464,1148557007093506231),(1465,15973294225),(1466,68009752068149049088393352),(1467,21103644601263457654040081686669410348),(1468,9371914363979785339006),(1469,34088551858201),(1470,16912310332),(1471,14905446628855839596585),(1472,13758783636),(1473,9298194966416557285481),(1474,29139474259987),(1475,6571768138067424754081498210271257),(1476,15944596504584),(1477,8389099579),(1478,8389091357),(1479,9408965508355497582782),(1480,968374535534575763),(1481,69827176046639),(1482,129756332163183),(1483,8523538487),(1484,571992890025566240),(1485,1044962122311065775),(1486,85771571437601),(1487,37480722203628425615786028),(1488,32038895664264827462058000),(1489,860239211713191958),(1490,32039854998555396720312336),(1491,869298094457921684),(1492,14966071321),(1493,47830702170120),(1494,122060220211335),(1495,4575283464424686755886),(1496,342311506240749574),(1497,127008023117960),(1498,2150098845719594947859730302967830),(1499,122105418783588687242666013),(1500,1013431974029951028),(1501,9298127387684947132540),(1502,35737349513248),(1503,31434100677034289236590628),(1504,16913473660),(1505,292763115857379348),(1506,136354073288824),(1507,8389140539),(1508,31435871794158843229233184),(1509,486445391383175204),(1510,3837386691975785865248),(1511,224305472905220),(1512,869298644079050780),(1513,1139516820879220884),(1514,9408708777329153187864),(1515,1148545463832150192),(1516,486445941273698372),(1517,1139516820879220900),(1518,10469777495),(1519,69825498636320),(1520,8523702366),(1521,69825297129531),(1522,140203236507838),(1523,30238717452296),(1524,122060220711091),(1525,74357129229031411410845828),(1526,468430992873545735),(1527,1044943978355630216),(1528,572024229395554336),(1529,76473671809121789301661864),(1530,53332622712857),(1531,9408839394919600980130),(1532,108312969494662),(1533,68723839295520),(1534,69827377504285),(1535,69827377766462),(1536,468396903785209861),(1537,7932969250889076744342),(1538,9297974246605583335548),(1539,81915763957768),(1540,1148545463832289456),(1541,30238717452308),(1542,64987068597698362347823124),(1543,968382778045628439),(1544,869294795519344656),(1545,1144020420103487504),(1546,70126220825214540153864254),(1547,53331481591825),(1548,106115355779234),(1549,1026890540740436033),(1550,9408978994413287415970),(1551,70126220933327874010955926),(1552,99515802632220),(1553,562985691710226461),(1554,114362498031749),(1555,69826371084375),(1556,14429888645),(1557,609136625549358428175966994566),(1558,1062975419496824969),(1559,127557309087877),(1560,968375087236694163),(1561,16712122552),(1562,468429893160902701),(1563,140195182403647),(1564,936857587298787463),(1565,2040054),(1566,2040023),(1567,572025879535558743),(1568,1071986468787331217),(1569,69827377872990),(1570,9297807599668427956233),(1571,69826371051545),(1572,1148555360443285679),(1573,6789217068525882196125),(1574,8523224517305122979973),(1575,17114800360),(1576,3837386693622905561120),(1577,963884133066260566),(1578,463906499438460975),(1579,3800421130838347161625),(1580,98531513050719486512644174),(1581,144296838723706290810476723457673614475268),(1582,468430992672694351),(1583,8560118005452541853745),(1584,16711688373),(1585,69822587350213886613987490),(1586,140202431144134),(1587,70126220505421030774726681),(1588,436900846270357521),(1589,563017030878896181),(1590,108313439436965),(1591,140203236532443),(1592,1013429776751689780),(1593,1035950524204638342),(1595,122601385640006),(1596,1148544911525945506),(1597,20771337532985030109096872692261527574),(1598,8560271147081996943384),(1599,572010484829003801),(1600,68915560935102388437680260),(1601,1044961022799421613),(1602,53332153073696),(1603,129757876101284),(1604,135254360244374),(1605,815243901531111464),(1606,6107619353),(1607,292758717542432797),(1608,16712007863),(1609,2576128491667288936085707345477676),(1610,1035925232349929606),(1611,569509848836932696514374058118),(1612,129757943177392),(1613,53332421566496),(1614,15101313184),(1615,9298185926231953711209),(1616,562985691710398496),(1617,9224480049372071608498),(1618,9408884439712974512290),(1619,7268863942938726662278),(1620,238708374383042582),(1621,436878302859436054),(1622,436884899660742676),(1623,140202632265903),(1624,6510272541),(1625,47833118089224),(1626,292768064666312729),(1627,69827377520690),(1628,1139548160517480621),(1629,140204511650014),(1630,562985691240636445),(1631,549493036112338997),(1632,423386197419933718),(1633,4464575966839121977352),(1634,4685936901221664596009),(1635,2576175541549621358745259415650348),(1636,140202833731774),(1637,1031430430090764457),(1638,8781663611061588770958),(1639,4686035998007800373303),(1640,2576128490155799620174094440783916),(1641,8523620377),(1642,463926291520200745),(1643,572025875844210733),(1644,544991084745760809),(1645,76775276074715941461065781),(1646,15369650324),(1647,8523251547150365376678),(1648,1071986467646464175),(1649,8818588628804915822788),(1650,8389353532),(1651,9408911461862038323398),(1652,35738154885145),(1653,262463238002848709763678806038),(1654,1148545463832068262),(1655,15503909014),(1656,15369142419),(1657,571992890830938160),(1658,140201759989950),(1659,1044962121103302852),(1660,571992890495352854),(1661,571992890495377430),(1662,572010483352510493),(1663,3984965149814423953453),(1664,1139536612759666850),(1665,1121523861839069224),(1666,571987392802971689),(1667,727940178971584252433408524294),(1668,1040457421293019305),(1669,119860593524760),(1670,423386197889835030),(1671,423386197889835033),(1672,29139004497942),(1673,68727664451629),(1674,1139540463332106397),(1675,68723033915437),(1676,391858251249369095),(1677,4685909891719199383577),(1678,69825498636313),(1679,136905774383158),(1680,69824827367449),(1681,609124836751527081486377599138),(1682,16711606453),(1683,53332622835737),(1684,1062977069368344687),(1685,252559716987521837668862312452),(1686,68723839320093),(1687,1144045712428376238),(1688,9372008966515296960686),(1689,123709957603473),(1690,8486529194685113376822),(1691,53330676531260),(1692,69825498456124),(1693,139653010940110),(1694,1876131),(1695,117660965437526),(1696,7121258459653295325332),(1697,8412679160296561352741),(1698,1071984268623061157),(1699,2028404386586195586886435954900998),(1700,1008926177124515936),(1701,486445391383273513),(1702,122105418783585388170838045),(1703,53332622712861),(1704,122060220588179),(1705,454892702778335252),(1706,2576175533993503007816392911568940),(1707,8560118009301034123397),(1708,1031427681043259561),(1709,139652338819104),(1710,77078245444448234050519202),(1711,69827377619015),(1712,391847256133115929),(1713,69824827506713),(1714,68916667739741308687400985),(1715,15089914069593136472110),(1716,292768063860973585),(1717,3800484172986658979881),(1718,2150190453584401461496005454520324),(1720,436884902143983641),(1721,7932955736241568268423),(1722,127558852304982),(1723,3800452665381587591193),(1724,69822679662614),(1725,2804215876716876439558),(1726,69827377856572),(1727,2150098844208105591414070947512326),(1728,454896551270432809),(1729,4685972946511357853718),(1730,76170739364441327718989993),(1731,12684615805),(1732,756672915240050728),(1733,554003234286264358),(1734,53332152950839),(1735,563005482785480745),(1736,609136625549358428175966994583),(1737,571983915489803958286568579094),(1738,47830903496724),(1739,47833118089236),(1740,906210194384828244073138995238),(1741,628949711471100882519112229033),(1743,68726725025851),(1744,4095641094161963606038),(1745,55617340012335922936791142),(1746,3726535066004918345748),(1747,454899300049461268),(1748,563017030409134125),(1749,127558449938628),(1750,127008694124740),(1751,127007553274052),(1752,69826371108911),(1753,76169447894168094276288566),(1755,13825712261),(1757,140203236311206),(1758,9408843898519966613556),(1759,140203236565190),(1760,9408695262138332397718),(1761,9408979019151762096192),(1762,1008926177124458592),(1764,139103590449316),(1765,1783483730917580844),(1766,1139528365549494324),(1767,119687567144360529008975916),(1769,1148526767771533336),(1770,118780872779649556926545964),(1771,262469283111634195767028449286),(1772,1107989974287311011),(1773,238715522013962260),(1774,140204511649982),(1775,1148555358832697527),(1778,869296445055221784),(1780,981897982156128310),(1781,1135026966690889852),(1783,1035947774888738918),(1784,77077212224100530763669666),(1785,123709957873809),(1786,9408708771837098868896),(1787,9408906956610593087650),(1788,981897982156111924),(1791,1148557006153883817),(1792,981897982156013608),(1793,67623992074276),(1794,14905446628856040955950),(1795,6198808639032118452264),(1797,101167217795220),(1798,810733704968315012),(1799,129757473013929),(1800,101166412513425),(1801,1139509668617052184),(1803,102266461036706),(1804,6862949995027451101320),(1805,47832312815641),(1806,15944596504596),(1807,47830702170132),(1808,572024230267854903),(1809,15089733919008555704326),(1810,1148547661311639727),(1811,981897982155915292),(1812,563001636575395866),(1813,8486529200182671515712),(1814,130856984641705),(1815,454899300049502253),(1816,810733703357505601),(1817,869299743725289634),(1819,631419546145666184945985667229),(1820,8523251547150365376681),(1821,69521536626559029465325737),(1822,16711688361),(1824,609122116668419431171762397271),(1825,490925348289396781),(1827,7121298999747663904928),(1828,15503482966),(1829,1148540514956050595),(1830,76775866172376166591283348),(1831,74356059200793093166407842),(1833,391843406298685460),(1834,1062963875161702575),(1835,105559626539072),(1837,58337681405931764137042065),(1838,1819522426494091308),(1839,69826370846771),(1841,252559716987521837668862337028),(1842,15503843494),(1843,9408956494009484279928),(1844,127557241798831),(1845,8560325195776425787526),(1846,139103254085660),(1847,1112516666678870180),(1848,14631444613),(1849,129757943013552),(1850,1139516820946182196),(1851,17614360195764928077432756408097587204),(1852,722987208486467894123423760388),(1853,15101182115),(1854,626467785250654900348721111202),(1855,69822679785494),(1856,175654130839355399),(1857,3984965150914136940585),(1858,436871705521209361),(1859,129757942775953),(1860,16712122597),(1861,1121498023382663192),(1862,9076811512392852299911),(1864,67625804152854),(1866,55315034761450421757214855),(1868,1026913082138239000),(1870,184663529318678545),(1872,9408979015856448528546),(1873,129757942767783),(1874,571992890830938144),(1875,9335174033409303806120),(1877,2150098845719558045365482201071620),(1878,391835709717291015),(1879,9408884439714383716527),(1880,16711688375),(1881,140204712763580),(1882,292749920375586836),(1883,238718270792957957),(1884,85768417058849),(1885,1148524020133961863),(1887,1035953269896061033),(1888,9371981909726180876393),(1889,9371981942711529709673),(1891,69825095983130),(1892,1035953266741813272),(1893,1035953269560516713),(1894,124809201172684),(1895,631419546256301607894142754978),(1896,631419546256306113692793381026),(1897,307042075775556673538286297134),(1899,2150185501824687082370019671310342),(1900,139102046715944),(1901,9408979002109734609058),(1903,586853704731351957705168593062),(1904,139104864895072),(1905,16979877916),(1906,122105418783588687511167017),(1907,1107986675685154966),(1908,4095636590559383044100),(1909,4464598510126361813012),(1910,454892702778236933),(1911,16978771992),(1913,252569087675446006927650267140),(1914,16980230168),(1915,3800484196078147936288),(1916,15504023716),(1917,6510329921),(1918,3209981195944173215769),(1919,139104865599608),(1921,562979092895604761),(1922,16980230172),(1924,2150185501824502583400235148558340),(1925,436896996167753753),(1926,32989308690452),(1927,463901001746030614),(1928,1002757728392889523761355890709),(1929,64986441192227077934620697),(1930,8522967767039405907993),(1931,123160269340877),(1934,51683154124822),(1935,69825095983126),(1937,9683596973179999703731512337621482112832281657348),(1938,391842306787090457),(1939,1062972121566273712),(1940,950363987329343654),(1941,1144041864137384101),(1942,8560320673483221794948),(1943,3800421122591875735577),(1944,3726481021160122458137),(1945,17614319630945720700304928369056727044),(1946,3578961113414436593686),(1949,81919454978073),(1951,562985691240636452),(1954,1044954973471834245),(1956,76775497444674020832575662),(1957,65894242622850078675615876),(1958,391843406298685448),(1959,16948995716527066676862577939511820292),(1960,139654956302364),(1963,92365487005736),(1964,14094213253),(1965,1008876141962518593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728058 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x177c5c1810d0e39 0x1d6a38ecbc11266 0x149c18e8317052a 0x35dc0f2883b0362) (w 0x2c7c21788830b96 0x4b442f806908e2 0x15940b2882b0252 0x434475892b0b72)) (q (w 0x2e0c52c89190b76 0x1c745e089330bbe 0x13846f543178a06 0x18ac23784331382) (w 0xc5c2b88d771106 0x2dba18bc5030ab2 0xc5c21c8559142a 0x3aa18bc8ff06c6))) (q (q (w 0xcb2075c3490392 0x13ac21043638bca 0x5cc09680270e5e 0x1ddc29685310a16) (w 0x434475892b0afa 0x50c57c471d94b2 0x31d631080ea96df 0x8f23bdc0830ef5)) (q (w 0x311409741cb8396 0x2af44c94c458a0a 0xcbc0e94abd93ee 0xadc77c80810f62) (w 0x248c64f843904de 0x24da137c8830c12 0xbbc65186bd1426 0x10f445a87b10aa2)))) (q (q (q (w 0x145422185bd064a 0x10e41378478865f 0x9be2828c9f0c06 0x157c41580e31889) (w 0x37ac77c81d1113a 0x22d2622c94109e6 0x31140e98325104e 0x3be4281890d0312)) (q (w 0x202413787e5056e 0x327c44186091246 0x1ba428a8ca2988b 0x258c12d8deb05e2) (w 0x16f443286c51736 0x1f92374c941056e 0x22d4404826f104e 0x220c30489230dd2))) (q (q (w 0x37aa137c603193e 0x9bc486855919ee 0x180c21c8941188a 0x220c3048923193e) (w 0x33bc3748d9084df 0x311636184530b7a 0x1824491826f11fe 0x9be4418603193e)) (q (w 0x1840ee85711981 0x18673284f30cd2 0x37ac2ac8c671219 0x2504404810d00c2) (w 0x1ba445a8c4511fe 0x1862de8dbf126e 0x2274655855f1055 0x4342ac890d065e))))) (q (q (q (q (w 0x250440488b51bd6 0x113c22b88ff0dd2 0x2d42030c06108a6 0x6b477c432f9542) (w 0x14ec07d831c8dd3 0x11c24ebc9d70886 0xbac4e34c459ce2 0x1ec402c8e94938f)) (q (w 0x7fc15546138c26 0x327e3028bd898cf 0x272267bc3d716f5 0x15c45394d6f83f6) (w 0x36460c586c70b5a 0x18e60948639025d 0x3676159838b07f9 0x26ba6dac043113d))) (q (q (w 0xdac44988e118a2 0x3ec221812901b2 0x23544ae8539112a 0x2f1c2d68571098e) (w 0x1afc0c182a90482 0x144c021889f10a6 0xaa60c583ef112e 0x214e154823f111d)) (q (w 0x9fe13f84c10cb5 0x1664123844d0a89 0x10c44f89af8d7e 0x2aa40998ec6978f) (w 0x310c56f8ab90c82 0x166c44f86d50936 0x15142b88b8d0986 0x1ac2b28bb91026)))) (q (q (q (w 0x222c44b8bc7111e 0x18ac4358b53113a 0x35f25e3c615112a 0x1c226dcc643186a) (w 0x3b1c2d6895f028e 0x15ec56f47098af6 0x2ec02b82249b8f 0x2de047868b016e)) (q (w 0x1e343dc88e11545 0x1bcc377826b094e 0x60c021888b112e 0xf845bd888684d7) (w 0x9ac34a80d50772 0x14e444a84430aee 0x16b42d984c711aa 0x1fc40c185131752))) (q (q (w 0x14fc021889f0d7e 0x2ee20c1c76f0696 0xa6a135c56111da 0x31bc38b85cf141a) (w 0x1e3a14dc8350cce 0x2ec456e86390f02 0xb44163434b9d5a 0x14fe26f8a0e858f)) (q (w 0x313a21bc083086d 0x296c3e945778c52 0x70c626476f8d5a 0x23b60ea8d7c8f73) (w 0x311a52dcd1d113d 0x2c9c65a4aa38cba 0x283a5dcc8891026 0x1b1430a89630b7a)))))) (q (q (q (q (q (w 0x15842a2866911ba 0x296e52d889109b2 0x296c626c043111d 0x368a52dc7f1113e) (w 0x296c2ef86ff1652 0x9d46164b2983f6 0x3b440e282351146 0x9d60fd8d090c22)) (q (w 0x29d41fd806918bd 0x38e444483b902e2 0x21043f882f3158e 0x186c2ff8ed10f72) (w 0x20d459480fb04ea 0x224213ac1fb14b6 0x17fe44785ab0aca 0x225c2ff8b27043d))) (q (q (w 0x2fec12e820b1116 0x5c45a9889d004e 0x3ec08c888f1112 0x2f413a83430fe2) (w 0x22742ff8bb88c23 0x17fe44483b916a6 0x37042ff84530e1d 0x7ec52d82f30c22)) (q (w 0x186c13a87f10686 0x7ec22b8dba84eb 0x20c70c45ff94b6 0x9d42ff88410386) (w 0x9d60fd8835049e 0x14dc2218531111d 0x274c6ae89b10ae2 0x186c7678dc101f6)))) (q (q (q (w 0x20d413a89b503f6 0x9d652d866714b6 0x2b922ffc027001d 0x339c10186a70d5e) (w 0xd6433388351b76 0x296c2c9861507de 0xa6c448420384ea 0x3ab4298818b0ae2)) (q (w 0x3c6cb46118216 0x367a387c88f1116 0x2dfc28286890c7e 0x2a454087cd055a) (w 0x222c44b87290e1e 0x373444e86150cce 0x21ac52d85931136 0xbcc12b40a984ea))) (q (q (w 0x1cc0db88410432 0x297430880a9004a 0x1854101844308ae 0x296c36287f106b2) (w 0x223c435860b07de 0x2a613a85931136 0x1aa42848c770e35 0x80e30a83fe836f)) (q (w 0x296c41a80a91112 0x96c50889fe8153 0x3abc2de82b704af 0x36fc22181b70c1e) (w 0x296c36288350cce 0x2a60548893111e 0x114c6de84ff185d 0x9d452d82b10c2a))))) (q (q (q (q (w 0x364444441b78152 0x28943f888910306 0x296c05481b70ba6 0x1fc45d482b08153) (w 0x91c22c8544836f 0x6de0db88910b32 0x31c214dc6150535 0xac6637829b0b36)) (q (w 0x223c15885ab1121 0x2a41f08889036e 0x2a63628a5b04ea 0x226c6e68b051139) (w 0x10e021888f0b26 0x111c5708d4f0bfd 0x25142be81071b2e 0xaa444741b78316))) (q (q (w 0x2d4c44e888b036e 0x24c42d941b7912a 0x6da154c38d04eb 0x6de44887f10152) (w 0xfe2158c16504d5 0xac415bc6d3161a 0x22742b28b270de6 0x1b040db85710ac6)) (q (w 0x1512158c043113e 0x10c44f86c10fa2 0xadc3794457836e 0x22740b88565164e) (w 0x10c44f86c1056f 0x115c6e687f1036e 0x10822e9c5931136 0x128c2988421804e)))) (q (q (q (w 0x37e40b88107191a 0x2b842e985950b36 0x225c3f88457111e 0x10c44f80a9112a) (w 0xada158c2b1036e 0x227c083852d0ae2 0x1fc428486a30086 0xac42898dcd111e)) (q (w 0x6de0db85931136 0xac62d484a70ddd 0x223a15bc23f0fe1 0x6dc44482b70306) (w 0x72e04181ca88af 0x1b0444f861f0ec9 0x223c0db88890152 0x128e22b88910d8e))) (q (q (w 0x1b0444f8bc70ec9 0x223c0db88890152 0x224c22b88910d8e 0x1a4c3c944a38946) (w 0x18fc13e86f11596 0xdd43f8868f020e 0x227c3a884850b9e 0x20d416a862b0eca)) (q (w 0x22242b1889d0152 0x115c44884a3036e 0x2224035826a8947 0x21ac22b8891036e) (w 0x187c449406b8946 0x1ac44f8765178e 0x22440db88890152 0x2a6626806b88ae))))))) (q (q (q (q (q (q (w 0xf8438b866d18e1 0x1d44035888f0b32 0x6dc44480a9113e 0x14c2035c4571122) (w 0xf0439340a9820e 0xac019821c836f 0x9ae15b88908057 0x2272154c1850551)) (q (w 0x22444448b5310a6 0x223c44881830fe2 0x185c5eb418384d6 0x10c444426b85aa) (w 0x79430489d68087 0x343c44742b7878a 0x1ac44385710b32 0x1fc40c1829b0306))) (q (q (w 0x221a14dc043113e 0xa6c22bc06b0786 0x29443f8429b9112 0x2254035888703ca) (w 0xa6e444886b0536 0x33a4082817118f5 0x8f402d82088947 0xb2c31081c5046a)) (q (w 0x60c33685448413 0xab46b487cc8ba7 0xa6c3f88e2d16e6 0x22242e9818308ae) (w 0x290a2ffcdb50ba7 0x43444e8b031b42 0x164c44d888f1b9a 0xf142ff806b110e)))) (q (q (q (w 0x221c44a85d3113e 0x174e3f8806b1112 0x115c34682ad0435 0x227c63786670b9e) (w 0xa6c2e986170086 0x10e0c188890fe2 0x86e44f89af0305 0x1bd404a814902c1)) (q (w 0x387c5218443199a 0x1b4c1dc863f02ce 0x2b5438887170d16 0x1594336859b1026) (w 0x10c41a84d90a8a 0x1ac443810d0306 0x86c6e6889d111e 0x5262c9889b113e))) (q (q (w 0xb3c71686b710d5 0x19b42cd871707ba 0x52435e88950a8a 0x221c0c18043106a) (w 0x221a021c89f00d6 0x3134021806b172e 0x14041f940438086 0x10e02187f080d7)) (q (w 0x5260868d831689 0x2cc405c84b50125 0x28d41d28271054a 0x24545528c188307) (w 0x2efa10dc2d50752 0xee45bd429b83be 0xfce1e6863c854b 0x199c2de860d0be9))))) (q (q (q (q (w 0x291c66144578d7a 0x10a25ac2ad05b2 0x1c9447b44d9946a 0x1516453887508ae) (w 0x1814346866911ed 0x132c2f345938c06 0x140c30a8ca48b9f 0x17d666580428ba7)) (q (w 0x10a2ffc5031c75 0x1c844e746118752 0x212451a839d0086 0x166c2a4463d86ea) (w 0x3c430946b78b2a 0xb544fd89a9065e 0x3c40fa87b0865f 0xc241868b251542))) (q (q (w 0x31d40ee831b05b6 0xd2401f8809021a 0x269460243098392 0xd244328a351a82) (w 0x2cb4232814a8c27 0x19ac04185fb0f62 0x26f430982cd03ee 0x21943018b8305aa)) (q (w 0x5ec3f2414b8692 0x27240348085025a 0x1c7448642cd8c36 0x20241058525062e) (w 0x15846c246ef807e 0xb5407584190332 0x38cc7088b470c56 0xd2443282eb1306)))) (q (q (q (w 0xfc49186ef116a 0xc2419788b481d7 0x2afa184c03f0392 0x7dc309432f807e) (w 0x387c40441f783fa 0x350407a882b01b2 0x318a377c03f10ca 0x20aa387c2eb1306)) (q (w 0xb345e8471d9c3e 0x34ac01381650822 0x2d143bb83b900aa 0x82c4758d0d0a62) (w 0x202408685df0692 0x1c6c30d89d2859b 0xcbc35e83e30cea 0xa0c15f82cd0ae2))) (q (q (w 0x1c3c45a86ef0496 0x7de01f886503ee 0x2d1449b85711be1 0x21940a586810292) (w 0x202408681dd1246 0x7dc075829f007e 0x184a0a5c6ef0612 0x52c45a81f303f2)) (q (w 0x3ae01f81f701d6 0x17b434b89fd0be1 0x156450a84708297 0x20245a3871c83ef) (w 0x28d479d8ba6859b 0x22d45a3882b10ca 0xb3445a43099012 0x1e7c4f28b6e859b)))))) (q (q (q (q (q (w 0x334c2f8432f9232 0x59c2e0812d00d2 0x36c18681ad065e 0x24dc07d82cd01b2) (w 0xbac19e8ac70662 0x202445a8b471056 0x14943e3811e859b 0x248c16681ff1b66)) (q (w 0x9bc18483df158a 0x220c45a833d05d6 0x7dc5ef890c8be3 0xcbc2e0814b0886) (w 0x1a40928c6d0be2 0x36c18681ad0432 0x20245a3882b01b2 0x2b1449182cd03ba))) (q (q (w 0x22d41ef833d05d6 0xc24441826f0496 0x7de3e387b08297 0x387a166c0f11809) (w 0x2d1c41588090296 0x3ac4499414b916a 0xc320a5c8b50296 0x46c5dd82cd108e)) (q (w 0xb32184c8ff05d6 0x2bdc19b8e4d0452 0x23fc28986c70612 0x22d419e82eb0296) (w 0x8a60828e1c8297 0x36407a882b1012 0x2cc401e81828613 0x282c09687e500d2)))) (q (q (q (w 0x100455083a710ca 0x20245e88167020a 0x52c441830b061a 0x8a20c1c14b0612) (w 0x2dec404422981b2 0x259c3d843098772 0x60c16d8308865f 0xbbc19741838296)) (q (w 0x3fc62d43098d62 0x12c450a856e865f 0x23fc51f844308e2 0x202428485130a9e) (w 0x1724255834a8a13 0x1424291434b8b96 0xc2c1d38037008a 0x1161668309061a))) (q (q (w 0xc26086857d0a59 0xc22030c60f00c1 0x7da184cb450a4e 0x72022c14b008a) (w 0x32020fbcaf11d1a 0x387403480d911a2 0x2024082816717ce 0x1a942b2882b0022)) (q (w 0x2a72284c0450296 0x20ac28481f70452 0x1140a588090aca 0x10e460641f78a26) (w 0x36407a882b08aa 0x2024292890d0732 0x7dc486839906d6 0x11440488830a4a))))) (q (q (q (q (w 0x7941848c5683ef 0x83c1a54229921a 0x3bcc16d86970636 0x1cc06c80db1902) (w 0x18448c812d0252 0x24340bf82291246 0x434137888311d6 0x65416143099012)) (q (w 0x202443280750fca 0x20240c188831756 0x440fb88ff0612 0x1042022c14b008a) (w 0x1f92161c8651832 0xb0c0b2818f1442 0x20ac07a830b05da 0x23fc086804517a2))) (q (q (w 0x2024441818303ee 0x41450540458296 0x23fa0c1c18f0fca 0x20ac07a810d06d6) (w 0x24344048e851012 0x1d47a6839883ef 0x24343f281f70312 0x300400741f79012)) (q (w 0xc2601889ac8587 0x172c3c0847b0861 0x83c34b872b092a 0x35dc29687770a62) (w 0x1cc037810d168a 0x7dc16c841680df 0x52c415818317a2 0x20220c1c8831012)))) (q (q (q (w 0x24da0fbc3b90e4a 0x104643283dd15d2 0x12562de860d1905 0x12541cc857d1a1d) (w 0x20240fb89230822 0x52c48681830772 0x2e5c47f41839106 0x20ac2b2818283ef)) (q (w 0x166c2b08dea8307 0x2e5c49b44118b2a 0x158455d8dea892b 0x149478945098ab2) (w 0x18403789188a4f 0x220c475857d025a 0x8a2030c10504de 0x149a037c8ff062e))) (q (q (w 0x8a6404812901b2 0x41411485091219 0x104469942299012 0x184505890d0fca) (w 0x23fc03784951246 0x220c08281670452 0x1860c1814b1012 0x1be229857f08e9)) (q (w 0x10a0a5c3d31cc5 0xb943da41838bd6 0xea410d841a8453 0xc5e2f28a1284df) (w 0x2e82208cc610085 0x3cc4b2449580ea 0x105c6fb868e81e7 0x2212284c2d90a0a)))))))) (q (q (q (q (q (q (q (w 0x22dc48089251e5e 0x2764020861c8a4f 0x153e313843919ba 0x18644558f2f1221) (w 0x30ec35086a30a9e 0x8b429145c185ee 0x15ec4ab8d5301b2 0x1f3c6088e86845b)) (q (w 0x2f2c1a5863f0312 0xd2e2dd8607000a 0xd2a2f2c3071741 0x3cbc1168101036a) (w 0x30ec29385c10d46 0xd143138619189e 0xd2e2088e3d12e2 0x149c1a5896b1a3d))) (q (q (w 0xd1430c8c4f1876 0x10443138e3d12e2 0xd2c4b5886c8697 0xd1430c8c4f0a4e) (w 0x104471e862712e2 0xab45048b688697 0x23dc0f28d6b13ba 0xd2c47a887514aa)) (q (w 0x30ec35086a30a9e 0x38f417b83ef0c32 0x12521a5c41112e2 0x18bc1328d0506ba) (w 0x352c6b58b690432 0xd760f281b50c0e 0x1a1c34782a71a5d 0x2c541a542a78806)))) (q (q (q (w 0x10241d5434b8c4e 0x1b2c35c88f68757 0xa9c20b44038c32 0x2da431f82ad06ea) (w 0x313c4008d4b1ad6 0x25c471e87ef0c32 0x91631382450fe6 0x3a2435086a30a9d)) (q (w 0x104417b87ff054f 0xd2c122834b1c7a 0x153c3ff434b8822 0x30ec12286a10d46) (w 0x210a122ce3d05ee 0x140c4e18c7300ba 0x313c58a8526892b 0xc4c3138e3d0c32))) (q (q (w 0x22da2f5c411048a 0x189c4b88c4f068a 0x120c50745eb8bd6 0x37a427084dd0ac6) (w 0x140c64e854d0ac2 0xd2c75886271152 0x5741ae8dee8be3 0x120c4e084e11c02)) (q (w 0x18642b1849508de 0x3274281854d0c4e 0x5762b08e3d07de 0x57224ac16f024d) (w 0x21da0aec627162a 0x2412303c10d1e1e 0x30f447986070c32 0x38f42f8815d0c0f))))) (q (q (q (q (w 0x17ac208834b048a 0x352c798882282bb 0x2f2c456424585ba 0x91675881b5048a) (w 0x186412285c111e9 0x9162b68eb1187a 0x340c4368efd1021 0x1bf42b6863f048a)) (q (w 0x25c461d840b0d3e 0x916758862702ca 0x3a9c680840b0d99 0x91617b82450356) (w 0x2052153c2f7054d 0xd2e0da81931e06 0x17045cb822d1159 0x1a8c4b883450c32))) (q (q (w 0x181c45445c19876 0x17045cb886c8bd7 0x208a2e0c971068a 0x2084408881506ba) (w 0x181e08385c08be3 0x21d447a835d0805 0x64c2f58607114e 0x149c1f783930be2)) (q (w 0xd1458a8619189e 0x22d2201c62712e2 0x220c48c892306ba 0x41c4fc891086bb) (w 0x186416e8b6911ea 0x100e2018627162a 0xd2c2f581070459 0x100c45588ad14aa)))) (q (q (q (w 0x313c29386a307de 0xd1458a86191876 0x17aa116c62712e2 0xfbc2f885c10326) (w 0x43430c8c4f0a4e 0x21b43138b1510ea 0x5344b88345045a 0xd74116886d05ba)) (q (w 0x313c58a83450a4e 0x91415389710c32 0x38f4313815d07de 0x189c627880a845b) (w 0xa0c6498a04848b 0x19045b48d3106fe 0x1ffc6a5863f0c86 0x200435086a30a9e))) (q (q (w 0xbdc36a86191876 0x1fbc31388030fee 0xd143f982450dfe 0x8b471e8971081e) (w 0x2adc6a5424582ba 0x340461d87ff0d3e 0xbdc12288091c26 0x25c420587ef0fda)) (q (w 0x576116815d1c7a 0x189c0ae8b150ff5 0x197450e415d845a 0x5760ae8410845b) (w 0x25344c981230431 0x3c3c1e780ff0212 0x3342091c1e513ba 0x1b5466b893d0562)))))) (q (q (q (q (q (w 0x7a45188296848b 0xa3e1ea828f0cc2 0x39da0aac1b502a9 0xb744ac831b051a) (w 0xa9e228846e852f 0x96c5158a1106e5 0x5341c989e0868b 0xd76285854a8697)) (q (w 0x11c21b9c33d0085 0x196a201c06700b6 0x32640e584370ef6 0x158c1a182d50c56) (w 0x214450d41cb8a06 0x10de25e865a8823 0x139a123c597048d 0x1fa2273c44d0b2e))) (q (q (w 0xe4c6be45278726 0x153e2b08b128a97 0x221448d80e31089 0x91a2e0c80b105a) (w 0x1b1c2a78247889a 0x17ae16783968a9f 0xf843a88cc9002d 0x113e2278dac8be3)) (q (w 0x181e203840f192d 0x2402306c1071371 0x202a307c8ff0936 0x183c30688090936) (w 0x11c06c80f70086 0x18fc13f865b04f6 0x1a343458ad308d6 0x16e40ca8a910c0e)))) (q (q (q (w 0x442818c7309be 0x72c2b185650be2 0x11e21d8b13089e 0x19044cd813306b9) (w 0x126c55c83d107b2 0x202c2c786d5127a 0x200c3fd87e90ffe 0x1f120e5c7f71012)) (q (w 0x41c5d5812d02de 0x10c19e8ac886bb 0x11ae4af83750726 0x2402303c06906b9) (w 0x11ae47f881d08d6 0x158c23586070395 0x30bc61284710c3e 0x10ec58984c3008e))) (q (q (w 0x11e2f885030aca 0x11a0e5c54d0b71 0x10a023c54f0ac2 0x654560846b9c36) (w 0x17fc2388d0b010e 0x389c2e984270852 0x3324250801d0042 0x153e28183e10ea2)) (q (w 0x11c40348bab1a15 0x8471384270852 0x159428184a1003a 0x126c31f8c408be3) (w 0x10a1aec82d06ba 0x2eac1ae4607901a 0x184235882a86bb 0x11c42ff806906ba))))) (q (q (q (q (w 0x159428185631b5a 0x2464433804286bb 0x18603088831246 0x26ac40888671041) (w 0x2b7c689835b0726 0x1b5449e8c4312be 0x382c406446b99b6 0x1842358043067a)) (q (w 0x2704290862b0c2a 0x13741ae842f0872 0x158c2dc857109c2 0x18626185650a06) (w 0xd7619e82eb1901 0x1f140838a0b1021 0xd7402180e308d7 0x18ac30f8d9501b2))) (q (q (w 0x164198460d82ca 0x125c71988d100b6 0x1f1c705898f06ba 0x3afa1aec33d05d6) (w 0x10a307ca0f0cd2 0x11ac58b835d1e4a 0xd762b2819502ca 0x104c179832901ad)) (q (w 0x9f424b8edf027e 0x196c03e8d41049e 0x10e428f84770a42 0x39a442e8ce309be) (w 0xb543b98e2d1c1e 0x158c306835d0686 0x6542f885650a06 0x17c42b2854f00c2)))) (q (q (q (w 0x104434f8a4a80c3 0x104c09e85df1832 0x310c19e87c71356 0xdd41ca83930086) (w 0x257c1dc83d906b6 0x20243f4858f127a 0x130c2b285630fda 0x180c005860e81af)) (q (w 0x35e06b880a8017 0x10bc21c8c9f0ffd 0x2174671863f1002 0xb543158e2d1c1e) (w 0x140c2f8806101ae 0x1862ac85650a9e 0xee406bc65d1605 0x16415683310d16))) (q (q (w 0x100c03a8471043a 0x6543de87d708a2 0x10c19e880d0f8e 0x140c21785c51e06) (w 0x2074424856311fe 0x4fe31f88750aca 0x1034338809f18cd 0x28a43de8401146a)) (q (w 0x6b419e880d0f8e 0x212466a8af90086 0x2734021409f90ea 0x159440e8849101a) (w 0x158c47f89010daa 0x164c69f8ce286bb 0x140c16a8e2d10ba 0x2c3048c528807))))))) (q (q (q (q (q (q (w 0x2e281840310ea 0x137c04388d1141d 0x23da201c50308a2 0x16c47a8e65013e) (w 0x11dc2178439010e 0x140c2b1840308de 0xb543c18e0e80b7 0x158c47f800b00b6)) (q (w 0x2e1ae81951202 0x23dc04f813f0935 0x18ac30f861511ea 0x23fc480800b0c06) (w 0x3322005c7fb0ac6 0x15642a4800b07c2 0x11ba005c04700c2 0x46c08c8af30852))) (q (q (w 0x84213846e80b7 0x16c0608529003a 0x14a202dc6c7133a 0x1b1c08c8a990182) (w 0x2bc42a0801c80c3 0x363a04fc6c70236 0x203420b804306ea 0x24f40ca82d90772)) (q (w 0x166409a87b7010e 0x1e9c21487a50ae2 0x18ac30f8beb0f62 0x158c02d8061084e) (w 0x16e04f86c70a06 0x16c28987d11cf5 0x2e023800b0d8e 0xf7c60c86571e91)))) (q (q (q (w 0x11e24783db1c66 0x10a04fc1190921 0xb645ba40c188fe 0x2e2b0800a826b) (w 0x260209fc63f1dd5 0x3ac022435d8686 0x2d1c3f4404591fe 0xac46aa40eb8086)) (q (w 0x257c1ca83810e12 0x46472643818daa 0x30a457d87f911f6 0xe043fd86c70a26) (w 0xfbc40180eb0b06 0x1fdc37f8043067a 0x2cca075ccd31012 0xe06175833d1b0e))) (q (q (w 0x31c1858e4f0f8d 0xbac19e83811036 0x21346918063109a 0x31c185438185d6) (w 0x23ca201c2eb067a 0x206c08d80631c82 0x100c59982eb067a 0xbac19e8381074a)) (q (w 0x387c5a3881e8703 0x23cc19e899101b2 0xe046c384038d8e 0x23ca1c0c7fd0086) (w 0x24f42b8858f14e6 0x361c2018b6d0772 0x3ac48687fd0702 0x3252075c0430016))))) (q (q (q (q (w 0x8c6209823118f2 0x3c5c04081191035 0x187c13f865b016a 0x664282868d0d16) (w 0x28d4206866f0542 0x2b1c11883a7074a 0x2ac423f8af71d76 0xcf4426890f07c2)) (q (w 0x20404f438185d6 0x9fc32d80b51e2e 0x1414346868b0c3e 0x2ac423f8af70332) (w 0x30641d283a7067a 0xa8c15081ff0736 0x1d4a040c1a7146a 0x19943d9876b0c8a))) (q (q (w 0x1b5c2f485ed099a 0x1bdc3798b8d0d22 0x3b0449b882d124a 0x7cc040892f11de) (w 0x28d47198283158a 0xbac19e81dd034e 0x2061d283a706ea 0x348c3638cb11201)) (q (w 0x2045638869105a 0xbac19e83a7074a 0x1945a840818702 0x8c204fc00b0102) (w 0xf8475d8ac71bb2 0x3ac040809f0d82 0x10c175833d0016 0xe5c30a80468103)))) (q (q (q (w 0x19da023c3e109fe 0x11c430a807b092e 0x2a9c282868b13de 0xf8432a89a50332) (w 0x54c2908bf303ae 0x2ccc6808413042a 0x2f6c5e9826f0436 0x20473a882f0752)) (q (w 0x2c021833d05d6 0x27e7ac81d88103 0xee21d803b0a45 0x3ae39081290ff5) (w 0x125c19b8c3101f6 0x54e355869f040e 0x3ae07d811b01d5 0x3ac5398d5b11e5))) (q (q (w 0x1a2c33b84e102a6 0xa0401d80910a0a 0x11c1ef8615013e 0x1a7c1ed8c191c66) (w 0x66201dc1650d52 0xec34780918a0a 0x30641ef8a2d1586 0x15b401f86fd07b6)) (q (w 0x1dd201dce330caa 0x161c47987fb16ca 0x11c01f803b0646 0x1aa434f83db1832) (w 0x38cc32a86fd0dc2 0xee04082f70016 0x11a44718d150331 0x34c42828d6f03f6)))))) (q (q (q (q (q (w 0xd0c31582931cfa 0x38cc60c86550076 0xee1ef83db0016 0x21344348cd30fd9) (w 0x11c57f803a808f 0x1ffa01dc00b07be 0x1f0a04fc7ef1a96 0x5940bb841705b2)) (q (w 0x54e01a849681d7 0x14a468584711532 0x15a4291855d15f6 0x3ac2d784e90a26) (w 0x1ffc66a8583085e 0xd740408cd30fde 0x1a2a075cd010076 0x138437186f91832))) (q (q (w 0x113418f85390d66 0x144c10284f301a6 0x334c40041ff8d8e 0x1b1c20881ff01d6) (w 0xec1ae8d010b7e 0x30d43bf8e5c81d7 0x68440788330862 0x6d42dd879f0956)) (q (w 0x202c492817310ce 0x7fc07588851236 0x20437686c70822 0xec1ae8ebf0b7e) (w 0x271448040eb9a02 0xfc47b41ff921e 0xfc66987fa842b 0xfc47941ff83fe)))) (q (q (q (w 0x2c07581ff0437 0x7fe2558d7a81d7 0x33544f28bcb0762 0x23d46a187fb0fae) (w 0x33409e428190ea 0x3362a98cef0ada 0x15b437e8721027d 0x292c066887511ea)) (q (w 0xbdc46e835d1a02 0x33439c825a819b 0x1a3c50b8d48819b 0x391c32a85eb02ca) (w 0x1b8457e89631832 0x1b1406686a70dc6 0x20400580eb0c2a 0x141405040cd8076))) (q (q (w 0xaac346833b00be 0x19ac100885d0d5e 0x28630a86c51736 0x21d447a87211dd5) (w 0x3a0c48240eb85ee 0x170466988771206 0x27c400413d9d7e 0x204005813d013f)) (q (w 0xbfc25582e6827b 0x38c0d089291bb6 0x20b42dd81b510ce 0x334c442891b124a) (w 0x19c477a8205026e 0xfc09e863f0d16 0x20418985050b6a 0xb1405081650506))))) (q (q (q (q (w 0x66209ec03b06ba 0x391c005813d0ada 0x340401d80cd04aa 0x4bc0258d7e819b) (w 0x20840bf80e31952 0x235c489890310f2 0x12ac4f28bb0827b 0xb8407185c91046)) (q (w 0x360443983010d32 0x203c784413f836a 0x16ec0bf80e30342 0x21f4438887b1022) (w 0x38c180413f827e 0x4fc43b881f036a 0xebc1ba8ebf027a 0x3aa09ecaff0506))) (q (q (w 0x1a1c2fd863f08a6 0x1854335820111ba 0xb141d782f7027a 0xb1405040eb95fe) (w 0x27e57f809f0143 0x20cc5d781e7042d 0x21cc6c084ab05be 0x1fbc3ff8801036a)) (q (w 0xfc47a413d9d7e 0x28409e809e827f 0xec376800b01d6 0x33457f828306ea) (w 0x1d44d9409f8102 0x1fec43a87d7103a 0x157400b40a1807e 0x2846b98119085a)))) (q (q (q (w 0x1a8435785050676 0x39a431d8ea30d1e 0x27c30f864d10c6 0xeb401d808105ee) (w 0x33457f82c5075e 0x355c706873c8077 0xa4c42c81f31632 0xb1401d83430c56)) (q (w 0xbdc06683af15fe 0xee00580470102 0x11e3cf899f15f1 0x2cd204fc69518d5) (w 0xe2c3ae40a1836a 0x3ae04f82fc819b 0x321209ec3990085 0x13344d5420182ca))) (q (q (w 0x9560da8f02842f 0xc3a149c27d0cb5 0x3c72150c2ef01e2 0xe1c4e742ab8ae6) (w 0x17ec257847685cf 0x77460f431f88ea 0xcee67d8a0101f6 0x1418c82290639)) (q (w 0xb7410642298626 0xf0c0bc8ca0841b 0xd762b6881c867b 0x3d2a1c0c4fd185d) (w 0x381c4414399802e 0x164031831e8737 0xe6e1cd886e863f 0xea645e838d1039))))))))) (q (q (q (q (q (q (q (q (w 0x2e405982730125 0x9ce6b288f28127 0x22f21ccc01d0731 0x33b21d6c81d17fa) (w 0xe4c37843af83ba 0xe4472186f087b7 0x100e1a6804287bf 0xa74125865b1931)) (q (w 0x27041178842853b 0x19da117c5030d1a 0x1f4468822f053a 0x366c63984dd0ac2) (w 0x18644b88563162a 0x1fa2117c6290aee 0x158c2b28bc106c2 0x32744ba81651d16))) (q (q (w 0x202c71e822f0fea 0x18b4421429d8aee 0x158c29f8b6a86c3 0x18b42818b1f0ab2) (w 0x15dc1b084330872 0xd340788a8286c3 0x4340cd8900869b 0x20b4071812701f6)) (q (w 0x1941a680430aca 0x1f43f387b7030e 0xd840348083010a 0x38f4466829d045e) (w 0x266445b419b8aee 0x205a0cdc5770336 0x10c71888a106ce 0xa7471e898b0aca)))) (q (q (q (w 0x2f020cdc9990336 0x66e0cd822f8ac6 0x13fc21a835f12d1 0x6de1dd81b6853b) (w 0xe7a1a6c3a70085 0x1ae4123435f89f6 0x251c26f89ea86c3 0x3b641cfc6bf0b3e)) (q (w 0xfc43a84118a26 0x29c2235c15d1102 0x88438a447f8ae2 0x220c1a587ee8443) (w 0x73c2f985be895f 0x47417782a10d66 0x1c4438a83dd074a 0x10c64584890aa2))) (q (q (w 0xc4c2d38831095e 0x14e404c846b028a 0x11fc28986bf0a7a 0x19043c8446b910a) (w 0x39c68c8a191a8e 0x1bdc34986d701be 0xe4c68b86f3139e 0x131453c447f85ba)) (q (w 0x12be1c9847f0de6 0x11ae2358cb110e9 0x131625884db1c01 0x1c4434586d3145d) (w 0x136e2b58e00899b 0x131426644dd8cda 0x15b426e86bf1106 0x157c4188bf7059e))))) (q (q (q (q (w 0x167426d44c59022 0x11ac40884c50b3e 0x3d5c43a446b910a 0x3b62235c46b098b) (w 0x2d8c70044db96e2 0x1376289856b0abe 0x46475d8c290f49 0x20441a580431806)) (q (w 0x1fbc26d888307c2 0x10a26dc86d09ba 0x136c26244fd9666 0x136e3548522898b) (w 0x11ae442846b0989 0x105c20c83a706a9 0x16e42cd87ac874f 0x147e42f875a898b))) (q (q (w 0x131626284f70f59 0x91e35f82470f59 0x302c13d8acf0085 0x1004202868b12b6) (w 0x19b41dc83dd080e 0x1eb40b285031992 0x1fbc262824710ea 0x11ac43b800b10da)) (q (w 0x5744408831110a 0x21d45578d88848f 0x2204005886d048e 0x2540b0440182ba) (w 0x190432184e70266 0x2c0c24d865d0cc2 0x158c43c887b1106 0x21f4438808b11aa)))) (q (q (q (w 0x21b4123850307ae 0x130c0ae88810016 0x150407d81650b2e 0x1eb455d81931022) (w 0x142c65f40958802 0x21dc66987ee82c3 0x3bea04ac247012a 0x23b41df44018b06)) (q (w 0x1184694896e88d7 0x3022230c44308c6 0xe6c49d44638c2a 0x21ba262c81110de) (w 0xf0c25144f7812a 0x14fe1b788848947 0x1c4a07ac0f50085 0x10a2a7c66f19c2))) (q (q (w 0x15f45fa42ef85de 0x21d40ae886f0fde 0x190437b4553987a 0xe1453489f48aef) (w 0x164e01f892a8b0f 0x16be0be80e31785 0xff4635825f1c05 0x2d9a0eac38303aa)) (q (w 0x17067138deb071a 0x171611b83050475 0x10a2f8c94b0251 0xc3402141c18382) (w 0xc2e1858042861b 0x10a1a0c3410085 0xc3c02143a5874a 0xc461888042861f)))))) (q (q (q (q (q (w 0x10a07cc2f701f1 0x3dc02140f181e2 0xc16182804281ef 0x10a1a4c3490085) (w 0x258402141c7838e 0xcfe19f80428be7 0x10a175c2eb0085 0x72402142ed85da)) (q (w 0x73e0e780428393 0xd620e8c1d10085 0xbdc1aa435985ee 0xd4617b835086ab) (w 0x74a1a9c2f706a5 0xbdc0ec41d385ee 0x76e17b81da83b3 0x10a1d9c3b30085))) (q (q (w 0xe8402145fb9452 0x183657b80428743 0x10a307c98f0085 0x27c4021461394f6) (w 0x187656880428c37 0x10a1dbc2f7076d 0x1f1c021462d974e 0x19164b380428c77)) (q (w 0x10a32bcc4b0085 0x2ac402146659842 0x19c660e80428cd3 0x1f4a33acca70085) (w 0x30a4021469385ee 0x1aae59680428d3f 0x10a358c7e10085 0x393c02146cd9bca)))) (q (q (q (w 0x1b8e6ac80428dc3 0x10a377cdf50085 0x37fc02146f19322 0x3b607680428df3) (w 0x253a21ec43d0085 0x1dc02146fd85ee 0x1c266a0804280ef 0x2372387cd250085)) (q (w 0xbdc706471b85ee 0x1c8664080428e3b 0x10a0e6c1cd0085 0x269402140cf819e) (w 0x1d4675d80428e73 0x10a0f6c2f703d9 0xbdc25c445d88ba 0x1d9647d80428973))) (q (q (w 0x10a2e1c2f70b85 0x348c0214325864a 0x1dee4e380428eef 0x10a3b7c2f70edd) (w 0x114021426f84de 0xa861508042808b 0x10a166c2cd0085 0xbdc79642318462)) (q (w 0x1e0e6b2804285ef 0x10a139c2730085 0x302c45340438b8a 0x115e22b88f68b8b) (w 0x1e4e1ce84091c49 0x38b44e582a30e11 0x4a4688806901b2 0x41416a8849025a))))) (q (q (q (q (w 0x229c0b28193103a 0x257c48042a38016 0x158c47f863d07c6 0xa8c20c841b06ea) (w 0xa8e16a800b114e 0xa8c1a483b90951 0x106e00588a70ff6 0x229c15184a90691)) (q (w 0x1c2643a87fb0016 0x23d41e68f2311ed 0x1adc280806b04d6 0xb5446788f9195e) (w 0xeaa035c28305ba 0x316c47b8617190e 0x335c6be83cf0c7e 0xa0c384806b1202))) (q (q (w 0xbc36c80dd0c7a 0x27dc4e788ff035a 0x106c20b83750ac6 0xb54467884911f2) (w 0x1fec151834905ba 0x1ae00588a710ea 0x5940c986d90b89 0x1fec151834900d6)) (q (w 0x3ada035c00b10ea 0x1b6417e428381ca 0x15e425785a88547 0x14379863508fe) (w 0x1aca1d5c3930626 0xc3a20dc6e705da 0x11fe37a81ad06ea 0x1ffa066c37b0199)))) (q (q (q (w 0x30e464444af92d6 0x1ace4b588088b53 0xa5a373c3d71605 0x273c64f837f0c5e) (w 0xb7417f81b90376 0x38c4b5882c8deb 0x39fc40546f58dea 0x1acc49b46f58dea)) (q (w 0x12bc48d46b38dea 0xe4c53144af8d66 0x1fcc1a588b48d67 0x12be00284af102a) (w 0x201c459896b1269 0x11fc2e644af895e 0xb8c36a8cc688ff 0x266c2c48e288b9b))) (q (q (w 0x1a6c17181e90266 0x190c32083190e3e 0x2fa4261800508fe 0x3ec291842f095e) (w 0x2f429485970a26 0x15944148807124e 0x31c1b589170b76 0xf5c2b189330daa)) (q (w 0x22cc1b889350a82 0x1842ac802106c2 0x383a099c01f0ac2 0x65c2dc447f85aa) (w 0x2142f9829308fe 0x10bc2578be9163e 0x165c28980fb0a46 0x14a41b0837109e2))))))) (q (q (q (q (q (q (w 0x31c1b58565017a 0x1842ac80210a82 0x17ce2b18561003e 0x102c1508d7900c9) (w 0xd5c04a81e50b72 0x10bc25785f30c76 0x165c28980fb0a46 0x1841b0837109e2)) (q (w 0xdac2b280bd003e 0x15640108541018e 0x2be22f9c5630ac2 0x18ee21782a1035a) (w 0x16e4205847f0e41 0x1b5450f863a8817 0x22dc4558d35116a 0x158c25781330be6))) (q (q (w 0xd8403080bd0aca 0xdac07d8a9306e2 0x31c00f8523085e 0x15842ac80210a82) (w 0x361c49141338a26 0x248c585895e86c3 0x2c0c13d8b94895f 0x230c1a481d70e7e)) (q (w 0xd8433a82a1095e 0x22b440083d70952 0x158c0998923124a 0x18400c80130aca) (w 0xdac54984f106e2 0x1504063801f0a46 0x144c2b085590042 0x11c45d681528027)))) (q (q (q (w 0x1b9c48c40198a42 0x139c1eb80d680c3 0x148c21d87c100be 0x249445688550032) (w 0x140c00985631246 0x165c549854106e2 0x144c3e886c7089a 0x1b9c41d888281af)) (q (w 0x375c190406180c2 0x2c0c55c83d107b2 0x22d443685bb0daa 0x18409b88ab102a) (w 0xc3c205835680c3 0x1944428f0f0e42 0x2202099c503116e 0x4cc03088b316ae))) (q (q (w 0x202c373880880c3 0x139c33c80610fe6 0x17c00c8b1f08ee 0x6c008804900b2) (w 0x15942b18525023a 0x130c61e85030026 0x150407d808b06e2 0x1b1c352844d0b2e)) (q (w 0x6606b85130fa2 0x1974666805f0239 0x165c2a080130032 0x144c3e886c7089a) (w 0x37a45ab8d0a8033 0x1eb437985c100b6 0x11bc5b5862b0daa 0x37ac214842715ce))))) (q (q (q (q (w 0x2a1c00e8e7b002e 0x159400985030032 0x144c2b185590ac2 0x330413385308027) (w 0x1260a486808033 0x4342e887030031 0x17e1328cfe80b7 0x1afc372859d0e21)) (q (w 0x35e616853880c3 0x2d9a099c013114d 0xc6a0a4c5610ab2 0x17520a9c1e30226) (w 0x78e21a864f0c3e 0x192c1c382031179 0xa4414687071202 0x1cac47b8b5d0f5e))) (q (q (w 0x268c015804d1ada 0x233c42488f9043a 0x30d416f82e10d2a 0x12ac4c988a70602) (w 0x6d46a986990b96 0xae43a8eeb0c16 0x74a132c2d50909 0x1754291804104f6)) (q (w 0x99e35086a31cde 0xe1c1c2835d11fd 0x13cc22884828543 0x17543de84bd003a) (w 0xba4356851503a2 0x10e4067862319ba 0xba631186d083a3 0xba41828e6f0d95)))) (q (q (q (w 0x74621c862303a2 0x1772174c3871b1d 0x104a0e4c6250392 0x187c7a24301858a) (w 0xc860ae88bc860b 0x2a7a1aec15d11f9 0x21d4364860908ae 0xa4414a89dc86c3)) (q (w 0x123c27c8092852b 0x104c0e08a2a8127 0xb541a484d9039a 0x264c0ff8af8839b) (w 0x7fe2dd86050b92 0x2b4055817b0119 0x316423d8c5d099e 0x1d8c39a878b0572))) (q (q (w 0x2f43948a190e56 0x21403e87d70f7a 0x6ec11b80690106 0x7340ff81ad0372) (w 0x7740f481eb0c56 0x18142dd819f12de 0x1fec45388cf1092 0x197445e82d50416)) (q (w 0x23633388f70cde 0x2ae431855f0a91 0x2b3447f814d103a 0x229c16e87fb0c7a) (w 0x17d4104825a815b 0x23447a80ad0692 0x212433686670cde 0x2902046c8bd05aa)))))) (q (q (q (q (q (w 0x194427488f31456 0x1884343868d00d6 0x1bbc0b282d50416 0x18ac50e40ad9092) (w 0x171205ec6f905aa 0x7041d2831101b2 0x1bbc0b28349017a 0x2b63fd80ad1092)) (q (w 0x1a343eb84e918d1 0x349a05ec62b16e6 0x2f20e6c57109d2 0xb7415287170ae2) (w 0x23403588f3015a 0x229c45e820b05aa 0x291438b406b8ff6 0x194416e8782811b))) (q (q (w 0x2072056ca2b054a 0x2340b2817f074e 0x229c34586c9015a 0x1a45c4408d8ff6) (w 0x6541d380bb103a 0x4142608a0b0fae 0x21d436487170d6e 0x23cc3fd88a70d16)) (q (w 0x171c2e4408d811a 0x1a64082822911ea 0x28ac152825d0ca2 0x229c47c808d0772) (w 0x1a3430188750ff6 0x1ada046c68b0c7e 0x1c5c0e688f30a02 0x12a42a28272815b)))) (q (q (q (w 0x41450587d70a0e 0x229c05683b907c6 0x23da056c8750ff6 0x229c4248c79096a) (w 0x2b404640bd90ea 0x1a02046c7fb017a 0x23dc1b081e5020a 0x23432e86670cde)) (q (w 0x22f4453806b10ea 0x2ac36c406b8ff6 0x2072046c7fb0762 0x16d4055c8ff0696) (w 0xe7405540ad959a 0x1f5a055c84915fe 0x1fec055808d015a 0x21d43048280811b))) (q (q (w 0x4bc108802a815b 0x2bbc05685b50db2 0x105c0b2808d11ea 0x23dc35886090156) (w 0xf8432e866d0cce 0xae3fd88750d82 0x2ac20b81650b59 0x80c36083e10d62)) (q (w 0x212401587170ae2 0x1682015c7fb07c2 0x19b405583450aae 0x2b5417886b11612) (w 0xac60c8c79059e 0x23cc36083e11092 0x6242d6402b8ff6 0x1e4a046c7fb0fae))))) (q (q (q (q (w 0x734559837513e6 0x20741f088490b6a 0x23cc0468571147a 0x32bc2b882c50ff6) (w 0xac33787130da6 0x23fc36083e10016 0xac125866f1b86 0xae03588bd0016)) (q (w 0x2ac3378b0114d5 0x1b0401582650dc2 0x22f4424806b07c2 0xae45e835d0ff6) (w 0x22f2035cae911e5 0x12c42b7408d8542 0x2b635989328157 0x15bc766864d087d))) (q (q (w 0x1fa427287c4817b 0x1f944d98808839b 0x1f644d987fc8407 0x9dc2d94209903e) (w 0x1a4101834b04bb 0x2f42ae8209039a 0x12c4281850509e6 0x11d4237806909d2)) (q (w 0x20520e6c61f0872 0x1b144c988b50d66 0x337406c80cb1946 0x6b42b785150aa2) (w 0x11cc22f8ef91282 0x169c0e68525007e 0x80e66987e88197 0x8262d989d5025d)))) (q (q (q (w 0x5940c485090f89 0xdd4101882d0412 0x20ac2888a63102e 0x10e469e87e91e0a) (w 0xdac06c808b0c3e 0x99606c86b28407 0x187c2b4855d0179 0x5fc104408b8116)) (q (w 0x994045880904e7 0x10e41b580d90406 0x1fea101c5a70c3e 0x80c36c881d04e6) (w 0x32e30f84390196 0x3c0a101c5630435 0x117c77c8265835a 0x243440f87fd08e6))) (q (q (w 0x9ce0658203039a 0x1a3213bc67d025d 0x74c010822709be 0x337401b827b01f2) (w 0x1a843518e6f0baa 0x1564281861f0872 0x21a140c8d10ac2 0x1dbc0ca8cdd006a)) (q (w 0x10e463985ff0b72 0xa9646885030c3e 0x258c01b80210851 0xae669e85bd1df2) (w 0x9de034808504ed 0x2be2dc80af0d19 0x33c406c8277010e 0x338c6398d3d0852)))))))) (q (q (q (q (q (q (w 0xa9421c861f0a06 0x15642b082810572 0x9de0e6827311a2 0x20c01a876f19b9) (w 0x14443fa42818872 0x202406c844f054a 0x10a413b8cf10042 0x23442ac85610502)) (q (w 0x10e469e820304e6 0x9ce06581cd0c3e 0x175436a863f07b5 0x29cc4ae86a1121e) (w 0x9de00985130872 0x25a2113c22703a5 0x9962a6856f04ca 0x187c140871d04ee))) (q (q (w 0x207c045890d06d6 0x32c13980130ffa 0xdac0638276854b 0x1842a5890e818f) (w 0x1042ee863f0cf6 0x2ac2a680c7093a 0x243440f82a508f2 0x9cc1b580130116)) (q (w 0x187c21c8d3d0196 0x20a45328934818f 0x2c5403080cb9266 0xc1423c85dd0cf6) (w 0x187c21c80350082 0x2574065427386d6 0x34f4139871d08fa 0x992065c51306d6)))) (q (q (q (w 0x74a132c0130116 0xdbc367848b053a 0x20a20e9c9690c3e 0x74c403893304ca) (w 0x2ac4b48479006e 0x32c2a685350ade 0x10e400984530116 0x22e06381cd0c3e)) (q (w 0x6b44148f03100d 0x1a22065c0c71266 0x137c7358d45044e 0x3bfc37e8bc50082) (w 0x32c2ae873d0c9a 0x201c0e6861f0872 0x32e04580c711fa 0x32c6e4834b1265))) (q (q (w 0x31c21c88071052 0x66c1338c3a818f 0x1a12065c61f0872 0x137c06584730c9a) (w 0x1864735845f08d2 0x10e40e6808b018e 0x23442b7408b8c3e 0xbdc356807d03c6)) (q (w 0x170c25c8cdd0e7a 0x187c21c808b0022 0x10ac27987d48023 0x34f428b83990d26) (w 0xa9a045c61f0872 0x822063c01d09e6 0x11bc28287c90312 0x3bc21487f91036))))) (q (q (q (q (w 0x34f40458cdd01b2 0x15ac2af80c70aca 0x22e21c861f0022 0x157c04582810609) (w 0x4630f84390022 0xe64063843d092d 0x15ac66e855f0d5a 0x33c30f8d3d01ea)) (q (w 0x2f2045c4390022 0x124424b846f0a06 0x33c30f8d3d0852 0x2f604584390022) (w 0x31e06384ff151d 0x32e21e86ad0c89 0x32c21c80c70179 0x1ff205ec61f0022))) (q (q (w 0x2e742d941cd84ba 0x1f6474e887683a7 0x13a40e681d3103e 0x41c08288a683a7) (w 0x156404581d283c7 0x2a3c2828cdd01b2 0x34f430f80cb093a 0x145421c8011019e)) (q (w 0x1a0c02141d3817a 0x17403381d30392 0x34f4065849d151e 0x2f428a8cdd019e) (w 0x10e21c861f0022 0x4bc0b78b9d0fb1 0x11d403484e9039a 0x3642ac808b0086)))) (q (q (q (w 0x2a3c282851519ba 0x34f406580bd093a 0x10e430f8011019e 0x145c28a83988023) (w 0x284c1b189528087 0x3942bd810d168a 0x18240f2804880bb 0x1a843994049821a)) (q (w 0x1fe44c387c880cf 0x2f608681268117 0x32e31c8ead1c45 0xfe20e4c57b0659) (w 0x365c27b41cd88d6 0x1fbc009887501b2 0x2abc12384c483a7 0xdcc43742099b12))) (q (q (w 0xf4156830d1502 0x13e405980b90126 0x87a01ec2eb1022 0x21f4437839b0482) (w 0x24e4088b8d10e2 0x27404984d90c59 0x24a01ec831007a 0x1a4436803d032a)) (q (w 0x59c10480e101b6 0xfc70f8e1b1756 0x74c3f785651022 0xf600988751b12) (w 0xee4664895f1109 0x21bc1cd818107f2 0x362401f80951022 0xf43e5801310ea)))))) (q (q (q (q (w 0x21da01ec7ad0aca 0x24e3f7803d047e 0x221204ec5830db9 0x24c43a840109ba) (w 0x254437803d10ee 0xaa42638d4e8167 0x2e637986d70b66 0x62c05988110736)) (q (w 0x21c43f7809510de 0x2ce376803d10ee 0x21bc01e840110ed 0x1044441403d812a) (w 0x24e04988750166 0xf6049803d1109 0x24e01e8c3d1101 0x158c4418b050a7d))) (q (q (w 0xf4440815d10de 0x21da049c09310ea 0xf444080930aa6 0x24e02a874c807b) (w 0x27da04ac3771e19 0x1e1462c40b384be 0x1dc438387530d22 0x2e4c1428d8a81c3)) (q (w 0x74e5fc85d68303 0x1464ee805112b1 0x240401f815d1269 0x69418742098026) (w 0xf046ea42278352 0x2fc52f89590e96 0x2f3a003c2dd000e 0xf344ad40bf8e56)))) (w 0x483 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,1491011),(3,2150187977402165231815292388286483),(4,2679109),(5,123708011634809),(7,19949194611137382822494212),(8,229),(9,1843415),(11,119860593524869),(12,70126220505419381507285014),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,17593863946245),(21,140202094542912),(29,1144053406526529657),(30,1376296),(31,16979533911),(33,14161658060),(34,76170222711481077169332276),(35,97927455969281793736343561),(36,38387859348748908074704921),(40,34088551882759),(45,70126220505428727356121113),(46,314466089639593440526574231573),(47,468429893160804397),(48,140203706245335),(50,17047003262),(51,1148548762098712766),(53,8265105185166896586777),(55,8560329699924936769672),(59,1139503625396551732),(64,106115153993780),(69,44131105681782117572444168),(70,963875879145414709),(72,123159329382556),(73,262464748901864310168371920935),(74,35738087759892),(76,1108007568553951367),(77,4422080338314117699579800034803847),(78,8523620411),(79,563009331411722291),(80,4612172464368526991401),(82,5839020087),(83,1004416529646256264),(84,51682885550105),(85,1135030266031120540),(86,9298275971831456571412),(87,71939646569752613035843721),(88,17613609744132805676119706132193386502),(89,270246217769164845),(91,71334297995526437392851089),(92,37782510828580774923730973),(94,3209981184398831288328),(95,2804215883863232135172),(96,9408839382824301903924),(97,9683608126280673479743481142049248843134893465606),(98,391843405895991315),(99,127557980160135),(100,35738288988177),(101,123615875086331373792002073),(102,15089999660526313381934),(103,13154541620),(104,15369691157),(105,1108003719927685270),(106,631423777164660360175984369734),(107,609137834401373061459521863817),(112,21103725760616665366321801553984733228),(117,4612172442925298786324),(118,846777895552704564),(120,10000425012),(121,14094147717),(122,10537312308),(123,10000310324),(124,702643465285042229),(126,1787965337627713540),(129,68177841807427),(136,3210012722241076428825),(139,391843407506776071),(144,2398355985746165424149),(145,2576128494387962280986937770975257),(153,123707272642614),(154,8301971688004395319432),(155,7181353014),(156,8080498149338322731155),(157,1148523470914871417),(158,8412152194057900466201),(159,1139536064412590180),(160,5839020054),(161,490930293943975942),(164,123708884123712),(165,2068969206700267034382850647465988),(166,562979093835128857),(167,864776896872185889),(168,9408979023550479835298),(169,30239925542919),(170,2535563674272599466825920662413334),(173,391851654716334102),(174,2040001),(175,52231030382612),(176,4501446956782230888501),(182,727940178934492593807220351012),(192,4685968447862754123823),(193,77078282130749906077515828),(205,16711950505),(206,544992186539229222),(207,544996034964398118),(208,36573806527539157284364295),(209,1148544913740587177),(213,16980418723),(215,562979093835259945),(219,14352044306644888641580),(222,10773132750418941878293),(223,10773348923201055662084),(224,95119098552372),(227,92919806599220),(228,572017632325853206),(229,123709756670112),(230,122106193817080500771586080),(231,125905692565556),(232,1121522215658635316),(233,71335183677961895243038854),(234,562985691106353184),(235,1026915284316102788),(236,1026913085091250229),(237,1026915284114505781),(241,117659958190103),(246,864759856120029237),(247,30830818381368988665061396),(248,10847144912193109417993),(251,1135024762365378615),(255,299612623073407133235145809926),(256,88517196308560),(257,139102583201888),(258,16980230240),(259,1035923583082487942),(260,1144053408674095230),(262,2398355985748178935849),(265,544994385696464934),(266,1139537163924217958),(267,4095636590562067726380),(269,1139533865389334624),(271,1182057924753260983506807394971399410128404484),(272,77078245480477022478573590),(274,16040190086),(275,103365032968244),(276,32038821863774984626946052),(278,9298203973619302105199),(279,16711950460),(280,5172492351217253351113412259659828),(287,6510272537),(288,47832715681845),(289,140203303493808),(290,21104029996758604189170456233704349749),(292,1806001728584532012),(296,70126220757660545743331415),(298,4612140911129562161177),(299,631419243840500862888850063522),(301,102266259734690),(305,3837377657284981891077),(309,1148544912532709545),(311,9334921797191058325556),(312,105016045478050),(314,309514329593235973809168154656),(316,1513262806210969616),(319,138554371768461),(321,238718270792998917),(324,292764215905853465),(327,4685941425712012869679),(329,1135037413527748797),(330,61026586763311),(331,17614360195764928077464281604348329988),(332,631425288912419899384035377314),(333,3837170492802037260324),(336,963817603619856437),(337,7895909072372584849458),(340,37782510936674313209126941),(341,53332421566486),(344,563017030140936269),(346,127008022208544),(347,549710361891531115279700910121),(353,2109534022582507853443204684857350),(355,102266460979345),(358,1134989028707237940),(371,562985691240636436),(372,563005483121025065),(373,12282388532),(374,12550823988),(375,12013690932),(378,1033125767164584837124),(381,1000287590675154024491852832804),(384,869299194305118383),(385,5755942663878540451868),(387,29140346839060),(388,32039854985043497856811029),(389,846777896961998900),(390,828760198978109492),(391,846774597487591476),(392,846777896022474804),(394,562985691509088288),(395,314470321470447071964445335577),(399,8560329701575210754183),(400,136903559659584),(402,127008962437172),(403,572025876515299353),(407,144296838723706290810476723457673614516228),(408,855785096552431766),(412,69823350931481),(413,4706091023448653364388929567383605),(414,563003284097785909),(415,101717107875892),(416,136901614297140),(420,106115288604724),(421,68723033743385),(422,106115556941876),(424,864792845495894069),(425,1116998273120780341),(426,1116994424628641845),(428,1116998273120665653),(431,76473265886179324631203985),(434,247727118711201797),(435,562980193548083225),(436,8560329705974398378119),(438,8523364137141049639047),(439,2089209),(440,17114521807),(441,106115288719412),(448,1044958823239434373),(459,127557107581101),(462,869298643609600157),(463,1148557007630516431),(464,851275997957562420),(465,2213847997219260760069),(466,106115557072948),(468,7896071240446439505981),(469,37782510923150869070675997),(470,7896071240446574043222),(471,1148545463832068135),(472,436871705521192977),(473,139100905906228),(474,1135012671562997812),(475,1135011021691519029),(479,14905541226988472623148),(494,1148524020670759074),(495,563017027187785773),(502,139650796011693),(505,1182079702824703346368350418865063192680374276),(511,9408884439711967797410),(512,8523620417),(513,136901614182452),(517,321264441935337648682135856598358944677940),(525,9408947487359112798260),(526,80273342496835),(528,17614360255194815450199050153248342034),(530,9076622340864584368191),(531,887298196832829572),(532,896305396087570564),(533,950348591616016516),(534,124804368744580),(536,178125984538628),(539,138554371768492),(544,436884902144081945),(548,1468220762757849094),(549,1468229558850871302),(557,53330676473904),(558,74356022284786945529905204),(559,1035945575865442438),(560,71333966048710348304605285),(561,140203236532400),(563,2150098843603716468584700197396484),(575,129757473153193),(580,9298167939327006572692),(582,15053020595190753755202),(584,923326993851793540),(585,140204243116195),(586,112602086654484488),(587,932334193106534532),(589,8523849836),(590,986377388634980484),(591,3210048751038498021398),(592,119860593524899),(593,4612163436276135419929),(594,140204712624301),(596,34088551882777),(603,89618586804285),(605,2150098843603716459575852614696964),(612,69827377635407),(614,77078097870495646051860605),(617,38387453479846891496267846),(618,127008962699430),(620,869298643609600052),(621,16845930644),(629,436900846069088273),(634,7637744768020833730696),(638,846777896961876020),(647,1148544912331382946),(654,1108009767845380243),(655,2150098843603384418175927833501702),(659,702630265440608280),(660,981902929958592674),(661,468430991934496847),(669,122060220711062),(675,549493036985049138),(679,9408965512754483560623),(682,9076816020391130185906),(699,68726255362108),(703,1040449724644516002),(707,562985691106222100),(710,2039991),(713,68177841971287),(724,9076766472547482501255),(725,6510272577),(727,292763115857354777),(730,869299194304897169),(735,15436906723),(742,2576175535806227546357594753228844),(743,4058752127208774164559),(745,1148544913673560226),(749,139103590449315),(754,262462633281675482617090310160),(757,127557107720365),(759,4058752127206894788649),(760,7084252339174329466900),(765,846777897297674292),(771,869295344269393972),(774,1148524020133707828),(775,828760199582089268),(776,139101174472756),(777,623979815286658157105034461236),(780,2040039),(781,1139514621251829812),(782,1022420481855488052),(790,869298094457651252),(795,140204712845475),(802,14093951028),(803,4575283477618826264620),(804,14499438108649850052614),(805,1639378441399271468),(811,6789203555527171481652),(812,1139537160501665897),(813,1135037413527748780),(817,13503588686185123004494),(818,81922609283100),(820,9408708773485896532020),(824,9408978994413287260212),(825,9408884439714182652111),(827,1144045712428351662),(832,4058752127205888016406),(847,14429495348),(853,896305396288897076),(870,869296436532379672),(878,8523595835),(881,1031427681043161140),(884,15504023589),(885,1144052860663316666),(888,1112492474402766900),(896,562985691106394148),(902,1076430138117963838),(903,16711606324),(907,140203706269886),(908,4058752127205888040982),(909,139103723774005),(911,69822679662617),(912,68915560921586090655121460),(913,3837386691973973729321),(914,463904850170945561),(915,1751958533056086060),(916,1823994134176776196),(917,1842008532686258180),(918,69827377504309),(919,19948751844240868136501252),(920,69825498636343),(923,680061137596874760),(924,103366442246196),(928,5111741693215523052954646894534697),(930,3219749),(931,3252517),(936,1148524020133584948),(937,1769972931565568044),(938,14646976032994075500562),(939,1783483730447679532),(940,990388907281733631615105925138),(941,1819512527466643500),(942,1842030525603495980),(946,81922609283096),(947,139102583545977),(948,14352044320389790793794),(949,14499618272979467206722),(950,38388006936217796808704025),(953,1044941228771451043),(954,6510329881),(955,609124836751513567388557918260),(957,7932928714642998607924),(958,3252549),(959,3318085),(963,3252551),(964,3318087),(966,14942340130748496445506),(967,178125984538633),(968,14610298737421724516418),(970,58830852235300),(971,3318097),(972,30239925518361),(973,74961592138865116760277112),(975,544994935452770340),(977,80273342496875),(979,1026900988382969956),(981,864771401797632064),(984,1134987379439861884),(987,1143994578694602878),(990,963850593599782998),(991,819735405523927094),(992,1035908187637710950),(996,657604719426961424),(1013,9408974512256620175567),(1020,80273342496792),(1026,4612122903329531928601),(1037,1008886589873487968),(1043,3579060193706555678737),(1049,31435797894589808457883654),(1051,1035953266741813289),(1053,495452590638030889),(1055,631423775873361286408464285858),(1057,127558449922184),(1061,563007134804353069),(1063,8560329707622524969126),(1067,454893802491289620),(1069,4685968447862754230310),(1070,15503843504),(1071,14942159953224739758086),(1073,15369609392),(1075,4464575992129231691817),(1087,722988418740655753939327975428),(1094,1134992872366907445),(1100,819750800968704151),(1106,571992889958408224),(1112,144296838723706290810587421937615168020501),(1116,7932955736241568268438),(1117,2150098844208105591415721020260358),(1123,68723436593188),(1130,15503966423),(1132,1117012568181407864),(1136,906210194384796718875747663942),(1138,8486321985118030757917),(1140,1116972980930379896),(1144,3911173669917072728105),(1156,391843405828792327),(1167,32947139744644019507281964),(1172,184665178854596613),(1174,69823350833177),(1180,35738154885152),(1181,35738154885149),(1182,69827377741886),(1183,69827377741879),(1185,609136323133165828765366542398),(1188,69827377766455),(1192,140203706269907),(1194,69825297047574),(1195,51682885394454),(1196,34088551882774),(1199,8523849788),(1201,135255434215631),(1205,69822679785497),(1206,373834506756661273),(1207,495453140528439366),(1208,2039992),(1209,13540387581146570522690),(1210,16711614633),(1211,139103590695108),(1212,1062963875161890992),(1213,833201119059836952),(1214,127008023134358),(1215,178128199131140),(1218,140204713017532),(1220,572024229194113079),(1222,8486529217774857560160),(1225,30240126828564),(1226,609124836788429574634028155030),(1227,53332622835729),(1228,16711606441),(1229,262470492037476332793191841836),(1232,572008833883758630),(1233,3837377660034230853670),(1235,968383332164452484),(1237,4095636594410358423596),(1238,32039854985043497856811012),(1241,238706724847099912),(1242,1148522920622260386),(1243,69825498669118),(1245,17114800312),(1247,982950687764323439362969903122),(1253,869295894495019144),(1255,32989040254996),(1256,454896551270359060),(1261,15570935944),(1263,454892702778163205),(1265,105007051849766),(1266,3837386660635610390535),(1267,572008834085085206),(1268,69823350833184),(1270,8523620384),(1275,32989040255012),(1280,571992890495377446),(1281,436884902009765913),(1283,463922444504588329),(1285,22541666271249),(1286,130857454665901),(1287,9298230997419579539660),(1289,4685909891719534927897),(1291,14026547232),(1292,1787965337157812228),(1294,9298230997419579277484),(1297,314473645979557527896218501152),(1299,68727664648261),(1301,140200686117036),(1305,563007134804615245),(1307,71333560125763489279221905),(1308,262462330902642123870004674578),(1309,69825297104947),(1310,53332622417945),(1311,391858252256043033),(1313,391851654649405465),(1314,14966071328),(1316,247720521641435143),(1318,81915763957782),(1319,1139547607807819828),(1321,1148557009711120574),(1323,30240126844950),(1324,463918594066161671),(1326,47833453633555),(1328,62870636653085369849487502),(1329,68723503702036),(1330,69827377405981),(1331,1126035161940942995),(1334,35737819324454),(1335,572025876515348512),(1337,135254830145686),(1339,238713322386694149),(1342,139653077254172),(1343,14430011540),(1344,562985690770677785),(1346,130857454641328),(1348,4058752127208035762198),(1349,69825498578969),(1350,72241914774010535626440844),(1352,14362534021),(1354,127008694296791),(1355,391843405828882440),(1356,118210789040275),(1357,9150553435095270719608),(1358,14094540948),(1361,131400163057689),(1364,314470321470415540720478142508),(1365,468430991934283783),(1366,139653010940109),(1367,69827377684535),(1370,563017030409093165),(1374,262463237633904823839481896966),(1377,9334921797192467628192),(1379,9408708773487305965734),(1381,9408947485158948569250),(1382,140204712960188),(1385,130857253478576),(1387,127558852305022),(1388,1148541614467629206),(1389,9408979012556504391863),(1390,2804215865172004241414),(1391,69827377741871),(1392,51682885181459),(1393,136354543026296),(1395,1148541614467727558),(1396,69825498374169),(1397,1008892084880941089),(1398,4685864843627626668057),(1401,7932987261437885997188),(1402,140204712845519),(1404,468430992873914404),(1405,118211594346631),(1407,1139516821281816738),(1408,1148553160883159219),(1409,69827377872958),(1410,69827377684545),(1411,9297978754048064987190),(1412,1148539963052490914),(1415,9408947485154249990166),(1416,69827377684542),(1418,16712007895),(1421,140204712976574),(1422,12396648918378955243585),(1424,463926289976598566),(1425,1148547662855143593),(1429,68723839262749),(1431,68726725025845),(1435,2150190453584585897409895756611588),(1436,1148557009710866622),(1437,14647012062339038109700),(1438,572010484829118496),(1439,47832447107091),(1440,6510305312),(1441,69825297047577),(1442,423386197419933721),(1444,98530332310453589293457414),(1445,34088551653395),(1446,69825498669088),(1447,1783494176277905440),(1450,1004372540053184550),(1452,468430992672219143),(1453,1148554258850832504),(1454,262474118076966323544475885574),(1455,936862535100989575),(1456,572025878461554743),(1460,454896551404675113),(1467,21103644601263457654040081686669410348),(1468,9371914363979785339006),(1469,34088551858201),(1470,16912310332),(1471,14905446628855839596585),(1472,13758783636),(1473,9298194966416557285481),(1474,29139474259987),(1475,6571768138067424754081498210271257),(1476,15944596504584),(1477,8389099579),(1478,8389091357),(1479,9408965508355497582782),(1480,968374535534575763),(1481,69827176046639),(1483,8523538487),(1484,571992890025566240),(1486,85771571437601),(1487,37480722203628425615786028),(1488,32038895664264827462058000),(1489,860239211713191958),(1490,32039854998555396720312336),(1493,47830702170120),(1495,4575283464424686755886),(1497,127008023117960),(1498,2150098845719594947859730302967830),(1499,122105418783588687242666013),(1501,9298127387684947132540),(1502,35737349513248),(1504,16913473660),(1505,292763115857379348),(1508,31435871794158843229233184),(1509,486445391383175204),(1510,3837386691975785865248),(1514,9408708777329153187864),(1515,1148545463832150192),(1516,486445941273698372),(1518,10469777495),(1519,69825498636320),(1520,8523702366),(1521,69825297129531),(1522,140203236507838),(1525,74357129229031411410845828),(1526,468430992873545735),(1527,1044943978355630216),(1528,572024229395554336),(1531,9408839394919600980130),(1532,108312969494662),(1533,68723839295520),(1535,69827377766462),(1539,81915763957768),(1541,30238717452308),(1543,968382778045628439),(1545,1144020420103487504),(1546,70126220825214540153864254),(1547,53331481591825),(1548,106115355779234),(1549,1026890540740436033),(1553,562985691710226461),(1554,114362498031749),(1555,69826371084375),(1557,609136625549358428175966994566),(1560,968375087236694163),(1561,16712122552),(1562,468429893160902701),(1563,140195182403647),(1565,2040054),(1566,2040023),(1567,572025879535558743),(1568,1071986468787331217),(1569,69827377872990),(1570,981893583572369541),(1571,69826371051545),(1572,1148555360443285679),(1575,17114800360),(1576,3837386693622905561120),(1578,463906499438460975),(1580,98531513050719486512644174),(1586,140202431144134),(1591,140203236532443),(1593,1035950524204638342),(1596,1148544911525945506),(1598,8560271147081996943384),(1599,572010484829003801),(1604,135254360244374),(1606,6107619353),(1607,292758717542432797),(1608,16712007863),(1609,2576128491667288936085707345477676),(1612,129757943177392),(1613,53332421566496),(1614,15101313184),(1615,544994935452770372),(1616,562985691710398496),(1621,436878302859436054),(1622,436884899660742676),(1625,47833118089224),(1627,69827377520690),(1628,1139548160517480621),(1629,140204511650014),(1630,562985691240636445),(1632,423386197419933718),(1634,4685936901221664596009),(1636,140202833731774),(1639,4686035998007800373303),(1641,8523620377),(1642,463926291520200745),(1644,544991084745760809),(1647,8523251547150365376678),(1649,8818588628804915822788),(1650,8389353532),(1653,262463238002848709763678806038),(1655,15503909014),(1657,571992890830938160),(1658,140201759989950),(1659,69822679760921),(1660,571992890495352854),(1661,571992890495377430),(1662,572010483352510493),(1664,1139536612759666850),(1666,571987392802971689),(1667,727940178971584252433408524294),(1669,119860593524760),(1672,29139004497942),(1675,68723033915437),(1677,4685909891719199383577),(1680,69824827367449),(1685,252559716987521837668862312452),(1686,68723839320093),(1688,9372008966515296960686),(1690,8486529194685113376822),(1691,53330676531260),(1692,69825498456124),(1693,139653010940110),(1694,1876131),(1698,1071984268623061157),(1700,1008926177124515936),(1701,486445391383273513),(1702,122105418783585388170838045),(1703,53332622712861),(1704,122060220588179),(1705,454892702778335252),(1711,69827377619015),(1712,391847256133115929),(1713,69824827506713),(1715,15089914069593136472110),(1720,436884902143983641),(1722,127558852304982),(1723,3800452665381587591193),(1726,69827377856572),(1731,12684615805),(1734,53332152950839),(1735,563005482785480745),(1737,571983915489803958286568579094),(1739,47833118089236),(1740,906210194384828244073138995238),(1742,562985690569449504),(1746,3726535066004918345748),(1747,454899300049461268),(1748,563017030409134125),(1749,127558449938628),(1750,127008694124740),(1751,127007553274052),(1752,69826371108911),(1755,13825712261),(1756,4686036001857030864941),(1757,140203236311206),(1760,9408695262138332397718),(1762,1008926177124458592),(1763,572025878663061551),(1765,1783483730917580844),(1767,119687567144360529008975916),(1769,1148526767771533336),(1772,1107989974287311011),(1774,140204511649982),(1775,1148555358832697527),(1781,1135026966690889852),(1785,123709957873809),(1794,14905446628856040955950),(1803,102266461036706),(1805,47832312815641),(1808,572024230267854903),(1813,8486529200182671515712),(1815,454899300049502253),(1817,869299743725289634),(1819,631419546145666184945985667229),(1828,15503482966),(1829,1148540514956050595),(1833,391843406298685460),(1834,1062963875161702575),(1835,105559626539072),(1837,58337681405931764137042065),(1839,69826370846771),(1842,15503843494),(1843,9408956494009484279928),(1846,139103254085660),(1848,14631444613),(1849,129757943013552),(1852,722987208486467894123423760388),(1853,15101182115),(1856,175654130839355399),(1858,436871705521209361),(1864,67625804152854),(1868,1026913082138239000),(1872,9408979015856448528546),(1874,571992890830938144),(1877,2150098845719558045365482201071620),(1878,391835709717291015),(1879,9408884439714383716527),(1880,16711688375),(1881,140204712763580),(1882,292749920375586836),(1884,85768417058849),(1889,9371981942711529709673),(1892,1035953266741813272),(1893,1035953269560516713),(1897,307042075775556673538286297134),(1899,2150185501824687082370019671310342),(1901,9408979002109734609058),(1904,139104864895072),(1905,16979877916),(1906,122105418783588687511167017),(1907,1107986675685154966),(1908,4095636590559383044100),(1910,454892702778236933),(1911,16978771992),(1915,3800484196078147936288),(1916,15504023716),(1919,139104865599608),(1921,562979092895604761),(1925,436896996167753753),(1926,32989308690452),(1927,463901001746030614),(1928,1002757728392889523761355890709),(1930,8522967767039405907993),(1935,69825095983126),(1939,1062972121566273712),(1940,950363987329343654),(1941,1144041864137384101),(1943,3800421122591875735577),(1945,17614319630945720700304928369056727044),(1946,3578961113414436593686),(1951,562985691240636452),(1959,16948995716527066676862577939511820292),(1960,139654956302364),(1965,1008876141962518593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728058 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2024123cb050fe9 0x197c2c584d284bb 0x97440542658992 0x44764425d807e) (w 0xd601a8a7e84cf 0xf8401d8eb1100d 0x9de5ff87fc84e7 0xa064048b111015)) (q (w 0xa043fd801304ed 0x202c13988090772 0xb1c51b427387c2 0x15c41918a7284ef) (w 0x1fec49e830b0d8e 0x1fa4175825d01ea 0x1bcc1ba838d070e 0x1bfc13987f50772))) (q (q (w 0x177c133425d8daa 0x118c69b87fc8503 0xa163f68e991c2e 0x187214ec3870022) (w 0xcfc0d181c106ea 0xa741928e99050a 0x9cc3fa83b904ce 0x202c3f689b507ca)) (q (w 0x9dc3e141a384ba 0xe84371803d0192 0x73e32887ed039e 0x1ff43e18507016d) (w 0x5940bc8175055a 0x73c1c383f907ee 0x2de69687e90ca2 0x28c112859b0999)))) (q (q (q (w 0x15e53080bb00ae 0x1ff43e18507011e 0x5940bc8175055a 0x34b43f483f907ee) (w 0x1ff4283805682eb 0x1fa4047816502f2 0x141c0c88056839f 0x9e202bc7e9011e)) (q (w 0x15c3fe85b31466 0x73c62880cd0f42 0x1ffc69688030f86 0x20040ba83e5016e) (w 0xf9c3f689b50346 0xee412e880b0d82 0x195a02bc2730fea 0x1fa41f387ed067e))) (q (q (w 0xb1c02b40b785d6 0x2dc01e80c90f86 0xee46968175070e 0xf9c36082730fea) (w 0x202c3f689b507ca 0x14146a2405784ba 0x1f0c07a830f0c2a 0x2dc1ba803d0192)) (q (w 0xee469681750fd2 0xf9c36082730fea 0x202c33387ed136a 0x15e02b82eb04ba) (w 0x26d402b838702e9 0x97440586c107ce 0x9cc3fa83b90fda 0x2de2298ae680af))))) (q (q (q (q (w 0xd42064c19b0079 0x189c36586d10d76 0x4ba0bac3ef0416 0x74409e407380e6) (w 0x5d42b188f30ff6 0xb7415082a282eb 0x266445389750806 0xc840ba803d0ada)) (q (w 0x3345c98b9882eb 0x2d343c6848d039a 0x33636a818d182e 0xf20c6c02b1201) (w 0xd341884191847a 0x207c0b487d88347 0xe4c37b4169973a 0x157429080c6839b))) (q (q (w 0x73e11c803c818f 0x32ea0e8c9cb0079 0x8962cf86730d4e 0x9ac30b84b31a92) (w 0x1844268c791646 0x226430042398cce 0xf8c1f086a70a86 0x11645f28cbb12a2)) (q (w 0x8f635e86670b3e 0x18411e850f1a91 0x8e642686670472 0x22a447981151745) (w 0x32ec11c857107c2 0x31e442e8d490dca 0x352211cc84d0a1e 0x31e45428bd719ea)))) (q (q (q (w 0x8e438986e5109a 0x330211cc6670d7a 0x185411c423d822a 0xf041dd84668473) (w 0x110c0ee849e84bb 0x99e08685f70bf2 0x290c18e8443075d 0x43413380670772)) (q (w 0x2632033c6bd0cce 0xf7420b426b8022 0xa1632a8cb884ef 0x388414ec4d11355) (w 0xa150c6951476 0x12c1fc85af050e 0xe14097812907fa 0x2b6c12d400381c6))) (q (q (w 0x194c33785bf0086 0xbc17a40439636 0x26ea025c95900a2 0x15943f442a38682) (w 0x5ae0bc87fd02d6 0x5aa0bcc5650ff9 0x3ae4575416b82e2 0x20a40be8806854b)) (q (w 0xae601f881c854f 0xb163208a27193d 0x94c6ec813b07d5 0xbd6009890e858f) (w 0x50a17bc03f114d 0x219c4c980ff0212 0x4f40da8d4b1e1e 0xc16009881a8287)))))) (q (q (q (q (q (w 0x1fe429287c10286 0xf461e88e90f4e 0x1b0c2298c2a8287 0x10b418981430c2a) (w 0x187c0e989768287 0x50e21681430c9a 0x39ea0e9ccd50279 0x102c345832389c2)) (q (w 0x1c8418783570812 0xc4c0d48a9701b2 0xcb669e86c90a06 0xc8e62083231be5) (w 0x1f2419183570769 0x196c0aa832d00ea 0x1b2469e84330f4e 0x2fe401e841d0f46))) (q (q (w 0x1bb41898427049a 0xc72191c7bd021a 0x7941b787b7078a 0x18640ae87c1107a) (w 0x1ef4086832310c2 0x3322191c427007a 0xc8c3f6432d8276 0x574474800b0f7e)) (q (w 0x1ec421c865b08fe 0x4c213824d0ac6 0x2c143de424d8866 0x109c126883d0026) (w 0x332409d88e88647 0x9342138e7b06de 0xc8c2b18864849b 0x936213824d0f6e)))) (q (q (q (w 0x62c001856d0045 0x10743d182d5107a 0xc8e213824d1036 0x94c191862b1a61) (w 0x2be40dd8c9f0c7e 0x1e9c21784270f82 0x15d45f187268647 0xd163258b9f0f52)) (q (w 0x2f341a284a70b65 0x21921a2c18b18a2 0x1da191c4270646 0x9a401e8323068a) (w 0x16ec64f8af903a6 0x10bc20e87a30f82 0x1ef431b87b70f4e 0x109c432824d1036))) (q (q (w 0x196203bc4271c92 0x219403b86031aea 0x35d47654077884e 0x392421343238c06) (w 0x1d84672876a868b 0x314425b83fd0576 0xbc395435d8316 0x4b4097848d01fe)) (q (w 0x11b43474361969a 0x69c5fc82d5046e 0x14e21b1c4270c56 0x118443486bf1c96) (w 0xff41ae82ad019a 0x20f40c584b7179a 0x18fc320843306c6 0x74c5ec8269007a))))) (q (q (q (q (w 0xd143e085bb15f2 0x10743d180770646 0x93440d8427085e 0x1de3de85130f4e) (w 0xf2066c6291629 0x206c21780cd03a6 0x18643e087a7049a 0x109c3de807710c2)) (q (w 0x109a03bc4270fda 0x2d345bb40cd8fda 0x8fc03b41d397e2 0x1de066824d1036) (w 0x3ec0868dc11071 0x1dca066c1a70352 0x10e403b424d869e 0x9a6363842480ef))) (q (q (w 0x23a41ac86c7058d 0x4f40a18c3d1072 0x96429285631036 0x1dc2ed803d0fda) (w 0x158c63f881a8287 0x21843138c4f0f6e 0x1fb441e87bd0ece 0x1efa0a1c7b10286)) (q (w 0x1c43ab88b91676 0x1f2461a83b906b6 0xab416b83fd1ae2 0x4bc07d8069046e) (w 0x62c20e87a30252 0xd1606c8a7e858f 0x16ec0c58c51058d 0x11342b484a0858f)))) (q (q (q (w 0x206c281855b08de 0x23a41918345058e 0x39243158c3d0f82 0x1e9c0d381a50352) (w 0x1ec429280770bb6 0x6a60a1883d0fda 0x124c25083e91671 0x96412986b50ad2)) (q (w 0x346c0cd881a84a7 0x26643df82530f6e 0x6a43de876710c2 0x1ec43f6883d0286) (w 0x66e314824c8287 0x1a41a280850115 0x69c0d28077046e 0x66c474876705aa))) (q (q (w 0x50c31585631036 0x3e453f408b8f62 0x176c01f8767027a 0xf42b1881b00ee) (w 0x574430419b828a 0x22c3fc8ee30336 0x302a045c1430f62 0x10c20d87bf01c6)) (q (w 0x294c566898504b6 0x1ef435f81511892 0x5fc0ae88e9007e 0x15b4142802307ba) (w 0x125c215842d0dbe 0x1ec42b1881b0116 0x1efc3638bea8087 0x127424b85a315d2))))))) (q (q (q (q (q (q (w 0x1edc2b1881b0116 0x1ec401f87bd0086 0x10c0ae88d88087 0x22c248849d092e) (w 0x124424e84971a16 0x1ad43db40438116 0x1eac1028c7f1876 0xfc46c87f90086)) (q (w 0x125c24e84910f62 0x303c2f841438116 0x62c2148a7f01b2 0x158c40d808b0ff2) (w 0x1dc2b680430f56 0x10e0a187bd0f62 0x3402045c62b0079 0x18d40f641438356))) (q (q (w 0x4d6283813482a3 0x1dda0cdc3e30601 0x3b9c4ca41a985d6 0x7b6317891e8357) (w 0xc22126c41f1359 0xa2c0c04253883e 0x3ae1c380ea8303 0x238212cc34b0ed9)) (q (w 0x141c05742858c0a 0x9962228264815f 0x682118c1a70461 0x18a401e41a18b76) (w 0xb1e164803c8517 0xf2164c2cb0079 0x70401e41c38386 0xafe15f803c8383)))) (q (q (q (w 0xf2165c2d30079 0x188401e42d385aa 0xc0630b803c85ab 0xf2184c3470079) (w 0xd2401e43438686 0xb5e16b803c868f 0xf2160c2c10079 0x1fc01e4085810a)) (q (w 0x1e603c803c80ff 0xf203ec07d0079 0xcfc01e41c7838e 0x7ce0f9803c867f) (w 0xf20fac1f50079 0x7ec01e41fd83fa 0x7160e2803c83f7 0xf2041c0830079))) (q (q (w 0x8ac01e42238446 0x7e60fc803c8457 0xf21a4c4030079 0x8cc01e4235846a) (w 0x8ee11d803c8467 0x81a01ec2370079 0x82c0eb42078416 0x76610581d883af)) (q (w 0x21a11bc20b06ad 0x82c1ac40878416 0xd561058354869f 0x2ed2105c20b06a1) (w 0xd461fd83f904c2 0x17f21abc2d30475 0x301c53f435983f6 0x2145f7435b80ee))))) (q (q (q (q (w 0x1a41ad435d8116 0xd743e4818908ea 0x22c6d58d490ff2 0x1274248842900ee) (w 0xb542ec435b892e 0x27e04f870085ab 0x15cc15486650a45 0x10740c585ad0af2)) (q (w 0x206c03b80430856 0xd8e00887a68553 0x7641ad823f0f79 0x12742488d0b0022) (w 0x76640d81a5092e 0xdae3608b010665 0xa5614a81e90bd1 0xd621b1c60b06c5))) (q (q (w 0xc8c1ad43598d8a 0x10a42fb43998a4a 0x1edc216866715ae 0x1d43ce82788737) (w 0x27942188add0efa 0x15c446a87c110ce 0x2840da86410b5a 0xd8c53b80110f4e)) (q (w 0x30f447480430ff2 0xd84224828484f3 0x2f340ff87850f66 0x1f240848649182e) (w 0x16ec3df812f025a 0x1f041a18069010a 0x35d43d38235007a 0x22c0d281a70646)))) (q (q (q (w 0x1e8c20e835b0022 0x30f447487f90a4a 0xe7201ec27905a6 0x5cc01e410983e6) (w 0xe6a01ec7f90f56 0x2f3413a41a58602 0x33940d287c10b76 0x76416a87a70732)) (q (w 0x9e439687b70d7e 0x169c01e818b070e 0x10c2168077083a 0xc143fc8c3d11d2) (w 0xf470d87bc807b 0x8e2b280230ff2 0x69e071838714c5 0x1fe20ecc3430831))) (q (q (w 0x206c01e87bd047e 0x28645a740238046 0x3ab453b88bb01ba 0x1af40d2403d870e) (w 0x21c63980ae834b 0xd2423c8ce308de 0x1dc31389710a06 0x1eda043c6190046)) (q (w 0x5743d5836f199e 0x21c40d40af8086 0x1c3a043c525015e 0x23a404387bf0046) (w 0x21c61e87bc810f 0xa44150408791d2 0x2be18c831d05c6 0x9e628980770a45)))))) (q (q (q (q (q (w 0x16cc2638ce504e9 0xe3433282788543 0x8c20e85ad0542 0x206c3fc818b0086) (w 0x2043d542798026 0xa86011808704f2 0x4143798571161d 0x5cc15087bf0b5a)) (q (w 0x1fe466987b70d7e 0xa8602180131036 0x3642a182270851 0x16b408281290ae2) (w 0x5cc28987bf023a 0x1fe466987b70d7e 0xdd401180131036 0x8c4563411d8542))) (q (q (w 0x474175837307c2 0x334c3db82a106ea 0x8c009881b0ff2 0x1eda08ec2790f56) (w 0x2e5c3de41a5834a 0xed42144227823a 0x1efc040833f06b2 0x1f040d28227844e)) (q (w 0x10b430183630c0a 0x21c01180430dda 0x1bb421682268463 0xc0404380230086) (w 0x93443f4227834a 0x2040b587aa849b 0x4bc13cca970f7e 0x1fe401181bd0052)))) (q (q (q (w 0x6f6043811d0f7a 0x11c129827915b9 0x93400081bd15f2 0x1e343b487490ef2) (w 0x36e401187a3083a 0x99436a82c50b76 0x10c11882270f82 0x1fe4043811d0f7a)) (q (w 0x2b840868a388003 0x1a74330852d127a 0x42858c270b0a 0x8c3d186d51b72) (w 0x8c411387c10b76 0x4743de80430ff2 0x47464687bc8003 0xb1421041bd8ff2))) (q (q (w 0x1f246d5881b0312 0xb9451f844306ba 0x1dc3d186950d36 0x89c3e081bd0116) (w 0x1ef408680870086 0x30a126c7f9023a 0x6247298c1704a6 0xd746d587c91036)) (q (w 0x1e8c20e8443088a 0x6f4045802300ee 0x93418d81e91556 0x8c411387c1021a) (w 0x30e08e87bd0ff2 0x134416289730509 0x30c5448e910a62 0x6f43d1841d021a))))) (q (q (q (q (w 0x8c411387c10002 0x4743de80430ff2 0x36ac1544001810e 0xcfc3d583b50852) (w 0x22c00087bf0102 0x1fe402186ed00ee 0x4743de80870046 0x1fac22f8daa8003)) (q (w 0x30c11f881a8187 0x10c3fc86ed00ee 0x1b041cd811d0f7a 0x1eaa061c7bf0f6e) (w 0x8c08f860d1966 0x47e3fc811d0f7a 0x33425b82ab04e9 0x206c1548ef70276))) (q (q (w 0x10c3fc8023083a 0x4043811d0f7a 0xcb422f40cd8f56 0x4ee08e80870852) (w 0x4ec2388069023d 0x1eac0b580cd0a06 0x30c30a80810f82 0x21c01180770f6e)) (q (w 0x1d62061c7bf0f4e 0x1e34649850b15c2 0x1b542dd8265058a 0x10a2066c2490eb6) (w 0x1de03b8dad1cf6 0x206c2bd8b3d0cc5 0x1f04362896300ee 0x36a43ae87bb019a)))) (q (q (q (w 0x1eac0b588a514de 0x10b43d1841d0102 0x4743de87f90046 0x1b543df8001010e) (w 0x1de3d380c30086 0x30e6bb8c370639 0x33608681e51076 0x199c35e861504cd)) (q (w 0x421680cd0f82 0x3363fc811d0f7a 0xf147108da9015d 0x3c543e040af8daa) (w 0x1ef406687b70092 0x1fe40008087023a 0x1ef430a805a823f 0x16e3e087f9023a))) (q (q (w 0x2e1a09dc6410935 0x190c42581b10ef2 0x162c09d8c930ed2 0xf3c02d8c271886) (w 0x1edc024811f07aa 0x8c40008077019a 0x1ef402187a3083a 0x1e9c3fc8087023a)) (q (w 0xd1c02240018022 0xb4c04581908087 0x16e42718dea8093 0x65409a85610396) (w 0x140c03480750fca 0x24342b2882b1756 0x24cc021880911fe 0xa417f40439782)))))))) (q (q (q (q (q (q (q (w 0x47202dc0e50256 0xde01b822b1862 0x38ca03bc34306ad 0xd0c0e78cdf0386) (w 0xe141d18002819b 0x4760be800381c6 0x96a08fc3470825 0x2b1a09ac2c90582)) (q (w 0x68a09dc1fb0686 0x178c52b418981ea 0x68e34b810d147e 0x250a0dec03f1011) (w 0xcc419b83b90d5e 0x1b140fd8d9301f6 0xbf401781be844f 0x1d4c1bf82df118e))) (q (q (w 0x70c119422b8e8a 0x15642b08d0a8387 0x182c13180be8463 0x13c029812a817f) (w 0x13cc2a68d4880a7 0x3522124c46f09fe 0xf840ec424d98ca 0x1a7c067881a83b3)) (q (w 0xbcc2aa852884a7 0x14f440d8c890b7e 0x10ec2198af30afe 0x144c57d86c7109a) (w 0x15ac2af8d4884c7 0x8e611c88be84cf 0x242a13ac67f00c1 0xe7c102427986de)))) (q (q (q (w 0xa162898393121a 0x197434c89e3171d 0xa860f285ef0e46 0x11c2037c30100dd) (w 0x35242b484330156 0x1472154c37118ca 0xbbc24484530b7e 0x269c3558011040a)) (q (w 0x213432282a908aa 0xaa61b885130d7e 0x319429c8dc50491 0x22c1b885130d7e) (w 0x10cc232824c8493 0x2744481424d86e2 0xa1607182850022 0x94c22a80591911))) (q (q (w 0x1afc12682850557 0xb5414282a885ab 0x9341554285903e 0x26a126c6bf0552) (w 0x397c5bd409b89e6 0x98c12942a987ae 0x96c17880cc84a7 0x73c16382bf03b6)) (q (w 0x33618081fb0476 0xada0e7c10f1d55 0x94a0edc1e516aa 0x94e2898afb0022) (w 0x81a01ac0390069 0x4646188335053e 0xb240c8403985e6 0x7ec180823a853f))))) (q (q (q (q (w 0xade30589a28557 0xce01980311325 0x14b215fc37f1e19 0x20fa163c52f0996) (w 0xa2c36842c98d82 0x190c0dc85c885ab 0xbc626b897885cb 0xbc427d8f270a85)) (q (w 0x8640368ba085e3 0x2af406f84bb1346 0x354c14d838f06fa 0xb747768b69036a) (w 0xa6e01d88a880db 0xb240d58063040d 0x66c1698c19059e 0x6a20d5c3e10826))) (q (q (w 0x6a61d284d903e6 0x3acc30d84b10a9d 0x812103c6df0ca6 0x816486821b15ea) (w 0x11e20d5c3430355 0x16d210dc08b0106 0x7e403b42c987c2 0x8f2167c07d0116)) (q (w 0x70411a423d8afa 0x19bc0f9836a85ff 0xc6e0088b82860b 0x246a0cdc3b70335) (w 0x22c73943238022 0xd5e0b98c0a865b 0x208a14cca0d0531 0xd66491880106ce)))) (q (q (q (w 0x8400e80170001 0xbcc07c8b80802f 0x166c2ca8016803b 0x5a010c561193a) (w 0x1c5454686e5097e 0x158400b40f98e2e 0x332438b859506c3 0x283c27085a486c7)) (q (w 0x72e2b085b90396 0xc321b5c1c10bf5 0x46c3bd4399838e 0xdaa1cdc33f03f2) (w 0xd421b5c33f0766 0xc4c00283c3020a 0xe7e5e1832e86a3 0x24741d0c17106a1))) (q (q (w 0x6ac182839c8747 0x7b4075430587c2 0x6fc04f40eb857e 0x2fec6e581ed0e8e) (w 0x305c07580e503aa 0xa1c11587610576 0x62c0ea8a0307f2 0x1904597409f870e)) (q (w 0x6842248d0681d7 0x70414f41bf8b76 0xca4138823283db 0x9c60b988088457) (w 0x8ea14fc2cb1cb5 0xb2c042829f0212 0xfcc1ab41098686 0x64215fc2dd16f6)))))) (q (q (q (q (q (w 0x2fdc0e2865101ae 0x218c00b859d0a32 0x1afc04582d30486 0x2d413f868e81af) (w 0x28c0cc8505010a 0x22c169824301ae 0x1a3456980908147 0x19a426c866f143a)) (q (w 0x2461d2834d0c22 0xe0428d831f0855 0x2a5422980b715b2 0x1841128016816b) (w 0xc0405a40b78cce 0x81c0308016816b 0x20c0d240d795ea 0x2a1405b41a580fa))) (q (q (w 0x2de16986670602 0x3a402581b70e75 0x52a003c007005e 0x1e64013812d01ba) (w 0x5cc1ab84a9020a 0x4d417f402f85ba 0x7ec66f83e5136a 0x12e18082eb067e)) (q (w 0x3a61fd8ee507f1 0x14ec35484430541 0x202209ac6bf0a7a 0x4d20a5c8cb0742) (w 0x83209acf0f01f6 0xf0c0ef8959039e 0x54e16e815314da 0x8a41e683d30ead)))) (q (q (q (w 0x24141928902836f 0x7c20e7c6090c16 0x6d44d1821d051a 0x118c30a829883bf) (w 0x7c628186671bba 0x81e45a83e11195 0xf210ec37f1715 0x62c50181d5055e)) (q (w 0x31541cf8cac807b 0x5a112c18b05ba 0x15a457a82298aba 0x2e61c680b88487) (w 0x89213fccbd103d 0x62c1b289cf06ee 0x5400d8000844b 0xd2c40a4015803e))) (q (q (w 0x20ac65588088037 0x248c4b78918803f 0x2e60c280b88533 0x8ce15680690465) (w 0xa8648383a11151 0x542af856b0a51 0x20ac446893a8597 0x24e217fc8b51196)) (q (w 0x205c40a83871d72 0x1bcc06a88e4863f 0xe4c75c83f90772 0x345c5c6829681ab) (w 0xb744e780e701be 0x35445088c51186 0x356002831f0726 0x354454827f117d))))) (q (q (q (q (w 0x3ec22182cb05fe 0x144c35f8a730a72 0x6c3f940d58486 0xee414c89590037) (w 0x1b9403087150cba 0x3ec29484430596 0x4453983970a72 0x3541698acb0116)) (q (w 0x5412185130d7e 0x1c173406191aa 0x1e3fa8f3f0172 0xb2c177851d0911) (w 0x14e42df89a70d56 0x356008869f0132 0x5412185130d7e 0x18646a806104ff))) (q (q (w 0x44715833d1a69 0x18413582430636 0x14a43728220852f 0x17ac29c8d3501f6) (w 0xa5c565801114e6 0x18430185130d7e 0x18646a827f002a 0x207a00fc01f1219)) (q (w 0x234c45f87fd0006 0x6640b481d9142e 0x11e42828e7104ea 0x8c165843b0106) (w 0x22c04c85391aa2 0xc4c09b85130d7e 0x150a001c52500c2 0x54289845d0d56)))) (q (q (q (w 0x407b839882d3 0xcfc1cd81690232 0x18400180c105d6 0x2d2001c0150d7e) (w 0x4c0014061802a 0x2d609a83588007 0x30645a81351245 0x90c06080b50035)) (q (w 0x14e441b82cb0006 0x144c35f88d50022 0x2e43f440b58006 0x205a05cc7f70fea) (w 0x1ffa060c82105d2 0x3041a587f505d2 0x3e41ba8a628183 0x14a406c804113b6))) (q (q (w 0x377c37284db006a 0x7c0608acb07c2 0x3ec01182cb0876 0x29cc04c85391aa2) (w 0x1afc05a83710022 0x5412180030a26 0x1afc46a80d48007 0x2e2200fc0150a26)) (q (w 0x90c00f4023820a 0x2022001c0130006 0x88c19a401f8ad2 0x6c1dc801d1b82) (w 0xb2c3f48cbd1a5a 0x86c4ed846f0a6e 0x1fd4045843309fe 0x167400b86bf003e))))))) (q (q (q (q (q (q (w 0x5a00dc0030b3e 0xc2cf859d003e 0x4421b832c803b 0x1bb4169808b0bd6) (w 0x167400b801b003a 0x36ba00dc0030b3e 0x15ac3f4401d88a6 0x443ff8d8f0726)) (q (w 0x167400b801f0036 0x53a00dc0030b3e 0x2ac2d4401f9d72 0x33c07a8765134e) (w 0x1a7c2b48433153a 0x166428986bf0036 0xc2cf859d002e 0x2914001401b802a))) (q (q (w 0x1f6200dc01b02e6 0x1a4042881f1366 0x9243fe89db0596 0x5c2cc801b0116) (w 0x106001859f0b3a 0x5c3fe856b0509 0x166400d859f0b3a 0x932020c0410006)) (q (w 0x167c00d804104ce 0x4da001c0030b32 0x6e31a86311c42 0x9cc14f81770f85) (w 0x1063fa897b0fe6 0x28ea042c1f315fd 0x266a04cc2db04d2 0x3aaa055caa91b62)))) (q (q (q (w 0x34141e2820d00a2 0x1ae414586ca816b 0x33e67e89348183 0x279a06ac3090da1) (w 0x159c48240f981f6 0x53e4b588a0826b 0x2362098c13102c5 0x58e069853d0aae)) (q (w 0x25ac0b4c2431269 0x8340a68932841b 0x104a0a6c82905ba 0x541a18331010a) (w 0x19541788efe810b 0x1b1c16980851c66 0xd7a042c0150a26 0x83600a8eff0df6))) (q (q (w 0x104c71983290385 0x21454d807f041a 0x66400a834305a6 0x1fe00a83431586) (w 0x24d40ec819b0145 0x1fc49982cf14ca 0xb4c0a688b30686 0x1fe00a88071052)) (q (w 0x2162b5855f002d 0x28e1bf83910ead 0x24d40a6c3710109 0x66e03f880712d6) (w 0xd0c36380b70609 0x36dc3cd40b7802a 0x70e289848f155a 0x10ec24c844d1889))))) (q (q (q (q (w 0x2e420eccdb70106 0x2a6c043816301de 0xb3c28981c303b2 0x66c45986c7016e) (w 0x2bd477f407f80fe 0x2de2c38932810f 0x1fc46480cf1215 0x33c04380b6819f)) (q (w 0x201c03f88c901c6 0x15b43968932816f 0x2dc414814d126a 0x3bfa03fc07f1192) (w 0x41445986c701a6 0x2de289880701f6 0x14a40698c251535 0x22cc363855d1dfe))) (q (q (w 0x14145d989211e1e 0x49c03480750fc6 0x5fc289807f016e 0x15a440380e31216) (w 0x38c05680151052 0x34ea056c8071052 0x144c3638a7301a6 0x11c40348126816f)) (q (w 0x36dc21d844d09e6 0x22cc05b80fb1536 0x53449a817312d6 0x33e056890b100e) (w 0xb944638b370431 0x180c03489210b76 0x13cc2378c45003a 0x36dc21d8499089a)))) (q (q (q (w 0x25ac45980b71536 0x245c49a8933036a 0x249c008814d0ada 0x33c06e80e511ce) (w 0x7603f8807015a 0x136203fc01504b5 0x5430340ad802a 0x33e00a89b4816f)) (q (w 0x143a069c0150c35 0x5432b4163802a 0x70e00a8c188337 0x31e2106c0150ce1) (w 0x54294421b802a 0x88e00a8e368443 0xffa121c0151db5 0x545844249802a))) (q (q (w 0x96e00a857e849b 0x9ba12bc01504ad 0x542e94267802a 0x9be00a89a684d3) (w 0x6aa13ac01504ed 0x5408441ab802a 0x9de00a8ea08213 0x8aa048c0150121)) (q (w 0x54037422b802a 0x33600a80cc80df 0x6a213fc01506b5 0x5406b41a9802a) (w 0x12e00a804a81af 0x125200ac01503e1 0x4c00e41f180ea 0x6445fc8842803b)))))) (q (q (q (q (q (w 0xa1604580010106 0x43e089810f1431 0x1ff200ecc3d0039 0x69406641138026) (w 0x4ec17981a58686 0x71412b413b8dfe 0x4401081ca838b 0x28f441441cb8a06)) (q (w 0x7447e857d100e 0x15f43ba880684af 0x2ad214bc01d11fa 0x30fc04e8aa90722) (w 0xd9c45942998daa 0x12643758a66853f 0xa141f0832b0cee 0xd0c1678413046a))) (q (q (w 0x92c127827b053e 0x16fc219865b0526 0x442b1893319c6 0x1a3464c85651052) (w 0xa5c485850305a6 0x201c00e808b1192 0x92c42e8ae28497 0x232414b890b05a6)) (q (w 0x159448b882904aa 0x242c2b189330022 0x242a125c807052e 0x7447e85630afa) (w 0x9566d2808a849f 0x20a412781a71265 0x23f20d3c8070496 0x242a127c01d0afa)))) (q (q (q (w 0x69c12782858aca 0x93e12b8ee0834f 0x42c093804f0a65 0xfe41e4896d1dae) (w 0x69c49388e7126a 0x38c1258385054e 0x23f400889171052 0x1faa027c807003a)) (q (w 0x20a4071824b04aa 0x201c0088917049e 0x2b8c12b890b009e 0x942027c2571216) (w 0x2c14499410b83f6 0x13c14b8284824f 0x1b0459c8efe809f 0x12941218efe834f))) (q (q (w 0x24ca0d3c1a7019e 0x5d447f42438ac6 0x20c03e800082eb 0xb74717899a8107) (w 0x13c00e83208497 0x13c3968174849f 0x240212ac01d049e 0x741458255189e)) (q (w 0x4447a4255809e 0x9546c7801d04af 0x740278175070e 0xc5c660424f849e) (w 0x2284086857b0392 0xa160ae804e84ab 0x313c35d814f1199 0x13c14582850d96))))) (q (q (q (q (w 0xa161278aed029f 0x24dc4878f351ea1 0xa2c627824f021a 0xa5e142804f029e) (w 0x21407584c30495 0x326c416891b0782 0x3c2c0088ca1062a 0x53c497890f0316)) (q (w 0x13c1b7824f000a 0x93a075c285052e 0x92e0a7818b17be 0x22a4125836f116d) (w 0x29f2075c04f01d6 0x8bc027424b81c6 0x92c173422f81d6 0x53c1458c4f15da))) (q (q (w 0x8bc12780eb009e 0x158c5828bc0845f 0x22dc0a7824f0497 0x8bc027828b189e) (w 0x13c14580d501d6 0x230c79788a081ab 0x93c027861902ba 0x25c402740eb81aa)) (q (w 0x35407583ef0416 0x1ffa06ac04f0b1a 0x2e5c40540eb8022 0xdbc00e80d50ff6) (w 0x16343f9401d809e 0x13c06a801d029f 0x13e02e81ee803b 0x248a02ec12105f9)))) (q (q (q (w 0xae441540d5842a 0x33ec07f80b48243 0x179c04985e8816b 0x3fe0f983328127) (w 0x24da105c56311fd 0x56449e4215807e 0x55e097812b02ae 0x8be4538003116d)) (q (w 0xdc1b486af06d9 0xb4c1a18077046a 0x23da01bc1fb0602 0x23fa03bc9250006) (w 0x22d211ac9370006 0x149406a804f0216 0x190c6be404f803a 0x30fc483424f8722))) (q (q (w 0xc45e42858c62 0xc4874297919a 0x8fc482429f91e6 0xb7445842a78472) (w 0x19841ec8b028573 0x144755805c8597 0xb7414783c519f2 0xcba02ec0dd01ca)) (q (w 0x243a173c2dd18aa 0x24ba102c01d040a 0x23ba178c8f90006 0x2432179c8cf0006) (w 0xbdc45a42ff807e 0x794109812285ef 0x158c1024123803a 0x33ca102c01d046a))))))))) (q (q (q (q (q (q (q (q (w 0xb92059c3830166 0xa3458142138b76 0x745c982b70522 0x15a411443058daa) (w 0x248c09a88228453 0xc2610588f2826b 0x243a0d2cc310349 0x8d418480030412)) (q (w 0x246c00188f48413 0xc7e0b88bbc862f 0xc9645e803b114d 0x248c461803b1159) (w 0x22fc01b88a88653 0xc244b583290026 0xcae00e86ff19a6 0xdc104802f045d))) (q (q (w 0xcac03b818d052e 0x4c736432b803a 0xcb4009890c865b 0x159c479432d823a) (w 0x100419688ff103a 0xad2196c32b023a 0xcbe00e80770316 0x2c6c1dc808d0881)) (q (w 0x1dc1f7832f1202 0xcb411a8205003a 0x2352046c01d0656 0x23e417887050ae2) (w 0x23431a8631123a 0x20c037408d803a 0x236c46784531532 0x236046806f800a)))) (q (q (q (w 0x3360668c310105 0xcec0ee85711829 0xbda102c3c51402 0x232c5cb832b8016) (w 0x354180804f05fe 0x13e690801d0a4a 0x242402a815b0259 0x295c1468d2b00ab)) (q (w 0x4346b080e501ba 0x74046810303de 0x3abc0e28ef882b7 0xd0c09d8f290b7a) (w 0x56c17b820703f6 0x13c49b83011196 0x23401f852501aa 0x159417f404f803a))) (q (q (w 0x2424096818b02b7 0x37452b83c11a56 0x7bc0868d6101ca 0x164c081811d0242) (w 0x2120e2c01d0a4a 0xbdc103c1fb1cca 0x13c08e8121038a 0x14942c9810301aa)) (q (w 0x208a027c01d011a 0xca2046c0e30ada 0x8d20e2c01d0006 0xa3600e852512d6) (w 0xbf446183750285 0x264c48881b3016a 0x247403b808d10ae 0x1400e82dd0a4a))))) (q (q (q (q (w 0x5cc15a408d8626 0xc4668209016b 0xbc41d0801d0a4a 0x1494027808d12d6) (w 0x6ce0e2808d803a 0x6cc08e8cd30269 0x1494046813711b6 0x2d46888e6c826b)) (q (w 0x4d4677801301f6 0xd42ae8c44816b 0xc677825b16f2 0x1dc1178453003a) (w 0x234292801d016a 0x1f942748c24806b 0x2eec4868e851516 0x114c677801301f6))) (q (q (w 0x22d400e8525046a 0x13c01a8923051a 0x264c37488f4806b 0x1bfc192408d90ae) (w 0x35438d896b016b 0x207209ac01d006a 0x233c47c811d0ace 0x1c6c09a840111e6)) (q (w 0x4d600e803501aa 0x233c04680e502a5 0x1c6c480802b11f2 0x229c30a82768057) (w 0x4d438d89010056 0x7401a80d5009e 0xa0c77481c88057 0xb7408b810d1426)))) (q (q (q (w 0x1792046c57b15c2 0xadc16f8a3b050e 0x94448c81dd1aa6 0x24ac1d886150022) (w 0x45e47f857b003a 0x182c10c81250b59 0x94448c81dd036a 0xbdc08b86150022)) (q (w 0x354027857b011a 0xac00e803511fe 0xbfc0fb832a811b 0xac47f88cb011a) (w 0x23fc690801d006a 0x2462046c0350056 0x27dc5b481ad1df2 0x45c1ba8414822f))) (q (q (w 0xee43f28121031e 0x358441383551956 0x13c3648313021a 0x7401a88ff01aa) (w 0x922092c02b1196 0x35409282f70c2a 0x23449b801d006a 0x20aa092c02b1196)) (q (w 0xbfc01081931c36 0xd447f88cb024a 0xac0468937003a 0x3741c184ba811b) (w 0x32b408b8a570776 0x24ac475810d1ac2 0xbea08bc18b14ee 0x1d3c07481df07e2)))))) (q (q (q (q (q (w 0x6d43058b850e52 0x29dc08b80111232 0x354027818b1d5a 0xac47f892b11d6) (w 0x56c046801d006a 0x23fc046811d0242 0xd401588eb1256 0xa5415f402b803a)) (q (w 0x6842dd81ff0372 0x3b0c0b9832306ca 0x1400e85df12d6 0x2462c40358626) (w 0x327c30281bb0862 0x18c431989130f3e 0xd431784870902 0x2600e80030022))) (q (q (w 0x334c14b803b045d 0x74001802b0012 0xd6574818c8013 0x2401a80b50039) (w 0x7401f8009031a 0xd62c981368013 0x2cc1fc837705cd 0x1400d83c519f6)) (q (w 0xa241b28f510626 0x7400185250316 0x16ec5e681be809f 0x2d62008008811b) (w 0x2d4179811d1ea1 0x1494001804f006a 0x13e004801d0056 0x141c183770571)))) (q (q (q (w 0x2d616e8c550626 0x27dc12f83bb0571 0x89405a83fd07f2 0x315418980050316) (w 0x164c47c40b585ba 0x4742b6812081ab 0xfc467801d01aa 0x26004801d009e)) (q (w 0xa6a027c011027d 0x7400988bf12d6 0xfc18440e98dfe 0x3a600e80e9022f) (w 0x19840f083d910b5 0x82414b41218c12 0x7408b852501d2 0x1b6c2a3898881d3))) (q (q (w 0x178427784ad091a 0x49650082dd0cbe 0x38438586910b9d 0x3861e2801b1c42) (w 0x191c092818706c9 0xcc4ef802d01c2 0x38146b387290f2e 0xa3c5a58051012a)) (q (w 0x2cc02e8993139e 0x149400d82dd078a 0xaec496402d81d2 0x1122019c12f00e2) (w 0x1460498d070cbe 0x1d4c3b081710065 0x17b2019c01b012a 0x1ca40298b591d02))))) (q (q (q (q (w 0xcc73c869905c2 0x6c3ad87270e86 0xc1c4964033812a 0x1e2402840338066) (w 0x1463a9874b0eb6 0xce07485250065 0xcc2b180d11205 0x4ac026819c8067)) (q (w 0x369c0288bed00a6 0x3a4292801b012a 0x1722026c5bb003a 0xbe43bf8af912fe) (w 0x39419c85bb1c0a 0xb400d8033009a 0xac00480e90a4a 0x6c0c0892c8037))) (q (q (w 0x6e015800901d2 0x2400d82030039 0x177c009826a8037 0xac00e801b0012) (w 0x7400d8605009e 0x4c467401b8056 0xb600e810311a6 0x207c07980390001)) (q (w 0x47428986c715f6 0xd400985df1152 0x3a400e802d198a 0x2fa019c01d009e) (w 0x2f2c25588331da6 0x6d466a89e5170a 0x48401680e90066 0x6c1a7801d0c12)))) (q (q (q (w 0xb407483ef0d92 0x6e00e802b0012 0x80c016c00305e9 0x26004801b003a) (w 0x1cba00dc2710b59 0x51c0bd8029018a 0x273c7298a971556 0x22d2014c0e31326)) (q (w 0x243447580290016 0x243400988ff003a 0x232c00e85df0636 0xce2b2882a8053) (w 0x23fc690890d0052 0x232a014c90d0026 0xc6c09188b50016 0x243401488eb0bbe))) (q (q (w 0x4c47f8d21003a 0x24669890d0056 0x8d42be801a8053 0x6e004801d0052) (w 0x840c98e1b0605 0xe6486801d1196 0x243401c811d0065 0x24dc49588eb0036)) (q (w 0xac0048029046a 0xc40e4009803a 0x1bc017401b905a 0x7ec26a81a48053) (w 0x4409d402b8686 0xa4117802b1202 0x746698077052e 0xd9412e812c8053))))))) (q (q (q (q (q (q (w 0x97c0c88069100a 0xd4c50181ad055a 0x7436483131e7e 0x62c004838707de) (w 0xac103822e8057 0xbc4180801b0052 0x241a5806f00ee 0xa611f8cd3003a)) (q (w 0x27dc0dc8011062d 0x4a40f482b90722 0x4143cc8b7b079a 0xc4c00282dd02e6) (w 0xae00e894905e2 0x3bc54c81390441 0x76413f8b790ad6 0x8bc0c68003059e))) (q (q (w 0xac669801b052e 0x7401480090696 0x27c302808c8057 0x1d6c3a987890e96) (w 0x75405a8287043a 0x62c40281511406 0x2401583ef070e 0x16c2014c01d0052)) (q (w 0x16a015c5790a56 0x8fc014402f92ae 0xce00988f88053 0x7ec1a1884f0199) (w 0x23cc454830108a6 0x1a3201cc905117e 0x4c45e404d85a6 0x13c0058132809f)))) (q (q (q (w 0x744b58039009f 0x157c11040398052 0x207c3ec856b06ba 0x1440d08a6502de) (w 0x240c10e85bb0426 0x177c135801104c6 0x25ac45482cb11e6 0x25ac0274053803a)) (q (w 0x7401c8053009f 0x63201cc0290012 0xa400e8039005a 0xe401989068073) (w 0x111c33140338052 0x1d6c6af87bb0e52 0xbc1ef80398eba 0xf441ec8be10152))) (q (q (w 0x163c34d84230a1a 0x41c36a8d631622 0x1760c9802080a7 0x152037c8b7102a) (w 0x3d3c0f74055820e 0x2b843974071814a 0x394c54b815f02de 0x1be005806e811b)) (q (w 0x1be0378565102d 0xd0c20980110445 0x207c45482d307c2 0x22c03788bf121e) (w 0x18141724093803a 0x7441288210572 0x68c05280110aca 0x441728902812b))))) (q (q (q (q (w 0x254483826b0572 0x1c404685df0346 0x1e6402d83d300aa 0xb740528d610482) (w 0x41c70d80530126 0xa4004801d0066 0x7540a0821e8067 0xe1c0b88bfb020e)) (q (w 0x37407283ef02a2 0xcc6cb80090066 0x24193803280a7 0x1fac2ac83608067) (w 0x240402ac08b0022 0xcc14f86ed0026 0x2400e802900a6 0x4c17482568053))) (q (q (w 0xcc027801c8067 0x172a019c0090052 0x354c0ab86990f1e 0xd1400e860b036a) (w 0x28405186410efa 0x98c30583051b1e 0x25ac45480111206 0x25ac09b88f3003a)) (q (w 0x24019802919a6 0x336400888d68067 0x6bc01c404f803a 0xf441ec8be10152) (w 0x163c01789570a1a 0x13c0838d631622 0xcc01480090daa 0x446c78316805f)))) (q (q (q (w 0xb40c68387003a 0x7401780290012 0x3f4742402d8b4e 0x16cc2c08791174a) (w 0x2d0405086410b5a 0x4418b860b14ee 0x5cc00e82f305e2 0x2400e802d053e)) (q (w 0x1ba016c02f0052 0x1e54781810702aa 0x33640da860b05d2 0x15944104033803a) (w 0x240198e1b0022 0xce017802d0052 0x1f1401cc1950041 0xf2027c817105a))) (q (q (w 0x441c3890311ae 0xb4014800905d2 0xdd4164403d8066 0x240c4788d8f1152) (w 0x207c45f8011054e 0xf411f890f0fb2 0x386c019802f0012 0xa401681071416)) (q (w 0x32c3d084ec8013 0x241c2be81730b62 0x24243848111be 0xb401481071416) (w 0x25243f940098066 0xc40580370053 0xb600487fd003a 0x74001895f1015)))))) (q (q (q (q (q (w 0x4c45c8402f8012 0x1f0c5f6809701de 0xb3c08480510002 0x1fcc02083b907b2) (w 0x3b242dd893f127a 0x22c401802d1002 0x76400880eb0fea 0xc40587fd0b06)) (q (w 0xdd4004801d0ff6 0x1fa41c3837f0722 0x4c01780090726 0x202a016c0090ff6) (w 0x1ff400e80031a72 0xbe00487fb0026 0x3cca019c85d0451 0x7a40f589f7013a))) (q (q (w 0x273c4d080e701be 0x1fa407580331002 0xf5c2c188030fee 0x2400e80031016) (w 0xb4c01d87f30ada 0x74001802f0fea 0xb400987fd1012 0x1d5a017c0090ff6)) (q (w 0x7a44ac8eed021e 0xf5c01988011342 0x1fcc3ff82dd0b06 0x1fd4169803b0286) (w 0x1fa41be8385071e 0xc40588030fee 0x4c3fe8809003a 0xdd400487fb005a)))) (q (q (q (w 0xb4404856d005e 0x3994118402d8012 0x1ff455787f303f6 0x24016871b1012) (w 0x1fcc08a8018805f 0x22c017857b0216 0x65a00cc009005a 0x5c01082d70ad6)) (q (w 0x31bc13484630fd6 0x2e200bc0110116 0x44404813b040e 0x2438d80170ffa) (w 0x38bc003402f805a 0x2440187f70fea 0x1b9463e400785ba 0xb4c5ea81631bba))) (q (q (w 0x1ff401787f3000e 0x6440580eb002e 0xb42ef871b1012 0x91a003c0090116) (w 0x7400481bd0016 0xbe55787f28033 0x243fe81bd0032 0x1544054019803a)) (q (w 0x743fe803f0032 0xa6200cc009005a 0x4243e181771682 0xac43f4872d0fea) (w 0x6f436a8a6500ae 0x200404587f701d6 0x15ec00e8009000e 0x912019c019005a))))) (q (q (q (q (w 0x9942dd87f302c2 0x6f407580330daa 0x200440187f70af6 0xb400c8009000e) (w 0x16ac3fa4033803a 0xb40048019006f 0x1a3c31f81cc807b 0x80411184e90fd2)) (q (w 0xb4c1a184190356 0x22c3608057007a 0x6f40088019000e 0x7400480331016) (w 0xac4cd4041805a 0x5941208b41182e 0x88c2da84170f86 0x1fa401e82d317aa))) (q (q (w 0x1043f983ab052a 0xa040de85bb05ca 0xcc40580eb0022 0x22c00388010032) (w 0xb400488030fee 0x240894007803a 0x15942938d8e8033 0x1fec0de800701d6)) (q (w 0x243fe801d0032 0x13244cb82bc8033 0x1c9c3af89ab02da 0x93c18287530e96) (w 0x2440181b5118e 0x182c00c85831886 0x262015c01d000e 0x46a981dd0232)))) (q (q (q (w 0x1e3c01280310432 0x160c0158cd50862 0xba40508afb0c82 0x1d743c080190a26) (w 0x6d44638803060a 0x1c3ff860b049e 0x7400480031016 0x202c00c80290626)) (q (w 0x7400487fb0006 0x1fd467e8eee804b 0xc40580190076 0x1fa2014c009003a) (w 0x18542b6820500da 0x1fcc478880108a6 0x182c40187f70052 0x24001880b000e))) (q (q (w 0x1ffc0128809003a 0x9600880090ff6 0x1f0c2be81770b59 0x1fd41ba80570b6a) (w 0x363c1c987e905d2 0x940de80070032 0x104a00cc009003a 0x2abc4058bd50436)) (q (w 0x1fcc1aa88f11002 0xba41ba87f50032 0x6f440186c91b1e 0x7400380250012) (w 0x212003c00901d6 0x2604782d109ea 0x6617780f10619 0x7600383470311)))))))) (q (q (q (q (q (q (w 0x960b883c30221 0x2d2200cc0070031 0x143459f8a5d058e 0xc4c00287871432) (w 0x1c1614029821a 0x208c02e89048057 0x1f72016c9251186 0x249446189050072)) (q (w 0x2a04119812e8063 0xce003833f02d6 0xe6003801304a5 0xee6cb8bfb0a3d) (w 0xc3201ec3c503b5 0x1c1854041800e 0x14e003837280a3 0xc3a02dc0070749))) (q (q (w 0x1c188405d800e 0x1be00380f480db 0x3da038c00701e1 0x1c177408d800e) (w 0x24e00382ea811f 0x184204ac00705d9 0x1c2fd4097800e 0x27600380ac8133)) (q (w 0x2da04fc0070c19 0x1c30740a1800e 0x29600386128147 0x60a056c00701a5) (w 0x1c3aa40b3800e 0x2de003862c816b 0x3a05cc0070c89 0x1c09e400f800e)))) (q (q (q (w 0x316003819a817f 0x832065c00709f9 0x1c34f40cd800e 0x34e0038a4e81a3) (w 0x1bc206ec0070d99 0x1c07640df800e 0x396003873881c7 0x1172073c0070ea1)) (q (w 0x1c3b240e9800e 0x3be003826681db 0x202022c0070089 0x1c1664081800e) (w 0x3ce003834081e3 0xd2207ac0070699 0x1c1a340f7800e 0x41600381c681fb))) (q (q (w 0xcfa084c0070545 0x1c0e0410b800e 0x10e0038042821f 0x242089c007023d) (w 0x1c1b54091800e 0x47e00381ec823b 0x6a2090c0070735 0x1c06b4123800e)) (q (w 0x49600381ce81af 0xa72003c0070095 0x24f4581837b0716 0x3d4028404b92be) (w 0x4be5e089328257 0x3600680b5196d 0x1e343b084eb0575 0x1d6c3a989b70cbe))))) (q (q (q (q (w 0x9841bc81e901c2 0x27a42c1893b1342 0x200c11b87e9078a 0x143f988071d92) (w 0x442ef856d003e 0x386041823a816b 0xdd404581dd01ca 0x24ec156803d1342)) (q (w 0x1fa41e289e90b06 0x7c05a87f3100e 0x25f200fc7f50ada 0x144c00f880101f2) (w 0x7e3fa85830fe6 0x1fcc00f89491011 0x228200fc7fd0ff6 0xf600f840115d2))) (q (q (w 0x7c01e82a1117d 0x3940658000803f 0x1c40468000807b 0x2340828040816b) (w 0x1c408c80e88197 0x42c09080cb0002 0x23ca038c6c70126 0x3e600f84010072)) (q (w 0x22f403880bf0fe9 0x4400f80f9117e 0x3e60688000803f 0x37c29080a70451) (w 0x9bc0418c890a76 0x34407e809701ca 0x4c607e81d0814f 0x20c00080a700c6)))) (q (q (q (w 0x3f404b80e501a2 0x25c169811280c7 0x4d6082806c814f 0x4c2031c0631011) (w 0xf209cc07d03ea 0x24c36381210246 0x2524031403d81fa 0x4d2031c03d0fe6)) (q (w 0x1fa046c001011a 0x14404a810f0272 0x74082800100de 0x205407e80f501c6) (w 0x27b200ec03d15d2 0x7c031801d02fe 0x18e037812a803b 0x207c01180690261))) (q (q (w 0x1c7c16d81dd00c6 0x18e3fe80fd19ee 0x22a203fc0e50119 0x7c00e803d00c6) (w 0x7946778800803b 0xf5c4aa89a101f6 0x18e00880bf0b06 0xcd408d811901f1)) (q (w 0x37404986c704e6 0x7c05f80630fe6 0x2412031c011003a 0x2d0c392857111aa) (w 0x7403187fd07ae 0x7401c88a8803b 0x7f4098401d80c6 0x1ac3fd403980fa)))))) (q (q (q (q (q (w 0x2044534063803a 0x7600f801d00c6 0xf445989491265 0x7447e801f1216) (w 0x74403890b017e 0x1ae2b680638022 0x8a42b4855d0135 0xf403f83ed00f2)) (q (w 0x29c16980fd012e 0x3f437f80ef0332 0x1ac00f806311fa 0x242c40380bf003a) (w 0x30400ec011003a 0x1b3c6c380de803f 0xa2c0ba80f700de 0x5d201ec01f003a))) (q (q (w 0x7401e801f075a 0x7200fc01d02ba 0x2fc3fd401d987a 0x4400e801f11e6) (w 0x202401f8806803b 0x7201ec01d003f 0x1e5c58e4063972e 0x197c6dc82b1077e)) (q (w 0x16ec49e8c430c62 0x1ae36a857b0c0a 0xcca03cc0110ffe 0x1b14049810b00ae) (w 0x1e440087f303f6 0x7401e88070fea 0x3484465407980c6 0x2b403f408d807e)))) (q (q (q (w 0x25e08581f303f2 0x26e00e8c7f1191 0x7403c808d811a 0x1ac6d48a22815b) (w 0x15ec45088ab0316 0x72035c0110daa 0xb0450e40c198fe 0x197403780c50146)) (q (w 0x964621808b102e 0x42c04986ed0af6 0x30400e8011118a 0x7403c806300d6) (w 0x1ae03c809b015a 0x1ac03cc0f705a9 0x232401f88ca80d7 0x74046803c8137))) (q (q (w 0x371c6ce81d2807b 0x5ac2bd86d50562 0x1fd43fb801d050a 0x7411f803d00d6) (w 0x23605181d6807b 0xdd402e8f2b03ad 0x1a8c3528ea50172 0x186437f86271876)) (q (w 0x15b43f481850022 0x2d431380c68147 0x2b4051814e815b 0x31fc01e806b1012) (w 0x34c465406b803a 0x53a035c03d00d6 0xf400e857b16c2 0x952035c0c100d6))))) (q (q (q (w 0x186446186271922 0xf400e806b0fea 0x1ae17b88b2807b 0x1fca022c0451265) (w 0x72051c8070102 0x8fc05140ad8e62 0x57400e803d015a 0x4fc48c403d807a)) (q (w 0x22fa051c011122e 0x7600e803d1eb6 0x143452e82c70895 0x1ca056cead0202) (w 0x9c01440738056 0x22a2014c10d1492 0xf448580630102 0x7600e815d003a))) (w 0x4447a803d8026 0x2e60088c1b00c7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,17114521721),(2,1491011),(3,140203236188200),(4,779210707002597512),(5,123708011634809),(6,14647286820402033541174),(7,2435096330065307287556),(8,229),(9,1843415),(10,140203236532414),(11,1148556458948567080),(12,12349374611),(13,702630819223224348),(14,1835135),(15,136347764056088),(16,17114603680),(17,30238516125704),(18,391848905400352793),(19,17593863946245),(20,14647106637932286705689),(21,257511476960186904784996024326),(22,8486069783540978417692),(23,819724959559114776),(24,8486069783540978417680),(25,3712092003131869016807805003440148),(26,68177841971254),(27,105559626539032),(28,127006546124840),(29,170158797496146445116626143607613471006726),(30,1761407),(31,16979533911),(32,101167016476820),(33,1135024766794563680),(34,9298276023517899587708),(35,97927455969281793736343561),(36,869295894159228968),(37,4686036000755103023150),(38,1071984268623224872),(39,8301737463984695771152),(40,103366442500244),(41,12953526455),(42,140204645818408),(43,860288142531305496),(45,12953559213),(46,103366039732372),(47,468429893160804397),(48,1148544913673740328),(49,8523645014),(50,17047003262),(51,77077581330136376671658009),(53,1117010367546884150),(54,103366442385556),(55,1286293),(56,118210386386984),(57,17281302685760316555402729073198284805),(59,1035897191648772182),(60,2039848),(62,9195020328),(63,103366442139688),(64,12953510009),(65,9799016488),(66,1687709),(67,1148557009845149816),(69,1908776),(70,68915560921584441387679785),(71,1466515),(72,9408884418820978442416),(73,1499315),(74,1532083),(75,139100503203880),(76,103366442541220),(77,1116998269026361408),(78,12953559214),(79,140200686051478),(80,12953510048),(81,136353804157028),(82,76169411045734638318485652),(83,139101174480936),(84,51682885550105),(85,21103644623547587729727411729937678380),(86,98531217826219024204374035),(87,38388006918205595376345110),(88,17613609744132805676119706132193386502),(89,9408969986663806894228),(90,1220742),(91,106115490046100),(92,8523644993),(94,3209981184398831288328),(95,1026874047126118425),(97,5172289302752947148793625438265366),(98,101167016558749),(100,16711950376),(101,101167016222760),(102,140204712665279),(103,140200551833772),(104,1761413),(105,139104932593728),(106,117656066662507),(107,1148557009711120599),(112,8560118009300832632872),(114,12617973907),(115,140200686051463),(116,9076662876560906436756),(117,819224),(118,10000318488),(120,138548465418364),(121,16711622839),(122,12953559197),(123,16711622696),(126,12953526312),(127,74355948497810652570968104),(129,68177841807427),(132,17114800311),(133,12416639016),(135,11611185192),(136,3210012722241076428825),(137,869299194305052712),(139,1139528361791397984),(142,139100503253032),(143,1044936280230658088),(146,8264965570281188622377),(147,9298275975684244037697),(151,16912449656),(153,123707272642614),(155,7181353014),(160,5839020054),(164,123708884123712),(165,1135012667535999031),(166,17114521757),(174,2040001),(175,52231030382612),(180,1139547059596017784),(181,532513),(188,10536878104),(198,117656200593472),(207,544996034964398118),(208,4464575992126815543303),(211,1148557009844887672),(219,119687567099314086233686020),(222,68177841807384),(225,12953534641),(229,1135034664547434656),(241,117659958190103),(248,184661330094096401),(249,100617059360808),(252,100616522227752),(253,127005875298344),(261,123709420437590),(266,1143983582907146327),(267,4095636590562067726380),(275,69822255308792517060386856),(277,472950223541218124266982146088),(278,9298203973619302105199),(279,819724409534857270),(280,15101181976),(282,1134976383652405334),(284,1148544913605656640),(286,53332152868902),(287,6510272537),(289,136354542354552),(293,1121520010796916801),(294,140202632208556),(306,572025879065714767),(308,140203236532417),(314,9408708775685859410080),(316,140202765910112),(329,1135037413527748797),(335,1008875593884500054),(336,1008906378532102169),(338,123155771826209),(340,69826370789401),(341,8523224525002375233576),(354,4612235524109293625421),(357,69827377815599),(359,106115154108456),(361,12953460776),(376,69277353599062),(377,69277353427011),(383,1008874494372872279),(384,15638257704),(388,117656066457686),(394,562985691509088288),(399,35737349513241),(400,136903559659584),(424,477417298320424985),(433,140203706294462),(439,2089209),(440,17114521807),(464,58278478798873),(465,1035883993750757401),(468,7896071240446439505981),(502,139650796011693),(539,138554371768492),(557,53330676473904),(561,140203236532400),(580,9298167939327006572692),(593,4612163436276135419929),(614,77078097870495646051860605),(654,1108009767845380243),(699,68726255362108),(710,2039991),(713,68177841971287),(725,6510272577),(735,15436906723),(742,2576175535806227546357594753228844),(780,2040039),(832,4058752127205888016406),(878,8523595835),(902,1076430138117963838),(908,4058752127205888040982),(911,69822679662617),(914,463904850170945561),(923,680061137596874760),(928,5111741693215523052954646894534697),(937,1769972931565568044),(939,1783483730447679532),(942,1842030525603495980),(968,14610298737421724516418),(975,544994935452770340),(1043,3579060193706555678737),(1061,563007134804353069),(1071,14942159953224739758086),(1172,184665178854596613),(1174,69823350833177),(1181,35738154885149),(1182,69827377741886),(1183,69827377741879),(1229,262470492037476332793191841836),(1237,4095636594410358423596),(1247,982950687764323439362969903122),(1268,69823350833184),(1283,463922444504588329),(1285,22541666271249),(1292,1787965337157812228),(1294,9298230997419579277484),(1301,140200686117036),(1318,81915763957782),(1324,463918594066161671),(1331,1126035161940942995),(1335,572025876515348512),(1344,562985690770677785),(1352,14362534021),(1361,131400163057689),(1367,69827377684535),(1391,69827377741871),(1392,51682885181459),(1393,136354543026296),(1409,69827377872958),(1410,69827377684545),(1411,9297978754048064987190),(1424,463926289976598566),(1429,68723839262749),(1439,47832447107091),(1442,423386197419933721),(1453,1148554258850832504),(1454,262474118076966323544475885574),(1455,936862535100989575),(1456,572025878461554743),(1470,16912310332),(1471,14905446628855839596585),(1481,69827176046639),(1483,8523538487),(1495,4575283464424686755886),(1499,122105418783588687242666013),(1508,31435871794158843229233184),(1518,10469777495),(1533,68723839295520),(1545,1144020420103487504),(1553,562985691710226461),(1561,16712122552),(1571,69826371051545),(1576,3837386693622905561120),(1586,140202431144134),(1606,6107619353),(1607,292758717542432797),(1613,53332421566496),(1625,47833118089224),(1636,140202833731774),(1647,8523251547150365376678),(1653,262463238002848709763678806038),(1659,69822679760921),(1680,69824827367449),(1686,68723839320093),(1702,122105418783585388170838045),(1703,53332622712861),(1713,69824827506713),(1723,3800452665381587591193),(1734,53332152950839),(1739,47833118089236),(1740,906210194384828244073138995238),(1742,562985690569449504),(1748,563017030409134125),(1756,4686036001857030864941),(1757,140203236311206),(1760,9408695262138332397718),(1765,1783483730917580844),(1767,119687567144360529008975916),(1769,1148526767771533336),(1833,391843406298685460),(1834,1062963875161702575),(1835,105559626539072),(1843,9408956494009484279928),(1878,391835709717291015),(1882,292749920375586836),(1884,85768417058849),(1904,139104864895072),(1928,1002757728392889523761355890709),(1935,69825095983126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2728058 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x22aa031cb9700c5 0x2e446080630016 0x2302031c011003a 0x18c48b80b902ba) (w 0x4c3fd40638022 0xb144cd40b9803a 0x13442c4804b0183 0x27a4581893d1726)) (q (w 0x1b546d48a6f0796 0xb142e6404b80c6 0x12c0ac80af0632 0x2d841e286d51b52) (w 0xfb408940af80c6 0x2c3f940c780b6 0x2e4c006875681bb 0x5c44968bfb0096))) (q (q (w 0x3603186d51b52 0xb8c6dc80c11355 0x16442c482910d32 0x24fc38f8cf70c62) (w 0x18c18980050552 0x82c00e404b8daa 0x233c05740c1807a 0xf406088bd11f2)) (q (w 0xe404e807e815f 0x13447b80fd0cd6 0x12c30186050c16 0xc2405c80630a06) (w 0xf400e85a7015e 0x23e400680b88073 0xf445e80c10072 0x1a415682aa801b)))) (q (q (q (w 0x3ec0b5812d07f6 0x7ec19983b9066e 0x12e049810b0d8a 0xe4453800b0019) (w 0x2322006c01d007a 0x59c611403981a6 0x159400e404d87ae 0x3040268320815f)) (q (w 0x3447e858d114e 0xf4057881d0172 0x3458281bc801b 0x1fd455780dc807b) (w 0x3400e803d037a 0x2e5c450403d900e 0x3f4026c00d1a42 0x32057c03d0216))) (q (q (w 0x11404d40b99a42 0x11629285a7022e 0x266a060cb970019 0x22bc2c782cb0dba) (w 0xb141328db90182 0x3c7c00286d50b76 0x8b2060c00d00c6 0x2e5c4568c470602)) (q (w 0x3408386ed0182 0x1bfc02682d3018e 0x2a8c50e40c18022 0xb4c06380c10c06) (w 0x1bb400686ff009a 0x1b74055404d8022 0x2ae006858f191a 0x311a060c4231ac5))))) (q (q (q (q (w 0x36e405540d38c62 0x1b542dd82c504ca 0x3403180d30182 0x1b7456f82168157) (w 0x342c78c470152 0x2a434b8db88153 0x18c00680ab1ac6 0x163c11388c28153)) (q (w 0x13405486050016 0x2e4031800d003a 0x7405780b9008a 0x32022c03d001a) (w 0x158c097404d960a 0x11402680ab803a 0x22c21b868e809b 0x2e6008801d0a06))) (q (q (w 0x1bb437f8313018e 0x1fa060c2d30156 0xb4c16780b900b6 0x13446480c11166) (w 0x11405780ab0dda 0x34840de800c808b 0x1360068b05001a 0x1e2c05680731431)) (q (w 0x3ab43ae875716ba 0x10e021809a80b7 0x7429285a7022e 0x32039c04d001a) (w 0x1fd2017c073005e 0x134017801d0016 0x18c30580a8805f 0xbe0228073005e)))) (q (q (q (w 0x34026c563024d 0x2482039c02f003a 0x2a630a809b8e4a 0x342b185250396) (w 0xbc02288b307ae 0x1a32055c01d007a 0x36405e40a98152 0x1034207809500a2)) (q (w 0x1d40b380a90386 0x24cc36a803d0e1a 0xf5c006858f0ac6 0x1142b288291166) (w 0x2ac0ca87e30a06 0xbc03988c9003a 0x2324026801c80e7 0x440468040809b))) (q (q (w 0x25606c81f0811b 0x27420682931ca9 0x25405b409d8022 0x41c2b08ae3013a) (w 0x2840ca87e30ac6 0xbc0398045009a 0x74006803d0a06 0xf600e80c9005f)) (q (w 0x74017824b0019 0x230c3a088a0801b 0x140c313815d0072 0xf4364861900c6) (w 0x4400e802f001a 0x201a006c02f0b1a 0x244c251401d81ee 0xc05180eb0022)))))) (q (q (q (q (q (w 0x1448b88ab1236 0x202a017c00d0022 0x7401cc7fb0006 0x36640cf401d801a) (w 0x22c070403d801a 0x1d4c3d9803d03ba 0x39422d8c51055a 0x24ec1ba83790712)) (q (w 0x8bc17886050036 0x5a43fd4045801a 0x3ae4022404d801a 0x1142b1829e808b) (w 0xbc00e856d009a 0x76404801f001a 0xe8201cc00d0071 0x116006822f05e2))) (q (q (w 0xfc2c9814b00d5 0x741f780450a4a 0x23f40438932803b 0x116006801d126a) (w 0x22cc4998d8d1dc1 0x201a00ec045003a 0x62c1a840458072 0x114178822f009b)) (q (w 0xea449d4063801a 0xfbc00985650036 0xa7c117801d001a 0x147200dc00d00c6) (w 0x2d40008489011e 0x144c1b8808516b6 0x1afc376801301a2 0x16fc006893511fa)))) (q (q (q (w 0x4400d801d0bbe 0x6c6c681788037 0xf0c69687e880c7 0x18e3f9801d00c6) (w 0x22a2012cb2b0049 0x1ae01285ab0aca 0x2f240d0805f0075 0x2054583817d1502)) (q (w 0x18c01288af00d6 0x1bb42dd80050c0a 0x9600d802f003a 0x242a017c5791a9d) (w 0x7437680551b1a 0x6c01288b3126a 0xfc01c401b801a 0x2cc533401d9012))) (q (q (w 0x31407680018002 0x1b0419981f303f2 0x42c06580571016 0x74012c00d0126) (w 0x6c2ef85bf07de 0x33c199405f8022 0x240408e80970d82 0x340858093046a)) (q (w 0x3a40fc80f080c7 0x1b040858093066e 0x2eba035c00d126e 0xfe41fe84ab077a) (w 0x6b41ba879f0b96 0x4a406c804100a2 0x18c01f806b01f6 0x28c2dd860518a2))))) (q (q (q (q (w 0xfbc038805f02d6 0x14600d80930216 0x42c04983e701fd 0x2d400040638d82) (w 0x20b40fc80328003 0x10406c806f016a 0x34085809300ca 0x636080008067)) (q (w 0xccc07d8a4d0149 0x31400081f9066e 0x1bb401986c100c6 0x16fc1f780cb00a2) (w 0x5ac08580930bbe 0xce008805f0036 0x33c087822b0131 0x7e419b833300b2))) (q (q (w 0x24c06580c50002 0x603186c10216 0x16fc00d8033126a 0x4400683ef0bbe) (w 0x3449783a08037 0xce00688b70072 0x128a020c00d1015 0x3401f8937125e)) (q (w 0x1445b80330082 0xc3fd4033801a 0x5c40040518066 0xfc00d8d8d0ffa) (w 0x14601980510fe6 0x13600682f10099 0xa7c02cc563002d 0xc4538051009a)))) (q (q (q (w 0x3400d80770066 0x7742218dba809b 0x19c2b88b450a62 0x17e1d18301021a) (w 0xfc00b823f1151 0x13400d805f115a 0x23f200bc0510066 0x3400b8935029a)) (q (w 0x319405a84888067 0x199c06b845316b6 0x3428989350d7a 0x24d447e80610066) (w 0x3400d80171242 0xce00b88b31b1a 0x24d400d80591241 0x3400b80331216))) (q (q (w 0x442df8024802f 0x7ec02b8cde804b 0x42c049801d004a 0x16fc0008924803b) (w 0x740258011001a 0x600b83ef0036 0x449a80071241 0x1e4006801b002e)) (q (w 0x20c07e80488003 0x233403280fd0032 0x395a003c00d0002 0x47c51540178002) (w 0x24403f811300fa 0x6616980fd0116 0x1c001818d002e 0x232200bc00d0002))))))) (q (q (q (q (q (q (w 0x1c00080170032 0x6e06680a6802f 0x640008055117d 0xc0c6803f002e) (w 0x660068001000e 0x4464801b00a9 0x5c00c890b000e 0x16dc5af8ae28003)) (q (w 0x603c8000800f 0x281c0ee84431ba5 0x4542be823d0a62 0x10440380010072) (w 0x1041b787f30ffa 0x201c0408036802f 0x6600b87fd008a 0x1b0400c80f31865))) (q (q (w 0xd8a00bc041002e 0x1a0418e865d0772 0x9a4400811503ca 0x15943f48b2b0fea) (w 0x1ffc305801f0fe6 0xdbc40380130ff6 0x8c200cc0110002 0x7c00c80571992)) (q (w 0x4c1b787fb100e 0x2fa00bc0170082 0x5c0088001047e 0x6e2c689348033) (w 0x4477892f19d5 0x224136401d801a 0x190c0d883951096 0x1a40db81950176)))) (q (q (q (w 0x24a401487e71826 0x23340b38a0b0046 0x8542b2882d003a 0x140c48d892f0c16) (w 0x4c48088b7021a 0x76008800d0002 0x189c49285630e81 0x22dc00e89350c32)) (q (w 0x243c281891b002e 0x3400880010032 0x2a04143803a803b 0x3ab42b2882d1846) (w 0x2c466816b1b3a 0x2404477892f042a 0x6c000800d0026 0x5c00c890f003a))) (q (q (w 0xac0af401b801a 0x29646bb8b3f063a 0xa8411c802d03ca 0x23cc0868005028a) (w 0x240c454860b0006 0x76008800d0002 0xa946a68f111d69 0x1c6200fc001021a)) (q (w 0x8e448281e50186 0x182c00e881f003e 0x240c48388f3021a 0xc00280191152) (w 0x4400080170036 0x400880be8007 0x7e00b8d8d003b 0x63c16c800904e9))))) (q (q (q (q (w 0x209c09687e300d2 0x407a8173021a 0xdbc4648bdd06de 0x7400f80170036) (w 0x6c1b788b3002e 0x6c00182790006 0x9c570800e8007 0xf2004c57d1b2e)) (q (w 0x3e000860b18a2 0x182c007820f008d 0x1d743d987810002 0xc7a00ecc510ea6) (w 0x2fec00e805b055e 0x400b8d9d1966 0x241c1898145003b 0x240c09282ff11a6))) (q (q (w 0xc04088bf02d6 0x340008019053e 0xabc01d401f8022 0x7c40f8a810047) (w 0x22fc0b58d9d1d5a 0x241c469829f05fe 0xc00b80810032 0x24ca00cc001001a)) (q (w 0x2200fc36f034e 0xdbc473818b1d5a 0x5c05f81070036 0x260a280110002) (w 0x326c01785770f21 0x404012c9bf071a 0x2fc48b88e7124e 0x44000818b06de)))) (q (q (q (w 0x4a406d80248057 0x245c47389270056 0x41b7818b017e 0xdbc00488290022) (w 0x6400d801f002e 0x34454840098006 0x27c07380b5011a 0x24c1b788c900a6)) (q (w 0x2413c401f8002 0x6c0018019003e 0x207459582348007 0x4c09988fd0ac6) (w 0x2c47294009801a 0x1445a80d51056 0xa46e740198002 0x20544128111062a))) (q (q (w 0x2df401140258002 0x3674012838d1502 0x1401f8ead0032 0x840b280090026) (w 0x26000836f0aca 0xf0c15684630135 0x5941e183f50002 0x158c499838d0042)) (q (w 0x24459836f1052 0x6c00b836f0aca 0xe5437b40098006 0x230446281b70c86) (w 0x6da00cc0110002 0x1f6c3ef81e51642 0x6413481950062 0x4400080210b4e)))))) (q (q (q (q (w 0x6544504019801a 0x36c4df80190f9e 0x4b40138075009e 0x159400281e30252) (w 0xfc021802102ca 0x42d3801306de 0x9ec0364005801a 0x28ac20284070d16)) (q (w 0x2b8c664866d013a 0x84281836f0ac2 0x1bb40ca87e3012a 0x22cc12188c9021a) (w 0x6341b78021000a 0x4c00d80170012 0x1600680010006 0x8446e0885f0e6d))) (q (q (w 0x1ecc00781dd03ce 0x2dfc00a875311ee 0xee41e383bd0566 0x5ac0498d2d07fa) (w 0x23d4189813705e6 0x207400680110002 0x3411a83ef0752 0xfe45db83fa8013)) (q (w 0x36c42f89bf1b96 0xd44158c8f1b2e 0x5ac75683130206 0x182c00e400f8002) (w 0x206441088250002 0x50401d40118022 0xe345408b7d055e 0x367475681070022)))) (q (q (q (w 0x240078001002e 0x5ac1898013002e 0xc00285650ac6 0x9f402e40018036) (w 0xb44336868b04f6 0x1584733824d15c6 0x2628181090126 0x2d403d8521000d)) (q (w 0x15940cb80010012 0x6c00281090042 0x1332000c3ef0006 0x166c336824d05a2) (w 0x10c01081970292 0x140c2b185650016 0x424000801f031a 0x6c00980050d82))) (w 0x680030b4e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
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
  intro h15 h28 h36 h42 h44 h56 h58 h59 h64 h76 h79 h100 h106 h108 h110 h120 h122 h128 h188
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
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u46 := (R u110 Z2329 110)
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
  have good : Claims4 f s2728058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3933 u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,Z980,Z1635,Z2646⟩,⟨⟨(R u100 Z180 100),Z4031,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,(R u37 Z1876 37),(R u120 Z2898 120)⟩,⟨⟨Z516,Z4132,Z516,Z516⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2051 120),Z3227⟩,⟨Z791,Z1510,(R u15 Z2391 15),Z3641⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1018,(R u37 (R u1 Z1672 1) 37),(R u120 Z2686 120)⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z4050,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u85 Z1167 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z566,Z4151,Z566,Z566⟩,Z1372,(R u110 (R u106 Z2161 106) 110),Z3319⟩,⟨(R u21 (R u1 Z847 1) 21),Z1532,(R Z2430 u79 79),Z3696⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3990,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1048 21),(R u106 Z1758 106),Z2770⟩,⟨⟨(R u1 Z414 1),Z4071,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u120 Z1215 120),(R u101 Z1941 101),(R u121 Z3038 121)⟩,⟨(R Z669 u69 69),Z1424,(R Z2221 u108 108),Z3418⟩,⟨Z920,Z1558,Z2541,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1078 21),(R u100 Z1845 100),Z2824⟩,⟨⟨Z470,Z4092,Z470,Z470⟩,(R u57 Z1245 57),(R u101 Z1998 101),(R u121 Z3137 121)⟩,⟨(R (R u15 Z745 15) u143 143),(R u21 Z1458 21),(R u110 (R u106 Z2366 106) 110),Z3546⟩,⟨Z943,Z1586,Z2607,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3938 u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,Z988,Z1643,Z2656⟩,⟨⟨Z247,Z4035,Z247,Z247⟩,(R u21 Z1132 21),(R u37 Z1882 37),(R u120 Z2908 120)⟩,⟨⟨Z520,Z4136,Z520,Z520⟩,(R Z1336 u122 122),Z2064,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z795,Z1514,(R u15 Z2398 15),Z3649⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3958,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,(R u101 (R u65 Z1698 65) 101),(R u120 Z2691 120)⟩,⟨⟨Z366,Z4056,Z366,Z366⟩,(R u85 Z1171 85),(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z4157,(R (R (R Z588 u28 28) u44 44) u140 140),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,Z1384,Z2188,Z3325⟩,⟨(R u85 (R u65 Z873 65) 85),Z1539,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u21 (R Z1059 u5 5) 21),(R Z1787 u36 36),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1219,(R u37 Z1961 37),Z3052⟩,⟨Z677,Z1431,(R u37 Z2291 37),Z3495⟩,⟨Z924,Z1562,(R (R Z2563 u58 58) u178 178),Z3899⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u21 Z1083 21),(R u100 Z1851 100),(R u120 Z2838 120)⟩,⟨⟨(R Z481 u42 42),Z4098,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1256,Z2011,(R u121 Z3150 121)⟩,⟨(R u15 Z779 15),(R u85 Z1482 85),(R u110 (R u106 Z2372 106) 110),Z3557⟩,⟨Z954,(R Z1600 u79 79),(R (R Z2616 u59 59) u179 179),(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3943,(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z1653,Z2677⟩,⟨⟨(R Z295 u69 69),Z4041,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u21 Z1142 21),(R u101 Z1890 101),(R u57 Z2923 57)⟩,⟨⟨Z528,Z4141,Z528,Z528⟩,(R Z1340 u122 122),(R Z2086 u42 42),(R Z3258 u128 128)⟩,⟨Z818,Z1518,(R u15 Z2402 15),Z3665⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3982,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1035,(R (R Z1734 u36 36) u42 42),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z400,Z4060,Z400,Z400⟩,Z1188,(R u110 (R u101 Z1933 101) 110),(R u121 Z2944 121)⟩,⟨⟨Z618,Z4161,Z618,Z618⟩,Z1388,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3352⟩,⟨Z896,Z1543,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4002,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1064 85),(R u100 Z1798 100),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z447 65),Z4084,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u120 Z1224 120),(R u37 Z1972 37),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩,⟨(R u110 Z701 110),(R Z1441 u76 76),(R u110 (R u101 Z2310 101) 110),Z3506⟩,⟨Z929,(R u15 Z1569 15),Z2583,Z3903⟩⟩,⟨⟨⟨Z152,Z4020,Z152,Z152⟩,(R u85 Z1104 85),(R (R u100 Z1866 100) u108 108),(R u120 Z2842 120)⟩,⟨⟨(R u106 Z495 106),Z4102,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u121 Z1274 121),(R u100 Z2042 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u15 Z783 15),(R u85 Z1493 85),Z2382,Z3599⟩,⟨Z962,Z1608,(R (R Z2620 u59 59) u179 179),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3947,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1013 u28 28) u148 148),(R Z1657 u128 128),(R u100 Z2681 100)⟩,⟨⟨(R Z323 u5 5),Z4045,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1156 85),(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨Z554,Z4146,Z554,Z554⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u121 Z2102 121),(R Z3262 u128 128)⟩,⟨(R (R Z825 u76 76) u79 79),Z1525,Z2414,Z3689⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3986,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,(R u106 (R u100 Z1752 100) 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z404,Z4065,Z404,Z404⟩,(R Z1204 u56 56),(R u101 Z1937 101),(R u121 Z3028 121)⟩,⟨Z651,Z1392,(R Z2217 u108 108),Z3384⟩,⟨Z901,Z1553,(R (R Z2486 u108 108) u128 128),Z3824⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4006,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1069 85),Z1808,Z2797⟩,⟨⟨Z459,Z4088,Z459,Z459⟩,(R u120 Z1228 120),(R u101 Z1986 101),(R u57 Z3112 57)⟩,⟨(R u15 Z731 15),(R Z1446 u76 76),(R u110 (R u106 Z2356 106) 110),Z3522⟩,⟨Z933,(R u15 Z1573 15),(R Z2591 u122 122),Z3909⟩⟩,⟨⟨⟨Z173,Z4026,Z173,Z173⟩,(R u85 Z1108 85),(R (R u100 Z1870 100) u108 108),(R u120 Z2886 120)⟩,⟨⟨(R Z506 u76 76),Z4127,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1305,Z2046,(R u110 Z3192 110)⟩,⟨(R u15 Z787 15),Z1503,Z2387,Z3632⟩,⟨Z970,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2642,(R Z3927 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3934 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,Z982,Z1637,Z2647⟩,⟨⟨(R u100 Z183 100),Z4032,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1129,(R u37 Z1878 37),(R u120 Z2901 120)⟩,⟨⟨(R u15 Z517 15),Z4133,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1326,(R u120 (R u100 Z2054 100) 120),Z3231⟩,⟨Z792,Z1511,(R u15 Z2392 15),Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,(R u37 (R u1 Z1677 1) 37),(R u100 Z2687 100)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4051,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1168 85),Z1905,(R u121 Z2937 121)⟩,⟨⟨Z567,Z4152,Z567,Z567⟩,Z1373,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),Z1533,(R Z2432 u79 79),Z3699⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3991,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1049 21),Z1765,Z2771⟩,⟨⟨(R u1 Z415 1),Z4072,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1216,Z1958,(R u121 Z3039 121)⟩,⟨(R (R Z670 u69 69) u79 79),Z1425,Z2222,Z3488⟩,⟨Z921,(R u15 Z1559 15),Z2553,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R u100 Z1847 100),(R Z2829 u56 56)⟩,⟨⟨Z471,Z4093,Z471,Z471⟩,(R u57 Z1248 57),(R u101 Z1999 101),(R u121 Z3138 121)⟩,⟨(R (R u15 Z746 15) u143 143),(R u21 Z1462 21),(R u110 (R u106 Z2367 106) 110),Z3550⟩,⟨Z944,Z1588,Z2610,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3939 u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,Z989,Z1644,Z2662⟩,⟨⟨(R Z270 u5 5),Z4036,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1133 21),(R u37 Z1885 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z521,Z4138,Z521,Z521⟩,(R Z1337 u122 122),(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z796,Z1515,Z2399,Z3651⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1029,(R u101 (R u65 Z1703 65) 101),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z376 u136 136),Z4057,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1180,(R u37 Z1911 37),(R u121 Z2941 121)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4158,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,Z1385,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u85 (R u65 Z875 65) 85),Z1540,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3811⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),(R Z1788 u36 36),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z440 65),Z4077,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u120 Z1221 120),(R u37 Z1969 37),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨Z683,Z1433,(R (R Z2299 u46 46) u173 173),Z3500⟩,⟨Z925,(R u15 Z1563 15),(R (R Z2565 u58 58) u178 178),Z3900⟩⟩,⟨⟨⟨Z146,Z4017,Z146,Z146⟩,(R u21 Z1085 21),(R u100 Z1854 100),(R u120 Z2839 120)⟩,⟨⟨(R Z484 u42 42),Z4099,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u121 Z1265 121),Z2026,Z3155⟩,⟨(R u15 Z780 15),(R u85 Z1487 85),(R u110 (R u106 Z2373 106) 110),Z3559⟩,⟨Z956,(R Z1603 u79 79),(R Z2617 u179 179),(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R Z1654 u128 128),(R u120 Z2678 120)⟩,⟨⟨(R Z298 u69 69),Z4042,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),(R u101 Z1891 101),(R u57 Z2924 57)⟩,⟨⟨(R u15 Z529 15),Z4142,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1341,(R u121 (R u106 Z2093 106) 121),(R Z3259 u128 128)⟩,⟨Z819,Z1519,Z2409,Z3666⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3983,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1036,(R u106 (R u100 Z1749 100) 106),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z401,Z4062,Z401,Z401⟩,Z1193,(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u15 Z621 15),Z4165,(R u15 Z621 15),(R u15 Z621 15)⟩,Z1389,(R (R Z2196 u59 59) u171 171),Z3373⟩,⟨Z897,Z1544,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4003,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1065 85),(R u100 Z1799 100),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z449 65),Z4085,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,(R u37 Z1974 37),Z3105⟩,⟨(R u110 Z710 110),(R Z1443 u76 76),(R u110 (R u101 Z2311 101) 110),Z3517⟩,⟨Z930,(R u15 Z1570 15),Z2586,Z3904⟩⟩,⟨⟨⟨Z155,Z4021,Z155,Z155⟩,(R u85 Z1105 85),(R u100 Z1867 100),Z2849⟩,⟨⟨(R u106 Z503 106),Z4124,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u121 Z1277 121),(R u120 (R u100 Z2043 100) 120),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z784 15),Z1496,Z2383,Z3601⟩,⟨Z967,Z1620,Z2632,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3948,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1014 u28 28) u148 148),(R Z1658 u128 128),(R u100 Z2683 100)⟩,⟨⟨Z333,Z4047,Z333,Z333⟩,(R u85 Z1157 85),(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨Z558,Z4147,Z558,Z558⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u121 Z2106 121),Z3263⟩,⟨Z830,Z1527,Z2416,Z3690⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3987,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1040,(R u106 (R u100 Z1753 100) 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z405,Z4066,Z405,Z405⟩,(R Z1205 u56 56),(R u101 Z1938 101),(R u121 Z3029 121)⟩,⟨(R (R Z665 u69 69) u79 79),Z1393,(R Z2218 u108 108),Z3412⟩,⟨Z903,Z1554,(R u57 Z2490 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4007,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),Z1809,Z2804⟩,⟨⟨Z460,Z4089,Z460,Z460⟩,Z1235,(R u101 Z1987 101),(R u57 Z3117 57)⟩,⟨(R u15 Z734 15),(R u21 Z1449 21),(R u110 Z2358 110),Z3524⟩,⟨Z934,Z1580,(R Z2592 u122 122),Z3910⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4027,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1109 85),(R u37 Z1873 37),(R u120 Z2888 120)⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2047 120),(R u110 Z3204 110)⟩,⟨Z788,Z1504,Z2388,Z3633⟩,⟨Z971,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2643,(R Z3930 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3935 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,Z983,Z1638,Z2649⟩,⟨⟨(R u100 Z186 100),Z4033,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1130 21),(R u37 Z1879 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4134,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1328,(R u120 (R u100 Z2056 100) 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z793,Z1512,Z2394,Z3644⟩⟩,⟨⟨⟨Z35,Z3955,Z35,Z35⟩,Z1026,(R u37 (R u1 Z1678 1) 37),(R u100 Z2689 100)⟩,⟨⟨Z359,Z4052,Z359,Z359⟩,(R u85 Z1169 85),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z576,Z4153,Z576,Z576⟩,Z1375,Z2170,Z3322⟩,⟨(R u85 (R u65 Z862 65) 85),Z1537,(R Z2434 u79 79),Z3703⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3992,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1052 21),Z1782,Z2773⟩,⟨⟨(R Z429 u137 137),Z4073,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u120 Z1217 120),(R u37 Z1959 37),(R u121 Z3040 121)⟩,⟨Z671,Z1427,Z2276,Z3489⟩,⟨Z922,Z1560,Z2560,Z3896⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u100 Z1848 100),(R Z2830 u56 56)⟩,⟨⟨Z473,Z4094,Z473,Z473⟩,(R u57 Z1251 57),(R u101 Z2000 101),(R u121 Z3143 121)⟩,⟨Z777,(R u85 Z1475 85),(R u110 (R u106 Z2368 106) 110),Z3551⟩,⟨Z945,Z1592,Z2613,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3941,(R u1 Z16 1),(R u1 Z16 1)⟩,Z990,Z1646,(R u120 Z2674 120)⟩,⟨⟨(R Z272 u5 5),Z4037,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1140 21),(R u37 (R Z1888 u5 5) 37),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z522,Z4139,Z522,Z522⟩,(R Z1338 u122 122),(R u57 Z2080 57),(R (R Z3237 u59 59) u191 191)⟩,⟨Z797,Z1516,(R u15 Z2400 15),Z3661⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3960,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1030,(R u101 (R u65 Z1704 65) 101),(R u100 Z2693 100)⟩,⟨⟨(R Z378 u136 136),Z4058,(R Z378 u136 136),(R Z378 u136 136)⟩,Z1182,(R (R Z1931 u46 46) u166 166),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z4159,(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,Z1386,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3328⟩,⟨Z883,Z1541,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1061 85),(R u100 Z1796 100),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z443 65),Z4078,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,(R u37 Z1970 37),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨(R (R Z693 u46 46) u142 142),Z1435,(R u110 (R u101 Z2304 101) 110),Z3501⟩,⟨Z926,(R u15 Z1565 15),(R (R Z2566 u58 58) u178 178),Z3901⟩⟩,⟨⟨⟨Z147,Z4018,Z147,Z147⟩,(R Z1102 u150 150),(R u100 Z1857 100),(R u120 Z2840 120)⟩,⟨⟨Z491,Z4100,Z491,Z491⟩,(R u121 Z1268 121),(R (R Z2034 u36 36) u56 56),Z3158⟩,⟨(R u15 Z781 15),(R u85 Z1488 85),(R u110 (R u106 Z2374 106) 110),Z3560⟩,⟨Z957,(R Z1605 u79 79),(R (R Z2618 u59 59) u179 179),(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R Z1655 u128 128),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z300,Z4043,Z300,Z300⟩,(R u21 Z1144 21),(R u101 Z1892 101),(R u57 Z2925 57)⟩,⟨⟨(R u15 Z531 15),Z4143,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1358,(R u121 (R u106 Z2096 106) 121),(R Z3260 u128 128)⟩,⟨Z823,Z1520,Z2411,Z3668⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3984,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1037,(R u100 Z1750 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,Z1194,(R u101 Z1935 101),(R u121 Z3026 121)⟩,⟨⟨(R u15 Z622 15),Z4166,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1390,Z2213,Z3375⟩,⟨Z898,Z1550,(R u110 Z2465 110),Z3821⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4004,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u100 Z1800 100),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z450 65),Z4086,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1226 120),(R Z1983 u167 167),(R u57 Z3106 57)⟩,⟨Z718,(R Z1444 u76 76),(R u101 Z2316 101),Z3519⟩,⟨Z931,Z1571,(R Z2588 u122 122),Z3905⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,(R u85 Z1106 85),(R (R u100 Z1868 100) u108 108),Z2850⟩,⟨⟨(R u106 Z504 106),Z4125,(R u106 Z504 106),(R u106 Z504 106)⟩,Z1282,(R u100 Z2044 100),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u15 Z785 15),Z1500,Z2385,Z3602⟩,⟨Z968,(R (R Z1627 u28 28) u160 160),Z2639,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u148 148),Z1659,(R u120 Z2684 120)⟩,⟨⟨Z336,Z4048,Z336,Z336⟩,(R u85 Z1159 85),(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4148,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u121 Z2109 121),Z3317⟩,⟨(R u21 (R u1 Z836 1) 21),Z1529,Z2420,Z3691⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3988,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1041,(R u100 Z1754 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z406,Z4069,Z406,Z406⟩,(R Z1206 u56 56),(R u110 (R u101 Z1939 101) 110),(R u121 Z3036 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1421,(R Z2219 u108 108),Z3415⟩,⟨Z904,(R u15 Z1556 15),(R u121 Z2516 121),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,Z1811,Z2806⟩,⟨⟨Z462,Z4090,Z462,Z462⟩,(R u57 Z1239 57),(R u101 Z1995 101),(R u57 Z3118 57)⟩,⟨(R u15 Z740 15),(R u21 Z1452 21),(R u110 (R u106 Z2361 106) 110),Z3525⟩,⟨Z936,Z1583,(R Z2593 u122 122),Z3911⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4028,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),(R u37 Z1874 37),(R u120 Z2889 120)⟩,⟨⟨(R u15 Z513 15),Z4130,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u100 Z2048 100),(R (R Z3206 u122 122) u128 128)⟩,⟨Z789,Z1506,(R u15 Z2389 15),Z3635⟩,⟨Z972,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2644,(R Z3931 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3937 u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,Z985,Z1640,Z2651⟩,⟨⟨(R Z188 u76 76),Z4034,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u21 Z1131 21),(R u37 Z1880 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u15 Z519 15),Z4135,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1331,(R u120 Z2057 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z794,Z1513,(R u15 Z2395 15),Z3645⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u101 (R u65 Z1692 65) 101),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,(R u85 Z1170 85),(R u37 Z1908 37),(R u121 Z2939 121)⟩,⟨⟨(R (R Z586 u28 28) u140 140),Z4156,(R (R Z586 u28 28) u140 140),(R (R Z586 u28 28) u140 140)⟩,Z1379,Z2181,Z3323⟩,⟨(R u85 (R u65 Z868 65) 85),Z1538,Z2435,Z3756⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u21 Z1057 21),Z1785,(R Z2775 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4074,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u120 Z1218 120),(R u37 Z1960 37),(R u121 Z3041 121)⟩,⟨Z674,Z1429,(R u37 Z2287 37),Z3491⟩,⟨Z923,(R u15 Z1561 15),(R (R Z2562 u58 58) u178 178),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1081 21),(R u100 Z1850 100),(R u120 Z2837 120)⟩,⟨⟨Z476,Z4097,Z476,Z476⟩,(R u57 Z1254 57),Z2009,(R u121 Z3144 121)⟩,⟨(R u15 Z778 15),(R u85 Z1481 85),(R u110 Z2371 110),Z3555⟩,⟨Z946,Z1597,(R (R Z2615 u59 59) u179 179),Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3942,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z1649,(R u100 Z2676 100)⟩,⟨⟨Z287,Z4040,Z287,Z287⟩,(R u21 Z1141 21),(R u101 Z1889 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨(R u15 Z524 15),Z4140,(R u15 Z524 15),(R u15 Z524 15)⟩,(R Z1339 u122 122),(R u57 Z2083 57),Z3257⟩,⟨Z817,Z1517,(R u15 Z2401 15),Z3663⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3981,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1032,Z1712,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z396,Z4059,Z396,Z396⟩,Z1187,(R u101 Z1932 101),(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4160,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,Z1387,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3351⟩,⟨Z894,Z1542,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4001,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1062 85),(R u100 Z1797 100),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z446 65),Z4083,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u120 Z1223 120),(R u37 Z1971 37),(R (R Z3102 u108 108) u122 122)⟩,⟨(R (R Z695 u46 46) u142 142),Z1438,(R u110 (R u101 Z2307 101) 110),Z3505⟩,⟨Z927,Z1566,(R (R Z2567 u58 58) u178 178),Z3902⟩⟩,⟨⟨⟨Z149,Z4019,Z149,Z149⟩,(R u85 Z1103 85),(R (R u100 Z1865 100) u108 108),(R u120 Z2841 120)⟩,⟨⟨(R u106 Z492 106),Z4101,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u121 Z1271 121),(R (R Z2036 u36 36) u56 56),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z782 15),(R u85 Z1490 85),(R u110 Z2379 110),Z3598⟩,⟨Z959,Z1606,(R (R Z2619 u59 59) u179 179),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3946,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1011 u28 28) u148 148),(R Z1656 u128 128),(R u120 Z2680 120)⟩,⟨⟨(R u15 Z305 15),Z4044,(R u15 Z305 15),(R u15 Z305 15)⟩,(R Z1154 u151 151),(R u101 Z1894 101),(R u57 Z2926 57)⟩,⟨⟨Z532,Z4145,Z532,Z532⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u121 (R u106 Z2100 106) 121),(R Z3261 u128 128)⟩,⟨(R (R Z824 u76 76) u79 79),Z1521,Z2413,Z3670⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3985,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u100 Z1751 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z403,Z4064,Z403,Z403⟩,Z1199,(R u110 (R u101 Z1936 101) 110),(R u121 Z3027 121)⟩,⟨⟨(R u15 Z631 15),Z4167,(R u15 Z631 15),(R u15 Z631 15)⟩,Z1391,Z2214,Z3380⟩,⟨Z899,Z1551,(R u110 Z2476 110),Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4005,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1068 85),(R u100 Z1801 100),(R u120 Z2795 120)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u120 Z1227 120),(R u101 Z1985 101),(R u57 Z3111 57)⟩,⟨(R u15 Z730 15),(R Z1445 u76 76),(R u101 Z2317 101),Z3521⟩,⟨Z932,(R u15 Z1572 15),(R Z2589 u122 122),Z3908⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4025,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1107 85),(R (R u100 Z1869 100) u108 108),Z2858⟩,⟨⟨(R u106 Z505 106),Z4126,(R u106 Z505 106),(R u106 Z505 106)⟩,Z1288,(R u120 Z2045 120),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u15 Z786 15),Z1501,(R u15 Z2386 15),Z3613⟩,⟨Z969,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2641,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u37 (R u1 Z1666 1) 37),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z345,Z4049,Z345,Z345⟩,(R u85 Z1166 85),(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4149,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,Z1370,(R u110 (R u106 Z2148 106) 110),Z3318⟩,⟨(R u21 (R u1 Z842 1) 21),Z1530,Z2425,Z3694⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3989,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1045 21),(R u106 Z1755 106),Z2753⟩,⟨⟨(R u1 Z408 1),Z4070,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1213,(R u110 (R u101 Z1940 101) 110),(R u121 Z3037 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1422,(R Z2220 u108 108),Z3417⟩,⟨Z906,Z1557,Z2537,Z3866⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4011,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1077 21),Z1817,Z2823⟩,⟨⟨Z465,Z4091,Z465,Z465⟩,(R u57 Z1242 57),(R u101 Z1996 101),(R u121 Z3132 121)⟩,⟨(R u15 Z743 15),(R u21 Z1456 21),(R u110 (R u106 Z2362 106) 110),Z3545⟩,⟨Z941,Z1584,Z2594,Z3912⟩⟩,⟨⟨⟨Z179,Z4029,Z179,Z179⟩,(R u85 Z1112 85),(R u37 Z1875 37),(R u120 Z2895 120)⟩,⟨⟨Z515,Z4131,Z515,Z515⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u120 (R u100 Z2049 100) 120),Z3211⟩,⟨Z790,Z1507,Z2390,Z3639⟩,⟨Z979,Z1634,Z2645,(R Z3932 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
