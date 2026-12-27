import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2612791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309933) (lf 57349) (lf 57349)) (lf 100617059377319) (lf 972891882211803272) (lf 68727060930605)) (node (lf 92918464454789) (lf 11879702671) (lf 123709085573321) (lf 1007699)) (node (lf 46730922074117) (lf 1396149973036711974) (lf 123709622509781) (lf 3449251)) (node (lf 119859250946194) (lf 104466222547104) (lf 69825364451415) (lf 3244351))) (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 26940786663433) (lf 7315628109) (lf 69826572574823)) (node (lf 9887797121270329483268) (lf 11215841098488869093392) (lf 8855446076609906966672) (lf 8389615675)) (node (lf 30238247673875) (lf 94905178124558541550665754) (lf 8255152219) (lf 3375385)) (node (lf 999887088542466190) (lf 13490495621) (lf 140202699579599) (lf 3490121))) (node (node (node (lf 4764917767) (lf 109960827043856) (lf 4764917767) (lf 4764917767)) (lf 163831125229612) (lf 6376005711) (lf 132507191861423)) (node (lf 82209907429036952849072136) (lf 1466419) (lf 1531274456545771588) (lf 1711436585126035516)) (node (lf 118209782161559) (lf 8389107757) (lf 68725987057755) (lf 3309861)) (node (lf 10805780625) (lf 12027736550504854511622) (lf 8302034753247350751392) (lf 3490133))) (node (node (node (lf 13745036271621) (lf 1736788) (lf 13745036271621) (lf 13745036271621)) (lf 15906250925) (lf 14966972559) (lf 62129454063665)) (node (lf 14161191059) (lf 1387141674136125476) (lf 1761367) (lf 140204578824383)) (node (lf 1261021641035644936) (lf 17114325179) (lf 139103053766869) (lf 3178801)) (node (lf 99517413499013) (lf 40136939708425) (lf 13208364209916567371846) (lf 3440993)))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 1106053) (lf 1106053)) (lf 127005875314855) (lf 1695949) (lf 16980517101)) (node (lf 110512261111941) (lf 16040452263) (lf 123709085573265) (lf 679987)) (node (lf 46732801122309) (lf 100617327796375) (lf 123709622509721) (lf 3383707)) (node (lf 2214764557) (lf 12752126112) (lf 123710025195735) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3416479) (lf 13221568645) (lf 13221568645)) (lf 10920940888539839889416) (lf 14832771277) (lf 69826572574767)) (node (lf 112161729937549) (lf 11879702673) (lf 5704933395) (lf 16980599003)) (node (lf 47832447000599) (lf 12819325083) (lf 8255135771) (lf 3490073)) (node (lf 999903581216882830) (lf 14295801989) (lf 9371954918371161194702) (lf 3244363))) (node (node (node (lf 11208302727) (lf 109962437656616) (lf 11208302727) (lf 11208302727)) (lf 12483674284) (lf 5302181903) (lf 140203773255855)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 1531274456545656852) (lf 139104999932092)) (node (lf 12282159239) (lf 12685058221) (lf 8389369947) (lf 3375401)) (node (lf 29140078370853) (lf 127008023060679) (lf 1013430876934635680) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 1884262) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 53331750412361) (lf 13577312605488510795824)) (node (lf 14161240211) (lf 1387141674136010772) (lf 1540282755446358086) (lf 140203706269886)) (node (lf 119307817394325) (lf 1564847) (lf 139103053717709) (lf 3424565)) (node (lf 810742502202318980) (lf 12101532530700077023300) (lf 131407143297191) (lf 3539297)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 127005338427527) (lf 1679437) (lf 139104396091565)) (node (lf 110512261243017) (lf 8781505959783715618958) (lf 132506252353741) (lf 2056371)) (node (lf 99516071190661) (lf 104465886920854) (lf 119311307448473) (lf 3326221)) (node (lf 4093812749) (lf 42336097181701) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 11074183301) (lf 3539325) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 15906480325) (lf 69826438094895)) (node (lf 96216999387271) (lf 97318390276241) (lf 14698586323) (lf 16846119099)) (node (lf 10268893331) (lf 9224227824150620029082) (lf 14832853147) (lf 3326235)) (node (lf 6509830161) (lf 56630151028807) (lf 1585320401457348688) (lf 3457357))) (node (node (node (lf 11208417415) (lf 1474612) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 14027448519) (lf 1144046262788145326)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 121510599237781) (lf 69827243663455)) (node (lf 7896026202252887867526) (lf 1135011022429913260) (lf 68725987057741) (lf 3506473)) (node (lf 1315075283132653572) (lf 118211393151111) (lf 15906660517) (lf 3359067))) (node (node (lf 79791760533807327459983364) (lf 3288719399) (lf 53331750395977) (lf 132507192107185)) (node (lf 29138736029715) (lf 103366241173652) (lf 122610110882003) (lf 3195139)) (node (lf 972861642219094152) (lf 17114325179) (lf 1135028616763703500) (lf 3359031)) (node (lf 56628003282983) (lf 12101532530700077006856) (lf 130857387475110) (lf 3342691)))) (node (node (node (node (lf 4630585349) (lf 3424627) (lf 4630585349) (lf 4630585349)) (lf 1035927981531652230) (lf 5436448781) (lf 15906480301)) (node (lf 7379454317793297612932) (lf 26941055115281) (lf 132505178546321) (lf 137454121795762)) (node (lf 810731505810817156) (lf 8254890043) (lf 1008925627905540248) (lf 3358995)) (node (lf 10478164998020239933460) (lf 117111747322053) (lf 17114603743) (lf 3375433))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (lf 92919873962120) (lf 15906480269) (lf 132507192058063)) (node (lf 13892706439) (lf 16174686377) (lf 1744981) (lf 1711436586065690716)) (node (lf 12282175639) (lf 8389107771) (lf 16846119067) (lf 3490077)) (node (lf 15100813465) (lf 56630687948871) (lf 1585320401457250336) (lf 3375445))) (node (node (node (lf 1122313) (lf 131954818023496) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 14966972615) (lf 62129856946225)) (node (lf 82814444134824463330082835) (lf 837769598330101906) (lf 990910679573217428) (lf 1720444884832075838)) (node (lf 18143619751945) (lf 1432179320012849198) (lf 8389369941) (lf 3244331)) (node (lf 11611218085) (lf 1035945575462789254) (lf 129757540286628) (lf 3211615))) (node (node (lf 92919001325703) (lf 7449468967) (lf 53331750363153) (lf 1085498367919390896)) (node (lf 1677893637) (lf 1499191) (lf 999917878962176150) (lf 3293443)) (node (lf 1270064576834265106) (lf 17114325167) (lf 69825498701915) (lf 3506487)) (node (lf 56628540203047) (lf 7969930299079227113608) (lf 57731273269289) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 96218610196615) (lf 745549) (lf 62129722466349)) (node (lf 110510650499205) (lf 16040468655) (lf 132505178595529) (lf 1007667)) (node (lf 46732801155093) (lf 1396149973036711958) (lf 119311441764553) (lf 3482023)) (node (lf 2214813717) (lf 12752224432) (lf 69825364418639) (lf 3277119))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (lf 26940786647049) (lf 7315496973) (lf 62129856897103)) (node (lf 112709673787525) (lf 11216124826914795126800) (lf 1728595) (lf 8523833435)) (node (lf 47830433718291) (lf 12819341499) (lf 6241869851) (lf 3408153)) (node (lf 999903581619568790) (lf 14295867589) (lf 14967038159) (lf 3539273))) (node (node (node (lf 4765048839) (lf 116557896908816) (lf 4765048839) (lf 4765048839)) (lf 1433773) (lf 7449747535) (lf 140203773452495)) (node (lf 82209907429036952849055752) (lf 3691421747) (lf 1531274456545771540) (lf 139105067180221)) (node (lf 12282159251) (lf 12685107381) (lf 6510321755) (lf 3227943)) (node (lf 15100813465) (lf 118211393167559) (lf 1013431976714764448) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 1753174) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 16040714383) (lf 13577312605488510992464)) (node (lf 12013723795) (lf 1387141674136125460) (lf 52232641470535) (lf 140204511707358)) (node (lf 1261025489527685128) (lf 12819292335) (lf 123709890928845) (lf 3309873)) (node (lf 12148121765) (lf 57729796874311) (lf 13208364209916567371814) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 127004935774343) (lf 1794253) (lf 16175177933)) (node (lf 92919001391241) (lf 12819226767) (lf 123709085556937) (lf 1666398938913718322)) (node (lf 99516071190675) (lf 104465887019174) (lf 119311441666201) (lf 3178761)) (node (lf 4093911061) (lf 12617908384) (lf 140202833862875) (lf 3178821))) (node (node (node (lf 10000375941) (lf 3441021) (lf 10000375941) (lf 10000375941)) (lf 10920940892388331929608) (lf 15906513101) (lf 62129856700463)) (node (lf 112161729912964) (lf 16174686383) (lf 6107619411) (lf 16980598971)) (node (lf 47832446984211) (lf 16845889723) (lf 104576584825608357357961242) (lf 3522841)) (node (lf 1318945) (lf 954875284611965060) (lf 1843297) (lf 3260747))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 7449862223) (lf 1144046262788341966)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 119311307530389) (lf 1139548160517701820)) (node (lf 14429642887) (lf 16980091061) (lf 53332555767885) (lf 3408169)) (node (lf 24741763391493) (lf 118210990497927) (lf 1859683) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 1966192) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 62127843434569) (lf 13577312605488242360368)) (node (lf 7748434236364146507923) (lf 103915996995749) (lf 1540282755446358038) (lf 1148555359906676926)) (node (lf 720660063086346376) (lf 17114325167) (lf 1008927827197329612) (lf 3473717)) (node (lf 1368103) (lf 12101424440460528091144) (lf 130857387704518) (lf 3162467)))) (node (node (node (node (lf 872488965) (lf 3506545) (lf 872488965) (lf 872488965)) (lf 127005875298439) (lf 5436448837) (lf 132507057627309)) (node (lf 6198790635083801870468) (lf 1450033) (lf 123709085556881) (lf 1859795)) (node (lf 117108257235077) (lf 855784546461073558) (lf 123709622395033) (lf 3326223)) (node (lf 6241296397) (lf 46734143692805) (lf 15101321431) (lf 3227975))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 13758931085) (lf 13503521126143398363182)) (node (lf 11745239183) (lf 11879686289) (lf 14295916691) (lf 1144052860663316666)) (node (lf 100615582834835) (lf 1548349) (lf 16846151899) (lf 3375389)) (node (lf 53328528744465) (lf 56630687899719) (lf 12986944728738600452128) (lf 3490125))) (node (node (node (lf 13355901063) (lf 1490998) (lf 13355901063) (lf 13355901063)) (lf 4094009381) (lf 14966989007) (lf 1144045712428351662)) (node (lf 1204243) (lf 12550856883) (lf 119311307415701) (lf 69827243532351)) (node (lf 1253401) (lf 1564735) (lf 6510321741) (lf 3522857)) (node (lf 1315079681447600132) (lf 127008023044231) (lf 15839543492) (lf 3391835))) (node (node (lf 84122371432583) (lf 4228259887) (lf 62127843418185) (lf 132507124990160)) (node (lf 46730922074131) (lf 99517749035156) (lf 119311441748119) (lf 3227907)) (node (lf 972865490711134344) (lf 12819292335) (lf 1135030266232471756) (lf 3408183)) (node (lf 30239321546759) (lf 119310502125705) (lf 1071983720075411622) (lf 3359079)))) (node (node (node (node (lf 2483134469) (lf 3506547) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 6241755205) (lf 139104127393965)) (node (lf 1155085) (lf 62125695672361) (lf 132506252353681) (lf 2056315)) (node (lf 954846693886673028) (lf 4228341787) (lf 1008925627771322520) (lf 3490067)) (node (lf 10478164998020239884300) (lf 13758963909) (lf 140202699612375) (lf 3408201))) (node (node (node (lf 1543577607) (lf 3473791) (lf 1543577607) (lf 1543577607)) (lf 96768366002312) (lf 8707854109071898083468) (lf 132507192058031)) (node (lf 13892968591) (lf 132503030800529) (lf 51132995624981) (lf 1711436586065690684)) (node (lf 14429659287) (lf 4094074925) (lf 9224371956933029675162) (lf 3522845)) (node (lf 1319057) (lf 56630687883271) (lf 1585320401323032608) (lf 3391829))) (node (node (node (lf 22541666164743) (lf 1638472) (lf 22541666164743) (lf 22541666164743)) (lf 11879686309) (lf 16040714439) (lf 62129856716849)) (node (lf 10134659219) (lf 1482805) (lf 972894631594852500) (lf 1720444884831944766)) (node (lf 10330320810210796666888) (lf 1432213954964701230) (lf 8389369933) (lf 3260715)) (node (lf 99517145063557) (lf 1035945575865442438) (lf 15839297700) (lf 3318163))) (node (node (lf 110511187370119) (lf 7449600047) (lf 62127843385361) (lf 132507124760752)) (node (lf 3556974613) (lf 34638307680295) (lf 972895731106496662) (lf 3326211)) (node (lf 12550627475) (lf 12819341489) (lf 53332690001999) (lf 3522871)) (node (lf 56628540137479) (lf 936859236700815496) (lf 62129453998121) (lf 3506535))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 745551) (lf 1639371844329504812)) (node (lf 92919001325701) (lf 12819226791) (lf 114912858284177) (lf 811091)) (node (lf 3556941829) (lf 1396146124410372118) (lf 119311441764505) (lf 3514795)) (node (lf 4093911067) (lf 12752224416) (lf 12913153249393756520526) (lf 3309887))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (lf 10920688686960707141640) (lf 100344827939109294114897932) (lf 62129856897071)) (node (lf 112711552868493) (lf 11879702697) (lf 5839167571) (lf 8523833403)) (node (lf 30238247673863) (lf 12685107355) (lf 6376087635) (lf 3424537)) (node (lf 999903581619568782) (lf 117111747289221) (lf 17114587351) (lf 3162443))) (node (node (node (lf 9597689991) (lf 1179664) (lf 9597689991) (lf 9597689991)) (lf 1532077) (lf 6375989319) (lf 140203773452463)) (node (lf 97316511015049) (lf 3959857203) (lf 1531270608053633044) (lf 139105000063196)) (node (lf 14429642899) (lf 16980091067) (lf 68725718605909) (lf 3309863)) (node (lf 15100813457) (lf 127007486189767) (lf 1013431976714698912) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 1835104) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 8781650092566125265038) (lf 13577312605488510992432)) (node (lf 14161207443) (lf 1387137825643986964) (lf 52232641470487) (lf 140204511707326)) (node (lf 1261025489527668744) (lf 1564855) (lf 139103322218709) (lf 3375413)) (node (lf 11611185285) (lf 57729796874309) (lf 13208337187768711561254) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 1794255) (lf 16175177901)) (node (lf 110511187435657) (lf 16040583343) (lf 132505178579145) (lf 2056419)) (node (lf 117108257235091) (lf 104465887019158) (lf 123709622493385) (lf 3178765)) (node (lf 6241394709) (lf 1613893) (lf 15101321435) (lf 3227973))) (node (node (node (lf 11074117765) (lf 3473789) (lf 11074117765) (lf 11074117765)) (lf 10920940892388331913224) (lf 14027432077) (lf 69826438291535)) (node (lf 1216014783430647814) (lf 132503030849681) (lf 5839151123) (lf 17114816731)) (node (lf 47832446984199) (lf 12550824091) (lf 14967087323) (lf 3244315)) (node (lf 2214797329) (lf 1630279) (lf 53332690051105) (lf 3293515))) (node (node (node (lf 11208351879) (lf 131952670539816) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 7449731087) (lf 1144046262788341934)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 117112149942421) (lf 139104060407996)) (node (lf 14429905047) (lf 16980091053) (lf 68725987057749) (lf 3424553)) (node (lf 29139809902597) (lf 127007083520135) (lf 23757373539) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 2064508) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 62128917192783) (lf 13577312604388730732592)) (node (lf 1220629) (lf 103915996881045) (lf 1540278906820018198) (lf 3162371)) (node (lf 7969714099905612644488) (lf 2089151) (lf 1135030266232520916) (lf 3506485)) (node (lf 30239724216359) (lf 12101532526851584983048) (lf 130857387704486) (lf 3228003)))) (node (node (node (node (lf 1409359877) (lf 3359091) (lf 1409359877) (lf 1409359877)) (lf 819750800968704134) (lf 6241787981) (lf 16980484301)) (node (lf 7379382255801213173892) (lf 26941189333009) (lf 132506252353737) (lf 1859763)) (node (lf 117110136316053) (lf 1531963) (lf 1008925627905638600) (lf 3457297)) (node (lf 10478020867438598586380) (lf 1459208065542299652) (lf 140202833862863) (lf 3293511))) (node (node (node (lf 13221798021) (lf 3383707) (lf 13221798021) (lf 13221798021)) (lf 96768366002340) (lf 15906611405) (lf 13503584176538181550126)) (node (lf 13892722831) (lf 16174686381) (lf 14698602707) (lf 2072701)) (node (lf 118207768879251) (lf 4094124085) (lf 14967070875) (lf 3391773)) (node (lf 10805780625) (lf 47833655336967) (lf 1585320401457348640) (lf 3359055))) (node (node (node (lf 13356032135) (lf 139650191573046) (lf 13356032135) (lf 13356032135)) (lf 3020201997) (lf 16040730831) (lf 1974385)) (node (lf 1812111379) (lf 12282388627) (lf 121510330671253) (lf 69826438225983)) (node (lf 18143619768341) (lf 69823216705591) (lf 8389402717) (lf 3162411)) (node (lf 99517413531813) (lf 963883583378350214) (lf 15839543460) (lf 3440987))) (node (node (lf 92918464454791) (lf 7449485359) (lf 62128917192781) (lf 132507124990128)) (node (lf 3556941843) (lf 846776247694688404) (lf 119311441649815) (lf 3252619)) (node (lf 972865490711117960) (lf 140200551833775) (lf 1826911) (lf 3424567)) (node (lf 56628540153895) (lf 119311039013001) (lf 62129454243913) (lf 3408231)))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 26940786663461) (lf 7315497029) (lf 1135039063399170220)) (node (lf 1140957189) (lf 62125695672337) (lf 8855446076609906966728) (lf 8523849851)) (node (lf 954862087049461892) (lf 8254906427) (lf 1794139) (lf 3522835)) (node (lf 10805797015) (lf 14295834821) (lf 14967070935) (lf 3424585))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (lf 96768365985928) (lf 1695823) (lf 140203907735759)) (node (lf 927837190414786694) (lf 16174686353) (lf 46734814781461) (lf 1711436586065559612)) (node (lf 100615582834823) (lf 68723570810925) (lf 1810525) (lf 3178789)) (node (lf 15100813457) (lf 12027664488512367419398) (lf 123710025179345) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 123159530176596) (lf 40133852209159) (lf 40133852209159)) (lf 12685025453) (lf 13893165199) (lf 62129722695761)) (node (lf 10403094675) (lf 33538661834789) (lf 990909030104334484) (lf 1720444884026638398)) (node (lf 10330320810210796666888) (lf 12819325111) (lf 123709890978005) (lf 3309867)) (node (lf 12148088997) (lf 1646665) (lf 1892455) (lf 3375457))) (node (node (lf 110512261111943) (lf 11879702695) (lf 62128917192721) (lf 132506990543024)) (node (lf 5704458261) (lf 34638307680279) (lf 999917878962077846) (lf 3350935)) (node (lf 14698111123) (lf 12819341473) (lf 69825498701911) (lf 3391803)) (node (lf 10847144907794660253702) (lf 972888033719779464) (lf 1941613) (lf 3539303))))) (node (node (node (node (node (lf 141838207991812) (lf 3342703) (lf 141838207991812) (lf 141838207991812)) (lf 100616656707719) (lf 181425459019852) (lf 1639378441399271468)) (node (lf 110511187370117) (lf 11745419407) (lf 132506252353743) (lf 811059)) (node (lf 5704687637) (lf 1396149973036613654) (lf 123709622509769) (lf 3547567)) (node (lf 4093861909) (lf 104466222547104) (lf 12913288357932669026382) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (lf 10920940892388331929636) (lf 14027432133) (lf 69826572574799)) (node (lf 94567664820356) (lf 97318524493969) (lf 6107603027) (lf 17114833147)) (node (lf 47830433718279) (lf 16845873339) (lf 6376087579) (lf 3473689)) (node (lf 999903581619536014) (lf 13758931077) (lf 17114587343) (lf 3195211))) (node (node (node (lf 10134560903) (lf 1245208) (lf 10134560903) (lf 10134560903)) (lf 1532079) (lf 7449731143) (lf 131407143362735)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 12544200348022960848916) (lf 139105000063164)) (node (lf 118209782145171) (lf 139100906021045) (lf 6241869909) (lf 3326247)) (node (lf 1351717) (lf 113812943986823) (lf 1013431976446263456) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 131956831289446) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 1712209) (lf 111225344864161882050265136)) (node (lf 12013756563) (lf 11363464594523139899412) (lf 52232641372183) (lf 140204511576254)) (node (lf 119307280507029) (lf 17114325175) (lf 139103322218701) (lf 3391797)) (node (lf 12148056197) (lf 44535120437257) (lf 13208364209916567142438) (lf 3514795)))) (node (node (node (node (lf 9798992004) (lf 3457393) (lf 9798992004) (lf 9798992004)) (lf 127005875364007) (lf 14631420108) (lf 139104396091597)) (node (lf 110512261177481) (lf 16040452239) (lf 114912724066449) (lf 2056403)) (node (lf 117110136283283) (lf 100617260679318) (lf 123709622493337) (lf 3244301)) (node (lf 6241624097) (lf 46734412161093) (lf 123710025162959) (lf 3342661))) (node (node (node (lf 13221601413) (lf 3506557) (lf 13221601413) (lf 13221601413)) (lf 92919941079177) (lf 14832738501) (lf 69826438291503)) (node (lf 9731956871) (lf 11879686313) (lf 14430150867) (lf 17114816699)) (node (lf 10256777044238822162438) (lf 16845856923) (lf 16846135515) (lf 3277083)) (node (lf 6509830169) (lf 47834058006599) (lf 53332689952801) (lf 3342667))) (node (node (node (lf 13355835527) (lf 1376296) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 100949364644900102929432590) (lf 1080995317645164718)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 121510599237829) (lf 2089087)) (node (lf 118209782145159) (lf 139100905971885) (lf 6510321749) (lf 3457321)) (node (lf 29140078338053) (lf 127008023109831) (lf 1892579) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 2080894) (lf 40134926082057) (lf 40134926082057)) (lf 1433647) (lf 53331750412305) (lf 132507192107217)) (node (lf 1677893651) (lf 103366241173668) (lf 1540282755446259734) (lf 3187075)) (node (lf 972865490711134356) (lf 140200551866551) (lf 1135030266232520908) (lf 3522869)) (node (lf 25841275035655) (lf 12101532530700077023240) (lf 127008761233574) (lf 3309923)))) (node (node (node (node (lf 2483101701) (lf 3391859) (lf 2483101701) (lf 2483101701)) (lf 1035923583082487942) (lf 7315529805) (lf 16980484269)) (node (lf 7379454313395251101828) (lf 62125695688745) (lf 123709085524113) (lf 1728691)) (node (lf 117110136283269) (lf 4228358203) (lf 977398781112287384) (lf 3522833)) (node (lf 10478164982626674442252) (lf 1459212463857246212) (lf 15101321423) (lf 3342663))) (node (node (node (lf 7231862348606289805445) (lf 3408255) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 792726454291169416) (lf 14832738445) (lf 140203907735783)) (node (lf 11745222791) (lf 11879653521) (lf 14430134419) (lf 68726792364093)) (node (lf 10268893319) (lf 68723570860085) (lf 14698569883) (lf 3440925)) (node (lf 1319065) (lf 56629748359175) (lf 12986944728738600452128) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 126457259802696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234853) (lf 14027448463) (lf 62129856946257)) (node (lf 1812127763) (lf 12550824083) (lf 990910679573217476) (lf 1720444884832075870)) (node (lf 13745439023113) (lf 69823216672815) (lf 68725718556749) (lf 3195179)) (node (lf 95119098552453) (lf 1035941177416278150) (lf 15168209060) (lf 3490139))) (node (node (lf 110510650499207) (lf 4228243495) (lf 62128917192777) (lf 1085498367919390896)) (node (lf 46732801122323) (lf 103366241058964) (lf 999917878962176198) (lf 3260675)) (node (lf 1269787) (lf 17114325175) (lf 53332690034775) (lf 3473719)) (node (lf 56627600613383) (lf 972891882211819716) (lf 62129454243881) (lf 3424615)))) (node (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 5167947789) (lf 1957999)) (node (lf 5167521805) (lf 62125695639569) (lf 8855378520966094717072) (lf 8389615707)) (node (lf 1237015) (lf 8254873627) (lf 6376104027) (lf 3277079)) (node (lf 855771900466610318) (lf 117111478853765) (lf 17114587355) (lf 3457353))) (node (node (node (lf 2617434119) (lf 3539327) (lf 2617434119) (lf 2617434119)) (lf 483373) (lf 5436465223) (lf 140203907735727)) (node (lf 44531361882121) (lf 8855234388183685070992) (lf 51132995510293) (lf 14020088513050138345532)) (node (lf 118207768879239) (lf 8389107765) (lf 53332555817045) (lf 3227941)) (node (lf 1843361) (lf 12027736546106405347334) (lf 1013431976714764496) (lf 3473749))) (node (node (node (lf 40134925950983) (lf 131955623329876) (lf 40134925950983) (lf 40134925950983)) (lf 11879686285) (lf 16040845519) (lf 62129722499121)) (node (lf 12013707411) (lf 11363464594523139899412) (lf 990910679573102740) (lf 14093884496544365527102)) (node (lf 1261025489527685140) (lf 1564859) (lf 139103322218715) (lf 3326251)) (node (lf 11342749829) (lf 44535120453701) (lf 57731273482279) (lf 3408225))) (node (node (lf 84122371432581) (lf 12819243183) (lf 101553901283135817486237712) (lf 1007715)) (node (lf 29138736029701) (lf 34638307581975) (lf 999917328870719638) (lf 3416479)) (node (lf 14698373275) (lf 12685025441) (lf 69825498701903) (lf 3211583)) (node (lf 10847144912193109417990) (lf 972891882211819656) (lf 68727060930637) (lf 3178861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13a2438c3b309d1 0x1f82439c3b90af6 0x16d4392c725103e 0x21de166830c90eb) (w 0x13aa43cc69d0db5 0x1a04260487b894a 0xdac124487d8d72 0x1a0436d436186c2)) (q (w 0x1c243e284ee90ff 0x40c17148818e42 0x168427b48838586 0x221e41a87c4910b) (w 0x1a1c18248898f32 0x1c143fc87790bca 0x13bc3e587cd0e06 0x1c0e1d985f903ea))) (q (q (w 0x1c84445c8350ee1 0xb0c0af8303111b 0x20a4413488f8206 0x1ae4449c7df1123) (w 0x7b418048958b6a 0x1d640e8824106ae 0x1bcc37786f50e7a 0x2f244bc0070dda)) (q (w 0x1a542f64899851e 0x2276094815e9137 0x1b8a44fc6210db1 0x182436248a18d1e) (w 0x1c82452c6a91147 0x22a627588a7910e 0x22ae36d86830605 0x1c0438288390ef2)))) (q (q (q (w 0x13aa456c7c90f9a 0xb0c18148af8d12 0x22ce35386c49163 0x13e245ac4a50985) (w 0x20d441948b78276 0x22ee09b800e9173 0xf0c27e48bd8262 0xe7c26d48bf8b1e)) (q (w 0x224440548c1822e 0x231633186b91187 0x602463c0fb05c5 0x5ca464c2d505a6) (w 0xda412448cb8372 0x6dc0b948cd86be 0x216c2888860919f 0x216a469c84711a3))) (q (q (w 0x211c46ac8650a26 0x1cd6414873491af 0x1a9c36448d98fbe 0x1f1441a87b891b7) (w 0x237e0df886491bb 0x23863b4881f0e6d 0x1e9a16fc2df0336 0xdb40cf48e39046)) (q (w 0x239e1a588da91cb 0x20cc474c8350fb9 0x1a2a475c5b91067 0x1da240ac709102a) (w 0xdb437348ed903e 0x20443e548ef8b4a 0x222c3b248f18ff2 0x23d61bb831091e7))))) (q (q (q (q (w 0x1eea47bc3770619 0x23ee3ef88f99052 0x13a4474c8e90f89 0x23fe1e485ee91fb) (w 0x5e23f2c7e70fc9 0xb9218fc529063e 0x13ea294c6ff0ece 0x207c3de49018792)) (q (w 0x66c26387371207 0x241e34086d6920b 0x6dc472490989d2 0x242e47d85b291cb) (w 0x1b1a1ccc39909ad 0xf2c27e490d8d4e 0x149c29185b2921f 0x244e15782489223))) (q (q (w 0xb9248ac4950b91 0x45443049178586 0x1824366491990a2 0x247634886c69237) (w 0x1eb239cc7050e71 0x904203875d0fb6 0x248631f8248923f 0x248e08782d105e1)) (q (w 0x1126224844d1211 0x19d2226c2b90705 0x1b22484c6090c7e 0xdb41c449258696) (w 0x1bf43af4927836e 0x81c188475f8482 0xdb40d3492986ca 0x24b616a830c9257)))) (q (q (q (w 0x22da497c6ab0491 0x96c12448b78b4a 0x24ce41487669263 0x1f0449ac7e70ed9) (w 0x216c2858862926f 0x24ee47d85ba9273 0x92249ec2010621 0x24ec264436f86de)) (q (w 0x25063f387c0927f 0x13f24a1c5fd0d99 0x20d43f949458b26 0x252635186da928f) (w 0x14ea4a5c697061d 0x3740cf494d8d52 0x25460db816a929f 0x13124a9c6090ce9))) (q (q (w 0x1d7412049558d12 0x14b4217840e8ebb 0x255e2e385c908b2 0x24ae0df85991255) (w 0x66a4acc87f09d5 0x23b4415495b8aaa 0xcfc35e82e312bb 0x1af24afc0fb0aaa)) (q (w 0x155435e496192ba 0x25961ce84da92c7 0x5ca4b3c1b10b6d 0x10ac2e94969811a) (w 0x20a43a5496b884e 0x14d42d4496d8ece 0x14d60d3819f08b2 0x1a624b7c39d0bad)))))) (q (q (q (q (q (w 0x9c4b749718d62 0x25d634482e292e7 0x18cc20388e31005 0x25e60e385d492ef) (w 0x20e44bdc81f0f91 0x207c3ce497d89d2 0xfbc4c0c7e112ff 0x261635386e29307)) (q (w 0x20e43bac81f0ee9 0x1b6c4c4c301130f 0x263640e86f29317 0x18724c7c0070eb2) (w 0x26462e985d704ce 0x1d324c9c34f0491 0x264a3a6c80d103e 0x26343d44993868e))) (q (q (w 0x1baa4c6c407000e 0x209c35e49958d22 0x224c35e49978dfe 0xc124cdc5bb1333) (w 0xb82384c7090ee2 0xb34179499d8586 0x26862be84e8933f 0x268e3dd88290f35)) (q (w 0x18542e949a587d2 0x26a61618300934f 0x1bea4d5c1e305dd 0xb4407546fb8dfa) (w 0x26b635686988dfb 0xc324d7c2d30d31 0x1f9c3e649b186ca 0xe524d9c7790f9b)))) (q (q (q (w 0x1e944dac6ef0f16 0xb4c12449b7880e 0x153c08384c29373 0x26f644985ba9377) (w 0x16d247ec8fd0b69 0x20ac35c49bf91f6 0x270626187bd0e02 0x13a24e1c333070d)) (q (w 0x11dc2dd49c5894a 0x1144309840e938f 0x22d24e4c67b0cea 0x26642da49cb8206) (w 0x273e47485b4939b 0xc124e8c6af0491 0x1f9c3d049b39366 0x1cae383872a93a7))) (q (q (w 0x11f42dc49d582ca 0x276623385ba93af 0x13244edc9031055 0x175c2fe838d0d72) (w 0x1a0426149dd8baa 0x20ac3e089df8d7a 0x1da43b687010e0a 0x1bd437980068e0b)) (q (w 0x1c043de84c28de7 0x1af4171882b0d12 0x71c2ed46f58e0a 0x23744d047018bfa) (w 0xe0a3b4c4a50986 0xe1a3dec28504fa 0x5923e0c28504fa 0x1a40b1487590ea))))) (q (q (q (q (w 0x25c625a897093c3 0x1ae2403c75f100d 0x1ffc302441d883a 0x278e20387a50dde) (w 0x279610789b90619 0x1d4a4f3c2cd05dd 0x27a611587538e0e 0x9223bdc7070ef5)) (q (w 0xd4c36c49eb840a 0x27b614986590702 0x27be23b85fb07dd 0x40c48b49f180de) (w 0x1c1e383876e922f 0x279a3b7c98f0481 0x26042dd498f83c6 0x27d638282e293e7))) (q (q (w 0x1d6412049f78d06 0x27e634383008eb3 0xfb24fdc6810d71 0x1ea420349fd80de) (w 0x27fe1a182488f53 0x203a500c6810d79 0x280e3f1880f9022 0x1c8a502c5bb0cda)) (q (w 0xb92503c7671052 0x1bfc3b387bb12aa 0x98c17847bb8f36 0x282e08182e49413) (w 0x1c9c3cfc8110f3d 0x39e07382d8941b 0x1b2a16cc9a30989 0x1c942dd4a0f8c2e)))) (q (q (q (w 0x1752509c1651423 0x22340b14a158c2e 0x23e43914a17860e 0x286e2a584c09433) (w 0x1bbe37786ed000d 0x1d3a50ec3650701 0x287e393874f9022 0x1bb600389b50dd9)) (q (w 0x4a444e88a709d9 0x6bc2da49b5894a 0x288e4d984ec9443 0x28962618a1902bd) (w 0x21da513ca190985 0x4940b14a2986ca 0x28b60dd83809457 0x1b92517c77f06b1))) (q (q (w 0x12944d04a318d4e 0x28ce34186d69343 0x285251aca0705c9 0xb0c1824a3784b6) (w 0x28ee25784f89473 0x175a51ec7dd0b69 0x1a242764a3f8752 0x290e1bb86ea9483)) (q (w 0x291617186830d79 0x1bfe37f8767104e 0x1d9e394893505c5 0x209e27788e90b71) (w 0x1cd60cc87350e45 0x137a49aca0d02c5 0xe742004a478752 0x292e1ce84d69493))))))) (q (q (q (q (q (q (w 0x1a62526c11f034d 0x1fa2527c4b305aa 0x1db452249d593aa 0x11dc4134a51905e) (w 0x29562a7876894a7 0x10b424e4a57820e 0x1d2252cc0cf018e 0x26ea3b8c771106a)) (q (w 0x24ee252854f1276 0x27d252dc0ed02dd 0x6824fac33f020e 0x201c3194a5d81ba) (w 0x195c19b844304f6 0x16c436b887904b2 0x1f7441c86b90d7a 0x1f2441a881f104a))) (q (q (w 0x153434e89a10f8a 0xcbc19686988887 0x110e2be8442865f 0x1f16300833d0d75) (w 0x16c23e4c4710b61 0x238c3ec49a191d2 0xa1c05e48e3880e 0x2986048817494bf)) (q (w 0xbca4ffc34913fd 0x23cc1714a6383ce 0x299630c85d291e7 0x8aa533c4510b81) (w 0x12bc26d474d8e9a 0x27d62ac89f494d3 0x22d4535c9db0d79 0x29b619f81070ab2)))) (q (q (q (w 0x29be33d842b0ce9 0x8ac538ca1f02c9 0x8aa539c06f0bf6 0x178253ac5fb00de) (w 0x27fa53bc4ed0d0a 0x29e61c483850552 0x3f453dc5591169 0xe2c159836094fb)) (q (w 0x96c1774a7f870a 0x2a0613086c70d22 0x130a541c47b07dd 0x1a742ac8a6b94d6) (w 0x2a1e05980ce950b 0x130a544c6210dad 0x173c2f74a8b8ab2 0x2a3e3228248951b))) (q (q (w 0xe14141825d057d 0x268c1f84a918712 0x2a562c784f69527 0x2a5e25a858909ed) (w 0x57254cc147001d 0x23742614a9b823e 0x1a44204a9d90f6 0x1f9c3fd484180de)) (q (w 0x2a862cc86e6953f 0x13b2551ca2702b9 0x1e82552c5e711e2 0x3f454247a1953e) (w 0xfbc506815c953f 0x14c02a830e954f 0x36c018800e9553 0x2aae16682f113ce))))) (q (q (q (q (w 0x247a556c45b0ca1 0x1792317c62d0c5e 0x173c2f64aaf8d0a 0x203640f880c9563) (w 0x85a559c7f70cca 0x160448f4ab5850a 0x105c300835506ae 0x199436c86d70882)) (q (w 0x207c40488390cd6 0x179c3f987f7106a 0x1fce310869d03ea 0x178a55bc8090cd5) (w 0x1240b94ab39566 0xc345548ab49573 0x2ad60a084fb061e 0xecc45a88dd09d9))) (q (q (w 0x9c17948dd894a 0xe2255dc11102ea 0x156435e4abd8556 0x159c24585c8957f) (w 0x1afe4ed86be9583 0xe141c582b51199 0x1fe640887f893b7 0x171a561c5930b8d)) (q (w 0x17ca562c4870b1e 0x940b74ac7875a 0x20343ce4ac982e6 0x203613e83888f3b) (w 0x2b2e1a489ff119a 0xe141c582b31199 0xaa40598290959b 0xd244ff8acb119a)))) (q (q (q (w 0xad41244291959a 0xe141c5835d06c6 0x7ac1d685ee9597 0x2b46107830a959f) (w 0x922569c4950cf5 0xd9c1854ad586ba 0x2b662808a3a95af 0x1b1a56dc5fd0bb1)) (q (w 0x9fc4984add8c12 0x2b7e0768a8a9263 0x19b2570c04b0bdd 0x175a571c6b91186) (w 0x1a541774ae58052 0xfc2574c5d515cf 0x1a541794aeb88f6 0x2bbe141838895db))) (q (q (w 0x2aa578c42b0b91 0x1bec0034af38872 0x2bd634e8ae28df7 0xfc257bc2610bb1) (w 0xd4c1c24af980da 0x84c1874afb8666 0x2bfe1d985e695fb 0x33a580c0b3034d)) (q (w 0x125433e4b03815e 0xdbe1ba836e960b 0x1b94583c2890615 0xfba584c6a706ea) (w 0x11ec310866b0f3a 0x2c361e683fe9617 0x13e2504ca0905e5 0xb641f64b0f8b22)))))) (q (q (q (q (q (w 0x7ac1a9831085b3 0x2c4e30f86ea9623 0x21da58ac27d0621 0x2d42324b1786ce) (w 0x18841d98aa488cb 0x2c6e4e886e49633 0x31a58ec49507fd 0x2a1258fc049009a)) (q (w 0x23341c44b21894a 0x2408d4b23837e 0x207c3fb4b25801a 0x2c9e2b284d88fef) (w 0x2ca6305839b0ba5 0x922595c28313a1 0x2a2a596c34d068a 0x91c1a84b2f820e))) (q (q (w 0xa0c5184b318486 0x1a443724b33965a 0x2cde2e785ea966b 0x2c561b18b150711) (w 0x136a54ec4a51539 0xd941884b398052 0x2cf634e86d89677 0x274259fc3cd1639)) (q (w 0x2d0637486e70c7e 0x2d0e1a482b50715 0x1b145a2c68d0bb1 0x9241b886e6968f) (w 0x118c44c437193a2 0x297e0268a5e9133 0x39a45fc507117d 0x52449440e7865a)))) (q (q (q (w 0x24a61a78a80865b 0x1122540c1bb1599 0x17d458c44498b06 0xa460dd8290959b) (w 0x1fca585c5f51615 0x1be400347f38bee 0x1bc637880068df3 0x362003c6f7000d)) (q (w 0x1c6c06c46f78e32 0x36638e80d88e33 0x90238dc7550481 0x1d6c120471d8eae) (w 0xc863be83208483 0x101a3aac7a5080d 0x1eac20347578f4e 0x1df63d684068eb7))) (q (q (w 0x1092203c7af080d 0x1ec421247a58f66 0x113e3da844e884b 0x14aa3d3c7d10a55) (w 0x1f5c29547ab8fa6 0x14ae3ea852a8f5b 0x17323d7c7ed0b99 0x1fbc2e647b18fe2)) (q (w 0x17363f585cc8f67 0x1a2a3dac8170d15 0x206c34547d19032 0x1bde41a86f68d17) (w 0x1e9a227c835089d 0x20a419047a7906a 0x1eae41487aa8643 0x1c523dac8290f69))))) (q (q (q (q (w 0x204421247159022 0x1f4640f87d0884b 0x1c62394c7e70e51 0x1f9c3d247198fce) (w 0x1eb63f387ac8f4b 0x1c5a39dc7890e75 0x1e2406c47178f12 0x1c6e410871a81b3)) (q (w 0x17323aac8210ea9 0x208c37845cd9042 0x1c76411871c8de3 0x1cfa3abc8230ead) (w 0x20743a1473f903a 0x1e2640e878c8e87 0x1eba3c6c81d0f25 0x20140034793903a))) (q (q (w 0x9064028240800f 0x1e523adc8050eb5 0x1f6c3db47958fb6 0x1be63ed86f88f5f) (w 0x1c4a3bec7db0ef9 0x1e1c39847138f0e 0x1d1e3c387468e63 0xc42388c7870e21)) (q (w 0xdec599478793ca 0x1ede03d8b3e86f7 0x1f4e16382c50edd 0x1f5617482e3039a) (w 0x10023ebc4951491 0x3a3edc4950742 0xc323f3c13d0266 0xed437947eb86de)))) (q (q (q (w 0x1fb627584ef095a 0x2caa3f7c8ad10f5 0x1b9c12ec6e904ba 0x16941b68389070a) (w 0xdec1b583888fe3 0xacc56a437b965a 0x20161c583850552 0xaa4408c3630711)) (q (w 0xe1240bc805165a 0x1c4c056437b86f6 0x1c4e01882ee815b 0x206625484a71319) (w 0x24fa40dc47707e1 0x132240ec54f01fa 0x3f440fc1651432 0x27cc1f848218a9e))) (q (q (w 0x23e44aa82e29047 0x98449748299266 0x1bd241ac6cd0d92 0x7dc3b746f593ee) (w 0x1a9c373476f83e2 0xacc1548248915b 0x255609086f2925f 0x25224f2c3530701)) (q (w 0x11d420349498af2 0x3e40b249f388da 0x2b56019811a93ef 0x3ae25b814501d5) (w 0x2c660418077001d 0x1c7a595c92f1089 0x181a097c12f000e 0x16d2303c77d1002)))))))) (q (q (q (q (q (q (q (w 0x14fc2bc89491066 0x252616583028e3f 0x5344d84b338242 0x2d2642982cd167f) (w 0x14fc5a5c5790b69 0xd941b688548a7f 0x2d362cd840e90ab 0x2d3e51888ad08be)) (q (w 0x3c5a8c0af034d 0x2d561b688ac96a7 0x150c5a54b578b4a 0x10ce21980aa9697) (w 0xfe25acc1f50bc9 0x10d43644b5b878e 0x2d3e353890d169e 0x10d45aec561081d))) (q (q (w 0x2d7e353890d0d92 0x103a1ccc5690731 0x1be25b0c5a30b3a 0x7cc1824b6381de) (w 0x2c0e03b8b0296cb 0x16ea5b3c36d070d 0x4944aa4b6988ea 0x2dae0a5890e92ab)) (q (w 0x1f743bd88b91155 0x9043c148ab8fd2 0x1af2120c31706b6 0x2dbe19c8b6d8d42) (w 0x2dc60a2814b001d 0x1b6254cc14f1531 0x1b725b9c27304ea 0xc025bac27304ea)))) (q (q (q (w 0xbc25bbc2c906aa 0x140c27c4b79859a 0xddc4564b7b895e 0x2dfe02085e496fb) (w 0x2e06031810102c9 0x2dfa5c1c34b16f1 0x18dc33d4b7f807e 0x2e1e23487a8970b)) (q (w 0xe0a5c4c34b13cd 0x1a443644b8b86ce 0x2e3e35286da971b 0x17aa5c8c6370dd1) (w 0x12bc26e4b938792 0x2e5e03783ee972b 0x3a5ccc46907dd 0x1bc0b24b9b806a))) (q (q (w 0x2e7e23c83f0973b 0x8a2515c05b1455 0x1d3c1154ba1803a 0x287c1164ba38e4e) (w 0x1b625d3c165174b 0x18444864ba98d4a 0x83c2f6434f869e 0x26041f84bab8c76)) (q (w 0x2eb634686ea9303 0x13ea5d7ca9909f1 0x13fa5d8c3cb029e 0x260c2dd4bb3895e) (w 0x2ed625384c09307 0x2ede5b88b6109f9 0xfc25dcc3611681 0x2c6a5ddc7270f3e))))) (q (q (q (q (w 0x2c6e15a82ab06c2 0x8a25dec36d0dd1 0xaf45164bbf83ea 0x2f0e1ab875c9783) (w 0x47c5e2c3ad09f9 0x2f2631c840e978f 0x103a5e5c3c907fd 0x15ba5e6c483091a)) (q (w 0x1aac3634bcf881a 0x2614146837097a3 0x1b1a5e9c34f115a 0x2f5612489930c22) (w 0x27320f7c1ef0455 0x1dec3fe4bd78d3a 0x15fc2bc877c97b3 0x15fc2bc87a897b7))) (q (q (w 0x2f7e0a688f697bb 0x8ac50fca1f02c5 0x29e414689fe97c3 0xa460dd8a810522) (w 0x9225f1c54d0b69 0xd825f2c2b50556 0x1a44179434f869e 0x2fa63c883c097cf)) (q (w 0x5945f5c7250b71 0x26064c085b097db 0x3a5f7c3c3081d 0x280c2db4bf1821e) (w 0x12bc4604bf38cda 0xf0c2d184f697eb 0x17ac144821497ef 0x23ec2644bf98bde)))) (q (q (q (w 0xffc01483f697f7 0x2ff608784da87ff 0x130a5ffc3330d81 0xbc2600c5b511f6) (w 0xa3432747138e26 0x301645689851807 0x301e1e5814f09f9 0x1ff2604c4b7001d)) (q (w 0x20cc36b4c0b8e56 0x1a7436b48338b6a 0x303e31f86e4981b 0x304630785691165) (w 0xbd2568c37315a1 0x1ac5cf4c1389aa 0x305607e8a8a973f 0x255460bc1fb0609))) (q (q (w 0x30663ae87590df2 0x306e06780230199 0xf5a60ec59b09ed 0x11dc2d84c1f88b6) (w 0x15cc205856c9843 0x33c01180aa8adb 0x47c1884023819a 0x165c24085c68ae7)) (q (w 0x188434e88c49847 0x68414580bc918b 0xa2e206858d0346 0x97c01584370155) (w 0xf6a612c0c9019e 0x4440ba4c2788b2 0x159426f4c29810e 0xdee1b3837a9857)))))) (q (q (q (q (q (w 0xd145968be51021 0x18dc58d4acb9596 0x2c2e1d98b0a985b 0xf5a617c3250301) (w 0x1245704c318096 0x30ce305867c95c3 0x13aa61ac68109d5 0x13e261bc5b511d2)) (q (w 0x19c44864c398282 0x28c431f8b2d0706 0xcfc34089cc8ce3 0x16d43ef88f9165e) (w 0x17a410b4c3b8a9a 0x27ca61ec0550512 0x252c27d4c3f8e22 0x1ec0074c418282))) (q (q (w 0x31161c68ada9887 0x13ec27c845907ad 0x312609b8172988f 0x1782625c073036a) (w 0x1b72626c6230762 0x280c2dd4c4f8c42 0xd841c24c518cd6 0x11c0ba4c539686)) (q (w 0x1a0461b4c5582de 0x26f43604c57939a 0xace1598380937b 0xbda557caaf10e1) (w 0x78c2ea4c5983c6 0x173c2ea4c5b8c1a 0x317e2e785d298bb 0x298a583c28d160d)))) (q (q (q (w 0x12bc27d4c61822e 0x31961ce84de98c7 0x19e2338c34f0ce1 0x13ba633c5fd08ce) (w 0x2cd456b4c698766 0x85a59ac20f0c8a 0x189c36b4c6b80a2 0x48c09386fa98db)) (q (w 0x1ea420387ed18df 0x31ce130838298e3 0x189c1d78449089d 0x1782224c8b9110e) (w 0x23c42f2444f91e2 0x31d625784d691e3 0x1ba43738b0713a1 0xd244d54c7786de))) (q (q (w 0x6ec49783809357 0x292e2868a4a98f3 0x319263dc06b1615 0x1ac5754c658a1a) (w 0x221c4a38a7698fb 0x31fe3cc83ee94ef 0x205a640c5650d99 0x12945664817838a)) (q (w 0x320e2558c36959b 0x17fc4e388930d81 0x12542e34c858aa2 0x130a644c507190f) (w 0x13b2292c51f0a4a 0x173c34c4c8b8252 0x323e16182e2991b 0x324626b803309b1))))) (q (q (q (q (w 0x16ea410c1af1041 0xb445cd4c93835e 0x57a64ac2f705e2 0x153c2644c9781f6) (w 0x24dc1714c9981fa 0x326e31f86e8926f 0x3276374828f034d 0x28264fc49b0b89)) (q (w 0xf142f54ca18e1a 0x69a652c6431947 0x77417b4ca78176 0x32ae31b86e29953) (w 0x22de2578505116d 0x1ba2533c58f14cd 0x115c0d34cad8b2a 0xb8a658c5c7195f))) (q (q (w 0x99c0f44cb3820e 0x32de0db816e996b 0x1ba2653c597194d 0x169c3744cb98b32) (w 0xd343634cbb8c7a 0x74265ec6170d4e 0x6dc1c24cbf8e7e 0x13e422c84fa9983)) (q (w 0x33160e1816e9987 0x2054663c76505c5 0x136421784da9993 0x333630f85e09997) (w 0x13e2667c56309bd 0x13f2668c4f700a6 0x13fa1e8c14b07a2 0x340c04cd38296)))) (q (q (q (w 0x335e30f85f099ab 0x22261f688891915 0x58a66cc69b0f69 0x300c3734cdb80d6) (w 0x140c1cc4c038dc6 0x6cc4eb4399895e 0x337e466838099bb 0x1362670c33f05c5)) (q (w 0x1ba2671c5370a62 0x1a3c6684ce58c7a 0x2bc657886cc99cf 0x2daa674c1c30b85) (w 0xf2c4a24b6b8b26 0x5aa675c513027e 0xb0c6704ced826e 0x33be2cc85c499c3))) (q (q (w 0x33c630482b90cf9 0x1f6a5e8c60917a1 0x9b430e47db810e 0x33d6259896499e7) (w 0x253267bc5cf0bad 0x24dc2624cf98b12 0x114c22a86e899f7 0x33fe1ce83f699fb)) (q (w 0x135c680c68f0d89 0xfe2681c4270856 0x70c2e34d05810e 0x3426135861c9a0f) (w 0x2402685c4b519a1 0x23ac36e4d0d896e 0x3446241867a9a1f 0x344e33e84550ce9))))))) (q (q (q (q (q (q (w 0x33fe1e1848319fd 0x13da68ac45307f1 0xe7463a4d1787ae 0x12d42ce84f898eb) (w 0x346e25a84f89a33 0x174a68ec6930ba5 0x32d634985d7196a 0x33d268fc4950801)) (q (w 0x1ec0b94d21821a 0x349635388a29a47 0x135a693c6970619 0x12c6204d298aca) (w 0x31cc4864c418092 0x77408582f298e7 0x34b604881729a57 0x1d0c0ff4d2f8a26))) (q (q (w 0x34ce13281e89a63 0x267a69ac17b0661 0x40c44e4d3783ba 0x34ee45783049a73) (w 0x13f427c83d31811 0x34f614186509813 0x34fe0ee82cf05dd 0xf6a489c2a51225)) (q (w 0xfdc200845b0096 0x108428f84069a83 0xd541ab891e9a87 0x351e01a81e89a8b) (w 0x11926a4c5d304c6 0x1a744194465890a 0x31362fa8c4c9a97 0x1bf23f8c1bf0fe1)))) (q (q (q (w 0x297237ec4b3021e 0x12d467c4a5d81b6 0xca40c04cf98abe 0x1204245840e8653) (w 0x353e1b78a309a9b 0x222c09488af0605 0x1bec6a14d51910e 0x1af417186bb003a)) (q (w 0x4e41884d4385c2 0x941194d5394be 0x1f4c1714d558062 0x307625a8c1c8fa7) (w 0x258a194c3290341 0x13fa4b1c69d067e 0x355e05e83cf08c2 0x7426acc6190bb1))) (q (q (w 0x1be439f812d16ca 0x193a6adc75d0eb2 0x260a6aec28f08c6 0xe342ed4d5f88ee) (w 0x358e39481649ac3 0x13aa5fac50317e9 0x83c5584d658aea 0x359e0a684fe9563)) (q (w 0x241c2754d698aea 0x35ae0348164920f 0x31726b6cc4102e5 0x1a5c1794d6f8c12) (w 0x26ce4d984ea9ae3 0x25926b9c1e31429 0x28c26bac4af0a06 0x173c5c94d778c6e))))) (q (q (q (q (w 0x35e621883aa9727 0x35ee375868f09fd 0x2ba619985fd15d1 0x2a226bec1c30711) (w 0x1b5a6bfc69d0afa 0x16ea6c0c69d0afa 0x153445a4d838aaa 0x337e0db8cde9b0b)) (q (w 0x5926c3c3431a7d 0xd8455e4d89835a 0x2af66298b4313fe 0x3442629c39d09b9) (w 0x77c11e4d118c7a 0x245628989149b17 0x1452530c51314c1 0x36360b7816b0122))) (q (q (w 0x13722a5c54b16d1 0x14a43b94b698d1e 0x363e31f8b2c8a53 0x17226c8c4530b91) (w 0x28c26c9c4950a1a 0x20c435e4d9586ce 0x36662a686f49b2f 0xeaa686c1351a19)) (q (w 0x124433e4d9b806a 0x159c578460f8c1e 0x12bc2808b2695e3 0x33ce21c8cf29b3b) (w 0x31d25b5c50716d5 0x14446904c758a06 0x34362858d0c9a43 0x1eda3ebc50d0fad)))) (q (q (q (w 0x10a468147b78a26 0x1f6e28987da9a07 0x229267fc50319fd 0x6bc40e48a58ac2) (w 0x2f3e2048bce903b 0x34aa224c5830891 0xdd459a4d2b85a2 0x11262358448966b)) (q (w 0x367e427808f1089 0x3686427807d001d 0x1e4a5b1c0f916c5 0x9ec18b87590c5e) (w 0x1ae443c86d704b2 0x22443da87ab107a 0x35443d87c70f9a 0x35625282cb0256))) (q (q (w 0x21e412c83171785 0x1f34448883d0d72 0x9643ac462f8f8e 0xd5c40a88250d72) (w 0x1eb23d5c2fd062e 0x1b6c41e8407030e 0xebc1d987b10f56 0x1be437d862f09d2)) (q (w 0x14aa3d5c12d0de6 0x1814313877d030e 0xc5c1ab871b0ffe 0x1ae443c86d704b2) (w 0x25ec3178891107a 0x1eac43d87c70f9a 0xe3c1c984a501aa 0x61e3d8881481ab)))))) (q (q (q (q (q (w 0xecc09582fd0df6 0x13a42758879076a 0x130a317c8871172 0x20943dc86bd01aa) (w 0x35625283930c5e 0x964345875f0f61 0xecc17e831706ae 0x13ac43c86b90d7a)) (q (w 0x221c45c882f09d2 0x35426087b91282 0x2a4c26040d5894a 0x1a2e0948a9c8c5f) (w 0x1b323d5c7af1001 0x221c69d47af8862 0x125c2e448019116 0x2f0e2178d9a9527))) (q (q (w 0x170c2e284950a2d 0x57c453887a9b37 0x369609488dc9b47 0x29ae341868914d5) (w 0x9cc4fcc9f90bc5 0xecc2f04da784ea 0x36ae09481609b53 0x161a6d6c12309d5)) (q (w 0x13b22c3c7570fb2 0x45c5f847578766 0x2fc625a84fe8fb3 0x36be09582cb0609) (w 0x5ba6d8c24d03a5 0x5d26d9c1350216 0x2a26dac50f0386 0x133e2678037086e)))) (q (q (q (w 0x21126dbcaed147d 0x19143754db98362 0x36f610182329b77 0x170a547ca8f0be5) (w 0x23a443d4d919b22 0x2062474c54d0b62 0x17fc26184c90726 0x9e433546b78d6e)) (q (w 0x1a046364dbf84e2 0x37062808d2898db 0x2b5a550c36d1541 0x9443034dc38412) (w 0x2a226e2c6630cd6 0x12c27e48eb91d6 0x5146044dc7808e 0x2a5a6e4c00b0b26))) (q (q (w 0x160436b4a978792 0x160c48f4dcb8d46 0x12242074dcd8b02 0x1b126e8c4931b9f) (w 0x1a4c26e4dd38c2e 0x16e420a85b49bab 0x3766233867c9baf 0x376e423850510c5)) (q (w 0x377637c874503f9 0x377e133825b0ced 0x19aa385c6ef0e15 0x15f436e4de188ee) (w 0x37960948da29bc7 0x251c18286870bc5 0x13e26f4c77b1bcf 0x19f26f5c4b7028e))))) (q (q (q (q (w 0x10bc3d74ded8c12 0x1b34354856a8f5f 0x363c5184def8d8e 0x8ec01382349b1f) (w 0x29b434189f49be3 0x3a429b81809be7 0x1a5c0a0830c81d3 0x28ee0a08a3a8a6f)) (q (w 0x37d660483d709f9 0x37de2bd85770f51 0xc443f582011371 0x15640838a449bf3) (w 0x1baa522c8911266 0x10ac2e04dfb86de 0x9b40544dfd886a 0x38061c7898c9bff))) (q (q (w 0xe7c26f802507f1 0x381608b84dc9c07 0xc0a703c1eb158d 0x247a704c2c30252) (w 0x1e341df4e0b866e 0x1e4c3d443bf8f52 0x334e1e98cd28f1b 0x227a706c1f51351)) (q (w 0x40c0b0489f8d3a 0x384639581609c1f 0x247a5e2cbc50bcd 0x1a1c6d44e138c02) (w 0xc2c635830c9c2b 0x21dc635830a9c2f 0x44c6da4c6b859a 0x386e1d983e89c33)))) (q (q (q (w 0x172270ec96d0459 0x4a44004e1f838a 0x388e09484ee9c43 0x322a712c0330755) (w 0x174a713c3050d12 0x1ed2714c5d51a8e 0x4ac2754e2b895a 0x38be086816e9c5b)) (q (w 0x2ae22b8c5710b85 0x3740074ab980a2 0x12bc6e04e318066 0x15942578c909b83) (w 0x252e4a584f89c67 0x1e5a71ac13b02d5 0xecc5574e378df6 0x1c63858070955f))) (q (q (w 0x1ae2385c73f0eb1 0xc4271cc69f0a8a 0x4ec27e4e3b8282 0x38fe037822c9c7b) (w 0x2aba2b9c3530ae5 0x247a557c887128e 0x221c3ab4e418c4a 0x39160e382e89c87)) (q (w 0x11dc723c57d0b61 0x392e53b87209c93 0x36a24bec97d1511 0x25f441c86850fee) (w 0x39361d986211512 0x1bd2727c9d5138d 0x13c1eb4e518206 0x395601881e89ca7))))))))) (q (q (q (q (q (q (q (q (w 0x388a72bc33305c5 0x5345bd4e238afa 0x15fc31686d69cb3 0x396e1d68b968c5b) (w 0x1ffa5dac5451769 0x1dbc2f247ff8e36 0x397e07981609cbb 0xfc2730c95502bd)) (q (w 0x7cc3794e6380de 0x15044f94e658eb2 0x1aea733c5b50b72 0x247c734c6a1066e) (w 0x39b631487589cd7 0x2882737c69d1511 0xd941c44a218aaa 0x170c24b85169ce3))) (q (q (w 0x3b469b4e738b8a 0x110422283e89a6f 0x39de0a68ad89ceb 0x2a2473cc67f0bc5) (w 0x7d45574e7b8c42 0x39fe09686f29cfb 0x3a0613b827b0bc5 0x19b2741c0290755)) (q (w 0x142c696425984b2 0x3a1634b84fe9a5b 0x1bca743c04b09fd 0x49c0b04e898212) (w 0x16645be4e8b80b6 0x13a42238c0c9d1b 0x2bc1ed4e8f8b06 0x3a461fd80cf08ba)))) (q (q (q (w 0x7fa64fc599193d 0x3a4e114822d04e2 0x2e0c5c480310235 0x3a5e034822c9d2b) (w 0xe1a74cc0430451 0x36c41154e9b8526 0xf844db4db18452 0x13b40b084450032)) (q (w 0x106c43d852507c3 0x3a7625284c3098a 0x1bb474fc3af080d 0x3a86093812318de) (w 0xe1c41a87c10625 0x3a8e164875c8f83 0x3a961c983af1319 0x1d62753c34b0715))) (q (q (w 0xc6440a4d319a62 0x39ec5888c4e8633 0x3aa610985ee9623 0x3aae1ae83630491) (w 0x545d04ead861a 0x1d063a08db0802b 0x3a9a5d0c2950eb1 0x1a8c2034ea78386)) (q (w 0x3abe36e86db088e 0xe123e0cb8d0f81 0xd545c74b8d86ca 0xb0c0e48896971f) (w 0x3ace30b85d89d63 0x15a3d8c6fb0f61 0xc5c36d4057815e 0x9e433343178d4a))))) (q (q (q (q (w 0x2cda75ac2970456 0x1ecc40a4eb78c6e 0xa6c14b87589d73 0x155c2a287a89d77) (w 0x3afe1b383129d7b 0x176a14cc2991741 0x1d1c0ff4ba18c12 0x7fe1d783b3080e)) (q (w 0x130c262841b0dd9 0xccc7228b468e8f 0x3a92722c6091236 0x2482760c38f076a) (w 0x98c5a089850646 0x24863538add1742 0x3b0e0d384630dd5 0x3a62643c513190d))) (q (q (w 0xec1144e99807a 0xfe74c84ed007e 0xba2699c02d1a65 0x1c6274cc1c90676) (w 0x1b542f347198256 0x61a762c1f51c1a 0xc1418181f50da6 0x1b4e31b86e4830f)) (q (w 0x3b1e2e786370bd9 0xfb2764c3670dcd 0x179a765c3b500be 0x188475c4ecd83ea) (w 0x1a342e946d18da2 0x252609589489d73 0x3aea767c61703d1 0x2ddc14c4ed18e7e)))) (q (q (q (w 0x1c637980710442 0xc62110c1b10b75 0x95c0e942998592 0xb3409c89b084af) (w 0x2dde0f882268633 0x244a769cd450b0d 0xdb41c483850686 0x3b5e1a483609dab)) (q (w 0xd8276cc0911a3d 0x3b6e1c2838b055e 0x3b760ec860d0ba9 0x3b7e0ec860d0bb5) (w 0x27fc48983690711 0x37e2770cd871952 0x1a443734ee386ee 0x3b9609c837711ee))) (q (q (w 0x11325a0c3671681 0x244c1c4434f869e 0xd3e1a5834e9dcf 0x32f448983610705) (w 0x244a774c34b1b0e 0xd744894eeb9b0e 0x2042776c38b070a 0x3bb41a28b2d1226)) (q (w 0x2e419481a69023 0x185c48640b9826e 0xb4c0ce83308653 0xb826fccdf90492) (w 0x13b2777c6bd0d06 0x144c76c4ef1876a 0x3bce10182389db3 0x327277acd5d034d)))))) (q (q (q (q (q (w 0xde46dd4c9d86f2 0x3bde64e83709b77 0x279a778c12d1de1 0x77467b4ef983ba) (w 0x3bf608f8a9c9df7 0xe0c15282af1bf1 0x116c3714df986ce 0x1d1a77fc3db08b2)) (q (w 0x98c36647478042 0x3c0e21583fa9e03 0x1d1e262874705c9 0x215608f88550619) (w 0x3c161b382af0711 0x7f2783c6250cd5 0x3c266d7894904ee 0x2b4a785c39307d9))) (q (q (w 0x68a569c2b91a82 0x6fc4084d4181ba 0x361c489823c9e1b 0xf7c6e24f0f83ba) (w 0x33b603c8cec9e23 0xe2c789c2af1199 0x244c5914f159982 0x3c661a683451e2f)) (q (w 0x1bea700c3931c01 0x1b6278dc0f30202 0xdcc49e4f1d8c52 0x3c8624385c49e3f) (w 0x3af2791c6290cc9 0x130407b81090de6 0x182475c4f25898a 0x1c745174f279146)))) (q (q (q (w 0x3ca62418652945f 0xfa20e8c25303a1 0xcfc35f4f2b882a 0x331235fcb2f0ab2) (w 0x50c0074cc58272 0x2ab42f641498292 0x3cbe07e88469e5b 0x2142798c01f1035)) (q (w 0x4f408d4d379a6e 0x21ba799c0db0012 0x1af4100869d15ae 0x3cd6166833313fe) (w 0x2a2c4a0882f16f2 0x3cde5c1886d0ab2 0x25044178f351df1 0x3a5443685591516))) (q (q (w 0x36c799800f0222 0x28a42528f370972 0x20f473d4a299a6e 0x34de3e587cd0ff2) (w 0x1af2514ca2910a1 0x30dc3e388910316 0x15f42a68a9d10f6 0x17b2799c69d094a)) (q (w 0x286444e4f358c76 0x322a44ec4a5098a 0x30a445e48f191e2 0x2cc4ff4f378372) (w 0x211415b8381019e 0x103a79cc46708fa 0x165c7904f3b8b2e 0xbdc0ed88bc9e43))))) (q (q (q (q (w 0xbb46de800e83b7 0x36f60b5810b0222 0x19e2145c17d0515 0x76c6c64f3d8c82) (w 0x3cfe03c800e83b7 0x36346de810b0222 0x3d062cf840e9b7b 0x30dc07681ab03b5)) (q (w 0x129427084b9153a 0x3ba443741db8b56 0x76e1a581db0afa 0x3a61bcf2f1539) (w 0xa0c1194ee98092 0x3c37580850512 0x3a727a1cced06f2 0x23e43948f458f9a))) (q (q (w 0x3a7a3c7730ef2 0x33b6676816b010a 0x3b45428ae91381 0x21bc34e85591dc2) (w 0x77425281c31daa 0x21479c88e895d3 0x3d0c43588bd0aea 0x12e40db8abd1b1a)) (q (w 0x1a441b5886509c2 0x36f445e811114c6 0x6dc1b6838113fe 0x2ba44328f3310de) (w 0x77427084b91a56 0x31fa474cd871226 0x2b52574c449075e 0x2b9c17785d905a2)))) (q (q (q (w 0x1af42fe833305ee 0x3c3a56ac4b91382 0x3b540d58aa300b2 0x20bc56a869d10de) (w 0x3cbc2ac8a8b1282 0x23a442381dd094a 0x3c03c823c91d3 0x6dc6958ced0222)) (q (w 0x23a408f8129108e 0x28a44298d871226 0x244c75348e983ba 0x922551c86d1b0e) (w 0x46c30b8d55050a 0xe0c34882d10d8e 0x361c48982f705de 0x77425c8aa30696))) (q (q (w 0x153c0ed4aa390da 0x2b562a78c3683b7 0x15d42be8b5510dd 0x21940ed8ad5186f) (w 0x337a0edc86d1546 0x361c4898ae7142a 0x76c09488470696 0x214c0ee88e910da)) (q (w 0x368477941db9452 0xb44019800f0492 0x2b9c17785d7142a 0x77410d8d3f05ee) (w 0x1e409b88ca91d3 0x2a8e6bc85d49453 0x3c8a56ac1eb0471 0x38443e74ced96e6))))))) (q (q (q (q (q (q (w 0x17540198d789a7f 0xee44134d558bae 0x384a6bcc57b08da 0x71c56a4d878bfe) (w 0x36f61498c7a95ab 0x21a20edc1db10a1 0x642624e118be2 0x3b8631e840e9c27)) (q (w 0xfba5ddcbbb02c5 0xeec5524ef38f3e 0x3c8e15c886a954b 0x3cce305839b0bb5) (w 0x3ce62c58595081d 0x15aa7a0c5a71e81 0x2b9c6aa4f438a5a 0x6b45124f499952))) (q (q (w 0x1fe470a83029e97 0x1d5c3e787cb0ef6 0xe1430b88cc9c2b 0x11441ed4f4d8d8e) (w 0x38227a7c3fd0802 0x29b27a8c1291e8e 0x35744ca4f538d3a 0x3d5632183d4932b)) (q (w 0x3d5e0ef83a10bb5 0xb8a4cac995034d 0x250474e4f59915e 0x1d943b688870e52) (w 0x3d6e16189f49d3b 0x2aa40074f5d90a6 0x3d8613e82189ebf 0x31fa7b1c1eb0609)))) (q (q (q (w 0x3d9631083b314ee 0x3a741828ad5122d 0x2b5616181031e8e 0x3d9e2ab8545123d) (w 0x8f27b4c33f10d9 0x6c40188845056e 0x22f404281751276 0xf7423b8515036e)) (q (w 0x16ac0ed84e10972 0x90613b82409ed7 0x3dbe7048f6d860a 0x1454317805902e5) (w 0x12e41ee84771d82 0x3dc62d584a509c2 0x8e47ab804d001d 0xb9c36081c70bfa))) (q (q (w 0x3dc442d8091067e 0x13b40bb80dd01b2 0x221c41781a70346 0x25042ba85770e0e) (w 0x130c54e87c30f72 0xdb40db8d8d01da 0x16ac25284e10972 0x3660ed82c30a9a)) (q (w 0x36340768f690de9 0x13842d58847036e 0x3636436854d0972 0x21c23ffc7ff0c09) (w 0x3c924d0c4771342 0x15dc2738e01134a 0x27024d2c4a50af6 0x129434e8d810cae))))) (q (q (q (q (w 0x22e43ef85b10a9a 0x129426187b911f2 0x19fc2274f258a9a 0x113e72683b310e2) (w 0x16ea792c57d1e49 0x26fa7b8c1b308fa 0x26fe4dd854f035e 0x242a1b9c3730625)) (q (w 0x70442289bb08f2 0x6dc738490b8356 0x3d7615c8f5d108e 0x1b946e185950c9d) (w 0xd444e882d31d92 0x2a1443783671e0a 0x3bb45988333020e 0xdc22cac86d05b6))) (q (q (w 0x2cc44938599055e 0x3d4c4378a859db6 0x21b442382db0386 0x4e46c64dc383b6) (w 0x23ec2d84d8d908e 0x4b44d288fb8986 0x32dc06c80ed0256 0x11dc2a681db094a)) (q (w 0x21bc6c688531ed6 0x370c43285151ea6 0x211c27084b907ba 0x76c4368f5d10d6) (w 0x17f47ab88bc81b3 0x21bc34e85591382 0x2a14076885b094a 0x21940e18d2f14c2)))) (q (q (q (w 0x211c42d886d05b6 0x21bc0838f24934b 0x11f40d8893a94c3 0x298449382b7108a) (w 0x3d7443580d9134a 0x36643681db108e 0x24da49dc4910b91 0x214c1618b2f067e)) (q (w 0x129415c81bf1ce2 0x187c63349a58206 0x15f46c086b90b62 0xccc4414a618d3a) (w 0x2d9c633c853150b 0xfba697c2b91ce2 0x274488815d1d42 0x1ac23c8b9f013e))) (q (q (w 0x211419f819b0332 0x1cac69781ab0376 0x1e7c3e1873b0e0e 0x20bc530886f0f7e) (w 0x22e447c87df1282 0x129408184c30f72 0xae44d288650a9a 0x1a7435f409d83b6)) (q (w 0x27e25285fd10de 0x34bc3b68941165d 0x2c1404f84a5037e 0x3b24429409f8572) (w 0x15d45a049a58aea 0x2fc11e85b304c6 0x123433e4b9f80b2 0x6a41358f411b03)))))) (q (q (q (q (q (w 0x2e7c0ae811f1dc6 0x5dc1c18b31017a 0xcfc4ad8199065a 0x6ec69c884510a6) (w 0xb6c1b68d2f0356 0x1f0c39d87070e56 0x20bc530886f1a22 0x22e447c87df1282)) (q (w 0x129408184c30f72 0x21b404f88650a9a 0x21b404e885b0572 0x2a8204ec1db01b2) (w 0x33f404fc40f0d5a 0x6fc2e185c70852 0x214a196c36d0b32 0x1f0c38388830b2a))) (q (q (w 0x12940df8b2f067e 0x27406c886d03b6 0x39c463383868b2b 0x21141b682b70376) (w 0x23e438387df1ee2 0x3c94261886f0f86 0x21ac2ca88650a9a 0x129406c8103013a)) (q (w 0x220a04ec86d03b6 0xcf412040d9940e 0x16561d68cd68483 0x1d1e49988f90e8d) (w 0x198a530c0b5019d 0xa9c124479d8f3a 0x159c20742a78562 0x115420742b18abe)))) (q (q (q (w 0x319e2af840e973f 0x235c56085c31846 0xeec5114cd790b6 0xf542f94d2f83f6) (w 0x216c46b8ac09b1b 0x16342074dc390ca 0x190c4c24ea19846 0xd144668ee6930b)) (q (w 0x3b6e0db8f15069a 0x219442381b919ad 0x335c6e18ea099af 0x211c0dc885b11ae) (w 0xa9441a4cd790ca 0x11f4678886a9b87 0x33c63ef85b308ce 0x274750cedb108d))) (q (q (w 0xe6c75c86c49dcf 0x2df44374eb98c2a 0x272776c5750afa 0xcec4414f059e1a) (w 0x111449985871a8a 0x223c51287230836 0x6b469c889d136a 0x122c240840f0a3a)) (q (w 0x39cc2e28517108a 0x129427084b90b86 0x15d4094810302a6 0x270a245c865037e) (w 0x220c15b851d86a6 0x1dec38388451c12 0x289426187c3035a 0x12940df848b0a7a))))) (q (q (q (q (w 0x122e09488650206 0x1f3c383818f1105 0x122c6f2887b153a 0x219478288530252) (w 0x161e0ed8ee70206 0x26ec2a788f919e1 0x6ac25281bb108a 0x37e2447ceed1022)) (q (w 0x289244ec8110d4e 0x4a44dac54f035e 0x40c2c3888f10a6 0x2740ed84a51dce) (w 0x161e047823c813b 0x1ec2227c621089d 0x270e67d8cc90726 0x280e3318a030b71))) (q (q (w 0xe12664c8cd0709 0x12944df4cf19e26 0x1c1c54249bf8afa 0x13ac29e87cf0d92) (w 0x2a1608184a5153a 0x6fc78c8cf10715 0x34e60e68eb099e3 0x13a2697c12d1a5d)) (q (w 0x222c44389471d8a 0x39ce13f88349bf3 0x1ee43bd82991a71 0x25044dd42998f86) (w 0x7343d882989d63 0x1f0c38382e305ca 0x250470942998586 0x89c114876d00e2)))) (q (q (q (w 0x38341aa8d3905ca 0xb0c3a387730e96 0x13c1ea407183ea 0x13ac08f8b10844f) (w 0x1d1e44389471172 0x17643d8c38d0c5d 0x2bae0368aea9c27 0x27ba762ccbd06c1)) (q (w 0x6ac2d94ee780da 0x117c4564f058712 0x2332789c6a70dca 0x3d4e1c2838b1252) (w 0x27827abc2891519 0x6cc6b549e18366 0x6cc4eb87251ad7 0x3d460818f5093af))) (q (q (w 0x245c395821f02c1 0x21ec74e89b30f9e 0x40c25281290586 0x3dae69f887a9ebb) (w 0x1c82333c61f0ccd 0x87c3af8161030e 0xd5c18289170392 0x3d447a38e9d06aa)) (q (w 0x40c25281290586 0x210640b8840830f 0x1d5a0c3c1871eb9 0x16047004d3f9a7e) (w 0xccc1744f5d8b06 0xe241a2892e9ee7 0x20161b281bb100a 0x385a5d2cba502c1)))))))) (q (q (q (q (q (q (q (w 0xc427bac30b0f7a 0x3a643ea4f778512 0x49c3e187071ef3 0xb0c7a383049ef7) (w 0xca41b84f7d8252 0xca645683791326 0x193a1bcc1031ef9 0x6fc6644f7d8512)) (q (w 0x3e0669c82e49eff 0x5827c1c61106c1 0x4ac14c4f85940e 0x153c52b8a9d0082) (w 0x103a14cc1071376 0x236c21a8a578a5a 0x3c4c3228b2d121a 0x32f41b088ad1462))) (q (q (w 0xa662528298915b 0x351c1d5834d0f5d 0x18242e985d5006a 0x160c78840358b9e) (w 0xc0c43d84ed0daa 0xa626a3c38f094a 0x2e32788c84f0afa 0x153c77e4f87836e)) (q (w 0x3aac3c381071dfb 0x153c4854f89869a 0x22b4788886e9217 0x3aaa788c09d10d2) (w 0x3e247c34a37946e 0x15f44238f1110a6 0x3c4643488ad10de 0x6dc7a9c34b1ea5)))) (q (q (q (w 0x3c447c5c8511f13 0x28dc1c54f11908e 0x2bbc5584a37870a 0x28dc1a68b2d1d56) (w 0x14f43d84a378b9e 0x20d42ec806d08f6 0x9fc30b825b108a 0xe141c58f7f1502)) (q (w 0x351c0958ec08f63 0x25041f788b50a8e 0x222c443879f101e 0x33ec3b2876b0eda) (w 0x1b423d810705c6 0xd341a28b231656 0x129416187b10666 0x1ec604e884f0d6a))) (q (q (w 0x185c12d853d1c25 0xe2c13f8eab106a 0x4e458a427f870a 0x11ec13f8b2d15df) (w 0x214c40b884500da 0xb6c01a886b0f62 0x21bc2e784a50972 0x70c04e884f115a)) (q (w 0x24a47bf427f87ba 0x9fc428834b1d4e 0x211c788886519ae 0x18a448f427f90d2) (w 0x174c76785d68f63 0x351e76d884e9253 0x6dc51b829910a5 0x351c43488470afa))))) (q (q (q (q (w 0x19d214cccd7108e 0x30b431b8d771f06 0x35de456886e946f 0xd214cc8690532) (w 0x12e416d8edb07ba 0x17ec6a34e13908e 0xa644238e1310d6 0x211a13fc86904fe)) (q (w 0x79c2eb42999f12 0x1442f74e138742 0xa6614c88509d4f 0x1ebc1d5427f84fe) (w 0x18242ea85d303ce 0xf742fd886b0b9e 0x32a40ee8d549d83 0xf742fd884f0b9e))) (q (q (w 0x3b6e59683869d9f 0xc2a788c34d1199 0x19f27bfceab05aa 0x2f941cd840f0906) (w 0x2f927c1c5d30d52 0x244c11d4f8997a2 0x2f443468f828477 0x28c27c1c60915ba)) (q (w 0x3e367628b2d0c8a 0x262a7c7c83f1cf5 0x3d342be83530d36 0x211c0db8cd7070a) (w 0x3b14660498b8586 0x211c0fa898b10de 0x211a4c5c09d109e 0xa644c588531f0e)))) (q (q (q (w 0x17dc7c1886a8533 0x262c750884e9317 0xa6642d827f0532 0x33064a388b91cf5) (w 0x1db44a089bb19ad 0x36ba73dc2c305c6 0xb8c03887651116 0x12940fa82c31a5e)) (q (w 0x2bbe0db8aee80e3 0x41c423807110a6 0x39ea038c09d109e 0xc42697c107094a) (w 0x70c14488651dfa 0x2df41bd8d950aea 0x21bc1b08d2f10a6 0xd34199827f00e2))) (q (q (w 0x21440838b2d108e 0x3c12038c2990696 0x23e414684670fbe 0x153c4dd86750cfa) (w 0x2f9466b86090afa 0x351c25285f710d6 0x2f944844cd7908e 0x21bc6a385f710d6)) (q (w 0xd1413f807119ae 0xd2c4288b2d108e 0x15f448540718532 0xa6625281c310ca) (w 0x11ec29e8d610c5d 0x98459586cd00da 0x21ac466824504b6 0xa641c2838b13b6)))))) (q (q (q (q (q (w 0xe1214cc5f9094a 0x6dc14c886f1d8a 0xe2c2fa8f228533 0x6dc14c884f013a) (w 0x3e2c423807104fe 0x37e44294299908e 0xfbc08f8799162a 0x21ac036847b1eca)) (q (w 0x23341c482ab1656 0x24262fc83b3094a 0x1b4115896d05c5 0xa4c59581f50586) (w 0x3b141bd838910a6 0x41c2fc890910de 0x254a484c851036e 0x17d41c4886b051a))) (q (q (w 0x2424427809d1226 0xd141a58b2d036e 0x9fc14c8333069a 0x2ac2038c84700e2) (w 0x3cb42f7427f8506 0x1f0c3958d6a8533 0x237c0dd89bb108a 0x214a484c103094a)) (q (w 0xe141a98f5106ca 0x254e038890b9212 0x2b5266bc57d0915 0x4a466b8f6b00b2) (w 0x237c4084ad58206 0x2b54697c853111e 0x26d42454d4780e2 0x213c6a38d768917)))) (q (q (q (w 0x3cba4a9c86912a6 0x15f43f74df982a6 0x15d429e8d9a8fdf 0x37942be88de9b37) (w 0x36c3c34de58356 0x37944298b831d2a 0x1c40a984b9070a 0x3cbc2e78d73119a)) (q (w 0x2144434807102a6 0x254e4348d7712a6 0xb8c42982c115a1 0x59439189331106) (w 0xe245958069035a 0xccc4348909119a 0x3f45968345069a 0x1c44a9834b10a2))) (q (q (w 0x214c7bf8da095a3 0x244c56a823b1be2 0x21bc568884f13d6 0xd141a588511f1a) (w 0x216c0388953069a 0x4a43f7423b90d2 0x31e450e835310a6 0x1fbe42281bb1656)) (q (w 0x1c4c178817b0235 0x1aac1af82cf0662 0x54c25c89d70fde 0x1c4e4df88508237) (w 0x1fbe038890b10a1 0xeb4154864d08c9 0x1ee40d68a77108a 0x159c2618a25081e))))) (q (q (q (q (w 0x1774252853d0abe 0x193630a890c88cb 0xde2485cb7d1e82 0xaac41a437983ea) (w 0x379434583870a7a 0xd4c310886b1bf2 0x1dec3fc83070bc6 0x26cc3e787cb0d0e)) (q (w 0x1c409484a510f6 0x250c559495383ea 0x1a1c1c3829308ca 0x3d1c183830506a6) (w 0x3cbc7c1886b0c42 0x15d42be886511be 0x54c09481f512a6 0x1196367898b00e2))) (q (q (w 0x3aac08d88df0709 0x2e247c181e310d6 0x46e03881531e5e 0x46c77688df1719) (w 0x46e3f7846510a6 0xb341b38b0918d5 0x14f46fc868a88cb 0x86c232885311ce)) (q (w 0x37a43dc468b8bba 0x2ef24a1c4c30f86 0x15d479789430c3e 0x262c0a984a50d16) (w 0x7d409488e70a7a 0x177410d846510a6 0x1c43f7811b10de 0x177c66c86c88237)))) (q (q (q (w 0x21ec4d9853d0f8e 0x129409482c3153a 0x1c404e8d2f0206 0x2194786885288cb) (w 0x1c4232857d19ae 0x177e474885088cb 0x119608d884f08ca 0x122c345c1291509)) (q (w 0x122e09484a50206 0x1a9c44e88530bbe 0x46c427846510de 0x46e42d823b00e2) (w 0x12944da8f7b1375 0x177e24a8dec88cb 0x177a474c11f1629 0x17dc43585df97ca))) (q (q (w 0x177e1a285de9287 0x3a747bc81f71549 0x21ac4748621094a 0xde442989090bbe) (w 0x9bc23288651286 0xd2c07e8851165a 0x46c1a280710666 0x21ba2efc85b0476)) (q (w 0x119443285df1d1a 0xccc11d837910a6 0xd2c428807101fa 0x8ee08d8b2d04de) (w 0xe244478de510a5 0xd3478c88cd10ca 0xd2c428807101fa 0x368a2efc3451226))))))) (q (q (q (q (q (q (w 0x204449e81ab023e 0x2692345c68b10a6 0x1a9c1b0868b0916 0x2cb41a685df10de) (w 0xd2c428807101fa 0x46e08d823b109e 0x279211dcdc3070d 0x74444145df8356)) (q (w 0x281c17441d1922e 0x1c1c1378f788d17 0x1fbc3e78333165a 0x34fc09387ef89d2) (w 0x86c01a88690766 0x2144081806f094a 0x1c425c811b07ba 0xb6409381231eba))) (q (q (w 0x21a41d98d3f0bf2 0x86c1ee84b9006a 0x2144038810300de 0x32c216cc4a50236) (w 0x319c3e0488f8b2e 0x148475247c195e2 0x270c27488b5071e 0xb04443894119f6)) (q (w 0x3de418987650eda 0xccc596826f041e 0x1f02290c869094a 0x14843898865111e) (w 0x3dac08f81270246 0x138425c83dd0a2e 0x61c42983651212 0x54c428810300de)))) (q (q (q (w 0xf82290c11b00e2 0xe3c3958887023e 0x18bc3e187b9111e 0x159c23388b5081e) (w 0x170c2e3853d0abe 0x15d42be858110ca 0x12e41ee8517094a 0x1fba1f0c15309c2)) (q (w 0x3dac29081270766 0xb6443585fb07c2 0x24240c3885306ca 0x40c08d84a500de) (w 0x213a0c3c07110a2 0x61e42881871a8e 0xb6633a863b1659 0x1bc0a98f2f1ed5))) (q (q (w 0x14f451343e18252 0x237c79785c302c2 0xf842ba857d10ca 0x12e41ee8517094a) (w 0x46c037815309c2 0x21a21f0c0710252 0x2e9a290c5f91d82 0xe0c1c282930356)) (q (w 0x1bc1a581e31d56 0x214c7978b89038e 0x54c25c852107c2 0x61c1a5811b00e2) (w 0x14860ee8f4887c3 0xf7425c83e1109e 0x61e0c3834b0236 0x3b3c1f0c5f510d1))))) (q (q (q (q (w 0x9bc23288648c5f 0x242c1998b2d1d1a 0x22b4434837910a6 0x214a1bcc8510206) (w 0x17d443544658916 0xd9c7c68d8f10d2 0x213c04e8465113a 0xde6353885106f2)) (q (w 0x22b44348f2f1a7d 0x1bc0a984a50252 0x2c5c5928aaa88cb 0x21aa245c34b1706) (w 0x213c04e862f069e 0xd2c245885308ca 0x54c25c886f06f2 0x1c60c3811b00e2))) (q (q (w 0x269a04ec11f0351 0x1844124411b8736 0xab61568a86830f 0x328a1a7c0871885) (w 0x190433943798c72 0x38a412d85d488cb 0x16560f585948917 0x184616382c51cb9)) (q (w 0x1e1a317c64f1461 0x4e40b947139d56 0x1fbe637815e8f83 0x223e362868d1c51) (w 0x18ba44ec05b02c5 0x83c1b9462f9e26 0x185c7808a1486e7 0x242613185d891d3)))) (q (q (q (w 0x2ada02fc05f13dd 0x242e23584490c4e 0x290a4a1c6231c81 0x254e1bb81391dea) (w 0x36324c5c073001d 0x269605d80b7051e 0x37fa017c02f0865 0x141c54b44338872)) (q (w 0x26ce2828a3a934f 0x327a4dac5011c65 0x16945e949bf837a 0x1c6616587189387) (w 0x2baa145c00d0515 0x15645354a1d8bf6 0x2e600680b8944f 0x2692518c1b71e29))) (q (q (w 0x1a7406a49a5850e 0x133e26884ce81ab 0x393251dc1f91b4d 0xbe442a4a438bea) (w 0x160028f0890ab 0x2ba2227c5f5089d 0xed40ff4a8588d6 0x1c66256871883ff)) (q (w 0x2e2522c33f1489 0x1b3c42a40b9881a 0x2a1e0378daa90ab 0xca254bc4a51801) (w 0x6e461143298b32 0x2aae22885ea954b 0x219e2fd85f910cd 0x1b2436686ab030d)))))) (q (q (q (q (q (w 0x2ace3488312830f 0x213a55bc58d1e75 0x2f642f24ad1973a 0x2ba60bf833095ab) (w 0x18d2384c7090e41 0x7341724635900e 0x1b1c3468a1495d7 0xd7475589310c2e)) (q (w 0xfea1aec38b070a 0x1a1c51149318092 0xfea478c12911e2 0x1712578c16300b2) (w 0x203c3bb4b098912 0x157c2c685c2962b 0x2f4e34a830c971b 0x2f662e78d4918b9))) (q (q (w 0x14ea621c3250349 0x1a44224c6782fe 0x48c454815e993f 0x22040af48a9895a) (w 0x328e258840e9103 0x9241e286ab135e 0x99c08d8ab10bd6 0x173c1ce85d312de)) (q (w 0x24a40188c2a9563 0x173c1ce896f0a1a 0x18245ec891a9963 0x335e658885a97b3) (w 0x1c1c45c8a3305c9 0x3c4a519c7e90fba 0x1c940af4cd986ce 0x34be7c688da99f7)))) (q (q (q (w 0x19d445283a31791 0x18242e9848b1793 0x1c4430886b0b9e 0x3241478aac8917) (w 0x28cc2dc846707f6 0x187c0e38027005a 0xe74558896f1252 0x24a643785cf10a2)) (q (w 0x28ce037847717d9 0x28cc42d81bb1251 0x218445689d7108a 0x3bb4423884f00e2) (w 0x211c0d7848b0caa 0xc426f448b90a6 0x2f62456c3a9147e 0x24a603888610aca))) (q (q (w 0x143442288df1525 0x2b440b2885b00d2 0x170a4ebc865109e 0x237c549cac1156e) (w 0x15944eb4ab190ca 0x275e432807110c2 0x2b061c382a91069 0xe340e385fd168d)) (q (w 0x11ec50e8ba70cda 0x2b462fd806f053e 0x21145ecc81710c9 0x1c9c407879f15a2) (w 0x1c443088650aca 0x21ac4eb8cb110b6 0x1c4430884f1252 0x1434558492990ca))))) (q (q (q (q (w 0x34fe432856513af 0x2f646a3c1ad1089 0x214c245892910a6 0x1bc4ea448b908e) (w 0x275605a81a69253 0x173c4b74bd98b2e 0x69c22980ce9a93 0xe8c2ec4d73816a)) (q (w 0x39cc1c54d778c2a 0x15a42074d8d870a 0x187c4834da38ac2 0x1f742f888871172) (w 0x15f441385b9075a 0x36ae77987269b4f 0x52416989131be1 0x8241b28b3b0616))) (q (q (w 0x22ca245c48b10a6 0x1a8c2954b3b8c2a 0x1d72351c5810956 0xb8a6e1c3350676) (w 0x1a541854de5858a 0xeb430f83530be6 0x13ac277890710fe 0x13a26f8c8871172)) (q (w 0x1b7443f861f158e 0x37e62568ddc958f 0x20042cac595120d 0xdb47894dff9c46) (w 0x13ac1ab8df89c47 0x4a44438d511002 0x221c45c8dfe9aa3 0x3426fcc57d0252)))) (q (q (q (w 0x1aa4136861b1b9e 0x2b0464086c9119a 0x71c11b461b8aca 0xd341a282e913d6) (w 0x186c43042378666 0x5dc38c461b80e2 0x23340598ddd034a 0x222c6a883050aea)) (q (w 0x8dc13787650eda 0xadc30d834d165a 0xb0c10d85dd108a 0x57c0d5816100b2) (w 0x174032806b0252 0x8ea11bc12902c2 0x38241a988df1cae 0x1c8c39089331116))) (q (q (w 0x15942d582c3046e 0x216a11bc07110c2 0x21842b2823713ae 0x57a11bc0710b56) (w 0x186e094823b835e 0x1c8238cc23710ca 0x8dc43287191bf2 0x57c4468e08846f)) (q (w 0x219478981af06a6 0x21bc69785651b46 0x1c40948861046e 0x335a11bc8510916) (w 0x21843bc8729150e 0x216a38cc84f00e2 0x1e7c4078cb115a2 0x6b443581610e4e)))))))))) (q (q (q (q (q (q (w 0xd145958be500d2 0xd4c46f8d8d0712 0x213c09487191c12 0x1c443085650b56) (w 0x13ac2568f808e33 0xc140f9857d06aa 0x3c4c6d1488d8586 0xd4c446886f1a5e)) (q (w 0x24cc44588871c12 0x218409487230e42 0x1c64432823b00e2 0x122c11b8129109e) (w 0x223a11bc84710a2 0xe8c207423b91d2 0x8de07d82368917 0x214238cc1271139))) (q (q (w 0x7246ad4237846e 0x223e2be8a3c911b 0x223244ec5fb1cc5 0x2fac0b1488d8586) (w 0x160425584ea91d3 0x19ac3018e6c93af 0x1ea475d84730cda 0x27ae2568e2c8c07)) (q (w 0x375c2dc8b4b170d 0x2b4611b8846947b 0x2e1e1ab81ed1351 0x322640c29f0455) (w 0x21479f4cb1815e 0x354605880c699af 0x22ee08681131175 0x1b425b2c12d16c9)))) (q (q (q (w 0x2ea418186db09ca 0x34e437c83550d4a 0x13961618b651172 0x36444528491081d) (w 0x1b4628785650b92 0xba26e7c1b71595 0x164076822d12da 0x25926ebc17302de)) (q (w 0x3476304839d1a3a 0x37fe2b084b109ad 0x2cee7a08da31675 0x281c6474e2d8b4e) (w 0x1d9c0af4e3382be 0x4a40d780fb1c83 0x221c7ac4e4d8586 0x57c39187211266))) (q (q (w 0x39b634b830a9caf 0x1762739c12913c1 0x1ac42d4c139826 0xd846c74e7b908a) (w 0x18542074d8f869a 0x36ae6d581649d1b 0xfba345c68b02c9 0x1a1456a4935926a)) (q (w 0x1a24511ca23060a 0x3a2c7bc48f191e2 0x1b460e186d095ab 0x135a56ac0fb15a9) (w 0x395426e4e958d1e 0x2f9479e4e558bb2 0x32aa74ec345165a 0x2cb40c34cab8b16))))) (q (q (q (q (w 0x32ee1b68cba830f 0x336a750c36b1959 0x19bc2e24cdb835a 0x23c609488f09d4b) (w 0x3542760c1f50766 0x36426a8c00f00e6 0x3a82767c50f0386 0x12042df4ea18c92)) (q (w 0x462779c50d1ddb 0x23cc7044ef581b6 0x4341548d5091e7 0x13646488b2d005e) (w 0x12c46ff86c91ba6 0x340c24f840f0d52 0x143c0e18ecf0b92 0x28d4543402f8aca))) (q (q (w 0x3a346808d28946b 0x215a680c5650916 0x215e43388590bee 0x213442485f51095) (w 0x17e4760484990ae 0x213602781a69097 0x16ea42bc2ab1659 0x219e23888598aa6)) (q (w 0x8a760c39f1c09 0x38a2011c0cd04d2 0x246c346834d0696 0xd62714c6091146) (w 0xc766278a89063a 0xaa4627c1c10711 0x1a043a34efd9d56 0x1a0422747479512)))) (q (q (q (w 0x144426b444f9486 0xa7c5f94a43873a 0xc2a5f9c5fd08fa 0x3a543644f018426) (w 0x7d46604e95873a 0x216623a88589e0b 0x27da784c06318dd 0x9ec31949f780c6)) (q (w 0x1041df4f138dae 0x351278ac4e909d6 0xe343804f198536 0x1b457c866d045a) (w 0x1a4c2ec4701853e 0x3c8e0f285d895f3 0x16e42da854313e5 0x39fe0958e7e9e5b))) (q (q (w 0xfbc1f48019072d 0x325e0948c969e77 0x3cf607f80f10df5 0xfea242c48514c1) (w 0x22e43a34a61873a 0x27f61d989fc8e8f 0x113a484c9091ca9 0x6f42e24e558aea)) (q (w 0x100402583f69e7f 0x49c1dd84ee9e8f 0x36b62568dac9e93 0x251c53b82ff0bcd) (w 0x3a5e14f8e969ea3 0xf527acc2b71459 0x3d762f585ed00aa 0x3dae0f383a90bb1)))))) (q (q (q (q (q (w 0x3cb23b0c71b0ec1 0x116c3274f7b8df6 0x17ac4e482489eff 0x1a3435686af1756) (w 0xd9c31b8c2d0dca 0x3e066c78adc9393 0x3e2e257850109ed 0x1b72693cd2709f1)) (q (w 0xc444a583530aea 0x252e31c8b368dbb 0x13fa59bc48b09ad 0x25d42614f918946) (w 0x3e56081815e9f27 0x3e5e2aa833f1399 0x194c6ef4f99835e 0x3e6e1218409091a))) (q (q (w 0x1702732c1ed1cc9 0x3782657c597195e 0xb341874de18bf6 0x13ec2d183d69f3b) (w 0x2c8c1a18be49f3f 0x3d125a1cb4313b6 0x2cba7a2c7291282 0x203249bc107126e)) (q (w 0x229424f480d850a 0x157c525840b081a 0x33e40ce8d1a965f 0x2cba0cec55f0b86) (w 0x218a597c8610962 0x16fc5978071033a 0x6762af85c3037a 0x3b6a2dfc0550625)))) (q (q (q (w 0xc4a7d0c0b3125e 0x3e8452f88991136 0x69c27f804f07ae 0x10340bf8365029a) (w 0x6742838cf9096a 0x1d9a44dc1bf0b12 0x47c185815b0582 0x3b223b3c713041e)) (q (w 0x226c4314fa18b16 0x3e8e03888609137 0x211443582931615 0x3aac40b8acb0712) (w 0x216c434886f1082 0x3d92420cfa30a1a 0x3e844204a4d949a 0x2b44364834d037e))) (q (q (w 0x1aa42af892502a6 0x21060df8b8d1136 0x2104492c811109d 0x3bf45964841837e) (w 0x6fc2e48847165e 0x226c03886c9069a 0x2b2e42086a90abe 0x211c43086d1005d)) (q (w 0x2b2c46983dd005f 0x1b4644d80711082 0xd2c0f18eab0709 0x115c52648419712) (w 0x1bc2ba85c508ce 0x21a4435886f089e 0x143442d802f1092 0x3a347558cd91b22))))) (q (q (q (w 0x228c36486c5069a 0x2b447d18565124a 0xbe40886d11082 0x1a3440886c30475) (w 0x211211dc5651082 0x3aac56083871b7a 0x21a4437885b10d6 0x1b3448d8617108e)) (q (w 0x1a3c2b28a4b0476 0x3e8c4208ad10d4e 0x1164701402f805e 0xbe0df802e8477) (w 0xafc22bc7bd0615 0x78c75583831f12 0x205c5c482cd0696 0x1ef61e184f6857f))) (w 0x3402408c58f1dd9 0x14044da8baf0b1e 0x21843688863095e 0x2f805e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,93702598165064096694992915),(3,220453289377796),(10,10920940888539839766533),(17,62871669742819887916654734),(23,1139534413065027668),(26,76473450461716898882420904),(31,846840451219166216171825692679),(43,7305658333200229924999),(47,99136086609449551411879943),(56,16979255381),(78,999903581216817175),(79,140202833723596),(86,1842015131635146758),(92,999912927468396679),(106,314474552378751811843661570103),(108,10367453008382134755353),(115,100067639189659),(116,14161494171),(117,968371786755506323),(141,139103389196489),(151,3173083187703512612868),(164,12282159236),(195,139104395952302),(206,1139534415682822360),(232,762659318920820336917485920260),(237,92914571714612),(247,89464347790448513903558663),(255,222855504012178968679329153063),(272,1585320401323032593),(275,963883583378350223),(283,9335092931777203462169),(285,552187756411311228135876927621),(288,4649142491166938669095),(299,1315111018065862660),(300,111225344837124888237309997),(302,9408970003156884234417),(319,127005875380399),(325,8302021209458690121872),(328,1482897),(332,9372026980363782176934),(339,102266461036689),(342,8892267488468502978696),(344,139103322218702),(345,855787294904549521),(351,1139534413065265320),(364,9335137998565105180848),(367,227799103071384261606997393420),(395,1720444882952626235),(396,12282405017),(398,945882304302671851153596530734),(399,155039394127890),(400,126035017979635242799349786),(404,140204712927413),(406,17114603736),(407,124258908332187),(423,110511187443849),(430,139100838879392),(432,17114325164),(439,140200551833772),(440,140202632134828),(441,1040432131183337622),(444,1085494518957596873),(445,140204712583328),(460,1139528917520589001),(479,30830929165428868883472390),(488,999917878962151559),(496,126451421356105),(511,972891882211819653),(515,224306412503116),(526,14020088513049064480837),(530,128452353245149422426816524),(537,15905980557),(545,314474552673922235021151223861),(548,15237582624165011775561),(550,132503903371433),(551,4685981958111276752969),(555,855787295575785647),(562,1085497266528706735),(578,7637857366808617689224),(581,119861063303365),(615,547235089448939859843935699077),(626,562197980314372827540376470963910386794500),(654,96767761178685),(656,954873084783272105),(658,1531276106215890964),(660,1400648624526098452),(661,126941712488478997090025498),(666,628941247698974383220416757902),(667,968389931113570457),(671,12987079838376621940768),(677,12987016787981436035104),(694,138553499295956),(696,623989790068521253647528067232),(697,100616454529047),(707,905320293467455633),(714,7748727289401961281181636551303190),(735,7342659925882862485639),(742,26106183779),(751,103365904687137),(769,65804250032558405493673299354816299049),(771,4575283472122610548780),(775,1139543211977056432),(776,59485062437019034444321240645766553604),(781,10330613578273650843668),(790,14093884496543895789647),(791,9408979020254427988142),(794,38085258954455229361668140),(806,140204712763580),(819,111229993457179255739383856),(824,140204713058485),(837,18135842811238431282331656),(849,15495837029652341907482),(859,56494725401866776300593047678365106182),(863,4612235516961259929653),(872,139103322202295),(873,1148555360108077246),(878,945851479941213921694813511790),(886,2804229396311381688324),(887,213856219611140),(888,216055242866692),(889,218254266122244),(890,4612100396326377136148),(891,124824616366432827151122451),(892,222652312633348),(893,224851335888900),(894,959366236768223379),(895,15385147558008749203476),(896,7464738912274266009534486196592657),(897,31133308234815862091358230),(898,11400650838089163833364),(899,3547445),(900,1265541735216627734),(901,161082346160172),(904,3350797),(905,127005875339414),(906,3481873),(907,3547409),(908,10330568516987066195975),(909,213858904293420),(910,216057927548972),(911,4685909893919564873760),(914,2892057),(916,3514649),(917,3547417),(920,3350811),(922,10367484533577982623764),(924,3514653),(925,3547421),(927,3252517),(928,1000345016090395721732169203716),(929,3252519),(931,1022593785491953435013056020567),(934,13614165527149926465544),(935,3481897),(937,3547433),(938,213861052039244),(939,12618036865013211799574),(940,217707194990636),(941,220458121805900),(942,222105241501740),(943,224854020571180),(944,167679415926828),(947,314452479911961320460169264789470937513992),(948,38386973855493776128655380),(951,31131979875570177766735876),(952,2548009),(954,3449143),(957,3547447),(958,222657145061452),(963,1040435979809554582),(964,3252549),(966,459421593857802316),(969,26643054691),(970,3318087),(974,12138466567739165966416),(975,3481929),(976,2941257),(978,129661279064764051601522700),(979,124826092304153396034289690),(980,217709342736460),(981,2990417),(982,129661795582611912733114394),(983,139101979844796),(984,314470926228473254314601037868),(985,27112816739),(986,1878068121400131634),(987,8892371098750474723463),(989,12138340443856163864596),(990,8191327264458147487945),(992,972878135564640392),(994,14020088513050473570349),(996,12986944728738600427593),(998,3514711),(1000,1896082519909613618),(1001,762589200042650530362150666244),(1002,762589200042650530363560067078),(1003,1085491219550249096),(1004,117110136283270),(1005,1085491218744549509),(1010,3514721),(1011,100615582834820),(1013,1148518522240204950),(1014,119998505593084561550655492),(1015,123622995624107871907774468),(1016,17114603735),(1017,2576175538829538314154138227048489),(1019,3449191),(1020,3481959),(1023,4132561606655657492524),(1024,15237433991081509568534),(1026,16980041873),(1027,201764276387884),(1030,11745419424),(1031,3481969),(1032,8302025743849005637833),(1034,1860053722890649650),(1035,139103321907345),(1036,3136320334185749331972),(1037,99136086640987943144554504),(1038,436895898468384793),(1039,27808430103891370167140360),(1040,436895897662726152),(1041,257520848017045989605989679112),(1043,29319919505397767626555414),(1044,15384967400829514850324),(1049,38387896273767753061204000),(1050,1139531664621707438),(1061,3800421132487614603289),(1062,8191250689517230932103),(1066,140200014921751),(1067,139104395698353),(1068,1585329197751574560),(1075,1585320400316342304),(1080,12618036868861838114889),(1081,12618036870511105556559),(1082,29319919527889374464344072),(1083,104465887043734),(1084,1720444885033271358),(1085,1540282755446382614),(1086,114860497212369227316109380),(1087,1720444882952806462),(1088,28412966809682178847457300),(1089,11363577188362450542617),(1090,9408812373322977894598),(1091,3383639),(1092,2109586025132282222282367259844616),(1093,3383607),(1094,51509349549918677013035279974718914564),(1095,15200689127221835259936),(1096,3416445),(1097,3121505),(1098,37783433354953239219109920),(1099,51510160846302822969162764022959882244),(1100,131401304367238),(1102,99136086532888357612363801),(1103,14093884498193834369086),(1104,140203706269907),(1105,139105000104156),(1106,139104395944149),(1107,2810137),(1108,3468379716618840866835),(1109,13023973324872827199510),(1110,1017934476562047109),(1111,1540282755446104086),(1112,1396149973036736534),(1113,140204713017564),(1114,1531274456680013844),(1115,140202162692249),(1116,3383679),(1117,117108257251477),(1118,10268893316),(1119,1013428127551529110),(1120,7969952822025367494789),(1121,3121521),(1122,314474553079800153585719410768),(1123,1387141674136125465),(1124,119859049816219),(1125,1013428673683046536),(1126,1564844),(1127,118757524684936),(1128,119307279958088),(1129,119302649348120),(1130,119307280056392),(1131,119303454654488),(1132,2892061),(1133,140204712886460),(1134,31133234447846165530722324),(1135,1319008),(1136,2531613),(1137,192970331111500),(1138,1148502577643700366),(1139,140204712886453),(1140,29319919473846178935914504),(1141,314473646385412920766806753312),(1142,3449141),(1143,17114808535),(1144,31435871731111196889497625),(1145,215420307399717210549720915988),(1146,140200014823574),(1147,140200014921878),(1148,3416405),(1149,29319919527918515348176916),(1150,29319919527919614859722784),(1151,1040455773166575782),(1152,8523368657784919367830),(1153,3449173),(1154,227806659927749087301925502988),(1155,115465033918161135642271766),(1156,4787208281858330549579497157853352),(1157,38387564205347329960124464),(1158,140204713017532),(1159,8191327264457543041159),(1160,12986944727088527310875),(1161,12483698857),(1162,8892344074403931488409),(1163,11363577185613537116185),(1164,84122639433780),(1165,139104395952316),(1166,139104060145843),(1167,3320765255823988736044),(1168,1148557009375445188),(1169,117110606307475),(1171,17114202265),(1172,13023730101353877544980),(1173,140202833264782),(1174,104465886789779),(1175,12483698833),(1176,7674750867053080797319),(1177,3416373),(1178,257515709381291294091886379016),(1179,4612068869479718101042),(1180,119307279974472),(1181,8892344074404938490016),(1182,855784546259771542),(1183,29319845709414273399390228),(1184,3514709),(1185,34156250045217882449068076),(1186,1013428677844189334),(1187,3383655),(1188,1396163717401862163),(1189,132506654990534),(1190,9335052421375286984858),(1191,7010483406423381401742),(1192,84122707067016),(1193,631424986754742959874925396121),(1194,1787959290313760772),(1195,8302007725051375820960),(1196,115465033918152339079282710),(1197,85838345315539250143461388),(1198,3121461),(1199,4612235510911798231065),(1200,1391681012522254396),(1201,1711437685778554933),(1202,972894631594893460),(1203,12986944728738600452113),(1204,7969898751338826875025),(1205,15168315597),(1206,2531625),(1207,124259109773476),(1208,1017933926738911410),(1209,1017930627264094341),(1210,1387154318989631508),(1211,33854018585810625662386222),(1212,15839543333),(1213,3449175),(1214,314473646385412919117069566022),(1215,3449161),(1216,257520848090887012944982867976),(1217,257520848017045989606123896840),(1218,1148557008704356559),(1219,3137847),(1220,1724912745834758182),(1221,689131017068421252),(1222,3320765255821304053764),(1223,103366375415981),(1224,1135039062660972740),(1225,139100905971886),(1226,631421964071222995438324154518),(1227,1878069772278267964),(1228,1589839396126556220),(1229,37783433305410893599178784),(1230,1387141674270367780),(1231,100617461989524),(1232,279805582297442758076450619465),(1233,2793801),(1234,8523413693230765957263),(1235,1040455223679312073),(1236,1396149973036736550),(1237,12148162733),(1238,1148542164491976882),(1239,1126024165750956215),(1240,12282380438),(1241,999917329071923353),(1242,1139534415213011077),(1243,3320765255824928448516),(1244,100617327853740),(1245,1531277205324841013),(1246,37782916796576829731733536),(1247,1148550411231920273),(1248,37783433354950489835978772),(1249,1148557009375387829),(1250,1540282755446382662),(1251,12987016787981905764384),(1252,140203907670199),(1253,12544200349122673680409),(1254,37783433305411993916112928),(1255,1544788004811014176),(1256,140204578291884),(1257,3514697),(1258,8191286718314249896081),(1259,1540300897656692758),(1260,1585381974309830688),(1261,16174776480),(1262,68310359903299754909147156),(1263,114860497212360430753120276),(1264,10330613552982870114321),(1265,4132561614353581309996),(1266,103365905481791),(1267,103366375415972),(1268,15975348768584749072392),(1269,1540282755446136851),(1270,945843015431082545411668156465),(1271,99136086609449551411879944),(1272,99136086609449551411879961),(1273,1837530776884428881),(1274,68725181423666),(1275,1261030437799796741),(1276,886458763938104537795170590758),(1277,1711436585126035539),(1278,812120101642940573180854870041),(1279,12685058222),(1280,1711436584052219964),(1281,279807698323500492044639010848),(1282,279807093712985204193264795680),(1283,2531609),(1284,99517749108884),(1285,11363577184513824161817),(1286,2695449),(1287,1139548159443697837),(1288,1265564827779727392),(1289,29319845686869884097691656),(1290,139103388934308),(1291,18740379517029239962648584),(1292,2793753),(1293,12544222866021097775172),(1294,12101573059248096878609),(1295,1337586683192983560),(1296,1585335794821480473),(1297,257522661221262924919569956886),(1298,27808430166941764950343700),(1299,562996686692442132),(1300,1013428674756812935),(1301,10330424401798990340103),(1302,104466222547089),(1303,283758665985802284),(1304,12617851033),(1305,279803768797938268057018507284),(1306,1764750391388116592179034271719444),(1307,140204713058535),(1308,1396146124611698710),(1309,108210298305266000844955695),(1310,119696643221686665119080480),(1311,124259109470341),(1312,1540278906014556182),(1313,990909030104375449),(1314,229256563695669),(1315,990910679572709509),(1316,972894631460675720),(1317,1013430876733325513),(1319,1126024165952250003),(1320,15790975927630359339028),(1321,279803768798001336046537932822),(1322,4685909891720541683732),(1323,122610379243724),(1324,4868332964281059952614886513688712),(1325,972865490711134229),(1326,999887088206897294),(1327,113260906021007),(1328,959381083329708168),(1329,99517748904069),(1330,124258572861613),(1331,68010194893611054185111712),(1332,972895731307806868),(1333,4612100396326377119764),(1334,563017029469773877),(1335,132507124736176),(1336,1337586683192967176),(1337,279796513545776008663348224020),(1338,89464679944432381115809817),(1339,124825649627337670324174870),(1340,104465752653969),(1341,1531292598621872148),(1342,1531292598621872153),(1343,140200350318737),(1344,1540241),(1345,99136086640974748803276808),(1346,38387564205347329960124424),(1347,84628017435285879810891796),(1348,14093884496544566927454),(1349,1531292598487629844),(1350,15503769766),(1351,77077544414117043620905126),(1352,8855513620156406562960),(1353,9335065932173967696032),(1354,8302007728900404797638),(1355,29319919527919615060738068),(1356,118209782145156),(1357,10330856742414945779720),(1358,3468402264857574031380),(1359,4686035991410395021337),(1360,17114808545),(1361,8338883194402104443012),(1362,1013428677307343001),(1363,2109568691251538281200733216997384),(1364,109413689344135),(1365,1071983720075501775),(1366,1144046262788087982),(1367,124825428261900238379884582),(1368,1139531666500952160),(1369,1130507972356915350),(1370,569517707998579924663146971289),(1371,15101321420),(1372,972869339471618183),(1373,7969808689242353901701),(1374,140203907260576),(1375,1711436586065502268),(1377,1013428677844271264),(1378,8892344072205848141984),(1379,7748727289405614060789395989651518),(1380,972865490711134341),(1382,314470925933311842184455307286),(1383,127008760193063),(1384,1139537711398584407),(1385,4888630234908171157745157717655721),(1386,762655692217170987323339644953),(1387,140200014921894),(1388,1013431976379195542),(1389,124257968619629),(1390,139105000104124),(1391,1531305795311542354),(1392,127008760733831),(1393,309521886228293921513503588400),(1394,124255820914821),(1395,124807187701924),(1396,9224358429639392583858),(1397,11363433067675876753413),(1398,124806717800596),(1399,12282355865),(1400,693309293558915852772340604950),(1401,130303671771268),(1402,314474553079800153584981114928),(1403,1017921279804940452),(1404,129756533653668),(1405,10737934397),(1406,1040432131183132807),(1407,108202919607636519171989542),(1408,8191210148874247389329),(1409,7674750854956036792455),(1410,1085497267669508272),(1411,131403921899695),(1412,8302034753246746378385),(1414,8523368653936024158343),(1415,9408852906269715611798),(1416,7748766888976957276835357435682910),(1417,1148555358832672879),(1418,3023159),(1419,140200014946454),(1420,110510717673609),(1421,140203907727537),(1422,8892344072204908544136),(1423,6494006103054195196039),(1424,4686035992510107975700),(1425,15100936364),(1426,116558434312327),(1427,9335065929974743187604),(1428,132506319429833),(1429,12483698704),(1430,16980091054),(1432,138551150149807),(1433,1396149973036507155),(1434,140203236188335),(1435,8117549295912521187534),(1436,7969952822021810364549),(1437,1148557008167411918),(1438,1720444885033402430),(1439,14429905074),(1440,1148550411030290604),(1441,132506252124320),(1442,138004548583588),(1443,1139540462862368932),(1444,14429888566),(1445,1585336894333083680),(1446,1148540514956067020),(1447,1148557007630352572),(1448,8191210140627239051399),(1449,67102393472018342376251524),(1450,17114833118),(1451,17114833111),(1452,108202698242201285109932073),(1453,65289669037080275546341511),(1454,1139532216055480524),(1455,1148557007496265916),(1456,14967038156),(1457,222652782518278),(1458,11437373169107428777991),(1459,140200350449824),(1460,1130524467044843668),(1461,123709488177287),(1462,1711436584052031547),(1463,208915598639163),(1464,14429642884),(1465,1720444884831576111),(1466,1720444882952527919),(1467,89464348038147043567673380),(1468,103366375415956),(1469,999917329072070806),(1470,140204712902839),(1471,13208337187768711176199),(1472,10330559509787811454981),(1473,139100503318676),(1474,1148550411634475184),(1475,11437553313092724973609),(1476,139100503318692),(1477,140200350507184),(1479,1720444882952609847),(1480,1148550411634589886),(1481,130857387614409),(1482,990910129817288852),(1483,99135754491495030974652441),(1484,99135754568059523376398344),(1485,108312969494662),(1486,10330505466592283009044),(1487,131406270963916),(1488,139104395755684),(1489,10367538570177045381128),(1490,257506036793989630105254789128),(1491,257506036793989633953746812936),(1492,1720444884026376251),(1493,1085494518957400239),(1494,1148548762098712766),(1495,8191327264458147291268),(1496,7969961829224622252167),(1497,999917329072046230),(1498,1531292598890307652),(1499,972895730703843460),(1500,140203907596460),(1501,257515709381282286892631638024),(1502,17114710238),(1503,89464348038150891455676424),(1504,132503903371409),(1505,995412079304810661),(1506,7261652348774667755357265938145318),(1507,999917878961037335),(1508,76473450484245343252291760),(1509,8523368657784785150088),(1510,132505782591689),(1511,138553499295951),(1512,139104395690171),(1513,124807321936022),(1514,9335178533707510620334),(1515,38388006895683750760775712),(1516,8301967182756507205777),(1517,1824027674583752780),(1518,1783495277937418316),(1519,140202162446514),(1520,257506036793998641153001570312),(1521,12987070831177568526368),(1522,16174760113),(1523,138000857333908),(1524,14462706768234515324934),(1525,1265564827913945120),(1526,29319919473846178935898120),(1527,981902929958609095),(1528,999919528229519510),(1529,4807210881949974788137229211664401),(1530,968391031363379333),(1531,972895731106570441),(1532,8523413684433464918150),(1533,1589821251701473300),(1534,7969952822025031950483),(1535,1711471770639106140),(1536,29319919527918515347783700),(1537,9408965509455546138830),(1538,9408979020254428250318),(1539,8191327264457543311495),(1540,8523395679932774531204),(1541,2941209),(1542,1720444885033402462),(1543,1148555360107741359),(1544,1148557009375371469),(1545,584376011005927966967250436260),(1546,1531292598487629849),(1547,11437445226701466550279),(1548,51509674068472335329081600336944316420),(1549,7674638256168252850309),(1550,1148538315999994054),(1551,1076486768202145926),(1552,12987016787982040137801),(1553,1013428677307343008),(1554,66800826099900788803485832),(1555,1035950524204638342),(1556,7969898762884168753285),(1557,9335065929974743072916),(1558,140203907670193),(1559,119859452272786),(1560,1035941177416278153),(1561,132505111470256),(1562,1540298698834763798),(1563,139094731251799),(1564,8191327264458147291289),(1565,4612122919273994035232),(1566,131404995559591),(1567,1211530428679929937),(1568,7969961814377993674887),(1569,8191210156572640805006),(1570,124255820685381),(1571,69521204589670402100478086),(1572,972865490711019655),(1573,118757524643975),(1574,13208377720165357969481),(1575,104465417052305),(1576,279807698175895011507852148768),(1577,990909030104375444),(1578,972865490711117959),(1579,309514329740872988338164072470),(1580,103366241132692),(1581,132506319233197),(1582,15839584420),(1583,15839584452),(1584,117110136520837),(1585,972895731307823254),(1586,1013430876733251732),(1587,9224371956933029675195),(1588,12618036868861838041110),(1589,8486358058453056209064),(1590,14093884491595489370191),(1591,1842020078028251140),(1592,6936816844380297962602180143947780),(1593,1148557005952614573),(1594,120960709206217),(1595,1148539963052540076),(1596,104466222629009),(1597,314470925933311835585707712529),(1598,99136086640974748669124625),(1599,15200585535083281694728),(1600,89464680084040121072099336),(1601,29319919527921814218211350),(1602,37783101264009320020279328),(1603,8892344075503443116185),(1604,8892344075504382976160),(1605,12617964804669589348377),(1606,137454457340082),(1607,1387141674270367764),(1608,990910679573217413),(1609,1585320401323032601),(1610,887312492832915590),(1611,10330568524685056933913),(1612,1531277205324726297),(1613,1148550411030347951),(1614,1148539962515521686),(1615,79167588868105),(1616,14315015698960621871108),(1617,117112150016204),(1618,1148544913740783817),(1619,8301967182757513920662),(1620,103366241099924),(1621,9408965510005369086171),(1622,1148548761964372158),(1623,68010194893606654997430422),(1624,7674566190327542120583),(1625,1387155418501259314),(1626,950367285595668612),(1627,118757524684948),(1628,140203706294462),(1629,17114734799),(1630,17114833069),(1631,1787953244006555652),(1632,124826276857169123925016614),(1633,972895731106570390),(1634,1013428675696337044),(1635,1855516035382657044),(1636,12617875616),(1637,972894631594926228),(1638,13208945174268498165830),(1639,8302007727800557535380),(1640,999917878962176135),(1641,1040453574143393927),(1642,119859250946183),(1643,92919001399433),(1644,140204712779959),(1645,1261048029516054545),(1646,12987016787982039588881),(1647,103365905580185),(1648,1387177408398270484),(1649,986407079945396372),(1650,1148550411030487230),(1651,1130525566757953671),(1652,1013431976714764441),(1653,1013428127148482695),(1654,945897415875457571913424764975),(1655,1148541614803255456),(1656,16980385961),(1657,138554573168781),(1658,972894630990479507),(1659,15503753380),(1660,1139534415481462938),(1661,1589788262325731348),(1662,140201759989950),(1663,1085485721992159433),(1664,9335065931074456166606),(1665,1139529467276435661),(1666,65289669010057028514816133),(1667,1013431976446263449),(1668,1135039063399170237),(1669,999919528296767623),(1670,1040449724912705683),(1671,38387453493361538668937248),(1672,1148550410023805104),(1673,132506990534832),(1674,67405584369311056089612424),(1675,569519521424225367597751271558),(1676,120411020517526),(1677,999919528296767638),(1678,9335137987568781041812),(1679,8892344072204908527752),(1680,117111478493331),(1681,7969898751338826875015),(1682,140204713058524),(1683,8191327264456805114006),(1684,9335065929974743187652),(1685,99517144965267),(1686,7933005268139679883414),(1687,140204712976604),(1688,30829748465705265861550086),(1689,98967322140813),(1690,9224227824150620029075),(1691,103670075013913113367658534),(1692,6287861431433450082987026082316294),(1693,103374594981762691779313686),(1694,1144046262788145329),(1695,139102516748384),(1696,8191210140627239084179),(1697,517280375533267470266346813816649917022214),(1698,38386715538020300621275180),(1699,9663946777),(1700,127007888842916),(1701,38388006954232195318513696),(1702,123709689569481),(1703,1148557009173799084),(1704,435807790236709231395010084996),(1705,7600914342913118437519),(1706,1017930077441392789),(1707,571993285661066193087746924678),(1708,1017926228882333860),(1709,51509349549918676902354817181729046532),(1710,131957436235919),(1711,279805884528888644087987830792),(1712,15839035461),(1713,1932061834005872648),(1714,1540353673946349590),(1715,999917328870719671),(1716,968389381894627423),(1717,10330613552982870097937),(1718,65289927183388373549236359),(1719,139104396042404),(1720,116010624778388),(1721,62568921720526574835605640),(1722,118211795820692),(1723,1139534964834541732),(1724,34155954870289456265691158),(1725,77077802650529023699435670),(1726,123707810250905),(1727,115457101809203891151839319),(1728,1085497266327330992),(1729,1585335794821365792),(1730,12544348973408069525524),(1731,37783101318059662709833774),(1732,1261021640901402632),(1733,96768365756549),(1734,139102986404000),(1735,140204713058493),(1736,1013430876934627488),(1737,8892344074404737130656),(1738,140204713033911),(1739,1945623766688825404),(1740,4612122914324513988628),(1741,596755108909067930032277282909),(1742,1139534415213011092),(1743,110510112833552),(1744,905303798645293096),(1745,139103053717710),(1746,255043456596755788029891911700),(1747,571978473257269585834351525910),(1748,108202919607636519910301769),(1749,257515709381291294091886362632),(1750,1540282755445891091),(1751,1396163716931960851),(1752,732948758678933967724783665156),(1753,7969961813278951940243),(1754,1013427024415588488),(1755,959366237439295621),(1756,9664471073),(1757,1148555359436914863),(1759,13577312602188096593959),(1760,1139534415213011140),(1761,222105442885678),(1762,7464233777429770646554098381996108),(1763,999917878961578119),(1764,1040455223477985427),(1765,1720444884026613847),(1766,38386900045993434027507756),(1767,139104395649177),(1768,123709689569425),(1769,139104999932077),(1770,1022438075987951764),(1771,35892401450584303412425547350467223588),(1772,132506990280785),(1773,119311306506264),(1774,30829305680793252013326340),(1775,1085498366040055973),(1776,111225344864155832655675433),(1777,14093884489946423287870),(1778,1387141674538803220),(1779,1022632168259496368033604354070),(1780,1072180899670766655730818007062),(1781,999917878961954963),(1782,139104395854000),(1783,9335115473968623616188),(1784,1022608294668062850242652594198),(1785,68725315903541),(1786,549710667369995835210221011076),(1787,1783478785128718412),(1788,124830113842983000930181145),(1789,9408965508355497320620),(1790,8744770122914773704864),(1791,1139531116745236676),(1792,27203967239142594794635270),(1794,8117526774614708363397),(1795,1071983720074371111),(1796,11437373172956055117849),(1797,309512213530320780490243948588),(1798,11437445230550093045801),(1799,10330559516384411435016),(1800,130855172620390),(1801,124258304303237),(1802,2231322579062905063612209149960214),(1803,8486358058452854882472),(1804,1013427024415490181),(1805,99135754595085519656919108),(1806,11400556238304780255240),(1807,1013430876934635665),(1808,15237433991081509568537),(1809,17114833103),(1810,954875284611965077),(1811,846844681832268992830538719254),(1812,139104395952296),(1813,15385134050510213890067),(1814,140204712911061),(1815,7969952794534355320979),(1816,108312298430598),(1817,18135916674775919785852948),(1818,968361891083747464),(1819,179771359150084),(1820,1711436585126027349),(1821,968378385771577497),(1822,999917878962077849),(1823,89464347903039054343864345),(1824,18135842874288826065534996),(1825,15237474523479968129046),(1826,93096623248316213114609684),(1827,12987079838376689066064),(1828,106390158108042179981795401),(1829,84931097580054907558871062),(1830,3579060196456274501657),(1831,279803768724151286813908172808),(1832,4612100396326377136153),(1833,1035941177416278159),(1834,8227819876156455968841),(1835,232759023736076107084845989908),(1836,999917329072070839),(1837,99139259480959275338375193),(1838,59485062437019034444343754795411193860),(1839,10330559500991047294984),(1840,119996218021148796307800068),(1841,99135754491495030840434713),(1842,17531453724441157293981700),(1843,123323420671532149682978848),(1844,1711436585125765173),(1845,7707625167041774001019491640000556),(1846,116011228913830),(1847,14093884498193834369118),(1848,12282364064),(1849,84628386433217748785111057),(1850,12101532538946816909380),(1851,1013431976379195575),(1852,13208422760010325221414),(1853,109960826658825),(1854,1022569908321486752808014635049),(1855,1787976884513071108),(1856,13208337187768711503919),(1857,954875284611965065),(1858,999917328065257622),(1859,8191322758105713942663),(1860,14647097629632178044934),(1861,10330568516986596392967),(1862,139104127500494),(1863,115465033918169381509677135),(1864,4665484110048257434146167671890056),(1865,6004321182859828938078344638955526),(1866,9335043411976606261436),(1867,89464680084040120937947153),(1868,1387137825308483604),(1869,104466222415921),(1870,9335137998563561824445),(1871,15052948535947314143303),(1872,140202833731759),(1873,1819484489450373164),(1874,72846599242925462586622112),(1875,1040455772025315463),(1876,1040455772025577607),(1877,12819292332),(1878,100617260728470),(1879,123324527485173324740878398),(1880,1932097572160815157),(1881,1139534963693428900),(1882,7464659628803211030386869069488136),(1883,140203907670214),(1884,139102986543305),(1885,1783487578738401321),(1886,1783494178157273166),(1887,1148518522240155798),(1888,8117526774615043907717),(1889,77078245372382394145046678),(1890,17114833087),(1891,140203907670182),(1892,140204511576247),(1893,99135754523020228232028167),(1894,108202919607636518030991401),(1895,1013430876733300889),(1896,1319616817119240233),(1897,237713202851774116047855476780),(1898,140199880630432),(1899,140200551882933),(1900,8892344063958235553945),(1901,1139515171141959840),(1902,132506319167657),(1903,132504305901737),(1904,1148550412171428044),(1905,1148518521837527190),(1906,140202632208537),(1907,99136086609449551411879953),(1908,91819019935876),(1909,12148154537),(1911,114859316620739711664037924),(1912,12617964804669790674951),(1913,8302034753247149416649),(1914,810731505945059460),(1915,1148539962314195094),(1916,103366375415977),(1917,127006747828393),(1919,9408965503956914069638),(1920,1040435979809603719),(1921,8744680039376146169992),(1922,1022576860013929463193736241193),(1923,111225344837137533896097839),(1924,15089828488003660734473),(1925,99135754514013029111234565),(1926,139103321907369),(1927,12148088968),(1928,16980107453),(1929,7748786679091591283086777245089855),(1930,6936836652629963069301345479131208),(1931,123707541782697),(1932,2576145821316349615496293224161321),(1933,1842018978516606982),(1934,14093884496544566591535),(1935,100617059377302),(1936,1085491220020060320),(1937,1062973770028130437),(1938,38388006967742993730805780),(1939,139104395952324),(1940,76775681952659249403863214),(1941,99135754550044025355288644),(1942,15054128493344745832480),(1943,10201243669),(1944,812122821762973230237036380165),(1945,132504910110884),(1946,1085494518957334694),(1947,8302007721201876803735),(1948,140202833862860),(1949,812186592599899358982828531782),(1950,1842001386330562566),(1951,1013431976714698897),(1952,17114587340),(1953,1008928926910283980),(1954,15827698275141298602004),(1955,972891882211803271),(1956,12618036868861837647879),(1957,27808430166937916458303505),(1958,139104999669920),(1959,69521204585161854402232454),(1960,1022571721747150195295640870967),(1961,16980025504),(1962,77077839584549018143350918),(1963,131407143289007),(1964,104466222489745),(1965,68725181440053),(1966,8781690634858846077128),(1967,896316943107244164),(1968,1035927981732978822),(1969,1396207697397170198),(1970,2576145825548512370900123770863624),(1971,37782363340203724858834988),(1972,16911933493),(1973,1062973771169046661),(1974,767560907844818134361058934806),(1975,51510140635695555169281798245932277782),(1976,12987016787981905371153),(1977,1387212592636002324),(1978,8486358061201969529000),(1979,1076464776828543126),(1980,93089501958331363368271878),(1981,871543943390403533061188796420),(1982,1080995317645164711),(1983,1080995317645107374),(1984,140204713132273),(1985,139104395796668),(1986,1391626030229389320),(1987,12617965721),(1988,139104395690161),(1989,1013431976379195590),(1990,140204712976573),(1991,1069688397489406025485616136230),(1992,999917328065019987),(1993,102770058275970783923052564),(1994,10330559516384881221654),(1995,4612235510914549719072),(1996,4612235510914549719065),(1997,76775681912113108325081253),(1998,100617462005910),(1999,569519823655680271254641885318),(2000,1148555359034237111),(2001,16980279383)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2612791,get4 s2612791 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2612791 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf61be893d1659 0x218a420c45b0cf1 0x226e017884980e2 0x1ef62c785070f79) (w 0x380448f829503dd 0x1ef419a885b071e 0x128c25484a705c6 0x1d3c74c84c30d12)) (q (w 0x1c8c393893311f2 0x10f40d68165103e 0x40c034853d0562 0xa5652f8ab283df) (w 0xe0c34884571069 0x320443544578d92 0x3de44348e4503ee 0xbc4148767071a))) (q (q (w 0x1d3c391893306ca 0x1a40d681650e4e 0xd2c42841f784de 0xd3459681f70ecf) (w 0xbc79784570666 0xafc42841f786ca 0x3c3401781f703de 0x213c40b889b108a)) (q (w 0x204420741ef9e1a 0x17ec42d85071d72 0x7de4278e2910d6 0x37ac22bc3ff001d) (w 0x141c24083c3180e 0xafc01a47bd8b1e 0x17e443485fb10d6 0x7dc15887bd10b6)))) (q (q (q (w 0x7bc368802f0972 0x226c786884f108e 0xd745778b2c805f 0x103a017c02f0386) (w 0x171c71e803588a2 0x14242b3855f0386 0x7bc2c7840e83df 0x170a0f7c55f0ace)) (q (w 0x14240e181ef0b26 0x6762c4819c83df 0x4040b280190991 0x1f7c47c87e90e56) (w 0xafe1ce85da83ef 0xf621aec5f51c35 0xeec47844f589ea 0x71406743bb83f6))) (q (q (w 0x1aac1a28d348abf 0x3adc02a8ec68acf 0x122c2b184d68d57 0x1ef60f38db68da3) (w 0x130c01d80191031 0x20460af81650992 0x1c0240bc69709ed 0x15f4227481f88f6)) (q (w 0x20d61698be49053 0x1af444dc69f1b0d 0x226a492c55516de 0xecc529489b8d42) (w 0x293619e8e0a927b 0x294e255858110e1 0x2892479c2c311e5 0x8ca560c559094a))))) (q (q (q (q (w 0x746ee4acb9dd6 0x2c2e28485c695df 0x1612597c41b1e55 0x3e7c4d9458591c6) (w 0x238e28284af0282 0x35ea4d9c6a715b9 0x2e360d3845d08c6 0x179a07bc0f71d11)) (q (w 0x258a603c1fb076e 0x11dc6c14c8192ba 0x35ee22883d69a6b 0x188444f857314ed) (w 0x15d45aa45739172 0x2c2e2c88b0a9b07 0x16c2150c7610541 0xd545d4476197f6))) (q (q (w 0x2fee1ab8d869753 0x21f61c785ff10f9 0x2b0a6dbc59115b1 0x13dc6bd8dbd837e) (w 0x37ae21485c29af7 0x170a701c6ad1805 0x6fc6774e0b8aba 0x35ee2c88d7a99df)) (q (w 0x2516284813b1289 0x21f270dc5450d79 0x40437c487d8aae 0xa243284e2981e6) (w 0x3c12144c5ef0bd6 0x1fe47c74e3d8bee 0x383a744c7770ef6 0x140426b4e0f80de)))) (q (q (q (w 0x3bae2a685b09d73 0x36a257bc25b15ed 0x6e405c4eed8c42 0x163c6684efd8b2e) (w 0x3c362c48cd09e0b 0x21aa795c68109d9 0x268c1ae4f8f8bf6 0xfea1aec4a50982)) (q (w 0x189c606448f891e 0x387e24d8e1e8983 0x2b5a7cfc11309b5 0x3e961668b1700a2) (w 0x1b027d3c0771961 0x29ac1734fa99122 0x224477747058e0a 0x19fc35e4a6b9266))) (q (q (w 0x24de19f89369ddf 0x16ea50fca1f0459 0x3eb62388fab8aa2 0x252a474c06f11d1) (w 0x7d451c4faf879e 0x3ec60d78a129473 0x32d251ac2c31469 0x281c0b14fb3873a)) (q (w 0x174a7dac129133a 0x3ecc4b24fb78c16 0x7d41d98a229f67 0x3eee79586b89f73) (w 0x3ef62bd8469104d 0x1740fd870902c5 0x26e64dc8eac9f7f 0x3a6a68acd1509f9)))))) (q (q (q (q (q (w 0x11642454ead919a 0x12bc60484fb0a5a 0x2efe0378bbe88b3 0x2a52753cea717f1) (w 0x158c49d4a95879e 0x2ba63588ae89277 0x3f0607d833f05d1 0xfea5fec4b317f9)) (q (w 0x1b027e1c3cd00ee 0xe5a7e2c3410c02 0x16742454fc78826 0x3e7e1cf8f9e9f93) (w 0x1a0e34186890d7d 0x3a35fc34b1a11 0x36027e5c03101be 0x15f45eb4fcd8c26))) (q (q (w 0x3f3e06d8d7497af 0x221c7108acf09dd 0xe8c6674acf8252 0x380e2068e02999f) (w 0x2082548ca910dc9 0x3a2469d4fd180de 0x34ee0fa85f71a6e 0x27e2744c0090231)) (q (w 0x179a4fcc77b0fee 0x1e862fc89f10f42 0x2a5a7e9c57d1539 0x26642d84a978a9a) (w 0x278423e8bea9333 0x37a44124beb8366 0xb247324de99062 0x20d641a83829fab)))) (q (q (q (w 0x1c22494c929138d 0x1a24515812503e6 0x8a417f86da8e13 0x3f262d18fc89faf) (w 0x1b6441f89f91071 0xd940a68d2693f3 0x17ec14d866c9a4f 0x1a6429c86b29fb3)) (q (w 0x28645434539865e 0x286445a4fdb94fa 0x12346194a19950e 0xaac5968f889867) (w 0x13e429986989f13 0x1a62299c0db01be 0x136c297845901c6 0x173c257853309b2))) (q (q (w 0x11663058c5e81c7 0x33ec2dd45338916 0x38a7eec11f19f7 0x342c1eb40e38016) (w 0x1743794d0b983a 0x142c61c405d80ca 0x3adc35583d49873 0x3f7e214856e9d6f)) (q (w 0x1144442c8a11109 0x183462f48a188aa 0x3f8e34989909fc3 0x305a4b3c47d12cd) (w 0x2cc0114b7f96fe 0x2cb4011c2a90376 0x1a5c18484fe982f 0x2dde0e38b768613))))) (q (q (q (q (w 0x1a1427b83ad0bc1 0xf247ab4fe58946 0xfe2325c64b0ca2 0x15e46a24f5780f6) (w 0xe7e1cf83f89fcf 0x286a7f4c2b30f0d 0x3c4c36d4a1b871e 0xfc401e83c09e27)) (q (w 0x11a42d84feb87d2 0x9a40554fed8afe 0x3fc666087dc9fdf 0xc3a27dc3d309f5) (w 0x29820a3c2d5028e 0x2ce27f9c07d078e 0xc5c1ac4b398226 0x1a7436d8c0d04f6))) (q (q (w 0x3a2236dc77d0f0a 0x38c429d4e89801a 0x2f7451e4e3189ae 0x3ae0be80ea947b) (w 0x3f1e1f78fc707d9 0x17027fac0af0199 0x3e5a7fbc42d086e 0x25d44dd4f978d3a)) (q (w 0x1fa4383810712eb 0x13627fcc7df11f2 0xa343284ffb9bb6 0x3ffe09d88ce9ffb) (w 0x3c4c18b827b100d 0x1a742c08dcb10f2 0xe94051843a862f 0x201e1e68ea88147)))) (q (q (q (w 0x78c2ea826b13cd 0x40061918b789e27 0x38480080e510ed 0x2de406d887681c3) (w 0x38434c83270656 0x922070c2cd0b9e 0x3842e7820f1e26 0xb3406d830e81cb)) (q (w 0x9ac17a40e581ca 0xdca789c1e30baa 0x39478982490286 0x38616685cf01c2) (w 0x79c7098d5514c5 0x3554403800e81cb 0x78c78985d70066 0x400607082cd0b9e))) (q (q (w 0x173c1098aa90bdd 0x394070800f059a 0x103a072c2cd0b9e 0x1a64258848b1f6e) (w 0xf5402983130656 0x316c12482cd0bd2 0x18e407285cf1756 0x2aa60f3800e8657)) (q (w 0x28fc0074bab8426 0x2eae1098bab1f6f 0x173c070832b0bde 0x79c7db432b81ca) (w 0x2eac2f64fb7801e 0x2eae07280e10b9e 0x78c78984cd0bad 0x2ab4370836f0d32))))))) (q (q (q (q (q (q (w 0x17bc02983730626 0xb342e78fb70426 0x3965d580e501c2 0xcac4038e13001d) (w 0x3842e78bab01ca 0x173c0708fb681cb 0x13361e98ea88657 0x103c1a386390c39)) (q (w 0x2e6c1d382f50baa 0xce2e7800f0066 0x25c40198aa90bad 0x17ac10790010492) (w 0xcac07082cd0bde 0xce2e780e5099a 0x83c79a86c30c39 0x25c425a82490d32))) (q (q (w 0x35541d382f5081e 0x3c0f385d70baa 0xcac07082cd2002 0xf3c1e485cf099a) (w 0x1762019c0e50066 0x3562070c1e7074e 0x27fc4c740e583c6 0x4f457e432b9d56)) (q (w 0x1b0e0f18eb2868f 0x1b864fa8107144d 0x216a403c48b0ba5 0x21b24c7c84f1f1e) (w 0x27d6430885113ea 0x136a513c84910c1 0x3a554c4b11d12 0x3f82556c10d0226)))) (q (q (q (w 0x12342004afd873a 0x2eae0df8f529737 0x16a26acc0fb1b11 0xe022d4c4090816) (w 0x2f0c6b74d89836e 0x3bc25e1c60918be 0x33343754d6f8d12 0x3032666c69b0cfe)) (q (w 0x103a13dc87904f6 0x13d2754c55d0ac6 0x164c73b44f580a6 0x2a962898aa49cef) (w 0x1ef25ecc1bd17b1 0x70c58547bd822e 0x3ace3568fa09617 0x3c321afc35f0acd))) (q (q (w 0x16844504567896a 0xcae1b1832a9143 0x2e321b1c1b70f81 0x17e44fe4b8d8b4e) (w 0x3bb62fa8eec93fb 0x221209ec13d1ad9 0xcfc37048858b42 0x35b61d78fbc8dc3)) (q (w 0x3d925dfc5f9177d 0x17e47dc4ef18bea 0x2b0607e8ac09e1b 0xf62789c1251f7d) (w 0x17ec30143d99af6 0x1c062fd87008c07 0x1162643c1c3190d 0x1ab465544598736))))) (q (q (q (q (w 0x1a0e34189369957 0x70c643852d1229 0x274413e85ec922b 0x1e343da427d8d1a) (w 0x3bec0ee8aa28f1b 0x25ec2754aa38b9e 0x2a24419883902aa 0xc2a0aac57d0c42)) (q (w 0xcfc463430b9d56 0x23fe2e788fe918f 0x2b72643c11105ed 0x33426bdc609168a) (w 0x11147694efb8b22 0x221c6458e0909d6 0x2b0a7a9c1291116 0x1612561c5931bd6))) (q (q (w 0x37542eb45258a4a 0xb4c76e82488b0b 0xadc2c34deb8d2a 0xc0c57d82e28b0f) (w 0x16347054afb8586 0x3b7632289d09c17 0x7d47b2c62113f1 0x29d43b883069f1f)) (q (w 0x1d5c4538e0e8ee3 0x255c68f4757894a 0x12c42ae8a4a914f 0x4a42be8d3a92af) (w 0x123e1cd848e9a3f 0x34ee356859f0dcd 0x24c661e8931042d 0x174a61ec4370199)))) (q (q (q (w 0x3cb2781c39b1e06 0x3e8637986fb1bee 0x45459c80271ae1 0x129c2548e009f73) (w 0x371a7dec4c90986 0x3efe28481730b26 0x348e09f850b1a45 0x142409a84b7161d)) (q (w 0x31ce1a68c72961f 0x59243ac06f10e9 0x3eaa784c15f1e12 0x15ec2bb840713e6) (w 0x15f413d4e679cce 0x25a60e089689f57 0x3f8631281f10bc5 0xc0a5ccc3af1731))) (q (q (w 0x290644588871482 0x32d2583cb071c2d 0x265a4b9c69312e6 0x364a70bc7df0d02) (w 0x18a46c34d93837e 0x324e2aa8c92a003 0x27444d7500388ee 0x10d44c849af8492)) (q (w 0x17a437549d18ba6 0x3b640f445e989fe 0x3ccc1cd87db1f36 0x11a623485b89db3) (w 0x1ae26f5cdeb0619 0x3e6e2a885b1082e 0x2c0a802c4b318a5 0x30e2581c2bd0932)))))) (q (q (q (q (q (w 0x3c7c6f54c398a6e 0x362e0448d8a9bd7 0x3ada78fc6011fb1 0xeb47c84eb79976) (w 0x2bce1368af29f23 0xfc27ecc0490431 0x351478e500780ca 0x93c3325009923e)) (q (w 0x944150500b8d76 0x394a128c6630cd6 0xb3c57442a188ba 0x114c05c4ae998f2) (w 0x33c063842d093a 0xbc2039c0af00e6 0x214205cc2d10216 0x41c67040c7957a))) (q (q (w 0x2af64ff8850893b 0x1072569c49515a5 0x27fc62c441d8836 0x103a4ffc369119a) (w 0x316a62cc5671e0a 0xd241594c5b8b9e 0x31e635686e68567 0x1a9416483550641)) (q (w 0x2d966b78b648643 0x278a670c3270491 0x1b64225891f1e3a 0x31b46a2444b90f2) (w 0x16845a6487f90fe 0xce0198850969b 0x3f52636c13f09f5 0x1a044cd42cb8596)))) (q (q (q (w 0x1f7c47c833f1376 0x31226b7c54d0b76 0x4c40074c4980f6 0x3e241c54e539892) (w 0x166c701434b8696 0x3f562a684c29e0b 0x3db26ccc1031b31 0x4a4704833d1fa6)) (q (w 0x1dec2a682c3191e 0x40c6c287c30e0e 0x20043908e729edb 0x3562806c57d0252) (w 0x2a72503c8c7140e 0xa1410c500f8206 0x404e2be8a96a023 0x3ca633e8f290ce9))) (q (q (w 0x3a640cc811f81 0x142c68683c91eae 0x346e2cd8d1a9eaf 0x30a46d98d23001d) (w 0xf1e1e383f6a02b 0x405e28581b72029 0x29a280ac50b2029 0x12dc55a4c95992a)) (q (w 0x2b2400782d51a1a 0x5042858d231a5a 0x68c230819e956b 0x34b61638e2a88c3) (w 0x38ae02a804907f1 0xffa41ac8351ee9 0x1a46ac43ff8792 0x406615a8fcc9eeb))))) (q (q (q (q (w 0x406e02480470621 0x4e438982b50701 0x2f54428501d86ca 0x11fc3d5860497ab) (w 0x784643447f882e 0x1816012800e83c3 0x13223d5c053034d 0x40c6c24c879346)) (q (w 0x40861d3840ea03f 0x2a9a2c5c58b18f1 0x273c2774c79835a 0x190c1e78884939f) (w 0x13ee0a584fa910b 0x13fa811cf091ccd 0x409e1e790258b46 0x3e5a639c36718e5))) (q (q (w 0x265c3e350298362 0x229e24a88a6932f 0x40ae0388f6d10d9 0x7242ab85451ea5) (w 0x383c51a8a190e42 0x4a4038886d094a 0x361443645458206 0x43c17a455780e2)) (q (w 0x9041714a1985a2 0x1de43b68e09060a 0x2662120c2c30252 0x39aa2a0c5410d3e) (w 0x1bc45f449998f8a 0x2fa60dd81a6946b 0xc1a6c2c13f001d 0x32b2165c3030596)))) (q (q (q (w 0x36146044cad8c86 0x325664a88509cd7 0x302673581351811 0x5bc735c10d001d) (w 0x13ec816cac91ea7 0x13ee25781b70276 0x29fe53f8ed714f1 0x2a3a586cae11619)) (q (w 0x3f44e042118422 0x37e44474ed78ab2 0x32412f80aa911f 0x189c68740ab819e) (w 0x40be5ee87a904bf 0x7f27edc0fd1fb5 0x150c64141fd824a 0x2fec36c4c838aee))) (q (q (w 0x1a74417883d0d72 0x2e0478d8e6097f7 0x2ea45fd4e619456 0x2fee3dc88b91282) (w 0x3512818c1bf1585 0x40ce2ff85490c4e 0x40d66b587251ee1 0x40de35d895d191d)) (q (w 0x40e607d8f85118d 0x40de07d833f206d 0x40ee07d833f11e5 0x232e4288f371195) (w 0x51625b814509f1 0x3c9225bc5ff1a89 0x1a742a684a502aa 0x1c453d886c82ab)))))))) (q (q (q (q (q (q (q (w 0x158471884d894f7 0x16746334e318d52 0xc9c35944b5896a 0x129407e8f4a864f) (w 0x319e3f2854a8d67 0x29a2419c6811065 0x15ec2d84a698752 0x4ec65b4f3788da)) (q (w 0x3b0e2d38ec2996f 0x5827a5c5a713a9 0xe1281ec06501fe 0x1b6a42bc38910ae) (w 0x204236dc8791a8a 0x1a84696503f8206 0x41062d28bb89a5b 0x48c6fb80130de5))) (q (q (w 0x594510895b024e 0x1c8c3ef873902be 0x155407d86ff14a2 0x21de43b8850a087) (w 0x411623a85ff1379 0x342e206859b1a15 0x34ea168c2d110a1 0x2a94158504786ee)) (q (w 0x107423983f0954b 0x22864508b0a87e3 0x277e3e1883113bd 0x15644ef873b0335) (w 0x7560ea8850a093 0x2142177c2ef10a1 0xbc442842f385e6 0xd0e1a1885085e3)))) (q (q (q (w 0x21421a4c34910a1 0xbd44284115822a 0xbde17b885085eb 0x47208cc2db0231) (w 0x42c428411d85b6 0x43e08788508217 0x2142088c11110a1 0xb344284117822e)) (q (w 0xd4616d8350859b 0x2142175c2eb10a1 0x77442842cf859e 0x78e0f1885083bb) (w 0x7a20f3c1e710a1 0xbb442841e985b6 0x279e4f3885085db 0x2142073c2db01cd))) (q (q (w 0x28244284b17962e 0x264e4c988509413 0x214255dcabb10a1 0x29e44284a6394c6) (w 0x2b9e573885094f3 0x2cc2576caed10a1 0x2d244284b3185b6 0x2e0e5c188509693)) (q (w 0x21425c4cb8910a1 0x2de442849c39386 0x2306460885096f3 0x2142473c8e710a1) (w 0xa4442846718ce2 0x30a661488508523 0x2142654cca910a1 0xb6c65a46fd8dfa))))) (q (q (q (q (w 0x2fd65fa8850996b 0x21424cfc99f10a1 0x36cc4284d2b9a56 0x1f663ec88509b67) (w 0x2142635cc6b10a1 0xc644284e059c0a 0x3c3e78788508633 0x214277ccef910a1)) (q (w 0xca44284ed59daa 0x384e70988508653 0x214211bc2db046d 0xb6c4844c139826) (w 0x3dae7b588509213 0x21423dec7bd10a1 0x2d0c4284acb9596 0x2b4616d8ad09687))) (q (q (w 0x214277ac2db1de9 0x2ff442846bf8d7e 0x248e491885097fb 0x2142699c2db1a65) (w 0xb6c4fa4fa59f4a 0xcae195885093eb 0x21425d5cbab10a1 0x3edc42840e181c2)) (q (w 0x39607288509f6f 0x2aa2551caa310a1 0xb6c7444aa985b6 0x318663088509d13) (w 0x3b62361c6c310a1 0x3e744284ed985b6 0x2f9e5f388509f3b 0x21424b9c2db12e5)))) (q (q (q (w 0x3ee44284d719ae2 0x405680a88509f73 0x21421a5c34b10a1 0x2ba44285017a02e) (w 0xace159885095d3 0x21424ffc9ff10a1 0x7844284a199432 0x3b06760885083c3)) (q (w 0x3eca05cc0b910a1 0x316c42842db85b6 0x29fe53f885098b7 0x21424d5c9ab10a1) (w 0x1a2450545218a42 0x14246854851898a 0x32ce1618cb29a17 0x381e1158e0707dd))) (q (q (w 0x35627d9c1c905d1 0xd5469c504b80d6 0x19f421385daa09b 0x3fc57544278c16) (w 0x257e34e895e95d7 0x2592827c0fb11e5 0xb3c34c4fe39fc6 0x269c70146998d5e)) (q (w 0x16442e38c891a9a 0x322663a8860934f 0x380e28084af166d 0x173c1fb83cd1f6d) (w 0x1a4c4b2505197fa 0x100402587d91f6e 0x2be2829cbfd07ee 0xdc26d8af999e6)))))) (q (q (q (q (q (w 0x2ff400781e7022e 0x8e0118abc89b7 0x21ba82acaed0bad 0x2e7442d505786da) (w 0xf246828f56973b 0x21b47c686cc9a0b 0x13dc3498ca49eaf 0x1c2c12b50598792)) (q (w 0x153464442578c02 0x11142d8470b8a7a 0x226c23686230bc2 0x1c2c35e86c10cfe) (w 0x20c418281f910b6 0x1c1c44589470fca 0xb0c64787650eda 0x218c6ba885a8e17))) (q (q (w 0x416e2d2886e9913 0x231c383883112c6 0x1f7282ec8630586 0x11c6314e3d9c7a) (w 0x2fd400783cb07f2 0x10a4436905d021e 0x218c42d85030732 0x13564318b6109aa)) (q (w 0x10a42074c899912 0xf0c63a905d8a5a 0x30a282fc50307fa 0x173c75350618386) (w 0x291e0898a469d4f 0x22fa454c0ef1151 0x158c2ae840f1f9e 0x371c30248bf98ea)))) (q (q (q (w 0x12bc1ce896507f2 0x103c6a68bef0b1e 0x31d42b1855d0a0e 0x16542774605917e) (w 0x165645c88871002 0xd2421980e10151 0xbdc01b8aed0382 0x79c61480870742)) (q (w 0x1ab42cd86e28153 0x1a4471282f48743 0x2b747c18d7b085e 0x21b2219c7671236) (w 0x192c5c9407180e2 0x2afe19f8abe917f 0x30a649988f91f25 0x1644585842919d1))) (q (q (w 0xaa40e083809617 0x35ee155838299d3 0x276a712cbcd0801 0x39e242bc8571e22) (w 0x1dde3bb89f90ff2 0x1ada788c1b11add 0x24941db80c30322 0x260c38b88f91122)) (q (w 0x1fa43ef86250c46 0x16ec6288a0500da 0xa7c23e85f71272 0x1ade4a18e788323) (w 0x1dde0fa87771c19 0x20d2548cbe71521 0x6fc5a1444d889a 0x17641368036906b))))) (q (q (q (q (w 0xa7c3f9426d83ca 0x21a4429884510da 0x14445244b4390c6 0x1f4a524cd21069e) (w 0x7240e686871fc2 0x3c1a3e9c2e905c6 0x155437f4be7852e 0x10ac01a4f07867e)) (q (w 0x14441ce85d307fa 0x34841a784b10d26 0x2d6c20740359492 0xe744ab85631a9a) (w 0x3484007807b1486 0x290e28880351f3e 0x3a110c47d0441 0x144401a8f9f1a42))) (q (q (w 0xff402988ce806b 0xe74288803500f6 0x21142be9028806b 0x19bc371886f10da) (w 0xcfc7da45118932 0x211c4368853035e 0xafc0e3822f061e 0x219402c80350a22)) (q (w 0x37c27e849510c6 0x9408c80931dea 0x14b42b0852f12ca 0x1264241840f0962) (w 0xe741fe83f70852 0x3bd46f543f7806a 0x3b7c01a8eab1b16 0x103a288c2b9073a)))) (q (q (q (w 0x33fc1ce83991bfe 0x259401280929493 0x2b4c2e38973038a 0x125401a839d184e) (w 0x8c40f445c78fae 0x40dc0a688528463 0x211c436886f0d3a 0x2dec2fe866f0742)) (q (w 0xc471284010bb6 0x35d401a839d004a 0xe8477a84f88743 0xe862578d75006a) (w 0x416c79981c71901 0x1814524852d0ade 0xe84423886d10ca 0xe8601a86051492))) (q (q (w 0x1166204845907b5 0xf6e1ed85c7179d 0x32322e3c3a107ee 0x12c429789651f96) (w 0x11642e383c5081e 0x19da1e2c3a107ee 0x116c7a78ddf0462 0x368c11b8bcd0062)) (q (w 0xf146ff8d1d0c12 0xd442383f7073a 0xf6a118c3a110c6 0xe741188d491742) (w 0x15ba118c3a107ee 0x1a4c03e8b290fae 0x2aa44b28d1d05b6 0xe7411880091d12))))))) (q (q (q (q (q (q (w 0x22b408c4231806a 0x135c26f86930966 0x8c601a839d0462 0x32d400784831fe5) (w 0xb6e1ce84b3081e 0xe862078483078d 0xe741188bfd001d 0xe842468f46878b)) (q (w 0x384c34988c08743 0xe741d083c4878f 0x186a1d0c231078e 0x214c0d785bb0e4a) (w 0xd4431884710ca 0x259407689571ebe 0x1a547a384670a7a 0x2ff41e3800f19a2))) (q (q (w 0xe7411884d70a5a 0x2fb21e2c3a10962 0x6ac0d043db8afa 0xfde5088d6a8343) (w 0x211c43288450342 0xff402380451b42 0x3b44ab8035078a 0x14c4296853d12ca)) (q (w 0x126423384b109ae 0xf1c1d0800f1e8e 0x1161ce823117fa 0x213c0d783f7108d) (w 0x6864238865108a 0x1264022896f03ba 0x3b429e8f4708ce 0x12c4007896509ae)))) (q (q (q (w 0x2ff41e383a112ae 0x11601a839d0462 0x30ca118c1291c65 0x15d45dc43a18572) (w 0x1240238312878b 0x14c2df43c787f6 0x18340f185da87ef 0x19cc22f8b5c88b3)) (q (w 0x182460889211a4a 0x12c416d445f873a 0x12c62968bb885b7 0x116475583f7078d) (w 0xf1e4b78695073a 0xfde1ce84591199 0x3882297c07d1e1d 0x4034390886f078a))) (q (q (w 0x2bcc06543c59ce6 0xaf403b83fb009e 0x213c0fa83c5108a 0x12e41ee88d30a5e) (w 0x140c431850d10ca 0x21a41ce85db08b2 0x11442980091a92 0x1ef40a4404f878e)) (q (w 0xbca065c32b10ee 0xf1e34a83c5821e 0x13c1e387bd001d 0x133c760404f92de) (w 0x1b8c5eb886e878f 0x43c1998dd520ba 0x1a342aa800f1432 0x1cac739884e899f))))) (q (q (q (q (w 0x15f42dc87e90a5e 0x133c1fb86e510de 0x1a34281886310a6 0x6cc2ed866f08ce) (w 0x12e41ee88d3108a 0xfd41e3850d10ca 0x1a4c02784990906 0x1141ce845912de)) (q (w 0xccc62b404f8196 0x14c437e811f16f2 0x1554007810f1baa 0x2f3402781e7073a) (w 0x234c24c88450366 0x21942be84b907ba 0x11428188630a1a 0x31ac106830a878f))) (q (q (w 0x116475583c7059a 0x13c0ee8033073a 0x21bc7a08b40841b 0x12341ce8459041a) (w 0x3b42aa81a0841b 0xccc5bc41a190ca 0x16ec3ef88910d82 0x17f40d08c530a7a)) (q (w 0x328c0d9820d0ba6 0x12642468483108a 0xf74469803508ce 0x11428688650972) (w 0x68602781dd073a 0x6bc34e857d1129 0x2c6c33d420d8aaa 0xcac106886f160e)))) (q (q (q (w 0x234c1ce85d30bfa 0x143443284b907ba 0xcc166804f03ba 0x684022850310c6) (w 0x2c1c1558676841b 0xb34019832b18d6 0x7740d0820d0ba2 0x2ee443741a1809e)) (q (w 0xe7422c85750afa 0x1434432850310c6 0x1cac578420d808a 0x16d44e787e9075a) (w 0x218c09481af0aaa 0x7ac0fa8e10878f 0x234c10683c687ef 0x140c1ce81a110a6))) (q (q (w 0x12e4022850d10ca 0x6cc4ec420d87ba 0x21144f0872b0fd2 0x774427820d0932) (w 0x6844298129009e 0x1434432850310c6 0x11425c83dd11a6 0x11428688650aaa)) (q (w 0x314c17686ca809f 0x2b7423289928343 0x1a4c0d08da30906 0x18245d085d30d1a) (w 0x13e1ce804f10da 0x1fa43838f7315b9 0x3ec437857d0b6a 0x120c346845f035e)))))) (q (q (q (q (q (w 0x2e846d185d3038e 0xf74469839d0c12 0x218c28688650972 0x14f402780450a06) (w 0x1b942968ee08343 0x3e620d9c3611772 0x21bc34e820d8afa 0x1a3430681b3078f)) (q (w 0xe74799896f0bb6 0x219425c83dd11a6 0x21b428188630a1a 0x6ce02780450342) (w 0x3b241a9903b10a5 0x3444346905d0dce 0x183412d85d30cfa 0x21b40d983c7073a))) (q (q (w 0x140c431804f0342 0xf74469850d10ca 0x1a2a12dc0450972 0x30cc42782bd193e) (w 0x6bc19f80fb0742 0x12c443688650ade 0xf7446983c704b6 0x218c28688650972)) (q (w 0x684436804f0a06 0x6860d981c7008a 0x328a0d9c7071f81 0xe746298dd51652) (w 0x3b8c437425b8342 0x186a1d0cef51902 0x3b4174876d0e52 0x38242ef815e88b3)))) (q (q (q (w 0x1d943b6888b0e52 0xb0c22c82e50666 0x3b41d088530252 0xd461982db18a6) (w 0x219425c83dd11a6 0x71c28188630a1a 0x1140d08f2710da 0x77c1ce8edf009e)) (q (w 0x14a470642db8572 0xd4c1b288530586 0x8c418988528743 0x3bd40d7833f042e) (w 0x174c34a83a11d12 0x2bf430680ed10d2 0x32d40f48c530486 0x219425c83dd11a6))) (q (q (w 0x71c28188630a1a 0xe740d08f2710da 0xb6c427804f006a 0x2ee41e342db808a) (w 0x120c1bc83fb184e 0x7940138dd504b6 0x21b416d80090062 0xf74469839d1e4e)) (q (w 0x218c28688650972 0x68402780450a06 0xf740d788d284b7 0x11428688650972) (w 0x3afc31f893085b7 0x21bc42983610dca 0x155419f8bd70462 0x21ba1bcc0ed01b6))))) (q (q (q (q (w 0x945eb83fb1dfe 0x3a2408c8555067e 0xde6431837910c6 0x21bc1d0c3610dc9) (w 0x19bc422806907b6 0xb6c1bc84670932 0x219425c83dd11a6 0x352428188630a1a)) (q (w 0x1a543468ba110da 0x375407685db0c1a 0x6841ce825b12de 0x114427804f006a) (w 0x3754288804e80d3 0xe7412d81a112de 0xcfc118406980d2 0xf74469806910a6))) (q (q (w 0x140c431804f0972 0x3b40228ba110da 0xe7412d896f1baa 0x1fca022c2db0342) (w 0xfe44298293075a 0x21a4427830b0abe 0x39471580af00ee 0x46400790510a5e)) (q (w 0x35344358035073a 0x21bc302886312ae 0x22b4022850d065a 0x1a5c34984b3156e) (w 0xe7426b84df0b82 0x255c6a6850d0356 0x211469f886d10ca 0x13e01a8847035a)))) (q (q (q (w 0xadc4b28d3315f1 0x306c26d8c250192 0x6ac1ce80090106 0x255c6a6850d1a7e) (w 0x13c75480b5008a 0x211c0d6884510ca 0x297467a4069806a 0x1a40558077001e)) (q (w 0x158c7548ab7016a 0x35340d68845009e 0x211c432850d12ae 0x241a027c1ab006a) (w 0x13a034c8871172 0x13e01a8847035e 0x15d42be90570345 0xba414b8dc280ef))) (q (q (w 0x1bec3be81cd174e 0x3cb47a4846d0a86 0x6ec03b8bed0b6a 0x24cc10d85f70126) (w 0x1fa442c8721110e 0x21b411b88690e56 0x1640b287231e0e 0x6a203bc84701f6)) (q (w 0x21bc5de8ec51aba 0x11f466e83db0aea 0x34c06e80771b3e 0x9474481191dea) (w 0x21b411b872b0fd2 0x13c0b287231e0e 0x11443580fb00b2 0x401203bc035108e))))))))) (q (q (q (q (q (q (q (q (w 0x2247b8800f0a7a 0x211c4278d9f00fa 0x2d6022886b006a 0x314c29e8c370b69) (w 0x19b2064c04f0966 0xa7c2a1857b0c0e 0x68623e8f7119ba 0x3240d08b191089)) (q (w 0x1dc05a8e990bee 0x2164393880f1266 0x8dc434872b0fd2 0x5943918f0710da) (w 0x21ac07d8059009e 0x1de01a8847008a 0x2d606181931ee1 0x8c15480b31879))) (q (q (w 0x892061c1bb157a 0x1c240f9803f0cc2 0x28645bc81c710a6 0xfd429e85bb0186) (w 0x12cc5fe809318a6 0x21ac02c839d0016 0xe410d8077008a 0x1c9c3a78721110e)) (q (w 0x13c01a88470e32 0x11f414f80b48017 0x2c0078083108a 0xe438c87270e2a) (w 0x16402788591f42 0x3bc076804510d6 0x2e01a884701f2 0x21b44348d7f10dd)))) (q (q (q (w 0x214c5c18033162e 0x22e40b1811f0252 0x2c3f487dd0e56 0x13c022886b01da) (w 0x1dc01a884700b2 0x1b0432f822c8017 0x15542fb81c70b76 0xcc4368869133e)) (q (w 0xa6c3af403f9706 0x2f8420382730592 0x7d46bc8a17060a 0x2ff2041c1290bee) (w 0x2b840078bf907e6 0x20c43485cf1c26 0xe7442981291906 0x1c84445821b00ee))) (q (q (w 0x59439587e910b2 0xd442380590016 0x20e022886b009e 0x43c4918333007d) (w 0xb34630901b001e 0x1d3c3f480830656 0x1c8c393872b1122 0x164027800b02ca)) (q (w 0x1144358035108e 0x43c82a400b80ee 0x14bc04481dd001e 0xe7403b800b109e) (w 0x2dec6618a568017 0x12bc63a82bf086a 0x135427c403f8a06 0x218c28184af07ba))))) (q (q (q (q (w 0x1dc0a3885280ef 0x368406d803f045e 0x31d401a8847109e 0x2c4318d75004a) (w 0x21bc0f58ebe807f 0x20dc0e38e6f0452 0x10d478385db0e96 0x14b46d1840f10da)) (q (w 0x17dc5d78cc30aea 0x240403b886910a6 0xe745fe80db01be 0xd4423804510d6) (w 0x140c2578c7500b2 0x218c6ba802501da 0x214a01fc03f0016 0x3c5d88dc71912))) (q (q (w 0x12bc2818025007e 0x2c4318d7518ea 0x2e01a884707ba 0x4a40fa8ba302b5) (w 0x9408c9052807f 0x35342868035073a 0x1de005886512ae 0x1dc6678c2b1fc5)) (q (w 0x2194022850d073a 0x358c52840778016 0x211c07d8059009e 0xcfc26b853d006a) (w 0x2ff42598d2910da 0x2194286839d00ee 0x36b437d400b8016 0x20e54c887680ef)))) (q (q (q (w 0x1f747a489f71ef5 0x1d1c69b88a90e42 0x136a049c5f70afa 0x255c6a68e2b005e) (w 0x21bc04988650a1a 0xe747ce87eb03d6 0xcc4d58869109e 0xb34630808310c6)) (q (w 0x13c0058f0f0656 0x1144358035108e 0x24e1668c610292 0x21146d384671f85) (w 0x15f468f8beb10d2 0x21640778fa0816b 0x1c843ee861b13ee 0xa6c031803e8187))) (q (q (w 0x1e1438e86f116c6 0xb24740835b0efe 0xc1c1828daf0d0e 0x17dc061888b128e) (w 0x3a9c434803f83ea 0x114435839d016a 0x24c429804f108e 0x2c787884f006a)) (q (w 0x1440298039023e 0x2d40a58862816b 0x2fd4087800e816b 0x347c01f40c99aea) (w 0x274201fc5f70776 0xfc0c9c8690b9e 0x248c0878c530ece 0x32443181510966)))))) (q (q (q (q (q (w 0x21ac1ce811f016a 0x214c0278847008a 0x3c3c42780350126 0x10d435f40b58016) (w 0x12cc491810f18a6 0x32946d14151808a 0x37e406141a191ce 0x3c0c4c881a110de)) (q (w 0x5440078039079a 0xe742e78e130ba6 0x24c429804f108e 0x2c787884f006a) (w 0x21a2061c04510d6 0x21ac09480c3007e 0x214c0278847008a 0x3c3c42780350126))) (q (q (w 0x3224487403f8016 0x218c63a85030192 0x211c1ee80b5007e 0xfe0498853006a) (w 0x14344ab8d4d20a5 0xfe1ce803f10ca 0x24e2be86211a95 0x100205ac1f11ef1)) (q (w 0x219428689571a9a 0x365a061c00b073a 0x1f4c1b38707199a 0x56c385805b10a6) (w 0x17dc1ee8b7b023e 0x408c43187f50b4a 0x3ec78387df0e46 0x30747ef40c9909e)))) (q (q (q (w 0x324434415187f2 0x140c0a883ad0792 0x16ac427902310c6 0x3c1c3ef87230a7a) (w 0x161a064c86d01f6 0x2dec2508ef503be 0x140c200905f0852 0x11401a839d1aea)) (q (w 0x16ac5e7803f0016 0x411482141518186 0x56c0a8886282b7 0x114435839d0192) (w 0x2c0278035108e 0x14f443680c3007e 0x3c2438c8f3c8193 0x21b419f80c882a3))) (q (q (w 0x15d472c40c9807e 0x64c0498e6f10c6 0x1c1c45c8c8f10a6 0xcfc4b18831104a) (w 0x14f4064886f01f6 0x211c022886b073a 0x30c01f804f006a 0xcfc0ad409390da)) (q (w 0x326436886b108e 0x3220a8c1511ccd 0x21b4022804f0aaa 0x24c63a8863007e) (w 0x21b2049c0350186 0x1d7c79640c98aaa 0xcec19a82970fd2 0x27dc3458ba70e56))))) (q (q (q (q (w 0x213c2fb8063039a 0x21ba0adc84701fe 0xb8c544833311b6 0xeb427486890d02) (w 0x16e429e846714c2 0x221c45c87e90b6a 0x1c8c390872b1266 0x21ac061800b009e)) (q (w 0xfc11b8869008a 0x64e01a88470126 0xccc15b83651459 0x3a441be8b8a8343) (w 0xc5454482a710de 0x1cc42338179063e 0x66c79685b90a46 0x22e439c87e5032a))) (q (q (w 0x68417487650eda 0x5c0098061108a 0x325c0b2811f10a6 0x2c1ce819302be) (w 0x56c27080ff0006 0x211c049823710d2 0x21ac027803f0186 0x662001c035008a)) (q (w 0x30dc001415b91b2 0x3452001c0930186 0x140c6d183c31dea 0xc4318d7518ea) (w 0x2c01a839d0022 0xff2001c093007e 0x31d42818da30786 0x64e049800b073a)))) (q (q (q (w 0x273c2be8bbd10dd 0x29820cac3ad08b6 0x14f46d181950016 0x30c049819310c6) (w 0x119c67d4195809e 0x13c29e80fb032a 0xd4423803f0186 0x221c2be8906832b)) (q (w 0x1fbc79641a19172 0x2df4437857d04b7 0x13c07d8c9710a6 0x211c0018093007e) (w 0x30c0c98863006a 0x1f74390804510d6 0x154c2118196854f 0x1cec40787a90cd2))) (q (q (w 0x1fa43f18b7510e6 0xc744f98681063e 0x18846e58a891e5a 0x1cbc5be886f0afa) (w 0x1c37988530f0a 0x48c0948c6f0df2 0x188403442a9824e 0x393442942bf8afa)) (q (w 0x21bc46d8b7d0666 0x3ec1548195057e 0x21ac0618003009e 0xfc11b8869008a) (w 0x218c01a88470126 0xa9c45c88870326 0xa9e74688b2832b 0x1282154ccd91675))))))) (q (q (q (q (q (q (w 0xfec42784531eb2 0x9bc7408b2d0bee 0x4a42748359075a 0x19fc34086a506a6) (w 0x18845448de300d2 0x218c2d5886f0b52 0x251c443857510d6 0xaa442942bf9172)) (q (w 0x3cb43f4872b192e 0x1bec3798781057e 0xe744438f491b5a 0x30c001800b009e) (w 0x8dc434804510d6 0xd44238093007e 0x6542ba819310c6 0xfc07d825a8017))) (q (q (w 0x2c3ee87210006 0x64c431804510d6 0x6542ba8035108e 0x2f72001c04f0186) (w 0x126c79f400b997e 0x30e23b8eea809f 0x21420cac46b0cc5 0x174c2ea838d038e)) (q (w 0x36fc73c425b8206 0xe3c23883e88553 0x2dcc1388e78857f 0xb6e6f9807084e3) (w 0x38da18ec1e31991 0x3fac254803d0212 0x286c15f84c91036 0x3ef2084c477071e)))) (q (q (q (w 0x104c40840f781ee 0x144c54942bf8992 0xd6e4238aa50386 0xde6283819d081d) (w 0xdf628384811b79 0x141c1be903106f1 0x1d9c74a4379944e 0xdf61bc850d0aca)) (q (w 0xe7628689571a01 0x3534779823b0231 0x255c632839d0966 0x1594286837d1496) (w 0x8ee1ad815306f2 0xd6e2b281bf1b21 0x17d44228e7b18f1 0x171443584671ba2))) (q (q (w 0x21a41d98ab71e42 0x216c4318129046e 0x3b3c20684090476 0x6fc1ad85010aca) (w 0xde62cb8b0886b7 0xdf642d8c6910c5 0x3b3c42380fb06b5 0x2f1c2f3435b8aca)) (q (w 0xf0e0f78a26873b 0x213a1edc35b108e 0x35121f9c84b19e2 0x31f4129841b0a8e) (w 0x220c48b8fbd0602 0x24cc47c888b0f3e 0x3c4c39187210e4e 0x40c16181ad2096))))) (q (q (q (q (w 0x305c54042538bea 0x7d412988450912 0x33c442b884f10d6 0x216c711886f11be) (w 0x102411d85ab10c2 0x94e1ed835b087a 0xd3459688cd194d 0x163c27f868f1e9a)) (q (w 0x24cc4458afa87f3 0x47c70787230e42 0xf6c081884f07f2 0x21a41e788df19e2) (w 0x94c4308a2710b6 0x94e1ad823b0b56 0x676280819d1a01 0x1aa430790210755))) (q (q (w 0xac43628f891e4e 0x8ec129819d0c12 0x1aa4245890886b7 0x246c451868d0d1e) (w 0x218c1588fa30c12 0x103a1d5ccf104a6 0x36482543db8b12 0xd6c1d540d98666)) (q (w 0x211c1f9886886b7 0x218c568823b10b6 0x237a0cec253033a 0x374c59143ab8b56) (w 0x8ec24f892f0d52 0x164c1d582b10b8a 0x94c2078cf902fe 0x364366417f86b6)))) (q (q (q (w 0x5fc249842b108a 0x216c15888610b8a 0x94c11d83ab0b26 0x218206cc847033a) (w 0x364424417f833a 0x70c6c640d982fe 0x5fe12980d90562 0x35420cec3c301b1)) (q (w 0x328c4978b27021a 0x291c681849f1fde 0x2cb40ce850f0b92 0x70c158817f068a) (w 0x8ec129835b01b2 0x115455540d99756 0x2aec45e816e82ff 0x1924321862e833b))) (q (q (w 0x243a11dcd4f06de 0x4fc270885b1272 0x20403a800e84a7 0x102c24f42b1909e) (w 0x3be44274345881a 0xeae34f8e1a86b7 0xf0e09081250ddd 0xfce436854d10c1)) (q (w 0xfe62f68f550bdd 0x31821fdc44f11a9 0xff61d28e050d2e 0x10f60378a71177d) (w 0x219c03289551479 0x1ca43f2816502be 0x117e0ee884e88b3 0x1036204840d0ad5)))))) (q (q (q (q (q (w 0x2752232c8331801 0x12c63141b5836a 0x45409f81710097 0x8f442744818a0a) (w 0x4440f382f6847b 0x21942848cb68907 0x3a244c8630222 0x14240e1848d9b66)) (q (w 0x12863b382f0893f 0x218c244849f10c9 0x20e19580828913 0x1d9c47384351219) (w 0x10d634a82f08657 0x4fc43281c31f7d 0x78209fc8630912 0x142c7ff41e18692))) (q (q (w 0x127e0db8e348913 0x12821a5c1b70695 0x3252250c10b05a2 0x120608a85050902) (w 0x13fc322864907ad 0x24478744b18dd6 0x28c44068abc899f 0x77466b8acb036e)) (q (w 0xa4442241dd9a56 0x304056879689ab 0x188431487170782 0x31444c187e90c4e) (w 0xa7c0d8806d0b76 0xe42a78291108a 0x405c42d886b08ee 0x405c4c7813f10c6)))) (q (q (q (w 0x213c250800f0696 0x2184241886f03ba 0x24fa056c8630902 0x3b40f181b11ac2) (w 0xa444ff88cd108a 0xa4c23b8ae30bfa 0xe2c1c2898f10b6 0x1204430854d202a)) (q (w 0x21bc0db886b0d3a 0x6dc4ed40c190da 0x142c691848c8697 0x2b41a580c0891b) (w 0x2b60ee813f10c6 0x42c0b58291012d 0x602060c48d001e 0x2dc0d3819f0b3a))) (q (q (w 0x4ec46680c1001a 0x6dc55e83430692 0x6c423c899a816f 0x155424f807f108a) (w 0xd2e088869d0183 0xd2c42d89390151 0x1d9c43680b70222 0x4fc43180ad0666)) (q (w 0x3612056c86f03ba 0xb3c19840b7826a 0x205c60f86ea826b 0x240548a630d22) (w 0x2a61a483610222 0x2dc27c868f0dcd 0x16941a483610152 0x19142d286e88153))))) (q (q (q (q (w 0xd241b08abd0152 0x1a5c09d84b08153 0x444060869b14c6 0x2c0442240098012) (w 0x1a6c4cd81ab0362 0x11dc00480b70dce 0x2af41998bb910d6 0x142c2aa834906c2)) (q (w 0x16943b3886d0152 0x2b409f80a91272 0x35ec124400990c6 0x13c40f1869906c2) (w 0x31c0b482f7086a 0x2a40f18bb88153 0x2a6063816905ee 0x24fc060c1b109a9))) (q (q (w 0x27ec56f41dd81da 0x2112198c8f91122 0x19b40d8829300e6 0xcc43ef880b0b76) (w 0x16ea039c86b0b56 0x30643584770182 0x1d7431582970cd5 0x263c43580730c02)) (q (w 0x12a437c8521109e 0x203c56f8fbd16de 0x1f7c3f188f91122 0x5a40ee83930182) (w 0x3c01c847701da 0x21ac43084830172 0x21a41d6821080e7 0x11dc0d881911306)))) (q (q (q (w 0x211449c806d0492 0xb3c1b0824919d2 0xbc40f1884f131e 0x1cc17b84351952) (w 0x2e4007886b0a16 0x218449c80a90906 0x4fc05688630902 0x3b145a740738012)) (q (w 0x2b4004807310da 0x239c436407390c6 0x3022054c53d0a9a 0x2d341b08c0503c2) (w 0xcac3388b4f081a 0x5a6240886d11ce 0x64643185a50159 0x5c43ef88f915bd))) (q (q (w 0x94c6e384a30182 0x2e40c8800f09f2 0x16ac0b48483016e 0x120443080a900e6) (w 0x218c056813f0012 0x1ce0db80c68013 0x19a2004c0ad0012 0x4400740a99626)) (q (w 0x216c04d80a11f4e 0x16bc23b8711032e 0x2a4233847513e6 0x2cac09a817702f6) (w 0x1a6c1998d890526 0x15d425289c10d82 0x1cec0db836d0aee 0x3f143df880f0f86)))))))) (q (q (q (q (q (q (q (w 0x8844228941105e 0x242ab88f90fbe 0x3c45e8b508137 0x9bc55e80b90906) (w 0x884422809b1b0e 0x25043ef882f16de 0x15dc2ba855711f2 0x240db836d0af6)) (q (w 0x3c09b89508137 0x21ba054c4830172 0x3b447d8f250136 0x2b600484a50a9a) (w 0x3d2c1d6848f081d 0x7044e2813715d2 0x221c42283610136 0x3c943dc847d10de))) (q (q (w 0x2a40768adf015a 0xc43084a50a9a 0x2e4007807b0012 0x7045b340a98906) (w 0x11f443788451656 0xbdc07680ad1e4a 0x2184054824503c6 0x2112054c0090006)) (q (w 0x2e646681b714f2 0x6c42aa833317ad 0x21bc3b3886d0012 0xc7205cc3490172) (w 0xbc209ac2f7036e 0x394c0b741378d22 0x4fe28981c320c2 0x143c7dc8c55012d)))) (q (q (q (w 0x1c020b4c1c31b6a 0x20b43a9897f101e 0x1a7435e88311056 0xa0c23d8cb910de) (w 0x20d44668b2310d6 0x156442d8845157a 0x218442783490666 0x1d9c436829102d2)) (q (w 0x3c5a09fc13f026a 0x4d409f83430692 0x5a60db8ed4827f 0x5d45488027012d) (w 0xdfc155892f18aa 0xd2455e8361124e 0x4fc28a81350686 0x5a425c800909c2))) (q (q (w 0x191413e86e482d3 0x2af42fb8869124e 0x23f20bdc34906c2 0x31444cd889b088e) (w 0x6c43748575140a 0x2114149828308fa 0x21942aa8291124e 0x9bc267884f02f6)) (q (w 0xccc4358abd06c2 0x1d9c43684a50692 0x2f94493417b8012 0xd0c0b4817b0323) (w 0x6420b4c13f026a 0x24920bdc1350686 0x6462aa86c11e6e 0x314477384471249))))) (q (q (q (q (w 0x1b0401a898f10b6 0x1f7c3f0889112fe 0x155423e81b112ce 0xccc432884510d6) (w 0x9bc09f876710da 0x24bc0bd884f0526 0x1ba42ba83431226 0xd8455e89270506)) (q (w 0x10ea0eec1350692 0x3404b839b07ea 0x22f40b5819f185e 0x1b042fe81e7014e) (w 0x15544b387df1122 0x15b4421819d10be 0x169c20781dd10ba 0x1ba417585750b3e))) (q (q (w 0x24bc14182811522 0x5ec493837f1226 0xccc0b48abd06c2 0x1d9c43683430692) (w 0x2192006c13f026a 0x4d4006813f0172 0x2e60018860801b 0x1f0c0fa829f13d1)) (q (w 0x2b7c429884500da 0x213c2fb832d11ae 0x54c7d28ed514fe 0x129403881c30b56) (w 0x444085800f0012 0x3448c886f001a 0x21bc063886a826b 0x21aa09ac1c3026a)))) (q (q (q (w 0xecc5a1413f906a 0x3124625884f10b6 0x5a62ee84e11452 0x2b7c2c0858317f5) (w 0x16ac429816907f6 0x444085800f0386 0x24642ac84a50c42 0x3408a8a2710da)) (q (w 0x4d409f800909c2 0x6dc62441358632 0x11f453f8844827f 0x4d443281b7015a) (w 0x5a60068919001a 0x5a40bdca2710d9 0x3408a800909c2 0x1c4792886482d3))) (q (q (w 0x5a44378919033b 0x4d4004800d01da 0x21bc0d8901282d3 0x6dc58180c7108a) (w 0x3b4432800f033f 0x21ac006810b0222 0x5a40048071026a 0x320b4c00d1232)) (q (w 0xecc42d41dd9232 0x5a442d41e194aa 0x1ce03980c08423 0x23e43ef81e110de) (w 0x3407685570aaa 0x240b481dd00e2 0x30609a88650422 0x2a203cc079109d)))))) (q (q (q (q (q (w 0x1564056865d17fe 0x155c4a0882f00e2 0x2a600680ed0012 0x3b4054819f10d5) (w 0x340858111001e 0x2a32054c00900e2 0x219446b81c31572 0x54c1ee83cd0152)) (q (w 0x340858111001e 0x263a054c0c110d2 0x2a441a81359546 0x44408a80c110d2) (w 0xf8c2d84169801a 0x249a0cfca550afa 0x21940cf886f185a 0x23e43ef813502d2))) (q (q (w 0x1564054885b14f6 0x45408880ed10d2 0x2403880c1001a 0x1f7c2ac80728153) (w 0x3b442d8a7b11f2 0x1ce004800d00e2 0x3e6c5b783410ffd 0x3eac72489c10d7a)) (q (w 0x1cc437869d0afa 0x1ee445c8559094a 0x250441788f90fbe 0x1c4076885b14f6) (w 0xd1a039c009001a 0x40045fd4135859a 0x3a3c4e080d50b02 0x221c2ac84a516de)))) (q (q (q (w 0x250441787b91172 0x21ac038869d14f6 0x214c076886f106a 0x3c0608869026a) (w 0x216c006810b0222 0x356004807310ca 0x176c70385fd0ccd 0xe3411681c70b9e)) (q (w 0xa7c23d8a1d00da 0x31c53f886b108a 0x1cc43281c301aa 0x1efc3a9879f101e) (w 0x3b442d8a7b0f86 0x21a400681db109e 0x1ce06080090152 0x70c2898ea702e5))) (q (q (w 0xf3403d813503b6 0x42c088800f00e6 0x3040048869001a 0xeac0c2852a8153) (w 0x11b454b8f150d3e 0x26c443882f08ea 0x1ee44a08903015a 0x3b405488650aae)) (q (w 0x3040388559094a 0x1cc1ee8009001a 0x26c355886a8137 0x340858111001e) (w 0x211204dc0c110d2 0x404c0d581b11606 0x1c407687b710ca 0x44400780c110d2))))) (q (q (q (q (w 0x21bc039800d0216 0x3122054c0090136 0x21ac0ce81c30a26 0x1cc04d886f0152) (w 0x4440768009001e 0x454430800d0216 0x20bc3604009801a 0x1ce19f8b20801b)) (q (w 0x103a04dc69d157d 0x4f447140a98da2 0x30611c884e815b 0x17b41d681eb1c4d) (w 0x2fba063c1290bd6 0xf2c25783991c62 0x42e28488a081ab 0x4462aa81af1335))) (q (q (w 0x4562ff85511189 0xd7a09ac153046d 0x1ac425a413d85ae 0x6762d183d082d3) (w 0x41720cfca7d00e1 0x407c03841db88a6 0x786809807083bb 0x4162108c4090a65)) (q (w 0x141c4d342378b42 0x94e2848b0a8473 0x303a0dec1bd06f1 0x29b4038427d86d6) (w 0xa0e22180708503 0x4072155c2cd0615 0x142c68242d7836e 0xc2e2fb8be685d7)))) (q (q (q (w 0x13ea18cc5f91cf9 0x9d4138431d8a0a 0x9d6560807084e3 0x2232195cfdb00e1) (w 0x101418b4331839a 0x28246708136862f 0x129475841378d22 0x1c434e8abf105e)) (q (w 0xabe157884e868f 0x213a0ebc1d7109d 0xa9442741d583aa 0xade15b884e854b) (w 0x213a15cc2b9109d 0x22c42742bb8576 0x23e047884e8117 0x213a048c091109d))) (q (q (w 0x2044274085810a 0x1d603a884e8103 0x213a03ec07d109d 0x80c42742018402) (w 0x816102884e8407 0x213a105c20b109d 0x76442742098412 0x77e0ef884e83b3)) (q (w 0x213a044c089109d 0x81c427422f845e 0x8d611a884e840f 0x852119c233109d) (w 0x86c10b42158436 0x7a610d81e8842f 0x26204bc21b012d 0x16945d940998436))))))) (q (q (q (q (w 0xd2e22f85d68437 0x174c2eb826703d1 0xd7e10485ee84cf 0x8521b0c3670899) (w 0x8241884215850a 0x16441ec8f8a850b 0xdae2808605095e 0x180a1bcc2b90711)) (q (w 0x3bc37983210d46 0x60e07c818b0306 0x10c1d9903d1bb9 0x58400b82e48087) (w 0x1ac429d432181fe 0xf2e103800e86ff 0x17a21e6c20911e9 0x14dc47a88f70d22))) (q (q (w 0x24441f386ec87a3 0xec003872f02f2 0x11bc050400781ae 0x1c5ee823f0b66) (w 0x32644dd841f1032 0x220c386876d1282 0xec09786ef0de6 0x3fe4614872302ca)) (q (w 0x220a003c0d70206 0x1c097819b11c2 0x30a439181650076 0x2412003c0d70206) (w 0x6400982df0d12 0x23b44ba4013802e 0x1c0cc87371206 0x30a439181650026)))) (q (q (q (w 0x2e1c0e840078206 0x1ccc39b888b11da 0xcd43ba88968027 0x18c436f40178676) (w 0x326420f903f17ba 0xae40f582328033 0x1f0c3bd8b871352 0x71c00b88390032)) (q (w 0x1bcc081816500b2 0x5e37c8dc306ae 0x1db445c89410031 0x107c81740198eca) (w 0x5c43589f3103a 0xd5c00c82e50df6 0x40c37986f91b86 0x1d641ab82c30e3e))) (q (q (w 0x1b7a00bc3350676 0x1dec45c89a904f2 0x149c81f87c30f72 0x65c0bc84050806) (w 0x1cb40818013002e 0xcd419d875906ae 0x28405f85b28027 0x16ea00bc70f17ba)) (w 0x1f7c0cb80170832 0x130c3e188f90e76 0x5940098681063e 0x4e396833b0206)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1745097),(2,93702598165064096694992915),(3,21103462054624055964227482721492082711),(4,1253428),(5,314466089934835916350299611140),(6,1927609367239819324),(9,2427691462650050353605258789268804228871982020683066556420),(10,10920940888539839766533),(17,936860885363859508),(23,16980385975),(25,15503646772),(26,14295834777),(31,14295834676),(33,381130707786696944611212244686591058165778),(34,16174981321),(37,7969961830870466764935),(39,1085491220154384529),(43,7305658333200229924999),(46,1787969185918369801),(47,99136086609449551411879943),(52,15237582622516214161430),(56,8322211925),(57,4686035992510107918356),(58,79723788034088),(59,123625283051928445853417476),(60,84121834545192),(62,110510113611816),(64,79723788017704),(65,118209781989428),(66,84121834528808),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,16913178825),(75,7379346223155702169641),(76,7379382251952721133609),(77,1711437685778456629),(78,999903581216817175),(79,140202833723596),(81,71334740884036637108084869),(84,8302016736649616703694),(85,62871669612198455084646532),(86,569517707998593444808213397657),(90,762602196253497328207111815174),(91,118207768879236),(92,1646676),(96,91270472073256),(97,106390084321065885277790281),(99,846844687403910876642362712089),(100,16912228445),(101,14295687220),(106,76472749417889753648931015),(108,16980385847),(112,1062973770631782452),(113,8523382169133892935827),(114,1017926228882333748),(115,100067571884085),(116,14161494171),(117,986406527840714899),(123,983027153281842940166491512838),(132,31060567269319157915278871693369621531871993733173),(133,1148541614467702937),(135,117107988783156),(136,4612235510913610252313),(138,314474553079782138637051363405),(139,117107988668468),(140,684629066775560245),(141,139103389196489),(142,954845044417790005),(151,3173083187703512612868),(154,1139537705156648985),(155,138000387440692),(158,16980074643),(159,118760745934983),(162,122060287959187),(163,118209782268051),(164,12282159236),(168,58491711198744486430295590488705859609),(170,314474553079777631738218061849),(173,13023815680192158056468),(180,120960977658043),(189,14363033724),(191,127008761323727),(193,2574904578716223888892462713371770603087229995998597259270),(195,139104395952302),(200,940940819941210074808142233646),(201,14430150857),(202,111225344864161882050256969),(206,118761685901447),(207,186922815889433),(208,15237582622516415488022),(217,1950127361685225497),(218,8191286718313780134033),(222,123709823770769),(234,95118829191208),(235,95118829854760),(236,11611185192),(237,14967087313),(238,12544222867120810532889),(239,11074052136),(240,4685909891720541372436),(241,11611185204),(243,11074052148),(244,774709854475821097),(247,139103322169497),(251,13023815693936053395461),(254,727939572737552810368399777815),(255,222855504012178968679329153063),(256,100617059360808),(257,96218475716648),(258,127005338427432),(259,100616522227752),(260,127005875298344),(261,127004801294376),(262,38388007008275390376878105),(264,1085494518420775117),(266,860287595594170409),(267,1035923583015108649),(269,1148536116775272598),(272,1585329197751697425),(275,963883583378350223),(279,91820295004200),(280,26296350433634148407255060),(281,792724804889280552),(282,96768164659240),(283,9408879927867479810249),(284,1148541614467653792),(285,9408979020252884426924),(286,96768030212136),(288,1059714759403681237967749455892),(296,7464206541841990534444208680665104),(297,1148541614467686553),(299,309519165997400627436425879556),(300,111225344837124888237309997),(301,102770058924566647511883801),(302,9408970003156884234417),(303,314470925711982435748956061728),(307,1017921276784058409),(310,8338811121961370976389),(312,115465624213968196416708655),(314,391859898973102102),(317,1720444885033271343),(318,140204511731887),(319,127005875380399),(320,67076048461877),(321,38387158345452511361024053),(322,1040435979809374248),(324,9372026980363782439110),(325,8302021209458690121872),(328,1187892),(330,75867696095160893629923471),(332,9372026980363782176934),(336,126457260597391),(338,11879702568),(339,1148557007966126286),(340,7464813136390581461053062255345711),(341,100616858026036),(342,8892267488468502978696),(343,11879686184),(344,80274080735272),(345,855779047694802996),(347,11879456808),(348,16174686248),(349,132503030603816),(351,6896712539471997919559463507009556),(357,93694038664121072536961028),(358,12282388532),(359,12550823988),(360,12013690932),(363,1085494516407263385),(364,9335137998565105180848),(365,5839167541),(373,8523364150336397279385),(374,103914923008052),(375,103366039732276),(376,103366039601204),(377,97867541938228),(378,846774597487591476),(379,103365100077108),(388,8191322751510859112615),(389,13577312601638340780073),(395,7748194943147980981584542627766316),(396,124825391327875845084078121),(398,127008023158937),(400,93097618525725993520513029),(403,1144052860663316669),(404,140204712927284),(405,3210116314929654210585),(406,17114603736),(407,124258908332187),(408,6287762396230307252567783200038930),(417,12685107252),(418,1080984321119551632),(419,572010484829167669),(420,12684992564),(421,124257967702056),(423,110511187443849),(424,1135011022429847605),(429,103366374359080),(430,279805582112943788293202976836),(431,1040455772025577512),(432,1148550411567202487),(433,118759537975432),(437,9408875429215654813830),(439,140200551833772),(440,140202632134828),(441,1040432131183337622),(444,132503903141928),(445,140204712583328),(446,12618536826695666352150),(447,8191345281055680061594),(460,1139528917520589001),(462,7261652348774667575209982240800791),(463,65289853509024612403445893),(464,140204511707308),(469,1711436583985127484),(477,3837386685925652897799),(479,30830929165428868883472390),(481,1751930493294796804),(482,959364588171845684),(483,9371508992730026385433),(485,824250550828695592),(486,1148544910854635560),(488,631419243692949432146205024406),(493,1013432526134952140),(496,126451421356105),(504,7708127775836839348035373819830280),(505,138552692973661),(507,1071965566656651303),(508,77077544414125840653402246),(510,990909029768273972),(511,8523368657784785150085),(515,224306412503116),(518,123160135106767),(526,1711436586065436741),(530,128452353245149422426816524),(531,132504909906084),(537,1139543211104305204),(542,255037713018322819097787834388),(548,15237582624165011775561),(549,63473212974271282773939517164658049068),(551,4685981958111276752969),(555,7969930299079226704006),(556,1062190940680626183650914017300),(559,11073388584),(560,932349587209011350),(562,314470019017617731374547206164),(564,12986944728737727979552),(575,33853944704252141176717328),(578,7637857366808617689224),(580,118210990121096),(581,119861063303365),(590,1387177410411552821),(603,2576175538829759688598220207218732),(608,14093884498193834295375),(614,1040455773166428295),(618,426000),(626,562197980314372827540376470963910386794500),(634,1035947224730230935),(654,96767761178685),(658,841828244438998068338845384724),(666,628941247698974383220416757902),(667,968389931113570457),(668,9372081020809457844379),(671,12987079838376621940768),(672,4612122919274396909628),(674,237710784815644916508730400793),(677,12987016787981436035104),(687,8301971678658546483336),(691,1013430327178879111),(694,138553499295956),(696,623989790068521253647528067232),(697,68625107374388231244060619943562633286),(706,990909029164548244),(709,140202833830078),(714,124830113842981351662739478),(742,26106183779),(756,5172633488774476053746941877870742),(769,8032745365302539670057424236527657),(770,123709488275657),(771,4575283472122610548780),(776,59485062437019034444321240645766553604),(781,10330613578273650843668),(790,14093884496543895789647),(794,38085258954455229361668140),(805,9372026984761090752713),(806,140204712763580),(833,563009332754137141),(837,18135842811238431282331656),(853,140203907670151),(857,3394592769461060812817),(859,59485447827562119218148078881163542566),(863,1080994216388567092),(865,1139534963693428788),(873,1148555360108077246),(877,7748194943147316844747545991684140),(878,945851479941213921694813511790),(880,8389304373),(887,213856219611140),(888,216055242866692),(889,218254266122244),(890,4612100396326377136148),(891,124824616366432827151122451),(892,222652312633348),(893,224851335888900),(895,15385147558008749203476),(897,31133308234815862091358230),(898,37782326446705681499455508),(899,3547445),(900,3062407236757427003399),(904,3350797),(905,127005875339414),(909,213858904293420),(910,216057927548972),(916,3514649),(917,3547417),(922,10367484533577982623764),(924,3514653),(925,3547421),(927,3252517),(928,1000345016090395721732169203716),(929,3252519),(931,1022593785491953435013056020567),(934,13614165527149926465544),(935,3481897),(937,3547433),(938,213861052039244),(939,255041945365640239257001074710),(940,217707194990636),(941,220458121805900),(942,222105241501740),(943,224854020571180),(944,29319919527918515213860884),(947,16980090932),(948,38386973855493776128655380),(951,31131979875570177766735876),(952,2292093043198753985496359578574870),(955,314470019275912664308439752745),(957,3547447),(958,222657145061452),(963,1040435979809554582),(964,3252549),(966,1032478868765046555544121868338),(969,26643054691),(970,3318087),(974,12138466567739165966416),(975,3481929),(976,2292184663154700393794776561139737),(978,129661279064764051601522700),(979,124826092304153396034289690),(980,217709342736460),(981,8191250689517230866567),(982,129661795582611912733114394),(983,139101979844796),(984,314470926228473254314601037868),(985,27112816739),(986,1878068121400131634),(987,8892371098750474723463),(989,12138340443856163864596),(990,14295277620),(992,972878135564640392),(994,14020088513050473570349),(996,12986944728738600427593),(998,3514711),(1000,1896082519909613618),(1002,762589200042650530363560067078),(1004,117107988676660),(1005,1085491218744549509),(1010,3514721),(1011,100615582834820),(1013,1148518522240204950),(1014,119998505593084561550655492),(1016,17114603735),(1019,3449191),(1020,3481959),(1024,15237433991081509568534),(1026,16980041873),(1027,1062973771504853198),(1031,3481969),(1034,1860053722890649650),(1036,3136320334185749331972),(1037,99136086640987943144554504),(1039,911223011752229737491532685329),(1040,436895897662726152),(1041,257520848017045989605989679112),(1043,29319919505397767626555414),(1044,4685981958111478079561),(1050,16175079476),(1056,8892393607403165769904),(1061,3800421132487614603289),(1062,8191250689517230932103),(1066,140200014921751),(1067,16980517024),(1075,1585320400316342304),(1080,12618036868861838114889),(1081,12618036870511105556559),(1082,240188780772654411993527296020),(1084,1720444885033271358),(1085,1540282755446382614),(1086,114860497212371975625351241),(1087,7748194939520539385906407246585900),(1088,28412966809682178847457300),(1089,11363577188362450542617),(1090,1148544913069760719),(1091,3383639),(1092,2109586025132282222282367259844616),(1093,3383607),(1095,571966685123701180777510469657),(1096,3416445),(1097,3121505),(1099,51510160846302822969162764022959882244),(1100,131401304367238),(1102,99136086532888357612363801),(1103,14093884498193834369086),(1105,139105000104156),(1106,139104395944149),(1107,72846082639502610860867720),(1109,13023973324872827199510),(1111,1540282755446104086),(1112,1396149973036736534),(1113,140204713017564),(1114,1531274456680013844),(1115,140202162692249),(1116,3383679),(1117,117108257251477),(1118,10268893316),(1119,9372026980363044241609),(1121,3121521),(1123,1387177408264028185),(1124,119859049816219),(1125,8302007721199997616180),(1126,1564844),(1127,118757524684936),(1128,119307279958088),(1133,140204712886460),(1134,31133234447846165530722324),(1135,1319008),(1137,69521167687169556727668870),(1138,1148502577643700366),(1139,140204712886324),(1140,240188780329932554224498057238),(1141,314473646385412920766806753312),(1143,17114808535),(1144,31435871731111196889497625),(1145,26296424243129542303227924),(1146,140200014823574),(1147,140200014921878),(1148,3416405),(1149,29319919527918515348176916),(1151,127008023060646),(1153,3449173),(1157,38387564205347329960124464),(1160,12986944727088527310875),(1162,1085491219952902297),(1163,11363577185613537116185),(1165,139104395952316),(1166,139104060145843),(1167,3320765255823988736044),(1169,117110606028852),(1171,17114202265),(1172,279803768724151291762180300820),(1173,140202833264782),(1174,104465886789779),(1175,12483698833),(1177,3416373),(1178,257515709381291294091886379016),(1179,562996688168853554),(1180,119307279974472),(1181,8892344072205713907872),(1182,279805582297442755326731616278),(1183,29319845709414273399390228),(1184,3514709),(1185,34156250045217882449068076),(1186,123709488152729),(1187,3383655),(1188,1396163717401862163),(1189,132506654990534),(1190,9335052421375286984858),(1191,7010483406423381401742),(1193,631424986754742959874925396121),(1194,1787959290313760772),(1196,115465033918152339079282710),(1197,85838345315539250143461388),(1198,3121461),(1199,4686035998005518549017),(1200,1391681012522254396),(1201,1711437685778554933),(1204,972888030699503761),(1205,15168315597),(1206,2531625),(1208,1017933926738911410),(1211,33854018585810625662386222),(1212,15839543333),(1213,3449175),(1214,314473646385412919117069566022),(1215,3449161),(1216,257520848090887012944982867976),(1217,257520848017045989606123896840),(1218,1148557008704356559),(1219,3137847),(1220,1724912745834758182),(1221,689131017068421252),(1222,3320765255821304053764),(1224,1135039062660972740),(1226,631421964071222995438324154518),(1227,1544803399852851260),(1228,63140865403075486146672815893079564334),(1229,37783433305410893599178784),(1230,1387141674270367780),(1232,279805582297442758076450619465),(1233,2793801),(1234,8523413693230765957263),(1236,1396149973036736550),(1237,11946795060),(1238,1148542164491976882),(1239,9408857406568660320428),(1240,12282380438),(1241,140204713058492),(1242,1139534415213011077),(1243,3320765255824928448516),(1244,100616992293014),(1245,1531277205324841013),(1246,37782916796576829731733536),(1247,1148550411231920273),(1248,37783433354950489835978772),(1249,1148557009375387700),(1251,12987016787981905764384),(1252,140203907670199),(1253,12544200349122673680409),(1254,37783433305411993916112928),(1255,29319919527919614054105110),(1257,3514697),(1259,1540300897656692758),(1261,16174776480),(1262,68310359903299754909147156),(1263,15938549880221713530900),(1265,4132561614353581309996),(1266,103365905481791),(1267,103366375276596),(1268,15975348768584749072392),(1269,1540282755446136851),(1270,945843015431082545411668156465),(1271,99136086609449551411879944),(1272,99136086609449551411879961),(1273,1837530776884428881),(1274,138552692613170),(1275,1261030437799796741),(1276,314473646274736963220564008998),(1278,99135717629532080812924953),(1280,1711436584052219964),(1281,279807698323500492044639010848),(1283,4611924736697107095560),(1285,11363577184513824161817),(1286,2695449),(1287,1139548159443697837),(1289,29319845686869884097691656),(1290,139103388934308),(1292,959370085729984564),(1295,257506036793989633953746829320),(1296,1585335794821480473),(1297,257522661221262924919569956886),(1298,27808430166941764950343700),(1299,16980295892),(1301,10330424401798990340103),(1303,283758665985802284),(1305,279803768797938268057018507284),(1306,30830781591473526803578884),(1307,140204713058535),(1308,11437445226701668032534),(1309,108210298305266000844955695),(1311,124259109470341),(1312,15237402456538739040278),(1313,123709353959577),(1314,229256563695669),(1315,990910679572750469),(1318,37782252628212985899687982),(1319,1126024165952250003),(1320,15790975927630359339028),(1321,12618144960200965808201),(1324,4868332964281059952614886513688712),(1325,972865490711134229),(1327,113260906021007),(1330,124258572861613),(1331,68010194893611054185111712),(1332,972895731307413637),(1333,15385147558008749203492),(1335,132507124736176),(1337,279796513545776008663348224020),(1338,89464679944432381115809817),(1339,124825649627337670324174870),(1340,104464343244852),(1345,99136086640974748803276808),(1346,38387564205347329960124424),(1347,84628017435285879810891796),(1348,14093884496544566927454),(1349,1531292598487629844),(1351,77077544414117043620905126),(1354,8523409190731657134287),(1356,118209782145156),(1357,10330856742414945779720),(1358,3468402264857574031380),(1359,4686035991410395021337),(1360,17114808545),(1363,2109568691251538281200733216997384),(1366,117108257235078),(1367,124825428261900238379884582),(1368,1139531666500952160),(1369,1130507972356915350),(1370,968384433085481113),(1371,15101321420),(1374,12685000756),(1377,1013428677844246688),(1378,8892344072205848141984),(1379,7748727289405614060789395989651518),(1380,972865490711134341),(1382,314470925933311842184455307286),(1383,124830114288837714772418585),(1384,1139537709519003701),(1386,762655692217170987323339644953),(1387,140200014921894),(1388,1013431976379195542),(1389,124257968619629),(1392,127008760733831),(1394,124255820914821),(1395,124807187562548),(1397,11363433067675876794373),(1398,124805576818740),(1399,252553672137058330939536588806),(1402,314474553079800153584981114928),(1403,124257968726189),(1407,108202919607636519171989542),(1410,1085497267669508272),(1414,8523413694330814668935),(1415,1148541614467260563),(1416,7748766888976957276835357435682910),(1418,3023159),(1422,8892344072204908544136),(1423,6494006103054195196039),(1426,116558434312327),(1429,12483698704),(1430,16980091054),(1431,12101532537847171063878),(1432,138551150108725),(1433,1396149973036507155),(1434,140203236188335),(1435,8117549295912521187534),(1436,7969952822022145908869),(1438,1720444885033402430),(1439,14429905074),(1440,1148550411030290604),(1442,138004548583588),(1443,1139540462862368932),(1444,14428848180),(1445,1585336894333083680),(1446,140202699579596),(1449,67102393472018342376251524),(1450,17114833118),(1451,17114833111),(1452,108202698242201285109932073),(1455,1148557007496265916),(1456,14967038156),(1457,222652782518278),(1458,103374594950229797806350343),(1460,1130524467044843668),(1461,123709488177287),(1462,1711436584052031547),(1463,208915598639163),(1464,14429642884),(1465,1720444884831576111),(1467,89466598545457872397262889),(1470,140204712902839),(1471,886458763716739102561779728391),(1472,10330559509787811454981),(1474,1148550411634475184),(1475,11437553313092724973609),(1476,139100503179316),(1478,9408807865323961450646),(1479,1720444882952609847),(1480,1148550411634589886),(1481,130857387614409),(1482,990910129817288852),(1483,99135754491495030974652441),(1484,99135754568063921825587208),(1485,8892303533760948240520),(1486,10331077423744959062036),(1487,131406270963916),(1490,257506036793989630105254789128),(1492,1720444884026351671),(1494,1148548762098712766),(1496,7969961829224622252167),(1498,1531292598890307652),(1499,972895730703843460),(1500,140203907596460),(1501,257515709381282286892631638024),(1503,89464311009554755215458329),(1504,132503903371409),(1505,9335137995815655211208),(1506,7261652348774667755357265938145318),(1508,76473450484245343252291760),(1509,8523368657784785150088),(1510,132505782591689),(1511,138553499295951),(1512,139104395690171),(1513,124807321936022),(1514,9335178533707510562868),(1515,38388006895682650913603616),(1516,1013423728363749521),(1517,1824027674583752780),(1518,1783495277937418316),(1519,140202162446514),(1520,257506036793998641153001570312),(1521,12987070831177568526368),(1522,16174760113),(1524,999903580948406414),(1526,29319919473846178935898120),(1527,981902929958609095),(1528,999919528229519510),(1529,4807210881949974788137229211664401),(1531,972895731106570441),(1537,9408965509455546138830),(1538,9408979020254428250318),(1539,108202919607636518232317959),(1540,8523395679932774555780),(1541,2941209),(1542,1720444885033402462),(1544,1148557009375371469),(1545,584376011005927966967048994868),(1546,1531292598487629849),(1548,51509674068472335329081600336944316420),(1550,1148538315999994054),(1551,1076486768202145926),(1552,12987016787982040137801),(1553,1013428677307343008),(1556,15384998935372755279892),(1558,140203907670193),(1560,1035941177416278153),(1561,132504910110896),(1562,1540298698834763798),(1564,8191322753160596349081),(1565,4612122919273994035232),(1567,1211530428679929937),(1568,7969961814377993674887),(1569,8191210156572640805006),(1570,124255820685381),(1571,69521204589670402100478086),(1574,13208377720165357969481),(1575,104465417052305),(1576,279807698175895011507852148768),(1579,309514329740872988338164072470),(1580,8302007728900404772999),(1581,132506654711860),(1582,15839584420),(1583,15839584452),(1584,117109934825524),(1587,15827815375332706983968),(1590,8523368657784918974599),(1591,1842020078028251140),(1592,6936816844380297962602180143947780),(1593,140204712583341),(1594,120960709206217),(1595,1148539963052540076),(1597,314470925933311835585707712529),(1599,15200585535083281694728),(1602,37783101264009320020279328),(1603,1481734860644581396),(1605,12617964804669589348377),(1607,1387141674270367764),(1608,990910679573217413),(1609,1585335794821365785),(1611,10330568524685056933913),(1612,1531277205324726297),(1613,1148550411030347951),(1614,1148539962515521686),(1616,14315015698960621871108),(1617,117112150016204),(1621,1148550411634614491),(1622,1148544913673674942),(1623,68010194893606654997430422),(1624,7674566190327542120583),(1625,1387155418501275701),(1627,118761685459092),(1628,140203706294462),(1629,17114734799),(1630,17114833069),(1631,1787953244006555652),(1632,124826276857169123925016614),(1633,972895731106570390),(1634,1013428675696337044),(1635,1855516035382657044),(1637,972894631594926228),(1639,1013428677710028948),(1641,1040453574143393927),(1642,119859250946183),(1644,140204712779959),(1645,1261048029516054545),(1647,103365905580185),(1649,986407079945396372),(1650,1148550411030487230),(1651,1130525566757953671),(1653,1013428127148482695),(1654,945897415875457571913424764975),(1655,140202833838288),(1657,138554573168781),(1659,15503753380),(1661,29319845686869884097708052),(1662,140201759989950),(1665,1139529467276435661),(1667,1013431976446263449),(1668,1135039063399170237),(1669,77077507516136843392909465),(1670,1040449724912705683),(1671,38387453493361538668937248),(1672,1148550410023805104),(1673,132506990534832),(1675,569519521424225367597751271558),(1676,120411020517526),(1677,1148538315999994006),(1683,122060287959223),(1686,126035128822244115048996883),(1687,140204712976604),(1688,30829748465705265861550086),(1690,12987070839973862776864),(1692,6287861431433450082987026082316294),(1693,17114554558),(1694,1144046262788145329),(1696,8191210140627239084179),(1697,517280375533267470266346813816649917022214),(1698,38386715538020300621275180),(1699,9663946777),(1702,123709689569481),(1705,7600914342913118437519),(1706,1017930077441392789),(1707,571993285661066193087746924678),(1708,1261037034399735816),(1709,51509349549918676902354817181729046532),(1710,131957436235919),(1711,279805884528888644087987830792),(1714,1540353673946349590),(1715,999917328870719671),(1716,968389381894627423),(1717,10330613552982870097937),(1718,3579060206902842753046),(1719,4612122914325856165920),(1720,116009483796532),(1721,62568921720526574835605640),(1723,1139534964834541732),(1726,123707810250905),(1728,1085497266327330992),(1729,17114832991),(1731,37783101318059662709833774),(1734,139102986404000),(1735,140204713058493),(1737,1085491220020109513),(1738,140204713033911),(1740,4612122914324513988633),(1741,596755108909067930032277282909),(1742,1139534415213011092),(1743,110510112833552),(1744,905303798645293096),(1745,139103053717710),(1746,255043456596755788029891911700),(1748,108202919607636519910301769),(1749,257515709381291294091886362632),(1750,1540282755445891091),(1752,732948758678933967724783665156),(1755,1148541614467752086),(1756,9664471073),(1757,1148555359436914863),(1759,13577312602188096593959),(1760,1139534415213011140),(1761,222105442885678),(1762,7464233777429770646554098381996108),(1764,1040455223477985427),(1766,38386900045993434027507756),(1767,139104395649177),(1768,123709689569425),(1770,1022438075987951764),(1771,35892401450584303412425547350467223588),(1772,132506990280785),(1773,119311306506264),(1776,111225344864155832655675433),(1778,1387141674538803220),(1779,1022632168259496368033604354070),(1780,115154243070420634778779670),(1782,139104395854000),(1783,9335115473968623616188),(1784,1022608294668062850242652594198),(1786,549710667369995835210221011076),(1787,1783478785128718412),(1789,9408965508355497320620),(1790,8744770122914773704864),(1792,27203967239142594794635270),(1793,8302025744948517314766),(1795,446499651663900788226638423720145010892808),(1796,11437373172956055117849),(1797,1013430327178862752),(1798,11437445230550093045801),(1799,84627943648308485461057558),(1802,2231322579062905063612209149960214),(1803,1589839394113216572),(1804,1013427024415490181),(1806,11400556238304780255240),(1807,1085491220020134033),(1809,17114833103),(1812,1824004580007124998),(1814,140204712911061),(1815,7969952794534355320979),(1817,18135916674775919785852948),(1820,1711436585126027349),(1821,968378385771577497),(1822,106692389562949135944310825),(1823,89464347903039054343864345),(1824,18135842874288826065534996),(1825,15237474523479968129046),(1826,93096623248316213114609684),(1827,12987079838376689066064),(1828,106390158108042179981795401),(1829,84931097580054907558871062),(1830,3579060196456274501657),(1831,279803768724151286813908172808),(1832,4612100396326377136153),(1834,8227819876156455968841),(1835,232759023736076107084845989908),(1837,99139259480959275338375193),(1838,59485062437019034444343754795411193860),(1839,10330559500991047294984),(1840,1012754948353597334298070089753),(1841,99135754491495030840434713),(1842,17531453724441157293981700),(1844,1711436585125765173),(1845,959350843269759108),(1846,116011228913830),(1847,14093884498193834369118),(1848,12282364064),(1850,12101532538946816909380),(1851,123709488275639),(1853,109960826658825),(1855,1787976884513071108),(1857,954875284611965065),(1858,999917328065257622),(1859,8191322758105713942663),(1860,83572884037685),(1861,10330568516986596392967),(1863,115465033918169381509677135),(1865,6004321182859828938078344638955526),(1867,89464680084040120937947153),(1868,1387137825308483604),(1869,104466222415921),(1870,9335137998563561824445),(1871,15052948535947314143303),(1872,140202833731759),(1873,1819484489450373164),(1874,72846599242925462586622112),(1876,123709890928846),(1877,12819292332),(1878,103365637046321),(1879,123324527485173324740878398),(1881,140202833830071),(1882,7464659628803211030386869069488136),(1883,1148550411634524360),(1884,8302025743299115630788),(1885,1783487578738401321),(1886,1783494178157273166),(1889,9408965491310919418006),(1891,140203907670182),(1892,140204511576247),(1893,99135754523020228232028167),(1894,108202919607636518030991401),(1896,1319616817119240233),(1897,237713202851774116047855476780),(1899,4612235516961259929625),(1900,628946386224120657592515239989),(1901,1139515171141959840),(1902,1148555909729673388),(1906,140202632208537),(1907,99136086609449551411879953),(1908,91819019935876),(1910,108203546837467422681391177),(1911,1711436584522055740),(1912,314470925933311839435676106760),(1914,684630166488514613),(1915,1148539962314195094),(1917,9408852906269715611783),(1918,123708950913159),(1920,1040435979809603719),(1922,1148549861811642583),(1923,1878069770600226836),(1924,123622995624112820179902484),(1925,99135754514013029111234565),(1926,31133049917338539434254358),(1928,4612122914325856165905),(1932,2576145821316349615496293224161321),(1933,1842018978516606982),(1934,14093884496544566591535),(1935,111225787599515054718165033),(1937,1062973770028130437),(1940,76775681939148449984676014),(1941,1540298698364862486),(1943,10201243669),(1944,812122821762973230237036380165),(1945,132504910110884),(1946,1085494518957334694),(1948,140202833862860),(1949,812186592599899358982828531782),(1950,1842001386330562566),(1952,17114587340),(1953,1008928926910283980),(1954,15827698275141298602004),(1957,9408771827179080302737),(1960,1022571721747150195295640870967),(1961,65289853292825438789353604),(1963,1148547662855503996),(1965,68725181440053),(1966,8781690634858846077128),(1968,1035927981732978822),(1969,1396207697397170198),(1970,314473646385417427662821318694),(1971,37782363340203724858834988),(1972,16911933493),(1973,1062973771168653364),(1974,37782510923167361879416857),(1975,51510140635695555169281798245932277782),(1976,12987016787981905371153),(1978,1261037035473543185),(1979,1076464776828543126),(1982,1080995317645164711),(1983,1080995317645107374),(1984,140204713132273),(1985,139104395796668),(1986,1391626030229389320),(1987,12617965721),(1988,16980517041),(1989,1013431976379195590),(1990,140204712976573),(1991,314473646385417427662821318697),(1992,999917324843245639),(1994,10330559516384881221654),(1995,4686035998008270037024),(2004,1878069771338743868),(2006,12987070831176427577376),(2007,132506655056079),(2008,3579082725447514095624),(2009,11363464594522804396052),(2011,1017930623573082164),(2013,940937797626638517488289628182),(2014,102762089251001896586608646),(2016,1387177408263913497),(2018,1711436585461579821),(2019,812186592599899355134134648836),(2020,122609976647877),(2022,1085480223628460205),(2024,3579051196404717658137),(2025,38386973855493776128262164),(2026,12544348973407935283220),(2027,520000640667206122528221163232086347407368),(2028,1035927981531652233),(2030,45640528773177699329056788),(2034,886432171481282662989499785299),(2035,314466089934844941143284047916),(2036,69822476692270190467137681),(2037,6653437518339196800118881595760708),(2038,12987079838376689000521),(2040,106692389562949686304423974),(2042,7674638256168252833927),(2043,8302034751047588905101),(2044,1589824000480477237),(2045,8117526774611486359576),(2046,1144046262788145343),(2047,118761685459080),(2049,12987070839973862776857),(2051,99135754491495030840303621),(2052,63473212966840921754102784602860347436),(2053,7708226811039982178460666365280301),(2055,28413151353713248545480726),(2056,1035932929870848134),(2060,132504910110893),(2061,104465886683271),(2066,968389382498730134),(2067,1040449725517127830),(2068,4686035998008270037009),(2069,3579060210200169848857),(2070,7969952794534355320966),(2071,8032148673971773452304461754515488),(2072,123709555400909),(2073,2576175538829833561151154302672940),(2074,34155733486817281222803473),(2075,4612235516959246426137),(2076,4611924736697107136520),(2080,140203907539116),(2083,17114554551),(2084,4612068857383210876940),(2085,1261048031395127313),(2086,6287861432944607357505312550699014),(2087,3210012724991399206937),(2091,1564798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2612791 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc445889705c9 0x1cf400987230e42 0x49416189550786 0xcec19a81030242) (w 0x13f2009c1af000e 0xf6a00bc13b1272 0x82456b40198b1e 0x182c1d185da8077)) (q (w 0x5e62578eb8817f 0x211a0e8c2b90cf9 0x175c22f850f01f6 0x21ac2fd83a30b9e) (w 0x143442d840b0422 0x39ec15b80d0847f 0x57c0b081ab00b2 0x4a4172876d0e52))) (q (q (w 0x14c3c342798586 0xb7e1af8eab07aa 0xb7c429823f04f1 0x158c0bc88630812) (w 0x33cc4b5850f108e 0x175c22f81c70c32 0x102c108886b0bf6 0x174c30a850d10b6)) (q (w 0x74211fc3a30b9e 0x21ac18fc4910c16 0x8fc43483e10bf2 0xe8211fc50d10b6) (w 0x3bb46d4886f0c3e 0xe840d987fc8743 0x211c43186c510da 0x2a0a0d9c5cb0d1a)))) (q (q (q (w 0x6ca1ecc8451cf6 0x102440385db03b2 0x21a4287823f0816 0x216c2b183a302f2) (w 0x10b40e8886b0a1a 0x11ec42241b38872 0x214c1b28bd287b7 0x6b423d8aa70252)) (q (w 0x29477a88451cf6 0xac076885b108e 0xf661ec885a87c7 0x15d47378cef10dd) (w 0x20ec1ec81c50b8a 0x1fec3fc886d13a6 0x37541f183a1168e 0x71c2ec8b450b96))) (q (q (w 0x10b40e8886b0366 0x143c423823f0872 0x5e443188690766 0x143442d85630746) (w 0x21bc72a81a28367 0x37406d8cef119a 0x21ac25984dd01b7 0x1d43058619001e)) (q (w 0x124c068843b0102 0x5e443181c5056e 0x143442d85630746 0x294c138899883a3) (w 0x21bc34e8c7b150a 0x10ac30a886d19de 0x214a1f1c4110bfa 0x4a40f583e78622))))) (q (q (q (q (w 0x188477885e7023e 0x29da1fac8690766 0x32e477b861f023e 0x10ec2de83f510de) (w 0x16ac46f88cd07c6 0x221c23d88690766 0x21ba1fdc8b9128e 0x16f42e58c031dda)) (q (w 0x76421d85d9168a 0x22444a383fb0c32 0x19541ec879b0f32 0x216c43483b30812) (w 0x157a1fdce7b108a 0x29c00780b100ea 0x318455e810f054a 0x1a545738aed1356))) (q (q (w 0x10ec0d9845f0bb2 0xe820d9c3a30ac6 0x2d1434a85cb1356 0x1e6422f89470bb2) (w 0x374421683d907f6 0x211c11f840b0366 0x218c43483b30a1e 0x216c2b183a302f2)) (q (w 0x6ce18f886b0a1a 0x233467783f510dd 0xf6423d8799128e 0x21a41d988451cf6) (w 0x33cc30c81d110b6 0x21ac0d9842b0c2a 0x218c11f850d063e 0x211c2b183a302f2)))) (q (q (q (w 0x29e20d9c8690a1e 0x36c00741d1838a 0x375474481c510b6 0x36e0bc886304ce) (w 0x9601380250b09 0xcfc33288c30d75 0xa4c43786210d3a 0x36c01280d119de)) (q (w 0xbc43681c503a2 0x211c42588531d56 0x21a4286885b0a1e 0xaaa012c17910c6) (w 0x22e453a81eb07c6 0x1d4c4488887128e 0xa7c3d1879b0f32 0x21ac012884507b2))) (q (q (w 0x182c2158cf30c32 0x1bc1d9823f0bfa 0x6cc4258853005e 0x143442d850f108e) (w 0xe8c0bc886310d2 0x71c74b40258ac6 0xf643d185db0ea6 0xb405340db908a)) (q (w 0x375401580a684cf 0x1782015c2670bb2 0x187c2e5904b1816 0x9a433c85d913ce) (w 0x10ec01582b504ca 0x211406d886b0922 0x212c42983b3047e 0x216c28788470366)))))) (q (q (q (q (q (w 0x5e443188690a1a 0xae01285630746 0x3aac2ed81e903a1 0x124c051843b014a) (w 0x212c42980250056 0xe8c0bc88630366 0x216c28788470ac6 0x652012c8690a1a)) (q (w 0x524188402b8c46 0xc0c49789e48147 0x287a052c2c1059e 0x29417781c71d5a) (w 0x4a40b187211116 0x2ea46e640a5838a 0x17cc547861f10de 0x128c27684eb075a))) (q (q (w 0x8a426e829b03d6 0x221c0e382ed143e 0x1c9c3a787211172 0x26206dc12902c6) (w 0x34406680b107fa 0x9bc06d85d919e6 0x2941a18abd125e 0x3642e780e50822)) (q (w 0x207c4228493038a 0x102c108886b101e 0x1c9c3cf823f0e9e 0xcc429812902c6) (w 0xe8c0bc8863004a 0x143442d806f0ac6 0x1b9a052c50f108e 0x40e2058c6e91dba)))) (q (q (q (w 0x218c066c2c30252 0x1ba206dc84700de 0x15d430c8ec91dba 0xcfc0e38e570bb2) (w 0x173c1d18fc101f6 0x58c391893306ce 0x21b406d885300de 0x944318847026a)) (q (w 0x143c286885b014a 0x6562b183a302f2 0x2a844958dd10529 0xd9c0ca811f19de) (w 0x36c429840b0812 0x218c423813510da 0x143c286885b014a 0x942b183a302f2))) (q (q (w 0x7ac74d8a72832b 0xc9c5b48ab301da 0x3ec53941b386ca 0x3c8a0e8c3151d76) (w 0x1bcc0e882490c32 0x84c107800f0022 0x84443583a303d6 0x7462e78a4f0816)) (q (w 0x1c8c133c933118d 0x1a5c26e80ed02ca 0x6cc0e883130582 0x49c09188df06ca) (w 0x214c03785ab023e 0x21b4286885b01b6 0x143c42380a5026a 0x158c1d1817910c6))))) (q (q (q (q (w 0x102c012821110d6 0x31c42718fc681b7 0x24cc0378aeb0f1a 0x6ce3d48789110e) (w 0x3c74139827717c1 0x1df40d982c50eba 0x22e43cf87c513ae 0x1c843938891110e)) (q (w 0x2a1406d81630e46 0x10440ca886f0d3a 0x21ac2ee823f0972 0x216c037840b0422) (w 0x211c09a886d0a1a 0xe8c0bc88630a1e 0x29605280250ac6 0xb7c42980fb04f1))) (q (q (w 0x18546798619038e 0x201c4b5834b0bae 0x218c2868409014a 0x211c2b183a302f2) (w 0x173c20582110a1e 0xe5c44440a5804a 0x1bec2f7878f075a 0x12cc00780390416)) (q (w 0x3fc07884dd0946 0x9e425c80ed02b2 0x214a06dc85b10c6 0x71c0ef80db05be) (w 0x175c30a8cf30c32 0x1024403896b0696 0x102c10883a30822 0xa4c4f440db8b9e)))) (q (q (q (w 0xc4c068883103d6 0xcfc06f80990d76 0x21bc34e81191d12 0x216c0378cef0292) (w 0x6ac287850d108e 0x1a5c780800e8133 0x3465b484dd149e 0x3aac06880991a8d)) (q (w 0x173c21d85fd0c32 0x143411f80a501b6 0x143c423813510da 0x158c1d1817910c6) (w 0x9940f44099804a 0x173c04c84390bb2 0x211c01280a501b6 0x5e4286823f0a1e))) (q (q (w 0x176204cc5630746 0x1f52016c439005a 0x203c7458e9919da 0x20b439587071172) (w 0x1a7435d8831104a 0x3ec19f8cef10de 0x264016843b0bfa 0x102c108886b0b9e)) (q (w 0x143411f80a501b6 0x143c423813510da 0x158c1d1817910c6 0x37446a3402d804a) (w 0x294205802d0133 0x214a016c50f108e 0x4d4436802d019a 0x29406d806f10c6))))))) (q (q (q (q (q (q (w 0xe8c0bc823f004a 0x211c286885b0ac6 0x72c03b402d8a1e 0x7b448f84070aea) (w 0xc5454289d7034e 0x21bc0238a751c7e 0x32c446682931656 0x21147fa80af19de)) (q (w 0xe40d688870e9e 0x2a1c00787210e4e 0x1bc0d580ed021e 0x137203bc8470252) (w 0x45c03b40cd9ae2 0x6b4658884480ef 0x79c0078ae10356 0x1dc26e80cd0966))) (q (q (w 0x218c208861519e6 0x102c108886b10b6 0x143c42380a501b6 0x173c072850d047e) (w 0x94016803310a6 0x1de2b183a302f2 0x11c2f98d3d0abd 0xeb42ba81a700a2)) (q (w 0x2bc0948c8b09d6 0x2a1c0c6818280a3 0x1f2c4bd872b101e 0xe402887cf0f8e) (w 0x6ac25184b3001e 0xa4c3a78e3e80a3 0xbb454383810e4e 0x2a1402884dd01da)))) (q (q (q (w 0x29c67788cd10de 0x84443588630812 0x36c03781ab0816 0x143442d823f014a) (w 0x214c072850f108e 0xb407081790066 0x17640e385630876 0xe8c01285cf00ee)) (q (w 0x102c42380a50132 0x15246c3402d8a1e 0x1de0428e1880a3 0x3a04cc1331c5d) (w 0x2b1a052c7c12036 0xc4418783530d2a 0x221c1048df1023e 0x1e47ff40a79172))) (q (q (w 0x81c0a78310819b 0x1154586845681a3 0xf245c985cf0c96 0x343428586cf01b7) (w 0xf4020816081c3 0xc341ba8216807b 0x3c68682d5028e 0x5c4043809100f6)) (q (w 0x3bbc5ac407b8282 0x1d9438389471062 0x4d615d823c8233 0x5262e781df147d) (w 0xef20a7cc911de9 0x233a0b8c125088a 0x7ac5e2417980f2 0x22e458886dd0aea))))) (q (q (q (q (w 0x3ffa0c1c621128e 0x6d404b41959882 0xa840d340979672 0x2e6a0e5c4fd0367) (w 0x11c02541d18736 0x8f47b080c08097 0xc441008248847f 0x9963f5836f05a6)) (q (w 0x23dc47a82d50795 0x9e6045816a84e7 0x3792149c2d511ed 0x11142754295866e) (w 0x18d433142bb89da 0xae449342c59e3e 0x4ce099829285db 0xba2040c0810269))) (q (q (w 0x1a9c7c041359f0a 0xc3e22888408527 0xd2455e82010555 0xc9e1b380d08557) (w 0x12412481d50479 0xdb45c841d58406 0x1b9431b82168687 0x50447b869104fa)) (q (w 0x2f0a13ec3671c76 0x182416c891b1f06 0x12c11942d99f12 0x1b245ea820309a2) (w 0x45c34882cf001e 0x1d9c50c82f705de 0x114c27f404b8572 0xdbe1028f348693)))) (q (q (q (w 0xa9a1d0c7670d8d 0x388c5aa8da30b36 0x164477d8d16854f 0x1f6c675800e877b) (w 0x140444243cb961e 0x1914157824887c7 0x1b9c37483870d5e 0x42c129809e87eb)) (q (w 0x7941d38b44813f 0x4dc37141e58c32 0x3bec22d87d91d42 0x12bc2808f8b077a) (w 0x70c1c541378b22 0x32b42c5840e8717 0x42c685840e874f 0x121c207410b84a6))) (q (q (w 0x32ac15c8b8514de 0x143c68342538c6e 0x19e45988652877b 0x157420743fb870e) (w 0xef449d85c3090e 0x103a1dec50f0386 0xff65618e0b158a 0xff2201c501037e)) (q (w 0x2bac63843fd8a02 0x101643886890956 0x1752155c2ab06b5 0x3a20cc61703b2) (w 0x9e2042c079010a 0x93c12c427981da 0x339c60f84f6849f 0x96637386e90d1e)))))) (q (q (q (q (q (w 0x1b0220fc1eb15fd 0x3af41d587a90bfe 0x3f1420e8942885b 0x1a042538fe516de) (w 0x3f460a85590992 0x22445008fd4883b 0x232a21ac54d11f2 0x24424444398a26)) (q (w 0x3c14326840e8887 0x23c11e444d9c46 0x3f342074451856e 0x34441b690411a76) (w 0x70c4538b1c88a7 0xd7a22ac0910a26 0x26ba1afc03b0d2a 0x2cd4736869518e6))) (q (q (w 0x115e1b382090076 0xc441af805307f1 0xec34a820906ce 0x92416782f28077) (w 0x316c22f836f1aaa 0x1afc17b40538b9e 0x17542eb8d550862 0x15a1afc5cf08be)) (q (w 0xf4c10580750296 0x249c12e83f480af 0x1d62cc836d1542 0x90c1ba8f771bf5) (w 0x1bac7bf830884bb 0xc2612e8311061a 0xdd66ca8f7d11e9 0x85a02fc3b700bd)))) (q (q (q (w 0xd9c1e843d3850e 0x1a5c2f443d18282 0x2f7c0a6869111ea 0x46e2e7811a87eb) (w 0x23e45da8c451c71 0xdb4058445b9122 0x11b616789708163 0x1ada237c46b1e3d)) (q (w 0xf44184448183ea 0x50447b869106ce 0x55c39e8db08613 0x29200ac0150786) (w 0x15dc2a040a59592 0x36fc69881ff066e 0x55e1da83b308ee 0x1c6c2e68d2d0ddd))) (q (q (w 0xa5c0e683970f16 0x1bc0ab8a750452 0xed41d984771e3e 0x39a475a82c482af) (w 0x2e641d981570bfe 0x11dc03789f11cc6 0x1341e941579122 0x69c4a98ab3009b)) (q (w 0xd9c62741ff8272 0x3b1c3558214858b 0xf0e19b8b6c842b 0xf460378b990809) (w 0xd9c13e85371761 0xa843d583d684fb 0x2240ef823c87a7 0x120e02e83ec880b))))) (q (q (q (q (w 0x13d41eb8cd50351 0x388c60243d78542 0x12360898a688913 0x2ee412283d71acd) (w 0x2e4412c8ec90d5a 0x9661b386e90c7a 0x15412e83f5042d 0x359c5ef88f50d22)) (q (w 0x3a1a02ac377029a 0x122c5ca425d8296 0x2a64496800e87af 0x3461b280d087eb) (w 0x19aa247c1b710ad 0x127e1a986d51d36 0xe04250c2011659 0x3782258c3651c76))) (q (q (w 0x97a259c629052e 0x97e68787b10afe 0x103a25ac6910d95 0x19d4346864112d6) (w 0x84420744cf8cfa 0x3464661848a8423 0x2d8406a8bb689b7 0x35628183991922)) (q (w 0xf841ccc00310b5 0x434636800e89bf 0x169402a44e3895e 0x13c67d7821080ab) (w 0x96e2e7860904b5 0x214a27ac54f10c1 0x2b9411944fb9cee 0xa64007827f03be)))) (q (q (q (w 0x9fe10485cf099a 0x133a0a7c14f09b1 0x1dda266c8a30c12 0x3eca267c62106a6) (w 0x1ac1284505867a 0xd2474e451187de 0xea42458a99061e 0x3e244518e450d52)) (q (w 0x12bc29e891b0c12 0x28cc1d68d688693 0x1e7c1a4886b13e2 0x59439187271266) (w 0x12bc001885b00de 0x211c43281af01f6 0x2dc418784fe8693 0x1aa41d4848b1f92))) (q (q (w 0x18247c488a31c8a 0x8743454521895e 0x35146e1866d0602 0x28cc2228bdb0c0e) (w 0x21ac2fd847713e2 0x203c74c8b870a42 0x1c9c499888b0f3e 0x1bc0b287230e42)) (q (w 0xb0c35a800310b6 0x154c2a180fb035e 0x219429e834910a6 0x8240a34349908e) (w 0x1aa4266414784fe 0x61e0c382b91146 0x22c213fc021072d 0x188436a89a903fa)))))))) (q (q (q (q (q (q (q (w 0x15fc5ed8dc50e8a 0x7f43148dc483fb 0x189c12841fd8afe 0x255481787a906ae) (w 0x194035872b02be 0x16e45f68b8f0fd2 0xfaa035c47703fa 0x370c3cf82e904fe)) (q (w 0x9240b2826f0e4e 0xeb4069813d00ba 0x334c27f8789001e 0x12e42ba8bdb17ba) (w 0x34e07d81af095e 0x3c059813d0491 0xadc02b8d7314b2 0x2fb402c8e7b0376))) (q (q (w 0x2dc420c88cd01a6 0x1ac26f81490b9e 0x1de4409883d0eda 0x3ec0d786b508b2) (w 0xc42d886b08ee 0x2cb4507406b90ca 0x1a4416982010492 0xd940a68b3f0622)) (q (w 0x34c035885281a7 0x61c43285430aa6 0x12bc06a406b8a7a 0x211c1a4806a81ab) (w 0x7f6153886e80d7 0x34c429406b80d6 0x219403584f481a7 0xa9e4268d6680d7)))) (q (q (q (w 0xc9e193836707e9 0x1ae432806b0191 0xbe06c802f10a5 0x13f46fa88df14cd) (w 0x324426c814f1d12 0x181425785ab0a7a 0x21b42ac88610a02 0x380a1a4c06b005e)) (q (w 0x14f41cbc5890b1e 0xbc436855910c2 0x401a035c06b0692 0x1e7c70343498726) (w 0x156443043eb8e9e 0x32440668e6a899b 0x21842578ddb1ff6 0x1ac2a7815309c2))) (q (q (w 0xf4a27ac8650a7a 0x3f245db886f099e 0x21a45ab81b7033a 0x654429886b09be) (w 0xd427081531bb6 0x434271800f0746 0x376c7fd8c9109ae 0x14f42708861095e)) (q (w 0x153c436806b02a6 0x330a1e9c86509ea 0x324426b848b016e 0x1aa42a788611bb6) (w 0x14f427088a30d1e 0x1ac43683d302a6 0x2de432855510ca 0x142429e83970b85))))) (q (q (q (q (w 0x21b42ac88610386 0x1ae05b806b03de 0x184281801310c1 0x1cac6ac815f1cf6) (w 0x6ec4228f710fd2 0x3ec0d7806b09c2 0x135c0a784da80c3 0x57a05bc861095e)) (q (w 0x1fa40fb872b0026 0x6ec4228f710027 0x1ac2708061016e 0x211c07d81af10d6) (w 0x7de697886e80c3 0x35cc12480b314b1 0x106400788cd027a 0x15c15b85cf0292))) (q (q (w 0x57c4228059023e 0x1fa4395904b02ca 0x2dc281885b138e 0x3ec0d7806b10c2) (w 0x211c0fb806110d6 0x13cc197405790ca 0x233412481a7034a 0xa245b0820508c6)) (q (w 0x46c47f8b930832 0x2de28d83c90b9e 0x4e07d81af0025 0x216c233808f1795) (w 0x3dc44e385bb108a 0x15c25c80b70026 0x13840fb86cf00c2 0x21940d7886b00d6)))) (q (q (q (w 0x31d442d4057908e 0x36643ef8861138e 0x15c436833f1e0e 0x21940d7886b00d6) (w 0x51a02bc84701f6 0x15c030c85308ae 0x2de3678146811f 0x216c6cf8b2b0465)) (q (w 0x1c1423b847d038e 0xb4c0a488611ade 0x2dc4378ad7064e 0x824047886d067e) (w 0x21ac035805710a6 0x211c07d8865035e 0x2ea4825825080af 0x20f43fd8a3b0e56))) (q (q (w 0x31443f487791026 0x11dc047c9c708b2 0x1ac31080d510b6 0x137c0fe80fb035e) (w 0x2de434886b10c2 0x356124813d001d 0x86411981d903be 0xadc06780b3015e)) (q (w 0x21146cf84670376 0x271c7b885bb10b6 0x6bc03584e10026 0x2d5c43740cf85f2) (w 0x2dc067c0cf0237 0x2de42380d310d6 0x75c069c0890479 0x13e4124851b055e)))))) (q (q (q (q (q (w 0xfd434b82d30402 0x3441b28b3f0622 0x18842328575029a 0x3ec0d7886b00d6) (w 0x4f6430884710ca 0x2de02b80b710c9 0x31344a182a9123d 0x1a843008947101e)) (q (w 0x1f743f1867f0d3e 0x271c642899b137a 0x31d40a3c85b08ee 0x6bc035886109be) (w 0x7de435833f10d2 0x6640508527187d 0x11d423e82550036 0x412461d87050e76))) (q (q (w 0xcfc0fb89df1ade 0x1ac02b80b710da 0x3ec43281af10d6 0x18840474057908e) (w 0x23e23b80fb035e 0x216a05bc5a10911 0x2dc4378003011e 0x21ac26f886900d6)) (q (w 0x232415081a8811f 0xd9459f85a309fe 0xe7a05bc853029a 0x13dc54c81db0112) (w 0x2dc2818bef1986 0x368c2b4808f10a6 0x46a047c4af0ac2 0x21840678853027a)))) (q (q (q (w 0x21944238869011e 0x4092047c05710d6 0x216c23b8cfb023e 0x2de07d81af00d6) (w 0x12bc05b850317ed 0x2de4358da3079e 0x4c4e388bf10b5 0x21ac03584e10d9e)) (q (w 0x1034030811b035e 0x219404780b710c2 0xe62030c057108e 0x6bc37f87df138e) (w 0x21b4047c33f01f6 0x1ac02b80610ada 0x15e4358865108e 0x18615782a51371))) (q (q (w 0x61c3048d131b45 0x119c6f640b78572 0x1ac00981af0b76 0x19441040cf89c2) (w 0xccc7c140658726 0x2dc0678860827b 0xa4c43740cf8572 0x360473d40cf819e)) (q (w 0x103c0d186130376 0x32ec8208d3b02ee 0x5940cc85a506da 0x1db408f87290e72) (w 0x257c4638e4110de 0x1ac067886d067e 0xb0c07d81af0572 0xc442508382819f))))) (q (q (q (q (w 0xae40a68365030f 0x1d54650819a83ef 0x15fc39d847108f2 0x3e5c418899b0af2) (w 0x94619f89630d3a 0x94443785a504b1 0x92c069806b10b6 0x3c124801103ae)) (q (w 0x1a5c16a82d30402 0x3441b28b3f0622 0x6bc069c2b9029a 0x33c42981f710da) (w 0x15c42380fb10ca 0x33e4b08c8e80af 0x211473d84791425 0x104c40c414d90b6))) (q (q (w 0x130c26485bb0042 0x24cc47c87e9122e 0x8608187230e56 0xc0fbc92910b5) (w 0x211c03581af01f6 0x806435805710ca 0x8447c87090985 0x2f744f98e610e46)) (q (w 0x2d2c2da85bb0afe 0x6bc08180130a96 0x1c3918f948027 0x1e0d781031852) (w 0x15fc3fd8c67136d 0x17dc3b784650bc6 0x71c67b88690c42 0x129c1c68a0b15d6)))) (q (q (q (w 0x132434486850952 0xf7449988f90986 0x218408181af03ee 0x65a010c3350676) (w 0x35c3e180a10e76 0x27cc09782bf0e22 0x16d42dd805b0afe 0x3e540b2854b1696)) (q (w 0x8439187df1702 0x40c81a80070676 0x1ac4308013035e 0x1b84436811b09c2) (w 0x804430886510d6 0x215a009c057108e 0x1c8c783886d0376 0x216c0a6806f02ca))) (q (q (w 0x6bc009805700d6 0xc42380fb10ca 0xf941ef8e5c8043 0x16ec43486850952) (w 0x96c74c84c3066a 0x23e461489470fd2 0x1c8c390872b1266 0x216c5ce8fd100ca)) (q (w 0x1b8443681af0206 0x21bc09e800680cb 0x1ac03284e116ae 0x211c43286e110da) (w 0x4c010886100ae 0x104c2bf89e2800f 0x1ae45f185bb0a7e 0x23e444887e90992))))))) (q (q (q (q (q (q (w 0x4e34e87230e56 0x13ea010c5a119c9 0x1ac437869d019e 0x21b419f884701f6) (w 0xdaa02bc007005e 0x3bec0a78ea907c6 0x140425780571b6e 0x1b844364057800e)) (q (w 0x15c4308007005e 0xe4c6438348800f 0x1a5c026831280af 0x355a026c2a11ace) (w 0x2182032c1a7054e 0x164c69340a18dc2 0x4be0e28e7081af 0x4f62ed8e830479))) (q (q (w 0x21845ce8c290e45 0x3345568cb6829b 0x138443080cd9bb6 0x21fa0a7c00702a6) (w 0xb9c0cd82550016 0x15fc804400b8586 0x2c19d833510fe 0x22e42618681094e)) (q (w 0x1f74383873b11f2 0xe4c1c787e90fbe 0x41c23b893f0b76 0x337c0ec823c8017) (w 0x2cc6b98a58832f 0x4ec0cb8b2d06d2 0x6c4422808b056e 0x1ac429800b0356)))) (q (q (q (w 0x216c432886b000e 0x6dc03084b08017 0x46a030c0070282 0x2e0a780610016) (w 0x18840fa874d1bc1 0x368c59b40b38bf6 0x4ec2578cc31a32 0x1c0a988611bb6)) (q (w 0x38c007414f89c2 0x15fc1c78f1881c7 0x119449f8c510af2 0x3ef20cbc5fb08ee) (w 0x3fb43cd894100be 0x32cc7fc8c290eda 0x2fc4207405f820e 0x69c0da84110542))) (q (q (w 0x6d609d857517b6 0x370c0da8e3d0b61 0x65c0d8884500be 0x18843bb835306ae) (w 0x17ec23b806b10d2 0x17e003885b020e 0x37140f986d51351 0x25042bc81091f7a)) (q (w 0x3fb43b9879b1016 0x3fe4614876d0b62 0x41c2fd84771966 0x13244d18fea8213) (w 0x370c48f8795071e 0x65e19a833b020e 0x6d65c38b150965 0x65e2bc857f032d))))) (q (q (q (q (w 0x1f7425388b910fd 0x1d842d888fb071e 0x11dc084833b032e 0x4260da81070bf6) (w 0x4242ee81b700bd 0x216c003806b09c2 0x10bc5b0405f8d6a 0x3fa41c0806515ee)) (q (w 0x1c4c107834d141e 0x2cfc348836517a6 0x13602681a680cb 0x1342ba8ff10b61) (w 0x38ec0f5806510d2 0x5040db83650a6e 0x1c035805f10a6 0x53c42d85fb08ee))) (q (q (w 0x2c08d886b10ca 0x54c27080cc8017 0xadc11e405f800e 0x1c1442281c70116) (w 0x17c43081071e22 0x216c23b800700d6 0x2194005886d067e 0x3f9c429405f90d6)) (q (w 0x454544889f0c5a 0x216c23b8869015a 0x13840a98ddb0d3a 0x209445c81b7063a) (w 0x1c432886d12c6 0x20b44078f1f0bf6 0x216c23b886d12c6 0x19643680a110ca)))) (q (q (q (w 0x2b643788b7000d 0x21b402f80a100ca 0x110c005c86b0016 0xeb400b405f800e) (w 0x214c2db8ecd0aea 0x204c4a381830fca 0x6c414f866b1012 0x1ac2708969108a)) (q (w 0x17dc003850b07ba 0x4ec00340658c42 0x2112032c065019b 0x334032847d12d2) (w 0x21a408d80070a16 0x2194005805f10d6 0x13842ba801680bf 0x4fc564800e802f))) (q (q (w 0x196285813b036e 0x1c00580e100bd 0x10ac2148f56819b 0x307420787af05d6) (w 0x33443782371f1a 0x142c35a805f0792 0x1a02fc0070016 0x3b3442940cd8886)) (q (w 0x5c1a983ad1872 0x22e4737889f0aea 0x258c3108825128e 0x5e2fb83dd000e) (w 0x1b041d585ff0901 0x20c47e283c30d7a 0x32cc52287070fea 0x3862fb833f10a6)))))) (q (q (q (q (q (w 0x21141cd8bf30bb1 0x2f4c0d5811d0062 0x1ec4b48575169a 0xc240998367156a) (w 0xd443080e10282 0x3342fb801710de 0x1c285806b10d2 0x3434032401790d6)) (q (w 0x17c4368017000e 0x6ca005c8650016 0xd4c2ba89450276 0x209445c889f1cde) (w 0x42c437869d0d7a 0x21b40e1806b10d2 0x8ca00bc00703de 0x646044035856e))) (q (q (w 0x2184076848d199e 0x1c284849d191e 0x35c4294019867e 0x1af441887070032) (w 0x5c04f886f0d3a 0x1ac0f7886d067e 0x2c003850910d6 0x1c1c24e8852802f)) (q (w 0x21bc04d8831156a 0x7bc0e1886d0472 0x5c3028861000e 0x2f3c618400b8016) (w 0x332c7fd816d176e 0x6dc64780ed091a 0x258c41887070276 0x376c0a7886d067e)))) (q (q (q (w 0x54c2708861095e 0x5e4298865000e 0x66003848f0015 0xf940458f111089) (w 0x7ec1db85e5047a 0x13244dd8fbd0d0a 0x1fd40e389031fda 0x10d4382882b0fbe)) (q (w 0x64436833f12c6 0x2c003806b0572 0x206200cc865020e 0x1a145bf85e50762) (w 0x13244dd8393071e 0x1dcc3fa876d1282 0x41c1618c291966 0x194c146838280bf))) (q (q (w 0x37bc20684290cf2 0x3da47c486091236 0x7d42fc805f0666 0x1b3c00b84b90032) (w 0x219442d800b00d6 0x2b400bc86910a6 0x2c17680068033 0xcfc4d9886c80f7)) (q (w 0x7d42fc805f0666 0x21bc00c886100f6 0x2c0358869002e 0x5e429886510b6) (w 0x13c200cc4b905b1 0x640058861114a 0x123407140198016 0x54c6ed8c6d09e2))))) (q (q (q (q (w 0x2c00384af09c2 0x5c00c886d0142 0x376c0ca88e2802f 0x20200cc15309c2) (w 0x3c1a8884503ae 0x34406983810362 0x2c15c806110da 0xb541b281b7020e)) (q (w 0x17e0038b3f05a6 0x211410b8269163d 0xe048148b3106a2 0x2f94436857510de) (w 0x17c6e7804d00aa 0x2cfc29b8e3b05a6 0x6443081b706ca 0x6600381410016))) (q (q (w 0xb5c135826318b9 0x5c0a080190e26 0x5e005800710ca 0x4ec8188d190ae1) (w 0x70c0f785090b26 0x1c00b81c307fa 0x1c22180178016 0x5c022800a8033)) (q (w 0x3d0c04e8a38809b 0x1d94451888b0a62 0xa3c1468cb30d52 0x3ca46198333179a) (w 0x18247c1867d0cea 0x2c02688611f12 0x644298869002e 0x114659886080ab)))) (q (q (q (w 0xcfc4b188310e0e 0x2c429805510da 0x1564378865002e 0x2cfc03280df196d) (w 0x1c00b850b00aa 0x17e6c78f8280ab 0x3ccc0e8802703d1 0x8468d840f2032)) (q (w 0x383451c8353023e 0x21b424e87651116 0x214c026886100be 0x2c00c805504fa) (w 0x21a400380170a16 0x2f341a78bca8033 0x3434285813b1a32 0x1c00580170032))) (q (q (w 0x2b1476c840e8033 0x142c00581c3122a 0xf2c00b8019000e 0x5c00c800b000e) (w 0x1edc1ff800e8043 0x6424a80211a1a 0x1c00580170a16 0x1f8c30f83ea800f)) (q (w 0xa941c4400b98a2 0x36341a68b2d119a 0x665d4875c802f 0x393a010c33f0221) (w 0x7c43a6404d835e 0x8aa02ac30b052e 0x193a02fc1f104e2 0xdb464e86e9171a))))))))) (q (q (q (q (q (q (q (q (w 0x257424e40618b4a 0x3f6411e40658136 0x2b44064406b846a 0x21bc435882910d2) (w 0x1ee003885b10c6 0x1d9430084491a89 0x156c463903711e6 0xb0c34e80fb0a92)) (q (w 0xa3c3d583d48103 0x3d741448ffd0ca2 0xcfc040409b82fe 0x2194017886d0103) (w 0x21ac437885b00f6 0x2760038863108e 0x21141ec8a0d2095 0x218c43483b307c2))) (q (q (w 0x15ca04fc85b000e 0xecc3108947083e 0xb1c13f8482815b 0x1ea43c488c71f82) (w 0x2b43b287990ab6 0xecc227851f0b06 0x216c431886907c2 0x28a066c86f000e)) (q (w 0xd9406681490412 0x12e4432802f10da 0x90c32382de8147 0x173c10482990bda) (w 0x28c0cf8860819b 0x21a41f080ad0f72 0x1c42d8863019a 0x2194017886d108e)))) (q (q (q (w 0x1ee435886f00f6 0x211473d81ad02b9 0x27403d88528147 0x21a4414886480f7) (w 0x1c4318ad1005e 0x103c0be800e813b 0x2f640d18011015e 0x2b608f8c6f034e)) (q (w 0x101c0568e4b02c1 0xecc07d855b013e 0x216c003886310d2 0x10543ce8b2e815b) (w 0x37f421d40d18842 0x941d184931fee 0x219429e809f015a 0x7343dd8348804b))) (q (q (w 0x48c63784671c02 0x40c3ab85c1024e 0x101c01288610a2e 0x147c46f836501a2) (w 0x113c42988650aea 0x212c41486210766 0x21b4542853d10d2 0x1c2fd8863013a)) (q (w 0x96423885b00de 0x9fc379879f1d95 0x4d41638727039a 0x3ec037903902c2) (w 0x3a4a04fc789067e 0x31bc0e68fc112da 0x101c3a1809f024e 0x1bc2a4855b0f52))))) (q (q (q (q (w 0x2a142ee80810972 0x21ac2fd806f10de 0x2182040c00710c6 0x1a7401280810502) (w 0x218c437809d10da 0x216c03d800710d6 0xc5134025908e 0x206003807b90da)) (q (w 0x2b635a80930999 0x3461dc858312f9 0x34e70489871679 0x9601280ad0101) (w 0x2a6054802d081d 0xe62056c6b50125 0x1c4368a27013a 0x33204ec86f10d6))) (q (q (w 0x1b54704885315aa 0x218c437886b0c52 0x73463740d7800e 0x3f1a04fcfc1013e) (w 0x14190805d0086 0xb0c0948357060a 0x2cf404f80cd10a6 0x21a4437886301ae)) (q (w 0x1cac3bd800710b6 0x209445c88310e0e 0x1e243a1882b12fe 0x323c14a8358800b) (w 0x9ec43c8c7101fe 0x231a021c75b0f06 0x17ec06688530586 0x1c1c4348043000a)))) (q (q (q (w 0x101c45c88871062 0x216c41284490f52 0x1c431886b10de 0x1a7435e88470972) (w 0x16012886f013a 0x3c7c1da80fb0fa9 0x214c0668043972e 0x33b433186d51c12)) (q (w 0x21ac23985ff0d3a 0x1c431886f10b6 0x3c412a8d5a813f 0xd5c4ce835501fe) (w 0x109416180cf1c12 0x2644066838d10a6 0x1ad400388630bf6 0x20c4383877b105a))) (q (q (w 0x1044437869d0d7a 0x216c43584730bfe 0x4a42ca40d78b9e 0x21bc43180cd10a6) (w 0x35c676809f0086 0x22e441887070ef6 0x203c415897f104a 0x21bc34e86bd105a)) (q (w 0x11cc2ff800710c6 0x21a4002885b10d6 0x16012809d108e 0x14021c9cb10c1) (w 0x218c35e882b1206 0x1a740128847000e 0x1dc2002c86f013a 0xa5c094835703da)))))) (q (q (q (q (q (w 0x351431480d2813f 0xcf419b85831b9a 0x1419f809c819b 0x33426086da800b) (w 0x18c37d40cd867a 0xa641048e8b044a 0x214c40a82c705ba 0x9bc5b9879304ee)) (q (w 0x1ea4203844b019a 0x3a3c1e186bd123e 0x221c45c882f0b9e 0x1ee44a0872b0ea6) (w 0x270426186010f86 0x2b44308103094a 0x940038863108e 0x21bc04e869d10d6))) (q (q (w 0x2b400240cd90d2 0x12944e040d3813a 0x17fc06988610206 0x1c4318005019a) (w 0x1a744358025108e 0x3f02002c86f013a 0x28bc3bf86f1039e 0xc6c094812706b2)) (q (w 0x275c6d6887904f6 0x1c1c44388b90f4e 0x160434e8831104a 0x33600388630956) (w 0x22e443c827b145d 0xcfc35e40d38b02 0x9442380cd01af 0x14437809d0d3a)))) (q (q (q (w 0x7ac1a983e6800b 0x2bfc44f811f0252 0x20944a388b914ee 0xf84310869d0d7a) (w 0x218c42d83b30bba 0x336423833f000e 0x20ac48180ad0085 0x211c06b800710c6)) (q (w 0x27400280cd0d3a 0x16435886f004a 0x36542ba861f1405 0xccc726885316fa) (w 0x14f445988db0bfa 0x11dc00381af10c6 0x9642d802f10ca 0x1cac64b880510a5))) (q (q (w 0x271c4c187e91cf6 0xecc0d78477004a 0xbc43484df10ca 0x218c4368ad1144e) (w 0x1c42d800510d6 0xed449a4025908e 0x101c0788f3d00ba 0x16b46b68df70462)) (q (w 0xfe2021c12908ee 0x101c79e85cf0072 0x216c2d68d6d0462 0xe600388630252) (w 0x1b9c04ec68f0151 0xe44328cad0b16 0xc1470481eb06a6 0x214c09482c310d2))))) (q (q (q (q (w 0xe62ba800710c6 0xb0c01c82670ee5 0x231a01cc55b10a6 0x218c2e78acf0eca) (w 0x211c42982c3000e 0x35e0379038819b 0x1401c80cd0049 0xe64238869004a)) (q (w 0x33609482c31edd 0xe6012833f0071 0x21941d3802d0659 0xd9c012855501bf) (w 0x15244348039000a 0xcb44324039804a 0x1c01c851707e6 0xe600280250d6a))) (q (q (w 0xd4c2e2858b1ba1 0x38cc4798e7b0356 0x4a416180fb2072 0xe9a070c00710c6) (w 0x3b22071c36d005a 0xb4667409d813a 0x21aa07fc0ed01e3 0xe40128865011e)) (q (w 0xd4c827408f908e 0x1c4318ea9195a 0x33c3e38c348213 0x3ce407f81290dfe) (w 0x23c08480e10aea 0xe44348025000a 0x1c431884710a6 0x23c7288860811f)))) (q (q (q (w 0xcfc4238039004a 0x1f7c649408f804a 0x219407d84770dfe 0x386423885b10d6) (w 0x3847598cad0139 0x15d4002836710d2 0x17ec0ab409d867e 0x1a04275811f079a)) (q (w 0x221c4bf880f0d7a 0x1f843f187531122 0x16c43f487df0fba 0x211c003886308ee) (w 0xbe400286cf10d6 0x141b3885b01be 0x21a404e833f0972 0x30c27389f0813b))) (q (q (w 0xec707832d10ca 0x23e4395879f0fbe 0x40c45a87c30f7e 0x23c04e88610a2e) (w 0x216c002886b10c6 0x21a40128847000e 0x293402140398072 0xee2bd85770aa2)) (q (w 0x33c12087cd1e55 0x3ea43cd40438252 0x56420383ef0bfe 0xecc0a380431e7a) (w 0x17d400388630776 0x3eea047c85b08ee 0x1dcc3bc88910f9a 0xcdc19e80cd1b0e))))))) (q (q (q (q (q (q (w 0x15dc2bd803b011e 0xecc47881f90252 0x216c2fa800710c6 0xa9459883868077) (w 0x33bc65c8cfd0c9e 0x9435a88df06da 0x211c429884b0bba 0x1c431803910b6)) (q (w 0xec29e800510ca 0x1b3c012803910a6 0xee423886b000a 0x218c1d980fb0085) (w 0xe4429885b000e 0x211c00286cf004a 0xee012833f0076 0xdf43e78707118d))) (q (q (w 0x4a416180250076 0x211c429800710c6 0x6bc0a3403b8072 0xcfc42d85f50aaa) (w 0x10e435884710ca 0x24ac0d281430301 0x1abc75985ab11be 0x1ba46ae83670dce)) (q (w 0x10c1b385dd011f 0xec00280250072 0xe401280430b32 0x129449b4025800a) (w 0x2b4404980248073 0x284003886310d2 0x218c4348ad110da 0x2b4040403b800e)))) (q (q (q (w 0xe2049c0250087 0x3d6c430409d8586 0x9404080930143 0x1ec04984cc815b) (w 0x32fa012c007004a 0x1c1421681510036 0xcfc0d7895b1f8a 0x1f0c39d872b00e2)) (q (w 0x250441788f90fbe 0x21cc25281030986 0x1ee4443803b10d6 0x9442381030986) (w 0x218c0498861094a 0x1664047401b800e 0x6c43285dd06ce 0x1401d80ad10a6))) (q (q (w 0x1c843448e42800b 0x1c44088628037 0x32ec608840e804b 0x6bc012857d10de) (w 0xbc43288a501f6 0x14423800710c6 0x1a741068846804b 0x21a41d9802510da)) (q (w 0xee42d800710c6 0x14f424d81bd07f5 0x33c2fe8e7b06a6 0xcfc81b903911e6) (w 0x21b4437869d01f6 0x211c42582b90586 0x1c431886910b6 0x6c81c407b800a))))) (q (q (q (q (w 0x216c4318e7b0146 0x4ba00dc0fb000e 0x211c002801b057a 0x219446f807b10a6) (w 0xecc012886d0076 0x216c003886310d2 0x3aa44df403b90de 0x6c11881af10ca)) (q (w 0x1443180fb067e 0x1465d8847000e 0x184c6ec80208037 0x1b9c5a0869b056a) (w 0x6bc2aa89cf0aea 0x216c00388630766 0x32ec823840f06da 0x33ba010c847000a))) (q (q (w 0x1ee65d8ea90922 0x103c03d802110c9 0x32ec00d8853208e 0xecc012886d0076) (w 0x216c002886310d2 0x3adc437401b800e 0x21b41e388468043 0x6c003886315a2)) (q (w 0x6c00380051d6e 0xee24d867c804b 0x40e481b8e7b0bfa 0x214c42382c3000a) (w 0x21b400282b90d3a 0x1ee003886315a2 0x214c16180d710b5 0x1ec437408f908e)))) (q (q (q (w 0x2b44436808f04a6 0x1ee002800710c6 0x31742f58ea91d49 0x15d41d685cf1296) (w 0x1a2445781c709da 0x1442388c71f82 0x1c4318ad110da 0x1c8444387231266)) (q (w 0xde403780fb02c2 0x219446f807b06ca 0x216c002801b004a 0xae428e401b908e) (w 0x237c2a28e091106 0x3d147b687790eda 0x211c081800510a6 0x96003886300e2))) (q (q (w 0x3f4c43489c910dd 0x40c002854d11ba 0x1c4318071108e 0x130c6cd887a80f7) (w 0x1c8c39088f9110e 0x219446f83791c1e 0x1294012836500f6 0x218c00d88610206)) (q (w 0x211c003885b000a 0x9615c81868037 0x103c1d281d70bad 0x32ec69d827304ca) (w 0x15540d78bd710de 0x2f4c012886d067e 0x214c1b2811f000a 0x218c423801b0252)))))) (q (q (q (q (q (w 0x368c7224025800e 0x27f45e0838d1d3a 0x24cc3cf8609108a 0x1c8c393846708f2) (w 0x3ec0d781651b56 0x4a44298365000a 0x1c43183b30036 0x942fc884700de)) (q (w 0xf4203dc85b10d2 0x24cc443879f1bee 0x1c8c39087270de6 0x36ac0b281cd08e2) (w 0xecc19f81af0d16 0x1c43185f900de 0x211c07d885b108e 0x9403d886d10d2))) (q (q (w 0x211c00d8123024e 0x82012c00710c6 0xcfc2aa81af17ae 0x218c568886d000a) (w 0x960128847000e 0x7340e489470c21 0x281c34587210d0e 0x17e403781ad2096)) (q (w 0x2ada03dc33f01f6 0x13e0278e1f005a 0x1ec4228bd91d52 0xbc4368005108e) (w 0x1c43188690766 0xb449d407b90b6 0x6b439a904a811f 0x171442281770a7a)))) (q (q (q (w 0x121c2cb8bd908c2 0x24e42380fb000a 0x2f40d380bf156d 0xb040e38f0106e6) (w 0x21140d68a070d16 0xcfc42380fb000a 0xcfc0498ea9009e 0x21b41bc806f00f6)) (q (w 0x9443288df005e 0xd9408f885b000a 0x211c00d812910a6 0x2152012c00710c6) (w 0x21c42ba86e70d22 0x1da43dc886f110e 0x4a4429854d03ba 0x1c425288470206))) (q (q (w 0x13e00388630766 0x1fd438380b50bc9 0x24dc61487c30d0e 0x40c19f8559033e) (w 0xde42fc8071094a 0x21a41d9804f11be 0xd94093885b000a 0x211c00d812910a6)) (q (w 0x1c012886110c6 0xc5c23886da809f 0x366447d88b9067a 0xa0c2be87b9075e) (w 0x1294081854d03ba 0xaf401d407b80e2 0x5342fe81ad108a 0x40c19f85590d06))))) (q (q (q (q (w 0x218403884a5108e 0x2194002800710c6 0xa1475b886f00f6 0x94430804f0bba) (w 0x47c094885306ca 0x1c431885b0036 0x6e0028655108e 0x14815804510c1)) (q (w 0x218c42388530036 0x2744304025800e 0x1c4318005008a 0x2194429802f10da) (w 0x12012c01b004a 0x103a01dc01b008a 0x21bc65d8d3b1866 0x21841b28863068e))) (q (q (w 0x1415c803b000e 0x101a027c0250036 0x11fc21181991222 0x1a0c19f8f090336) (w 0x1f7c39d854d035e 0x14143958d6b11f2 0x40c03887c30e0e 0x7743dc888710e6)) (q (w 0x13c01d8861094a 0xf74002865510d2 0x1c43188470036 0x105c06983be809f) (w 0x10419b833d087e 0x366447d89c10f72 0x12940ee8283201e 0xec43083f30206)))) (q (q (q (w 0x2724437869d0afa 0x13c2ee8ad110da 0x14423800710c6 0x9417c801b07ba) (w 0x14346118ea88077 0x3dd442240419b26 0x17f43958b05057a 0x140cf86830f86)) (q (w 0x218c252802f10da 0xd941bc8847000e 0x237c002804110c2 0x6c012803b10ca) (w 0x19f46818b9e800b 0x289a00dc8a50cea 0x2002012c007008a 0xb8c17084ad15de))) (q (q (w 0x22bc27588530c52 0x1c1c44380a700d2 0x16e41da87e90fba 0x20a42be8869104e) (w 0x11dc003886310de 0x2cb41c2403b90b6 0x249c0db836d054a 0x21b4002803b0083)) (q (w 0x7045958eda8077 0x37c44228315041e 0x1bcc429881f0eb2 0xd4c826801d0392) (w 0x18a417182e1095a 0x203c45784eb12b2 0x221c45c806912fe 0x1f8c3bd87530e0e)))))))) (q (q (q (w 0xed43f487dd0fc2 0x15f443488270b72 0x21b4002886f1052 0x17ec23b800710c6) (w 0x388c6d1401d90b6 0x360c49e88691a5e 0x21b4513803b003a 0x7642d800710c6)) (q (w 0x2854102820b01a9 0xee0a485cf0be2 0x17c445e822f02d5 0xee0db81490076) (w 0x3a00ec01d10d5 0xec2f8810d0416 0x14f400b403b8292 0x187c0d087dd1c92))) (q (q (w 0x144368a270076 0x1c431882910d2 0x1174113401790d6 0x106446680170a6a) (w 0x16ac0a485cf117a 0x21bc41488690356 0x144368a270082 0x216c435800710c6)) (w 0x17803a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1745097),(2,1245237),(3,1761333),(4,1253428),(5,32246955917317513071421263860499643241230814674952),(6,1927609367239819324),(9,46691709527483697121267070832501587988),(10,6003850750833714470338859465105429),(11,594271669723192675843044605974),(12,122115601665567490249703468),(13,9335137998564098744496),(14,594271669723192675843044540438),(16,1085494518152233086),(17,936860885363859508),(18,139104395796533),(21,111225344855152483705151561),(22,123709622493389),(23,2072801),(25,15503646772),(26,747687707828879400),(28,562997787881807922),(30,1261046930004410375),(31,14295834676),(32,140204712337448),(33,14295834677),(34,16174981321),(37,76473450389659852183339048),(38,34155733486834873408847880),(40,37783101318061311977275438),(41,8892371091603581206568),(42,34155991790795351010910216),(43,257519336601517054284701794309),(46,1787969185918369801),(47,7748766923128263027132948168384520),(48,9408920467960707154070),(50,572025877857493045),(53,8486322025807276703784),(56,8322211925),(57,4686035992510107918356),(58,9408879932811590705192),(59,1013427024415465512),(60,84121834545192),(62,110510113611816),(64,13489897525),(65,118209781989428),(66,84122438541352),(68,110510113595432),(69,84122371432488),(71,1085491219550281888),(72,110511187370024),(75,2475676756396874065900678616357727569789894697),(76,7969952807179208827027),(77,5152326320370186281197484010700960),(79,314470925342952964936547246105),(80,116556621602869),(82,65289004846184688071655570),(84,1013429777221697742),(85,62871669612198455084646532),(88,140203236507820),(89,2576145825246059492003441606467592),(91,139104395894824),(92,1646676),(95,132505447014564),(96,91270472073256),(99,846844687403910876642362712089),(100,16912228445),(101,14295687220),(104,38387896287281850008354895),(108,16980385847),(109,76775645023134608787054738),(113,1148544913673756885),(114,1017926228882333748),(115,100067571884085),(116,14161494171),(117,986406527840714899),(120,123709353992340),(123,983027153281842940166491512838),(135,117107988783156),(139,117107988668468),(140,6267574083974059259697620790468649),(153,140200014717075),(155,77077507516134644235436084),(158,71334445695594661116411944),(159,118760745934983),(162,122060287959187),(164,127007888285736),(170,314474553079777631738218061849),(173,13023815680192158056468),(180,120960977658043),(184,807165620775448065564695797783),(188,972861642218987560),(189,14363033724),(200,940940819941210074808142233646),(201,14430150857),(206,118761685901447),(207,186922815889433),(208,15237582622516415488022),(218,314470925711887846411140980777),(229,569519521424225362099119063190),(234,6862981520772651450408),(236,11611185192),(237,14967087313),(239,11074052136),(240,4685909891720541372436),(241,11611185204),(242,138002468020357),(243,11074052148),(254,139102651064446),(255,5172608729671458778632950497091625),(257,96218475716648),(259,100616522227752),(261,127004801294376),(264,1085494518420775118),(266,9408924972108479905833),(269,1148536116775272598),(272,1585329197751697425),(281,792724804889280552),(282,96768164659240),(285,9408979020252884426924),(286,96768030212136),(287,8486322019207656554536),(295,13577312602188096708653),(299,309519165997400627436425879556),(302,999917328870219911),(303,172882219708903692861479512153239513825312),(310,8338811121961370976389),(314,391859898973102102),(316,5903647236803147399189),(317,1720444885033271343),(322,1040435979809374248),(325,8302021209458690121872),(328,1187892),(336,126457260597391),(338,11879702568),(341,12281348136),(342,8892267488468502978696),(343,11879686184),(344,80274080735272),(345,855779047694802996),(347,11879456808),(348,16174686248),(349,1540278906820091926),(354,1148518522105831569),(357,93694038664121072536961028),(358,12282388532),(359,12550823988),(360,12013690932),(364,139104396042452),(365,5839167541),(375,103366039732276),(376,103366039601204),(377,97867541938228),(378,846774597487591476),(379,103365100077108),(391,1085497266461532336),(396,124825391327875845084078121),(399,132506252320808),(404,140204712927284),(405,3210116314929654210585),(406,17114603736),(407,124258908332187),(408,6287762396230307252567783200038930),(417,140203907670238),(418,1080984321119551632),(419,572010484829167669),(420,99135754514016877603397637),(421,124257967702056),(423,110511187443849),(424,1135011022429847605),(429,103366374359080),(430,279805582112943788293202976836),(431,8855477603456162103336),(432,1148550411567202487),(433,118759537975432),(439,1085494518957334568),(440,140202632134828),(442,77078356133924275152674966),(445,140204712583328),(446,12618536826695666352150),(447,8191345281055680061594),(453,123707676033177),(462,7261652348774667575209982240800791),(464,139105000063028),(467,1148544913673650366),(469,1711436583985127484),(478,1085491220154327193),(482,959364588171845684),(491,8117549295362765340820),(492,99139296554609551874768921),(493,79172421165129),(496,126451421356105),(501,70620065061555931141512658512138018824),(504,7708127775836839348035373819830280),(507,1071965566656651303),(513,132506252402901),(514,110512730841128),(515,224306412503116),(524,139103388934184),(526,4237628928566942231417482639770494771275669529),(531,132504909906084),(537,1139543211104305204),(538,15385147560759206051860),(540,1013420427345723444),(542,255037713018322819097787834388),(548,15237582624165011775561),(550,9408979020254428192956),(551,4685981958111276752969),(552,110511925633064),(553,1148550410560676016),(554,1085491218744549416),(556,1062190940680626183650914017300),(557,15385602461157894611029),(559,11073388584),(560,932349587209011350),(564,12986944728737727979552),(566,1017933926738911284),(567,111225787599514504962351145),(578,7637857366808617689224),(581,119861063303365),(583,16980517017),(591,7464392247960304785539778631827519),(602,1139540462862303411),(603,2576175538829759688598220207218732),(618,426000),(623,126458132308073),(626,562197980314372827540376470963910386794500),(632,1085494518420791509),(648,4103783585772611692340683879456466308042129433),(658,841828244438998068338845384724),(668,9372081020809457844379),(672,4612122919274396909628),(691,1013430327178879111),(694,138553499295956),(714,124830113842981351662739478),(769,8032745365302539670057424236527657),(781,10330613578273650843668),(790,14093884496543895789647),(806,140204712763580),(857,3394592769461060812817),(863,1080994216388567092),(865,1139534963693428788),(873,1148555360108077246),(880,8389304373),(888,216055242866692),(889,218254266122244),(890,4612100396326377136148),(891,124824616366432827151122451),(892,222652312633348),(893,224851335888900),(897,31133308234815862091358230),(898,37782326446705681499455508),(899,3547445),(900,3062407236757427003399),(905,127005875339414),(909,213858904293420),(910,216057927548972),(917,3547417),(927,3252517),(928,1000345016090395721732169203716),(931,1022593785491953435013056020567),(935,3481897),(937,3547433),(940,217707194990636),(942,222105241501740),(943,224854020571180),(947,16980090932),(957,3547447),(958,222657145061452),(964,3252549),(969,26643054691),(975,3481929),(976,2292184663154700393794776561139737),(978,129661279064764051601522700),(980,217709342736460),(982,129661795582611912733114394),(985,27112816739),(986,1878068121400131634),(990,14295277620),(992,972878135564640392),(994,14020088513050473570349),(996,12986944728738600427593),(998,3514711),(1000,1896082519909613618),(1004,117107988676660),(1010,3514721),(1011,100615582834820),(1014,119998505593084561550655492),(1016,17114603735),(1019,3449191),(1024,15237433991081509568534),(1027,1062973771504853198),(1031,3481969),(1034,1860053722890649650),(1036,3136320334185749331972),(1037,99136086640987943144554504),(1039,911223011752229737491532685329),(1041,257520848017045989605989679112),(1044,4685981958111478079561),(1050,16175079476),(1061,3800421132487614603289),(1066,140200014921751),(1067,16980517024),(1075,1585320400316342304),(1082,240188780772654411993527296020),(1084,1720444885033271358),(1085,1540282755446382614),(1086,114860497212371975625351241),(1091,3383639),(1093,3383607),(1095,571966685123701180777510469657),(1096,3416445),(1097,3121505),(1100,131401304367238),(1102,99136086532888357612363801),(1103,14093884498193834369086),(1109,13023973324872827199510),(1116,3383679),(1117,117108257251477),(1118,10268893316),(1121,3121521),(1124,119859049816219),(1126,1564844),(1127,118757524684936),(1128,119307279958088),(1135,1319008),(1138,1148502577643700366),(1139,140204712886324),(1140,240188780329932554224498057238),(1141,314473646385412920766806753312),(1143,17114808535),(1144,31435871731111196889497625),(1146,140200014823574),(1147,140200014921878),(1148,3416405),(1153,3449173),(1157,38387564205347329960124464),(1165,139104395952316),(1166,139104060145843),(1169,117110606028852),(1171,17114202265),(1173,140202833264782),(1181,8892344072205713907872),(1184,3514709),(1187,3383655),(1188,1396163717401862163),(1190,9335052421375286984858),(1191,7010483406423381401742),(1193,631424986754742959874925396121),(1194,1787959290313760772),(1196,115465033918152339079282710),(1201,1711437685778554933),(1211,33854018585810625662386222),(1212,15839543333),(1215,3449161),(1216,257520848090887012944982867976),(1217,257520848017045989606123896840),(1218,1148557008704356559),(1220,1724912745834758182),(1221,689131017068421252),(1222,3320765255821304053764),(1224,1135039062660972740),(1226,631421964071222995438324154518),(1227,1544803399852851260),(1229,37783433305410893599178784),(1230,1387141674270367780),(1232,279805582297442758076450619465),(1234,8523413693230765957263),(1237,11946795060),(1238,1148542164491976882),(1240,12282380438),(1242,1139534415213011077),(1249,1148557009375387700),(1251,12987016787981905764384),(1254,37783433305411993916112928),(1257,3514697),(1259,1540300897656692758),(1261,16174776480),(1262,68310359903299754909147156),(1267,103366375276596),(1268,15975348768584749072392),(1269,1540282755446136851),(1270,945843015431082545411668156465),(1271,99136086609449551411879944),(1274,138552692613170),(1275,1261030437799796741),(1276,314473646274736963220564008998),(1281,279807698323500492044639010848),(1287,1139548159443697837),(1289,29319845686869884097691656),(1292,959370085729984564),(1295,257506036793989633953746829320),(1296,1585335794821480473),(1297,257522661221262924919569956886),(1298,27808430166941764950343700),(1299,16980295892),(1301,10330424401798990340103),(1305,279803768797938268057018507284),(1306,30830781591473526803578884),(1307,140204713058535),(1308,11437445226701668032534),(1311,124259109470341),(1312,15237402456538739040278),(1313,123709353959577),(1315,990910679572750469),(1320,15790975927630359339028),(1325,972865490711134229),(1327,113260906021007),(1330,124258572861613),(1332,972895731307413637),(1333,15385147558008749203492),(1338,89464679944432381115809817),(1339,124825649627337670324174870),(1346,38387564205347329960124424),(1347,84628017435285879810891796),(1349,1531292598487629844),(1354,8523409190731657134287),(1357,10330856742414945779720),(1358,3468402264857574031380),(1359,4686035991410395021337),(1360,17114808545),(1366,117108257235078),(1367,124825428261900238379884582),(1368,1139531666500952160),(1371,15101321420),(1382,314470925933311842184455307286),(1388,1013431976379195542),(1389,124257968619629),(1392,127008760733831),(1395,124807187562548),(1398,124805576818740),(1402,314474553079800153584981114928),(1426,116558434312327),(1429,12483698704),(1430,16980091054),(1433,1396149973036507155),(1436,7969952822022145908869),(1438,1720444885033402430),(1444,14428848180),(1445,1585336894333083680),(1446,140202699579596),(1449,67102393472018342376251524),(1455,1148557007496265916),(1456,14967038156),(1457,222652782518278),(1458,103374594950229797806350343),(1461,123709488177287),(1463,208915598639163),(1464,14429642884),(1467,89466598545457872397262889),(1476,139100503179316),(1479,1720444882952609847),(1482,990910129817288852),(1483,99135754491495030974652441),(1486,10331077423744959062036),(1490,257506036793989630105254789128),(1492,1720444884026351671),(1494,1148548762098712766),(1498,1531292598890307652),(1501,257515709381282286892631638024),(1503,89464311009554755215458329),(1504,132503903371409),(1508,76473450484245343252291760),(1511,138553499295951),(1512,139104395690171),(1517,1824027674583752780),(1518,1783495277937418316),(1522,16174760113),(1524,999903580948406414),(1539,108202919607636518232317959),(1542,1720444885033402462),(1545,584376011005927966967048994868),(1546,1531292598487629849),(1548,51509674068472335329081600336944316420),(1552,12987016787982040137801),(1558,140203907670193),(1562,1540298698834763798),(1569,8191210156572640805006),(1570,124255820685381),(1571,69521204589670402100478086),(1574,13208377720165357969481),(1576,279807698175895011507852148768),(1579,309514329740872988338164072470),(1580,8302007728900404772999),(1581,132506654711860),(1582,15839584420),(1583,15839584452),(1593,140204712583341),(1595,1148539963052540076),(1599,15200585535083281694728),(1607,1387141674270367764),(1609,1585335794821365785),(1612,1531277205324726297),(1613,1148550411030347951),(1617,117112150016204),(1623,68010194893606654997430422),(1628,140203706294462),(1629,17114734799),(1630,17114833069),(1632,124826276857169123925016614),(1634,1013428675696337044),(1635,1855516035382657044),(1641,1040453574143393927),(1644,140204712779959),(1645,1261048029516054545),(1649,986407079945396372),(1657,138554573168781),(1661,29319845686869884097708052),(1668,1135039063399170237),(1690,12987070839973862776864),(1692,6287861431433450082987026082316294),(1693,17114554558),(1696,8191210140627239084179),(1697,517280375533267470266346813816649917022214),(1698,38386715538020300621275180),(1702,123709689569481),(1705,7600914342913118437519),(1706,1017930077441392789),(1710,131957436235919),(1711,279805884528888644087987830792),(1714,1540353673946349590),(1717,10330613552982870097937),(1723,1139534964834541732),(1726,123707810250905),(1729,17114832991),(1731,37783101318059662709833774),(1735,140204713058493),(1742,1139534415213011092),(1744,905303798645293096),(1745,139103053717710),(1746,255043456596755788029891911700),(1752,732948758678933967724783665156),(1755,1148541614467752086),(1756,9664471073),(1757,1148555359436914863),(1760,1139534415213011140),(1761,222105442885678),(1762,7464233777429770646554098381996108),(1764,1040455223477985427),(1766,38386900045993434027507756),(1767,139104395649177),(1768,123709689569425),(1770,1022438075987951764),(1771,35892401450584303412425547350467223588),(1779,1022632168259496368033604354070),(1780,115154243070420634778779670),(1787,1783478785128718412),(1792,27203967239142594794635270),(1802,2231322579062905063612209149960214),(1803,1589839394113216572),(1806,11400556238304780255240),(1812,1824004580007124998),(1814,140204712911061),(1820,1711436585126027349),(1823,89464347903039054343864345),(1827,12987079838376689066064),(1828,106390158108042179981795401),(1831,279803768724151286813908172808),(1837,99139259480959275338375193),(1839,10330559500991047294984),(1841,99135754491495030840434713),(1842,17531453724441157293981700),(1847,14093884498193834369118),(1850,12101532538946816909380),(1853,109960826658825),(1855,1787976884513071108),(1858,999917328065257622),(1868,1387137825308483604),(1871,15052948535947314143303),(1873,1819484489450373164),(1876,123709890928846),(1879,123324527485173324740878398),(1885,1783487578738401321),(1886,1783494178157273166),(1889,9408965491310919418006),(1896,1319616817119240233),(1897,237713202851774116047855476780),(1899,4612235516961259929625),(1906,140202632208537),(1907,99136086609449551411879953),(1908,91819019935876),(1915,1148539962314195094),(1918,123708950913159),(1920,1040435979809603719),(1923,1878069770600226836),(1925,99135754514013029111234565),(1926,31133049917338539434254358),(1928,4612122914325856165905),(1933,1842018978516606982),(1934,14093884496544566591535),(1935,111225787599515054718165033),(1943,10201243669),(1944,812122821762973230237036380165),(1945,132504910110884),(1949,812186592599899358982828531782),(1952,17114587340),(1957,9408771827179080302737),(1960,1022571721747150195295640870967),(1961,65289853292825438789353604),(1969,1396207697397170198),(1970,314473646385417427662821318694),(1971,37782363340203724858834988),(1972,16911933493),(1973,1062973771168653364),(1976,12987016787981905371153),(1985,139104395796668),(1987,12617965721),(1988,16980517041),(1990,140204712976573),(1991,314473646385417427662821318697),(1992,999917324843245639),(2006,12987070831176427577376),(2007,132506655056079),(2008,3579082725447514095624),(2011,1017930623573082164),(2014,102762089251001896586608646),(2018,1711436585461579821),(2020,122609976647877),(2027,520000640667206122528221163232086347407368),(2030,45640528773177699329056788),(2038,12987079838376689000521),(2042,7674638256168252833927),(2049,12987070839973862776857),(2053,7708226811039982178460666365280301),(2056,1035932929870848134),(2067,1040449725517127830),(2068,4686035998008270037009),(2070,7969952794534355320966),(2073,2576175538829833561151154302672940),(2074,34155733486817281222803473),(2080,140203907539116),(2086,6287861432944607357505312550699014),(2091,1564798)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2612791 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20044f58b8f1cc9 0x73466388871172 0xee2be82c30392 0x206c14d841b1a89) (w 0x180c3f68067045a 0xc0c4eb8b8f1c92 0x1d3c3cf880f0fca 0x1db444588871172)) (q (w 0xec17487650ed6 0x15f416185fb075e 0x1c1c01d82e8809f 0x15f402784ef0f9e) (w 0x1f740c68e488077 0x1fb40338f30809f 0x1dac3cf880f0c06 0x27ac5c7904d133a))) (q (q (w 0x221c45c830313ae 0xebc1da804f1116 0xec2be82c30bf6 0x13bc443804e80d3) (w 0x1c0348862809f 0x216c01d857d009e 0xee435800710c6 0x21bc1b68f8d0709)) (q (w 0xb0c78688690076 0x1c431885b10da 0x5e00b801d0356 0xd341c081b11655) (w 0x20a44348713048a 0xdec09c836510de 0x14431801710a6 0x216c435800710da)))) (q (q (q (w 0x5d200bc01d0356 0x760db88cf1176 0x21b45138003002d 0x2dc5134017800e) (w 0x2f2462f403b800e 0x1c0c4348f890c12 0x216c0038863144e 0x13c6e78852809f)) (q (w 0x1c431857d000a 0x7d45114025804a 0x363c1b0404f8586 0x1146c1837c80d3) (w 0x214c51c87790f9a 0x21bc51b886900d2 0x289c00b803b004a 0x308200bc00710da))) (q (q (w 0x15f42aa89631126 0x216c0038863004b 0x310c1a8404590d6 0x249c1c28d5d055e) (w 0x1a61b681b70dd2 0x357420785310349 0x37545d68bcf086e 0xea401b8cf30ba6)) (q (w 0x16ac002811303be 0x56c11040378d6a 0x3c05788450362 0x69c076810d02ee) (w 0xdc45e816b0346 0xde43580050aaa 0x18940c8407b8aea 0x1e7c4488a770fc6))))) (q (q (q (q (w 0x1641f7879b0f32 0x1c43183b308ee 0x21a426f807b10b6 0x764124407b90d6) (w 0x134c19789a50bae 0x5ac0d181a70996 0x24e0a485cf117a 0x2766dd868d1349)) (q (w 0x6dc2ba80930039 0x21bc003836d000a 0x6c434d899a8127 0x69c44c86eb0aaa) (w 0x1e40458131108a 0x24c03cc005010a 0x21ac42d847700f6 0x21bc1b681b70aea))) (q (q (w 0x1ee00b8005008a 0x8f478882b71089 0x5cc0ba88bd0062 0x16ac430851500f2) (w 0x6dc2ba885b08ee 0x1ec003836d000a 0x5c022886f10d6 0x221c61a86bc8063)) (q (w 0x30843ef87dd1122 0x216c43580458aaa 0x5c018800710c6 0x88422888448063) (w 0x10d438287df038e 0xc430854d020e 0x5c435803100f7 0x111c3e489768063)))) (q (q (q (w 0xdf427789d704f6 0x221c45c81a10fca 0x15544b18825105e 0x218c437857d10b6) (w 0x144938085800e 0x72051c2b90caa 0x21ea053c86111a2 0x1a74053854d132e)) (q (w 0x244493886f0afa 0xc415c80a307ba 0x5c002800710c6 0x1f144618f1e8063) (w 0x6c400582208147 0x17ec23b806d053e 0x87410f83ea8017 0x1dec3838305133a))) (q (q (w 0x1a6c35e8831105a 0x21ba056c2c30dd6 0x1c43180b5804a 0x214a061c86b10b6) (w 0x7fc1d9804f809e 0x14003886310d2 0x2d4a066c86b0bf6 0x33e086811302ce)) (q (w 0x22f41d4826d06e1 0x191442280cf02d6 0x742e780ad0016 0x11dc35a82c313ea) (w 0x15d4066886b0bf6 0x216c00281b706da 0x5c2aa80310186 0x33c7618d52815b)))))) (q (q (q (q (q (w 0x5ac0d385150d22 0x214c09c836311ee 0x6dc1b68575015a 0x30c2d58007000a) (w 0x31449340ad802e 0x211403f88bd034e 0x140db85cf0016 0x21ac056855506da)) (q (w 0x6dc1b68575019a 0x216c00b80c3000a 0x1c43180450062 0x11600b886b10b6) (w 0x114056c6e10171 0xd0c4374045802e 0x13a05cc5750afa 0x21a41d985f91dca))) (q (q (w 0x15d42be80b910de 0x13e002800710c6 0x21142aa81b118ad 0x19540428927057a) (w 0x1c431804f000a 0xaf4162404f90b6 0x17e45578c7e810b 0x2b402740b98766)) (q (w 0x21c45e8f52809f 0x21e0db801d027e 0x5c018804f0089 0xc6020886c802f) (w 0xe141c482a51659 0x6dc2e78419119a 0x116556816a8083 0x106414804110d1)))) (q (q (q (w 0x218c018886b10de 0x216c003800510da 0x13e002886d091e 0x1c43180b510d5) (w 0x316700835c816b 0x1640458db91305 0x15540628861006e 0xdb423b8005036e)) (q (w 0xecc43583e1016a 0x15dc2ba885b10d2 0xde00388630af6 0x11dc2d88e171341) (w 0x216c4348037018b 0x1c431886b0aaa 0x233c0498514806f 0x5c08f857500f2))) (q (q (w 0x1b3c4358477036e 0x1c02780b506da 0x1e6002885b0b56 0x3c2cf817d0345) (w 0x82c4308011100e 0x1ea42f780f71cfe 0x13a41d683af0b9e 0x1a042fe85ff1d86)) (q (w 0x221c35e86c10d36 0x1f7c3ee88f91122 0xdc03c85410b62 0x21ac23b80b506da) (w 0x13c2aa81b710b6 0x4b4095811f000a 0xde0038863002e 0x11e417182791089))))) (q (q (q (q (w 0x20bc38387e50b62 0x15f434e86bd1062 0xdc15c892710de 0x1c431885b0586) (w 0x140278555036e 0x265201bc017023e 0x2d406288f70aea 0x6dc003886310d6)) (q (w 0xa144348555000a 0x22c022407986ca 0xd1c8148861108a 0xae4493886f0afa) (w 0xd94188820700f2 0x47c0db803710a6 0x218c42d8005002e 0x20201bc04f000e))) (q (q (w 0x3b4382404580f6 0x6dc053855502d6 0xae411e81c7000a 0x244040804510d6) (w 0x47c002803707ba 0x38b477b4037802e 0x1a841984045997a 0x8ac1168d4303da)) (q (w 0x1dec3a987071122 0x139c77387a30f36 0x4b409582c30af6 0x13e14f806d0bf6) (w 0x175c007817d0915 0x2eb44ce81c7147e 0x17ec4348d5d0232 0x13a203cc86b10b6)))) (q (q (q (w 0x1a042ff86fb1d3e 0x221c35e86c1020a 0x1f7c3ee88911e0e 0x11dc2a085551842) (w 0x17e418c8c7e80f7 0x20623c806d0766 0x22e44ce8b8f1a71 0x20c4412877b0e0e)) (q (w 0x2e3c198408b8d7a 0x1d3c7eb4093933a 0xba43b2876b1172 0x39fc03381cd020a) (w 0x15f42a985430f52 0x1d94111899c814f 0x17ec2248a851216 0xa6c70e8e98819f))) (q (q (w 0x1d7403381cd020a 0x1ea43be86a51cfe 0x154c2a180cf014e 0x1c2fd8863002e) (w 0x29e42d8037036a 0x1dec38388b90125 0x29c61087e90fba 0xdc42d857d036a)) (q (w 0x1c43180170256 0x24c022886e8127 0x5c08f8005036e 0x1c4368a2710d6) (w 0x185c25a89b08127 0x20a44348713069a 0x21ac003886310de 0x1182053c11f10b6))))))) (q (q (q (q (q (q (w 0x6dc1b2830d1192 0x47c0538da30ac2 0x29e0028007144e 0x31cc66c871306e9) (w 0x21b40498853014e 0x1e2049c017023e 0x69c42280af1e96 0x3142ba804f0346)) (q (w 0x216c08f88690766 0x13e003886310d6 0x3cec0e68a6b0f35 0x139c6fb87891cfe) (w 0x328c4d6840e80f3 0x3d2c07380790822 0x2c2ba88450346 0x17ec23b811f00f6))) (q (q (w 0x4b409582f910b6 0x1c43185cf0972 0x140db886b009e 0x1bd2027c55506da) (w 0x13c430851514b6 0x9443781b70aaa 0xdc00b811f000a 0x218c43585ab10b6)) (q (w 0x312012c093000e 0x216c43489530aea 0x14b4464404f90d6 0x297c26e88e5034e) (w 0x44c0b5807f0052 0x3b0c0278213001e 0xd9c47a8133036e 0x155447b86970d22)))) (q (q (q (w 0xa428a80a48053 0x30c0998367036e 0x218c049802510a6 0x47c2d58005000e) (w 0x215c0644025802e 0x1a740458005036e 0x4b4095886f0afa 0x140db885710da)) (q (w 0x202014c00710c6 0xc9443481a30aea 0xaf45f28c2d108a 0xa4493836d13b6) (w 0x216c08f8005036e 0x21b2014c00710c6 0x11e405c404f9b9e 0x214c2aa804e80f3))) (q (q (w 0x5c01b80250052 0x17e4557407b800a 0x92c18d871c8103 0x1c4c25587ad1006) (w 0x20443489770c66 0xd4c238831103d6 0x303413d8e471fda 0x20bc45c87e510f2)) (q (w 0x1a7403d86bd104a 0x14437857d009e 0x1c431885b023e 0x9401488530caa) (w 0x1e2027c017006e 0x21142ba886900da 0x1a440f586e70da6 0x23dc47a8367010a))))) (q (q (q (q (w 0x940148853009e 0x14003886310b6 0x5e01b8017023e 0x1c451388d1010d) (w 0x2b41ee886310da 0x5e00b8005000e 0x3994198810505c9 0x203c1aa89eb049e)) (q (w 0x1dec38388871002 0x1fa43ee87e31156 0x1f72012c2c30afa 0x150c2dc877d0892) (w 0x15f40c78dc30aa6 0xbfc757402988ee 0x260411489ef0722 0x1d7419886f900ce))) (q (q (w 0x203c5c7824f0ebe 0x1dec3a988b912fe 0x1fa43ee87e10fc6 0x17ec23b857d1c92) (w 0xde096812b036a 0x154c2a1835704bd 0xcd419d8029031e 0xa600b84770afa)) (q (w 0x216c43580410009 0x106003886310de 0x216c02080b510d9 0x21b419f80168083) (w 0x218a01dc0410076 0x216c43780070052 0x392401b80248053 0x1c43180170052)))) (q (q (q (w 0x21bc0da85fb08ee 0x96435885b0076 0x6dc01288571ed1 0x12012c017000a) (w 0x214c00b83331f0e 0x47c0664025804a 0xdb47a08985008a 0x1c5138005036e)) (q (w 0x193442d80050062 0x289c00b833316be 0x32ec012886d000e 0x1c4368a2716be) (w 0xcfc01280170666 0x21b45138003002e 0xe00b833f000e 0x40b200bc07f1315))) (q (q (w 0x143c0e188bd02f2 0xc012c86500ee 0x1cc4314029800a 0xbc4368107000e) (w 0x1a2018c00310ca 0x21bc0e180750b32 0x1401488610062 0xa60018865005e)) (q (w 0x1154012831f0279 0xc8c1a8826304d6 0xae41c5802f1afa 0xc43280050052) (w 0x218401c8070804b 0x3a404b840e8053 0xc60b681a319c6 0x19b435e90331291)))))) (q (q (q (q (q (w 0x20c40e684e50cd6 0x375c051888b101e 0x11ec3b2876b0e0e 0xcfc4228c8f053e) (w 0x5bc076810d002e 0x1c431850f003a 0x140e180250bf6 0x2194017886d0d3a)) (q (w 0x219401789f50006 0x214c161885b0006 0xcb200ec86f10d6 0x1400188650a1e) (w 0x218c014801d006f 0x7642982c3000e 0x267464780f509c9 0x20c4412877b0e0e))) (q (q (w 0xcfc523853d0d7a 0x1a74012800710c6 0xc432850f0022 0x2194017886d000a) (w 0xb0c45e89f50006 0x2194017800510a6 0xdc05040398006 0x21bc017886d10a6)) (q (w 0x219400e886b0072 0x2adc1de401d8006 0x143c0e180379276 0xe6002800310ca) (w 0xc43281b90009 0xa401c801c8077 0x1c43188530586 0x70c1b280a4803b)))) (q (q (q (w 0x140018865003a 0x1a4c56d8af48053 0x291c0138b390a7a 0x11ec01487e70752) (w 0x21b400b8845053e 0x70c01780990f82 0x216c01285fb003a 0x1400188650a1e)) (q (w 0x5e435886110de 0x2bc78083451191 0x2f46718dd0804f 0x17046578027155a) (w 0x6e40d181a70a1e 0x1abc01840278272 0x158c77e8ec3155a 0x69c04e80271d52))) (q (q (w 0x4e42cc837703fe 0x143c01280070372 0xc4328005002e 0x218c16d8861003a) (w 0xb6c4304017800e 0x1400388630a1e 0x218401b800310ca 0x5c003886305b6)) (q (w 0x1400188650076 0x762b28a26802f 0x96521806510c1 0x5c2898ab110da) (w 0x9e0018865000a 0xc43280250009 0x10c5134025802e 0x5c003802510da))))) (q (q (q (q (w 0x290c513402990de 0xa2c1a783628063 0x6e409c85c11a9a 0x219400280170a26) (w 0xa601488530006 0x292013c02710dd 0xd940b78d53129e 0x6e42cb80378272)) (q (w 0x219400280170a26 0xa401388530006 0x33146a080a4804f 0x165c0e1813906ca) (w 0x9442981c3006e 0x1c013801d10da 0x219400280170a26 0xc200ec86f0006))) (q (q (w 0xc4328017000e 0xe342004025800a 0x15645288941098e 0x290c43084a5020e) (w 0x144c012886d067e 0x219424b800710c6 0x1400e808d0006 0x144c1964007802e)) (q (w 0xc4328005002e 0xa1c0d44003800e 0x1754157861c800b 0x3d4444f4007847a) (w 0x368200bc6211172 0x6bc22c401d8112 0x189c2bf86d6804b 0xa62ba8cd2804f)))) (q (q (q (w 0x32e2018c59315b1 0x334c007403786da 0x2f6c234877c8073 0xdfa01dc8671696) (w 0x372406d4041865e 0xc00440438a0e 0x924001846c8013 0x3ebc1b7834b0916)) (q (w 0x11600185cf18b6 0x1c4918ae1001d 0x5241a584311a12 0xc22f85cf18ba) (w 0x82c57080c0809f 0xea47e4803880cb 0x13440ce4039895e 0x43c08b800f1b46))) (q (q (w 0xc02540678006 0x8cc2ba825c8097 0x17f415282031406 0x1a4450784b50492) (w 0x117c3b382ef059e 0x2442340698006 0x1ce08b8a6880db 0x21bc310806700d1)) (q (w 0x12bc43483e1089a 0x216c025886b08ee 0xbdc08b800f0326 0xc22f87671432) (w 0x45c0d7800f00ca 0x1d9c50c8ae705ee 0xc036845f10da 0x3c1d18c588097)))))))) (q (q (q (q (q (q (q (w 0x26d42808dc1021e 0x12bc02588651b3a 0x13fa025c00310da 0x190433c81db16e2) (w 0x3dac60981e30492 0x24746d1868d061e 0x3e2448d8bd10742 0xc3b384af0c12)) (q (w 0x2d8c45c801880cb 0x665df843d0e92 0x35dc0a58b6109fd 0xc25786951f6e) (w 0x154c4098dc480cf 0x28cc72780250af2 0x286403382f501da 0xec41db8019038e))) (q (q (w 0x7d414d87a1075a 0x15431087670166 0x21a403785fb08ee 0xbc432806510d6) (w 0x24423803f10b6 0x66001886d0096 0xc5c481e70105 0x21940d78018804b)) (q (w 0x211c0128853005e 0x69200cc86d0012 0x60405d88450376 0x368c46682490016) (w 0x1374361853d0ac2 0xbd401c8b61059e 0x1d9c2578a191aee 0xbc432803f10b6)))) (q (q (q (w 0xf5a005c0030b9e 0x5f401c40259b46 0x945ca859d129a 0x79c5b890271b46) (w 0x2e00184af0016 0x45c5198029001d 0x12bc00580ed021e 0xfc42d806510d6)) (q (w 0x6bc001802f10ca 0x211c01788650032 0x7f4436804b0012 0x15f4437400b90da) (w 0x14f43f488e70b72 0x6bc30d8cfb0e56 0x214c07684770252 0x2dc1ad82f710d6))) (q (q (w 0x1d9c01f885b08be 0x66001802f10ca 0x6e3048f890035 0x21a4094803310a5) (w 0x11dc2be882911d2 0x212c43440258006 0x3d0411d898510a6 0x21bc3268b5f197a)) (q (w 0x6c43581af004a 0xbc43285190032 0xfc42d88630ece 0x2c004884710da) (w 0xc41a400b8006 0x6e16880ea8033 0xa62cb858d0421 0xbe00181e7147d))))) (q (q (q (q (w 0xc1c18181ed1d45 0x12e16883c48073 0x25202ac00300e5 0xa1c5b88b6117d2) (w 0x8f4123836903aa 0xae403582350f7a 0xfc036815305f2 0xc022845f017e)) (q (w 0x15e425b404590d6 0x23ac316889f0cc6 0xf62032c69d0c42 0x86c1d682a117d2) (w 0xf8408f836d0b4a 0xb047b1406790b6 0x3b415b82f30466 0x58c0af80591cf6))) (q (q (w 0x3f14032886f00ce 0x224445c897f101e 0x1f843f1877b0e56 0x324c3f487df0fba) (w 0xf8443481af0aaa 0x11432a8477009e 0x1b400586b510ca 0xc01f885b08be)) (q (w 0x116022886280cf 0x1a64378b711b6d 0x72a018c11f0061 0xd4c46f859316e2) (w 0x14435d40738b56 0xbbc62683330d7a 0xc0c16086870592 0x7e43bd88910fee)))) (q (q (q (w 0x27e441f88371072 0x18840188073113e 0x21a409b886f0d3a 0x11432a804f07c2) (w 0x218c033850100aa 0x216c22f800b0d6a 0x12a018c003007e 0x3ba411a40458006)) (q (w 0x11415c87bd047a 0x2eea025c00308be 0x16401a404f88f6 0x1c843cc816307b2) (w 0x21bc2ba86e8806b 0x5c1be83530c3e 0xd44438a4114ee 0x21a41d988f103d6))) (q (q (w 0x4a4270885b07c2 0x10c45708006806b 0x173c62e834b1f6e 0x117c022800b0d6a) (w 0xac411940078006 0x23c442281eb056e 0x21a401a83b3035a 0x114435800707c2)) (q (w 0xfc42d80310096 0xc036800b08be 0x3eb45ee8a20800f 0x544aa87510fca) (w 0x6bc037816513ee 0x5600185f903ea 0x93423c87630545 0x2efc11585bb0076)))))) (q (q (q (q (q (w 0x22e43a787e900be 0x1c84393872b128e 0x17e40fa81af00de 0xc400a81628063) (w 0x562aa81af00de 0x103c245868d01c9 0x32ec47790411a76 0x54437800306da)) (q (w 0x216c036800b10d6 0x560018007007e 0x7c5b187530e81 0x284c41187e9076e) (w 0x5423b89c71abe 0x216c03781f50bf2 0x1b40d7803f000e 0x56001800b0aaa))) (q (q (w 0x854356859b0dd5 0x3a00fc4f10c6e 0x167466987d90036 0x173c25784f1005e) (w 0x9c51a401b8006 0x3e439588b91456 0x393c3f487dd01de 0x21ac2fd89c71abe)) (q (w 0x216c037869d0036 0x1b40d7803f000e 0x54434800b0aaa 0x86a00dc00310c6) (w 0xeb43958163023e 0x17ec4e38d5f0fd2 0x6c437801f10d6 0x6bc2aa801510d2)))) (q (q (q (w 0x216c03782f90016 0x218c0368007007e 0x3d9443540158006 0x140434e80730806) (w 0x216c2fc81f50bba 0xfc003800b00d2 0x54432850100aa 0x1f6200dc00310c6)) (q (w 0x3aa405484d90ace 0x140400d8869152a 0x218c257801510ca 0x155444740158006) (w 0x104207401b835e 0x18e41248ea91946 0x222c44380c70c76 0xa462d85cf0e42))) (q (q (w 0x212c434801b10ca 0x5401f885b000e 0x7e001800b00da 0x211424d80231781) (w 0x2194094801f19b6 0x21a462d88cd0036 0xfc42d80151096 0xc005806d000e)) (q (w 0x6c43288df011e 0x216c003884b10d2 0x2c0368015007e 0x21a427080210006) (w 0x1c03680151096 0x6e001803f10b6 0x13a00fc1af0049 0x3b4c01c4021835a))))) (q (q (q (q (w 0x25e450f40238efa 0x8c125829b0c3a 0x222c443859513ae 0x58c5dd872108e6) (w 0x17ec0378a850252 0x962e78991071a 0x17fc23987a50019 0x2d944eb898c801b)) (q (w 0x398a013c88b110e 0x1e643608e3f0cbe 0x3401388250e92 0x3e40c4818d0316) (w 0x1bc542812901de 0x11cc011400d8bf6 0x16543cf89d71cc6 0x1c9c14d888b110e))) (q (q (w 0x345438ba50e42 0x17ec0378a850252 0x3c04d8ff4801b 0x342430e8a1904c2) (w 0x340e385d519e6 0xe340108845004a 0x138435a802f1322 0x17ec42588690b9e)) (q (w 0x2adc09488df0d9e 0x7c432806f01e2 0x5400d886b0016 0x1b4003803f10b6) (w 0xe44011400d8006 0x864eb89590596 0x2a42e084a31ac9 0x102c01685630926)))) (q (q (q (w 0x1b543f640238812 0x361c30183910cc6 0x3c7c01083551a8a 0x1bc542809f113a) (w 0x8609489d70bf6 0xd4c466824b0071 0x2ac3be8047034e 0x2adc010846708e6)) (q (w 0x207c42280af0046 0x1d3c3cf880f13ae 0x1c9c44588871172 0x45c543800f0e42) (w 0x237c00680ed021e 0x1bc542801f10ca 0x2c00d886b0bf6 0x5442d8129000e))) (q (q (w 0x36001806d007e 0x71482b8023074d 0x207c4228d3510ca 0x1d3c3cf880f0fd2) (w 0x1c84393872b110e 0x212c434806f02c6 0x2c00d886b0bf6 0x5442d8129000e)) (q (w 0x34437806d007e 0x38c196400b8006 0x21bc00581af10ca 0x544258869001a) (w 0x1b4003803f10b6 0x203c03240078006 0x1f8c422829d1172 0x34d41488c510fba))))))) (q (q (q (q (q (q (w 0x21940d7855508ee 0x2e001886b0c42 0xc00380cb10a5 0x360a2800e800f) (w 0x3e0a00ac88b1bcd 0x3c6c7de401b8ece 0x21b44e18862803f 0xc003886100e2)) (q (w 0x6e001801a8043 0x8645b880dd0009 0x2bb403e801d2022 0x8d42028b610b9e) (w 0xae479989dd047a 0x21b4003886108be 0x10d2002c0030036 0x153c39180130682))) (q (q (w 0x5a41244013835e 0x19f4305860d081e 0x6ec24c8485055a 0x35ac02c8845057a) (w 0x6c2b681af02ca 0x1b40a988611e5e 0x4c00385ab10d6 0x6c436869d000a)) (q (w 0x784431854f10d6 0x1b40a98f2f035e 0x21a2002c00710c2 0xb640e3845f087a) (w 0x6e00180070866 0x1640248a9b188d 0x8f411a86930b9e 0xc22f82b913ba)))) (q (q (q (w 0x21b434e8013173a 0x1442d851b0036 0x21ac2d581e110c6 0x218479781af0a9e) (w 0x1b44298153000e 0x410415a8452800b 0x218c09482748027 0x1b442981af0026)) (q (w 0x2184435800510de 0x2d344314013800e 0x1ac8088da51936 0x8d4024805310d2) (w 0x117c15c8427047a 0x216c003886110a6 0x1c247de401b8006 0x1c8c22088f91516))) (q (q (w 0x2e7403788751426 0x84009885b0036 0x153c435800510de 0x1c4308f2f035e) (w 0x16036885302a6 0xccc3b386c110d9 0xd2c2ed8ae70bfa 0x23e44488c99071a)) (q (w 0x153c4228f710fbe 0x117c003886108a2 0x4e002806d0006 0x3cbc2a7903509a9) (w 0xc0a9800710c2 0x4e002806d0026 0x153c0d78fdd188d 0xbbc0768697164a))))) (q (q (q (q (w 0x19543b3835f05ee 0x16ac03681530a36 0x14009885b08ee 0x2184038886310da) (w 0x6e001845f000e 0x1bc797854f0099 0x218403681530036 0x14009885b000e)) (q (w 0x22444a3841c8037 0x1f7443185a511f2 0x400c6d2886f0fbe 0x21a41f08f2f0016) (w 0x54c28d865506be 0x218442d854d0b56 0x3ec2005c003000e 0x54c005806f1e5e))) (q (q (w 0x21842a6885b08ee 0x14009801b000e 0xbc2002c06d10a6 0xc17a400b8006) (w 0x6e00182d08027 0x74a010c0030599 0xc0f340238006 0x9e0018ae6804b)) (q (w 0x279a014c0031691 0xc6d8402d8006 0xc60018328805f 0xca01ac0030d7d) (w 0xc15940338006 0xee00189aa8073 0x117a01fc00304ad 0xc15540418006)))) (q (q (q (w 0x11e0018438808b 0x2192001c00306bd 0x1747854049800a 0x1d743ac83b10df2) (w 0x64024404b9ece 0xe4c60c404d90d6 0x13247e286890952 0x156447c8891182a)) (q (w 0xccc01385d4809f 0x14635c86bd0bfa 0x72029c0d910d9 0x15d45b5823f028a) (w 0x10402985071cde 0x76024804d10d2 0x7441b889100a1 0x2184029869d0ab2))) (q (q (w 0x760248041000e 0xeac22d8333004d 0x14c02440279122 0xfa42e58c4480a3) (w 0x11ac1d88c4d0056 0x203c41c87f712fe 0xadc1ed402b9076 0x1af41998381093e)) (q (w 0x1efc4a0880f105e 0x1442029c3530d3a 0x1fec4a389d31012 0x149423583b1189a) (w 0x2a2c2648685071e 0x237c797855900a6 0x2ea436c8e6f06ae 0x1a7431084e1000a)))))) (q (q (q (q (q (w 0x218402683e100a2 0x7442d8153000e 0x402a029c06d10d2 0x7a02acf671b0e) (w 0x21f460384070ab2 0x23e444880270fee 0x14c41b88390056 0x216c31083e100a2)) (q (w 0x1c00e886110d2 0x760368041009a 0x1c00e80430005 0x124367804d0caa) (w 0x7e0908e5e803b 0x179a013c04310b5 0x251c660801502e2 0x12a4263402b8c42))) (q (q (w 0x16c03183950df2 0xbc008800c8087 0xac3a487b90086 0x17fc3c787970e7a) (w 0x1ae43af875d0e36 0xd5c1aa84e11f8a 0x141c34e81f513f2 0x54c7978b6b0b26)) (q (w 0x1b42fb86210ab2 0x144026885b003a 0x36003804910c2 0x20946f489470739) (w 0x216c2838593001a 0x1342fb862103ea 0x21a2006c01d0092 0x13432a800d004e)))) (q (q (q (w 0x13a006c0490d9e 0x71c5df874b1e5e 0x4a013c847009a 0x355421880351d0a) (w 0xeb401385d70baa 0x178c2f3811f0b96 0x1c4458947002a 0x1342fd83dd0caa)) (q (w 0x1322009c00903ea 0x41c981010096 0xa6c75d873f0046 0x1ee400f8bbf14ea) (w 0x4c39087490f32 0x242c9884700de 0x18840fa800710c2 0x21a47c7835706aa))) (q (q (w 0x14434e800d0bf6 0x6026801d0092 0x3f1432b80571cc9 0x17ec79785590d72) (w 0x4e0048847009a 0xfb41c78f2f0a49 0x14415890312fe 0x211c037804d0bf6)) (q (w 0x15645b740238012 0xeb401180278026 0x21e430f86270be6 0x1a742708b33167a) (w 0x1440038861009a 0x2442385cf001a 0x7ac45c888b0002 0x614512402b803a))))) (q (q (q (q (w 0x12a437b8559153e 0x1a7400e80131e5e 0x34004884700a2 0xbfc1aa800710c2) (w 0x1f42009c02b05f6 0xfb471484bd0f66 0x20ac395897f02c2 0x17cc1d680131062)) (q (w 0x17ec028869d0c3e 0x21842e785dd009a 0x24423806f000e 0x7cc0f5800d0002) (w 0xac17d82ff003a 0x11ac2228b968027 0x23e43cf887d0a4a 0x17ec0b087230e4e))) (q (q (w 0x12ec35c403580de 0x39943d98601102a 0xd408080f31c52 0x3f40b0404383e6) (w 0x1b5c02188310e56 0xd5417f82fb0026 0x1a7427080050056 0x21842ee804d00a2)) (q (w 0x24423806f000e 0x22e4006801d0002 0x29d432d83488027 0x1f0c3df87530f3e) (w 0xae2fd8393098a 0x1d7475e86010d71 0xaa021c6f90de6 0xf04011402b8202)))) (q (q (q (w 0xac37880430f22 0x189c09286890592 0x21e478e83070602 0x742708b33167a) (w 0x1774028804d0d3a 0x340008009108e 0x22e4445800710c2 0x6c00740238026)) (q (w 0x68c007ccd30a72 0x440158b710946 0x48409280428037 0x29d414d8f668057) (w 0x1c9c47c874f0986 0x3cbc03781610e46 0x13401583050d12 0xba015c009108e))) (q (q (w 0x1d4c53a804b9da2 0x189c00d802b1062 0x14434e86b50d9e 0x21842e7804d0bf6) (w 0x24423806f000e 0x1446f800d003a 0x222c02480010b26 0xd5c1aa83530026)) (q (w 0x3aec4f4401b8046 0x205426287930f86 0x13c251800e809f 0x2dc401a81a305fa) (w 0x1b3c00883930202 0x17742fd86b509c2 0x1bc00388610b9e 0x3400e8009108e))))))))) (q (q (q (q (q (q (w 0x42c9800511be 0xd541a980130092 0x22e400d86d70046 0x3e02680510d3a) (w 0x204c114803f0cc5 0xfbc3d189d30ea6 0x3c015846b088a 0x1bc00388610bf6)) (q (w 0x3400e8009108e 0xd5c1aa80131116 0x22e400d86d70046 0x3e02680510d3a) (w 0xd2473a84730a49 0x1cfc01783930202 0x240c4bf8a751d76 0x3c418882b0ea6))) (q (q (w 0x8c1aa801b0dae 0x138400288b90026 0x1342fd80510d3a 0x211c037800710c2) (w 0x3e006801d0012 0x13245da846b00a9 0x461c981010692 0x44732846f0085)) (q (w 0x4e0f681f30bf6 0x4041f68f910989 0x11ac72d401b8726 0x1ed4251881909fe) (w 0x47c00d86f90f66 0x20fc41b877b0606 0x1bc2fd869d167a 0x9c00982c906aa)))) (q (q (q (w 0x1ee42c985dd03e6 0xfc4390801f1012 0x1a7400788250f32 0x144003804910c2) (w 0x4004884700de 0x74026800d0bf6 0x380425f803c8003 0x38e435c8e63172e)) (q (w 0x1a7431386590cb6 0x4402540138bf6 0x29d414b806f0bf6 0xd544c48ba88023) (w 0x29d400980110592 0x1ee4404801f0002 0x209439087490f32 0x24423806f001e))) (q (q (w 0x14434e8861001a 0x60268007003a 0x2182006c091008d 0x34423400f800e) (w 0x46024885b001b 0x114442285590d65 0x216c009c1290082 0x40bd801110c6)) (q (w 0x67a008c00f000e 0x5600a801b8f72 0x2cf41d6861f07ed 0x222c45c8a41060e) (w 0x2442381290036 0x44007817b10c6 0x3b5a008c0070002 0x221c15d89d71b0e))))) (q (q (q (q (w 0x211c09484a50d3a 0x3c0bd88630012 0xd540038001009a 0x211c00d801106ae) (w 0x400788630012 0x361c02a86b8801f 0x7e41aa88251012 0x2b3470a8581002e)) (q (w 0x1884068844f0766 0x1a74001886907c2 0x2184094886d094a 0x1c0368863144e) (w 0xf74000804d0caa 0x44314003801e 0x419588608003 0x1c007800300da))) (q (q (w 0x21bc283832c8003 0x4002886510b6 0x4c006400390c6 0xc038886510b6) (w 0xe0038861000a 0x219443187f110dd 0xcb2006c001000a 0x219443780090a2e)) (q (w 0xc1ee800d09c2 0xe0038001000a 0x1844ee802516e1 0x22645b8892a8013) (w 0xe9c669803903ca 0x1a3c34d80090162 0xdc1b68aa10d1a 0x2184797855911be)))) (q (q (q (w 0x21b42c8806d02a6 0x4432886f0062 0x14003804d0caa 0xdc30f80148013) (w 0x218443481f50bee 0x1b443181290006 0x4432800910de 0xe0038005009a)) (q (w 0xe9c28b839b14c9 0x173c196836d0162 0x2443785990006 0x1c036815310ca) (w 0x64298001000a 0x5544374003808a 0xccc005400590ca 0x7842a689cd01da))) (q (q (w 0x1a7400080210afa 0xa4431400980e2 0x22005c00105f2 0x1b400c8865035e) (w 0x2600388610016 0xb46e689ed16ed 0x17fc3a988b90e8e 0x1ee419983390682)) (q (w 0x67c54f8ed70f86 0x21ac2fb8005037e 0xc367869d0012 0x5ec000803310d2) (w 0x2184252806d09c2 0x31da001c00b000e 0x3cbc2ac8a9d0aea 0x5ec001886f10aa)))))) (w 0x2c270803b10c2 0x84003806d02a6 0x2 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h32 h44 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u124 := (R (R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3958 u60 60) u78 78) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2612791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3816,(R u1 Z3 1),(R u1 Z3 1)⟩,Z967,(R Z1870 u116 116),Z2768⟩,⟨Z179,(R u85 Z1158 85),Z2042,(R u57 Z2924 57)⟩,⟨Z474,(R (R Z1363 u28 28) u59 59),Z2250,Z3333⟩,⟨(R (R Z669 u69 69) u78 78),(R u96 (R Z1653 u92 92) 96),Z2394,Z3609⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,Z995,(R u37 Z1913 37),Z2811⟩,⟨(R Z270 u5 5),(R Z1203 u32 32),Z2061,(R u57 Z3112 57)⟩,⟨Z515,Z1470,(R u37 Z2284 37),Z3432⟩,⟨(R u79 Z772 79),(R u114 Z1754 114),Z2425,Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3906,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1960 37),Z2842⟩,⟨Z378,Z1235,(R (R Z2138 u44 44) u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨Z548,(R u14 Z1520 14),Z2332,Z3495⟩,⟨(R u96 Z820 96),(R Z1791 u33 33),Z2483,Z3713⟩⟩,⟨⟨⟨Z152,(R (R Z4121 u60 60) u124 124),Z152,Z152⟩,(R u85 Z1106 85),(R u101 Z1999 101),Z2878⟩,⟨(R u65 Z441 65),(R (R Z1310 u28 28) u58 58),Z2170,Z3252⟩,⟨(R (R Z589 u28 28) u44 44),(R u96 Z1583 96),Z2361,Z3545⟩,⟨Z926,Z1822,(R Z2615 u59 59),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,(R u65 Z19 65),(R u65 Z19 65)⟩,Z971,(R u101 Z1889 101),(R u114 Z2790 114)⟩,⟨Z183,(R u85 Z1168 85),Z2046,(R u57 Z2928 57)⟩,⟨Z479,Z1381,Z2256,Z3341⟩,⟨(R u14 Z682 14),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z2409,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3875,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1013 u28 28),(R u101 Z1933 101),Z2815⟩,⟨(R (R Z297 u69 69) u78 78),(R u96 Z1216 96),(R u57 Z2074 57),(R u121 Z3137 121)⟩,⟨Z522,(R u85 Z1487 85),(R u37 Z2296 37),Z3437⟩,⟨(R u79 Z776 79),(R u114 Z1758 114),Z2429,Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4022,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1971 37),Z2852⟩,⟨Z401,(R u57 Z1248 57),(R (R Z2143 u44 44) u58 58),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u79 Z555 79),(R u96 Z1537 96),(R u14 Z2339 14),Z3508⟩,⟨Z894,Z1799,(R Z2487 u128 128),Z3719⟩⟩,⟨⟨⟨Z158,(R (R Z4151 u60 60) u124 124),Z158,Z158⟩,(R u85 Z1110 85),Z2016,(R Z2883 u64 64)⟩,⟨(R u65 Z450 65),(R (R Z1314 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R (R Z3262 u123 123) u128 128)⟩,⟨Z604,(R u96 (R u79 Z1587 79) 96),Z2372,Z3566⟩,⟨(R Z930 u81 81),(R Z1839 u44 44),Z2639,Z3764⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,Z981,Z1905,Z2794⟩,⟨Z187,Z1180,Z2051,(R u121 Z2941 121)⟩,⟨Z499,(R (R Z1392 u92 92) u123 123),Z2264,Z3380⟩,⟨(R u14 Z688 14),Z1725,Z2414,Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3879,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u101 Z1937 101),Z2826⟩,⟨Z332,Z1220,(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨(R u79 Z539 79),Z1496,(R u101 Z2311 101),Z3449⟩,⟨(R u14 Z792 14),Z1771,(R (R Z2456 u44 44) u64 64),Z3675⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4047 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1080 21),(R u101 Z1985 101),(R Z2856 u117 117)⟩,⟨Z405,(R u121 Z1271 121),Z2156,Z3225⟩,⟨Z562,(R Z1551 u78 78),Z2343,Z3514⟩,⟨(R (R Z906 u17 17) u50 50),Z1809,(R u114 Z2574 114),Z3733⟩⟩,⟨⟨Z163,(R u21 Z1130 21),Z2022,Z2889⟩,⟨Z462,(R (R Z1337 u92 92) u122 122),Z2197,Z3319⟩,⟨(R Z615 u92 92),(R u79 Z1595 79),(R Z2380 u78 78),Z3572⟩,⟨Z943,(R Z1844 u44 44),(R (R Z2645 u116 116) u123 123),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3837,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z988 u81 81),(R u37 Z1909 37),(R u114 Z2798 114)⟩,⟨Z191,Z1194,Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z506 u78 78),(R u21 Z1456 21),(R Z2274 u124 124),Z3401⟩,⟨(R u14 Z694 14),Z1749,(R u79 Z2418 79),Z3652⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1941 101),Z2838⟩,⟨(R u79 Z344 79),(R u96 Z1226 96),Z2117,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u79 Z544 79),(R u14 Z1510 14),(R u101 Z2322 101),Z3456⟩,⟨(R u79 Z810 79),Z1782,(R (R Z2460 u44 44) u64 64),Z3707⟩⟩,⟨⟨⟨Z141,Z4110,Z141,Z141⟩,(R u21 Z1085 21),(R u101 Z1995 101),Z2863⟩,⟨Z429,(R Z1282 u81 81),(R Z2166 u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨Z576,(R (R Z1574 u15 15) u32 32),(R u14 Z2348 14),Z3521⟩,⟨(R u114 Z922 114),(R Z1815 u97 97),(R (R u114 Z2592 114) u122 122),Z3752⟩⟩,⟨⟨Z175,(R u21 Z1142 21),Z2029,(R Z2909 u128 128)⟩,⟨(R u14 Z470 14),Z1341,(R Z2219 u123 123),Z3325⟩,⟨(R (R Z644 u5 5) u15 15),(R u79 Z1599 79),Z2385,Z3578⟩,⟨Z954,Z1866,Z2657,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,Z968,(R u37 Z1875 37),Z2769⟩,⟨Z180,(R u85 Z1159 85),Z2043,(R u57 Z2925 57)⟩,⟨Z475,(R (R Z1364 u28 28) u59 59),Z2251,Z3335⟩,⟨(R u14 Z672 14),(R (R u96 (R Z1654 u92 92) 96) u128 128),Z2399,Z3610⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1001,(R u37 Z1915 37),Z2812⟩,⟨Z286,(R Z1206 u32 32),Z2064,(R u57 Z3117 57)⟩,⟨Z516,(R u85 Z1475 85),(R u37 Z2285 37),Z3433⟩,⟨(R u79 Z773 79),(R u114 Z1755 114),(R u79 Z2426 79),Z3660⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3907,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1060 85),(R u37 Z1961 37),Z2849⟩,⟨Z379,(R u57 Z1239 57),(R (R Z2140 u44 44) u58 58),Z3193⟩,⟨(R u79 Z550 79),(R u96 Z1527 96),(R u14 Z2333 14),Z3501⟩,⟨(R u96 Z822 96),Z1796,(R Z2484 u128 128),Z3715⟩⟩,⟨⟨⟨Z155,(R (R Z4130 u60 60) u124 124),Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z2000 101),(R Z2880 u64 64)⟩,⟨(R u65 Z446 65),(R (R Z1311 u28 28) u58 58),Z2181,(R (R Z3258 u123 123) u128 128)⟩,⟨(R (R Z590 u28 28) u44 44),(R u96 Z1584 96),Z2366,Z3550⟩,⟨(R u114 Z927 114),Z1824,(R Z2616 u59 59),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z972,(R u101 Z1891 101),(R u114 Z2791 114)⟩,⟨Z184,(R u85 Z1169 85),Z2048,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z488,(R (R Z1389 u92 92) u123 123),Z2258,Z3351⟩,⟨(R u14 Z683 14),(R (R u96 (R Z1658 u92 92) 96) u128 128),Z2411,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3876,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1014 u28 28),(R u101 Z1934 101),Z2816⟩,⟨(R (R Z298 u69 69) u78 78),(R u96 Z1217 96),(R u57 Z2076 57),(R u121 Z3138 121)⟩,⟨Z528,(R u85 Z1488 85),Z2299,Z3439⟩,⟨Z777,(R Z1760 u97 97),Z2435,Z3666⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u37 Z1972 37),(R Z2853 u117 117)⟩,⟨Z402,(R u57 Z1251 57),Z2147,(R Z3209 u122 122)⟩,⟨(R u79 Z556 79),(R u96 Z1539 96),Z2340,Z3509⟩,⟨Z895,Z1800,Z2488,Z3721⟩⟩,⟨⟨⟨Z159,(R (R Z4162 u60 60) u124 124),Z159,Z159⟩,(R u85 Z1111 85),Z2017,(R Z2884 u64 64)⟩,⟨Z455,Z1319,(R (R Z2193 u44 44) u59 59),(R Z3263 u123 123)⟩,⟨(R Z612 u92 92),(R u96 Z1588 96),(R Z2377 u78 78),Z3568⟩,⟨Z936,(R Z1840 u44 44),(R (R Z2641 u116 116) u123 123),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3831,(R u1 Z36 1),(R u1 Z36 1)⟩,Z982,(R u37 Z1906 37),Z2795⟩,⟨Z188,Z1182,Z2052,(R u121 Z2942 121)⟩,⟨Z500,(R Z1393 u123 123),Z2267,Z3390⟩,⟨(R u14 Z689 14),Z1727,(R u79 Z2415 79),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),(R u101 Z1938 101),(R Z2829 u53 53)⟩,⟨(R u79 Z334 79),(R u96 Z1222 96),(R u121 Z2100 121),(R Z3155 u117 117)⟩,⟨Z541,Z1500,(R u101 Z2316 101),Z3451⟩,⟨Z795,Z1773,(R Z2457 u44 44),Z3677⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4062 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1081 21),(R u101 Z1986 101),(R Z2858 u117 117)⟩,⟨Z406,(R u121 Z1274 121),Z2158,Z3227⟩,⟨Z565,Z1553,(R u14 Z2344 14),Z3515⟩,⟨(R (R Z908 u17 17) u50 50),Z1811,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3735⟩⟩,⟨⟨Z172,(R u21 Z1131 21),Z2023,(R (R Z2906 u116 116) u128 128)⟩,⟨Z463,(R (R Z1338 u92 92) u122 122),Z2200,Z3321⟩,⟨(R Z616 u92 92),(R u79 Z1596 79),(R Z2381 u78 78),Z3574⟩,⟨Z944,Z1853,(R Z2646 u123 123),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3840,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,(R u37 Z1910 37),Z2799⟩,⟨Z247,Z1195,Z2057,Z3105⟩,⟨(R Z507 u78 78),(R u21 Z1461 21),(R Z2275 u124 124),Z3408⟩,⟨(R u14 Z697 14),(R u114 Z1750 114),Z2420,Z3653⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3884,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1040 u92 92) u116 116),Z1957,Z2839⟩,⟨(R u79 Z346 79),Z1227,Z2124,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u79 Z545 79),(R u14 Z1517 14),Z2325,Z3458⟩,⟨(R u96 (R u79 Z811 79) 96),Z1785,(R (R Z2461 u44 44) u64 64),Z3708⟩⟩,⟨⟨⟨Z149,(R (R Z4111 u60 60) u124 124),Z149,Z149⟩,(R u85 Z1103 85),(R u101 Z1996 101),Z2869⟩,⟨(R u65 Z434 65),Z1288,(R Z2167 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z586 u28 28),(R (R Z1577 u15 15) u32 32),(R u14 Z2349 14),Z3522⟩,⟨Z923,(R Z1817 u97 97),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3756⟩⟩,⟨⟨Z176,(R u21 Z1144 21),Z2030,(R (R Z2910 u116 116) u128 128)⟩,⟨(R u14 Z471 14),Z1352,(R Z2220 u123 123),Z3327⟩,⟨(R u79 Z656 79),(R u96 Z1634 96),Z2387,Z3579⟩,⟨Z956,(R Z1867 u116 116),Z2666,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,(R u37 Z1879 37),(R (R Z2776 u50 50) u53 53)⟩,⟨Z181,(R u85 Z1166 85),Z2044,(R u57 Z2926 57)⟩,⟨(R u14 Z476 14),(R (R Z1365 u28 28) u59 59),Z2253,Z3337⟩,⟨(R u14 Z674 14),(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2404 u15 15),Z3611⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1010 u28 28),Z1931,Z2813⟩,⟨Z289,(R u96 Z1213 96),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨Z520,(R u85 Z1481 85),(R u37 Z2287 37),Z3434⟩,⟨(R u79 Z774 79),Z1756,(R u79 Z2427 79),Z3661⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3915 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1062 85),(R u37 Z1969 37),Z2850⟩,⟨Z385,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R (R Z3205 u122 122) u128 128)⟩,⟨(R u79 Z551 79),(R u96 Z1530 96),Z2335,Z3505⟩,⟨(R u96 Z823 96),Z1797,(R Z2485 u128 128),Z3716⟩⟩,⟨⟨⟨Z156,(R (R Z4138 u60 60) u124 124),Z156,Z156⟩,(R u85 Z1108 85),Z2009,(R Z2881 u64 64)⟩,⟨(R u65 Z447 65),(R (R Z1312 u28 28) u58 58),Z2183,(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 (R u79 Z1585 79) 96),Z2367,Z3563⟩,⟨(R u114 Z928 114),Z1830,(R Z2618 u59 59),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,Z979,(R u101 Z1895 101),(R u114 Z2792 114)⟩,⟨Z185,(R u85 Z1170 85),Z2049,(R u121 Z2939 121)⟩,⟨Z489,(R (R Z1390 u92 92) u123 123),Z2260,Z3372⟩,⟨(R u14 Z684 14),Z1712,(R u79 Z2412 79),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3877,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1015 u28 28),(R u101 Z1935 101),Z2823⟩,⟨(R (R Z326 u5 5) u15 15),Z1218,(R u57 Z2080 57),(R u121 Z3143 121)⟩,⟨Z532,(R u85 Z1490 85),(R u101 Z2304 101),Z3445⟩,⟨(R u14 Z788 14),Z1765,Z2439,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R Z2854 u117 117)⟩,⟨Z403,(R u121 Z1265 121),Z2152,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u79 Z557 79),(R u96 Z1541 96),Z2341,Z3510⟩,⟨Z897,Z1801,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3722⟩⟩,⟨⟨⟨Z160,(R (R Z4165 u60 60) u124 124),Z160,Z160⟩,(R u85 Z1112 85),Z2019,(R Z2885 u64 64)⟩,⟨Z459,Z1331,(R (R Z2194 u44 44) u59 59),Z3317⟩,⟨Z613,(R u96 (R u79 Z1589 79) 96),(R Z2378 u78 78),Z3569⟩,⟨Z941,(R Z1842 u44 44),(R (R Z2642 u116 116) u123 123),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3833,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z983 u81 81),(R u37 Z1907 37),(R u114 Z2796 114)⟩,⟨Z189,Z1188,Z2054,(R u121 Z2943 121)⟩,⟨Z501,Z1447,(R Z2270 u124 124),Z3395⟩,⟨(R u14 Z692 14),(R (R Z1735 u33 33) u50 50),Z2416,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3881,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1939 101),(R Z2832 u53 53)⟩,⟨(R u79 Z335 79),(R u96 Z1223 96),(R u121 Z2102 121),Z3158⟩,⟨Z542,(R u14 Z1506 14),(R u101 Z2317 101),Z3452⟩,⟨(R u79 Z808 79),Z1774,(R (R Z2458 u44 44) u64 64),Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4064,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1082 21),(R u101 Z1987 101),Z2859⟩,⟨(R u1 Z411 1),(R u121 Z1277 121),Z2161,Z3231⟩,⟨Z566,Z1566,(R u14 Z2345 14),Z3517⟩,⟨Z920,(R Z1813 u97 97),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3737⟩⟩,⟨⟨Z173,(R u21 Z1133 21),Z2025,(R (R Z2907 u116 116) u128 128)⟩,⟨(R u14 Z465 14),(R Z1339 u122 122),Z2205,Z3322⟩,⟨(R Z617 u92 92),Z1597,Z2382,Z3575⟩,⟨Z945,Z1862,Z2653,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,Z990,(R u37 Z1911 37),(R Z2803 u117 117)⟩,⟨(R u14 Z258 14),Z1198,Z2058,(R u57 Z3106 57)⟩,⟨(R Z510 u78 78),(R u21 Z1462 21),Z2276,Z3410⟩,⟨(R u79 Z751 79),(R u114 Z1752 114),(R u79 Z2421 79),Z3654⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1041 u92 92) u116 116),Z1958,Z2840⟩,⟨(R Z349 u69 69),(R u96 Z1228 96),Z2126,(R (R Z3181 u58 58) u64 64)⟩,⟨Z546,Z1518,Z2329,Z3488⟩,⟨(R u79 Z812 79),(R Z1787 u33 33),Z2466,Z3710⟩⟩,⟨⟨⟨Z150,Z4115,Z150,Z150⟩,(R u85 Z1104 85),(R u101 Z1997 101),Z2871⟩,⟨(R u65 Z437 65),Z1293,(R Z2168 u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨(R Z587 u44 44),(R u96 Z1580 96),Z2356,Z3524⟩,⟨(R u114 Z924 114),Z1818,Z2594,Z3758⟩⟩,⟨⟨Z177,(R u85 Z1156 85),Z2031,(R (R Z2911 u116 116) u128 128)⟩,⟨(R u14 Z472 14),Z1353,(R Z2221 u123 123),Z3328⟩,⟨(R u79 Z657 79),(R u96 Z1635 96),Z2388,Z3591⟩,⟨(R Z959 u17 17),(R Z1868 u116 116),Z2753,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3825,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z970,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2778 u50 50) u53 53)⟩,⟨Z182,(R u85 Z1167 85),Z2045,(R u57 Z2927 57)⟩,⟨(R u14 Z478 14),(R (R Z1366 u28 28) u59 59),Z2254,Z3339⟩,⟨(R u14 Z677 14),(R (R u96 Z1656 96) u128 128),(R Z2406 u15 15),Z3613⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1011 u28 28),(R u101 Z1932 101),Z2814⟩,⟨(R (R Z294 u69 69) u78 78),Z1214,(R u57 Z2070 57),(R u121 Z3132 121)⟩,⟨Z521,(R u85 Z1482 85),(R u37 Z2291 37),Z3436⟩,⟨(R u79 Z775 79),(R u114 Z1757 114),(R u79 Z2428 79),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3937 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1066 85),(R u37 Z1970 37),Z2851⟩,⟨Z400,(R u57 Z1245 57),(R Z2142 u58 58),(R (R Z3206 u122 122) u128 128)⟩,⟨Z554,Z1533,(R u14 Z2336 14),Z3506⟩,⟨Z883,Z1798,(R Z2486 u128 128),Z3718⟩⟩,⟨⟨⟨Z157,Z4150,Z157,Z157⟩,(R u85 Z1109 85),Z2011,Z2882⟩,⟨(R u65 Z449 65),(R Z1313 u58 58),Z2188,(R (R Z3260 u123 123) u128 128)⟩,⟨Z595,(R u96 Z1586 96),Z2369,Z3564⟩,⟨(R u114 Z929 114),Z1831,(R Z2619 u59 59),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3829,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z980,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793⟩,⟨Z186,(R u85 Z1171 85),Z2050,(R u121 Z2940 121)⟩,⟨Z495,(R (R Z1391 u92 92) u123 123),Z2262,Z3375⟩,⟨(R u14 Z687 14),Z1723,Z2413,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3878,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1018,(R u101 Z1936 101),Z2824⟩,⟨(R u79 Z331 79),(R u96 Z1219 96),(R u121 Z2093 121),(R u121 Z3144 121)⟩,⟨(R Z538 u15 15),(R u85 Z1493 85),(R u101 Z2310 101),Z3446⟩,⟨(R u14 Z790 14),Z1770,Z2444,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4031 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),Z1983,(R Z2855 u117 117)⟩,⟨Z404,(R u121 Z1268 121),Z2154,Z3211⟩,⟨Z558,Z1544,(R u14 Z2342 14),Z3512⟩,⟨Z900,Z1808,(R u121 (R u114 Z2516 114) 121),Z3724⟩⟩,⟨⟨⟨Z161,(R (R Z4166 u60 60) u124 124),Z161,Z161⟩,Z1129,Z2020,Z2888⟩,⟨(R u14 Z460 14),(R (R Z1336 u92 92) u122 122),(R (R Z2195 u44 44) u59 59),Z3318⟩,⟨(R Z614 u92 92),Z1592,(R Z2379 u78 78),Z3570⟩,⟨Z942,(R Z1843 u44 44),(R (R Z2644 u116 116) u123 123),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3835,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z985 u81 81),(R u37 Z1908 37),(R u114 Z2797 114)⟩,⟨Z190,Z1189,Z2055,(R u121 Z2944 121)⟩,⟨Z505,(R u21 Z1449 21),(R Z2273 u124 124),Z3399⟩,⟨(R u14 Z693 14),(R (R Z1737 u33 33) u50 50),(R u79 Z2417 79),Z3651⟩⟩,⟨⟨⟨Z87,Z3882,Z87,Z87⟩,(R Z1038 u116 116),(R u101 Z1940 101),Z2837⟩,⟨(R u79 Z343 79),(R u96 Z1225 96),(R u121 Z2106 121),Z3178⟩,⟨(R u79 Z543 79),Z1507,(R u101 Z2320 101),Z3454⟩,⟨(R u96 (R u79 Z809 79) 96),Z1775,(R Z2459 u64 64),Z3694⟩⟩,⟨⟨⟨Z139,Z4107,Z139,Z139⟩,(R u21 Z1083 21),(R u101 Z1988 101),Z2862⟩,⟨(R u1 Z417 1),(R u121 Z1280 121),(R Z2164 u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨Z567,Z1571,Z2346,Z3519⟩,⟨Z921,(R Z1814 u97 97),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3739⟩⟩,⟨⟨Z174,(R u21 Z1140 21),Z2028,(R Z2908 u116 116)⟩,⟨Z469,(R (R Z1340 u92 92) u122 122),(R Z2217 u123 123),Z3323⟩,⟨Z618,(R u79 Z1598 79),Z2383,Z3577⟩,⟨Z946,(R Z1865 u116 116),Z2654,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3861,(R u1 Z44 1),(R u1 Z44 1)⟩,Z992,(R u37 Z1912 37),Z2806⟩,⟨(R u14 Z262 14),Z1201,Z2060,(R u57 Z3111 57)⟩,⟨Z512,(R u21 Z1467 21),(R u37 Z2278 37),Z3427⟩,⟨(R u79 Z771 79),Z1753,(R u79 Z2424 79),Z3656⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3886,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1046 21),(R u37 Z1959 37),Z2841⟩,⟨Z366,Z1231,Z2135,(R Z3183 u58 58)⟩,⟨Z547,(R u14 Z1519 14),Z2330,Z3491⟩,⟨(R u96 (R u79 Z813 79) 96),(R Z1788 u33 33),(R Z2482 u128 128),Z3712⟩⟩,⟨⟨⟨Z151,Z4120,Z151,Z151⟩,(R u85 Z1105 85),(R u101 Z1998 101),Z2875⟩,⟨(R u65 Z440 65),(R Z1309 u28 28),(R Z2169 u122 122),(R Z3237 u59 59)⟩,⟨(R (R Z588 u28 28) u44 44),(R u96 (R u79 Z1582 79) 96),Z2358,Z3525⟩,⟨(R u114 Z925 114),Z1819,Z2598,Z3759⟩⟩,⟨⟨Z178,(R u85 Z1157 85),Z2034,(R u57 Z2923 57)⟩,⟨Z473,Z1358,(R Z2222 u123 123),Z3331⟩,⟨(R u79 Z660 79),(R u96 Z1646 96),Z2390,Z3608⟩,⟨(R Z962 u17 17),(R Z1869 u116 116),Z2767,Z3810⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
