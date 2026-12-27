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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3375433) (lf 155655) (lf 155655)) (node (lf 95119098552453) (lf 15435915366) (lf 95119098552453) (lf 95119098552453)) (lf 1630279) (lf 15101321433)) (node (node (lf 92919001325703) (lf 3359091) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 46732801122323) (lf 15435874332) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 6107603027) (lf 1711436586065690684)) (node (node (lf 119307817394325) (lf 109963377180726) (lf 119307817394325) (lf 119307817394325)) (lf 33538661785629) (lf 136903762026649) (lf 3473689))) (node (node (node (lf 4630585349) (lf 3391829) (lf 4630585349) (lf 4630585349)) (node (lf 56628540203047) (lf 139654083887216) (lf 56628540203047) (lf 56628540203047)) (lf 127007083520135) (lf 61029808136231)) (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 15906349229) (lf 6376005711) (lf 62129856716849)) (node (node (lf 117108257235077) (lf 13423108168) (lf 117108257235077) (lf 117108257235077)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 140204578824383)) (node (node (lf 18143888236565) (lf 14362894422) (lf 18143888236565) (lf 18143888236565)) (lf 69823216672815) (lf 16846151899) (lf 3178789))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 12101532526851584983048) (lf 1621353597059530792)) (node (node (lf 13892968591) (lf 126453501706256) (lf 13892968591) (lf 13892968591)) (lf 12819226767) (lf 14966972559) (lf 1007699)) (node (node (lf 10256777044238822162438) (lf 16912769148) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1396149973036711958) (lf 52232641470487) (lf 1974497)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 17114325175) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 1122313) (lf 3539303) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 745549) (lf 16175177933)) (node (node (lf 10134659219) (lf 123155503644696) (lf 10134659219) (lf 10134659219)) (lf 16174686383) (lf 114912858284177) (lf 8389615707)) (node (node (lf 118209782145159) (lf 139649252048936) (lf 118209782145159) (lf 118209782145159)) (lf 8254873627) (lf 999917328870719638) (lf 3383707)) (node (node (lf 303139) (lf 139652204838996) (lf 303139) (lf 303139)) (lf 1613893) (lf 140202699612375) (lf 3391803)))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 1335429) (lf 1335429)) (node (lf 11342749829) (lf 138553901154406) (lf 11342749829) (lf 11342749829)) (lf 47833655336967) (lf 1859683)) (node (node (lf 92918464454789) (lf 3539315) (lf 92918464454789) (lf 92918464454789)) (lf 4094009381) (lf 14027432133) (lf 140203773452495)) (node (node (lf 29138736029701) (lf 16912449564) (lf 29138736029701) (lf 29138736029701)) (lf 12550840499) (lf 14430150867) (lf 1139548160517701820)) (node (node (lf 972865490711134356) (lf 126456051843126) (lf 972865490711134356) (lf 972865490711134356)) (lf 11658617006051033448476) (lf 136903761928345) (lf 3244315))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (lf 100617059377319) (lf 127008023044231) (lf 13208364209916567142438)) (node (node (lf 112709673787525) (lf 3473791) (lf 112709673787525) (lf 112709673787525)) (lf 3288719399) (lf 5302181903) (lf 13577312605488510992464)) (node (node (lf 954846693886673028) (lf 14362632278) (lf 954846693886673028) (lf 954846693886673028)) (lf 99517816152213) (lf 119311307530389) (lf 17114800353)) (node (node (lf 33537319477269) (lf 15436636262) (lf 33537319477269) (lf 33537319477269)) (lf 1564859) (lf 9224371956933029675162) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3473761) (lf 4764917767) (lf 4764917767)) (lf 22542605918217) (lf 119310502125765) (lf 1007723)) (node (node (lf 82209907429036952849072136) (lf 139647641436176) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 26941189333009) (lf 62127843434569) (lf 679987)) (node (node (lf 10268893319) (lf 100066832859176) (lf 10268893319) (lf 10268893319)) (lf 100617327796375) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 53328528744465) (lf 131954818023496) (lf 53328528744465) (lf 53328528744465)) (lf 1564833) (lf 69825364451415) (lf 3375413))) (node (node (node (lf 13745036271621) (lf 3342701) (lf 13745036271621) (lf 13745036271621)) (lf 96768366002312) (lf 1679555) (lf 15906480301)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 132503030833321) (lf 132505178579145) (lf 17114833147)) (node (node (lf 13745439023113) (lf 109963242962996) (lf 13745439023113) (lf 13745439023113)) (lf 12685107355) (lf 119311441764505) (lf 3326221)) (node (node (lf 1351843) (lf 15772336214) (lf 1351843) (lf 1351843)) (lf 11953832472922519257092) (lf 14967038159) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 2031723) (lf 12148056197) (lf 12148056197)) (lf 98530627489893313900199942) (lf 15235326117)) (node (node (lf 110512261111941) (lf 3219847) (lf 110512261111941) (lf 110512261111941)) (lf 11879686309) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 46731190509573) (lf 12080021539) (lf 46731190509573) (lf 46731190509573)) (lf 12550824083) (lf 14430134419) (lf 1720444884832075870)) (node (node (lf 1269787) (lf 16644489270) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 6376087635) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3473751) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 1646665) (lf 130857387704486)) (node (node (lf 112161729912964) (lf 9663905808) (lf 112161729912964) (lf 112161729912964)) (lf 7449468967) (lf 14027448519) (lf 13577312604388730732592)) (node (node (lf 47830433718291) (lf 15436374118) (lf 47830433718291) (lf 47830433718291)) (lf 99517749035156) (lf 121510330671253) (lf 16980582641)) (node (node (lf 10478020867438799912972) (lf 2031683) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 17114325175) (lf 139103322218709) (lf 3424553))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (lf 89464347790445215167578120) (lf 119310502109321) (lf 2056427)) (node (node (lf 7674638247921714299016) (lf 92369177608216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695672361) (lf 62127843418185) (lf 2056371)) (node (node (lf 118207768879239) (lf 116559507521576) (lf 118207768879239) (lf 118207768879239)) (lf 104465886920854) (lf 119311441748119) (lf 3293443)) (node (node (lf 1319065) (lf 117661971955796) (lf 1319065) (lf 1319065)) (lf 565315) (lf 12913288357382577635406) (lf 3506485))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 1794255) (lf 62129856897103)) (node (node (lf 14161240211) (lf 286748) (lf 14161240211) (lf 14161240211)) (lf 11879653521) (lf 132506252353737) (lf 17114816699)) (node (node (lf 10330320810210796666888) (lf 126455917625396) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16845889723) (lf 136903762043081) (lf 3522835)) (node (node (lf 1351717) (lf 139652339056726) (lf 1351717) (lf 1351717)) (lf 14295834821) (lf 1843297) (lf 3547567)))) (node (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 17046683755) (lf 56628003282983) (lf 56628003282983)) (lf 127007486189767) (lf 15168209060)) (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (lf 12684992677) (lf 14832738445) (lf 1974385)) (node (node (lf 99516071190675) (lf 1597475) (lf 99516071190675) (lf 99516071190675)) (lf 33538661834773) (lf 46734814781461) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 13423370312) (lf 12550627475) (lf 12550627475)) (lf 139100905971885) (lf 12765696389844703002650) (lf 3211553))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (lf 127005338427527) (lf 57729796874309) (lf 62129454243913)) (node (node (lf 11745239183) (lf 109960827043856) (lf 11745239183) (lf 11745239183)) (lf 16040468655) (lf 14966972615) (lf 16175177937)) (node (node (lf 47832446984211) (lf 16107462768) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 990909030104334484) (lf 2072801)) (node (node (lf 999903581619568790) (lf 17046683715) (lf 999903581619568790) (lf 999903581619568790)) (lf 12819325111) (lf 1135030266232520908) (lf 3162411))) (node (node (node (lf 11208417415) (lf 3408231) (lf 11208417415) (lf 11208417415)) (lf 97318121824421) (lf 936859236700815496) (lf 62129722466349)) (node (node (lf 1812111379) (lf 13087473688) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 62127843385361) (lf 137454121795762)) (node (node (lf 118209782145171) (lf 11275165736) (lf 118209782145171) (lf 118209782145171)) (lf 4094124083) (lf 999917878962176198) (lf 3449251)) (node (node (lf 10805780625) (lf 15772319828) (lf 10805780625) (lf 10805780625)) (lf 1614019) (lf 140202833862871) (lf 3424567))) (node (node (node (lf 79791760533807327459983364) (lf 3457393) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433763) (lf 1679437) (lf 62129856700463)) (node (node (lf 29138736029715) (lf 13422362652) (lf 29138736029715) (lf 29138736029715)) (lf 8855234388183685070992) (lf 8855378520966094717072) (lf 68727732019261)) (node (node (lf 1261025489527668744) (lf 138550545711156) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1548349) (lf 136904298930389) (lf 3277079)) (node (node (lf 29140078338053) (lf 131956428636256) (lf 29140078338053) (lf 29140078338053)) (lf 117111747289221) (lf 193520556818464) (lf 3211591))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408201) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11611218085) (lf 15772467302) (lf 11611218085) (lf 11611218085)) (lf 47834058006599) (lf 15101272273)) (node (node (lf 110511187370119) (lf 3391859) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 5167947789) (lf 140203907735783)) (node (node (lf 15944596496389) (lf 876572) (lf 15944596496389) (lf 15944596496389)) (lf 3959873587) (lf 5704933395) (lf 208915598770236)) (node (node (lf 119307280490633) (lf 116560447045686) (lf 119307280490633) (lf 119307280490633)) (lf 68723570810925) (lf 136904298930377) (lf 3490073))) (node (node (node (lf 2483134469) (lf 3424597) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137479) (lf 16913465468) (lf 56628540137479) (lf 56628540137479)) (lf 127008023109831) (lf 13208364209916567371846)) (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (lf 15906218125) (lf 7449747535) (lf 62129722695761)) (node (node (lf 117110136316053) (lf 14227767331) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 1531270608053633044) (lf 1148555359906676926)) (node (node (lf 33537319477275) (lf 15033172035) (lf 33537319477275) (lf 33537319477275)) (lf 1432179320012849198) (lf 14967070875) (lf 3227941))) (node (node (node (lf 1543577607) (lf 3375457) (lf 1543577607) (lf 1543577607)) (lf 8486322024707295297670) (lf 12101532530700077023240) (lf 893035)) (node (node (lf 927837190414786694) (lf 131951059927056) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040583343) (lf 16040714383) (lf 1007667)) (node (node (lf 10268893331) (lf 17046683683) (lf 10268893331) (lf 10268893331)) (lf 1396146124410372118) (lf 52232641372183) (lf 1144052860462170336)) (node (node (lf 18143888220177) (lf 126457259802696) (lf 18143888220177) (lf 18143888220177)) (lf 17114325167) (lf 53332690001999) (lf 3326251))) (node (node (node (lf 22541666164743) (lf 3228009) (lf 22541666164743) (lf 22541666164743)) (lf 96768366002340) (lf 745551) (lf 16175177901)) (node (node (lf 10403094675) (lf 126454038577176) (lf 10403094675) (lf 10403094675)) (lf 132503030849681) (lf 123709085573265) (lf 8389615675)) (node (node (lf 7896026202252887867526) (lf 100067638165556) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 3178761)) (node (node (lf 319523) (lf 123159664394326) (lf 319523) (lf 319523)) (lf 46734412161093) (lf 14967070935) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3539273) (lf 1597573) (lf 1597573)) (node (lf 99517413499013) (lf 139653412798566) (lf 99517413499013) (lf 99517413499013)) (lf 56629748359175) (lf 13060772241828601151522)) (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (lf 3020201997) (lf 14832771277) (lf 140203773452463)) (node (node (lf 46730922074117) (lf 17046683676) (lf 46730922074117) (lf 46730922074117)) (lf 12148170899) (lf 14698586323) (lf 2089087)) (node (node (lf 972861642219094152) (lf 12214689846) (lf 972861642219094152) (lf 972861642219094152)) (lf 11658900734477227884572) (lf 9150593986187843240136) (lf 3277083))) (node (node (node (lf 9463472261) (lf 3359063) (lf 9463472261) (lf 9463472261)) (lf 96218610196615) (lf 7896134315035445444742) (lf 127008828350631)) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (lf 4228259887) (lf 7449862223) (lf 13577312605488510992432)) (node (node (lf 954862087049461892) (lf 15033172003) (lf 954862087049461892) (lf 954862087049461892)) (lf 103915996881045) (lf 117112149942421) (lf 2089209)) (node (node (lf 33537050976269) (lf 1925187) (lf 33537050976269) (lf 33537050976269)) (lf 17114325179) (lf 123709890978005) (lf 3309863))) (node (node (node (lf 4765048839) (lf 3490145) (lf 4765048839) (lf 4765048839)) (lf 26940786663433) (lf 110514274869385) (lf 1941739)) (node (node (lf 82209907429036952849055752) (lf 10200776728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 62125695688745) (lf 62128917192783) (lf 1666398938913718322)) (node (node (lf 12282175639) (lf 11274838056) (lf 12282175639) (lf 12282175639)) (lf 104465887019174) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 1297054836503805968) (lf 16644636744) (lf 1297054836503805968) (lf 1297054836503805968)) (lf 1548465) (lf 69825364418639) (lf 3391797))) (node (node (node (lf 22541666164741) (lf 3162479) (lf 22541666164741) (lf 22541666164741)) (lf 96768365985928) (lf 1794253) (lf 9298240007368015970476)) (node (node (lf 12013723795) (lf 16644243480) (lf 12013723795) (lf 12013723795)) (lf 11879686289) (lf 114912724066449) (lf 16980599003)) (node (node (lf 18143619768329) (lf 116560312827956) (lf 18143619768329) (lf 18143619768329)) (lf 16845873339) (lf 123709622509769) (lf 3326223)) (node (node (lf 1368227) (lf 131955757547606) (lf 1368227) (lf 1368227)) (lf 11953868503918561476612) (lf 17114587351) (lf 3277119)))) (node (node (node (node (lf 1335443) (lf 3260747) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 2031851) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 98531217785703672605851654) (lf 15906414757)) (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 12685025453) (lf 15906480325) (lf 8855513644349823500462)) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (lf 6863008549520194945170) (lf 14698569875) (lf 1720444884832075838)) (node (node (lf 1270046982634954770) (lf 138550679928886) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 12685058221) (lf 6376087579) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3490135) (lf 10000375941) (lf 10000375941)) (lf 127004935774343) (lf 44535120453701) (lf 127008761233574)) (node (node (lf 1216014783430647814) (lf 92368640737296) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 7449600047) (lf 14966989007) (lf 16175194349)) (node (node (lf 30238247673863) (lf 1925155) (lf 30238247673863) (lf 30238247673863)) (lf 846776247694688404) (lf 990910679573217476) (lf 16980582625)) (node (node (lf 14966841505) (lf 2031811) (lf 14966841505) (lf 14966841505)) (lf 1564847) (lf 139103053717709) (lf 3457321))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (lf 10920940888539839889416) (lf 119311039013001) (lf 1941613)) (node (node (lf 7674638256168252850316) (lf 98966247473176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695639569) (lf 62128917192781) (lf 1859795)) (node (node (lf 118209782161559) (lf 117659019165736) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 122610110881991) (lf 3326211)) (node (node (lf 15100813465) (lf 123159530176596) (lf 15100813465) (lf 15100813465)) (lf 581699) (lf 123710025195735) (lf 3522869))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 1433773) (lf 1925327) (lf 62129856897071)) (node (node (lf 7748434236364146507923) (lf 11274616860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686377) (lf 123709085524113) (lf 16846119099)) (node (node (lf 1261025489527685140) (lf 12080472116) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12550824091) (lf 119311441666201) (lf 3178773)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 117111478853765) (lf 53332689952801) (lf 3178821)))) (node (node (node (node (lf 872488965) (lf 3490125) (lf 872488965) (lf 872488965)) (node (lf 30239321546759) (lf 17047576702) (lf 30239321546759) (lf 30239321546759)) (lf 113812943986823) (lf 129757540286628)) (node (node (lf 6198790635083801870468) (lf 3473789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611185293) (lf 15906480269) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 1335363) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 186922681647172) (lf 17114816751)) (node (node (lf 14698111123) (lf 14227767363) (lf 14698111123) (lf 14698111123)) (lf 1135011022429913260) (lf 14967087323) (lf 3244321))) (node (node (node (lf 13221666949) (lf 3440987) (lf 13221666949) (lf 13221666949)) (lf 127005875298439) (lf 44535120437257) (lf 62129454243881)) (node (node (lf 13892722831) (lf 116557896908816) (lf 13892722831) (lf 13892722831)) (lf 12819226791) (lf 16040714439) (lf 16175177905)) (node (node (lf 47832446984199) (lf 2031651) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 990910679573102740) (lf 16712081633)) (node (node (lf 999903581619568782) (lf 17047249022) (lf 999903581619568782) (lf 999903581619568782)) (lf 140200551866551) (lf 1135030266232471756) (lf 3195179))) (node (node (node (lf 13355901063) (lf 3424615) (lf 13355901063) (lf 13355901063)) (lf 92919941079177) (lf 972888033719779464) (lf 13429734148749316948012)) (node (node (lf 1812127763) (lf 109961363914776) (lf 1812127763) (lf 1812127763)) (lf 97318524493969) (lf 62128917192721) (lf 2040024)) (node (node (lf 12282159239) (lf 131952670539816) (lf 12282159239) (lf 12282159239)) (lf 8254890043) (lf 999917878962176150) (lf 3482023)) (node (node (lf 15100813465) (lf 131955623329876) (lf 15100813465) (lf 15100813465)) (lf 1630403) (lf 15101321431) (lf 3473719))) (node (node (node (lf 84122371432583) (lf 3482023) (lf 84122371432583) (lf 84122371432583)) (lf 1532079) (lf 5436448837) (lf 69826438291535)) (node (node (lf 46730922074131) (lf 14227767324) (lf 46730922074131) (lf 46730922074131)) (lf 1466419) (lf 8855446076609906966672) (lf 208915598884972)) (node (node (lf 119307280507029) (lf 139650057355316) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504349) (lf 123709622493337) (lf 3375385)) (node (node (lf 10773096719422698307588) (lf 16644833376) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 13758931077) (lf 1585320401457250336) (lf 3227975))))) (node (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 131956831289446) (lf 99517145063557) (lf 99517145063557)) (lf 56630151028807) (lf 15101272225)) (node (node (lf 110512261111943) (lf 3424627) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 7315496973) (lf 132507192058063)) (node (node (lf 29139004497941) (lf 16107044892) (lf 29139004497941) (lf 29139004497941)) (lf 3691405331) (lf 6107619411) (lf 139105067180221)) (node (node (lf 720660063086346376) (lf 117659958689846) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570810909) (lf 123709622395033) (lf 3522841))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 88858040197222780681601030) (lf 17047683198) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 118211393151111) (lf 13208364209916567371814)) (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488437388) (lf 6375989319) (lf 62129722499121)) (node (node (lf 117110136283269) (lf 14228414548) (lf 117110136283269) (lf 117110136283269)) (lf 1387141674136010772) (lf 186922681532436) (lf 2089213)) (node (node (lf 33537051025429) (lf 15033983072) (lf 33537051025429) (lf 33537051025429)) (lf 1432213954964701230) (lf 14698569883) (lf 3309861))) (node (node (node (lf 4764803079) (lf 3408225) (lf 4764803079) (lf 4764803079)) (lf 1384489) (lf 12101532530700077006856) (lf 909419)) (node (node (lf 1187857) (lf 16644177936) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 1712209) (lf 811091)) (node (node (lf 100615582834835) (lf 17046986878) (lf 100615582834835) (lf 100615582834835)) (lf 1396149973036613654) (lf 1540282755446358086) (lf 3162371)) (node (node (lf 53328528777241) (lf 13422649416) (lf 53328528777241) (lf 53328528777241)) (lf 1564861) (lf 69825498701911) (lf 3178801))) (node (node (node (lf 40133852209159) (lf 3178861) (lf 40133852209159) (lf 40133852209159)) (lf 792726454291169416) (lf 12175328519692063703106) (lf 16980484301)) (node (node (lf 12013707411) (lf 10201423896) (lf 12013707411) (lf 12013707411)) (lf 11879686313) (lf 132505178595473) (lf 8523833435)) (node (node (lf 1253401) (lf 12080144436) (lf 1253401) (lf 1253401)) (lf 12819341499) (lf 119311441764553) (lf 3178765)) (node (node (lf 417827) (lf 126458199326806) (lf 417827) (lf 417827)) (lf 42336097181701) (lf 17114587355) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 16107044971) (lf 12148121765) (lf 12148121765)) (lf 56630687948871) (lf 1892579)) (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 7315234853) (lf 15906513101) (lf 131407143362735)) (node (node (lf 46732801155093) (lf 11274616867) (lf 46732801155093) (lf 46732801155093)) (lf 12550856883) (lf 14295916691) (lf 69827243663455)) (node (node (lf 972865490711134344) (lf 15772074038) (lf 972865490711134344) (lf 972865490711134344)) (lf 12685107381) (lf 8265118743802991411352) (lf 3293467))) (node (node (node (lf 10000343173) (lf 3408215) (lf 10000343173) (lf 10000343173)) (lf 127005338443943) (lf 8486430125394151096454) (lf 131407143297191)) (node (node (lf 94567664820356) (lf 3539327) (lf 94567664820356) (lf 94567664820356)) (lf 7449485359) (lf 7449731087) (lf 13577312605488510795824)) (node (node (lf 1237015) (lf 15033720928) (lf 1237015) (lf 1237015)) (lf 103366241173668) (lf 121510599237781) (lf 2089201)) (node (node (lf 10477894764999764770828) (lf 16107044931) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12819292335) (lf 139103053766869) (lf 3375401))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9597689991) (lf 9597689991)) (lf 10920688686960707141640) (lf 119311039013063) (lf 1958123)) (node (node (lf 6493974569610265067656) (lf 10200834072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688721) (lf 53331750412305) (lf 2056419)) (node (node (lf 14429659287) (lf 13087604776) (lf 14429659287) (lf 14429659287)) (lf 104465887019158) (lf 122610110882003) (lf 3252619)) (node (node (lf 1297089471455658000) (lf 138551887888456) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 1548449) (lf 12913153249393756520526) (lf 3424565))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 483373) (lf 1925325) (lf 1957999)) (node (node (lf 14161207443) (lf 138548666662936) (lf 14161207443) (lf 14161207443)) (lf 16174686381) (lf 123709085556881) (lf 16980598971)) (node (node (lf 18143619751945) (lf 117659824472116) (lf 18143619751945) (lf 18143619751945)) (lf 12819325107) (lf 136904298930391) (lf 3522833)) (node (node (lf 1466531) (lf 16644751446) (lf 1466531) (lf 1466531)) (lf 117111747322053) (lf 17114587343) (lf 3309887)))) (node (node (node (node (lf 1597587) (lf 3293515) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 16912449643) (lf 1368103) (lf 1368103)) (lf 98531217821735768159698950) (lf 15839543492)) (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (lf 11879686285) (lf 13758931085) (lf 9372026984762365821102)) (node (node (lf 46732801122309) (lf 12214255651) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 8043744303020015894674) (lf 1720444884831944766)) (node (node (lf 1270064576834273307) (lf 139650191573046) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 16980091061) (lf 6107586587) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3539287) (lf 11074117765) (lf 11074117765)) (lf 100617059360903) (lf 40136939708425) (lf 130857387475110)) (node (node (lf 9731956871) (lf 98965710602256) (lf 9731956871) (lf 9731956871)) (lf 11879702695) (lf 16040730831) (lf 16175194321)) (node (node (lf 47830433718279) (lf 1925283) (lf 47830433718279) (lf 47830433718279)) (lf 103366241058964) (lf 990910679573217428) (lf 2072825)) (node (node (lf 855771900466610318) (lf 16912449603) (lf 855771900466610318) (lf 855771900466610318)) (lf 17114325167) (lf 1008927827197329612) (lf 3506473))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (lf 10920940892388331929608) (lf 972891882211819716) (lf 68727060930637)) (node (node (lf 7674638256168252850312) (lf 100065759117336) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 62128917192777) (lf 1859763)) (node (node (lf 12282159251) (lf 123156577386536) (lf 12282159251) (lf 12282159251)) (lf 1531963) (lf 119311441649815) (lf 3350935)) (node (node (lf 1319057) (lf 126458065109076) (lf 1319057) (lf 1319057)) (lf 680003) (lf 15101321435) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3408241) (lf 40134926016521) (lf 40134926016521)) (lf 1417379) (lf 1794243) (lf 69826572574799)) (node (node (lf 1220629) (lf 12080021532) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 132505178546321) (lf 9372081034554964132026)) (node (node (lf 1261021641035644936) (lf 131953475846196) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 16845856923) (lf 136903762043033) (lf 3227925)) (node (node (lf 24741763391493) (lf 15033262176) (lf 24741763391493) (lf 24741763391493)) (lf 13490495621) (lf 193520556818512) (lf 3227973)))) (node (node (node (node (lf 1409359877) (lf 3359055) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 16644964464) (lf 56628540153895) (lf 56628540153895)) (lf 127008023060679) (lf 15839297700)) (node (node (lf 7379382255801213173892) (lf 3506557) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 8707854109071898083468) (lf 62129856946225)) (node (node (lf 117110136283283) (lf 1597603) (lf 117110136283283) (lf 117110136283283)) (lf 1387141674136125476) (lf 1531270608053633044) (lf 17114816735)) (node (node (lf 14698373275) (lf 14228676692) (lf 14698373275) (lf 14698373275)) (lf 1564735) (lf 16846135515) (lf 3277089))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (lf 6715398561535624495238) (lf 12101532530700077023300) (lf 57731273269289)) (node (node (lf 11745222791) (lf 117657408552976) (lf 11745222791) (lf 11745222791)) (lf 11745419407) (lf 13893165199) (lf 1085498367919390896)) (node (node (lf 10256632912558071889926) (lf 2031779) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 34638307581975) (lf 1761367) (lf 2040049)) (node (node (lf 999903581619536014) (lf 116561655005256) (lf 999903581619536014) (lf 999903581619536014)) (lf 12819292335) (lf 1826911) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3457383) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 972891882211819656) (lf 13429788191944845393964)) (node (node (lf 5570224147) (lf 116558433779736) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 123709085573321) (lf 2056315)) (node (node (lf 14429642887) (lf 16644374568) (lf 14429642887) (lf 14429642887)) (lf 4228341787) (lf 972895731106496662) (lf 3514795)) (node (node (lf 15100813457) (lf 16644735060) (lf 15100813457) (lf 15100813457)) (lf 1728707) (lf 15101321423) (lf 3506487))) (node (node (node (lf 92918464454791) (lf 3506545) (lf 92918464454791) (lf 92918464454791)) (lf 1925295) (lf 7315529805) (lf 69826438291503)) (node (node (lf 29139004465171) (lf 14362001436) (lf 29139004465171) (lf 29139004465171)) (lf 3691421747) (lf 1728595) (lf 1711436586065690684)) (node (node (lf 119307817394327) (lf 12214362166) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860085) (lf 136903762026697) (lf 3408153)) (node (node (lf 10773132750418740527108) (lf 138553498501216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 14295801989) (lf 1585320401457250336) (lf 3293511))))) (node (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 12148088997) (lf 16644882534) (lf 12148088997) (lf 12148088997)) (lf 56630687899719) (lf 8302034753247350751392)) (node (node (lf 84122371432581) (lf 3506547) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 12249124497688531337228) (lf 132507192058031)) (node (node (lf 46731190542357) (lf 2031644) (lf 46731190542357) (lf 46731190542357)) (lf 12282405043) (lf 5839151123) (lf 16980484285)) (node (node (lf 7969714099905612644488) (lf 123157516910646) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570745373) (lf 136904298930329) (lf 3195163))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 139654889193596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 127007486173319) (lf 13208337187768711561254)) (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 7449731143) (lf 62129454063665)) (node (node (lf 810731505810817156) (lf 14362001443) (lf 810731505810817156) (lf 810731505810817156)) (lf 103915996995749) (lf 119311307530437) (lf 17114800369)) (node (node (lf 18143888187405) (lf 15435874371) (lf 18143888187405) (lf 18143888187405)) (lf 12819325111) (lf 16846119067) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3440993) (lf 2617434119) (lf 2617434119)) (lf 26940786663461) (lf 114912455614661) (lf 876643)) (node (node (lf 44531361882121) (lf 138548129792016) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 53331750412361) (lf 811059)) (node (node (lf 118207768879251) (lf 98967321215016) (lf 118207768879251) (lf 118207768879251)) (lf 105015642841255) (lf 1540282755446358038) (lf 3187075)) (node (node (lf 53328528777233) (lf 15772221512) (lf 53328528777233) (lf 53328528777233)) (lf 1564849) (lf 69825498701903) (lf 3309873))) (node (node (node (lf 40134925950983) (lf 3309933) (lf 40134925950983) (lf 40134925950983)) (lf 92919873962120) (lf 1695949) (lf 16980484269)) (node (node (lf 14161191059) (lf 15771828248) (lf 14161191059) (lf 14161191059)) (lf 97318390276241) (lf 123709085556937) (lf 8523833403)) (node (node (lf 18143619768341) (lf 13087703092) (lf 18143619768341) (lf 18143619768341)) (lf 12685107379) (lf 136903762043093) (lf 3244301)) (node (node (lf 811043) (lf 14362173526) (lf 811043) (lf 811043)) (lf 46734143692805) (lf 140202699579599) (lf 3309885)))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 11611185285) (lf 16108052592) (lf 11611185285) (lf 11611185285)) (lf 56630687883271) (lf 15906660517)) (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (lf 7315365933) (lf 14027432077) (lf 140203773255855)) (node (node (lf 29139004465157) (lf 11275624488) (lf 29139004465157) (lf 29139004465157)) (lf 12282388627) (lf 14698602707) (lf 69826438225983)) (node (node (lf 972865490711117960) (lf 131953610063926) (lf 972865490711117960) (lf 972865490711117960)) (lf 16980091067) (lf 9150593986187708924056) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (lf 100616656707719) (lf 8486466157489704943750) (lf 130857387704518)) (node (node (lf 112161729937549) (lf 83572547584016) (lf 112161729937549) (lf 112161729937549)) (lf 4228243495) (lf 100949364644900102929432590) (lf 13577312605488242360368)) (node (node (lf 30238247673875) (lf 15435874339) (lf 30238247673875) (lf 30238247673875)) (lf 103366241173652) (lf 119311307415701) (lf 2089185)) (node (node (lf 10478020867438799962132) (lf 16107724912) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 1564855) (lf 123709890928845) (lf 3408169))) (node (node (node (lf 10134560903) (lf 3539297) (lf 10134560903) (lf 10134560903)) (lf 10920940892388331929636) (lf 119310502125705) (lf 1925347)) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941055115281) (lf 53331750395977) (lf 2056403)) (node (node (lf 100615582834823) (lf 109962437656616) (lf 100615582834823) (lf 100615582834823)) (lf 100617260679318) (lf 119311441748167) (lf 3260675)) (node (node (lf 10805780625) (lf 139651399532616) (lf 10805780625) (lf 10805780625)) (lf 104466222547104) (lf 12913288357932669026382) (lf 3473717))) (node (node (node (lf 40134925950981) (lf 3285391) (lf 40134925950981) (lf 40134925950981)) (lf 483375) (lf 1695939) (lf 69826572574823)) (node (node (lf 12013756563) (lf 139648178307096) (lf 12013756563) (lf 12013756563)) (lf 132503030833297) (lf 132505178579089) (lf 17114816731)) (node (node (lf 10330320810210796666888) (lf 123157382692916) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819325083) (lf 123709622509721) (lf 3358995)) (node (node (lf 1859747) (lf 138552827412566) (lf 1859747) (lf 1859747)) (lf 13758963909) (lf 9371954918371161194702) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3342667) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 16913358972) (lf 30239724216359) (lf 30239724216359)) (lf 118211393167559) (lf 15839543460)) (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (lf 15906250925) (lf 15906611405) (lf 9372022478413690945710)) (node (node (lf 83417800140907063963435012) (lf 12215148598) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661834789) (lf 1744981) (lf 1720444884026638398)) (node (node (lf 1270064576834265106) (lf 13422362691) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 16980091053) (lf 8255135771) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (lf 127005875364007) (lf 57729796874311) (lf 1071983720075411622)) (node (node (lf 96216999387271) (lf 100065222246416) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 14027448463) (lf 16175194289)) (node (node (lf 47832447000599) (lf 16107044899) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 972894631594852500) (lf 2072817)) (node (node (lf 999887088542466190) (lf 16913031292) (lf 999887088542466190) (lf 999887088542466190)) (lf 2089151) (lf 1135030266232520916) (lf 3522857))) (node (node (node (lf 13355835527) (lf 3359079) (lf 13355835527) (lf 13355835527)) (lf 10920940892388331913224) (lf 7969930299079227113608) (lf 68727060930605)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11216124826914795126800) (lf 53331750363153) (lf 1728691)) (node (node (lf 14429642899) (lf 126455112319016) (lf 14429642899) (lf 14429642899)) (lf 4228358203) (lf 122609976533143) (lf 3416479)) (node (node (lf 1843361) (lf 14227955796) (lf 1843361) (lf 1843361)) (lf 811075) (lf 123710025162959) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3441009) (lf 40134926082057) (lf 40134926082057)) (lf 1532077) (lf 1053962173398220994) (lf 69826572574767)) (node (node (lf 15944596496403) (lf 12214255644) (lf 15944596496403) (lf 15944596496403)) (lf 16174686353) (lf 8855446076609906966728) (lf 2072701)) (node (node (lf 1261025489527685128) (lf 16644472884) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 9224227824150620029082) (lf 123709622493385) (lf 3211543)) (node (node (lf 29139809902597) (lf 15772418144) (lf 29139809902597) (lf 29139809902597)) (lf 14295867589) (lf 1585320401457250336) (lf 3342661)))) (node (node (node (node (lf 2483101701) (lf 3375445) (lf 2483101701) (lf 2483101701)) (node (lf 56627600613383) (lf 138554572243056) (lf 56627600613383) (lf 56627600613383)) (lf 118210990497927) (lf 1892455)) (node (node (lf 7379454313395251101828) (lf 3539325) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12684992653) (lf 5436465223) (lf 62129856913489)) (node (node (lf 99516071190661) (lf 13422362659) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125460) (lf 186922681647124) (lf 17114718399)) (node (node (lf 119859250946194) (lf 14362001475) (lf 119859250946194) (lf 119859250946194)) (lf 69823216705591) (lf 14832853147) (lf 3293473))) (node (node (node (lf 7231862348606289805445) (lf 3211615) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447522) (lf 12101424440460528091144) (lf 62129453998121)) (node (node (lf 13892706439) (lf 123154966773776) (lf 13892706439) (lf 13892706439)) (lf 16040452263) (lf 16040845519) (lf 1007715)) (node (node (lf 10256777027746147745798) (lf 16912449571) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1396149973036711974) (lf 52232641470535) (lf 2040033)) (node (node (lf 999903581216882830) (lf 117661166649416) (lf 999903581216882830) (lf 999903581216882830)) (lf 140200551833775) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 7305658333200028598407) (lf 3506535) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318121808009) (lf 972891882211803272) (lf 16980517101)) (node (node (lf 82814444134824463330082835) (lf 117657945423896) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702673) (lf 132505178595529) (lf 8523849851)) (node (node (lf 14429905047) (lf 138549740404776) (lf 14429905047) (lf 14429905047)) (lf 8254906427) (lf 999917878962077846) (lf 3547567)) (node (node (lf 1335331) (lf 138552693194836) (lf 1335331) (lf 1335331)) (lf 1859779) (lf 17114603743) (lf 3522871))) (node (node (node (lf 110510650499207) (lf 3539313) (lf 110510650499207) (lf 110510650499207)) (lf 1053944579064430754) (lf 5436448781) (lf 69826438094895)) (node (node (lf 46731190509587) (lf 15033171996) (lf 46731190509587) (lf 46731190509587)) (lf 3959857203) (lf 5839167571) (lf 208915598884924)) (node (node (lf 119307280507017) (lf 13087719478) (lf 119307280507017) (lf 119307280507017)) (lf 68723570860061) (lf 119311307448473) (lf 3424537)) (node (node (lf 99517413531813) (lf 139653010145376) (lf 99517413531813) (lf 99517413531813)) (lf 7822338331541218279556) (lf 193520556703776) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1512514c4070a89 0x211a515c40d0b86 0x1dfe3bf8a2d911a 0x4340b98a2f8bf2) (w 0x28ce183834c9463 0x151a51ac6df0e29 0x1b0428d4a3789fe 0xed413f4a398df6)) (q (w 0x1b0438a43ab8756 0x1d84415854a9477 0xc7a51ec1770ef6 0x20aa51fc2fd021a) (w 0x290e4008a419146 0x1f7431386c70685 0x20cc3ad875d10ba 0x18f410e854b1062))) (q (q (w 0x228c3ea4a45880e 0x2252524c77b148f 0x29364228a4b912e 0x29462fc8a4f8df6) (w 0x9c41d08217067d 0x1d343d087bd03f6 0xc3a2874b0e8e 0x295616280c294a7)) (q (w 0x5ca52bc6d50c61 0x19bc3894a59826e 0x2976520877a94b7 0x1b0c1a04a5f8a8e) (w 0x229c3ee8a618e2a 0x20bc41987590eba 0x2996364854694c7 0x156a533c4ff0a3d)))) (q (q (q (w 0x47c00b4a69829a 0x228c4504a6b8232 0x5a537c89314db 0x157a538c1430292) (w 0x14da539c5d7082e 0x21d253ac12507e6 0x1aa437d8a779496 0x29ee082831e94f3)) (q (w 0x29f6187830d033d 0x1cd453fc73f13f9 0x2a0e0e9818c9503 0x2a161d483b304fd) (w 0x25aa543c1d10319 0x2a264bb89690afa 0x2a2e2c085891379 0x2a2c4e5857f13b9))) (q (q (w 0x236c2be88dc951b 0x2702547ca8d11d6 0x272a548c5890b0e 0x2a4654889fb0b0a) (w 0x23ac46d858311c1 0x225c3c84a939522 0x228c40f4791908a 0x75c4fd4a959056)) (q (w 0x1f344468792952f 0xc6e18d81b11533 0x2a6e3958735144d 0x6d254ec891101d) (w 0x228c4214a9f876e 0x17f4551c8a11543 0x1d8444086ca954b 0x2a9e44687cc9103))))) (q (q (q (q (w 0x288c554c7251449 0x21ec4184aab9536 0xf041a84aad90ba 0x2ac61e0834c955f) (w 0x2114559c8971041 0x2a86550882a956b 0x10743194ab78a8a 0x212e426884a9573)) (q (w 0xd862cb8361032d 0x165e3ab87cb0641 0x208a55dc41d0ab9 0x148c3c98abd911a) (w 0x1b043884abf8362 0x2a7a561c5451583 0x223c3f14a9f83a2 0x2b1e44e86fe958b))) (q (q (w 0x14721f6c3ed0a65 0x107c2af451d89fe 0x1e1e44887869593 0x17da09ec7770279) (w 0x7fc13f47778b26 0x2b36172827e9597 0x2b3e4b4858912ed 0x25a2568c2fd0641)) (q (w 0x21ca569c9bd0246 0x2b5e42b8ad59146 0x2b664bb812313b9 0xcb23cac75d0f29) (w 0x48c4ed4adb840e 0x210c2fe4add92ea 0x1f04420881495bf 0xcba570c27108ca)))) (q (q (q (w 0x5a571c11d0616 0x12b45614ae5823a 0x107c00b44a98952 0x9c43aa87c2895b) (w 0xebc11783508f87 0x2b9e42285fe9587 0x29a2574c30f0699 0x122422e4a698bd6)) (q (w 0x225c3e54aeb88b6 0x24f44d9801695db 0x2bbe42687d09367 0x16244f64af1904e) (w 0x15d44df4af38ae6 0x17fa57acaf31396 0x107c2ae4af7956a 0x2bee114835095f3))) (q (q (w 0x14921ddc3bb04fd 0x21344134afd95ee 0x12b61ed84ac95ff 0x2c060f481eb04cd) (w 0x215a581c5db0abd 0x1b9438a4b059146 0x2c2636b834e960f 0x6d2585c6eb0b51)) (q (w 0x7440c24b0d81c6 0x1f063e08270961f 0x11da56acad51141 0x9aa588c59b0922) (w 0x151a589c2e503fe 0x26845384b159476 0x29c258bc14d1252 0x245a538c99d124a)))))) (q (q (q (q (q (w 0x2c660f581ed069e 0x2c6e2118419137d 0xc7c58ecaa71131 0x2c7e08283850dfe) (w 0x2b92590cb1d0dfd 0x1cd44f74ae5824a 0x14da592c3851647 0x194c30b4b2787e2)) (q (w 0x2cae04a818c9653 0x14d2596c3fd0a6d 0x1bd2588c5371622 0x9f413d85a10e3a) (w 0x5c0928b2c965f 0x2cb628483db02ae 0x2cc6244848d0c29 0xfdc2994b3389ee))) (q (q (w 0xaec15a83ce966b 0x2ce639589e0966f 0x17ba59dc4930cd5 0x6d425c8b3d8b46) (w 0xfc430c4b3f837a 0x2d0e37986d89683 0xc7a5a2c57d0db5 0x16cc59a4b478d92)) (q (w 0x2d260e081bc966b 0x1a042328a9d10d9 0x2d360f886169697 0x229c5a7c88d105d) (w 0x22344024b518a8a 0x110c5aac84716a7 0x1f625acc5fd16af 0x2d6e45387d9911a)))) (q (q (q (w 0x20142214b5d867e 0x22bc42380750eb2 0x2d86445874a96bf 0x18525b1c0030f7a) (w 0x2d9e3298b6587c2 0x20343a387f307d5 0xa743354b6988ca 0x9aa5b5c6150c32)) (q (w 0x2db63358297053a 0x13545b7c8430be9 0x2dce37a86d896e3 0xe740df80ef0332) (w 0x22842a58715025a 0x5c5b887611056 0x1b7c5b5852707fa 0x239c0f5873511da))) (q (q (w 0x12f425c847108ce 0x2d1446d83db0856 0x1c2c200805d0c56 0x1b6c2b388df0b8a) (w 0xe6413f45278d32 0x21dc44687b08733 0xe661c8839896e3 0x11940018b611021)) (q (w 0x2dd653e81be96c3 0x1bd25bbc02904a5 0xc3c36c834d06e2 0x2dee39e88e896f3) (w 0x293c2fa45278a4e 0x2df63688722949f 0x2dfe3ab88950dfd 0x17fc5c0ca4d0dfd))))) (q (q (q (q (w 0x2e160cf81be9707 0xd0a565cacb0661 0x2daa5c3c7610faa 0xbf418e4b8987fa) (w 0x2e3618383309717 0x149c5c7c72b11dd 0x2e462e285448a4f 0x1bea5c9c6530c29)) (q (w 0x207c449851b16ce 0x1b7c2a2882b0ec2 0x200a5cac4ff0b8a 0x10f45cbc821112e) (w 0x23b45ca8b8e9733 0x18ac39a840111ba 0xa5c30b4b8f8a4e 0x2e6e044826a972b))) (q (q (w 0x18525cec30904fd 0x199430b4b9f8cca 0x2e8e17e833e9743 0x1d4a5d2c20d0659) (w 0xc2c07947538eaa 0xa5c35d8b3a8eab 0x81c30b826b0c32 0x2e9e37786d89677)) (q (w 0xf3c07a81c115f9 0xdc41ba836b01e6 0x153c2aa83110db2 0x82436d8ba9802e) (w 0x124c13f861904b2 0x7ac1ed8b6d0cd2 0x2ea413f4bab80ba 0x96410182090db6)))) (q (q (q (w 0xf6c39e8bab0c2e 0x2374473805d03d6 0x1b0459486fa9753 0x1d5c41088950a36) (w 0x18412d843f1006 0x237447684011752 0x1d5c0e08ae69753 0xdac37d8895079e)) (q (w 0xc4436c86dd06e2 0x1b6c13f80170a9e 0x96410182090ca6 0x2ea41f086190c2a) (w 0x239c02e81eb07b6 0x13545bd4ae791da 0x237c315822d15ce 0xa6413f4ae78a4e))) (q (q (w 0x28cc198832f0772 0xc3436c4ba9860e 0x6f42aa86da975b 0x2ec642585f4975f) (w 0x2d7c2ff4bb39156 0xaec5d781c103aa 0x135446f8401057a 0x234439e88e90c7e)) (q (w 0x2d7e5c7873515ce 0x1862594c20f1651 0x200c21e83e1041e 0x2ca437d88950eae) (w 0xc3c186801704fe 0x2ca6473840107b6 0x2ca45dac3af0699 0x23bc36f86db0aaa))))))) (q (q (q (q (q (q (w 0x2ca647484d511da 0x2ca25b2cb650a35 0x18fc5af823d0e56 0x1740f5873d11d2) (w 0x2b9c46888df0c56 0x224a594cb8f0e6a 0x1a6c3884b5f9482 0x224c45385f50df6)) (q (w 0x20bc3b087591086 0x171436f85451056 0x1cd447788ed171f 0x20ca5dbc4ff0e56) (w 0x2eee3ee8bb9909a 0x1fce3a387f307d1 0x58a5dec465101a 0xc3413f40e981d2))) (q (q (w 0x237c5db88e8977f 0x237459488db083a 0x2ca639e84010a4e 0x2e4c47786df0df5) (w 0x18fc21e83e10e56 0x10044768ae711a2 0x10c4215853d0c56 0x225402e84b907b6)) (q (w 0x1d6440288450eae 0x23a426a85f5108e 0x1cd459485bd0e7a 0x10745db88de95cf) (w 0x1cf44748ae711b6 0x149e200852711ba 0x1bea573c1130a3d 0x1b7c37f4b299726)))) (q (q (q (w 0x2f0652685fe976f 0x17e255bcab70bf1 0x226437d4bc3956a 0x2f1628f88230eb2) (w 0x17fa5e3c4ff0a89 0x4345334bc989aa 0x2f365c085f89797 0x9fa5e7caa10bf1)) (q (w 0x2eec1a14bd18de2 0x4dc17e854b1777 0x292c3be4bd38b8a 0x2f5e426880897ab) (w 0x2f6612a84430f6a 0x1e125edcb1f11f5 0x2f760bc87858ebe 0x23d25efc4db0bf9))) (q (q (w 0x13142ff4be1820e 0x2f9655e889897c7 0x194c1f086fb0a4a 0x147a5f3c6170c32) (w 0x2fae37f8be98d82 0x1d643ae8899104e 0xa5f6c7cd0fa2 0x2f9a3a5c74d0e96)) (q (w 0x208c28f474d83e2 0xc7c44c86c90eb2 0x10fa5f7cbed0dfe 0x18725f8c525172e) (w 0xc825f9c65303e2 0x22643ac87cd0e9a 0x2a545c8474d8df6 0x147a5fac4ff0a3e))))) (q (q (q (q (w 0x1f2c41083210d92 0x2fe6517817897ef 0x5da5fdc3790dfd 0x143c5a14bfd80e2) (w 0x198413f84771687 0x21c25ffc64b0cc6 0x120437d48718f86 0x1d1c432865a8903)) (q (w 0xd32600c465101a 0x300e0f58237177e 0x8dc601834717fd 0x2ffe325866303d6) (w 0x2de2602c10711ed 0x5c1ff846b08da 0x2de630a8617007a 0x1ec2603c3070659))) (q (q (w 0xdc436c47b1945a 0x9fc601830d145b 0x1eda604c23703d6 0x302e12a87b78ebe) (w 0x5a3efc75f0fbd 0x8b413f4c0d8616 0x1dc31f8440981f 0x200c4b4894712ea)) (q (w 0x22545f38757021a 0x2ffc60486fb053a 0x15545bc864b0ca6 0x10041ed84fd0db6) (w 0x1bdc315805d03d6 0x108c20e86df0e16 0x2de25ffc2310a2e 0xf6c36d85550a9e)))) (q (q (q (w 0x226437d86531823 0x2ffc28d88230eb2 0x1bdc315805d03d6 0x145c20e86df0e16) (w 0xf3c1ce871297ff 0x110a609c2c70d3a 0x1dc60ac4d50c7e 0x15542a78c08982f)) (q (w 0x186436d864b053a 0x18ac5ff83e10c2a 0x30660e288f697ff 0x1cf44c784d50bfe) (w 0x4345684c1b9302 0x30760e288f495a3 0x30864ba8c1f9792 0x306c56889690e7a))) (q (q (w 0x1d5c3ac88450f9a 0x7c437d88951132 0x1b7c30a86190ca6 0x306e61089688f9b) (w 0x10fc36481690685 0x2084402851b0a4a 0x1d843ab87590faa 0x306c4218845108e)) (q (w 0x25a439e897509aa 0x1f341f082150802 0x1d7e3af87d29837 0x14940f8882915a2) (w 0x1b7c60d810d17ce 0x35a3e9c7cd07c2 0x125445b894905e2 0x72403080770912)))))) (q (q (q (q (q (w 0x2bf45f883ff0382 0x263c5f384d5007a 0x258c4c0873d021a 0xf6c3e683e10fa6) (w 0x1f3628b86df0802 0x9c23e9c4d517e1 0x2ffc3e64b6396c6 0x1f36293841d0c56)) (q (w 0xf145ffc20d180d 0xffa60dca331812 0x185c30c80310926 0x8f2610c2071676) (w 0x1b6437a827b1822 0xffc288830b08d6 0x185430b803d002e 0x308e02e81eb07b6))) (q (q (w 0x1bd42d38157037d 0x9ec15e82bb165e 0x1c2c37b81eb047a 0x2cbc0ac8c08965f) (w 0x5c288830b0db2 0x7ac30c820d0422 0x9cc39e866a965f 0x3d4612cb8d047a)) (q (w 0xf8430984930a4a 0x22643ac8823165e 0x192c3298c210df6 0x18ac02e81eb07b6) (w 0x1b7c37b841d0a2e 0x11b461146138f9a 0x185c01e820707fe 0x1c2c3e686130c2a)))) (q (q (q (w 0x107428b862b07b6 0x2d542ff46138dee 0x11b43958c228f9b 0x185c01e820707fe) (w 0x2882597c3db0c2a 0x1dc60a8c238e7a 0x200c39589cf12c2 0x1b7437d88950eae)) (q (w 0x5c288830b0db2 0x7ac20083db0422 0x3092613c65300ba 0x186424983ff0076) (w 0x2cbc3258c21184e 0x1bdc02e81eb07b6 0x18640f88bf6965f 0x1f4c40183e10eae))) (q (q (w 0x43439e8a21182a 0x273c4b0897b00ee 0x30965f6831e8fa7 0x1cac3e94c278d86) (w 0x2fc40308baa8fa7 0x100430b861907c2 0x2ca63608b289757 0x17fc1b881c1079d)) (q (w 0x1d5c18888450db2 0xde45fb801704fe 0x7c410482590406 0x13542a78bab184a) (w 0x288436d810d05fa 0x286c4e7897b132a 0x8c4116872b0e7a 0xf6c3098b2f0fa6))))) (q (q (q (q (w 0x18ac02e81eb0802 0x1bdc20e85170a4e 0x2cbe26a843c8c27 0xcfa3dec7bd04e1) (w 0x1b0437d4bab8d8e 0x207c449851f17ef 0x1b0c3648bc49853 0x30b603b84409857)) (q (w 0x30a408c81108c9 0xe3413f4c2f83aa 0xcbc1028c0c9863 0xdac5654c0d866a) (w 0x1bfa565c6510da2 0x208444a851b0d82 0x21ec43c4c338eae 0x1ac461ac84910f3))) (q (q (w 0x7144854c378bfe 0xffc0188b6c9873 0x30ee30b86190926 0x30f63e588970ef9) (w 0xcba61fc10711f1 0x8346044c418072 0x311608683209887 0x201a623c1071209)) (q (w 0x312e3c08c4990f6 0xc4a5f0c10d17c1 0x2e5c29040ef81de 0x135426d88b8989b) (w 0x31463338708989f 0x5e4629c77f0bfd 0x315e333861698ab 0x5da62cc1f714a5)))) (q (q (q (w 0x1df262dc3451492 0x1d140014c5d9566 0x41c48447478e8e 0x318639e8a1e98bf) (w 0x6fa5d7c1d5175d 0x2a140cc81b9185e 0x824101801704fe 0x1740f583db1876)) (q (w 0x107421185170c56 0x8b46308699142e 0x30be36d85550aa6 0x9541698baf118d) (w 0xaec404875d0f6a 0x18fc03b8c15057a 0x154c617895f047a 0x8540f584010db6))) (q (q (w 0x318420e89cd00ba 0x318e1d783ce985f 0x5e40e08b790542 0x273403b8517021a) (w 0x25e41c98c0696f3 0x15542a78c0916f2 0x9540f882c70db6 0x1d743c087b504a6)) (q (w 0x305440388090eb6 0x8c44af863f00ee 0x273450b8c61185e 0x184c54d870b0e6a) (w 0x7ac20083db083a 0x149c315805d042a 0x1d6e0e289088c27 0x1dec3ad8c5f02e5)))))))) (q (q (q (q (q (q (q (w 0x4dc2a4882b0ec2 0x2de627f84011326 0x5c07380e11885 0x18ac603832f0072) (w 0x7ac02e8a17060e 0x3b436c4c0987b6 0x9fc1b2836b1466 0x1864108820d002e)) (q (w 0x1b6c2c684491812 0x17c41ed8237060e 0x145c315805d03d6 0x149c5bc8a170c26) (w 0x1f225bcc61313de 0x21ec3d94c099482 0x1d12617c7810f67 0x2a6a3a2c0030fe6))) (q (q (w 0x2de44bc810d17ea 0x184c4f785270802 0x2de60e285f88fe7 0xbf4621cbbb0a91) (w 0x1cac4ca4c5f826e 0x43462f8bf518cb 0xe745194c6789fe 0x19445e84c69825a)) (q (w 0x147c62e817297a3 0x714083812d18d7 0x25ec1d7890b1466 0x31be62e851e98db) (w 0xcba636c72b18d9 0x3d417d86c317f6 0x224c3ee851f0686 0x20cc3b0875d103e)))) (q (q (q (w 0x265409b85491056 0x854636872b12f6 0x21aa636c40109fe 0x1a6c3408389158a) (w 0xd5c32182b30946 0x1bec51a8711051e 0x224c45385f50dfe 0x20bc3b087591086)) (q (w 0x2fd45c881071056 0x100463686df0b8a 0x1c8a435c4ff0c3e 0x1b6a562c6ef0bca) (w 0x194c30a87d30892 0x8c418a862b0802 0xc3c28986d898db 0x10641f7801708ee))) (q (q (w 0x1f4c30c83f50c96 0x7ac20083db0c2e 0x7c4118862b00ba 0x30ac37d8c450dba) (w 0x1d7444c87d118da 0x147c41188270eb2 0xc540868c6717ea 0x85420084ff10d6)) (q (w 0x2fbc59288fc8a27 0x43439589f10dbe 0x1f4e29386130a26 0x17fc0ea84db1179) (w 0x9645428845079e 0xc2444a832d0eae 0x1b7c37d81c5071a 0x27ac5c988fd04fe))))) (q (q (q (q (w 0x1cac39e8b1313e2 0x112422789e903d6 0x17c411686db0b1a 0x1f4c4b685170c56) (w 0x149c30987f30a26 0x5e403888bc84b3 0x4b459f81c103aa 0x1f543ab83430efa)) (q (w 0x30ac37d8761112a 0x1b7c2248b931852 0x1cac36d89f10b1a 0x8f44a982bd0576) (w 0x7ac2f8898504b2 0x145c315805d042a 0x149c30987f30a26 0x208e1d78a3284b3))) (q (q (w 0x21ae3be8173025a 0x208444a8b290a3d 0x714224886b0eae 0x96436d88fd0b1a) (w 0x25b428b862b0be2 0x184c3f985130fa6 0x4cc0bb42598a4e 0x96408388fc8fa7)) (q (w 0x1fcc30985270a26 0x144e0ea83ce84b3 0x962309c7e90745 0x2f3c5c842598e6a) (w 0x13fc5c847f38b8a 0x21ae36187109043 0x2742589cc3d0641 0x3162592c41d0afa)))) (q (q (q (w 0x4bc099839f05a2 0xd0c19f825504a6 0x1d843ae87d50f6a 0x18fc60a88011012) (w 0x28ea594c2fd00ee 0x22845c8854b18d2 0x156a450c5c51056 0x2d144e34c298a12)) (q (w 0x14e40188016938f 0xcc413586d70616 0x2b9460681ff0526 0x81428680169857) (w 0x2e7457283310db2 0x11c423985b91856 0x159c2be842b08ce 0x8b460686db1596))) (q (q (w 0x7ac02e8ae50c56 0x84400b4acb87b6 0xf6c5cec6d90a1a 0x316642185f89857) (w 0x319e2a486c90685 0x5c634c3fd0c31 0xf6c57283310616 0x31b41938c2a98db)) (q (w 0x30ae0f5805d0c56 0x319a636c6c90a91 0x1bd2633c7d51056 0x9ec39a8c2b0e56) (w 0x2d141ed842b08e2 0x1b6a615c05d04fa 0x30ae6158c718ace 0x14245888b2d0ab5)))))) (q (q (q (q (q (w 0x17457284230ace 0x9f613e83db03d6 0xc2c29c803d002d 0x2b9419783350dae) (w 0x30ac1ed81eb00ba 0x119c2f887350b72 0xf6c13e842b08e2 0x14e213ec05d168a)) (q (w 0xdac5ce4b118b72 0x15f4215847304fe 0x1b6c19782990ace 0x9f411e8307171a) (w 0x17c41ed8ae51596 0x1cd4315805d03d6 0x2b2e09b8c6684fb 0x7040e480d51175))) (q (q (w 0x1f741a186c90fe6 0x113422788330eba 0x4dc2e2858d0a96 0x1d762f884010a7a) (w 0x1d745928c171379 0x2ce410a84011002 0xaf439e89db0db6 0x260c1168951056a)) (q (w 0x149c12c827d046e 0x1dc1698bd88ebb 0x26f445d84d50c7e 0x27445928553175e) (w 0x276c36d82150802 0x254415d82bd0e7a 0x96413e8527045a 0x260c3ae87611596)))) (q (q (q (w 0x149c10a8401046e 0x31623aec27d04b2 0x23ec3b08acb838a 0x171429384011142) (w 0x228612c827d1672 0x8f2572c9d91841 0x15542a78ae51836 0x7ac1ed89d1164a)) (q (w 0x1b6c4ec862b00ba 0x1d7412c827d0e6a 0x8f42278b3a95cb 0x2b9429e88a10b1a) (w 0x9f44ec86db0eba 0x18ac02e81eb0be2 0x163213ec73504b2 0x194c30a86db0892))) (q (q (w 0x1d76315853d0be2 0x96439a86fb13bd 0x1b245ed475d8eba 0x1cd44ef8b391722) (w 0x1004293827d12d6 0x224c3b0882b04b2 0xf04391475d8eba 0x1d7436f8b389143)) (q (w 0x1d7612c873513be 0x23ea572c73d13b5 0x304432986fd070a 0x2ca43ab8983112a) (w 0x2ce4401872b0dbe 0x266c4918401182a 0x26f403b89df13ae 0x17410a81eb15ca))))) (q (q (q (q (w 0x9f44b585270c56 0x1d744e8841d0e6a 0x1b745ed4b2584b2 0x9fc2a783110db2) (w 0x82410186db002e 0x1740f583db1876 0x260c39e82fd13b2 0x2544118822d13be)) (q (w 0x1d744e8841d164a 0x964293862b12d6 0x31c412cc27d0e6a 0x27bc5e989928ebb) (w 0x2f4c58f88fc964b 0x1d7459286df05fa 0x100410a85270e6a 0x22dc17880d49653))) (q (q (w 0x18403981c11292 0x10f421f85fd0c7e 0x2dac4c083e109aa 0x119c25e84b10832) (w 0x200434c898d0802 0xe1437e498d9086 0xfc430a88f70ca6 0xf6c449898d0856)) (q (w 0x1cd4293862b00ba 0x2c7c47b498d84b2 0x10044158b910d92 0x2632596c9850dbe) (w 0x2c9436f8b2d0ec2 0x100410a85270e6a 0x1d7459489850b8a 0x1d7439e898e8ebb)))) (q (q (q (w 0x1b0c37f475d9652 0x1f2c44a898d863e 0x1d7463248958eae 0x1e0c577831e964b) (w 0x17fc26a89ce95df 0x1d5c4f88845083a 0xc7c36087cb18be 0x10040828385163e)) (q (w 0x149c10a890b05fa 0x1cf454d8a211872 0x149c3ae8b250e56 0x4b41ce8b488eaf) (w 0x200460b88f28ebb 0x4b42a5882b0ec2 0xebc59f47cb8802 0x171447c87cb164b))) (q (q (w 0x7040e2890b11fa 0x1741ed842b097a 0x1f2e0e289050be2 0x2ca62a58aa10bf9) (w 0x312c0bb4b2d8b8a 0x2ebe03b8c17173b 0x1b7c58f86c90fe5 0x2f4e4f58a21120a)) (q (w 0x23e44798805182d 0x1b244238b1f0eb2 0x171436f87f30bf2 0x305c26a87cc97b3) (w 0xd325edc961139e 0x2ebc58f812d05f6 0x2f6458d895311fa 0xebc5e98bdb0dbe))))))) (q (q (q (q (q (q (w 0x159c2be842b0f96 0xf6c395873d0db6 0x964293805d0802 0x6f23e5c7570462) (w 0x17f409681c1075e 0x1d6441588470a96 0x305c40088050ec2 0x171425e84b909aa)) (q (w 0x15f44f7842b139a 0x1cf450f86db0ace 0xf6c3e58a9b12be 0x1cd4293805d0802) (w 0x1d663ab823104b2 0x14ca3b0c3f108bd 0x17144b047cb87e2 0xc3c36c4b1b92a6))) (q (q (w 0x1d742a54baf8a1a 0x229c41885fd0e2a 0x201c446887b108e 0x171426a8c17100a) (w 0x1cf44bd89750dbe 0x25e44b489470e56 0x149c200875912da 0x12f425c827d0e6a)) (q (w 0x6f23acc4190846 0x7041ce81bb01d2 0x13542a58b2d14c6 0x1cf44bd89750b8a) (w 0x25b44b181370e56 0x1d64118875712d2 0x9f4293805d0802 0x106421184bd0972)))) (q (q (q (w 0x9f65ee884e81d3 0x3a41ed8c710855 0x9645a2805d04b2 0x22743e8898c81d3) (w 0x149e2c086da84b3 0x228c5b7475781d2 0x171441087599056 0x273426a89df1536)) (q (w 0x1cd44f78c610802 0x3a436d85750b12 0x3c428a475d8eae 0x251e0898bf4900f) (w 0x3a4596c5750db5 0x2f662c486da97a7 0x354066848f09ed 0x2f7645187ac97b7))) (q (q (w 0x2bdc57347d58faa 0x3d40c44af789fe 0xe140898c249823 0x308607181b69837) (w 0x2fba612c0610885 0x15d447e83850226 0x30ae3ae80e90db6 0x3bc37a88070db1)) (q (w 0xf6c59f81b706de 0x1b7c2e28c2a900f 0x2f642154c3b8eba 0x21c2633c4b918bf) (w 0xacc365868103ce 0x1a6c1be83190946 0x1c4451a8643051e 0x221c37d86ff0bea))))) (q (q (q (q (w 0x21344498843114e 0x20bc41988a3111a 0x13fc4108bf51056 0x30ec61584a38dbe) (w 0x1d7436f84010c3e 0x2f340e08b249057 0x10ac25e88fb070a 0x149c36d85750b12)) (q (w 0x3a42f8805d07b6 0x744403482f8eba 0x16242158471097a 0x149c36d89d90aea) (w 0x17c402e83db03d6 0x2cb462f4807862a 0x20ce25c805d07b6 0x201a438c52713b1))) (q (q (w 0x3a4315882f1066 0x20ac3ae86df0dee 0x20be59689d0900f 0x20ac40385c50eae) (w 0xc4c5b9480781d2 0xdd41b986d88627 0x6ec1b68a2c9057 0x50c28a83131056)) (q (w 0xdb62e284a28627 0x11c425e814b0625 0x15d42c4817d0856 0xf6c0f587570db6) (w 0x1bdc074862b00ba 0x5f640383150eba 0x1741ed855718cd 0x11cc0a68c5e8627)))) (q (q (q (w 0xf6c403831302fa 0x1bf20bec0e900ba 0x17d2189c6570706 0x213412c4473899e) (w 0xe145738113104e 0x27844f884ff1216 0x5f429386db0aea 0x20fa0bec75d01d2)) (q (w 0x1744251c465153a 0x174615e80c28aaf 0x1d5e2c48099031d 0x25d20bec72b02f9) (w 0x1cac39e897b171e 0x10044b6896b09fe 0x149c5e9817d0eba 0x303411e417d81d2))) (q (q (w 0x7ac15d83af078a 0x67a3aec05d07b6 0x6f40a185151056 0x29ac0e8875d0376) (w 0x1d761ed805d03d6 0x1d72403c3931861 0x12e423885270c56 0x1b6c2c4842b097a)) (q (w 0x2f4c1ed80e902fa 0x84419840e980ba 0x18ae0e38bcc82fb 0x18643aec4930c2d) (w 0x20ce2c386da904f 0x3a4516c73f13fd 0x2a765b8825494d7 0x29aa592c5090a6d)))))) (q (q (q (q (q (w 0x163436d4a6b8e56 0x2e3e5f286fe96e7 0x2f4e1c2811314ce 0x9545f2cc2f02f1) (w 0x1632606c0770c7e 0x952615c4230832 0x1b6a618c63f00ee 0x2ffc13f4c3b8b06)) (q (w 0x1b143114c5f900e 0x299a639c54918cf 0x13642214c75820e 0x2e3e5c7851e98ef) (w 0x2e406a4c798dbe 0x31f6337871098f7 0x31fe3888ad50d5d 0x18ca640c88d114d))) (q (q (w 0x1a2c13f4c838c1a 0x321e5cb8444990b 0x942644c5d70ab1 0x310460342518f6e) (w 0x174c2ac4c41860e 0x5644d94c8b8a1e 0x323e0968170991b 0x1cbc37f86df1449)) (q (w 0x28dc54a851e9923 0xe5450b88069927 0x325e426885e992b 0x15220b8cc6f02e1) (w 0x202264cc629155a 0x41c63c4809992e 0xe9c1d68c5e992f 0x1741a74c5f8696)))) (q (q (q (w 0xe44d94c9b80b6 0xc1c1978c0701c2 0x327e25d8694993b 0x328633d867d15c1) (w 0x18c2651c6c50c4d 0x223443b4ca58c1a 0x329e15d824090ef 0xe7c1d085c915c1)) (q (w 0x1c44250847d0cae 0x229c35786ab0e26 0x216c451888d10e6 0x1b7c10e862910ae) (w 0x1440c64ca98cde 0xd3464d8ca69957 0x329e0a9855d069e 0x101c5338a950a91))) (q (q (w 0xbc1984cad89fe 0x216a657c11f031e 0x1b7c63f4c819902 0x217643d885c98ff) (w 0x2c6665381531631 0x18da42bcbdd10ad 0xb40c44bdd8802 0x21dc4024ca7831a)) (q (w 0x8542008632900b 0x32c61d3827e90ef 0x30a2659c3b10695 0x194c30d4cb58ac6) (w 0x276c33789d4996f 0x275427f89e49973 0x32f607a851e9977 0x14da65fc0530c65))))) (q (q (q (q (w 0x29dc3584cc18246 0xc430c4cc38df6 0x331e1e58c7a998b 0x185c664c6d50659) (w 0x333626c84449997 0x2c2667c6d50661 0x1d4c0014cd18936 0x330e36f8cc28ea7)) (q (w 0x1112669c2970c35 0x8ec1a74cd580ea 0x288416988c899af 0x336e203862899b3) (w 0x35266ec0b90379 0xefc1dd4cdf816a 0x338615f834a8777 0xc1c51982bb069d))) (q (q (w 0x1abc402844299c7 0x1172402c4d90cde 0xe741a84ce58842 0x19b43914ce7842a) (w 0x33ae1b586d899d3 0xef41a882bd0379 0x2ea66718ba899db 0x22be45782d311d1)) (q (w 0x3262677c3b11465 0x287a64cc66f080e 0x1172678c8c705a6 0x1540664cf389e2) (w 0x13fc63c4cf580a2 0x4a267cc10719ef 0xd2a67dc00d000a 0x223442d4cfd80b2)))) (q (q (q (w 0x33fe2d8853490b7 0x340633083ef0c29 0x340e1cb838f04fd 0x3416139827b0735) (w 0x324a683c60d0c5d 0xc429b4c9389fe 0x342e1d783509a13 0x1c4a686c6df17a5)) (q (w 0x10846794d0f8dbe 0x344632a8bbc99e7 0x344e183814b1561 0x174252ac4c314a9) (w 0x7ac11f45d180aa 0x194632886f4847f 0x1a4234bc64d0d2d 0xf6c21746918c9a))) (q (q (w 0x1a4e3268692885f 0x10aa216c3db0859 0xf7428a442b87b6 0xffe1ec83fe8a2b) (w 0x8f237ac56b14e5 0x7ac121423d83d6 0x9060f582408487 0x19aa34ac64d0d29)) (q (w 0x7a4109466b8c96 0x3be1b980ee8427 0x19721b9c64d193d 0x190c32d465d8c86) (w 0x8960f182248cb7 0xfaa113c1e3044d 0xf441f443eb87a2 0x10461e9841087d3))))))))) (q (q (q (q (q (q (q (q (w 0x104a20ac3d30829 0x1914340441387a6 0x182e323860a8d03 0x7f20fdc1e103f5) (w 0x56c56141fd83c2 0x2b0e2b886da94e7 0x12a25b6c64b16d9 0x1cfc64844a98b96)) (q (w 0x327e3218d109923 0x328264cc6391931 0x18e44024ca18c8a 0x2c6619b8b18900b) (w 0x294a654c63b1951 0x1d440014a5383c2 0x1d263a480028ea3 0x37a001c74f0005))) (q (q (w 0x1dc406f474f8ede 0x1dbe3dc827081bf 0x9c23b8c7bb04e1 0x1f841b142718f7e) (w 0x1ee6406846486c7 0x11923ddc80f08c9 0x205423247bf9026 0x119640b84648fc3)) (q (w 0x121a406c81b090d 0x207425744879032 0x203e41b8598895f 0x1662409c8390b31) (w 0x20ec2cc4815907a 0x205e428860a8b33 0x182a40cc8550c15 0x220c365460b90a6)))) (q (q (q (w 0x207644286ca9037 0x1b2a41bc8890d95 0x228c3a746cb910e 0x12be45184ae8e9f) (w 0xd8a407c8a3101d 0x225c4094363912e 0x206e44b881a9027 0x2072243c87b090d)) (q (w 0x21343c1481d911a 0x2036426880c8f07 0x1e5a40ac84d1029 0x1fc43b647978fe2) (w 0x37e3f880de8edb 0x1ee23b7c88f0edd 0x22443a447b9911e 0x1dc644887708e93))) (q (q (w 0x1dd23ddc8910f75 0x222c3d147759116 0x1ea644587a88f47 0x1fea3f8c88b0fe9) (w 0x222c43147f59116 0x205e44588168ff7 0x9c2001c86f0005 0x21bc3df427190de)) (q (w 0x1e36420878c8f7f 0x1ff23cfc8410f3d 0x21043a847fd9082 0x1f8642087e08ea3) (w 0x1da23b5c7ef0ed5 0x11bc00b47698fde 0xf761ee801688df 0x5a1ecc3d9002d))))) (q (q (q (q (w 0xf6c00b47ef9232 0xf7e1ef801687b7 0x5a234c469002d 0x253400b447588ea) (w 0x20ee4cc80169073 0x5a41ec99d002d 0x26ec00b4841936e 0x21464d78016909b)) (q (w 0x5a429c9a1002d 0x26a400b485592fe 0x21be46c801690c7 0x5a43dc9a5002d) (w 0x5423b401792ce 0x220e48e8476802b 0x11da005c00b08ed 0x24d444140118022))) (q (q (w 0x3be0f680ee88ef 0xf7a3f7c1df0fdd 0x79c40c43df83de 0x182e0f3860a9033) (w 0x20e240bc1e7102d 0x248441d4839921e 0x20f6492883c9077 0x2132420c9411081)) (q (w 0x24e4428484d928a 0x214e494885290a3 0x218a42ac91710a9 0x233c43748639262) (w 0x21ee496887a90df 0xd4200bc913002d 0xf4464f48839806 0x221e0418cf2910b)))) (q (q (q (w 0x222618082ff16c5 0x222e192831f03ee 0x26ca446c4f10ec1 0x284c0058011002a) (w 0x53c0a283d8911f 0x53c0a289b29123 0x228e1188632912f 0x236645687df0681)) (q (w 0x2466103830b0661 0x20e248ec3bb0699 0x1d2a49ac11b0242 0x151c2a585070812) (w 0x25d43378970929b 0x25fe5318a3692cf 0x5e0a78145002d 0x1ac24ccc2310c61))) (q (q (w 0x1c426d825716e2 0x1dac059499d85a6 0x1dae01c832c8167 0x2686281850116c1) (w 0x2bf24d2c4d50889 0x317429249a9820e 0x26de08389af82f2 0x15823e6c7cd0889)) (q (w 0x309c5f749bb8b7a 0x86410f8b6296c3 0xbac16f827e96c7 0x2fbe097874a96e3) (w 0x2c1a601c39d079d 0x134c2324b078b82 0x40c0bc4c278996 0x33ce01d8128993f)))))) (q (q (q (q (q (w 0x3ce288815701e5 0x24f45098b711189 0x50400187789a23 0x1f84433865c8283) (w 0x2c1c55185f890cf 0xc141a04b078b82 0x2ed268bc12f1a2b 0x346e1838d1982be)) (q (w 0x17042fc4d1d9322 0xebc1db89949a3f 0x348e2f0888e9a43 0x26cc692c0b50379) (w 0x34a624a80b09a4f 0x115a695c21d0c4d 0x16cc1f64d2d8836 0x17a42f1888e87db))) (q (q (w 0x34c607b87509a5f 0x337a699c21b0685 0x134c2ff4d3580fe 0x2fbe0998bee9a6f) (w 0x2b2269cc07702ed 0x29b45304d3b82ba 0x298642788430fbe 0x147a3f1c7e30711)) (q (w 0x1ee43f14d3d82ce 0xe9413887ea9a7f 0x192437d4d4186ae 0x2be60ae8af89a87) (w 0xdfc6a2c6e30dfd 0x55c0ae89b29a8f 0x32360b08c8c9a93 0x352e15582ad0e25)))) (q (q (q (w 0x35361ea83d10a35 0x353e15582ad0e2d 0x3546181839f067d 0x156a6a9c307065d) (w 0xd126aac5090aca 0x350a6abc2ab0552 0x7841294d438c86 0x1243134d5983c6)) (q (w 0x1ac08581789ab7 0x357e1ca89089abb 0x356a6b0c3951aa5 0xe546034d5b808e) (w 0x192432287109ac7 0x359e37387149acb 0x14e26b4c41d0c5d 0x1dc2214d6b8a12))) (q (q (w 0x35be01e83d89adb 0x1f4a6b8c07702f1 0x9412947d380c6 0x3ec06e851e9ae7) (w 0x35d6092884081bb 0x35de3c087b304a9 0x32526bccc2f04ad 0x35ba64ac3951282)) (q (w 0x1b9c3894d6f83d2 0x14dc24885b89af7 0x2ec27280d29afb 0x360600a83da9aff) (w 0x18c26c1c77f02ed 0x11126c2c687046e 0xde45db4d8796aa 0x362e36687229b13))))) (q (q (q (q (w 0x15726c6cc8d0ab5 0x15826c7c41f02c2 0x2d5c2ff4d918a12 0x364e10a825296af) (w 0x157a6cac5010a35 0x11126cbcd491a5e 0x94a6ccc7811892 0xe843e04d9b843a)) (q (w 0x367e200855e9b3b 0x107422e4da1825a 0x137c274888e9b47 0x369e23885b89b4b) (w 0x2f326d4cc2f04a5 0x1f7c4304dab8dbe 0x171c2e087e090c3 0x171c2e088109b5b))) (q (q (w 0x14242b385349b5f 0x36ce0af8ab09b63 0x954617cc2f02ed 0xbb4170827e9b6b) (w 0x7b40f4832c9b6f 0x36ee3fc84149b73 0x5e46dec77f0bf9 0x361e6c385f49b7f)) (q (w 0x360620b841f1b01 0x17ea6e0c11d07b5 0x37163588dc3986a 0x15626e3c50914e9) (w 0x8f26e4c4170bd2 0x372e319862f057e 0x11526e6cab50a49 0x1b626e7c45d0062)))) (q (q (q (w 0x47429b471d8e3a 0x374e1bc87029ba3 0x37562fc8ab50a3d 0x1c4a3b5c76b065d) (w 0x14441ee4dd794da 0x17e455187109bb3 0x377636f87109bb7 0x1a526efc0b901a5)) (q (w 0x41c28f4de1896a 0x379620085589bc7 0x2fbc6f3c2230685 0x37a63e087bd0ea2) (w 0xf4c1e8843d132d 0x35401580d29bd7 0x37be114834a9bdb 0x18c26f8c5e10ab1))) (q (q (w 0x1c2c535c62f14d6 0x37d625d842c9be7 0x17d26fbc0ed0a29 0x11ac2db4df989aa) (w 0xac05845b78b76 0xd42015c0d301aa 0x1b7c53c45bb825a 0xb040614dfb8cde)) (q (w 0x11c42ea81b9036e 0xcc24c80b08583 0xce06780d5052a 0x37f6047811f031d) (w 0x1c5a6ffc5b10a75 0x101c4024e019156 0x380e1b4819e900b 0x32fa702c0530859))))))) (q (q (q (q (q (q (w 0x1b042a34cbf80a2 0x17e455085469c0f 0x382e0a9855a9c13 0x28d436f8b7f1149) (w 0x1b045e64e0d870a 0x21145598ae7070a 0x18b41204e0f8bf2 0x63a708c05d057e)) (q (w 0x1da46134e13810e 0x54c584855c9c2b 0x386626d86b09c2f 0xf7270dc769014d) (w 0xf8465b4e1d8106 0x156c25c842c9c3f 0x388e2888e218aba 0x50c0a480871071))) (q (q (w 0x632712c189031e 0x1ec0e78e278292 0x19c420286229c53 0x38b633787169c57) (w 0x38be3578c350bfd 0x38c60c4804f031d 0x2f34719c6c11c11 0x38de66786189c6b)) (q (w 0x1c0a71cc4c508b1 0x2acc5734bc19782 0x38f617583ce9c77 0xcd2651cca31451) (w 0x83430b4e3f841a 0x131406a4e418cc6 0x3a43184e438172 0x2ee47004e458c5e)))) (q (q (q (w 0x185a700ca290cde 0x29042a34e478c1a 0x1afc21c86269c93 0x217442186ff0bea) (w 0x20c45208a4b1866 0x101c27f8a29105a 0x392e30686149867 0x393e1f08e4d8ca6)) (q (w 0x3382728c4011905 0x4940be4ce18586 0x3956284855c9ca7 0x28ca72bc23b1905) (w 0x152a67ec30719fa 0x1641204e59880e 0x39763068e449cb7 0x1d4a72fc6750e21))) (q (q (w 0x11944a68131026a 0x12a42574e619022 0x29b452086750806 0x12be55686228953) (w 0x1aa2731caad0c4d 0x14242994ad595aa 0x2e961c98ba49ccb 0x399e0ea8b71079d)) (q (w 0x20123e5c5770f95 0x1cc666480580e6 0x29045828c729cd3 0x39ae400844298e7) (w 0x382264cc4ff1931 0x1c0a736c5bf0a0a 0x39be32a8bc9149a 0x15222c8c5910a3d))))) (q (q (q (q (w 0x183436c4e71826e 0x39d617e831e9ce7 0x39de299803b0a69 0x26da73cc3f50c31) (w 0x2acc28d49b7838a 0x39f60e285fe9cf7 0xcd4197830b1add 0x3a0608281729cff)) (q (w 0x26e2741c1070a49 0x19b472e4e858e56 0x22ac4d387171d0f 0x26d2700cbb91c02) (w 0x2bc418f4e898e6a 0x3a2e3b280a695e3 0x29a2746c2070669 0x6f2534c5090ad2))) (q (q (w 0x44c18f44b7896e 0x3a4614e82129d1f 0x622749c623134d 0xf4c6954e9583a2) (w 0x1e8c0fd4e9787ae 0x156c25c855c9d33 0x3a760ed81889d37 0x159c2ad4e9f8b0e)) (q (w 0x3a8e30787089d43 0x612752c7c9063d 0x14da753c1cf0126 0x14d2754c5350922) (w 0x18f474b4d7d9afa 0x3aae33686229d2f 0xf5c1ea82fd0d95 0x16bc29d4ead8dbe)))) (q (q (q (w 0x156402d855a9d5f 0xf441e98b2e9d63 0x574212855e965f 0x14242b38eb0884b) (w 0xbec1bc8ada9d67 0x3ab444086ff12ca 0xf5439589b90dbe 0x252c57f889d07ae)) (q (w 0x353440f8b051d2e 0x2bfc7568e8495b7 0xf441ea810d0a42 0x8e425f86949d0b) (w 0x4274bc6330c5e 0x15742af84b30a1e 0x1642b8845d15d6 0x5742b04aeb80a2))) (q (q (w 0x3ad61ff86189d5b 0x19a41094eb79742 0x2a5654a8d4c9d73 0x39c275dc66d0c69) (w 0x3a2275ec4411486 0x3afe2e28c7d0dbe 0xfb6284856507d9 0xf3a760c1c917bd)) (q (w 0xe1418f4ec3950a 0x16942cf85349d8b 0x34ee2ed8d3a9d8f 0x3b12764c1490309) (w 0xa8c3354ec585fa 0x3b362868b269d97 0x1152767c60d0c31 0x1cfc4d84ed187e2)))))) (q (q (q (q (q (w 0x3b5636f88809da7 0x37aa76bc2a10cd5 0x18e4311885f17ae 0x1c4474389a69db3) (w 0x15145dc88ab1d7e 0x268c2e283d507a6 0x1cac4dc86df1da6 0x265a4dac735136a)) (q (w 0xf4c2c485451c02 0x37aa700c5c507aa 0x135451486391486 0x252a521c3d5132e) (w 0x305c30680611676 0x31244d38965087e 0x235c4128adb1d0a 0x1b6c4cd85751a9a))) (q (q (w 0x26ac1e9899718e2 0x3b4c4d1897d07a2 0x25f637b89b5133e 0x26d64da8ac3133d) (w 0x26d44cb497d92fa 0x3b4c4d1897d09aa 0x320c5758dca92fb 0x2b6e2888aba936b)) (q (w 0x26d6306841d1369 0xf5c1e9866f1db1 0xec19a4aeb932e 0x185c5d083ff0e0e) (w 0x2e861038c710c32 0x3a226f5caa50e2d 0x1cf44d6497d92fa 0x3b424bec97d1d0b)))) (q (q (q (w 0x115a744c41709be 0x10b42ac4ebf8966 0x25f64be89b09da3 0x156a732c3f11cc9) (w 0x1852769c50f0bc6 0x3a4430a4ed98da6 0x3b6e3698e918c32 0x3b3276ec23104cd)) (q (w 0x20c0c64edf8236 0x3b8e36d89b09dc3 0x220a772c14b12f9 0x25f44d5891b0776) (w 0x3b9c14e86189dcf 0x3b9e3068ee51c96 0x220c4d6839d1c01 0x267c722829d0d66))) (q (q (w 0x15d472586191346 0x3b9477189ab0b0e 0x3b9c4dc860d12fa 0x1acc30a4e019362) (w 0x1b4436a87231dcf 0x26e42de83c11562 0xf541e98b910a8a 0x18e47424ee992fa)) (q (w 0x2a5654a8ee89dd7 0x2c1455782150c4d 0x2cbc2e288011372 0x3bac54a89ad1486) (w 0x268c4cf89971336 0x161c2ba85890b02 0x3b9470089a71362 0x25f41eb83d31dc6))))) (q (q (q (q (w 0x2a5636b834c9487 0xd3a700c5b10a65 0x48c1984ee58462 0x1440298e169dd3) (w 0x3b8c2c089b09c2f 0x200c5598d4c9dc7 0x26e439389ad165e 0x266c1ea83d31722)) (q (w 0x268a597c9971dc6 0x266a597cb2f1066 0x20b45598ee31a9a 0x2cb44cf499b965e) (w 0x252a4cdcbd91336 0x1acc4d6863f1dba 0x25f4018803d0c2e 0xb0c13f4b2f8c1a))) (q (q (w 0x80c1a78351061a 0x25f44d5891b0462 0x252c31f8e849357 0xffc24986171356) (w 0x39743068b2f1122 0x268c4cb8eeb134e 0x266c36d85870b12 0x3b8c521897d1236)) (q (w 0x81c08c83309237 0x26ae04c818c9337 0x84a48dc91b1361 0x6641bb4a438536) (w 0x35361038b8c965f 0xd0a742c52f0c31 0x47c41e4ee394ca 0x10a46ec4eeb8232)))) (q (q (q (w 0x1a526ecc55f0ab6 0xc241964eed8572 0xb645664eef840e 0xe7c1d08ae0959b) (w 0x3bce01e82129de3 0x188c31382b10449 0x3bd630688a2844b 0x5ae221816b0bf9)) (q (w 0x38aa77bc6df1bb5 0x4543a94e2b8c72 0x4743aa4ef98202 0x3846104efb8a1a) (w 0xdbe1b7819e9843 0x3bf626e84e70021 0x291c09b8a650681 0x52c1a84eff9482))) (q (q (w 0xc7a781c5d11e03 0x143c6f848899112 0xdbe1b781b69be3 0x1b7c782c3850dfd) (w 0x108c26085609e0f 0x2542c54f098186 0x186a785c1850312 0x34cc0fd4f0d8cd2)) (q (w 0x1ef43a887a30276 0xa343814f0f8f82 0xb142618692851b 0xe0c146831c9e23) (w 0x104a146ca4b15da 0x1b7c41b4f13893e 0x1ca43ef893f1286 0x4dc2c683430e66)))))))) (q (q (q (q (q (q (q (w 0x79c0f281e302ca 0x1cce27f85170a7a 0x2dba41bc11311e1 0x135427f85c51102) (w 0x160448f89271246 0x79c0f285890aea 0x8346584f158dbe 0xef41cc832d1963)) (q (w 0x3c5e183893303be 0x3843f783951881 0x3c6678b8a3319fa 0x5f478dc1550fdd) (w 0x28cc1838cfd1e32 0x84478d4f179e2e 0x2d5a78ccb8d00b2 0x3b544a14f1b89aa))) (q (q (w 0x13fc28f872b103e 0x249a76ac1e703ca 0x4944918ed502be 0x3c6407a80e10fde) (w 0x317c02c8f17127e 0x1fbe183893303be 0x201a62fc3ad1bdd 0x1fbc671893303be)) (q (w 0x3b563c181789bdf 0xcb449981df1961 0x28cc67183071bde 0x101c31341df8fde) (w 0x24ce33786248fdf 0x371a0efc1df1275 0x16f42a34cb18aca 0x329611b8ca49b8f)))) (q (q (q (w 0x151a6f7c15f0ac1 0x1c40bc4ac19582 0x3c6670b818c9e2f 0xd0a78ec6d70661) (w 0x2eec2a34f1f8fbe 0x3c861068c569777 0x3c8e2848565164d 0x24ea6b4c60d1ad1)) (q (w 0x2d6c3894f258e6a 0x3ca624983fe9e4f 0x26ea795cb050c49 0x305c2fa812d0802) (w 0x2f5c42584fd0686 0x1eb43da881b148e 0x18fc03b8d590f5e 0x13540f381e503c6))) (q (q (w 0xde43298cca9377 0x356637f86fb1997 0x23c2796c0f517cd 0x22744258bc9038a) (w 0x26ec48682071ab2 0x233448f873d126e 0x77c48a85750ae2 0x24fc39589430dbe)) (q (w 0x24aa486c6db1e4a 0x248a486c90d0e7e 0x1b6c46685790e66 0x77c48a8c3b1066) (w 0x63a399c90d124e 0x31f24ddc5810246 0x24ba6acc6df0b8a 0x3cbe3888c7d1d0e))))) (q (q (q (q (w 0x3cc636f85c50e21 0x4dc7978f1f1159 0x78c36d8f15119a 0x1b7c0ef891503ca) (w 0x249c2e28f25127e 0x77e399892b121a 0x77c399c72b1285 0x77c39e893683bf)) (q (w 0x124c5b641df9276 0x3b0a486c6170c32 0xe34777491583a2 0x3c560e181789d87) (w 0x18c478fc4bb0855 0x17d45518f2e9e4b 0x3cce1f885389e5f 0x117a79ac2330855))) (q (q (w 0x1cf449d4f37891a 0x1b7c2e28f2e9e73 0x1b6c2bc892b09aa 0x248c49d8b45123e) (w 0x24ec3998f39126e 0x79460d88f08e67 0x1cce39981df1222 0x7840f288370641)) (q (w 0x9a20f0c1df1222 0x1d7c18e41e585e2 0x61404c858a906f 0x1cd449f48f18312) (w 0x1b3c29c47338e66 0x3cbe16d8c7a9257 0x24ea79cc6e51035 0xf8472547338e66)))) (q (q (q (w 0x3cf644f86fe9e77 0x3cfe3998c71124d 0x392c49786391265 0x247c086852507c2) (w 0x1b6c2ba8571119a 0x24fc36f86fb0ca6 0x78c39587351286 0x24dc399892703ce)) (q (w 0x244479f89230e7a 0x2bfc3e48b0503be 0x77e3af889f0fa2 0x77c79f81e11245) (w 0x786046818e83bf 0xffa0f1c14715b5 0x158c67f41e7807a 0x77c49d47338a12))) (q (q (w 0x233648d88d683bf 0x205a305c3d70c15 0xf5c40c481787ae 0x206624d8eca87af) (w 0x34ea46bc5091d41 0x48c77549118ad6 0x247e2b28e649237 0x78a491c57f1dbd)) (q (w 0x15dc44641e38ae6 0x221e2c28886911b 0x388a493c5651d11 0x190c433492f801a) (w 0x24ce0e289a890cf 0x12a249bc4671b4d 0xc2c4cd44a98b96 0x12a626484a89277)))))) (q (q (q (q (q (w 0x24fe4ae80971189 0x250e4ae80851365 0x266e0ef81031a61 0xd5c3de8ca1102d) (w 0x28d4388828f0566 0x204c4558d430df6 0x20b45dc8a4b1036 0xc1409c80d9146e)) (q (w 0x77c27f833712fa 0xacc1ab87bc81b3 0x1bec51a8711051e 0x2ee452588ab1a86) (w 0x102409d8549105a 0x25f43b987750e8e 0x36723b9c1df066e 0x1bec51a828f06ae))) (q (q (w 0x2ee452588ab1a86 0x1ef23bac1df105a 0x224c6b286fb051e 0xe8440d8881114a) (w 0x26a60ef833b06ae 0x119408b81a51029 0x292c40d8d430632 0x26a438a88a51156)) (q (w 0x1514201840707ae 0x1d2c3a887530eea 0xcdc4be813b026e 0x64a08bc1df0ee6) (w 0x19d43f08599034a 0xe843b788650cb6 0x28d4388828f06ae 0x22ac3c68d430df6)))) (q (q (q (w 0x2ee45a787751496 0x36408b8a37105a 0xf9c27f833712fa 0x220206cc1df07c6) (w 0x4e419d875307ae 0x151c51a8409080e 0x25f45208a6d0a8a 0x147a08bc1df066e)) (q (w 0x224c40f86ff01b2 0x36627f83e7022e 0xa3c36587c307ad 0x101c19d83570742) (w 0x28d46b286fb0dfe 0x29b444e85450a8e 0x146c40f8aff1482 0x3660ef84ff01b2))) (q (q (w 0x3b8a08bc1df0e89 0x246218cca471482 0x4c42a446cb823a 0x28da3a2c4070a0e) (w 0x32b23b9c17314ba 0x1b245c74775826e 0x2eac31249198d86 0x297615682ab1353)) (q (w 0x5d256dc4070c45 0x1ba436c4b8f826e 0x328609885469757 0x33fe040822f04cd) (w 0x173e3dd883f0b9d 0x370241fc4070a91 0x143c2b04d31824a 0x367608b851a9a77))))) (q (q (q (q (w 0x369e09c83050685 0x292c55984810a35 0x388e14181fc9b83 0x622709c11f1c25) (w 0x63a732c1470232 0x31a2744c57b03b6 0x48c1028ea1999e 0x11d41ec8b109d97)) (q (w 0x1b5c0a48b1188d2 0x24ec103833103da 0x3b7e1ca8ecb0246 0x1b5c5888081161d) (w 0x24ec103833103da 0x3b7c1ca8ecb0246 0x1c6e38d86d89623 0x1c8a765c1c71189))) (q (q (w 0x2c447464edf8d16 0x8ac1304b118246 0x18dc3268c849dd7 0x136c26b89c8990b) (w 0x17d45508a369e7f 0x14941f389a09543 0x3d060ef86550a3e 0x3d0e15482b10d5d)) (q (w 0x380272fc6c11cbd 0xa1c4334f458ac6 0x31f27a3c6a90d5e 0x11c09f4f49954a) (w 0x157a09fc341067e 0x157a7a5c05900ba 0x37627a6c04f00a6 0x4c00385db02ae)))) (q (q (q (w 0x1b942e487109e9f 0x3d4e3ff84129ea3 0x77c2e485cb15c1 0x3d5e36985389eab) (w 0x222a654c1df1951 0x77c5b1488b83be 0x1d1e0ef874696c7 0x1d22001c1df0005)) (q (w 0x77c4d0474983be 0x1d4e0ef87529343 0x1d423a5c1df0e95 0x77c3e0475183be) (w 0x1f0e0ef87c28f83 0x1dba3dec1df0f79 0x77c3b8476f83be 0x9c60ef82708ee3))) (q (q (w 0x5024a6c1df1299 0x77c570414183be 0x35060ef8d4095c3 0x37a25f7c1df17dd) (w 0x77c7304de983be 0x3bc60ef8ef09cc3 0x3be2444c1df1111 0x77c7874ef983be)) (q (w 0x23ac2b489ec83bf 0x159c2c088de9e1f 0x15d446e4f0f9e1e 0x1eac1134f5993a2) (w 0x1d443e04f5b8ea2 0x3d667878f589ebb 0x26627afca57069d 0xa4435e49998c1a))))))) (q (q (q (q (q (q (w 0x1d1c3b14f61853a 0x3d8e26a86ae8ec7 0x1dca7b2c5bf1ba9 0x1d4c2324f67826e) (w 0xd0c36386249ed3 0x3db63ef8f6b960a 0x19f41d08f271745 0xbc131467d8442)) (q (w 0x41447d4f2784d2 0x7ac6074f6f821a 0x3c42d2819e981f 0x1b5c0a9834c9ee3) (w 0x3dd60a98c289ee7 0x4f27bbc20f0c39 0x10a4319413d8e92 0x16fc4084f798466))) (q (q (w 0x8a45df4f7b8b86 0x26325dfc351069a 0x26365258aed0226 0x1c8a7bec11f02f9) (w 0xa8c0574f7f8776 0x3e0e1f18f689f03 0x2f727c2c1250a71 0x4dc1a04f87842a)) (q (w 0x79c30b4f8985fa 0x193c325846d0c2a 0x11b6029842a83cf 0xcbc73f86d71981) (w 0x18ba7c5c1231c62 0x104a7c6c63100ba 0x20423fac8110fea 0x10a47564f8f902e)))) (q (q (q (w 0x1b7c2e280d89f23 0x634070818e9f27 0x3e5e10e8ba29f2b 0x5d252dc6df14b5) (w 0xf842924f99821a 0x31c40f34f9b8c3a 0x3acc2848ed083cf 0x367e6cf86289da3)) (q (w 0x2b6a7cec65715c1 0x396c1a64f9f8d8e 0x396c1a54fa18696 0x3a2272dc3071466) (w 0x101c21e4fa38242 0x79e56181e69f4b 0x152a7d3c1370631 0x1c412a4fa9826e))) (q (q (w 0x3d4e3a98f529f57 0x3bce30b8ef30c29 0x6227d6c1390a8d 0x16411e4faf8236) (w 0xde45db8c949f63 0x325602c8caa976f 0x32ae01d80e307b5 0x3ece2b685830855)) (q (w 0x39da7a2c5091e89 0x156a7dac5b10a12 0x2c40674b099612 0x3ee60a681849f6f) (w 0x328a7ddc7530ffd 0x1d8c03c4ca3880e 0x1d8e37086fa80f3 0x95a7dec15306a1))))) (q (q (q (q (w 0x40409e4fbf80ee 0x16ee1ce85ba827b 0x976028825d0481 0x328e5208b051945) (w 0x2b827e0c05d0859 0x2acc5b24fc38ce6 0x192c27f8f31114a 0x19347228a030cde)) (q (w 0x286c39e8a0f0c9e 0x285c39f89f70e56 0x2cb44f488710e6a 0x5ac2a5464b91ce) (w 0x271c26a84070c72 0x2d3c5a988ab1096 0x285c3378f31114e 0x1cac50d85c50e6a))) (q (q (w 0x19347228a030c96 0x27dc39e8a0f0c9e 0x34f451b416b8e7e 0x5ac4ec84ff1dee) (w 0x22944538ab3169e 0x1cd450b85c51e62 0x27dc7228a030cde 0x283c327864d0e7e)) (q (w 0x192c3958a1b0e7a 0x5ac0f389e882d7 0x79e520883e82d7 0x89611287510f55) (w 0x2b6a325cbb110bd 0x2d3c42d8a290d8a 0x19362e28f31114e 0x1354327c5c50be9)))) (q (q (q (w 0x21c60968e488f57 0x23665318a6511b1 0x2b6a473cb5118f9 0x239c45386c510b6) (w 0x271e203866f18fa 0x2f224ecc07b0319 0x4345b049e984fa 0x280e02b842c93ef)) (q (w 0x3ea2507cbef0f79 0x4bc0b94a178b8a 0x298e0af8d549437 0x2d462e3867b0e21) (w 0x21925b2c4011ad9 0x3ec0ba48658ede 0x34f65f781729763 0x127e24f8e5f0a89))) (q (q (w 0x1d2a724c0770889 0x1d4a7d4c7bd0436 0x1bf27e2c131026a 0x3f1e57086e306fa) (w 0x31f27e4c6770f79 0x195c7784fcb8dbe 0x1abc14386a89f9b 0x353607a8d4c9f9f)) (q (w 0x3f4625084a50879 0x37027e9c15f1969 0x8543f74fd589fe 0x112e225861c8fdf) (w 0x31f47ebc6bf0c49 0x8746514fd98cde 0x3f7604a80d49fb7 0x1d2a7efc2b30d5d)))))) (q (q (q (q (q (w 0xacc3124fe18276 0xc3bc4fe3855e 0xa3c358413f827e 0x3f962b989aa8ef3) (w 0x15827f3c099150d 0x14c2b04fe98dae 0x3fb608a874a9fd7 0x5d20b5c16b1425)) (q (w 0x3772509c063026a 0x3fbe2e58545094e 0x35846b180390251 0x1c603882569fe3) (w 0x94a7f9c06302e9 0x1aa45064ff58096 0x94c71182549fef 0x8421a81169c47))) (q (q (w 0xe2c13887e4886b 0xe2e201846484e3 0x45a3f2c3030f81 0x10d4203821d16ee) (w 0xd6e1ad8880886b 0x2dde7ec8ce71c59 0x9fa673c23b0c65 0xd3c1d383ad03d6)) (q (w 0x35ca1d3c16b069a 0x191c4404d73803a 0x1e9471146498c92 0x3fee1f184649ff3) (w 0x4f2164c2c90f79 0x119209ec8cd022a 0x1c5c38a84a70dca 0x3ffe08988ca9ffb)))) (q (q (q (w 0x294a6b3c39f1acd 0x186a800c2fd03e6 0x1d4c1eb50038cce 0x401e05a805ea00b) (w 0x402637383570e29 0x3e3a805c6831a0d 0x2202806c403080e 0xb2c3de500f8c16)) (q (w 0xec41a9501185a2 0xb2616782c8a027 0x146a167c65f0c39 0x130c3914ffb9ff6) (w 0x1147fa5015837a 0x11c02182529feb 0x290a7facff50a92 0x7ac1a54a43806a))) (q (q (w 0xe04192501783da 0x1a0c318501983e6 0x19c220501b8c1a 0x874314501d8812) (w 0x1c34337900ea03f 0x345609c8d148e1b 0xeaa807c6670425 0x5ac13f43ab82d6)) (q (w 0x2a160b58a8484ff 0x220a5c4c16b1711 0x5ac5d4488382d6 0x2cee0b58b3a9753) (w 0x201a5b5c16b16d5 0x5ac1dd480782d6 0x340e0b58d028777 0x24721ccc16b0731))))) (q (q (q (q (w 0x5ac005491d82d6 0x2dc60b58b708017 0x52008c16b0021 0x5ac6db401582d6) (w 0x36060b58d809b6f 0x2b32733c16b1ccd 0x5ac4da4acd82d6 0x3bf60b58efc936b)) (q (w 0x2efa48ac16b1229 0x5ac7bf4bbf82d6 0x5ae0b58c0e9eff 0xb22607c7a32021) (w 0x1d2c03c824b1aa2 0x71c2ff4079919a 0xb26181835a8497 0xf3a1adc1db11fd))) (q (q (w 0x52c5da4d51858e 0x8641275021860e 0x1f8e3b787e2a047 0x218a2e7cef10b9d) (w 0x409600580150022 0x23fa813c1d51161 0x41c47f502983ae 0x41c485502b91c2)) (q (w 0x1840b8502d91de 0x2f847ff88d2a05f 0x80c331861697c3 0x40ce089890aa063) (w 0x245481ac20304d5 0x2fc1b781bca06f 0x43446a40bf8292 0x81c71b436f92c6)))) (q (q (q (w 0x40e6361831c9c6f 0x1bfa81dc0931171 0x10242a45039a072 0x7b40f48330a07b) (w 0x41061158266a07f 0x25d2821cf110379 0x3b7a822c8e9021a 0x4ec81e4edf8786)) (q (w 0x411e1038c06a07b 0x9fa824c2071d9d 0x9fa16ec2dd05d2 0x324a1dcc3bd0772) (w 0x2f402f504b825a 0x301446a405f8456 0x41362468458980b 0x2a0a409c6e11025))) (q (q (w 0x4347ff504f8b0a 0x4b4690834c9fff 0x414e1878ee4a0a3 0x228a82ac6730d5d) (w 0x89a82bcee50daa 0x369c68a8227855e 0x17140b385f89a2b 0x7a46b18940a0b3)) (q (w 0x417607181b8a0b7 0x9a282fc37704fd 0x1d4c7fd42dd85ba 0x3b0c566826a9ff7) (w 0x2047645061840e 0x44407f8ffa9d93 0x8a4118825c8223 0x52c78083cf030a)))))))))) (q (q (q (q (q (w 0xf9c7c14f01875e 0x3ec08587529f07 0x2ef61e88bbc9ff7 0x2bea831c6770e25) (w 0x8cc1334afb877a 0x413e04c904ea0cb 0x26621ebc3d71e71 0x342a79ccef506e6)) (q (w 0xc3416e506783d6 0x8c482b8ee5089e 0x415e33b86aa85bb 0x41a60f68ee51261) (w 0x7ea309c7710c25 0x1d4c1eb506b8512 0x3a721ebc3e71f06 0x2e344894e9d8296))) (q (q (w 0x5544d9506d83d2 0x3c94319506f82b6 0x41c61b986309e4b 0x41ce483810711d5) (w 0xfa556caad107d 0x30d435750759032 0x41de26d8e2e986b 0x28da83cc0271349)) (q (w 0x41665dc884b20b2 0xacc83dc28f0fc5 0x377437f86fb06ae 0x3a7a83ec6df146a) (w 0x41fe2e2896f0296 0x161c0ed81e1002d 0xde431540179d3e 0x3a9c0e88f01116a)))) (q (q (q (w 0x18ae0a580f50dbe 0x18ac45ac73512f1 0x2f8483f801712de 0x3d46a6897711ea) (w 0x18ae62f8806802f 0x3d46a6c307065e 0x3a9e395897a9d3f 0x41b400b8e9f12ee)) (q (w 0x3204314401781ea 0x4a274fc66f14b6 0x41b60708005029e 0x289283fc4510b19) (w 0x1bfc11486df1966 0x24f41838379100e 0x2bfc44e8d532103 0x420e6b08a230a3e))) (q (q (w 0x2bfc44e9081208d 0x47c7f88a230a3e 0x145c070906d1366 0x208e41184ff2106) (w 0x1b6a315c3070c55 0x18ac620812902f6 0x208c28b8d4d01c2 0x405c1e28db89047)) (q (w 0x7fc60348239046 0xd3c0f5862b074e 0x208e00b83071046 0x2ee442e88ab1fb1) (w 0x11b41344d4d9062 0x12ec13f82e905ba 0x228c36d82c306e6 0xc3436a835114ae))))) (q (q (q (q (w 0x16244d542dd869e 0x26ae3048be685d3 0x405e3138ff18d7e 0x25bc798873d12cd) (w 0x147c40f8a6d0e7e 0x259e4bb88b509fe 0x25bc836c5c51925 0x8c416e812d0e7e)) (q (w 0x25dc29e870b12ce 0x208c4bb8ea71226 0x3a1c4b84017802e 0x259e63e87111047) (w 0x50c4b8c1491365 0x1bfc0d4907c9d0f 0x20b45dc8a4b1156 0x17146498a371c12))) (q (q (w 0x18c283ec6df09fe 0x13b444750818d0e 0x398c73844e389c6 0x74c6fe8e869cc7) (w 0x272c2f888eb1526 0x35405c8806a107 0x136c46282f1079e 0x413a842c93d098a)) (q (w 0x223a827c9cb2106 0x81474350838bba 0x3bac4d95087866a 0x61408c811f0656) (w 0xb060cd82c09dd7 0x23c2827c165209d 0x2044d95087a10e 0x3bac08c811f2113)))) (q (q (q (w 0x17944474eeb91e2 0x42362f2819ea117 0x382407a81c1210d 0x13fc29e85171926) (w 0x171455450878be2 0x421e1ca9087211f 0x26ca848d0731925 0xae4130509380a2)) (q (w 0x26cc391808d057e 0x299a1e1cec90786 0x26ca84ac7d71566 0x425e7648185011a) (w 0x290455e903d0221 0x324463c88931132 0x44627f8e8d06f2 0x3d463c8ccb1789))) (q (q (w 0x3642e585c90222 0x289436f904f120e 0x44610384ff0e5e 0x16f404690851541) (w 0x23c41e18a1d1d0e 0x14f428b81d10e5a 0x5f436883b513f6 0x201c7758e87023e)) (w 0x28940e883b7079e 0x24ec08889fb20fa 0x2b34103853d0a2e 0x88c93d1d86))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,824251646380515380),(21,62871669684270893737582734),(25,66800826099900788803485832),(47,7305698876042572267655),(56,89464347790445215033270289),(60,3456788386828373837507289138230258900228161540),(89,1842015131635146758),(95,67103426701361150625464455),(108,314474553411778487170651201591),(110,1531270604228059155),(111,130869245464505973024653331),(116,1121523314164293729),(119,100067639189659),(121,968371786755506323),(136,2765538797134492958140732635373132984070078486),(139,22972247214609227875139588),(158,25691666153874806527926278),(159,51509329287318229683920247373133037572),(160,25994340335139282386731012),(181,1040433780048076967),(184,25692699076967891776733192),(190,99517748904069),(239,3456759799952514301659015063176339587286056964),(240,7969754636150751002757),(241,1040449724912705683),(242,92919873806472),(243,15237474523479968129046),(253,1315075283132653572),(254,1315079681447600132),(265,810742502202318980),(274,487301631484059930168359232224634370834436),(275,10847144917140509089798),(286,819750800968704134),(287,1035927981531660455),(288,1035923583082487942),(289,1035927981531652230),(293,1585320400517308433),(296,130870057112246264401264648),(300,1927609364018274324),(302,1035925232752582793),(312,37480611392548597035008028),(318,1589788262325714952),(319,102266259734690),(326,1878069767647412269),(352,68010157747885589478375558),(356,15237452002731642806327),(359,139104395755684),(366,5152348603290450520519535800631446),(372,9187383865151929393302),(393,14020088513050473570349),(396,15237433991081509568534),(397,148568824826192081376132628492),(429,88520954478620),(432,155039394127890),(433,126035017979635242799349786),(438,314474552673922235021151223861),(439,6715425574331791884309),(441,1144046262788087982),(453,1010191111911895880212456988738),(460,1139514621721690274),(467,100617260728470),(469,140200551743650),(476,105015642783906),(477,1148522920622260386),(491,38091802664553436955885051710210602767118512570374),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(500,1459208065542299652),(501,1459212463857246212),(502,1139528917520589001),(511,954875284611965060),(520,12027664488512367419398),(521,12027736546106405347334),(522,12027736550504854511622),(530,999917878962151559),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(538,3300651863962746538902743577775959869596254214),(549,1062960026334036105),(562,15053020595190753755202),(564,923326993851793540),(566,963883583378350217),(567,932334193106534532),(569,1585320401457225801),(570,986377388634980484),(571,119860593524899),(576,1711436586065436741),(579,15680218895398507937804),(591,945889557857589533980372901967),(593,12950091770787864870978),(596,15237582624165011775561),(598,7933005284632488460420),(599,12654961887705280823366),(603,8191295734861366821014),(625,1117016417277452433),(649,104466222547089),(650,981902380739747986),(654,1531271707766587412),(659,16711852185),(683,311992929939422362203222278210),(712,1531276106215890964),(715,1878030185027371028),(716,15495814512753716641818),(731,138553499295956),(733,100616454529047),(743,17614218290707897049534109230584750124),(744,113260906021007),(773,27112816739),(777,3910993502292410744876),(789,851280947035054242),(804,227056332455986),(805,197368847515728),(806,314474552969101674194794111049),(807,1585336894333050960),(808,1144052860663316666),(813,1639371844329504812),(814,1639378441399271468),(821,1135039063399170220),(830,4686022490505305563183),(832,13503521126143398363182),(840,1144046262788341966),(841,1080995317645164718),(842,1144046262788145326),(843,1144045712428351662),(869,117110136447123),(890,1013428127551529110),(902,1022660578643487147122712264754),(909,1148549311787319474),(910,1148542164760412338),(921,1139534415213011092),(930,12618036865012607426579),(931,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(934,559586681190346830893801685012),(935,124824616366432827151122451),(936,1823994134176776196),(937,1842008532686258180),(938,7748447747163028619411),(939,9187383865151929393300),(940,188572754493520),(941,1134975282328117273),(942,124258572869796),(943,3547445),(944,972894631460675720),(945,208915598770267),(948,3350797),(949,103366241173637),(950,3547409),(951,1751958533056086060),(952,1769972931565568044),(953,28412966877236173258014740),(954,31133049971391630902763540),(955,12986944727088527310875),(956,111225344837124888237309997),(959,2892057),(961,3514649),(962,3547417),(963,3219739),(966,3318043),(968,2892061),(970,3514653),(971,3547421),(975,3318049),(977,3252517),(980,3252519),(981,12987079847173117632585),(984,2892073),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,14499618272979467206722),(990,1783483730447679532),(991,14794766178158820032578),(992,1819512527466643500),(993,1842030525603495980),(997,1013430876733325513),(998,31435650338658765123092488),(1001,10330424401798990340103),(1002,2548009),(1004,3449143),(1007,3547447),(1008,14942340130748496445506),(1009,32038784983802034472189980),(1010,14905446623357811671084),(1015,108205022536460922799185993),(1016,3252549),(1017,4685909891720340357152),(1018,2150187984958800258232302042628102),(1021,3252585),(1022,3318087),(1026,314470925933311835585707712529),(1027,103915996954786),(1028,2941257),(1030,15827792847988184350732),(1031,15237560095721782919194),(1032,14610298737421724516418),(1033,15385147559110341443610),(1034,15827855906080488570906),(1035,26643054691),(1036,138554573168781),(1037,1878068121400131634),(1038,1896082519909613618),(1040,12618144956902162473030),(1041,9187289257670024634420),(1043,15168282788),(1045,124258908332187),(1047,1121512865716158548),(1049,16711950489),(1051,1950091627557437476),(1052,756685010740740136),(1053,900800198816596040),(1054,954843394345042004),(1055,12618036865013211799574),(1056,1134987379439861884),(1061,3514721),(1062,1143994578694602878),(1064,1080944183911415920),(1065,963850593599782998),(1066,819735405523927094),(1067,2941225),(1069,3449191),(1070,3481959),(1072,2941239),(1073,1035908187637710950),(1074,1643872141999194156),(1075,37480722203628425615786028),(1077,1720444884026638387),(1079,684627416702812184),(1080,1860069665540857938),(1083,127008760193063),(1084,3481969),(1085,1008886589873487968),(1088,1860053722890649650),(1089,1040435979809554582),(1090,309519165997544756919897989124),(1091,8892371098750474723463),(1092,51177427936563469212387987540404125700),(1093,51177427936563469212387987541813526534),(1094,1085491219550249096),(1095,136354073264332),(1096,7268841412844082880644),(1098,1878069768117198868),(1099,1116993323170717828),(1104,1148555359906676919),(1105,1040455772025577641),(1111,8855121781692070961176),(1114,136901278269492),(1126,548888),(1131,1121518367436087446),(1132,115759333124481663594061846),(1139,314473646385412919117069566022),(1144,5030592243528567645568295047970964),(1158,9298240001316339613832),(1160,123709488177287),(1162,846773498512949401),(1164,562996686692442132),(1165,815235655193903188),(1166,9408663734191759048854),(1167,120960709206217),(1169,117111478493331),(1171,1085485721992159433),(1173,1130524467044843668),(1175,8486475169636828758163),(1177,3579051200253008257049),(1178,7859069664260307075112),(1179,138553499295951),(1181,99517144965267),(1183,1117003217700716560),(1185,9150490364358582894632),(1187,38386973832974677473402909),(1190,983027757818548728225922727940),(1203,7748497017140850126479068299509812),(1208,1116976830362042500),(1214,1491011),(1215,38386863152510234679238678),(1222,15385147554160458506269),(1228,130857387352233),(1229,14942159953224739758086),(1230,279807093712985176152765308945),(1232,262468981064678267941168398340),(1234,99136086640987943144554504),(1236,886458763938104537795170590758),(1237,6051095073207008010260),(1239,3136252754899148898312),(1241,136349240836228),(1242,9187518998432269648040),(1243,3579051193653321211912),(1245,9187437914944527605896),(1251,314473646385417427664969064521),(1260,7969714099905612619911),(1268,34155733401243940500439048),(1275,562996686692458521),(1281,1035941177416278159),(1287,2150098843603716468584700197396484),(1289,10330568516986596392967),(1291,103367843486942513972305945),(1293,10330424396850718212115),(1300,12618036868861838114889),(1301,12618036870511105556559),(1302,139654687866976),(1303,154487894032416),(1304,29319919496375722414645270),(1305,104465887043734),(1306,1720444885033271358),(1307,1540282755446382614),(1308,14021056788619290386500),(1309,1720444882952806462),(1310,28412966809682178847457288),(1311,11363577188362450542617),(1312,3383639),(1313,98967322140813),(1314,31133308234815862091358230),(1315,3383607),(1316,2547993),(1317,3416445),(1318,3121505),(1319,4612235516962065334352),(1320,4612235516962065334304),(1321,3456788386828252150479121184780894575161032708),(1322,131401304367238),(1323,130857387319462),(1324,10330568524683647590420),(1325,14093884498193834369086),(1326,886458763716739078921877053478),(1327,1265563178176757782),(1328,13023973324872827199510),(1329,999917329072070839),(1330,1540282755446104086),(1331,186922815889428),(1332,140202162692249),(1333,1121527164602957950),(1334,3383679),(1335,3137917),(1336,954847243776589908),(1337,12282306695),(1338,7969952822025367494789),(1339,3121521),(1340,37783433377478385121165392),(1341,11363464594523139842073),(1342,119859049816219),(1343,138555176222816),(1344,16711123040),(1345,1013428673683046536),(1346,12819202210),(1347,118757524684936),(1348,977380080823631924),(1349,1121515614495211592),(1350,119307279958088),(1351,119302649348120),(1352,119307280056392),(1353,119303454654488),(1354,116011228913814),(1355,16644317280),(1356,2531613),(1357,16711139452),(1358,13614165527149926465544),(1359,1148502577643700366),(1360,3579091736499086557206),(1361,3137889),(1362,1724931989905735712),(1363,3449141),(1364,16980574334),(1365,1032316),(1366,13245226163519336554518),(1367,140200014823574),(1368,140200014921878),(1369,3416405),(1370,2892117),(1371,3579091736498885148704),(1372,1040455773166575782),(1373,8523368657784919367830),(1374,3449173),(1375,210474592166844174227206209548),(1376,115465033918161135642271766),(1377,16711868617),(1378,140203706245310),(1379,235303877951548),(1380,8191327264457543041159),(1381,1855536379099062297),(1382,102266461036706),(1383,977380085454143540),(1384,11363577185613537116185),(1385,7379386762146062336052),(1386,14130714927699797540944),(1387,3023207),(1388,1116976830227316788),(1389,108202919607636519910301769),(1390,8855126288044705611828),(1391,1855536379099480096),(1392,262470492037476332793191841836),(1393,117110606307475),(1394,136903425654868),(1395,1531270608053510173),(1396,104465886789779),(1397,7379269648765816537155),(1398,3416373),(1399,1265544484197122068),(1400,1535760461839351828),(1401,119310501748822),(1402,119307279974472),(1403,29319661241973535297241117),(1404,972895731106521223),(1405,100617059377302),(1406,3579051200253008281620),(1407,3514709),(1408,11342733448),(1409,1013428677844189334),(1410,3383655),(1411,572010485097414688),(1412,8191327264456335212694),(1413,9335052421375286984858),(1414,7010483406423381401742),(1415,84122707067016),(1416,1008923426667438233),(1417,1265540635704983572),(1418,115465033918152339079282710),(1419,84122774044758),(1420,569517707998579924663146971289),(1421,9371909852130196578344),(1422,3121461),(1423,4612235486722340921369),(1424,169882936098876),(1425,136903559970902),(1426,972895731307806868),(1427,972894631594893460),(1428,29319919505397767626555414),(1429,7969898751338826875025),(1430,16711868569),(1431,9224227824150620029075),(1432,15168315597),(1433,8855455092055700259016),(1434,1139529467276443853),(1435,103365838430368),(1436,136903425769556),(1437,1135031363059392648),(1438,9371954918370892693659),(1439,628941247698974383220416757902),(1440,124259109773476),(1441,1017933926738911410),(1442,16711852233),(1443,1387154318989631508),(1444,999903580948381729),(1445,2271904730338006202848682145497134),(1446,15839543333),(1447,3449175),(1448,14093884496543895789647),(1449,3449161),(1450,2892105),(1451,31435650338658765257310216),(1452,257520848090832965900962103304),(1453,3137847),(1454,1724912745834758182),(1455,3121495),(1456,562996686692458516),(1457,2150190453584585897409895756611588),(1458,99139259480959275338375193),(1459,15167496261),(1460,262470492258846274375257702404),(1461,1135039062660972740),(1462,9298240007366002417800),(1463,226505905651792),(1464,102266460979345),(1465,9187487472685860585624),(1466,67103426624812603088748686),(1467,7748766888976957276835357435682910),(1468,1585320401456832537),(1469,136899399122968),(1470,1148548761762906291),(1471,229256563998780),(1472,194072191909948),(1473,4612235510913610252320),(1474,67103426624814250410000526),(1475,1860016886029533206),(1476,9298240001319292731525),(1477,1387141674270367780),(1478,100617461989524),(1479,10330568524683177787400),(1480,12618144956902162448454),(1481,15168209005),(1482,124256693624996),(1483,2793801),(1484,12581147876616525365316),(1485,792726454156796037),(1486,1481701871268839432),(1487,139103389196484),(1488,76473745587105729365844137),(1489,1396149973036736550),(1490,12148162733),(1491,1148542164491976882),(1492,824258248483979412),(1493,1148557008368713906),(1494,1126024165750956215),(1495,1126024165952250003),(1496,10330559500991047294984),(1497,210562987049040),(1498,12282380438),(1499,1711471774397743231),(1500,3514711),(1501,28412966863738020437475350),(1502,32039854985043498058162180),(1503,7010587001310781128854),(1504,4612172460518827065376),(1505,187473242865696),(1506,4612235516961259929620),(1507,1540282755446382662),(1508,1585329197751541792),(1509,1531271707766464537),(1510,4612235510914549776416),(1511,188572754493472),(1512,1148555905367113890),(1513,4612235505416387600413),(1514,3121433),(1515,3514697),(1516,16711753881),(1517,4868332964281059952614886513688712),(1518,1071983720075149383),(1519,12987016787982039646225),(1520,98966247743509),(1521,193528073035808),(1522,1337586683192967176),(1523,8338666980383270805524),(1524,186925231808532),(1525,14021056788617746677780),(1526,1391681010038964244),(1527,14647012062339038109700),(1528,25692625474663923759349768),(1529,13154230309),(1530,4685909891720541683732),(1531,208915598770259),(1532,3579091706258489769992),(1533,208919893876858),(1534,10330361346455935041553),(1535,103366375415981),(1536,277331515939624790701357154348),(1537,103365905481791),(1538,819738700769837077),(1539,103366375415972),(1540,2810165),(1541,15975348768584749072392),(1542,279796513545776008663348224020),(1543,10810300992229699100713),(1544,972865490711134229),(1545,945843015431082545411668156465),(1546,99136086609449551411879944),(1547,99136086609449551411879961),(1548,819708462119526425),(1549,562996686222671901),(1550,810701262730567705),(1551,106392113462913991918911513),(1552,999887088206897294),(1553,139654687866992),(1554,12101681162682389569606),(1555,123314603042287727034376258),(1556,999917878962200726),(1557,69823731201487537983512728),(1558,99135754459968184181399577),(1559,1337586683192983560),(1560,89464679944432381115809817),(1561,2535556245424471096730552237522982),(1562,13023910283276955811888),(1563,34156139369260888378179616),(1564,1143983581094486041),(1565,16711950537),(1566,2531609),(1567,900766659550322709),(1568,103366375415941),(1569,26297162157928486757777430),(1570,11363577184513824161817),(1571,1080925488924532757),(1572,3481929),(1573,2695449),(1574,1481731012152557588),(1575,900799097895395409),(1576,1139548159443697837),(1577,154487893917728),(1578,3579028655863706583048),(1579,139103388934308),(1580,226505905651744),(1581,18740379517029239962648584),(1582,2793753),(1583,100617260753065),(1584,138555176222832),(1585,103366375375008),(1586,136901412503606),(1587,13208364209916567248966),(1588,124259109470341),(1589,3136315805293932101652),(1590,1540278906014556182),(1591,154487088627732),(1592,16711868629),(1593,124825649627337670324174870),(1594,1531271707766267929),(1595,99136086640974748803276808),(1596,4686035991410395021332),(1597,7674638264415596716168),(1598,14093884496544566927454),(1599,314474553079809160784370073648),(1600,3137895),(1601,15503769766),(1602,631419243840446821342454792354),(1603,12581147876616525348872),(1604,8302007728900404797638),(1605,1013430327178879174),(1606,1117010917370028164),(1607,10330856742414945779720),(1608,208922309795900),(1609,423386199433068564),(1610,972869339471618183),(1611,38388006841633956014825497),(1612,314470925933311842184455307286),(1613,109413689344135),(1614,9150431837907345137798),(1615,10330320812410021150725),(1616,12617996332616565071891),(1617,124825428261900238379884582),(1618,130857387352239),(1619,972865490711134341),(1620,172884213875445638383925584918761343156265),(1621,7342691439533838475398),(1622,3800421139085892173844),(1623,7969808689242353901701),(1624,968391031363379333),(1625,140200014921894),(1626,1013431976379195542),(1627,124257968619629),(1628,8855473099851636269140),(1629,1035945576267300947),(1630,186926976639058),(1631,127008760733831),(1632,7969952822025031950489),(1633,38388006967749042185568304),(1634,124255820914821),(1635,7674696811210752532616),(1636,124807187701924),(1638,99136086640974748669059080),(1639,124806717800596),(1640,130303671771268),(1641,1017921279804940452),(1642,99135754491495030840434705),(1643,1040432131183132807),(1644,9372026932528314458153),(1645,108202919607636519171989542),(1646,8191210148874247389329),(1647,7674638256168252801159),(1648,131403921899695),(1649,100617462079638),(1650,8523368653936024158343),(1651,1040455772025577607),(1652,1148555358832672879),(1653,1017928977191755954),(1654,999899734335553686),(1655,140200014946454),(1656,9298239956233342033961),(1657,954871433099649170),(1658,6494006103054195196039),(1659,4686035992510107975700),(1660,38388006850642804537008153),(1661,116558434312327),(1662,104465887043719),(1663,824251651548455047),(1664,132506319429833),(1665,139100905914530),(1666,138551150149807),(1667,15973802182),(1668,7969952822021810364549),(1669,12282282134),(1670,4686035992510107918365),(1671,1720444885033402430),(1672,136351925542928),(1673,140200014946457),(1674,767611684168205080125381959686),(1675,1396149973036507155),(1676,14429905074),(1677,14429905077),(1678,136353871732790),(1679,1585336894333083680),(1680,12818825270),(1681,9408956492909435797708),(1682,8191210140627239051399),(1683,614085361879020634692341866628),(1684,108313439215748),(1685,108202698242201285109932073),(1686,65289669037080275546341511),(1687,136354408882380),(1688,7859209291242790887558),(1689,11437229051169969717255),(1690,7674750854956036792455),(1691,1585329197751574560),(1692,10330505466592283009046),(1693,999919528229519510),(1694,983009018435182895615164186628),(1695,17614096554156082120650568836170743836),(1696,4649056922774018572332),(1697,25502392427),(1698,208915598377019),(1699,208915598368797),(1700,136353871487108),(1701,1720444884831576111),(1702,103670075013913113367658534),(1703,1720444882952527919),(1704,104466222415921),(1705,103366375415956),(1706,999917329072070806),(1707,1396146124343336982),(1708,115457101809203891151839319),(1709,13208337187768711176199),(1710,10330559509787811454981),(1711,103915996545052),(1712,139100503318676),(1713,139100503318692),(1714,210015244607582),(1715,1720444882952609847),(1716,130857387614409),(1717,990910129817288852),(1718,99135754491495030974652441),(1719,108312969494662),(1720,10330505466592283009044),(1721,10920940888539839766533),(1722,76170185763930494244798588),(1723,10367538570177045381128),(1724,10367538570177045364744),(1725,1720444884026376251),(1726,76170591758970140204089492),(1727,8892262985418631422092),(1728,65894390187793823386845316),(1729,1589788262325731336),(1730,1085494518957400239),(1731,31435650401713008532815880),(1732,208919893893245),(1733,1148548762098712766),(1734,74961592143371466979074180),(1735,7969961829224622252167),(1736,999917329072046230),(1737,10921224649951181832200),(1738,186923084324932),(1739,9150557956290641444996),(1740,10367538587771379154952),(1741,89464348038150891455676424),(1742,6896229739834029990283358484086788),(1743,7261652348774667755357265938145318),(1744,999917878961037335),(1745,8523368657784785150088),(1746,1117025213370474697),(1747,1396163716931960851),(1748,10367538566328553340936),(1749,4686035998008270094368),(1750,122408425186410819356295234),(1751,119688342092277903713206338),(1752,1121517267924459668),(1753,140202162446514),(1754,257506036793998641153001570312),(1755,132503634845858),(1756,12617949347),(1757,14462706768234515324934),(1758,1265564827913945120),(1759,29319919473846178935898120),(1760,15385147574503101579341),(1761,1661881595122548768),(1762,279807093712985205292776423456),(1763,1540353673946349590),(1764,972895731106570441),(1765,8523413684433464918150),(1766,194069507112980),(1767,972891882211819653),(1768,7969952822025031950483),(1769,208919893876844),(1770,3579091735399373209620),(1771,1860056473280561214),(1772,69823657410009289765077124),(1773,4686022494356415168544),(1774,1720444885033402462),(1775,7674638264415596716172),(1776,1144046262788169902),(1777,1531270608053313561),(1778,999917878962176071),(1779,11437445226701466550279),(1780,3456759802610970293228846808983953707041439748),(1781,38387453493361538668937248),(1782,7674638256168252850309),(1783,999917328870719671),(1784,1148538315999994054),(1785,1148554810150936802),(1786,1076486768202145926),(1787,981902380739747991),(1788,1585329197751713865),(1789,38388006967749042185756752),(1790,7969898762884168753285),(1791,9335065929974743072916),(1792,9335065929974743187652),(1793,119859452272786),(1794,1035941177416278153),(1795,1540298698834763798),(1796,3579091736498884837398),(1797,8191327264458147291289),(1798,4686035996356855111709),(1799,37782510954692559136620573),(1800,131404995559591),(1801,7969808679346279424133),(1802,81304430810679363213336642),(1803,7969961814377993674887),(1804,111225344855152483302244369),(1805,15089778950056423038980),(1806,63778253305456582278062212),(1807,124255820685381),(1808,69521204589670402100478086),(1809,732948758678933967724783665156),(1810,65288193085858804795580456),(1811,972865490711019655),(1812,118757524643975),(1813,13208377720165357969481),(1814,14093884491596093440062),(1815,34156213156237183216386080),(1816,972865490711117959),(1817,4538335942979289874454),(1818,37782510954693659118010390),(1819,107764287611028),(1820,905332389907071057),(1821,1878047779361038365),(1822,855787294904549521),(1823,103366241132692),(1824,132506319233197),(1825,6494042131851214127185),(1826,1121527164602957921),(1827,15839584420),(1828,99135754491495030840434713),(1829,15839584452),(1830,15503753325),(1831,15503040581),(1832,15503507527),(1833,117110136520837),(1834,972895731307823254),(1835,127006882062471),(1836,12618036868861838041110),(1837,8486358058453056209064),(1838,136905171460193),(1839,14093884491595489370191),(1840,465523892125557326400555437718122614956036),(1841,2109625644049759195788039638269977),(1842,7969961813278951940243),(1843,855787295776981137),(1844,99136086640974748669124625),(1845,15200585535083281694728),(1846,436899197472735254),(1847,37783101264009320020279328),(1848,12617964804669589348377),(1849,137454457340082),(1850,1387141674270367764),(1851,990910679573217413),(1852,124258304163973),(1853,229253879316548),(1854,1585320400517308441),(1855,887312492832915590),(1856,10330415389651731947542),(1857,1531270607113789465),(1858,1017932827092877461),(1859,136349710737540),(1860,1013427024415588488),(1861,14315015698960621871108),(1862,103366241099924),(1863,11363577188362316300317),(1864,1017921280006226052),(1865,108207346853236357722587203),(1866,118757524684948),(1867,76775645023140106882039943),(1868,1787953244006555652),(1869,972895731106570390),(1870,1013428675696337044),(1871,314474553079782138635239276582),(1872,959366237439295621),(1873,9335178526013210984613),(1874,1855516035382657044),(1875,136901278285876),(1876,972894631594926228),(1877,13208945174268498165830),(1878,999917328870719623),(1879,8302007727800557535380),(1880,999917878962176135),(1881,1121518367436087431),(1882,8338883196601329025156),(1883,9335070431374474510468),(1884,8744680027829260558468),(1885,127006881923183),(1886,2109586025132282222282367259844616),(1887,67405584369311056089612424),(1888,12987016787982039588881),(1889,12550840489),(1890,11363757329598631878676),(1891,986407079945396372),(1892,761196308224704647),(1893,1116971878934913053),(1894,972894630990479507),(1895,15503753380),(1896,616563660990074482535658275016),(1897,120411020517526),(1898,1932061834005872648),(1899,1135039063399170237),(1900,15839420612),(1901,950367285595668612),(1902,1040432130579267720),(1903,1148555359436914863),(1904,7969898751338826875015),(1905,103374594981762691779313686),(1906,1040432131183288470),(1907,132507192017092),(1908,959366238378950809),(1910,1144046262788145329),(1911,103366643851433),(1912,2576128490155799620174094440783916),(1913,1062973768954380456),(1914,127006882062505),(1915,4686036005155297280032),(1916,15089819494550180372486),(1917,959366236768223379),(1918,1013429776953188487),(1919,15237433991081979469849),(1920,6936800023366071427220),(1921,7600914342913118437519),(1922,1711436586065240093),(1923,1711437685778194461),(1924,571993285661066193087746924678),(1925,5030592243528567605032049909596305),(1926,1017926228882333860),(1927,119311306506264),(1928,131957436235919),(1929,12027736547755672788998),(1930,10330307299411780313096),(1931,10330361346455935025169),(1932,65289927183388373549236359),(1933,34155991763769906499420168),(1934,116010624778388),(1935,1076477972109123718),(1936,139103388999853),(1937,118211795820692),(1938,8523413693230765883526),(1939,96768366002309),(1940,1067469673342738564),(1941,15237506058024618049574),(1942,8338666993577611968597),(1943,7674633757517434462344),(1944,14093884498193632993367),(1945,990909030104375444),(1946,69823362217059870284521639),(1947,8744729581171271827592),(1948,9372026980360896495785),(1949,15839584325),(1950,237502901207100),(1951,1080973868241920017),(1952,462804790492092637801577076499600344514566),(1953,13577312602188096593959),(1954,1139534415213011140),(1955,61147003104704681136571173945312116802),(1956,314473646385412920766806753312),(1957,999917878961823879),(1958,999917878961578119),(1959,1040455223477985427),(1960,1720444884026613847),(1961,252563344724350999821138575364),(1962,2576128491667288936085707345477676),(1963,1022438075987951764),(1964,1121515609998917656),(1965,252559716987521837668862312452),(1966,262463237744553761983627837444),(1967,1071983717189468310),(1968,1085498366040055973),(1969,111225344864159682557190192),(1970,29319808824936074953621524),(1971,28412966877248818111520788),(1972,262470492037476332790507159556),(1973,1022632168259496368033604354070),(1974,1072180899670766655730818007062),(1975,116551789518869),(1976,14161494171),(1977,968389931113570457),(1978,8191327264458348617881),(1979,129755526832261),(1980,1040455773166313607),(1981,119687567288493311217205314),(1982,99517748945029),(1983,77078245444448234050519202),(1984,130305819279501),(1985,2150158272886700121074969509773318),(1986,8117526774614708363397),(1987,1071983720074371111),(1988,11437373172956055117849),(1989,7969952809929397239961),(1990,130857387704455),(1991,32040297801484556246286402),(1992,1040453574143393927),(1993,38388006895679902000422967),(1994,972865490711109768),(1995,11437445230550093045801),(1996,10330559516384411435016),(1997,1531353626684596244),(1998,20771479616327491572077834781940203566),(1999,108202919607636519171989555),(2000,8486358058452854882472),(2001,1013427024415490181),(2002,99135754595085519656919108),(2003,15237433991081509568537),(2004,17613609726801645310645872814238875652),(2005,89464347790445215167488017),(2006,12617996332616565317651),(2007,7969952794534355320979),(2008,819750800968704151),(2009,9187491977934352736390),(2010,9335065929974877429893),(2011,515044717905919157466534314116),(2012,968361891083747464),(2013,1472713363241877508),(2014,968378385771577497),(2015,89464347903039054343864345),(2016,1035941177416278183),(2017,18777597050402363529304283675741339692),(2018,15089828501747556081668),(2019,517249969098023311461261407400700556984364),(2020,119688342123810798424244268),(2021,14093884498193834369118),(2022,172884213875453066930966378410120191664183),(2023,13577312605488242360365),(2024,12101532538946816909380),(2025,1013431976379195575),(2026,15385147574503235821645),(2027,13208422760010325221414),(2028,945894393560867997995703713830),(2029,1022569908321486752808014635049),(2030,62871559003799853940744334),(2031,111225344837124888371527727),(2032,119989097627488584571437060),(2033,13208337187768711503919),(2034,7933005268139679883414),(2035,972888031773270166),(2036,999917328065257622),(2037,8191322758105713942663),(2038,119989023840511190087385094),(2039,115465033918169381509677135),(2040,738659065009971220),(2041,10330361342607443001351),(2042,846840451219166216171825692679),(2043,111230030337156604477898832),(2044,1000345016090395721732169203716),(2045,15089819494548301324294),(2046,8276168942867201469388755357417534),(2047,83568588398613),(2048,3456788386828252150479121295447848218536230916),(2049,1139534963693428900),(2050,3763581683684949934084),(2051,7305658333200229924999),(2052,1720444882952626235),(2053,140203907670214),(2054,262473212563341868572330221634),(2055,9335119953376042066052),(2056,14610330271413866733609),(2057,1148518522240155798),(2058,77078245372382394145046678),(2059,7261508720222952866145271730716692),(2060,11363433064927097757716),(2061,140203907670182),(2062,99135754523020228232028167),(2063,108202919607636518030991401),(2064,12282405017),(2065,89464348038147043567673380),(2066,1035947774888738918),(2067,10804756496),(2068,10805313564),(2069,1008889885857849365),(2070,1143997876692230165),(2071,41408845637606343165788180),(2072,132506319167657),(2073,1143983580289343509),(2074,96768634462344),(2075,6936768498168814051464),(2076,14020912673427993042980),(2077,7379458821942680289296),(2078,12617964804669790674951),(2079,12148039828),(2080,788222854529351815),(2081,72544367756494956485935254),(2082,8855247886883912065045),(2083,103366375415977),(2084,127006747828393),(2085,680095226618617876),(2086,8744680039376146169992),(2087,9150598469993240928328),(2088,824256596799832087),(2089,1040432130579153043),(2090,111225344837137533896097839),(2091,111225861386506744799559727),(2092,1062190940680720776838831611925),(2093,100617461981308),(2094,8191210140627239084179),(2095,619027450555899340452879679642),(2096,99517145038984),(2097,14093884496544566591535),(2098,1040424433662099591),(2099,12282257558),(2100,824251651481321574),(2101,1315084628981489668),(2102,4685909891720541290516),(2103,136351724003460),(2104,76775645023140105271230630),(2105,136349643087893),(2106,623994324093648022934819766405),(2107,34156213156237181068771345),(2108,812122821762973230237036380165),(2109,32947139568993738032529436),(2110,314474552821496187610827489302),(2111,67707852749234105440469129),(2112,1085494518957334694),(2113,1117016417613070540),(2115,5132063702693487192037963665678358),(2116,9150346253019401756804),(2117,1148554259388285132),(2118,1148540513009492114),(2119,1139547051676917847),(2120,9150269659386183589910),(2121,1116984526607818884),(2122,170979897286676),(2123,74959636536263985746575506)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xed625484031cd5 0xcb430d830b19e5 0x194c1bc83351992 0xf0e28b8bc50dfe) (w 0x332e0b8806120c1 0x1b7c679c72f1449 0x147c57f889d0786 0x3bae10384ff20e6)) (q (w 0x241c83981c51995 0x4444758eeb13f6 0x24f44c8897d09fe 0x2041354111802e) (w 0x24ec84b811f1366 0x4b409b88eb03a2 0x26447618acd0222 0x4461038017127a))) (q (q (w 0x4242665c7391445 0x332c4fd9087211e 0x315c13f4eeb9446 0x421e24883fea10b) (w 0x2b346648c571229 0x4dc47583951d86 0x81c0888a231dd6 0x44600b893d1322)) (q (w 0xe647778cc92109 0x3bae133826b056a 0x4102842c2070132 0xec1ec827f1286) (w 0xcb430c8c570616 0x91477783351992 0x2152777c207127a 0x52454150418286)))) (q (q (q (w 0x20442050918102 0x124c3355097811a 0x124c39e866aa133 0x333c30c86170542) (w 0x405a84dc2071d1a 0x99c4c48215080e 0x207c0408b0520ca 0x3d408f851f10aa)) (q (w 0x2604103893b2136 0x3ca430b501789fe 0x9ac1e58cc8a13b 0x1b7c43d808117ce) (w 0x20402f8806a13f 0x4b420081ef1992 0x41f45fa8be71076 0x17e36f909f1f26))) (q (q (w 0x419413387ef1415 0x1cac4e7884d0102 0x147c40f8b051fe2 0x46408f883300be) (w 0x405c27f909b01ea 0x17e10380170222 0x2c1431386091675 0x2824203851f103e)) (q (w 0x3d408f884120ca 0x425c13382152136 0x17c4e682071276 0x4445ec811109fe) (w 0x1fbe55a87aa80bf 0x3bae1038b011dd5 0x23404083df1d6d 0x145c103893b1dd6))))) (q (q (q (q (w 0x2647754eb780be 0x193202fc05f1d6e 0x261c4c789890cde 0x415a75bc9931302) (w 0xec7944eeb9a96 0x1632794c6190c2e 0x14f428b86db0e7e 0x9fa7f8c05f0222)) (q (w 0xcbc19a830903fe 0x132c2068b28a02f 0x1cac50550578b86 0x426e2288b3aa0cb) (w 0x1b6c1038e37199e 0x3e7632a8f9c9c6f 0xf0a84fc097118d 0x23bc57f86df113a))) (q (q (w 0x81c476872b0a3e 0x5c21e1ce3701ea 0x25c45f88ff0386 0x24b409b906100c2) (w 0x428607a84ff130e 0x171442281c90bf1 0x25c4ca8ab3116e 0x245c830872b0a3e)) (q (w 0x38dc85080f509fe 0x72484f48b79876 0x17144a08e0920c2 0x245e09b84ff20fa) (w 0x25c0b881c91191 0x1cac4a2906100c2 0x428445b8137122e 0x30ec71b80f50786)))) (q (q (q (w 0x3fc402f801709fe 0x17e08887350222 0x20cc4b78f931d4d 0x25e400b896311a6) (w 0x44602f897712d2 0x2dcc02f873f12ed 0x14f428b811102ca 0x25da088c05f12ee)) (q (w 0xf0e088805f17b2 0x17c0888c3b12ed 0x25bc83e8ea68223 0xf0c46981370222) (w 0x17c4b1897712f2 0x1cd44bb4017802e 0x1c4a00bc05f002e 0x18d4503405f8562))) (q (q (w 0xf0e01085208223 0x2daa45bcd9902ed 0x3cd4318491787fe 0x19841f7861c9b33) (w 0x3a9e2f6908a9c6f 0x3cd67468cc91e51 0xd027f8c1c318d5 0x20c43ef885d1f3e)) (q (w 0x5d27cfc83f106a 0x12c4217507d80ca 0xb72845c45b08be 0x42547c4509f8462) (w 0x428e02d8840a143 0x429636f8bd3120d 0x1c8a5becf1116f9 0x1872853c1bd1e22)))))) (q (q (q (q (q (w 0x6f2854c20907ea 0x2e541324b7d96fa 0x41d485442658406 0x241a5cac20907ea) (w 0x8c479250759836 0x42b660d890aa157 0x42be36f8bd31209 0x375a858c3b9177d)) (q (w 0x44c4834dd7873a 0x41060a49040a167 0x42d60a481431099 0x295a5afcb5f146d) (w 0x8c477283510e3e 0x42de64d83da8e3f 0x1b7c5e9cbd311fd 0x2345b650b993fe))) (q (q (w 0x186430b83d90926 0x42ee67f86d5061e 0x99c85ec2b50485 0x30940c250bf84d6) (w 0x32b441880f51892 0x309620384ff107e 0x2102860c2150685 0x2292861c15502b6)) (q (w 0x42945124e7b9cf6 0x429600b89fb0e5e 0x429439f872b2171 0x2436306890ca14b) (w 0x39aa852d0a5002d 0x42e6337840718e6 0x42a2862c0911729 0x2a0451150c78ca6)))) (q (q (q (w 0xde460150a5a14a 0x22ac37f8a352193 0x7044168bb91496 0x1d0c7048a3705e6) (w 0x13fc38586df0b8a 0x281a865ca230be2 0x241a866ccad1dea 0x434651190cf870a)) (q (w 0x272c86890c70e05 0x22742a48401219a 0x207c57f906f1482 0x52c475810d0a3e) (w 0x431e0968a2309fe 0x2314866c2f104d5 0x63c57b81c70072 0x744743808d120e))) (q (q (w 0x145c21884d50b16 0x434e2f880170a7a 0xfd45b6817b1e6d 0x272c04c90a9172a) (w 0x287447590d31d0e 0x4b48658a250e5a 0xabc6a04b95a14a 0x1f7c7c483431e6f)) (q (w 0x147c5b088290706 0x264417e8b95021a 0x432c51184ff218e 0x2e5600b90a5025a) (w 0x3d4854d0d116c1 0x17c447581d111e2 0x2e5451185170a7a 0x42a25cac017214a))))) (q (q (q (q (w 0x5c5ca8a23021a 0x196e432865a972b 0x2196104890d217d 0x1d64514490d811a) (w 0x2e6428d475989aa 0x170c2df85431f06 0x42bc5104b9989fe 0x42a600b873d0e56)) (q (w 0x23bc2e28be11925 0x1bea857c12d0296 0x42fe36f8f310d36 0x3092857c315215d) (w 0x2f6483289cf09aa 0x419c477909f03a2 0x431e395853d0b8a 0x40ee0c287572075))) (q (q (w 0x427c36f8c7d11c5 0x22ac81d88cf11de 0x2ee40e084d509b6 0x28dc7048aa101ea) (w 0x13fc29e90c71926 0x23413550c78e56 0xc3c1e7884d0532 0x42c41a681d105ca)) (q (w 0x348483388ef14e6 0x432e19b872b0b8a 0xb941e782992175 0x7448338bbf069a) (w 0x2f125dfc73d075e 0x13fc36f8f310d36 0x2efe5df8b94a177 0x147c08081151b39)))) (q (q (q (w 0x22940248ab31faa 0x238c63e89c711ce 0x233c477909f0dbe 0x42bc86390cb177e) (w 0x5c27f853d2152 0x42944668b950e56 0xbf460d8904977f 0x24344264fd5931e)) (q (w 0x24362e281490286 0x292c45590bf139d 0x2ee40e084d50eae 0x382455080f5105a) (w 0x13fc4868c93146e 0x1e7c3e0490d825a 0x20b426d828d0396 0x382455083a1073e))) (q (q (w 0x306c146c97f146e 0x235447782fd0b8a 0x3f5427f812d121a 0x2e54395873d177e) (w 0xc8a486c017214a 0x40340f888810df2 0x1aa432986550c2e 0x1d7c52088790a92)) (q (w 0x147c414881f104a 0x3974306866d2066 0x13fc26a8c2520ca 0x4ec5cc46f9802e) (w 0x273c26a86f90272 0x26540e882fd05d2 0x1cac00b85c50b7e 0x135426d903a8df3))))))) (q (q (q (q (q (q (w 0x382455080f50382 0x3cc25ccc4ff1926 0x309672e8a6d0cda 0x3e4c3d58eb71086) (w 0x367275bc5f10862 0x293c42286551566 0x40ec79f8d9d8bea 0x403617480f5022a)) (q (w 0x29b442290bb0be9 0x13fc28f881f1566 0x23dc09d900ca077 0x44c08084ff03a2) (w 0x2e6436f8eb72076 0x3ade72786a89733 0x2acc43c866d0a36 0x419442288491cba))) (q (q (w 0x273c26a87590bea 0x1be45cc81d105d2 0x1cf4395801709fe 0xa3237cd0a5172a) (w 0xbf460d85c509fe 0x3bdc3378f12851b 0x13fc26d81cb0fe6 0x1ffc3cc8d9d0b8a)) (q (w 0xa3409d8ef90e92 0x40ec60d8101022a 0xbf47c986df0b8a 0x243437c88d511de) (w 0x5c27f8bbf1faa 0x2e5439e872b214a 0x2194420428d919a 0x52c0a48143212e)))) (q (q (q (w 0xa344768b950e7a 0x28a435f84ae8df3 0x1714257c9c7080e 0x2f644e648658cde) (w 0x427c5048865121b 0x287c4a0872b0a7a 0x210c3d54b998e7a 0x146a6ceca41177f)) (q (w 0x17d44228ab307ae 0x151481e81390806 0x13544328d9d146e 0xbf42e288cd09fe) (w 0x27342c48fe687af 0x1be45cc899307ae 0xa345558a1f11da 0x1cf4852801709fe))) (q (q (w 0x3c1c482428d972a 0x2bfc44e8a2107af 0x1be627f810d0a3e 0x17fa5ccc5c52075) (w 0x1872789c1c909b6 0x7c436d826b20fe 0x1bfc32986c30646 0x34841e783790e06)) (q (w 0x432451f4d21866e 0x75469089951f12 0x2e6478988c905e2 0x1d7c422889d0df2) (w 0x20a45598aff0fbe 0x13fc29e85170a3e 0x1be608681650be2 0x2ee442e88ab16ed))))) (q (q (q (q (w 0x7145e14d219062 0x3f564848bc395ce 0x1be427f8aab0b8a 0x2e54395873d051a) (w 0xd4a146c017214a 0x2ad42fa43bd877a 0x71c57b46f98a3e 0xbc4462890709b6)) (q (w 0x3f9e0ad90aa972b 0x40360f481eb04c5 0x8c4451844f04d1 0x185c0f88322a077) (w 0x3aee2008ebaa0ff 0x28dc4168e3b120d 0x269271dc4ff025a 0x23c403080f5189a))) (q (q (w 0x145c0e88e3b150e 0x31362f884ff0a7a 0x245284bc7390519 0x1864383866704be) (w 0x313454383e10c2a 0x1cdc50e893d1c76 0x28744328a070c1a 0x27ec2c585c50e6e)) (q (w 0x23ac27f8517212e 0x5c146853d1396 0x313614686f71556 0x40da71dcab30a3d) (w 0x23141788f2f1a06 0x17e42fa81c7098a 0x2b9c559884503a2 0x1ce44fd85c5120e)))) (q (q (q (w 0x24f4146801709fe 0xa3437b8aab0132 0x352626c8eb189a 0x17144fd4f2f8176) (w 0x425e37b8aab0e72 0x1ce44fd509f851a 0x241a854c28d214b 0x42be27f90ab9786)) (q (w 0x313484f90ab2151 0x18da626c01709fe 0xa24138509f8856 0x25c135428986ae) (w 0x313439a828ca153 0x12be33784ae851b 0x40026e1cdc30d51 0x1f7c164900183ee))) (q (q (w 0x7dc8028829103e 0x20a43af831f0642 0x2bfc1e142c985fa 0x93c12987d100f2) (w 0x3e5c1cf90010642 0x233471d87d70f5e 0x10aa03cc21d05fa 0x4b45bb424f80ae)) (q (w 0x29045828a6d0a8e 0x333603a8ccc8787 0x1fbe27f87ef0a3d 0x372a71dc0751829) (w 0xafc6414f1f9e3e 0x42ae08987eea00b 0x3c5a5fec1c917f9 0x2f7c3bf8f178392)))))) (q (q (q (q (q (w 0x8546414bdf8392 0x35e40ba50bb8802 0x3e0e1e88f829af3 0x222a85fc2bf06a1) (w 0x19b472250c7a032 0x432e27f8e08a193 0x30f40ba50d18b8a 0x23442c4894ea1a7)) (q (w 0x12409c82c8a1ab 0x44c57389471926 0x2eea164c90709fe 0x412a86bc13b0436) (w 0x412e48388830226 0xb264ae88cd0591 0x3d442188710311 0x42ae855890690e3))) (q (q (w 0x27ec84b8c4d0591 0x1cd437b8aab0e72 0x44c0e38dd48593 0x220c13b89071a22) (w 0x43661d7814b079e 0x43641e283972095 0x13fc164899103a2 0x27ec84b8a0711d6)) (q (w 0x612164c7350e72 0xad431a504b8106 0x1abc106866d05f2 0x100432988790c2e) (w 0x17d43f98c371092 0x183406284db038e 0x119c7db40c5858e 0x2d40de85ef0966)))) (q (q (q (w 0xcbc0718e871366 0xc241bb819d0ed6 0x344404a82eb0dda 0x14f448380c5118a) (w 0x27ec39b8a1d0e4a 0x3161e383950e72 0xf3a175c93d1509 0xbac0e88395018a)) (q (w 0x25dc3068f2109fe 0x23ac62689cb0592 0x425c37b8aab140e 0x21c43f740c58e6a) (w 0x162c0e884ff0f56 0x28744fd80c50862 0x1cdc39c8aab212e 0x1bdc29e851711d6))) (q (q (w 0x3d443fa40c58e6a 0x17d4269849f0d3e 0x185480786188593 0x29b442282c8893f) (w 0x2acc02482c99482 0x2b9c4a38c93103e 0x1a7e2e284ff0226 0x11460c484510309)) (q (w 0x1cdc50e869f120d 0x429439a80c5119a 0x1a7e37b8aab0e6a 0x1fbe50e90ab13f5) (w 0x2aac39a87370e72 0x231234fc6f70d3e 0x324c0e380f51e16 0x13fc29e85171c12))))) (q (q (q (q (w 0x20c4d947f393f6 0x614108830b10e3 0xb224a3c335065e 0x2fd428f881f1566) (w 0x1fcc09d894701ea 0xb264fd89cb09fe 0x1fce1fa82110c31 0x18343f98e870591)) (q (w 0x28ca164c9cb140e 0x241c1648991112e 0x3c8439c839505d6 0x2874503860d0fe6) (w 0x18ca164c9cb0e6e 0x74416442eb80b2 0x233437b8aab212e 0x23ac34f8977018a))) (q (q (w 0x81c79442c98e6a 0x18fc4ae860d1d1a 0x1cdc50e4e098862 0x25dc1ca82c91c12) (w 0x1cd428b8a070d3e 0x2b3413440c5818a 0x26458042c99602 0x1a2c318469f9242)) (q (w 0x1a7e34f88ce9603 0x38261fa82091d9d 0x3127dbc8450be9 0x3f62062c7351422) (w 0x42cc03c500f915a 0xbf486b8bbb0272 0x31344ae84ff043a 0x38e435740799422)))) (q (q (q (w 0x2e44163825d0802 0xd4469083cf166e 0x19bc30f814b075e 0x147a12ec3c310e6) (w 0x2e442a3840f027a 0x207c475814b1a42 0x1e427f89910786 0x1cdc50e873913f6)) (q (w 0x2c145368fd880f3 0x17d42698434827b 0x1eb440f88430a3a 0x4e44a380f5027a) (w 0x2e442a3840f025a 0x13fc10e81d11a9a 0x10d65088c4d12ba 0x17e41f081c104b9))) (q (q (w 0x3d440f88430a3a 0x10d44c88d610786 0x233427f807912ee 0x1cdc50e89cb11d6) (w 0x40da03cc73913f6 0x1cdc50e893d172a 0x42144bb873913f6 0x1e431d895d0132)) (q (w 0x1cdc5559097143a 0x1bdc475893d1396 0x390a03cc0c50e6a 0x211446285f5012a) (w 0x2b9c6ea8ab3038e 0x425c1e583cd13f6 0x25dc68181130e72 0x23ac49e89cb120e)))))))) (q (q (q (q (q (q (q (w 0x1e41ca873509fe 0x27ec31c886480f3 0x1cdc39c8aab143a 0x31439a86f709fe) (w 0xae4652407980f2 0x9768388632818b 0x241a21ac5c512fd 0x3bbc4ae451d838a)) (q (w 0x1e4857897690cb 0x1cd439c89fb212e 0x72473388c4928f 0x4dc4bf90d1073a) (w 0x358419789910612 0x10d24bfc93d01ea 0x318c1ce8991026e 0x75449e8d111cce))) (q (q (w 0x6640944435918a 0xc241bb876b065e 0x2f7c21a86ed0752 0x28ca094c1650a2e) (w 0x4a221ac3af20de 0x1e44a3886512fe 0x287484b86f71556 0x272c39c89fb0e6e)) (q (w 0x2f0c4fd41298e6a 0x241c4bb8739212e 0x1cd427f8129072a 0x41ac51f412980f2) (w 0x1fbc4bb486595a2 0x1ce439b81290e6a 0x251e1038f348fdf 0x10d24bfc1371541)))) (q (q (q (w 0x25fc4c883070ed6 0x281a21ac4d5072a 0x10d44fd476b8c72 0x1cdc39c9097143a) (w 0x1fbc09480790e6a 0x1e437b8aaa80f3 0x9fc0b58b0080f3 0x10d61f78b9e8253)) (q (w 0x21c23f7c2e318f5 0x85475d4871811e 0x1bb46c2827e92ff 0xee44414aa18d9a) (w 0x2cde0a5818c9603 0x19b43378e5d1311 0x2e7e0318176972b 0x6521dec2370779))) (q (q (w 0x19c60a4bc38b26 0x31ee582901e989b 0x2282690c6711f85 0x22861e0814b2086) (w 0x145271cc1f30639 0x26ca078c0f10b4a 0xb1484f45a580f6 0x34a2721c0c1017a)) (q (w 0x126c7c04d29806e 0x3bbe2b48f749d77 0x3ed279ac3071ef9 0x52c8204f758ac6) (w 0x26861ea89a09efb 0x3b4208bc3d1022d 0xf4c7a943d18ace 0xb0600682c09da3))))) (q (q (q (q (w 0x405a666c63f1999 0x40fc5d44f539b72 0x1fd61e987f49f03 0x3e7205fc00d017d) (w 0x19146904f9d8c86 0x390e15e8e429a43 0x297206cc6df01b1 0x14147b24a5d8442)) (q (w 0x271e31c89c69ecb 0x34527dac33720a1 0x18e425740018002 0xed626483b4895f) (w 0x263268ac3d31ff9 0x11c405f498d870a 0x3c060e88f00817f 0x34527dac70b1f69))) (q (q (w 0x190c7a04d159aca 0x2e3e03b8b8e9e83 0xee27e1c4ff1ba9 0x12c43174fd9841a) (w 0x18fc31e8a049ffb 0x40de3688352a02f 0x3b422eac5d52105 0x189a81fc6750cde)) (q (w 0x6741bb486190c2 0x2e1e5c3877aa083 0x310a821c1f70641 0x398e09b8e630d8e) (w 0x414621082391905 0x41ae0bb806108b1 0x37ce30686891be5 0x240261fcc3f11b5)))) (q (q (q (w 0x21e43ed50718226 0x238c0838900a107 0x111c24483fea10b 0x122636a834c888f) (w 0x21320cec19d0b51 0x2c1ef509f82b6 0x4a2855c011002a 0xeec1a586d5061a)) (q (w 0xb0c79c41298462 0x42ce62388e8a15f 0x141c0988a5f02e5 0x2eb4285888e94bf) (w 0x18bc13f84190dda 0xa7421a893d194a 0x18341f886151682 0x30d661a85fc975b))) (q (q (w 0x1d7c536886b0641 0x5ca435c84f1086 0xb141b950d18efe 0x17f42628459019e) (w 0x7c4017803510d6 0x2eb45a0849f0cda 0x2894306897707e2 0x1dc26a8dbe893f)) (q (w 0x272c0ea849e90d7 0x1c9403c89dd10d6 0x257484b8bdf118a 0x23ac4c88737143a) (w 0xe429d449f8e6a 0x127a5d6c3fd18d2 0x127e39a88eb0a3a 0x36fe46281c3120d)))))) (q (q (q (q (q (w 0x127e39a849f2149 0x23ca13ec07704f9 0x419c5805097838a 0x419e05d81bc9603) (w 0x35286bc60d1681 0x436605d81bd0966 0x436e33283f70c35 0x187c38f906905b9)) (q (w 0x16cc44742dd8462 0xadc13f50698b5a 0x29b43368ac0856f 0x100442186351482) (w 0x43762e28b290bfa 0x41bc1868acd1e4d 0x8c41d78d0b0696 0x264286fc735127a))) (q (q (w 0x127e24f90df0e6a 0x437e1ef83db1145 0x1662857d0af1331 0x43862e485050dca) (w 0x438e1bd83810f81 0xc7a0cac7870329 0x1b541a550e585fe 0x1004336839d0c6e)) (q (w 0x151c2a58ac11476 0x1512873ca4114da 0x1c5c51d866d17ba 0x43a62838f5a97bb) (w 0xc644bfc97f1581 0xe8487450eb942e 0x290477f83190a8e 0x3bfe09b833712fa)))) (q (q (q (w 0x4dc5208a6d21d5 0x14740b950e98b8a 0x43ae39c89fb026e 0x27ec87590e90ef5) (w 0x1bdc39a8aab0e72 0x2d144e7449f893e 0x43b63bf8bc8a1d7 0x152a85dd0bb0a95)) (q (w 0x127c47550ef8096 0x541ec449f8e6a 0xff41fb84770022 0x43ce02287f4a1e3) (w 0x43d61e983d50a89 0x241a87bc05b06a1 0x127e24f90f9820a 0x25da5cfc135173d))) (q (q (w 0x7cc0ef449f893e 0xc648778efea1f7 0x316277fca41026e 0x1cd424f50ef8b8a) (w 0x43f631f8e48893f 0xcdc4be82fd21f5 0x43fe6de8176a1f7 0x440601b8031019d)) (q (w 0x440e2e485050a8d 0x1ac435786591f91 0x1966408901109a2 0x23aa7d6c5071f59) (w 0x2e8a7e4c735093e 0x414a882c3a1042e 0x2d40675053828a 0x42260469088a20f))))) (q (q (q (q (w 0x25c608d812112e1 0x1c32699c13b1a65 0x35ec1a087150a82 0x40043a8839f0dce) (w 0x150617e8d3314da 0x6f2386c3e11999 0x3b645934ccd8c02 0x14ca76cc65f07e2)) (q (w 0x5ca884c5ad0a16 0x4dc0e2810515de 0x2cf40de4aef85fa 0x2cf605c90d9036a) (w 0x272a885c13717f9 0x110a886c8c500e6 0x1b144304b9d973a 0x18ca430cc430686))) (q (q (w 0x1b24430510fa182 0x284c8634e639cc6 0x48c19750c7820a 0x398e09b8e62a223) (w 0x101c7315113843a 0x3840935115843a 0x2c4e5898b8ea22f 0x270a23bc47707b9)) (q (w 0x405e80b89c90c76 0x6f288ac63d2229 0x714471511980ae 0x133c2ff511b9202) (w 0x34c14f802aa23b 0xb8e171827e8057 0xe8a52cc1c514b1 0xd7e7168c7d06be)))) (q (q (q (w 0xf0a685c14b1a15 0x12ba1e1cc7d0d82 0x14ca257c9c70d82 0x37124e3c3f10afe) (w 0x371632984db05a6 0x2412716c23b0695 0x87409e511f838a 0x36e66dc8912a243)) (q (w 0x612891c2771ccd 0x1ac7e2512580f6 0x327e0358c9ea24f 0x15142a380490fe9) (w 0xebc89188828feb 0x44a61688ef0a247 0x1ac412b83e117e5 0x2fce169807519aa))) (q (q (w 0x186a66ac74b0f35 0x83c30d512b8da6 0x3f8609c8fe0a25b 0x3fde32186451fed) (w 0x110c21e802107d5 0x10042a1910ea25f 0x3a0609b8e80a21f 0x44c608480f90ea5)) (q (w 0x4182270c4e11e5d 0xfc422c4f2f812e 0xf0e53683c2a267 0x2d0284fc155213d) (w 0x30b289ac1e903de 0x16f42574c2d880e 0x117c0298454a26f 0x32862838ca0a273))))))) (q (q (q (q (q (q (w 0x89620387450449 0x2c14639833d0c51 0x44ee81e874a8e8b 0x144a038c2d300e1) (w 0x174215513d85e2 0x89289fc62f0c62 0x1f12112ca41160a 0x103c51e47c58ede)) (q (w 0x1a4a51ec13500c6 0x13547fb46938976 0x2a542ad5141941a 0xe742de8716952b) (w 0x5d238bc3511612 0x1a146834b09825a 0x18ae31590469a0f 0x15828a1d0f10a65))) (q (q (w 0x2d1c28f514589fa 0x45260868172a28f 0x7148a5c3851799 0x3ea610b8fa8a29b) (w 0x12de2ee84b70c0d 0xd3a8a7c63f1ec5 0x17a42165151860e 0x326c21551538aba)) (q (w 0x18cc1a786850aaa 0x2fbc1a151558c62 0xbf407c81091f52 0x18bc02e823ca2af) (w 0x2c7438051598c62 0x1c061c28113063e 0x2bc60898af115cd 0x1bec0d286570fc5)))) (q (q (q (w 0x13fc87086ff0a3e 0x1741a941a58dbe 0x3c9c04e8268a2b7 0x457603c89ec9e4f) (w 0x35026c1c0771b05 0x84292515f870e 0x213c3c2810b02f2 0x18728b0c8451566)) (q (w 0x18e47d2516387e2 0x2bbe1c28aee9f4b 0x760bb801d02e5 0x4596111840f1cc5) (w 0x2cba8b3c1dd01a9 0xbe21c7c6ed071e 0x406a17cc27704f6 0x14ca376d00b00ba))) (q (q (w 0x38e2597d0f10b5e 0x8447504e398706 0x10c01089a09d43 0x5cc0bc85250a3e) (w 0x45a636b8558a017 0x45ae1ed83dd0ab1 0x19728b6c4d917e5 0x246a32ec7c310d2)) (q (w 0x74c74e834f192a 0x161c1838f3514e2 0x3d2c0d98c9490d3 0x54c1a78a331236) (w 0x3d640a98ba9060e 0x6ce0b2892513a2 0x2b94538c5c5095d 0x27840b28a8f13aa))))) (q (q (q (q (w 0x344c0d9886913a6 0x8ec48d41b38db6 0xc1c0a5834f1f02 0x27c0c241b38366) (w 0x220c1618f5e90d3 0x3772689c273046e 0xe7453684892192 0x23ec7838e0d1126)) (q (w 0x17140a581b312d6 0x1cd44ef41b39672 0x6ce41781b31c1b 0x6ce0d9883313a5) (w 0x1bfc417c6e11f39 0x1b8c4174f359a8e 0xd44028883c905f 0xebc543830f194e))) (q (q (w 0x2ce27a5cbb503a2 0x2a3c7ac89d314e2 0x27540b28f4b0b0e 0x52c39e89db0366) (w 0x14142e48a288367 0x2db60188b6c9453 0x99c67f808d21bd 0x31aa67fd0530462)) (q (w 0x201c7a94f4b89fe 0x7ac0f786329f03 0x4326179900ca0a7 0x3c9286fc0251eb5) (w 0x45be0f781eb001e 0x185a251c4a30b99 0x3bba2e6c1ef03d2 0x15a4284815322a6)))) (q (q (q (w 0x454e5a089209ddf 0xbf40808115027d 0x4060808fec827f 0x3fb6111840b0c51) (w 0x6228b8c5030a3d 0xc5449e85750256 0x3c009885303a2 0x145c4678009162e)) (q (w 0x233c29389b2a2e7 0x20f400780130012 0x3c004801322e6 0x45d658e8f06a2e7) (w 0x43244968a711271 0x1a7e46788330d3e 0x171449c84af22a5 0x20cc4a2892d0e7a))) (q (q (w 0x7bc0f4893d0e56 0x2482864d173119e 0x233c621840717b2 0x310e10e84ff05fa) (w 0x18ec2e2813d103d 0x3d449c89450a3e 0x13fc0c4873d0e56 0x454e4678833125a)) (q (w 0x3e4c8bbc72b1099 0x24b48a985891076 0x3c00480131066 0x87403c8941119e) (w 0x4c41c8c43025a 0x233c0e8800f0012 0x20e68b990c9124a 0x3c004869f22ed)))))) (q (q (q (q (q (w 0x24f48b988390026 0x20e62de8de48d3f 0x19bc52d85bb18e5 0x3df41a845bb94da) (w 0x4c34f8855075e 0x233c0f5800f0012 0x244c1ca8db88d3f 0x215639f893c9077)) (q (w 0x10c40f781e91e51 0x7b446783311dd2 0x24960f4869f1226 0x29b47988ac310a5) (w 0x25143378bb71126 0x248439e872b1272 0x36e442a892d124a 0x244c41d8941127a))) (q (q (w 0x3c00480130d3e 0xbcc131427984f2 0x7bc0f488268d3f 0x9d430b866b104f) (w 0xb520f7c1ef03d2 0x1a640f742758f8a 0x17d20f7c93d0e6a 0xe7c6bd47c59b9a)) (q (w 0x244e43c8f4690ab 0x28e2490c3a11f39 0x186a492c3e30caa 0x30247384a39892e) (w 0x17662ec8cb4976f 0x7b60f481ed1dd1 0x2c0e2b7814d1605 0x302607d810b0ea1)))) (q (q (q (w 0x18cc31782bf0d29 0xc1c403832e9887 0x36e639f89b29af7 0xf641ef869916d5) (w 0x223c0f784690e6a 0x7bc23a846908de 0x379631d91209b9b 0x1f6c3ef885d201d)) (q (w 0x3e6603b8f989efb 0x334a807c5630a65 0x19bc56d42918522 0x17740e980be99a7) (w 0x44862eb8eb0a193 0x15228a9c5d31d61 0x18fc50e51738d82 0x146c5cb8fa4a2ef))) (q (q (w 0x13ac22c4fa589fe 0x84c017845889d7 0x2dac30a829d091a 0x45ee33a8ddca2f3) (w 0x14da8bec731144d 0x164659517f8242 0x214a8c0c30719de 0x214a8c1c119023e)) (q (w 0x1d228c2c081011a 0x1fc883518781f2 0x13fc5db8a3ea313 0x2fb448c8322976f) (w 0x2bb4525903897db 0x462e35f86fea073 0x289c578c38515e1 0x27828c6c07909fe))))) (q (q (q (q (w 0x194112518f8a4e 0x427c858422580da 0x81c4bd50b1928a 0x4dc6298176a323) (w 0x464c26a8c22a327 0x273c4ff89f100ee 0x1b6c2be85790ace 0x35ea8c9c961144a)) (q (w 0x25141938e5d19c2 0x23bc8c989950656 0x464e5128a2d144a 0x28948c98c391459) (w 0x3a8484f4a2d91de 0x101c88989951752 0x159c4e789f10c7a 0x25844a286db0afa))) (q (q (w 0xcac5168a0b11de 0x3f6467e4a2d944a 0x26546208ae3109a 0x251431e84072226) (w 0x15f44e7856713e2 0x36a452c4ba992c2 0x85411d89951b53 0x444e84f834e9fb3)) (q (w 0xd048be915f0dfd 0x45cc60b86c91442 0x394409b8a191ce2 0x292c5238a411892) (w 0x1df43bd8781042e 0x444c4ca8a591b52 0x273c03b89ff1fb2 0x1acc7254da992c2)))) (q (q (q (w 0x36a431f8a211cba 0x14bc194890b109a 0x7c407a811d024a 0x27fc2be89cf12c2) (w 0xca62b389f10af2 0x9fc6d4c309065d 0x28841068e5d0d0e 0x15e44ff89450c7e)) (q (w 0x3362343c57d139e 0xd0412b839d1cce 0x1dec3c08a470f66 0xc1c4ca813702ee) (w 0x251419782fb0612 0x7c4343873d00ee 0x15f44e7856713e2 0x2ea4505832912c2))) (q (q (w 0x30bc12b432991de 0x27fc61c83288d0f 0x43fa194c8ef0af2 0x108c6834ba980ee) (w 0x336688a89ce985f 0x464451683290db5 0x2784512897b231e 0x28b60e28c548653)) (q (w 0x2892589c2fd1625 0xfc476d4d078db6 0xc941c28a9a9ca3 0x7140bc877d15da) (w 0x3b6e4778077020a 0x4dc5c58c3d02ed 0x3f663308614987b 0x25840f88edb1215))))))))) (q (q (q (q (q (q (q (q (w 0x15f44e7873f13fe 0x2c9a683ca251a0e 0x101c4304e519ca2 0x149c6834edb843a) (w 0x149c5124d07944a 0x227c8b986faa1ff 0x444e3e4875f1482 0x457e2e184c71651)) (q (w 0x1941118b8702ed 0x1f444258bc8a2e7 0x42c2875d0eb1716 0xe1487550b18412) (w 0x21341878bb4a1d7 0x29cc8588201213e 0x7c448590eb132a 0x1cf4510873f13fe))) (q (q (w 0x2aac39f89ff1872 0x289468390ff11de 0x9fa194c9e10652 0x157a426c3a7061a) (w 0x2a146a84a739d7e 0x166c25c90f09a0f 0x12e62848dd90aba 0x3afe31784bf0ab1)) (q (w 0x5da6cdc0771b35 0x372a858c065008e 0x108c64442eb85d6 0x43ae06888c89913) (w 0xc92820c6f32081 0x374287fc105070a 0xdf47d44dd18a1a 0x108403f8458a2fb)))) (q (q (q (w 0xe1c32b8702a31f 0x464e6db8742a323 0x43c28cac47b07d5 0xfcc8bf51978bc6) (w 0x2cf415a9006a2ff 0x3b5a59ec0b5167e 0x120c08b5199872a 0x149406e806300ee)) (q (w 0x5cc64f81790362 0x41c3c1879515fe 0x29ae3068a6aa337 0x467601c80e507b5) (w 0x2c4694849b0c39 0x467e6d687c09a53 0x36aa8d0c1a30dfd 0x38cc6ed4dab8b8a))) (q (q (w 0x360420b800a9c67 0x468e0708f229b03 0x29047d388770a95 0xfdc7574877826e) (w 0x469603b89b69d5f 0x18ec6a68f7d1dc5 0xdcc7af4d4d843a 0x45aa771c5551a26)) (q (w 0x3d7e6ec815d02ae 0x26a27bec005024d 0x2e6a4d4c7df10b6 0x124c5b64b9b85e2) (w 0x2db610486170c32 0x259e4218a6d12cd 0x135445a86df0bea 0x1b7c4b387aaa34f))))) (q (q (q (q (w 0x1b7c4b351a9916a 0x3f847bd4967916a 0x46b64048628a357 0x3f0a8d7c63d182e) (w 0x234c47a8be1038a 0x2f865c085f491eb 0x7245fe84db1b79 0x227c7b688929b7b)) (q (w 0x46c61818fa89edb 0x2f228d9c72b12ed 0x86c5c3427d84fa 0x46d636487d30266) (w 0x3eaa2abc4cb0aad 0xe843f14fab85a6 0x17a48cb47e3873e 0x9cc3298ef2a32f))) (q (q (w 0x26a445351b794f2 0x25da4d4c713115a 0x57c54a51b98db6 0x171447a4a95875e) (w 0x2a24567857112da 0x23d68d9897b12d2 0x28d28ddc73d12ed 0x208c38948d991b2)) (q (w 0x208e45a86df14b6 0x46f631f82d10d61 0x46a64b685c52351 0x25ec4bb91b90ace) (w 0x46fe8dd89752366 0x15d44258c1f11a5 0x3e4c37d896d113a 0x46e436f91bf12d6)))) (q (q (q (w 0x46ec4ba89651f3a 0xe7c4bb88b50742 0x2d7a60fd1b312f6 0x25b437d85c5026e) (w 0x2a24567857111a6 0x25947ce8c1f12d2 0x46e44bb88b50dbe 0xe841cf91bb12ea)) (q (w 0x6924b2d1b312f6 0x20b45a7889d1566 0x4dc6498a3720b2 0x2b3c2b888d312da) (w 0x17d426a89691512 0x22d44b985c112ce 0x6961d0839f12ee 0x132c2e38bb31bb9))) (q (q (w 0x259e4bb88b50cea 0x25d44b381a512c9 0x46cc4bd91b92376 0x171409b88d8834b) (w 0x25964b688d311b3 0x259e45a85670b02 0x22ac4258c1d0bfd 0x25b42ba88d31046)) (q (w 0x259c4b584d51f26 0x25d40d288b52372 0x25dc8d9897b2376 0x2b3c2b889649047) (w 0x25ec0d2882312d2 0x46e44bb88b52366 0x11c425e8b74834b 0xd442b080e91f82)))))) (q (q (q (q (q (w 0x34641d7815f0dae 0x46cc4bd91a70b7a 0x6944b191bb12ea 0x310a074c43112ee) (w 0x3a48d441a588ce 0x46ec4ba91b312f6 0x46e44bb88f512ee 0x3a439f896e81d3)) (q (w 0x169c32840e992ee 0x2e3a2d3c82b0db2 0x388a411cc7518ba 0x168436c48d387ce) (w 0x168607080e50ab6 0x167425c80eb0db1 0x14242d085350a6e 0x198472540eb8c1a))) (q (q (w 0x17fa47ad0f10973 0x25960968963a1a2 0x1d2a075c00701d5 0x382a4b3c06d00ca) (w 0x122c2dc49698ae6 0x102c2028f8292d7 0x159c284855892db 0x25ce3698b6a92df)) (q (w 0x1c224bacd5b1bcd 0x2e4015497b8d66 0x1582015c2df03aa 0x408a544c6d70692) (w 0x10043114acf83e2 0x2d7e27e86c50ab2 0x1a4434a841d2009 0x2dd60478e1c8d23)))) (q (q (q (w 0x115a60ec5c11de1 0x38f444143f387e6 0x31761f1851a983f 0x10f422280450829) (w 0x171c26385f49bcf 0x387609e88429c17 0x146a71ec60d1ef1 0x1a5a7bcc10b1342)) (q (w 0x157234bc6bd0e5a 0x5641a74fc18852 0x4846845005861e 0x10042de8b589a13) (w 0xf6a811c55d0ab6 0x25bc75988d701c2 0xacc80483a2a1a3 0x1fb436f87151bba))) (q (q (w 0x347be50098fc2 0x14cc65585a89efb 0x469e6d785f88b53 0x1102079c19b01e5) (w 0x34a8cac443232a 0x43446d851a9816a 0x434628485671cee 0x452a8d9c0750395)) (q (w 0x2d1c573514b8dbe 0x213c3af8113168f 0x14d28dcc8451566 0xb0c34a51bb9e1e) (w 0x23c60e888f0a37f 0xde01b849507fd 0x2a1a8c3c109230d 0xa4c15b51c1829a))))) (q (q (q (q (w 0xdfc570429386ca 0xfe4054849c856f 0x47162108ce6a387 0x83430b82a1180d) (w 0x354a8e4c60d238f 0x3b4519436586ca 0x28ca073c0e706ca 0xdac1b88d5301c2)) (q (w 0xc1c30680e70db2 0x8dc8e3827e81cf 0xd9607380130c1a 0xd9418380e1069d) (w 0x185c150833286cb 0x5541de436b841a 0x39c1b2836b04fe 0x39e183860d0026))) (q (q (w 0x8443f98f2902f9 0x9fc28a8cea86cb 0x3ca433184710666 0x8443f986170856) (w 0x421c30a4ceb800a 0xe6432f8aa112f6 0x16c21383bd0d2a 0x471411d86330c62)) (q (w 0x109e3068f21060e 0x109c41e807910a5 0xee4716442781ce 0x39c82d91c91082) (w 0x20f6306830706ca 0x3294346842b0c65 0x3ca41998399046e 0x109c00282110fe6)))) (q (q (q (w 0x9fa213c3070c1a 0xdac199866b0722 0x186430b8f2907f6 0xf6c10887f319d6) (w 0x18bc65281eb0476 0x39c183860d0c62 0x3c41cc905e92f7 0x2eac374868b0776)) (q (w 0xc1c3068f21084e 0x47141ff40f192f6 0x2dac30b82111ade 0x1b6428a846b0cd6) (w 0x39c183860d17a2 0x3c64bd868301e2 0xec79491c507b1 0x1834106836b0c32))) (q (q (w 0x18ca1ccc0e7060e 0xc1c306823b1936 0xf647738c42884f 0x183421383db08de) (w 0xe64078897b01ce 0x3c6183860d06ca 0x16c1ed87f30855 0x8dc34683bd0c66)) (q (w 0x39c183860d01e2 0x1acc30b40f192f6 0x3c40f481ef1272 0x45ba078c60d12f6) (w 0x3f640084365a26a 0xdc436c850b21e2 0x18b4215805b06a6 0x3614720827f060e))))))) (q (q (q (q (q (q (w 0x1a1407883650c1a 0x186463483d886e3 0x109c6b78ee6884f 0x18341b886330476) (w 0xdc6078836501ce 0x8ec1ed8211084d 0x39c30686310c5e 0x214228ac0f106ca)) (q (w 0x109c10886e99b9a 0xdac295861892f7 0x1c841dd86d9041a 0x16c1de835306e6) (w 0x18344bd823b0c66 0x3c41b280e7060e 0xfc477343658a2a 0x3c428a836506e2))) (q (q (w 0x1acc31740f18c1a 0x8446b783db0c2a 0x1834073842712f6 0x1734359863086cb) (w 0xd940f581ef1272 0x10a467341eb8c1a 0xe44342866a86cb 0xfec19986170016)) (q (w 0x18341ec803b1ade 0x3734359885086d7 0xdac30c86150422 0x8dc1cc827f1686) (w 0xc1c319862f20a6 0x3c41b281eb01ce 0x1c14335436b8c1a 0x9fc36c82372102)))) (q (q (q (w 0xccc0058b430a1e 0x186430b8f2907f6 0xc1c1cc83db0422 0x18341b281eb01ce) (w 0x3c41b58423083a 0x7a44138eb481cf 0xdac20e80e70012 0x1834078836503d6)) (q (w 0x3c60f7893881cf 0x7ae10883fb0c35 0x7be32884710d29 0x2ffa1b5c20d1e19) (w 0x335a1b8c3b9100e 0xdc30d4391829e 0xe661069002806f 0xeee60d81131231))) (q (q (w 0x23ca1ded0f10c29 0x109e4a8895f1836 0x272a28ac4ff15e1 0x288a295c95d22ee) (w 0x17364ee897720ea 0x14da342d15d13b9 0x3b3a382c50b1efa 0x183487883bd1d72)) (q (w 0x126c24a8e4a8e43 0xdcc13d8650892b 0x46c090846e90a3 0x46c09089b29233) (w 0x25de1ab907a9273 0x17ba550c1051e29 0xf3a2f7c46708d6 0x5248924bab83a2))))) (q (q (q (q (w 0xcbc1858dcc97ff 0x40f260dc3350422 0x89c1a14c9b8d92 0x3de429242278682) (w 0x1afc7558722994b 0xacc6ee4cd78dba 0x16bc4474ce7946a 0x176c7e94ceb8b56)) (q (w 0x3aae0f4919c9adf 0x3a8275ac1d11d91 0xea41c74ea1824a 0xea62879152871f) (w 0x2cda1b8c3ad06e1 0x190c32e43ad83a2 0x3ae62118ebe8cbb 0x334a616c63d1859))) (q (q (w 0x53c78c4cd38c72 0xeee1c283ba829f 0x448a4bbc64312ed 0x100c8af4ebf8296) (w 0x366e31e8d9a9d93 0x42e24a6d0f51299 0x18f476d4ee78c72 0x3c360838f4a9db7)) (q (w 0x89278ac13322e5 0x18fc32c422580ee 0x4fe466813e8cb3 0x2fca78ccd652011) (w 0x2648304bf38c7e 0x23b408689789e43 0xc3c70486e892f3 0x3b0c0b5869e9c13)))) (q (q (q (w 0x1a7e3068e41040e 0x12e27a5c3bb11ed 0xad48ac44b987de 0x1ba27bcc6bd0c62) (w 0x3e3c40d4fd38016 0x81c84e4f8f8c92 0x242a7ecc60d2092 0x2d3c2a35003a31a)) (q (w 0x31f46ed88a702ce 0x3fea804c5c50cde 0x40f60bc81770266 0x1943a98ffb1435) (w 0xd2a032d03d00da 0x47c0f04a1b8772 0x29ee1c28a7a83c3 0xd5e1ac83570681))) (q (q (w 0xcd21acc60d1571 0x111c7bc4ab9823e 0x18343178211040e 0x272a223ce4b1c8e) (w 0x42c0ba4f798e7e 0x71447c503d80d6 0x16462c884a2a0a7 0x9fa82dcf570c31)) (q (w 0x40c636a830d2062 0x34fa82fc2f12151 0x1bec1ab828f0caa 0xacc314428f8dfe) (w 0x312c0ba42b3855e 0x312e2f88a8086af 0x26a269fc4971c95 0x41ee10e90758cde)))))) (q (q (q (q (q (w 0x421e61887d50689 0x2ed284ec42b1885 0x16ac3e550a9825a 0x2b3413147cb8a16) (w 0x2b0285cc2071d86 0x40ec8aa50f58c42 0x42a464951238462 0x449662589fd0b8a)) (q (w 0x210411780850591 0x1b54187830d16da 0x277c4bc89ef224a 0x2d145ec8ac30c56) (w 0x287c4a08639139a 0x11b2315c72b144e 0xb2425d903b1dc6 0x295c36d88a3159a))) (q (q (w 0x8c439586d5061a 0x228c62f8f389147 0x2504395862b1412 0x312c511462b8e7a) (w 0x317e3958a2294af 0x288c4af863b18c1 0x40ee31f8c609e73 0x4404892d0c31769)) (q (w 0x70423384c316d6 0x33843b986951bc2 0x27f451385c52152 0xb14068477394ae) (w 0x2dac521827f091a 0x39e4045820f1c96 0xc344208b7107ea 0x18348e28773061e)))) (q (q (q (w 0x1a645ef88c71cba 0x317c51385c51282 0x20f44bc8a5713fa 0x23b428b8f391412) (w 0x264c81d89cd17b2 0x288c6308a2312be 0x20f66308a228ee7 0x352420c73d1445)) (q (w 0x113422782b9058a 0x2eec10a8c8306e6 0x22ac0ea87110d86 0x28dc6de8bb9118e) (w 0x1b6c2c488ed026e 0x397433686990b8a 0x27f451384ff1446 0x273450482b994ae))) (q (q (w 0x1dcc41e863f0c76 0x2cfa226c95f18be 0x390c161842b00b6 0x245a3b9c3730976) (w 0x310c6e58467000a 0x1cac51349798c1a 0x25e40e887729773 0x14f45ec8bbb8e56)) (q (w 0x183442083370a2e 0x27f45048a231cba 0xae450f4bdf94ae 0x2824420895f18be) (w 0x145c29e8bdf16e6 0x353215cca2314ae 0x1cac5138bdf8b8a 0xae45118a5713fa))))) (q (q (q (q (w 0x353650f895f026e 0x13aa5efc13717bd 0x21046a644eb87de 0x35345ec88ec9a9b) (w 0x30546304f399446 0x32f40e8818500c2 0x101c6518801103e 0x13fc0968f39139a)) (q (w 0x8742268a5713fa 0x3534476895f0572 0x2914486444d9446 0x23b415c895f089a) (w 0x2aaa15cca231a9a 0x295c4fe82b90b8a 0x295c86589fc8573 0x357c6209124889b))) (q (q (w 0xc1c854844d038a 0x27f42e28a23116a 0x264c27f8fd514ae 0x317c51385c50572) (w 0x2732226ca5713fa 0x2acc5ec88450f56 0x27f427f890915ce 0x287c5138a2314ae)) (q (w 0x288c81088b4921b 0x317c22688ed121a 0x288c39e82b91326 0x282453889cc8573) (w 0x27f457b8908889b 0xec851490d94ae 0x73c3ab82e91f2a 0x24c2c4845d08be)))) (q (q (q (w 0x136c26a88c7139a 0x295c4fe890d098a 0x20f451182b911da 0xe45cd88c68077) (w 0x3e54484812b038e 0x70404c85890eae 0x1cf43d58a1e85d3 0x2b9c55988451556)) (q (w 0xec17489cd09fe 0x288c15c831511da 0x242428b8a5713fa 0x14f42188b728077) (w 0x5945118a570a2e 0x25c0f242e98076 0x17147b381c9118e 0xd0c10a872b144e))) (q (q (w 0x264c17e8137212a 0x288c52b89fd0c56 0x273401d810d0572 0xae450a828d05d2) (w 0x18345b68fd88077 0x273431c8a0903cb 0x250479042e9943e 0x3b0479788c688bb)) (q (w 0x4dc51b8a411086 0x287c174845d11da 0x289c4c985c51082 0x145c4a0872b0c56) (w 0x288c45a8a5713fa 0x285415c803b002e 0xae624c80d28077 0x1852174c5ef0379)))))))) (q (q (q (q (q (q (q (w 0x17e222ec3ef209a 0x3c72315c74b1ef6 0x20f60918d09005e 0x288a420c6db1445) (w 0x2ffa420c8410b02 0x140c7c148b5839e 0x2436292851f0a02 0x15bc0c685db1e99)) (q (w 0x5442b98ee0948b 0x27bc5968a2294af 0x210642089df0076 0x2fe25b9c1072015) (w 0x449c0bc4b9b80ee 0x309c2ff4bf982e6 0x339a62fc5f90b7e 0x348456d4d4d8b8a))) (q (q (w 0x1c0c35f86e10caa 0x7645954adb8dfe 0x19cc10c86249657 0x290463683409d83) (w 0x33847d04c6d948e 0xb8e17782e29dc3 0x1b1c3648aad1a55 0x13fc28d42ef9db6)) (q (w 0x21143608b7e955b 0x393e72786fa9db7 0x1c7e38f85551de9 0x3c862df8505156d) (w 0x3e72112c2251085 0x80c67f4f2f8cee 0x2740188f7699ff 0x3b7417382970896)))) (q (q (q (w 0x4a41018cff04c6 0x4a61188ef500b6 0x2daa173c4d51cf9 0x1c8a225c615092e) (w 0x17f267fc5610c5a 0xab43144edd898e 0x11f437d4f398552 0x13d469a447d8bea)) (q (w 0x3dcc4b44d3585ee 0x3d9e32b91bc92d3 0x45127bbc027022d 0xa8c6684fa18802) (w 0x3f56028824299a3 0x41f2826c06d0889 0x3bc4831507d8266 0xa1c13a50a395c2))) (q (q (w 0x3d7213ac6a90d5e 0x12f450140ff81fe 0x280e6638806850f 0x331e73383092081) (w 0x38a47ca8dcd13d5 0x27b457a873d1bfa 0x3d7604a843103a2 0x123c27b84b3017d)) (q (w 0x2d403d80d5019a 0xc2c08c832e817f 0x3e5405f88529f2b 0x3d740e883c7078a) (w 0x25e411f50418e7a 0x2cfc4039007227a 0x1cac58b80b5167a 0x764494873d0e6a))))) (q (q (q (q (w 0x26ec67e807b000a 0x62211fc1d900f6 0x384c4298119162e 0x36a473349bb83b2) (w 0x123c23884f6967b 0x50c6f680cd1c06 0x6ec0de8b1702fe 0xf2c5f080b90b7a)) (q (w 0x1b7c59e8379100e 0x27ac26a823f1376 0x1cd442089bf0e7a 0x764494872b13e2) (w 0x33611f918313c6 0x8fe419811f2081 0x8fc39f8f5d0199 0x8fe0898ec4819b))) (q (q (w 0x3a2247c80701d1 0xe5407449bb9d86 0x2cf608e8d74872b 0xc1c6718e532185) (w 0x2cf41b88cfc99c7 0x264c4a08ce31af6 0x2a144038e3e9283 0x448400848078766)) (q (w 0x1edc7114ce38752 0x35ee3068e409aeb 0x1b9c181839f06c5 0x1b9e64d8d3286c7) (w 0x20044398eb70889 0x2aac50f90e909aa 0x27f472e873d0cda 0x282481d8a231896)))) (q (q (q (w 0x257c4e68077222a 0x2504511884111da 0x27ba4a0ca23168a 0x2506511894118e2) (w 0x312e6648e850669 0x12ac57090631801 0x3bc2255ca350e26 0x3eda51dca3b1cbe)) (q (w 0x147c5e28ab30d36 0x179e2f38d229937 0xd2c7728129215d 0x39c07441298462) (w 0x34ce0a88fc09a47 0x2e0a6d4c3052361 0x2acc1c28ae70d82 0x2722701c5ff108a))) (q (q (w 0x1b6c2c48e3f8e7a 0x389e0418e269c83 0x389c72fc1430dd1 0x3b0e56189ea9d0b) (w 0x276c51090b320d9 0x42a439589f913d6 0x160c2b8857d0e7a 0x390436d8e3f060e)) (q (w 0x27bc01d89de9c7f 0x42cc0e28c6a9d8b 0x13fc4748137120a 0x3b0e39f89f91d86) (w 0x276a310c621142d 0x27244c78ec3168a 0x39040748e3f0e7a 0x3b0e61d89c89c7f)))))) (q (q (q (q (q (w 0x28843af889f07ad 0x38fc39a8a1f0e56 0x263c68c89ea87af 0x2c7c73a8dab05f6) (w 0x1b7c08281c5070a 0x27e447483d7120a 0x1cd450f872b1442 0xf5e71f8e411d86)) (q (w 0x41b41a186491e6d 0x39d409b8f890706 0x1d7c3ef84ff05fa 0x434533881f1052) (w 0xc643bd910a8c93 0xf5a71fc5c5026e 0xaec12143d78e7a 0x1df436485969d87))) (q (q (w 0x165e086914918d6 0x2882772c5c51f85 0x45d487f4f378e56 0x3ede1eb8a1c9ebb) (w 0x37f47328a570dd1 0x106e20d8454a077 0x41064788eb51cbd 0x40ea854c335040a)) (q (w 0x2c9281dc57303a2 0x144458c50af9cfe 0x329c374830f03c6 0x54c2b98a571fca) (w 0x6e426081b49633 0x17402884568983 0x5840ac86e89fcb 0x432e1c288ca82b3)))) (q (q (q (w 0x4406028804f06a1 0xf3a885cd1b01d1 0xebc0a58b0105da 0x448642088ec85db) (w 0x1582105c20b1571 0xb42374ab99b02 0x1cf43958694a24b 0x185c1fb866aa24f)) (q (w 0x84c89ec60d1d9e 0x10a41758fc0a2a7 0x457639d8986a2ab 0xffc30b82111de5) (w 0x10ac2338b6b0cd6 0x18c431782730472 0x6f28afc60d22b2 0x3ecc162916f80b6))) (q (q (w 0x25e425d8373237e 0x457c39486010c0a 0x15b42c1873522ba 0x181636d89870af2) (w 0x2db47ec8f4b01d1 0x160c39a89930c1a 0x1b6c4c385791306 0x18164c3873b0c0a)) (q (w 0x1834824909b1fb1 0x29b479889948e53 0x2614533881f0e56 0x3d2e2c4857106de) (w 0x11b45f8857506dd 0x8b420082c900c2 0x1cac8938c4304f6 0xf844c7898109aa))))) (q (q (q (q (w 0x1ca47a583ff08ce 0x264c3028e450cda 0x260c39e86db16da 0x2d22164c60d0e6a) (w 0x212c4c285ff0aaa 0x22742de85c5058a 0x293c8938c43237e 0x1b7c32984670df6)) (q (w 0xb244ca8e4b16d6 0x3d2c4c084d50e56 0x1cf45b6898f0e52 0x1cd44c986db1306) (w 0x18343028e450cda 0x212c5bc88f68593 0x265479885c51156 0x19b439a89930e56))) (q (q (w 0x235430686051c8a 0xb242b389850b02 0x2e5c29242c98db6 0xffc233912686df) (w 0x1854779803d04e6 0x46fc1628b48807b 0x154c2aa837316ae 0x135431f84011856)) (q (w 0x1cac39e898f12f2 0x181472285f10e6a 0x260403b85670c1a 0x1b6c2ba88d50ae2) (w 0x299a164c2c91292 0x15f446a898320b2 0x212c3d589810b12 0x171445288ab1566)))) (q (q (q (w 0x1cf44ca898f1e62 0x1b6c16489850e56 0x391433687351326 0x2692164c60d0c0a) (w 0x19b426a863f1d6e 0x3b121ffc60d1c8a 0x181636d85270aea 0x1adc80690312245)) (q (w 0x395a5a4c60d1b0a 0x23725f8c23b21ee 0xff469f41b38366 0x30ae3068bad1712) (w 0xb72302c60511d9 0x1c8400a42dd9fce 0x2ebc0f786ef1be6 0x454c13b82730c1a))) (q (q (w 0x19ac779472181ce 0x13de25a84f69a7f 0x3bd416e871f1dc5 0xb7630682310db6) (w 0x3cc238fce111dc5 0x2d2436d4d859cf6 0x2d4c43c83fe9693 0x11ba6f9c8a71152)) (q (w 0x119c72b8b890e42 0x3c4306912706e6 0x10aa390c72b0e6a 0x1a341618c8317e2) (w 0x159c5a28721046e 0x7242cb47218db6 0x31122cbc9d1117a 0x17146de4b89a226))))))) (q (q (q (q (q (w 0x2e2459c89511176 0x7c41eb80d10b2e 0x3b3c7628431089e 0x20642008ee30856) (w 0x4b43298493091a 0x34fc6418bf105f6 0xb146708d131de6 0x31411b868d0586)) (q (w 0x1cac39a86db04e6 0x391439080e701d2 0x29b479842c38c1a 0x1b640768bb48b2f) (w 0x16341fa846f061e 0x18340b286db0be2 0x3b45448d1881db 0x34fc5b5827703de))) (q (q (w 0x119c25f86331cae 0x1c84161912706e6 0x3c43068e4501ce 0xb2439587350e7a) (w 0x3c4451812881db 0x34646fb8bb48587 0x34fc13b81ef0db2 0x3384893846708e2)) (q (w 0xb0c390872b01ce 0x7be39a860d1c8a 0xfd473c840122f1 0x23bc46f886f06da) (w 0x183430f8bd9238a 0xdb630280e701d2 0x84c23380052139 0x392c7678b6b053a)))) (q (q (q (w 0xd1c5c246058c1a 0x12fc26186330692 0x9cc893837308e2 0x391407383fb1a7e) (w 0xb0c39587350c1a 0x1a521a3c30d061e 0x245c44884671a26 0xdb42c68605068e)) (q (w 0x1b6c07885f101ce 0x391416187210e56 0x7bc18787350c1a 0x310c25f8a88868f) (w 0x6cc1a3871f0c66 0xb0c39080ed03de 0x391439e86db0e56 0x23fa076c2c90c1a))) (q (q (w 0x2a040f7c9d30776 0xb0e39f80e701d2 0x11c413b8651175d 0x8ec2158d3f0dd2) (w 0x18c431783f707fa 0xb0c5a287210c0a 0x1cd439e80e70c1a 0x31c40f742c38e56)) (q (w 0x39c0748a810586 0x1e44f140e78e7e 0x3b407382c883df 0x4a48e28e0881cf) (w 0x26645a480f105ba 0x39e30682c901ce 0x3f02076cbcf0a95 0x2b54798412982ba))))) (q (q (q (w 0xb265fc8c5e8587 0x108c16ec5e90ac1 0x2ea441c8b9c868f 0x135403b9023025a) (w 0x28dc024903e8693 0x1262e288211e62 0x38c40a280871b99 0x17fa1b6c189031e)) (q (w 0x71c8a543fb8382 0x207c64d85968c0b 0x171427f8bcb021a 0x2dfc416462f8dbe) (w 0x9a40e2902e8db3 0x3e04816890b045a 0x23bc09b84ff128a 0x2ad4533426981ce))) (q (q (w 0x3d4c46480f51e26 0x1c7e1e582f105b2 0x5c47388d3721e5 0x170c0e28a41108a) (w 0x242c40f8ab30b7e 0x286407a8a671926 0x1c7c134813709fe 0x39c30f873d1f6e)) (w 0x160c4ff843111de 0x192401d41718b12 0x134c8ef00f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1805979735667294212),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,6235476935654773530676),(14,1261025489527685125),(21,936860885364105361),(25,66800826099900788803485832),(27,8707881132868349755533),(29,138546787311701),(30,5050911797983006587791789622886565),(36,520008283728189316154919991141070002077700),(47,14093884496541143916583),(50,1012719580079089380500709834777),(56,89464680084040120937947153),(60,16979255381),(89,1842015131635146758),(95,594278926082371302174800093319),(98,127005875380399),(102,75263528292709869007544406),(108,38388006882169103118311479),(110,1531270604228059155),(111,130869245464505973024653331),(115,16711999542),(116,1474612),(117,69823546729544850930417811),(118,3579091736498079531030),(119,100067639189659),(120,1966243),(121,986406527840714899),(127,17613995112392062015314716584002502660),(128,14647097636781151133702),(136,1117023562760503398),(139,2804229396311381688324),(148,1040450275608510599),(158,124826276857169123925016614),(159,6287759928510736227634058669236230),(160,25994340335139282386731012),(167,7969961814378463568007),(172,1080982120351064196),(181,1040433780048076967),(184,42208039758156278022597579746577145941),(190,99517748904069),(202,1769964135472398363),(206,9224371956933029675195),(210,9372026980363782430918),(217,1121512867729408024),(239,3456759799952514301659015063176339587286056964),(240,7969808684294551576709),(241,1040449724912705683),(242,76171182113325094169649321),(243,15237474523479968129046),(245,1062973770632175749),(246,117110136397977),(247,1139533865389129813),(253,1315075283132653572),(254,1315079681447600132),(261,846776247359053957),(265,810742502202318980),(274,58654294939653462651035739978771669001),(275,767611684168060962188527058950),(286,819750800968704134),(287,11363757346091440709661),(288,1035923583082487942),(289,1035927981531652230),(293,1585320400517308433),(295,963883583378350223),(296,130870057112246264401264648),(300,1927609364018274324),(302,9372026980363782176934),(306,1017908634884292744),(308,628919483787134939130516398133),(312,37480611392548597035008028),(314,61146779990770191806619566153929130000),(316,10939588632),(318,34155733401248888772567060),(319,102266259734690),(323,126457260597391),(324,37480611401557445557133340),(326,761166618121920597),(327,34714120672276173033504160216769258183203802546198),(328,124257968726189),(329,105016045478050),(345,13208337187766832455727),(347,20771337592410081520240228793716146205),(348,66800826302577616448790670),(352,8302021209458690121872),(353,2576175538829796663165456852115536),(356,479164097896708586432611495419057954562068),(359,139104395755684),(366,968389382498730134),(369,1085469776657268881),(371,12987016787980630335513),(372,628941247699001404818180980878),(373,8523413684433464918167),(374,8892371078408301707417),(375,257522661221276443965124845590),(380,1080966726785761424),(393,14020088513050473570349),(396,15237433991081509568534),(397,148568824826192081376132628492),(404,139649050722388),(419,1040449725517127830),(420,35893517124226486169167424648781234201),(427,1481698022776799240),(428,127008023060646),(429,88520954478620),(431,945882304302671851153596530734),(432,155039394127890),(433,15385156547615750807578),(434,1040455773166428295),(437,1017926228882399405),(438,65288746488181016082129009),(439,180875367579668),(440,105015642857634),(441,1144046262788087982),(453,1010191111911895880212456988738),(455,139100771729555),(456,1040432131183157383),(458,16980090932),(460,1139534963693494445),(467,100617260728470),(468,1013430327178879111),(469,140200551743650),(470,118759537975432),(474,38387564205347329960124424),(476,105015642783906),(477,68725181423645),(478,1062973771504853198),(481,1022593785491953435013056020567),(488,75264118773201901591314632),(491,16711024712),(492,887298196832829572),(493,896305396087570564),(494,950348591616016516),(495,124804368744580),(500,1459208065542299652),(501,1459212463857246212),(502,1139528917520589001),(505,65289853509024612403445893),(509,193524851810384),(511,7464738898073741101205731343147016),(520,12027664488512367419398),(521,12027736546106405347334),(522,12027736550504854511622),(525,7969930302377963323527),(530,999917878962151559),(531,9298113868633150472232),(533,963883583378350214),(534,1035941177416278150),(535,1035945575865442438),(538,139103389196489),(547,72846562344937013403631797),(549,1135039062661112004),(550,623991300413729154540505931863),(552,7416478414729030844564),(558,1017926229218082952),(562,15053020595190753755202),(564,923326993851793540),(566,963883583378350217),(567,932334193106534532),(569,1585320401457225801),(570,986377388634980484),(571,65894242622850078675615876),(574,114860939934234693262360653),(576,1711436586065436741),(579,15680218895398507937804),(580,124807321936022),(583,103915527094324),(586,15503827085),(591,9335092931777203462169),(593,262472306053458114634320543810),(596,15237582624165011775561),(597,4259615217133407014786686021479049996014141484),(598,7933005284632488460420),(599,4685981958111276752969),(603,68010194893606654997430422),(604,132506654974153),(608,932349587209011350),(624,7637857366808617689224),(625,1117016417277452433),(629,923348437818286216),(635,8855513638850856059080),(649,104466222547089),(650,4612077878327770497053),(654,136345951674393),(659,16711852185),(661,1117024662406365289),(672,37728467801991923714147593660138508100020136460292),(683,20937633108370245921905885530626293826),(712,56494339993990114379708428226505752596),(715,15237582630763625193559),(716,15495814512753716641818),(720,68312389455026564260602003),(722,9150274191577006022788),(723,9372081020809457844379),(724,340319257460493890709275695937201821098118),(731,138553499295956),(733,68625107374388231244060619943562633286),(742,1135043459767762994),(743,17614218290707897049534109230584750124),(744,113260906021007),(746,136354543165644),(748,1148541614467752086),(755,1148554259388358860),(759,1144037465621446861),(770,38388006895683748143276049),(773,27112816739),(777,3910993502292410744876),(784,6936898554770341732061924385153049),(789,58488181990140950046975194948603789316),(791,314474553079750604642761220121),(804,37782510923167361879416857),(805,197368847515728),(806,314474552969101674194794111049),(807,1585336894333050960),(808,1144052860663316666),(812,539068416266718458408634578121970246172713),(813,33853944816841031409844268),(814,4575283464424686731308),(821,1135039063399170220),(830,4686022490505305563183),(832,13503521126143398363182),(834,139104865665236),(835,257506036793989633953746829320),(840,9372026984761090752713),(841,1080995317645107374),(842,1144046262788145326),(843,72846488530926476014780590),(847,132506654777513),(869,117110136447123),(876,188574633771068),(883,103374594950229797806350343),(884,131951194325124),(886,140203907670151),(890,1013428127551529110),(892,3579091735399373602836),(896,37783433354946639397535773),(898,66196658576715274691739783),(902,12101951383607364100113),(907,945851479941213921694813511790),(909,1148549311787319474),(910,1148542164760412338),(916,76170850008881371339366532),(921,1139534415213011092),(930,1022571721747150195295640870967),(931,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(934,559586681190346830893801685012),(935,124824616366432827151122451),(936,1823994134176776196),(937,1842008532686258180),(938,7748447747163028619411),(939,9187383865151929393300),(940,34155954870293305093668937),(941,1134975282328117273),(942,124258572869796),(943,3547445),(944,972894631460675720),(945,208915598770267),(948,3350797),(949,1117019159009239113),(950,3547409),(951,1751958533056086060),(952,1769972931565568044),(953,42207857236281117949029383035246141600),(954,31133049971391630902763540),(955,12986944727088527310875),(956,111225344837124888237309997),(959,2892057),(961,3514649),(962,3547417),(963,3219739),(966,3318043),(968,2892061),(970,3514653),(971,3547421),(975,3318049),(977,3252517),(980,3252519),(981,12987079847173117632585),(984,2892073),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,14499618272979467206722),(990,1783483730447679532),(991,14794766178158820032578),(992,1819512527466643500),(993,1842030525603495980),(994,3579091735399239286804),(997,123709756711113),(998,31435650338658765123092488),(1001,10330424401798990340103),(1002,2548009),(1004,3449143),(1007,3547447),(1008,14942340130748496445506),(1009,314468808837270880602240155676),(1010,14905446623357811671084),(1015,8892267488468502978696),(1016,3252549),(1017,124258304303237),(1018,56826647007791321735487001621160362056),(1021,3252585),(1022,3318087),(1026,314470925933311835585707712529),(1027,105015508484244),(1028,2941257),(1030,15827792847988184350732),(1031,15237560095721782919194),(1032,14610298737421724516418),(1033,15385147559110341443610),(1034,15827855906080488570906),(1035,26643054691),(1036,138554573168781),(1037,1878068121400131634),(1038,1896082519909613618),(1041,215427259202795333985444765716),(1043,1679523),(1045,124258908332187),(1047,37783470270965980770877486),(1049,16711950489),(1051,1950091627557437476),(1053,16979877940),(1054,7969952806079227306117),(1055,12618036865013211799574),(1056,16912687228),(1061,3514721),(1062,824254400864469142),(1064,76776087835077566113988807),(1065,963850593599782998),(1066,1720444884026351671),(1067,2941225),(1069,3449191),(1070,3481959),(1072,257522661221262924919569956886),(1073,1035908187637710950),(1074,762659318920820336917485920260),(1075,37480722203628425615786028),(1076,4056897916946212136454856104788100),(1077,279803768797938268057018507284),(1080,1117003218775326857),(1083,124830114288837714772418585),(1084,3481969),(1085,1008886589873487968),(1088,1860053722890649650),(1089,1040435979809554582),(1090,309519165997544756919897989124),(1091,8892371098750474723463),(1092,51177427936563469212387987540404125700),(1093,51177427936563469212387987541813526534),(1094,1085491219550249096),(1095,136354073264332),(1098,1878069768117198868),(1099,1116993323170717828),(1104,631424986754742959874925396121),(1111,8855121781692070961176),(1114,84122572824711),(1115,257515709381282286892631638024),(1126,548888),(1129,49187358565163374123765973602665807880),(1131,1121518367436087446),(1132,38388006895679900456771609),(1139,314473646385412919117069566022),(1144,614085967227608355171441229972),(1146,8892371094902989766861),(1158,102762605759835960454053894),(1160,123709488177287),(1161,70617752574672206731010799249809571906),(1162,846773498512949401),(1163,76171182090807096301387908),(1164,7859245309593845407878),(1165,815235655193903188),(1166,9408663734191759048854),(1167,120960709206217),(1168,21104030014093391368996621587340279863),(1169,117111478493331),(1170,114860497212371975625351241),(1171,1085485721992159433),(1173,1130524467044843668),(1175,8486475169636828758163),(1177,3579051200253008257049),(1178,7859069664260307075112),(1179,138553499295951),(1180,1117009815845118086),(1181,99517144965267),(1183,1117003217700716560),(1184,1135024216233803900),(1185,9150490364358582894632),(1187,954873084783272105),(1190,119998505593084561550655492),(1201,3579028655863706599444),(1202,5571353603406752325652),(1203,14647043593583743614985),(1204,8191322753160596349081),(1205,1135030266232520913),(1206,262474421489152474352848510994),(1207,1121518367436087494),(1208,1117009815845134485),(1209,1135039061654339780),(1210,886458763716739102561779728391),(1211,4021673968383801278492),(1212,5152356033651396646854040734843048),(1213,72543888064565304504762502),(1214,1491011),(1215,7748727289401961281181636551303190),(1222,1878069769794920477),(1229,14942159953224739758086),(1230,279807093712985176152765308945),(1232,32039670540121858879045636),(1234,99136086640987943144554504),(1236,314473646274736963220564008998),(1237,6051095073207008010260),(1239,3136252754899148898312),(1241,136349240836228),(1242,9187518998432269648040),(1243,3579051193653321211912),(1245,12550742068),(1251,990909030104375449),(1260,7969714099905612619911),(1268,34155733401243940500439048),(1275,562996686692458521),(1281,62871116304461183029747848),(1287,2150098843603716468584700197396484),(1289,10330568516986596392967),(1291,103367843486942513972305945),(1293,824256599887757474),(1300,12618144960200965808201),(1301,12618036870511105556559),(1302,3579028654214439141384),(1303,154487894032416),(1304,29319919496375722414645270),(1305,104465887043734),(1306,1720444885033271358),(1307,1540282755446382614),(1308,1017935025579524260),(1309,519972560441801814625563555334750055358508),(1310,31133308234798268361678855),(1311,11363577188362450542617),(1312,3383639),(1313,98967322140813),(1314,8302003195060381991047),(1315,3383607),(1316,2547993),(1317,3416445),(1318,3121505),(1319,4612235516962065334352),(1320,4612235516962065334304),(1321,3456788386828252150479121184780894575161032708),(1322,131401304367238),(1323,968384431541919879),(1324,84628386433217747979804692),(1325,14093884498193834369086),(1326,108210298305266000844955695),(1327,3468379716618840866835),(1328,13023973324872827199510),(1329,999917329072070839),(1330,1540282755446104086),(1331,186922815889428),(1332,140202162692249),(1333,136905171460222),(1334,3383679),(1335,3137917),(1336,4685981958111478079561),(1337,534855084371945943980223676552),(1338,7969952822025367494789),(1339,3121521),(1340,37783433377478385121165392),(1341,11363757328498918924313),(1342,119859049816219),(1343,138555176222816),(1344,16711123040),(1345,1013428673683046536),(1346,12819202210),(1347,118757524684936),(1348,8191322751510859112615),(1349,1121515614495211592),(1350,119307279958088),(1351,119302649348120),(1352,119307280056392),(1353,119303454654488),(1354,122060287959223),(1355,16644317280),(1356,2531613),(1357,16711139452),(1358,13614165527149926465544),(1359,1148502577643700366),(1360,10330415388002196004872),(1361,3137889),(1362,1724931989905735712),(1363,3449141),(1364,16980574334),(1365,1032316),(1366,186922815889476),(1367,140200014823574),(1368,140200014921878),(1369,3416405),(1371,3579091736498885148704),(1372,549711271832923659125763883158),(1373,8523368657784919367830),(1374,3449173),(1375,210474592166844174227206209548),(1376,115465033918161135642271766),(1377,16711868617),(1378,140203706245310),(1379,235303877951548),(1380,8191327264457543041159),(1381,1855536379099062297),(1382,102266461036706),(1383,89466598545457872397262889),(1384,11363577185613537116185),(1385,7379386762146062336052),(1387,3023207),(1388,1116976830227316788),(1389,4237628892841728784718650398397364100928061484),(1390,8855126288044705611828),(1391,1855536379099480096),(1392,262470492037476332793191841836),(1393,117110606307475),(1394,136903425654868),(1395,1531270608053510173),(1396,104465886789779),(1397,7379269648765816537155),(1398,3416373),(1399,37782510923150869070585881),(1400,4612068869479248314397),(1401,119310501748822),(1402,119307279974472),(1403,29319661241973535297241117),(1404,972895731106521223),(1405,100617059377302),(1406,3579051200253008281620),(1407,3514709),(1408,127005875339414),(1409,123709488152729),(1410,3383655),(1411,572010485097414688),(1412,1261090910469521416),(1413,9335052421375286984858),(1414,7010483406423381401742),(1415,84122707067016),(1416,1008923426667438233),(1417,215423631761244696245591810068),(1418,115465033918152339079282710),(1419,84122774044758),(1420,8855405539813670256793),(1421,9371909852130196578344),(1422,3121461),(1423,4612235486722340921369),(1424,169882936098876),(1425,136903559970902),(1426,972895731307806868),(1427,972894631594893460),(1428,29319919505397767626555414),(1429,972888030699503761),(1430,16711868569),(1431,68010121106633660036661453),(1432,15168315597),(1433,8855455092055700259016),(1434,1139529467276443853),(1435,972878135564640392),(1436,136903425769556),(1437,1135031363059392648),(1438,9298118379386046562428),(1439,628941247698974383220416757902),(1440,124259109773476),(1441,1017933926738911410),(1442,16711852233),(1443,102770058244431842166153236),(1445,2271904730338006202848682145497134),(1446,15839543333),(1447,3449175),(1448,14093884496543895789647),(1449,3449161),(1450,2892105),(1451,31435650338658765257310216),(1452,257520848090832965900962103304),(1453,3137847),(1454,1724912745834758182),(1455,886432171481282662989499785299),(1456,562996686692458516),(1457,2150190453584585897409895756611588),(1458,99139259480959275338375193),(1459,15167496261),(1460,262470492258846274375257702404),(1461,1135039062660972740),(1462,1135039062660685957),(1463,226505905651792),(1464,102266460979345),(1465,6896712543703238274698767224774681),(1466,7785431311701242953865),(1467,7748766888976957276835357435682910),(1468,1585320401456832537),(1469,136899399122968),(1470,631421964071222995438324154518),(1472,194072191909948),(1473,4612235510913610252320),(1474,67103426624814250410000526),(1475,1265541735216627734),(1477,1387141674270367780),(1478,100617461989524),(1479,84628017435285879810891796),(1480,12618144956902162448454),(1481,15168209005),(1482,75262347457872778935148598),(1483,2793801),(1484,38388006967742993730805780),(1485,29319919442325929816432660),(1487,10330568516987066195975),(1488,76473745587105729365844137),(1489,1396149973036736550),(1490,12148162733),(1491,1148542164491976882),(1492,240188780329932554224498057238),(1493,104466222547097),(1494,1017934476562047109),(1495,1126024165952250003),(1496,10330559500991047294984),(1497,210562987049040),(1498,12282380438),(1499,26297272838395678129823769),(1500,138555176239228),(1501,23021427557449725640560391647783946222947093774489),(1502,32039854985043498058162180),(1503,15200689136018263826505),(1504,4612172460518827065376),(1505,1270067325613342747),(1506,4612235516961259929620),(1507,1540282755446382662),(1508,1585329197751541792),(1509,1531271707766464537),(1510,4612235510914549776416),(1511,188572754493472),(1512,1148555905367113890),(1513,67704458133929598107951157),(1514,3121433),(1515,3514697),(1516,16711753881),(1517,4868332964281059952614886513688712),(1518,7748727289405614060789395989651518),(1519,314470925933356879279032705049),(1520,4612235510914549940284),(1521,193528073035808),(1522,1337586683192967176),(1523,8338666980383270805524),(1524,186925231808532),(1525,14021056788617746677780),(1526,4612068857384620294164),(1527,14647012062339038109700),(1529,911223011752229724297393152017),(1530,4685909891720541683732),(1531,208915598770259),(1532,1012719580152844817852717539348),(1533,208919893876858),(1534,10330613552982870114321),(1535,720660062952104071),(1536,277331515939624790701357154348),(1537,103365905481791),(1538,819738700769837077),(1539,103366375415972),(1540,14942245541958624911366),(1541,15975348768584749072392),(1542,279796513545776008663348224020),(1543,10810300992229699100713),(1544,972865490711134229),(1545,945843015431082545411668156465),(1546,99136086609449551411879944),(1547,99136086609449551411879961),(1548,819708462119526425),(1549,846776245681176689),(1550,21103644608692609047026881622398394412),(1551,69822476692270190467137681),(1552,999887088206897294),(1553,139654687866992),(1554,124830778394160510945468503),(1555,123314603042287727034376258),(1556,999917878962200726),(1557,9298240004068273201285),(1558,99135717629532080812924953),(1559,132506655056079),(1560,89464679944432381115809817),(1561,2535556245424471096730552237522982),(1562,279807698175895012607363776544),(1563,34156139369260888378179616),(1564,1143983581094486041),(1565,16711950537),(1566,215419702752330945951726510088),(1567,900803494062653461),(1568,103366375415941),(1569,9372026980363782439110),(1570,11363577184513824161817),(1571,1080925488924532757),(1572,3481929),(1573,977398229745705124),(1574,99136086609449551411879943),(1575,900799097895395409),(1576,1139548159443697837),(1577,154487893917728),(1578,3579028655863706583048),(1579,139103388934308),(1580,226505905651744),(1581,18740379517029239962648584),(1582,1531270608053706825),(1584,138555176222832),(1585,103366375375008),(1586,136901412503606),(1587,13208364209916567248966),(1588,124259109470341),(1589,3136315805293932101652),(1590,15237402456538739040278),(1591,154487088627732),(1592,16711868629),(1593,124825649627337670324174870),(1594,1531271707766267929),(1595,99136086640974748803276808),(1596,4686035991410395021332),(1597,124825649627337669183201321),(1598,14093884496544566927454),(1599,314474553079809160784370073648),(1600,3137895),(1601,15503769766),(1602,631419243840446821342454792354),(1603,12581147876616525348872),(1604,8523409190731657134287),(1605,1013430327178879174),(1606,1117010917370028164),(1607,10330856742414945779720),(1608,208922309795900),(1609,423386199433068564),(1610,972869339471618183),(1611,38388006841633956014825497),(1612,314470925933311842184455307286),(1614,9150431837907345137798),(1615,10330361346456203501573),(1616,1540282755445891091),(1617,124825428261900238379884582),(1618,841831266384576189692098322438),(1619,972865490711134341),(1620,172884213875445638383925584918761343156265),(1621,7342691439533838475398),(1622,3800421139085892173844),(1623,7969808689242353901701),(1624,968391031363379333),(1625,140200014921894),(1626,1013431976379195542),(1627,124257968619629),(1628,8855473099851636269140),(1629,1035945576267300947),(1630,186926976639058),(1631,127008760733831),(1632,7969952822025031950489),(1633,38388006967749042185568304),(1634,124255820914821),(1635,8080529691580225044625),(1636,124807187701924),(1637,16644841596),(1638,8302012218752780910734),(1639,124806717800596),(1640,15905955972),(1641,108203546837467422681391177),(1642,1301576577401798660),(1643,886442145340542829720847048774),(1644,628933990896997336276363714585),(1645,108202919607636519171989542),(1646,8191210148874247389329),(1647,7674638256168252801159),(1649,8302007728900404772999),(1650,8523368653936024158343),(1651,1720444885033271343),(1652,1148555358832672879),(1653,1117016417478811854),(1654,999899734335553686),(1655,140200014946454),(1656,9298239956233342033961),(1657,16644841598),(1658,6494006103054195196039),(1659,4686035992510107975700),(1660,38388006850642804537008153),(1661,116558434312327),(1662,104465887043719),(1663,5172633488774476053746941877870742),(1664,132506319429833),(1665,139100905914530),(1666,138551150149807),(1667,846771298818588721),(1668,7969952822022145908869),(1669,12282282137),(1670,4686035992510107918365),(1671,1720444885033402430),(1672,136351925542928),(1674,123324527485173324740878398),(1675,1396149973036507155),(1676,14429905074),(1677,14429905077),(1678,136353871732790),(1679,1585336894333083680),(1680,279808000370424893023302664236),(1681,15503646772),(1682,8191210140627239051399),(1683,614085361879020634692341866628),(1684,94569006997636),(1685,108202698242201285109932073),(1686,65289669037080275546341511),(1687,136354408882380),(1688,7859209291242790887558),(1689,8523368657784918974599),(1690,1085478021853487239),(1691,1585329197751574560),(1692,10330505466592283009046),(1693,999919528229519510),(1694,983009018435182895615164186628),(1696,4649056922774018572332),(1697,25502392427),(1698,208915598377019),(1699,208915598368797),(1700,136353871487108),(1701,1720444884831576111),(1702,14093884498192760496175),(1703,1720444882952527919),(1704,104466222415921),(1705,103366375415956),(1706,999917329072070806),(1707,1396146124343336982),(1708,115457101809203891151839319),(1709,13208337187768711176199),(1710,10330559509787811454981),(1711,103915996545052),(1712,139100503318676),(1713,139100503318692),(1714,210015244607582),(1715,1720444882952609847),(1716,130857387614409),(1717,990910129817288852),(1718,99135754491495030974652441),(1719,123709488275639),(1720,10330505466592283009044),(1721,10920940888539839766533),(1722,1072144329443128163047143702532),(1723,10367538570177045381128),(1724,257506036793989630105254789128),(1725,132506654777517),(1726,76170591758970140204089492),(1727,8892262985418631422092),(1728,8043748802220925706402),(1729,13023730101353877544982),(1730,314474552969070140200504148036),(1731,31435650401713008532815880),(1732,208919893893245),(1733,1148548762098712766),(1734,74961592143371466979074180),(1735,7969961829224622252167),(1736,999917329072046230),(1737,10921224649951181832200),(1738,186923084324932),(1739,9150557956290641444996),(1740,589329282504815960586918092969),(1741,89464311009554755215458329),(1742,12655038453846345703497),(1743,7261652348774667755357265938145318),(1744,999917878961037335),(1745,8523368657784785150088),(1746,1117025213370474697),(1747,1396163716931960851),(1748,262463237633895815541051154436),(1749,4686035998007800332320),(1750,122408425186410819356295234),(1751,119688342092277903713206338),(1752,1121517267924459668),(1753,140202162446514),(1754,257506036793998641153001570312),(1755,132503634845858),(1756,123704857116804),(1757,14462706768234515324934),(1758,34155733495824480477560849),(1759,136349105791001),(1760,15385147574503101579341),(1761,279807698323500492044639010848),(1762,586817734613034031751610236945),(1763,1540353673946349590),(1764,972895731106570441),(1765,8523413684433464918150),(1766,80273342496881),(1767,972891882211819653),(1768,972894630655205523),(1769,208919893876844),(1770,3579091735399373209620),(1771,1860091657988292718),(1772,69823657410009289765077124),(1773,4686022494356415168544),(1774,1720444885033402462),(1775,7674638264415596716172),(1776,1144046262788169902),(1777,1531270608053313561),(1778,124826276857168573564903465),(1779,6653437518339196800118881595760708),(1780,3456759802610970293228846808983953707041439748),(1781,38387453493361538668937248),(1782,7674638256168252850309),(1783,999917328870719671),(1784,1148538315999994054),(1785,948337334247777023381773557768),(1786,1076486768202145926),(1788,1585329197751713865),(1789,38388006967749042185756752),(1790,7969898762884168753285),(1791,9335065929974743072916),(1792,9335065929974743187652),(1793,37782510914157413711216669),(1794,1035941177416278153),(1795,1540298698834763798),(1797,1585336894332985417),(1798,136903425753172),(1799,37782510954692559136620573),(1801,7969808679346279424133),(1802,81304430810679363213336642),(1803,7969961814377993674887),(1804,111225344855152483302244369),(1805,15089778950056423038980),(1806,106692389562949686304423974),(1807,124255820685381),(1808,69521204589670402100478086),(1809,732948758678933967724783665156),(1810,65288193085858804795580456),(1811,972888031169290375),(1812,118757524643975),(1813,13208377720165357969481),(1814,1040435979809603719),(1815,34156213156237183216386080),(1816,972865490711117959),(1817,38387453493361539138453526),(1818,37782510954693659118010390),(1819,132504910110884),(1820,11363757328498919055401),(1821,99136086609449551411879953),(1822,127008022798471),(1823,314466089639593433929370247185),(1824,136899466231880),(1825,8523413693230765957263),(1827,15839584420),(1828,99135754491495030840434713),(1829,15839584452),(1830,15503753325),(1831,1711494860383404101),(1832,65289853477487868126593156),(1833,117110136520837),(1834,972895731307823254),(1836,12618036868861838041110),(1837,8486358058453056209064),(1838,136905171460193),(1839,1080948033342980228),(1840,465523892125557326400555437718122614956036),(1841,31435871731111196889497625),(1842,7969961813278951940243),(1843,855787295776981137),(1844,99136086640974748669124625),(1845,15200585535083281694728),(1846,436899197472735254),(1847,37783101264009320020279328),(1848,12617964804669589348377),(1849,137454457340082),(1850,1387141674270367764),(1851,990910679573217413),(1854,1585320400517308441),(1855,887312492832915590),(1856,84628017354219986402648089),(1857,1531270607113789465),(1858,72543519075629089309253764),(1859,136349710737540),(1860,1013427024415588488),(1861,14315015698960621871108),(1862,103366241099924),(1863,11363577188362316300317),(1864,1017921280006226052),(1865,108207346853236357722587203),(1866,118757524684948),(1867,76775645023140106882039943),(1868,1787953244006555652),(1869,972895731106570390),(1870,1013428675696337044),(1871,314474553079782138635239276582),(1872,14295670917),(1873,9335178526013210984613),(1874,1855516035382657044),(1875,140204377366732),(1876,972894631594926228),(1877,896314743211597958),(1878,999917328870719623),(1879,1013428677710028948),(1880,999917878962176135),(1881,1121518367436087431),(1882,92919001415815),(1884,8523413694331284504783),(1885,15905980557),(1886,2109586025132282222282367259844616),(1887,8523242539399945330833),(1888,108203030288100962167283753),(1889,1035932929870848134),(1890,138552828133500),(1891,986407079945396372),(1892,3579060206902842753046),(1893,1116971878934913053),(1894,972894630990479507),(1895,15503753380),(1896,30830486416546749686530052),(1897,120411020517526),(1898,1932061834005872648),(1899,1135039063399170237),(1900,9335137987568781041812),(1901,194072191590460),(1902,12986944728737727979552),(1903,1148555359436914863),(1904,8818579599613347905704),(1906,4685909891720541372436),(1907,314470925933311839435676106760),(1908,959366238378950809),(1909,945897415875457571913424764975),(1910,1144046262788145329),(1911,69521167687169556727668870),(1912,2576128490155799620174094440783916),(1915,4686036005155297280032),(1916,15089819494550180372486),(1917,959366236768223379),(1918,1013429776953188487),(1919,8376949633909195151582347344945156),(1920,846777346602246292),(1921,7600914342913118437519),(1922,1711436586065240093),(1923,1711437685778194461),(1924,571993285661066193087746924678),(1925,5030592243528567605032049909596305),(1926,3210116292387920879638),(1927,119311306506264),(1928,131957436235919),(1929,1585329197751148561),(1930,31132533327436932286980103),(1931,10330613552982870097937),(1932,63473212974262819592171896764212158518),(1933,34155991763769906499420168),(1934,116010624778388),(1935,591805162583386717836973244550),(1936,436899197473046560),(1937,118211795820692),(1938,8523413693230765883526),(1939,60452784995845011189923974),(1940,1017930077441392789),(1941,15237506058024618049574),(1942,8338666993577611968597),(1943,2576175538829833561149506041954362),(1944,14093884498193632993367),(1945,990909030104375444),(1946,7707625168553632251807081982967837),(1947,136905304817776),(1948,13208337187766832341039),(1949,15839584325),(1950,237502901207100),(1951,1080973868241920017),(1952,56494725401866776300593047678700650502),(1953,13577312602188096593959),(1954,1139534415213011140),(1955,61147003104704681136571173945312116802),(1956,314473646385412920766806753312),(1958,999917878961578119),(1959,1040455223477985427),(1960,1720444884026613847),(1962,2576128491667288936085707345477676),(1963,1022438075987951764),(1964,1121515609998917656),(1965,252559716987521837668862312452),(1966,4686035973815121715225),(1967,8523395679932774629508),(1968,1085498366040055973),(1969,111225344864159682557190192),(1970,3579078225700204052500),(1971,111225787599515054718165033),(1972,262470492037476332790507159556),(1973,1022632168259496368033604354070),(1974,115154243070420634778779670),(1975,116551789518869),(1976,14161494171),(1977,968389931113570457),(1978,1139534415213011077),(1979,2804229396311583113222),(1980,15101132872),(1981,119687567288493311217205314),(1982,98966248267911),(1983,77078245444448234050519202),(1984,815247201408401556),(1985,262470492295739760873408970758),(1986,8117526774614708363397),(1987,1071983720074371111),(1988,11437373172956055117849),(1989,7969952809929397239961),(1990,130857387704455),(1991,69294386217543248529812264674453372978),(1992,1040453574143393927),(1993,38388006895679902000422967),(1994,103366240968851),(1995,11437445230550093045801),(1996,84627943648308485461057558),(1997,1531353626684596244),(1998,309519165997544756919495245870),(1999,2231322579062905063612209149960214),(2000,999917324843245639),(2001,1013427024415490181),(2002,34155954825252360547803204),(2003,15237433991081509568537),(2004,2150098843603716459575852614696964),(2005,89464680084040121072164881),(2006,1540282755446136851),(2007,7969952794534355320979),(2008,819750800968704151),(2010,140200014921751),(2011,16107044936),(2012,968361891083747464),(2013,1472713363241877508),(2014,968378385771577497),(2015,89464347903039054343864345),(2017,3579091736499086163988),(2018,15089828501747556081668),(2019,517249969098023311461261407400700556984364),(2020,1139537711398584407),(2021,14093884498193834369118),(2022,172884213875453066930966378410120191664183),(2023,13577312605488242360365),(2024,12101532538946816909380),(2025,8855419053362740609158),(2026,1035927981531652233),(2027,13208422760010325221414),(2028,8523350635138126258308),(2029,1022569908321486752808014635049),(2030,62871559003799853940744334),(2031,111225344837124888371527727),(2032,14647106643980540108804),(2033,13208337187768711503919),(2034,7969930299079092658311),(2036,999917328065257622),(2037,8191322758105713942663),(2038,108202919607636518232317959),(2039,115465033918169381509677135),(2040,25692699063457092894621713),(2041,10330361342607443001351),(2042,846840451219166216171825692679),(2043,1657456611449176144),(2044,1000345016090395721732169203716),(2045,15089819494548301324294),(2046,1071983720075501775),(2047,83568588398613),(2048,421971238626495623837783361260723659489286),(2049,9371513490831961399346),(2050,118209782268051),(2051,7305658333200229924999),(2052,2576168111189302646917832766595093),(2053,6896712543703238274698767224741908),(2055,8302025743299115630788),(2056,14610330271413866733609),(2057,1148518522240155798),(2058,77078245372382394145046678),(2059,1080990367828746281),(2060,11363433064927097757716),(2061,140203907670182),(2062,99135754523020228232028167),(2063,108202919607636518030991401),(2064,12282405017),(2066,1035947774888738918),(2067,10804756496),(2068,10805313564),(2069,1008889885857849365),(2070,1143997876692230165),(2073,1143983580289343509),(2074,96768634462344),(2075,1130507972356915350),(2076,1878069768117198884),(2077,1080982121559269529),(2078,10330559509787341668357),(2080,5030631860632213307409691374157956),(2081,11363433067675876753413),(2082,8855247886883912065045),(2083,103366375415977),(2084,127006747828393),(2085,7416311777694326096007),(2086,99135754491495030840303621),(2087,9150598469993240928328),(2088,127007083323527),(2089,900773256620154905),(2090,111225344837137533896097839),(2091,34155954870289456265691158),(2093,990909029164548244),(2094,8191210140627239084179),(2095,110512261333137),(2096,99517145038984),(2097,14093884496544566591535),(2098,136904633729126),(2099,8191286718314249896081),(2100,1139547059999383758),(2101,693309293558915852772340604950),(2102,4685909891720541290516),(2103,136351724003460),(2104,1035883995092918293),(2105,136349643087893),(2106,314473646385417427662821318694),(2107,34156213156237181068771345),(2108,812122821762973230237036380165),(2109,314473646385417427662821318697),(2110,10330505474288394600455),(2111,93095995991375742052483092),(2112,1085494518957334694),(2113,3023159),(2114,1035911484024725525),(2115,2292093043198753985496359578574870),(2116,1116985626589282441),(2117,69521204585161854402232454),(2118,1148540513009492114),(2119,1139547051676917847),(2120,1013428674756812935),(2121,1116984526607818884),(2122,170979897286676),(2123,756658066396815385),(2124,1135039063399112876),(2127,1144014920800567422),(2128,26297272802364132197343252),(2129,4259615216634763967248433322393708887756169260),(2130,16980574304),(2131,631424986754742959875395158166),(2132,41210936202299091414385775524594262164),(2133,124809201172684),(2134,9371513511722682327090),(2135,65289927318511757412171910),(2136,10330505465492771381255),(2137,1080947480969519125),(2138,1143998428126150782),(2139,7342628397935618048132),(2140,99517145071778),(2141,12618613329614141186070),(2142,1035927981732978822),(2143,1076464776828543126),(2144,1396207697397170198),(2145,1135007721545826428),(2146,9298239987572444135557),(2147,419274401176599498545831742355587631128601),(2148,123708950913159),(2149,684615866931126296),(2150,92919739588744),(2151,136347830951989),(2152,9187478468785342161058),(2153,1391626030229389320),(2154,9187455922190305001496),(2155,127007888842916),(2156,62568921720526574835605640),(2157,1139534964834541732),(2158,571978473257269585834351525910),(2159,2068969201561778894193766430818310),(2160,1891581668591591450),(2161,14905446626656480772125),(2162,1387141674538803220),(2163,1022608294668062850242652594198),(2164,124830113842983000930181145),(2165,628936410593486642433630388240),(2166,1265573624208236576),(2167,1855552871975280672),(2168,119861063303365),(2170,7748727257969004527485739950465046),(2172,136342998818837),(2173,421967749017621098016838501415330152333316),(2174,99136086532888357612363801),(2175,11363757328497979400217),(2176,104465886683271),(2177,1540300897656692758),(2178,11437553313092724973609),(2179,7674566190327542120583),(2180,1139531116745236676),(2181,14429904948),(2182,1117002668414541833),(2183,767592648161374726387134816306),(2184,959370086871089305),(2186,3800421132487614603289),(2187,810731505945059460),(2188,8191250689517230932103),(2189,1035911484024823841),(2190,1585320400316342304),(2191,1080925489729904665),(2192,16912449560),(2194,7637681711578803675270),(2195,136905238364334),(2196,172882219891435472147105185094641662697513),(2197,129756533653668),(2198,1062973770028130437),(2199,812186592599899358982828531782),(2200,15089733919008555704326),(2201,959381083329708168),(2202,14295834787),(2203,8227819876156455968841),(2204,972891882211803271),(2205,8052963389933746529860423050739716),(2206,9298240004068071538852),(2207,8781690634858846077128),(2208,13577884560991651110985),(2209,8117549295912521187534),(2210,999917328065019987),(2211,12545173125540996358164),(2212,10330559516384881221654),(2213,38388006895683748143300637),(2214,37783433305411991298613273),(2215,111225344864155832655675433),(2216,100617462005910),(2218,571996610428615742775113351303),(2219,540419908405385789073630399235132445892629),(2220,8781690634856698331304),(2221,7342659925882862485639),(2223,5111761503278687556086030524661928),(2224,1589817399853654021),(2225,129756667912356),(2226,3837386685925652897799),(2227,8301971678658546483336),(2228,999917878962077875),(2229,67103352950414751847989380),(2230,911223011752229737491532685329),(2231,8191250689517230866567),(2232,186922681139219),(2237,14093884498193834295375),(2238,170158797070203461017491916287379673071620),(2239,7969952822025367265413),(2240,140200014946439),(2242,7895967656007152246870),(2243,14499438108649850052614),(2244,7674750846158937096327),(2245,208915598696508),(2247,8523332621290379026567),(2248,1711436585461194781),(2249,76776087821557967581749410),(2250,812186592599899355134134648836),(2251,122609976647877),(2252,1080994216388567221),(2253,129660430370400029389332505),(2255,2576128492272046993798201285656620),(2256,14020088513045104664603),(2257,968391031363133587),(2258,29319587400947447055491097),(2259,980554901272097694701622673440),(2260,7674638256168252833927),(2261,2150175607069896720337866682720260),(2262,12138453053641413148710),(2263,2292184663154700393794776561139737),(2265,87045352421553790716674057),(2266,3062407236757427003399),(2267,37554342147982323956751290309899255888),(2268,1589817401732931613),(2269,8117526774611486359576),(2271,1144046262788145343),(2272,118761685459080),(2273,71334740884036637108084869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27fc134817101d1 0x5c607385890b06 0x1a7c03c851703c9 0x400a0b8c9f102e2) (w 0x39c0b880e905fa 0x3b420b8c6db13e2 0x39c4252910f060a 0x290443b8a13207a)) (q (w 0x1484414881f0f0a 0x4dc27f861f212a 0x9a61f08ece83cb 0xf84306873d16d5) (w 0xc1603c84ff0a36 0x1834535877312f1 0x288426a85ff0382 0x1e428b80e7066e))) (q (q (w 0x27fc2c489cf02e2 0x1a7e4f886db0b0e 0x2ccc77682c521d5 0xdcc2368075092a) (w 0x25e41ff83050976 0x2d4c43c860d14d6 0x211442388491566 0x16244ff89cf0d3e)) (q (w 0x145c07383370b0e 0x5c44b089f100f2 0xc1639e8a210db6 0x104c06f81950ff1) (w 0x39c436186e31da2 0x2274147903d1426 0x170c3ef87851482 0x207c57f81c50b7e)))) (q (q (q (w 0x147c6358c931052 0x27fc2c68431205a 0xcdc4be861f0e7e 0xec27f85171432) (w 0x288436d831500f2 0x23bc4f881370e7a 0x5c44b080e7060a 0xbf480189f081bf)) (q (w 0x37e07380df01d2 0x289a0b8cc3902f1 0x39c17e8735215a 0xa3e59680de832b) (w 0x41245d080311675 0x2882182c60d1fb2 0x21e453586b307fe 0x5e479d87811892))) (q (q (w 0xc144b08077136e 0x65407480df0a2e 0x242c0e2902d139e 0xa3c477873f13fe) (w 0xcca06fc0df1586 0x435a0cac30b023a 0xa3e06f89e10652 0x1dc09b8c39116d)) (q (w 0x135436d858111de 0x278431f873f13fe 0xf8414789cf01be 0x2f02209ca2101ce) (w 0x194c48581c5070a 0x23bc194860d0c2e 0x135439a8a270a4e 0x37c4f0873f13fe))))) (q (q (q (q (w 0xa3e14789cf1442 0x3e0411682d904c5 0x1b6c297828f01d2 0xca44a2841312c2) (w 0xa3e39e80df13c2 0x44f475c8273224d 0x1424194860d14d6 0x37c4f085670e7a)) (q (w 0xa3e14789f10e6a 0x104e28485670a65 0x37c194828f1d9d 0xfdc76b8c4a81bf) (w 0xa3e30686171d9e 0x42cc4ed446d840e 0x161e39580de892b 0x1ca234fce5f0311))) (q (q (w 0x2f82361c60d16da 0x20dc456471f8dc2 0x185c33681f10e22 0x1b7c329860d1cba) (w 0x293c2e280e705fa 0x1c8626a86df0b8a 0x1ca61e782c70d59 0x1c8606f90cb0e41)) (q (w 0x1eac36d8aad151d 0x22944558ab31096 0x392c33683e10e22 0x1b7c2e286531cba) (w 0x146c01380489043 0x29045368abd1f5a 0x1bec024c8931132 0x2d1446e84ff1732)))) (q (q (q (w 0x1b7c2e280e711b6 0x81c625483781be 0x1b6c39080e91073 0x208441b8f9311ba) (w 0x208606f80e706f2 0x1acc437c7071dad 0x81c41c83f70c2e 0x23843068e5d2092)) (q (w 0x1ace46e86db0af2 0x31c446f872b0e41 0x15e44708b4511b6 0x23b45bd88dd0db6) (w 0x237c35980e91f92 0x3d7a359c8dd18e2 0x69448b47218bd6 0x39745b68bd90ee6))) (q (q (w 0xc4c7e341a58c1a 0x1b6c39e86c29073 0x309444948918e6a 0x37c44880e91e0e) (w 0x277c47d89d10e56 0x237441989d30e6a 0x1aca451c8dd165a 0x165a359c8a30a4e)) (q (w 0x1bfc5f088930d36 0x3e4c1eb88371042 0x1cac06f86df0b8a 0x1cd476280e711be) (w 0x1222cbc6b30a2e 0x3e4c2e28b9909fe 0x17c40e881a48093 0x1cac34c85170e6a)))))) (q (q (q (q (q (w 0x27aa0d2c5970d66 0x1cac06f8f930e7a 0x3b1407381a507ae 0x69635985170e6a) (w 0x20cc2cbc73d13f1 0x1cfc470482196f6 0x310c3b98d98906f 0x2f6448b81d108ce)) (q (w 0x20dc419860d16da 0x145c39a88210d32 0x69639581a50d66 0x4fa410c6c30db5) (w 0x20840744047808e 0x20863a48dba827f 0xbf41a08047067d 0x20de0ea81bc808f))) (q (q (w 0x154c31682c51e4e 0x449c77691bf0aaa 0x1cac48b84671886 0x183471e8e5d16da) (w 0x1acc39f88e10a2e 0x69436d85710e6a 0x6960d28b2d0e7a 0x2382316c1510dd1)) (q (w 0x1ace36d85750ada 0x183439e8bbb22bd 0x69407383370b12 0x238435985170dee) (w 0x274a359c73f0db6 0x1acc39f88e10a4e 0x7be0f789d28d67 0xd12359c6b31501)))) (q (q (q (w 0xcdc4be83411b52 0x18b63168dd89147 0x45f245dd0af01d1 0x251619b897d0706) (w 0x18b631681471bb1 0x329c0c4811b1b99 0x14240e8814d0252 0x1b6c2c08e0c8253)) (q (w 0x145c39a8ec49333 0x26665968999149f 0x1cf43068bbb1cb9 0x1bdc2f880e7066e) (w 0x160459681a50b12 0x266636d89990d66 0xfdc1fd84f719bd 0xb1c4578e4b1096))) (q (q (w 0x3cc463f86531156 0x19b42f885c50586 0x14f472e8f1f197e 0x183407383370862) (w 0x234431f84d50d32 0x161c35981a51332 0x266439a88ed16f6 0x161a161c99911ba)) (q (w 0xb0c03c88ed1f26 0xb0e4cc86b301ce 0xfee21185e912dd 0x17c439a8c710b6d) (w 0x266416188df0d66 0x1b7c8db837289ef 0x19b430688ed12f2 0x39c19b873511d2))))) (q (q (q (q (w 0x234431f84d50862 0x37c3598e5d034a 0x22be4cc88e90e56 0x3ae487885a107b1) (w 0x104c6d88bad22aa 0x39c19b8f0f0a12 0x39fa1ecc60d034a 0x6f472583cd1956)) (q (w 0x46fc16281bf0ca6 0xdcc2aa855314f2 0x37c36f84230852 0x1cac36d88ed12f2) (w 0x13dc1ec88af0e6a 0x135431f8e5d0cda 0x1acc073833711d2 0x10c446781a511a2))) (q (q (w 0x1cf44cc82c311be 0x19b41f08d848587 0x1bec3298e5d1c96 0xf5c07384ff0092) (w 0x1cac06f86df0586 0x1acc4cc873511da 0xf644da88de87b3 0xb0c46d81a5066e)) (q (w 0x23720d2c99901ce 0xb0c46d81a5168a 0x1d7476741a59332 0xf6665f8ce48587) (w 0x73c7148e130d3d 0x154e615872089ef 0x2f1211cc2391909 0x2c23b4555820e)))) (q (q (q (w 0x168687490ee88ef 0x35406782950161 0x1a7e0088fd2852b 0x1a7a359c5bd12dd) (w 0x9ec8ac469f802a 0x11ac73988510ca2 0x183437489170616 0x1c86073833712f2)) (q (w 0x36bc40886751bd5 0x208e08388228ebb 0x1a1a161c60d0585 0xa3a428c2d30386) (w 0x3a439e873503e2 0x1dcc31848af8db6 0x44ec32c47738c66 0x2e3c1cf86c90206))) (q (q (w 0xd141a18da70b92 0x290443b878310fe 0x1eb43da87b7148e 0x25f43b9821504a6) (w 0xed409b853d066e 0x754306863f00ee 0x18fc4578851117e 0x1cf44fc89f500ee)) (q (w 0x15f44e081a5026e 0x39c39580df11fe 0x11b44aa48518db6 0x3a439e86db10a2) (w 0x11b436d48518e6a 0x23fa236c0e90e7a 0x112472586530aaa 0x183409f90511b96))))))) (q (q (q (q (q (q (w 0x13fc073873d066e 0x163439580df0dbe 0xec36d81a502ca 0x14f442881ef13a6) (w 0x201c81481bc915f 0xf840f280f5020e 0x32fc02a8e9708b2 0x8f47d883731bc2)) (q (w 0x4fc12e895522b2 0x1cf407883370c1a 0x7bc4e9872b0862 0x594428858d01ce) (w 0x3a429e86db034a 0x3b5c19a413f915e 0x84479482c30c2e 0x25e42a784290e42))) (q (q (w 0xc1439a872b0587 0x278c2b385710c1a 0x1b6c0738337027e 0x4fe39f80e90e7a) (w 0x39c19b82c30b19 0x17c436d81a502ca 0x1cac306873d027e 0x1dca161c0e90e6a)) (q (w 0x21fc0ea87b71b26 0x3e744ce86a9117a 0x37741d085c70b82 0x135431f871310aa) (w 0x27ac36f81f11be6 0xb0c2b38941051e 0x1cac39a866d01be 0x91403b860d1cba)))) (q (q (q (w 0x694073833712fa 0x10c409f85f10db6 0xb0a182c0e90e7a 0x10c436d89530ace) (w 0x2dcc3f14305860a 0x1b7c77b87150cea 0x171c2e0846486e7 0x249437d865706e6)) (q (w 0x2acc5258a6d00ca 0x213c42288430f0a 0xcdc4be85ff1706 0x3a2032c6df09aa) (w 0xc1439a846d1122 0x163439a846c860b 0x6940b283050a7a 0x10c409f85f10db6))) (q (q (w 0x1dc1ff890486e7 0x210c4398b7911e6 0x37c2e290e91002 0x4fc182873d0e56) (w 0xc1607381a506e6 0x11da1b9cf3f1185 0xa3c36143ff8022 0xa3e07486db040e)) (q (w 0x11b676285711399 0x1bea23bc30507ad 0x210c5bc86ff12ee 0x23641d090e91126) (w 0x4fc2c385c50dbe 0x26fa2a7c0e7034a 0xa3a2c6c57d0ace 0xa3e23b86f70d32))))) (q (q (q (q (w 0xc142a7858d0586 0x466c56342c38db6 0x1bec49087128d87 0xcdc4be889d1156) (w 0x34dc80547218dbe 0x1c843c18aff1096 0x171c2e086c306fe 0x1cac06f86df1dee)) (q (w 0x23f44a98107038a 0xb0c2b889d113ce 0x1b6c182858d08ee 0x397433680e7034a) (w 0x4fe09f854f051e 0x1f4c6ae8ffb1a79 0x1c82147c33712fa 0x207c5368aff10aa))) (q (q (w 0x253c2b889528587 0x9fc34580de88ef 0x19b4073835510aa 0x26f42b889d08a9f) (w 0x1cd423646c38b1a 0x1b6c182813f0a2e 0x1f8e2be89cc8e43 0x1b6c390873513be)) (q (w 0x11b209fc13f060a 0x166c34f43058fc6 0x16b42d9869e88db 0xd0c5248f988e43) (w 0x25f43de8fa917de 0x21da3f1c2fd066e 0x28fc3e48a47221e 0x1a7a428c2fd176e)))) (q (q (q (w 0x2bfc5e544e789ce 0xd0a43bcad10fa2 0x229c3ef8b4f2176 0x19b42e28f31115a) (w 0xbf44e98e5d0b0e 0xc142be8583027e 0x4dc21887350db6 0xa32448c0e7034a)) (q (w 0xdf43de87fb0c82 0xd0c15788510706 0x255484a90a10c1a 0x2244086864913ea) (w 0x39c17e861f026e 0x1b6c1828583034a 0x190609f84310e6a 0x192636d857111fa))) (q (q (w 0x2bfc44f8e4f0a49 0x7c419087d10ebe 0x43407382fd17ce 0x6942be89d10c1a) (w 0x1b6c1828571027e 0x23f23fdc4310e6a 0x792428c6db0ae2 0x7c4767860d07c2)) (q (w 0x39c09f810d10ee 0x21443248431034a 0x79636d857d11f6 0x5d44e9824910ed) (w 0x4dc3208a590686 0x291c082857d0b06 0x29ec3e887830f92 0x1b6c18282fd03ca)))))) (q (q (q (q (q (w 0x39c09f84310e6a 0x2fa43fd4583834a 0x1f4457f858313a2 0xc140f2810514f6) (w 0x10c436d857d0ae2 0x694073813f05fa 0xd8458f41e58e6a 0x4cc00d80030f16)) (q (w 0x5cc0d881af025e 0x1f443c1879502f2 0xcdc4be8a7b070a 0x4fc08280e705fa) (w 0x17fa2b8c1a5038a 0x212c0bc85250876 0x27340d2878315fe 0x231a2c1c73503ca))) (q (q (w 0x1dc039895f219a 0x7944e681a500c2 0x9a44db46418e6a 0x1f4456881f10c82) (w 0x7142b889df0b06 0x694082873501ce 0x39343804269827e 0x2bc429286c107c2)) (q (w 0x29ec3e88aff020a 0x694073813f05fa 0x160c39f89d28b07 0x9a639a826914fe) (w 0x24b439a87270aa5 0x3d7c2f183bc8aa7 0x1bf43068c2b0ca6 0x1d7c44f83850d32)))) (q (q (q (w 0x37c1fd86df125a 0x1cd453f8a7b0aa6 0x69409f80e705fa 0x9a439f89e30b2e) (w 0x15e42b389e287f7 0x27ba1fdc26907f6 0x31c41fd87350ae2 0x1cd4484426984d2)) (q (w 0x3c5c3bf8f1287f7 0x5e403990268aa7 0xf430b45838382 0x18340f2813f062a) (w 0x1b7c329874c807b 0x39c17e80df007a 0x6940868e5d0c1a 0x160c1e7403d827e))) (q (q (w 0x1f448df8eed0f06 0xde448b832108ce 0x2f9c4fb8b6d03e2 0x1cac06f803d0dbe) (w 0x1cd407382fd021a 0x794638813f07f6 0x23ec72e860d034a 0x79447c873d18e2)) (q (w 0x1cfc47f403d84d2 0xf6134803d01bf 0xf601e826911f9 0x161a134c73f13e9) (w 0x79439f89c10b42 0x160e07381a5007a 0x161c87485c515bd 0x190601e81a501ce))))) (q (q (q (q (w 0x2552324c58309aa 0xe0c3b847018e7e 0x2bb45368e750a9e 0x461c0b9877d0ef6) (w 0x32fc11382650f4e 0xabc79286310082 0x187c7c48343042a 0x4fc17e833712fa)) (q (w 0xf409b853d03ca 0x99630680e7034a 0x1f5c5768a7b01bd 0x3c407382fd04ca) (w 0x192438081a50d32 0x37e3248269027e 0x25342838bc30e9d 0x1e3458981f721f6))) (q (q (w 0x25f43de87c122ae 0xd0c10b8a41066e 0x99617e8137148e 0x3512134d14104d1) (w 0x9a4132854f86fa 0x292c43c8a7b1c72 0x1df43bd878115da 0x37c03b863f02ee)) (q (w 0xf409b82fd0b06 0x4fc34c80e7034a 0x4148698a7a81bf 0x43a42e28b6e84cb) (w 0xf4073858709aa 0x29ec47f4269834a 0x8541a187d715da 0x4fc17e873f0ee6)))) (q (q (q (w 0xf409b853d03ca 0x1c2c30680e7034a 0x70434c82690b0e 0x414c0d2403d81be) (w 0x1cfc4e040e783ca 0x79406f80e7027f 0x1d6c320403d807a 0x273453f84d5034a)) (q (w 0xf639a81e5007a 0x37e01e873518c1 0x37c2b8803d1209 0x1cfc4fc40df8e7a) (w 0xf606f803d0e7a 0x2a0c0e98dfd1d09 0x55c2ad40df81d2 0x195477840e78a22))) (q (q (w 0x13fc8048b98834b 0x16a429a41e58dbe 0x37b2134c6eb0b5a 0x178c0ce42e385c6) (w 0xbf458f419d8a1e 0x3fc22b8c0e90a1f 0x25422c1c4ff020e 0x435423b857d03ca)) (q (w 0x11de01e8957129e 0x24322c3cbb31f95 0x3ce41c4840b021a 0x3c4c16a81c504de) (w 0x212c37f8f630bfe 0x2acc525885b10f2 0x229445388a91156 0x37ec32b86df0cde)))))))) (q (q (q (q (q (q (q (w 0x13542c385c70c72 0x3a417d842684df 0x3bc44a48d1b1a32 0x1f1c3f3826f14b6) (w 0x161c2e385c11b5a 0x23446fd86570caa 0x254c2b3857512a2 0x11dc538863909aa)) (q (w 0x255c4ac894b0dee 0x256c39f8955007a 0x1cd44af426f8e7a 0x23ca137c26f05ab) (w 0x25821c4c0e90776 0x2192137c26f0e56 0x4bc3af87510f4a 0x3c544b1884f22c2))) (q (q (w 0xbf408684d50bfe 0x1cfc84b8954884f 0x384c08c8dcc88ef 0x71c45984f71c52) (w 0x255439e895b11e6 0xe240e0826f0e7e 0x45aa1c4c47711a2 0x5340438095125e)) (q (w 0x11de01e8e292382 0x253a032c42700c9 0xb1c63144279586 0x13540328e2f1292) (w 0x11dc46884270c72 0x1b7c6ed85bd1636 0x252c39589610cde 0xf44ab890f12b2)))) (q (q (q (w 0x255439e895b04de 0x109a032c3890e7e 0x1b7c4a98b8309aa 0x1cac479896119f2) (w 0x1cfc4aa873d12b6 0x2c6a2d4c3790712 0x1b7c6ed85bd08ee 0x255c48789610cde)) (q (w 0x1cf44ad826f007a 0x1cac1c4873f12aa 0x19603285a911a2 0xf3c31c82c71ec5) (w 0x2c6c1ce8379084e 0x1b7c6ed8a5b1706 0xf44ab89610cde 0x212443c884314da))) (q (q (w 0x19445984db0bfe 0x256c39f89550712 0xada032c72b0e7a 0x23cc32b8655059a) (w 0x37ec7178b831166 0x109c31c84d503aa 0x376c58d85c70b82 0x1cac4b0866f0dbe)) (q (w 0x255c4ac894b00ca 0x255439e895b007a 0x34da032c3890e7e 0x24d471242b79096) (w 0x71c46888b31c52 0x1cfc4aa88f3038a 0x704032895104de 0xe268cb90d0859b))))) (q (q (q (q (w 0x23446e68cb10ae1 0x5340ab894907a2 0x4344758815f126e 0x16f458d88d70a12) (w 0x1bdc48788f31bb6 0xf44ab866f12aa 0x1cac16689610dbe 0x254439e895b0e7e)) (q (w 0x19616a826f00ca 0x38ca137c6c11bb5 0xb362e28137038a 0x17d216ac3fd1649) (w 0x3a52213c4cb0b86 0x355c7ef4477829a 0x16a62f690148ae3 0x5d22f6c5ed20cd))) (q (q (w 0x2572320c06d0212 0x3bc478c406580ca 0x4348054649946a 0x3dec00d874a8dd7) (w 0x2de40d881350262 0x21143ca817302f2 0x41444a82590efa 0x1d3651980e88e03)) (q (w 0x1d6e26986551781 0x46aa185c30b01d1 0x299c62e883f004e 0x210c5598a41155a) (w 0x3c1a3b9c4ff108a 0x3a23c6cfcb14de 0x134422247959882 0x3e2c07444458902)))) (q (q (q (w 0x20a444f8bea8f4f 0x1f9c3cb81b08fcf 0x7fe0ff80e88ff7 0x3a2196c32d01d1) (w 0xcbc07443318662 0xe361c680e8865f 0x3a21c9c39301d1 0xccc07441238246)) (q (w 0xcd619a80e88667 0x4aa093c315024d 0x464074412b862a 0x47608e80e88233) (w 0x3a208fc11f01d1 0x8140744125824a 0xc1e18380e8840b 0x3a21cdc3150735))) (q (q (w 0xc240744327864e 0x81e10380e88613 0x3a2106c20d01d1 0xc5410942118422) (w 0xcae19580e88427 0x3ba41fcc0701d1 0x33bc07440ef862a 0x21de66080e890a3)) (q (w 0x3a2448cc9d01d1 0x5f407448af995e 0x22ce66480e882fb 0x341245fcccf01d1) (w 0x347407448c3862a 0x23466b080e8919f 0x3a246ccd6301d1 0x29d407448f39aa6)))))) (q (q (q (q (q (w 0x24866af80e8921f 0x3a2496ccfd01d1 0x3a3407449359bfa 0x246e48d80e89283) (w 0x3a24a4cee901d1 0x3bec07447558eaa 0x253e65880e89297 0x3a24a8cb8d01d1)) (q (w 0x2c44074493b9276 0x255e73280e892ab 0x3a2365c6cb01d1 0x396c07449599a62) (w 0x257e7c280e892b7 0x3a24b0d02101d1 0x413c074496fa0c2 0x25e618a904492ef))) (q (q (w 0x3a24ccd04701d1 0x444407447f38fe6 0x127e18a849e933b 0x3a424dacea101d1) (w 0x7b407449b7862a 0x28ce18a8fc883db 0x3a2524c315222d 0x37440744a6ba332)) (q (w 0x29d657180e894df 0x3a2521c3151485 0xc542e64a83a302 0xdc61b880e88b9b) (w 0x3a20f5c1eb01d1 0xdac074497b92f6 0x2ad67ec80e886d7 0x3df2382c3150e09)))) (q (q (q (w 0x306c0744ac7862a 0x2b7e72980e895ab 0x3a21ccc39901d1 0x7840744447888e) (w 0x2b8e8a880e883c3 0x3a2588d0b901d1 0x20f40744b139e3a 0x2c6e85480e8907b)) (q (w 0x3a2592d03b01d1 0x331c07440cd819a 0x280e50180e89667 0x3a2403c80701d1) (w 0x6540744b3b9896 0x82e10580e8832b 0x3a259ecb3d01d1 0xc547284b499f2a))) (q (q (w 0x2db66bd80e8862b 0x3a227bc4f701d1 0x251c0744b6f974a 0x277401e89d481d3) (w 0x2dce17e8e8e928f 0x2b325bdc1331fe5 0x3e1c2214acd9376 0x5544294b7f84aa)) (q (w 0x1cc550415b82b6 0xd0c8828a0e90a7 0x1b143124a0f85fa 0xe7c8004b898a3e) (w 0x2e760849042971b 0x7cc5d1839f141d 0x291c3d98d9b03ee 0x2c7a507c7c90f9e))))) (q (q (q (q (w 0x1cac4f84b1f8dbe 0x3f2c42a919e9743 0x1e44f24ba58cde 0x25cc5934bb3928e) (w 0x137626e84e692e7 0x183422a842112f5 0x1b4c59344e794de 0x117c029895912f6)) (q (w 0x44aa5dbca6f08aa 0xfc29b8bbb9032 0x29bc4d98211024a 0xae015848e8a6f) (w 0x14e25e1c8bf0c31 0xfdc36b83271472 0x7446bf88689473 0x9fc058888f05c2))) (q (q (w 0x3a1c3aa83690336 0x272a058c9b3127a 0x12942fa43699ae2 0x20bc26586710c46) (w 0x26c437f87030d7e 0x212c44f83430442 0x1f443af8a47160a 0x1d5617e8e750f92)) (q (w 0x21a64f68f231395 0x227c78385eb1449 0x27b417e8a7b0ebe 0x2fc66f2884297d3) (w 0x115c603c04f1ca9 0x4744a789b3083e 0xfb42458a2317d2 0x14c44f689cb0aca)))) (q (q (q (w 0x21a4298c9ed1a5e 0x122c4474869920e 0x105c48f8be98b36 0x24d260dc56508b6) (w 0x18341754c2583b6 0x297e07b8a5e85d7 0x16ac00a91a30de9 0x449237ac91f0b5e)) (q (w 0xfc459384571e9a 0x13746c085d70a12 0x16ac2b580f10d3e 0x16ae37a891f0b5e) (w 0x16ac39d8ceb124e 0x25fc2a545ab923e 0x1bd65368a410632 0x389c742891b0311))) (q (q (w 0x2ba48dc1d1126a 0x7641c98ebb03d6 0xfd419a803f117e 0x2be1088935011e) (w 0x35a201dc0790075 0x2acc8a343f58d22 0x7641e7497f95da 0x149c4f64c2b85be)) (q (w 0x310641989ec9873 0x1f6c4d4885d1fad 0xd3418791849897 0x3c041e683c5030a) (w 0xb9481a4c5f8296 0x60c0bd8afb109a 0x27b436d892918be 0x2bee36d89ec8307))))))) (q (q (q (q (q (q (w 0x243452d8c811fd9 0x17042e382c31de2 0x37ec2c386570caa 0x27c426a86390cde) (w 0x2bd439e872b13d6 0x279c07a8afb1eb2 0xf44f28165133e 0x26144f68c4113c6)) (q (w 0x11c4a04c5f8306 0x1bfc7f68379121a 0x229c3ef8a4b10b6 0x3bc452d88ad114a) (w 0x19542e085c70586 0x19bc6fd85870cae 0x27c426a86390dbe 0x1cac4f58f5915ea))) (q (q (w 0x267c4f3873d0db6 0x261462089e302ca 0x27b401e89e50306 0x11e4f68b2318be) (w 0x27b20c1c1c71c05 0x6ac7a04c5f8e6a 0x292c79a840b0196 0x19c45ab876d1566)) (q (w 0x1d442788450ce6 0x2bd42ff8e2f186e 0x6ae16984db0c76 0x41da631cd211fad) (w 0x27ac337863b05a6 0x71c395873d13e2 0xf44f280cd117a 0x11c4a98c4113c6)))) (q (q (q (w 0x2f45c240cd93da 0x2c5c23585ef100e 0x38c413f8af3122e 0x145c56a8211041a) (w 0x2d240e88c411252 0xcbc18486d5066a 0x1cac39e89eb019a 0x1e9a066cc5f13da)) (q (w 0x27b40b289d11eb2 0x2e92066c0cd03a2 0x37ec35584d305a2 0x25844c288551f3a) (w 0x21e47e58b510b82 0x1bfc449889b14da 0x31044f1899f13ce 0x19bc62f89ef0dbe))) (q (q (w 0x11c4a9863b13e2 0x27ac4f6803d13ca 0x123c153872b0e7a 0x27b449480cd06f2) (w 0x33661c89d0808f 0x24a610e8c4b1f2d 0x3341dd8c5f13dd 0xfa023c8fd008e)) (q (w 0x336107861b0546 0x231451182d31951 0x28444f68a071322 0x2dd42bf8760841f) (w 0x2222151c923226a 0x7cc0fb86c71d82 0x41523b0c325063e 0xe1444a48898596))))) (q (q (q (q (w 0x123425883fe92a7 0x15fc1f8861508b6 0x44d45ba850b0da6 0x1a7a151c2a31246) (w 0x1f2c2d78efd1a5a 0x1ba404189c707e2 0x15fc151917f1246 0x92e26d824a8963)) (q (w 0x2644db469f908a 0x44d41ed83df08b6 0x45fc1f888771246 0x2a1a151c57f0546) (w 0xa8c041845b00b6 0xef2151c3f10afe 0xf7e2dc90ab0cbe 0x26440e283851879))) (q (q (w 0xd3c4758a23120e 0x458c0f8825b0db6 0x248e03082a30d72 0x2bec491873d13f5) (w 0x2924072855f09e2 0x2c9c01681270136 0xf7c285859b0b5a 0x122c27884f509be)) (q (w 0xa8c1f8845b08aa 0xfb488483de9247 0x84a493c92707e2 0x1ae430e425f84be) (w 0xb401c845f133f 0x156a4dbcf2307e2 0x3c8c15189b71492 0x7c47ae49b78a12)))) (q (q (q (w 0x17ac19449c79c6e 0x16e471b8517138e 0x241c2d589270b36 0x26dc36d88eb1446) (w 0xca615185ab124e 0x12e623384b9085d 0x249e2178741126d 0x39ca4dbc3291246)) (q (w 0x142c2ce8b271d56 0x26dc20c8ceb07be 0x106619489230972 0x422c7b0825f0d79) (w 0x127c6d280390976 0x442476c865f20d2 0x23ac49183f10832 0x97e19489ed0546))) (q (q (w 0x97c86b82cf124d 0x97e194892307e2 0x10bc39d8731126d 0x248c194825f007a) (w 0x340444685b884bf 0x3b6418a86d3010a 0x145638705164e 0x97e15183f104be)) (q (w 0x1b4c2868bad024d 0xfc412f85330a76 0x137c20d425f8546 0x13c41ef42cf8022) (w 0x11bc1ee84550a66 0x29bc89a83db08d2 0x44e218ac3f104be 0x243a167c2cf09d2)))))) (q (q (q (q (q (w 0xc52194c7f30da6 0x97c19483f1059e 0x17fc3bf8a58859f 0x23ac4fd8991038a) (w 0x42dc1518afb120e 0x131459380f50f96 0x11d475886d52272 0x166c53791350652)) (q (w 0x142c1f8825f0a66 0x6da18ac6db059e 0x314c78b41b78382 0x27ec46281b707bf) (w 0x13c026894311d6 0xa8c36d831508b6 0x166c59380f50f96 0x131428585330b3e))) (q (q (w 0xb3c23a913909ea 0x97c53791350652 0xf7c47541b787e2 0x27ec462895d038a) (w 0x185218ac90711d6 0x11d489c81b70d72 0x97c5378329059e 0xffa0dbc3f1226a)) (q (w 0xd4a12fc50d0a16 0xb3e22c8051009e 0x1872194c05b22b5 0x3bfa1efc663041a) (w 0x4dc7d38a1721ea 0xffe5368a410b8a 0x44d41dc8329059d 0x2d0436a83f107be)))) (q (q (q (w 0xca6042896e859f 0x38fc20cc72d1449 0x15c66880d08837 0x231417b807f08b2) (w 0xca44ae821d0836 0x145c2188a8f226a 0x15944f6857713f6 0x435c50383f10c3a)) (q (w 0x6dc2be8991000a 0x4741984057859e 0x26ca167c6d501a3 0x15f402b82cf136a) (w 0xfc44cf8b41036e 0x23cc1bc8e3480af 0x3d5c2cf894b025a 0x8441f889b3023a))) (q (q (w 0x23140e48da500ae 0x145c2188a8f09ea 0x27b42bb89fb0b8a 0xb3e0db857d0aca) (w 0xc1c4ad82351435 0xf7c89a83b9059e 0x15c1038d2307e2 0x3a9c35a8f7e846b)) (q (w 0x44d43668235144a 0x15f427483f107be 0x3d418a4235836e 0x1c0c1bc88f2859f) (w 0xb3c2ff88451496 0x72411a86150ca6 0xa8c26284f5118a 0x27ec28b8431151e))))) (q (q (q (q (w 0xfc40db857d0aee 0x294211ac057040e 0x10640e286df0b8a 0xfc430a8653120e) (w 0x27ec28b8431151e 0x15f42b289ed0aee 0xb8435e42cf836e 0x348c1b8895b1dc2)) (q (w 0x8d4167860f060e 0x8d689a8057040e 0x15944f685c50831 0x6dc2be857713f6) (w 0x10043c2906a859f 0x7142fc80ed109e 0x442076c9ed026e 0x241a088c215043a))) (q (q (w 0x264454782cf01da 0x27ec2b283f1046a 0x145c0db857d0aee 0x7245f140ed8862) (w 0x23145fe8785109e 0x81c4ae80ed09ea 0x8d44c8813700ae 0x15f44fd856513da)) (q (w 0x145c2188a8f0aee 0x1cdc5114057836e 0x6dc2be805701db 0x17148a6890680af) (w 0x8d63968a250dbe 0x27ec28b8431151e 0x288c2b289ed0aee 0x15c0db857d0e6e)))) (q (q (q (w 0xb1c2008ca880af 0x286c8b384571322 0x2d403f8a0712ba 0x139c194836b1fca) (w 0xfc489a81271366 0x28444d88a1d0546 0x16ac4f687cb09ba 0x15c2bb872f144a)) (q (w 0x1b4c28685d5175a 0x14cc29d86070dae 0x13742bb81c107e2 0x288c02b89fb0f96) (w 0x241c0e188c5214a 0x2eea0dbc2a311d6 0x33c1788b271486 0x22c6f685370066))) (q (q (w 0x42940e083f1000a 0x15c3e584dd0aee 0x27ec0db8ceb0176 0x23ac48381c3118a) (w 0x308476640cf8546 0x33c14a807f0dd2 0x16bc67585d50176 0x241c0e188c5036e)) (q (w 0x27ec2bb87cb09ba 0x70415188eb00ae 0x29045368ac080ff 0x23ac28e807e8177) (w 0x423c2fc407f8546 0x1e1442780cf80fe 0x5e43be89531446 0x241c082806100fe))))))))) (q (q (q (q (q (q (q (q (w 0xae20dbc2a311d6 0x123c01582df0172 0x1a9c12642b983aa 0x26448da821b1fea) (w 0xae40ca88f303e2 0x26c79984530bfe 0x44d4003850d14de 0x15c50e806107e2)) (q (w 0x29040208245036e 0x2e7c3c087b30ef6 0x1e03f82a311d6 0x1ba40458f131189) (w 0x34dc3158041000e 0x287403f8a111362 0x40c07b80f500ae 0x1e15188eb120e))) (q (q (w 0x288c5038d591449 0x26444688d2310a2 0x29b40bb812d026e 0x1c42788430f0a) (w 0x1fc02b8a1d01ea 0x6dc15188eb00c2 0x1c0c3528256800f 0x254431d81f10bfe)) (q (w 0x23446918a23140e 0xc0c16887c28117 0xd0c6da84650556 0x18ec10e905718b6) (w 0x113c537409b826e 0x1fcc65f89b31b96 0x39b404d8a070c1a 0x26c41f88991026e)))) (q (q (q (w 0x291c12281b71422 0x1e144278d370ef6 0x23ac030800702f2 0x15c50e807f0546) (w 0x29d41bc808a8137 0x2b7c88089b3023a 0x213c04d8371060e 0x1e043c28a4b0f66)) (q (w 0x44d400381790efa 0xa8c475806100fe 0x1e0db8057143a 0x81c4d9811d1785) (w 0x1c03283290122 0x1e1f89135036e 0x125c6aa8e9b08d9 0x142448f805722c6))) (q (q (w 0x14c42ad408b8aca 0x27b42b285090862 0x26c80289908137 0x250c070808b04b6) (w 0x241c15188eb12ba 0x27b4791802d123e 0x854809408b800e 0x7c47e58253144a)) (q (w 0x254c30e87af114a 0x41a44478a23092e 0x363474d85bd0b36 0x26c50389910c76) (w 0x29bc07080e51576 0x23ac02b8a1d07e2 0x247c48380610546 0xb407a85650a12))))) (q (q (q (q (w 0x22c00389ed1e46 0x3d3443489908117 0xb404586e91b1e 0x3c8c48f85090aca) (w 0x15c218800713da 0x5ba003c2a311d6 0x22e09b821d1aee 0x2eda04dc37106a1)) (q (w 0xfc489a802d024e 0x1f2c26e85770546 0x6de00389fb00ae 0x6dc7578dff12e5) (w 0x27ec02b857707e2 0x3b5412c41b7800e 0x23ac082806100fe 0x380451183850546))) (q (q (w 0x6dc53789070a1a 0x1c4fd857707e2 0x6de6508752800f 0x316215cc1590e99) (w 0xb3e31d85c50786 0x13747f287390a6d 0xb3c4fd85770f96 0xfc404d891d144a)) (q (w 0x348c5b78a0712ba 0xc1c56f82b913da 0x1fc003896f06e2 0x41bc89a8057143a) (w 0x463a167c30715be 0x281c46290dd098a 0xb7e2e28bdf1b7a 0x327c69b80f70c55)))) (q (q (q (w 0xb863bd884314b2 0x266c168806b0115 0x1fa43f687710e92 0x1b1c1818fe3074a) (w 0x2c141a283431b4e 0x87431d82e1148e 0xbac50389070117 0x15c50e83f105be)) (q (w 0x1fc50888eb1362 0x257415182cf1322 0x4b4003913512de 0xb7e02c805b0082) (w 0xb7e16f815d13d9 0x3c8c4a7811d0dd1 0x2f7c045431580ae 0x112a045c63b22ca))) (q (q (w 0x22c194ca070c1a 0x4747998395120e 0x27b40b1850d14ea 0xfc409682df062a) (w 0x23ac4d88057143a 0xb3c4c8807f1422 0x44d44b7895d0546 0x125c5354163800e)) (q (w 0x143453a811d1e66 0x43a417042df80ae 0x2dac3928a25120e 0x26cc020842108ba) (w 0x18343f9861505be 0x284447589b107e2 0xa8c167899100fe 0x1c89a896f12ba)))))) (q (q (q (q (q (w 0x241a16fc057143a 0x4dc16f8a070116 0x23ac4d88057143a 0xb3c4c8807f1422) (w 0x44d44b7895d0546 0x21a4564408b800e 0x27b448f8565062a 0x23ac21881630116)) (q (w 0x22e16789910546 0x15dc3e584dd176d 0xfc489a808b13f6 0x19bc77b408b80ae) (w 0x137422f41638b8a 0xfc44fd85770f96 0x3cf2167c00700ae 0x1d841d8875f19ae))) (q (q (w 0x5bc3aa80631322 0x28444d88d55025a 0x27b442c85eb0c76 0x254c422877d0592) (w 0x25744d88a11020a 0x115c6f8896a82df 0x10740b78a0685bf 0x27b42b282df0802)) (q (w 0x28444d8895d0592 0x254c422877d0be2 0x417a0b7ca23020a 0x355427d8a490412) (w 0x159422f8c1b0916 0x15c15183f11e46 0x17c449b808b000e 0x1d6c38042c9859e)))) (q (q (q (w 0xb7c16489ec85bf 0x15c50e83f102de 0x284415188eb1362 0xb3c045800700fe) (w 0x44c20b7c9071446 0x5ba164cbf9173e 0x5be0458a23219e 0x3f2c4f685bd14c5)) (q (w 0x39d44c8832902c6 0x227c449875f14da 0x241c08283851e0e 0x28741f8816f144a) (w 0x1fc15188eb00ae 0x5be51182cf0116 0x26c4483838505bd 0x288c50e8a1111d6))) (q (q (w 0x27b4045805700fe 0xa8c167816f123e 0xb7e837848882df 0x23ac4ae8a2f193d) (w 0x1b0463e8aa885c3 0x131489984010a8a 0x2904536884f0bfa 0x1c03f877b0f0a)) (q (w 0x281c02b8a1d059e 0x23ac0b7808b093e 0xebc28943298546 0x17e21efc37905e2) (w 0xf7c19287d11096 0x264400f8069118a 0x4241948e8102f2 0xb3c475890705c2))))) (q (q (q (q (w 0xb86151807f0116 0xb82194c791035d 0xb860b782cf211e 0x41a420b8a4914e5) (w 0x27b4791891f0aca 0xa8c1f8801905c2 0xb860b7808b000e 0x1594834841708b5)) (q (w 0x5bc00383f1123e 0x29042e28ac0800f 0x33c0b743df94da 0x210c167800713da) (w 0x1ab424281ac819f 0x28ac3cb88791022 0xd8442788491a9e 0x17e41af8c270d82))) (q (q (w 0x17143378f5118fa 0x1fb43c58725144a 0x3f143a880030e96 0x26c409a8131026e) (w 0x19bc05d435f9422 0xd7c55484178b8a 0xb8403f8907020a 0x281c02b8a1d059e)) (q (w 0x23ac0b7808b093e 0x290400389ed0546 0x36ba003c0cf14da 0x1324354407f9d32) (w 0x1ec0a88184819f 0xb867a18fd6859f 0xd7e1f184cf0879 0xaa66a582a91fad)))) (q (q (q (w 0xc2410691931229 0x11408a8fba8837 0x14944d28de70a06 0x13541f18c5d06be) (w 0xd7e080890c808b 0x147c23d810b1779 0x11ec805442f8a36 0x39644f6444b8a4a)) (q (w 0x368431444539396 0x223c01e902488ab 0x11662e9888e88af 0x11767b78fff11b9) (w 0x3ff2234c73f13b9 0x7647ee446d896a 0x272c57a8ac888df 0x2e8a23ac1510a7a))) (q (q (w 0xe845238a6d00be 0x12167c9803a80bf 0x194044807d1365 0x11c423584f88917) (w 0x12e654786da892f 0x1bfa25dc99900c9 0x5ac58844df8dc2 0x4cc3a3416b9376)) (q (w 0x12bc54844e7825e 0x257c36b8ade89d3 0x1b2463543f987f2 0x1dc5f28d9a89f3) (w 0x1b45f791a689f7 0x212c0bc8173223a 0x81c032406d8f06 0x119c23885b48a17))))))) (q (q (q (q (q (q (w 0x9be1378dd488e3 0x39520e7c1cf20cd 0x48c0a8818b00a6 0x9ac03240538ad2) (w 0x146e08f84768a27 0x14c608f82110669 0x11c28d857513f5 0x146c2b784768a37)) (q (w 0x36e228dc047023e 0x14de2b781db12ae 0x255a29dc395065d 0x27ec2ba8b49079a) (w 0x11c28d853710f6 0xae61b882b88a37 0x27ea29bc6d5065d 0x1676023857d965a))) (q (q (w 0x5442ce81db1489 0xf3a28dc0470a36 0x9e4498459d876e 0x16e618583308b6b) (w 0x54c2e9c3710e99 0x82e1c9820a8c1f 0x6f2315c5732381 0x197e05a80bf078e)) (q (w 0x3ee21b9cc4f06e5 0x76432f46a783a2 0x464185853a8cbf 0x20ac751832c8d6b) (w 0x6d42a6830906ea 0x2d432f83c716e2 0x54403d818d017e 0x1ad41ca85310dd2)))) (q (q (q (w 0x153641d81d90e6e 0x48c2b480531175 0x1a2c347842c80a7 0x25ba216c7230ac2) (w 0xa92347c09901e2 0x199c01bc8b3006e 0xe54078891503fe 0x20437442a5959a)) (q (w 0x1d0a363cca70d73 0x146c2f886f7165a 0x3c41524701808e 0x1c0442085f112aa) (w 0x9aa152c51b0d1e 0x81e49d82072112 0xa9615282f30e7a 0x32c33b80a50cb9))) (q (q (w 0x71c03a8e19186a 0xca052c4d505a6 0x1ec2a680b517d2 0x359c05288c5059e) (w 0x21243b68a6d10f2 0x17d423c884f1086 0x17c42de85e91a5e 0x135446781d10dee)) (q (w 0x1ffa019c9071396 0x1db420a80c90166 0x213c33a866f0cee 0x1d42ff8e2f16ae) (w 0x197c46282d3038e 0x1042f889070066 0x272c50e84d502a2 0x14ac28d8047164a))))) (q (q (q (q (w 0x1ad44d98737164a 0x14c451282a500ca 0x17c43a14033808e 0x295c4ab89b2814b) (w 0x198c01b40b38ae6 0xf1c0598a85041a 0x14c4029893d0792 0x874128884e806f)) (q (w 0x281c2ff81f10c7a 0x1d426b81c7065a 0x1aec4628309088e 0xb1c17b8db70d6e) (w 0x264405983cf1396 0x14c298893d0c1e 0x29401b890703a2 0x19428d80470066))) (q (q (w 0x19b435e4033854a 0x16f427786611bba 0x2dc43a181bd0162 0x14440c2809f0172) (w 0xe3451289b30232 0x2cc1ca8841091e 0xde1c9893d150a 0x6f40da85e3033d)) (q (w 0x29b401b800d017a 0x1bfc0a68893150a 0x123c1c683930be2 0xe5442081d10dbe) (w 0x36512893d06f2 0x23140e384d71705 0x1b7c01bc6a7010e 0x2bd405740a5823e)))) (q (q (q (w 0x3408f80a51396 0xde41ca8841120e 0xa9428d80470066 0x5444d9400d944a) (w 0xc241bb4033828e 0x11c596800c814b 0x45a46fa8722801b 0x14057817d0da2)) (q (w 0xe4c49e83ab023e 0xf340c640af8e56 0x157c28883db1e9a 0x24f405780330ab6) (w 0x22ba057c5eb0e56 0x18b439186d1079a 0x2bc34585eb0e5a 0x24f41c983ab091e))) (q (q (w 0x53421640af8e56 0xdc36e817d0dae 0x1cac4838005023e 0x20bc5828e2a800b) (w 0x17fc5e086bf1086 0x1a2c85340379706 0x2312059c723079a 0x2e0c0e081c719ba)) (q (w 0x1401980b30dba 0xde43968a1d09aa 0x24f41c983ab091e 0x1cac0578573120e) (w 0x2bd42f583951082 0x11c006851b015e 0x71c32f88c4800b 0x1f1457e80af8b7a)))))) (q (q (q (q (q (w 0x32648380f50be2 0x2acc5258bf71979 0xb1c05f88c48197 0x21d42ff86b1038e) (w 0x28742f880cb108a 0x2bc2ff40bf920e 0x287426a85f11bf2 0xb2c35740af920e)) (q (w 0x2fc32b87c10cf2 0x1942958a1d1422 0x351c281875101d2 0x292c43c8cbd121a) (w 0x2bc42288491566 0x60448380c907ce 0x28440b288cd01ea 0x2d244d9804109aa))) (q (q (w 0x2fe50e89dd0a62 0x2d5c50384010471 0x59446681c70356 0x1d449e827f09aa) (w 0x30ac462890715ea 0x14ac18483ab04fe 0x2504197820d00ca 0x24f405f83350a6e)) (q (w 0x26cc0198a1d0ae6 0x2bd439685311692 0x11c395805313ba 0x2aac002851b001a) (w 0x2aaa05fc00d0e16 0x7644ec40c98e16 0x11c2f5800c8197 0x21145598cbc81d3)))) (q (q (q (w 0x13f425680af0316 0x156c2af84751e9a 0x24f45a480e91366 0x277405f85310066) (w 0x1cac28d800500a6 0x343968047001a 0x3667486ac800b 0x29c8c480191365)) (q (w 0x1da40d689cb0146 0x134c61385f309aa 0x6440cc800d098a 0x2eac1638d11014a) (w 0x2f1438186dd06f2 0x16f427f89b11422 0x1e5c0e883b70b7e 0x464441288791052))) (q (q (w 0x92c4628aff113a 0x145338ab3108a 0x26cc7438d24801b 0xa9c2478b490a62) (w 0x92c462800d1f3a 0x2bfc422889d1a8e 0x26c449e8a671566 0xedc2e185bf0b7a)) (q (w 0x3fa006c00503a2 0x2c3a019d1911a8e 0x14c45a489b30292 0x241c0068a2480a7) (w 0x13fc07a86f91732 0x13ac44740a3800a 0x52459985ed0802 0xeac00681d9178e))))) (q (q (q (q (w 0x136c5128a41118a 0x28c5cc8907103e 0x24f402980f5197a 0x1400389dd09fe) (w 0x14c45a489b30106 0x34440ec859c80a7 0x2e6426d8a25118a 0x83419a80f50146)) (q (w 0x1c4ee805304ee 0x10cc4e54053800a 0x2af42378b91155a 0x224c44c84c51482) (w 0x171427f86ff17c2 0x3a1c0de40a58dbe 0x14f401582e30bde 0x123c05c838d000a))) (q (q (w 0xe540e8893d0e86 0x97c4da80b08057 0x2ffc01584e509de 0x2944ee8ad90546) (w 0x344405c8743040e 0x74451285f1118a 0xe341bc8a85000a 0xe54511893d091e)) (q (w 0x71c1bc8daa8057 0xe545118005120e 0xae1c9802b144a 0x2ffc7858a751365) (w 0x299c56c40a59d0e 0x229455980a501ea 0x1b7c105839d0e2a 0xbdc5118915079e)))) (q (q (q (w 0x14f40e885f10e6e 0x2c649e80050b8a 0x1e456c8bff15a9 0x17c40588a1d0e86) (w 0xac00281d1144a 0x9fc15a86368163 0x8343368401122a 0x29c461a8b59140e)) (q (w 0x71c31f82d300ea 0xc2426d8065151a 0x28744aa87a7120e 0x1cdc03c86850a76) (w 0xcd429e81d1127a 0x28942e285f10a6e 0x1e605888c5000a 0xcd449e841b1339))) (q (q (w 0x162a03cc0790be2 0x1e40c281890106 0x7444fd8e871366 0x412a03cc0050a7a) (w 0xbcc48a40b18292 0x14f44aa81ff1636 0x2fe19a81e9000a 0x1e62988b4900f1)) (q (w 0x2d2454f908d0379 0x61417c8ad5009a 0x1429e8e87014a 0x28741db83cf017e) (w 0x14c40e880790e5a 0x38c2052c72f0e56 0x9fc0a480bd199a 0x14c410688070dd2)))))))) (q (q (q (q (q (w 0xcbc184830b03d2 0x1ba205ec1d1066a 0x2fe0588589126a 0x245a074c485131d) (w 0x614026880705d2 0x149c29886e90292 0x2f403c8735017e 0x14f40e8832f0616)) (q (w 0xcd40f48537000a 0x1cf403c404d814a 0x1343a0804d014a 0x309439e8e86809b) (w 0x30940c48e850b0a 0x2fca03cc58503b6 0x226c3db8b5310f2 0x324426c889f1132))) (q (q (w 0xde44e588c5143a 0x19402683951082 0x1e603c88330e82 0x18040de817f1405) (w 0x76c27b80b90c06 0x1d04078848f078a 0x1ae203cc079009a 0x3a242bd86cb107a)) (q (w 0x18e40b58a06814b 0x28444bb8a1d002e 0x1cfc07880a513ba 0x1341c980050e82) (w 0x129c55b407980f2 0x30dc7178b83105e 0x1c0c2138f34814b 0xae01589fa817b)))) (q (q (q (w 0x1cf451080e913f1 0x1c4ee40e987ae 0x63c41e809e81ff 0x160448d84f71c62) (w 0x1cf402683cd0a2e 0x2fc1b98be0828f 0x2fe27b81890286 0x32e44a3864d1379)) (q (w 0x135402489808293 0x5240748be10dfe 0xde405f8589202e 0x142e286df079a) (w 0x2104032873d007a 0x1c2c0158147072a 0x397a024c04d00f2 0x1341e68e9503c2))) (q (q (w 0x81413540bf9d6a 0x50c0bf86e901d3 0x23449d86e88293 0x3ad405f8149030a) (w 0x1c2c015873d0092 0x1341e683cb00f2 0x273c31c80168093 0x2ce48328a191442)) (q (w 0xf4395873d0eae 0x52602683cd000a 0x162a0a8ca11002d 0xe5405f9041218a) (w 0x1429e8955009a 0x23407440bf80f2 0x23c405f872d216a 0x1429e89550292))))) (q (q (q (q (w 0x2fe02683cb00f2 0x3a1c0c2844f0311 0x1834074cdcb0fe6 0x2c47db863b140e) (w 0xac396852b0862 0x19402683cd00f2 0x457a058c049017e 0x1a2c3068f8d01d2)) (q (w 0x11445c98bc081d3 0x23142c584db038e 0x2f0a0a4cf0b0312 0x3a1c10886172132) (w 0x52650e88410292 0x136c0e382d30149 0x3c2c85388c50b7a 0x1b3436a817d1d0e))) (q (q (w 0x59446680e90292 0x287429e80651082 0x241c396848f054e 0x13fc058802b127a) (w 0xf1403c839306f2 0x1402480bf079a 0x2964ee804d072a 0x192a058c611117d)) (q (w 0x101c0598d2b0b7a 0x18340be8a071d0e 0x15fc546852b09aa 0x1b4c30480b110ee) (w 0xf1400286cd0daa 0x145c02480bf00ca 0x264405281ed091e 0x1e4015872d143a)))) (w 0xb1809a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93702598165064096694992915),(1,1805979735667294212),(2,10268360756),(3,16644743369),(5,119860593524869),(6,347129223430744753648962537884197666922516),(8,119860593524871),(10,119860593524883),(11,6235476935654773530676),(14,1261025489527685125),(21,9372063005310027243572),(25,517249969199435357967919628016049381752836),(27,20771479601469490648601733597218848800),(29,8322211925),(30,2040039),(34,31060567269319157915278869879943967096033396670517),(35,14362550358),(36,6715303974945648549940),(38,103364361879604),(41,614079014944649142650834526260),(43,16174981321),(47,15237582629110666403887),(50,1376296),(54,71282427402458384919758670520266203156),(56,89464680084040120937947153),(60,123705326993460),(63,21103644608692608973194857235114926084),(69,136353737678900),(77,824250002146770996),(81,5030416436394734567126491508375604),(82,74961223055333516435529780),(87,7140022271287802101486232141570121),(88,74961776457655727722078260),(93,15237582622516214161430),(94,63145469517483154905729446549880422429),(95,761192459598282804),(98,127005875380399),(100,2089084),(101,972861642219069575),(102,8338811121961370976389),(103,111225344864161882050256969),(104,959364588171845684),(108,38388006882169103118311479),(110,1531270604228059155),(111,72543851184598950479986740),(115,122060287959187),(117,69823546729544850930417811),(118,16644972668),(119,100067571884085),(120,1966243),(121,986406527840714899),(127,16644644948),(128,14647097636781151133702),(136,9150657026126594252839),(139,2804229396311381688324),(140,84122639949876),(142,117107988783156),(143,84122639835188),(145,117108257234996),(146,117107988668468),(147,684629066775560245),(148,8523368657785120301169),(149,954845044417790005),(158,124826276857169123925016614),(159,136902620217416),(160,25994340335139282386731012),(163,9187437907797232222260),(167,7969961814378463568007),(168,9150346226077407027252),(172,1080982120351064196),(173,963870935705747542),(177,38388006967746292936794144),(183,138555109843145),(184,84634178886520367722168328),(190,97866468073524),(193,37782510914157413711192081),(202,959370085729984564),(206,1126020867820282043),(210,172884213875453066930966378404622432133164),(217,1121512867729408024),(219,1012738318761397850972459417604),(231,8191286718313780134033),(239,3456759799952514301659015063176339587286056964),(241,1040449724912705683),(242,314474553079777631738218061849),(243,15237474523479968129046),(245,1062973770631782452),(246,117108928356404),(247,1139533865390080096),(253,1315075283132653572),(254,1315079681447600132),(255,95119098552372),(262,11611185204),(263,343045836589659405751277989353751249961001),(264,11074052148),(265,774711505958502453),(274,58654294939653462651035739978771669001),(275,767611684168060962188527058950),(282,74962292709753822409826329),(286,819750800968704134),(287,11363757346091440709661),(288,1035923583082487942),(289,1035927981531652230),(293,1585329197751181329),(295,963883583378350223),(300,1927609364018274324),(302,9372026980363782176934),(303,117112150016204),(306,37780887443024900887068680),(308,5131999341297973902823682334802054),(311,38387453493361539004235796),(312,37480611392548597035008028),(314,61146779990770191806619566153929130000),(316,10939588632),(318,34155733401248888772567060),(319,102266259734690),(323,126457260597391),(324,37480611401557445557133340),(326,761166618121920597),(327,1012754948353597334298070089753),(328,124257968726189),(329,105016045478050),(330,62871669612198455084646532),(337,14295834777),(340,945894393560854487196821233711),(345,13208337187766832455727),(347,1932106369059102752),(348,8855405529916656091188),(352,8302021209458690121872),(353,844313494799597097621960376375),(356,1012719580152844824450391343129),(358,38387453493357688700248089),(362,972895731307413637),(366,968389382498730134),(367,1117017514909819012),(368,7464813136390581461053062255345711),(371,12987016787980630335513),(373,1040440377788924055),(374,8892371078408301707417),(375,257522661221276443965124845590),(386,1135044009858662472),(387,12282388532),(388,12550823988),(389,12013690932),(393,14020088513050473570349),(394,968391031362994228),(396,15237433991081509568534),(397,148568824826192081376132628492),(403,103915862663220),(404,13023671549610718085140),(405,103914923008052),(406,103366039732276),(407,103366039601204),(408,97867541938228),(409,846774597487591476),(410,103365100077108),(419,1040449725517127830),(420,35893517124226486169167424648781234201),(427,1481698022776799240),(428,127008023060646),(429,88520954478620),(431,8052958443916097734495101457440774),(432,155039394127890),(433,15385156547615750807578),(434,1040455773166428295),(436,84633957858827069777190932),(437,1017926228882333748),(438,65288746488181016082129009),(439,180875367579668),(440,105015642701876),(441,1080973871396167761),(452,9187469458837174001826),(453,1010191111911895880212456988738),(454,12685107252),(455,139100771729555),(456,1040432131183157383),(457,12684992564),(458,16980090932),(460,1139534963693428788),(461,1135011022429847605),(467,100617260728470),(468,1013430327178879111),(470,118759537975432),(474,38387564205347329960124424),(476,105015642783906),(477,68725181423645),(478,1062973771504853198),(481,1022593785491953435013056020567),(488,75264118773201901591314632),(491,16711024712),(492,8523413694330814668935),(494,950348591616016516),(495,15237582622516415488022),(500,1459208065542299652),(501,1459212463857246212),(502,1139528917520589001),(505,65289853509024612403445893),(506,9372026980363044241609),(508,990909029768273972),(509,16711122972),(511,1022576859423557065249462099972),(520,12027664488512367419398),(521,1121517267924459716),(522,12027736550504854511622),(523,124826276857168573766492182),(524,16644972670),(530,999917878962151559),(533,963883583378350214),(535,6896281735733863701921736006631449),(538,139103389196489),(546,7708127775836839348035373819830280),(549,6896712543703238288210665618481172),(550,623991300413729154540505931863),(553,103372308125991632708026390),(554,7261652348774667575209982240800791),(555,119860593524838),(556,9150598493086072553676),(558,116558433525781),(562,15053020595190753755202),(564,15101231188),(566,127008761323727),(568,123160135106767),(569,1585320401457225801),(571,118761685459092),(574,114860939934234693262360653),(576,1711436586065436741),(578,4685909891720541708343),(579,15680218895398507937804),(580,124807321936022),(581,1116972981668618280),(583,103915527094324),(586,1080980469002928149),(587,1080984321119551632),(591,9335092916379678318617),(593,262472306053458114634320543810),(596,15237582624165011775561),(597,4259615217133407014786686021479049996014141484),(598,7933005284632488460420),(599,4685981958111276752969),(600,1080987619922878617),(603,68010194893606654997430422),(604,136894835392536),(605,103366374359080),(608,932349587209011350),(622,1080987620258488521),(623,208915598630972),(624,7637857366808617689224),(625,1117016417277452433),(627,14351864157159685283844),(628,537312223148437256983563452503),(636,3136176193705483616276),(637,255037713018322819097787834388),(645,11073388584),(647,4612235487822053875737),(649,96768030212136),(650,4612077878327770497053),(654,136345951674393),(659,16711852185),(661,1117024662406365289),(672,37728467801991923714147593660138508100020136460292),(679,208915598368821),(681,4169401032363879858193),(682,37783433354946641343520793),(683,20937633108370245921905885530626293826),(696,7464694291124163338986240199745558),(702,123159731970144),(705,3210116290738384977937),(707,38388006967746292936851536),(710,1121515618521759816),(712,56494339993990114379708428226505752596),(715,136904230961248),(716,15495814512753716641818),(720,69820151992636553367388185),(722,9150274191577006022788),(723,9372081020809457844379),(724,9408965491310919418006),(725,123709488275657),(730,15436374040),(731,138553499295956),(732,90169886793780),(733,68625107374388231244060619943562633286),(742,1135043459766722610),(743,17614218290707897049534109230584750124),(744,113260906021007),(745,100616186806324),(746,136354543165644),(748,1148541614467752086),(755,1148554259388358860),(758,9408771827179080302737),(770,38388006895683748143276049),(773,27112816739),(777,3910993502292410744876),(784,6936898554770341732061924385153049),(789,118210990121096),(790,594281042514392541241344729220),(791,314474553079750604642761220121),(800,10330505473188882989061),(804,519972560685190729869383577904118933987372),(806,314474552969101674194794111049),(807,1585336894333050960),(808,1144052860663316666),(812,539068416266718458408634578121970246172713),(813,33853944816841031409844268),(821,1135039063399170220),(830,4686022490505305563183),(832,13503521126143398363182),(834,139104865665236),(835,257506036793989633953746829320),(840,9372026984761090752713),(841,1080995317645107374),(842,1144046262788145326),(843,72846488530926476014780590),(847,1873559573902893073),(857,1121514519011049567),(865,1121515609998917704),(867,594276507086961878903928537225),(876,188574633771068),(883,103374594950229797806350343),(884,131951194325124),(885,6896712543703238274698768634085401),(886,140203907670151),(890,124830113842981351662739478),(892,3579091735399373602836),(902,12101951383607364100113),(907,945851479941213921694813511790),(909,1148549311787319474),(910,1148542164760412338),(911,4612122919274396909628),(912,1139542661952872654),(916,911181299827167986996514488400),(921,1139534415213011092),(930,1022571721747150195295640870967),(931,1751936540138848260),(932,1769950938648330244),(933,1787965337157812228),(935,124824616366432827151122451),(936,1823994134176776196),(937,1842008532686258180),(940,34155954870293305093668937),(941,4612194978516762591264),(942,539028372989374369486206884551102074175520),(943,3547445),(945,208915598770267),(948,3350797),(949,1117019159009239113),(951,1751958533056086060),(952,1769972931565568044),(953,58654335504472368018132650236752445495),(954,31133049971391630902763540),(955,12986944727088527310875),(956,111225344837124888237309997),(961,3514649),(962,3547417),(963,3219739),(966,38388006967746292735189021),(970,103366375022644),(971,3547421),(975,3318049),(977,3252517),(980,3252519),(981,12987079847173117632585),(984,2892073),(985,3481897),(987,3547433),(988,14352044320389790793794),(989,14499618272979467206722),(990,1783483730447679532),(991,14794766178158820032578),(992,1819512527466643500),(993,1842030525603495980),(994,3579091735399239286804),(998,31435650338658765123092488),(1001,10330424401798990340103),(1002,2548009),(1004,3449143),(1007,3547447),(1008,14942340130748496445506),(1009,1182055203657258123062764038749078108659400708),(1010,14905446623357811671084),(1011,1945623764205535252),(1015,8892267488468502978696),(1016,3252549),(1017,124258303909940),(1018,56826647007791321735487001621160362056),(1021,37782068079683264107937804),(1022,3318087),(1026,314470925933311835585707712529),(1028,2941257),(1030,15827792847988184350732),(1031,15237560095721782919194),(1032,14610298737421724516418),(1033,15385147559110341443610),(1034,15827855906080488570906),(1035,26643054691),(1036,138554573168781),(1037,1878068121400131634),(1038,1896082519909613618),(1040,252565762797351157964002607108),(1041,26297272851903727293145113),(1043,1679523),(1045,124258908332187),(1049,16711950489),(1051,999903580948406414),(1052,4237311749177297981555786200275051154778791982),(1055,103366375276596),(1056,16912687228),(1061,3514721),(1062,824254400864469142),(1064,140200014692404),(1065,10330505473189151449105),(1066,1720444884026351671),(1067,2941225),(1069,3449191),(1070,3481959),(1072,257522661221262924919569956886),(1073,1035908187637710950),(1074,762659318920820336917485920260),(1075,37480722203628425615786028),(1077,279803768797938268057018507284),(1079,131957301805245),(1080,1117003218775326857),(1084,3481969),(1088,1860053722890649650),(1089,1040435979809554582),(1090,309519165997544756919897989124),(1091,8892371098750474723463),(1092,111225344837137533896089641),(1093,51177427936563469212387987541813526534),(1095,136354073264332),(1096,9150431837905331732532),(1098,1878069768117198868),(1099,1116993323170717828),(1104,631424986754742959874925396121),(1105,767554863178799545422083964932),(1113,124807187562548),(1114,84122572824711),(1115,257515709381282286892631638024),(1119,124805576818740),(1121,138551150108725),(1126,548888),(1127,136353870692404),(1129,49187358565163374123765973602665807880),(1131,1121518367436087446),(1132,139100503179316),(1139,314473646385412919117069566022),(1146,8892371094902989766861),(1158,102762605759835960454053894),(1160,123709488177287),(1161,70617752574672206731010799249809571906),(1162,846773498512949401),(1164,7859245309593845407878),(1167,120960709206217),(1168,103912170749980),(1170,114860497212371975625351241),(1172,314470019275912664308439752745),(1173,1130524467044843668),(1174,104465886666804),(1175,8486475169636828758163),(1177,3579051200253008257049),(1178,7969898751338826735668),(1179,138553499295951),(1180,1117009815845118086),(1183,1117003217700716560),(1186,2535563662182935433296210846433284),(1187,14227914836),(1188,959364588171894836),(1190,119998505593084561550655492),(1193,1878069767647240212),(1194,1008923425862000692),(1196,7859209280796557885492),(1200,12282175540),(1201,3579028655863706599444),(1202,5571353603406752325652),(1203,14647043593583743614985),(1204,8191322753160596349081),(1206,262474421489152474352848510994),(1208,1117009815845134485),(1210,886458763716739102561779728391),(1212,8855121764102300934165),(1213,72543888064554858070458420),(1214,1491011),(1215,1878047777884643348),(1222,1878069769794920477),(1229,14942159953224739758086),(1232,32039670540121858879045636),(1236,314473646274736963220564008998),(1237,6051095073207008010260),(1239,3136252754899148898312),(1241,136349240836228),(1242,14295277620),(1268,34155733401243940500439048),(1275,562996686692458521),(1281,62871116218891689591373876),(1287,420610109158903482080714641909616730226713),(1289,10330568516986596392967),(1291,103367843486942513972305945),(1293,824256599887757474),(1300,12618144960200965808201),(1302,3579028654214439141384),(1304,29319919496375722414645270),(1305,1139537709519003701),(1306,1720444885033271358),(1307,1540282755446382614),(1308,68312168044543788113362996),(1309,519972560441801814625563555334750055358508),(1310,31133308234798268361678855),(1311,11363577188362450542617),(1312,3383639),(1315,3383607),(1316,684630166488514613),(1317,3416445),(1318,3121505),(1319,136903559970901),(1321,3456788386828252150479121184780894575161032708),(1322,131401304367238),(1324,84628386433217747979804692),(1325,14093884498193834369086),(1326,108210298305266000844955695),(1327,3468379716619109343251),(1328,13023973324872827199510),(1330,1540282755446104086),(1331,186922815889428),(1332,140202162692249),(1333,1080994216388567092),(1334,3383679),(1336,4685981958111478079561),(1338,117110606028852),(1339,3121521),(1340,37783433377478385121165392),(1341,11363757328498918924313),(1342,119859049816219),(1343,138555176222816),(1344,16711123040),(1345,140200014569524),(1346,12819202210),(1347,118757524684936),(1348,8191322751510859112615),(1349,1121515614495211592),(1350,119307279958088),(1353,119303454654488),(1354,122060287959223),(1355,16644317280),(1356,2531613),(1357,16711139452),(1358,13614165527149926465544),(1359,1148502577643700366),(1360,10330415388002196004872),(1361,3137889),(1362,1724931989905735712),(1363,3449141),(1364,16980574334),(1365,1032316),(1366,186922815889476),(1367,140200014823574),(1368,140200014921878),(1369,3416405),(1370,8523350635137320648756),(1372,549711271832923659125763883158),(1374,3449173),(1375,210474592166844174227206209548),(1377,16711868617),(1378,140203706245310),(1379,83572884037685),(1381,1855536379099062297),(1383,89466598545457872397262889),(1384,11363577185613537116185),(1385,7379386762146062336052),(1387,3023207),(1388,1116976830227316788),(1389,4237628892841728784718650398397364100928061484),(1390,8855126288044705611828),(1391,117109934825524),(1392,262470492037476332793191841836),(1393,100616455241780),(1394,136903425654868),(1395,1531270608053510173),(1396,104465886789779),(1397,7379269648765816537155),(1398,3416373),(1399,37782510923150869070585881),(1400,4612068869479248314397),(1402,119307279974472),(1403,29319661241973535297241117),(1404,972895731106521223),(1406,3579051200253008281620),(1407,3514709),(1408,127005875339414),(1409,123709488152729),(1410,3383655),(1411,572010485097414688),(1412,1261090910469521416),(1413,9335052421375286984858),(1414,7010483406423381401742),(1417,116009483796532),(1418,115465033918152339079282710),(1420,8855405539813670256793),(1422,3121461),(1423,4686035973816061239321),(1424,169882936098876),(1425,136903559970902),(1428,29319919505397767626555414),(1429,972888030699503761),(1430,16711868569),(1431,68010121106633660036661453),(1432,15168315597),(1434,1139529467276443853),(1435,972878135564640392),(1436,136903425769556),(1437,977398229745565748),(1438,9298118361792853803060),(1439,628941247698974383220416757902),(1441,1017933926738911410),(1442,16711852233),(1443,102770058244431842166153236),(1445,2271904730338006202848682145497134),(1446,15839543333),(1447,3449175),(1448,14093884496543895789647),(1449,3449161),(1450,2892105),(1451,31435650338658765257310216),(1453,3137847),(1454,1724912745834758182),(1455,886432171481282662989499785299),(1456,562996686692458516),(1457,2150190453584585897409895756611588),(1458,99139259480959275338375193),(1459,15167496261),(1460,262470492258846274375257702404),(1461,1135039062660972740),(1462,132506654711860),(1463,11946795060),(1464,102266460979345),(1465,11363577188362450542621),(1467,7748766888976957276835357435682910),(1468,1585320401456832537),(1469,10330424401798520537095),(1470,631421964071222995438324154518),(1471,446499651663900788226638423720145010892808),(1472,194072191909948),(1473,4612235510913610252320),(1475,1265541735216627734),(1476,886467830881751647515524251668),(1477,1387141674270367780),(1478,421971238626495625348940635779010127872006),(1479,84628017435285879810891796),(1482,75262347457872778935148598),(1483,2793801),(1484,38388006967742993730805780),(1485,29319919442325929816432660),(1486,11363433067675876794373),(1488,136903559987286),(1489,1396149973036736550),(1491,1148542164491976882),(1492,240188780329932554224498057238),(1495,1126024165952250003),(1496,10330559500991047294984),(1497,1139537163924963430),(1498,12282380438),(1500,138555176239228),(1502,32039854985043498058162180),(1503,15200689136018263826505),(1504,4612172460518827065376),(1505,107763146588212),(1506,4612235516961259929620),(1508,1585329197751541792),(1509,1531271707766464537),(1510,4612235510914549776416),(1511,188572754493472),(1512,1148555905367113890),(1513,67704458133929598107951157),(1514,3121433),(1515,3514697),(1516,16711753881),(1517,4868332964281059952614886513688712),(1518,7748727289405614060789395989651518),(1519,314470925933356879279032705049),(1523,8338666980383270805524),(1524,1117015317967151310),(1525,14021056788617746677780),(1526,4612068857384620294164),(1527,14647012062339038109700),(1528,106692389562949135944310825),(1530,4685909891720541683732),(1533,208919893876858),(1536,277331515939624790701357154348),(1537,103365905481791),(1538,819738700769837077),(1539,7969961830873687990407),(1540,14942245541958624911366),(1541,15975348768584749072392),(1542,279796513545776008663348224020),(1543,10810300992229699100713),(1544,972865490711134229),(1545,945843015431082545411668156465),(1546,99136086609449551411879944),(1547,99136086609449551411879961),(1548,819708462119526425),(1550,21103644608692609047026881622398394412),(1551,69822476692270190467137681),(1553,139654687866992),(1555,123314603042287727034376258),(1556,999917878962200726),(1558,99135717629532080812924953),(1559,132506655056079),(1560,89464679944432381115809817),(1561,2535556245424471096730552237522982),(1565,16711950537),(1567,900803494062653461),(1569,9372026980363782439110),(1570,11363577184513824161817),(1571,1080925488924532757),(1572,3481929),(1574,99136086609449551411879943),(1576,1139548159443697837),(1578,3579028655863706583048),(1579,139103388934308),(1584,138555176222832),(1585,487304788603388880635069062198890726785062),(1586,136901412503606),(1587,13208364209916567248966),(1588,124259109470341),(1589,3136315805293932101652),(1590,15237402456538739040278),(1591,154487088627732),(1592,16711868629),(1593,124825649627337670324174870),(1594,1531271707766267929),(1595,99136086640974748803276808),(1596,4686035991410395021332),(1597,124825649627337669183201321),(1598,14093884496544566927454),(1599,314474553079809160784370073648),(1600,3137895),(1601,15503769766),(1602,631419243840446821342454792354),(1603,12581147876616525348872),(1604,8523409190731657134287),(1605,1013430327178879174),(1606,1117010917370028164),(1607,10330856742414945779720),(1609,423386199433068564),(1610,972869339471618183),(1611,38388006841633956014825497),(1612,314470925933311842184455307286),(1615,10330361346456203501573),(1616,1540282755445891091),(1617,124825428261900238379884582),(1618,841831266384576189692098322438),(1619,972865490711134341),(1622,3800421139085892173844),(1625,140200014921894),(1626,1013431976379195542),(1627,124257968619629),(1628,8855473099851636269140),(1629,1035945576267300947),(1630,186926976639058),(1631,127008760733831),(1633,38388006967749042185568304),(1634,124255820914821),(1637,16644841596),(1641,108203546837467422681391177),(1642,1301576577401798660),(1644,628933990896997336276363714585),(1645,108202919607636519171989542),(1649,8302007728900404772999),(1651,1720444885033271343),(1653,1117016417478811854),(1654,999899734335553686),(1656,9298239956233342033961),(1657,16644841598),(1658,6494006103054195196039),(1659,4686035992510107975700),(1660,38388006850642804537008153),(1661,116558434312327),(1663,5172633488774476053746941877870742),(1665,139100905914530),(1667,846771298818588721),(1668,7969952822022145908869),(1669,12282282137),(1670,4686035992510107918365),(1671,1720444885033402430),(1672,136351925542928),(1674,123324527485173324740878398),(1675,1396149973036507155),(1676,14429905074),(1679,1585336894333083680),(1680,279808000370424893023302664236),(1681,15503646772),(1683,614085361879020634692341866628),(1684,94569006997636),(1685,108202698242201285109932073),(1687,136354408882380),(1689,8523368657784918974599),(1690,1085478021853487239),(1691,1585329197751574560),(1692,10330505466592283009046),(1693,999919528229519510),(1696,4649056922774018572332),(1697,25502392427),(1699,208915598368797),(1700,136353871487108),(1701,1720444884831576111),(1702,14093884498192760496175),(1704,104466222415921),(1708,115457101809203891151839319),(1709,13208337187768711176199),(1710,10330559509787811454981),(1714,210015244607582),(1715,1720444882952609847),(1716,130857387614409),(1717,990910129817288852),(1718,99135754491495030974652441),(1719,123709488275639),(1721,10920940888539839766533),(1722,1072144329443128163047143702532),(1724,257506036793989630105254789128),(1726,76170591758970140204089492),(1728,8043748802220925706402),(1729,13023730101353877544982),(1731,31435650401713008532815880),(1732,208919893893245),(1733,1148548762098712766),(1736,999917329072046230),(1737,10921224649951181832200),(1738,186923084324932),(1739,9150557956290641444996),(1741,89464311009554755215458329),(1742,12655038453846345703497),(1743,7261652348774667755357265938145318),(1745,8523368657784785150088),(1749,4686035998007800332320),(1750,122408425186410819356295234),(1751,119688342092277903713206338),(1753,140202162446514),(1754,257506036793998641153001570312),(1755,132503634845858),(1759,136349105791001),(1760,15385147574503101579341),(1761,279807698323500492044639010848),(1762,586817734613034031751610236945),(1763,1540353673946349590),(1764,972895731106570441),(1766,80273342496881),(1767,972891882211819653),(1769,208919893876844),(1771,1860091657988292718),(1773,4686022494356415168544),(1774,1720444885033402462),(1775,7674638264415596716172),(1777,1531270608053313561),(1778,124826276857168573564903465),(1779,6653437518339196800118881595760708),(1780,3456759802610970293228846808983953707041439748),(1783,999917328870719671),(1788,1585329197751713865),(1789,38388006967749042185756752),(1793,37782510914157413711216669),(1794,1035941177416278153),(1795,1540298698834763798),(1797,1585336894332985417),(1798,136903425753172),(1799,37782510954692559136620573),(1802,81304430810679363213336642),(1803,7969961814377993674887),(1805,15089778950056423038980),(1806,106692389562949686304423974),(1807,124255820685381),(1808,69521204589670402100478086),(1809,732948758678933967724783665156),(1811,972888031169290375),(1812,118757524643975),(1813,13208377720165357969481),(1814,1040435979809603719),(1815,34156213156237183216386080),(1819,132504910110884),(1821,99136086609449551411879953),(1824,136899466231880),(1825,8523413693230765957263),(1827,15839584420),(1828,99135754491495030840434713),(1834,972895731307823254),(1840,465523892125557326400555437718122614956036),(1841,31435871731111196889497625),(1843,855787295776981137),(1844,99136086640974748669124625),(1845,15200585535083281694728),(1846,436899197472735254),(1847,37783101264009320020279328),(1848,12617964804669589348377),(1850,1387141674270367764),(1851,990910679573217413),(1854,1585320400517308441),(1857,1531270607113789465),(1858,72543519075629089309253764),(1859,136349710737540),(1861,14315015698960621871108),(1865,108207346853236357722587203),(1869,972895731106570390),(1870,1013428675696337044),(1871,314474553079782138635239276582),(1874,1855516035382657044),(1876,972894631594926228),(1878,999917328870719623),(1879,1013428677710028948),(1880,999917878962176135),(1881,1121518367436087431),(1886,2109586025132282222282367259844616),(1887,8523242539399945330833),(1888,108203030288100962167283753),(1889,1035932929870848134),(1890,138552828133500),(1891,986407079945396372),(1892,3579060206902842753046),(1893,1116971878934913053),(1895,15503753380),(1897,120411020517526),(1899,1135039063399170237),(1901,194072191590460),(1902,12986944728737727979552),(1903,1148555359436914863),(1906,4685909891720541372436),(1907,314470925933311839435676106760),(1909,945897415875457571913424764975),(1910,1144046262788145329),(1911,69521167687169556727668870),(1912,2576128490155799620174094440783916),(1915,4686036005155297280032),(1916,15089819494550180372486),(1921,7600914342913118437519),(1922,1711436586065240093),(1923,1711437685778194461),(1924,571993285661066193087746924678),(1926,3210116292387920879638),(1927,119311306506264),(1928,131957436235919),(1929,1585329197751148561),(1931,10330613552982870097937),(1933,34155991763769906499420168),(1936,436899197473046560),(1940,1017930077441392789),(1941,15237506058024618049574),(1942,8338666993577611968597),(1943,2576175538829833561149506041954362),(1947,136905304817776),(1954,1139534415213011140),(1955,61147003104704681136571173945312116802),(1956,314473646385412920766806753312),(1958,999917878961578119),(1959,1040455223477985427),(1962,2576128491667288936085707345477676),(1963,1022438075987951764),(1965,252559716987521837668862312452),(1970,3579078225700204052500),(1971,111225787599515054718165033),(1972,262470492037476332790507159556),(1973,1022632168259496368033604354070),(1974,115154243070420634778779670),(1976,14161494171),(1977,968389931113570457),(1978,1139534415213011077),(1979,2804229396311583113222),(1980,15101132872),(1981,119687567288493311217205314),(1983,77078245444448234050519202),(1985,262470492295739760873408970758),(1988,11437373172956055117849),(1991,69294386217543248529812264674453372978),(1992,1040453574143393927),(1993,38388006895679902000422967),(1996,84627943648308485461057558),(1997,1531353626684596244),(1998,309519165997544756919495245870),(1999,2231322579062905063612209149960214),(2000,999917324843245639),(2001,1013427024415490181),(2002,34155954825252360547803204),(2004,2150098843603716459575852614696964),(2005,89464680084040121072164881),(2006,1540282755446136851),(2007,7969952794534355320979),(2010,140200014921751),(2011,16107044936),(2014,968378385771577497),(2015,89464347903039054343864345),(2017,3579091736499086163988),(2018,15089828501747556081668),(2021,14093884498193834369118),(2022,172884213875453066930966378410120191664183),(2023,13577312605488242360365),(2024,12101532538946816909380),(2026,1035927981531652233),(2029,1022569908321486752808014635049),(2032,14647106643980540108804),(2036,999917328065257622),(2037,8191322758105713942663),(2038,108202919607636518232317959),(2039,115465033918169381509677135),(2043,1657456611449176144),(2044,1000345016090395721732169203716),(2045,15089819494548301324294),(2048,421971238626495623837783361260723659489286),(2050,118209782268051),(2051,7305658333200229924999),(2055,8302025743299115630788),(2056,14610330271413866733609),(2059,1080990367828746281),(2060,11363433064927097757716),(2061,140203907670182),(2062,99135754523020228232028167),(2063,108202919607636518030991401),(2069,1008889885857849365),(2070,1143997876692230165),(2073,1143983580289343509),(2075,1130507972356915350),(2076,1878069768117198884),(2078,10330559509787341668357),(2086,99135754491495030840303621),(2093,990909029164548244),(2094,8191210140627239084179),(2097,14093884496544566591535),(2098,136904633729126),(2100,1139547059999383758),(2102,4685909891720541290516),(2103,136351724003460),(2104,1035883995092918293),(2105,136349643087893),(2106,314473646385417427662821318694),(2108,812122821762973230237036380165),(2109,314473646385417427662821318697),(2110,10330505474288394600455),(2111,93095995991375742052483092),(2112,1085494518957334694),(2113,3023159),(2114,1035911484024725525),(2115,2292093043198753985496359578574870),(2120,1013428674756812935),(2121,1116984526607818884),(2127,1144014920800567422),(2129,4259615216634763967248433322393708887756169260),(2130,16980574304),(2131,631424986754742959875395158166),(2136,10330505465492771381255),(2137,1080947480969519125),(2142,1035927981732978822),(2143,1076464776828543126),(2144,1396207697397170198),(2145,1135007721545826428),(2147,419274401176599498545831742355587631128601),(2148,123708950913159),(2151,136347830951989),(2153,1391626030229389320),(2156,62568921720526574835605640),(2157,1139534964834541732),(2159,2068969201561778894193766430818310),(2160,1891581668591591450),(2161,14905446626656480772125),(2162,1387141674538803220),(2163,1022608294668062850242652594198),(2166,1265573624208236576),(2168,119861063303365),(2172,136342998818837),(2173,421967749017621098016838501415330152333316),(2174,99136086532888357612363801),(2175,11363757328497979400217),(2176,104465886683271),(2177,1540300897656692758),(2178,11437553313092724973609),(2179,7674566190327542120583),(2181,14429904948),(2182,1117002668414541833),(2186,3800421132487614603289),(2188,8191250689517230932103),(2189,1035911484024823841),(2190,1585320400316342304),(2191,1080925489729904665),(2192,16912449560),(2196,172882219891435472147105185094641662697513),(2198,1062973770028130437),(2199,812186592599899358982828531782),(2203,8227819876156455968841),(2207,8781690634858846077128),(2208,13577884560991651110985),(2209,8117549295912521187534),(2210,999917328065019987),(2212,10330559516384881221654),(2213,38388006895683748143300637),(2215,111225344864155832655675433),(2224,1589817399853654021),(2227,8301971678658546483336),(2230,911223011752229737491532685329),(2231,8191250689517230866567),(2232,186922681139219),(2237,14093884498193834295375),(2243,14499438108649850052614),(2245,208915598696508),(2248,1711436585461194781),(2250,812186592599899355134134648836),(2251,122609976647877),(2256,14020088513045104664603),(2258,29319587400947447055491097),(2260,7674638256168252833927),(2262,12138453053641413148710),(2263,2292184663154700393794776561139737),(2265,87045352421553790716674057),(2266,3062407236757427003399),(2268,1589817401732931613),(2269,8117526774611486359576),(2271,1144046262788145343),(2272,118761685459080),(2273,71334740884036637108084869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d40de8f710e39 0x212405e40b39c86 0x30544018c491496 0x1840598a07080e) (w 0x5f44e58e87030a 0x14f40b288cd000e 0xde41938907054e 0x29ac30b40b380ca)) (q (w 0x2c405989491472 0xe54420838d000a 0x12405f83cd078a 0x287405281ed091e) (w 0x13403c802b0e5a 0x62449a8e848057 0x3f840f340a58b12 0xf9c05e8f7b1126))) (q (q (w 0x30cc7d2877307c6 0xa9c05289cf09aa 0x2884247821d09fe 0x28644ca890b13c2) (w 0x1cf40a385b520ca 0x194015803d0e56 0x5944668049017e 0xe544208379000a)) (q (w 0x224a015c04d079a 0x5c37f806518f6 0x274c4aa8146802f 0x270431c8407002e) (w 0x27e4052866f0dbe 0x1cac39e89f313fe 0x21041bc8005007a 0x261c4fa83cd072a)))) (q (q (q (w 0x27ec03c804d0056 0x5e4b080790056 0xae39788331449 0x20cc024c7411439) (w 0x272c203820e809b 0x42447138e2900ca 0x187c29e8165119a 0x17242e582c280f3)) (q (w 0x264403c84e9197a 0x4646e681db0be2 0x2b6427f866f023e 0x5c09186851082) (w 0xac02680050a7a 0x389a015c83312c2 0x1e62c4804d83a2 0x5c08f81191b9a))) (q (q (w 0x23145018052814b 0x74405184c509b6 0xac0b2827913f6 0x4646e680a50106) (w 0x29456c8017023e 0x1a1442040b1802e 0x48c002853d0162 0x27ea052c0a5002e)) (q (w 0x3b92058c03b1732 0x1cb44628a25038e 0x26cc059c1d11a6a 0x47c07a89fb120e) (w 0x3edc72080170232 0x294002802b0862 0x5c0528e4115b2 0x2b6400b40a58862))))) (q (q (q (q (w 0x29c439e8adc817f 0xac4e980a515a6 0x5c09180bf000a 0x5c09180bf1672) (w 0x29b415984aa817f 0x172432a8f55160a 0x2f141c3837f103e 0x299c20384af0c72)) (q (w 0x27d447f89c118f2 0xec27f86df1732 0x22246a387c281d3 0xf8c23280651ece) (w 0x170c1468879113a 0x209457f8fa50b7e 0x299c26a87590c72 0x27fc50c890b139e))) (q (q (w 0xec27f872b01d2 0x5c07a8165119a 0x1405f80a50056 0x27e45fa8a2081d3) (w 0x3904203873d0e56 0xac00b80f501d2 0x272a074c005017e 0x272a0a3cbf5080e)) (q (w 0x2ba0a4c0e9014a 0x4b44d980af8e5a 0x21140a38a25195a 0x47c07a8a671566) (w 0x29405f80170232 0x27ec0a480e9000a 0x192015c02b01d2 0x374c02940818102)))) (q (q (q (w 0x227401d80a30d46 0x3d40028a6715fe 0x2cc7db4053802e 0x47c4d980f500a6) (w 0x10c400b89070232 0x32546414053800a 0x14c4fd8a9303b6 0x26cc0b284310842)) (q (w 0x281c00b8119023e 0x2ad429540538056 0x281c0298741014b 0x5c08f81230056) (w 0x171421b85f48167 0x2cc4fd841917ea 0x299c5598845014a 0x3d450380531396))) (q (q (w 0xac00b8123023e 0x3a1c0574053800a 0x211408c811f1366 0x3d44e58a671566) (w 0x196a052c005002e 0x1bfc23e8d47070e 0x17146a687ab178a 0x13fc0528a250dbe)) (q (w 0x211440f8a6d1422 0x299c57f889d1566 0x241c01d80f51396 0xe42052c005002e) (w 0x3cbc16140af860e 0x3fbc5e280d90b92 0x29b452084ff1a8e 0x299c57f889d103e)))))) (q (q (q (q (q (w 0x1d0450e803b0dbe 0x3d40b288cd144a 0x281c0578991120e 0x46408f89b30056) (w 0x2944fd89cb002e 0x2944fd872f000a 0x1614175818c814b 0x20c057815103b6)) (q (w 0x47c4d980a50842 0x14c50380170232 0x1662029c02b000a 0x1fd437084df0346) (w 0x227426984cb1f86 0x2af4051800d1482 0x27ec533881f15fe 0x284427f80f500a6))) (q (q (w 0x5c015803b120e 0x360528431000a 0x10c400686ed1f6d 0x46408f89b3014a) (w 0x360158a07002e 0x7040e38d351189 0x3d444389fb1dca 0x26cc0158a07120e)) (q (w 0x29400b8119023e 0x14e002800d144a 0x2c40ed85851c4d 0x345128053143a) (w 0x3d400289b3014a 0x251c00b8119023e 0x3601580170246 0x47c08c807910c5)))) (q (q (q (w 0xac00b800d007a 0x1e6419800c80a7 0x270c7c989611311 0x2ecc42089d500a6) (w 0x1400b853d0246 0xf4015807913e6 0x3401e9065001a 0x227438140058056)) (q (w 0x5e17e8514801b 0x242c538873d1209 0xae01e890111f2 0x240448581631209) (w 0x22c2029c1c106b6 0x3d42c484db06da 0x17145cc802b0b0e 0x23fc47b890b120a))) (q (q (w 0x1cf4029873f1202 0x2ab2015c03d0e56 0x3be455987f707d2 0x161c20788a509a6) (w 0x13fc53888e718fa 0x2e6408a85c50dbe 0x1e61c28cf680a7 0x2bfc44e8f071845)) (q (w 0x140158ae70e56 0x18e456d40a389fe 0x46446a38bd9139e 0x22747838a0b0146) (w 0x2b9c40f8aff160a 0x594466802b070a 0x1cac27f8005007a 0x3f848198cac8057))))) (q (q (q (q (w 0x3e941f183e71022 0x1d6426a85bf0b86 0x13fc0028165119a 0x2f644e740a39432) (w 0x59446680530146 0x14e015872b000a 0x14c50590711731 0x14e395803d000a)) (q (w 0x39042428af11215 0xbf439584ff00a6 0xaa029c0050056 0x1cac4858005002e) (w 0x144198bd2802f 0x5e00b86df00a6 0x5e00b8b2d008d 0x407a015c5bd18fd))) (q (q (w 0x19bc31d8fcb1902 0x24bc6538dcc80a7 0x15d401e8153029e 0x329c06586e88147) (w 0x7642ba803d125e 0x2be39589fe814b 0x24bc36340b18e7e 0xf40e8814d2382)) (q (w 0x3d3404f40b38aea 0x15d40e891c1194e 0x1cfc4c340bf8862 0x1abc6f288728197) (w 0x19405f8cf10b7a 0x28c05980a51326 0x29fc34c843109aa 0x53401e8a090cde)))) (q (q (q (w 0x5c01d80470e6a 0x11c56189cc8147 0x18e405140a58076 0xf439a8a09014a) (w 0x1cd45dc81d1002e 0x5c39a8c61002e 0x1b6a051cae5002f 0x274c59c8a711516)) (q (w 0x251c59680471066 0x5e29380a3002e 0x3bba051cb2f08ad 0xe1438140a5829e) (w 0x2fe13380648167 0x14241f682691b01 0x7145c140d9883e 0x45632a8dfa81d3))) (q (q (w 0x4664d9873d0dd1 0x419208fc4f109b9 0x59424f4123807a 0x526188838e828f) (w 0x10920a7c6f30339 0x57c0ad41518bd2 0x58e2598be882b7 0x34d20b5c03d07a1)) (q (w 0x119c47a417f83aa 0x66667c803a8303 0x3b020cec3071435 0x18bc01d41ab8c76) (w 0x79e0e882ec83c3 0x22220f4c0f10c59 0x3c44bd41ed8c76 0x81631e8fda81e3))))))) (q (q (q (q (q (q (w 0x3002103c6451695 0x15a4094420b8c86 0x83e15682a88253 0x28ea11cc1f721f5) (w 0x343401d425187aa 0x9a6172806484cf 0x192100c20100c9 0xb6403241ff83fe)) (q (w 0x9e6178806484d7 0x192146c2f300c9 0xb6c03242a585ea 0x24e04980648553) (w 0x19204bc09700c9 0x23403240998132 0x2260448064811b 0x19203ec07d00c9))) (q (q (w 0x8a40324085810a 0x8ae11580648453 0x192116c22d00c9 0x8c403242338466) (w 0x80e10180648463 0x192104c20900c9 0x96c03240918122 0x8be117806484b7)) (q (w 0x192131c26300c9 0x91411e406584c2 0x9061228240847b 0x27a109c2450425) (w 0x914050409f848a 0x9166b286488143 0x3642130c6430955 0x142c30c42ad8bd6)))) (q (q (q (w 0x186414e82128567 0x8c4319429d8c2a 0xaee15d823c856b 0xd42167c0171365) (w 0x438432c42d98462 0x68407b874b06c6 0xcdc4be81030352 0x461c3cc81cc8343)) (q (w 0x19047ad42db820a 0xc82025c04b080e 0xb8e0848175003e 0x2abc55886d119fd) (w 0x45c43a842e59ee6 0x11242ad42e99812 0x10ec08b42eb8ac2 0xc3c581970eee))) (q (q (w 0x29a001c0db0086 0x36bc13685f7099a 0x2b9c24189a10006 0x1d943e88aff1d06) (w 0x5043a3874b147e 0x25fc3be81790086 0xe06d810d2372 0x5040d88a99147d)) (q (w 0x1df40bc80430006 0xe06d810d12fe 0x6c18d86c9157d 0x2d1a00dc01f0042) (w 0x6bc3c98abd154e 0x1df40bc801b0006 0x2192001c10d12fe 0x1e4c5238aa7220a))))) (q (q (q (q (w 0x1f64529401b8f1e 0x1c6200fc38106f6 0x120c3758daf0cfe 0x85403240219d06) (w 0x1f7c8828ba3051a 0x7c45380211052 0x4340bc806103e2 0x1d4487183a10e96)) (q (w 0x29b457f8020803f 0x1d72021c7c90fa2 0x287461389330906 0x10c1908753003e) (w 0x1d2c3a890e30742 0x22b4010401f821a 0x863eb87df1566 0x10e01e87351411))) (q (q (w 0x8840218b07003d 0xbf41c280211746 0xdec1c087bd0742 0x2e8c1588718803f) (w 0x20a440f87df14da 0x118c23085930dd6 0x6c00f81ad032e 0x1ef41d08789021a)) (q (w 0x17da00dc37b0702 0x1d9c6d780a7018e 0x7c23f85fe803f 0x2acc3cb8845035a) (w 0x1b041b0851f1052 0xe0408681790036 0x294c190401b8f12 0x1df43bd8aed148e)))) (q (q (q (w 0x2fbc27387a10036 0x434097813305fa 0x65a00dc38106f6 0x6c001401f8b2a) (w 0x2bd42af401b838a 0x5c4714021829a 0x175c22c4043807a 0x19841fb861c818f)) (q (w 0x65e284900e822f 0x142c2bd90f911d5 0x18fc1fb860d0c32 0x272c2358181143a) (w 0x35a136c5790aee 0x704030910d04f2 0x1f443c1817302ea 0xac617e81370642))) (q (q (w 0xee4215805b1105 0x9b4158405b856a 0x209c233805b1322 0x23ac2d7819713da) (w 0x19a440c8b310af6 0x18fc30c850b03e2 0x272c2358181143a 0x183430a86650aee)) (q (w 0x122136c57907ee 0x15dc4e5826d0ed6 0xb7c4c8426d8af2 0x2a141898d0f1de2) (w 0x216442e8a4b1152 0x334c33785cb0b92 0x288c51286df095e 0x24f450887390e5e)))))) (q (q (q (q (q (w 0xad63048a071362 0xb7e462910d18ed 0x187410482030569 0x11ac23c8467077a) (w 0x16bc1fb819713da 0x1d0450e85771396 0x231215ac5790936 0xb7c4e542ed89b2)) (q (w 0x289489b81b885bf 0x38449e872f150a 0x143429c80e181c6 0x19843348119143a) (w 0x35c24e808900fa 0x27b40ee827909da 0x272c2d783f7032e 0x20e2178c5790aee))) (q (q (w 0x20141da8a29041e 0x288c3978a250dbe 0x284423c86530cca 0xd444c842f39362) (w 0x4b409b821505eb 0x101c3378ee70c52 0x1f48b342f9940e 0x9ac0568119016e)) (q (w 0x2dbc56f848f023a 0x186c36a88b3117e 0x16bc24e82b50a16 0x180c2bc893d07ee) (w 0x1cbc17c8a24856b 0x13644008b05150a 0x24f4462910d05be 0xbc44e58a07080e)))) (q (q (q (w 0xad433288190cd2 0x9b42bb8741143a 0x16bc1fb819713da 0x15e4503857b11d6) (w 0x26c05a8240856b 0x18048378ced037a 0x264449e830715be 0x272c2bd88eb222a)) (q (w 0x7742bc8a070aee 0x272c07081188137 0xa747ab8ac703ba 0x416a070c19713da) (w 0x1bf214ec02f005a 0x1b7c1c286ab14ee 0xb1c51289070cde 0x38414e80d70e5e))) (q (q (w 0x1ce451181dd0136 0x44544c8893d0772 0x15dc4e5857b11d6 0x15e40cb89ed140e) (w 0x854179819c81c3 0x29045828a6d1862 0x200c40087b71496 0x231416f82d31016)) (q (w 0x20643348a1d01c2 0x9b43298661091a 0x1ce403b8407127a 0x23ac15a91151322) (w 0x281c2bb89cb0af6 0x16bc1fb819713da 0x7c403840e18af2 0xb7c405861d0f6e))))) (q (q (q (q (w 0x101c1368049118a 0x272c2bd88eb056a 0x65c4f68a070aee 0x3842bc85af07ee) (w 0x1874109809a8093 0x470c24e80ab0772 0x2644070804909da 0x27b449e82b5222a)) (q (w 0x23ac2d783f7032e 0x281c2bb89cb0af6 0x19c406740498af2 0x26e1548dde80e3) (w 0xc241a08b711805 0x341c34340ab85f6 0x24f4055832d03e2 0x4dc0bb877b148e))) (q (q (w 0x21547aa40ab83ba 0x18dc642866d144a 0x13f42a485470802 0x94c29c82d1042a) (w 0x28440f8832b0d0e 0x29b452089b1127a 0x5dc3c087b30ef6 0xfe405040cf826e)) (q (w 0x206406b80d3016e 0x2dc415380cf0c36 0x11e4055838d091e 0x1ce4306836b127a) (w 0x45b446284ed03ba 0x11ac0c08a1d10f2 0x1e04624826d0f66 0x348c4c8813702ee)))) (q (q (q (w 0xfdc0cb89ed0092 0x15dc4e580770b5e 0x2ae2bc857b11d6 0xbf409b8265120d) (w 0x23ac03b89ed016f 0xdd430081b8819f 0x3032069c3af0ca2 0x28441aa901121f2)) (q (w 0x9fc334912c81c3 0x46400c874b01c2 0xfdc10a823b046e 0x60450e89b1127a) (w 0x3863068baf08d6 0x1df45768a7b120d 0x1b5c29c80f502f2 0x34c070835305f6))) (q (q (w 0x4d40988a97075e 0x264403b85f1025a 0x288c2bb89cb019e 0x15ec47580ab028e) (w 0x16bc1fb819713da 0x33e2bc846b0092 0x3e3c730853f2329 0x29045768077173a)) (q (w 0x36d2069c8110fe2 0x1f0483182ab055e 0x440c3f080d305fe 0x29045368c490626) (w 0x1df43bd87811496 0x1b7c1da80cf02ee 0x145c23c872f144a 0x187c4d88a1104da)))))))) (q (q (q (q (q (q (q (w 0x1dc2358181143a 0x51c51185771396 0x65c4f6857b11d6 0x15e402485af07ee) (w 0x43e415840ab8156 0x19a40f8805b1322 0xacc30c86651032 0x119c05583bd1662)) (q (w 0x65c4f6893d0aee 0x15ec47585af07ee 0x183423581810af2 0xfac75e40ab8092) (w 0x1d4c31987f70802 0x14341ee80410466 0x42407c853909fa 0xac428b80f502da))) (q (q (w 0x272c4d889ed127a 0x33c02d8990819f 0x206433481f10412 0x2cc415986190cca) (w 0xfdc23c8467077a 0x18342358181127a 0x8541638c0a819f 0x1bf41a980d7113e)) (q (w 0x2b1c1c280e50142 0x289436f8907024e 0x272c03b872f20de 0x15e42bd857711d6) (w 0x38b41ee40a18382 0x24ac29c8baf0dae 0x2846df40d3927a 0x194c33483b901a6)))) (q (q (q (w 0x33c306893d093a 0x288c2bb826d0156 0x27b42bd88eb028e 0x15e42d783f7032e) (w 0xa6c10940a18092 0x1834050849b0c36 0x23ac02480ab019e 0x15dc2bc826d0af6)) (q (w 0x2862d783f7032e 0xd624d80350c35 0x284c80c8eeb1115 0x1e143af8a6d10f2) (w 0x1bf444f88931136 0xe143978a250dbe 0x241c4d88a11020a 0x28401a849d0ca6))) (q (q (w 0x11ac0c08a1d0c1a 0x15dc13680ab019e 0x15ec47581471446 0x16bc1fb819713da) (w 0x36fa01ac0490af2 0x11ac01a80a189c6 0x15e42bd88eb0156 0xd405b8990806b)) (q (w 0x1dc4f681471446 0x9b402480ab019e 0x272c2d783f7032e 0x15e42bd88eb0aee) (w 0x16f40fa81b6806b 0x6f410b8ae108ca 0x3efc1aa83b52206 0x3444512804f1862))))) (q (q (q (q (w 0x1cbc8838a85058e 0x1ecc46291a9016a 0x1e0402081c31482 0x2e3c08c89070ef6) (w 0x24f450880f5023a 0x4dc03b81c11362 0x2c4c29c40b791d6 0x2de09280b681a7)) (q (w 0x7040e191071189 0x84408c8cbf120e 0x2dc29c80d30a1a 0x27b423c86651032) (w 0x11ac0c08a1d1396 0x15ec47580ab019e 0x18341b5857704da 0x12401a8d231322))) (q (q (w 0x16bc1fb81970af2 0x18dc7769166816f 0x16f40de8059009e 0x4dc73885470802) (w 0x6845c74059816a 0x20c45a7878510f2 0x10402c8835105a 0x70427e850d07ba)) (q (w 0xb1c3d98fbe8083 0xcac5c783cf0f02 0xed4020853901ea 0x2b43978a85144a) (w 0x24f45088467120e 0x11ac0c08a1d13da 0x2ac06780770382 0x23ac2bb89cb04da)))) (q (q (q (w 0x348c4c8836b0af6 0xd40f581970af2 0x186c0f885af093a 0xfdc024860d016e) (w 0x11ac47580ab0142 0x3e8a01ac5790af6 0x5147d74041811a 0x2cdc88081188093)) (q (w 0xe7436a8bdc80b3 0x439c0968351069e 0x2865368a410462 0xd42055c0812381) (w 0x462056c22f02c2 0x373c08c40b78236 0x183434884b507b2 0x1c2c067c41d1ad2))) (q (q (w 0x902069c1e30ae6 0xc3c802834d077e 0x264041811903c6 0x20e0a9818b011e) (w 0x2c1444f918b1a55 0x144a06bc7c90ebe 0x82463440e1854a 0x107c60341278c1a)) (q (w 0x51e73b8a488263 0x58609984a50821 0x16f42ae840100a5 0x14e2848eb302ba) (w 0x2a1a0b6c4010d65 0x8546cf418b8102 0x29b45bb87170b7a 0x47020cbc66f160a)))))) (q (q (q (q (q (w 0x73c04f41a19c2e 0xa1c0de409f9a12 0x2fa0eec55f036f 0x3a7a0f5c513217a) (w 0x5c4fd41f58c72 0x9b604981848427 0x439214dc30f1561 0x12942a3429d86fa)) (q (w 0x51414d42a58a92 0x22604480e0828b 0x672070d0d30649 0x6761c9848f0452) (w 0x144a14dc3b10159 0x8ac028827f03fe 0xaa6116908083ff 0x2c00880150231))) (q (q (w 0x282488a89928017 0x560ff82628023 0x185a0cec19d0975 0x462155c6670406) (w 0x2712046c081011a 0x3d413642b1a282 0xa16142877884db 0x46215ac21519b5)) (q (w 0x260098009001e 0x3e40886550e05 0x1204690401389be 0x14045af8d472322) (w 0x41c6f185250d82 0x2acc5258bea85e3 0x37e2c280de85e7 0x144a17cc0990c55)))) (q (q (q (w 0x238217fc279012e 0x29ac19a42138426 0x185c30c8f290926 0x401a188c60d0a16) (w 0x10a4119807d02ba 0xefc85f8f7e80fb 0x1a4c544431384e6 0xc4c1a8834d0e46)) (q (w 0xc9e2058c4c8637 0xb92195c2bd0481 0x3502172c1530762 0x1b5c67f434f850a) (w 0x4bc4a2435b955e 0xd6a1b0cf991862 0xd6e6d9815f0da2 0x3e641b08bef2021))) (q (q (w 0x10d21b0c33712fa 0x12b475643638c1a 0x387c3b1436d8dd2 0xdd65258ab31b2a) (w 0x1ba41b6858f1d61 0x22cc794436d8012 0xe3e1848b4286ef 0xc6a1c8c21d18c5)) (q (w 0x2ac436883b105ca 0x1e8471142e582a6 0x5a66b984e702d2 0xcaa02ccca700b1) (w 0x228481b805580aa 0x235218dc14b037a 0x19c7c1432b800a 0x406c37682ba80cf))))) (q (q (q (q (w 0xeae2d6800a8577 0x144a0abc1570231 0xb521dcc0910412 0xd6c12043bf8242) (w 0x2abc368805d0626 0xf040af8def1b66 0xc4e0ae8fea80bb 0x35aa167c121059d)) (q (w 0x2ba408c435ba1e2 0xebc056415982b2 0x1c3c6a886ae815b 0x8a468143c5873a) (w 0x241d78fbd079e 0x10f40338442878f 0x19dc165914e80cf 0xc7c14483208793))) (q (q (w 0xf4657589a68513 0x223a1eac6d10e11 0x18e446d41818302 0x3a6c87843d991c6) (w 0x3646cb43db9da6 0x15941f68e771a5e 0xf7600389ca81b3 0xe2420943ed8ed6)) (q (w 0x2442643898012 0x242f5805c87f3 0x606617818080bb 0x192208cd6f1321) (w 0x4640628209198a 0x8c4306836504ba 0x51e0a38534818b 0x9d21b2c21d141d)))) (q (q (q (w 0x4012039c44300e6 0xfaa062c0c50462 0x340c62844138052 0x1b44186822904fe) (w 0xebc0af8d1906a2 0x142406c441b8012 0x106c4c840d98012 0x131c5528b508837)) (q (w 0x109688c8dee8843 0xfac20981090641 0xa6c1d8815887d7 0x109e1f3904c8537) (w 0x10a63d98c4916fd 0x2b8441c8b1d0539 0x1b7c16582d10d4a 0x39dc05580b6885b))) (q (q (w 0x27742848f0f2376 0x277205bc1650a7a 0x443403485650036 0x213c3c28aa102e6) (w 0x14f40ea88c51e26 0x4140e289b11422 0x14cc0a383da80d3 0x5ca0a3c9dd0a12)) (q (w 0x213c8b087850036 0x7544628f130037 0x284429e8069028e 0x4140e28a1d1362) (w 0x2f6a034c8eb120e 0x52486c827f0172 0x49c1558119150a 0x1f400482790c1a))))))) (q (q (q (q (q (q (w 0x5cc4628061025a 0x213c3c2885302f2 0x51c2b289cb1792 0x287408281c513ba) (w 0x23ac4838aa900d2 0x1544415407d93f6 0x2a1413f81bd0376 0x310c697822d0986)) (q (w 0xd8c1ac8d690556 0x163c004841d0c1a 0x4140e2801a828f 0x131404b8da28037) (w 0x2f242ff88c51396 0x145c0a3801b1e26 0x2aa4385806900fa 0x28744d88a110a7a))) (q (q (w 0x23ac4fd8907038a 0x2f2448f89ca80d3 0x254c4fb884513ba 0x28740348a23070a) (w 0x241c08289fb038a 0x1c94062406991d6 0x25e034807d9322 0x192062c70b0189)) (q (w 0x7c44e5893f1a22 0x380c5f684d509b6 0xa6c186812713ba 0xe140628a251966) (w 0x264411880971446 0x27ec0e28a1d00d2 0x1a64758907020a 0x1e1442a885304e9)))) (q (q (q (w 0x21f4455885f14ba 0x1b4717884f0fba 0x272c26a806d9792 0x26c4508866f01b2) (w 0xfb45558105038a 0x1bdc5038a1d13ba 0x3160a48118812f 0x194101820904fe)) (q (w 0x35405c80b50486 0x24fc26281d504f2 0x3c4c2ff89cb118a 0x284429e801b1792) (w 0x2419b81c51362 0x287404b80d59552 0x25e47589070836 0x80406cc0910a25))) (q (q (w 0x156c13f858f04d2 0x56436b830d0452 0x2b41d78d1906a2 0x19bc13785bd02be) (w 0x27ec08281c5143a 0x51e00489dd11d6 0x25e034809713f5 0x38ac69082e115c1)) (q (w 0x1b8c32b8b0510f2 0x210c42486bf0dc2 0x2f247378b831782 0x26c450889cb09aa) (w 0x7144ee83ed123e 0x56650e8385140e 0x6bc05385931c29 0x134c26d828b0046))))) (q (q (q (q (w 0x1fec7078bed0f2e 0xe140ac87e71c06 0x284403480971446 0x27ec0e28a1d1362) (w 0x1a64758907020a 0x4140e2866f00d9 0x26c450889cb09aa 0x281c3928a25000e)) (q (w 0x6fa036ca1d07da 0x17a42b08a7d050e 0x26440af83af1a32 0x58c04883f2812f) (w 0x360474d8559191a 0x1b44c880970aca 0x14242d687210b66 0x2aa2036c009120e))) (q (q (w 0x277406a8991028e 0x27ec4758a0700da 0x1b60348907143a 0x13544b1812d05b9) (w 0x25e08281c51396 0x142404b85651b91 0x25e50e87210846 0x6c5e483f51395)) (q (w 0x26c4508853d0e16 0x1f455481c5143a 0x1b404b89dd08e2 0x1a4475890713f6) (w 0x21145e483dc80db 0xe1408281c5112a 0x1b42db8a2300fb 0x27ec475890700d2)))) (q (q (q (w 0x9ac1fc4069943a 0x14044b6406d84d2 0x2c7c20c40978a06 0xbf448387371446) (w 0x1ee474581b081ab 0x171c3cb84cf09ae 0x452c44f8b830b82 0x51e1c28f070dbe)) (q (w 0x26c450889cb0832 0x64100828101b2 0xc34114811904fe 0xebc68c8351061e) (w 0x24146815f015a 0x1cdc51181c501b3 0x4144fd80d51322 0x1a603488eb120e))) (q (q (w 0x2fba06acb211ce9 0x36b451885f922c2 0x155a0acc7bd0f82 0x34dc2fc85ff0a02) (w 0x1e14559884f0a3e 0x11ec4d041638efa 0x147c29285ff0052 0x2bb4559884f15a2)) (q (w 0x8a6086877d0f0a 0x1c13ac27d1395 0x23ac48381c5020a 0xa6e50e806913f6) (w 0x8a455991b50a3d 0x36bc613828f0efa 0x347c2fc85ff0b8e 0x714086801b1a6e)))))) (q (q (q (q (q (w 0xc3be91488037 0xe0e2810d12fe 0x171c42f82b71779 0x18ec5b1826f0c4a) (w 0x7c47678a070cde 0x14041f08c45173a 0x149436486c50a06 0x28445768ab30a3e)) (q (w 0x71413a84311362 0xdec1c089dd021a 0x29c3cb81ac8453 0x112c3b480db1052) (w 0x18c2e38c270282 0x34dc68f85f90bfe 0x21146ae914902f2 0xc1c082290efa))) (q (q (w 0x6c0e2810d0aa6 0x14f450889b113ba 0x28741dd8a231552 0xa6c48389dd13f6) (w 0x3b200dc06911d6 0x1dc0bc877d12a6 0x71400d80691396 0x1c475810513f6)) (q (w 0xeec0764069920e 0x6e00d806913ba 0x347c23d85c70415 0x149437d85f90bfe) (w 0x1e145598a4b109e 0x241a034c6df0efa 0x354208401b8036 0x23ac0828a250dbe)))) (q (q (q (w 0x6c39c8a23070a 0x29e00d89070e5e 0x188c715840b1219 0x241a06dcb05157a) (w 0x1ce451181418776 0x6e05389dd0036 0x29e1f3836f084d 0x1f0429283e705d1)) (q (w 0x1f243e8805f15fe 0x140c3f141ad821a 0x2acc02f8b9d0a3e 0x4343be877b15da) (w 0x1f541b0405f85fa 0x6b45688b9d2002 0x17c7cc907d025e 0x2d841c1837d05fa))) (q (q (w 0xd4a02fc6df021a 0xa1c6f786d700aa 0x6f42128f0880ab 0x82e2ed8a94835b) (w 0x2a12114c00904fd 0x245e842758012 0xa3e004848e84ff 0x36da14dc0091a05)) (q (w 0x2473342b78012 0xb860048c8485bb 0x25621a9c0091229 0x2475f43618012) (w 0x3ae00480ea86c7 0x24621b7c00906e1 0x2414943718012 0xf6e0048ab88527))))) (q (q (q (q (w 0x16a1f9c0090ba5 0x240ce405b8012 0xae600482b8833b 0x7fa00ac0090029) (w 0x2417241ff8012 0xb961dd89dc8013 0x2ac390837108ed 0x14f44ee80b71e1e)) (q (w 0x942055c01b02ca 0xc8c0d8828b00fe 0x171c851407f85fa 0x1fc1c0837b04a2) (w 0x29b428f86c10a02 0x210c3af87971566 0xf9c1f1884f108a 0x44c26a8afd0bfe))) (q (q (w 0xd4c101851280ff 0x2e486c8bda816f 0x53405b829b0766 0x71c462809304f2) (w 0x28444c8807f0382 0x2874483801b1362 0xf1a03fc9cb13f6 0x6c0a981d100da)) (q (w 0x1b403f8aa880db 0x2a748a7407f8156 0x2ae31f866f043a 0x3a6c76987212285) (w 0x2774787814d0a12 0x2de29e801b02ca 0x44a2075c0eb0231 0x38bc2e085c707c6)))) (q (q (q (w 0x18fc26a826f15fa 0x2bfc193890c8363 0x25fc3e88e0b1006 0xc8e0898b732372) (w 0x11e41438d3b0015 0x16f46d681bd039e 0x2fc42fa41cf829a 0x231419190e3039e)) (q (w 0xe741d081b1038e 0x2844503866f1252 0x44c31f84d51362 0x2e8a0d8c01b1396) (w 0x24347a3821b0e1e 0x21d457f85c1008a 0x17d470587d71006 0x2dcc8dc897f0fa2))) (q (q (w 0x116089863f09aa 0xf8c2928b971bcd 0x44c8718ae10ffa 0xf220e7c37b0702) (w 0x73a191d1052106 0x9420e7c5c10b8e 0xf8c421850114da 0x73c3e285f50df2)) (q (w 0x18fc26a80450702 0x6c2022c3230226 0x14f4022861f03a2 0x272c00d89b11422) (w 0x124469740458dee 0x307c1e781ad0522 0x2c0411b839718a2 0x346436883af0912))))))))) (q (q (q (q (q (q (q (q (w 0x15602a81bc835b 0x1542de8e1d0be9 0x3ef410a81ad140e 0x54c0e883af1ee6) (w 0x135400d80451322 0x27ec05b89cb0c7e 0x241c03f8aa9143a 0x11dc08d808c808b)) (q (w 0x14f4787814d150e 0x144a03fc01b02ca 0x23140f8809304f2 0x2774089818317da) (w 0x272c26a801b00fe 0x1145118907070a 0x264203fca1d13f6 0x31f452d8b51183a))) (q (q (w 0x284450380a5022a 0x1b7c4e584d51362 0x4a429e81651e1e 0x3c1c4498a6d03a2) (w 0x6c4fd8a23120e 0x226c43c8f670c7e 0x272c26a8a231e0e 0x241c172890713f6)) (q (w 0x29a400d40a59446 0x1fc17280a5144a 0x287448380451446 0x1fe00d82f9008b) (w 0x407c2de84010041 0x65c42589910bf6 0x1abc439887d160a 0x2cac46281c705a6)))) (q (q (q (w 0x6c2b984310a7a 0x6a052c66f0c76 0x29448340b7829a 0x2cac46240a5816e) (w 0x15cc05b80a509b6 0x28745038aa90036 0x1fe4fd804500fe 0x8629e85bd0041)) (q (w 0x7440268ca70231 0x1fa052c573029a 0x2aac00d804501a6 0xbe400d407f8dee) (w 0x25a480f8990816f 0x16f4010839d0802 0x2c145368fcb14b6 0x6c783866f1126))) (q (q (w 0xe42010c63b0862 0x1bfc38184df0caa 0x216444f91910a9e 0x26445b9898d0ebe) (w 0x34e31d83851362 0x23141f78dc50c35 0x12240e0812b0072 0x20c59585bd0bce)) (q (w 0x240a283b11632 0xa8c4ee80d302a6 0x2dc31d8021144a 0x6c2b98907140e) (w 0x78c0524009943a 0x1fc51180090036 0x6da004c9fb008a 0xe742de8b03029a))))) (q (q (q (q (w 0x224c5368a5b1f96 0x1cbc51286df0dfe 0x1ce451181db140e 0x9e403240218036) (w 0x3abc06381e8808b 0x39d44ee80f5077e 0xe1400d856f047e 0x1fc105899080ff)) (q (w 0x1b7c37f889f0ebe 0xe14010872f144a 0x15bc50e87391446 0x8600489070036) (w 0x2c643af823f1321 0x1cbc5128f07113e 0x6c39c81db1446 0x2401085ab13ba))) (q (q (w 0x3c3c6144009920e 0x6c0a6853d02ca 0x3c3c2848b351a5e 0x14f400d816513ba) (w 0x365c49b8e048043 0xefc75491bb030e 0x5340e88e7501ea 0xe14783889f0ebe)) (q (w 0x142478780211446 0x6c0b2853d13ba 0x22010c991120e 0x60c462407f8e6e) (w 0x189c28984390126 0x243436282230816 0x2af4705852515ce 0x2264422885903e2)))) (q (q (q (w 0xe1478382f317da 0x2844146807f1446 0x241c08980090036 0x10144d0408393f6) (w 0xf8c36289750c4e 0x2bfc2928ae707ce 0x2dcc3eb88590fa2 0x2de08982fd12fe)) (q (w 0x2dc39b83851445 0x84041821d0c7a 0x272c00489071422 0x22010ca071322) (w 0x860108a250e5a 0x34cc0c083bf01d5 0x142429e81651e1e 0x288c17280090036))) (q (q (w 0x86483802100fe 0x14f478781a11ddd 0x804044408382ca 0x71c08c839b118a) (w 0x288c05680d9079e 0x44c004828d00da 0xc3c1d781d1120e 0x1b600d8d19061a)) (q (w 0x2314120829f19e9 0xf3c30288c30736 0xadc51185bd144a 0x1b439b805500ba) (w 0x34647b98fbd061a 0x20c4ee81d1075e 0x6c0a98009120e 0xa8414c8e4680bb)))))) (q (q (q (q (q (w 0x54c02e8b0103ce 0x2400d89fb0042 0x51a010c0090e82 0x1fec5f6828b0046) (w 0x15c5b989dc80bb 0xe14783889f0ebe 0x241c4c8807f1446 0x1b651280210012)) (q (w 0x346405280e508ed 0x6c010857300da 0x382a004c0090e5a 0x2b8200dcb511546) (w 0x2acc525854f124a 0x1b61be8f9c8043 0x38bc424866d0851 0x20e42a87c080ff))) (q (q (w 0x21242e385c11225 0x22044c26f07c6 0xe1407440a58e6a 0x135436f88fb015b) (w 0x23744ed89bd13be 0x24047018a08816f 0x847a340c7a236 0x21e41078ff71f9e)) (q (w 0x17041f18b0514da 0x211442188490b8e 0x2f241378afd1c5e 0x8631c866f09aa) (w 0x3e741d7867d11ed 0x2fb41bc837d079e 0x36b432b87a503f6 0x37ec13c801b0b82)))) (q (q (q (w 0x22c436f8587022a 0x7140e489031212 0x18e405380210382 0x8601e84d5018e) (w 0x22640f88abd1f35 0x37ec7838bed0ca6 0x8446588ed070a 0x13541e880c70c72)) (q (w 0x3a0a010c009007a 0x134c55e8023177a 0x2fb43fd84a10b82 0xe146ed80ad1132) (w 0x19bc36f8f07038a 0x27144e189cd11f2 0x2401e802111b6 0x7141c2805c8043))) (q (q (w 0x28347db8905143e 0x117401088e9135a 0x860048567016e 0x19f41be838302b1) (w 0x8202ec6df01aa 0x1b1406d4021814a 0x3c1c64b88931132 0x18e4337810d070a)) (q (w 0x27e44fe88ff015b 0x27d44e089d313e6 0x159c01e802111c2 0x8605280090ada) (w 0x135448581c51c05 0x28844e789e1144e 0x29401088ef13fe 0x86004856d0ace))))) (q (q (q (q (w 0x23ec052c1c513d1 0x2a7205bc8dd08ba 0x31e0f682cb0432 0x276c4de8077016d) (w 0xa2449440b791ba 0x219a069c2fd06ca 0x3f3c35483e30b82 0x21d47248e0b0bea)) (q (w 0x36626a8803108a 0xebc68c830d05b9 0x2d844c480db86f2 0x280450488c100be) (w 0x264a072c10d007a 0x364069897f01b6 0x27a40e28a15118e 0x154c07280c70cde))) (q (q (w 0x34e03b84d5021a 0x2d8400d85c100d9 0x34c36f85871bf6 0x154c39a80e5018e) (w 0x2dc80b810d00ee 0xf426a83d10ace 0x17fc0448afc80db 0x46cc717408989aa)) (q (w 0xdf457082cb018e 0x1eec3cc84d516c2 0x19bc47283d10776 0x170436f801b022a) (w 0x13542c38dfb0cae 0x87c8d640d391c6 0x34c080840b064e 0x23b42c381151b5e)))) (q (q (q (w 0x2394471866f0e6a 0x405c26a83d100da 0x1b62b380b7007a 0x1ac55988851949) (w 0x7b4063887500c6 0x37ec2e385c115c2 0x152069c587022a 0x16f44c083af02be)) (q (w 0x27144cb8ef700ba 0x2b8202ec9c3021a 0x147c36285010356 0x22944538ab310b6) (w 0x134c02e85f31f96 0xdf41c180d30996 0x75439a89cd13ee 0x43433785531172))) (q (q (w 0x236c4cb89c51386 0x2dc01e901700da 0x83c12a405d8ace 0x29b43d9806d8432) (w 0x1dec3c08ae1160a 0xdec1c085c70b82 0xc5cd817907c6 0x241403b81c5234a)) (q (w 0x28144d68a0d1392 0x25e429e803d202e 0x159c05b805d11d2 0x17664385248007) (w 0x2acc5828c670a3d 0x5e4219877d0ef6 0x1b946eb40b7935e 0x16442518055103e))))))) (q (q (q (q (q (q (w 0x35b2069c53d0b7a 0x2acc624851f012e 0x1dc02e877d0f02 0x356c4048066812f) (w 0x243436285010816 0x30c2033c51f01ba 0x10cc10f862910ae 0x36e2648525121a)) (q (w 0xebc169802b00a9 0x1e7c09681c1039a 0x25c3e08f9902f2 0x2b43378077018e) (w 0x270402f898713e6 0xe0c1be89f51346 0x10b2015c10d16c2 0x43428f80db0a02))) (q (q (w 0x15626484d10cde 0x3e647e5812d01a5 0x20a440f878514da 0x132405b81c100aa) (w 0x17c4c3802b09a2 0x1dc337873513fa 0x274c4f989f9021a 0x23844d189f51382)) (q (w 0x405c2b685670006 0x25c0b84003807a 0x2784086807709aa 0x27fc50c8a21139e) (w 0x405c00188ef1416 0x15b42b3803d0042 0xe004872b0012 0x263c04b84331a55)))) (q (q (q (w 0x147c36290ed141a 0x1df43bd8ab3160a 0x8603b8179135e 0xe00186db0011) (w 0x213c60b816d0be9 0x13543c087851892 0x305c5aa85f48057 0x395446b84010b7a)) (q (w 0x1dc0158b0909aa 0xc59680088057 0x3c1c58e823e8007 0xc561800880ab) (w 0x17e55982e88007 0x2b61318fd50a25 0xe004873d0005 0x1a54162916f0855))) (q (q (w 0x11b489f8c43237e 0x2c1415a85ba8013 0x16a05bc4070cde 0x97431882730d1a) (w 0x241a02dc60d0462 0x29c44fd40d398ea 0x27b45198739140e 0x312480e40db8006)) (q (w 0x1e040fb84130e96 0x9940ba80e10602 0x1fc41c2810500ee 0x288c003868481bb) (w 0x172c47340e18006 0x2d6c68740e5881a 0xd444740eb9f12 0x1bdc0b740a38146))))) (q (q (q (q (w 0x1a1406d83dc8203 0x289450e80031446 0x45b486381cc81b7 0x3e244c8805b0592) (w 0x28444d886770e1e 0x27b451289cb143a 0x2d9c35441298006 0x22645a984d91cd2)) (q (w 0x4ae306889b10f2 0x43fc06e81f71f89 0x465206ec2c9039a 0x417189670096) (w 0xbf409b83a10686 0x4ac06e805b1322 0x27b44d881291a1e 0x272c5038a1d144a))) (q (q (w 0x1edc3c287df0006 0x224c536889f0ebe 0x226c43c889916a6 0xe8a06ec7f10f52) (w 0x39840848e75053a 0x1efc3f58ce7146a 0x73426c843e8253 0xfac02589672162)) (q (w 0xd0c000822714f6 0xbf409b8f890742 0x37431f805b1322 0x1e143ef8a070252) (w 0x29b4520889f0ebe 0x1ea4232889916a6 0x1efc3ce88110fe2 0x224c2548a111362)))) (q (q (q (w 0x27b450e8a251396 0x1eac47585170006 0x1b7c37f889d1096 0x272c50e8a2501b6) (w 0x5da000c00313da 0x10242a1888b05b6 0x1dc8b68d6d1ece 0x1c3c7c4899100b6)) (q (w 0x28444d88eeb0d52 0x287426886550dbe 0xc4f68a251396 0x3e414581de8097) (w 0xe845c5839f0212 0x121c17e80d51f12 0x2dac02d83e11322 0x27b450889b10c7e))) (q (q (w 0x1f7c44d86f70006 0x1b7c37f889f0ebe 0x134432a8479144a 0x37630689cb143a) (w 0x16c4c881370de9 0x222a07cca2513da 0x35b47b3840921f2 0x374775804b01f2)) (q (w 0x1e143ef8a111362 0x29b444f875f0f6e 0x21e444c8b531126 0x227442587ab1136) (w 0x27b451286df0dfe 0x287426886550006 0x23ac50380011396 0x2f2c4ee400181b6)))))) (q (q (q (q (q (w 0x226455e80010097 0x23ac00189ed0dfe 0x651280db0dbe 0x4dc1d08217210d) (w 0x19dc07540dd8596 0xdf42e58f551de2 0x433c06d40eb8706 0x45ec12240018002)) (q (w 0x1d4a075c38301d6 0x8c4509824d00d6 0x2204180831704ba 0x352c40b82af1322) (w 0x119413080eb054e 0x153c37f8ae11022 0x29b444e860d1fde 0x2bfc3c287b71482))) (q (q (w 0x147c32b8829103e 0x277408684ff178a 0x23ac50889b10202 0x1b7c50e800313da) (w 0x3ae5038a2501b6 0x3e606d81010001 0x277408684ff1789 0x4075865501f2)) (q (w 0x2874475800313da 0x651280db0dbe 0x1d240c981f921fd 0xe8c30987e90f0e) (w 0x339c1ae8137026a 0x203c8818ca1146a 0x224c3af8a4114da 0x1b7c50889b1113e)))) (q (q (q (w 0xc4f685050b92 0x3e686786fe81d7 0x36c36f88eb01d6 0xbd2000c001144a) (w 0x4b409b8215073a 0x29b46398cdb14b6 0x1b7c37f8893160a 0x101c30f876b0cde)) (q (w 0x433c00189ed1396 0x40402540eb91d6 0xc4f68899157a 0x3ac36f88eb01f2) (w 0x287451280db0002 0x27ea025c0c90003 0xd475740db8e5e 0x287403e890681d7))) (q (q (w 0x1cbc475804b13f6 0x27dc4ee40018002 0x433c475804b0002 0x1d044fd40018096) (w 0x1cdc11a8a228097 0xc4f688eb0002 0xc62000c0010096 0xc7c18e850721be)) (q (w 0x29942a389910cee 0x1d7c52080a10176 0x17f4204884f1086 0x29c42e28a071652) (w 0xc4f689b1144a 0x288c39289cb09aa 0x344414d83ce80fb 0x23141aa823703b2))))) (q (q (q (q (w 0x26448b687bd21ce 0x2e3401281f30e96 0xc7c18e8507073a 0x29942a38b150cee) (w 0x29b405d8b5310f2 0x1f7c3db875f1482 0x213c42188471092 0x281c59485fd0812)) (q (w 0x26c45128a710b8a 0x27b451180011422 0x272c31f84d50006 0x96511807d0e4a) (w 0x8cc11481490dd1 0x183431a8c57045a 0x96c0c2407d824e 0x49c03e86351d0e))) (q (q (w 0x1c34148407d83a2 0x2c0424483cf118a 0x28740a581d106c6 0x8dc1ce829b1396) (w 0x288c51290e7162a 0x2872050ca6d1482 0x8c46854025804a 0x8cc08c40bb9322)) (q (w 0x49c03e86350236 0x194c383872880fb 0xf7c3e4887320fe 0xaac13a807d0cda) (w 0x288c26a86850c1a 0x27b45388a070002 0x241a07cca1d0006 0x24c4628101838e)))) (q (q (q (w 0x40938e87030a 0x3d40e080030d0a 0x2cfc25e824e8213 0x43408480f8821b) (w 0x183474382ab04ea 0x281c0e085f1024e 0x1a143928a2514e2 0xc4f680011446)) (q (w 0x9417e89cb143a 0x28945388a070176 0x27b40008a230e4a 0x2ee4e58a1d0006) (w 0xc647d68d671f51 0x7dc7528a4114da 0x3e62e282fd03e6 0xc943e8884b0f55))) (q (q (w 0x1bc83c40f981f2 0x312443c8659129a 0x359c5c68b8b0f9e 0x29b41a091031f5a) (w 0x10245df8a471482 0x171417e863f0806 0x36742a540f981f2 0xc07c89ec8213)) (q (w 0x171408489b11422 0x287400189ed1396 0x344205dc0bb1556 0x9dc1cb83cf0202) (w 0x28945388a071602 0x2644392814b075e 0x288c00089ed0176 0x7044e58a1d0006)))))))) (q (q (q (q (w 0x25c40c74025804a 0x9205dc1d1150e 0xc5118685000e 0xbf410e8860804b) (w 0x288c39b802481f3 0x3c1c5268df8804b 0x4262e289070203 0x28744e5800313da)) (q (w 0x223c2cf81ba8253 0x362c49b84991e22 0xfc40c86151eae 0x4090820907fa) (w 0x92a095c6f70be2 0x2d446281c70652 0x3d408d81910dd2 0x3a1c0c281b9037a))) (q (q (w 0x287400089070256 0x241a09ac5bd0257 0x31cc4248673017a 0x200c4008c491496) (w 0x13544d880610886 0x272c00189ed080e 0x287450383ed026a 0x18641018228826b)) (q (w 0x14a4297882b1c86 0x3a1c0c281b9037a 0x390a0a3c1270c1a 0x2ea0a4cedf0d9a) (w 0x40e885bd028e 0x51e5128003076e 0x1c8c0e386dd1705 0x23140de8a55120e)))) (q (q (q (w 0x23404080930286 0x4d40a380818002 0x16f450e89cb09aa 0x4a451283b703a2) (w 0x2312046c0250002 0x241c289818304f2 0x6340c78e870072 0x17c44ee858b0102)) (q (w 0x7442de89cb09aa 0x23400183b70002 0x940948a25143a 0x290470386fe8073) (w 0x37e442288431496 0x27b44e58a1d011b 0xe601280390006 0x7c412582ff1189))) (q (q (w 0x44c1798bed108a 0x4a6483800713ba 0xe60128a1d0072 0x339c2538473040d) (w 0x212c229854b2206 0x22745208a6d07be 0x272c4d88f071126 0xc4f68a250b8a)) (q (w 0x4d634c872d120e 0x50e4ee8a8d0175 0x1b7c0a186d9146d 0x2643968a250b8a) (w 0x27b401c81350862 0xe601280010006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644243509),(1,1761333),(2,1253428),(3,16644743369),(4,5152326320370186281197484010700960),(5,14631420108),(6,235303877836860),(7,8032775075259019681440898671460412),(8,623991299749632836744430034969),(9,980563363679079550956335546428),(10,6862981519123384008744),(11,2039961),(13,4686022490508124348489),(14,1261025489527685125),(15,1270060728543567890),(16,326701314290630675508402098104865258676244),(18,9150143560244072456214),(21,41376602901658491666951614524819709972),(25,517249969199435357967919628016049381752836),(26,123709622493389),(27,20771479601469490648601733597218848800),(28,9150021942712698470422),(29,8322211925),(30,2040039),(32,1013427024415465512),(33,16710942744),(34,747687707828879400),(35,14362550358),(36,7969952807179208827027),(37,16644972640),(38,118760745934983),(41,338957130970386370385866672938974374715433),(42,4686035991408583024669),(43,16174981321),(44,65289004846184688071655570),(45,76775645023133508268646440),(46,31435207616800996093755400),(47,126045458940367050087907332),(50,792724804889280552),(51,3791270980755833655836651119914731005764886548),(52,46691709527483697121235535189749530644),(54,7748766923128263027132948168384520),(56,111225344855152483705151561),(57,33618195134649235024279124785427329936407098884121),(60,38388006850642804067246100),(62,5132063720527689033380465969668136),(63,3936395986000672982351228055842751145809543176),(64,2843682609810570958539891930600834899290529832),(65,1000371008844328908163721314348),(66,110510113611816),(68,172884047721956069092356212328052925136916),(69,136353737678900),(70,309519165554840918497247592470),(72,110510113595432),(73,84122371432488),(75,46691283544885818260332155916989440020),(76,110511187370024),(77,7674633752568625463336),(79,2475676756396874065900678616357727569789894697),(80,309073253839540931184401870853966352886989503401893910),(81,74961702832842008979685478),(82,34155733401242291232997384),(83,31435207616800993208074245),(85,2576145825246059492003441606467592),(86,8486322025807276703784),(87,136904231075936),(88,16711139424),(89,1711436585125715997),(91,8377088290750525302017670955851849),(93,1117011469139124360),(94,63145469517483154905729446549880422429),(95,91270472073256),(98,139100771369092),(99,34155991790795351010910216),(100,2089084),(101,136901412257846),(102,8338811121961370976389),(103,76775645023134608787054738),(104,959364588171845684),(105,1531360218586980377),(106,4612235490570967359508),(107,765084727047614643629508190249),(108,4638727885342091569508521756923187246169137177),(109,17114792032),(110,314470925342952964936547246105),(111,8855450575807930499124),(112,136352931741749),(114,38387896287281850008354895),(115,122060287959187),(116,37783433305404295186980889),(117,123709353992340),(118,16644972668),(119,100067571884085),(120,8855455086004157857844),(121,986406527840714899),(124,257522661221262924919771308054),(127,16644644948),(128,314474553079750608490246610973),(132,614056647492516359343696322613),(134,628941247698978891769859801238),(136,9150657026126594252839),(138,38388006967746843095203917),(139,132505447014564),(140,9798992004),(142,117107988783156),(143,123709689569481),(145,16711139430),(146,117107988668468),(147,127007888285736),(148,614079012620179229981616283688),(149,190836309721703834487544795987587768977151475956752424),(152,7969961830873889316999),(154,74962293047539188296491030),(158,124826276857169123925016614),(159,136902620217416),(160,136347831148597),(161,1116976829354901576),(162,140200014717075),(163,5030609574386443315493234018787368),(164,77077544396111442143993999),(167,120960977658043),(168,118761685901447),(171,118207634522244),(173,100615448461398),(176,807165620775448065564695797783),(177,46691689215361719137991076747621433364),(180,49183545378065376905500901325257498645),(181,9187478466036428816584),(190,97866468073524),(191,132504641216647),(192,9150670555078358393045),(197,972861642218987560),(202,959370085729984564),(204,4685864854623078293529),(206,12281348136),(210,172884213875453066930966378404622432133164),(217,1121512867729408024),(238,569519521424225362099119063190),(240,38387564173822132971020313),(242,314474553079777631738218061849),(245,8486322019207656554536),(246,13577312601638340780073),(247,1139533865390080096),(250,314474553079777618542937489446),(254,1315079681447600132),(255,6862981520772651450408),(258,124825391327875845084078121),(259,277332120254960645426268094510),(262,11611185204),(264,11074052148),(265,15033171992),(274,58654294939653462651035739978771669001),(276,12483674284),(277,96218475716648),(279,100616522227752),(281,127004801294376),(284,51509734987502575441508606129801043986),(286,819750800901324841),(288,1035923583015108649),(289,1035927981531652230),(293,1585329197751181329),(300,1927609364018274324),(303,117112150016204),(305,96768164659240),(307,572004987136548893),(308,11879686184),(309,11879702568),(310,5903647236803147399189),(311,38387453493361539004235796),(312,37480611392548597035008028),(314,1564844),(316,11879456808),(318,34155733401248888772567060),(319,140204578291884),(322,13577312602188096708653),(323,126457260597391),(326,16174686248),(327,12685000756),(329,12819341489),(330,62871669612198455084646532),(333,16980091054),(338,1540278906820091926),(340,1085494518957334568),(341,139103388934184),(342,1148536116775272598),(344,13577884612119143186529),(345,124257967702056),(348,1080982120350908468),(349,9408924972108479905833),(352,8302021209458690121872),(353,844313494799597097621960376375),(358,38387453493357688700248089),(359,959350843269857414),(362,972895731307413637),(364,1040435979809374248),(367,812163626551371777302206136345),(368,77077544414117043620905126),(371,12987016787980630335513),(372,122416283404793580322078724),(373,8191322758109136986262),(374,1116971880009048137),(375,257522661221276443965124845590),(376,284382463449664641104052369694719124818250015682306073),(377,1878069769794977812),(383,110511925633064),(386,1135044009858662472),(387,12282388532),(388,12550823988),(389,12013690932),(392,8855477603456162103336),(393,999917328870219911),(394,968391031362994228),(396,15237433991081509568534),(397,5172608729671458778632950497091625),(401,314470925711887846411140980777),(403,99136086636484343516962823),(405,100059182432280),(406,103366039732276),(407,103366039601204),(408,97867541938228),(409,846774597487591476),(410,103365100077108),(419,1040449725517127830),(420,35893517124226486169167424648781234201),(423,7464238729189780214117109602951214),(425,103365905580185),(427,1481698022776799240),(428,127008023060646),(429,8117549295362765340820),(431,8052958443916097734495101457440774),(432,959376132037197876),(436,84633957858827069777190932),(437,1017926228882333748),(438,41210936202301509376813571558035570820),(439,12819292212),(441,1080973871396167761),(442,15385602461157894611029),(443,7822320310543424069684),(452,136903963369685),(453,1010191111911895880212456988738),(454,12685107252),(455,1017933926738911284),(457,12684992564),(458,16980090932),(460,1139534963693428788),(467,100617260728470),(468,1013430327178879111),(469,1139532216055480524),(470,118759537975432),(474,38387564205347329960124424),(476,110512730841128),(478,1062973771504853198),(481,1022593785491953435013056020567),(482,7464392247960304785539778631827519),(490,1139540462862303411),(491,16711024712),(492,8486403077402335715352),(493,67103426737417438858125462),(495,15237582622516415488022),(500,1459208065542299652),(505,12282150964),(506,9372026980363044241609),(509,16711122972),(511,1022576859423557065249462099972),(522,12027736550504854511622),(523,124826276857168573766492182),(524,16644972670),(528,314473646016451016044577366048),(531,99135754514016877603397637),(532,70620065061555931141512658512138018824),(533,963883583378350214),(535,6896281735733863701921736006631449),(546,7708127775836839348035373819830280),(549,6896712543703238288210665618481172),(550,623991300413729154540505931863),(554,7261652348774667575209982240800791),(562,15053020595190753755202),(564,15101231188),(578,4685909891720541708343),(581,1116972981668618280),(586,1080980469002928149),(587,1080984321119551632),(599,4685981958111276752969),(600,1080987619922878617),(603,68010194893606654997430422),(604,136894835392536),(605,103366374359080),(608,932349587209011350),(623,208915598630972),(624,7637857366808617689224),(625,1117016417277452433),(627,14351864157159685283844),(636,3136176193705483616276),(637,255037713018322819097787834388),(645,11073388584),(647,4612235487822053875737),(649,96768030212136),(654,136345951674393),(659,16711852185),(672,37728467801991923714147593660138508100020136460292),(681,4169401032363879858193),(682,37783433354946641343520793),(696,7464694291124163338986240199745558),(702,123159731970144),(705,3210116290738384977937),(707,38388006967746292936851536),(710,1121515618521759816),(712,56494339993990114379708428226505752596),(715,136904230961248),(720,69820151992636553367388185),(722,9150274191577006022788),(723,9372081020809457844379),(724,9408965491310919418006),(731,138553499295956),(732,90169886793780),(742,1135043459766722610),(743,17614218290707897049534109230584750124),(744,113260906021007),(746,136354543165644),(748,1148541614467752086),(758,9408771827179080302737),(770,38388006895683748143276049),(773,27112816739),(784,6936898554770341732061924385153049),(806,314474552969101674194794111049),(807,1585336894333050960),(812,539068416266718458408634578121970246172713),(821,1135039063399170220),(832,13503521126143398363182),(834,139104865665236),(835,257506036793989633953746829320),(843,72846488530926476014780590),(847,1873559573902893073),(865,1121515609998917704),(883,103374594950229797806350343),(884,131951194325124),(890,124830113842981351662739478),(909,1148549311787319474),(911,4612122919274396909628),(921,1139534415213011092),(930,1022571721747150195295640870967),(932,1769950938648330244),(933,1787965337157812228),(935,124824616366432827151122451),(936,1823994134176776196),(937,1842008532686258180),(940,34155954870293305093668937),(941,4612194978516762591264),(943,3547445),(949,1117019159009239113),(951,1751958533056086060),(952,1769972931565568044),(954,31133049971391630902763540),(961,3514649),(962,3547417),(966,38388006967746292735189021),(970,103366375022644),(971,3547421),(977,3252517),(981,12987079847173117632585),(984,2892073),(985,3481897),(987,3547433),(991,14794766178158820032578),(992,1819512527466643500),(993,1842030525603495980),(998,31435650338658765123092488),(1001,10330424401798990340103),(1007,3547447),(1008,14942340130748496445506),(1010,14905446623357811671084),(1015,8892267488468502978696),(1016,3252549),(1017,124258303909940),(1021,37782068079683264107937804),(1030,15827792847988184350732),(1032,14610298737421724516418),(1033,15385147559110341443610),(1034,15827855906080488570906),(1035,26643054691),(1036,138554573168781),(1037,1878068121400131634),(1038,1896082519909613618),(1040,252565762797351157964002607108),(1041,26297272851903727293145113),(1049,16711950489),(1051,999903580948406414),(1055,103366375276596),(1061,3514721),(1064,140200014692404),(1066,1720444884026351671),(1069,3449191),(1077,279803768797938268057018507284),(1079,131957301805245),(1080,1117003218775326857),(1084,3481969),(1088,1860053722890649650),(1095,136354073264332),(1096,9150431837905331732532),(1099,1116993323170717828),(1104,631424986754742959874925396121),(1105,767554863178799545422083964932),(1113,124807187562548),(1114,84122572824711),(1115,257515709381282286892631638024),(1119,124805576818740),(1126,548888),(1127,136353870692404),(1129,49187358565163374123765973602665807880),(1132,139100503179316),(1139,314473646385412919117069566022),(1158,102762605759835960454053894),(1160,123709488177287),(1168,103912170749980),(1170,114860497212371975625351241),(1174,104465886666804),(1179,138553499295951),(1180,1117009815845118086),(1187,14227914836),(1190,119998505593084561550655492),(1193,1878069767647240212),(1201,3579028655863706599444),(1202,5571353603406752325652),(1203,14647043593583743614985),(1214,1491011),(1229,14942159953224739758086),(1232,32039670540121858879045636),(1236,314473646274736963220564008998),(1237,6051095073207008010260),(1241,136349240836228),(1242,14295277620),(1268,34155733401243940500439048),(1275,562996686692458521),(1291,103367843486942513972305945),(1300,12618144960200965808201),(1302,3579028654214439141384),(1306,1720444885033271358),(1310,31133308234798268361678855),(1312,3383639),(1315,3383607),(1317,3416445),(1319,136903559970901),(1324,84628386433217747979804692),(1325,14093884498193834369086),(1327,3468379716619109343251),(1328,13023973324872827199510),(1334,3383679),(1336,4685981958111478079561),(1338,117110606028852),(1340,37783433377478385121165392),(1342,119859049816219),(1343,138555176222816),(1344,16711123040),(1345,140200014569524),(1347,118757524684936),(1350,119307279958088),(1353,119303454654488),(1355,16644317280),(1357,16711139452),(1359,1148502577643700366),(1364,16980574334),(1365,1032316),(1366,186922815889476),(1367,140200014823574),(1368,140200014921878),(1369,3416405),(1374,3449173),(1377,16711868617),(1378,140203706245310),(1381,1855536379099062297),(1383,89466598545457872397262889),(1387,3023207),(1391,117109934825524),(1393,100616455241780),(1399,37782510923150869070585881),(1403,29319661241973535297241117),(1404,972895731106521223),(1407,3514709),(1408,127005875339414),(1410,3383655),(1413,9335052421375286984858),(1414,7010483406423381401742),(1418,115465033918152339079282710),(1425,136903559970902),(1435,972878135564640392),(1436,136903425769556),(1437,977398229745565748),(1438,9298118361792853803060),(1442,16711852233),(1446,15839543333),(1447,3449175),(1448,14093884496543895789647),(1449,3449161),(1451,31435650338658765257310216),(1454,1724912745834758182),(1456,562996686692458516),(1458,99139259480959275338375193),(1460,262470492258846274375257702404),(1461,1135039062660972740),(1462,132506654711860),(1463,11946795060),(1468,1585320401456832537),(1469,10330424401798520537095),(1470,631421964071222995438324154518),(1472,194072191909948),(1473,4612235510913610252320),(1475,1265541735216627734),(1476,886467830881751647515524251668),(1477,1387141674270367780),(1479,84628017435285879810891796),(1482,75262347457872778935148598),(1484,38388006967742993730805780),(1485,29319919442325929816432660),(1488,136903559987286),(1491,1148542164491976882),(1492,240188780329932554224498057238),(1496,10330559500991047294984),(1498,12282380438),(1505,107763146588212),(1508,1585329197751541792),(1509,1531271707766464537),(1510,4612235510914549776416),(1511,188572754493472),(1514,3121433),(1515,3514697),(1519,314470925933356879279032705049),(1523,8338666980383270805524),(1526,4612068857384620294164),(1527,14647012062339038109700),(1533,208919893876858),(1538,819738700769837077),(1540,14942245541958624911366),(1541,15975348768584749072392),(1543,10810300992229699100713),(1544,972865490711134229),(1545,945843015431082545411668156465),(1546,99136086609449551411879944),(1548,819708462119526425),(1555,123314603042287727034376258),(1558,99135717629532080812924953),(1559,132506655056079),(1560,89464679944432381115809817),(1565,16711950537),(1567,900803494062653461),(1571,1080925488924532757),(1572,3481929),(1576,1139548159443697837),(1578,3579028655863706583048),(1586,136901412503606),(1588,124259109470341),(1589,3136315805293932101652),(1590,15237402456538739040278),(1591,154487088627732),(1592,16711868629),(1594,1531271707766267929),(1604,8523409190731657134287),(1605,1013430327178879174),(1606,1117010917370028164),(1607,10330856742414945779720),(1609,423386199433068564),(1611,38388006841633956014825497),(1612,314470925933311842184455307286),(1615,10330361346456203501573),(1617,124825428261900238379884582),(1622,3800421139085892173844),(1625,140200014921894),(1626,1013431976379195542),(1627,124257968619629),(1628,8855473099851636269140),(1629,1035945576267300947),(1631,127008760733831),(1633,38388006967749042185568304),(1637,16644841596),(1642,1301576577401798660),(1644,628933990896997336276363714585),(1649,8302007728900404772999),(1651,1720444885033271343),(1653,1117016417478811854),(1657,16644841598),(1661,116558434312327),(1668,7969952822022145908869),(1671,1720444885033402430),(1674,123324527485173324740878398),(1675,1396149973036507155),(1676,14429905074),(1679,1585336894333083680),(1681,15503646772),(1683,614085361879020634692341866628),(1684,94569006997636),(1687,136354408882380),(1692,10330505466592283009046),(1697,25502392427),(1699,208915598368797),(1700,136353871487108),(1708,115457101809203891151839319),(1715,1720444882952609847),(1716,130857387614409),(1717,990910129817288852),(1718,99135754491495030974652441),(1722,1072144329443128163047143702532),(1724,257506036793989630105254789128),(1726,76170591758970140204089492),(1729,13023730101353877544982),(1731,31435650401713008532815880),(1732,208919893893245),(1733,1148548762098712766),(1737,10921224649951181832200),(1741,89464311009554755215458329),(1749,4686035998007800332320),(1750,122408425186410819356295234),(1751,119688342092277903713206338),(1760,15385147574503101579341),(1761,279807698323500492044639010848),(1763,1540353673946349590),(1774,1720444885033402462),(1777,1531270608053313561),(1780,3456759802610970293228846808983953707041439748),(1788,1585329197751713865),(1789,38388006967749042185756752),(1797,1585336894332985417),(1798,136903425753172),(1805,15089778950056423038980),(1807,124255820685381),(1808,69521204589670402100478086),(1809,732948758678933967724783665156),(1813,13208377720165357969481),(1814,1040435979809603719),(1815,34156213156237183216386080),(1819,132504910110884),(1821,99136086609449551411879953),(1827,15839584420),(1828,99135754491495030840434713),(1841,31435871731111196889497625),(1845,15200585535083281694728),(1846,436899197472735254),(1850,1387141674270367764),(1854,1585320400517308441),(1857,1531270607113789465),(1859,136349710737540),(1865,108207346853236357722587203),(1870,1013428675696337044),(1889,1035932929870848134),(1890,138552828133500),(1891,986407079945396372),(1892,3579060206902842753046),(1893,1116971878934913053),(1899,1135039063399170237),(1901,194072191590460),(1902,12986944728737727979552),(1906,4685909891720541372436),(1910,1144046262788145329),(1912,2576128490155799620174094440783916),(1921,7600914342913118437519),(1922,1711436586065240093),(1926,3210116292387920879638),(1927,119311306506264),(1928,131957436235919),(1929,1585329197751148561),(1931,10330613552982870097937),(1933,34155991763769906499420168),(1936,436899197473046560),(1940,1017930077441392789),(1941,15237506058024618049574),(1942,8338666993577611968597),(1947,136905304817776),(1954,1139534415213011140),(1955,61147003104704681136571173945312116802),(1956,314473646385412920766806753312),(1959,1040455223477985427),(1962,2576128491667288936085707345477676),(1970,3579078225700204052500),(1971,111225787599515054718165033),(1972,262470492037476332790507159556),(1973,1022632168259496368033604354070),(1974,115154243070420634778779670),(1976,14161494171),(1978,1139534415213011077),(1979,2804229396311583113222),(1980,15101132872),(1981,119687567288493311217205314),(1985,262470492295739760873408970758),(1992,1040453574143393927),(1998,309519165997544756919495245870),(1999,2231322579062905063612209149960214),(2000,999917324843245639),(2002,34155954825252360547803204),(2004,2150098843603716459575852614696964),(2005,89464680084040121072164881),(2006,1540282755446136851),(2007,7969952794534355320979),(2010,140200014921751),(2011,16107044936),(2015,89464347903039054343864345),(2021,14093884498193834369118),(2022,172884213875453066930966378410120191664183),(2024,12101532538946816909380),(2032,14647106643980540108804),(2036,999917328065257622),(2038,108202919607636518232317959),(2044,1000345016090395721732169203716),(2045,15089819494548301324294),(2048,421971238626495623837783361260723659489286),(2056,14610330271413866733609),(2059,1080990367828746281),(2069,1008889885857849365),(2070,1143997876692230165),(2076,1878069768117198884),(2078,10330559509787341668357),(2094,8191210140627239084179),(2097,14093884496544566591535),(2100,1139547059999383758),(2102,4685909891720541290516),(2103,136351724003460),(2105,136349643087893),(2106,314473646385417427662821318694),(2109,314473646385417427662821318697),(2114,1035911484024725525),(2121,1116984526607818884),(2127,1144014920800567422),(2130,16980574304),(2131,631424986754742959875395158166),(2137,1080947480969519125),(2144,1396207697397170198),(2145,1135007721545826428),(2148,123708950913159),(2151,136347830951989),(2157,1139534964834541732),(2168,119861063303365),(2174,99136086532888357612363801),(2176,104465886683271),(2177,1540300897656692758),(2181,14429904948),(2182,1117002668414541833),(2186,3800421132487614603289),(2189,1035911484024823841),(2190,1585320400316342304),(2191,1080925489729904665),(2192,16912449560),(2199,812186592599899358982828531782),(2210,999917328065019987),(2213,38388006895683748143300637),(2215,111225344864155832655675433),(2230,911223011752229737491532685329),(2232,186922681139219),(2248,1711436585461194781),(2251,122609976647877),(2256,14020088513045104664603),(2260,7674638256168252833927),(2263,2292184663154700393794776561139737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613987 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c0e3807f0495 0x1fe31f84d500ea 0x2e2c12382490851 0x226c3ef875f0686) (w 0x1c8c36e86ff113e 0x424512414d85fa 0x272c00189ed0213 0x3e44c84153943a)) (q (w 0x27b4503831b080e 0x287431f80010006 0x4840bd8d2681f3 0x15c41d241598236) (w 0x40e43eb88750682 0x1f8401f87ed03e2 0xfe17e84790152 0x40e41638875229d))) (q (q (w 0x186c1b381f106a6 0xfc12f866b0e36 0xff406682e106aa 0x22d4743823d0856) (w 0x1a244628159030a 0x53403f866d0d16 0xbf42e680bb0c1a 0x1bdc50889b1066e)) (q (w 0x1c2c50e863f09aa 0x16f407c85c30b7e 0x27b400081d1076e 0xe40a989cb0006) (w 0x3c0a01fc025120e 0x162c36881590b52 0xeb45588185037a 0x16f401f89910296)))) (q (q (q (w 0xc00081d1076e 0xfe01281530be2 0x6e428680ef0e35 0x1ec0438e871366) (w 0x18340a6807f118a 0x1bdc19b82fd0b9a 0x40e8863f09aa 0x14e203dc907076e)) (q (w 0x1b5c2c58a7d0b3e 0x1640dc802d0062 0x52c88086e91562 0xfc03d8991028a) (w 0xedc2de80f9143a 0x940a9800103a2 0xe44e585f10006 0x272c00189ed011a))) (q (q (w 0x3fa01cc025143a 0x9401c803f8282 0x1ee01f81348073 0x23c7438faf1365) (w 0x1360e880bb009a 0x96012807b0071 0xef201cc7251445 0x1a340de81b50b46)) (q (w 0x183414d8707058a 0x130c25f81bc80f7 0x1f403d83cf1dda 0x18341558275021a) (w 0x61203dc1d10d0a 0x1ec503408d9272 0xe450e8a2514e2 0x17c40968a2313da))))) (q (q (q (q (w 0x1cdc4e580030002 0x287201cc0251446 0x23e00189ed0212 0x2d5a054cf831f49) (w 0x4ac03080931d96 0x284448380a913ba 0xedc26a800103a2 0x101c50e876b011e)) (q (w 0x16fc2de89cb140e 0x2a600189ed0b86 0x13542fa8edb0eb1 0x272c50380a90177) (w 0x2a600189ed143a 0x20454381470b15 0x744012812d0b7a 0xedc3858a1d09aa))) (q (q (w 0x17c40018039011e 0x6e2040c0011396 0xef437485e50336 0x3f8411989dd0032) (w 0x1834408863306be 0x16a42a284010806 0x1b7436086530caa 0x292c52086ff0e06)) (q (w 0x17d442288431566 0xedc05480810e3e 0x26c450e84d5011e 0xe40e889cb1422) (w 0x4ec09c812d0002 0x20600189ed004a 0x135c18f826d1189 0x22743af884b0bea)))) (q (q (q (w 0x171436f86ff113e 0xbf4040872d144a 0x74400189ed1396 0x9409680010072) (w 0x2ac42de8b7c8103 0x27b450e808f0176 0x281c00081d10006 0x232054c3af05b2)) (q (w 0x18144ee88c50126 0x289448385c504ce 0xd4411780a90e5a 0x7440408991075e) (w 0x272c0008025025a 0xe601c800313da 0x2fb2040c12901c1 0x7440a1818501ea))) (q (q (w 0xa3428981f10002 0x2640708081143a 0x4b400080390862 0x2e043d54039804a) (w 0x1b8c11c40818dbe 0x95412b86ff042e 0x200c3ef87b71496 0x4e42a18e3b1016)) (q (w 0x23616980750c7e 0x1864374819b21e1 0x362c5c581f118d2 0x18fc5038f1101ae) (w 0x1512049ca1d1396 0x1b0432a87530716 0x290437f8703021e 0x21144218a4b12a6)))))) (q (q (q (q (q (w 0x2a626a871f1bf2 0x101c31e82051cd5 0x400203ac4d700ea 0x1d7c5368b8b1ace) (w 0x1bfc44f88930fbe 0x2e2c6b38238819b 0x210c3ef875f14da 0x17141918df9109e)) (q (w 0x4e401c89cb1422 0x2aa400189ed004a 0x2ed206bca23143a 0x2c041cb866707aa) (w 0x27b45128a71140e 0x4b44e58a1d0006 0xd3453e84c081c3 0x41a42d681d1075e))) (q (q (w 0x1a14070c12d01c2 0x264439280010006 0x35e0128a2301ae 0x231405a85ed0125) (w 0x16f404681b9037a 0x284450384070176 0x27b450e89cb025a 0x40e4401408d8006)) (q (w 0x1fc47f0912f03ee 0x223a049c5431ef6 0x24c23c825f174e 0x23140dc85ed01de) (w 0x26c4054807f0b7a 0x18fc26a812d1422 0x4ec09c83371396 0xc4f6860d0a2e)))) (q (q (q (w 0x74450e808d120e 0x2d82046c3b70002 0x2344ee858b1822 0x40408a2503a2) (w 0x272c01c8025025a 0xc4f68a1d0be2 0x16f405d408181ae 0x28744e58a071142)) (q (w 0x6f42cd8a7c811b 0xc42e88539153e 0x1ba40908185010e 0x7442d4808d0476) (w 0x1b441d88aaf028a 0x162018cab10dae 0xec40e880310b16 0x2044c88153028a))) (q (q (w 0x400189ed01ae 0xc6012812d0be2 0x28942e286df0199 0x4ec09c8a111362) (w 0xc4f687371446 0x18f465140818e5a 0xa041ae8770811b 0x2c04282881510da)) (q (w 0x23450382070d02 0xe742678351042a 0x3774673864f1c16 0x2274536884b146a) (w 0x3b436f86ff1126 0x28444d88a250b8a 0xc4f689cb025a 0xc404089910d32))))) (q (q (q (q (w 0xc439680250072 0x1a14546804c804b 0x10c44f68a230076 0x940008003007e) (w 0xc840878270804b 0x3eb41428fa90472 0x290418c8879073e 0x212453087df0ebe)) (q (w 0xbf42e2884f1086 0xf9419e8d148063 0x1bc6c38253182a 0x1f0c3e082390ea2) (w 0x2d4c43c8d67050a 0x21243ef87b714da 0x1eac4278843108e 0xc8c31f84d50b8a))) (q (q (w 0x1f201cc13b0272 0xf7c2a5866d0802 0x281c24289dd0002 0x17144e58a1d14e2) (w 0xfe520800313da 0x210c01f812d00f5 0x42f88a71140e 0x28944e58a1d0f56)) (q (w 0x288a01fc00313da 0xfe4e5803f011e 0x1cdc51190cf0049 0x16c503403f807e) (w 0x28944e58a1d14e2 0x433c076404d93da 0xfc4c8804d00b7 0xc201fc003004a)))) (q (q (q (w 0x28444d887ab0072 0x135400189ed004a 0xfc51283230c7e 0x9450e90cf1396) (w 0x282018c02500b6 0x210c4238b5301c2 0x451186850f56 0x29c4503803f0b8a)) (q (w 0x289400189ed143a 0xc601889911396 0xc401cc6f70e85 0x324012805b0be2) (w 0x1a140038025219e 0x9486780031446 0x9608d82ce800f 0xea018c0870b49))) (q (q (w 0x940c4403f8282 0x15ec0ed8e870316 0x400389fb0082 0xc03c89ec8083) (w 0x27ec39c8a230226 0x1044ee8cf3000e 0x10600389fb120e 0x3b1c7b8809f111d)) (q (w 0x352026c1870372 0x62407a8907070a 0x1b7c00081db0af6 0x1c4fd87391446) (w 0x1c4fd87390b9a 0x16e512899105fa 0x16c03cc00701b5 0x39d407e854080b7))))))) (q (q (q (q (q (q (w 0x224c3ef875f1716 0x26c41c286ff113e 0x10400189ed1422 0x288c48380190dbe) (w 0x3a1c00389fb0e72 0x289203dc0011322 0x16c50e807b00f2 0x16c003804a80b7)) (q (w 0x76c1d7805880b7 0x400389fb00b6 0x1b4c65b8cc280f7 0x225c1fe802f1a12) (w 0x231416984d900f6 0x12459b8a230062 0x18fc02d81db0e72 0x27ec2bd89cb0082))) (q (q (w 0x27745128001000e 0x125c53e402f943a 0x138a018c0b51c5a 0xc401280c31d8e) (w 0x6f42bd8607096e 0xc60a581d30372 0x16a401286f10099 0xc467585af2192)) (q (w 0xf0418d81bd0292 0xc0e9814b0bbe 0x4017857b0082 0x277402d800713f6) (w 0x1d0400189ed007e 0x1a12012c00713f6 0x1544ee402f8b62 0x429451180318962)))) (q (q (q (w 0x1c4fd8001004a 0x27ec0188000807f 0x2892018c025000e 0x1a1201fc907007e) (w 0x21c41d640418962 0x52c303811f0582 0x4012858503a6 0xfc4c8800713f6)) (q (w 0x3c0c58680588093 0x1360a583af0312 0x942c281d30bba 0x264400389fb0002) (w 0x16201fc049007e 0x52c1d78e9d20ba 0x76c02685dd03b6 0xbc51180311322))) (q (q (w 0x16140018907007e 0x1c4fd8001004a 0x1c4fd8741144a 0x940018040805f) (w 0xc6000800713f6 0x2bfc29183e108bd 0x277427f811304b2 0xc451183850962)) (q (w 0xc4f68585120e 0x25400389fb09e6 0x1d040128001005e 0x603c800713f6) (w 0x289a003c2bd037d 0x287c1828a0914e2 0x19aa012c03d13de 0xbe289861704d2))))) (q (q (q (q (w 0x23e2018c3851705 0x2414480890b14e2 0x10639a8000807f 0x27c447e8101137d) (w 0x2ec4e7404993d6 0xe148a58a0b1442 0xf40018049007e 0x1354018404d8002)) (q (w 0x1b7c4f588fd137e 0x27c44f780490b8a 0x1342268a1e8063 0xc4000803d0b8a) (w 0x1b6c00040498006 0x237c0e28030809b 0x1afc112403191fa 0x18e40748bc91e36))) (q (q (w 0xe14577840709aa 0x282c4dc8a21139e 0x134024802511de 0xc0208031007e) (w 0x23ba024c001007a 0x446c47488db14e2 0xc401f8049038a 0x104000803d0006)) (q (w 0x12636f850e8063 0x261c05b88930dfd 0x18e41c286df0092 0x27cc4f188ff14fe) (w 0x84c4fc89c113fe 0xf400180410062 0xc600080170002 0xc4020c72b0001)))) (q (q (q (w 0x12600b88e88063 0x10c44fb86c30db5 0x27bc1c2804711be 0xc400080030e6a) (w 0x15600b88e4809b 0x383202cc01711dd 0xc1436d405b968a 0x401d805a80f3)) (q (w 0x1e3202dc04d0062 0xa2c70d407b8b8a 0x136c2698c270046 0x2bdc7b287fb17da) (w 0x2372011c3850226 0x10402c407d802e 0x7140218fb700f6 0x1a6c1e98e928083))) (q (q (w 0x2cc01186bf0d46 0x216444e8d431e0a 0x2f2c57b82f315fe 0x2ce203dc105070a) (w 0xf47db807b168a 0x1ee1c28dab0862 0x3edc02a80230971 0x403d88cd0862)) (q (w 0x8e02d804d0062 0x8a03dc72b00b1 0x4026805b0082 0x242a011c0310862) (w 0x2d1447d81e10e56 0x23f448280171196 0xc400080030046 0x274c0cc80ae8047)))))) (q (q (q (q (q (w 0x23fc5408385168a 0xc4011821313c6 0x2001c0010006 0x237a001c0030e7e) (w 0x1d1452d4023808e 0x462018c66f14da 0x2d5a020c091010a 0x5c46d4047899e)) (q (w 0x13666c8a0a802f 0xa02dc3570885 0x1082000c0010e7a 0x188418c40038b8e) (w 0x2062e28a4107be 0x1c42043c73f13e5 0x3e42046c6750b8e 0x33540e6408f8b7a))) (q (q (w 0x24e2ed8cb48123 0x1f8204acf910231 0x447468f8dad1dba 0x2862d983aa813f) (w 0xfd426185e90379 0x3d3c06740a99ad2 0x2ee63a88fe8167 0x12059c56b0165)) (q (w 0x41c740c38002 0xaa415990f10452 0x43068b6d185e 0x2ac456f90c28193) (w 0x462066c001060e 0x144c0288b3d0b72 0x142c14689b504c6 0x159457c40cf8002)))) (q (q (q (w 0x3560008509062a 0xbc53a8cbf0231 0x49c15984931dae 0x4285860d1c8e) (w 0x8cc65f80be81af 0xff48cb809481c3 0x14b40a840958a12 0x47409281190142)) (q (w 0x5a469c40ed8002 0x1942de831281df 0x194c135822b1b86 0x1b4462883d50452) (w 0x142c1ca832d0612 0x4c422d40f98002 0x159c1f88315083e 0x31c451140fd8002))) (q (q (w 0x23ac78786da81ff 0x41629e81018186 0x3e2084c12505a9 0x1c94512866f01da) (w 0x13542848a070ed6 0x3544e58737143a 0x31c419a81251366 0x42858395032a)) (q (w 0x4940e289b301c2 0x6544598335120e 0x41428580ff072a 0x338a06ac00118e2) (w 0x3d1408e89b307ee 0x27ec3998f750ac6 0x3fc2848c7101aa 0x29b404140d58002))))) (q (q (q (q (w 0x366c27d87ad1336 0x57469785608107 0x142436a80f121b6 0x3d44f440e18002) (w 0x7c40ca80e10666 0x46bc200840b0106 0xe54055821d05a2 0x31c33789b11422)) (q (w 0x241c03b863f09aa 0x27ec39b8a1d140e 0x23ac04589cb0e72 0x407f80d50186) (w 0x236410882b88107 0x147404140e18002 0x3844c8873913f6 0x3fc06188eb0e6e))) (q (q (w 0x23140ea81ba8107 0x8a403f819f0182 0xe642d680a104ea 0x25469783090a72) (w 0x14240ca90db0666 0x27ec04589cb072a 0x4483860d0e72 0x286834835a80ff)) (q (w 0x178c585819b0129 0xd1c83480a11ad6 0x142403f82111a92 0x23c4d9407f8002) (w 0x3d408e812510d6 0x1cdc50e850900fe 0x1ce44fd808b1396 0x27ec041851d0002)))) (q (q (q (w 0x35406188eb0e72 0x3fc39a8aab01fe 0x17f42e28a2480ff 0x29643c2884f0e4a) (w 0x241c07a84d5038a 0x12ec19a8a1d1322 0x22c4e5850b0e6e 0x439c89fb072a)) (q (w 0x4dc69189908107 0x17145388ba9140e 0x2aac047c00109aa 0x1cdc50e8907038a) (w 0x27b439c89fb0106 0x23ac511808b1396 0x20e000807f0186 0x25610a8061017d))) (q (q (w 0x33c39580250db5 0x960418a7f00fe 0x4203cc0790105 0x1fc5918079019a) (w 0x20c01e80c311da 0x29c403c4011804a 0x44513873d143e 0x2c8c01e8a7f1412)) (q (w 0x285a008c07f0106 0x12bc203898f179e 0xffa012c5c5038a 0x213c4218785003a) (w 0x281409b84d50bfa 0xfc0e280251312 0x20a00ec70b0b8a 0x3eda008c0110e6a)))))))) (q (q (q (q (q (q (q (w 0x14475402597be 0xc2c07940058002 0x41088c68807f 0x1fe8d0881280f3) (w 0xd141a082170fc9 0x119408187528107 0x30618580d08143 0x272066c0010211)) (q (w 0xaf46a48d2f106e 0x144c13d83b303fe 0xa340568263136a 0x22c0028165066e) (w 0x4064850b022e 0x17040d2409d943a 0x3d245a88a5b0d52 0xcdc4be86df0cde))) (q (q (w 0xa1c41b82de815b 0xedc2f582ad0802 0x3264e5876b025a 0xcc403282fb2181) (w 0x18488680f504f2 0x2894064817702e6 0x2d4c43c9191015a 0x1f7c3c28a4b14da)) (q (w 0x211442188471092 0x281c0e28e7d109e 0x135406b89070ed6 0x1bdc4fd809d0d32) (w 0x284428580050022 0x2b6000808b1396 0x176204ec09d13d9 0x24a064ca251a92)))) (q (q (q (w 0x35240ee4093825a 0x17c41ce8a970bb6 0xbec5fd832c819f 0x22943ef8a4b0682) (w 0x24c0678a5b115a 0x281c3978a250dbe 0x33404e869901ae 0x1bdc4f680ad0ac6)) (q (w 0x4045850b0022 0x27600080c08127 0x26d4289909304c5 0x4285809d051a) (w 0xde44b3800e815b 0x1e14525833502ee 0x213c42280f501ee 0x2f247368ec912c6))) (q (q (w 0x7140568a1d09aa 0x25f400889fb120e 0x272c508850b066e 0x140458093026e) (w 0x136445b400f8002 0xb7c03080448183 0x1163bd880102ee 0x854022803119e5)) (q (w 0x1dac50384071cc6 0xba022c1371396 0xacc0788493197e 0x4437b860d1c8e) (w 0xbe000850b013a 0x85413c848b00c9 0x101c0e18e63118a 0xbc3b58a07008a))))) (q (q (q (q (w 0x2b404e8907143a 0x22c4e58093001e 0x400280110a16 0x44746d78b78801f) (w 0x5a45f787b51096 0xcdc4be8179193e 0x18f410e81c500ee 0x1f1c16b402f8002)) (q (w 0x17fc04f828309ae 0x213c0368d9b04aa 0x1e145828a6d0f66 0xcdc4be877b0f02) (w 0x18f410e81c500ee 0x1140178176808b 0x1064017c1c500ee 0x144838a11143a))) (q (q (w 0x4007808b1396 0x266c3db8ff8808b 0x1f34427840b004e 0x13545e48f1b18aa) (w 0x25f410e863d008a 0x3c4e58077066e 0x241c00281c50116 0x178439140278002)) (q (w 0x60434182bb0dde 0xd8401f8118808b 0x178c6a48f910ac2 0x1834284818100f2) (w 0x234410403f8002 0x40c3c28a6d0fa6 0x27a4427884301ee 0x287431f8bc91e36)))) (q (q (q (w 0xcdc4be86df007e 0x22c00789cb00ee 0x241c0088005038a 0x44f68027140e) (w 0x5dc09682ac807f 0x3c6c42784010f0a 0x11450e863f1792 0x9c503803f144a)) (q (w 0x272c03b8337038a 0x241c002800f0116 0x2872013c00113da 0x1b7c067874120ea) (w 0x18f410e861f0ac6 0x3c00880c91396 0x27ec2b180cd0116 0xfe00089ed004e))) (q (q (w 0x14d41d483611915 0x281c6448ceb0146 0x9c4fd8563007e 0x9e00089ed0a12) (w 0x241c02581c50b41 0x272c0139115140e 0x4002800f0116 0x714047403f8832)) (q (w 0x12e0e180c0808b 0x25f43f085cf0105 0x2d343434065866e 0x19414082d10cd6) (w 0x291c52086f52206 0x5dc45b877b09a2 0x18fc03b83b5026e 0x1b63068b6b07c2)))))) (q (q (q (q (q (w 0x1954268880d0019 0x1b9c8818f68801b 0xcdc4be8a471482 0x3efc3528e48811f) (w 0x224c3d688010e06 0x69c0d4800d011e 0xed409b80f70206 0x192006c63f00ee)) (q (w 0x31248818e4909a2 0xb445238a410dea 0x2e3c6bc877b0f02 0x1dc1da8137001a) (w 0x248d4400d8c7e 0x19ac0ca82971366 0x7c430b88191dae 0x12c462806d001a))) (q (q (w 0x1bdc03c8b6b07c2 0x281c306853d1422 0x2a5c385863f222a 0x1dc07585d5026e) (w 0x2874008804513f6 0x272c0138907007e 0x4002800f0116 0x228c1f280648013)) (q (w 0x371a006d103162a 0x13b4051860709fa 0x119c23580350b5e 0x1aa4387894c806b) (w 0x3bc47ce865907ca 0x43f47b3800d073e 0xed406e833712fa 0x4dc881863f00ee)))) (q (q (q (w 0x9d41408082801b 0x1f8402781bd073a 0x3426284d1052a 0x231405a80350baa) (w 0x312443c910322da 0x291c5208a6d0f66 0x2e3c4d9877b0f02 0x2407a811d024a)) (q (w 0xed402289fb152e 0x1dc508833712fa 0xfc50e863f222a 0x4dc483800f0022) (w 0x1404580271396 0x2f2406d40098002 0x1dc0bb8785109e 0x4dc007803f143a))) (q (q (w 0x1404580271396 0x360008009144a 0x289400681c501b5 0x2600289070012) (w 0x462006c70b0071 0x144c13189b500a2 0x2fc1499100801f 0x3a013c22f04c6)) (q (w 0x4285809d051a 0x2b7c01389b2801f 0xc1c28584bb013a 0x9e00080091322) (w 0x2dbc1d38adf1919 0x244c8830713da 0x2845cd40358002 0x3c840238a3d14be))))) (q (q (q (q (w 0x1dc0e285c50006 0xe36f84070c7a 0x2da40148d9315c5 0x30b46b6906f08f6) (w 0x2dc2e487ad1002 0x1d0450e84af076a 0x4428b800313f6 0x18f403b89b11422)) (q (w 0xd42038005004e 0x348c503808b1396 0x26441838adf120e 0x2142013c0010012) (w 0x2b7c0138a2520de 0x40048991060e 0x14c0ab8e208013 0xd60738118804f))) (q (q (w 0x185a01cc6db0011 0x2f0c45f83f71dae 0xfe00080110dee 0x52022c73d0011) (w 0x2cec00ac3cb071a 0x2744da81190db6 0x11e00080090a16 0x3edc3958027139d)) (q (w 0x159c284803d1386 0x283401789048097 0x12c01e8509004e 0x2407e8567019a) (w 0x9c4fc402f8022 0x159c0668509005e 0x44004803d01fa 0x27cc88d8348804f)))) (q (q (q (w 0x14240b28027140a 0x334025803d202e 0x4400480fd0ace 0x2882013c0090e7e) (w 0x35f407a872b0056 0xe2449b816b0b36 0x12c28486f70be2 0x2407e8567019a)) (q (w 0x22015c0270022 0xac057402f8e7e 0x1140808027005e 0xd22013c009008e) (w 0x26044c780cb1832 0x159c07e9017004e 0x404004803d0a12 0x3ba013c047008a))) (q (q (w 0x315442787850f6e 0x135447e81c51792 0x16342bc807713c6 0x27ac10e863b0072) (w 0x11c013898513ca 0x2401e8101008a 0xbba013c00112fa 0x291c7b5402b880e)) (q (w 0x94c0148440805f 0xa640087ad00de 0x1414514807f1059 0x17e426781cb08ca) (w 0x3f843a9879b0bea 0x19ec44988430052 0x17143268075040a 0x18f410e84070dbe))))))) (q (q (q (q (q (q (w 0xac03d81390276 0x15c00b800f0c7a 0x154013897d0022 0x162014c0090086) (w 0x2d1446d872b14e2 0x12400480430a4e 0xa600480270052 0x204015c5c51595)) (q (w 0x4dc39589cf11f2 0x245a280270052 0x398c04a805a8097 0x7479b863909aa) (w 0x4dc01e804b080e 0x3d45a280270052 0xe40228b3b007e 0xe600080090a16))) (q (q (w 0xe4091801d1385 0xa4004803d168a 0x2200ec045004e 0x1cac0264039968a) (w 0xf488a80250072 0x11401380290012 0x360c5e44025803a 0x281401c89c32236)) (q (w 0x4dc022801d004a 0x2401e802902ca 0x1cfc109401d804e 0xe409f40258012) (w 0x9c0128009222a 0x74043801d008e 0x23da00ec009007a 0x1c9c1eb89950006)))) (q (q (q (w 0x25f40088699001e 0x2401e89891316 0x400e832b004e 0x26045388c648007) (w 0x9c001898f0072 0x2400e803d1312 0xe004801d0196 0xfcc0aa892d0231)) (q (w 0xc1838adf06de 0x400a40038002 0xcd44598f2c8013 0x3fec486400f8002) (w 0x352407180068023 0x2140208ec30486 0xee4697860d117e 0x38dc5f3851304c6))) (q (q (w 0xc4ee850b051a 0x1e00087371446 0x1df4034838705e5 0x53c1144015838a) (w 0x1a5c33086630016 0x13843f7823d06b2 0xbdc0ea817f09ea 0x5e478b8061118a)) (q (w 0x41cc39b85b7038a 0x14483816513ba 0x5400185f1143a 0x1cdc51186df000e) (w 0x3b944f6897d143a 0x5948398907038a 0x1e00189dd000a 0x1840288c8f1c41))))) (q (q (q (q (w 0x144c13186d30c1a 0x4285828d17ce 0x288c36f801506d2 0x27b4003858f0e6e) (w 0x71450e85f11dca 0x59400189dd20e6 0x1e4be8005120e 0x27b4005c1371e19)) (q (w 0x28740038418802b 0x5cc27c8b86800f 0xe543818a22803b 0x1874459865306f2) (w 0x292c74183e10566 0x231478988451566 0xc4ee890705fe 0x1c00280010a16))) (q (q (w 0xfbc697836c804b 0x400186190fe6 0x17c436a86d70616 0xcb4000869902ca) (w 0x9e00089ed072a 0x2e405a80c50451 0x19bc13785bd037a 0x9d46a480a9140e)) (q (w 0x2894013820d0422 0x288c4f6872503aa 0x23140e286990076 0x277483989070aa6) (w 0x1c01281650006 0x1d0a013c001000a 0x1bdc34c85f10e16 0xf6c175836a8053)))) (q (q (q (w 0x2b146c586cf04fe 0x8f41ac8f11214e 0x4b40de80b9016a 0x58c2f583b702e6) (w 0x1a6429e8029144a 0x284401381d5038a 0x41cc2a988c512fa 0x9400189dd120e)) (q (w 0x4003800502ca 0x1448381c5002a 0x564c8800313ba 0x33ec0e289651c41) (w 0xcb407a86d7120e 0x1a641ca8311066a 0x17c400281650b1e 0x1c00a89cb09aa))) (q (q (w 0x277401d89ed1446 0x96000850b0006 0x1dc48390730149 0x27740028165004a) (w 0x1c00a89cb0006 0x292c58282f0804b 0x210c4f685eb1566 0xb9c3ba8a25108a)) (q (w 0x1dac4839073001a 0x163c34c8311140e 0x27744e585f102ca 0x28b2006c0010006) (w 0x3403b890720e6 0x27744e584d502ca 0x1c00a80250006 0x1e4be80051322)))))) (q (q (q (q (q (w 0x1a006c00300f9 0x1c02480158e7a 0x9e1bb8334804b 0x287a014c4311f6d) (w 0xc24a40398e6a 0xdcc694809a807f 0x2e0c0f5802d098a 0xa3c00483cd117e)) (q (w 0x3c5f383790726 0x142c79b803f0dbe 0xe40148165007a 0x5400189db004a) (w 0x82004c001000e 0x28140049017188e 0x9401489c9007a 0x1c00a800313b6))) (q (q (w 0x4285800e8013 0x5488f8008801f 0x340034009804a 0x40018026801b) (w 0x3dda00ac0010a16 0x2d3c2078aad1f5a 0x229c4738ab31b82 0x35642e28b99114a)) (q (w 0x23bc01d84ff0dbe 0x10c4561872b0046 0x8e39a91208043 0x1cac00a8d8911dd) (w 0x1edc46987cc804b 0x9e00085ff109e 0x10141f380331219 0x292c5598f1b0f9a)))) (q (q (q (w 0xa626a85ff108a 0x1bc3a8803322e1 0x232c6a387c10052 0x9419381ed1ece) (w 0x2acc5258b5310f2 0x17fc42288471092 0xf41ec80550046 0x10c010801709aa)) (q (w 0x195c7788d0e805b 0x37ec5368b510b82 0x1b7c3378587022a 0x1cac01288ef1126) (w 0x1bfa012c03d07b2 0x102c525890d0352 0xb0c68781f5114a 0x6c2e086571de2))) (q (q (w 0x19bc2c381151bf6 0x232c39588ef0dbe 0xb40118025043a 0x135401e83d900aa) (w 0x30c0218021002e 0x24003897d001a 0x3eaa006c0010656 0x23ea00bcf130f62)) (q (w 0x32e456189d1059a 0x1a64001872b13c2 0x3a447d4021807a 0x26f400a84d506f2) (w 0x27844ef86df0042 0x8e001872b0e6a 0x23ec0e2899b13d1 0xb44205839f0f82))))) (q (q (q (q (w 0x1b7c05591af1352 0x8744eb86991972 0x18ec03b84d5018e 0x26f439a89df1672) (w 0xc4a380230042 0x136c0744021807a 0xbfc1bc88fd117a 0x142c0f286df001e)) (q (w 0x8e0008ac3149e 0x31d44648ab30d3d 0x1cac4f8890b05fe 0x340108ac30a16) (w 0x44be80070012 0xde464b8900804b 0x1b7c011800f1976 0xc5618a4f004a))) (q (q (w 0x25f40048021007a 0x222012c007001a 0x273408381c50c72 0xb6000866f1242) (w 0x6bc3c58503003d 0x23e461f87bf085e 0x2f243ad8b83138a 0x2af444f879702ca)) (q (w 0x1bfc44e884b1132 0x18e46fd401f8dbe 0x7c0e285f311f2 0x215404685c11f3a) (w 0x1bfc4498a6d1f96 0xa3c153802d0dbe 0xde4010866f0e6a 0xda00fc001002a)))) (q (q (q (w 0x242c15381c509aa 0x2aac395828f139e 0x400a8379003e 0x240436f80e8803f) (w 0x270c39a84d51412 0x541bc801f0246 0x1c004803d004a 0x112a00fc00d12fa)) (q (w 0xb0c37d8dfb17aa 0x9bc2e385c11f3a 0x41c0e2839f0742 0x19bc4f388fd1352) (w 0x1b7c10e863b17be 0x446c77289e4804b 0x2b0c5278025210a 0xb60108165007a))) (q (q (w 0x242c4f881c50015 0x84016872b1586 0xac456b86248017 0x1cd44e6402d8c8e) (w 0x29e42e08fcc8067 0x135400d8587022a 0xfea00dc6df0cde 0x102c559890d020e)) (q (w 0xcc8d780d9080a 0x2c80b866f005a 0x8740108699007a 0xa1c8a285548067) (w 0x170409681bd1f3a 0x9bc00e85bd0b8e 0x23e461f81d5038a 0xe7c1d0801b1172))))))))) (q (q (q (q (q (q (q (w 0x1b7c01289a9073a 0x19bc01680170066 0xf480b8165043a 0x5e010800b0d32) (w 0x270c842911b04f9 0x840b2803d002e 0x1e846ba40178016 0x5d403384e71052)) (q (w 0x1dc10e80a7012e 0x17c3d2401b8002 0x3c6c01388450816 0x7603b84d51792) (w 0x21fc009834f0689 0x1eb43db8f6d148e 0x743a58e2302ce 0x302408580fb0f4a))) (q (q (w 0x46bc202840b0036 0x135403b80c7043a 0x19c400d40138002 0xb2009c4d50026) (w 0x1cac4e7401b8c8a 0x594395902c803b 0x7454d801b0026 0x2c80b8021043a)) (q (w 0x48c00b8699007a 0x1c4be801f002e 0x23da005c00d0012 0x26041bc84d501d2) (w 0x264c01186df001e 0x243958735132a 0xc4c1803d1312 0x4e003800b001a)))) (q (q (q (w 0x26244c281e5149d 0xa47a34017807a 0x212420582cb10f2 0x38bc1f185c70b82) (w 0x1741378bc91e36 0x1dc47b8c05038a 0x5c561898109aa 0x262c0b2897d172a)) (q (w 0x18ec00680031306 0x2c4c480090026 0x2c6328007007a 0x41974007800e) (w 0x2e00083328013 0xc1a006c0010615 0x40fe40138002 0x6e0008794802f))) (q (q (w 0x5f200ec0011121 0x4459401f8002 0x8e00088ce8043 0x24b2012c001107d) (w 0x471140278002 0xb60008a828053 0x348a019c00106dd 0x488540378002)) (q (w 0xfe000850a8073 0x672021c00107e5 0x406f40458002 0x60008310808f) (w 0x126003859713f5 0xf9c17487a50051 0x1ecc3c1852516f6 0x1f5c3ed87dd1566))))) (q (q (q (q (w 0x1d04024404b80ee 0x13e4118906809b 0x124026873f1439 0x2384003857c8093) (w 0x2b0c4fd404d800e 0x27f439a89fa80a3 0x1c0284053800e 0x854795889280a3)) (q (w 0x325c13186ff0d8a 0x19bc31c88ff0796 0xf400a89f306f2 0xfc02889c113f6) (w 0xc00389d3009a 0x5602480530dbe 0x1b2428183e71bd1 0x292c6f185252322))) (q (q (w 0x7c44d540519566 0x1ebc42c8d9b0c4a 0x23fc815804b00a2 0xe7c1d08ac31382) (w 0x874337863b1352 0x544fd803d13e6 0x1340b280530dbe 0xc4e9804912fa)) (q (w 0x3a00ac00713ea 0x274c47f819906f2 0x3b1436f821313c6 0xc00a800703de) (w 0xbc40f80ba801f 0x27cc10e866f0c76 0x4dc00789fb007a 0x274c00a89e30426)))) (q (q (q (w 0x3e02480070006 0x194c1bc80210c2d 0x1200ac6fb0dfe 0x136007804b8e7e) (w 0x24440f580e70081 0x332c2b58fcb0b7a 0x1cfc0248a07007e 0x292c00a4041801e)) (q (w 0x332c36f8041114a 0x56007873f007e 0x137c1ba83790041 0x1cfc66540219496) (w 0x182470f4041801e 0x10147158071087a 0x229c42d8b530992 0xbb2029c8a910f2))) (q (q (w 0xde41e783c504f2 0x2bfc43c889d0dfe 0x1561ce86df104a 0x2c145eb887300e5) (w 0x13242028e2b10be 0x149436283e30b22 0x2a5c83980550a3e 0x21543898fcb0742)) (q (w 0x284429e800712fa 0x1dac02086df0cde 0x59400189dd0092 0x13450380151396) (w 0x119202ac00f0e7e 0x216c4928fed0022 0x14c5598a4b0042 0x10402a88a5114e)))))) (q (q (q (q (q (w 0x281c4e5866f0ed6 0xc00a89dd1422 0x1cfc01f804912fa 0x2008c04d001e) (w 0x1a6400180110166 0x46007870b0092 0x5646d88331395 0x272a010c12f1761)) (q (w 0x281a026c03d0166 0x58431440538e7e 0x19bc582813d005e 0x1d44281852280ab) (w 0x15e031806b07d2 0x15c01480190069 0x1e8402a87ad103e 0x1dbc32a87f70ffe))) (q (q (w 0x464437d87c30f82 0xe841cf853d12fa 0x284436f821d1352 0x41cc48885db0ad6) (w 0x18ec337890702ca 0x1244e580110096 0xc00784690082 0x3db45828454806b)) (q (w 0x15ac2ed80351126 0x18ec337821d1396 0x1cfc008800f0092 0x1340294035801e) (w 0x1c2c0248699006a 0x41cc0284035801e 0x7c46cd87af120e 0x23ac508804912fa)))) (q (q (q (w 0x21bc7f4800a8097 0x186430b8f290926 0x4b430484010096 0x2c1401786250c52) (w 0x10c434c8003148e 0x30c10e80490c7e 0xf9c08585248017 0x40443d18017005f)) (q (w 0x207c6cd8c3105a2 0x176c475800b0f5a 0xc2348a110186 0xe841cf866f043a) (w 0xd431f805320f6 0x4400780410dbe 0x2e007873f0092 0x464434d80a71f51))) (q (q (w 0x25f448390730df6 0x23ac50880490c7e 0x164200bc03d0186 0x2d4c22083e320e6) (w 0x1c4be8899157a 0x1dc50880490c7e 0x241a025c0c311d6 0x12c026c0171a8e)) (q (w 0x19b433a86370802 0x14f468b8d0f146a 0x3c23480490dbe 0x183401a80410006) (w 0x2c01e80c311d6 0x4410a8a6d148e 0x325c0d18c6a80a3 0x241c83985030e9e))))) (q (q (q (q (w 0x10436f8011002e 0x11a401a80c311d6 0xe7c01e8003001e 0x2c0288339067a) (w 0x1464305881c802f 0x2d4c0ba84411812 0x5c44f88990f0a 0x25f433686370802)) (q (w 0x12431f80410dbe 0x3c234860d0c3e 0x30c47580770006 0x85401a800b007a) (w 0xce419e80110436 0x12946b6401780a2 0x312449285910992 0x5d43be87811566))) (q (q (w 0x1bea029c0770c7e 0x3ec7d480558cae 0x24202bc0530216 0x40f40bb916d020e) (w 0x2d4c43c802102ea 0x226444d87850f6e 0x5c3888057113e 0x86c028839f067a)) (q (w 0x1b7c29e800712fa 0x2844024863f0082 0x1dc001800f08d2 0x2c01e80c311d6) (w 0x5e53680350022 0x312461886a1084d 0x148441488250f6e 0x1f02028c63f07ce)))) (q (q (q (w 0x14202ac75100aa 0x105402540518216 0x1443a480550ff2 0x19d409986c90606) (w 0x28d48318345067e 0x14f44be8d171a1e 0x10402486df0022 0x30c4758a110c3e)) (q (w 0x11a401a800b007a 0x29b45238003001e 0x3408c404b802e 0x6e4006cf910b4e) (w 0x640288d4909fa 0x4cc02a4051807a 0x31bc0ba4057825e 0xd0c364907300ee))) (q (q (w 0x2844024897d00ae 0xa202bc0c311d6 0x1edc6188059981e 0x1c2c0288057113e) (w 0x18fc02086df0dee 0x11a4508860d0092 0x30c47580770006 0x1c54b80350022)) (q (w 0x3c005803d0bb6 0xe7c1ce8017148e 0x302a028c04b0742 0x148440b88292022) (w 0x13f4006405b9102 0x14c0dc833b00b6 0x641f3810b1a92 0x1bdc29e870b12fa))))))) (q (q (q (q (q (q (w 0x2844306861f0c7e 0x23ac03b800308d2 0x2a5c01a80110186 0x2c01e85db000e) (w 0xe7c1ce8017001e 0x29b402887110096 0x15c02480410dbe 0x44001800f08d2)) (q (w 0x291c005803d006a 0x12c1d0839f002e 0x1642006c0410dbe 0x42c2138fd109a2) (w 0x40443d1802907ce 0x1edc55e8b531862 0x1c44006889f1132 0x5c025839f00a2))) (q (q (w 0x14f4003897d14da 0x12431f80410dbe 0xc00784691422 0xf406188eb00ee) (w 0x3601a80110016 0x15200bc03d0099 0x6610b821b005e 0x42c2208fa10a41)) (q (w 0x13245b2402987ce 0x206c27e89a10ac2 0x4b401487510c16 0x22b445287df0682) (w 0x1dc31f86df1a1e 0x5c00c8303073e 0x284430f897d0436 0x1dec010881f0bb6)))) (q (q (q (w 0x344498801088a 0xc00784690dbe 0x30c47580770082 0xd431f800b007a) (w 0x1bea00bc0110092 0x16200cc6df0d3a 0x30c403b863f005e 0xe7c5ae88548043)) (q (w 0x30c400c80210606 0x224c3d6881f002e 0x284406188eb001a 0x11a401a800b007a) (w 0x12400180110082 0x264023400b801e 0x26f461d89dc801b 0x3447540118006))) (q (q (w 0x1c54980150db6 0x360248699001e 0x567628a4f0d09 0xbfc48385831189) (w 0x27b44e58137007e 0x3c008800b001a 0x34a006c00f0e7e 0x19b40884017903e)) (q (w 0x31b41a28d0f0802 0x4dc00b8a4714da 0x544f680c311d6 0x3c005800d0022) (w 0x1554483400d8006 0x290415291031f3a 0x4dc27f86df12fa 0x544f680c311d6))))) (q (q (q (q (w 0x3c00580490022 0x341d0839f0006 0x27b406188eb002e 0x30ec007800b0022) (w 0x360078f79001e 0xe7c4498f9d0df5 0x3e7c2e480310442 0x39425784071932)) (q (w 0x4503876b0cde 0x4dc76284ff0dbe 0x144f6868513ba 0x12434c897d0006) (w 0x1cfc00684310016 0x2c4f64001801e 0x2c02789dc8017 0xc0068001000a))) (q (q (w 0x27ea000c00f0e7e 0x2e000800719e6 0x40058007015d 0x2642000c00b0e7e) (w 0x1c00089870e7e 0x2892003c0450003 0x22005c9fb03ca 0x3b945e680f506f2)) (q (w 0x1b7c00080130b8a 0xe44e840098076 0x27b2006c0010006 0x3e00083370046) (w 0x1d044fd851d0011 0xc4ee800f000a 0x3d546098ace8013 0x1edc53683c3004a)))) (q (q (q (w 0xde41bf83870caa 0x325c2aa8829103e 0x2c0eb890718ea 0x1b7c0048a1d0c76) (w 0x281c4d880070e16 0x545088001006e 0x277427f80050a7a 0x6ea004c00f0006)) (q (w 0x67c64985bd079a 0x9ec15e8ac520e6 0x554120801d057e 0x2ac40168cb31f6a) (w 0xcc4ee8009144a 0xc0028165001e 0x1c00080370026 0x2c1455e8b88800b))) (q (q (w 0x3d437f88931132 0x18ec33786df06f2 0x544f5801b003e 0x3464006815b13ca) (w 0x1cf400380370006 0xcc1a582150086 0x260008013000a 0x4c0048d191741)) (q (w 0x27e2004c0050002 0x1cf400189db20da 0x7c07a8009025a 0x9c02181550232) (w 0x400280130066 0x6cc83688e08017 0x30c004812d0006 0x55408c801f01ea)))))) (q (q (q (w 0x4c01980270086 0xaa006c001000a 0x27544e988fb082e 0x2c021812d006e) (w 0x2400680030002 0x6645cc88fe801f 0x3b14005800d001e 0xc004853d0e6a)) (q (w 0x7c07a801b06f2 0x9c02181550232 0x400280130066 0x32b2005c0050e7e) (w 0x276c7db8a052166 0x10c096873d006e 0x2400280010186 0xde405e400d8006))) (q (q (w 0x427c422889d0036 0x40b428f8ab315fe 0x2ce44dc84ff1216 0x10c00680b10e56) (w 0x4c1a58241054e 0xcc0138007006e 0x406187351d8a 0xc004853d000a)) (w 0x16 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h32 h44 h46 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z921,Z4148,Z921,Z921⟩,Z1765,(R u128 Z2467 128)⟩,⟨⟨Z175,Z3833,Z175,Z175⟩,Z1076,(R u37 Z1911 37),Z2829⟩,⟨⟨Z469,(R Z3954 u78 78),Z469,Z469⟩,(R u57 Z1245 57),(R u57 Z2070 57),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z604,Z4053,Z604,Z604⟩,Z1517,Z2265,Z3436⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z954,Z4164,Z954,Z954⟩,Z1801,Z2613⟩,⟨⟨Z191,Z3880,Z191,Z191⟩,(R u85 Z1111 85),(R u37 Z1960 37),Z2869⟩,⟨⟨Z500,Z3994,Z500,Z500⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),Z3252⟩,⟨⟨Z672,Z4084,Z672,Z672⟩,Z1571,(R u101 Z2316 101),Z3488⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,Z985,(R Z1842 u44 44),(R (R Z2671 u50 50) u60 60)⟩,⟨⟨(R u79 Z346 79),Z3911,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1169 85),(R u101 Z1999 101),(R u57 Z2924 57)⟩,⟨⟨(R Z538 u15 15),Z4014,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1364 u28 28) u59 59),Z2183,(R u128 (R u96 Z3310 96) 128)⟩,⟨⟨Z777,Z4105,Z777,Z777⟩,(R u79 Z1598 79),Z2385,Z3524⟩⟩,⟨⟨⟨Z141,Z3792,Z141,Z141⟩,(R Z1036 u92 92),(R u37 Z1875 37),(R u114 Z2791 114)⟩,⟨⟨(R u65 Z434 65),Z3931,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u96 Z1217 96),Z2044,(R u57 Z3111 57)⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,(R u21 Z1467 21),(R Z2222 u123 123),Z3341⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4123,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,Z2420,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u114 Z925 114),Z4152,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1774,Z2488⟩,⟨⟨Z179,Z3841,Z179,Z179⟩,(R u21 Z1081 21),(R u101 Z1932 101),Z2849⟩,⟨⟨Z473,(R Z3959 u78 78),Z473,Z473⟩,(R u121 Z1268 121),(R u121 Z2093 121),(R Z3209 u122 122)⟩,⟨⟨(R Z614 u92 92),Z4058,(R Z614 u92 92),(R Z614 u92 92)⟩,(R Z1521 u32 32),Z2269,Z3445⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,Z967,Z1811,(R Z2619 u59 59)⟩,⟨⟨Z286,Z3884,Z286,Z286⟩,(R u21 Z1130 21),(R u37 Z1971 37),(R Z2880 u64 64)⟩,⟨⟨(R Z507 u78 78),Z3998,(R Z507 u78 78),(R Z507 u78 78)⟩,Z1322,Z2147,(R u128 Z3296 128)⟩,⟨⟨Z683,Z4090,Z683,Z683⟩,(R u96 (R u79 Z1582 79) 96),Z2325,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,(R u1 Z103 1),(R u1 Z103 1)⟩,Z992,Z1846,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z378,Z3917,Z378,Z378⟩,Z1188,Z2017,(R u57 Z2928 57)⟩,⟨⟨(R u79 Z543 79),Z4018,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1381,(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨Z795,Z4110,Z795,Z795⟩,(R u128 (R u96 Z1642 96) 128),Z2394,Z3563⟩⟩,⟨⟨⟨Z152,Z3817,Z152,Z152⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1890 101),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z443 65),Z3936,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1221,Z2049,(R u121 Z3132 121)⟩,⟨⟨Z567,Z4038,Z567,Z567⟩,(R u85 Z1481 85),Z2253,Z3380⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4128,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R Z1735 u50 50),(R u79 Z2426 79),Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u114 Z929 114),(R Z4156 u60 60),(R u114 Z929 114),(R u114 Z929 114)⟩,Z1787,(R u114 Z2577 114)⟩,⟨⟨Z183,Z3868,Z183,Z183⟩,(R u85 Z1103 85),(R u101 Z1936 101),Z2853⟩,⟨⟨Z477,Z3983,Z477,Z477⟩,(R u121 Z1280 121),(R u121 Z2106 121),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z618,(R Z4062 u60 60),Z618,Z618⟩,Z1533,(R u37 Z2287 37),Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3721,(R u65 Z65 65),(R u65 Z65 65)⟩,Z971,Z1818,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z3896 u78 78),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u21 Z1142 21),(R u101 Z1985 101),(R Z2885 u64 64)⟩,⟨⟨Z516,Z4004,Z516,Z516⟩,(R (R Z1338 u92 92) u122 122),Z2161,(R u128 Z3301 128)⟩,⟨⟨(R Z697 u46 46),(R Z4097 u60 60),(R Z697 u46 46),(R Z697 u46 46)⟩,(R u96 Z1586 96),Z2367,Z3510⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1012,Z1859,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z402,Z3922,Z402,Z402⟩,Z1195,Z2023,(R u121 Z2941 121)⟩,⟨⟨Z547,Z4023,Z547,Z547⟩,(R (R Z1392 u92 92) u123 123),Z2200,Z3325⟩,⟨⟨(R u96 (R u79 Z809 79) 96),Z4114,(R u96 (R u79 Z809 79) 96),(R u96 (R u79 Z809 79) 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2408 u15 15),Z3569⟩⟩,⟨⟨⟨Z158,Z3825,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1895 101),Z2812⟩,⟨⟨(R u65 Z450 65),(R Z3941 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1225 96),Z2054,(R u121 Z3144 121)⟩,⟨⟨(R Z587 u44 44),Z4043,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u85 Z1488 85),Z2257,Z3410⟩,⟨⟨Z883,Z4132,Z883,Z883⟩,(R u114 Z1752 114),Z2435,Z3620⟩⟩⟩,⟨⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨Z943,Z4160,Z943,Z943⟩,Z1797,(R (R (R u114 Z2591 114) u116 116) u122 122)⟩,⟨⟨Z187,Z3876,Z187,Z187⟩,(R u85 Z1107 85),(R u101 Z1940 101),Z2859⟩,⟨⟨Z488,Z3990,Z488,Z488⟩,Z1294,Z2126,(R Z3237 u59 59)⟩,⟨⟨(R u79 Z656 79),Z4080,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1544,(R Z2299 u46 46),Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,Z981,Z1830,Z2653⟩,⟨⟨(R u79 Z334 79),Z3906,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1159 85),(R u101 Z1995 101),(R u128 Z2899 128)⟩,⟨⟨Z528,Z4010,Z528,Z528⟩,Z1352,(R Z2168 u122 122),(R u128 (R u96 Z3306 96) 128)⟩,⟨⟨(R u79 Z773 79),Z4101,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u79 Z1591 79),(R Z2379 u78 78),Z3517⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3786,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1016,(R Z1867 u116 116),Z2769⟩,⟨⟨(R u1 Z411 1),Z3927,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u96 Z1213 96),Z2030,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z554,Z4028,Z554,Z554⟩,(R u21 Z1452 21),(R Z2217 u123 123),Z3333⟩,⟨⟨(R u96 Z820 96),Z4119,(R u96 Z820 96),(R u96 Z820 96)⟩,(R u101 (R u65 Z1692 65) 101),Z2414,Z3575⟩⟩,⟨⟨⟨Z163,Z3829,Z163,Z163⟩,(R u85 Z1065 85),Z1905,Z2816⟩,⟨⟨Z462,(R Z3949 u78 78),Z462,Z462⟩,Z1231,Z2060,Z3167⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4048,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1500,Z2261,Z3427⟩,⟨⟨Z900,Z4137,Z900,Z900⟩,Z1756,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3653,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u114 Z922 114),Z4149,(R u114 Z922 114),(R u114 Z922 114)⟩,Z1770,(R u128 Z2478 128)⟩,⟨⟨Z176,Z3835,Z176,Z176⟩,(R u21 Z1077 21),(R u37 Z1912 37),Z2837⟩,⟨⟨Z470,(R Z3955 u78 78),Z470,Z470⟩,(R u57 Z1248 57),(R u57 Z2074 57),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z606,Z4054,Z606,Z606⟩,Z1518,Z2266,Z3437⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3710,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z956,(R Z4165 u60 60),Z956,Z956⟩,Z1808,(R Z2615 u59 59)⟩,⟨⟨Z247,Z3881,Z247,Z247⟩,(R u85 Z1112 85),(R u37 Z1961 37),Z2871⟩,⟨⟨Z501,Z3995,Z501,Z501⟩,(R Z1313 u58 58),(R (R Z2142 u46 46) u58 58),(R Z3263 u123 123)⟩,⟨⟨Z674,Z4085,Z674,Z674⟩,(R (R Z1574 u15 15) u32 32),(R u101 Z2317 101),Z3491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3758,(R u1 Z90 1),(R u1 Z90 1)⟩,Z988,(R Z1843 u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z349 u69 69),Z3914,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1170 85),(R u101 Z2000 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z539 79),Z4015,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1365 u28 28) u59 59),Z2188,(R u128 Z3311 128)⟩,⟨⟨Z788,Z4107,Z788,Z788⟩,(R u79 Z1599 79),Z2387,Z3525⟩⟩,⟨⟨⟨Z149,Z3795,Z149,Z149⟩,(R (R Z1037 u92 92) u116 116),(R u37 Z1879 37),(R u114 Z2792 114)⟩,⟨⟨(R u65 Z437 65),Z3933,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1218,Z2046,(R u57 Z3112 57)⟩,⟨⟨Z562,Z4034,Z562,Z562⟩,Z1470,Z2250,Z3351⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4124,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1723,(R u79 Z2421 79),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3660,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,Z4153,Z926,Z926⟩,Z1775,(R Z2511 u50 50)⟩,⟨⟨Z180,Z3854,Z180,Z180⟩,(R u21 Z1082 21),(R u101 Z1933 101),Z2850⟩,⟨⟨Z474,(R Z3960 u78 78),Z474,Z474⟩,(R u121 Z1271 121),(R u121 Z2096 121),Z3211⟩,⟨⟨(R Z615 u92 92),Z4059,(R Z615 u92 92),(R Z615 u92 92)⟩,(R Z1524 u32 32),Z2270,Z3446⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3716,(R u65 Z62 65),(R u65 Z62 65)⟩,Z968,Z1813,Z2636⟩,⟨⟨Z289,Z3885,Z289,Z289⟩,(R u21 Z1131 21),(R u37 Z1972 37),(R Z2881 u64 64)⟩,⟨⟨(R Z510 u78 78),Z3999,(R Z510 u78 78),(R Z510 u78 78)⟩,Z1331,Z2152,(R u128 (R u96 Z3297 96) 128)⟩,⟨⟨Z688,Z4092,Z688,Z688⟩,(R u96 Z1583 96),Z2356,Z3505⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,(R u1 Z104 1),(R u1 Z104 1)⟩,Z995,Z1848,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z379,(R Z3918 u78 78),Z379,Z379⟩,Z1189,Z2019,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z544 79),Z4020,(R u79 Z544 79),(R u79 Z544 79)⟩,(R (R Z1389 u92 92) u123 123),(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨(R (R Z798 u15 15) u32 32),(R Z4111 u60 60),(R (R Z798 u15 15) u32 32),(R (R Z798 u15 15) u32 32)⟩,(R u128 (R u96 Z1647 96) 128),Z2399,Z3564⟩⟩,⟨⟨⟨Z155,Z3818,Z155,Z155⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1891 101),Z2803⟩,⟨⟨(R u65 Z446 65),(R Z3937 u60 60),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u96 Z1222 96),Z2050,(R u121 Z3137 121)⟩,⟨⟨Z570,Z4039,Z570,Z570⟩,(R u85 Z1482 85),Z2254,Z3390⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4129,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R Z1737 u50 50),(R u79 Z2427 79),Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3666,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z930,(R Z4157 u60 60),Z930,Z930⟩,Z1788,(R u114 Z2586 114)⟩,⟨⟨Z184,Z3873,Z184,Z184⟩,(R u85 Z1104 85),(R u101 Z1937 101),Z2855⟩,⟨⟨Z478,Z3984,Z478,Z478⟩,Z1282,(R u121 Z2109 121),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4063,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R u96 Z1537 96),(R u37 Z2291 37),Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,(R u65 Z66 65),(R u65 Z66 65)⟩,Z972,Z1819,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3900,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u21 Z1144 21),(R u101 Z1986 101),(R u128 Z2887 128)⟩,⟨⟨Z520,Z4006,Z520,Z520⟩,(R Z1339 u122 122),(R Z2164 u122 122),(R u128 Z3302 128)⟩,⟨⟨(R u79 Z760 79),(R Z4098 u60 60),(R u79 Z760 79),(R u79 Z760 79)⟩,(R u96 (R u79 Z1587 79) 96),Z2372,Z3512⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1013 u28 28),Z1862,Z2753⟩,⟨⟨Z403,Z3923,Z403,Z403⟩,Z1201,Z2025,(R u121 Z2942 121)⟩,⟨⟨Z548,Z4024,Z548,Z548⟩,(R Z1393 u123 123),Z2201,Z3327⟩,⟨⟨(R u79 Z810 79),Z4115,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2409,Z3570⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,(R u85 Z1060 85),(R u101 Z1896 101),Z2813⟩,⟨⟨Z455,(R Z3943 u78 78),Z455,Z455⟩,(R u96 Z1226 96),Z2055,(R u121 Z3150 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4044,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u85 Z1490 85),Z2258,Z3412⟩,⟨⟨Z894,Z4134,Z894,Z894⟩,Z1753,Z2444,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3677,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z944,Z4161,Z944,Z944⟩,Z1798,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z188,Z3877,Z188,Z188⟩,(R u85 Z1108 85),(R u101 Z1941 101),Z2862⟩,⟨⟨Z489,Z3991,Z489,Z489⟩,(R Z1309 u28 28),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u128 Z3239 128)⟩,⟨⟨(R u79 Z657 79),Z4081,(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1551 u78 78),(R u101 Z2304 101),Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3737,(R u65 Z70 65),(R u65 Z70 65)⟩,Z982,Z1831,Z2654⟩,⟨⟨(R u79 Z335 79),Z3907,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1166 85),(R u101 Z1996 101),(R u128 Z2900 128)⟩,⟨⟨Z532,(R Z4011 u60 60),Z532,Z532⟩,Z1353,(R Z2169 u122 122),(R u128 Z3307 128)⟩,⟨⟨(R u79 Z774 79),Z4102,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1592,(R Z2381 u78 78),Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3787,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1018,(R Z1868 u116 116),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z417 1),Z3928,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1214,Z2031,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨⟨(R u79 Z555 79),Z4030,(R u79 Z555 79),(R u79 Z555 79)⟩,(R u21 Z1456 21),(R Z2219 u123 123),Z3335⟩,⟨⟨(R u96 Z822 96),Z4120,(R u96 Z822 96),(R u96 Z822 96)⟩,(R u101 (R u65 Z1698 65) 101),(R u79 Z2415 79),Z3577⟩⟩,⟨⟨⟨Z172,Z3830,Z172,Z172⟩,(R u85 Z1066 85),(R u37 Z1906 37),Z2823⟩,⟨⟨Z463,(R Z3950 u78 78),Z463,Z463⟩,Z1235,Z2061,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z595,Z4049,Z595,Z595⟩,Z1506,Z2262,Z3432⟩,⟨⟨(R Z906 u50 50),(R Z4138 u60 60),(R Z906 u50 50),(R Z906 u50 50)⟩,(R u114 Z1757 114),(R (R Z2459 u46 46) u64 64),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,Z4150,Z923,Z923⟩,Z1771,(R u128 Z2480 128)⟩,⟨⟨Z177,Z3837,Z177,Z177⟩,(R u21 Z1078 21),(R u37 Z1915 37),Z2838⟩,⟨⟨Z471,(R Z3957 u78 78),Z471,Z471⟩,(R u57 Z1251 57),(R u57 Z2076 57),Z3193⟩,⟨⟨(R Z612 u92 92),Z4055,(R Z612 u92 92),(R Z612 u92 92)⟩,Z1519,Z2267,Z3439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z957,(R Z4166 u60 60),Z957,Z957⟩,Z1809,(R Z2616 u59 59)⟩,⟨⟨Z261,Z3882,Z261,Z261⟩,Z1128,(R u37 Z1969 37),Z2875⟩,⟨⟨Z505,Z3996,Z505,Z505⟩,(R (R Z1314 u28 28) u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 (R u96 Z3294 96) 128)⟩,⟨⟨Z677,Z4086,Z677,Z677⟩,(R (R Z1577 u15 15) u32 32),(R u101 Z2320 101),Z3495⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,(R u1 Z92 1),(R u1 Z92 1)⟩,Z989,(R Z1844 u44 44),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z353,(R Z3915 u60 60),Z353,Z353⟩,(R u85 Z1171 85),Z2011,(R u57 Z2926 57)⟩,⟨⟨Z541,Z4016,Z541,Z541⟩,(R (R Z1366 u28 28) u59 59),(R (R Z2191 u44 44) u59 59),Z3317⟩,⟨⟨Z790,Z4108,Z790,Z790⟩,(R u128 (R u96 Z1636 96) 128),Z2388,Z3545⟩⟩,⟨⟨⟨Z150,Z3810,Z150,Z150⟩,(R Z1038 u116 116),(R u37 (R Z1888 u5 5) 37),(R u114 Z2796 114)⟩,⟨⟨(R u65 Z440 65),Z3934,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u96 Z1219 96),Z2047,(R u57 Z3117 57)⟩,⟨⟨Z565,Z4036,Z565,Z565⟩,(R u85 Z1475 85),Z2251,Z3372⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4126,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1725,(R u79 Z2424 79),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u114 Z927 114),Z4154,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1782,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z181,Z3861,Z181,Z181⟩,(R u21 Z1083 21),(R u101 Z1934 101),Z2851⟩,⟨⟨Z475,Z3981,Z475,Z475⟩,(R u121 Z1274 121),(R u121 Z2100 121),Z3225⟩,⟨⟨(R Z616 u92 92),Z4060,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u96 Z1527 96),Z2271,Z3447⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3718,(R u65 Z63 65),(R u65 Z63 65)⟩,Z969,Z1814,Z2639⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3886,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u21 Z1133 21),(R u37 Z1974 37),(R Z2883 u64 64)⟩,⟨⟨Z512,Z4000,Z512,Z512⟩,(R (R Z1336 u92 92) u122 122),Z2156,(R u128 (R u96 Z3299 96) 128)⟩,⟨⟨(R Z693 u46 46),Z4095,(R Z693 u46 46),(R Z693 u46 46)⟩,(R u96 Z1584 96),Z2361,Z3508⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1010 u28 28),Z1849,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z400,Z3920,Z400,Z400⟩,Z1192,Z2020,(R u121 Z2939 121)⟩,⟨⟨(R u79 Z545 79),Z4021,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R Z1390 u92 92) u123 123),Z2197,Z3322⟩,⟨⟨(R (R Z801 u15 15) u32 32),Z4112,(R (R Z801 u15 15) u32 32),(R (R Z801 u15 15) u32 32)⟩,(R u128 (R u96 Z1648 96) 128),(R Z2404 u15 15),Z3566⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,(R u21 Z1046 21),(R u101 Z1892 101),Z2806⟩,⟨⟨(R u65 Z447 65),Z3938,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1223 96),Z2052,(R u121 Z3138 121)⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,(R u85 Z1484 85),Z2255,Z3399⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4130 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1749,(R u79 Z2428 79),Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3668,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,Z4158,Z936,Z936⟩,Z1791,(R (R (R u114 Z2588 114) u116 116) u122 122)⟩,⟨⟨Z185,Z3874,Z185,Z185⟩,(R u85 Z1105 85),(R u101 Z1938 101),Z2856⟩,⟨⟨Z479,Z3985,Z479,Z479⟩,Z1288,Z2112,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z4064,(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R u96 Z1539 96),(R u37 Z2294 37),Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3724,(R u65 Z67 65),(R u65 Z67 65)⟩,Z979,Z1822,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u79 Z331 79),Z3901,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1156 85),(R u101 Z1987 101),(R u128 Z2893 128)⟩,⟨⟨Z521,Z4008,Z521,Z521⟩,(R (R Z1340 u92 92) u122 122),(R Z2166 u122 122),(R u128 (R u96 Z3303 96) 128)⟩,⟨⟨(R u79 Z771 79),Z4099,(R u79 Z771 79),(R u79 Z771 79)⟩,(R u96 Z1588 96),(R Z2377 u78 78),Z3514⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1014 u28 28),(R Z1865 u116 116),Z2767⟩,⟨⟨Z404,Z3924,Z404,Z404⟩,(R Z1203 u32 32),Z2028,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z550 79),Z4025,(R u79 Z550 79),(R u79 Z550 79)⟩,Z1447,Z2205,Z3328⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4117,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,(R u37 (R u1 Z1677 1) 37),(R u79 Z2412 79),Z3572⟩⟩,⟨⟨⟨Z160,Z3827,Z160,Z160⟩,(R u85 Z1061 85),(R u101 Z1898 101),Z2814⟩,⟨⟨Z459,(R Z3944 u78 78),Z459,Z459⟩,Z1227,Z2056,Z3155⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4046,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u85 Z1493 85),Z2259,Z3415⟩,⟨⟨Z895,Z4135,Z895,Z895⟩,(R u114 Z1754 114),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3680,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,(R Z4162 u60 60),Z945,Z945⟩,Z1799,(R (R (R u114 Z2593 114) u116 116) u122 122)⟩,⟨⟨Z189,Z3878,Z189,Z189⟩,(R u85 Z1109 85),Z1957,Z2863⟩,⟨⟨Z495,Z3992,Z495,Z495⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2139 u44 44) u46 46),(R u128 Z3240 128)⟩,⟨⟨(R u79 Z660 79),Z4082,(R u79 Z660 79),(R u79 Z660 79)⟩,Z1553,(R u101 Z2310 101),Z3472⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,Z983,(R Z1839 u44 44),Z2657⟩,⟨⟨(R u79 Z343 79),Z3908,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1167 85),(R u101 Z1997 101),(R Z2908 u116 116)⟩,⟨⟨(R Z533 u15 15),(R Z4012 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1358,Z2170,(R u128 (R u96 Z3308 96) 128)⟩,⟨⟨(R u79 Z775 79),Z4103,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u79 Z1596 79),Z2382,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3789,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,(R Z1869 u116 116),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z421 1),Z3929,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,Z2042,Z3105⟩,⟨⟨(R u79 Z556 79),(R Z4031 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,(R u21 Z1461 21),(R Z2220 u123 123),Z3337⟩,⟨⟨(R u96 Z823 96),(R Z4121 u60 60),(R u96 Z823 96),(R u96 Z823 96)⟩,(R u101 (R u65 Z1703 65) 101),(R u79 Z2417 79),Z3578⟩⟩,⟨⟨⟨Z173,Z3831,Z173,Z173⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z2824⟩,⟨⟨Z465,(R Z3951 u78 78),Z465,Z465⟩,(R u57 Z1239 57),Z2064,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z598,Z4051,Z598,Z598⟩,Z1507,Z2263,Z3433⟩,⟨⟨(R Z908 u50 50),Z4139,(R Z908 u50 50),(R Z908 u50 50)⟩,(R u114 Z1758 114),(R (R Z2460 u44 44) u64 64),Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u114 Z924 114),(R Z4151 u60 60),(R u114 Z924 114),(R u114 Z924 114)⟩,Z1773,Z2483⟩,⟨⟨Z178,Z3840,Z178,Z178⟩,(R u21 Z1080 21),(R Z1931 u46 46),Z2839⟩,⟨⟨Z472,(R (R Z3958 u60 60) u78 78),Z472,Z472⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u128 Z3199 128)⟩,⟨⟨Z613,Z4056,Z613,Z613⟩,Z1520,Z2268,Z3443⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z959,Z4167,Z959,Z959⟩,Z1810,(R Z2618 u59 59)⟩,⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u37 Z1970 37),Z2878⟩,⟨⟨(R Z506 u78 78),Z3997,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1319,Z2145,(R u128 Z3295 128)⟩,⟨⟨Z682,Z4089,Z682,Z682⟩,(R u96 Z1580 96),(R u101 Z2322 101),Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3760,(R u1 Z102 1),(R u1 Z102 1)⟩,Z990,Z1845,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z366,Z3916,Z366,Z366⟩,Z1182,Z2016,(R u57 Z2927 57)⟩,⟨⟨Z542,Z4017,Z542,Z542⟩,Z1378,(R (R Z2193 u44 44) u59 59),Z3318⟩,⟨⟨Z792,Z4109,Z792,Z792⟩,(R u128 (R u96 Z1641 96) 128),Z2390,Z3550⟩⟩,⟨⟨⟨Z151,Z3816,Z151,Z151⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1889 101),(R u114 Z2797 114)⟩,⟨⟨(R u65 Z441 65),Z3935,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1220,Z2048,(R u57 Z3118 57)⟩,⟨⟨Z566,Z4037,Z566,Z566⟩,(R u85 Z1478 85),Z2252,Z3375⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4127,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1727,Z2425,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u114 Z928 114),Z4155,(R u114 Z928 114),(R u114 Z928 114)⟩,Z1785,(R u114 Z2574 114)⟩,⟨⟨Z182,Z3866,Z182,Z182⟩,(R u21 Z1085 21),(R u101 Z1935 101),Z2852⟩,⟨⟨Z476,Z3982,Z476,Z476⟩,(R u121 Z1277 121),(R u121 Z2102 121),Z3231⟩,⟨⟨(R Z617 u92 92),Z4061,(R Z617 u92 92),(R Z617 u92 92)⟩,(R u96 Z1530 96),Z2275,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,Z970,Z1817,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3895,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u21 Z1140 21),Z1983,(R Z2884 u64 64)⟩,⟨⟨Z515,Z4003,Z515,Z515⟩,(R (R Z1337 u92 92) u122 122),Z2158,(R u128 (R u96 Z3300 96) 128)⟩,⟨⟨(R Z694 u46 46),Z4096,(R Z694 u46 46),(R Z694 u46 46)⟩,(R u96 (R u79 Z1585 79) 96),Z2366,Z3509⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1011 u28 28),Z1853,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z401,Z3921,Z401,Z401⟩,Z1194,Z2022,(R u121 Z2940 121)⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,(R (R Z1391 u92 92) u123 123),Z2198,Z3323⟩,⟨⟨(R u79 Z808 79),Z4113,(R u79 Z808 79),(R u79 Z808 79)⟩,(R u96 (R Z1653 u92 92) 96),(R Z2406 u15 15),Z3568⟩⟩,⟨⟨⟨Z157,Z3823,Z157,Z157⟩,(R u21 Z1050 21),(R u101 Z1894 101),Z2811⟩,⟨⟨(R u65 Z449 65),Z3939,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1224,Z2053,(R u121 Z3143 121)⟩,⟨⟨(R Z586 u28 28),Z4041,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1487 85),Z2256,Z3401⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4131,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u114 Z1750 114),Z2429,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3670,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z941,Z4159,Z941,Z941⟩,Z1796,(R (R (R u114 Z2589 114) u116 116) u122 122)⟩,⟨⟨Z186,Z3875,Z186,Z186⟩,(R u85 Z1106 85),(R u101 Z1939 101),Z2858⟩,⟨⟨Z480,Z3986,Z480,Z480⟩,Z1293,Z2117,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4079,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,(R u96 Z1541 96),(R u37 Z2296 37),Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,Z980,Z1824,(R Z2646 u123 123)⟩,⟨⟨Z332,Z3902,Z332,Z332⟩,(R u85 Z1157 85),(R u101 Z1988 101),(R u128 Z2894 128)⟩,⟨⟨Z522,Z4009,Z522,Z522⟩,Z1341,(R Z2167 u122 122),(R u128 (R u96 Z3305 96) 128)⟩,⟨⟨(R u79 Z772 79),Z4100,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u96 (R u79 Z1589 79) 96),(R Z2378 u78 78),Z3515⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3784,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1015 u28 28),Z1866,Z2768⟩,⟨⟨Z405,Z3926,Z405,Z405⟩,(R Z1206 u32 32),Z2029,(R u121 Z2944 121)⟩,⟨⟨(R u79 Z551 79),Z4027,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u21 Z1449 21),Z2214,Z3331⟩,⟨⟨(R u96 (R u79 Z813 79) 96),Z4118,(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,(R u37 (R u1 Z1678 1) 37),Z2413,Z3574⟩⟩,⟨⟨⟨Z161,Z3828,Z161,Z161⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2815⟩,⟨⟨Z460,(R Z3945 u78 78),Z460,Z460⟩,(R u96 Z1228 96),Z2058,Z3158⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4047 u60 60),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1496,Z2260,Z3424⟩,⟨⟨Z897,Z4136,Z897,Z897⟩,(R u114 Z1755 114),(R (R Z2457 u44 44) u46 46),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3707,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z946,Z4163,Z946,Z946⟩,Z1800,Z2594⟩,⟨⟨Z190,Z3879,Z190,Z190⟩,(R u85 Z1110 85),(R u37 Z1959 37),Z2865⟩,⟨⟨Z499,Z3993,Z499,Z499⟩,(R (R Z1311 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4083,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,Z1566,(R u101 Z2311 101),Z3473⟩⟩,⟨⟨⟨Z87,Z3752,Z87,Z87⟩,Z984,(R Z1840 u44 44),Z2666⟩,⟨⟨(R u79 Z344 79),Z3909,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1168 85),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨(R Z534 u15 15),Z4013,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1363 u28 28) u59 59),Z2181,(R u128 (R u96 Z3309 96) 128)⟩,⟨⟨(R u79 Z776 79),Z4104,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1597,Z2383,Z3522⟩⟩,⟨⟨⟨Z139,Z3791,Z139,Z139⟩,Z1027,(R Z1870 u116 116),(R u114 Z2790 114)⟩,⟨⟨Z429,Z3930,Z429,Z429⟩,(R u96 Z1216 96),Z2043,(R u57 Z3106 57)⟩,⟨⟨(R u79 Z557 79),Z4032,(R u79 Z557 79),(R u79 Z557 79)⟩,(R u21 Z1462 21),(R Z2221 u123 123),Z3339⟩,⟨⟨Z830,Z4122,Z830,Z830⟩,(R u101 (R u65 Z1704 65) 101),(R u79 Z2418 79),Z3579⟩⟩,⟨⟨⟨Z174,Z3832,Z174,Z174⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1909 37),Z2826⟩,⟨⟨Z466,(R Z3952 u78 78),Z466,Z466⟩,(R u57 Z1242 57),(R u57 Z2067 57),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z600,Z4052,Z600,Z600⟩,Z1510,Z2264,Z3434⟩,⟨⟨Z920,Z4140,Z920,Z920⟩,Z1760,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
