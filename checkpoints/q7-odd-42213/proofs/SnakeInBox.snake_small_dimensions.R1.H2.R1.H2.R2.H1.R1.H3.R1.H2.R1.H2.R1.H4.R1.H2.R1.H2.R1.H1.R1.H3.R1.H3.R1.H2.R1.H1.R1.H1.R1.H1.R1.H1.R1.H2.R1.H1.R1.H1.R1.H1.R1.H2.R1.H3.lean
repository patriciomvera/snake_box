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
private def s2583521 : Store4 := (node (node (node (node (node (lf 155653) (lf 11611185293) (lf 119311441764553) (lf 3539273)) (node (lf 110512261177481) (lf 1396149973036711974) (lf 1013431976446263456) (lf 117657408552976)) (node (lf 100615582834823) (lf 13758963909) (lf 13577312604388730732592) (lf 16644472884)) (node (lf 24741763391493) (lf 6376005711) (lf 3293443) (lf 139654083887216))) (node (node (lf 2483200005) (lf 16040583343) (lf 136903761928345) (lf 3244381)) (node (lf 13892968591) (lf 9224227824150620029082) (lf 131407143297191) (lf 139648178307096)) (node (lf 1261021641035644936) (lf 56630687883271) (lf 1728691) (lf 16107724912)) (node (lf 25841275035655) (lf 62128917192783) (lf 3522841) (lf 25841275035655))) (node (node (lf 13355786375) (lf 16174686381) (lf 6510256157) (lf 3539303)) (node (lf 14161240211) (lf 69823216672815) (lf 1925347) (lf 12214255651)) (node (lf 1946329101) (lf 12101532530700077023240) (lf 1711436586065690684) (lf 123159530176596)) (node (lf 127005875298439) (lf 5839151123) (lf 3522857) (lf 127005875298439))) (node (node (lf 40134926016521) (lf 12550824083) (lf 12913288357932669026382) (lf 3219847)) (node (lf 117110136283269) (lf 1548465) (lf 62129856897071) (lf 2031651)) (node (lf 15100813457) (lf 1794255) (lf 2089201) (lf 16644833376)) (node (lf 385059) (lf 1761367) (lf 3473719) (lf 385059)))) (node (node (node (lf 1597573) (lf 1433647) (lf 123709622509721) (lf 3260747)) (node (lf 7379454313395251101828) (lf 100617327796375) (lf 15839543492) (lf 10200834072)) (node (lf 14429642899) (lf 14295867589) (lf 1007715) (lf 123157516910646)) (node (lf 99517413531813) (lf 100949364644900102929432590) (lf 3449251) (lf 99517413531813))) (node (node (lf 13221568645) (lf 62125695672361) (lf 778331) (lf 3440993)) (node (lf 7674638247921714299016) (lf 33538661785629) (lf 130857387475110) (lf 12214255644)) (node (lf 720660063086346376) (lf 127008023060679) (lf 8389615675) (lf 16913031292)) (node (lf 56628540203047) (lf 62127843385361) (lf 3277089) (lf 56628540203047))) (node (node (lf 13356032135) (lf 8855234388183685070992) (lf 8389304397) (lf 3408241)) (node (lf 15944596496389) (lf 1564859) (lf 68727060930605) (lf 14227767331)) (node (lf 999903581619568782) (lf 119310502109321) (lf 2089087) (lf 16644735060)) (node (lf 1384489) (lf 14698602707) (lf 3309867) (lf 1384489))) (node (node (lf 110510650499207) (lf 1387137825643986964) (lf 140202833862871) (lf 3441021)) (node (lf 47830433718291) (lf 581699) (lf 140203907735783) (lf 17046683683)) (node (lf 15100813457) (lf 1679437) (lf 2072817) (lf 131956831289446)) (node (lf 1417379) (lf 1540282755446358038) (lf 3277119) (lf 1417379)))) (node (node (node (lf 1335443) (lf 4228243495) (lf 136904298930389) (lf 3391829)) (node (lf 112711552868493) (lf 104465886920854) (lf 15839297700) (lf 117657945423896)) (node (lf 14429905047) (lf 7822338331541218279556) (lf 811059) (lf 138550679928886)) (node (lf 11342749829) (lf 14966972615) (lf 3457297) (lf 11342749829))) (node (node (lf 13221798021) (lf 11879702697) (lf 14967070875) (lf 3539297)) (node (lf 1204243) (lf 16980091067) (lf 57731273269289) (lf 15033171996)) (node (lf 972865490711117960) (lf 127007486173319) (lf 16980599003) (lf 126457259802696)) (node (lf 100617059377319) (lf 123709085573265) (lf 3211559) (lf 100617059377319))) (node (node (lf 40133852209159) (lf 3557187603) (lf 1826911) (lf 3506545)) (node (lf 29139004465157) (lf 1564847) (lf 16175177901) (lf 15033720928)) (node (lf 53328528777241) (lf 972888033719779464) (lf 1720444884832075838) (lf 15772336214)) (node (lf 10920940892388331913224) (lf 1531270608053633044) (lf 3375413) (lf 10920940892388331913224))) (node (node (lf 84122371432581) (lf 103915996881045) (lf 17114587355) (lf 3359103)) (node (lf 47832446984211) (lf 1630403) (lf 140203773452463) (lf 123156577386536)) (node (lf 417827) (lf 630853) (lf 1974497) (lf 16107044971)) (node (lf 1053944579064430754) (lf 122610110881991) (lf 3227973) (lf 1053944579064430754)))) (node (node (node (lf 872488965) (lf 16040468655) (lf 136903762026649) (lf 3473751)) (node (lf 96216999387271) (lf 12819341499) (lf 13208364209916567371814) (lf 15771828248)) (node (lf 18143619768329) (lf 56630687899719) (lf 2056403) (lf 15033172035)) (node (lf 12148056197) (lf 16040714383) (lf 3408153) (lf 12148056197))) (node (node (lf 4765048839) (lf 11879686313) (lf 6510305309) (lf 3408231)) (node (lf 12013707411) (lf 16980091053) (lf 876643) (lf 2031644)) (node (lf 14698111123) (lf 1646665) (lf 16846119099) (lf 16644636744)) (node (lf 127005875314855) (lf 8855446076609906966728) (lf 3408169) (lf 127005875314855))) (node (node (lf 40133852209157) (lf 12550840499) (lf 69825498701911) (lf 3539315)) (node (lf 117110136283283) (lf 12819292335) (lf 9298240007368015970476) (lf 1925155)) (node (lf 1297089471455658000) (lf 1679555) (lf 140204578824383) (lf 126458870415456)) (node (lf 792726454291169416) (lf 118761551708308) (lf 3506485) (lf 792726454291169416))) (node (node (lf 110511187370117) (lf 846776247694688404) (lf 1843297) (lf 3473791)) (node (lf 118207768879251) (lf 46734412161093) (lf 13577312605488510992464) (lf 109963242962996)) (node (lf 1466531) (lf 14027432077) (lf 3195139) (lf 16913358972)) (node (lf 12685025453) (lf 972895731106496662) (lf 3408201) (lf 12685025453))))) (node (node (node (node (lf 9518817198302440767492) (lf 15906218149) (lf 136903762043093) (lf 3162443)) (node (lf 110512261243017) (lf 1396149973036711958) (lf 1859683) (lf 123154966773776)) (node (lf 118207768879239) (lf 14295834821) (lf 16175194349) (lf 138550545711156)) (node (lf 29139809902597) (lf 6375989319) (lf 3326211) (lf 16913465468))) (node (node (lf 4630814725) (lf 16040452239) (lf 9150593986187843240136) (lf 3211615)) (node (lf 82209907429036952849055752) (lf 1548349) (lf 130857387704518) (lf 286748)) (node (lf 1261025489527685128) (lf 98531217821735768159698950) (lf 137454121795762) (lf 2031683)) (node (lf 56628003282983) (lf 62127843418185) (lf 3293467) (lf 56628003282983))) (node (node (lf 13355835527) (lf 11879653521) (lf 8389402701) (lf 3309933)) (node (lf 1220629) (lf 1432179320012849198) (lf 2056427) (lf 548899)) (node (lf 85835946946058649289785356) (lf 12101532530700077006856) (lf 139105067180221) (lf 126458065109076)) (node (lf 6715398561535624495238) (lf 14430150867) (lf 3162411) (lf 6715398561535624495238))) (node (node (lf 40134926082057) (lf 1482805) (lf 123710025195735) (lf 3375485)) (node (lf 810731505810817156) (lf 1548449) (lf 69826572574799) (lf 2031779)) (node (lf 1843361) (lf 1925327) (lf 2089185) (lf 138553498501216)) (node (lf 483363) (lf 52232641470535) (lf 3506487) (lf 483363)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 136903762043081) (lf 3293515)) (node (lf 7379454317793297612932) (lf 104465887019174) (lf 15839543460) (lf 98966247473176)) (node (lf 118209782145171) (lf 117111747289221) (lf 1007699) (lf 126456051843126)) (node (lf 11611218085) (lf 14027448519) (lf 3514795) (lf 11611218085))) (node (node (lf 11074117765) (lf 62125695672337) (lf 745555) (lf 3473761)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 1071983720075411622) (lf 13422362652)) (node (lf 972865490711134356) (lf 127007083520135) (lf 8523833435) (lf 17046683715)) (node (lf 56628540137479) (lf 62128917192721) (lf 3326241) (lf 56628540137479))) (node (node (lf 7305658333200028598407) (lf 1466419) (lf 8389304349) (lf 3441009)) (node (lf 29139004497941) (lf 12819292335) (lf 62129722466349) (lf 14228414548)) (node (lf 999903581619536014) (lf 972891882211819716) (lf 69827243663455) (lf 138552693194836)) (node (lf 26940786647049) (lf 14430134419) (lf 3326251) (lf 26940786647049))) (node (node (lf 92919001325703) (lf 11363464594523139899412) (lf 15101321431) (lf 3473789)) (node (lf 30238247673863) (lf 680003) (lf 132507192058063) (lf 98967321215016)) (node (lf 1335331) (lf 5436448837) (lf 2072801) (lf 16644882534)) (node (lf 1532077) (lf 1540278906820018198) (lf 3309887) (lf 1532077)))) (node (node (node (lf 1597587) (lf 7449600047) (lf 123709622493337) (lf 3359063)) (node (lf 94567664820356) (lf 855784546461073558) (lf 1892455) (lf 123155503644696)) (node (lf 118209782145159) (lf 1630279) (lf 679987) (lf 14227767363)) (node (lf 99517413499013) (lf 16040714439) (lf 3358995) (lf 99517413499013))) (node (node (lf 7231862348606289805445) (lf 132503030849705) (lf 14698569883) (lf 3228003)) (node (lf 82814444134824463330082835) (lf 139100906021045) (lf 62129453998121) (lf 15435874332)) (node (lf 1270064576834273307) (lf 127008023044231) (lf 16980598971) (lf 13422649416)) (node (lf 96218610196615) (lf 123709085556937) (lf 3227943) (lf 96218610196615))) (node (node (lf 40134925950983) (lf 3959873587) (lf 53332690034775) (lf 3539313)) (node (lf 83418980840616371454885892) (lf 2089151) (lf 16980484301) (lf 15435874339)) (node (lf 53328528777233) (lf 972891882211803272) (lf 1720444884831944766) (lf 131955757547606)) (node (lf 92919941079177) (lf 117112149942421) (lf 3391797) (lf 92919941079177))) (node (node (lf 92918464454789) (lf 103366241173668) (lf 14967038159) (lf 3383707)) (node (lf 47832446984199) (lf 1728707) (lf 131407143362735) (lf 16644374568)) (node (lf 811043) (lf 893005) (lf 1144052860462170336) (lf 16108052592)) (node (lf 1417261) (lf 119311441649815) (lf 3342661) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 136904298930377) (lf 3490135)) (node (lf 11745239183) (lf 16845873339) (lf 13208337187768711561254) (lf 131951596797976)) (node (lf 18143619751945) (lf 47833655336967) (lf 2056371) (lf 15033983072)) (node (lf 6641602578041397330052) (lf 1712209) (lf 3424537) (lf 6641602578041397330052))) (node (node (lf 9597689991) (lf 97318390276241) (lf 8389353557) (lf 3424615)) (node (lf 14161191059) (lf 139100905971885) (lf 1007723) (lf 16912449564)) (node (lf 119859250946194) (lf 12101532530700077023300) (lf 9372081034554964132026) (lf 138551887888456)) (node (lf 127004935774343) (lf 1728595) (lf 3424553) (lf 127004935774343))) (node (node (lf 40134925950981) (lf 12148170899) (lf 69825498701903) (lf 3252619)) (node (lf 99516071190661) (lf 140200551833775) (lf 1957999) (lf 1925283)) (node (lf 10805780625) (lf 1794253) (lf 2089213) (lf 15033262176)) (node (lf 92919873962120) (lf 972894631594852500) (lf 3522869) (lf 92919873962120))) (node (node (lf 110512261111941) (lf 103366241058964) (lf 1585320401457250336) (lf 3506559)) (node (lf 10268893319) (lf 42336097181701) (lf 13577312605488510992432) (lf 117659824472116)) (node (lf 1859747) (lf 15906480325) (lf 3227907) (lf 17047576702)) (node (lf 11879686285) (lf 999917878962077846) (lf 3424585) (lf 11879686285))))) (node (node (node (node (lf 1106053) (lf 15906349229) (lf 119311441764505) (lf 3195211)) (node (lf 6198790635083801870468) (lf 1396146124410372118) (lf 13060772241828601151522) (lf 16644177936)) (node (lf 118209782161559) (lf 117111478853765) (lf 16175194289) (lf 139650057355316)) (node (lf 29140078338053) (lf 5302181903) (lf 3350935) (lf 17047683198))) (node (node (lf 10000343173) (lf 1450033) (lf 8265118743802991411352) (lf 3318163)) (node (lf 6493974569610265067656) (lf 33539064504349) (lf 130857387704486) (lf 11274616860)) (node (lf 1261025489527668744) (lf 127007486189767) (lf 2040024) (lf 2031811)) (node (lf 30239321546759) (lf 62128917192781) (lf 3326235) (lf 30239321546759))) (node (node (lf 11208417415) (lf 16174686377) (lf 6510190621) (lf 3285391)) (node (lf 15944596496403) (lf 1432213954964701230) (lf 1941613) (lf 1597475)) (node (lf 855771900466610318) (lf 110514274869385) (lf 16980484285) (lf 15772319828)) (node (lf 8486285992611741450374) (lf 14698586323) (lf 3195179) (lf 8486285992611741450374))) (node (node (lf 84122371432583) (lf 1387141674136125476) (lf 15101321435) (lf 3391869)) (node (lf 1237015) (lf 104466222547104) (lf 69826572574767) (lf 16912449571)) (node (lf 10805780625) (lf 1794243) (lf 16980582625) (lf 139653010145376)) (node (lf 10994736881380318609442) (lf 52232641470487) (lf 3522871) (lf 10994736881380318609442)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 136903762043033) (lf 3342667)) (node (lf 24740152582149) (lf 104465887019158) (lf 15168209060) (lf 109961363914776)) (node (lf 12282159239) (lf 13758931077) (lf 1007667) (lf 131953610063926)) (node (lf 99517145063557) (lf 14966989007) (lf 3547567) (lf 99517145063557))) (node (node (lf 11074183301) (lf 62125695639569) (lf 6376087579) (lf 3490145)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 62129454243913) (lf 14227767324)) (node (lf 972861642219094152) (lf 127008023109831) (lf 8523833403) (lf 116561655005256)) (node (lf 88859811084653856798556166) (lf 123709085573321) (lf 3178789) (lf 88859811084653856798556166))) (node (node (lf 1122313) (lf 3691421747) (lf 8389238813) (lf 3457393)) (node (lf 29138736029701) (lf 1564855) (lf 13429788191944845393964) (lf 14362001443)) (node (lf 1318945) (lf 7969930299079227113608) (lf 69826438225983) (lf 139652204838996)) (node (lf 10920940888539839889416) (lf 8043744303020015894674) (lf 3457325) (lf 10920940888539839889416))) (node (node (lf 110511187370119) (lf 1387141674136010772) (lf 15101321423) (lf 3506557)) (node (lf 47830433718279) (lf 811075) (lf 132507192058031) (lf 116559507521576)) (node (lf 303139) (lf 663629) (lf 2040049) (lf 138553901154406)) (node (lf 1532079) (lf 1540282755446259734) (lf 3350935) (lf 1532079)))) (node (node (node (lf 873787397950718084) (lf 11879702695) (lf 136903762026697) (lf 3408215)) (node (lf 112161729912964) (lf 1531963) (lf 61029808136231) (lf 126454038577176)) (node (lf 7896026202252887867526) (lf 47834058006599) (lf 1666398938913718322) (lf 14228676692)) (node (lf 12148121765) (lf 13893165199) (lf 3277077) (lf 12148121765))) (node (node (lf 1105927) (lf 11879702673) (lf 1126021967331868826) (lf 3309923)) (node (lf 10134659219) (lf 12685058221) (lf 893035) (lf 876572)) (node (lf 1270064576834265106) (lf 7896134315035445444742) (lf 17114816731) (lf 15772221512)) (node (lf 127005338443943) (lf 132505178579145) (lf 3309863) (lf 127005338443943))) (node (node (lf 13745036271621) (lf 3691405331) (lf 69825498701915) (lf 3359091)) (node (lf 99516071190675) (lf 12819325111) (lf 16980484269) (lf 15436374118)) (node (lf 53328528744465) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 16644751446)) (node (lf 792726454291169416) (lf 119311307415701) (lf 3424565) (lf 792726454291169416))) (node (node (lf 110510650499205) (lf 103366241173652) (lf 17114587351) (lf 3408255)) (node (lf 10268893331) (lf 1859779) (lf 9372026984762365821102) (lf 138549740404776)) (node (lf 1351843) (lf 14027432133) (lf 3162371) (lf 2031723)) (node (lf 7315267629) (lf 999917878962176198) (lf 3227975) (lf 7315267629)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 123709622395033) (lf 3539287)) (node (lf 13892722831) (lf 16845889723) (lf 13208364209916567142438) (lf 16644243480)) (node (lf 10330320810210796666888) (lf 56629748359175) (lf 1859795) (lf 15435874371)) (node (lf 1368103) (lf 53331750412361) (lf 3473689) (lf 1368103))) (node (node (lf 10134560903) (lf 132503030833321) (lf 8389353501) (lf 3457383)) (node (lf 10403111059) (lf 1564735) (lf 1941739) (lf 17046683676)) (node (lf 2214830101) (lf 12101424440460528091144) (lf 2072701) (lf 139651399532616)) (node (lf 127005875364007) (lf 5839167571) (lf 3457321) (lf 127005875364007))) (node (node (lf 22541666230281) (lf 12550856883) (lf 69825364451415) (lf 3449251)) (node (lf 117108257235077) (lf 17114325175) (lf 69826572574823) (lf 16107044899)) (node (lf 1319065) (lf 1925325) (lf 17114800353) (lf 15772418144)) (node (lf 96768366002312) (lf 117112082825364) (lf 3359031) (lf 96768366002312))) (node (node (lf 92919001391241) (lf 1499191) (lf 15101321433) (lf 3539327)) (node (lf 12282175639) (lf 46734143692805) (lf 13577312605488510795824) (lf 123157382692916)) (node (lf 1351717) (lf 15906480269) (lf 3252619) (lf 16644964464)) (node (lf 15906250925) (lf 999917328870719638) (lf 3457353) (lf 15906250925))))) (node (node (node (node (lf 1335429) (lf 15906218125) (lf 136904298930391) (lf 3244363)) (node (lf 7379382255801213173892) (lf 1396149973036613654) (lf 1892579) (lf 10200776728)) (node (lf 12282159251) (lf 13490495621) (lf 16175177905) (lf 116560447045686)) (node (lf 10773096719422698307588) (lf 7449731087) (lf 3416479) (lf 139654889193596))) (node (node (lf 11074084997) (lf 62125695688745) (lf 9150562459341049888920) (lf 3375457)) (node (lf 7674566190327676371080) (lf 68723570860085) (lf 127008761233574) (lf 12080021532)) (node (lf 119307280507017) (lf 113812943986823) (lf 8523849851) (lf 16912449603)) (node (lf 56628540153895) (lf 62128917192777) (lf 3490077) (lf 56628540153895))) (node (node (lf 13355901063) (lf 16174686353) (lf 8389402653) (lf 3375473)) (node (lf 29138736029715) (lf 12819325111) (lf 68727060930637) (lf 1597603)) (node (lf 999903581619568790) (lf 119310502125705) (lf 139105000063164) (lf 131955623329876)) (node (lf 8486322024707295297670) (lf 14295916691) (lf 3244331) (lf 8486322024707295297670))) (node (node (lf 92918464454791) (lf 1387141674136125460) (lf 123710025162959) (lf 3416479)) (node (lf 30238247673875) (lf 565315) (lf 69826438291535) (lf 16912769148)) (node (lf 15100813465) (lf 1053962173398220994) (lf 2072825) (lf 15772467302)) (node (lf 1433773) (lf 1540282755446358086) (lf 3211583) (lf 1433773)))) (node (node (node (lf 1597575) (lf 7449485359) (lf 123709622493385) (lf 3359055)) (node (lf 112709673787525) (lf 100617260679318) (lf 129757540286628) (lf 116558433779736)) (node (lf 14429642887) (lf 14295801989) (lf 811091) (lf 16644489270)) (node (lf 12148088997) (lf 16040730831) (lf 3383707) (lf 12148088997))) (node (node (lf 13221666949) (lf 11215841098488869093392) (lf 8255135771) (lf 3514795)) (node (lf 7674638256168252833928) (lf 12685107381) (lf 62129454243881) (lf 14362001436)) (node (lf 972865490711134344) (lf 118211393151111) (lf 17114833147) (lf 123158724870216)) (node (lf 88859811120685952352403462) (lf 132505178595529) (lf 3227941) (lf 88859811120685952352403462))) (node (node (lf 22541666164743) (lf 3959857203) (lf 12839366270349736509468) (lf 3482023)) (node (lf 46732801155093) (lf 17114325175) (lf 16175177933) (lf 15033172003)) (node (lf 18143888220177) (lf 936859236700815496) (lf 1720444884832075870) (lf 123159664394326)) (node (lf 10920940892388331929608) (lf 1744981) (lf 3178801) (lf 10920940892388331929608))) (node (node (lf 110512261111943) (lf 103915996995749) (lf 14967070935) (lf 3539325)) (node (lf 47832447000599) (lf 1614019) (lf 140203773452495) (lf 117659019165736)) (node (lf 319523) (lf 7315529805) (lf 2040033) (lf 139653412798566)) (node (lf 1925295) (lf 119311441748167) (lf 3178821) (lf 1925295)))) (node (node (node (lf 1089541) (lf 12819243183) (lf 119311307448473) (lf 3424599)) (node (lf 9731956871) (lf 8254873627) (lf 13208364209916567371846) (lf 10201423896)) (node (lf 1253401) (lf 56630151028807) (lf 2056419) (lf 14362001475)) (node (lf 11611185285) (lf 16040845519) (lf 3375385) (lf 11611185285))) (node (node (lf 4764803079) (lf 16174686383) (lf 8389402715) (lf 3359079)) (node (lf 10403094675) (lf 16980091061) (lf 909419) (lf 16107044892)) (node (lf 12550627475) (lf 8486430125394151096454) (lf 17114816699) (lf 131954818023496)) (node (lf 100616656707719) (lf 123709085556881) (lf 3375401) (lf 100616656707719))) (node (node (lf 22541666164741) (lf 12282405043) (lf 53332690001999) (lf 3391859)) (node (lf 117108257235091) (lf 140200551866551) (lf 15906480301) (lf 876579)) (node (lf 1297054836503805968) (lf 1695949) (lf 17114718399) (lf 138552827412566)) (node (lf 96768366002340) (lf 118761551708356) (lf 3473717) (lf 96768366002340))) (node (node (lf 92919001325701) (lf 99517749035156) (lf 9371954918371161194702) (lf 3441023)) (node (lf 100615582834835) (lf 1613893) (lf 1974385) (lf 100067638165556)) (node (lf 1368227) (lf 15906513101) (lf 3187075) (lf 2031851)) (node (lf 90673421238059478307602444) (lf 999917878962176150) (lf 3375433) (lf 90673421238059478307602444)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 136904298930329) (lf 3178845)) (node (lf 11745222791) (lf 16845856923) (lf 127008828350631) (lf 138548666662936)) (node (lf 1261025489527685140) (lf 56630687948871) (lf 1859763) (lf 16107044931)) (node (lf 30239724216359) (lf 62127843434569) (lf 3490073) (lf 30239724216359))) (node (node (lf 11208302727) (lf 11879686289) (lf 8389402709) (lf 3506535)) (node (lf 14161207443) (lf 69823216705591) (lf 1958123) (lf 12080021539)) (node (lf 4093911069) (lf 12101532526851584983048) (lf 8389500989) (lf 117661971955796)) (node (lf 127005338427527) (lf 6107619411) (lf 3506473) (lf 127005338427527))) (node (node (lf 40133852274697) (lf 12282388627) (lf 69825364418639) (lf 3187075)) (node (lf 117110136316053) (lf 1564861) (lf 62129856897103) (lf 16107462768)) (node (lf 1319057) (lf 1695939) (lf 2089209) (lf 131956428636256)) (node (lf 96768365985928) (lf 118761551593620) (lf 3408183) (lf 96768365985928))) (node (node (lf 110511187435657) (lf 34638307581975) (lf 15101272273) (lf 116557896908816)) (node (lf 14429659287) (lf 11953868503918561476612) (lf 13577312605488242360368) (lf 131953475846196)) (node (lf 29140078370853) (lf 1062963875027648652) (lf 3260675) (lf 138554572243056)) (node (lf 12684992677) (lf 123709622509781) (lf 3490121) (lf 12684992677))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf9a3c4c31907cd 0x18a23c5c31f08ae 0xa322cdc59b0cba 0x149c2a9478d84ae) (w 0x1e4628585528f1f 0x165c2c7861307d9 0x33c13347938246 0x1e5e33986128f2b)) (q (w 0x19cc2ee47998bee 0x19923cec5970f37 0x67c14046658cce 0x171c0c381e50582) (w 0x15ec2bb857d0b5a 0x12922bac0030aea 0x3bc08f45ad8a3e 0x1e8626e85508f3f))) (q (q (w 0xfa43d1c7970b2d 0x154c28682828f4b 0x16242c586770bc6 0xfa23d3c6170c36) (w 0x93414147a98a26 0x1eb633986708f57 0xc141ed47af8cc6 0x1994324430581c2)) (q (w 0x1ec606582668c93 0x159c3d9c56f0ec5 0xb2416881f08f6b 0x1ee60ae812e8f6f) (w 0x1eee20c84210e59 0x1eec39c84170e91 0x58e0b187608f7b 0x1efe2af85670f0d)))) (q (q (q (w 0x189a3e0c2d30289 0x11ec33887c38ce6 0x163c32a85148ce3 0x175632e85d48cab) (w 0x1e0c3e2c55b0f09 0x193c30c47c78f7e 0x1e6c2e847c98c7a 0xb7616e828c8f97)) (q (w 0x18b23e1c7c30c25 0xa5c09a462d8c5e 0x142c2a74135885e 0x1f02217c3e7052f) (w 0x6240f847c182ba 0x1f3e11c81f08f9b 0x1cb639680df0df1 0x1f4638080df0e91))) (q (q (w 0x1d1a2c5c58b0b4d 0x11ea2d3c6ff01be 0x189430547d38c4e 0x1f560f283550b92) (w 0x1f5e06c825b04e9 0x10ba3ecc0d90029 0x172a1c2c385070e 0x174a1c3c1e50b0a)) (q (w 0x1c9400a442f8cce 0xb5c0f845cb8dc6 0x5d40bb81da85af 0x1f6e33986368e4b) (w 0x10d23eec521051d 0x57409444358a62 0xf4628983d08a63 0xfa22e4c5c903c9))))) (q (q (q (q (w 0x175433447df8f22 0x19a607087d88bab 0xf6a3ecc5670ead 0x1ebc2a047e18606) (w 0xdd41bb84888f5f 0x1d362af874c86eb 0x16e62e986670b71 0x11da3f1c37b09b1)) (q (w 0x52c0a283910862 0x1f9e181848c8fcb 0x149229cc5390a45 0x5340a547e9882a) (w 0x1fb60be848a8fd7 0x19dc30bc65d0c2d 0x19742fd47ef87ce 0xd043f9c6290fe3))) (q (q (w 0x196c2bd47f588f6 0xbfa3fbc0030b8e 0xd5430185770bde 0x123410184d88aef) (w 0x80c0ef45ef8912 0x1a1a3fcc4d903fa 0x159c34f87fb888e 0xaee15d81f08ffb)) (q (w 0x16ee325865d0b75 0x1a6a15dc2b30575 0x1f3413b47ff8ada 0x200618785ee8f9b) (w 0x9da401c24d04c9 0x7f4245480584ae 0x202612c81f0900f 0x122a405c4d30911)))) (q (q (q (w 0x934140480d89a6 0x20460ca8272901f 0x1f8a2c1c5850b05 0x77c24681fd0a0e) (w 0x148a283c18f0916 0xb34146458584ba 0x186e317861a8fc7 0x2f408a48138bc6)) (q (w 0x45612e81f0817b 0x7c240ac4470d59 0x204c14245378a6e 0x3bc12683ed1027) (w 0x16342d0481788b2 0x20661d5847a8b43 0x15ee2be857b0005 0x15f6262817d0921))) (q (q (w 0x14e240dc05d0245 0x45414645398792 0x9ca08ac177037a 0x16342e0481d84ae) (w 0x179240fc1cf0b83 0x96c00a45e58b1a 0x208e0da81f09043 0x20961d384b30681)) (q (w 0x16342ed482780c6 0x176e3fb81e48b1b 0x7923fbc1951039 0x144414045c78b8e) (w 0x20a6031833e8503 0x7c2303c60706a9 0x634410482b855e 0x1f32410c27b04ea)))))) (q (q (q (q (q (w 0x1f36261851b0536 0x18ac326c64f0c99 0x174c3338598905b 0x18441e88268905f) (w 0x9d21e8c5870ba6 0xf442fc4587805a 0x174e32785fc87a3 0x1fcc23d46118b3a)) (q (w 0x20c626a85468fe7 0x48a419c4d50915 0x1aea3cec2870f3a 0x15b43bf48358882) (w 0x20e60a886ba906f 0x16742dec64f0b79 0x204e40983ea9077 0x20d229bc4c30a6d))) (q (q (w 0x57c172483d887e 0x21062b3883c907f 0x9a2286c50d0a9d 0x1fcc4124843905e) (w 0xf0c1fb47f3874e 0x1fce03187f2904b 0x5239ac7e90e69 0x148412d83dd0052)) (q (w 0x6240fc827703be 0x52422c6691042 0x9dc291818d078e 0xd8c42288090cd2) (w 0x1f342018415066a 0x127c0da88210a4a 0xbc40bb80490cd2 0xf1c0cc80148f9b)))) (q (q (q (w 0x208617888098a46 0x54422c30f0919 0xbc4334827704b6 0x211c1378820908f) (w 0x9be0bb8049093e 0x159c137855f0a75 0xbc419a836103da 0x7be02481ef0fd2)) (q (w 0x7bc137c4030a49 0xf74018801483df 0x9d413d852104b6 0xbc40bb80490cd2) (w 0xa6c40441ef83de 0x105419a836303e2 0x149413a81ff0806 0x7bc0e18257100a))) (q (q (w 0x5dc17886690f9a 0x1d2a0f7c49f0092 0x7bc0ffc567102a 0x21040ff41ef9082) (w 0x127e2b6874686c7 0x1c42334c26f06c5 0x1aba3e6c757102e 0x1f3440b8809888e)) (q (w 0x6743fe85670cd2 0x111c35448178626 0x1ff42b387cd1043 0x19a440b8313033a) (w 0x1f3622386bc8cd3 0x19a6334855f0f7e 0x1fae07282bd0fd5 0x163c2fb88270d49))))) (q (q (q (q (w 0xc4c07283ed0c26 0x205c16687e4902f 0x1af435784590d56 0xcd41ca814d02a2) (w 0x1adc23c804905e2 0x1f0c23d481782a2 0x211e22c87c387da 0x1a92424c4470d6d)) (q (w 0x116422386ab0fe6 0x205c42487cd1012 0x15b42928403082a 0xd8c3fe83130abe) (w 0x52a3f9c6690372 0x11ec072814d059a 0x1624309862907da 0x209c2fb85fb0b1e))) (q (q (w 0x11641ca8391074e 0x10543ab83350e76 0x15b43bf85250806 0xbc43f987bf0dea) (w 0x159c3fe80490626 0x162633481b906c6 0xd4a2c7c30f07bd 0xc0c1eb46138606)) (q (w 0xf1c12f85228f7f 0x1a9e22386a68fe7 0x11ec2a987eb07d9 0x193c31486770c32) (w 0x209c2fd85fd0cba 0x1bfc2938459074e 0x1bac2af856d0e0a 0x162437d87030df2)))) (q (q (q (w 0x7bc2b387fd0626 0xc9419683950722 0x52405e814a8b13 0x211c3d3814d057a) (w 0x1bfc22c83a707da 0x3bc2af856d0e0a 0x19a437c86fb0dee 0x12418985890372)) (q (w 0xe541c881ef0ffa 0xcd205ec325065a 0xd8c05e82f104de 0x2f61b187e90092) (w 0x2f40a4c4190a49 0xe4641a874a83df 0x14920f7c1ef0ace 0x10842924589881a))) (q (q (w 0x2941bc83b88bfb 0x19cc2db40a5815a 0x10fc0f743b98bba 0x2f40a488148bbb) (w 0x5243a240bd83de 0x2f62ee80bc83df 0x177626482ab0a81 0x9da334c2b51055)) (q (w 0x1f2c13346eb8332 0x1be61bd848a8def 0x107c29246fb891a 0x1bfe1c58480883f) (w 0x1c1605e856f0ec9 0xf6a3e5c5bb039d 0x157c38247eb8786 0x1ff621285248e0b))))))) (q (q (q (q (q (q (w 0x73c40bc83b0249 0x73a415c0630966 0x1492423c4b300c6 0x1fdc0f848498836) (w 0x143c24b484b8cd2 0xea41a0484d87d6 0x214604d80ac909f 0x129a429c4dd0a9d)) (q (w 0x13c40f84855890e 0x216623383f490af 0x161e12b85871039 0x216e1e4846307e9) (w 0x18fa42ec10b0b95 0x212a2ffc5ff0c5e 0x18fe14582c70596 0x212e0238049051d))) (q (q (w 0x126a42fc39309e9 0x121c25248618a1e 0x192e32e864a90c7 0xafc160845d0fa9) (w 0x153c1c0836f0992 0x19dc27f84fb0aa2 0x18ec339865d0c8e 0x149c0d3849d0c6e)) (q (w 0x191c27f436f89ba 0x18de327863c8703 0x4aa31ec3130955 0x17ea432c12f004a) (w 0xd0c28085fb8c96 0x129a325c0610752 0x7c2433c19d0626 0xffc4124869858e)))) (q (q (q (w 0x21b602084a690d7 0x2142437c0df07b5 0x147c139485185c2 0x21ce28f827690e3) (w 0xd0a2c1c5830005 0xc6424e487580c2 0xb5e16d82d690ef 0x95c3c6821b051d)) (q (w 0x13fc2fd83408437 0xa4216dc3a909ba 0x148a43cc19d057a 0x8740a5487b8536) (w 0x1e3243ec2d90522 0x11414542cf859e 0x18ee32e863a90ff 0x197615c82b103e1))) (q (q (w 0xf6a440c4870945 0xb3414848838052 0x1ebe3d7878e910b 0x14ea443c5270aa1) (w 0xbc419b44c38986 0xcd61788334866f 0xc421e6c2f30799 0x5dc0e1431185de)) (q (w 0x71e0bb81c68387 0x13d20e2c1770389 0x12f426c44f5897e 0x66e0ba819a89b3) (w 0x133229dc4bf10bd 0x5bc0d744cd896a 0x6b60b781ac835f 0xc8a17fc2e705fd))))) (q (q (q (q (w 0x12e4242432385d2 0x61e0b68186890b 0x1fe242fc40b0a49 0x117c1c247f9897a) (w 0x192e116864a870b 0xdba16dc4ad05b5 0x5b42ba436f895e 0x16062c080028aeb)) (q (w 0xa2bcc5790005 0x164c05940038afe 0x15fe2e181e48167 0x7da0f2c5c503c9) (w 0x180c1aa41f78b9a 0x170e30283548b27 0xd522e2c60906a9 0x18341aa45cd8c16))) (q (q (w 0xe26307838886ab 0x1212301c6330909 0x195c28a44858c6a 0x145632c85148c0b) (w 0xe22059c6730165 0x199c30243898ce6 0x164632785908c0b 0x167a0fbc64f03ed)) (q (w 0x197c2bf459f8c5e 0x164e32f85928aff 0x7922bcc6610af1 0x19842e141e58cc2) (w 0x16be32d85ae8b87 0x17c22d9c65b0b65 0x196c2fa45f18cb6 0x180e32d86028beb)))) (q (q (q (w 0x1712001c6450005 0x18942d145c58c8a 0x160631285808b47 0x16922e6c6250b99) (w 0x17b42d545a58bda 0xd7e1af80148b57 0x52179c2f30029 0x1b1400a42ef85de)) (q (w 0xbc617880148bdb 0x5217ac2f50029 0xd9400a435986b2 0x182638a801486cb) (w 0x52305c7290029 0x1c6c00a460d8e42 0x4e0098366802b 0xd9a307c6c706cd))) (q (q (w 0x3c1b340098012 0xd9e36d860e801f 0xbd22f6c16b0bd9 0x5cc24242f582f6) (w 0x180e0b98602890b 0x182a304c6cb0c11 0x1b7c306460b8dce 0x5636880148c1b)) (q (w 0x192a08ac1150521 0x93c2ed460f8966 0x9b4133818304a2 0x3c00985ca8bb7) (w 0x172a312c7770012 0x129a317c10101ee 0x179414146338372 0x96c13b46358cfa)))))) (q (q (q (q (q (w 0xb5c1464645831e 0xf0418d857a8c97 0x1292327c3e907da 0x16ec28046578372) (w 0x8b402e83ab03a2 0x19661d383428b77 0x8d611f823503e1 0xb92073c0e70af5)) (q (w 0xe941aa423f857a 0x32409243a58742 0x1d403485ca8cb7 0x1ddc11a86848cbf) (w 0x190c26646618dc6 0x95414144cd8b9a 0x199e08887e28c87 0x126a001c0030b29))) (q (q (w 0x11bc3124595834e 0x3142c0467388e6 0x1b1e0d282848d8b 0x172a073c0eb01cd) (w 0x2172365c109021e 0x83c2a846db8226 0x95c13a4715841a 0xe00180d28e37)) (q (w 0x181a069c2b70e35 0xadc40e439d873a 0x1ca629685528e43 0xd0242ec3c307b9) (w 0xc4177488980c6 0x223603181249117 0x73a447c0e10c15 0x742448c59d0b7a)))) (q (q (q (w 0x225609288939076 0x1542445c1751115 0x6f425248978a5a 0x6740e6489989da) (w 0x1b2c33983fa9137 0x16742e98342913b 0x22860d381cc913f 0x1732320c5e50c81)) (q (w 0x181a451c45b08aa 0x48a452c45b08aa 0x73e0e7883b9076 0x8de120823703e1) (w 0x494120c59b08f5 0x22a606c82f0914f 0x129c251821f0385 0x22b606c83da9157))) (q (q (w 0x153a1e5c3cb05e5 0x1c1425248af8a4e 0xa42382c5490946 0x36c09848b181ca) (w 0xc6416d48b380f2 0x21b601f886c85b7 0xfe245ac0710261 0xbca3eec1050fba)) (q (w 0x3ec09748b780da 0x22ee032815b1173 0x137e26f8317092d 0x4c245ec4dd0aa9) (w 0x1e2245fc12b007a 0x65413d486190c2 0x13440ca848a9183 0x128c05e84a49187))))) (q (q (q (q (w 0x2316243848a817b 0x1314463c4870911 0x38437548c985ee 0x23361e183f89197) (w 0x1e32467c1c110a9 0x2f243fc25710fe 0x3b42c148d1890e 0x181c1aa864f01d2)) (q (w 0xc541c2838891a7 0xe163d6879709c6 0x126a1c4c7c9092d 0xf0c1eb48d58f92) (w 0x204615a881091af 0xb6a3dfc40f0f7d 0x1f6c42642db80be 0x17dc1a0484d8f2e))) (q (q (w 0x236e07783ea91b3 0x99a46ec4870a45 0xbc1ec48df849a 0x96c44548e187ae) (w 0x47a471c27b04ea 0x136c46848e58196 0x23a62b3872691cf 0x4aa37fc4670dfd)) (q (w 0x174413348eb82ba 0xfd402383f691db 0x43c19783fa91df 0x23c608783fc865f) (w 0x2034479c3110919 0x23de26b819a91eb 0x236a47cc4db0951 0x23a23ccc33f0f32)))) (q (q (q (w 0x23ee22c88530a4e 0xb9247ec1551031 0x3ec09448ff8f6e 0x81e10384d89203) (w 0x1232481c3c70fc1 0x15bc3914905890e 0x242610284d8920f 0x23ec2a788e70e39)) (q (w 0xba41f3861b0cf6 0x241c38c845905d6 0x1c9c2af872b0a4e 0x10fc389471d8ace) (w 0x1c5c483871904de 0xbc13d47138e3a 0x122c40683110a8a 0x1c5e0c7826f091a))) (q (q (w 0x23a2338c6710aa9 0x15b438f47138e26 0x235a389c7230e26 0x6e40ed471d8606) (w 0x1c9e06b89028e3f 0xa3a395c5030911 0x1043ee480d8372 0x35413b47dd807e)) (q (w 0x4dc15048d7831e 0xf561ea848c826f 0x1822474c7a90509 0xf2a47dc0d501b6) (w 0xf2e1fd83f70666 0x9ca1fbc21909e9 0x1f3a481c18f04b2 0xb043ea47cf8462)))))))) (q (q (q (q (q (q (q (w 0xc40cd4907857e 0x243624386329217 0x4661a0811908f5 0xa0a26fc4ad09bd) (w 0x1e5c3cd80ef0f52 0x4ac03f8422921f 0x135c247407f8252 0x3cc36381869223)) (q (w 0x17242e385810b5e 0x1ba42938514830f 0x15942ae85e50dca 0x45c0778425050a) (w 0xf840b9817102de 0x1b220b9c3bd079e 0x157620c8515887e 0x9cc2b2c19510d1))) (q (q (w 0x1b640b582d90576 0xadc2c345af84ae 0x1e3443f80b50bda 0x41c2f645878b5e) (w 0x21fc2c386eb10d3 0x161e2d7878d04ae 0x2014022819910d1 0x38422586c88b5f)) (q (w 0x1a8c2d780b50bda 0x18fc02285870dca 0x161e12b86d902d6 0x86c36c816b0cd1) (w 0x5ac2b245af8b0e 0x95c2d782730db2 0x5ae2c3878d0436 0x218a2b2c45107d1)))) (q (q (q (w 0x4441fe4587837a 0xa5e14b83e88b5f 0x4ba2f6c05d0249 0x148413b463f8fba) (w 0x20162f282848db3 0x1b82431c1951065 0xdec18848698ace 0x1b9420185149227)) (q (w 0x1b3a28ac52510d2 0x1b2228ac5150ade 0x1494344841102e6 0x5ac3608849083e) (w 0x214a0b9c5150d9a 0x1b4a48ac52708b2 0x1b4e2a7885311ce 0x239e29384590a9d))) (q (q (w 0x3bc36988050cf9 0x5bc292855d0d12 0x149c0b586c102e2 0x1b3422c88690dca) (w 0x5ae0b986cf0a2a 0x5ac0b9c55f0dd1 0x5ac2b686dc82d7 0x57447f416b8dc2)) (q (w 0x157615789028a2b 0x1a8a360c14f0249 0xe4c19a46d3855a 0x1b4c13246e9894a) (w 0x5ac35f842f02da 0xc0c1ee416b82e2 0x5c60dd833482db 0x1afe36481490dc1))))) (q (q (q (q (w 0x23a2369c56d0dc1 0x17142f482c301de 0x1e3c27184370886 0x7840b7845911ce) (w 0x177c36b86c303c6 0x1afc34486750c2a 0x5ac29284110d9e 0x1b4c36e86c90dc2)) (q (w 0x1a8a0b5c6e102e6 0x9920b5c16b0896 0x20c211416f8b1a 0x1b920b9c12b0252) (w 0xf720b5c16b0ace 0x5ac37041e18a32 0x5ac13786cc82d7 0x1b9421f86ce82d7))) (q (q (w 0x5ac36485670ade 0xc6018831082d7 0x78e1e183ff07b1 0x12120b5c16b0dc1) (w 0xbb430142c385da 0x81e1be820685db 0x1c72242c0df11f5 0x105c39344018802)) (q (w 0x133625a84cc8a33 0x235a1c2c45f0709 0xe7c1c245e984b6 0x1bcc0408684870b) (w 0x5ac06486c48103 0x1e6c3cb88e88c07 0x191606c86448d13 0x125a140c2810931)))) (q (q (q (w 0x3bc09044978632 0x1afe29785228d47 0x76a361c0e907d1 0x1182362c06b036e) (w 0xfaa230c5c30c46 0x38445445c38632 0x3c412a82848c47 0x1b3606d88b48d93)) (q (w 0x1b3e07c80d50255 0x1b4e20981670261 0x63436bc8731089 0xbbc1ee46dd81be) (w 0x5e429080fb0dc3 0x37c2f4818f04ee 0x1ac29846e58dba 0x9dc0bc85210dc2))) (q (q (w 0x1b7406f85e9031e 0x12fc42b45318dca 0xffc1eb46dd8956 0x13fc0fa84cc8dc3) (w 0x1041fd46e589f2 0x11742a7471d807a 0x117c3ea452b8a56 0x1e52393c16b08ba)) (q (w 0x14741ee4795849e 0x215e1b6847a900b 0x176a1b7c16b06dd 0x5ac2bc45db82d6) (w 0x160e0b585828af3 0x16022bdc16b0af5 0x5ac2e4458182d6 0xe1e0b583868b93)))))) (q (q (q (q (q (w 0x15fa2e3c16b0b8d 0x5ac0f2457f82d6 0x193e0b5864e83cb 0xa3eac16b0fa9) (w 0x5ac073400382d6 0x21a60b588d281cf 0x61a454c16b120d 0x10143aa416b82d6)) (q (w 0x106434841878d3a 0x1a3a0c3c1870806 0x6b245ac73f081a 0x22d2469c5810b6a) (w 0x16b414748b5830e 0x195e243865691af 0xd5247dc3a709fd 0x9c0eb48ff8b06))) (q (q (w 0x5dc411490783ba 0x209608288249047 0x164e2c9861f089d 0x187e1e5833707f5) (w 0x129a48bc1970921 0x181a48cc1bb0666 0x120248dc45708a6 0xbe447f491d86ee)) (q (w 0x23fe07083dc85f3 0x247e12680ef0505 0xd7424480310915 0xcd2018c4c1097a) (w 0x1484437435d8082 0x37c45f827511c6 0x21be1768606897b 0x203a478c33311e1)))) (q (q (q (w 0x149c3d04921834e 0x248e06781208f43 0x1f52018c26f0061 0x37436949258992) (w 0xc642f8030924f 0x1a2242fc5b903a1 0x3bc1f6492981de 0x122c48584889257)) (q (w 0x24b607883e89217 0x1b82497c0d70255 0xf0c47046e18786 0x218618c88609263) (w 0x22c2499c06303a1 0x1f6c43048b1857a 0x10fc3ae48618f2e 0x7bc2b387790ade))) (q (q (w 0x4641f641ef8d32 0x1cd41d38319095a 0x185c3f8867b0c5a 0x1de426e88e70cee) (w 0x157c3bd84590ace 0x12fc05e876703de 0x1d742b687730982 0x10fc3a241198ade)) (q (w 0x1d742b387790232 0xc43a841198ade 0x143c24b40318232 0x19dc30b863b0f12) (w 0x165a08cc45911ce 0x1ea431a41ef909a 0x1fbc42944bf8f4e 0x143c31d84968983))))) (q (q (q (q (w 0x137442984c10cee 0x10c19b44c18632 0x1a6607385c68c6b 0x99239ac4591255) (w 0x18c1a14745849e 0x171c0d2857a8ea3 0x11ec21b83a4834b 0x3a407685828ebb)) (q (w 0x14a415385408ecf 0x1f523bcc7d50ee7 0x13942e3477b8742 0xd161a284908f4f) (w 0x214c3f7c5090931 0x69c430492b89ba 0x24d6079857a90c3 0x84e10882130931))) (q (q (w 0x1dda24cc04107f9 0x3b409040318062 0x82c0d74777809e 0x7420d7c1cd03a2) (w 0x13e43b8405d80ba 0x24e612985c8926f 0x21e649588791179 0x7c245ec1c1094d)) (q (w 0xa3c16382cb02ee 0x1952163c031051a 0x1ca225cc4bb0972 0x5fc2ba44bb857e) (w 0x25c0254575849a 0x1ca616186548097 0x24ee11482270b8d 0x9b23a2c2a70e89)))) (q (q (q (w 0xcfa49ec17f0552 0x1272029c31b00a6 0x1374394493f834e 0x3c4321454b8a96) (w 0x1ca626a819a8c87 0x1eda0f8c03103e1 0xc440047b78062 0x45601881149003)) (q (w 0x17ba283c0310a0d 0xc433445ef8062 0xb5e01882d68cd3 0xaea32ec0310cb9) (w 0xc432542bb8062 0x2601880088c97 0x3a11ac0310469 0xc4009400f8062))) (q (q (w 0x8de01882368027 0x14523e7c0310f9d 0xc441145158062 0x14a412986548063) (w 0x195611282e48a53 0x122a230c8a908c1 0xfaa411c18b09a2 0x20724a0c0f30636)) (q (w 0x63c4824943831e 0x8cc11e81f0928b 0x251e22586b08467 0xb5616c82d503e1) (w 0x20324a4c377069d 0x138427f494b84be 0x203428f863289c3 0x253e10881ac929b))))))) (q (q (q (q (q (q (w 0x772150c2a103e1 0x1f3c0ef42338466 0x24022aec18f0aba 0xbf417c490180d6) (w 0x2546272855085f3 0x254e486853b0cad 0x8ca4aac1771109 0x2534406834704ba)) (q (w 0x139427d42338372 0x5e440686d4929b 0x1b561b6833a82f3 0x255e08681070b95) (w 0x170a374c6e9094d 0x20b427f47c98f92 0x256e2b3870292b3 0x24aa4aec44b0f05))) (q (q (w 0x186430d86370cf6 0x8cc1ae81dc8c33 0x14ec1c981f1047a 0x16b431985250442) (w 0xa3c12e851f0522 0x8f607d85ca8467 0x13b4252461b81ea 0xec41db862489db)) (q (w 0x235646a88da8763 0x4ea4afc46d0c49 0x11643e2413b88e2 0x258601f85ca88e3) (w 0x1d824b1c44b0d71 0xc5446c4965887e 0x158c3c24967870a 0x25ae2b5878292d3)))) (q (q (q (w 0x1d844b6c4410d71 0x7c24b5c96b12df 0x258c4b549719066 0x240c438897092d7) (w 0x76c0ef82150576 0x1aa622586a89207 0x251a4b8c9130915 0x25ac20f8973887e)) (q (w 0x107c220876292eb 0x25d64b589750d76 0x240e0c787251205 0x1dc03582f511e9) (w 0xf3c0c785e91206 0x20c48145e992ea 0x2532041c9750bd2 0xbc48945e98e2a))) (q (q (w 0x109247ac48d0916 0xf841e785250ade 0x1f0a041c08312d6 0xc7e22b83a1063e) (w 0x141a481c55f0edd 0x131c49243498692 0x24964a387629227 0x25ac0418849107a)) (q (w 0x1bf2041c96b0ace 0x1a2c20f894d887e 0x1a2e04187010e06 0x1ff4041856f0e01) (w 0xf841e7868b022e 0x1c02345c0830e02 0x2534041868b1092 0x1c02345c0830e06))))) (q (q (q (q (w 0x20e041868b0ace 0x17ba345c89f0245 0x5c425247038622 0x62c40381d882e3) (w 0x1ff60dc86e883b3 0x203414885570b59 0x43430545578372 0x15bc4a3460b820e)) (q (w 0x213446c480792c6 0x1f52424c4dd0632 0x1e0a44fc4490876 0x1e0a403c8070f6a) (w 0xab435c48d9887e 0x236646c8806929b 0xe22464c8c909f1 0x130418c87890a12))) (q (q (w 0x142641e88068713 0x1ff216cc2d90525 0x5dc0eb410d821a 0xd1c0ee47fd82ea) (w 0x9aa403c1b90c66 0x23e2135c48b02fa 0x15ac4b748f98626 0x17ee2fd84f892df)) (q (w 0x1f1c2b584590ec1 0x15ac3b049758a7a 0x25e619a84aa92ef 0x25ac284c5670a11) (w 0xe2626e838892f7 0x20b627c882d08f5 0xcd22bac1830ae9 0x39443c40438086)))) (q (q (q (w 0x1e5c3ed87ad07d2 0x206e0aa881a90f3 0x20642cd81550bd9 0x67442a459b82aa) (w 0x224c09045ed8626 0xb9e17382f89033 0x25ba17cc82f0241 0x13943ea48938ace)) (q (w 0x25f6036812892df 0x1ca624487290919 0x25fe18381990919 0x1c9639287cf03b9) (w 0x24124c0c4f10949 0x24aa4c1c3070322 0x8642c3492b8cfa 0x26160a886b88433))) (q (q (w 0x1daa4c3c82f04d9 0xc44c04989895a 0xc04405403183e2 0x23e60ce88f89017) (w 0x145c299889903e1 0x260616a81148a2f 0x47a4c5c0fd025d 0x13c091498d8ece)) (q (w 0xb660de82d8809f 0xe02099c42d0265 0xe061cf838509c6 0xf32216c17f04c9) (w 0x172a060c0c10866 0x88c4bc443380ca 0x2092050c0a1013e 0xffc4984825880a)))))) (q (q (q (q (q (w 0x244e25a891292f3 0x1302050c21d0141 0x12b41c444c1895a 0xe7e1cf89668713) (w 0x128a351c0630d45 0x11944af49678716 0x126e320849a88cb 0x204a320c18304d1)) (q (w 0x235607788d50a22 0x13be24384ef0e09 0xa32382c64d0bc1 0x974018428d8a3e) (w 0x6e416b828b0a3e 0x254e11089528063 0xf0407487a5023d 0x16141e286248f4b))) (q (q (w 0x128c0f883250a66 0x80c40586e30b0e 0x121c18184890fce 0x16164ac847a864b) (w 0x16343d6850d04d1 0x14ea286c6310c4e 0xe6c1a780a70446 0x9c015850d08f6)) (q (w 0x1f9c39484db02fa 0x121c3808303064a 0xe9c45343258f0a 0x57c192450d80c6) (w 0x224c3a4850d0e72 0x25d42cd86850ab6 0x1c3c2b4877d0de6 0xf7a192c5670d3a)))) (q (q (q (w 0xb61878845005a 0x159c34e89850649 0x1a140a786b8864b 0x159c19289768b37) (w 0x1ca64aa8980864b 0x11b6236809d0295 0x2740a5838d0159 0x134c184848e813b)) (q (w 0x155c0bc8232871b 0x7c20bcc1b90926 0x1f3c4834217842e 0x2214145895704ba) (w 0x159c37181b9059a 0x8cc2b3870e8467 0xbc43194233864a 0x254c32b432585ea))) (q (q (w 0x254e12882669017 0x255615282a90b91 0xa2a4acc24f04cd 0x136c15e84ab0a3e) (w 0xfb414b87910626 0x257e3cb87ad07d2 0x1e4426d863d07cd 0xf0446945558aaa)) (q (w 0x1e4647c82968c7b 0x18f247cc7350d12 0x243c34483e90582 0x18f607787130f2e) (w 0x3bc3cb87ad11f1 0x261408f48f988b2 0x243e2b5876101de 0x1d8448788f90b2d))))) (q (q (q (q (w 0x14f42b387c70ad6 0x17b41f642338466 0xe601c83ec8bdb 0x8ce2b382330d39) (w 0xd9c007801305dd 0xf9a487c30f0612 0xa42174c2e905d6 0x32c35c42eb808e)) (q (w 0x13a119c23312eb 0x8cc380404f81da 0x5ae0bf816a8467 0x3bc34480390c79) (w 0x159c11940398f2e 0x18f625987508467 0x5ae389824d02d5 0xfa24c0c2410245))) (q (q (w 0x1e9a4c7c45d077e 0xe8c28084ff0996 0x24b2265c6071276 0x10e41ce47a78782) (w 0x1a721cec85708f6 0x203a496c5670466 0x252a4c8c2c1033e 0x25c053494b81ee)) (q (w 0x35c06e823c9327 0x1b1e07986c6847b 0xa0c2a983e50a95 0x160415f852d112e) (w 0x93436387ad0aea 0x7442dc826c87cb 0x4ac02680c30a97 0x11f40a54995825e)))) (q (q (q (w 0x47c41788de932f 0x1a1402f8738905f 0x261e4c381249333 0x204c142850f0935) (w 0x143e46a85130937 0x143a409c0df04e9 0x69c18c850f81de 0x266e05a80e291ab)) (q (w 0x1a8a37bc6f7123d 0xd9c17948439086 0x235625888d486cf 0x22123cfc1510f3d) (w 0x142c43c488581fa 0x142c1c4487990a6 0x105c1eb43898982 0x70414544c18606))) (q (q (w 0x1960328128933b 0x15f232dc0570cb5 0x21d428081d105ee 0x123a2bec22d00c2) (w 0x65c24748758a3a 0x11ec21c83a4832f 0x24d60788934874b 0x12d625a84b7126d)) (q (w 0xd0419d801f05fd 0x12de07788e4803f 0x21e21a7c303069d 0x5ec3f348798f5a) (w 0xc6441447e782ea 0x239622883889053 0x24de1a980410695 0x267e076832107d9))))))))) (q (q (q (q (q (q (q (q (w 0x1272361c3c10d85 0x26863ed884d04fe 0x1724a0c9410af5 0x12419a405d845a) (w 0x173a4d1c4a3094a 0x160c1d2457f8afe 0x1dc41d384b48b9f 0x22062758880896b)) (q (w 0x1ad24d2c90f07ad 0x67c0d246b582a2 0x23ee25988fa834b 0xcda4d3c257051d) (w 0xcd24d4c3f908e6 0xa3c27583f31096 0xa124d5c4a5094e 0x31c06681a501ce))) (q (q (w 0x1240e149ad849a 0x7720e1c4a50946 0x47a0eec907010e 0x143a00dc1230036) (w 0x2b20d5c1ab0642 0xac409b432182d2 0x7b412441378a66 0xaac216424983d6)) (q (w 0x10b60cc86d68563 0xfd2299c43706a9 0x15f236bc2f105e6 0x11641c4457d8752) (w 0x45411088d6920f 0x1d2a4d7c1e7037a 0x107c3a049b18ace 0x11743c441ff83fe)))) (q (q (q (w 0xa43fc4789877e 0x1bde12686f68ff3 0x76c36280770649 0x129a192c94b0372) (w 0x234a362c17702f6 0x3437448d38042 0x1b524a5c17b02ee 0x5d424546d586e2)) (q (w 0x26a441249b382f6 0x41620283c3020a 0x13743d088b11099 0x5d437d48258f5a) (w 0x122c26c86fb82f6 0x5ee0bd817503d2 0x5ea0f4c57f045d 0x5ee371856709ee))) (q (q (w 0x21aa117c2bf112d 0x87c27a446988d2 0x9d210fc4a70946 0x172a2bfc2570cd2) (w 0x13dc2f7484d8ade 0xd642b382ef05ea 0xd641af862502f6 0x24aa17ac17b06ca)) (q (w 0xd662f085e50c6e 0x125a1b2c0631245 0x119c477449789ba 0x22c623188ee912f) (w 0x15e21dfc3bf0a51 0x20ec0e84529818e 0x23be03189809077 0x1cf2440c32d1101))))) (q (q (q (q (w 0x934421473d91aa 0x248e26784889087 0x126e0d383190935 0x1f1c2b787cd0ec9) (w 0x1edc32a47cd8f0a 0x228603188a08cab 0x9b242cc32d10b1 0x22b2495c0cb055a)) (q (w 0x8dc2b948ad878e 0x26061b582fe846f 0xfb24d4c46f121d 0x3bc3cb892910ce) (w 0x26d618483de90cf 0x23a24dbc4e3113d 0x69c257861906b2 0x26bc29d88d686b3))) (q (q (w 0x42436b48d787e6 0x38a084c3cb021e 0x18ec14043cb800a 0xdec3fc42818bca) (w 0x1b5e0c8848b091a 0x12c441385ff0939 0x206c1d582408bff 0x94c0d2415582aa)) (q (w 0x73413f85528483 0x154e23989a884ff 0x154433e82810ced 0x12fe25f878e8503) (w 0x1e3e25982290a01 0x1a9e38086a712b5 0x12fa3fcc3150e69 0x1bf240dc45901de)))) (q (q (q (w 0x1a9e38086a70ade 0x1bf648784cf118d 0x14602c80510af5 0xfd620183c307e9) (w 0xff2380c5030a8d 0x22da144c5210512 0xdc191482780f2 0x246201bc33b0686)) (q (w 0xccc1fc4323890e 0xfe606e88828677 0xe72005c00b0795 0x260419f43cb914a) (w 0x25c05548838682 0xde61bc8480916f 0x13d2474c18707b1 0x5740b949198442))) (q (q (w 0x14a6066852882e7 0x85a4adc0ff0f71 0xdfa0fcc29903f2 0x22f2047c30b011e) (w 0x81440e42178656 0x1c6a40ec1950916 0x2fc3c642998532 0x1e3205dc0bb0532)) (q (w 0xa6c14e871b016a 0x95c24380bb0a46 0x6f440e81f08177 0xa6605d8011090e) (w 0xa6412b80b5051d 0x122c10282788533 0x41c16c4205832a 0x2ec14c820503e2)))))) (q (q (q (q (q (w 0x2ee12b84870022 0x6644bf88f50dd5 0x7c41e6887a8533 0x23d4268836104f2) (w 0x6644bf848b066a 0x145c380429b800a 0xcc416c84f50576 0x70425384a5008e)) (q (w 0xcc6243886304ae 0x2ec19888930c11 0x13cc19a84a68663 0x9e415d81bd0b0e) (w 0x140cc897f11ea 0xcc612b84870662 0x9e426c82b303e1 0x122c47a830d040a))) (q (q (w 0x6644bf829b091a 0x161c0bb81c105e2 0x95c24384a50946 0xaec150429b8176) (w 0x14bc27882d70182 0x121c43183310d7e 0xc42060c29b04ae 0x122c0cc888b042e)) (q (w 0xf341ad84d90bde 0x95c24385370a46 0xa6c27480c10176 0x23d410b82ee8183) (w 0x654102848d005e 0xa8605d8257090e 0x121c0e0884b094d 0x1cac10f42bb84ae)))) (q (q (q (w 0xaec178835f05de 0x30414d80bb090e 0x95c24382990542 0xbc44bf83348183) (w 0x13cc16c84a7008e 0x95c24380c1037a 0x122a060c29b0176 0x5d40bd86df0a06)) (q (w 0x306243829b0182 0x3a14cc7e71295 0x148c1e2890f1246 0xcd40238293053a) (w 0x230c0f882570942 0x30414c84871132 0x2114177429b89d6 0x222c395429d891a))) (q (q (w 0xa6c25381c1053a 0x30414c80bb090e 0xbc40cc829c8537 0x121c25284a30382) (w 0xaee06082990176 0x664198c2f50c19 0xf4c24643cd853a 0xb5c2918195040a)) (q (w 0xb64149853b0ab2 0xf340e084a7008e 0xa6405d8257090e 0x1caa102c2bb0182) (w 0xaec102829b0606 0x128a060c4870182 0x222c17884890a06 0x2ec14e83cd0332))))) (q (q (q (q (w 0x140c2524205890e 0x5dc0bd86df1366 0x22f20bbc487040a 0x13ac26c42058666) (w 0x9e424580090566 0xbbc017888b061a 0x140c306402f890e 0x1234244819905ea)) (q (w 0xa840f88539005e 0x129c25186c5037a 0x8140bb80bb04ae 0x1362017c4870182) (w 0x148c0de84ed0a86 0x2429c83c903e2 0x122c47a830d04f2 0xa841788199091a))) (q (q (w 0x8140bb80bb04ae 0xbc1968329090e 0x1bec47940bb8182 0xca405d800702ea) (w 0x3041028177005e 0x5ec36f402f890e 0x664186848e8177 0x130c1b084f48183)) (q (w 0x5ee0ca891082ef 0x81616a86690fed 0x1d2214cc90f0911 0x224c3a4429b91b2) (w 0xa6447b8904853b 0x130a150c487121e 0x1b02159c53b03da 0xd6c23b42bb8196)))) (q (q (q (w 0x3ec03242d786ae 0x9d412d82f480cb 0xa1216cc27b0332 0x11b2177c283129e) (w 0x574480416182c2 0xc36070842c85e3 0x22c209bc2c9026d 0xb2c10242c98792)) (q (w 0xb2e2588828840b 0x18fa194c4ad092d 0x12c445041018202 0xba6174864e8793) (w 0x126a1e9c4ad1091 0x12cc265442d8962 0x97c4c1833088db 0x125e004833088ef))) (q (q (w 0x126e25c886f0c09 0x121c4a2818f12e1 0x132e16a828a8973 0x9ea268c2ad0f61) (w 0xe0c23044e981b6 0x1e5c46d891f07d2 0x1aaa1c1c0ef0f36 0x201424644eb82a2)) (q (w 0x97441181f08a2f 0x1844090452f8a3e 0x150e23c87b48a6f 0xa1a2acc4dd0501) (w 0xd921dcc8470772 0x161e1de85c30f46 0x1efa2e1c335043d 0x125414b4609878a))))))) (q (q (q (q (q (q (w 0x6e440389aa892b 0x18fe41a87628c1b 0x1cec3f4874b0a86 0x201c46b835c8c9f) (w 0x18cc3e787250726 0x147c12e85ad0a4a 0x1e0a1aec1b90abe 0x12cc41b45ad8a86)) (q (w 0xcd402387e48c67 0x14ec1c980a10442 0xd5c00287028143 0xe4e243821f1156) (w 0x157c1c9815d0141 0x3bc22c83588d7f 0x16b62d6863e86b3 0x122216bc2d70295))) (q (q (w 0xe92180c3011292 0xc2bd85831236 0xfe401386d88007 0x14943c143f981be) (w 0x18fc20c87828c7f 0x4bc235871c8c7f 0x16b43a5412f8812 0xd5231fc63f0d83)) (q (w 0x1d7422b84530886 0x144c3e4859488a7 0x2432216c42d0a22 0xc922abc55707e6) (w 0xa448b43258316 0x8ec0fe8345010e 0x62c19281d70e3e 0x6e448680470062)))) (q (q (q (w 0x8ee1e3816c8063 0x71a192c4c90f1d 0x1641a141c7807e 0x13fc0fa81e8868b) (w 0xe5431a41e989f2 0x1656428866883eb 0x18d612d80d504e9 0x1a9a362c6690d4d)) (q (w 0x36444742b7856e 0x86c465860a8dbf 0x81443f421b84ae 0x1b9c10d857f0dbe) (w 0x19a4460421b8e22 0x3a2bfc2d10f6e 0x230a334c2c9112e 0x23241a146e7890e))) (q (q (w 0x23e41d385f70c8e 0x15b426d87c70efe 0x1e0c2a1876311a2 0x18c46a876d0c66) (w 0x18fc34f86f50e76 0x1e0c3f4821b0f06 0x86c13787568437 0xf5413d421b8f06)) (q (w 0xc4405434390e2 0xc60dc828b101a 0xcea145c02f0d4d 0x954120433b8206) (w 0x9562b687368483 0x22e21eac5250842 0x3d4198454380da 0x20f2319c54301eb))))) (q (q (q (q (w 0x1d7c3a386eb9126 0x95420d84150ada 0x149c3d742558a4a 0x1c6e2af87808e03) (w 0xd2a38ec2550ef9 0xbc407a4327864e 0x5ce13d818d02e6 0xd320c6c8e30fd5)) (q (w 0xcc2024c049007e 0x1a1a085c1130216 0xf41484113855a 0x64c27442f1807e) (w 0x13a621f88148327 0x1a1e2b6855f09e9 0x2414245830909b1 0x242a38fc19b090e))) (q (q (w 0x1364188848b0332 0x6fc19a83570bde 0x70c25284a303ce 0x11c0a541bf890e) (w 0x159c35487108623 0x149438484110e0e 0x25141a484b88d53 0x232432c4349890e)) (q (w 0x2f426d83a70966 0x20843884707890e 0x1b02392c6a90ace 0x14bc306472b8292) (w 0x121c44c85050ffa 0x70417588ce8a0b 0x7fe0ff868e85d7 0x1a7a297c4870059)))) (q (q (q (w 0x4340bc460d8e56 0x13bc1508012821b 0x121c3f981770a6a 0xbc38f81eb03ce) (w 0xa8626c890a82f3 0x2434086855711ad 0x43624381b90a4a 0x1c1a277c5050a49)) (q (w 0x19dc33c87f10c9a 0x20040bc835e8a0b 0x1a1c29d8357119e 0x157c2b380bb090e) (w 0x2154175833482f3 0x5e40de84f30442 0x5e629284030fd2 0x55229ac43f0e7d))) (q (q (w 0x1d34376867f08b2 0x9540548535087e 0xcd43608339068e 0x3941bb820711ae) (w 0x242c150885505d6 0x13cc1108223135e 0x14940f38219037a 0x5e4017855f0ace)) (q (w 0x1f8a054c487017a 0xd7c12f8523017e 0x149423c8425060e 0x199a05fc487022e) (w 0x7ac0bb80bf0512 0x129c46782a10bde 0x1a1c29d8357072e 0x2f401781790152)))))) (q (q (q (q (q (w 0x159c2b680bb090e 0xc2054c7250abe 0x183205fc0bb06ba 0x142e14155887e) (w 0x17bc101819b06ae 0x1624388c7120a 0x2a40ff856702a9 0x2f42b680bf02f2)) (q (w 0x1d02054c725090e 0x15bc3da80bd928e 0x7ac26187f2817f 0xcd4150833106c2) (w 0x128c184830f0382 0x1fa40bc8005094a 0x15b40178487017e 0x2f2002c55f0ace))) (q (q (w 0x15bc3da800504de 0x11da002c0a90e4a 0x2ec0868031042e 0x1c94002865709de) (w 0x11cc1fe4005890e 0x10ec1c1402f865a 0x210c2cb817f0892 0x16b41de871306ca)) (q (w 0xc606780ef1126 0x251438b80290a0d 0x9e2014c4870972 0xd0a054c25b01b2) (w 0x122c48283091212 0x4360c780bf890e 0x4aa0aac55f0f99 0x1b5c1a440f581ea)))) (q (q (q (w 0xc6c1f64177890e 0x5bc33e417981e6 0x122c26d817d0a9e 0x149c262848711a2) (w 0x5be22c8005049a 0x614046822b03ed 0x11ec2d5858302ae 0x5e43d383551152)) (q (w 0x110c3cb83850c5a 0x198c335866d088e 0x10dc0b787010a82 0x116434b80050e26) (w 0x13f2046c3a70a4e 0x2320abc2e5044a 0xd0a046c7cd0226 0x15144844113831e))) (q (q (w 0x44c184848b0a06 0x121c4688945031e 0x1a3c29284110d26 0x1a442af808c8227) (w 0x1a4c3f4868d04de 0x1ffc34785250822 0x44c353892d0d3e 0x236347826f0d22)) (q (w 0x1de2089c4750211 0x15b40bb416f8bba 0x2320bbc5670a4a 0x2104046c1ff0292) (w 0x107c2b6875e82f3 0x15bc34941858ffe 0x87c050817083cf 0x17f4381815d06ae))))) (q (q (q (q (w 0x79c20f84870dae 0xf3c2b3818509ee 0x5c62af8179011a 0x7740bcc15f0295) (w 0xfcc1f884a10446 0x87c34383f71232 0x1b5c2af870306ae 0xf3c243832311a2)) (q (w 0x159c046856f0d26 0x15b40b885250816 0x1a4a046c1710b12 0x5c6292840d080e) (w 0x121c2b686bf037d 0x234002827d0842 0x1a4c0b883cf0a7a 0x1d020b8c56f0a4a))) (q (q (w 0x5c42b786930292 0x616449874082e3 0xa1a0b8c1710f69 0x6fe38982830482) (w 0x1a9a0eec53f0c1d 0x10644d8418d831a 0x159c36041e78a4a 0x79e0f381f7879e)) (q (w 0x15b424386bf11a1 0x14f423c800504fa 0x10642c4808d0842 0x23629281e702e2) (w 0x159c34f81710ff6 0x11cc1fa408d811a 0x1be44824171865a 0x22ec36680f483cf)))) (q (q (q (w 0x14bc08940f582b6 0x2600483668227 0x2b405381fb0129 0x4c0078496812b) (w 0x130c0f681c28027 0x96c1ad88dd0566 0xe4c24383310e06 0x19c2053c00504fa)) (q (w 0x229430380ad89c6 0x70e24381e682b7 0x79e116814f1075 0x15b42b3817d017d) (w 0x12920fdc5250d4e 0x11b2050c4a70142 0xafc28980c91282 0xa14364845d0d46))) (q (q (w 0x219c2cf8653050e 0x16fc2e0879b0f2e 0x2840ce81cd0b6e 0xe7c07783e10e26) (w 0x57c24384b300c6 0x12cc0fd81e70d06 0x15b43af875b00c6 0x1054397808d01de)) (q (w 0x142af87cd0d62 0x43437841e78a4a 0x1a9c2b6852503ce 0x43429241e78ace) (w 0x1d02086c6a70ada 0x6160f38185124a 0x70c245890904f5 0xccc053819911ea)))))))) (q (q (q (q (q (q (q (w 0x157c053c39307de 0x102c24380290ace 0x9f40c2874f0806 0x1a9c2b68525000a) (w 0x29c21240298ade 0x23408b800504fa 0x15b401484790a4a 0x1a9c2b3855f090e)) (q (w 0x170444d80a0814f 0x13e4340865302be 0x116c22a89130b76 0x154411788af0582) (w 0x5f428283a70966 0x86c05f87530a4e 0x136c3e680a70806 0x121c468855f0ace))) (q (q (w 0x1438981c900c6 0xa423c8525011a 0x2fe353856d0672 0x14943778403014d) (w 0x1a9a053c0bf0672 0x29c2b3810d02ee 0x10942b3810c814f 0x23408b80a707c2)) (q (w 0xce401484790a4a 0x18c38386b6817f 0x17dc32384470d4a 0x159c3e6821b11f2) (w 0x1094353856d0abe 0x149408b80a707c2 0x2fc19c802908f2 0x6b2053c005011a)))) (q (q (q (w 0x3c00440bf81d6 0x3ae05386aa8013 0x111c075841509d1 0x244a014c0290a4a) (w 0x13c43e640eb89c6 0x1414a822f03e2 0xa40fb410d89b6 0x61620a873a82ef)) (q (w 0x14940bb85670e96 0x1b02014c029014e 0xecc00940a7830a 0x185c2f682848027) (w 0x239c33e86770bca 0x23440aa84db08b2 0x106c014824d0e82 0x159c29280a7082a))) (q (q (w 0x1404680ef0672 0x105429a417792f6 0x29c205841b0e9e 0x5dc19c85670a4a) (w 0x111c220874a82ef 0x15bc3a041858ace 0x159c0c287b30896 0x10f427188a8830b)) (q (w 0x1b4408941ad898e 0x42423782988227 0x1504243852f098a 0x1b442c6866f055a) (w 0x44c3e681710a4e 0x9342b387b309a2 0x1d3c0468029000a 0x1d3a084c1850ade))))) (q (q (q (q (w 0x61408484110806 0x159c22387568213 0x4260c2826f0212 0x1ab421f85670d75) (w 0x1ac2089c10904de 0x42408981718ade 0x44c08486ae8227 0x15042ea88de8213)) (q (w 0x6162b7875a8227 0x215c23d85dd0ef5 0xb0415f86630c4e 0x149c47c84591036) (w 0x15bc397843702aa 0x5dc01487130e66 0x70e002808d0212 0x55447c84590fa5))) (q (q (w 0x79e084808d000a 0x1bc20fbc1c3074e 0xaac0f241fb8ade 0x10bc3d688df021a) (w 0x14a408f85990b2e 0x21b417781d90b62 0x84437484a5006a 0x124c48f8285033a)) (q (w 0x5dc014824d0e26 0x23408480ef07c2 0x5c2086c487000a 0x4342ef842f09a2) (w 0x13dc05d8005049a 0xa40fb81fb011a 0x2ca086c1f7030a 0x5ac17483c10266)))) (q (q (q (w 0x26b42d188430306 0x1e5c38985c70b92 0x3bc3cd8285033e 0x12d40c240b3849a) (w 0x114c1df844e8267 0x16042c186210586 0x60c26380c70af6 0x1d143ca8773105e)) (q (w 0x1b1c09980b3054e 0x193431884d10562 0x168421786650f36 0x48c2cc85970b3a) (w 0x70c08680630966 0x3bc12687130926 0x13dc002808d0212 0xbe4268410d8052))) (q (q (w 0x1ad43ad41338196 0x1fe20b5c08d0ade 0x177421b87d50c2e 0x198c22182bf0cee) (w 0x23e440d82c111ce 0x136c0aa87130a4e 0x14014816b11a2 0x5ae046810d0212)) (q (w 0x177c21784d10d61 0x15bc050819d050a 0xf840bb8029049a 0x14046810901de) (w 0x5ac0aa8549090e 0x16086814d09ee 0xa606582ad0225 0x2860bb84eb0119)))))) (q (q (q (q (q (w 0x284084c56f0e5d 0x160028177021a 0xe9c046883903cd 0x5dc002873b0f66) (w 0x159c41b40058ace 0x1435b408d800a 0x2362b6808d088e 0x93426882b10165)) (q (w 0x237c4d685c68143 0x2ce12687130562 0x142b6856f0ebd 0x112c2d64005811a) (w 0x159c37a408d9126 0x1bc422386a4821b 0x23aa086c10d0ade 0x43437940ff81fe))) (q (q (w 0x7e189801e821b 0x1a9a089c78d0d4d 0x12f4353415584b6 0x5c60c486a682d7) (w 0x1a9a0bbc2730d4d 0x9d4353418584ee 0x70e15786a68313 0x1a9a0ecc2b50d4d)) (q (w 0x9e435340df81be 0x7de13d86a683cf 0x1a9a071c26301c5 0x36435340d581aa) (w 0x36e06d86a681b3 0x1a9a070c0e10d4d 0x96435341fb84ae 0x63e0c786a683ff)))) (q (q (q (w 0x1a9a0cac1950d4d 0x98c0cd41998332 0x85e13886a68337 0x1a9a10cc2cf0d4d) (w 0x21cc353421b90e2 0x34e06986a68443 0x1a9a115c7210d4d 0x21fc3534241860a)) (q (w 0x95e45986a684ab 0x1a9a12cc4850d4d 0x1b3c353425b8a62 0x9c632286a684bf) (w 0x1a9a139c6230d4d 0x1574353427591fe 0x9e64a186a684ef 0x1a9a13dc97f0d4d))) (q (q (w 0x98c11942899026 0xa8618686a68467 0x266a157c2631259 0x22b435342b184c6) (w 0xad63eb86a68567 0x1a9a102c2050d4d 0xf3435340c18182 0x5ee0bd86a68587)) (q (w 0x1a9a005c2630015 0x232c353426385b2 0xb664d386a6859f 0x1a9a175c6d90d4d) (w 0x5cc35342ef87f2 0xc162ca86a682e7 0x1a9a183c57f0d4d 0x2a4353430d8686))))) (q (q (q (q (w 0x64e0c986a68153 0x1a9a191c6df0d4d 0x1b9c353432d8c6a 0x3d607a86a68687) (w 0x1d0a1a4c8110d4d 0x9b21aec749000a 0x17c15d435f82fe 0xa144c886988577)) (q (w 0xafc2ba4361849a 0xe0e066864086cf 0x5fc40782bf06c1 0x224c1ae43618306) (w 0x4e1d680128727 0xeb61ff83c31349 0x121c1a5832b0585 0x14743f043b38566))) (q (q (w 0xd4c02082730586 0x21d21a5c2b30696 0x38401983db040e 0xce15985cb0332) (w 0x1e121dec2210919 0x223439c43bf85a6 0xf6e0b38256879b 0x1e921f7c0dd0b1d)) (q (w 0x1e441f643f1818a 0xfce3d687970d12 0x150c31982590255 0x16b212cc15d04ae) (w 0x107c3aa43f59126 0xa0431b87ee87f3 0x14943aa44038bc2 0x101c21f88b4880f)))) (q (q (q (w 0x1d541fc874f022e 0x24821fcc7550fb2 0x184a201c1a70806 0x14643f38827082e) (w 0x102e11384e0880f 0xd441bb838b0011 0x147420b83030912 0x14643f38827078a)) (q (w 0x38a004c4c1080e 0xf7c28e83c7005a 0xd46004830307ae 0x3e00783af064d) (w 0xacc3f382f307ad 0x24da193c30306a2 0x902007c00f076a 0xc9a120c27b0a3a))) (q (q (w 0xd441208303001e 0x90622c88a6801f 0xc0c00783c507ad 0x1cd424a8038801f) (w 0x1e5c22c80ef1252 0x1bc13b40398f5a 0xd4606c8184864f 0x1d841c5c4470d71)) (q (w 0x3c2078415075f 0xf162b48782876b 0x3e0078415076a 0x1c3c112831306dd) (w 0x1bcc2658321069a 0x12404b80690ed6 0x172c1d9832702f6 0x2418187e701c6))))))) (q (q (q (q (q (q (w 0x4c3ba87230efa 0x1e1420087550c12 0xb4007840f0ac6 0x148428e83c708ca) (w 0xc0c1eb83df0902 0x1824009840f029a 0x25dc3c1800f0ec2 0x1a7435c814f0d0a)) (q (w 0x1eb414b402d8012 0x261401640698f2e 0x51a016c0090d3a 0xd362288459077e) (w 0x9b41b7c22712a9 0x160c2e68183112a 0xe944cf83a10872 0x2140af834d114e))) (q (q (w 0x1dd439181c9095e 0x11142cb8797085e 0x8cc3b585a10c62 0x4942cc84470f06) (w 0x21634e80cb009a 0x2041d582410f89 0xac405880b7010a 0x1e0c012800b01c6)) (q (w 0x32c026802d088e 0x1a74007877d0d72 0x8ec19840818012 0x3c086806f00f6) (w 0x115c266850080df 0xeac47e822d0872 0x21432f8684810b 0x1bc49e84af0476)))) (q (q (q (w 0x193421787230102 0x168431884450b3a 0x111c3c182330ed6 0x13401681250b32) (w 0x3c3be86b90196 0x28a037c0090d3a 0x1a141d5822d0282 0x164411d833100ea)) (q (w 0xc01a804f0b3a 0x1dd439183cf088a 0x3c3be804d005a 0x32406280c300de) (w 0x13e004869d0d72 0x1e0c3b589150f09 0x1c3c069828b0432 0x1eb409180e501de))) (q (q (w 0x13c31886270b42 0xb4007877d0186 0x1bc004869d009a 0x1d62238782809f) (w 0x8a41c3408181a6 0x73c1aa820d04a6 0x69c18f879d050a 0xaca042c0ef095e)) (q (w 0x21b42e588ab068e 0x2143b5848704f6 0x1c8c181870f0872 0x1e6c0e4806f0eea) (w 0x13c09284450b2e 0x1ae4004869d009a 0x13e007877d005a 0xbc42e580d90101))))) (q (q (q (q (w 0x13c10281fb059e 0x13e03786b90fce 0x63c2e580d90779 0x13c086832700f6) (w 0x13e18187e700de 0x13c037c4010ea9 0x69c448811c809f 0x814148407b81de)) (q (w 0x94071834a8103 0x103c00483030fce 0x1d8400786090026 0x103c18183df009e) (w 0xf5a042c04f0ec2 0x103c1818085078e 0x160a027c04f0ec2 0x42c08940858d86))) (q (q (w 0x267c32d85ce8147 0x18641f885970c4e 0x1dd4391845910f2 0x15ac01940c9895e) (w 0x103c30480130092 0x6743c280c90ec2 0x1bcc18180810c96 0xa2c1a4876b0d72)) (q (w 0x7ec16780a30eaa 0xb40278277040a 0x3c3be80090d3a 0x7ec16789570fce) (w 0x111406280028067 0x165c313879f0cb6 0x8a402b807a8007 0x17ac0f285790c06)))) (q (q (q (w 0x94c10982c50bce 0xa1c14286c90a22 0x12bc001879b0fb6 0x12bc0d58359034e) (w 0xf1c06c816c8093 0x1ae447c800280f7 0xc042f7855b0f0a 0x1ec2e580350656)) (q (w 0xc0c1e7848704f6 0xb43ba869d0e46 0x1bcc00480330e1e 0x1df402787e704ee) (w 0x12435c4003801e 0xf3c07780030ed6 0x1a74391800f0efa 0xcc387802d0eea))) (q (q (w 0x1f9c13b86f30012 0xd2a001c06f009e 0x1d8420786090026 0x3c18187e70006) (w 0x182400983528007 0x3c1818761081e 0xe2c3c14013809e 0xa32024c0130067)) (q (w 0xe1c1d2407b92ae 0xaa415282270c62 0x196c4c388950b42 0x1bcc25780570306) (w 0x1a7406687750e46 0x142c42987c4818b 0xe6c1a7831307ce 0x1e5c3d6863108f6)))))) (q (q (q (q (q (w 0x13c01685970b42 0x1dac007877d0026 0x1a7402480030466 0xb3441f404f8012) (w 0x1f1a064c2a30486 0xe942d2813510a6 0x1eb42c5862d0286 0x32413685d10bb2)) (q (w 0x7400c80550d0a 0x13c25b81250e1e 0x429e87750e46 0x1dac35c80c5019a) (w 0x4c34e80490466 0x3c3be802d0006 0x12400984710012 0x116414b400180de))) (q (q (w 0xe9200cc7ad0f2e 0x156c3c28459131a 0xb43ba87230196 0x1a7400080490006) (w 0x4c20087550012 0x189c2cb800f0efa 0x1114303401d8d72 0x14ac429850b0f16)) (q (w 0x156c3c2845909ba 0x1c8c07680e90af6 0x1374034402d8eea 0x1ae401687c508b2) (w 0x3c3be80130002 0x12400182330ed6 0x10043aa80090d3a 0x600e87ad0f2e)))) (q (q (q (w 0x4e38a820b0fdd 0x7fc0ca82370a29 0xb61c78966803b 0x43403980670b95) (w 0x15613c810c809f 0xb3a037c4e90721 0x31618582750a42 0x32603188170791)) (q (w 0x111402c80e70795 0x167c3168125023e 0x42e0c7810c81a7 0x40c09680411199) (w 0x432020c40501be 0x36c07f411d83be 0x36c0cc81f6825b 0x4b42068760826b))) (q (q (w 0x102407f412d87f2 0x3fe1fc80db025a 0x10240b3825f1099 0x50615b8188825b) (w 0x103419682e304bd 0x3fc09680150ec2 0x814051401587f2 0x3fe28f81888147)) (q (w 0x4b61fc85890ec1 0x40c0968167025d 0x61200ac3f9002a 0x814089412d82aa) (w 0x4be0ec81928227 0x37c20280410319 0x50e03583308083 0x1043a4896d0029))))) (q (q (q (q (w 0x10fc3a4404187f2 0xadc1c5863e82db 0x172a00ac0150082 0x52020c0f90206) (w 0x1f1a00ac3f90b12 0x40b641038a92 0x61615b803282db 0x19403f82b50b95)) (q (w 0x1bac3e8407f8c36 0x91c28a812f00fe 0x541f0815d08f2 0x194131412f8dc6) (w 0x1df42b988930fa2 0x6140ae8479025e 0x7c410a84aa80cb 0x65426d83130a2a))) (q (q (w 0x241c2c287f50ed6 0x54c259822d00c2 0x7fc1d5810d0f7a 0x1df412d816b0d72) (w 0x15a4449829d0282 0x3fc0fb815d0dc6 0x1a1400a878508b2 0x74144406180ca)) (q (w 0x18423c81f70dc6 0x4ac0368422803b 0x186c2e5801d0252 0x541f0815d0ec2) (w 0x18607d897c803b 0x5c40b982450a29 0x5d400a83e104b6 0xcb400e406583ee)))) (q (q (q (w 0x4ec0a5401d826a 0x98c01d832d0f82 0x186c03f81290492 0xb94032801507c2) (w 0x742b0877d05a6 0x158c2af813502ba 0x27c4cb88be80cb 0xc1c19881f101f6)) (q (w 0x5540ba8135032a 0x5740fb818903fe 0x108412b833080db 0xb5c381406180c2) (w 0x3ec094803b060e 0x1840a481350662 0x554036801d0ace 0x541f0815d0312))) (q (q (w 0x1940fb817501fe 0x1942b6801c8077 0x7601d85710076 0x10741ed856d0c35) (w 0x59c1ed812b0c66 0x22fc044403b883a 0x59c369841305de 0x196225874880c3)) (q (w 0x18fc030806d8d72 0xec20f801d056e 0x52c09383048077 0x3d404d847f08fa) (w 0x2ec36282df02ce 0xee01d801d0ae2 0x104c13882ef0285 0x20c3a440618da6)))))))))) (q (q (q (q (q (w 0x542b8856f00c2 0x6143b0403b8076 0x1fe0a484e880c3 0x22fc09882ef0111) (w 0xf3c20c825901ea 0x20e2b6801d05c6 0x18415b807f0c7d 0x20a030c01d0076)) (q (w 0x18fc225874104b6 0x7403086b1056e 0xec03087610076 0xee2b8877c803b) (w 0xa7431f89630fa1 0x107c030c01d01be 0x20e0ae854280ff 0x36c06a82f50842))) (q (q (w 0x1fc4b24089803a 0x7404487d10112 0x27c14e863e813f 0x226044801d01be) (w 0x1fc19c83d512c9 0xf543e8808907ea 0x22619c801d0112 0x169a04fc7d10039)) (q (w 0x22439689070ada 0x27c00a807f0e82 0x27c3a6801d01be 0xfd200ac01d01be) (w 0x5600a807f12e6 0x1d0a035c06b0219 0x37c1c9863f087e 0x5403f8759003a)))) (q (q (q (w 0x127a00ac061000a 0x1eec292401d8a12 0x107c3a0874d120e 0x14241ae858907f2) (w 0x41200ec149003a 0x76c08640618202 0x172c2b6833080ff 0x27e00289028113)) (q (w 0x4da06ac1170465 0x11cc19740db84c2 0x3d61ab86fc81bf 0x102a07dc1fb0995) (w 0x2ec16140ff895e 0x40625888608177 0x3aa009c20f0025 0x8e408640eb89ca))) (q (q (w 0x49e0b8810c820b 0x432097c2310219 0x91408641358486 0x1f603e810c826f) (w 0x43203bc0770219 0x19c086407380e6 0x4ee0d8810c80cf 0x4320a0c1b30219)) (q (w 0x6ec0864143836a 0x5c60dc810c82d7 0x4320b9c18b0219 0x74c08641758322) (w 0x6260db810c830b 0x4320c5c1d70219 0x7240e2410d83aa 0x63e0e4819a831b))))) (q (q (q (w 0x1232045c1c90115 0x80c0c741918216 0x129a0c9c489091a 0x742e5419582e2) (w 0x1400e86948337 0x133c18484908357 0x104c4ba869c8363 0xc24243848d0216)) (q (w 0xd6c07a877d0966 0x6ce208840f0e72 0x1344cc8135015d 0x167c08f8121029a) (w 0x93407782690bb2 0xcd40238114836b 0x6d2023c19505aa 0xd5c023870f0366))) (q (w 0x1a7437087550df6 0x135c10383750826 0x12cc246810b02fa 0x1ce41ad80f50efa) (w 0x121c24484d3081e 0x8ac4110612 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644743369),(1,136353737678900),(2,2040039),(4,14295834777),(5,83572884037685),(7,16174981321),(9,115465624213968196416708655),(10,1253428),(12,15237582622516415488022),(13,1261025489527685125),(14,2039961),(15,812186596104870807179482464329),(20,37783433354930146722947097),(22,127008761323727),(23,1040449725517127830),(24,2150173128771892709854917366718489),(25,16913465441),(27,6653437518339196800118881595760708),(28,1022576859423557065249462099972),(29,16644841584),(32,1117010915356762244),(33,963883583378350223),(35,4685796232026425168577640965357608),(36,138555109843145),(37,7305658333200229924999),(39,1116972981668618280),(40,14647043593583743614985),(41,99135754523020228232028167),(42,103366374359080),(46,89464680084040120937947153),(48,569517707998593444808213397657),(50,136353669947421),(51,79723788034088),(52,15237582622516214161430),(53,84121834545192),(54,16644735101),(55,16913170529),(57,79723788017704),(58,138555108892701),(59,84121834528808),(61,1117017514909819012),(62,84122371432488),(63,91270472073256),(64,824250002146770996),(65,118760745934983),(66,1012738318761397850972459417604),(68,9798992004),(69,7379382251952721133609),(70,696349),(71,8707822583874506072197),(74,62871669612198455084646532),(78,62568921720526574835605640),(79,16711139430),(80,562197647966791730944219014152751562432537),(81,8855405529916656091188),(82,4868332964281059952614886513688712),(83,1135044009858662472),(84,959370085729984564),(86,314470925711982435748956061728),(89,422001312795365075836505977658005979996185),(93,8855455086004157857844),(94,123159530414176),(95,727939572737552810368399777815),(96,1062973770631782452),(98,117111746764852),(100,255037713018322819097787834388),(105,583945645280939089262663028902021004730388),(106,1139537705156648985),(108,117107988783156),(109,16980074643),(111,118761685901447),(112,117107988668468),(113,684629066775560245),(115,14647012062339038109700),(117,314474553079813667132507963450),(122,1085494518420775117),(125,824253300950188084),(127,13577312601638340780073),(128,124825391327875845084078121),(129,2089084),(130,11879686184),(132,136902620217416),(133,11073388584),(134,792724804889280552),(137,100616186806324),(138,8523409191281278689385),(140,314474552969101674194794111049),(142,96768030212136),(147,95118829191208),(150,90169886793780),(151,11879702568),(153,37780887443024900887068680),(154,11879456808),(155,16174686248),(157,100617059360808),(160,96218475716648),(161,127005338427432),(164,16711852185),(170,12013690932),(171,911181299827167986996514488400),(173,539028372989374369486206884551102074175520),(176,1013423728363749521),(177,16644317280),(181,127004801294376),(182,136352931749985),(183,4237311749177297981555786200275051154778791982),(184,127005875298344),(185,11611185192),(186,11074052136),(187,103366039732276),(188,999903580948406414),(189,1017926228882333748),(194,91820295004200),(195,119311306506264),(196,100616522227752),(197,96768164659240),(198,1035923583015108649),(199,774709854475821097),(200,124257967702056),(201,1017921276784058409),(203,1062973770028130437),(204,11074052148),(205,84122438516868),(210,2150098843603716459575852614696964),(213,16710942744),(214,172884213875458019598408126402207282462749),(215,6004321182859828938078344638955526),(216,132505447014564),(218,337594671970289933805863058001368866562068),(223,767554863178799545422083964932),(225,12685107252),(227,1035927981531652233),(231,257506036793998641153001570312),(238,37783101155917980355600401),(240,138003005079700),(241,123709488275604),(243,846774597487591476),(244,61146779990770191806619566153929130000),(247,84931097580054907558871062),(248,102266259734690),(250,126457260597391),(251,103365100077108),(252,105016045478050),(253,12282388532),(255,12550823988),(258,105015642701876),(259,138554573168781),(267,103914923008052),(268,140200014692404),(269,124807187562548),(271,9372026980363782439110),(272,124805576818740),(277,139100503179316),(279,1720444884026351671),(282,102266460979345),(286,1117009815845134485),(287,103365905481791),(298,104465886666804),(309,93095995991375742052483092),(311,16711868629),(313,7859209280796557885492),(319,520000640667206122528221163232086347407368),(320,314473646274736963220564008998),(325,15503646772),(332,1062973771504853198),(333,16913465556),(334,16980574420),(336,14295277620),(343,1139537709519003701),(344,684630166488514613),(346,117110606028852),(347,16980090932),(349,10330505473189151449105),(355,100617260728470),(356,1013430327178879111),(357,99135717629532080812924953),(359,117109934825524),(362,105015642783906),(364,100616455241780),(365,314470925933311835585707712529),(366,140200014921878),(371,262470492295739760873408970758),(372,119998505593084561550655492),(373,116009483796532),(374,26643054691),(376,104465886683271),(377,950348591616016516),(380,1391626030229389320),(383,1459212463857246212),(390,977398229745565748),(392,8191250689517230866567),(400,8301971678658546483336),(401,9298118361792853803060),(402,111225787599515054718165033),(404,108203546837467422681391177),(408,131951194325124),(410,963883583378350214),(411,1035941177416278150),(413,8523368657784918974599),(417,132506654711860),(418,99135754491495030840303621),(420,11946795060),(424,959364588171845684),(426,15053020595190753755202),(428,314470925933356879279032705049),(431,11363464594522804396052),(432,51510160965148391471071185977613787161),(433,16711843937),(434,84627943648308485461057558),(435,421971238626495625348940635779010127872006),(439,1000289707807975867736719171613),(442,15168315597),(444,8302034751047588905101),(448,38387564205347329960124464),(449,11363433067675876794373),(450,15237582624165011775561),(452,4685981958111276752969),(453,16644022369),(454,1139534964834541732),(462,8032705744873831707113114852130845),(463,38387564205347329960124424),(470,1013429777355940046),(471,16644833405),(472,1117016417277452433),(476,2292093043198753985496359578574870),(478,107763146588212),(482,16644972668),(484,89464311009554755215458329),(486,84633957858827069777190932),(488,12138340443856163864596),(489,314470925933311839435676106760),(498,37728467801991923714147593660138508100020136460292),(503,118761551241349),(504,3468379716619109343251),(505,124830113842981351662739478),(506,1015893),(507,1144046262788145329),(512,14430150857),(513,314470019275912664308439752745),(534,257522661221276443965124845590),(535,3416373),(537,9150274191577006022788),(538,1139532766213980314),(560,17614218290707897049534109230584750124),(562,136354543165644),(564,1148541614467752086),(566,539068416266718458408634578121970246172713),(588,8191322758105713942663),(589,69294386217543248529812264674453372978),(605,1720444882952609847),(607,38388006882169101574660118),(609,1144052860663316666),(616,11363757328498918924313),(620,1135039063399170220),(623,13208377720165357969481),(630,1085494518957334694),(634,1144046262788145326),(646,279803768797938268057018507284),(647,31435871731111196889497625),(651,117111143039124),(665,123315045764145495258267714),(667,1481698022776799240),(668,1017933926738911410),(677,257509664014224383754369138696),(681,122609976647877),(682,7748727289405614060789395989651518),(684,314473646385417427662821318694),(690,1540353673946349590),(699,262470492258846274375257702404),(701,1787965337157812228),(702,911223011752229737491532685329),(705,1842008532686258180),(707,255041945365640239257001074710),(710,3547445),(713,262472305868963647901279993884),(717,136349105791001),(720,3547417),(727,999917328870719671),(729,3252519),(732,2531625),(734,3481897),(736,3547433),(738,14794766178158820032578),(739,1783483730447679532),(740,1819512527466643500),(741,136349240836228),(742,14942340130748496445506),(745,3481929),(749,51177427936563469212387987541813526534),(750,14020088513050473570349),(754,3547447),(756,945897415875457571913424764975),(759,1135039062660972740),(760,3252549),(762,3252551),(765,12138466567739165966416),(767,2292184663154700393794776561139737),(769,14942159953224739758086),(770,1878068121400131634),(771,14610298737421724516418),(773,1135007721545826428),(776,2695449),(781,136349710737540),(783,4503229787095005882048728666259588),(786,136354073264332),(791,1116993323170717828),(795,3481959),(797,3449191),(798,99136086532888357612363801),(801,1396163717401862163),(804,3121521),(806,3481969),(807,138555176222792),(810,846771298818588721),(812,99136086640987943144554504),(814,139100905914530),(816,136351925542928),(818,3416445),(819,14429905074),(820,8302007728900404772999),(824,38387453493361538668937248),(825,136354408882380),(836,15237433991081509568534),(837,257515709381282286892631638024),(849,84628017435285879810891796),(852,136901412257846),(866,103915527094324),(869,136353871487108),(874,1477237857550147654),(877,1117010917370028164),(878,631419243840446821342454792354),(880,123709488275652),(882,61147003104704681136571173945312116802),(885,794709),(891,26296424243129542303227924),(895,8302007728900203405472),(898,3023159),(905,67),(909,136905304817776),(910,16107044936),(915,2576128491667288936085707345477676),(916,127005875339414),(922,103367843486942513972305945),(926,628933990896997336276363714585),(936,99135754491495030840434713),(947,15089828501747556081668),(953,1711436585125765173),(955,10330568516986596392967),(964,12618144960200965808201),(969,28412966809682178847457288),(971,3383639),(972,2109586025132282222282367259844616),(973,3383607),(975,84628386433217747979804692),(976,14093884498193834369086),(979,1540282755446136851),(980,1540282755446104086),(981,1396149973036736534),(982,3383679),(985,138555176222816),(987,12819202210),(988,118757524684936),(990,119307279958088),(993,29319919505397767626555414),(994,16980574334),(995,1032316),(997,13614165527149926465544),(1002,262470492037476332793191841836),(1004,136903559970902),(1005,3383655),(1006,7969961814377993674887),(1007,115465033918152339079282710),(1009,12282380438),(1010,628941247698974383220416757902),(1012,16711852233),(1014,15839543333),(1016,3449161),(1017,1126024165952250003),(1025,1387141674270367780),(1026,124808865546388),(1028,117656133574742),(1031,1396149973036736550),(1036,257506036793989630105254789128),(1039,15975348768584749072392),(1040,100063947530294),(1042,68625107374388231244060619943562633286),(1045,279796513545776008663348224020),(1046,279807698323500492044639010848),(1048,139104999669933),(1049,139103388934308),(1053,257506036793989633953746829320),(1058,124259109470341),(1059,89464679944432381115809817),(1063,99136086640974748803276808),(1068,8523409190731657134287),(1069,1013430327178879174),(1070,118211795779732),(1071,11400556238304780255240),(1074,972865490711134341),(1076,465523892125557326400555437718122614956036),(1077,1013431976379195542),(1078,127008760733831),(1083,108202919607636519171989542),(1086,999899734335553686),(1088,132506655056079),(1089,812186592599899355134134648836),(1090,12282282137),(1091,1720444885033402430),(1092,99135754491495030974652441),(1098,257506036793989633953746812936),(1101,10921224649951181832200),(1102,9150557956290641444996),(1103,309517049491862665987245850668),(1105,122408425186410819356295234),(1106,119688342092277903713206338),(1107,29319919473846178935898120),(1108,2576128490155799620174094440783916),(1115,7674638256168252833927),(1122,15839584420),(1129,2068969201561778894193766430818310),(1130,3800421132487614603289),(1132,16913465429),(1133,12617964804669589348377),(1135,1387141674270367764),(1136,118761551708293),(1138,8227819876156455968841),(1140,959382179283648536),(1142,1855516035382657044),(1143,240188780329932554224498057238),(1144,1040453574143393927),(1149,111225344864155832655675433),(1155,4685981958111478079561),(1156,1135039063399170237),(1159,119861063303365),(1161,309519165997544756919495245870),(1164,1144046262788145343),(1166,8744770122914773704864),(1168,11437445230550093045801),(1171,1013427024415490181),(1173,11363757328497979400217),(1175,7969952794534355320979),(1176,118761685950597),(1177,89464347903039054343864345),(1178,14647106643980540108804),(1180,14905446623357811671084),(1181,14610330271413866733609),(1182,11363433064927097757716),(1183,108202919607636518030991401),(1187,123153691705429),(1190,136347830951989),(1192,14093884496544566591535),(1193,1387141674135879699),(1194,14905446626656480772125),(1195,136351724003460),(1196,1387141674538803220),(1197,118761685459080),(1198,138555108794397),(1199,1022608294668062850242652594198),(1200,1116984526607818884),(1204,16644841598),(1205,2031701),(1206,16643792981),(1207,21103786620225480697445307646606786604),(1210,136342998818837),(1211,16980574304),(1212,123709488275589),(1218,136345951674393),(1219,18135842811238431282331656),(1220,1117019159009239113),(1221,972878135564640392),(1223,1540300897656692758),(1224,11437553313092724973609),(1225,7674566190327542120583),(1226,35892401450584303412425547350467223588),(1228,1117002668414541833),(1230,1040435979809603719),(1232,1022571721747150195295640870967),(1233,8781690634858846077128),(1234,981903480318476494),(1240,136903425753172),(1242,118761551667348),(1243,21104030014093996422233764457689235500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2583521,get4 s2583521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2583521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1ce408a89890075 0x1c3a08ac411081e 0x177444388a900f6 0x18dc33286790f6e) (w 0x137422f845d0c72 0x1e1429383890652 0x1dd42b585630f06 0x120c3b587230dc6)) (q (w 0x1a144cc884e80f7 0x5d40b9807a832b 0xda41ab82990922 0xc24370875506b6) (w 0x15c43be840f0e72 0x1ce203dc41106fa 0x23940a34195832a 0x1b8c2b187b70f0a))) (q (q (w 0xf7405ac0b7016a 0x135c044877d078e 0xdfc0398067099e 0x5a409a83b7015e) (w 0x1ce418486e10eaa 0x5ba039c411081e 0xb6c1cf87890026 0x1e0c2b187850a4e)) (q (w 0x1dd41b484c509a6 0xa4438740138e46 0x127407280ef033a 0x1dac18c84dd07a6) (w 0x2640338320816f 0x36409780930112 0x8841a482cf0d8a 0x42c247851f0436)))) (q (q (q (w 0x1b8c184837f00f6 0x1e1203dc47f0822 0x1f6c3db8563016e 0x26640ca83a90bee) (w 0x1dac18c86e30d0a 0x81c26b80730e72 0x15c43be807b09a6 0x1b843aa8115081e)) (q (w 0x1dac209869d0612 0x25c0c640738822 0x255c43e814b0102 0x1b8c0fd82cf08fa) (w 0x104c34e88d50e1e 0x10443b5840f0e72 0x2d4044407b82d2 0x201400581690e72))) (q (q (w 0x20637087550326 0x9601380250a2d 0xab427d86490a81 0x1e1435c84dd0a4e) (w 0x940578563044a 0x1e0c0b4807b0102 0x1c3c37182d50ad6 0x1ce4209869d11aa)) (q (w 0x1b843aa876b081e 0x4c07d40258822 0x1f6c3d68847033a 0x17dc2e086650f2e) (w 0x65411686010bf2 0x135c3be80250d0a 0x13142678377040e 0x18c18c86e3022a))))) (q (q (q (q (w 0x1cc46a870f0ad6 0x103c39c84130d3a 0xc2437087550ed6 0x5f402e40138822) (w 0x65430084910b82 0xc6408a803b0d0a 0x1ce4209869d00e6 0x1b843aa876b081e)) (q (w 0x9600984110612 0xb54248818f00f5 0xedc047837f0122 0x23543878013004a) (w 0x1b843aa86e300e6 0x1ce4209869d0612 0x4e208876b081e 0x8fa012c9570521))) (q (q (w 0x92c0ff8283046a 0x5f432a883a804f 0x1e6c371802702ee 0x5a407781230b2e) (w 0x1e141178726804f 0xc4c25586dd09b6 0x6741dd83eb07d2 0x20ec0e683dd0452)) (q (w 0x1b8c3ba817d042e 0x165c3d687970e46 0x3bc091859d0b7a 0x264062808a8077) (w 0x123c10380af0156 0x1b1411a82090076 0x1b8c1b480270386 0x5a42b5848702f6)))) (q (q (q (w 0x19342be8685076e 0x16f41ad80f50efa 0x48c2ce85d3022a 0x4c145870f01de) (w 0x18c18486e10eaa 0x104c34e840f0e72 0x4cc35c40278822 0x1d5401dc24d01de)) (q (w 0x51a02ec69d00c6 0xb34261829f08fa 0x24ec4ba882a80e7 0x65a03dc775052a) (w 0x15ec03d81f109ae 0x7040de8089002e 0x1c8c3718309033a 0x1fcc1ad80f50efa))) (q (q (w 0x134435c407b890e 0x30c0928599085e 0xa4c125852107ba 0x58c166807300f6) (w 0x11e407280ed01d2 0x1ce402e870f00c6 0x9c06a8783081e 0x1b843aa84130d3a)) (q (w 0x10441ad80130612 0x21a41f1888280bb 0x10bc03183830936 0x1ce30385f10f2e) (w 0x25441068211039d 0x1734039824f0b92 0x1eb42e985dd131e 0x165c2ce86650f2e)))))) (q (q (q (q (q (w 0xe7c02e81230b32 0xda42b187850a4e 0x1c8c3ba8115079e 0xd6c07a877d0926) (w 0x1e0c207873900c6 0x1d54209869d01aa 0x104400983090dc2 0x25d40da4027804e)) (q (w 0x135c0be80470e1e 0x64424684d3040e 0xd5c013829906ea 0x1b843aa86e3081e) (w 0x1044209869d0612 0x4c243835b01ea 0xc4c17f8798804f 0x5ac2c184a70be6))) (q (q (w 0xeec1e382f3006a 0x46c06680c707ba 0x1b8c0da83cf0186 0x17639c87230eaa) (w 0x5d402e80470e1d 0x134c10384d702fa 0xa641ba8191091a 0x1b8c184836906ae)) (q (w 0x11e243835b01ea 0x19bc0ce8225103d 0x22c2a08293015e 0x38c00582ad0172) (w 0x255c3c285270d72 0x1a7439c80630ac6 0x5342088413081e 0x14844ce82f280bb)))) (q (q (q (w 0x1b8c0f083dd0fe6 0x1cc02e859a80e7 0xdfc26284d705aa 0x9c02384870dc6) (w 0x3543c1840f022a 0x1b843aa84130d3a 0x17600984110612 0xdf42478201031d)) (q (w 0x9c023848700ba 0x454209869d0026 0xc24370840f0822 0xdf4015848e80bb) (w 0x24f42f485da8057 0x16343d6864d0eee 0x19bc331866b0b42 0x158c3c285270a82))) (q (q (w 0x1c8c3ba80cb055a 0xac1bf84c50d72 0x3d43be848700ba 0x454013804706b6) (w 0x1a7406a8783081e 0xc2437087550826 0x166a015c0130822 0xd6c015805d8762)) (q (w 0x1044209869d004e 0xac01d870e8057 0x18c3aa80d50f06 0x4540098027008e) (w 0x103c39c83090dc2 0xae20884130d3a 0xd5422881810109 0x263c0a5819f0faa))))) (q (q (q (q (w 0x211c4998295073e 0x8943308785007a 0x25c2b189930f6e 0x1e5c2de8685116e) (w 0x165c2ce8035029e 0x36435180890d72 0x1c8c37187750186 0x1a740778063029a)) (q (w 0xee17583dc806b 0x1a1201ac0e10069 0x1ae40a6814f1326 0xf1c0cc808910da) (w 0x81c01a83dd0076 0x1ce43aa836909a6 0x11c1ad80f50efa 0x454209869d004e))) (q (q (w 0x1c3c243817b081e 0x1044009802b0516 0xc8201ac3090dc2 0x11401e84ab07ee) (w 0xfa418984510296 0xee04b80ef11b6 0x18742d0813d0d45 0xeec1e382f30076)) (q (w 0x16f4499403b829a 0x1a8c172859d044a 0xec1ee80c3042e 0x1ae404985630f6e) (w 0x3d43aa86e306ae 0x9c023814d06b6 0x1a742078739022a 0xa2c387817b0826)))) (q (q (q (w 0xac06086e10822 0xd4247817d06fe 0x1741848013090e 0x104c1ad869d004e) (w 0x10f448940278822 0xd603b89268057 0x22201dc0f7125d 0x1552022c98b05e2)) (q (w 0xa4414782bd0a3e 0x1e5c0b8895f01ca 0x1ac4ad40478f5a 0x1ce06b808880bb) (w 0x1ee24381751089 0x1ee2040c8e10561 0x1f744ad408580d6 0xfec0fa814a8117))) (q (q (w 0x24600e8760811f 0x9b2049c2a712b1 0x60c2a5409985f2 0x49c08e405780ae) (w 0x2ae0a0803f03e2 0x1c42057c14309d9 0x62a05ac76d11aa 0x5cc24540b78156)) (q (w 0x1dc04440b989aa 0x67443b406b80d6 0x1c006808880ef 0x24434940078022) (w 0x19c087804a801b 0xda008c33302d6 0x7fc29c403785fe 0x11643280448097))))))) (q (q (q (q (q (q (w 0x19e0fa8311066d 0x1262048c051067d 0x3740cd40c1821e 0x31e487885c818b) (w 0x336272822711f5 0x19c44b7845b0159 0x35628d8546815b 0x38e4c480010e71)) (q (w 0xf0c06b833b0111 0x3de4b6874881eb 0x1d02040c08107b1 0x251c3d940fb80de) (w 0x100a037c0fb00de 0xd7a07dc4dd057a 0x9bc03741158556 0x174c00f406f8ace))) (q (q (w 0x22942ce85af0be2 0xe9c286812508a2 0x439c80630966 0xf0c1e787230eea) (w 0x261c451836e803f 0x544031850d112a 0x54400f411b8196 0x7e34e86b90196)) (q (w 0x17d40d385d3006d 0x60c1b0859d0be2 0x4942f1845b114a 0xe9c069850d0236) (w 0x439c80630966 0x5441e787230eea 0x111400f870f0196 0xf842b4877d0d72)))) (q (q (q (w 0x7e037869d0ec2 0x1eaa01bc02305fd 0x13742a6880f017e 0x116c45186e50b6a) (w 0x2fc27286e4817f 0x138c0f440bf88b6 0x39c0ad86070582 0x16402f85a1023e)) (q (w 0x11ec45384bb0c62 0xcf202cc3a7017e 0x25542e9826d006e 0x7c409282090b3a) (w 0xc4c05880db00a2 0x23c41fe85f10112 0xf3c22888a3114a 0x1c06581510786))) (q (q (w 0x26c06d81f080bf 0x4404e80a50112 0x1344cc815f026a 0x2e43db805f114e) (w 0x38c03d84870d96 0x194433d85d900b2 0x1c8c3ba80d30bc6 0xe9c06581510a7a)) (q (w 0x1d8400087390efa 0x19744184011800e 0x146c12e813b03e2 0xb3408886670522) (w 0x443874059800e 0x1ae421c844500b2 0x1a7400f85690ec2 0x3dc29e87c700de))))) (q (q (q (q (w 0x1d84019806f0ec2 0x58c37f401180de 0x20400583fb0c3e 0xf0c23c88e107b2) (w 0x112c3a483ff0802 0x442b587830d72 0x119c1d6400b800e 0x112c3a4801f88c6)) (q (w 0x1ae4005856b0f06 0xbf41a2400b8022 0x10bc04987d480b3 0xd9440c859902fe) (w 0x26da02fc063019e 0x254c2c1406f89ca 0x227c0d081830a7e 0x24c42381d109f6))) (q (q (w 0x10bc2de864d022a 0x18c06785990b3a 0x112421d83550966 0x442b7800a8103) (w 0x238402e80728017 0x1d241e1818711d2 0x2c4b6811707c2 0x3ec03340118ec2)) (q (w 0x37c2a9889d0f0a 0x38c3b5855b02ba 0x61c045870f0efa 0xc2400483e1022e) (w 0xf5c06b80f50112 0xf0c0c388e911c2 0x2c08b83e10e92 0x1d84008896d0f06)))) (q (q (q (w 0x1aa008c7830ad2 0x2c098812b01f2 0x1d841c5801080cf 0x17401a80728023) (w 0x1024033806d0812 0x442b5878302ce 0x3ac49f405d8016 0xc4c15f85410efa)) (q (w 0x19bc1fd89210ae2 0x163400f879b0fb6 0x1c3c29388df0ba2 0x1dac03087850962) (w 0x37407a80410ac6 0x59c20487130186 0x1ce421e82ad00ba 0x1e0c22587490802))) (q (q (w 0x23a4008800b0ad6 0xf8422587490786 0x2c2b58783022e 0x2c00e86b90022) (w 0x1ae42b480748017 0xa9c15585c68023 0x1062b588d8803f 0x1eda02ec00703e1)) (q (w 0x1c32e4061800e 0x1ae003827280cf 0x7e2039c0070409 0x1c0894075800e) (w 0x26e00380a28117 0x2aa04ec007016d 0x1f2c47d4007800e 0x28e25984dd034e)))))) (q (q (q (q (q (w 0x2964c887050199 0x2572055c1350219 0x8bc2e440b18ad6 0x89c0d187ca816f) (w 0x71c08e40bf81fe 0xabc01940cd8316 0x1e143be89070ed6 0xce00587390eaa)) (q (w 0x22a206ec6d50b25 0x1bdc2e884c9070a 0x10f422684d10052 0xa612685270196) (w 0x13d411183110669 0xb44d1821f1232 0xa61568028805b 0x1d842b587830d72))) (q (q (w 0x1df43c287390066 0x1dd400587550d3a 0x184415d40df8e46 0xc644c48685032a) (w 0x1ce400587550ed6 0x1f6c03b882481c7 0x24203bc31909ba 0x13444958251006e)) (q (w 0x24622686070be2 0x1dc2e885f701ba 0xc641c4842908be 0x1dd4391876b1312) (w 0x1e1400587390eaa 0x1ec0b8802481bb 0x15ac3c182cd01ba 0x1d22012c3cf0ec2)))) (q (q (q (w 0xcc34e802512d6 0x9606f870f0efa 0x15ac3b589070ec1 0x3760058755055e) (w 0x25c31281390b95 0x52c0b08147002e 0x5e39180e50ece 0xd5400b81ef0241)) (q (w 0x1c8c065844d01c6 0x1d543b583190eea 0x1b5200bc7390016 0x37e1b9836d0bf6) (w 0xedc1bc891d06fd 0x38c00b80130612 0x1dd439183cf0b26 0xf4402c40138ec2))) (q (q (w 0x1d9c1cd82e70306 0x161c24080ed01d2 0x4c3a48427019e 0x58c16680df06aa) (w 0x1c3c3b084510852 0x241c26e83190712 0x1dd4391876b11aa 0x1d5406e8783073e)) (q (w 0x1ce4031800b0966 0x1dcc05040138d3a 0x17e42fb858d0cca 0xdc41b6863d0c02) (w 0xbb400f401786e6 0x17942c686050166 0x187430a82c1057e 0x1174215898f097e))))) (q (q (q (q (w 0x3bc01480170b26 0xe7c293824d0062 0x14a00bc0630966 0x60c01b857b0ba6) (w 0x48404c82510b3a 0xab406580630266 0x16e40d7401f8be2 0x3b43b381831256)) (q (w 0x181c1aa85b3003e 0x1ae4031843d089a 0xe7c2498017079e 0x1df425980630f0a) (w 0x1c8c3ba800b0eaa 0x17c2728080802f 0x10ec22484b306ca 0xb9c0ee8056803f))) (q (q (w 0x7c07680e90ece 0x10ec1aa80cf045a 0x112403184b3073e 0x227c1138080803f) (w 0x10bc049811500de 0xf32018c0cf0b32 0x16a400f803102b2 0x234224843b0b8a)) (q (w 0xcc00b8749019e 0xe7c3ba87230026 0x1d543c280dd0f06 0x18c005877d0966) (w 0x4e34e8739004a 0x5e3c180010539 0x7e29e804900d9 0x1892009c013002e)))) (q (q (q (w 0xee2012c9a5004e 0x89c07782c1033e 0xce08180128063 0xe2c01bc5630ec1) (w 0x26d2009c0130066 0x15c43b04033804e 0x12400880128093 0x234c34440138026)) (q (w 0x139413382650782 0x1a43d483e90e1e 0x189c2c68797008e 0x1f0c23d831b0c62) (w 0x1e1448384590ed6 0xe9c00587550e46 0x11e3c1855b0e72 0x594330806705c9))) (q (q (w 0x257c3428295037a 0x15ec387857d0b8e 0xaf41b3802102fe 0x139413382650782) (w 0x19343d483e90fbe 0x1e5c3d680690fe2 0x18ac2f285c10b1a 0xc6c31886270c52)) (q (w 0x11643b587c308f6 0x1dd43918785120e 0x2c3aa87830026 0x156c39c84b3074e) (w 0xcc2010c783008e 0x50c0b5805d01b6 0x1ec24384a91066 0x186c0c28128808f)))))))) (q (q (q (q (q (q (q (w 0x57403d80470952 0x86010877c808f 0x14e38781711109 0x12a406b816b0111) (w 0x55a023c07b008e 0x191c13584c50a8a 0x11c26d80190ba2 0xa7424380b900c2)) (q (w 0x1dac0098783074e 0x1df40058755120e 0x15e0a986b88033 0x186c094807d0d0a) (w 0x53414e801300f6 0xe5402140598186 0x16400c40438fca 0x186c05c80610086))) (q (q (w 0x53423c807b090e 0x156c3c289070ed6 0x1d540098783053a 0x93439c877d0016) (w 0x241c3b580530042 0x4c3c1855b0f0a 0x1ce43be800b0eaa 0x1e9c25d81a48033)) (q (w 0x23b43cb87ad0d12 0x1164126817f0306 0x8a41b888a880a7 0xba402d81d10cb2) (w 0xa0c4c784bb08da 0x1eb42de85d30c9a 0x17442eb879b0f2e 0x12cc18a805304da)))) (q (q (q (w 0x9b202cc459049a 0xfb430e858d00a6 0x1ae2029c45900b2 0x1d5439c8053027a) (w 0x1df439187750016 0x6600c80210f8e 0xae417280570cc1 0x241c3b5872903d6)) (q (w 0x156c07e82cd0f0a 0x4c3aa80190e1e 0x1ce43be800b0f06 0x4c200cc021029a) (w 0x860ae87b9047a 0x1e0c14e80010031 0x661c587830ad2 0x14e2ee86490649))) (q (q (w 0x1e430d892f0b95 0x15e0ae80210106 0xa6202cc55b0f05 0x13cc0a581450862) (w 0x121c03385450446 0xe641cb814a80bf 0x11c02f82e507ee 0x121c05c80610086)) (q (w 0x241c3b5815d053a 0x1d5402c877d0f0a 0x4c23c80e50f06 0x1e0c2b487390016) (w 0x5a021c38b0032 0x9fa00bc04302da 0x17442eb87ad0b7a 0x16c0c180d104da))))) (q (q (q (q (w 0x111421c8607126a 0x72c401404388b2 0xe141cf83810ba2 0x217c49e40478966) (w 0x16c0c180d10452 0x173429689350b92 0x10e402380430c0e 0x1dd439186b9088a)) (q (w 0x2c25987550032 0x1f1439c8017014a 0x1f8a00bc7830efa 0x1ca415c84d501aa) (w 0x1d543c289070ed6 0x39439c877d0016 0x5c387855b0087 0x441c580190f06))) (q (q (w 0xa743de80568023 0x7c19c878307ea 0x189a008c0110026 0x10e423d85cd070a) (w 0x116409f8955088a 0xb040564017874e 0x5c09f84450872 0xe9c22c82a50552)) (q (w 0x443ba87230d72 0x1e1400587550efa 0x253400840198e72 0x6600c85690f06) (w 0x189a00fc94d0789 0x5c23d84e500d2 0x1ae41d38459027e 0x443ba87230086)))) (q (q (q (w 0x1e143be80190e1e 0x2c3aa87830e72 0x5c29e8572802f 0x40c008801f08f2) (w 0xa740008011129a 0x6008894d0f06 0x10ca008c0d70189 0x44095401780e2)) (q (w 0x104c0b3861b010a 0x4c0008761006a 0x405887608023 0x4635c80110e92) (w 0x13fc28081ad0c85 0x1e6c326818307ca 0x17442eb899500a6 0x1a1446f822d0752))) (q (q (w 0x35c35c8017055a 0x104c010812b0186 0x2c3aa87750e46 0x4c0b380110966) (w 0x1d842b587830a4e 0x1d842b5829b0002 0x1df438787390002 0x401b40118f0a)) (q (w 0x104c1f740118022 0xa6c00980010ec2 0x1d842b580130c36 0x122008c0110002) (w 0x112008c0110002 0x1d840088167059a 0x18ba00bc0130002 0x59c01d801707de)))))) (q (q (q (q (q (w 0x43b084130022 0x464b587490026 0x25dc3c1800900c9 0x1ae400080130022) (w 0x1db448387868003 0x143ab877f014e 0x122c08284d88013 0x241c3554011823a)) (q (w 0x4e35b86b30d7a 0x1d5a00bc5670001 0x149400040199012 0x7c2238008803f) (w 0x2c00b80190026 0x24200cc001000a 0x1c2403b85d10bee 0x117422f808d0052))) (q (q (w 0x1ecc25683890632 0x1c643ad874f0d62 0x1d7c39787650eb2 0x2c00b8019001a) (w 0x2005c001000a 0x1a6a005c00b0abe 0x7434b4017803a 0x7e00e86a08033)) (q (w 0x41fa87e91361 0x7a010c4470016 0x1bac35640298abe 0x2c00080210fd2) (w 0x1fa404687408043 0x400580210d62 0x2c2b780008017 0x1eb44d087a08017)))) (q (q (q (w 0x74346402189ba 0xd639e876e803b 0x2a01dc5370681 0x1d62000c0010ada) (w 0x544069400b8ade 0x114447840438e26 0x11e235886a808b 0xe72029c8f10111)) (q (w 0x110c299405180a2 0x166000801480af 0x243c02e80010095 0xd0c44080af0322) (w 0x182a025c001090e 0x40fd82dd059e 0xc8c096808880bf 0xa840c5811d007e))) (q (q (w 0x196000810b026e 0x4415a886d0111 0x1ec0c8837b1212 0x40858487118a) (w 0x5ac436807e80cf 0xc3c2a9805280d3 0x114406040538786 0x4bc0a0882d021a)) (q (w 0x20c406a805d098a 0xadc0bb81ff0a36 0x1e0a02ec0010216 0x61c292406d84de) (w 0x1be1f080590d3a 0x156c3c284dd00b9 0xe9c1e1876b1312 0x100439c85690efa))))) (q (q (q (q (w 0x9bc0fb80e10b96 0x408582b70152 0x3840a885cb00d2 0x2a410d81f70d72) (w 0x1bc085806d056e 0x19a202ec00104de 0x1b8406c85cb0612 0x1d840f1897907fe)) (q (w 0x41e1826f00ba 0x180c3d680b680bb 0x1a61e480c90b6e 0xe34087867307f9) (w 0x41e1851f0176 0x111432886e480df 0x30c286804308aa 0x5f4054806f03ce))) (q (q (w 0xc4c18b831d00d2 0x28c0d382290bfe 0x13743918775056e 0x18c25983a7017e) (w 0x15a43be876b0d72 0xc39c856b0ec2 0x1b402e80590d3a 0x66404d40438002)) (q (w 0x10a034c0010456 0x1c3c2b58761130a 0x16434e856900d2 0x14c1ee404380da) (w 0x415b83c30152 0x10d409c805280d3 0xbc063885d08de 0xf0c03481990d96)))) (q (q (q (w 0x1142e5402f8002 0x30c06c80e10a1a 0x15a43be83c3005e 0x15ac3b080030e72) (w 0x1d8402189850002 0x17402c869d0ad6 0x1b42b387c700da 0x11ec22c8784805f)) (q (w 0x1e7c2d086310ab6 0x1ae406183a702a2 0x1540fb877d0e1e 0xc39c810b0ad2) (w 0x42b58761056e 0x3bc145870e8087 0x116448388ef0ed6 0x1f1c022c001074e))) (q (q (w 0x15a43be86b902a2 0x1d542b587610086 0x1a743c180030e72 0x10e000802f00b2) (w 0x14e0ce804d00fd 0x1942af80090a49 0x2602187b3005e 0x2d202ec64f0085)) (q (w 0xbc3ec805d00be 0x10c00280590d3e 0x241c02e40098012 0x243c3856d0efe) (w 0x1f6400287b30eda 0x142004c02f0086 0x3bc3cb87930c4e 0xc643b8870d0e6a))))))) (q (q (q (q (q (q (w 0x5441f887130712 0x6c01c402f88b2 0x11ec31886270b42 0x1c2c3b480ef074e) (w 0x11640098151005e 0x159c02140138a92 0xd6438e40098012 0x400a869c8037)) (q (w 0x40cc8844802b 0xa0c0cf8938805f 0x5541a84039850e 0x19cc0bc80868087) (w 0xb44003821d0d96 0x62c150811d03da 0x45c13e8137019a 0x42c0d88003002a))) (q (q (w 0x1e3be80010096 0x1d52025c3af0011 0x1b2c2344007800e 0x39402340518f0a) (w 0x11ac365808e808f 0x16623c82bd02c6 0x137c151802b0a81 0x92c288825302ee)) (q (w 0x1794332863b0506 0x19f433a86770352 0x11c02c87a10502 0x158c3c2852709ba) (w 0x13dc03389890ed6 0xffc49886b9000e 0x2429e87550096 0xc39c810b0e26)))) (q (q (q (w 0x402140078002 0x4744b0818a8057 0x42c01581370542 0xea434540438002) (w 0x65402680aa808f 0x1362cb85f70246 0x674026802112d1 0x26243b583190a1e)) (q (w 0x42010c0ef0e72 0x64405d837b10da 0x2429e8487118a 0x46000810b0056) (w 0x67409a804f0219 0xc640a7850f0d0a 0x444c4876b0042 0x10c01586b90efa))) (q (q (w 0xc39c80070096 0x400a80090216 0x1ae42238008800f 0x15c42ac877c8023) (w 0x124c1ff852700b2 0x14439c84b1034e 0x24c400180070012 0x1d54008876107fe)) (q (w 0x1ac42d40218002 0x216401283d90592 0x1d841ff80210ed6 0x43aa83c30022) (w 0x1ae422380488023 0x54402240218012 0x1160a780468087 0x1c4c2e684610071))))) (q (q (q (q (w 0x13643f6883a808f 0x263c02381f30452 0xe8c3cd879707e6 0x3bc091868b0b2e) (w 0xbdc2598063073e 0x11a024c4870bde 0x174c4c787510746 0x8a43cd879707e6)) (q (w 0x1a8c40c85970b3a 0x18c1cf80ef027a 0xb445b404b8966 0x136405481fd0b96) (w 0x5f424582071212 0x11434280490096 0x14f401785ef05ee 0x1dac24383e10eea))) (q (q (w 0x58c2a484b311aa 0x18c019846501de 0x1df400480430ec2 0x1ce400886b90042) (w 0x400a80070006 0x6fc17d8046805b 0x1592017c98f0fbe 0xedc01284810776)) (q (w 0x961ab835b004e 0xbec27c854d05d1 0xafc454891308da 0x1c4c31e8325005e) (w 0x12cc031839f0062 0xe2013c0ef131e 0x52c15e806103e6 0xe8c04a85cd007a)))) (q (q (q (w 0x9423280270736 0x263c2be8685012e 0x1eb42de85d30c9a 0x165c2ce879b0f2e) (w 0x36407086a30b96 0x1d840b1802d0186 0x1dd4389839f0086 0x843be84b300c6)) (q (w 0x3bc35c80070012 0x5400180110e72 0x111c01b40078002 0x1c3c286b90012) (w 0xa8401f8088800f 0xbc2008c11d0316 0x6240c5807f00ea 0xac09b80108043))) (q (q (w 0x172a008c0010216 0x15401582cf0042 0x1c38781fb0216 0xb3c36d40218002) (w 0x7ec3aa8349058e 0x9600080070e1e 0x15dc011889b05b1 0xb2c444895706d6)) (q (w 0x1dc22e85b70bee 0x15c43be8389073e 0x241e784470ec2 0x12c403187230eea) (w 0x9418c80150042 0xa2c3b580030e72 0x1c3c0fd82cf0d72 0x862001c001000e)))))) (q (q (q (q (w 0xb3c001878512ae 0x4003870f03f6 0x122a003c5250007 0xef411083091212) (w 0x5600080090a7a 0x272010c56d0005 0x149418682e10386 0x42c01582a10112)) (q (w 0xa012c0010006 0x20243a7402784de 0x2401380070822 0xc6421640278006) (w 0x734011833e8057 0x8e2fb85b700b6 0x139c011858300ad 0xc6422c81190202))) (q (q (w 0x3c407984b1034e 0x44258802b0052 0x1c4c004800f003a 0xc0d58019004e) (w 0x157c483801e801f 0x6ac0a487e90d1a 0x9c00780170006 0x111c355400f8006)) (q (w 0x4600187e90012 0xe9c28780530075 0xc64009871b095a 0x3c07780050022) (w 0x5406187e9004e 0x42c0038021061a 0x1cc2003c0010006 0x1fa4003809f0026)))) (q (q (q (w 0x9c0078003000a 0x1fa400140078042 0x442af80348023 0xc00288d50036) (w 0x1c0108027001e 0x1c22386b2800f 0x1e00180050012 0x36001856f0019)) (q (w 0xc46a80110211 0x1c0128027001a 0xc00280070016 0x144108008800b) (w 0xe00180050d52 0x22c08382550111 0xc0fd82cf00e6 0x11043a440018002))) (q (w 0xd8a001c6b90002 0x1d82001c0030002 0x1600187630ace 0x1400080030179) (w 0x402087488007 0x30ade 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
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
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2583521 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),Z2251,Z3660⟩,⟨Z186,(R (R Z1363 u28 28) u59 59),(R Z2483 u110 110),Z3908⟩,⟨Z546,(R u114 Z1750 114),(R Z2885 u64 64),(R Z4047 u60 60)⟩,⟨Z895,(R u37 Z1960 37),Z3325,Z4164⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1170 85),Z2269,Z3745⟩,⟨(R u79 Z346 79),Z1496,Z2639,Z3939⟩,⟨(R (R Z589 u28 28) u44 44),Z1785,(R u121 Z2944 121),Z4096⟩,⟨Z942,Z2019,Z3439,Z942⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1223 96),(R u46 Z2342 46),Z3792⟩,⟨(R u65 Z450 65),Z1571,(R u101 (R u85 Z2745 85) 101),Z3985⟩,⟨(R u46 Z689 46),(R Z1843 u44 44),(R (R Z3180 u58 58) u64 64),Z4115⟩,⟨Z982,(R u57 Z2080 57),Z3515,Z982⟩⟩,⟨⟨Z160,(R u121 Z1280 121),(R Z2406 u15 15),Z3868⟩,⟨Z505,(R u128 (R u96 Z1647 96) 128),Z2813,(R Z4011 u60 60)⟩,⟨(R u79 Z812 79),(R u101 Z1895 101),(R u128 (R u96 Z3299 96) 128),(R Z4138 u60 60)⟩,⟨(R u21 Z1049 21),Z2170,Z3577,(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1129,Z2256,Z3666⟩,⟨Z190,Z1381,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3920⟩,⟨(R u79 Z551 79),(R u114 Z1755 114),(R u57 Z2923 57),Z4056⟩,⟨Z920,Z1983,Z3333,Z920⟩⟩,⟨⟨(R u65 Z65 65),Z1195,(R u46 (R u37 Z2278 37) 46),Z3760⟩,⟨Z402,Z1517,(R (R Z2645 u116 116) u123 123),(R Z3945 u78 78)⟩,⟨(R Z612 u92 92),Z1799,(R u57 Z3112 57),Z4100⟩,⟨Z954,Z2030,Z3472,Z954⟩⟩,⟨⟨(R u65 Z130 65),Z1231,(R u46 Z2346 46),Z3827⟩,⟨Z470,(R u96 (R u79 Z1582 79) 96),Z2768,Z3995⟩,⟨(R u79 Z774 79),Z1859,Z3211,(R Z4121 u60 60)⟩,⟨Z989,(R u121 Z2102 121),Z3524,Z989⟩⟩,⟨⟨Z174,(R (R Z1312 u28 28) u58 58),Z2414,Z3876⟩,⟨Z516,(R u37 (R u1 Z1672 1) 37),Z2837,Z4015⟩,⟨(R u96 Z823 96),Z1905,(R u128 (R u96 Z3305 96) 128),Z4150⟩,⟨(R u85 Z1061 85),(R (R Z2193 u44 44) u59 59),Z3610,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1140 21),Z2261,Z3708⟩,⟨Z289,(R (R Z1392 u92 92) u123 123),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3930⟩,⟨(R u79 Z557 79),Z1760,(R u57 Z2927 57),Z4063⟩,⟨(R u114 Z925 114),(R u101 Z1995 101),Z3395,(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1213 96),(R u101 Z2317 101),Z3764⟩,⟨Z406,(R u96 Z1530 96),Z2657,(R Z3952 u78 78)⟩,⟨(R Z617 u92 92),Z1810,(R u121 Z3137 121),Z4107⟩,⟨Z967,Z2046,Z3500,Z967⟩⟩,⟨⟨Z150,(R u57 Z1245 57),Z2382,Z3831⟩,⟨Z476,(R u96 (R u79 Z1587 79) 96),(R u114 Z2792 114),Z4000⟩,⟨Z790,(R Z1868 u116 116),(R (R Z3233 u59 59) u64 64),Z4128⟩,⟨(R Z1015 u28 28),(R (R Z2141 u44 44) u58 58),Z3563,(R Z1015 u28 28)⟩⟩,⟨⟨Z178,Z1331,(R u79 Z2424 79),Z3880⟩,⟨Z528,(R u101 (R u65 Z1698 65) 101),Z2850,Z4025⟩,⟨(R u21 (R u1 Z847 1) 21),(R u46 (R u37 Z1910 37) 46),(R u128 (R u96 Z3310 96) 128),Z4154⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2201,Z3635,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1159 85),Z2265,Z3721⟩,⟨Z332,(R u85 Z1475 85),(R Z2616 u59 59),Z3935⟩,⟨Z570,Z1773,(R u121 Z2940 121),Z4085⟩,⟨(R u114 Z929 114),(R u101 Z2000 101),Z3433,(R u114 Z929 114)⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1219 96),(R u46 Z2333 46),Z3786⟩,⟨(R u65 Z440 65),(R u96 Z1541 96),(R u37 (R u21 Z2719 21) 37),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u79 Z657 79),Z1818,(R u121 Z3150 121),(R Z4111 u60 60)⟩,⟨Z971,Z2058,Z3509,Z971⟩⟩,⟨⟨Z156,(R u121 Z1268 121),Z2388,Z3841⟩,⟨Z495,(R u79 Z1596 79),Z2803,Z4006⟩,⟨(R (R Z801 u15 15) u32 32),(R u101 Z1890 101),Z3252,Z4134⟩,⟨(R Z1038 u116 116),(R (R Z2166 u110 110) u122 122),Z3569,(R Z1038 u116 116)⟩⟩,⟨⟨Z182,(R Z1339 u122 122),Z2435,Z3884⟩,⟨Z542,Z1723,(R Z2880 u64 64),Z4038⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),Z3319,Z4159⟩,⟨(R u85 Z1104 85),(R Z2220 u123 123),Z3653,(R u85 Z1104 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1109 85),Z2252,Z3661⟩,⟨Z187,(R (R Z1364 u28 28) u59 59),Z2488,Z3909⟩,⟨Z547,(R u114 Z1752 114),(R u128 Z2887 128),Z4048⟩,⟨Z897,(R u37 Z1969 37),Z3327,(R Z4165 u60 60)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1171 85),Z2270,Z3752⟩,⟨Z379,Z1500,(R (R Z2641 u116 116) u123 123),(R Z3941 u78 78)⟩,⟨(R (R Z590 u28 28) u44 44),Z1791,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4097 u60 60)⟩,⟨Z943,Z2023,Z3447,Z943⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1225 96),(R u46 Z2343 46),Z3816⟩,⟨Z459,(R (R Z1574 u15 15) u32 32),(R u101 (R u85 Z2746 85) 101),Z3989⟩,⟨Z692,(R Z1844 u44 44),Z3193,Z4117⟩,⟨Z983,(R u121 Z2093 121),Z3517,Z983⟩⟩,⟨⟨Z161,Z1288,Z2409,Z3873⟩,⟨(R Z506 u78 78),(R u128 (R u96 Z1648 96) 128),Z2814,(R Z4012 u60 60)⟩,⟨(R u96 (R u79 Z813 79) 96),(R u101 Z1896 101),(R u128 (R u96 Z3300 96) 128),Z4139⟩,⟨(R u21 Z1053 21),Z2181,Z3578,(R u21 Z1053 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1130 21),Z2257,Z3668⟩,⟨Z191,(R (R Z1389 u92 92) u123 123),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3923⟩,⟨Z554,Z1756,(R u57 Z2924 57),Z4058⟩,⟨(R u114 Z922 114),(R u101 Z1985 101),Z3337,(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1198,(R u46 (R u37 Z2281 37) 46),Z3761⟩,⟨Z403,Z1518,(R Z2646 u123 123),(R Z3949 u78 78)⟩,⟨(R Z614 u92 92),Z1801,(R u57 Z3117 57),Z4101⟩,⟨Z956,Z2031,Z3475,Z956⟩⟩,⟨⟨Z139,Z1235,(R u46 Z2348 46),Z3828⟩,⟨Z471,(R u96 Z1584 96),Z2769,Z3996⟩,⟨(R u79 Z775 79),(R Z1865 u116 116),Z3225,Z4122⟩,⟨Z1001,(R u121 Z2106 121),Z3525,Z1001⟩⟩,⟨⟨Z175,(R Z1313 u58 58),(R u79 Z2415 79),Z3877⟩,⟨Z520,(R u37 (R u1 Z1677 1) 37),Z2838,Z4017⟩,⟨Z830,(R u37 Z1906 37),(R u128 (R u96 Z3306 96) 128),(R Z4151 u60 60)⟩,⟨(R u85 Z1062 85),(R (R Z2194 u44 44) u59 59),Z3611,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1144 21),Z2262,Z3716⟩,⟨(R (R Z294 u69 69) u78 78),(R Z1393 u123 123),Z2594,Z3931⟩,⟨Z558,Z1765,(R u57 Z2928 57),Z4081⟩,⟨Z926,(R u101 Z1996 101),Z3401,Z926⟩⟩,⟨⟨Z87,Z1215,(R u101 Z2320 101),Z3769⟩,⟨Z429,Z1533,Z2666,(R Z3954 u78 78)⟩,⟨(R (R Z642 u5 5) u15 15),Z1811,(R u121 Z3138 121),Z4108⟩,⟨Z968,Z2048,Z3501,Z968⟩⟩,⟨⟨Z151,(R u57 Z1248 57),Z2383,Z3832⟩,⟨Z484,(R u96 (R u79 Z1589 79) 96),(R u114 Z2796 114),Z4003⟩,⟨Z792,(R Z1870 u116 116),(R (R Z3234 u59 59) u64 64),Z4129⟩,⟨Z1018,Z2152,Z3564,Z1018⟩⟩,⟨⟨Z179,(R (R Z1336 u92 92) u122 122),(R u79 Z2426 79),Z3881⟩,⟨Z532,(R u101 (R u65 Z1703 65) 101),Z2851,(R Z4031 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u46 (R u37 Z1913 37) 46),(R u128 Z3311 128),Z4155⟩,⟨Z1076,Z2205,Z3641,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2266,Z3722⟩,⟨(R u79 Z334 79),(R u85 Z1482 85),(R Z2618 u59 59),Z3936⟩,⟨Z576,Z1774,(R u121 Z2941 121),Z4086⟩,⟨Z930,Z2011,Z3434,Z930⟩⟩,⟨⟨(R u65 Z115 65),Z1220,(R u46 Z2335 46),Z3787⟩,⟨(R u65 Z441 65),Z1544,(R u37 (R u21 Z2720 21) 37),(R Z3959 u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1839 u44 44),Z3155,Z4112⟩,⟨Z972,Z2064,Z3510,Z972⟩⟩,⟨⟨Z157,(R u121 Z1271 121),Z2390,Z3854⟩,⟨Z499,Z1597,Z2806,Z4008⟩,⟨(R u79 Z808 79),(R u101 Z1891 101),(R u128 (R u96 Z3294 96) 128),Z4135⟩,⟨(R (R Z1039 u92 92) u116 116),(R Z2167 u122 122),Z3570,(R (R Z1039 u92 92) u116 116)⟩⟩,⟨⟨Z183,(R (R Z1340 u92 92) u122 122),(R (R Z2460 u44 44) u64 64),Z3885⟩,⟨(R u79 Z543 79),Z1725,(R Z2881 u64 64),Z4040⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1937 101),Z3321,Z4161⟩,⟨(R u85 Z1105 85),(R Z2221 u123 123),Z3654,(R u85 Z1105 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1111 85),Z2253,Z3663⟩,⟨Z188,(R (R Z1365 u28 28) u59 59),(R Z2511 u50 50),(R Z3915 u60 60)⟩,⟨Z548,Z1753,(R u128 Z2894 128),Z4049⟩,⟨Z900,(R u37 Z1971 37),Z3328,(R Z4166 u60 60)⟩⟩,⟨⟨(R u65 Z63 65),Z1182,Z2271,Z3756⟩,⟨Z400,Z1506,(R (R Z2642 u116 116) u123 123),(R Z3943 u78 78)⟩,⟨(R (R Z591 u28 28) u44 44),Z1797,(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123),(R Z4098 u60 60)⟩,⟨Z944,Z2025,Z3449,Z944⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1226 96),(R u46 Z2344 46),Z3823⟩,⟨Z460,(R (R Z1577 u15 15) u32 32),Z2753,Z3990⟩,⟨(R u79 Z771 79),Z1848,(R u128 Z3199 128),Z4119⟩,⟨Z985,(R u121 Z2096 121),Z3519,Z985⟩⟩,⟨⟨Z172,(R (R Z1310 u28 28) u58 58),(R u79 Z2412 79),Z3874⟩,⟨Z512,(R u96 (R Z1653 u92 92) 96),Z2815,Z4013⟩,⟨(R u96 Z820 96),(R u101 Z1898 101),(R u128 Z3302 128),Z4140⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2183,Z3579,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1131 21),Z2259,Z3670⟩,⟨Z259,(R (R Z1390 u92 92) u123 123),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3928⟩,⟨(R u79 Z555 79),(R u114 Z1757 114),(R u57 Z2925 57),Z4061⟩,⟨Z923,(R u101 Z1986 101),Z3339,Z923⟩⟩,⟨⟨(R u65 Z69 65),Z1201,(R u37 Z2291 37),Z3762⟩,⟨Z404,Z1519,Z2653,(R Z3950 u78 78)⟩,⟨(R Z615 u92 92),Z1808,(R u57 Z3118 57),Z4103⟩,⟨Z959,Z2042,Z3488,Z959⟩⟩,⟨⟨Z141,(R u57 Z1239 57),(R u46 Z2349 46),Z3829⟩,⟨Z473,(R u96 (R u79 Z1585 79) 96),(R Z2778 u50 50),Z3997⟩,⟨Z777,Z1866,Z3231,Z4123⟩,⟨(R Z1013 u28 28),Z2112,Z3531,(R Z1013 u28 28)⟩⟩,⟨⟨Z176,(R (R Z1314 u28 28) u58 58),(R u79 Z2417 79),Z3878⟩,⟨Z521,(R u37 (R u1 Z1678 1) 37),Z2839,Z4023⟩,⟨(R u21 (R u1 Z836 1) 21),(R u46 (R u37 Z1907 37) 46),(R u128 (R u96 Z3308 96) 128),Z4152⟩,⟨(R u85 Z1066 85),(R (R Z2195 u44 44) u59 59),Z3613,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1156 85),Z2263,Z3718⟩,⟨(R (R Z298 u69 69) u78 78),Z1447,Z2613,Z3933⟩,⟨Z562,Z1770,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4082⟩,⟨(R u114 Z927 114),(R u101 Z1997 101),Z3417,(R u114 Z927 114)⟩⟩,⟨⟨Z88,(R u96 Z1216 96),(R Z2325 u110 110),Z3773⟩,⟨(R u65 Z434 65),(R u96 Z1537 96),(R u37 (R u21 Z2710 21) 37),(R Z3955 u78 78)⟩,⟨(R (R Z644 u5 5) u15 15),Z1813,(R u121 Z3143 121),Z4109⟩,⟨Z969,Z2049,Z3505,Z969⟩⟩,⟨⟨Z152,(R u57 Z1251 57),Z2385,Z3833⟩,⟨Z488,(R u79 Z1591 79),(R u114 Z2797 114),Z4004⟩,⟨Z795,(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),(R Z4130 u60 60)⟩,⟨(R Z1036 u92 92),Z2158,Z3566,(R Z1036 u92 92)⟩⟩,⟨⟨Z180,(R (R Z1337 u92 92) u122 122),(R u79 Z2427 79),Z3882⟩,⟨(R u79 Z539 79),(R u101 (R u65 Z1704 65) 101),Z2856,Z4032⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1932 101),Z3317,(R Z4156 u60 60)⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),Z3645,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2267,Z3724⟩,⟨(R u79 Z335 79),(R u85 Z1488 85),(R Z2619 u59 59),(R Z3937 u60 60)⟩,⟨(R Z586 u28 28),Z1775,(R u121 Z2942 121),Z4089⟩,⟨Z936,Z2016,Z3436,Z936⟩⟩,⟨⟨(R u65 Z116 65),Z1221,(R u46 Z2339 46),Z3789⟩,⟨(R u65 Z443 65),Z1553,(R u101 (R u85 Z2736 85) 101),(R Z3960 u78 78)⟩,⟨(R u46 Z684 46),(R Z1840 u44 44),Z3158,Z4113⟩,⟨Z980,(R u57 Z2067 57),Z3512,Z980⟩⟩,⟨⟨Z158,(R u121 Z1274 121),Z2394,Z3861⟩,⟨Z500,(R u79 Z1598 79),Z2811,Z4009⟩,⟨(R u96 (R u79 Z809 79) 96),(R u101 Z1892 101),(R u128 Z3296 128),Z4136⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2168 u110 110) u122 122),Z3572,(R (R Z1040 u92 92) u116 116)⟩⟩,⟨⟨Z184,Z1341,(R u128 Z2467 128),Z3886⟩,⟨(R u79 Z544 79),Z1727,(R Z2883 u64 64),Z4041⟩,⟨Z883,(R u101 Z1941 101),Z3322,(R Z4162 u60 60)⟩,⟨(R u85 Z1106 85),(R Z2222 u123 123),Z3656,(R u85 Z1106 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1112 85),Z2255,Z3665⟩,⟨Z189,(R (R Z1366 u28 28) u59 59),(R u121 (R u114 Z2516 114) 121),(R Z3918 u78 78)⟩,⟨(R u79 Z550 79),(R u114 Z1754 114),(R u128 Z2900 128),Z4054⟩,⟨(R Z906 u50 50),(R u37 Z1974 37),Z3331,Z4167⟩⟩,⟨⟨(R u65 Z64 65),Z1189,Z2273,Z3758⟩,⟨Z401,Z1507,(R (R Z2644 u116 116) u123 123),(R Z3944 u78 78)⟩,⟨Z600,Z1798,(R u57 Z3106 57),Z4099⟩,⟨Z945,Z2028,Z3456,Z945⟩⟩,⟨⟨(R u65 Z129 65),(R u96 Z1228 96),(R u46 Z2345 46),Z3826⟩,⟨Z462,(R u96 Z1580 96),Z2767,Z3992⟩,⟨(R u79 Z773 79),Z1853,(R (R Z3209 u110 110) u122 122),Z4120⟩,⟨Z988,(R u121 Z2100 121),Z3521,Z988⟩⟩,⟨⟨Z173,(R (R Z1311 u28 28) u58 58),Z2413,Z3875⟩,⟨Z515,(R u37 (R u1 Z1666 1) 37),Z2823,Z4014⟩,⟨(R u96 Z822 96),(R u101 (R Z1904 u69 69) 101),(R u128 (R u96 Z3303 96) 128),Z4149⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3608,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1133 21),Z2260,Z3680⟩,⟨Z286,(R (R Z1391 u92 92) u123 123),(R (R u114 Z2592 114) u122 122),Z3929⟩,⟨(R u79 Z556 79),(R u114 Z1758 114),(R u57 Z2926 57),(R Z4062 u60 60)⟩,⟨(R u114 Z924 114),(R u101 Z1987 101),Z3341,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1203 u32 32),(R u37 Z2296 37),Z3763⟩,⟨Z405,(R u96 Z1527 96),Z2654,(R Z3951 u78 78)⟩,⟨(R Z616 u92 92),Z1809,(R u121 Z3132 121),Z4105⟩,⟨Z962,Z2043,Z3491,Z962⟩⟩,⟨⟨Z149,(R u57 Z1242 57),(R u46 Z2351 46),Z3830⟩,⟨Z475,(R u96 Z1586 96),(R u114 Z2791 114),Z3999⟩,⟨Z788,(R Z1867 u116 116),(R (R Z3232 u59 59) u64 64),Z4124⟩,⟨(R Z1014 u28 28),Z2117,Z3545,(R Z1014 u28 28)⟩⟩,⟨⟨Z177,Z1319,(R u79 Z2421 79),Z3879⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),Z2849,Z4024⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u128 (R u96 Z3309 96) 128),Z4153⟩,⟨(R u85 Z1068 85),Z2198,Z3632,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1157 85),Z2264,Z3719⟩,⟨(R u79 Z331 79),(R u21 Z1467 21),(R Z2615 u59 59),Z3934⟩,⟨Z565,Z1771,(R u121 Z2939 121),Z4083⟩,⟨(R u114 Z928 114),(R u101 Z1998 101),Z3432,(R u114 Z928 114)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1217 96),(R u46 Z2332 46),Z3784⟩,⟨(R u65 Z437 65),(R u96 Z1539 96),(R u37 (R u21 Z2716 21) 37),(R Z3957 u78 78)⟩,⟨(R u79 Z656 79),Z1814,(R u121 Z3144 121),Z4110⟩,⟨Z970,Z2052,Z3508,Z970⟩⟩,⟨⟨Z155,(R u121 Z1265 121),Z2387,Z3835⟩,⟨Z489,Z1592,(R u114 Z2798 114),Z4005⟩,⟨(R (R Z798 u15 15) u32 32),(R u101 Z1889 101),(R u128 Z3246 128),Z4131⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2164 u110 110) u122 122),Z3568,(R (R Z1037 u92 92) u116 116)⟩⟩,⟨⟨Z181,(R (R Z1338 u92 92) u122 122),Z2429,Z3883⟩,⟨Z541,Z1712,Z2859,Z4034⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),Z3318,(R Z4157 u60 60)⟩,⟨Z1102,(R Z2219 u123 123),Z3652,Z1102⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2268,Z3742⟩,⟨(R u79 Z343 79),(R u85 Z1493 85),Z2636,Z3938⟩,⟨(R (R Z588 u28 28) u44 44),Z1782,(R u121 Z2943 121),Z4095⟩,⟨Z941,Z2017,Z3437,Z941⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1222 96),(R u46 Z2341 46),Z3791⟩,⟨(R u65 Z447 65),Z1566,(R u101 (R u85 Z2742 85) 101),Z3983⟩,⟨(R u46 Z687 46),(R Z1842 u44 44),(R u46 Z3178 46),Z4114⟩,⟨Z981,(R u57 Z2076 57),Z3514,Z981⟩⟩,⟨⟨Z159,(R u121 Z1277 121),Z2399,Z3866⟩,⟨Z501,(R u128 (R u96 Z1636 96) 128),Z2812,Z4010⟩,⟨(R u96 (R u79 Z811 79) 96),(R u101 Z1894 101),(R u128 (R u96 Z3297 96) 128),Z4137⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2169 u110 110) u122 122),Z3574,(R (R Z1041 u92 92) u116 116)⟩⟩,⟨⟨Z185,Z1358,(R u128 Z2478 128),Z3907⟩,⟨(R u79 Z545 79),(R Z1737 u50 50),(R Z2884 u64 64),Z4046⟩,⟨Z894,(R Z1957 u110 110),Z3323,Z4163⟩,⟨(R u85 Z1107 85),Z2250,Z3658,(R u85 Z1107 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
