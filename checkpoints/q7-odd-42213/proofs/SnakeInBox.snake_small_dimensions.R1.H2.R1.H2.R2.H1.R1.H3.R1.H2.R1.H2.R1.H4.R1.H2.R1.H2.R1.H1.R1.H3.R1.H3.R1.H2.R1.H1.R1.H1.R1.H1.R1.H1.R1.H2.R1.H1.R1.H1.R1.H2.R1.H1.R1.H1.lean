import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2598879 : Store4 := (node (node (node (node (node (lf 155653) (lf 56630687883271) (lf 8523833435) (lf 155653)) (node (lf 5570224147) (lf 62128917192783) (lf 3309861) (lf 5570224147)) (node (lf 12148121765) (lf 16846119067) (lf 3309933) (lf 12148121765)) (node (lf 3959857203) (lf 13208337187768711561254) (lf 131954818023496) (lf 3959857203))) (node (node (lf 10000375941) (lf 57729259970569) (lf 1720444884832075870) (lf 10000375941)) (node (lf 46730922074117) (lf 132505178579089) (lf 3506485) (lf 46730922074117)) (node (lf 10920688686960707141640) (lf 123709890978005) (lf 3375485) (lf 10920688686960707141640)) (node (lf 1384601) (lf 16175177933) (lf 1384601) (lf 1384601))) (node (node (lf 1122313) (lf 14631420108) (lf 3162371) (lf 1122313)) (node (lf 14429659287) (lf 14430134419) (lf 3162443) (lf 14429659287)) (node (lf 3288703013) (lf 15101321435) (lf 131951059927056) (lf 3288703013)) (node (lf 68723570810925) (lf 140203773452495) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 110512261177481) (lf 5436465223) (lf 3293449) (lf 110512261177481)) (node (lf 999887088542466190) (lf 1540282755446259734) (lf 3539287) (lf 999887088542466190)) (node (lf 11879702695) (lf 193520556802128) (lf 1474612) (lf 11879702695)) (node (lf 1459208065542299652) (lf 1085498367919390896) (lf 1459208065542299652) (lf 1459208065542299652)))) (node (node (node (lf 1204359) (lf 113812943986823) (lf 17114816699) (lf 1204359)) (node (lf 12013723795) (lf 62128917192777) (lf 3424553) (lf 12013723795)) (node (lf 1368103) (lf 68725987057755) (lf 3342703) (lf 1368103)) (node (lf 102266662445202) (lf 130857387704486) (lf 126458065109076) (lf 102266662445202))) (node (node (lf 13221666949) (lf 12101532530700077023240) (lf 17114816751) (lf 13221666949)) (node (lf 117110136283283) (lf 8855446076609906966728) (lf 3408193) (lf 117110136283283)) (node (lf 11342766245) (lf 139103053717709) (lf 3473789) (lf 11342766245)) (node (lf 12550824091) (lf 15906480301) (lf 12550824091) (lf 12550824091))) (node (node (lf 40133852209157) (lf 7315529805) (lf 3227907) (lf 40133852209157)) (node (lf 13745439023113) (lf 1531274456545771540) (lf 3342667) (lf 13745439023113)) (node (lf 7315365933) (lf 140202699612375) (lf 1245208) (lf 7315365933)) (node (lf 1564735) (lf 1144046262788145326) (lf 1564735) (lf 1564735))) (node (node (lf 9887797121270329483268) (lf 7449731143) (lf 3293463) (lf 9887797121270329483268)) (node (lf 999903581216882830) (lf 122060220809366) (lf 3408225) (lf 999903581216882830)) (node (lf 16040452263) (lf 1013431976714698912) (lf 139650057355316) (lf 16040452263)) (node (lf 14295834821) (lf 811091) (lf 14295834821) (lf 14295834821)))) (node (node (node (lf 2483101701) (lf 127008023109831) (lf 1711436586065690716) (lf 2483101701)) (node (lf 1220629) (lf 101553901283135817486237712) (lf 3195179) (lf 1220629)) (node (lf 1324114368627269638) (lf 68725987057749) (lf 3457393) (lf 1324114368627269638)) (node (lf 1387137825643986964) (lf 57731273269289) (lf 131955757547606) (lf 1387137825643986964))) (node (node (lf 4764917767) (lf 936859236700815496) (lf 1148555359906676926) (lf 4764917767)) (node (lf 1237015) (lf 6107603027) (lf 3522881) (lf 1237015)) (node (lf 11342749833) (lf 69825498701915) (lf 3383707) (lf 11342749833)) (node (lf 8389107771) (lf 62129856897103) (lf 8389107771) (lf 8389107771))) (node (node (lf 40134926082057) (lf 14832771277) (lf 3318163) (lf 40134926082057)) (node (lf 10268893333) (lf 120960574963908) (lf 3391829) (lf 10268893333)) (node (lf 15906218149) (lf 17114587351) (lf 131951596797976) (lf 15906218149)) (node (lf 139650796044462) (lf 62129856716849) (lf 139650796044462) (lf 139650796044462))) (node (node (lf 927837190414786694) (lf 16040730831) (lf 3473689) (lf 927837190414786694)) (node (lf 1351717) (lf 6241869907) (lf 3514795) (lf 1351717)) (node (lf 7583703087) (lf 15839543492) (lf 1835104) (lf 7583703087)) (node (lf 14295801989) (lf 2056403) (lf 14295801989) (lf 14295801989)))) (node (node (node (lf 4630814725) (lf 1035941177416278150) (lf 16980599021) (lf 4630814725)) (node (lf 1677893637) (lf 123709085573265) (lf 3326251) (lf 1677893637)) (node (lf 95668787273862) (lf 8389402717) (lf 3252619) (lf 95668787273862)) (node (lf 12148056213) (lf 68727060930605) (lf 138554572243056) (lf 12148056213))) (node (node (lf 13355835527) (lf 181425459019852) (lf 2072817) (lf 13355835527)) (node (lf 1252047976952643590) (lf 14430150867) (lf 3408201) (lf 1252047976952643590)) (node (lf 1433773) (lf 69825364451415) (lf 92368640737296) (lf 1433773)) (node (lf 8389107765) (lf 69826438291503) (lf 8389107765) (lf 8389107765))) (node (node (lf 110511187370119) (lf 13758931085) (lf 3449251) (lf 110511187370119)) (node (lf 119859250946194) (lf 1761367) (lf 3359063) (lf 119859250946194)) (node (lf 4228259887) (lf 1585320401457348688) (lf 109962437656616) (lf 4228259887)) (node (lf 21475328048) (lf 13577312605488242360368) (lf 21475328048) (lf 21475328048))) (node (node (lf 7674638247921714299016) (lf 13893165199) (lf 3391773) (lf 7674638247921714299016)) (node (lf 1315075283132653572) (lf 14832853147) (lf 3424615) (lf 1315075283132653572)) (node (lf 7583703081) (lf 1892455) (lf 2080894) (lf 7583703081)) (node (lf 56630687899719) (lf 2056315) (lf 56630687899719) (lf 56630687899719))))) (node (node (node (node (lf 141838207991812) (lf 12027736546106405347334) (lf 8523833403) (lf 141838207991812)) (node (lf 10134659219) (lf 53331750395977) (lf 3211559) (lf 10134659219)) (node (lf 11611185285) (lf 9224371956933029675162) (lf 3342701) (lf 11611185285)) (node (lf 3557187603) (lf 127008828350631) (lf 138551887888456) (lf 3557187603))) (node (node (lf 11074117765) (lf 12101532530700077023300) (lf 1720444884832075838) (lf 11074117765)) (node (lf 46732801155093) (lf 132506252353737) (lf 3522869) (lf 46732801155093)) (node (lf 10920940892388331929636) (lf 139103053766869) (lf 3391869) (lf 10920940892388331929636)) (node (lf 12080971928) (lf 16175177901) (lf 12080971928) (lf 12080971928))) (node (node (lf 22541666164743) (lf 1679437) (lf 3187075) (lf 22541666164743)) (node (lf 14429642899) (lf 1744981) (lf 3195211) (lf 14429642899)) (node (lf 4094042157) (lf 123710025162959) (lf 139647641436176) (lf 4094042157)) (node (lf 8389107765) (lf 140203773452463) (lf 8389107765) (lf 8389107765))) (node (node (lf 6198790635083801870468) (lf 6376005711) (lf 3178765) (lf 6198790635083801870468)) (node (lf 999903581619568790) (lf 122609976631495) (lf 3211615) (lf 999903581619568790)) (node (lf 16040468655) (lf 15101321425) (lf 109963242962996) (lf 16040468655)) (node (lf 1459212463857246212) (lf 1007715) (lf 1459212463857246212) (lf 1459212463857246212)))) (node (node (node (lf 9798992004) (lf 127008023060679) (lf 16846119099) (lf 9798992004)) (node (lf 12013756563) (lf 53331750363153) (lf 3457321) (lf 12013756563)) (node (lf 56628003282983) (lf 6510321755) (lf 3375473) (lf 56628003282983)) (node (lf 1482805) (lf 127008761233574) (lf 131955623329876) (lf 1482805))) (node (node (lf 13221798021) (lf 12101532530700077006856) (lf 17114816735) (lf 13221798021)) (node (lf 117108257235077) (lf 8855378520966094717072) (lf 3440961) (lf 117108257235077)) (node (lf 11879653543) (lf 1135030266232520908) (lf 3506557) (lf 11879653543)) (node (lf 16845856923) (lf 1135039063399170220) (lf 16845856923) (lf 16845856923))) (node (node (lf 22541666230281) (lf 5167947789) (lf 3252619) (lf 22541666230281)) (node (lf 153933305790484) (lf 1531270608053633044) (lf 3178833) (lf 153933305790484)) (node (lf 11879686309) (lf 14967070935) (lf 109961363914776) (lf 11879686309)) (node (lf 8523341883) (lf 1144045712428351662) (lf 8523341883) (lf 8523341883))) (node (node (lf 112161729912964) (lf 7449862223) (lf 3375385) (lf 112161729912964)) (node (lf 10805780625) (lf 118211594469526) (lf 3440993) (lf 10805780625)) (node (lf 16040452239) (lf 1859683) (lf 1638472) (lf 16040452239)) (node (lf 117111478853765) (lf 811059) (lf 117111478853765) (lf 117111478853765)))) (node (node (node (lf 4630585349) (lf 127007486173319) (lf 1711436586065690684) (lf 4630585349)) (node (lf 1677893651) (lf 123709085573321) (lf 3244331) (lf 1677893651)) (node (lf 127005338443943) (lf 6510321749) (lf 3482023) (lf 127005338443943)) (node (lf 1387141674136010772) (lf 62129453998121) (lf 139652339056726) (lf 1387141674136010772))) (node (node (lf 10134560903) (lf 110514207752328) (lf 2089213) (lf 10134560903)) (node (lf 47830433718291) (lf 5704933395) (lf 3547567) (lf 47830433718291)) (node (lf 792726454291169416) (lf 53332690001999) (lf 3408255) (lf 792726454291169416)) (node (lf 68723570860085) (lf 62129856897071) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 79791760605864921497911300) (lf 15906513101) (lf 3326211) (lf 79791760605864921497911300)) (node (lf 10805780631) (lf 120960574963860) (lf 3424597) (lf 10805780631)) (node (lf 15906218125) (lf 9371954918371161194702) (lf 139648178307096) (lf 15906218125)) (node (lf 175926021685296) (lf 62129722695761) (lf 175926021685296) (lf 175926021685296))) (node (node (lf 1187857) (lf 14027448463) (lf 3490073) (lf 1187857)) (node (lf 29140078370853) (lf 6376087579) (lf 3539297) (lf 29140078370853)) (node (lf 3288703017) (lf 15839543460) (lf 1884262) (lf 3288703017)) (node (lf 954875284611965060) (lf 1859795) (lf 954875284611965060) (lf 954875284611965060)))) (node (node (node (lf 10000343173) (lf 1035945575865442438) (lf 16980599005) (lf 10000343173)) (node (lf 3556974613) (lf 123709085556937) (lf 3375413) (lf 3556974613)) (node (lf 1035923583082487942) (lf 68725718556749) (lf 3449251) (lf 1035923583082487942)) (node (lf 846776247694688404) (lf 1639371844329504812) (lf 139654083887216) (lf 846776247694688404))) (node (node (lf 11208417415) (lf 1695949) (lf 2072801) (lf 11208417415)) (node (lf 10268893331) (lf 14698586323) (lf 3424585) (lf 10268893331)) (node (lf 1532077) (lf 69825364418639) (lf 1179664) (lf 1532077)) (node (lf 499757) (lf 13503521126143398363182) (lf 499757) (lf 499757))) (node (node (lf 110512261111943) (lf 15906611405) (lf 3514795) (lf 110512261111943)) (node (lf 1279055281267048460) (lf 1540282755446358086) (lf 3424599) (lf 1279055281267048460)) (node (lf 7449485359) (lf 1585320401457348688) (lf 117659019165736) (lf 7449485359)) (node (lf 1613893) (lf 13577312604388730732592) (lf 1613893) (lf 1613893))) (node (node (lf 7674638256168252850312) (lf 16040845519) (lf 3440925) (lf 7674638256168252850312)) (node (lf 11611218085) (lf 14967070931) (lf 3457383) (lf 11611218085)) (node (lf 62125695639569) (lf 61029808136231) (lf 117661166649416) (lf 62125695639569)) (node (lf 47833655336967) (lf 8523849851) (lf 47833655336967) (lf 47833655336967))))) (node (node (node (node (lf 1106053) (lf 118211393167559) (lf 16980599003) (lf 1106053)) (node (lf 10403094675) (lf 62127843418185) (lf 3309863) (lf 10403094675)) (node (lf 12148056197) (lf 1810525) (lf 3211631) (lf 12148056197)) (node (lf 12148170899) (lf 131407143297191) (lf 139651399532616) (lf 12148170899))) (node (node (lf 13221601413) (lf 12101424440460528091144) (lf 1720444884831944766) (lf 13221601413)) (node (lf 5704687637) (lf 123709085524113) (lf 3277119) (lf 5704687637)) (node (lf 10920940892388331929608) (lf 123709890928845) (lf 3416479) (lf 10920940892388331929608)) (node (lf 4228358203) (lf 16980484301) (lf 4228358203) (lf 4228358203))) (node (node (lf 40133852209159) (lf 5436448837) (lf 3195139) (lf 40133852209159)) (node (lf 14429642887) (lf 51132995510293) (lf 3244363) (lf 14429642887)) (node (lf 7315267629) (lf 15101321431) (lf 92369177608216) (lf 7315267629)) (node (lf 8389107757) (lf 131407143362735) (lf 8389107757) (lf 8389107757))) (node (node (lf 7379454317793297612932) (lf 7449747535) (lf 3211543) (lf 7379454317793297612932)) (node (lf 999903581619568782) (lf 122609976533143) (lf 3318163) (lf 999903581619568782)) (node (lf 12819226791) (lf 15101305041) (lf 123157382692916) (lf 12819226791)) (node (lf 117111747322053) (lf 1007699) (lf 117111747322053) (lf 117111747322053)))) (node (node (node (lf 872488965) (lf 118210990497927) (lf 1144052860663316666) (lf 872488965)) (node (lf 14161240211) (lf 62128917192721) (lf 3506473) (lf 14161240211)) (node (lf 56627600613383) (lf 68725718605909) (lf 3408241) (lf 56627600613383)) (node (lf 1387141674136125476) (lf 62129454243913) (lf 138552693194836) (lf 1387141674136125476))) (node (node (lf 1543577607) (lf 110514274869385) (lf 17114718431) (lf 1543577607)) (node (lf 117110136283269) (lf 1728595) (lf 3473729) (lf 117110136283269)) (node (lf 11342766217) (lf 1826911) (lf 3539325) (lf 11342766217)) (node (lf 4094124085) (lf 1957999) (lf 4094124085) (lf 4094124085))) (node (node (lf 40133852274697) (lf 7315628109) (lf 3260675) (lf 40133852274697)) (node (lf 153933305790472) (lf 12544200348022960848916) (lf 3293521) (lf 153933305790472)) (node (lf 11879686285) (lf 140202699579599) (lf 116558433779736) (lf 11879686285)) (node (lf 8523341871) (lf 1974385) (lf 8523341871) (lf 8523341871))) (node (node (lf 9731956871) (lf 14027448519) (lf 3408153) (lf 9731956871)) (node (lf 15100813465) (lf 122060220711062) (lf 3473761) (lf 15100813465)) (node (lf 1450033) (lf 1892579) (lf 1736788) (lf 1450033)) (node (lf 13490495621) (lf 679987) (lf 13490495621) (lf 13490495621)))) (node (node (node (lf 2483200005) (lf 127008023044231) (lf 1711436586065559612) (lf 2483200005)) (node (lf 29138736029715) (lf 132505178595529) (lf 3260715) (lf 29138736029715)) (node (lf 127004935774343) (lf 68725987057741) (lf 3506545) (lf 127004935774343)) (node (lf 12148170917) (lf 1941613) (lf 131956428636256) (lf 12148170917))) (node (node (lf 11208302727) (lf 114362699792520) (lf 2089201) (lf 11208302727)) (node (lf 47830433718279) (lf 6107619411) (lf 3178821) (lf 47830433718279)) (node (lf 385069) (lf 69825498701911) (lf 3441023) (lf 385069)) (node (lf 4094074925) (lf 69826572574767) (lf 4094074925) (lf 4094074925))) (node (node (lf 84122371432583) (lf 14832738501) (lf 3350935) (lf 84122371432583)) (node (lf 10805780629) (lf 117112082825364) (lf 3490133) (lf 10805780629)) (node (lf 1433647) (lf 1843297) (lf 98967321215016) (lf 1433647)) (node (lf 21475344444) (lf 62129722499121) (lf 21475344444) (lf 21475344444))) (node (node (lf 44533509398537) (lf 14966972615) (lf 3522841) (lf 44533509398537)) (node (lf 24741763391493) (lf 14967087323) (lf 3359079) (lf 24741763391493)) (node (lf 7583703085) (lf 15168209060) (lf 1966192) (lf 7583703085)) (node (lf 1630279) (lf 1728691) (lf 1630279) (lf 1630279)))) (node (node (node (lf 11074084997) (lf 1646665) (lf 16980484317) (lf 11074084997)) (node (lf 5704458261) (lf 132505178579145) (lf 3391797) (lf 5704458261)) (node (lf 1384489) (lf 8389369941) (lf 3187075) (lf 1384489)) (node (lf 1482921) (lf 1639378441399271468) (lf 139654889193596) (lf 1482921))) (node (node (lf 13355901063) (lf 1794253) (lf 1974497) (lf 13355901063)) (node (lf 118207768879251) (lf 14295916691) (lf 3457353) (lf 118207768879251)) (node (lf 1532079) (lf 12913288357382577635406) (lf 109960827043856) (lf 1532079)) (node (lf 8389107757) (lf 132507192058063) (lf 8389107757) (lf 8389107757))) (node (node (lf 110511187370117) (lf 14832738445) (lf 3547567) (lf 110511187370117)) (node (lf 1279072875734843412) (lf 1540282755446358038) (lf 3473751) (lf 1279072875734843412)) (node (lf 7449468967) (lf 193520556818524) (lf 131952670539816) (lf 7449468967)) (node (lf 46734412161093) (lf 16175194349) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 7674638256168252833928) (lf 1712209) (lf 3490077) (lf 7674638256168252833928)) (node (lf 12148088997) (lf 16846151899) (lf 3539303) (lf 12148088997)) (node (lf 7583703057) (lf 13208364209916567371846) (lf 123158724870216) (lf 7583703057)) (node (lf 56629748359175) (lf 8389615707) (lf 56629748359175) (lf 56629748359175))))) (node (node (node (node (lf 1204357) (lf 127007486189767) (lf 17114816731) (lf 1204357)) (node (lf 12013707411) (lf 62128917192781) (lf 3408169) (lf 12013707411)) (node (lf 810742502202318980) (lf 53332555817045) (lf 3285391) (lf 810742502202318980)) (node (lf 12550824083) (lf 130857387704518) (lf 123159530176596) (lf 12550824083))) (node (node (lf 11074183301) (lf 12101532526851584983048) (lf 1720444884026638398) (lf 11074183301)) (node (lf 117108257235091) (lf 132505178546321) (lf 3375425) (lf 117108257235091)) (node (lf 10920940892388331913224) (lf 139103322218709) (lf 3441021) (lf 10920940892388331913224)) (node (lf 4228341787) (lf 16980484269) (lf 4228341787) (lf 4228341787))) (node (node (lf 22541666164741) (lf 6241787981) (lf 3219847) (lf 22541666164741)) (node (lf 1253401) (lf 1531274456545771588) (lf 3293515) (lf 1253401)) (node (lf 4094009381) (lf 15101321423) (lf 98966247473176) (lf 4094009381)) (node (lf 138551150198956) (lf 1144046262788341966) (lf 138551150198956) (lf 138551150198956))) (node (node (lf 1155085) (lf 6375989319) (lf 3277079) (lf 1155085)) (node (lf 999903581619536014) (lf 122060220809414) (lf 3375457) (lf 999903581619536014)) (node (lf 11745419407) (lf 15101304993) (lf 131953475846196) (lf 11745419407)) (node (lf 13758963909) (lf 1007667) (lf 13758963909) (lf 13758963909)))) (node (node (node (lf 1409359877) (lf 127007083520135) (lf 2072701) (lf 1409359877)) (node (lf 7748434236364146507923) (lf 101553310987325458780586000) (lf 3162411) (lf 7748434236364146507923)) (node (lf 1324083581899038726) (lf 53332555767885) (lf 3441009) (lf 1324083581899038726)) (node (lf 1387141674136125460) (lf 62129454243881) (lf 139652204838996) (lf 1387141674136125460))) (node (node (lf 2617434119) (lf 114362699792580) (lf 17114718399) (lf 2617434119)) (node (lf 810731505810817156) (lf 5839167571) (lf 3506497) (lf 810731505810817156)) (node (lf 11879653541) (lf 53332690034775) (lf 3359103) (lf 11879653541)) (node (lf 499771) (lf 69826572574823) (lf 499771) (lf 499771))) (node (node (lf 40134926016521) (lf 14027432133) (lf 3293443) (lf 40134926016521)) (node (lf 153933305774088) (lf 1531274456545656852) (lf 3375445) (lf 153933305774088)) (node (lf 15906250925) (lf 14967038159) (lf 123155503644696) (lf 15906250925)) (node (lf 1432213954964701230) (lf 62129856946257) (lf 1432213954964701230) (lf 1432213954964701230))) (node (node (lf 13892722831) (lf 14966989007) (lf 3424537) (lf 13892722831)) (node (lf 15100813457) (lf 6376104027) (lf 3490145) (lf 15100813457)) (node (lf 3288719401) (lf 15906414757) (lf 1753174) (lf 3288719401)) (node (lf 14295867589) (lf 2056419) (lf 14295867589) (lf 14295867589)))) (node (node (node (lf 4630683653) (lf 963883583378350214) (lf 1711436585126035516) (lf 4630683653)) (node (lf 46730922074131) (lf 114912858284177) (lf 3309867) (lf 46730922074131)) (node (lf 127005338427527) (lf 6510321741) (lf 3539313) (lf 127005338427527)) (node (lf 12148170901) (lf 68727060930637) (lf 131956831289446) (lf 12148170901))) (node (node (lf 13355786375) (lf 114362699776136) (lf 2089185) (lf 13355786375)) (node (lf 1252013892092182534) (lf 5839151123) (lf 3293511) (lf 1252013892092182534)) (node (lf 163831125229612) (lf 69825498701903) (lf 3539327) (lf 163831125229612)) (node (lf 499765) (lf 69826438291535) (lf 499765) (lf 499765))) (node (node (lf 110510650499207) (lf 15906480325) (lf 3416479) (lf 110510650499207)) (node (lf 1270064576834265106) (lf 120960574849172) (lf 3539285) (lf 1270064576834265106)) (node (lf 3288719399) (lf 53332690051153) (lf 1376296) (lf 3288719399)) (node (lf 21475344432) (lf 13577312605488510992432) (lf 21475344432) (lf 21475344432))) (node (node (lf 7674566190327676371080) (lf 16040714439) (lf 3162395) (lf 7674566190327676371080)) (node (lf 29139809902597) (lf 16846135515) (lf 3408231) (lf 29139809902597)) (node (lf 3288670225) (lf 15839297700) (lf 2064508) (lf 3288670225)) (node (lf 47834058006599) (lf 137454121795762) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 13221568645) (lf 44535120453701) (lf 2089087) (lf 13221568645)) (node (lf 29138736029701) (lf 114912724066449) (lf 3424565) (lf 29138736029701)) (node (lf 22542605918217) (lf 8389369933) (lf 3219847) (lf 22542605918217)) (node (lf 1482905) (lf 16980517101) (lf 1482905) (lf 1482905))) (node (node (lf 13356032135) (lf 1794255) (lf 139654890127584) (lf 13356032135)) (node (lf 10268893319) (lf 14698602707) (lf 3490121) (lf 10268893319)) (node (lf 12483674284) (lf 123710025195735) (lf 117657408552976) (lf 12483674284)) (node (lf 1024061) (lf 132507192058031) (lf 1024061) (lf 1024061))) (node (node (lf 110511187435657) (lf 15906480269) (lf 3383707) (lf 110511187435657)) (node (lf 1279072875734794252) (lf 1540278906820018198) (lf 3490135) (lf 1279072875734794252)) (node (lf 7449600047) (lf 193520556818512) (lf 139649252048936) (lf 7449600047)) (node (lf 46734143692805) (lf 16175177937) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1812127763) (lf 53331750412361) (lf 3522845) (lf 1812127763)) (node (lf 11342749829) (lf 14698569883) (lf 3178861) (lf 11342749829)) (node (lf 1466419) (lf 13208364209916567371814) (lf 126457259802696) (lf 1466419)) (node (lf 56630687948871) (lf 8389615675) (lf 56630687948871) (lf 56630687948871))))))
set_option maxRecDepth 65536 in
private def p2598879 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb6a2cfc1f905b5 0x13aa2d0c1ff0666 0x169623785a38a36 0xb722d3c3fb0849) (w 0xf9421245a9855e 0x16402e800a8b57 0x117c26c82e08b5b 0xb9a2d7c0cd08d6)) (q (w 0x14c426c434d869a 0x16ce29285228b63 0xebc21145b589d2 0xb742d8846a8b6f) (w 0x16ee1f682dc8b73 0xba22dec2af0591 0x14c429745bf8182 0xd0c10282ec8b83))) (q (q (w 0x2b40f582d48b87 0x171e04d818e8b8b 0x11ea2e4c3ed036e 0x12a223dc49f0a36) (w 0x147c26145cb8a4a 0x173629884e68987 0x17461af85cf8a5e 0x13722e9c51b093d)) (q (w 0x134226ec4fb0a26 0x175627484fb8a4a 0xd6c2e6c5cd09b1 0x1766105838a8baf) (w 0x12bc2edc4f109dd 0x172c24e45dd86be 0x178628d84d28bbf 0x10822f1c34505d1)))) (q (q (q (w 0x79416845e587ca 0x17a610682ec8bcf 0x2da2f5c531094d 0x14c428545ed88ca) (w 0x11a22f8c4f50bdf 0x116c23e445188a2 0x125c27284c688d3 0x2a2f9c1370472)) (q (w 0x115424c45f58152 0xae41694499826e 0x16fe1a885be8bef 0x17e6119824f0469) (w 0x12822fdc5250939 0x17541b045fd89e2 0x180610682ea8bff 0x7622f5c5eb0a5d))) (q (q (w 0x17fc16746038bbe 0x181627884d48bff 0xc0a303c53109e9 0x125c09b4609880a) (w 0x17be2f7852e892f 0x182e17a82550481 0x13d622f84f506f9 0x37a306c5eb0b6d)) (q (w 0x174c293460f8632 0x70c20a818f0ba7 0x17d2308c09b0632 0x7bc12045f5815a) (w 0x8dc00e819a8c27 0xb5c1948251038e 0xaf4120800b03ca 0xfda30ac3f50576))))) (q (q (q (q (w 0x2c120818505ee 0xb5416981eb03ca 0x4e409e85f50c2a 0xb5a30ac19d0232) (w 0x16b40f2823704a2 0x79615d82bd0482 0x79430bc1e905a9 0x2ac053800a83cb)) (q (w 0xb520f2c1e50c33 0x182c169461b83e2 0x186630c860b85aa 0x4f417e842b0819) (w 0x2c056861a8c3b 0xba230fc2b90186 0x10c2310c2b90c32 0x188e1a885bf07e2))) (q (q (w 0x93c312c25306e1 0x67c2b042a98552 0xfda314c5490c4f 0x2f416981890836) (w 0x2f615c862101a2 0x148a068c4a703a9 0x18ae0ea841b8b96 0x18b624e8525090d)) (q (w 0x18be244851b0955 0x792301c6030319 0xdd20f2c03f040e 0xfb40c7463183d2) (w 0x18d6041800a8c67 0xeec11c84c30a09 0x6fc0ec4505839a 0x18e628d84da8c6f)))) (q (q (q (w 0x12ea31dc2db0a6a 0x18f627584bb8a36 0x19061af863f8452 0x124c28cc5190891) (w 0x76c1b846438006 0xdd40a883aa8c8b 0x146c244464786e2 0x1312325c50f0c93)) (q (w 0x146611c80030a32 0x193622b85230829 0xd84327c5b50829 0x194e19a82da8ca3) (w 0x12e232ac39506e1 0xdc232bc4d10a4a 0xe941b94659874a 0x114e22a84528cb7))) (q (q (w 0xb1a22ac03f0231 0x105c1f283950c8a 0x19162688523082a 0x137a32ec4e906b9) (w 0x6fc20b44df89e2 0x110c25a81e08cbf 0xbfe17f83f683c3 0x136422f84e706b9)) (q (w 0xabc331c2db0cc3 0xc441ae46658622 0xc4c05282c88ccf 0x195632a84108cd3) (w 0x902335c1db06e9 0xfec20a466d874a 0x16d62da83608cdf 0x752315c62b0829)))))) (q (q (q (q (q (w 0xd822efc18f0bbe 0x193c1ae46718512 0x58409581188c9f 0x76420d84128257) (w 0xe4c32046738372 0xcd40fa828900a2 0x19de1cc84128ceb 0x12fe24684f1097d)) (q (w 0xe4c14481250452 0x117423a467982f2 0x19ee05880cc88eb 0x149a33ec28d06bd) (w 0xf94164467f8bc2 0x149c26a8681882a 0x127c250845908b6 0x112c22480028d07))) (q (q (w 0x116426982c88893 0x10540c7852707da 0x1a160dc844b8d06 0x2c2068301011d) (w 0x6540cc810507ee 0x93c0f94195827a 0xe541b983e1020a 0x11b433d46878822)) (q (w 0x148c15f8457032a 0xe541d084110482 0x107c207837106ea 0xab4174419587f6) (w 0xd7416380b1065a 0x11b427484d3019a 0x148c293845708b2 0x1440ca81db0d0e)))) (q (q (q (w 0x4640d185570ad6 0x65618882c307f6 0x462156c02b020d 0x103c21f819502c2) (w 0x1a120cac355083e 0x1264284467b8146 0x9f41ca83e08a13 0xe1401f81948d0b)) (q (w 0x1524108820b0706 0x1a1e0ce8560832b 0xc441fd867b032a 0x13fc1cd41958a92) (w 0xe6e11c84c10886 0x12261b085a30911 0x8961b0863d0449 0x8a2089c113027d))) (q (q (w 0x128a27fc2890726 0x190c09b445d88ba 0x168e09e81188947 0x61411e83f7081a) (w 0xac00581f30582 0x18f601f837106e6 0xa2c244c4890241 0x14433c854102ee)) (q (w 0x12c14684888a83 0x15042c0853d02f2 0xa2402682248913 0x12242ac855d0a72) (w 0x4fc0b3816100f2 0xfdc31e8409086a 0xb040c2824f04b2 0x40400581f300ca))))) (q (q (q (q (w 0x76c01580f101fa 0x4240fa837106e6 0xa242ae424f807e 0x1e424483610ab2) (w 0x97c129816702c2 0x10d420483ab027e 0x2c404744898212 0xc0406780cd0122)) (q (w 0x13fc2cd83a10482 0x12242c2855f00a2 0x115c23684b909d2 0xfdc1fc84110a46) (w 0x2c03282c1030a 0x7d40788101020a 0x1961ca840f007e 0x1442a1828b0449))) (q (q (w 0xf7c2c2855f00f2 0x59c0b083ab086a 0x7c01281190272 0xdd40ed825703e6) (w 0x7d4127819d00ca 0x63a032c40f007e 0x4061f3808f8d06 0x61633d81b90146)) (q (w 0xf9432a42258622 0x13442ff82c903b6 0xd8427484570a46 0x159c144809d0622) (w 0x8942b18569086a 0x15241c1819500ca 0xc44108820b0586 0x656144822280cb)))) (q (q (q (w 0x89a111c493026d 0x131411c424f80a2 0x122620d84168517 0x1442249c3e50829) (w 0x131627684b98a26 0x144621984350b31 0x14442ce84390b35 0x14e602886788a23)) (q (w 0x14f624e852508d9 0x7d42b585390ae9 0x82c21c81290aae 0x6422a0c5490212) (w 0x10e42ba45438146 0x167619682e88ac7 0x11c425ec5130979 0x22e04581888c7b))) (q (q (w 0x17fa321c63d019d 0x14e42ab46558cd6 0xc4c04e86548cd7 0x15042a483830512) (w 0x14432184fe8a83 0x33c2d2836089ff 0x19561d383728c87 0x158c2a0820b0ad5)) (q (w 0x158e27d846c8a83 0x19ee22184410005 0x19603285410aed 0x11c42a0c5130915) (w 0xc0f084408d07 0x1106189835c83c3 0xd82332c3350cc9 0x121c274812307a6))))))) (q (q (q (q (q (q (w 0x155c268817908ae 0x76c07880fd058e 0xc441ca837106e6 0x27416440fd8aea) (w 0xabc293845909a6 0xe0c2b080fd0cbe 0x10d408482af0622 0x8940fa86650af2)) (q (w 0x115c196865c81fb 0x15dc07e856e8247 0x11ba07ec54900ca 0x121e25583d38a36) (w 0x1984329465d8196 0xabc1898579066a 0x15bc07e843303ea 0xabc329406580ca))) (q (q (w 0x7642e584d081fb 0x33a268c1b70cd2 0x1942b645cb8092 0x198619a856e8cbf) (w 0x954332c3230481 0x1992344c2d505a6 0xa416886658652 0xba434480830016)) (q (w 0x1a2e01f82110572 0xba2330c32d0cc2 0x14e42bd468d8572 0xd7a2adc5910ab6) (w 0x12a427481d907a2 0x1724210849d08ae 0x1364297865307ca 0xe0c318452f836e)))) (q (q (q (w 0x2e403f80da8d1f 0x90c231846500d2 0x12441208443088e 0x5d409b834b091e) (w 0xb402681cb039a 0x33c0ea81d90022 0x11bc25781930196 0x116422d8479093a)) (q (w 0x13a427584ef08ae 0x6dc04d828906be 0x15ac2ba82110d16 0x10e4330856f0ac2) (w 0x14ba06dc1290d1e 0xa241af84e708be 0x36c2b0856b0aea 0x7d40d181290d1e))) (q (q (w 0x152432f86610872 0x110e219857881b7 0x81c30a40db81b6 0x157c29c8585088f) (w 0x4240fa8511033a 0xfc219840f0706 0xe0c01f844688cb 0x85c15c8688888f)) (q (w 0x15ac33a857488df 0x4240fa811d0ab6 0x10e4223846f0422 0x36c232803f0bea) (w 0x1562232c5490cbe 0x7d42ae84470cd6 0x36c232819d0212 0x36e2a484390cbe))))) (q (q (q (q (w 0xdd2232c32b05a5 0x36c0e3446f83e2 0xba20e3c13d0272 0x84415c860b0c3e) (w 0x2a23cc03f0bea 0xfd415e819b0056 0xfc2fa82d305ae 0xd5406d832b038e)) (q (w 0x11e410b823f0476 0x67408c803f088e 0x196032856d007e 0x1a120cdc09f019d) (w 0x7641af841302da 0x71e25384e70a42 0x32c1ae80b10b39 0x148c22b846d09d2))) (q (q (w 0x6e404d8319082a 0x15da1fac2b90aee 0x36c2a483f507f6 0xfb430843f58cbe) (w 0x10fa223c4d90ca6 0x107c23cc355079a 0x117c223448f81b6 0x123c2ba81b9038e)) (q (w 0x15dc1fd856f066a 0x15241c281f507ea 0xf9c20a41c781b6 0x127429183f5831e) (w 0xd84274844788ae 0x15ac144809b0632 0x15dc0dc8575040e 0x72425481d488bf)))) (q (q (q (w 0xfe424e843108ae 0x26c0dc8611031e 0x19c03c853a87f3 0x10403a816d04fa) (w 0x33c0ec83610c1e 0x11b425484e908fa 0x148c295845708b6 0x48c24e40758632)) (q (w 0x26c0dc818f07f2 0x147423b41238632 0xbcc03480d708c6 0x3740088175050e) (w 0xd841ae81930c1e 0x11f403980cf03b2 0x11b425484e9093e 0x116422d816700e2))) (q (q (w 0x149c295807508ae 0x60c0c084150a46 0x26c18c812307ce 0x10d42ba845f0372) (w 0xe1401f85770af2 0x1a60e380db0a92 0x1c623985fd031d 0x1ce17085cd06bd)) (q (w 0x8da03ac63d0199 0xbf41a940d783d2 0xb4206dc2750856 0x1a42b0412383d2) (w 0x12841fa406580ca 0x189c03240698a56 0xbce075807a838f 0xdc21fcc04f0cf1)))))) (q (q (q (q (q (w 0xe9432d82ad855a 0x41c0f983748857 0x10141fb8189000e 0x902202c42b0482) (w 0x10ac2028457857e 0x46409c813d017a 0xe0c01f82110342 0x2f60e3818b00ca)) (q (w 0x14ea202c1a100c9 0x19e4020804f05e6 0x9b40fa85750ad6 0x155c0b0843904f2) (w 0x19408484050232 0x2f601f80bd042e 0x163c0bc82af09a1 0x586288855f0b26))) (q (q (w 0x19a2179c20b0add 0x3f426c8531099e 0x7d4179856d055e 0x68421981e502c2) (w 0x1940e380bd0416 0x2341fb40bd8aee 0x294047408d81b2 0xb0406c408f8386)) (q (w 0x3a42b782e9057e 0x46409e816702ca 0xcd406cc03f0342 0x23a0b0c065065a) (w 0xb8c30e83f702fe 0xfc0d0811901b2 0x3662b78311081e 0x9940af85090775)))) (q (q (q (w 0x169c0a483cf0366 0x104420a83590842 0x146c29084e70a6a 0x3f426c84db0a62) (w 0x58406c831107f6 0x1941c181f506f2 0x103404640d9817a 0x23418082fe811b)) (q (w 0x594074808b011b 0x68408c813d02ce 0x15b2074c18b007e 0x18642b640fd8c42) (w 0xfc07e835305f6 0xe0c074827506aa 0x36405e840f00ca 0x3940c4808c81b3))) (q (q (w 0x4f40b381650176 0x103c0d080d30232 0x6a41fb408d8316 0xfc04640d38356) (w 0x36405e80650706 0x6240d085a2811b 0xd4c17d80bb07ee 0xfc172827501b6)) (q (w 0xd541c180d9011a 0x104a046c18b00ca 0x15e206cc3990382 0x13c4034408d811a) (w 0x36e33480a509aa 0x39620b83d503b1 0xcf411c84c309c5 0x76c26982c70562))))) (q (q (q (q (w 0x17c29382370a36 0xa342bd853f01ca 0x9f413182870512 0x13a4188835d06c2) (w 0x6e432285250952 0x36a02fc3110b22 0x17c0dc82af0622 0x194046841f086a)) (q (w 0x76202fc0bd0706 0xd8427784f1095e 0x3960bb81d881b7 0x10403d80d508c9) (w 0x9b41fc86790a76 0x101c10b856b0476 0x59421881e507e2 0x15d408c855702ce))) (q (q (w 0x4240d0812b0ada 0xd541c2803f03ea 0x10d405e840f00ca 0x15b205ec05f011a) (w 0x9d410b805f03ca 0x17e032803f017a 0x68408c81650c45 0xe14046805f007e)) (q (w 0x33a02fc1c700ca 0x494245851308e2 0xea408340658726 0x2f632e81d8811b) (w 0x3a62bc84370ae1 0xae416a40fd80be 0x23e18e808e8257 0x57e0e1831d0895)))) (q (q (q (w 0x16f40b0c67f0829 0x5960e180a5063a 0x492032c05100c9 0x584164416780a2) (w 0x5de1fd831d02c3 0xf620d5c3af0841 0xe2a0e0c4210bde 0xcfc17341c786da)) (q (w 0x9dc1e441e5857e 0xb8e1f48380858f 0xb961eb85f106f9 0x702179c3e306f9) (w 0xebc2c441c187f6 0xdc1c542fb8b16 0xc06229800285ff 0x8d219ec5eb084d))) (q (q (w 0xebc1eb420f841e 0xe0e25984b086a7 0xeee04e82af02ed 0xb4a1e7c51b09f1) (w 0x79c1b843d5864e 0xdb41c343f18742 0x10160df857687f3 0x57a045c1a90115)) (q (w 0x113c001415f814a 0x101e22280028353 0x4da001c44d0005 0x130411c4137892a) (w 0x10ae2638238881b 0x11ca11cc4c90471 0x12cc23f444589e2 0x103628e840c889b)))))))) (q (q (q (q (q (q (q (w 0xa203c51f080d 0x141c09b40038a0e 0x113e2728460826f 0x1332229c4e5096d) (w 0x13940d4445989ca 0x10ae272842a8353 0x3dc0c181810945 0x35a22dc193031e)) (q (w 0x111c25442a38546 0x6dc18e81d908bf 0xac428c4461814a 0xa2411544638566) (w 0xc4c04e85fe88cb 0x33c2b182ce88e7 0x11f6189809d08ef 0x128a080c1010895))) (q (q (w 0xf5a225c10b021a 0x8e223fc395075a 0x33a245c281050e 0x5e40ec448f8132) (w 0x2e400184668923 0x10ac280839c8007 0x1256198835c88cf 0x1b40054307860e)) (q (w 0x12561858494893b 0x179a24fc2090461 0x24c0d443298652 0x12c614383608947) (w 0x17a2259c0510199 0xc441b044b7818a 0x130e06286008983 0x1052263c34f05d9)))) (q (q (q (w 0x56c21144c987fe 0x103426544cd82b2 0x50c20b42918522 0x13260d884c8881b) (w 0xdf2018c0310701 0xc2133c26704d6 0x24c224402f805e 0x82c1c340318516)) (q (w 0x9ae02882288127 0xcdc1af82650841 0x25c04082c88997 0x10360a2840c8103) (w 0x133e0678683024d 0x108a268c3e30995 0x95419544038806 0x5cc24b44d385aa))) (q (q (w 0x12940e744d582de 0x129631f8360839f 0x75226cc10d0701 0x33a26dc3d30956) (w 0xcf40eb4487890e 0x10962e08424867b 0x89a271c23f0655 0xfec32744e583b6)) (q (w 0xc640df862a89df 0xcdc198842a89e3 0xcdc198828a89f3 0x10c613b84308a03) (w 0x33c283c5a506bd 0x144618885768a13 0x1712289c2050481 0x12240ec451b8572))))) (q (q (q (q (w 0x762244c1bd0732 0x15c11a451d8836 0x5a408c4057841a 0x8d2106c38b070e) (w 0x7c117451f84de 0x2a416a4523846a 0x14be2ea82c88a4b 0x18340eb453186ba)) (q (w 0xb04005453987f6 0xd742e784208a7f 0x156e1fd84208ab3 0xf222aec3cf0955) (w 0x7d4173455f84e2 0x99e133835e8ac7 0x99c132826106f9 0x99e1a482e684cb))) (q (q (w 0x107c1c380fd0711 0x15ee0dc841281fb 0x534010825d00d5 0x178a010c07700f6) (w 0xd417f406b8182 0x5a41c2811a80f7 0x9d410c403f807e 0x13141b0411b85d2)) (q (w 0x16d420b414d87b2 0xb8e171859e84bb 0x17e1c3805f0711 0xbaa17fc36d06e1) (w 0x7a416b43858572 0x164e0fc82e08b23 0xdf22cec36d00bd 0x76c16844dd89ba)))) (q (q (q (w 0x169e15c82d08b47 0x10360de840d03b1 0xb4a2dac36d07ed 0x1102014c2d10052) (w 0xae42df4441866a 0x9ce13980e68b7b 0x41a2e6c0a5031d 0x11740c745cf82a2)) (q (w 0xba413a82ea8bab 0x63c23d80dc8bc7 0xb4c12a82d488f7 0x134e26982d284ab) (w 0x4ce078816d0265 0xba20b6c32505ad 0xae42f3c2e7007a 0xbb413784568bd3))) (q (q (w 0xec11a85f905d6 0xae41944035806a 0x115e1a284b6846b 0x185a0a9c1530755) (w 0xdb41ba44b7857a 0x17c60f4822e8bdf 0x179a2fcc1bd0ced 0x5e41ec45fd857e)) (q (w 0x182e03080d68c03 0x82c0e380350419 0xcb41af403586da 0x81414a85f08c1b) (w 0x184610c82e68be3 0xba230ac1e90b4d 0xba230cc2bf0696 0xfcc1b8461f857e)))))) (q (q (q (q (q (w 0xdd42e783708c43 0x29c25b45cf87e6 0x12de0dc81d4814f 0xbb417482150a7d) (w 0xe040ae810e8a7f 0xfec2ac410f86fa 0xa6c120415d8622 0x65c0c442938526)) (q (w 0xafc1334197810e 0x80e130820284cf 0xa6e18c81bf0c9d 0xb7226dc4db0195) (w 0x12c06745e58bca 0x188e15c86168097 0x1082049c36d0125 0x8da315c3fb066a))) (q (q (w 0x12c231ec37104a6 0x97c0a9430f861e 0x97e11d84e282a7 0x128a244c1750911) (w 0x2cc16f40998132 0x582251c1f9056e 0xdf20b0c3e707da 0x7e416f44b183f2)) (q (w 0x138e21483f685bf 0xbb231fc5d10355 0x14fa019c033006e 0xbb600383450186) (w 0x100620083390841 0x191619c833b0be5 0x91e1af824706b9 0x52e0a8814b07c1)))) (q (q (q (w 0x23a0a8c28907b1 0x17b20b2c16507ce 0x4dc0e743e1880e 0x45410a838a826f) (w 0xccc197828a839f 0xc7405283f48517 0x17321fac5b30bf6 0x77428c45cd836e)) (q (w 0x17b632581268a33 0x1842325c3fb0b6d 0x17ca308c5e90572 0xab41b9464f8732) (w 0x196e15c806a855b 0x197619382b90051 0x197e0d681b50931 0x16c42e085ab0b3d))) (q (q (w 0x6040c1844a8cc3 0x140622485008cd7 0x49a171c1f905c5 0x181c171467580a2) (w 0x181c25842e38b62 0xd7c31f84e707c6 0xcd41d78289071a 0x167c1f484b08c7f)) (q (w 0x18ac29a8639079e 0x121c0ec4677866a 0x18ee31d81aa890f 0x14d41f483cf0961) (w 0x7e41d781ab0c76 0x7643178126879f 0x192c2f581d28963 0x17ae01c82188a6b))))) (q (q (q (q (w 0xede19b83b70841 0xa201c1cb0805 0x144115462f8102 0x2cc05a83008c97) (w 0x19fe1fd81aa8cf3 0x1a0e0e681cb092d 0x6ac1bfc3e306fd 0x5241ed4685875e)) (q (w 0x17341f686688293 0x49a344c45d09f6 0x64a00ac00f002a 0x109a079c0f3036a) (w 0xe9c0834427876a 0x2740528546874f 0x3ec1d183728a8f 0xbe017810e8747))) (q (q (w 0x125a087c3e70319 0x1052345c1ad036a 0x2942b0410f821e 0x1a4618985648d1f) (w 0x8e2349c09d0a91 0xc1c123867904c2 0x98619a80a106be 0x74a28cc1df0a31)) (q (w 0x13141ec4695899a 0x16a413082da898b 0x98615784df0bb6 0xabc22083130a5d) (w 0x137e07d86548883 0xbca1dfc3bf0711 0x2ec00542f3875e 0x14be1cb864e8177)))) (q (q (q (w 0x191a295c52b0821 0x79c1bb464f83e6 0x44c1df43a18742 0x73434a43bf827e) (w 0x1a562dd818e8cab 0x110205dc0bf0175 0xc342f940bf814a 0x175c2cf430d8636)) (q (w 0xf8c26e431b8512 0xf8e1e781f90b3e 0x121a26ec28d06c1 0x7622cfc04d02fa) (w 0xebc1f145d782ea 0x1a5e0b481c687c7 0x71a34cc4b902a1 0x116a34dc1f50212))) (q (q (w 0xa04018445b81e6 0xd7c18783070086 0x138423a80a1019a 0xcd42d485b109ce) (w 0xdc41d383748063 0x7b40828374874f 0xee01d838a89c3 0x17ba1e1c3c30711)) (q (w 0x1a122d4c1ed01fe 0x64a342c6070b82 0x44c1e1453d8a7a 0x79c32c4113827e) (w 0xe061008380827f 0x15c20e8c13b03a1 0x15ca05fc43b017e 0xf0e1d683af0b3a))))))) (q (q (q (q (q (q (w 0x44205fc0bf0885 0x51c0908127071e 0x6a40e684850d06 0x2d406481d703b2) (w 0x28401884af091a 0xcd40bc8261012e 0xabc34885308063 0x15a421d8565066a)) (q (w 0xc431440c98866 0x10ec2b285670192 0x2fc2aa84330ad2 0x3cc2f940318872) (w 0x3260288486817f 0x1192088c1710d15 0x3e0078015097e 0x58200ac5dd03b1))) (q (q (w 0xe341e74121863a 0x9861c683e282c3 0x133a1e7c1c307e9 0x10ec2b843e380a2) (w 0x1106221844107eb 0xdcc25c847f0711 0x19407884710212 0x1441b683e3019e)) (q (w 0x165a1f1c1790726 0x1522232c3930722 0x1a4c220447f8342 0x121c0cf8030890f) (w 0xdb41e080fc8063 0xcf61da833c8783 0x11021dac37f0b6d 0x67401881a10a8e)))) (q (q (q (w 0x132c28240318062 0x14dc12385ab0842 0x32a210c3e509e6 0xcf424b44418b72) (w 0x2cc220433d8d06 0x6d419e4441856e 0xbc416d41ad835a 0x80e229842b0406)) (q (w 0xb720d6c1110359 0x10ac10182f1016a 0xb6e21d85868407 0x15f2178c43b0b29) (w 0x9c2c844538876 0x18c41b883a7083a 0xc42b683a783d2 0x1a6c032448786da))) (q (q (w 0x15d42b5817909fe 0xb6a243c4870872 0x139216dc36d074e 0xf8c178448d83ea) (w 0x121c16d84530872 0x154a16dc5570062 0x176c1af83350866 0xa241d683d90a2a)) (q (w 0x15442ce81790726 0x10ec2a584390a9e 0xb6c2a2854d074e 0xd7a16dc03106da) (w 0x169406542f1898a 0x11bc01382d687c7 0x4440eb445383e2 0x18c2088c68303aa))))) (q (q (q (q (w 0x6b42eb448786da 0x1241c181a90222 0xa241af850909e6 0xad41448420835b) (w 0x13cc19a82dd06be 0x12fe09484868843 0x19f413e860b0a75 0x64a262c57506be)) (q (w 0x1040db81d90266 0xe0c23a845d019e 0x15ac25f84c509e6 0xc42b680b5035a) (w 0x15e419a84410aea 0x6940a3833c8083 0x6441e88203031e 0xd7c1ae82690b56))) (q (q (w 0xb742dd82e1048e 0x170427984210bca 0x11ac23a85fb0b62 0xcd402080cb08da) (w 0x10cc21c85790aea 0xb6c1bc85610ae2 0x5d434140418876 0xdb407f846e8267)) (q (w 0x6bc0dd8496834b 0x75409981d8835b 0x4cc09a868a8267 0x6040c741118222) (w 0x1060208548826b 0x762101c2a5046d 0x5060da81930282 0x2d402281fb0b5d)))) (q (q (q (w 0x7ee1e18574836b 0x192a020c09b0081 0x72c26a42478726 0x1582134c1d903aa) (w 0x141c06640418082 0xe4c00b800e819b 0x5e0208548801f 0x64a020c06d00ed)) (q (w 0x185a036c1270c5a 0x1de1cf81e90c42 0xb6e19182bb05a1 0x1a52038c0710195) (w 0x11b423585fb0b62 0x14f406742dd8196 0x1d603a822885c3 0x15fa191c083015d))) (q (q (w 0xcf62328581071e 0xa0c1bcc31706c1 0x7340b781d6873f 0x5841f2826082df) (w 0x986143837882c3 0x66a143c047091d 0x5cc0ec4379808e 0x19ec25a41bb8376)) (q (w 0xd74185848a87a3 0xebc200442186be 0x27c04a83008883 0x93e0fc824e812b) (w 0x8ba180c0ab0b9d 0x8da232c237006e 0x2642e5448b8262 0x101e2418485080e)))))) (q (q (q (q (q (w 0x26604c85cb0351 0x2d402182010b5d 0x120e0e585f28403 0xb9a242c2b90c35) (w 0xef41fc448f8572 0x125e31982c887f3 0x52a25ac0a30195 0x4e411d829d0796)) (q (w 0xb5c18082d08297 0xd1c13983688603 0xaac042849c84e7 0xda407180e705a6) (w 0x9cc30983410576 0x2160f881ef03d2 0xe54156813903a1 0x15cc2d9836d0af6))) (q (q (w 0x7240e985350952 0x155c0bc857907f6 0x3b4042830081c7 0x19ac1c78380810b) (w 0xdb403585730ade 0xb340ed837507e6 0xfac1f680f101ee 0x17340c9845b01e6)) (q (w 0x74c302845d039a 0x12a427b80690a5a 0xc741e7868f0cde 0x7c405d406b82f2) (w 0x19ba042c301010a 0x15b404283050a3a 0x15d40bc81b700d6 0x15d407185570aee)))) (q (q (q (w 0x15c421b843d0af2 0x6dc0cf81a10aee 0x11541c3406b8c4e 0x148c00540858712) (w 0x38e0f483768177 0x39e0b981bd0961 0x118a076c3090471 0xb3c164802d0026)) (q (w 0x15b20e4c0cb019e 0x129a0e8c56f0062 0xff429741f1884a 0x5e429a427387fe) (w 0x16c42e482de8557 0x32c236846b0bf6 0xacc16442df8136 0xd0619685628603))) (q (q (w 0x1a0a1a3c5db0c19 0x10dc163436989f2 0x7621c0c1c70712 0x2840d443cb82fa) (w 0x5a41e44097812e 0x179a0b4c38b070e 0x189432343cf867e 0x2ae05582d4884b)) (q (w 0x124222ac55d0921 0x16cc087441b8836 0xc7c2f9410f8bf6 0x33602880cc863f) (w 0x13a222dc1e90b9d 0x185a231c671021e 0x9fc039445b88b6 0x31400540738666))))) (q (q (q (q (w 0x9c16a40c58186 0x184a015c2b90056 0x14fc17582f504ea 0x9ec173449d8572) (w 0xec106427b870e 0xe1e15e85248077 0x184a0f1c24503c5 0x7ac05544b18696)) (q (w 0x185c1f983748157 0x92c0f041eb83d2 0xb3c040804300a2 0x32c14380cf01be) (w 0x27422284690c0a 0x27619a84ee8087 0x5b20f0c0830c45 0x14423e416d83de))) (q (q (w 0xa1e061800a8497 0x2ba062c0c50a7d 0xd3c258447d800a 0xba417e83f6869f) (w 0xfda041c083010e 0xb5417b849d0112 0xdb415c808305a6 0x2261f183608107)) (q (w 0x99e13385fd0431 0xbde02480450891 0x187a17ec2510655 0x16842f943e38182) (w 0x7a4289822e893b 0x82c34b44b1846a 0x1021e3c3c70792 0x854175404180aa)))) (q (q (q (w 0x7d4196864080ab 0x1a3225fc2eb05d2 0x1a32262c5e90c6a 0x11f2143c5e9050e) (w 0x78c113447d8012 0x13142fb41e38452 0x19a2113c2b90052 0x13cc22e80a50c66)) (q (w 0x7ca114c4e909f6 0x17ba012c02504b2 0x4b4098838b045a 0x934215422d86da) (w 0x104c20a833b0d06 0x14b4200855b0846 0xfec24d845d0b82 0x85c13a8430849b))) (q (q (w 0x9d6237800a84b3 0x9d613a81050015 0x4da064c1790191 0x1e20bac17102ea) (w 0x482037c06f0532 0xdc2047c08f014a 0xa661d481218c26 0xe2e15d847d05a9)) (q (w 0x184c090808d0bdd 0xa7411b408d86da 0x56412485f28753 0x13240ec81d5082e) (w 0x10240894401881a 0xd2c1f143ef87de 0xf3e15f83ce8697 0x93a13dc21104f5))))))))) (q (q (q (q (q (q (q (q (w 0x70c047424f8722 0xe061b68380811f 0x1052039c1f700e5 0x8ba177c3fd05de) (w 0x17c10383c50abe 0xf160e185c6840f 0x904323821307f1 0xe1c12d82bb0016)) (q (w 0x84e1b682d705aa 0x1aa111c2f70445 0xf440f142f786aa 0xd4e1c7835283c7) (w 0xf4615d83210245 0x83411d80050c9d 0x108211dc36d02d2 0xacc28c428b8516))) (q (q (w 0xac616782c90562 0x17ba1f1c3450189 0x42407881c7091a 0x12ec32481250cea) (w 0x3d4073410980a2 0x6fc18c80da81cf 0x13a41f2864c81b7 0x96612c820c81eb)) (q (w 0xeb430081090a1d 0xe4c0bc82890b3a 0x9fc0fb864087f3 0xcbc15a866283ef) (w 0xff61d9814c856b 0x8aa1afc27f06bd 0xe8c1df422b8092 0x17aa204c36d0816)))) (q (q (q (w 0x9b4120427984f2 0x7a42c1440b84a6 0x17cc0b8839a881b 0x6ae17981aa8827) (w 0x187a179c3110591 0x82411744178692 0x108e00d800a8413 0x85c113815f0ad9)) (q (w 0x5a41b182a506ca 0x14ec077806f00fa 0x4b429683830796 0xfec1c0857b022a) (w 0x15d409c8579087e 0x53c1ca83a302a6 0x15dc0dc80fb06e6 0x6742b0836d09be))) (q (q (w 0xb4c182825c80df 0x16d42b581970512 0x8942b686310576 0x3f421485710482) (w 0x6e403784370782 0x15dc2ba839504ae 0x137c1d185ef06e6 0x11fc1b6813b01f6)) (q (w 0xeaa037c19d0ac2 0xdb42f7837303de 0x89c23e821680fb 0x94c12d823705ae) (w 0x8942b6836f0756 0xc0a077c5610aee 0x15ac0698463060a 0xdc409081e90576))))) (q (q (q (q (w 0x4a409881c701de 0x6e42b6807d01e2 0x10b42b88577044a 0xf041f7811301fa) (w 0x6841b684370866 0x1bc0ce856108fe 0x9342b740d38aea 0x187429682270bf2)) (q (w 0x65c0c985b508ba 0xc8415d82d30122 0x4f41d680f10aea 0x71c1b68389058e) (w 0x15840dc843f0252 0x15e42bb83fb033a 0x174c0c940ef81a6 0x5b41ca80910af6))) (q (q (w 0xfec07782410242 0x15842bb843f0372 0x3c40698579033a 0x4a41c481c704ee) (w 0x19b409040ef86da 0x15bc0e7800b0106 0xe2413b80ef002e 0x6841b68129038e)) (q (w 0xfda077c1a5033a 0xae42fb800b010e 0x107400b856f039e 0x3bc1b9807d0832) (w 0x6740d0836d034a 0x147c173401780de 0x8b410583c70582 0xdb40e781f30016)))) (q (q (q (w 0x15ac1448472810f 0x15c402f80870b52 0x95c1d5843b03a2 0xdb42f7837303b6) (w 0x34c2ba806f08fe 0x1282043c0170ada 0x22c0c88609068e 0x107412083f702fe)) (q (w 0x22e2b083a50832 0x13434584f90a11 0x90c03c853b0b3e 0x22c1b881f3004a) (w 0x15ac15482c10512 0x15c40e785d90016 0x15d423f843b03a2 0x15b40d085470af2))) (q (q (w 0x3c40ce8561002e 0x9dc097813101fe 0x71c163816b02aa 0x21c094838901a6) (w 0xf8c2b7402586da 0x117429685f9049a 0x10fc0dc83fb0326 0xe241d680250aee)) (q (w 0x21c07880ff0252 0x15e400b856d0a8e 0x6841b6857501a6 0x15ba00bc19d0ac2) (w 0x126c10a85c10c56 0x5fc0c3818d0016 0x102415d81c707ee 0x4840d280f10252)))))) (q (q (q (q (q (w 0xf741de856d06e6 0x6e402f8225075a 0xefc2bc85770ae2 0x5c21a8439087a) (w 0x67423f856100de 0x41c03e401786da 0x136047856c804b 0x902037c5770ac2)) (q (w 0x2412c407d8532 0x191c27181e90312 0x4ec03e823d0576 0x26217842906da) (w 0x941d5825b08a5 0xf040378009055a 0xdb402f8017087e 0xc6408740098ae2))) (q (q (w 0xdcc31580f10a66 0x2421a83dd0af2 0x15c402f83ad0372 0x15dc2b0856f06da) (w 0x9603581a28013 0x2600b800906aa 0x15e4202869302ed 0xabc0cf8577086e)) (q (w 0x1ae2b780090ada 0x10142488043095d 0x15b403585710622 0x18a42bb80170aae) (w 0x10e2ba80090316 0x13840cc821305fd 0x1ae1b6848703d2 0x18a408484ab0c6d)))) (q (q (q (w 0x155c1c981790316 0x10c035856b002e 0x10e00485770aea 0x66416982bb0241) (w 0x5741b983050ada 0xeb41ee83bd0ab2 0x15c41fd833500be 0x10c21a843d0af2)) (q (w 0x15dc1b6856f0012 0x85401d80548013 0x184c1c3808c8077 0x9ec00580830482) (w 0xdb400b82b90076 0xec015846e8077 0x4641c0402b86da 0xeac1fc81390ae2))) (q (q (w 0x17bc12b85570aea 0x62c314836d06e6 0x5c00480350ad6 0xf7402f85708077) (w 0x138a021c36d087a 0x4ec04283c90312 0x10c1d5803b0272 0xdcc12b8241057e)) (q (w 0x83410880070bde 0x2400b836d000a 0x544087850c800f 0x15c40bc81b90622) (w 0xac2b685770702 0x15d41c9856101e2 0x41408182ad0086 0xd42b58557000e))))) (q (q (q (q (w 0x83401f83ad0012 0xee00b836d000a 0x5ec02785ed07ad 0x58c0b580790a76) (w 0x7407883ad0076 0x15d41c983950046 0x2401a856b0aae 0xab402183ab04a6)) (q (w 0x4141b680170206 0x17c0124023800e 0xdb400381050046 0xbb40054007802e) (w 0xe242b881170047 0x241b6805f010a 0x10fa012c007002e 0x10b4062403b85ee))) (q (q (w 0xfe0048025000e 0x8ec21f82150045 0xf34003802b007e 0x1e00b8009006a) (w 0x18a2011c24b0aad 0xdc40ed8023011e 0x15d421e83dd0ae2 0xac2b68025000e)) (q (w 0x15dc00480350ad6 0x18a2003c01706da 0xfe428b850d0d12 0xd42b5839302a2) (w 0x155c0bc82c303a2 0x10e42ba83c3002e 0x10cc2bc843b0ae2 0xa241784009800e)))) (q (q (q (w 0x62c1d3856b0726 0x155c0bc836d0c52 0x10e42ba83c3002e 0x15b4015856f066a) (w 0x15e421d85710012 0x902011c0070866 0x4fc103802585b6 0x10cc21c836d03d2)) (q (w 0x15b4003843b0ae2 0xfe401140098012 0x15d42b880090ad6 0x155c00384390876) (w 0x8942a44007802e 0x5e32b82ce8013 0x8e0b7868b04d1 0x15442cc82250b15))) (q (q (w 0xd60de84988057 0x2c4066834100e9 0xfe1448051097e 0x131a00ac17d0029) (w 0x3ac02040438182 0x13e03d820e8083 0x15602585a509b9 0x17e16080c305d1)) (q (w 0x1ae2ba83cb0a75 0x7a41e88293046d 0x79c24583a080df 0xd3c1134079853a) (w 0x1f630985a680f7 0x10a041c3e50ab1 0xbbc2004043840a 0x21e18482b4810b))))))) (q (q (q (q (q (q (w 0x1272045c33306bd 0x7641f6818102b2 0x63c0a08309096e 0x17ec22385b1095e) (w 0x6e4236846b088a 0x23e0dc8100811b 0x11b40468315088d 0x8fc1a48266811b)) (q (w 0x31633080d08187 0x6dc27883e70bbd 0x34604d8140819b 0x34e26b852d0d01) (w 0x3ae0b881a7026d 0xe0c244863703aa 0x3be0df844d01ba 0x1582057c18b015d))) (q (q (w 0x2b42b040a98152 0x3ee0cc8560815b 0x41a07ec18b0345 0x17142b040ff8316) (w 0x40e28d85608203 0x1582082c5f50ac1 0x62c191410789c2 0x44e1c385608213)) (q (w 0xe2a08ac2750ac1 0x62c23e41178316 0x4860c5845a8233 0x4416583ed0a85) (w 0x1c2c440118026 0x4a622f84908027 0x41408a83f30c2d 0x44c1178237006e)))) (q (q (q (w 0x41619a8684806f 0xa6a01ac1b10069 0x464211411587ca 0x48c0378591057a) (w 0x9040f085c280df 0x4b630a83250642 0x185c11880330845 0x144c1a182b903d2)) (q (w 0xc9419082410526 0x15da019c12d0c2a 0x13ec24b40318062 0x102c1b8412d8bf6) (w 0x5ec178412f8466 0x4ee1d786008273 0x7540b781bb0905 0x5060e18576827b))) (q (q (w 0x35e05385ad01ad 0x53e0e18319088d 0xaec1f981e9025d 0x35e06b80a70b5a) (w 0xc94149849f0481 0x16409181e907a2 0x35c05580a70016 0xbe406a80e0825f)) (q (w 0xf401c824105ea 0x29c005861704da 0x35c09182510156 0x29c00580590466) (w 0x8dc0f480d70156 0x7a4053800b00b2 0x38a01cc0d70156 0x6c03183df0262))))) (q (q (q (q (w 0xa5412082bb0c2e 0x8cc1178251054e 0x9201ec03903d2 0x962f881e9046a) (w 0x9c11b83df06ed 0x9e31181e90036 0xe4013810905d1 0x3fa013c2b90c46)) (q (w 0xe8421a814b00f2 0xbf41d08237003a 0x9401382f50656 0xf40f480330416) (w 0x10f421c825e804b 0xf401280070436 0xfc4151832a804b 0x1dc09083f300b6))) (q (q (w 0x1408c81170c2e 0x1601c81e9004a 0xfcc15e8453015d 0x7a400282d105ae) (w 0xa5410440058072 0x44c00540258482 0x1192013c1e9000a 0x402012c025053a)) (q (w 0x9a01ec10707e6 0x1401e81e9004a 0xf7c07d8376804b 0x2c23282bb0c2e) (w 0x14089803d004a 0xaec120400583d2 0x9e23383da804b 0x188c08180a90015)))) (q (q (q (w 0xf441498036807b 0x14b406c405983d2 0x16e1fd845d049a 0x862031c1cd084d) (w 0xdfa03bc1e5079e 0xc203cc4cd02ae 0x8fc03b40a782ca 0x3bc0694077800e)) (q (w 0xb3c12281c88153 0x98c0dc80848157 0xde40d48022810b 0x181c2e083b48047) (w 0x6c09540af875e 0x34e288856c8037 0xb8206ac3130ad9 0x14c204fc09f008e))) (q (q (w 0x1a6423840838106 0x13fc03280cf06f6 0x35e0bc838f00a2 0x15aa06cc63f0ae5) (w 0x5cc24c40398072 0x197c0ea81d90396 0xc6432840e182de 0x3be003861081c7)) (q (w 0xc207dc0070ae5 0xccc0fb41018776 0x1e60ad80788207 0x52083c3fb0ca9) (w 0x5142094015851a 0x4605080108227 0x155a050c1a10aad 0x1a1c2ab406180c2)))))) (q (q (q (q (q (w 0x3fe08e80fe822f 0x23207ec11d01f9 0x101c017408d8372 0x25c18081a8805f) (w 0x43400c81e2823b 0x19242518167024e 0x93c02881f90c72 0xbc06540198976)) (q (w 0x16c430383d30946 0xbe0fc84a70956 0x15bc2b985930ad5 0xcb40fa81aa8243) (w 0x9c402780ba8247 0x82c049836d078e 0x24e08d8384809f 0xea205dc14b01fd))) (q (q (w 0xae404940ff83ce 0x6e00f801a8127 0x4d200fc3af00b5 0x3dc036405b8366) (w 0x100c2254047808e 0x74c25385c1015e 0xebc1c781790d06 0x1114254802280db)) (q (w 0x1b407984a10bf6 0x5e41c780470352 0x11e0a181488047 0x10c06084170481) (w 0x16cc24982f280db 0x15c2057c31109f6 0xc4c2c740098012 0x49e144813a8237)))) (q (q (q (w 0x992095c0a10a91 0x13cc27e853709a2 0x46430a80928263 0xa405081098212) (w 0x1c06a82b90bee 0x1ec2d34119860a 0x34a09ac30500f7 0x4ee182840f00f6)) (q (w 0xf6c30083b108cd 0x12b42fd84b901e6 0x5e414484910952 0x9a0a1c391036e) (w 0x12b42fd84b901e6 0x1802013c1790952 0x12b401384b90762 0xc4c0094027871e))) (q (q (w 0x15b2009c30500f6 0x3ce18280910bee 0xc5c18581430819 0xc142cc858d0b4e) (w 0x50c0f48584828b 0x166c18b830b0b4e 0x2fa08dc3050236 0xa041ab80630806)) (q (w 0x12a401385c10bf6 0xc2c0db81d9094e 0x162c17d8179062e 0x514219811b026a) (w 0x1c09d811901e6 0x1632009c3130026 0xa4084402780f6 0xa600382b90bee))))) (q (q (q (q (w 0x4ec1828439004d 0x10e406940278026 0x4e00980270586 0x15b2013c1f103a9) (w 0x10ec2bb40638052 0xc74079c571017f 0x4c18280630213 0x1ee03d858680c7)) (q (w 0x1ee03d865b0ad9 0x1ea08cc43d0ae1 0x4c18280630212 0x9fc2e883b68027) (w 0xcfc1a1807c80c7 0x1f60ef822a80f7 0xdd41ca836b05c9 0x8dc0fa801d06ee))) (q (q (w 0x13d200ec1ed0a46 0x7941b5850b03ea 0x9f4149842507b2 0x88a084c1ed003a) (w 0x33c0ac81a700fe 0x34406e81d90112 0x46e0db809b03aa 0x44418784f906b9)) (q (w 0x111423a84af09e6 0x13ec27484dc826b 0x2e4000808100a6 0x6016844f08a2) (w 0x17ec27d80110c5d 0xb400081110952 0x28c09a80cf096a 0xd741cf83688003)))) (q (q (q (w 0x12bc27980d103aa 0x11b422284750bf6 0x1fc23d4011836e 0xb402480030306) (w 0x6dc00880cb019e 0x2141b040038136 0x16cc25784f306ba 0x46236844508ea)) (q (w 0xc1c12283370735 0xb3c208866706c2 0x11d427d85b309e6 0x1f2016c3fb08da) (w 0xd8200bc1df002e 0x17405d40538452 0x49202ec0ff0742 0x140203cc10b00f2))) (q (q (w 0x9ac1ad82b303fa 0x13ec25e84f30592 0x774236847108ea 0x5c0288477019e) (w 0xac41f484d8802f 0x9fc27d86070592 0x5c10f846d08d6 0x5e0288477019e)) (q (w 0xfb424080f90a85 0x12e4164811d008e 0x88422e84fb025a 0x13cc27484ed008a) (w 0x17fc338864303be 0xe0c08d40458512 0x1174226828908ea 0x1c2cb867109e6)))))))) (q (q (q (q (q (q (q (w 0x19942d18194808f 0x12ec1c285e303ea 0x19c404484eb0162 0x4c2b682b90512) (w 0x4c023809b071a 0x1160518044808f 0x10fc2ba8013008e 0x10cc023c54906aa)) (q (w 0x15dc0dc844680fb 0xd3203fc67109d2 0x76c309819503ea 0x12ec03f809105aa) (w 0xe3415c867109d6 0x15b203fc0070ae6 0x30c009807f008a 0x11603e8007008e))) (q (q (w 0xd44113825f01dd 0x1f402283550056 0x33a015c549008e 0x3f401540118022) (w 0x106c337402b8ad6 0xac1fa40458372 0x6c01084848057 0x1ac1b3836504f2)) (q (w 0x89c24785e90016 0x14b41a2805f0706 0x15e41fd81b9082a 0x6e2bb8007087e) (w 0xa412f835101dd 0x4c015801b086e 0x15dc0c2856c8037 0x6c01580130a92)))) (q (q (q (w 0xc9c03d84c48037 0xae42b883d50cba 0x1ec19282408043 0x28400d40298686) (w 0xe14091868c8057 0x142c06086070b82 0x1c2bc8573024e 0x14a023c007067a)) (q (w 0x11c2b68053836e 0x15da023c5710512 0x11c2bc843b008a 0x15d4009801b0056) (w 0x15b414480528057 0x15d421b85710b7a 0x15ac00d80130056 0x144c137848e8037))) (q (q (w 0x185416d86650962 0xae15c832903d2 0x15c401580010ad9 0x874009812b0886) (w 0x621f82d90036 0x14ec015c0610405 0x63c1f682cd03b6 0x11741c183cb0146)) (q (w 0x19bc29385e10a5a 0x15b421d85770372 0x401985490af2 0x62ba801b0026) (w 0x372019c4330aed 0x12a423481d901d6 0x26c066814f00d2 0xcc24481b9083e))))) (q (q (q (q (w 0x4c2a484370ae2 0x607e85750002 0xb042d681e70c79 0x1162df806d07e6) (w 0xbac0fa845506f9 0x90409f83f306d6 0xf0c06080430696 0x10fc0db838f0af2)) (q (w 0x11e2ba80f306aa 0x3ec023840f0075 0x6c00080450142 0xb6400185788003) (w 0x152421e85710ad6 0x15b400485768007 0x400980028013 0x22001c001086a))) (q (q (w 0x46421c8355000a 0x102001c0010006 0x14ec06f82a100ce 0x1a4254846901ca) (w 0x10e40db8577088e 0x178c12082550122 0x28400382b90126 0x23a004c34b0182)) (q (w 0x10e42bb856d014a 0x17412040098012 0x1c05080430696 0x400184350012) (w 0xcec31d40018026 0x25416e400383fe 0x260da80730472 0x136c05e818102e9)))) (q (q (q (w 0x2340cd401380e2 0x2433c80950092 0x18c0da83150472 0x6e41fd8335013a) (w 0x26c18c80108013 0x41c068831e8023 0x6e419c833b0cde 0x12bc23585c10b66)) (q (w 0x17ec04d805b088a 0x3d418d401b88da 0xb8a01dc28906b2 0xcd406240418722) (w 0x3dc26a86028087 0xadc05b83e108a2 0x8e2022c10d07da 0x3841cf84950116))) (q (q (w 0x198a023c4a709ce 0x38a024c319022a 0x44c1fe40538386 0xccc1ff8273072e) (w 0x362029c05304ba 0x15d4000856f000e 0x10cc2b8856b0af2 0x176000856e80b7)) (q (w 0xc6401d832f00a5 0x15dc0a08289071a 0x1c02e85750ae6 0xee2b8856b00b6) (w 0x27a029c3350af1 0x47c0c9405b81ee 0x11d422e8105019e 0x19e421084f309ce)))))) (q (q (q (q (q (w 0xe3c04d82dd00b6 0x13cc1f385d480b7 0x92033c35d0ab2 0x8dc168829f052e) (w 0x184033830503d2 0x6dc00a805b0a76 0x15e42b9856d075e 0x5600380310136)) (q (w 0x15b4012c0390a91 0x14c00a8031043a 0xcc2ba803b00ba 0x19e4224828a802b) (w 0xe613080b50166 0xc640e1809d0af1 0x183c006803880a7 0x13a423485750026))) (q (q (w 0x26c0a780690022 0x107c09583190386 0x3c40f5856c801b 0x118404884a9021e) (w 0x70c0bc81290922 0xec029800d0aea 0x15c402e80150632 0x4619d852e801b)) (q (w 0x4ca009c0bf0019 0x6c1f58099005e 0x7c0b08023078a 0x2cc1c6809b036e) (w 0x15e200ac2df016a 0x15ac00a801b886e 0x1c02e80130ae6 0x6aa00ac575001a)))) (q (q (q (w 0xe5c30385c10c8a 0x124433984a70732 0x7340e583fb02f2 0x7e400d81b70556) (w 0x2fc095833d01f6 0x542b7800d000e 0x562ba856b0002 0xac22384a900d5)) (q (w 0x31c03781e9060a 0x152200fc1c30136 0x54006801f025e 0x4042b6401f8026) (w 0x4ac21b81c30af2 0x4c006801f00ba 0x3409780fc803f 0x4c026801f002a))) (q (q (w 0x4e14b8240801b 0x5618a82830949 0x19fc220801106a5 0x148429485c10972) (w 0x7e19b80628023 0x15c2011c0050ad5 0xae02e8031044a 0x8c0fc80870011)) (q (w 0x15dc015856d0ae2 0x1740068439087a 0x3421a857901f6 0x8e21c85768013) (w 0xcd4024402b801a 0xbe000856f03f2 0xac01780a10aa5 0x194a015c00901f6))))) (q (q (q (q (w 0x16c40208121008a 0x6dc02180470396 0xcd40fc821d000e 0x3ec00080090ade) (w 0x3421a85790056 0x262b68009004a 0x242b8843d0019 0x4053856e8013)) (q (w 0xd7c21540018012 0x261cf849509f2 0x1992006c29f0025 0xc5407640138bc6) (w 0xae176804e804b 0x2600481ad0279 0x15d2017c0010c4d 0x130c01e403981b2))) (q (q (w 0xe7201dc0010572 0x408b403d850a 0x10e05684848083 0x22017c02f0a91) (w 0x4c403c8495073e 0x17042a084af09e6 0x11c422284750c0e 0x15aa004c39108d6)) (q (w 0x4c2fb40458076 0x33c25980910162 0xfc2cd85970012 0x10cc15c804500a2) (w 0x1c01d8439067a 0x1042bb802f0042 0x3409c853a8027 0xdc1c782db04fa)))) (q (q (q (w 0x15ac0fd857503d2 0x1c2b983350002 0xe2006c43b0ae2 0x10e40068571000e) (w 0x10ec009856f0082 0x362bb84430aee 0x18da009c0010085 0x17c005402182f2)) (q (w 0x1dc01482868017 0x24430c84d28053 0x2425980cf0162 0x15cc2b5857100a2) (w 0xec15c8007081e 0xec014800d0082 0x10d42bc40098026 0x15d2004c0090073))) (q (q (w 0xae42b58571007e 0x240148007067a 0x15bc01d80410026 0x402c4009805e) (w 0x9c07386828027 0x10ac11c8679006a 0x21c00a85af0772 0x14419a8677003e)) (q (w 0x4641fd839103f2 0x15ac01c80070ae6 0x104004800d000a 0x9f406d4005805e) (w 0x342b581e9006e 0x104002857502f2 0x19e401240018002 0x40c252800f00ea))))))) (q (q (q (q (q (w 0x1440fc80d70512 0x34000838f02f2 0x1c2b980410012 0x60028575005e) (w 0x15ac00c84ab0041 0xe3c00085710026 0xbc002857502f2 0x3416180410ae6)) (q (w 0x14aa000c009000e 0x2ac14886050492 0x71405740058096 0x26189846d005a) (w 0x38c19b83310009 0x1a4c202829b0012 0x31c21a857907f6 0x15b4020840f01a6))) (q (q (w 0xbc10e80230002 0x31c3498016800b 0x15cc1c8840f01a6 0xe4000856d000e) (w 0x8c002856b0082 0x15ba002c575005e 0x15c00540098062 0x9f429d832d003a)) (q (w 0x1a4c0a680550106 0x10cc2bc83c301aa 0x15b406385770012 0xe3c0bc802f0002) (w 0x1c2b980050082 0x103c23c8004801b 0x132409b400f801a 0xecc1c185b303ae)))) (q (q (q (w 0x13040a684f309d2 0xc44244838f02f2 0x1a4c20280a88027 0x103c188800f083e) (w 0x15b400280c7001a 0x91a006c02f0002 0x53428782c50976 0x42b683c3024e)) (q (w 0x35c0bc838d0512 0xbc00385730082 0x3e006856b000a 0x4c00780330af1) (w 0x15ac1448041001e 0x42b68573001a 0x15d2002c005000e 0x360028571087a))) (q (q (w 0x2a007c00501d1 0xd1422b843b0212 0xebc020838f02f2 0x15c420f802b0ae6) (w 0x3400783cd000a 0x180401e83528017 0x11c424c84b90a06 0x33c0858147035e)) (q (w 0x1a4c03280c9099e 0xebc0288393018e 0x1014064400f82f2 0x3c20780138d26) (w 0x15ac02080c7001a 0xbc000856d0016 0x3ec00285710036 0x25c23a804a8017))))) (q (q (q (w 0x191422082010a6e 0xc3420883970a5e 0x72c00885f90d06 0xc0bc8539039a) (w 0x14e2007c2af07f6 0xa3c0e0401582f2 0x116420883970c8a 0x442fc8683061a)) (q (w 0x3c00a81cd0396 0x15e41d783fb0006 0x15c400482af086e 0xbc0038573071e) (w 0x4005856d0ade 0x1040068179000a 0x1040e8800d0026 0x15b4005802f018e))) (w 0x2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2598879 : (runProg 5 (evenMask 217) (s2598879,get4 s2598879 0) p2598879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h58 h59 h64 h78 h79 h91 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u124 := (R (R (R Z4062 u27 27) u60 60) u91 91)
  have u128 := (R u124 (R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123) 124)
  have u92 := (R u124 (R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123) 124)
  have good : Claims4 f s2598879 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1785,(R u57 Z3117 57),(R u1 Z5 1)⟩,⟨(R u1 Z421 1),Z2019,Z3495,(R u1 Z421 1)⟩,⟨(R u114 Z927 114),(R u101 Z2322 101),Z3816,(R u114 Z927 114)⟩,⟨(R u57 Z1242 57),(R Z2618 u59 59),Z4110,(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z66 65),Z1834,(R (R Z3232 u59 59) u64 64),(R u65 Z66 65)⟩,⟨Z474,Z2053,Z3569,Z474⟩,⟨(R Z1010 u28 28),Z2356,Z3873,(R Z1010 u28 28)⟩,⟨(R u124 (R u92 Z1440 92) 124),(R u114 Z2791 114),(R u124 (R u92 Z1440 92) 124),(R u124 (R u92 Z1440 92) 124)⟩⟩,⟨⟨Z141,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3317,Z141⟩,⟨(R u79 Z545 79),(R u121 Z2106 121),Z3661,(R u79 Z545 79)⟩,⟨(R u21 Z1077 21),(R u79 Z2412 79),Z3914,(R u21 Z1077 21)⟩,⟨Z1518,Z2849,Z1518,Z1518⟩⟩,⟨⟨Z186,(R u37 Z1959 37),Z3357,Z186⟩,⟨(R u79 Z772 79),(R (R Z2195 u44 44) u59 59),Z3724,(R u79 Z772 79)⟩,⟨(R u85 Z1156 85),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z4034 u27 27) u91 91),(R u85 Z1156 85)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z2908 u116 116),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1798,(R u121 Z3144 121),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z2028,Z3510,(R u65 Z446 65)⟩,⟨Z936,Z2332,Z3825,Z936⟩,⟨(R (R Z1282 u81 81) u91 91),(R (R Z2642 u116 116) u123 123),Z4117,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1843 u44 44),(R u128 Z3239 128),(R u65 Z70 65)⟩,⟨Z495,Z2058,Z3615,Z495⟩,⟨(R u92 Z1017 92),Z2372,Z3877,(R u92 Z1017 92)⟩,⟨(R u85 Z1490 85),(R u114 Z2798 114),(R u85 Z1490 85),(R u85 Z1490 85)⟩⟩,⟨⟨Z156,(R u37 Z1908 37),Z3321,Z156⟩,⟨Z567,(R (R Z2140 u44 44) u58 58),Z3670,Z567⟩,⟨(R u21 Z1085 21),Z2420,(R (R Z3924 u27 27) u91 91),(R u21 Z1085 21)⟩,⟨Z1553,(R Z2856 u117 117),Z1553,Z1553⟩⟩,⟨⟨(R Z270 u5 5),(R u37 Z1970 37),Z3428,(R Z270 u5 5)⟩,⟨(R u79 Z776 79),(R (R Z2219 u108 108) u123 123),Z3759,(R u79 Z776 79)⟩,⟨(R u85 Z1168 85),(R Z2483 u108 108),Z4049,(R u85 Z1168 85)⟩,⟨(R u114 Z1752 114),(R u57 Z2926 57),(R u114 Z1752 114),(R u114 Z1752 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1808,(R (R Z3179 u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z459,Z2034,Z3519,Z459⟩,⟨(R (R Z962 u17 17) u27 27),Z2341,Z3829,(R (R Z962 u17 17) u27 27)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2657,Z4129,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1866 u108 108),(R Z3263 u123 123),(R u1 Z103 1)⟩,⟨Z512,(R u57 Z2070 57),Z3619,Z512⟩,⟨(R u92 Z1029 92),Z2385,Z3881,(R u92 Z1029 92)⟩,⟨(R u32 Z1504 32),Z2812,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨Z161,(R u101 Z1933 101),Z3326,Z161⟩,⟨(R u92 Z594 92),(R (R Z2164 u108 108) u122 122),Z3708,(R u92 Z594 92)⟩,⟨(R u85 Z1109 85),(R u79 Z2427 79),Z3936,(R u85 Z1109 85)⟩,⟨(R (R Z1601 u91 91) u96 96),Z2869,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩⟩,⟨⟨(R Z349 u69 69),(R u101 Z1987 101),Z3436,(R Z349 u69 69)⟩,⟨Z883,(R u37 Z2281 37),Z3763,Z883⟩,⟨(R u32 Z1191 32),(R (R (R u114 Z2588 114) u116 116) u122 122),(R (R Z4056 u27 27) u91 91),(R u32 Z1191 32)⟩,⟨(R u114 Z1758 114),(R u121 Z2940 121),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1814 u97 97),(R u128 Z3186 128),(R u1 Z45 1)⟩,⟨(R u14 Z470 14),Z2046,Z3525,(R u14 Z470 14)⟩,⟨(R (R Z983 u81 81) u91 91),(R u14 Z2345 14),Z3854,(R (R Z983 u81 81) u91 91)⟩,⟨(R u92 Z1328 92),Z2768,Z4163,(R u92 Z1328 92)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u128 (R u124 Z3301 124) 128),(R u65 Z127 65)⟩,⟨(R (R Z538 u15 15) u27 27),(R u121 Z2093 121),Z3653,(R (R Z538 u15 15) u27 27)⟩,⟨(R u85 Z1060 85),Z2394,Z3900,(R u85 Z1060 85)⟩,⟨(R u32 Z1513 32),Z2824,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨Z176,(R u101 Z1938 101),Z3333,Z176⟩,⟨(R (R Z669 u69 69) u78 78),Z2170,Z3716,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1131 21),(R (R Z2456 u44 44) u64 64),Z4022,(R u21 Z1131 21)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2884 u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z402,(R u101 Z1997 101),Z3452,Z402⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z2311 101),Z3787,(R (R Z906 u17 17) u50 50)⟩,⟨(R u32 Z1200 32),Z2594,(R (R Z4064 u27 27) u91 91),(R u32 Z1200 32)⟩,⟨Z1773,Z3105,Z1773,Z1773⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1788 u33 33),(R u57 Z3118 57),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z434 65),Z2022,Z3500,(R u65 Z434 65)⟩,⟨(R u114 Z928 114),Z2325,Z3817,(R u114 Z928 114)⟩,⟨(R u57 Z1245 57),Z2636,Z4112,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1839 u44 44),(R (R Z3233 u59 59) u64 64),(R u65 Z67 65)⟩,⟨Z475,Z2054,Z3570,Z475⟩,⟨(R Z1011 u28 28),Z2361,Z3874,(R Z1011 u28 28)⟩,⟨(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u114 Z2792 114),(R (R u92 (R Z1441 u91 91) 92) u96 96),(R (R u92 (R Z1441 u91 91) 92) u96 96)⟩⟩,⟨⟨Z149,Z1905,Z3318,Z149⟩,⟨(R u79 Z551 79),Z2117,Z3663,(R u79 Z551 79)⟩,⟨(R u21 Z1078 21),Z2413,Z3917,(R u21 Z1078 21)⟩,⟨(R u14 Z1519 14),Z2850,(R u14 Z1519 14),(R u14 Z1519 14)⟩⟩,⟨⟨Z188,(R u37 Z1960 37),Z3372,Z188⟩,⟨(R u79 Z773 79),Z2207,Z3752,(R u79 Z773 79)⟩,⟨(R u85 Z1159 85),(R u128 Z2469 128),Z4038,(R u85 Z1159 85)⟩,⟨(R (R Z1737 u33 33) u50 50),(R u57 Z2923 57),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1799,(R u121 Z3150 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u65 Z449 65),Z2029,Z3512,(R u65 Z449 65)⟩,⟨Z943,(R u14 Z2333 14),Z3826,Z943⟩,⟨Z1288,(R (R Z2644 u116 116) u123 123),Z4120,Z1288⟩⟩,⟨⟨(R u65 Z71 65),(R Z1844 u44 44),(R u128 Z3240 128),(R u65 Z71 65)⟩,⟨Z500,Z2060,Z3616,Z500⟩,⟨(R u92 Z1020 92),(R Z2379 u78 78),Z3878,(R u92 Z1020 92)⟩,⟨(R u85 Z1493 85),(R Z2803 u117 117),(R u85 Z1493 85),(R u85 Z1493 85)⟩⟩,⟨⟨Z158,(R u37 Z1912 37),Z3322,Z158⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z2141 u44 44) u58 58),Z3689,(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1103 85),(R u79 Z2421 79),Z3928,(R u85 Z1103 85)⟩,⟨(R u32 Z1557 32),(R Z2858 u117 117),(R u32 Z1557 32),(R u32 Z1557 32)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u37 Z1972 37),Z3432,(R (R Z298 u69 69) u78 78)⟩,⟨(R u79 Z808 79),(R (R Z2220 u108 108) u123 123),Z3760,(R u79 Z808 79)⟩,⟨(R u85 Z1171 85),Z2488,(R (R Z4053 u27 27) u91 91),(R u85 Z1171 85)⟩,⟨Z1753,(R u57 Z2927 57),Z1753,Z1753⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1810,(R (R Z3180 u58 58) u64 64),(R u1 Z39 1)⟩,⟨(R u14 Z460 14),Z2042,Z3521,(R u14 Z460 14)⟩,⟨Z969,(R u14 Z2342 14),Z3830,Z969⟩,⟨(R (R Z1314 u28 28) u58 58),Z2666,Z4132,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1868 u108 108) u116 116),(R u128 (R u124 Z3291 124) 128),(R u65 Z116 65)⟩,⟨Z516,(R u57 Z2074 57),Z3620,Z516⟩,⟨(R Z1038 u116 116),Z2387,Z3882,(R Z1038 u116 116)⟩,⟨Z1507,Z2813,Z1507,Z1507⟩⟩,⟨⟨Z164,(R u101 Z1934 101),Z3327,Z164⟩,⟨(R u92 Z597 92),(R (R Z2166 u108 108) u122 122),Z3710,(R u92 Z597 92)⟩,⟨(R u85 Z1112 85),Z2429,Z3939,(R u85 Z1112 85)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2871,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩⟩,⟨⟨Z353,(R u101 Z1988 101),Z3437,Z353⟩,⟨Z894,(R u37 Z2291 37),Z3764,Z894⟩,⟨(R u32 Z1193 32),(R (R (R u114 Z2589 114) u116 116) u122 122),(R (R Z4058 u27 27) u91 91),(R u32 Z1193 32)⟩,⟨(R Z1760 u97 97),(R u121 Z2942 121),(R Z1760 u97 97),(R Z1760 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1817 u97 97),(R u128 Z3187 128),(R u65 Z63 65)⟩,⟨(R u14 Z471 14),Z2048,Z3563,(R u14 Z471 14)⟩,⟨(R Z985 u81 81),Z2346,Z3861,(R Z985 u81 81)⟩,⟨(R Z1339 u122 122),(R (R Z2776 u50 50) u53 53),Z4164,(R Z1339 u122 122)⟩⟩,⟨⟨(R u65 Z128 65),(R u101 Z1889 101),(R u128 (R u124 Z3302 124) 128),(R u65 Z128 65)⟩,⟨(R u79 Z539 79),(R u121 Z2096 121),Z3654,(R u79 Z539 79)⟩,⟨(R u85 Z1062 85),Z2399,(R (R Z3902 u27 27) u91 91),(R u85 Z1062 85)⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z2829 u53 53),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩⟩,⟨⟨Z177,(R u101 Z1939 101),Z3337,Z177⟩,⟨(R (R u14 Z692 14) u16 16),(R (R Z2191 u44 44) u59 59),Z3719,(R (R u14 Z692 14) u16 16)⟩,⟨(R u21 Z1133 21),(R (R Z2457 u16 16) u44 44),Z4024,(R u21 Z1133 21)⟩,⟨Z1712,(R Z2885 u64 64),Z1712,Z1712⟩⟩,⟨⟨Z404,(R u101 Z1998 101),Z3454,Z404⟩,⟨(R u114 Z922 114),(R u101 Z2313 101),Z3789,(R u114 Z922 114)⟩,⟨Z1201,Z2613,Z4104,Z1201⟩,⟨Z1774,(R u57 Z3106 57),Z1774,Z1774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1796,(R u121 Z3137 121),(R u65 Z19 65)⟩,⟨(R u65 Z437 65),Z2023,Z3505,(R u65 Z437 65)⟩,⟨(R u114 Z929 114),Z2329,Z3820,(R u114 Z929 114)⟩,⟨(R u121 Z1271 121),Z2639,Z4113,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1840 u44 44),(R (R Z3234 u59 59) u64 64),(R u65 Z68 65)⟩,⟨(R u14 Z478 14),Z2055,Z3610,(R u14 Z478 14)⟩,⟨(R Z1014 u28 28),Z2366,Z3875,(R Z1014 u28 28)⟩,⟨(R u21 Z1449 21),(R u114 Z2796 114),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨Z150,(R u37 Z1906 37),Z3319,Z150⟩,⟨(R u79 Z556 79),Z2135,Z3665,(R u79 Z556 79)⟩,⟨(R u21 Z1080 21),(R u79 Z2415 79),Z3922,(R u21 Z1080 21)⟩,⟨(R u14 Z1520 14),Z2851,(R u14 Z1520 14),(R u14 Z1520 14)⟩⟩,⟨⟨Z191,(R u37 Z1961 37),Z3424,Z191⟩,⟨(R u79 Z774 79),Z2214,Z3756,(R u79 Z774 79)⟩,⟨(R u85 Z1166 85),(R u128 Z2475 128),Z4041,(R u85 Z1166 85)⟩,⟨Z1749,(R u57 Z2924 57),Z1749,Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1800,(R Z3155 u117 117),(R u1 Z36 1)⟩,⟨(R u65 Z450 65),Z2031,Z3514,(R u65 Z450 65)⟩,⟨Z946,Z2335,Z3827,Z946⟩,⟨(R (R Z1310 u28 28) u58 58),Z2653,Z4122,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z90 1),Z1848,(R u128 Z3245 128),(R u1 Z90 1)⟩,⟨Z505,Z2064,Z3617,Z505⟩,⟨(R u92 Z1023 92),Z2382,Z3879,(R u92 Z1023 92)⟩,⟨(R u32 Z1501 32),Z2806,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨Z159,(R u37 Z1913 37),Z3323,Z159⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z2142 u58 58),Z3694,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1105 85),Z2425,Z3929,(R u85 Z1105 85)⟩,⟨(R u32 Z1562 32),Z2859,(R u32 Z1562 32),(R u32 Z1562 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1985 101),Z3433,(R u79 Z331 79)⟩,⟨(R u79 Z810 79),(R (R Z2221 u108 108) u123 123),Z3761,(R u79 Z810 79)⟩,⟨Z1182,(R u121 (R u114 Z2516 114) 121),(R (R Z4054 u27 27) u91 91),Z1182⟩,⟨(R u114 Z1754 114),(R u57 Z2928 57),(R u114 Z1754 114),(R u114 Z1754 114)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1811,(R (R Z3181 u58 58) u64 64),(R u1 Z43 1)⟩,⟨Z462,Z2043,Z3522,Z462⟩,⟨Z972,Z2343,Z3831,Z972⟩,⟨(R u92 Z1316 92),Z2753,Z4137,(R u92 Z1316 92)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1869 u108 108) u116 116),(R u128 (R u124 Z3295 124) 128),(R u65 Z117 65)⟩,⟨Z521,(R u57 Z2076 57),Z3632,Z521⟩,⟨(R u21 Z1044 21),Z2388,Z3883,(R u21 Z1044 21)⟩,⟨(R u32 Z1511 32),Z2815,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z172,(R u101 Z1936 101),Z3328,Z172⟩,⟨(R u92 Z603 92),(R (R Z2167 u108 108) u122 122),Z3713,(R u92 Z603 92)⟩,⟨Z1129,Z2435,Z4017,Z1129⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2875,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z372,(R u101 Z1995 101),Z3439,Z372⟩,⟨Z895,(R u101 Z2304 101),Z3784,Z895⟩,⟨(R u32 Z1197 32),(R (R (R u114 Z2591 114) u116 116) u122 122),(R (R Z4061 u27 27) u91 91),(R u32 Z1197 32)⟩,⟨Z1765,(R u121 Z2944 121),Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1818,(R u128 Z3198 128),(R u65 Z64 65)⟩,⟨(R u14 Z472 14),Z2049,Z3564,(R u14 Z472 14)⟩,⟨Z989,(R u14 Z2348 14),Z3866,Z989⟩,⟨(R u124 (R u92 Z1435 92) 124),(R (R Z2778 u50 50) u53 53),Z4167,(R u124 (R u92 Z1435 92) 124)⟩⟩,⟨⟨(R u65 Z129 65),(R u101 Z1891 101),(R u128 (R u124 Z3307 124) 128),(R u65 Z129 65)⟩,⟨Z542,(R u121 Z2100 121),Z3656,Z542⟩,⟨(R u85 Z1066 85),(R Z2408 u15 15),Z3906,(R u85 Z1066 85)⟩,⟨(R u32 Z1515 32),Z2838,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨Z182,(R u101 Z1940 101),Z3339,Z182⟩,⟨(R (R u14 Z694 14) u16 16),(R (R Z2193 u44 44) u59 59),Z3721,(R (R u14 Z694 14) u16 16)⟩,⟨(R u21 Z1142 21),(R (R (R Z2458 u16 16) u44 44) u64 64),Z4030,(R u21 Z1142 21)⟩,⟨Z1723,(R u128 Z2887 128),Z1723,Z1723⟩⟩,⟨⟨Z405,Z2011,Z3456,Z405⟩,⟨(R u114 Z924 114),(R u101 Z2316 101),Z3792,(R u114 Z924 114)⟩,⟨(R u32 Z1202 32),(R Z2615 u59 59),Z4105,(R u32 Z1202 32)⟩,⟨Z1775,(R u57 Z3111 57),Z1775,Z1775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1797,(R u121 Z3143 121),(R u65 Z21 65)⟩,⟨(R u65 Z440 65),Z2025,Z3509,(R u65 Z440 65)⟩,⟨(R Z930 u81 81),Z2330,Z3823,(R Z930 u81 81)⟩,⟨(R u121 Z1280 121),(R (R Z2641 u116 116) u123 123),Z4115,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1842 u44 44),(R (R Z3236 u59 59) u64 64),(R u65 Z69 65)⟩,⟨Z489,Z2056,Z3614,Z489⟩,⟨(R Z1015 u28 28),Z2367,Z3876,(R Z1015 u28 28)⟩,⟨(R u21 Z1461 21),(R u114 Z2797 114),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z155,(R u37 Z1907 37),Z3320,Z155⟩,⟨Z565,(R (R Z2138 u44 44) u58 58),Z3668,Z565⟩,⟨(R u21 Z1081 21),(R u79 Z2417 79),Z3923,(R u21 Z1081 21)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z2853 u117 117),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩⟩,⟨⟨Z247,(R u37 Z1969 37),Z3427,Z247⟩,⟨(R u79 Z775 79),(R (R Z2217 u108 108) u123 123),Z3758,(R u79 Z775 79)⟩,⟨(R u85 Z1167 85),(R u128 Z2477 128),Z4046,(R u85 Z1167 85)⟩,⟨(R u114 Z1750 114),(R u57 Z2925 57),(R u114 Z1750 114),(R u114 Z1750 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1801,Z3158,(R u1 Z37 1)⟩,⟨Z455,Z2033,Z3517,Z455⟩,⟨(R (R Z957 u17 17) u27 27),Z2340,Z3828,(R (R Z957 u17 17) u27 27)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2654,Z4123,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1865 u108 108) u116 116),(R u128 Z3246 128),(R u1 Z102 1)⟩,⟨(R Z506 u78 78),(R u57 Z2067 57),Z3618,(R Z506 u78 78)⟩,⟨(R u92 Z1026 92),Z2383,Z3880,(R u92 Z1026 92)⟩,⟨(R u32 (R u14 Z1503 14) 32),Z2811,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩⟩,⟨⟨Z160,(R u101 Z1932 101),Z3325,Z160⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z2143 u44 44) u58 58),Z3707,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u85 Z1106 85),(R u79 Z2426 79),Z3931,(R u85 Z1106 85)⟩,⟨(R (R Z1579 u15 15) u27 27),Z2862,(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1986 101),Z3434,(R u79 Z335 79)⟩,⟨(R u79 Z812 79),(R u37 Z2278 37),Z3762,(R u79 Z812 79)⟩,⟨(R u32 Z1187 32),(R u114 Z2586 114),(R (R Z4055 u27 27) u91 91),(R u32 Z1187 32)⟩,⟨(R u114 Z1755 114),(R u121 Z2939 121),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1813 u97 97),(R (R Z3184 u58 58) u64 64),(R u1 Z44 1)⟩,⟨Z463,Z2044,Z3524,Z463⟩,⟨Z981,(R u14 Z2344 14),Z3832,Z981⟩,⟨(R u92 Z1317 92),Z2767,Z4150,(R u92 Z1317 92)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1870 u108 108) u116 116),(R u128 (R u124 Z3296 124) 128),(R u65 Z118 65)⟩,⟨(R (R Z533 u15 15) u27 27),(R u57 Z2080 57),Z3649,(R (R Z533 u15 15) u27 27)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2390,Z3886,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u32 (R u14 Z1512 14) 32),Z2823,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩⟩,⟨⟨Z174,(R u101 Z1937 101),Z3331,Z174⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z2169 u108 108) u122 122),Z3715,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1130 21),Z2437,(R (R Z4018 u27 27) u91 91),(R u21 Z1130 21)⟩,⟨(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2881 u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64)⟩⟩,⟨⟨Z401,(R u101 Z1996 101),Z3441,Z401⟩,⟨Z897,(R u101 Z2310 101),Z3786,Z897⟩,⟨(R u32 Z1199 32),(R (R (R u114 Z2593 114) u116 116) u122 122),(R (R Z4063 u27 27) u91 91),(R u32 Z1199 32)⟩,⟨Z1770,(R (R (R u121 Z2945 121) u122 122) u123 123),Z1770,Z1770⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1819,Z3211,(R u65 Z65 65)⟩,⟨Z473,Z2050,Z3566,Z473⟩,⟨Z992,(R u14 Z2349 14),Z3868,Z992⟩,⟨(R u124 (R u92 Z1436 92) 124),(R u114 Z2790 114),(R u124 (R u92 Z1436 92) 124),(R u124 (R u92 Z1436 92) 124)⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1895 101),(R u128 (R Z3314 u96 96) 128),(R u65 Z130 65)⟩,⟨(R u79 Z543 79),(R u121 Z2102 121),Z3658,(R u79 Z543 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2409,Z3908,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u32 (R u14 Z1516 14) 32),Z2839,(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩⟩,⟨⟨Z185,(R u101 Z1941 101),Z3341,Z185⟩,⟨(R (R u14 Z697 14) u16 16),(R (R Z2194 u44 44) u59 59),Z3722,(R (R u14 Z697 14) u16 16)⟩,⟨(R u21 Z1144 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z4033,(R u21 Z1144 21)⟩,⟨Z1727,(R u128 Z2899 128),Z1727,Z1727⟩⟩,⟨⟨(R u1 Z417 1),Z2016,Z3458,(R u1 Z417 1)⟩,⟨(R u114 Z925 114),(R u101 Z2320 101),Z3810,(R u114 Z925 114)⟩,⟨Z1235,(R Z2616 u59 59),Z4107,Z1235⟩,⟨Z1782,(R u57 Z3112 57),Z1782,Z1782⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2598879 ok2598879)
