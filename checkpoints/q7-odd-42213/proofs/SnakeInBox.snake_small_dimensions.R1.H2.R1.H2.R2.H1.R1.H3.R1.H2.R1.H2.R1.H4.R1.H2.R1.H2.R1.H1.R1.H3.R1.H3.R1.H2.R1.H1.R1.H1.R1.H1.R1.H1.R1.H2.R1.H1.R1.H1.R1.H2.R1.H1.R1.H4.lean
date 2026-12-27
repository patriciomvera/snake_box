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
private def s2596569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (lf 6912532487) (lf 114912455614661) (lf 16175177901)) (node (node (lf 79791760605864921497911300) (lf 14362001436) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 62127843418185) (lf 17181909176)) (node (node (lf 29138736029715) (lf 14362001475) (lf 29138736029715) (lf 29138736029715)) (lf 828761849185206420) (lf 122060220809366) (lf 3350935)) (node (lf 1269787) (lf 175926021685296) (lf 14967070935) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 10920940888539839889416) (lf 1794253) (lf 132507192058031)) (node (node (lf 110512261243017) (lf 13422362659) (lf 110512261243017) (lf 110512261243017)) (lf 3288719401) (lf 132505178579145) (lf 68726792364093)) (node (node (lf 83418980732527781374738436) (lf 117661166649416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136351858360472) (lf 14832853147) (lf 3227925)) (node (lf 10805764239) (lf 11953868503918561476612) (lf 141302345474209) (lf 3260743))) (node (node (node (lf 7231862348606289805445) (lf 109960827043856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 385069) (lf 7315496973) (lf 13577312605488510992432)) (node (node (lf 11745239183) (lf 2031779) (lf 11745239183) (lf 11745239183)) (lf 97318390276241) (lf 6107619411) (lf 1153060608667254972)) (node (node (lf 1677910023) (lf 123159664394326) (lf 1677910023) (lf 1677910023)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3522845)) (node (lf 303139) (lf 56629748359175) (lf 61029808136231) (lf 3211601))) (node (node (node (lf 13356032135) (lf 117657945423896) (lf 13356032135) (lf 13356032135)) (lf 7315234853) (lf 6375989319) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 12080144436) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 1531274456545656852) (lf 17249018097)) (node (node (lf 153933305790484) (lf 16644882534) (lf 153933305790484) (lf 153933305790484)) (lf 68723570745373) (lf 1135028616763703500) (lf 3244331)) (node (lf 11611218085) (lf 8486466154191170060422) (lf 62129453998121) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 936859236700815496) (lf 16980484301)) (node (node (lf 92919001325703) (lf 1925148) (lf 92919001325703) (lf 92919001325703)) (lf 4228243471) (lf 53331750363153) (lf 8389615707)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 170428463464486) (lf 1794139) (lf 3514795)) (node (lf 14698373275) (lf 565315) (lf 14967038159) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (lf 101716168335525) (lf 1925327) (lf 16040911055)) (node (node (lf 15944059559941) (lf 14362001443) (lf 15944059559941) (lf 15944059559941)) (lf 3288703017) (lf 132505178579089) (lf 14020088513050138345532)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 8254890043) (lf 1810525) (lf 3375385)) (node (lf 855771900466610318) (lf 117111478853765) (lf 1153045214564843680) (lf 3408201))) (node (node (node (lf 4764803079) (lf 131951059927056) (lf 4764803079) (lf 4764803079)) (lf 1433773) (lf 15906513101) (lf 13577312604388730732592)) (node (node (lf 13892968591) (lf 11274838056) (lf 13892968591) (lf 13892968591)) (lf 1080961229026328744) (lf 14295916691) (lf 17248936159)) (node (node (lf 5838659591) (lf 131955757547606) (lf 5838659591) (lf 5838659591)) (lf 8389107771) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 1351843) (lf 118211393167559) (lf 13208364209916567142438) (lf 3424597))) (node (node (node (lf 40133315338247) (lf 15771828248) (lf 40133315338247) (lf 40133315338247)) (lf 11879686309) (lf 16040730831) (lf 811059)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (lf 1387141674136125476) (lf 117112082825364) (lf 141304224751841)) (node (node (lf 88520954929301) (lf 2031723) (lf 88520954929301) (lf 88520954929301)) (lf 138551150198964) (lf 53332690001999) (lf 3391789)) (node (lf 12148121765) (lf 57729259987013) (lf 1007723) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 114362699776136) (lf 9298240007368015970476)) (node (node (lf 92918464454789) (lf 11274616867) (lf 92918464454789) (lf 92918464454789)) (lf 16040468655) (lf 101553901283135817486237712) (lf 16980599003)) (node (node (lf 29138736029701) (lf 1597547) (lf 29138736029701) (lf 29138736029701)) (lf 1396149972701069334) (lf 6376087635) (lf 3211529)) (node (lf 51129237020685) (lf 1614019) (lf 53332690051153) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 97318121808009) (lf 5436448837) (lf 1974385)) (node (node (lf 95117487743109) (lf 15435874339) (lf 95117487743109) (lf 95117487743109)) (lf 3288670225) (lf 132506252353681) (lf 141304224653533)) (node (node (lf 117110136283269) (lf 117661971955796) (lf 117110136283269) (lf 117110136283269)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 3490073)) (node (lf 999903581619536014) (lf 13758931077) (lf 1892579) (lf 3539273))) (node (node (node (lf 4765048839) (lf 10200834072) (lf 4765048839) (lf 4765048839)) (lf 1532079) (lf 13758931085) (lf 141303419363505)) (node (node (lf 10035389090457605750792) (lf 117659019165736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3959857203) (lf 8043744303020015894674) (lf 140754267521246)) (node (node (lf 10268893319) (lf 15033262176) (lf 10268893319) (lf 10268893319)) (lf 4094074909) (lf 123709890928845) (lf 3375401)) (node (lf 1351717) (lf 118210990497927) (lf 130857387704518) (lf 3359063))) (node (node (node (lf 22541666164741) (lf 286748) (lf 22541666164741) (lf 22541666164741)) (lf 12684992677) (lf 13893165199) (lf 2056403)) (node (node (lf 12013707411) (lf 15772057652) (lf 12013707411) (lf 12013707411)) (lf 101716973740197) (lf 52232641372183) (lf 3162371)) (node (node (lf 101715631349909) (lf 16644964464) (lf 101715631349909) (lf 101715631349909)) (lf 516155) (lf 15101321435) (lf 3424565)) (node (lf 1368103) (lf 44535120437257) (lf 2056427) (lf 3342691)))) (node (node (node (node (lf 1089541) (lf 3391859) (lf 1089541) (lf 1089541)) (lf 57727112241161) (lf 745539) (lf 13503521126143666798638)) (node (node (lf 110512261111941) (lf 548899) (lf 110512261111941) (lf 110512261111941)) (lf 12819226767) (lf 132506252353743) (lf 16846119099)) (node (node (lf 46731190509573) (lf 2031811) (lf 46731190509573) (lf 46731190509573)) (lf 136901614182553) (lf 8255135771) (lf 3326223)) (node (lf 10478164998020038606868) (lf 1613893) (lf 1585320401457348688) (lf 3227973))) (node (node (node (lf 13221601413) (lf 9663905808) (lf 13221601413) (lf 13221601413)) (lf 792726454291169416) (lf 6241755205) (lf 62129722695729)) (node (node (lf 112161729937549) (lf 1925283) (lf 112161729937549) (lf 112161729937549)) (lf 91882494582086001678942224) (lf 1728595) (lf 1153060609606910172)) (node (node (lf 954862087250813060) (lf 15772319828) (lf 954862087250813060) (lf 954862087250813060)) (lf 12819325107) (lf 53332555767837) (lf 3326235)) (node (lf 15100813457) (lf 47834058006599) (lf 15168209060) (lf 3260747))) (node (node (node (lf 11208351879) (lf 10201096216) (lf 11208351879) (lf 11208351879)) (lf 3288703013) (lf 1695823) (lf 1153054011731837104)) (node (node (lf 114910844690577) (lf 15771959336) (lf 114910844690577) (lf 114910844690577)) (lf 12550840499) (lf 12544200348022960848916) (lf 137454927200446)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (lf 8389107741) (lf 9298167940976811344076) (lf 3506473)) (node (lf 10773132748219717271556) (lf 127007486173319) (lf 1071983720075411622) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 548892) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 1712209) (lf 1728691)) (node (node (lf 12013756563) (lf 13422362691) (lf 12013756563) (lf 12013756563)) (lf 101716973625493) (lf 1540282755446259734) (lf 3252619)) (node (lf 828750302635278484) (lf 4228358193) (lf 15101321431) (lf 3359031)) (node (lf 6912548903) (lf 12101424440460528091144) (lf 13429734148749316948012) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3211631) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 110514274869385) (lf 139104396091597)) (node (node (lf 84122371432583) (lf 15033171996) (lf 84122371432583) (lf 84122371432583)) (lf 4228259887) (lf 62128917192781) (lf 2039992)) (node (node (lf 46730922074131) (lf 14362894422) (lf 46730922074131) (lf 46730922074131)) (lf 846776247694688404) (lf 118211594469526) (lf 3416479)) (node (lf 1270064576834265106) (lf 21475344432) (lf 14967070935) (lf 3522871))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331929608) (lf 1925325) (lf 16175194319)) (node (node (lf 6198790635083801870468) (lf 13423108168) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 114912724066449) (lf 1711436586065690716)) (node (node (lf 83418980840616371454885892) (lf 123158724870216) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1531963) (lf 16846151899) (lf 3277077)) (node (lf 12819112087) (lf 117111747322053) (lf 1153045214564942032) (lf 3293511))) (node (node (node (lf 1105927) (lf 116557896908816) (lf 1105927) (lf 1105927)) (lf 483373) (lf 100344827939109294114897932) (lf 111225344864161882050265136)) (node (node (lf 13892722831) (lf 16912449571) (lf 13892722831) (lf 13892722831)) (lf 132503030833321) (lf 5839151123) (lf 17249034479)) (node (node (lf 47830433718279) (lf 126458199326806) (lf 47830433718279) (lf 47830433718279)) (lf 1548349) (lf 51132995575837) (lf 3178789)) (node (lf 319523) (lf 56630687948871) (lf 13208364209916567371846) (lf 3244369))) (node (node (node (lf 7305658333200028598407) (lf 123155503644696) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315365933) (lf 7449862223) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 13087703092) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 29140480991253) (lf 121510330785989) (lf 17249018081)) (node (node (lf 1261021641035644936) (lf 138553901154406) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100906021045) (lf 1135030266232471756) (lf 3260715)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 893035) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (lf 127005338427527) (lf 936859236700815496) (lf 16980484269)) (node (node (lf 110511187370119) (lf 16107044892) (lf 110511187370119) (lf 110511187370119)) (lf 11879702695) (lf 62127843385361) (lf 8389615675)) (node (node (lf 15944596496389) (lf 15436636262) (lf 15944596496389) (lf 15944596496389)) (lf 170428463464470) (lf 6376104027) (lf 3547567)) (node (lf 119859250946194) (lf 581699) (lf 1827031) (lf 3408193))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (lf 92919941079177) (lf 1794243) (lf 16040911023)) (node (node (lf 24740957888517) (lf 14362632278) (lf 24740957888517) (lf 24740957888517)) (lf 62125695672361) (lf 132506252353737) (lf 1711436585126035516)) (node (node (lf 99516071190661) (lf 131954818023496) (lf 99516071190661) (lf 99516071190661)) (lf 4228341787) (lf 53332555817045) (lf 3408153)) (node (lf 999887088542466190) (lf 13490495621) (lf 1153045214430625952) (lf 3424585))) (node (node (node (lf 4764852231) (lf 16644177936) (lf 4764852231) (lf 4764852231)) (lf 1417379) (lf 14027432077) (lf 141303419363565)) (node (node (lf 927837190414786694) (lf 13087604776) (lf 927837190414786694) (lf 927837190414786694)) (lf 1080961229026328720) (lf 14698602707) (lf 17248936127)) (node (node (lf 10256777027746147745798) (lf 16644751446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 68723570860085) (lf 123709890978005) (lf 3227943)) (node (lf 1368227) (lf 127007486189767) (lf 13208364209366475784230) (lf 3473749))) (node (node (node (lf 22541666164743) (lf 131951596797976) (lf 22541666164743) (lf 22541666164743)) (lf 12685025453) (lf 14027448463) (lf 679987)) (node (node (lf 1812127763) (lf 123157382692916) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125460) (lf 990909030104334484) (lf 141304224686305)) (node (node (lf 101715094462613) (lf 2031851) (lf 101715094462613) (lf 101715094462613)) (lf 138551150198956) (lf 1576312652513886286) (lf 3211569)) (node (lf 11611185285) (lf 40136939708425) (lf 1941739) (lf 3490145)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (lf 26940786663461) (lf 647245) (lf 1957999)) (node (node (lf 110510650499205) (lf 11275624488) (lf 110510650499205) (lf 110510650499205)) (lf 12819226791) (lf 123709085573321) (lf 16980598971)) (node (node (lf 46730922074117) (lf 16107044931) (lf 46730922074117) (lf 46730922074117)) (lf 101716973658265) (lf 8255168603) (lf 3178765)) (node (lf 51131384569877) (lf 1630403) (lf 1585320401457348688) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 101716168319113) (lf 6241787981) (lf 62129856946257)) (node (node (lf 112709673787525) (lf 15436374118) (lf 112709673787525) (lf 112709673787525)) (lf 7583703081) (lf 8855446076609906966728) (lf 141304224653501)) (node (node (lf 810731505810817156) (lf 123159530176596) (lf 810731505810817156) (lf 810731505810817156)) (lf 12819341499) (lf 51133398294557) (lf 3522841)) (node (lf 999903581216882830) (lf 14295801989) (lf 15906660517) (lf 3162443))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 10134560903) (lf 10134560903)) (lf 1925295) (lf 15906611405) (lf 141303419347153)) (node (node (lf 10035389090457605734408) (lf 123156577386536) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 3557187603) (lf 1744981) (lf 140754267521214)) (node (node (lf 14429659287) (lf 15772418144) (lf 14429659287) (lf 14429659287)) (lf 8389107765) (lf 139103322218709) (lf 3408169)) (node (lf 29140078370853) (lf 127007083520135) (lf 130857387704486) (lf 3408215))) (node (node (node (lf 40133852209157) (lf 1335324) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 16040845519) (lf 2056371)) (node (node (lf 14161191059) (lf 131953475846196) (lf 14161191059) (lf 14161191059)) (lf 101716973740181) (lf 1540282755446358086) (lf 3187075)) (node (node (lf 101715094446217) (lf 138554572243056) (lf 101715094446217) (lf 101715094446217)) (lf 516143) (lf 15101321435) (lf 3473717)) (node (lf 3154452519) (lf 57729259970569) (lf 1941613) (lf 3359079)))) (node (node (node (node (lf 872488965) (lf 3424627) (lf 872488965) (lf 872488965)) (lf 57727649128485) (lf 12175328519692063703106) (lf 13503516619794991923246)) (node (node (lf 92919001391241) (lf 1597475) (lf 92919001391241) (lf 92919001391241)) (lf 16040583343) (lf 123709085573265) (lf 2072701)) (node (node (lf 46732801187861) (lf 16912449603) (lf 46732801187861) (lf 46732801187861)) (lf 101716906541208) (lf 14967087323) (lf 3457297)) (node (lf 10478164998020038606860) (lf 46734412161093) (lf 193520556818512) (lf 3293509))) (node (node (node (lf 11074183301) (lf 92368640737296) (lf 11074183301) (lf 11074183301)) (lf 828755251310133384) (lf 7315497029) (lf 62129722499121)) (node (node (lf 112161729912964) (lf 16107044899) (lf 112161729912964) (lf 112161729912964)) (lf 97318524493969) (lf 5839167571) (lf 1153060609606910140)) (node (node (lf 1237015) (lf 131955623329876) (lf 1237015) (lf 1237015)) (lf 12819325083) (lf 68725987057741) (lf 3391773)) (node (lf 123705863905425) (lf 56630151028807) (lf 129757540286628) (lf 3293515))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (lf 4094042157) (lf 5436465223) (lf 1085498367919390896)) (node (node (lf 6493974569610265067656) (lf 131952670539816) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 1531274456545771540) (lf 17249050873)) (node (node (lf 1253401) (lf 15435915366) (lf 1253401) (lf 1253401)) (lf 33538661785629) (lf 1008927827197329612) (lf 3522857)) (node (lf 10773132750418740527108) (lf 127008023044231) (lf 62129454243913) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 1597468) (lf 40134926016521) (lf 40134926016521)) (lf 15906218125) (lf 53331750412361) (lf 137454121795762)) (node (node (lf 14161240211) (lf 13423370312) (lf 14161240211) (lf 14161240211)) (lf 103915996881045) (lf 118211661586583) (lf 3260675)) (node (lf 828746454143238280) (lf 175926021685296) (lf 15101321423) (lf 3408183)) (node (lf 56627600613383) (lf 12101532526851584983048) (lf 13429788191944845393964) (lf 3539303))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 96218610196615) (lf 114912455614601) (lf 139104396091565)) (node (node (lf 92918464454791) (lf 15435874332) (lf 92918464454791) (lf 92918464454791)) (lf 4228243495) (lf 53331750395921) (lf 17181909176)) (node (node (lf 29139004465171) (lf 15033172035) (lf 29139004465171) (lf 29139004465171)) (lf 846777897163456660) (lf 122060220711062) (lf 3449251)) (node (lf 12550627475) (lf 21475328048) (lf 1827035) (lf 3359035))) (node (node (node (lf 4630618117) (lf 3244411) (lf 4630618117) (lf 4630618117)) (lf 10920940892388331913224) (lf 1695939) (lf 16175194287)) (node (node (lf 7379454317793297612932) (lf 14227767331) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 3288719377) (lf 132506252353741) (lf 1711436586065690684)) (node (node (lf 99516071190675) (lf 126457259802696) (lf 99516071190675) (lf 99516071190675)) (lf 4228358203) (lf 14698569883) (lf 3326229)) (node (lf 10403111055) (lf 13758963909) (lf 1013431976714698912) (lf 3342663))) (node (node (node (lf 1543577607) (lf 117657408552976) (lf 1543577607) (lf 1543577607)) (lf 876591) (lf 14027432133) (lf 13577312605488510795824)) (node (node (lf 11745222791) (lf 16912769148) (lf 11745222791) (lf 11745222791)) (lf 132503030833297) (lf 14430150867) (lf 17249034463)) (node (node (lf 5838675991) (lf 14362173526) (lf 5838675991) (lf 5838675991)) (lf 4094124085) (lf 68725718556701) (lf 3227941)) (node (lf 417827) (lf 56630687883271) (lf 13208364209916567371814) (lf 3375445))) (node (node (node (lf 1122313) (lf 126454038577176) (lf 1122313) (lf 1122313)) (lf 7315234829) (lf 14027448519) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 109963242962996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 120960574963908) (lf 17248952545)) (node (node (lf 153933305790472) (lf 16107044971) (lf 153933305790472) (lf 153933305790472)) (lf 139100905971885) (lf 1826911) (lf 3309867)) (node (lf 12148088997) (lf 1646665) (lf 909419) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (lf 783718705347707014) (lf 110514207752328) (lf 15906480301)) (node (node (lf 110512261111943) (lf 2031644) (lf 110512261111943) (lf 110512261111943)) (lf 12819243183) (lf 62128917192721) (lf 13946297033705294348346)) (node (node (lf 29139004497941) (lf 876611) (lf 29139004497941) (lf 29139004497941)) (lf 170427658059798) (lf 8255152219) (lf 3383707)) (node (lf 51129237069845) (lf 680003) (lf 1827023) (lf 3440961))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (lf 101716705222823) (lf 1053962173398220994) (lf 16040714415)) (node (node (lf 9887652997286160605188) (lf 15033172003) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 3288702993) (lf 123709085524113) (lf 141304224768221)) (node (node (lf 117108257235077) (lf 16644636744) (lf 117108257235077) (lf 117108257235077)) (lf 8254906427) (lf 68725987057755) (lf 3424537)) (node (lf 999903581619568790) (lf 14295867589) (lf 1859683) (lf 3457353))) (node (node (node (lf 2617434119) (lf 138548129792016) (lf 2617434119) (lf 2617434119)) (lf 1532077) (lf 14832738501) (lf 132507192107217)) (node (node (lf 26939175837705) (lf 109962437656616) (lf 26939175837705) (lf 26939175837705)) (lf 1466419) (lf 14430134419) (lf 16846282975)) (node (node (lf 10268893331) (lf 138552827412566) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 139103322218715) (lf 3309863)) (node (lf 1466531) (lf 113812943986823) (lf 127008828350631) (lf 3490133))) (node (node (node (lf 40133852209159) (lf 16644243480) (lf 40133852209159) (lf 40133852209159)) (lf 11879686285) (lf 14966972615) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 1387137825643986964) (lf 120960574849172) (lf 141303956250849)) (node (node (lf 101715631349911) (lf 16912449643) (lf 101715631349911) (lf 101715631349911)) (lf 138551150149804) (lf 1576312102422495310) (lf 3375413)) (node (lf 12148056197) (lf 44535120453641) (lf 1958123) (lf 3514795)))) (node (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 745549) (lf 62129856897103)) (node (node (lf 92919001325701) (lf 12080021539) (lf 92919001325701) (lf 92919001325701)) (lf 11745419407) (lf 132505178595529) (lf 2056411)) (node (node (lf 46732801155093) (lf 16107724912) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280873) (lf 6376087579) (lf 3293453)) (node (lf 51131384569869) (lf 1728707) (lf 1585320401457348688) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (lf 6789194545579406164104) (lf 7315529805) (lf 62129856946225)) (node (node (lf 112711552868493) (lf 1925155) (lf 112711552868493) (lf 112711552868493)) (lf 62125695639569) (lf 8855378520966094717072) (lf 141304224522429)) (node (node (lf 954846693886673028) (lf 126458065109076) (lf 954846693886673028) (lf 954846693886673028)) (lf 12685107355) (lf 53332555767885) (lf 3277083)) (node (lf 10805780625) (lf 7822338331541218279556) (lf 15839543492) (lf 3195211))) (node (node (node (lf 11208302727) (lf 92369177608216) (lf 11208302727) (lf 11208302727)) (lf 1053944579064430754) (lf 14832738445) (lf 141303419347121)) (node (node (lf 114908697059465) (lf 126455112319016) (lf 114908697059465) (lf 114908697059465)) (lf 483379) (lf 51132995510293) (lf 140754267390142)) (node (node (lf 118207768879239) (lf 131956428636256) (lf 118207768879239) (lf 118207768879239)) (lf 4094009373) (lf 139103322218701) (lf 3424553)) (node (lf 29139809902597) (lf 127008023109831) (lf 127008761233574) (lf 3424599))) (node (node (node (lf 40134925950981) (lf 11274616860) (lf 40134925950981) (lf 40134925950981)) (lf 15906218149) (lf 16040714383) (lf 1859795)) (node (node (lf 10403111059) (lf 16644472884) (lf 10403111059) (lf 10403111059)) (lf 99517816152213) (lf 1540282755446358038) (lf 3195139)) (node (node (lf 6789122479188201341064) (lf 16913465468) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1564859) (lf 123710025162959) (lf 3506485)) (node (lf 56628003282983) (lf 57729796874249) (lf 68727060930637) (lf 3408231)))) (node (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (lf 10920688686960707141640) (lf 1695949) (lf 16175194343)) (node (node (lf 110511187435657) (lf 1335363) (lf 110511187435657) (lf 110511187435657)) (lf 16040452239) (lf 132505178595473) (lf 68727732019261)) (node (node (lf 46732801122309) (lf 16913031292) (lf 46732801122309) (lf 46732801122309)) (lf 136351858458792) (lf 14832853203) (lf 3522833)) (node (lf 10478164998020038557708) (lf 46734143692805) (lf 193520556802128) (lf 3342661))) (node (node (node (lf 13221666949) (lf 98965710602256) (lf 13221666949) (lf 13221666949)) (lf 828759099802173576) (lf 5167947789) (lf 62129454063665)) (node (node (lf 1216014783430647814) (lf 16107462768) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030849705) (lf 6107603027) (lf 1153060609606779068)) (node (node (lf 1677910035) (lf 16644735060) (lf 1677910035) (lf 1677910035)) (lf 12550824091) (lf 53332555702301) (lf 3440925)) (node (lf 123156108083344) (lf 56630687899719) (lf 15839297700) (lf 3342667))) (node (node (node (lf 11208417415) (lf 109961363914776) (lf 11208417415) (lf 11208417415)) (lf 3288702989) (lf 6376005711) (lf 1153054011731607728)) (node (node (lf 7674566190327676371080) (lf 16644374568) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 1531270608053633044) (lf 17249050865)) (node (node (lf 13745439023113) (lf 15772467302) (lf 13745439023113) (lf 13745439023113)) (lf 68723570810925) (lf 1135030266232520916) (lf 3162411)) (node (lf 99517413531813) (lf 7896134315035445444742) (lf 62129454243881) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 13422362652) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488437388) (lf 62128917192783) (lf 2097401)) (node (node (lf 1220629) (lf 14227767363) (lf 1220629) (lf 1220629)) (lf 846777897163571364) (lf 122609976533143) (lf 3293443)) (node (lf 828750302635278472) (lf 175926021685296) (lf 15101321423) (lf 3424567)) (node (lf 3154436103) (lf 12101532530700077023240) (lf 16980517101) (lf 3178861))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309935) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005338443943) (lf 114362699792580) (lf 132507057627309)) (node (node (lf 110510650499207) (lf 876572) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 62128917192777) (lf 2056315)) (node (node (lf 46731190509587) (lf 15033983072) (lf 46731190509587) (lf 46731190509587)) (lf 4228177943) (lf 999917328870719638) (lf 3482023)) (node (lf 14698111123) (lf 1597507) (lf 14967038159) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3342715) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 1794255) (lf 132507191861423)) (node (node (lf 1155085) (lf 14228414548) (lf 1155085) (lf 1155085)) (lf 7583703087) (lf 123709085556881) (lf 1711436586065559612)) (node (node (lf 117108257235091) (lf 13422649416) (lf 117108257235091) (lf 117108257235091)) (lf 4094124083) (lf 9224371956933029675162) (lf 3277079)) (node (lf 14966513807) (lf 14295834821) (lf 1153045214564941984) (lf 3375433))) (node (node (node (lf 2617319431) (lf 123154966773776) (lf 2617319431) (lf 2617319431)) (lf 10994736881380318609442) (lf 14832771277) (lf 13577312605488242360368)) (node (node (lf 13892706439) (lf 98967321215016) (lf 13892706439) (lf 13892706439)) (lf 132503030800529) (lf 14698586323) (lf 17249034431)) (node (node (lf 5838659603) (lf 15772336214) (lf 5838659603) (lf 5838659603)) (lf 4094124061) (lf 68725718491165) (lf 3309861)) (node (lf 811043) (lf 98531217785703672605851654) (lf 13208337187768711561254) (lf 3391829))) (node (node (node (lf 13745036271623) (lf 10201423896) (lf 13745036271623) (lf 13745036271623)) (lf 90673421238059478307602444) (lf 14966989007) (lf 811091)) (node (node (lf 1204243) (lf 116560312827956) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 120960574963860) (lf 141304224751857)) (node (node (lf 153933305774088) (lf 16108052592) (lf 153933305774088) (lf 153933305774088)) (lf 103916332548268) (lf 53332690034775) (lf 3326251)) (node (lf 11342749829) (lf 44535120453701) (lf 876643) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (lf 1035923583015338118) (lf 114362699792520) (lf 139104127393965)) (node (node (lf 84122371432581) (lf 16912449564) (lf 84122371432581) (lf 84122371432581)) (lf 11879702671) (lf 101553310987325458780586000) (lf 2072827)) (node (node (lf 46731190542357) (lf 1925187) (lf 46731190542357) (lf 46731190542357)) (lf 170428463366166) (lf 6241869851) (lf 3178761)) (node (lf 33537050976269) (lf 811075) (lf 1843297) (lf 3473729))) (node (node (node (lf 10000343173) (lf 3441021) (lf 10000343173) (lf 10000343173)) (lf 101716168335497) (lf 1679437) (lf 8855513644349823500462)) (node (node (lf 9887797121270329483268) (lf 15033720928) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703085) (lf 132505178546321) (lf 139105067049149)) (node (node (lf 117110136316053) (lf 138551887888456) (lf 117110136316053) (lf 117110136316053)) (lf 8254873627) (lf 53332555816989) (lf 3473689)) (node (lf 999903581619568782) (lf 117111747289221) (lf 13060772241828601151522) (lf 3490121))) (node (node (node (lf 4764917767) (lf 10200776728) (lf 4764917767) (lf 4764917767)) (lf 1925293) (lf 15906480325) (lf 141303419363537)) (node (node (lf 44533509398537) (lf 116559507521576) (lf 44533509398537) (lf 44533509398537)) (lf 434227) (lf 14698569875) (lf 16846282943)) (node (node (lf 118207768879251) (lf 126458870415456) (lf 118207768879251) (lf 118207768879251)) (lf 4094074925) (lf 139103053766869) (lf 3326247)) (node (lf 1859747) (lf 127008023060679) (lf 131407143297191) (lf 3539285))) (node (node (node (lf 40134925950983) (lf 138548666662936) (lf 40134925950983) (lf 40134925950983)) (lf 15906250925) (lf 16040714439) (lf 2056419)) (node (node (lf 10403094675) (lf 12080472116) (lf 10403094675) (lf 10403094675)) (lf 1387141674136010772) (lf 1761367) (lf 1157563659344281824)) (node (node (lf 101715094462601) (lf 16913358972) (lf 101715094462601) (lf 101715094462601)) (lf 1564735) (lf 123710025195735) (lf 3391797)) (node (lf 6641602578041397330052) (lf 57729796874309) (lf 1925347) (lf 3539297)))) (node (node (node (node (lf 873787397950718084) (lf 3359091) (lf 873787397950718084) (lf 873787397950718084)) (lf 26940786663433) (lf 647235) (lf 62129856897071)) (node (node (lf 110511187370117) (lf 12080930868) (lf 110511187370117) (lf 110511187370117)) (lf 16040452263) (lf 114912858284177) (lf 2056379)) (node (node (lf 29139004465157) (lf 2031683) (lf 29139004465157) (lf 29139004465157)) (lf 136901614280857) (lf 6107586587) (lf 3293455)) (node (lf 10478020865789331144716) (lf 1859779) (lf 193520556818524) (lf 3178821))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 828759099802173604) (lf 5436448781) (lf 62129722695761)) (node (node (lf 112711552835717) (lf 1335403) (lf 112711552835717) (lf 112711552835717)) (lf 7583703057) (lf 8855446076609906966672) (lf 139104127525053)) (node (node (lf 954862087250813074) (lf 14227955796) (lf 954862087250813074) (lf 954862087250813074)) (lf 16845873339) (lf 68725987057749) (lf 3293467)) (node (lf 15100813465) (lf 1630279) (lf 15839543460) (lf 3244363))) (node (node (node (lf 13355786375) (lf 98966247473176) (lf 13355786375) (lf 13355786375)) (lf 1417261) (lf 15906480269) (lf 1153054011731837136)) (node (node (lf 97317584773257) (lf 11275165736) (lf 97317584773257) (lf 97317584773257)) (lf 417811) (lf 1531274456545771588) (lf 140753462083774)) (node (node (lf 14429642899) (lf 16644833376) (lf 14429642899) (lf 14429642899)) (lf 8389107757) (lf 139103053717709) (lf 3457321)) (node (lf 10773096719422698307588) (lf 118211393151111) (lf 130857387475110) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 12080021532) (lf 22541666230281) (lf 22541666230281)) (lf 12684992653) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 12013723795) (lf 138550545711156) (lf 12013723795) (lf 12013723795)) (lf 103916265447589) (lf 1540278906820018198) (lf 3227907)) (node (lf 720660063086346376) (lf 1564847) (lf 15101321431) (lf 3522869)) (node (lf 2751782919) (lf 12101532530700077023300) (lf 68727060930605) (lf 3457383)))) (node (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 10920940892388331929636) (lf 1679555) (lf 132507192058063)) (node (node (lf 110512261177481) (lf 1597603) (lf 110512261177481) (lf 110512261177481)) (lf 1450033) (lf 123709085556937) (lf 68727731888189)) (node (node (lf 83417800140907063963435012) (lf 116561655005256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 136351858458776) (lf 16846135515) (lf 3178773)) (node (lf 10805797015) (lf 11953832472922519257092) (lf 141302345474257) (lf 3227975))) (node (node (node (lf 13221798021) (lf 9664225296) (lf 13221798021) (lf 13221798021)) (lf 828759099802157192) (lf 7315628109) (lf 13577312605488510992464)) (node (node (lf 9731956871) (lf 2031651) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 5704933395) (lf 1139548160517701820)) (node (node (lf 47830433718291) (lf 138552693194836) (lf 47830433718291) (lf 47830433718291)) (lf 16845856923) (lf 68725987057693) (lf 3490077)) (node (lf 1335331) (lf 47833655336967) (lf 1892455) (lf 3457357))) (node (node (node (lf 13355901063) (lf 116558433779736) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 7449747535) (lf 1153054011597390000)) (node (node (lf 7674638247921714299016) (lf 138549740404776) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 837768498751226002) (lf 12544200348022960848916) (lf 17249050849)) (node (node (lf 1261021641035644936) (lf 131956831289446) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 68723570810909) (lf 1135030266232520908) (lf 3195179)) (node (lf 95119098552453) (lf 8486430125394151096454) (lf 57731273269289) (lf 3211615))) (node (node (node (lf 79790579942186610048679940) (lf 14227767324) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 53331750395977) (lf 17181909176)) (node (node (lf 15944596496403) (lf 14228676692) (lf 15944596496403) (lf 15944596496403)) (lf 846777897163571348) (lf 122060220809414) (lf 3326211)) (node (lf 828750302635262088) (lf 21475344444) (lf 1843423) (lf 3473719)) (node (lf 6912598055) (lf 12101532530700077006856) (lf 16175177933) (lf 3309933))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ca346c5e90d19 0x15a42794977877a 0x52400349798786 0xd44446497b828e) (w 0x25fe40f87e692fb 0x12ec27a49818e5a 0x1a8c33184d69307 0x22c04b8016930b)) (q (w 0x1c343e884f8930f 0xbaa4c4c1650e52 0x13fa4c5c2cf022a 0x20d43e8498d8b0e) (w 0x1de24c8c7a7131f 0x26563948993906a 0x45416781610616 0x2666416882a932f))) (q (q (w 0x1c4003499b8fca 0x7cc184499d80d6 0x268614e80ca933f 0x1b424d1c14502c1) (w 0x17f435c49a58ce2 0x1ca24d4c691134f 0x19ac27a49ab931e 0x26be34786b8935b)) (q (w 0x14024d8c4bb09b5 0xf2428249b382a6 0xea427449b58aea 0x43417549b78262) (w 0x26ee33583511373 0x23dc4dec6db135d 0xc5434149bf91ea 0x270e0db817c9383)))) (q (q (q (w 0x1f944e2c82d0e75 0x272609784e6938f 0x272e3e888350f89 0x6743b8881f0e79) (w 0x273e1ad89cd85ce 0x1cec4e8c82d0f15 0x274e41187b48e77 0x1f8a4eac68f0d79)) (q (w 0x205c33649d7906a 0xc5c46e48178e1a 0x1b6c33e49d98626 0x277640f877093b7) (w 0x14024efc8230ebd 0x278e26289e18b16 0x18a4f2c8e911ce 0x204c3eb49e787a2))) (q (q (w 0x20143dc49e98fee 0x1f1a4f5c41b0e6a 0x27be3f289ed905a 0x16544ebc9d70fa1) (w 0x27c61e785d48b2b 0x1e444f9c7ed0fd5 0x1dba4fbc59b13eb 0x27ee1bd89f993a2)) (q (w 0x60a4fec9f30b31 0x140a197c519065e 0x207c3e44519879e 0x67426f873d13ff) (w 0x28062bc85008e7b 0x2764463831911e9 0x136625d84d89407 0x1412502c68f0d75))))) (q (q (q (q (w 0x28262c58a0787a2 0x2752505c577140d 0x264c3c44a0d8dbe 0x21dc097887e941f) (w 0x284e3bc83089423 0x231a173c2cf05cd 0x202a50ac8cf025e 0x24f250bc7f3106a)) (q (w 0x1b0250cc8f5025e 0x1c2439f4a1b8bfa 0x1d943f087ba8e7f 0x95250ec2470836) (w 0xbfa50fc5ed0c4a 0x5a510c12905b6 0xf4400b4a238252 0x91c3808766944b))) (q (q (w 0x289e26284e68ecf 0x26ca514c36f0705 0x111420749b38b16 0x20b43b74a2b881a) (w 0x230448c8016945b 0x28be3f687749233 0x13741768a318f9a 0x28d640987ca9467)) (q (w 0x140a51bc9ef0b39 0x27e41c24a3987a2 0x28f651b84e09477 0x19fa51fc7ed0f99) (w 0xe4c5124a418db6 0x290e227842c944b 0x29160e481cb0475 0x1fca523c5790a09)))) (q (q (q (w 0x17f432b47f3906a 0x292e34885269493 0x168a526c0ef0351 0x19ac26e4a4f8aaa) (w 0x1d963b2824694a3 0x16a2529c5531419 0x255a52ac1b70afe 0x10b252bc8d30632)) (q (w 0x67252cc51b089a 0x283c1bf4a5b8a7e 0x3dc1d9801694bb 0x1134216851f0cf6) (w 0x24a40e584e709d2 0xf401d85b894bf 0x297c076801714c3 0x297e26281cb0a02))) (q (q (w 0xbac4eec9dd105d 0x43429f835f0d4e 0x29964ee86a694c7 0x4c45114a6785de) (w 0x29a622685b49447 0x24a428d842d08a6 0x148c1d6842c94d7 0xf400b80f10cf6)) (q (w 0x297c53584e709ca 0x24a41ee891f098a 0x173403081cb0726 0x1044018830294bf) (w 0x13b42ab844706d6 0x132421680170746 0x19ea535c679098e 0x5c21682db0a3e)))))) (q (q (q (q (q (w 0x13a427383a90746 0x9241288a2314d6 0x13b2535c315041a 0x261c1d18411088e) (w 0x261e26384c9085a 0x261c536c3a709d1 0x49c00b49878726 0xe4c4c38a6f825a)) (q (w 0x29c64fc82ea930f 0x5c45308a4d002d 0x834149829502d6 0x5da526c1cb0632) (w 0x1b844a44a61813a 0x16da539c3850566 0x29de0e88a758be6 0x104253cc2e90d56))) (q (q (w 0x6d40d84a7b80ca 0x29fe1d984e894fb 0x139c1d7851f0abd 0x29642734a8189d2) (w 0x29be5378a5989d2 0x55c00b813114fd 0x1402541c4c50726 0x1b62537c4c514de)) (q (w 0x162c4d98a858ce2 0x2a2622485b4950f 0x239a545c4b3088a 0x1922546c85f062e) (w 0x5a547c21f14ee 0x140436c81571502 0xbac1b7856501fa 0x1f943b8837f0b32)))) (q (q (q (w 0x20bc38187050f16 0x121c53a86ab1056 0x1b84437886b0a7e 0x215c1a882cf0db6) (w 0x215418a8229109e 0x13140e5858f10ba 0x27444154a918d06 0x1e3254ac37f1527)) (q (w 0xba254bc755103e 0x184251dc2cf1476 0xf2c4c34a99889e 0xe124c3c0610396) (w 0xadc07e8a9b94e2 0x2a7e1d385b8953b 0x21aa550c6990cf5 0x128441b84ed153a))) (q (q (w 0xe8c20884a3088e 0x2a8e108831a953b 0x2a8c42a822f1539 0x2a7642b82cf06be) (w 0x2a7654e86db10dd 0x29aa552c031153d 0x1a0a535c6830396 0xbaa54ec67d153a)) (q (w 0x131c5364aa78cd6 0x139428d86d89553 0x5c16f83a90672 0x1a5433d8aa901e2) (w 0x29ac54e842d098e 0x72c1c983cb109e 0x21a42e685cf00c2 0xc241b786d8953b))))) (q (q (q (q (w 0x29e2555c7791553 0x2aac386876d1052 0x19f436d886f0a7e 0xbaa53cc1f1059e) (w 0x1c143b88aab859e 0x1a9c07e8aad905e 0x21bc2af853f09ce 0x29e4338868713b6)) (q (w 0x13bc1ee842708da 0xd44030858f0726 0x2a465518a9094f3 0x1841c98a7910c2) (w 0x1a0c54e85cd0b9e 0xf7253cc8570cfa 0xe4c53c841d1522 0x2a742e685cf00c2))) (q (q (w 0x2a3a53cc6830cfa 0x2a3e24382b30bc2 0x2a3a53cca79109d 0x1c1438387551022) (w 0x2a3e3c6878f0e0f 0xe12548c1d10b6d 0x2a3c4278aa386b2 0x1b84437886b0566)) (q (w 0x19f442e81f10db6 0x2a3e341831510aa 0x29e23eac81f0fa9 0x29e654e85cd151e) (w 0x1f9c547c81f0f55 0x166c557c3fd153b 0x2ace34786d09563 0x1bda3bec81f0ef9)))) (q (q (q (w 0x1c3b08ab5903a 0x2ae61cc85b4956f 0x9d43084abb8be6 0x8fa55ec5b50b72) (w 0x2afe308826f04ea 0x952560c53f109d 0x207c3aa4ac386ca 0x2b0e1b18ac2958b)) (q (w 0x106c0038ab50f6d 0x2b1e4cd86a6956b 0x62c0d94ac98b3a 0x2b06560859c9597) (w 0x2b3638687790619 0xba2567c3b31579 0x20ac3524ad1859e 0x2b562f985b495a7))) (q (q (w 0x2af41cc8a3709ad 0x217c437853710d2 0x1f1c41687a895af 0x21ac2438ad695b3) (w 0x1b6c42f84bb0dc2 0xe4c27783dd083a 0xf9453c85cd00c2 0x2b6e13785b695af)) (q (w 0x213a509c70d1425 0x18242da4add8a72 0x2b8630485b695bf 0x1bfa571c2cf0611) (w 0x195454c46ff8e02 0x16dc11f85b904de 0x19ea380c31503ca 0x93416f8a998d2a))))))) (q (q (q (q (q (q (w 0x132c1da800b0c22 0x2b96380842d157a 0x16e4573c2290d05 0xe4c572844f15d3) (w 0x2b9c2db4aeb8396 0xf9443486e115d6 0x198c53a86a295cf 0x1c0c3e3882b09ae)) (q (w 0x19411583f90f52 0x21bc29b83b715ce 0xe64574422b90be 0x1b84435422b8456) (w 0xf542e6822b090e 0x213a115ca7910c2 0x72c1064ae786b2 0x1fa2575c06115d3))) (q (q (w 0x121c2ce87e70e0e 0x14dc2e681f110d6 0x1b8453c885f10de 0x2b5c36d822b10aa) (w 0x17cc55c84d68457 0x20ac35386ab0cc6 0x1f942cb47078f8e 0x2b5e3f687d89573)) (q (w 0x2b9c3554aed8f02 0x135c1cc8ad515cf 0x14dc25d87c51052 0x1c343e884f295df) (w 0x2bbe1db84bb15de 0x2bc63798797073d 0x2af2579c41b0f66 0x1be43db841b085e)))) (q (q (q (w 0xa427b897b0dee 0x1f2426b84db0732 0x20bc38687050fa2 0x21a42e683b71052) (w 0x12ec42c886710a2 0x29e442f886f0a6e 0xf3c43085670ad2 0xbc418d497b90ba)) (q (w 0x8a426786950cf6 0xe943418017085a 0x2b9c53a8ad5007e 0x21bc29b8aef12f6) (w 0x173403081cb0726 0xf3c43083cb10d2 0x29e442f822b10ba 0x1f8c2cb422b8db6))) (q (q (w 0x25ee27987d10e1a 0x165a115c6e10455 0x1a4433d4a798a6e 0x14e408d84da95cf) (w 0x2b5656a86a295df 0x2bd626b83990b71 0x166a115c22b0cf9 0x266c2ce4af7890e)) (q (w 0x2bee41486a695f3 0x165c57ec9f506fd 0x2c061a9898a95ff 0x1a9a581c4bb09e5) (w 0x27e41bf4a95952a 0x1672582c2eb13f3 0x2b1c2cb4b07890e 0x19741378656958f))))) (q (q (q (q (w 0x2c2e53a86a49613 0x21fa586c35910ed 0x8b41064b0f8a7e 0x1a5c12a422d8516) (w 0xe1454986a49623 0x2bb41864b1386a6 0x51416784f9162b 0x2c662fb86a4962f)) (q (w 0x1caa569c70315a5 0x1eba58dc6ab1332 0xff458ec7590fda 0x17842438b1f8446) (w 0x2a441744b218566 0x17cc3c587030ede 0x2c4e1a98b13070a 0x59c591c70b0e65))) (q (q (w 0x2c9e0878876964b 0x20ba594c4790b39 0x1a8c27089ff93fe 0x16dc2dc85f30732) (w 0x1a9c33184da9657 0x1c2441787cd165b 0x1dc63b887750e0a 0x2cbe37c86f7000d)) (q (w 0xbbc33281d11655 0x14dc1a9877105d6 0x1c143e484da9657 0x1a9c175882f0cd6) (w 0x2aec2704b318ee2 0x17345954abb8d46 0x16f2595c22b022a 0x2cc2599c5f303a2)))) (q (q (q (w 0x1f40b34b3586a6 0x2ce603b8164966f 0x7ba59dc4cb1541 0x45459a4b3d807e) (w 0x1bcc3fe85f8966b 0x13823d9c41b0f66 0x25fc3aa4b3f81fa 0x1d6a4bfc59d0eab)) (q (w 0x1c2c3c1475b8e16 0x167454e83f88f07 0x2d0e10382549683 0x2d1624385e107f9) (w 0x1c2c3bb4b4780fa 0x2ade55b82468eef 0x16e4019844f0769 0x1c060f287010b6e))) (q (q (w 0x8725a4ca9d0b39 0xac4244897f92fe 0x2d2e03e8b211092 0xacc03b848d12fd) (w 0x25fe5a5892b1082 0x20ec24380791681 0x37c4bf88cd11b6 0x1b8412a82950516)) (q (w 0x1114228867b0d2e 0x29426682db0846 0x7940f48017076a 0x16dc1cc803f03a2) (w 0x72c1db83930b6a 0x236a211c06103e2 0x25fc2ce88cd090e 0x112414a828b01be)))))) (q (q (q (q (q (w 0x1a5c308825508ae 0x17ac0f881cb0dc2 0x1a8c41587030fca 0x133416d867b0d0e) (w 0x7a40f68017014a 0x72c1db839303a2 0x25fe2f9869b00c2 0x83412486e10c21)) (q (w 0x1c044bf85b9089e 0x72c1c984230bd6 0xbaa211c69b00c2 0x1dc633287018ee2) (w 0x25fe59a8353022a 0x133434b82dd0cf5 0x79c0f0801704aa 0x2d0629b897e966b))) (q (q (w 0x136c1cc866315a9 0x1c0c41587c7147a 0x2c9c29b859d0fca 0x239437088f3090e) (w 0x8ac2e684231682 0x19f429b83cf09a6 0x2b5624383f68847 0xfea5a5c761048d)) (q (w 0x1edc20d4b4d80fa 0x2d3e54986aa8f6f 0x135c5a8c6630d4d 0x2d4e38187c71056) (w 0x1fa4408c8131021 0x2d5e2ce864916ab 0x25ca5acc5650db1 0x2c825adc6db0dc2)))) (q (q (q (w 0x113c5724b5d80fa 0x8a411785b70b72 0xcc5724b5f8396 0x16dc2dc844f076a) (w 0x2d7e5af868295cb 0x2d6c3708b5d11be 0xe4c497896f0cfa 0xf3c2e681f1076e)) (q (w 0x14e451e4b6187aa 0x134c36d8b6096c7 0x1dbc416872a96c3 0x108c5b0867c96cb) (w 0x1c2c40a44238456 0x292385c7930c92 0x9c417f40a58062 0x2d9e08a82ec96c3))) (q (q (w 0x75a5b4c5650a01 0x1c37886f30e86 0x2db640987ac96d7 0x4545934b6f8e5e) (w 0x3e607c82de964f 0x21025b8cb6f02cd 0x1afa420c487091a 0x1e341c14b738c16)) (q (w 0x1f403c883a96eb 0x1f45b88b4496ef 0x2dc64c0859c968b 0x182c2db4b7982ce) (w 0x2df6373867c96f7 0x2656187899502c9 0x13745bfc9ed0e55 0x2e0e29a84d69703))))) (q (q (q (q (w 0x1bce37986f1000d 0x223a5c2c10f111d 0x2e140b04b878a72 0x13dc3e8870d0e52) (w 0x8ac25d83b7028a 0x1d5a5c2c423129a 0x2e2e3978b899026 0x1bc60038af10de1)) (q (w 0x2bc64d189ab09ed 0x2e3e25d8b8d828a 0xb3c5c8cb1509ed 0x98c50e4b93828a) (w 0xdcc35186a70bc6 0x10c40e2866505aa 0xc3c1c485690ace 0x135c2cb859d061a))) (q (q (w 0x1f143f188290f02 0x1f443ec870d0e12 0x12ec29b814509ee 0x2c462f88b10972b) (w 0x1a9c2cb868716b1 0x1c0c384882b0fd6 0x2d661c2878b0f22 0x2e560f883b71729)) (q (w 0x2e5e26d8b7f02c1 0x2e6634a85850db1 0x23a25cdc3511101 0x2e145ca8b2b1382) (w 0x2672595c22b0846 0x26760b08167027a 0x1c0c3e3882b1575 0x1be437b899d0e56)))) (q (q (q (w 0xd5c1a482470ec2 0x1b844a482b316b2 0x251445489010a6e 0x1c0c2b28ab88def) (w 0x136c3e386d90df3 0x14dc37b86630d0e 0x834468827f0526 0x173c03081cb1656)) (q (w 0x2e1433e8b950b9a 0x135a37bc22b0846 0x5040b247618732 0x1bdc0878880933b) (w 0x2e14211822b172a 0x1bde40f872c8847 0x2aee0b08ab98f1a 0x108a595c53910ed))) (q (q (w 0x43c5c744238db6 0x2e56335830c970b 0x8b25cec68f0da5 0x27443e3422d8396) (w 0xd4457789d1870a 0x108e211867c973f 0xc325d0c07302cd 0x14a42734ba3859e)) (q (w 0x1f8c0b0859d01fa 0x13142804ba58e52 0x2ea64d58164974f 0x2daa5d5c4790821) (w 0x7c09e8141055e 0xbbc0b08167070a 0x1c243b7872d0f22 0x1f9c3f587030e0a)))))))) (q (q (q (q (q (q (q (w 0x121c5ae859b0fca 0x29aa382c10d06a2 0x173403083930796 0x1cb65ca84f68e13) (w 0x16e2535c55f09cd 0x276c1b54b6b8766 0x13da5cac2510492 0x1f443964bad8cd6)) (q (w 0x2a0c280472d8ef2 0x288c1ea84c514b2 0x94c1c981cb00c2 0xc0c01f80168fa3) (w 0x139c27686790992 0xe4c0e580611446 0x163c4ed855f172a 0x1f441ee8427083a))) (q (q (w 0x18412987090726 0x288e55c81648fa3 0x1f441064a59870a 0x1f4603081cb1382) (w 0x1c34541c1450e59 0x2e561ac83850f12 0xacc5d7c6e11275 0x2d745d74b95972a)) (q (w 0x2e5449883cf123e 0x8ac33e81f1076e 0x276c21187d1127e 0x2e544e088ce972b) (w 0x1f4443f84230fa2 0x29dc17447d18846 0xd4c3b688290d4a 0x514331872d0e1a)))) (q (q (q (w 0x2a6253bc2cf1726 0xedc53b4a99899e 0x239c11585cd03e2 0x276c211893f0fa2) (w 0x247c1db8b5c972b 0x19f411581f1175e 0x108c5ca8931079e 0x24e41c98b5e96bb)) (q (w 0x29745714b5f8dc2 0x91c4ef87de975f 0x2d745af88ce93bf 0x2e5449883cf07aa) (w 0x276c21185cd0cfa 0x2d7e09d8b6896bb 0x2da617586650d4d 0x20ae381876f1056))) (q (q (w 0xdfa5cac59d0fca 0x1b64381836f0f16 0x298c17586870ede 0x1dba381c10d06a6) (w 0xd4c17587030df2 0x2eba37cc53f021a 0x29dc440470386a6 0x17340f883b707aa)) (q (w 0x16443534a778456 0x1cb43868829174a 0x2c5c0a284b90cc6 0x166a58bc3b71726) (w 0x13143f18ba516be 0x2e9609d89e096bf 0xebc13e845309c9 0x5c2168369016e))))) (q (q (q (q (w 0x55c34a86971622 0xdbc2c585010db2 0x1c343bc8ba5061e 0xc6c103822916be) (w 0x21f43418487045a 0x2c5c44083cf098a 0x2224370888b14ee 0x1840f881cb0726)) (q (w 0x2d743e889db0b9e 0x173c37c83530456 0xbaa05bc22b059e 0xc32114c731145e) (w 0x222628086f98276 0x1c1438685650ef2 0x24bc243888f16be 0x7c41db83cf098a))) (q (q (w 0x230c11582cf16ba 0x223a382c9db1236 0x1c343b687799376 0x25345c981450e5a) (w 0xedc05b8b5b0e0a 0x2de4ed822b03e2 0x1c1627c89d70b35 0x13b2386cb6f02c9)) (q (w 0xe9c2084a2f8766 0x2c5e1d384e494ef 0x1b625afc53f10ed 0x2c4412a8baf86ea) (w 0x121c5af859c9763 0x20d43f186e111e6 0x23dc47281450e5a 0xedc0f880b711d2)))) (q (q (q (w 0xf543e889db0456 0x1fba5afc67d0796 0x3f45404b25964a 0x55c36c8161002e) (w 0xdbc4f2858b0276 0x1e543c8873306fe 0x16743f587ef0fda 0xd6437088f3090e)) (q (w 0x1314277858f0396 0x2dc43b88f70a7e 0x173c1c983dd14be 0x108c3e889db0456) (w 0x1845ae8b5f0cfa 0x19423c8a768847 0x1ca43f181650b3a 0x1cb443b88350a7e))) (q (q (w 0x2dc47488f7028a 0x276c11583b703e2 0x108c1e7867d0fa2 0x1dd45b440b796ba) (w 0x1b6c47b422b9062 0x2dc341867d062e 0x1cce4fa859c8847 0x3723e8c4870e09)) (q (w 0x2bbc44749e5811e 0x2a0603d8b2094bf 0x38c06d844b0965 0x2d7e18c868296bb) (w 0x12ec29c8a3715dd 0x139c1498a849767 0x1a0c18c8171041a 0x11b42af8bb3127e)))))) (q (q (q (q (q (w 0xf74243841d084e 0x1841c981cb125e 0x2a164a6888f0b1e 0x261c49f84bb173d) (w 0x1a0c18c88df0566 0x25bc2e7894d150a 0x108c4ed888f16b6 0x46c5384a85816e)) (q (w 0x29bc159893f070a 0x1a0c18c816d11be 0xe4c0e58a8507aa 0x2d6c167896f00c2) (w 0x108c4ed888f06a2 0x2d74426416d816e 0xa545908a8100ca 0xc64116820d11be))) (q (q (w 0xf3c1ea892f0d06 0x1841db81cb03e2 0x2dc3708b5b0b1e 0x19ea537c16d13b6) (w 0x161407c818b01f6 0x4ec0d881a90d8a 0xe143c488350e5a 0x94414a82930566)) (q (w 0x72c0f8820d11be 0x2d7c4a68061076e 0x223c1a8816d14de 0xb8405b85cd16b6) (w 0x5b633e89db0846 0x6a61af811b0e01 0x19ea211c9f905d1 0x8aa19fc33f067a)))) (q (q (q (w 0x46c362c7cd0fda 0x18ec1c2470195de 0x274c3ef49f98d56 0x12f44e9c56d0836) (w 0x207c1cc87c909ae 0x27e404e882f0822 0x121c2468921108a 0x167423c845d0906)) (q (w 0x251448085370b2e 0x1c1c416878b0fca 0x1c1e29b894906a6 0x19404d8b2110e9) (w 0xa2c1368bb08f93 0x1f263e480e301ba 0x32a417c697175d 0x2840bf49f9852a))) (q (q (w 0x2e642164a6f8632 0xa5414980e30946 0x2a1604e82530516 0x2d760e58a6f0419) (w 0x2d7407e86c509b5 0x1841c983cb150a 0x5b429b80b70b9e 0x1b1605b81b50976)) (q (w 0xd4c25d85370e01 0x222c3e4887c8e03 0x119423881b50e02 0x1b141ee842908da) (w 0xe4c1db81cb03e2 0x1b8438385cf00c2 0x5b41a985cd016e 0x1fb43c883848853))))) (q (q (q (q (w 0xe12362c59d0fd6 0x2bbc44547018562 0x1f9441687c70f93 0xdbc57147c78976) (w 0x1a9c3438a858db2 0x2d761a987811062 0x2d743f687cd0f91 0x7c43e385970aca)) (q (w 0x20e23e3c4bb0a6e 0x1fac577859d091a 0x1f2625d85370f9a 0x1a1c4bd85651509) (w 0x1fb43c088310d4e 0xd4c21487c70f92 0x14dc2e783b703e2 0x5b437087070976))) (q (q (w 0x13da214c5cd016e 0xc46188870795da 0x24ec46782b31625 0x5c453547c7859e) (w 0x20d42948afa8f93 0x4ec0b5872d09ce 0x10743e481b082d7 0x1f1c4c3816b07ba)) (q (w 0x1b6433886870d2a 0x83412982950526 0xedc0e581f10632 0x173c2e680610726) (w 0x1b8434d80b70b1e 0x1a0c0b683530852 0x139c2948b5882d7 0xacc14986d90ce2)))) (q (q (q (w 0xc6452688d1041a 0x5ac49889490d06 0x173403083930396 0x10a437080b70b9e) (w 0x16e20b5c16d06a6 0x7442c285b71486 0x24ec46782b31476 0xc641068253130e)) (q (w 0x10a437085cd0396 0x11b41ee816d06a6 0x2dc030839302d6 0xa4c543416b8d06) (w 0x72c3418319041a 0x173c0b5825380c2 0xc5c341416b816e 0x2dc2e782528853))) (q (q (w 0x2ec01c84e884a7 0x19c407180df02e2 0x2c8436c883d00ca 0x107423684651502) (w 0x7c44c383dd11ca 0x173c0308393076e 0x2c345ac47c791e2 0xacc3e388e70a6e)) (q (w 0xa5414986e111e6 0x280c116820d0492 0x1840e583170632 0x5ac0b680b70b9e) (w 0xc0205bc68304a6 0x9441b5416b83da 0x9341b6416d8492 0xc6433f422d86d2))))))) (q (q (q (q (q (q (w 0x2de05b867c84a7 0x1cb441a88291615 0x2504475814506a6 0x283c187436990c6) (w 0x29ec10e436d8706 0x204c3978166843b 0x178411187578eae 0x1f262bc85a48f8f)) (q (w 0x16da3e6c44f0b6d 0x1fae3088abd167a 0x104241ec7890709 0x7bc2248987812e) (w 0x28ee1d285b90b6a 0x107451d8a8707b9 0x1841c981cb0fd6 0xa4c214821112a6))) (q (q (w 0x1840e5820d0492 0x84436d85cf0b9a 0x19f437180b70dc2 0x254c2e68abc8fd7) (w 0xfec1cc841d0db6 0x88c3ac87ed0f5e 0x25542f082b300fa 0x218c1e589230dc2)) (q (w 0x2dc0f883b70fd6 0xe1251dc67d0dc6 0x4344414a4386a6 0x2aec1c24a4d816e) (w 0xb3c5268a9a94d7 0x1fac43182b306a6 0x1b844aa86db12b2 0x29ee05b867d0dc6)))) (q (q (q (w 0x296052845701bd 0x16d40e884490439 0x5a10ecabd0b72 0xe941d5842d1532) (w 0x12ec5c882cd043a 0x1c2441a89330ea2 0x25041ee81451506 0x1841c983b70396)) (q (w 0x218c15989530b9a 0x255436d8a3b0fd6 0x29ec47581f10dc2 0x87605b867d0dc6) (w 0x2af42dc80a50b69 0x1c2626284e8814b 0x11e424580a5108d 0x1ebc1fd83fd0732))) (q (q (w 0x178411187590fda 0x8741e7892300fa 0xacc4a985cd076e 0xa5414587eb10c6) (w 0x1b844aa86db041a 0x1840e5821103e2 0x29605b867d0dc6 0x218c106ca570d05)) (q (w 0x6a62a281a8843b 0x8323acc2cf1106 0x2dc33e86e3014a 0x198c0e88368841b) (w 0xd4c1678b9305d2 0x1cb441a876d11d6 0x27044a08863028a 0x17341db81f1041a))))) (q (q (q (q (w 0x29446986db12b2 0x83605b867d0dc6 0x1b8c05289c111a5 0x2b921b4c0b70cfa) (w 0x1b6c4a986e1166a 0x2e940b0472d8dc6 0xe4c0e5872d098a 0x1dbc416872b00c2)) (q (w 0xd4c1678a4d05d6 0x25642e6836911d6 0x29446982070db6 0x1b8c10683cf07aa) (w 0x2dc10e80b70cfa 0x296052867d0dc6 0x15144d889ff0d4d 0x1962106c35f0236))) (q (q (w 0x1f1a10ec65d0892 0x1f4111436980fa 0x13dc33385c28b9b 0x43c2a289b08e5b) (w 0x19cc13482fc8edf 0x136a3d7c26f0d76 0x1bb433f47c78a8a 0x28ee2d885d48fd7)) (q (w 0x13fa526cad907fd 0x136a52bc4cb0ade 0x1b5253dc9831396 0x27a427b4a818afe) (w 0x171a542c5c91507 0x285c2e14a878cce 0x207c4074a998c82 0x26c44e584f69577)))) (q (q (q (w 0x171a4e5c4bb077a 0x1f6433487ed0ff2 0x16aa188c4f70622 0x1fda3ecc555093e) (w 0x15e42d447f79026 0x184c1db85d895b3 0x5f4017817895cb 0x192455d87aa95db)) (q (w 0x1eae03d848b07fe 0x16ea55dca8709ed 0x17f435d4afb8be6 0x25241de892a9617) (w 0x3f43e3888c9627 0x2cf602b85d4966b 0x1b4a5acc12f09d1 0x19dc17e4b5d8cde))) (q (q (w 0xc025d7c5b7174b 0x13145ac4bb18cee 0x1bfe37f8006976b 0x1eb63d68a3509ad) (w 0x39251ac07b07fd 0xef41884bb7806e 0x2eee1e9840e9773 0x1b625b0cb610601)) (q (w 0xac44244bbd8c26 0x1e543c94bbf8566 0x2f0613482c88f27 0x2f0e00780090269) (w 0x16d25e2c55309cd 0x25825e3c5ff074a 0x46c3e34bc98bb2 0x2f362d885d09797)))))) (q (q (q (q (q (w 0x2c4253dc4bb14f5 0x2f3e36b86d50c4a 0x2f46497835910f9 0x1a1c185836f0da9) (w 0x1e4c1c14bd38cca 0x1ae433785ba97ab 0x9541ba86d497af 0x11d44d04bd99622)) (q (w 0x27e602c89f89343 0xf8a16fc1cd05bd 0x17b431743e38726 0xf7e1c983de8c5f) (w 0x13421eec39307b9 0xe441da44d1872a 0x83e0e5820e876b 0x18421f0c39307c1))) (q (q (w 0x7240f746118bd6 0x3e619e80f883df 0x17e219ec5e30bf5 0x70c10145f98bc6) (w 0xe861c483a08407 0xf1a1cfc389073d 0x179430c43c78716 0x18662f2861a8bf7)) (q (w 0x75a2d7c5e70b5d 0x7040ed41d78382 0x7660e081d883b7 0x1eba30dc1591411) (w 0x17ac55f47af86ca 0x1eae15a87aa9413 0x1a37ec6fd000d 0x1bec00346f58dea)))) (q (q (q (w 0x1bee3ae8246800f 0x91a3aec75f048d 0x1da413342478ec6 0xcc63c2833084cf) (w 0x106a3afc7b50835 0x1eec20d47638f72 0x106e3de841a8ed3 0x16ba221c7bf0885)) (q (w 0x206433645af8fe2 0x19b640d866c8f0b 0x1a323dac8270d19 0x20d4198468d904a) (w 0x99e41682668663 0x1c6a3c2c82d0f09 0x204c221471b9026 0x19b640f866c8887))) (q (q (w 0x1d02398c7ed0e61 0x1e5438e47418f2a 0x1bee41086fa8e3b 0x1d7237ac8230de9) (w 0x208c3af475d9046 0x1c8640e87208ebf 0x1d2a3a2c81d0e89 0x20743cc474b903a)) (q (w 0x1e6640e879e8f2b 0x1a3cfc8050f41 0x20141234007900a 0x1d8e4028762848f) (w 0x1c5a38ac7e10e29 0x1f8439b47178fc2 0x1e6e3f0879a8e6f 0x1bf23d0c7e10f45))))) (q (q (q (q (w 0x1f843b446fd8fc2 0x1c663c387188ed3 0x1d3a39cc7870e71 0x1e1c392474f8f0e) (w 0x109621280168e4b 0x5a1cac395002d 0x226c00b43918722 0x1e8e48880168f0f)) (q (w 0x5a1c3c387002d 0xe5c00b43938726 0x107e20f8016872f 0x5a215c42b002d) (w 0x23ec00b47b99196 0x1ef647f80168f77 0x5a3dfc91d002d 0x240c00b47e1922a))) (q (q (w 0x1fc648580168fdb 0x5a402c85b002d 0x238c00b4813920e 0x5e43d80169033) (w 0x10b200ac0150859 0x34216481b913e 0x46008842c801b 0x3e2216c8b91035)) (q (w 0x6fc3c340f9839a 0x1e1e45b87a2837f 0xe5a1c3c89d070d 0x71c2d74397839e) (w 0x1e8e44987b88b5f 0x1ef23dcc8a30f75 0x23143df47bb914e 0x1efe45e87e08f7b)))) (q (q (q (w 0x1fc23f0c8ab0fd9 0x214c40247ed9166 0x201645788128fe3 0x5a409c8971031) (w 0x17843d5401790e6 0x19d457d86aa8f57 0x206627684e90a52 0x206e1a88353111d)) (q (w 0x207616982d1156d 0x207e17782eb03aa 0x2462410c4ab14ed 0x25ac0068011002a) (w 0x20961d584109047 0x20ac3c548278956 0xd442a28385105b 0x18041b548358236))) (q (q (w 0xc1418085b705b2 0x195a429c1e51762 0x4242dc5ff094a 0xbfa439c5710af6) (w 0x19cc34b8b6106d6 0x79416d830090f7 0x49c09687a29137 0x130c1df8b2e913b)) (q (w 0x2c3244fc4f509f2 0x12642d148a386a6 0xe42459c57b114f 0x22de27689c90992) (w 0x22e6146829901b5 0x22f625f84bd1569 0x1382462c48707fd 0x238e0b388cb96fe))))))))) (q (q (q (q (q (q (q (q (w 0x23fe29c88fb821e 0x141a481cb4907fd 0x294417549078aca 0x2cc2485ca2d13da) (w 0x7ec55b47718ee2 0x1a3c36a491183ea 0x247609e8b2e922b 0x294623e84830835)) (q (w 0x88a55ac10b02cd 0xe1255fc165060e 0x17943204b0d8566 0x70410f4b318bc6) (w 0x2c8c55f4b498386 0x1ffc19e4abf8eb6 0xb5c1854b618ed2 0x208a5eec13d17b7))) (q (q (w 0x19ac1854bdf8b02 0x2f8e34986bc97c3 0x1c8a5f2c0bf0361 0x114405d4723800e) (w 0x2f9e0fc85c688a3 0x2fa60948131070d 0x1af25f5c3cd0811 0xf244c64bed88a6)) (q (w 0x2fc609884e697df 0x14045efc58917bd 0x2fd607f86fc97e7 0xc325fbc13b0a01) (w 0x120c2ce4bf983ee 0x24760a0891c97f7 0x22225fec07d02c9 0x222626281c3038a)))) (q (q (q (w 0x1672503c159140d 0x1a944b64bff8a6e 0x1a8a600c5e30bd2 0x18ec2ce4c038bd2) (w 0x28e60ac8a38980b 0x1a9a603c5890a09 0xd361a68c098d16 0x302e0ab81591231)) (q (w 0x30361c6838909ad 0x2aca607c3cf09fd 0xa5c5614c118dba 0x171a609c1cb0bda) (w 0xa041874c158cd2 0x178c6014c178506 0x306612d86aa9807 0x48a60dc3491811))) (q (q (w 0x13c2e347238e46 0x1c40898166809f 0x307e23185c2983b 0x1972027c04d009d) (w 0x3fc2a44c218c3a 0x1d8c59787dd0206 0xf3c2e84c238f6e 0xff2613c61d184b)) (q (w 0x3a43914c2980fa 0x30b601f83909857 0x8824cec06b1339 0x97c60c4c2f804e) (w 0x1b6430e86ee9833 0x4c43de4c318daa 0x30b60e48c2c9867 0x30d6274844d0abd))))) (q (q (q (q (w 0x281261bc6231565 0x30ee1b28c398c0a 0x59261ec0150725 0xaa43b24c3f9302) (w 0x1b7461d4c418542 0x3400887e09887 0xffa622c947002a 0x2a5c1114c47953a)) (q (w 0x1b62625c3831893 0xd644464c4d8cde 0x31462628506989f 0x135a557caaf0b39) (w 0x1e341bf4c53897a 0x2ae40b34c558dee 0x3166591816498af 0x303a62dc1f90441))) (q (q (w 0x68406f4c0f898a 0xedc28240df81ca 0x128441141a18276 0x109c2af4c5d892a) (w 0x318634986ba98bf 0x2454559829b17b1 0x181435d4c3b9876 0xfea631c2551586)) (q (w 0x446164c658732 0x1b4433785d298cf 0x1742634c6e10c3a 0x187405b86d10cde) (w 0x1fea634c6e118d2 0xddc5e74c6b8f06 0x14fc1ac8a9498db 0x88c54b837a952b)))) (q (q (q (w 0x2a5e370867c86f7 0x2812637c9f50b2d 0x2e2c0b24c718db6 0x2452639c2231717) (w 0x2afc1c14c758db6 0xacc2cd87ef0f26 0x31e623786d898ef 0x167263dc4650965)) (q (w 0x14fc2cb4485890a 0x4ec1db850698fb 0x32064c0859a98ff 0x311c2c94c8382ce) (w 0xf241e88c3c988f 0x5400887be987b 0x264c1854c8592ce 0x4a41c94c878f12))) (q (q (w 0x322e26289b69913 0xe12646c3991755 0x323e1ab85f7169e 0x1672648c2d90605) (w 0xa5c5744c938fde 0x2dd214bc5d50ba2 0x28ac25b4b758dee 0xcc2034c95881e)) (q (w 0x1d541114c97881e 0x326e0fc836c9933 0x312a64ec12909d1 0x27bc26d4c9f83f2) (w 0xa6c3174ca18b2e 0x329648a8ab31947 0xe525f6cbed18e1 0xdd43694c71899a)))))) (q (q (q (q (q (w 0xb1415f8b1104aa 0x180c2ab89ae994f 0x18941bb86d29953 0x32b605f80da9957) (w 0x592653cca70cb9 0x43c3e34caf80da 0x32ce1f681649963 0xe1260fc3bb183d)) (q (w 0x162c36c4cb586ae 0x32e61db84fe996f 0x17e41cf879b0ffd 0xdcc0ff83089977) (w 0x32fe100830c997b 0x1d945a586fd123a 0xe241fb88f89983 0xb40704cc38716))) (q (q (w 0x160427f4cc581c6 0x174405285d2998f 0x33261a986a4814b 0xe4a665c46f07bd) (w 0x15442a580ed001a 0x333602f84e509d2 0x17c23684fd07b9 0x158c210855c89fb)) (q (w 0x158e3fe85f88abb 0x384071802d0175 0x15f424985a8805b 0x6ac14c80ca999f) (w 0x1b8c34040cb835a 0xd422a80ba8533 0xd606e80e304da 0x5fa05dc46d07c5)))) (q (q (q (w 0x13b2136c0970256 0xcd40c546818aa6 0x2cf602a8b3c99a3 0x13d2669c5ff0cbd) (w 0x33562cb89d793ae 0x192266bc08f02fd 0x22c1ca4cd9891a 0xadc2468b5699b7)) (q (w 0x140423683de99bb 0x3386266850319bf 0x6d4671c15102f9 0xeec2e14ce58106) (w 0x2d542ce4ce78c2a 0x5fa674c64716ab 0x3352675c17900a6 0x16e2676cac70cc6))) (q (q (w 0x11e42054cef9762 0x2be657c86aa99e3 0x25da679ca170b91 0x7a42db4a87950e) (w 0x2dc2e94cf58c02 0x16c42db4cf78ba2 0x33ee370867e99f3 0x164c33083ef0b8d)) (q (w 0x2d4c3fb87e30d4e 0x1f4c3eb898f1332 0xef429b84bb12ee 0x33f62d885b487df) (w 0x34061cc8cff8be6 0x13b2681c4c50a05 0x4a43d14d05874e 0x1b9c33f4d078262))))) (q (q (q (q (w 0x342e1de84f89a13 0x13d2686c5b119ed 0x1d143db4d0f828a 0x344e4f485c69a23) (w 0x139268ac41d0ab5 0x6040cc4d17898a 0x263c3f9872c9a33 0x346e14886d68e5b)) (q (w 0x335268ec98f09ed 0x14b42b38d1f8982 0x2c1c4cd86aa9a43 0xe124cdc53b0bea) (w 0x34961ab8d239832 0x136a693c4ab0b51 0xc22288c50b0a22 0x13da694c1c3038a))) (q (q (w 0x16c433d4d2b828a 0x139401e84e69a5b 0x34c61d585b89a5f 0x14e4465c8cb02c1) (w 0x27bc6064d33821e 0x303269ac537160e 0xb6c6164c0d8a6e 0x2322616c30505fe)) (q (w 0x34de18a816500fa 0x138269ccd1d0f11 0x246a69dc10f0a72 0xe2c6954d3d8db6) (w 0x28c41754d3f871a 0x350e31286d69a83 0x351636b829d0361 0x17426a3c4ab0b45)))) (q (q (q (w 0x352e3148d498796 0x353618981e50609 0x26ca6a7c61d0da1 0xafc06d4d51898a) (w 0x188c2bd86d69aa7 0x5400683869aab 0x35663728a549aaf 0xbaa6adc3ab0811)) (q (w 0x16c414b4d5d8236 0x358613a81ee9abf 0x358e1c7838b17cd 0x1b5a6b2c57f0dad) (w 0x75a6b3c6230b1a 0x1e4c1c24d698e8a 0x35b63478caa9ad7 0x35be280846d0a05))) (q (q (w 0x5d2530c1b514c1 0x13a26b8c1b50136 0x139a226c4e7089a 0xa7c11c4c35986a) (w 0xe140f88d7383a2 0xb3c1a98b9305d2 0x232469b88e11727 0x1ddc3c9807d0d06)) (q (w 0x1f6c591816500ca 0x5141c5838d1a56 0x1ddc3c98b929a6f 0x1f6c591816500ca) (w 0x5141c5838d1a56 0x1b8458389129727 0x35de643837e9aeb 0x27b46064d7986a6))))))) (q (q (q (q (q (q (w 0x35f618c88c89af7 0xdaa6bfc6130b85 0x1b8c33e4d81866a 0x361616787849b07) (w 0x13b26c3c6ed0cf9 0x6e42d44d898aa2 0x13fc02f85009b17 0xf5e1eb85049b1b)) (q (w 0x2c026c7c4c51b19 0x45426e87cf0eee 0x1752580c389071a 0x132c0084d918412) (w 0x28ac281850508ce 0x364e02a805d081e 0x16da6cac1590a0d 0x1b2433e4d978bfa))) (q (q (w 0x366e30681ee9b33 0x26461fd89911a55 0x270a33fc3170cfd 0x1e40b24d9d8112) (w 0x1b4465186d49b3f 0x23845c988589947 0x2e4e3418b5f062a 0xd4c40c80fd05d5)) (q (w 0x10a447083a7059e 0xf4c2064da19236 0xf4c2d88d909b47 0x36963388d8c9b23) (w 0x5d26d3c1551415 0x15dc2d14da982a2 0x36b626484e69b57 0x31826abc0111aad)))) (q (q (q (w 0x243c6ab4c618bfa 0xf5e0aa83d69aaf 0x18426d7c097104d 0x13245364db184f6) (w 0x36d62d885b89b67 0x13726dbc56f1495 0x11a436b4d419a82 0xe9c2034db988ce)) (q (w 0x139433886b89b77 0x2c126dec4450892 0x360c48b4dbf86a2 0x2c661ab8b189b83) (w 0x2a026c5c57f1b15 0x9e43084dc38d1e 0x371e2658d8c9b8b 0x19f22cfc59f0cf9))) (q (q (w 0xacc3234dc98dd2 0x373640886449b97 0xe1a6e7c2b31191 0x104401d80f3167a) (w 0x114c2248d0509ca 0xe9c54f8cfd157a 0x18c44878c0d11fa 0x370448285b11236)) (q (w 0x27b4487c67d0db6 0x17846be4dd18fa6 0x121c69b8cc310b2 0x1f5c5b68dd111f2) (w 0x1a0c33e86db1236 0x13b269bcdc1120a 0x368442c4d7d88a6 0x303469f81d111fa))))) (q (q (q (q (w 0x27b44cc8ad7043e 0x1fd43fc875b0eee 0x7e42ee8d630ff6 0x246c5c988c90566) (w 0x3704482867d0db6 0xd4c4e8890e8ff3 0x2324159842911c2 0x34dc69f88590632)) (q (w 0x246c34187f91212 0x1ec23fcc67d0db6 0x243e2f08cc31ad6 0xc6447088c906a6) (w 0x274647c86830852 0x28de29b8a371819 0x1a0c18c8dcf13a1 0x121c48d8d3f10b2))) (q (q (w 0x1fe46e0890511f2 0x24224e8c67d0db6 0x2db41fb85db1a6e 0x23e424389d10fae) (w 0x24141c4838b0ff2 0x3b41c347f99b82 0x14046c68a271a5e 0x166c6ba85650a52)) (q (w 0x2dc6b949d1898a 0xd4c27f838505d2 0x343447086c9059e 0x1944648909062a) (w 0xfdc1fc8b470bb6 0x1f9c3c98777151e 0x131434189d10fde 0xe241c58d3511fa)))) (q (q (q (w 0x1fe448088f90cfa 0x243a4e8cdc1120a 0x1a0c18c88c90566 0x216421488e106a6) (w 0x20f2487c8f913a2 0x74c4ef49d186a6 0xba460d83730ada 0x1ddc418837d0b26)) (q (w 0x1f3c51f878b0fca 0x23f429b8c0d16a6 0x232418d82b31aa2 0xe244868899082e) (w 0x1fe448089050832 0xd4c16782e11b82 0x3f42948b94882f 0x13141d38a6d09ca))) (q (q (w 0x2d7c42c8b0111fa 0x37044828353082e 0x105e48787f91202 0x363422985811aad) (w 0x139417c8be90b7a 0x13141d38bef14da 0x106451b88fc8833 0x15b420b88e08adb)) (q (w 0x1fe44808683120a 0x1fd220bcdc1121e 0x10642e388fd1af6 0xc5446481f90bba) (w 0x2404341838f0716 0x105c24388f90ff2 0x29da20ccdc1120a 0xc6c47e856d813e)))))) (q (q (q (q (q (w 0x20fc23c815b1602 0x121c47c8683091a 0x23846e08905082e 0x171a44cc9090832) (w 0x7e42ee89d10fe6 0x21645af88c90566 0x242420c88e11132 0x357a20cc38f0716)) (q (w 0xf3c207809f010e 0x121c41f88f90832 0x241420b8479091a 0x105e3fc89011b82) (w 0x106651d8d93052d 0x106228cc4cd0a31 0x34f220cc5b1079e 0x244a20bc67d082e))) (q (q (w 0x1a0a20bc417152e 0x1b746b647f98636 0x216636e8c3a907f 0x22661e484951b75) (w 0x13fa482c4670811 0x105c48b490987be 0x24360978a26882f 0x1402487c3a71a2d)) (q (w 0x14024e8c4cb0b06 0x19d42da49df8996 0x16e46b085b4946f 0x36ca580c67515af) (w 0x22c0be4b93824e 0x2fa61598d6a972b 0x1ae2606c6eb1435 0x30ee34785fd0dba)))) (q (q (q (w 0x26ba661c55309c9 0x34d62a989af8dbe 0xc025eac36f17a9 0x5f269bc1e5024a) (w 0x15ec61b4d3d8142 0x309e2d88c26986f 0x268a69fc35306fd 0x26b41864d57822a)) (q (w 0x3400a87ba9abf 0x31c26b0c9390022 0x31c6282850107b6 0xc341b880e9156d) (w 0xbf2074c309197a 0xf8a55bc1e505b2 0x101c208846f00ae 0x10fc285841a9ac7))) (q (q (w 0x35ae01f81ee887f 0x1bfa673c5db19cd 0x2d4a6b6c109023a 0x543f84d738a6e) (w 0x35d6434800d0022 0x35ee2a684cb1b6d 0x2a0219dc33b0315 0x36863388d938dbe)) (q (w 0x36ce249849f0021 0x264c0a289ad0615 0xccc12a49ad931e 0x36de35e86b904f2) (w 0x32164b3800d1909 0x331a40ec81d05d5 0xcec0d54cc78996 0x37061ae86a68677))))) (q (q (q (q (w 0x2440ef82c10471 0x5245fc81d69b9f 0x1d945a586fd0e8a 0x374e13086aa9ba3) (w 0x375614e84750c5d 0x28b41ae8dd305d1 0x116c1e34dd39332 0x375e08d887088b7)) (q (w 0x2b1a6ecc2b71545 0x5826edc53f06b2 0x2a0c2e34c5598aa 0x37762438aae9507) (w 0x21426efc73102cd 0x1bac5244de18852 0x378e03b81669493 0x33e26f2c2b31691))) (q (q (w 0x19e41804de78bfa 0x37ae33e88be9bd3 0x13d26f6c1450619 0x7a45bd4b15962a) (w 0x37c62628a6c9bdf 0x2e726f9c675153d 0x7945d74df58c3a 0x37de36d88be975f)) (q (w 0x34a2612c5b11849 0x2242507c383141e 0x37dc6f54d299382 0x171c2c581a09bd7) (w 0x1d444c987f3061a 0x7140e182b31692 0x1b8445d41a1838e 0xc54448867d0342)))) (q (q (q (w 0x37de54b88ba8343 0xc5444881a10bba 0x2afc40a86468343 0xacc24385e1141e) (w 0x228403e861d1176 0x22c468684190c26 0x21446c188ad0342 0x22d418a83171122)) (q (w 0x113c1da41a18d06 0x4ec1db8906941f 0x71425d8784920f 0x70c6f641c7838e) (w 0x37b66f08785838a 0x22446f287511326 0x37960d088a91382 0x2a7c55e82f91af9))) (q (q (w 0xe9c4588cfd0b62 0x1a0c18a88910bba 0x37943188deb116a 0x71c3bd8dec9afb) (w 0x6844548d7d114a 0x37942f08d28838f 0xe640328cf09a53 0xedc26b81650b3a)) (q (w 0x2e444f6873113e6 0x5143c2877b0f02 0x14dc6f081c50386 0x35f40e388a50cc6) (w 0x37ac4618d291142 0x360c45681a11152 0x14fc2ce41a19bee 0x71e29b89b08387)))))))) (q (q (q (q (q (q (q (w 0x16720d0c1a1117d 0xd7c4384cf18912 0x35f623783dc9a53 0x34a41744de18ba6) (w 0x68444a8a2d0382 0x2b343a84d29838a 0x37ae5868df69bcb 0x1e16694877b0f09)) (q (w 0xd4c18c8deb1121 0x1e2c45f81a1112a 0x1e16694878510a2 0x16d46f5c4490821) (w 0x22fc3c286829bdb 0x37de30e80a48f0b 0x7040e28dd705d9 0x269a0e2c1a1112a))) (q (q (w 0x14d45fd4dd78dd6 0x37e636e8b0a97f7 0xe641db8479080d 0x1e144ed88c29bf7) (w 0x37f623385aa8f0b 0x33f23c2c785117d 0x28c426d4dff8732 0x228420c88b09c03)) (q (w 0x2222458c5e10bba 0xbbc3b689930b16 0x29b407e887106a2 0x13140d088950382) (w 0x70645087851152 0x55c2948d2f037d 0x7046c78501160e 0x22b469487e50b16)))) (q (q (q (w 0x19f436d86e31186 0x22a42628a971176 0x22c45a441bf8f0a 0x22a445a82110566) (w 0x2e2454b88bb0f0a 0x14dc3b841c18ee6 0x230c45683530f0b 0x214408a86db0dc6)) (q (w 0x225433e86830632 0x22440df88a50342 0x71445241a18382 0x14620d0c1a1037e) (w 0xfc1da41bf829e 0x180c252865e8383 0x14662a98b16838b 0x12c60dd84b10b51))) (q (q (w 0x22fa428c4c51789 0xe3c2d741a18342 0x115e22b8db0871f 0x22ca2d7c6dd1be9) (w 0x13146b748718dca 0x22462238dbc9113 0x34da21fc5e3087d 0x153c4d448958626)) (q (w 0x21ee347887a9143 0x2fb2452c00f19c1 0x4bc45b48a98d1e 0x22c62f18b60915b) (w 0x323a459c41d18bd 0x2c09c48b5855e 0xb6c44a400b826e 0x4e636d88a8826f))))) (q (q (q (q (w 0x225646e809f1095 0x22a646e808d1231 0x22de29585350835 0x22ee0d0810b17e9) (w 0x135a45fc01518cd 0x68437848c3949a 0x26a636f8ab28de3 0xd0c26d8a3105dd)) (q (w 0x2d2635c86bb0a52 0x2d864c9898f1abd 0xef40b189ab1a55 0x130c09f84f697db) (w 0x26ac4c14bf5877a 0x27fc3e349ab82c2 0x27fe332866b0d4e 0x58a62fc3bd0b85))) (q (q (w 0xd943604c67828a 0x15dc25846058c0a 0x338609f84f4991f 0x15ae3af87df0ad5) (w 0x32223efc3bd09ed 0x14c426b4c898262 0x68437f86f10836 0x51c16b830c9a53)) (q (w 0x357e14386189a6f 0x684379871f023d 0x1c7e12c81da823f 0x335a6d8c74303b5) (w 0x4940bc4cd78256 0x1b0c33d4dbd829e 0x121c24488489beb 0x381631586d89c07)))) (q (q (q (w 0x2aca6fecdfd0b4d 0x52408f4e078db6 0x191a08fc145028e 0x1a9a140c281050e) (w 0x321c1be428786ae 0xc24026814a990f 0x184282414b8616 0x15c2824e0980ba)) (q (w 0xf3c52b4e0b80a6 0x1e963d283c69c1b 0x13aa707c60b0d71 0x10cc2cb4e118cea) (w 0x68440f4e138b36 0x24460d08910903f 0x1a379c1a10de5 0x68437a40078342))) (q (q (w 0x22f60d088bc8deb 0x2cba37fc1a10dfd 0x68437e4b2f8342 0x1d960d087648dfb) (w 0x2d2a3b3c1a10ecd 0x68437d4b4b8342 0x1d760d0875c8df7 0x227a123c1a1048d)) (q (w 0x68450e489f8342 0x31060d08c40943b 0x1c8a611c1a11845 0x68461547238342) (w 0x24760d0891c9857 0x3a2660c1a11981 0x68440e40e98342 0x35b60d08d6c903b)))))) (q (q (q (q (q (w 0x80a0d0c1a11ba1 0x1d926e8c6fd0e9a 0x9a432d4e158dfa 0x1bcc3874e1784ea) (w 0x1bf43a340818102 0x121c323470f83ae 0x159c2958ca09c33 0x26ae0a289aa9c37)) (q (w 0x444024e1d821e 0x387e4a98015001a 0x388630184a10cad 0x3102711c6ff0835) (w 0x38961bf838506e2 0x1fcc18686690b89 0x197a714c7831c4f 0xc411b4e2b8bfa))) (q (q (w 0x19cc35c4e2d847a 0x454086887e9c5f 0x83433281a89c63 0x2d0e0e58b42841b) (w 0x38ce07d85250315 0x5547048e0b13cd 0xbac013870e93cf 0x9441b3470f85d2)) (q (w 0xf6c2ea4e358492 0x159c3db4e378412 0x46c5b44e398ad2 0x2da64cc8a2d0a8a) (w 0x388a71dc3511ab9 0x4b42764e3d8736 0x5141854e3f8752 0xd2c50e4e41859e)))) (q (q (q (w 0x1edc3cc83c69c87 0x391e1ed8d949c8b 0x39260be80ed02fd 0x16d2725c3b50b79) (w 0x39362f785eb074e 0x17bc2f58a91043d 0x363c26289089c9f 0x394e2fb8a1c9ca3)) (q (w 0x2d8272ac3bd07ed 0x1dc1114b61828a 0x1e9637f87a49caf 0x3966186866b1a55) (w 0x35ae2db8d6b0b69 0x93e2f785eb049e 0x13d272dc3b30081 0x16c5654e5d828e))) (q (q (w 0x2b2a72fc00f00be 0x2b2e007805d00b2 0x330a730c12702f1 0x13146974e63898a) (w 0xdcc50e4e658aa6 0x17c41b78cb69ccf 0x1f46254cb78bda 0x2a1e1de8a869897)) (q (w 0x2aee1e281491575 0x39a634485310d45 0x1fcc60acc150611 0x54c2824e6b8f06) (w 0x39be03e82249cdb 0x2a1e4c787f3150d 0x2872404c7671011 0xb941c24e718c2e))))) (q (q (q (q (w 0x17bc2f585b69ce7 0x39d652e8e408bd7 0xe0c3c68ac51c9d 0xc5c1274e778566) (w 0x343a127c6830632 0x1b644a3898f0aca 0x393c1b78cb70ea2 0x17740fc84b91cee)) (q (w 0xbc446c867b0566 0x93c43485f1062a 0x17b4052895d0d06 0x19f437089670bde) (w 0x159457b45ef8bd6 0xdbc4f986d911b3 0x24a417484230eea 0x2d0449c8e4d059e))) (q (q (w 0x7442f788f106a6 0x1b844a989670bd6 0x25bc2f685f10dc6 0x19f4127886913b6) (w 0x17ae0e882ee849f 0xe122f6ca1718bd 0x315c1c245ef98de 0x54c5768c708be3)) (q (w 0x2c945834869836e 0x24a602d83de91e3 0xbaa49cc1011981 0x4f40b049478686) (w 0x257616882e892a7 0x1ff24b3c2d50611 0x24442e3496f8df6 0x1b437a876a9223)))) (q (q (q (w 0xffa50bc2b900e6 0x12b42d243ff80fa 0x2d2c0fb8b2e95db 0x2c96159837c95ef) (w 0x165c2cd852d14a1 0x4fc0a186fe98af 0x32de21a833c98df 0x343e1ab82af06f9)) (q (w 0x2872726ca510b35 0x14d42ce4e4f8a6a 0x1240238e589cef 0x1d743a44e59828a) (w 0x39ee1b7837e9cf3 0x171273cce790405 0x14ec2424e7d8cc2 0x39fe0a48b2e890b))) (q (q (w 0x2aea6b4cd691695 0x1c3934abb8402 0xcc1da414b8296 0x3a061ce84e08e4f) (w 0x6aa741c2630c91 0x93c4b54e8580b6 0x1240288222849f 0x117432343c7878e)) (q (w 0x124040496b88c6 0x3a260a486fe9d0f 0x13da745c6df1229 0x31be63786ff078a) (w 0x892629c50b18a5 0xacc1114e8d80ee 0x88438f82229d1f 0x841f58af28e3f))))))) (q (q (q (q (q (q (w 0x144427b816308c2 0x136c26e84391306 0x43c43a43eb8976 0x178c2f48cc89d23) (w 0x18ac1bb8b9c9d27 0x3a5e25584069d2b 0x892617c01d185d 0x1c7a74cc01d004e)) (q (w 0xd3c1774e9b8e8e 0x46c4274e9d83a6 0x3a8630e8bcc9d3f 0xa8e15582a31695) (w 0xaae2a085310f6d 0x2572751c5fd0b79 0x10e4378495d8696 0x1ed2752c4db09ba))) (q (q (w 0x87a286c50d0652 0xa2405e47b58546 0x3a9e21d86aa8513 0xcb6184832d102d) (w 0x223a40bc6650d45 0x10ec3244ea98236 0xbba755ca510836 0x13da1adc1d306b6)) (q (w 0x18742e94ead828e 0x7e42e44eaf8b62 0x3ace21c856a9d63 0x2f6a75ac62b1351) (w 0x182c0f74bdb828e 0x3ae615986489d6f 0x2b3a12ac24f04a9 0x93c55e4acf849e)))) (q (q (q (w 0x2b0e1278ac2957b 0x325ecc24f17b1 0x93c008400d849e 0x5612780148023) (w 0x2162439c24f10e5 0x93c6314859849e 0x33361278ccc98c7 0x30f2653c24f194d)) (q (w 0x93c6db4c3d849e 0x106612784189b6f 0x22fa6d9c24f1b65 0x93c5a148bf849e) (w 0xcb616a832c849f 0x17e20edc26103b5 0x76c10f4b4384c6 0x3af600688129d77))) (q (q (w 0x15aa75fc3730ec9 0x543de4ec18a86 0x5400887ec9d87 0x43c4414ec5801a) (w 0x3a7c42b4ec790c6 0x4475e4ec9964e 0x18042db4ebd802a 0x307c2b54ecb83c2)) (q (w 0x1e8a60fc6610a26 0x2f62766c00d002a 0xddc6a14cab9956 0x3b3e6218caa9a87) (w 0x6c2768c37704a9 0x31e0a880c70676 0x1b62502c60b1409 0x19ce33982d9143e))))) (q (q (q (q (w 0x33ba50fc3530d55 0x19941744cef83ca 0x340088ec29da7 0xd141a787649d87) (w 0x3b5e1ac88749dab 0x13da769ced30d4d 0x7241804ed9877e 0xddc48a4edb839a)) (q (w 0x3b6c6a68edd9586 0x35161bb8d449dbf 0x1b5a702c3771c09 0x35145ec4ee18c26) (w 0x3b660a48ed89a8b 0x36d2771c1b51071 0x151443b4ee583ca 0x3ba603381649dcf))) (q (q (w 0x3bae15e82c304a9 0x3a92776c74303ad 0xa445614ea58056 0x128471086bb0cbe) (w 0x31403146038c06 0x4400b4063840a 0x1af235dc00d002a 0x11242054e219586)) (q (w 0x137475282ec9ddf 0x38be3048e2e9d4b 0x2b8a74fc1151d3d 0x3bc630c8d5f06e6) (w 0x191a766c0111d99 0xa141014ef38c2e 0x3bde69b8bdb1deb 0x38f26d4c0891b51)))) (q (q (q (w 0x44c37f4e3d873a 0xe245794ef98206 0x2b0c146823495e7 0x3bf6104823a9df7) (w 0x175277fc0a11385 0x43c4364de19bc2 0x27a43ef4f01911a 0x3c0e22b804093d3)) (q (w 0xbec77d4f058b7a 0x275636d89d49df7 0x2dea783c68311e9 0x54448c4f0983c2) (w 0x18842e94f0b829a 0x126c25388228c43 0x3c3e5bf89a29e1b 0x1672788c4bb09ba))) (q (q (w 0x32ce0a28d2b1966 0x3c2a689cd131a55 0x24b443681b704da 0x3c5659189a29e27) (w 0x3c044368f0f0f8d 0x3bfa78bc88d0976 0x208a77fc92d1e26 0x56c77f4f138afa)) (q (w 0x21b47808b969dff 0xd605f80349e33 0x315278dc5851045 0x3c7643683431e02) (w 0x8fa78fc5451119 0x24641b5809504d6 0x7941808da905b2 0x22477e4f21826e)))))) (q (q (q (q (q (w 0x4ac4e5891912c2 0x6dc77f8f2101fa 0x16da790c13703ca 0x2ec416c836b04f2) (w 0x3c8e34d81e50602 0x2eba790c69b1e41 0xd6441886ab0be6 0x353459a888d147e)) (q (w 0x3c7c78b84bb1e42 0x25448c4d4d92ae 0xfda6d4cda902ea 0x118c60f8e3d086a) (w 0x1aac330868918be 0x13cc1ac83bd0d4e 0x20c477e8961077a 0x2244c787f316da))) (q (q (w 0x1f143e58a3f0a8a 0x4ac59a888d1232 0x6dc77f81371b52 0x5140a3814910da) (w 0x12ec4ab8d4d0276 0xc12231c1e5082e 0xe023e5c1e51e46 0x287411f8373053e)) (q (w 0xd34355844104ca 0x1e4c3a0883114b6 0x24643e78a3f0112 0x1f2c07e812b166a) (w 0xd646908cd50ad2 0x14dc0f28137111a 0x2d4a1c0cf170976 0x16742dd87e50732)))) (q (q (q (w 0x212c1b5848d04f2 0x2ec46b8897105b2 0x79442983050602 0x27aa3e5c5370d36) (w 0x1aac220832f0ad2 0x296c0cc8c7d0d4e 0x28fc3a087e51062 0x2cd470d87cf13da)) (q (w 0x22341ac87cb01fa 0x4ec0a2814710da 0x12ec23185370702 0x15547174381882e) (w 0x3b7c2bd85711046 0x118e36f81e50602 0x21cc11a8efb1a35 0x1ae45618609040a))) (q (q (w 0x1b7c34781e5141a 0x124c1e6840e8f97 0x15544e58823125a 0x25843e585290a9a) (w 0x4ac48c80891dfa 0x794460846301fa 0x15aa231c13712ea 0x387423085430a66)) (q (w 0x223425d8b851e32 0x105c2c7846310da 0x14ce35985b688c7 0x7941828bb11dbe) (w 0x2adc30582548f97 0xedc0318ac3175e 0x1f14044898f09ee 0x4ac26d89191e16))))) (q (q (q (q (w 0x4dc46084bb01fa 0x33542b287ca80c7 0x12ec446853900c6 0x223429c8f1880c7) (w 0x14e444647cb8976 0x255c03187ca90a7 0x2462031c97508c6 0x6dc6d4812b1b3a)) (q (w 0x27b43b04463826e 0x16742f987e50b76 0x212c4b8848d19ba 0x14e45d88d711b2e) (w 0x9523b0c1e5111a 0x16b455b87cb96f6 0x7c410285c71586 0x165c4b084f10476))) (q (q (w 0x2243f987e51dfa 0x136c48c87c513da 0x12ec3b080fd0256 0x255c29c81371182) (w 0x794446813b08c6 0x25d4031814510da 0x2e943e540638702 0x8fc1458ac3156e)) (q (w 0x79405083818476 0x1d8676e830488c7 0x1f2e3f78b29080d 0x21ce5918399076e) (w 0x106c4f5cabb0dfd 0x113c3084ab792f2 0x1d8676d87609653 0xe025d7c7931029)))) (q (q (q (w 0x283a1c0c1e5148a 0x283e2dc85b7007a 0x2cba031c68300c5 0x1fcc55b4a458402) (w 0x39640b24ab7931e 0x11f41e18704983f 0x14dc5cb4c5f8ad2 0x185c0ff85c499bb)) (q (w 0x35362fa8e529a37 0x23ca031c0631e0d 0x3be45284d099a12 0x367602f8e849ae3) (w 0x117e324845f0c81 0x2ea676c806d1751 0xd0c18180fd1355 0x1e4c18582cd06fe))) (q (q (w 0x5144c187db0f06 0x38be18a8f169b53 0x2c8c4c787e51965 0x32ce3e787c513da) (w 0x32cc26b8ba91c79 0x51425d8cd50ad2 0xdbc3478d929753 0x364e15383829967)) (q (w 0x30343c8876712e2 0x106c398834706aa 0x58462a8f1d08c2 0x142c4468b850a86) (w 0x255c780886d028a 0x36a478c852912ea 0x79443681450976 0x150e4ba89571966)))))))))) (q (q (q (q (q (w 0x33542b381031751 0x2ea643681450976 0x324a316c62d0db1 0x2e3c4658b2307ce) (w 0x5144298ba902c2 0x21cc4654ba990da 0x214c7808161171e 0x38bc2a18ba9125a)) (q (w 0x105c18a886d028a 0x150e10880631406 0x23da439c3b51579 0x23d44758ee71b92) (w 0x2c9c5cb4ba98a86 0x280c42b81450976 0x2ea42a180630422 0x2f62593c5431656))) (q (q (w 0x3b245cb4b2b98da 0x51425d8b271753 0x8440318a0310ae 0x2241cb40638a86) (w 0x4dc1c08d97012a 0xe942de413783ca 0x15c478945438bfe 0x303616c8254964f)) (q (w 0x4da62ac58d1e35 0x16c46fb41378626 0x954127862098db 0x32ce03681629927) (w 0x1034208846507c5 0x37de02f87bc9b53 0x38be0d88dd50db1 0x394e0f383ab0b79)))) (q (q (q (w 0x3a164368f1f12fd 0x2b6e0f08adb0471 0x79c1d58f031ca5 0x1cc451f83ea9db7) (w 0x262c3b68775131e 0x262e0d4888c87d7 0x18c4ba8edd859e 0x4540a283ea9dbf)) (q (w 0x3b9e71d888e87d7 0x223277dc6e31dbd 0x28c471d4efd8236 0x3bfe1678aef1463) (w 0x1d6677d875900c5 0xc32781c28b041d 0x3bfc4274f0783e2 0x12ec3ac8b4116be))) (q (q (w 0x223a3accedf00c6 0x3bec4ac8f139dfe 0x1d663ac84bb00c6 0x151471d89dd143d) (w 0x3b6e04c8eda9df7 0x17e278bc35f1119 0x16544bb496f92de 0x340431f4595890e)) (q (w 0x3c6e246859c9a03 0xb3c518ca311795 0x3c7624c88229797 0x12ec78fceff1119) (w 0x16aa791c0631e43 0x128432f4f25894a 0x3ca62b888229e4f 0x3b7a795c145172d))))) (q (q (q (q (w 0x393a3acc7590cfa 0x159c1a7834506e6 0xfac4cb8b9708c2 0xd160a28b8f1356) (w 0x213a1f5c74b1c71 0xf0c71149978352 0x38ec4464e4f878a 0x28b44f68ea49dbf)) (q (w 0x3cb615b83829d4b 0x255a797c0c301c5 0x75a798c7590dbe 0x3cce17582ed069e) (w 0x18c25d8f1f1e61 0x35064be8d409e3f 0xaee16082bb04a9 0x3cc62a685551045))) (q (q (w 0x208a79ac4691045 0x1f642d38ccf0a9a 0xf145c84f37925a 0xf742ec4f398402) (w 0x255c3ec892c9e77 0x3cf66678f288fb3 0x3afa66cc2b719b1 0x3bf40314ebf86e2)) (q (w 0x136c2308ec09e7f 0x263c51f84f70a22 0x223471d876d0eea 0x18c25d8f3f059e) (w 0x6dc79b4ec1922e 0x383a79bc95710da 0x14a46a28e0f8d1e 0x3ccc3ba8a3f09b6)))) (q (w 0x3cdc1ce86fd0e8e 0x51c0db8f3f1a82 0x3b0409d82cf0292 0x18c10884bb0aca) (w 0x21b478f88c1122e 0x6a0c9570eb2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,116560313385109),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(22,62871669684270893737582734),(26,66800826099900788803436679),(39,13208337187768711176199),(49,6235476935654773530676),(64,178283314408939000453610389508),(82,136905171460322),(91,1121523314164293729),(93,1035950524204638342),(99,67103426701361150625464455),(101,67102983767830900373586054),(111,7674638251220450508936),(116,51509735027119074365772026651791638532),(124,12081062043),(143,26296571781038489540403204),(155,1139543209023971481),(156,139104932700348),(165,6287759922768338561930628631150596),(181,828761849185075333),(182,16912982191),(208,421967749017640905964050751747907429482500),(212,562996686222671901),(223,1040449724912705683),(224,954875284611965093),(225,1585335794821365789),(226,9445872508951267483824),(227,12544348973408069525524),(235,1315075283132653572),(236,1315079681179164676),(237,1315111018065862660),(247,810742502202318980),(257,10847144907794660253702),(262,562997787881807901),(263,126455515504774),(270,1153054011731583152),(276,1265544484197122068),(277,15790975927630359339028),(278,16912982196),(291,1806001728584532012),(295,1040433780048076967),(297,140754199847065),(298,102266259734690),(307,126034501461787381667758092),(310,7416419879479216906373),(320,13577312602188096593959),(323,1711436586065559597),(324,1216014784571498502),(331,1040455772025454726),(332,16711950520),(337,14610330271413866733609),(341,119688268305299409180672066),(349,837766848812695697),(367,102266662445202),(371,1387141674136010772),(392,257522661221316976362240917526),(406,15238406774650147659814),(407,155039394127890),(408,124826092160020613624643610),(413,67103426629303556386209934),(414,1639378441399271468),(415,124258908332187),(418,2150175604651971321153911125123092),(422,1711436584052023325),(429,11363433064927097757716),(436,34154847844943360432480276),(438,34088081997846),(445,31434358976487867199832072),(448,1139511872942579848),(451,80273342496835),(455,27381252195),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,1459208065542299652),(464,1459212463857246212),(474,954875284611965060),(483,6612798422729536300421297610293289),(491,999917328669024391),(494,963883583378350214),(495,1035941177416278150),(496,1035945575462789254),(497,1035945575865442438),(501,89162190343223924555874370),(503,2535556245424471096730552237522982),(511,99135754491495030840434713),(523,67),(524,127008023060648),(525,15053020595190753755202),(527,923326993851793540),(529,279256165802983460),(530,932334193106534532),(532,16711590041),(533,986377388634980484),(534,119860593524899),(543,15053034108739421585474),(545,128452353245149422426816524),(550,117112082899092),(552,108313439215748),(555,138554573168781),(557,12027736547755672788998),(559,13577312604388730724400),(561,76471974510504775121125529),(578,1585335794821341201),(600,9445818456959444263057),(616,981902380739747986),(620,12544200349122673803284),(638,122608969900183),(646,1837536825943236669),(648,1531276106215890964),(652,1139534415078768841),(665,1157564207623282852),(673,132504910110884),(686,138553499295956),(689,1747458235386396716),(693,32040076422541273222185026),(694,959381083329470609),(714,279805582297442758076450619465),(719,136904298963153),(727,139104396042430),(742,89464347903039054343880729),(757,1387199398966370324),(758,111527465611576750140743753),(759,436900847075950640),(760,270242367599181832),(764,1639371844329504812),(765,1648379043718479918),(769,633901773896662843122056077474),(770,9445872508950931742893),(776,1135039063399170220),(780,1648378493358686254),(781,14430052487),(784,1085494518957334694),(790,1126021966526398639),(791,1080995317645164718),(822,1896082519909613618),(825,72845971841933581833568418),(831,140754199945369),(832,1139534415078654100),(838,1783493630414766138),(861,119860593524764),(866,436899746759016496),(888,22972247214609227875139588),(889,1751936540138848260),(890,1769950938648330244),(891,3449113),(892,170434436153382),(893,1751958533056086060),(894,1823994134176776196),(895,1842008532686258180),(896,175925887311889),(897,68723637919782),(898,3579091736498750930966),(899,1400667318371532822),(900,118211795779732),(901,11843318661460032880688),(902,180871340670984),(903,6247145584145743035067464222392326),(906,3318029),(907,3318031),(908,3350799),(909,3481873),(910,3547409),(911,732948758678933967724783665156),(912,3252501),(913,207993875794555023565875363844),(914,3350805),(915,954875284611965065),(918,124825649627337670324174870),(920,3514649),(921,176478126571600),(923,3318043),(924,3350811),(925,2629917),(926,227806659927749087301724176396),(927,3514653),(928,3547421),(930,3252517),(933,3252519),(935,3350823),(938,2892073),(939,163279154610184),(940,9297920179767735935061),(941,3547433),(942,1769972931565568044),(943,14499618272979467206722),(944,77380587507737848708366484),(945,14794766178158820032578),(946,1819512527466643500),(947,1842030525603495980),(948,14942340130748496445506),(951,12544348967910376710169),(952,4612100396326377136148),(955,3547445),(956,11364329324686472552473),(958,3449143),(961,3547447),(962,4612122914324513988628),(963,80273342496875),(969,3547457),(970,3252549),(972,3252551),(973,3318085),(975,3285319),(976,3318087),(977,756685010740740136),(978,252563344724350999821138575364),(981,4169450589554852831249),(982,1481734860644696132),(983,9445872477612233072813),(985,277331515939624790701357154348),(986,8032567097705384015269002236706852),(987,14610298737421724516418),(988,900800198816596040),(989,954843394345042004),(990,1134987379439861884),(991,1080944183911415920),(995,12544348966810663755796),(996,1013430876867526816),(997,15938892212074959347804),(998,124258572869796),(1000,34155733495849772466618390),(1002,3449175),(1004,77380587624842982482247752),(1007,12618036865013211799574),(1008,963850593599782998),(1013,136905372737720),(1014,1035908187637710950),(1016,684627416702812184),(1017,3383655),(1019,3481959),(1020,136901278630040),(1026,1008886589873487968),(1028,1652879341253935148),(1032,3481969),(1033,810728206269186100),(1035,1711436585126035507),(1036,114855812059160868717305916),(1037,16911933493),(1038,51177427936563469212387987540404125700),(1039,51177427936563469212387987541813526534),(1040,1085491219550249096),(1041,136354073264332),(1042,114362699284613),(1043,1085491218744410245),(1045,15385147558008749203476),(1046,11843372695856515293204),(1047,15973728443),(1050,562996686222655517),(1054,27649343536),(1055,16980517039),(1056,900799097895395409),(1064,1139534415213011092),(1065,136345952165973),(1068,1139543211775533218),(1069,1153054011731747021),(1076,69823768117495331263103129),(1080,132506252443855),(1081,76171182090807096301387908),(1085,138001058799764),(1092,118211795869846),(1096,1153060607123661005),(1098,1117003217700716560),(1100,1085485721992159433),(1101,828761848581095571),(1102,7859069664260307075112),(1103,983027757818548728225922727940),(1104,1153060609002791125),(1105,12080619581),(1106,1035946125218201747),(1107,9445818456959444811983),(1108,9150490364358582894632),(1110,66498779207020608142491780),(1112,37480722203628425615786028),(1113,138553499295951),(1114,68727060791341),(1115,123314344747336099095494722),(1116,7047444454062500708488),(1117,14942159953224739758086),(1118,262468981064678267941168398340),(1119,981897982156251301),(1121,257519336601526065335468851208),(1122,99136086640987943144554504),(1125,3394583752915957235732),(1132,1585389671965007945),(1137,3394583752915957219336),(1144,34155733486834873408847880),(1149,3394583752916225695752),(1151,3579051193653321211912),(1153,31435650392705809278074888),(1154,8228180212511533465736),(1155,968389374981496855),(1156,69521425950599287018160262),(1157,15384967400829514850324),(1158,990910129817165977),(1159,120960709206217),(1160,3991977687542609296293890848450006720660520964),(1162,140754468716734),(1164,136349240836228),(1166,1787965337627713540),(1172,1035941177416278159),(1180,3456759802610970293228242346074146392454111236),(1187,1387212592636117012),(1193,153933305774099),(1198,1387177408666705956),(1203,170428463538214),(1205,13577312602189103489072),(1207,33853944816841031409844268),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,3579091739247999860806),(1214,16643498037),(1215,563000536660877337),(1216,2892057),(1217,1540282755446382614),(1218,114860497212369227316109380),(1219,936859236566245509),(1220,3468379737509561810952),(1221,1116961432769306674),(1222,118211594543302),(1223,3383639),(1224,257517825333530544712202788872),(1225,3383607),(1226,279244069295800328),(1227,5608373195093926363160),(1228,3416445),(1229,4612194978516762697788),(1230,153934379556871),(1231,1396149972701143081),(1232,131401304367238),(1233,153937466564628),(1234,140753462083795),(1235,1153060609606951132),(1236,139104194666718),(1237,423386199433093140),(1238,1860038328989499417),(1239,139104060448988),(1240,1531274456680013844),(1241,14430126233),(1242,1013428127551529110),(1243,959382182841196677),(1244,11363464594523139842073),(1245,1387154318519672857),(1246,139104932954332),(1247,1062970470419103796),(1248,16711590057),(1249,1013411081497002120),(1250,3416349),(1251,2892061),(1252,990909030104211609),(1253,31133234447846165530722324),(1254,227799103071384261606796066828),(1255,227796987340496953565346168844),(1256,14698602646),(1257,32040039506532928642973762),(1258,139104932823228),(1259,1589822351347433494),(1260,101716973527080),(1261,2072825),(1262,3121461),(1263,122060489285782),(1264,14430126230),(1265,14430150806),(1266,62870046267194771252543621),(1267,8191322753158112985223),(1268,13245226163519336554518),(1269,8296391996328656499407974377340932),(1270,3416405),(1271,2892117),(1272,1040455773166575782),(1273,3514721),(1274,2892097),(1275,176478126587984),(1276,113260906021007),(1277,169878707732528),(1278,1932097572764876880),(1279,37782326446705681365180436),(1280,123709488251030),(1281,101715093651496),(1282,140754468438189),(1283,122060220735623),(1284,76171182140342292813521032),(1285,1013428127148458119),(1286,139103322210492),(1287,1017930077441392789),(1288,689132662241525788),(1289,227053312294950),(1290,6198795141428650868776),(1291,152458630924802334858062705820768063848457),(1292,1116976830227316788),(1293,1153060609002799292),(1294,262470492037476332793191841836),(1295,1711436585126035509),(1296,959370087072440467),(1297,176473294159880),(1298,7933005284632488460420),(1299,120960709206164),(1300,21476401200),(1301,112713432350856),(1302,3416373),(1303,120960574455941),(1304,4612068869479248314397),(1305,25692699239112873404039188),(1306,99135754491495030840434705),(1307,15839420612),(1308,118211594494087),(1309,15503769766),(1310,3579082728199984545812),(1311,3514709),(1312,16980582584),(1313,175930249486384),(1314,14647178701573504253956),(1315,123709488152726),(1316,1139543212849635536),(1317,9335052421375286984858),(1318,12581147876616525348872),(1319,9445872500154973159629),(1320,123314603042287727034376258),(1321,139103322153148),(1322,140752589553817),(1323,123709756727494),(1324,270242367599198216),(1325,85838345315539249942134796),(1326,20871364668),(1327,102767992384756315276853301),(1328,905307647808536721),(1329,37783433305389451108917273),(1330,1391681012522254396),(1331,37783433282875301464145940),(1332,129757540491469),(1333,270242367599198228),(1334,117112082866324),(1335,9187383865151929393300),(1336,1445688469291941908),(1337,96723548317138181417304105),(1338,15167946861),(1339,117111948648584),(1340,1585335794821480533),(1341,3468402264857574031380),(1342,8191210136778948354190),(1343,117112082432133),(1344,140754267414718),(1345,257522661627167870579594543126),(1346,272378244514514778272773226518),(1347,124825428261900238379884582),(1348,124258841370820),(1349,8855455092055700259016),(1350,9187433413538822389784),(1351,3449161),(1352,15839543333),(1353,3121473),(1354,563017030140674077),(1355,2040049),(1356,279807698323500495343442247728),(1357,270245118056202260),(1358,2892105),(1359,124259109773476),(1360,1017933926403367090),(1361,175930249445405),(1362,1017930627264094341),(1363,1387154318989631508),(1364,11438107356463546908710),(1365,169328817643540),(1366,209460992057364),(1367,31435650392705809278091272),(1368,31435650401713008532832264),(1369,140754468847838),(1370,1261023840260128773),(1371,4605248180502201430216288426346504338872090628),(1372,2629913),(1373,13209409045030117236743),(1374,1135039062660972740),(1375,130870057179804107303755784),(1376,12987192443760871604248),(1377,1139514621721690274),(1378,3449129),(1379,4612235510914550038588),(1380,4612235510914415722556),(1381,8191336257911895941255),(1382,227052506890262),(1383,9298240001319292731525),(1384,169328817643556),(1385,1878069772278399036),(1386,99136086640987943144570948),(1387,1017921280006226052),(1388,1153045214095081632),(1389,1017908634884292744),(1390,684600475916083224),(1391,139103389196484),(1392,139103389196452),(1393,170428463489062),(1394,1040455769877504071),(1395,1139534965237235890),(1396,95668787273862),(1397,109413085282471),(1398,8302034753246343725201),(1399,12544222866021097578525),(1400,3210102802479491235860),(1401,32039854985043498058162180),(1402,12544803873804409020498),(1403,2150098843603384418182525842767876),(1404,4612172460519632535612),(1405,124257968619629),(1406,23689936956),(1407,436900847075967036),(1408,950367285595668612),(1409,1540282755446382662),(1410,279256165802983444),(1411,1585329197751697481),(1412,1153054011731607725),(1413,1153060609606951100),(1414,175929444237353),(1415,954831846989602900),(1416,138000387637410),(1417,8855401035659521876039),(1418,3468379744108309430294),(1419,120960574963913),(1420,1711436586065731629),(1421,1265580222016356412),(1422,2695465),(1423,257515709381291302889053274120),(1424,34155733401264832295256072),(1425,3547417),(1426,1441214007326769193),(1427,136354543165644),(1428,1135039063399112876),(1429,1153054010657570978),(1430,114860497212360430753120276),(1431,1787965337157812228),(1432,1657386792460812336),(1433,13154230309),(1434,12544902944752088555602),(1435,1261048030589820948),(1436,1261030437330010129),(1437,1017933926738911410),(1438,127008760733831),(1439,1531305793096949828),(1440,563003285439946777),(1441,1639371844329504829),(1442,34155733401264832295149588),(1443,99136086609449551411879961),(1444,5192923331761277002917761473871892),(1445,1783483730447679532),(1446,99135754459968184181399577),(1447,1445724207111176252),(1448,1711436584052219964),(1449,15385147558010427047996),(1450,202866405638224),(1451,34156139369260889183748144),(1452,959382182505652377),(1453,141303955292272),(1454,140753462124734),(1455,16711491737),(1456,1860038328989302809),(1457,3579051200253008257044),(1458,2531609),(1459,11363577184513824161817),(1460,15385147554160458506269),(1461,124259109470341),(1462,3481929),(1463,2695449),(1464,154487894016080),(1465,1139548159443697837),(1466,18858098736),(1467,756683907134595081),(1468,3579082725447514095624),(1469,139103388934308),(1470,16980582641),(1471,2793753),(1472,1265558230038773780),(1473,12544222866021097775172),(1474,391859901523271705),(1475,1134975282328608853),(1476,3481897),(1477,163279154626568),(1478,391858252255797268),(1479,391859901523238932),(1480,3210102802481169088534),(1481,117111478493331),(1482,7416419867933875028103),(1483,3394583760612538630164),(1484,15973703870),(1485,117653516034101),(1486,140754468847806),(1487,3579051201351513407517),(1488,1261048029516038149),(1489,170427859386390),(1490,1022420481855627428),(1491,122060220833942),(1492,54407270107234621030866966),(1493,110514073043025),(1494,1540278906014556182),(1495,3023169),(1496,1022418282630906004),(1497,3579060210201847570461),(1498,968391031027835033),(1499,62870636617056572025143429),(1500,257522661221316978011508359190),(1501,1040445876621869191),(1502,137453853196399),(1503,131951059410985),(1504,1080961229026295973),(1505,116558434312327),(1506,1139534415078768788),(1507,132506319429833),(1508,9150657041529354633318),(1509,562996688168853533),(1510,15973802182),(1511,9445818455308029493410),(1512,138551887462461),(1513,1396256636872384534),(1514,29059702832),(1515,9445872506202152796324),(1516,1153043562075881634),(1517,170430141284371),(1518,170428463259667),(1519,136354408882380),(1520,170429872848918),(1521,1153060607593251003),(1522,8191210140627239051399),(1523,13208337187768711561257),(1524,238051851206697),(1525,7674777890300112208007),(1526,255041945254959759420305866760),(1527,118211594543305),(1528,990909030104211589),(1529,1117010919182401686),(1530,12618036865012607426579),(1531,122060220809239),(1532,1396143375027191815),(1533,1585329197751640141),(1534,1261048030589820950),(1535,1585335794821406800),(1536,208924121587772),(1537,208915598762076),(1538,12987016794579311231025),(1539,118211393142934),(1540,1711436584052031547),(1541,136353871487108),(1542,815249950523097250),(1543,1040453574143418569),(1544,139104396099806),(1545,1139542110049312935),(1546,108210298305266001851695142),(1547,170427591024662),(1548,1711436584051941421),(1549,208915598639163),(1550,1261054627659587589),(1551,103374595819432220456828935),(1552,1153054011261845680),(1553,168797668150216573936684183442075429158916),(1554,130857387614409),(1555,132506655056073),(1556,99135754491495030974652441),(1557,207993875794555024665588318212),(1558,7268863942938726662278),(1559,10920940888539839766533),(1560,76171551124778208997392574),(1561,76170185763930494244798588),(1562,9298167939327208341652),(1563,1153060609002840271),(1564,1153060609002537133),(1565,16980517084),(1566,65894390187793823386845316),(1567,194065480204296),(1568,1819512527466668073),(1569,139104395632813),(1570,981902380337037398),(1571,257520848090887012944982867976),(1572,11843278096073809510408),(1573,31434764813864688064708633),(1574,130857119236286),(1575,16644022333),(1576,999917329072046230),(1577,1531276106215891012),(1578,16644825292),(1579,1010265462141191375150966882370),(1580,238045945315336),(1581,10920940922624901677064),(1582,1117025213370474697),(1583,4169428084752130891798),(1584,1153060609002537147),(1585,633901773896662832675353378978),(1586,12101951378659562012680),(1587,1261055726097432584),(1588,1121528813870366817),(1589,2941239),(1590,16712081639),(1591,8296352310013454361379438493581316),(1592,8523395679379461947524),(1593,31433842382079911780335624),(1594,139104932839614),(1595,279805884528897655133587054600),(1596,1126021966526472382),(1597,8855446076609772716231),(1598,1585335794821480477),(1599,999917328869679127),(1600,154487894032464),(1601,3579091732646768836616),(1602,1080983771162443888),(1603,279256165601640470),(1604,7859209291242790887558),(1605,968391031363379333),(1606,110510046060613),(1607,9445818456958974501009),(1608,846779546430898324),(1609,72846304045459243500118178),(1610,72543814246074809807143048),(1611,114362699792517),(1612,13023869716791220813832),(1613,463904849701183510),(1614,959382182505652371),(1615,3837386672181287919624),(1616,3579091739247865643028),(1617,9445858997602965242062),(1618,9445872508401847353550),(1619,9445818464105330393233),(1620,1153060609002741965),(1621,9445858998152183775394),(1622,6493974569610130817159),(1623,1261048029516054535),(1624,12544348966810663755801),(1625,10330505457795518857223),(1626,175930249445421),(1627,1639378441399312428),(1628,122060220809287),(1629,33853944681730844303654916),(1630,170431214927919),(1631,1396172512689307655),(1632,421967749342159459622477478531062644752388),(1633,1139534415078768836),(1634,7674638256168252850309),(1635,14698602694),(1636,1711436586065690677),(1637,1076486768202145926),(1638,557137400726875964603970633879),(1639,1153045213558153376),(1640,119859452272786),(1641,1153054009718317232),(1642,3579091739247999860758),(1643,6789217058628868120709),(1644,13577312604388730871825),(1645,63778253305456582278062212),(1646,37782510914158511343714324),(1647,69521167673658758919274630),(1648,12617996332616565071891),(1649,828750302635163783),(1650,101165338599559),(1651,13208377720165357969481),(1652,34156213156237184021954608),(1653,828750302635262087),(1654,37782510954696409709248534),(1655,882806694182461588),(1656,1585320401322975249),(1657,13614192579538177277990),(1658,132506319233197),(1659,1121527164602957921),(1660,15839584420),(1661,16712081592),(1662,15839584452),(1663,15503753325),(1664,111229698309275175898185797),(1665,118211795796118),(1666,120960574890132),(1667,7859128219301800099880),(1668,9335173998771398639668),(1669,12618036868861838041110),(1670,136905171460193),(1671,1441220607819104301),(1672,10810269458237556883522),(1673,257522661627167870579594543129),(1674,1008927827197329615),(1675,120960709206212),(1676,10478448742390829391892),(1677,13208377720715449483311),(1678,1860034480363323414),(1679,3579091739248268337174),(1680,563003285842878486),(1681,14020966716625669029933),(1682,1711543788650594349),(1683,9445818456959444656288),(1684,3791296842547661555304992802129661419673665540),(1685,1540278906820018201),(1686,137454457340082),(1687,120960574963845),(1688,124258304163973),(1689,3579051193653321211926),(1690,139104060448981),(1691,170430141087763),(1692,1445703314645237782),(1693,12544222866020157857817),(1694,7416419872882147139734),(1695,175930249560117),(1696,5030456037479264298624635808423960),(1697,140753663410351),(1698,9445732859425439613078),(1699,9445818456959444811977),(1700,1071983720075485385),(1701,127008761307337),(1702,2535581007852476998544656895000622),(1703,1153058959735447774),(1704,14430150809),(1705,72844237712862870622011528),(1706,1153054010859184318),(1707,1261055730124234777),(1708,132506252345497),(1709,936859236700323973),(1710,11363577188362316300317),(1711,1648378493358686247),(1712,981901280825409620),(1713,8818579612809165349060),(1714,140753462108350),(1715,140753663287486),(1716,32038674249289998237212676),(1717,1062973768954380456),(1718,15089819494550180372486),(1719,118211594543254),(1720,18777495616067495370447636007959568390),(1721,15385147560759206117436),(1722,981897982155882520),(1723,34088887402518),(1724,562984041838952470),(1725,1139534415481462938),(1726,1076477972109123718),(1727,13208945174268498165830),(1728,138551150084251),(1729,2040033),(1730,1878068121400131637),(1731,16712081633),(1732,1013427027905642644),(1733,140752589553809),(1734,122060220809351),(1735,122060220833927),(1736,127007083274375),(1737,175929444253743),(1738,999917328870719623),(1739,139104396001444),(1740,16712065247),(1741,8744680027829260558468),(1742,999908529421893767),(1743,1261048029516054545),(1744,139103322136766),(1745,1040442027995627655),(1746,138003609215111),(1747,1013428127148482695),(1748,8486466154740724072582),(1749,1153045214430683344),(1750,120960574455955),(1751,1085491218744549509),(1752,1747425245675167748),(1753,1013429776953188487),(1754,15503753380),(1755,77380587633858430155210914),(1756,140751515803838),(1757,117111948648646),(1758,7932928713543084351635),(1759,279252317310787604),(1760,14020088513049064284205),(1761,140754468741310),(1762,1135039063399170237),(1763,122060489285767),(1764,16980582625),(1765,13577312605488242360361),(1766,15680241429891399680048),(1767,779215655408902277),(1768,252559716987521837668862312452),(1769,15385147558008279416877),(1770,131957436235919),(1771,1139548160853287132),(1772,1441220607818833937),(1773,563017030140936221),(1774,34155991763780352061521928),(1775,235846922043400),(1776,8523413693230765883526),(1777,1261030437329993745),(1778,163280832479254),(1779,139104396042404),(1780,950360688592978068),(1781,1067465825119142024),(1782,1017926229218066568),(1783,139103388999853),(1784,118211795820692),(1785,117112149975204),(1786,1157556511042060466),(1787,9298055312498387615868),(1788,139105000104124),(1789,110506354991173),(1790,1153045214430617760),(1791,15839584325),(1792,1391662868097286164),(1793,1080943081916342345),(1794,137454457438383),(1795,139104932970718),(1796,122060220457095),(1797,122060220211335),(1798,1040455223679312073),(1799,140754468700333),(1800,1022438075987951764),(1801,193520556818509),(1802,262463237744553761983627837444),(1803,1085498366040055973),(1804,111225344864159682557190192),(1805,3579078225700204462100),(1806,423386199433125913),(1807,1008926177124515936),(1808,77380587633858429484122274),(1809,262470492037476332790507159556),(1810,1819630178432155689),(1811,124833028351989302738337814),(1812,130881457479341632779501590),(1813,1153060609002700976),(1814,828759099802173573),(1815,75566719199019676841803926),(1816,116551789518869),(1817,14161494171),(1818,12685050031),(1819,1040455773166313607),(1820,119687567288493311217205314),(1821,1387155418031472669),(1822,2150158272886700121074969509773318),(1823,990909029500002437),(1824,1396163717401845785),(1825,20771337592410081520240228794185924652),(1826,2150187984958800258232302042628102),(1827,1040453574143393927),(1828,828750302635253896),(1829,8707818078075520057476),(1830,1010265461698437987236542365762),(1831,2150190460839210870385628521054212),(1832,8486502191235465855176),(1833,129755862343813),(1834,99135754595085519656919108),(1835,89464347790445215167488017),(1836,12618969110132251762695),(1837,7859051647112414560389),(1838,1540282755446358035),(1839,8191336262859966857351),(1840,7859141725702904266899),(1841,1139534415213011140),(1842,1139534415213011077),(1843,262470492037476332793527484460),(1844,1711436585126027349),(1845,130881457452319483045068838),(1846,122060220711065),(1847,89464347903039054343864345),(1848,18777597050402363529304283675741339692),(1849,1441181021038223381),(1850,391847256468660249),(1851,1585320400853270605),(1852,262474118076930293647676858374),(1853,21476401212),(1854,13208422760010325221414),(1855,14647106643978392584196),(1856,12544200348022356475909),(1857,111225344837124888237309997),(1858,1116976278860898357),(1859,178284826525543290864759021572),(1860,15089828501747421822980),(1861,139103322226878),(1862,89464347790445215033270289),(1863,10920981455571303841800),(1864,756651469326983189),(1865,208915598762037),(1866,140754468790447),(1867,1085491218744918212),(1868,10920940892388331790341),(1869,1000345016090395721732169203716),(1870,1387137825308483604),(1871,83568588398613),(1872,16175128774),(1873,139104395755684),(1874,69287733488148979809861342941117825030),(1875,14020088496555383365692),(1876,1134975281522974741),(1877,555401969594952438438998576675246869856304),(1878,1540278906820018195),(1879,16175128742),(1880,13208364209916567142441),(1881,262472306053471627632225853506),(1882,1139537714419056815),(1883,9335119953376042066052),(1884,13577312604388730732585),(1885,6004316232610902849048475720794116),(1886,981897982156111924),(1887,222108462866476),(1889,1135026966690889852),(1890,1035947774888738918),(1891,1008889885857849365),(1892,98966247743509),(1893,132506319167657),(1894,981897982156013608),(1895,77380587633869977107734690),(1896,105015844110498),(1897,114859316620739711664037924),(1898,1819512527668027438),(1899,92367365840936),(1900,1540278906820042759),(1901,9298239987572444135557),(1902,136347831148597),(1903,1387245030376644658),(1904,140752388079727),(1905,88520953921552),(1906,127006747828393),(1907,11364329324686606770226),(1908,1261021641035620359),(1909,1085469776657326242),(1910,1747420847360221188),(1911,8744680039376146169992),(1912,13504412838869617721397),(1913,111225344837137533896097839),(1914,10847144917140509089798),(1915,93702598165064095688187910),(1916,15089819494548301324294),(1917,4612172453919945277469),(1918,136345146531861),(1919,436895898602479645),(1920,136349643087893),(1921,126455716831366),(1922,76171181955672715442585733),(1923,170435509895190),(1924,139103388934313),(1925,136349710737540),(1926,1117016417277452433),(1927,187472571211796),(1928,391859901389021204),(1929,9297717512835426828341),(1930,238050106089492),(1931,136347830951989),(1932,9150269658286537719830),(1933,1585329197751697425),(1934,9150670551779823460556),(1935,77682634256467102534393941),(1936,1116946039740997685),(1937,74959636293042664276418645),(1938,9445818456959310471328),(1939,9445818463005617758384),(1940,1117016417612972236),(1941,3394592769464886042644),(1942,175929444253713),(1943,7674777876553801015432),(1944,1139547060267884750),(1946,1117024113858846924),(1947,77380587624852324035919896),(1948,3800421137435081228295),(1949,589329282504815960586917822598),(1950,77380403053829352515510432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596569,get4 s2596569 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596569 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x260c3ed87771dbd 0x3cf2760c2cf0276 0x6dc4968f370fb2 0x38ea76fc95710da) (w 0x14a4446811b1c02 0x1ae413c8d449c03 0x3804347857f141a 0x35041678ec1036e)) (q (w 0x3c7c46080630976 0x3c8c4ab875910da 0x350600f82ee8eb3 0xb3c71d8b651aad) (w 0x1d64760c88d1aaf 0x241da406380c6 0x3c7e0a48f388eb3 0x3c8e0fb83bf1721))) (q (q (w 0x2452196c9930659 0x1b4e34786d308e6 0x38626becd7d052d 0xe2471e4f339022) (w 0xd6e1ad881e9c7b 0x2f6240fc51b1d79 0x24541bb8ac3140a 0x37fe6ff84d6940b)) (q (w 0x2c560a481f71629 0x3ade2da8eb70b71 0x16e279bc08b1231 0x175279cc3ab03da) (w 0x18ac2e94f3d80ba 0xeac0f38db49e7f 0x38ae2558e2a9e83 0x5400680110f71)))) (q (q (q (w 0x3d0e2ed89608f73 0x93e12a824f1e7d 0x95256fc3a515bd 0x25c79b4f3f86ea) (w 0x352630f8d489e6f 0x16da7a2c00903dd 0x3b7a134cd6b04d2 0x12ec4468eff1aae)) (q (w 0x355e36e8b7d11ea 0x19a416982d11221 0x3b461ba8ed09dff 0x3c864ab8f2111e9) (w 0x2a441774f4796fa 0xd4426d87cf0eee 0x19bc294888d0236 0x17f425d8b0b1436))) (q (q (w 0xef44884a918dd6 0x1fcc67c89610bbe 0x1f140e881d303aa 0x19a416982d11692) (w 0x14a470086af09b6 0x17f448b89690976 0x16da169ca910dd6 0x19bc349836704e2)) (q (w 0x1bac2fe82d3134e 0x23d4446811b1522 0x355c5be88dd1e8e 0x1a4e3178b9c85a7) (w 0x39406e828f0591 0x1abe2c28ecc851f 0x1b4c09c881f0d79 0xe141b7834318ea))))) (q (q (q (q (w 0x59240fc68f0706 0x246be491180d6 0x1cac516835a9523 0xda40b3814303ea) (w 0xd44159807d17da 0x38ec1ce8efe86b7 0x1ddc48587f71d3a 0xd443ed87d30fae)) (q (w 0x1a4e36986929693 0x3ae25f6c33306cd 0x1f42f84d578be6 0x2cc42f6895a8be3) (w 0x38ea2f3c5e50bce 0x2c7446245ed859e 0x223258ec01d1d32 0x25c41598b9f973e))) (q (q (w 0x12ec47a88dd05a6 0x18547384e9d93b6 0x1b7c7608ede9ce3 0x3ca42d34ec192ae) (w 0x23d474e8ec09dff 0x27dc1c24ec193b6 0x3d1e0e982e893ef 0x3ca25cfc4bb173d)) (q (w 0x18246db86d50da6 0x230450686b91c6a 0x2692506c6df0d1e 0x208c33d857b0c52) (w 0x38042a68555059a 0x3a744ab86df141a 0x1a3c25d88f50b62 0xacc5cf4e9d93b6)))) (q (q (q (w 0x182c6a24b9f92e2 0xb3c70086b9036e 0x1f7c4bb813b0aca 0x22341ad8b4910da) (w 0xef45cf89570dbe 0x25a43478e9d12c2 0x25c42f088c1122e 0x3b0447a88dd05a6)) (q (w 0x1342169c9db0976 0x88a07dc0fb0a4a 0x27ec175435b80de 0x23d477e82d28a4b) (w 0x20c48c42d393b6 0x1ae60a48f228c17 0x324062829d1e75 0x114601c8450853b))) (q (q (w 0x30da286c69f0a19 0x1b94647469f8dbe 0x71637581c493f7 0x34f2576c1bb15d9) (w 0x1bac7154b498632 0x22f61c688bc973f 0x1bc242cc58b10b1 0xe2c3d246f18712)) (q (w 0xc4e18984628f4b 0x21a2231c54513fd 0xe2c72248698af2 0x31e00780c693ff) (w 0x393a61bc5e31a99 0x17947384c8f8716 0xa5614a829c9a7b 0x3bda14ec4c11c35)))))) (q (q (q (q (q (w 0xe247554d4d800a 0x34a645e8d289c37 0x19ca5b4c35f16d1 0x109c06341cd839a) (w 0x19ce5988e1a818f 0x2cc648a8eb51b6d 0x2ada633c07d18cd 0x87c1118bfb003e)) (q (w 0x1e0c3ad87e51a6e 0xa743e787c513da 0x17740fc84bb09b6 0x2ade1ba8c62853b) (w 0x388a631c57f1409 0x257a70dc48100ea 0x59a715c5e10bbe 0x2b42214e4580f2))) (q (q (w 0x110e4ed8f20815b 0xb3c2218e011419 0x110e4ed88f50976 0x283624f84930019) (w 0x3b941c08ae10e4d 0x1f12393c5b103ca 0x171a570c7cf1cd6 0x386c1fd4c6b98d6)) (q (w 0x32aa700c5e107ee 0x23043018c4318aa 0x110c4b886dd0d1e 0x3b7a621c9db125a) (w 0x2adc2d74cab828a 0x2ade36e868f1d2a 0x27b426d85291875 0x2adc4b089770fa6)))) (q (q (q (w 0x276c22188c10976 0x2adc2b28ece956f 0x1b7434788c11886 0x2ade4ed844312e2) (w 0x310e4ab86df1955 0xdd416c81890681 0x2b7c56182551046 0x16c47028d4b1bde)) (q (w 0x3282655c68f1182 0x276c62184bb10a6 0x2584159829c9c0b 0xa762b288531956) (w 0x245c4b48c431c0a 0x276c46e892d0886 0x214c53d4c43956e 0x177410f4a7b93b6))) (q (q (w 0x25a414e8a7a9c0b 0x23744968443122e 0xa766218ab713b6 0x1f6c59181611dbd) (w 0x1b7c62184bb09ea 0x29ee4ed829d12ae 0x3c4478c85111d65 0x56c48b89690976)) (q (w 0x1cac4f68b8508c2 0x2e1676f888d02c2 0xa744ab86df1886 0x21b214eca7b13b6) (w 0x23040a28a7b8626 0x310e4ed8443125a 0x24b446089ab14f5 0x29ee14e89db0886))))) (q (q (q (q (w 0x3cb4068804b0511 0x1c640328895056e 0x22dc38d8791081a 0x1cc41db83990b22) (w 0x2e3c7888b970e5e 0x25a425d886d02c2 0x23041898569122e 0x310c2218211125a)) (q (w 0x276c53d8ab7053a 0xa2656687288097 0x1b7c14e8c431709 0x29ec4ed804b12ae) (w 0xee440486188097 0x3ae4131837106e6 0xe0c4bb8b031c32 0x1e4c4c78811070a))) (q (q (w 0x166c3f787e30fd2 0x121c15985e10976 0x1d9a189c969053b 0x98c38cc37106e6) (w 0xe141c184d90ce6 0x1fa43c989ed1022 0x16745ab87ef0fca 0xc4c2b4856710a6)) (q (w 0x12c2f08969090e 0x276c46e8ab70566 0x1b7c4608c628627 0x110c189895709b3) (w 0xd8c648431393b6 0x16c45bd8a0f049e 0x18c2ed896103ca 0x2adc02583e50626)))) (q (q (q (w 0x276c460896909a6 0x1c9c4b0404b8886 0x16da189c3e50bb6 0x37f477f46738d62) (w 0x1c9c6678f308e4f 0x255c36f892d0fb2 0x344c3348b908e4f 0x1d6c75d47d9828a)) (q (w 0x20263a387ef16ae 0x22de1e9820b1475 0x12a4ebc9d70b35 0x1b6c5024a7b9e02) (w 0x2ade7488854940b 0x2b3624687331e59 0x18b62c683770c59 0x1e4c5bdcebf0705))) (q (q (w 0x165c2f787ef06aa 0x2e1659786fd1c72 0x2e3e2d782931d5d 0x156c146851b0dad) (w 0x269c2fe86030cb2 0x1a3c5858ac30c4a 0x20fc561428d8dba 0x230434786dd1616)) (q (w 0x180e04781768ab7 0x16c46558adf18a9 0x1e4c51486d8907f 0x33a42b287ef0c26) (w 0x1784243829d0b3a 0x25a4347883f125a 0x202214ec5390566 0x2e1437e8bfb0906))))))) (q (q (q (q (q (q (w 0x14e408381190566 0xf143348a829013 0x177440481491e3e 0x223414e896103f2) (w 0x245c46e855b12e2 0xb4c17089db12d2 0x29214ec04b0976 0x3b1a2adc5b10c52)) (q (w 0x1b6c02582d30cfe 0x2ee214ec29d12ae 0xa72404c1f90bbe 0x1fdc60a483f9b92) (w 0x1fde3ed87d70f06 0xb4c41f84d90539 0xe0c4d68788853b 0x263c37b8c1e85a7))) (q (q (w 0x1e243c684d99326 0x2d7c764804a907f 0x2341c84a83853a 0x33bc44d83810756) (w 0xa744e08a829137 0x219408788849507 0x27664ec8f0095bf 0x2a0c14e82110096)) (q (w 0x2a0c53d4b858886 0x3f45c2889a94f7 0x24b414e88c10096 0x1d9a44dc4431506) (w 0x12a5c2c2af054e 0x29ea5dcca831dfa 0x2ee447a829d026e 0x276418941379506)))) (q (q (q (w 0x226c09b89710886 0x18c108804b09a6 0x12e5418969053a 0x18e20084450769) (w 0x12ac56186250cad 0x1a3c36e828d1616 0x62429341378bfa 0x2b0c5f18254851b)) (q (w 0x540068396853b 0x37244aa43138022 0xe8c6ba444392e2 0xedc63246258796) (w 0x25f64be83849137 0x1d924ecc98102c1 0xec2764a7b8e2a 0x6c2541c3b316d6))) (q (q (w 0x2ee62be8b0b8186 0x16ea5f1c5b1153d 0x208a60ac609075a 0x2daa621c54f0aae) (w 0x1d92632c5b103ce 0x2cc2648c34706aa 0x2cc634786df0afe 0x2cc2655c4ad0821)) (q (w 0x2cc62a98dc91182 0x2cc449e86e91b85 0x1ca44c98e4106de 0x2cc6025814502c2) (w 0xa7c1bc85eb046d 0x1cac516831f12fa 0x7c472087310f22 0x268c3948993061a))))) (q (q (q (q (w 0x4e22f5c2cf028a 0x1b4c2c28e1f128e 0xfe24a3c6db18ea 0x80c2ce83bf0872) (w 0x2d2c50e874b08fe 0xe12667c5670ad2 0xd3e1a782ef04b2 0x472c8ccf113d)) (q (w 0x105c5a5874b0406 0x23644b24203828a 0xd3c10185af18ea 0xb3c0a2830d0b7e) (w 0x39041b9837106de 0x39041b782cf128e 0x2db43c887ef0bd6 0x2c8c5168993131e))) (q (q (w 0x1cac394872f0e62 0x80e59882111346 0x152422d879f0fb9 0x166c26089bb00a2) (w 0x13d427c85971c26 0x17ac4a38c750aca 0x3904186836f1662 0x28b44c9898f0fde)) (q (w 0x268c39587291646 0x5142df804b0d36 0x23d2101c203059e 0x80e101845b93b6) (w 0x16bc4b882b312f9 0x264c3c88e4106de 0x23740b087290e62 0x80c18d8683028a)))) (q (q (q (w 0x17ae4c08b068a93 0x1cc436d8791103d 0xc6c68482b302c2 0x152446388f5028a) (w 0x1d2c6a642038406 0x21b22a4cb4b0dfa 0xe42101c9db0406 0xeb42168011002a)) (q (w 0xe34279479f8766 0x434446438b8716 0x1f76172837c871b 0x1fba40fc0490f49) (w 0x80a38ec0d30e3a 0x50c4884203871a 0x236610188f4871b 0x892488c1d30341))) (q (q (w 0x131c3cf49479ce6 0x105c167891092fb 0x13dc2b4881e9223 0x1d6c4a3481f89ea) (w 0x32040b249478f26 0x18a42c68e069663 0x80e4ed82029903 0x3af2667ce110b69)) (q (w 0x182475e4cef8aae 0x26fc7078bd90b0a 0x33ba4dfc8970d36 0x320474a89bf0a9e) (w 0x80c47388d90db6 0xcc06e48d98096 0x130427a40398072 0x2f662618e5c937f)))))) (q (q (q (q (q (w 0x2c7246cc8d910d9 0x287258ec5e10052 0xacc4fb4c818a7a 0x276c46c4cef890e) (w 0xacc15b883a91b3 0x344e05f80dc9a13 0x370e22284690021 0x29b25fcc14917f1)) (q (w 0x28de2fe83a7146e 0x153c703c4c709c9 0x384e01181d69c1f 0x58470dcb651555) (w 0x43411481609c9f 0x2ce2114c2cf028a 0x2e3c4b04b39828a 0x212c03c892c971f))) (q (q (w 0x39ae263867a9cbb 0x39c634783771b6d 0x31aa386c70d07f9 0x2e465c8830d0cce) (w 0x2e42635cf070ba9 0x353a739c7d90cd6 0x16346a14e958ae2 0x3aae16a8e149d3b)) (q (w 0x7e4739c1451ce5 0x7e41de8e729d67 0x1cb41b78ee09d77 0x3b2624985a29d83) (w 0xe52767c0ed0265 0x17744924edf885a 0xa72715ce2b1256 0x177c75d429d8c0a)))) (q (q (q (w 0x359c74e8f3e8c0b 0x3bde23f875e9dc3 0x3bf612482bf0059 0x167277fcc911c49) (w 0x3c6623f8f118a7a 0x3bfc1b982a10705 0x3bfe061802c8543 0xb607082770059)) (q (w 0x3865eb82fb09d5 0x103215fc2bf04a9 0xabc75f42fb879a 0x3c425ebc38506fe) (w 0x2f647444f118906 0x1c455a4e898716 0x3bf60608efc956b 0x3c861aa82a90709))) (q (q (w 0x192411283991665 0x28d615a807b146a 0x16ea791c6f30f2d 0x14f46114f298cea) (w 0x165c2978a509e5b 0xdcc6c94f3b8b36 0x3d265eb8c911e7f 0x51c73f4f4b8ed2)) (q (w 0x3d360238b2e9cff 0xe82648cc9117ad 0x3d3e1fe83f70042 0x3d3e7a787951c71) (w 0x1c4437a84c31d59 0x13c4635407f80fe 0x8403f4711876e 0xef455d83f707fa))))) (q (q (q (q (w 0x3c447a5407f882e 0x44408086fe9577 0x3ab624b8f2e98d7 0x3c1a797c3a70815) (w 0x3c1e5a582391cfe 0x2a7a7a8c00d0729 0x2d327a9c1c9039e 0x4b45804b4d877a)) (q (w 0x1b7c7388da09eab 0x104402b84069b43 0x2f865f087de9ce3 0x2d2c37e8e7f197d) (w 0x327abc3711d7e 0x33827acc4950942 0x22ec6484ce18986 0x323c3964c9182c2))) (q (q (w 0x50c1e2872c9eb7 0x1cb418385c89ebb 0xad474645c98fe6 0x3a3673f889e8e5b) (w 0x2e8645d8ba10df9 0x3d7e0f683b30b75 0x13fa7b0c7911e95 0x131453f4f638aee)) (q (w 0x3d9626284fe94ff 0x139230fc61f1799 0x2a9c26d4f678f3e 0x3dae08a81609ed3) (w 0x141447283cf11d9 0x23a42f085dd02a6 0x16642b2856912d6 0x105c3b38c3714a2)))) (q (q (q (w 0xdcc4cf496b91de 0x306c332868912d6 0x20444f986a70d56 0x1e3c3c889931332) (w 0x22d41c287890f16 0x14fc37088f30566 0xc5c18c88c706b2 0x25ac37188ea92d7)) (q (w 0x25ae18b887711ee 0xc244cfc1f315ed 0x1a9c0c6833115ef 0x26643c48993082e) (w 0x41417481d503a6 0x1e2c51682cf05d6 0x2b8a0c6c2b306fa 0x4140c6868b133e))) (q (q (w 0xbac3c48993082e 0xb3c17481d503a6 0xacc1be878b145a 0xcc63718882831b) (w 0x1e2c4cc8c01031a 0x63640d82b306fa 0x25ac0c686e312b1 0x1b8c3708954831b)) (q (w 0x1b8c469418d831a 0x234a0c6c319031a 0x24441744f6d9b06 0x3dbe16787830eee) (w 0x28b475f878b1e41 0x24445fc82e90dfa 0xdc40828117059e 0x264c41e4bf986e6)))))))) (q (q (q (q (q (q (q (w 0x24cc6a8894117f2 0xacc4a884170236 0x360c4aa82b31536 0x25ac167881b0dc2) (w 0xc640c68f6d0662 0x13b47aa84e4831b 0x20f62f08e188663 0x17e2220c441015d)) (q (w 0x2bac2e84a9b8876 0x27743544aeb8ba6 0xd7c08d854505d6 0x7541ce8a3297f3) (w 0x3d5636f8ca49c33 0x108421388a10969 0x277a7b6c54d162e 0x15342d38d7b033e))) (q (q (w 0x24f42638f6c833f 0x12c0cf894a9af7 0x169c0dc85a31af6 0x2ebc322419f8a9a) (w 0x67e33e819e975f 0x220253dca7b015d 0x15d47644d7b821a 0x16dc1398d6a9d93)) (q (w 0xe4461e8e9684e7 0x4400a800d190a 0x31140258d60990b 0x3db6025894a9ac3) (w 0x3dc6232801107bd 0x30fa7b9c56f033d 0x842704f7580fa 0x1fbc591811302ce)))) (q (q (q (w 0x16f27bbc7e513da 0x176c72a4f79874e 0x3dee1af82289cab 0x3df631483d50ba1) (w 0x760b2801d02c1 0x80610083c51ce5 0x1bdc5ee801d0dfd 0x3dfe3c4878d1326)) (q (w 0x1f8c0b280cf0b35 0x33e0a289ad0e52 0xc3c00e8f4d02c9 0x1fbc3c18b2317ba) (w 0x33c2b4841b090a 0xd241528b4b0ece 0x34841bf838306ae 0x11c71140cf828a))) (q (q (w 0x15a400e8165090a 0x1bdc4f98bdd061e 0x1e343c88993135a 0x51469080cf0f12) (w 0x349460d8b4a819f 0x26b675f8c86854b 0x1afa643c5771d15 0x1847574e238d1e)) (q (w 0xd747a34e8b9d42 0x3d3633c844c9e8f 0x22f27c0c52d0835 0x138426d80450042) (w 0x13fa7c1c16102ce 0x28d27c2c393072a 0x284417f4a358916 0x2846170834306b2))))) (q (q (q (q (w 0x1a9c7c3c689186d 0x3e1a7c4c53f069a 0x33cc41e4f878d16 0xd4c1754cf38bba) (w 0x1f461de87d09f17 0x1f7a721c35d1c85 0x1ca4516898f1376 0x3e3608681610e56)) (q (w 0x3e3e2a284bb172d 0x72e0e581cf0ba9 0x3af27c8c8ab079e 0x2ca27c9c5870b02) (w 0x276c2dc85b7152e 0x92e0e781c90496 0x2302594ca971181 0x15dc4d4424b8496))) (q (q (w 0x73c0e485b69353 0x37e63478df8839f 0xb3c084811d0295 0x3e5623f8a1c8297) (w 0x6aa7cbc4bf09b5 0x32e28280cb08e2 0x1e8a65cc5651971 0x17d44c24ebb9d76)) (q (w 0x15dc5d349858736 0x3e6e22385a69f33 0x169a7cec6951945 0xadc1c24f9f8a96) (w 0x3e8e02381629f43 0x291a3e4c4ad0f91 0x14c43534fa582a6 0x3ea61ab8ebe9f4f)))) (q (q (q (w 0xb3c6bc4fab97ae 0x107c1cb8abc9af3 0x3eb612583910c62 0x3ebe125858b1f09) (w 0x2f74185806d1d55 0x1bdc3be8165003a 0x26162a089849d57 0x3ec608181130df9)) (q (w 0xe441cb86311579 0x3b9677287a29f67 0xe5c318869b1579 0x3ed61258391083e) (w 0x3ade7da8eb70f79 0x8441708391072e 0x4fc0404fb78496 0x4cc050840c9f73))) (q (q (w 0xe541c9839109d2 0x3edc3d182e10f72 0x92c215841f084a 0x3edc6b08fb29f6f) (w 0x109420f842b1f5e 0x2c8c3e54fb38496 0x14a43f88e1f1346 0x13945ac8cc301fa)) (q (w 0x3ed43de8d6109d2 0x31141ca83930722 0x109421587b91f5e 0x3ecc409824b083e) (w 0x178477287ec8f73 0x1ee412583910bb6 0x3aec14b87ec8f97 0x27043e58393072e)))))) (q (q (q (q (q (w 0xe441ca8b590fe2 0x10947d78c450f72 0x3aee125842b083e 0xe4c772c397052d) (w 0x1aea7d9c24b1382 0x1eec6b087bd0a8a 0x109420f8faf1d76 0x38026b0c24b0856)) (q (w 0x5240a38e3d0f5a 0x3f443d47ad8976 0x2a141b786130db2 0x159c3d689cb1012) (w 0x1e1c2ca85650ad2 0xc5c0fc84bb070e 0x1e8c1de8eb31aea 0x1f2c7d987ed1382))) (q (q (w 0x3ebc6228ebb0f76 0x10ac212841f0f72 0x387a1c3cd610496 0x35d418b83870532) (w 0x3ecc3f683bd1d66 0x31143e589c10f46 0x10ac20f84251f5e 0x1aea14cc7b90496)) (q (w 0x1ef414c8813041a 0x10947d78c450096 0xe1e125842b083e 0x387a3c3cb5f11b1) (w 0x5143e847ad9986 0x328c3f885650f7b 0x18c434786db04a6 0xa647d687870fda)))) (q (q (q (w 0x107c2128faf188a 0x1eb43dc824b0856 0x10941c8842b1f5a 0x1eec1258395083e) (w 0xe5c14c8eb7070e 0x94e48c824b0722 0xa662be81b7018d 0x36321c3c5751b19)) (q (w 0x198c27b457d8ade 0x1eb634a8e6a8f0f 0x1ee63c98b231921 0x102a3ddc6df033d) (w 0x2a2455e44a38946 0x1fb66208b7a8f97 0x1bd2404c12d09d1 0x390439146f58202))) (q (q (w 0x2c32542c41717b6 0xd64544c6ab1526 0x28b44cc8ed29ac3 0x387e33086a69c03) (w 0xfae6a683eb17b1 0x892735c3590d4d 0x14ec2ce4b8b9716 0x2cc275dc47f1d6f)) (q (w 0xf5430f4b3180fa 0x159c2b48f4a9da7 0x1e443f785971e22 0x2c5a7d6c7311646) (w 0x341401d83a71602 0x2e8e0fc8ba29a0b 0x36a7d9c3a71601 0x1f92235c0e508d6))))) (q (q (q (q (w 0x3ede5838fb59c02 0x5145688b6502c9 0x3ece7d98a6c96cb 0x38127ddc1d115a1) (w 0xd4c2114e058566 0x122439987008847 0x7e41de8b909f7b 0x3f061568ebe9f7f)) (q (w 0x3f0e2b4847b0e09 0x131401f803b09d1 0x24164828504807f 0x140c28d846d0f3d) (w 0x13fa7e2c4c518e2 0x14127e3c5d108e6 0x316a239c46f08e6 0x1340b24c5b80fa))) (q (q (w 0x3cf414b4fc980da 0x3c962a88f249e7b 0x3f2e086835f05dd 0x27fa64ec4c91939) (w 0x17dc35549ff88c2 0x38e4247436186c2 0x186432086470bea 0x1e843cc88070f86)) (q (w 0x7e410b8461078e 0x130c69b828509ee 0x5143918a8519c2 0xae210bc07100d6) (w 0x1bf43b581431dd2 0xdfc14187650eba 0x1be40bb42b9870a 0xe8210ac065042a)))) (q (q (q (w 0x15bc4ef43c78862 0x126437685a2891f 0x1be62c1879e8c33 0x20223b5c3cf1d2d) (w 0x194c20847998752 0x29b433a85b88f43 0x4a427347c3874e 0x96417748098992)) (q (w 0x3c41c94a8584b6 0x1b946104e978076 0x3ba64518a889843 0x12da303c6071e4d) (w 0xf240064f2788ce 0x16c45b54c3d987a 0x373a7e6c5db11da 0x12dc3088249041e))) (q (q (w 0x24318858f08b6 0x373c66688ea9b9f 0x13fc6078bef1ca6 0x10442238897174e) (w 0x3f3447283a90132 0x303e2628d2f007e 0x303c206851b1879 0xea404c8411088e)) (q (w 0x34bc01f8fcd11ca 0x3af2607c4c5112e 0x333628d8467088e 0x36226e7c0ed1be1) (w 0x109c7ce4d89875a 0x1ba44b586829f3b 0x2d3c55146e98cfa 0x3f3e2a7896a9f9b))))))) (q (q (q (q (q (q (w 0x16a27e8c9db11ed 0x55c7c24fd38346 0x1c327eacc7102b2 0x2e9c27f813b076e) (w 0x240994fd7898a 0x3f6e2438dca9fb3 0x38e27eec5451ac1 0x2d7467b4fdf9cfe)) (q (w 0x20cc714882896bb 0xcfe07d833e9c53 0x1fbc7eb8bff11cd 0x2ff45988b230aca) (w 0x3f5e7e885e100fa 0x23ca7f0c47d13a5 0x12ec5d44fe3952e 0x2ea642b88e911ce))) (q (q (w 0x1be272bc2b51cad 0x121c7eb46f98b12 0x319c5bf89b09faf 0x1404291867a9363) (w 0x19ea078c0ed01e2 0x13a428f8fc501ee 0x16c426280f109ce 0x148e2ff8cfc81e3)) (q (w 0x27642ce4b7f8f3e 0x331c6e383de9f8b 0x3f960ab88129b8f 0x3f9e039806d165d) (w 0x3fa67508e8b07b9 0x277a7f5c4470abd 0xeec71e4fed82a6 0x26944c64fef8782)))) (q (q (q (w 0x23d42cf88ea9fe3 0x11a42328ff08b3f 0x228c57e859c9fe3 0xdbc7e884790a52) (w 0x23d42cf851f0daa 0x1a6c223855f199a 0x23d47e8859f0b1e 0x3fce4bc8a1c9147)) (q (w 0x1a6c2ae851d14d9 0x3f4475e86e10966 0x163c22388a311ea 0x3f3c3414ff58b3e) (w 0x215c7d689a29f9f 0x15747fa80fd1f9e 0x3af437088f310ee 0x111c29488ef11c2))) (q (q (w 0x3f442cf858f0d36 0x2af27d6c8a311ea 0x29b41d38fcf8cea 0x1a6c4598fac9feb) (w 0x167c2c788f51fa2 0x15667b285589f5b 0x111c2598c7b084e 0x109c232855898f7)) (q (w 0x1b8463d4559888e 0x1a6c2cf858f1146 0x23a447a8ccd1fa2 0x1c242ae48a39f5a) (w 0x1fbc591816101fa 0x100429484790b3a 0x215c28e84ff0276 0x3af445189df1fda))))) (q (q (q (q (w 0x163c7d688e90ab2 0x23d47e8869b0b3e 0x170a2acc447199a 0x13c65f459f9a7a) (w 0x228e0148af28b87 0x102263dc4d709b6 0x15dc7aa4cbf8116 0x336e04b8cda999b)) (q (w 0x3d562828a071fc9 0x3eb631185871821 0x344a5c1c39b1705 0x16c471b4d138106) (w 0x3fde1ed85029c6f 0x31ee25d856718f5 0x14041db85651561 0x3b41c94ff98a06))) (q (q (w 0x3fee7b28d8f174e 0x3f627f2c1591fc9 0xf1c1fd4fd9801e 0x14fc47b43c787fa) (w 0x15dc475845b10ee 0x116e36e8ca887fb 0x1b546db829b1565 0x3fec513429b8d1e)) (q (w 0xa6a43bc4c51a5e 0xff443b4ca98dba 0x37d21fec8970a52 0x204c68685b101ee) (w 0xfdc2ed8c0f11da 0x58407e87090732 0x1f9c4638b23151e 0x2c1c2438fd70fde)))) (q (q (q (w 0x131433e8a9711e6 0x4ec1fe8d5110ae 0x2e9c1db8d8311d6 0x239447a8f651b1e) (w 0x112c22a85a49027 0x46c5538aee88ab 0x1f944f687ef0eee 0x303e2d88f08954f)) (q (w 0x36de46f831910dd 0x8cc2ea84031b69 0x1bd2117c5b1045e 0x1a5c77544038222) (w 0x218237ac65d0da2 0x11b463c4d7b9af6 0x10e4378446d87ba 0x2a8221cc4dd09b6))) (q (q (w 0x9e41814aa1899e 0xe4213cc1e90b6e 0x1efa63cc5b916d6 0x31e40f687bf84a6) (w 0x2b9e2658ae698f3 0x2c322f8c2b30be1 0x3c2603e8a239446 0x3f5e0f483650605)) (q (w 0x252235fc5570d7d 0x42747c8d11d1e 0x21823d6c6290f5a 0x23427fec85f0096) (w 0x118a7ffc8cf0096 0x25620d4c1a90236 0x25cc46f892f1fb6 0x40063cf85b49fb7)))))) (q (q (q (q (q (w 0x222c4a484bb1461 0x25d2801c93b12e6 0x262e49e88f51316 0x29a27b6cf6d1279) (w 0x3f642744a698b62 0x366c6da5005898e 0x366e2d8879f2002 0xf4c1d28eef19f9)) (q (w 0x7ba777c5b1167a 0xe442064987930e 0x10d450e50078726 0xe141bf86ab0506) (w 0x2cba21acd251836 0x94a804cab5071a 0xc140f682ff05b6 0x48c7d1830e84a7))) (q (q (w 0x3e8e390891d165e 0x402e1858ef50619 0x3bca806c6df0535 0x1b62779c2a5054e) (w 0x35fe34386611afe 0x403e2a585511045 0x12ec0a28707061d 0x110613284408e0f)) (q (w 0x3a5a3ddc5710f75 0x160c7f641c98392 0x2ee60dc8bb89d2f 0x15f261cc6dd1871) (w 0x6e43e4457d8996 0x1f262c38ff08373 0x2d327e3c3d51f8d 0xd7c0d44b4d8bbe)))) (q (q (q (w 0x35161258d448353 0x3f0a216c42d1909 0x177c62d4c858772 0xe2e1c5889e98b7) (w 0x1b0244fcd8310d9 0x177c7df40e181c2 0x3efe1ac8fcc8d83 0x3e3a70cc11d1c31)) (q (w 0x300c1524f8f821e 0x52e20b814a854b 0x401a21acc030869 0x23da6c8cd911e82) (w 0x38027e1c86f022a 0xe6426a8a1f1666 0x228a599c3531332 0x228e26b84db1806))) (q (q (w 0x2baa291c3a50a45 0x3f3632d85d30516 0x3a5637286951d29 0x228e4cc89ed1145) (w 0x19bc588828b0ba5 0x3fc600687be9fdb 0x3b4c70683a50859 0x1a9a216c6310ed6)) (q (w 0x4032285c6890a16 0x50477c476b8aee 0x39da808c16702ca 0x3be44a94e7788fe) (w 0x4044039806d0dfe 0x40560a28cd4a027 0xb3c6e98ebf15fd 0xa408f86fd06a6))))) (q (q (q (q (w 0x5240a389ed09ae 0x29e46508cd50fca 0x26e208fc5370976 0xc9418549b986be) (w 0x16c44f84325864e 0x253c3028922864f 0x1c246da87c31282 0x27c60f683b30262)) (q (w 0x4455e83d90c3d 0x327422984c7072a 0x187e2d884ed09d2 0x3632650c42911c9) (w 0x18c7e650178aee 0x16c42e881ed03ca 0x15aa031ccfd19f2 0x263c69584f508c2))) (q (q (w 0x27fc27a4fcd828a 0xe0a4ffc1451a56 0x3ec46208e251f52 0x2c8c3c9838d1346) (w 0x15e47cd8ad89c4b 0x3ea67f38b4a9f37 0x369427f849f07bd 0x4066338841d0b46)) (q (w 0x3e7a7bacf75160d 0x1f242d445738ae6 0x169c22385a89f3f 0xef43fb8976a037) (w 0x1fde25d81f90bbe 0x209280ec45319f9 0x6343414825812e 0x407e17c8be2831b)))) (q (q (q (w 0x2c5a1e3cf23078d 0xa5a791c4c70a96 0x8421c50218cea 0x408e6c189748873) (w 0x2bca52fca5f11ed 0x3c4c47b50258862 0x12ec695886f0852 0x3c4e4ba902312b2)) (q (w 0x1e4c3f18abb111d 0xedc78987db131e 0x16c448d896d052e 0x18742b3856912e6) (w 0x408c4ac89751a1a 0x32543658a7ca04f 0x223a53ec61d0cfa 0x29f443781451a66))) (q (q (w 0x3cf42ea839900b2 0x2cf477783d3157a 0x18742d8855b204e 0x408c4ac89751a1a) (w 0x21bc70e888e992b 0x3cf42ea805914fa 0x25646868b3d07a6 0x16c44ba855b2046)) (q (w 0x1c142958d7094fb 0x51480a89ab071a 0x10a452f47058976 0x2c8c4f6870510de) (w 0xedc78987db0fa6 0x246c4b68a7d052e 0x18744b985b10976 0x408c4ac89751a1a))))))))) (q (q (q (q (q (q (q (q (w 0x366449788df192a 0x25d481189591a1a 0x18744b985e10e0b 0x237c81189591a1a) (w 0x2a5c4ba4a5f92ea 0x325654b897294fb 0x25d452f89630bba 0x1a0c4ba4a5f91be)) (q (w 0x241f283b49a67 0x2c0c1db82970e0a 0x18fa6b8c5b109a6 0x204426e8d6d14a2) (w 0x35c43e987d713da 0x17cc2278ec30a12 0x36d42db86130732 0x7442ad8d0d0b62))) (q (q (w 0x297c4ba891b12da 0x237c16784bb162a 0x190a31fd02312b2 0xe7c4cf848704c6) (w 0xa8c26b8415043e 0x184c194850d0d1a 0x25b41c78d0d1b0a 0x1e744f689631236)) (q (w 0x35b408e8109165e 0x1ddc40882e905da 0x1f6c3e987d70eb6 0x2c5452f89751236) (w 0x256446f82cf0976 0x98e4b1863f2046 0x1dcc1968b890f69 0x3aa417642a38eda)))) (q (q (q (w 0x39fc1c782a30653 0x1c140f88e191d12 0x2c0c4c183b71476 0x246c4b6863f04c6) (w 0xb3c52f88df0976 0x3f7c27b426392c6 0x263c51f87111706 0x12ec3b687751326)) (q (w 0xcb61ee82968547 0x16dc22783b50012 0xa8c19481d11b6a 0x16c438283e51c32) (w 0x13bc48d896d0ab6 0xb3c46f84bb09a6 0x98c811895912ea 0x882131c8f712c6))) (q (q (w 0x2e2451f8d370872 0x1db43b987751326 0x3c7c0fc8a3305da 0x297c75484bb059e) (w 0x88647b826311be 0x2a1c151cb831c71 0x12ec3a9875113da 0xbb4159821e85db)) (q (w 0x1b0470c8147165e 0x297c48d896d0442 0x98c78f88df03f2 0x408c4ac88f7059e) (w 0xa8c3fb421f8976 0x39fc37e8ebf15c2 0x25b436083bd028e 0x237c0fc8a5f1236))))) (q (q (q (q (w 0x408c4ac82cf1e3e 0x1e243ee42218976 0xc243bd89931d4a 0xb3c4b682b31d7e) (w 0x246c0ea86fd03a6 0x3c7c0fc81470547 0x74c11084bb059e 0x1372176c8df03aa)) (q (w 0x103415183990212 0x27b45c4822300ca 0xedc3bd877f0566 0x297c1768b91061a) (w 0x12ec1678f1f03f2 0x7540e98221125e 0x23dc131821f11be 0x88665e8f56843f))) (q (q (w 0x87e10f8a7d12e5 0x258a131c64f0cf9 0x3932151c97518da 0x40c3f1806b0dfe) (w 0x263c2958abf0226 0x405416989ab0fb6 0x51415984bb1306 0x25d4214821e85a7)) (q (w 0x258c1f2870485db 0x3f6c62c88148653 0x514194892f00fa 0x343430982ed10de) (w 0x408c4ac89630546 0xa8e52f88df12ea 0x205429a8c231e29 0xf0c1008dcb19d2)))) (q (q (q (w 0xb4c2b384bb0fb2 0x31cc038896d1236 0xa8c0fc81450566 0x237c811895914be) (w 0xbb434a8bbc85db 0x213423c84971d86 0x19403b8a2b081e 0xdb42b2836f18e6)) (q (w 0x246c4b682b305a6 0xedc302892f028a 0x408c4ac84bb0fb2 0x237c52f82a303f2) (w 0xe9425142d392e6 0xb4e53e82d285db 0x25d4169842910dd 0x18745ae421f843e))) (q (q (w 0x161436a42d38dc2 0x75437f43298d2a 0x25645d9888e8787 0xf46fb4439a046) (w 0x6d45378b491c92 0x24bc04d840f0822 0x11e42468487109a 0x21bc81189590872)) (q (w 0x25d410f82111b6e 0x8446db8cfa8873 0x10e44b98975043e 0x45425d83448873) (w 0x408c4ac891b12da 0x27047e843458872 0x87e10f8975068a 0x2cbc37f8e391e75)))))) (q (q (q (q (q (w 0xc5c4ba43458e46 0x131c2a589c88873 0x137681189588947 0x38f221cc4391a65) (w 0x138426d84bd097e 0x14ae0aa8b948a1b 0x280229acb87127d 0x173231fc14f099a)) (q (w 0x3ada321cc41133e 0x15a42b3841b14a2 0x12ac6ac468d98ae 0x185c0fa85c48e0b) (w 0x14dc1fe88e683eb 0x56c10887f887fb 0x265474387068b8b 0x181c75e4707828a))) (q (q (w 0x359c5e783290586 0x307a303c8970dc2 0x1f8c3c18b23131e 0x1d9c7d8868d0fde) (w 0x181c47988b51d7e 0x231c1b7837106e6 0x12ec29b8b970b8a 0x5147c7811f0aca)) (q (w 0x181e47088ef1fa2 0x2cbc3468047187d 0x35da388cb4b0ece 0x34e216ac34905aa) (w 0x7fc0fe83830f4a 0x44c3838711054e 0x2e5c45a85690206 0x14dc25d8f8f023e)))) (q (q (q (w 0x47e0a282d5019e 0x1c1e4f98f7f0d19 0xe0c1b6879103fa 0x1e420fec145054e) (w 0x3e8a1b6c1450e0e 0x3aac5ed801d023e 0x1fbc3f387831646 0x2d2c3b383590d1a)) (q (w 0xb542e28d0f06fe 0x23847e881fd028a 0x13641b6411f91de 0x23bc08f87890f1a) (w 0x47e0a28fd111c2 0xc2a26cc145107d 0x1c1e4c9898f175a 0x74451d889b1b69))) (q (q (w 0x2b141118e6f03e2 0xafa388c07d151e 0x2c76d42bf858a 0x21dc29380f51f5e) (w 0x2e2658b5f0c62 0x3d61d580990821 0x1a5400585591fca 0x225c1e88c3d13be)) (q (w 0x2e7e8869b1f26 0x19d455e83ab1ea9 0x18c47c9800b09fe 0x16f2005cfd10d36) (w 0x28ac20382330892 0x112407a47a5874a 0x2c7f280f59ca6 0x3d47d784cd13c2))))) (q (q (q (q (w 0x1a0c00587a507a2 0x79c57a400b9fc6 0x23cc58387e513da 0x140425c8675152e) (w 0x3d64728d8311d6 0x1bf41528fab1b25 0x594081806d1fce 0x1e4c591899902c2)) (q (w 0x1ed658387ef0fca 0x239c07a813b1fc6 0x162c5af88571026 0x23ac7e888e111de) (w 0x6400588e51b06 0x23ac1fe8fd081eb 0x3d607a83fd9b06 0x31c447685db1de5))) (q (q (w 0x20443da813b123a 0x1fa47bb87931332 0x121c58387ef0fca 0xff447088ef112e) (w 0xc6442b88e501ea 0x204c4738d8311d6 0x1a0c7f18fd10016 0x25ac33e400b8b16)) (q (w 0x3d67e8869b0d06 0x2e07a800b0ff1 0x215a1fec7550e59 0x402471c40f581ea) (w 0x13946828df28faf 0x19d45528b008fb3 0x13b42ac84108fbb 0x5840b280fd00ca)))) (q (q (q (w 0x156600588e9028a 0x1fde3b382af1969 0x2c8c3c887ef0d1a 0xdc41b985590e62) (w 0x23bc54b88f3023e 0x2c4748fd111c2 0x204e1cc8d8311d6 0x239c29b81451751)) (q (w 0x23ac0ad8fd11026 0x204e00588e91b06 0x20fe29b839d0f69 0x1aac1f9837916ad) (w 0x1f94591899902ca 0x21362438b070fde 0x3f4157835714d5 0x14a429d84ed143a))) (q (q (w 0x30dc41f88e7109a 0x23cc08f837106e6 0x5146428d21152e 0x23ac7e888e111de) (w 0xe6400588e91b06 0x2b2409c81311ca 0x1aac38a876906ae 0x1e4c3dc89991f56)) (q (w 0x2c1c3f787e50fd2 0xdcc1b88c37090e 0x594036801d1b3e 0x14dc1f58722815b) (w 0x1b4056853b0a7e 0x1df40b08165003a 0x238447787d50dee 0x3f440a28d21190a))))))) (q (q (q (q (q (q (w 0x1da2056cd8311d6 0x1f9c7d58b070a76 0x3954056477d8f1a 0x3214690877d151e) (w 0x121c2e2811f028a 0x23ac7e888e111de 0x204c00588e91b06 0xe9c2ac40ad91e6)) (q (w 0x23ac08f860711ce 0x23cc00588e91b06 0x2b637b80ad11ca 0x47c1b883730fed) (w 0x2b43c687e70d1a 0x3f4447088ef11e6 0x360c475800b11d2 0x1fba005c0f5152e))) (q (q (w 0xd6429f859d17d2 0xd6429f86c4815b 0x19ac4f48be681eb 0x261a08fc6c10cd2) (w 0x33f455e82750892 0x12ec26b45599b6a 0x156c7f445c58a6e 0x3ec07c867a8c0f)) (q (w 0x372c388880e81f3 0xacc2438d0d0c26 0x3cfc5a546c58bc2 0x22d47bb87b5123a) (w 0x266460d87ef0f26 0x2ac2388cb070fca 0x25ea3bec47b0772 0x3aaa3dac5670982)))) (q (q (q (w 0xe0c60b8bd3050e 0x1f9c3c987831332 0x31ea143c7ef0fca 0x263c4f687e317f6) (w 0x2af23dcc5690fa6 0x1a3c37747f788a6 0x204e23d859a901f 0x14fc1ac84350b39)) (q (w 0x13e400e8c8e909b 0x225e1b986fa90af 0x1bfc26187df07d5 0x50465943eb9cfe) (w 0x5741928b4a9137 0x23d2192cbdd1fce 0x11c4494400b8016 0x12cc23380c6918f))) (q (q (w 0x20c07180db0896 0x11946224083817e 0x2baa071c449018f 0x1492225c61d0b62) (w 0x149608d82cf06a2 0x30ca470c0610819 0xe1c00848e58252 0x16c467a43878afa)) (q (w 0x23a63758a4e91cf 0x23ae50e82a70f65 0x191a476cafd160d 0x2a477c3f715ca) (w 0x22c671487b90f6 0x23d60a687be91e7 0x87c49f48f791e6 0x16047ce491b929a))))) (q (q (q (q (w 0x25ae29b84da9253 0x37023c2c1150f09 0x32ea4c1cf4713ba 0x151453249878876) (w 0x14ac3df49ab86be 0x101a295c26d1b7a 0x30b438449c9879a 0x3b247b2856093bf)) (q (w 0x107421383c90aea 0x27a62b78d4693c3 0x21ba519c1a90015 0x14dc5874a4f8872) (w 0x29be017842494bf 0x36d42db83ad0c21 0x228a53ec1ef0b62 0x1e2c2b385690bea))) (q (q (w 0xacc58685ef1512 0x1bc2451c5370976 0xe3460e8bfb0206 0x1bdc4f981c709ae) (w 0x1e2c3c6879113da 0x33f2552c5370976 0xe9c79c82f90c3e 0x187e34185b117c6)) (q (w 0x2b961ed8f3d1fed 0xed42db81ed1ad5 0xf7420e8abd0c22 0x174c2e882490416) (w 0xe12105c5b115d6 0x34044624aeb975e 0x33dc30984870bc2 0x2a8400a48c58b62)))) (q (q (q (w 0x2b3c1d9901c9543 0x2d4a567c5b11506 0x133c6964af59666 0x3ed42cb4afd8d2a) (w 0x25cc5a0893a9603 0x237c362892e9607 0x2c0e581886a961f 0x23165b688111189)) (q (w 0x332258ac3b10019 0x360c4ac4b498cca 0x1eae3d5884696bb 0x34b2423c9dd1991) (w 0x2baa5c1c6990a3a 0xd5c3b34b87856e 0x198c42382ea9723 0xbaa423c3530cd6))) (q (q (w 0x151447d4b499692 0x2cc465c870c91f7 0x121c03e8ff90276 0x2e5629f8d609663) (w 0x40c7d883e90c85 0x135c60d8d250226 0x87c25d84171362 0x26644f683bf0096)) (q (w 0x1e443978b890e56 0xb3c7c543e98e62 0x12c0e3821e8c87 0x26c61da8ad6838f) (w 0x21325d4c4290015 0x4a41814bad8a16 0x4c418d4baf85b6 0x28725d9ce3f09da)))))) (q (q (q (q (q (w 0x3afc6c94bbd8656 0x2f4e37e8bd71daa 0x29624dfc567137d 0x3c225eec1450686) (w 0x1a3415c4c1786b2 0x30041c282590ece 0x1cc44f9878905d2 0x1e044c98a2d1332)) (q (w 0xd4c08881010ef6 0x332421f86a6983f 0x263c60087870ece 0x1ca412c85691332) (w 0x2d9452c89890e56 0x3744023805102ca 0xdcc1b88c1f061a 0x51420b83531cea))) (q (q (w 0x223c0888101059e 0x80c08685bf0422 0x34aa023c15b05c2 0x1d2480580510ef2) (w 0x8442df896d0eba 0x28b40ad82e10406 0xb3c186898f0e56 0x264c720837106e6)) (q (w 0x190c0a281610e52 0x1cc45168791069e 0x51402381610e56 0x1d9c1b981fc808f) (w 0x348a028c4170d1a 0x1cac39889990f22 0xdc4028443f86ae 0x1e4426c836d13e6)))) (q (q (q (w 0xdc416a436d882e 0x2f6c192808085ab 0x105c0fe80cf06fe 0x59472c801d06da) (w 0x263c3f787831646 0x51416a80510fc6 0xdcc2a48ebe819f 0x59400e8e59019e)) (q (w 0x1f8c3c18b23131e 0xb5420b80510fde 0x270400540cf828a 0x5e2023c04703fb) (w 0x2d7c435432591ea 0x35d4775821c86db 0xc642c2858d06ea 0x187467d8c6905a6))) (q (q (w 0xdb6125836d0dc2 0x2d2a1bac2b713ed 0xdc415780271d1a 0xe1417582e906e6) (w 0x1e4c3bb898f06fe 0x105c2cd87ef0fc6 0x13e226cc487059e 0x23aa2a4c149077e)) (q (w 0xabc3558c1b0bea 0x1c946a681208ef3 0x3d4427474f8e9e 0x26262fa8af891eb) (w 0x2f5a4fbc3530a76 0x15a42b389f70ed2 0x27de1a98793082e 0x14fc1bf88b50e31))))) (q (q (q (q (w 0x9c3c187930e9e 0xb3c3bb82eb05d2 0x27c783471986a6 0xdcc1b8829f055e) (w 0x13641bf838510ba 0x1e0c3c98867082e 0xbac174802703a2 0xdd441b82cf0eee)) (q (w 0xd4c1b6886713ee 0x189420744d9808e 0x20dc284809f0822 0x121c2468a5110ba) (w 0x16fc38c84d908f2 0x219c1b68211082e 0x20da1b6c04710be 0x121c246885d0ada))) (q (q (w 0x2b0226cc85f08f2 0x370c207456d808e 0x15b2312c40d0bae 0x2c1b687ef09b2) (w 0x162c7ea436d9382 0x92c4308c6509b3 0x36dc1b6831910be 0x84454b886b13b6)) (q (w 0x360c431436d8632 0xdb618c836d0adb 0x1a0a38cc0f90365 0x2bd43b8436d86da) (w 0x52a3a7c53706a6 0x2f2c0fe414b809a 0x218443784bb109e 0xdb42698b5f1ffa)))) (q (q (q (w 0x27de56e836c83fb 0x218c6e4899716b9 0x2c167836d13ee 0x52c18449979382) (w 0x52e3c182cf0616 0x265c1a987711066 0x7f427789c10016 0x1f3c6ff49f786da)) (q (w 0x1a9c2f986630296 0xd4c3b889f7143e 0x13bc4e0800b132e 0x37fa0a5c36d03fa) (w 0x287c35385f30cc6 0x27de1a987cf1066 0x113c30882571ad1 0x7442d88db50b6e))) (q (q (w 0xb4c4fb877705d2 0x52c1b7837306e2 0x1dc408e8d8310c6 0xb3c108869b06a6) (w 0x219c4e0800b06da 0xce463a411d932e 0x26f20a5c58115ce 0x52c6ba860914d2)) (q (w 0x16c40fe855b049e 0x474437824b181e 0x5543df411d96be 0x7f633f800a8297) (w 0x93e72f8acb1475 0x63633e86db0319 0x52c63842d38ada 0xce64ef800a8297)))))))) (q (q (q (q (q (q (q (w 0xdb62d884290ab1 0x93416f4559874e 0x10a43068f44932f 0x33f46da8abd065a) (w 0x31c2196c5b10ab6 0x301a0a5c14b029e 0x10846cd49df82a6 0xb843fc49f78f5a)) (q (w 0x121c47a4a69823a 0x47442a82b310ba 0xd6445148f585a6 0xf9430f885f109e) (w 0xb4c534800b11ea 0x47442a869b0496 0x2a5c43548a390c2 0x6d468948a39146))) (q (q (w 0x27432880e491eb 0x16c46868d7d0cfa 0x23d40da82d3023a 0x9bc13446519146) (w 0x27421480e5051e 0x4742d88d0d1afa 0x23d40da865105a6 0x192c22b42699146)) (q (w 0x16c433e842904e6 0x9ce169811d1a1a 0x3d2147c1810335 0x9a2328c2b3090e) (w 0x9a6451869b04e6 0x29f4139c9970f59 0xed4214867d0c96 0x16c408e8db50b6e)))) (q (q (q (w 0xed600782d31a1a 0x7a416f87ad1361 0x34342d8811d049a 0x7ba47ac00f05a6) (w 0xed447a89978852 0x37d21dac69b023a 0x265a47ac62b181a 0x1b341274997823a)) (q (w 0x40042688d2d0d9e 0x93430681e905be 0xb4c68685b1132e 0x93e210841d001e) (w 0x93c306c7cd1b69 0x228c08e8d7d076a 0x93e1698d0d0b62 0x6ca1dacb3d1775))) (q (q (w 0x1b2c07c8391029a 0x36d45f186c90d86 0xb4c68685b10496 0x6ca366c4290cfa) (w 0x22fc0c385850d96 0x53413a8cfd074a 0x1b341e5839303de 0x10a41da82971342)) (q (w 0x92c08e824f0cfa 0xb4c68685b11146 0x244128d7c849f 0x4742d88d0d049e) (w 0x292127c8a305a6 0x9a412746cd9afa 0xb4c1318d0c849f 0x1b2c02c871884c7))))) (q (q (q (q (w 0xa5c79e86c90d86 0x10a41d384011476 0x98c545836d0cfa 0x93c2d88d0d08d2) (w 0x1a6c169858f023a 0x28b47dd424f9146 0xe142f9878b0b6e 0x98e68488410c8a)) (q (w 0x9a624380f51101 0x6d46728cd70649 0x93c12584d8864b 0x1b3e56784d886db) (w 0x1c66127811d0831 0x24ec25c8bcb1115 0x93c0058d511366 0x6d440882628f9b))) (q (q (w 0xc417481770ee6 0x184c6da81d10076 0x14141ea8d0d162a 0x4744d9858b0cea) (w 0x93c0a98e9705a6 0xdb40058353059e 0x93e38c84290f9a 0x213c40a835917d1)) (q (w 0x121c68686131b96 0x1c6442e85e105a6 0x474127885510d6 0x1ddc773424f98da) (w 0x2b3c323893f102a 0x121c2f082b3059e 0x36dc5ad800b0296 0x276c30986c9125e)))) (q (q (q (w 0x1064341867d0852 0xb4c08e8a971a1a 0x9ca131c24f0496 0x1b3453e83ad001e) (w 0x246c2ac8acf065a 0x93c08e842913b6 0x31b41698d0d0b62 0x2e0c6ba426384c6)) (q (w 0x388412a813905b2 0x18ac18d8def1586 0x156c34786db1482 0x98c43785b11a1a) (w 0x93c12582d3023a 0x93e36d829a823b 0x6ba131c9c10831 0x2ffa139c0c106ee))) (q (q (w 0x1fbc26b8d2b1bf6 0x1ca459189ed131e 0xba625d85370e56 0x1f8c26b8c8d17fd) (w 0x207c3e9898f13da 0x40c174816500ca 0x14dc25d8b970226 0x4740a283e50b7e)) (q (w 0x14ec4c789fe85d3 0x2c3454484c30f12 0x1a341ab85f70dfe 0x348416a841700a2) (w 0xcb60358071028a 0x1c8c10b82191a6d 0x263c4088aa302c2 0x1e4c3c18b230eb6)))))) (q (q (q (q (q (w 0xcb43f787e30fd2 0x105c038806b00ee 0x14210bc2b3028a 0x288c59183570fde) (w 0x24ec16a821702ca 0x2a5c17488cf126e 0x270408e85bf028a 0xd02028c00b07ca)) (q (w 0xe9412a8db505ee 0x3ec0798c4504f2 0x18ac36186cb15fa 0xb6c2d888ab1bea) (w 0x3ce43f0829708de 0x3ec475f40f38b62 0x1fbc3c98383147a 0x25245ff82b3116a))) (q (q (w 0x103422584790732 0xf4c59e88b7076a 0x16c468680f30086 0x24c446889450a6e) (w 0x270408e841700a2 0x276c48d86830cfa 0x360c4a040518016 0x85e5068c9681e7)) (q (w 0x1b8c4998f8f1105 0x246c02880f3028a 0x98c4ed867d023a 0x36cc7a840518016) (w 0x31e210cc49f0926 0x98e12584c90cea 0xa5e1e98b3d0819 0x98a174c00d1dbd)))) (q (q (q (w 0x19d427182970dc2 0x92c64442638cfa 0x92c1c9432d89d2 0xf4c1d3832c86db) (w 0x3b5c46f426384c6 0x2c344b28c40865b 0x2f5c46d43d5870a 0x221a1eac3d511ae)) (q (w 0x178c4b68965172a 0x111c04384b68897 0x187a2acc407081a 0x98c0e5867d0db6) (w 0x18920e5c00b00a2 0x2eca029c05300ba 0x370c2e842638752 0x139c2768675098e))) (q (q (w 0x3b946dd8683203e 0x270434182631012 0xea41e9836c8753 0x1440e5880904c6) (w 0x14600589c10d06 0x19f42e9864b039d 0xe5c3df8393016e 0x4c451740b7900a)) (q (w 0x2fc205bc809016e 0x3b9405b89c12042 0x2de40489c1016e 0x234446d80cf11bd) (w 0xbcc6fa40cf91ae 0x16c4341867d09ce 0x13b417c8db48397 0x73c1d687ac839f))))) (q (q (q (q (w 0x16c45e681cb0cf2 0x73a131c0b70d06 0xf6426386830f3e 0x174a0e7c0b704c6) (w 0x1840e785b10396 0x2de6c180b704c6 0x2a0e5c3591101 0x447f840b7816e)) (q (w 0xb6c6fa80a4839f 0x27042628ae5100a 0x2d740e8867284c7 0x25040a28c171716) (w 0x1f42f082b304c6 0x248c4aa888313e2 0x19f42d8811d1b06 0x138c1788d2c84c7))) (q (q (w 0x1ab43588cfd0b6e 0x114c80042f38b62 0xbc447a87ad098e 0x21f21d4c5b103d2) (w 0x4743628b0f172a 0x51458d816487b3 0x222c4a4807d06b2 0x4741ec892b12e6)) (q (w 0x35f41d485b70be6 0xbcc2d8824b0a52 0xb6c69643a99a1a 0xea46c784c50f7e) (w 0x98c68686c90d86 0x2b3c6c188b31382 0x2342131c67d05e6 0xabc26c80cf1346)))) (q (q (q (w 0x121c3f780f51646 0x237c46d8875160e 0x2b3c13188d3119a 0x16fc125867d05e6) (w 0x270408e8d830a52 0x14405b8683152e 0x15947b240b78016 0x39bc0ed8e68819f)) (q (w 0x12043ad88310836 0x135c46187cf147e 0x3ec459787470556 0x1f408981031df2) (w 0x76c5c08c6683b7 0x105c4c883b9077e 0x73a0edc4bb00fa 0x2a4443941cf802a))) (q (q (w 0x1c42105c5b10416 0x360c46982638a6e 0x236c4688fff0546 0x16fc46b88cd119e) (w 0x220a151c11d082e 0xacc20b81db107e 0x246c2f08145182e 0x76c362895083b7)) (q (w 0x14405b82a3023a 0x24ca0edc00b1382 0xa8c08e81db0d8a 0x2c4e08051016e) (w 0x76c362894083b7 0x14405b82a3023a 0x34720edc00b1382 0x5145fe872907d2))))))) (q (q (q (q (w 0x24ec4a485370976 0x4740ed895512ca 0x2c4e080510546 0x399a0edc0b71236) (w 0x22d41c1842f0ad2 0x348455282d519aa 0xacc0a284bb0416 0x24ac490891f0a6e)) (q (w 0x246c0ed8923124e 0x2dc151811d082e 0x276c00589c100a2 0x3cf428240b79b06) (w 0x16dc2f983d883b7 0x92c27d88f503d2 0x16c4052892b119a 0x7b458a8db48417))) (q (q (w 0x82c151c9d118e2 0x156c05286c903b6 0x270433e824b1246 0xa8a105cd830b62) (w 0x380c1fc42a38ab6 0xbce0b2872f16da 0xbcc46987ab12a9 0xe6401980df16ee)) (q (w 0x3e142f9845704de 0x7a416d85b71b6a 0x4ec27d88f51bea 0x76c15183b707b6) (w 0x156c0528a8b0d92 0x270408e824b0dc6 0x1442d8820b0cfa 0x2a5c4ed80b70016)))) (q (q (q (w 0x2de2d8860c80a3 0x37e31485871565 0x1e2c3958caf1921 0x105c13141db882e) (w 0x98e00882e88417 0xa8e2b3852f1a3d 0x952174c7931cf5 0x31d2179c3230c56)) (q (w 0x73a191c56506de 0x73a1d4c54f0aae 0x103c3278469198e 0x106461287a5045e) (w 0xee633e8683079e 0x133c07c855d0a4d 0x276c55e81cf074e 0x1b243618d4b0772))) (w 0x8bc6c885b1014a 0x144170867d0636 0x92c08e815b0d06 0x14b))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(5,1474612),(6,119860593524869),(8,119860593524871),(10,119860593524883),(11,80273342496796),(14,153933305790469),(22,62871669742819887916654734),(26,66800826099900788803436679),(28,7674732831760427630725),(31,118211795525765),(35,9187518973136522108953),(37,16979255381),(39,13208337187768711176199),(40,16711999540),(41,8523377657286786998407),(49,8892402629997194018997),(63,487341180580491557492088282619628262457360),(64,178283314408939000453610389508),(65,594278926082371302174800093319),(82,9187559539626552688841),(86,4612194978516963762205),(91,15503827108),(93,1035950524204638342),(99,8043744301370278731862),(101,67103315809224227145515142),(103,118211795796063),(111,1153060608331669711),(112,633901773380059437864664465589),(113,8744738593318865789014),(116,51509735027119074365772026651791638532),(120,69823546725040148368744580),(121,136903559741526),(122,563003285104361501),(125,117661972979867),(142,16711999512),(143,31435871731112847163596822),(155,9335137985368952316066),(156,139104932700348),(165,72544072572557129944342660),(181,828761849185075333),(182,16912982191),(198,16711360608),(207,1153060607929073883),(208,421967749017640905964050751747907429482500),(212,68725181423645),(220,1013430876867469457),(223,1040449724912705683),(224,954875284611965093),(225,1585335794821365789),(226,1139543211977056432),(227,1531277205459083284),(228,896314743211597958),(229,117656133484605),(230,8892330547111032938668),(231,131956026753228),(235,1315075283132653572),(236,1315079681179164676),(237,1030000268750879033680193593366),(247,810742502202318980),(250,108203030288100962167283753),(254,140754199715892),(256,468430991934038023),(257,76473081297118850762317849),(261,37783101304552712588304409),(262,562997787881807901),(263,126455515504774),(266,767571187035090602394961354761),(267,1013429776416292997),(268,68010121084113462272213138),(270,1153054011731583152),(271,138546787311701),(272,51509735027125421816706388805197905924),(276,391846156487073817),(277,15790975927630359339028),(278,16912982196),(279,1040442027257700489),(291,1806001728584532012),(293,163),(295,1139547609822363810),(297,6936804533561963102321),(298,102266259734690),(305,981900731069595794),(307,126034501461787381667758092),(308,64682143544361178213457968),(310,7416419879479216906373),(313,999895335282360465),(316,1017913033534840980),(320,13577312602188096593959),(323,480521241891234676778638796200896782082070),(324,154484739457046),(326,9224371956933029675195),(327,10478448742390829391884),(330,8523413693230765957263),(331,1040455772227010695),(332,123708950913159),(333,1153060607727730850),(334,77380587593326032837787810),(336,1819630178432000029),(337,436899197472710678),(338,14611532850166615474222),(341,119688268305299409180672066),(348,29233155003409967067571155160699942528771351003140),(349,837766848812695697),(351,1085469776657268881),(361,16710893592),(362,8389091350),(367,102266662445202),(371,1387141674136010772),(372,29059702844),(374,923348437818286216),(377,1076487316078608443),(381,932355636938735751),(392,257522661221316976362240917526),(393,124809201172684),(401,139104931799103),(402,8855265917228092129425),(403,127008023060646),(404,17181663422),(406,138549739888680),(407,155039394127890),(408,8117526766917053120665),(412,64987621964039613358063668),(413,67103426629303556386209934),(414,1639378441399271468),(415,1017931177758515355),(418,32154296157679423409392996117591471140535823024132),(422,1711436584052023325),(423,1441321209106374676),(429,89464347903039054343880711),(432,14020088508101261893661),(436,34154847844943360432480276),(438,109411205955716),(442,4169401061504629309457),(445,31434358976487867199832072),(448,1139511872942579848),(451,1013428127752880263),(453,119998505593084561550655492),(454,1261055727171215367),(455,27381252195),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,1459208065542299652),(464,1459212463857246212),(468,1139542661952872654),(474,1040455772696813703),(481,123615100264526885496700934),(483,54500457405776322641773450942004379652),(490,14906410495390746378298),(491,999917328669024391),(494,963883583378350214),(495,1035941177416278150),(496,1035945575462789254),(497,1035945575865442438),(501,37364062767750901858131376535997830108145323655172),(503,2535556245424471096730552237522982),(510,106691873013548586677510161),(511,99135754491495030840434713),(513,14499438108649850052614),(523,67),(525,15053020595190753755202),(527,923326993851793540),(529,562984041838952484),(530,932334193106534532),(532,16711590041),(533,986377388634980484),(534,1085494518890553545),(538,7708107968795103873711117114556476),(540,138550613057660),(543,154489773064237),(544,1207024624592855044),(545,139104327958624),(549,1135039054674141225),(550,117112082899092),(552,13221855373),(554,1013431975707672717),(555,138554573168781),(557,139104395894989),(559,13577312604388730724400),(561,4612068857384486019092),(565,7637744768020833730696),(566,9224335917139552092294),(569,131406069620886),(578,1585335794821341201),(583,123709756727446),(593,1013430326977274009),(600,9445818456959444263057),(616,981902380739747986),(622,16912449632),(638,122608969900183),(645,1711436584253612092),(646,841831266642862133021270769670),(648,1531276106215890964),(652,1139534415078768841),(657,132506654974153),(658,382840056744116253),(661,72543482182154137908805785),(665,1157564207623282852),(666,1135023662652203101),(673,132504910110884),(676,1540282755446284295),(684,594278926857269683802431062151),(686,138553499295956),(689,1747458235386396716),(693,32040076422541273222185026),(694,136899398991896),(697,1153045214363558048),(702,123709756727431),(714,279805582297442758076450619465),(719,487303126885849985666127053347903408390188),(727,139104396042430),(737,108210298305266003730644999),(738,12544348973408069525572),(740,124825649627337670324174911),(742,89464347903039054343880729),(755,69517404073944176476626992),(757,1265573624208392265),(758,169330495365149),(759,436900847075950640),(760,4169292956419257212948),(764,1639371844329504812),(765,1648379043718479918),(769,5903647236803349586053),(770,463918595274252313),(771,1121528813870301384),(773,9150274191577006022788),(776,1135039063399170220),(780,9187564039927511089359),(781,14430052487),(784,1085494518957334694),(790,16778911919),(791,1080995317645164718),(799,123709487784083),(801,169333179719700),(808,4612194978516494000157),(822,1896082519909613618),(831,140754199945369),(832,1139534415078654100),(838,1010265462141191375150966825026),(841,9445872508401847091374),(847,139104395993295),(855,1004415980292866088),(860,3210102804130436554759),(861,119860593524764),(863,9335178530960543686844),(864,3800421132487279058966),(871,9298240004068206092450),(873,140754468593854),(884,136904298405940),(888,2804229396311381688324),(889,1751936540138848260),(890,77380144857958566249963682),(891,3449113),(892,122609976647877),(893,1751958533056086060),(894,1823994134176776196),(896,175925887311889),(897,68723637919782),(898,132506252288153),(899,1860034479557951510),(900,118211795779732),(901,11843318661460032880688),(902,31435023117833409453539336),(903,6247145584145743035067464222392326),(906,3318029),(907,3318031),(909,3481873),(910,13023761630398553096200),(911,732948758678933967724783665156),(912,3252501),(914,3350805),(915,1139547055904784456),(918,89464680084040120937947153),(920,3514649),(921,176478126571600),(923,3318043),(924,3350811),(925,2629917),(926,227806659927749087301724176396),(927,3514653),(928,3547421),(930,3252517),(933,3252519),(935,1878069770600489013),(938,2892073),(939,163279154610184),(940,954875284611965063),(941,3547433),(942,1769972931565568044),(943,14499618272979467206722),(944,77380587507737848708366484),(945,14794766178158820032578),(946,1819512527466643500),(947,1842030525603495980),(948,14942340130748496445506),(949,1139534415548571810),(951,12544348967910376710169),(952,4612100396326377136148),(955,3547445),(956,63140865380790449229055834984462909489),(958,31435650401716857226207240),(961,3547447),(962,4612122914324513988633),(963,1540298698364862486),(969,3547457),(970,3252549),(972,959382182840967301),(973,3318085),(975,119861063303365),(976,9482711951702524199048),(977,756685010740740136),(983,9445872477612233072813),(985,277331515939624790701357154348),(986,436899747497435206),(987,14610298737421724516418),(988,6957146300541514767386555150147656),(989,16980386011),(990,34155954870293305093595161),(991,131951194325124),(993,117111478583444),(995,12544348966810663755796),(996,140751918473423),(997,1135039062661013700),(1000,34155954870293305093595158),(1002,3449175),(1003,381133865190024195672912568119749062631442),(1004,8117526769666906030248),(1006,64383085325809398305849481),(1007,12618036865013211799574),(1008,963850593599782998),(1013,136905372737720),(1014,14906410421716085211177),(1016,684627416702812184),(1017,3383655),(1019,9298240007367479238852),(1020,136901278630040),(1031,1157563109588467936),(1032,3481969),(1033,1585320401457242185),(1035,1711436585126035507),(1036,114855812059160868717305916),(1037,16911933493),(1038,51177427936563469212387987540404125700),(1040,1085491219550249096),(1041,136354073264332),(1043,1085491218744410245),(1045,15385147558008749203476),(1046,11843372695856515293204),(1047,15973728443),(1050,562996686222655517),(1054,111225344864155832655675433),(1056,900799097895395409),(1059,563009332619681812),(1062,7708187255893969360900892949757981),(1064,1139534415213011092),(1065,136345952165973),(1067,465552803077886752121695516220810607116306),(1068,1139543211305771170),(1069,1153054011731747021),(1076,8523409190179820552345),(1080,132506252443855),(1083,999920077985456290),(1085,138001058529332),(1092,118211795869846),(1096,1153060607123661005),(1098,1117003217700716560),(1099,1751958533391728684),(1100,1085485721992159433),(1101,1261048029516038151),(1102,7859069664260307075112),(1103,15100739608),(1104,1153060609002791125),(1106,1035946125218201747),(1107,9445818456959444811983),(1108,9150490364358582894632),(1110,66498779207020608142491780),(1112,37480722203628425615786028),(1113,138553499295951),(1114,68727060791341),(1116,7047444454062500708488),(1117,14942159953224739758086),(1118,32039670540121858879045636),(1122,1052324297547748966473299992584),(1123,126457260597391),(1125,3394583752915957235732),(1132,1139537711398584407),(1136,905331288449286279),(1137,3394583752915957219336),(1138,9298118379386046562428),(1139,132506654777517),(1140,9335137992517187403981),(1141,2211045117290069552543043582042156),(1142,4169401060404647936060),(1143,500950147141244817284760284631219472728112),(1144,34155733486834873408847880),(1145,905324690909896839),(1147,72542965596745684357406852),(1149,4612068861781056102408),(1151,3579051193653321211912),(1153,31435650392705809278074888),(1154,64987400661665223802011784),(1155,968389374981496855),(1156,69521425950599287018160262),(1157,15384967400829514850324),(1158,990910129817165977),(1159,120960709206217),(1160,51509734987502575367690101888523583492),(1162,140754468716734),(1164,136349240836228),(1165,138552828133500),(1166,1787965337627713540),(1172,1153053461439013079),(1180,3456759802610970293228242346074146392454111236),(1187,130870057134768111030018056),(1193,153933305774099),(1198,1387177408666705956),(1203,170428463538214),(1205,12544348973407935283220),(1207,33853944816841031409844268),(1211,12618036868861838114889),(1212,12618036870511105556559),(1213,3579091739247999860806),(1214,117112150016197),(1215,563000536660877337),(1216,2892057),(1217,37783433282871452972195881),(1218,114860497212371975625351241),(1219,4132561604457372418052),(1220,37783101264017566827388988),(1221,1135043459767762994),(1222,118211594543302),(1223,3383639),(1225,3383607),(1226,279244069295800328),(1228,3416445),(1229,4612194978516762697788),(1230,153934379556871),(1231,262463237744544753136515039236),(1232,131401304367238),(1233,153937466564628),(1234,140753462083795),(1235,1153060609606951132),(1236,139104194666711),(1237,11400650854581838192669),(1238,122105418761064641724776470),(1239,139104060448988),(1241,14430126233),(1242,1013428127551529110),(1243,959382182841196677),(1244,11363757328498918924313),(1245,1387154318519672857),(1246,139104932954332),(1247,1540284404982276118),(1249,1013411081497002120),(1250,3416349),(1251,2892061),(1252,936862535437025415),(1253,31133234447846165530722324),(1254,227799103071384261606796066828),(1255,227796987340496953565346168844),(1256,14698602646),(1257,32040039506532928642973762),(1258,139104932823228),(1259,3579091736498885230614),(1260,194065480204308),(1261,2072825),(1262,3121461),(1263,118211393142937),(1264,9445867996554876018889),(1265,14430150806),(1266,62870046267194771252543621),(1267,8191322753158112985223),(1268,77380144799410672321093833),(1269,8296391996328656499407974377340932),(1270,3416405),(1271,2892117),(1273,3514721),(1274,2892097),(1275,39715372170306085896624835167951839364),(1276,113260906021007),(1277,1085491219684073617),(1278,1932097572764876880),(1280,123709488251030),(1281,101715093651496),(1282,1139547609822044322),(1283,122060220735623),(1284,76171182140342292813521032),(1285,1013428127148458119),(1287,1017930077441392789),(1288,55617266225352479594938429),(1289,227053312294950),(1290,6198795141428650868776),(1291,152458630924802334858062705820768063848457),(1292,1116976830227316788),(1293,1153060609002799292),(1294,262470492037476332793191841836),(1295,1711436585126035509),(1296,959370087072440467),(1298,7933005284632488460420),(1299,120960709206164),(1300,21476401200),(1301,112713432350856),(1302,3416373),(1303,120960574455941),(1304,4612068869479248314397),(1305,98964435804189),(1306,911223011752229737491532685329),(1307,1139543211171717268),(1308,118211594494087),(1309,15503769766),(1310,3579082728199984545812),(1311,3514709),(1312,16980582584),(1313,175930249486384),(1314,14647178701573504253956),(1315,123709488152726),(1316,1139543212849635536),(1317,9335052421375286984858),(1318,12581147876616525348872),(1319,138550612819992),(1320,123314603042287727034376258),(1321,139103322153148),(1322,140752589553817),(1323,123709756727494),(1324,270242367599198216),(1325,85838345315539249942134796),(1326,20871364668),(1327,116556621946973),(1328,905307647808536721),(1329,37783433305389451108917273),(1330,1391681012522254396),(1331,37783433282875301464145940),(1333,270242367599198228),(1334,117112082866324),(1335,7637681711578803675270),(1336,1445688469291941908),(1337,96723548317138181417304105),(1338,15167946861),(1339,117111948648584),(1340,1585335794821480533),(1341,262466260059102798556430442500),(1342,623994323872363664041674342532),(1343,118211795386501),(1344,140754267414718),(1345,124259579633797),(1346,1387137825576951828),(1347,124825428261900238379884582),(1348,4612194984565083177001),(1350,9187433413538822389784),(1351,3449161),(1353,3121473),(1354,563017030140674077),(1355,2040049),(1356,279807698323500495343442247728),(1357,1639371844329447468),(1358,2892105),(1359,124259109773476),(1360,8338856175002692501651),(1361,175930249445405),(1363,13023838211936069525533),(1364,11438107356463546908710),(1365,169328817643540),(1366,209460992057364),(1367,31435650392705809278091272),(1368,31435650401713008532832264),(1369,140754468847838),(1370,1261030437598470149),(1371,756688305986535445),(1372,2629913),(1373,7140200496266596183360915615793181),(1375,130870057179804107303755784),(1377,1139514621721690274),(1378,3449129),(1379,4612235510914550038588),(1380,4612235510914415722556),(1382,508960090381336593),(1383,1135039062996590725),(1384,169328817643556),(1385,1878069772278399036),(1386,99136086640987943144570948),(1387,1017921280006226052),(1388,1153045214095081632),(1389,1017908634884292744),(1391,1035911484024725525),(1392,12581147889260707692582),(1393,170428463489062),(1396,95668787273862),(1397,4169459615996366520368),(1398,8302034753246343667857),(1399,12544222866021097578525),(1400,3210102802479491235860),(1401,32039854985043498058162180),(1403,51509734935510302828009201757075947524),(1404,4612172460519632535612),(1405,124257968619629),(1407,436900847075967036),(1408,37782510954696407897251876),(1409,76171182027723709994508341),(1410,279256165802983444),(1411,1585329197751697481),(1412,1153054011731607725),(1413,8191286718314249896081),(1414,175929444237353),(1416,138000387637410),(1417,8855401035659521876039),(1419,120960574963913),(1420,1711436586065731629),(1422,34155733401252737667211269),(1423,257515709381291302889053274120),(1424,34155733401264832295256072),(1425,3547417),(1426,1441214007326769193),(1427,136354543165644),(1428,1974435),(1429,1153054010657570978),(1430,114860497212360430753120276),(1431,1787965337157812228),(1432,532377689667675874589113917465),(1433,15385147554161062486037),(1434,12544902944752088555602),(1435,1261048030589820948),(1436,1261055727171215377),(1437,1017933926738911410),(1438,127008760733831),(1439,1531305793096949828),(1440,563003285439946777),(1441,1639371844329504829),(1442,34155733401264832295149588),(1443,99136086609449551411879961),(1444,114859316620748507757060116),(1445,1783483730447679532),(1446,99135717629532080812924953),(1447,1445724207111176252),(1448,1711436584052219964),(1449,15385147558010427047996),(1450,202866405638224),(1451,34156139369260889183748144),(1452,959382182505652377),(1453,141303955292272),(1454,138555176222816),(1455,16711491737),(1456,1860038328989302809),(1457,3579051200253008257044),(1458,3210003713942578470920),(1459,11363577184513824161817),(1460,1878069769794920477),(1461,124259109470341),(1462,3481929),(1463,2695449),(1464,154487894016080),(1465,1139548159443697837),(1466,18858098736),(1468,3579082725447514095624),(1469,1819630178432057388),(1470,16980582641),(1471,8892371094902989766861),(1474,1842034377115516977),(1475,4169459615996366520337),(1476,3481897),(1477,31433842382078812268707848),(1478,391858252255797268),(1479,1139547061341249638),(1480,15089999660526044921902),(1481,117111478493331),(1482,4612194984565418565661),(1483,3394583760612538630164),(1484,15973703870),(1485,117653516034101),(1486,140754468847806),(1487,1139543211977023664),(1488,1002816059322052934992117514246),(1489,1396172512890789910),(1490,1022420481855627428),(1491,122060220833942),(1492,16711360564),(1493,110514073043025),(1494,63145470000283397004522633042554486813),(1495,959370086870974611),(1496,1022418282630906004),(1498,968391031027835033),(1499,62870636617056572025143429),(1500,1013423728363749521),(1502,2150158270771006118244576347389979),(1503,131951059410985),(1504,1080961229026295973),(1505,116558434312327),(1506,1139534415078768788),(1507,132506319429833),(1508,9150657041529354633318),(1510,15973802182),(1511,9445818455308029493410),(1512,138551887462461),(1513,6490650879656382460325621118582788),(1514,29059702832),(1515,1819630178902294588),(1516,188022797295635),(1517,170430141284371),(1518,851228161550262280),(1519,136354408882380),(1520,103374595022295089633804310),(1521,127007888842916),(1522,8191210140627239051399),(1523,13208337187768711561257),(1525,7674777890300112208007),(1526,105016045502636),(1527,118211594543305),(1529,1117010919182401686),(1530,12618036865012607426579),(1531,122060220809239),(1532,37783433354946639397535773),(1533,1585329197751640141),(1534,1261048030589820950),(1535,1585335794821406800),(1536,208924121587772),(1537,208915598762076),(1538,12987016794579311231025),(1539,118211393142934),(1540,1711436584052031547),(1541,136353871487108),(1544,139104396099806),(1545,1139542110049312935),(1546,1139534964834541732),(1547,37783101155903134801010710),(1548,1711436584051941421),(1549,208915598639163),(1550,1261054627659587589),(1552,1085494518890496176),(1554,130857387614409),(1555,132506655056073),(1556,99135754491495030974652441),(1557,207993875794555024665588318212),(1559,10920940888539839766533),(1560,76171551124778208997392574),(1562,9298167939327208341652),(1563,309519165997544756919495245870),(1564,139104395690157),(1565,16980517084),(1566,8043748802220925706402),(1568,1819512527466668073),(1569,1139547059999383758),(1571,257520848090887012944982867976),(1572,11843278096073809510408),(1573,31434764813864688064708633),(1574,130857119236286),(1575,16644022333),(1576,999917329072046230),(1577,1531276106215891012),(1578,16644825292),(1581,10920936402532599889945),(1582,1117025213370474697),(1583,4169428084752130891798),(1584,1153060609002537147),(1585,1153060607928737954),(1586,127007888580741),(1589,15089733919008555704326),(1590,16712081639),(1591,8296352310013454361379438493581316),(1593,31433842382079911780335624),(1595,279805884528897655133587054600),(1596,72543888064565304504762502),(1598,1585335794821480477),(1599,999917328869679127),(1600,17614238568165740544017971682778382365),(1601,3579091732646768836616),(1602,436896997912944662),(1603,139103322169534),(1604,7859209291242790887558),(1605,968391031363379333),(1607,262474421489161483201370275844),(1608,53174799185892145231764116699022016518),(1609,72846304045459243500118178),(1610,138555176222832),(1611,114362699792517),(1612,13023869716791220813832),(1613,463904849701183510),(1614,117111143178387),(1615,3837386672181287919624),(1616,1121506268646277172),(1617,9445858997602965242062),(1618,9445872508401847353550),(1619,9445818464105330393233),(1620,1139543211775852706),(1621,1013420430231478408),(1622,6493974569610130817159),(1624,12544348966810663755801),(1627,1639378441399312428),(1630,170431214927919),(1631,7674750867053080682631),(1632,421967749342159459622477478531062644752388),(1633,1139534415078768836),(1634,7674638256168252850309),(1635,14698602694),(1637,1076486768202145926),(1638,9335133491666540486862),(1639,1062970472634286228),(1640,119859452272786),(1641,1153054009718317232),(1642,3579091739247999860758),(1644,13577312604388730871825),(1645,7785431311701242953865),(1646,37782510914158511343714324),(1647,69521167673658758919274630),(1648,1540282755445891091),(1650,101165338599559),(1651,13208377720165357969481),(1652,34156213156237184021954608),(1653,828750302635262087),(1654,37782510954696409709248534),(1655,4169401061504159547433),(1656,1585320401322975249),(1657,2292184663154700393794777030926374),(1658,132506319233197),(1660,15839584420),(1661,16712081592),(1662,15839584452),(1663,15503753325),(1665,118211795796118),(1667,7859128219301800099880),(1668,92368641335345),(1669,12618036868861838041110),(1670,136905171460193),(1672,10810269458237556883522),(1674,1008927827197329615),(1675,120960709206212),(1676,10478448742390829391892),(1677,13208377720715449483311),(1680,563003285842878486),(1682,1711543788650594349),(1683,9445818456959444656288),(1684,462804790350056340991316879557594156417028),(1685,1540278906820018201),(1686,137454457340082),(1687,120960574963845),(1688,124258304163973),(1690,139104060448981),(1691,170430141087763),(1693,12544222866020157857817),(1694,279808000370424893023302664236),(1695,175930249560117),(1696,11363464594521126412293),(1697,140753663410351),(1698,1153043561941565590),(1700,1085494518957596873),(1701,127008761307337),(1702,11438305440071300743187),(1703,1153058959735447774),(1704,14430150809),(1705,72844237712862870622011528),(1706,1153054010859184318),(1707,13577871053491303743529),(1708,132506252345497),(1709,936859236700323973),(1710,11363577188362316300317),(1711,1648378493358686247),(1712,4612194984565083021341),(1713,8818579612809165349060),(1714,140753462108350),(1715,140753663287486),(1719,118211594543254),(1721,15385147560759206117436),(1723,34088887402518),(1724,68723637919766),(1725,963853888912793621),(1726,72241841135667323954593926),(1727,108207052065629594322788422),(1728,138551150084251),(1729,2040033),(1731,16712081633),(1732,123709353992340),(1733,140752589553809),(1734,122060220809351),(1735,122060220833927),(1738,999917328870719623),(1739,139104396001444),(1742,999908529421893767),(1744,1139534415548539042),(1745,1040442027995627655),(1746,138003609215111),(1747,1013428127148482695),(1748,8486466154740724072582),(1749,1153045214430683344),(1750,120960574455955),(1751,1085491218744549509),(1752,1747425245675167748),(1753,1013429776953188487),(1756,140751515803838),(1757,117111948648646),(1759,279252317310787604),(1762,1135039063399170237),(1763,8486502193434623328456),(1765,13577312605488242360361),(1766,15680241429891399680048),(1767,968391031363133587),(1768,252559716987521837668862312452),(1769,15385147558008279416877),(1770,131957436235919),(1771,1139548160853287132),(1772,1441220607818833937),(1773,563017030140936221),(1774,34155991763780352061521928),(1775,235846922043400),(1776,8523413693230765883526),(1777,1261030437329993745),(1778,163280832479254),(1779,139104396042404),(1780,950360688592978068),(1781,1067465825119142024),(1782,1017926229218066568),(1783,139103388999853),(1784,118211795820692),(1786,1157556511042060466),(1788,16980517052),(1790,1153045214430617760),(1792,15385147558008749203492),(1794,10920981455021548027940),(1795,120960977641668),(1796,122060220457095),(1797,122060220211335),(1798,1040455223679312073),(1799,139102919499972),(1800,1022438075987951764),(1801,1315075283132653581),(1802,262463237744553761983627837444),(1803,1085498366040055973),(1804,25692699261630871540932613),(1805,154485410668564),(1807,1711436584522055740),(1809,139104060407996),(1810,8782592875430738974736639282454553),(1811,124833028351989302738337814),(1812,14056914437307206254614),(1813,1080990367828746281),(1814,828759099802173573),(1815,75566719199019676841803926),(1816,116551789518869),(1817,14161494171),(1818,12685050031),(1819,127008022798471),(1820,119687567288493311217205314),(1821,1387155418031472669),(1822,262470492295739760873408970758),(1824,1396163717401845785),(1825,2535563670948496279326199803977774),(1826,1261048029516038161),(1827,1040453574143393927),(1829,8707818078075520057476),(1831,270245116378267668),(1832,8486502191235465855176),(1834,99136086636478846428848196),(1835,89464680084040121072164881),(1837,7859051647112414560389),(1838,1117002668414541833),(1840,7859141725702904266899),(1841,1139534415213011140),(1842,1139534415213011077),(1845,1711436586065559581),(1846,122060220711065),(1848,114362699776135),(1849,3837386685926659637273),(1851,1585320400853246025),(1852,262474118076930293647676858374),(1853,21476401212),(1854,13208422760010325221414),(1855,1787976885251268612),(1856,12544200348022356475909),(1857,111225344837124888237309997),(1858,1116976278860898357),(1861,16175128711),(1863,732933046702085125956226564104),(1864,756651469326983189),(1865,208915598762037),(1866,132506655138011),(1867,14698602649),(1868,10920940892388331790341),(1869,1000345016090395721732169203716),(1870,140753663287471),(1871,83568588398613),(1872,16175128774),(1873,139104395755684),(1875,14020088496555383365692),(1878,7637857366808617689224),(1879,16175128742),(1880,13208364209916567142441),(1881,3837386685926659661849),(1882,1139537714419056815),(1884,13577312604388730732585),(1885,1585335794821341257),(1887,222108462866476),(1888,8377269058707474375088808988762134),(1890,1035947774888738918),(1891,1008889885857849365),(1893,132506319167657),(1894,981897982156013608),(1895,810731505945059460),(1896,12819202210),(1897,132506655056079),(1899,92367365840936),(1900,1540278906820042759),(1902,136347831148597),(1904,1153054009650938018),(1905,88520953921552),(1908,6641390878618515374121),(1910,1747420847360221188),(1912,13504412838869617721397),(1914,10847144917140509089798),(1915,973052910991602402545413726274),(1917,4612172453919945277469),(1918,8892267504412428337297),(1919,62871780490838325389951121),(1920,136349643087893),(1921,126455716831366),(1922,76171181955672715442585733),(1925,136349710737540),(1926,1117016417277452433),(1927,187472571211796),(1928,1585329197751574557),(1931,136347830951989),(1932,1585320400316342301),(1933,1585329197751697425),(1934,9150670551779823460556),(1935,463918595878305799),(1936,175924880678941),(1937,123709756711113),(1938,9445818456958840709280),(1939,8855446084306689687696),(1940,129756533653668),(1941,3394592769464886042644),(1942,1382790498151249048521751127997607798269591556),(1943,959381083329708168),(1944,1139547060267884750),(1945,128452537793668148296753200),(1946,1117024113858846924),(1947,1117003218775326857),(1948,124258304303237),(1949,1010265461698437987236542169117),(1951,21475762223),(1952,127007083274373),(1953,1117019159009239113),(1955,11363757328498919055401),(1956,1819630178902294557),(1957,792315781208162599688567537693),(1958,117111747141780),(1959,3657466509564528247290731527540701578840817730),(1961,14295834787),(1964,1085487370991116421),(1965,562164749188525324883156363724867061825540),(1966,124825649627337670323806215),(1967,1062973771169046661),(1968,1059710829693804739066778370077),(1969,123709488251078),(1970,122060220833990),(1971,990911779084845262),(1972,102770058275970783923052564),(1973,1261054628464893974),(1974,139104865665236),(1975,71946615422696261560994911438455848964),(1976,8486484173537817460935),(1977,1153060607929049303),(1978,34155733486834874482630678),(1979,1589821251701121029),(1980,129756667912356),(1981,562997785734127641),(1982,127008761372879),(1984,1010196854899879905402200621122),(1985,6896712543703496560642099014475796),(1986,8191322731717166416004),(1987,37783470270965980770877486),(1988,63140865380791356107833936900438474781),(1990,31133049917337438513209366),(1991,4612077878326159679510),(1992,127007083225174),(1994,17614238560735380225243086713983975468),(1995,1531274456545263635),(1996,123709488275606),(1997,1153045214095057056),(1998,1153053461439037659),(1999,9445746397715669573792),(2000,175929444237329),(2002,123709488152729),(2003,14020088513048997437500),(2004,2150116177182228783602249391816713),(2006,139104395911375),(2007,118207298977924),(2008,14942245541958624911366),(2009,7859218297892692459652),(2011,309519165554831903600538984484),(2012,14456814951072598404406563834676953092),(2014,3579082721601572380689),(2015,563009333223620637),(2016,1819512527802212369),(2017,9297969744653746610197),(2018,3579082725447514112020),(2019,1040455773166649551),(2020,1261048030455603207),(2021,11363757328497979400217),(2022,8376897638614008862251113966485529),(2023,1135039061654339780),(2025,9445746397715199680663),(2027,1139510223473844372),(2028,98966248267911),(2030,4612194984564613259293),(2032,2292174757820923670924331210866754),(2035,14647043593583743614985),(2036,1085494518152282312),(2037,1135030266232520913),(2038,9261337508718981775522),(2039,262474421489152474352848510994),(2041,3813571725788089097428966604677465285943738412),(2042,9298239994171863146644),(2045,8191322759755786788996),(2048,1062973771504853198),(2049,76171182036763894597722162),(2050,8080633278769633886343),(2051,7416320781044350500996),(2053,93702598165043754723098630),(2054,1139534415682830498),(2055,1117016417478811854),(2056,15090697706923750531080),(2057,15090697706924220629017),(2058,3579091739247999860761),(2059,123709488251015),(2060,633901168695811224612172914893),(2061,1153045214564819104),(2066,32039854998555396451901444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596569 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2941d28deb19f9 0x4740ad831b045e 0x296341805105c2 0x8bc33e87a119f9) (w 0x56c02882e10636 0x2f3207cc683023a 0x2a821dcc4010c9e 0x4c64982dd85ba)) (q (w 0xee41da840f06da 0x8bc7a08ecb01f2 0x2942918d490636 0x56c2d886830cfa) (w 0x360c08e805105c2 0x29624f81ce8027 0x1c39a832f14c5 0x66409e81410036))) (q (q (w 0x1cfc0b3816114b6 0xd7c29f87750e62 0x43416784171372 0x1672003c11d00a2) (w 0x27cc0b384e107e2 0x24bc08e8731147e 0x38ea07cc9db0026 0x24fc29c80f90eea)) (q (w 0x4344ed82cf000e 0x2fe207cc051023a 0x1384331839919fe 0x28fc08685451462) (w 0x14416789b90eea 0x360c499422f823a 0x276c07c8b5d045e 0x276c54b86ce81f3)))) (q (q (q (w 0x3e46c18941115e 0x276c003894c845f 0x3dc7d743b9845e 0x37d43648d8f174e) (w 0x16c45678d0d0cfa 0x325431884c513b6 0x3e411783b9000e 0x276c44740f793b6)) (q (w 0x8be4ec8bfe81f3 0x3e40288b410239 0x40042298d1681f3 0x5c078879f0d76) (w 0x13146328fc70496 0x3e443f8e370b62 0x144170815b0ff2 0x3c6a00bc0f7023a))) (q (q (w 0x220a078cde31302 0x5e07b80171b06 0x5e00b80f71101 0x14207bcaad0d49) (w 0x3f246e840f986a6 0x4043c18b23061a 0x3e460080f71066 0x105c2df85e9048a)) (q (w 0x1440a289db059e 0x3f32122c11d002e 0x56c3fc43b98d12 0xf6602882e1023a) (w 0xb7c51d846f13ed 0x276c0048a7d049a 0x35f4007805105c2 0x16c400b84ef0026))))) (q (q (q (q (w 0xfa610883d885bf 0x23346c180471245 0x47400b801307d2 0x5c023811c8803) (w 0xbcc1ae875c8833 0x5843958a2d1556 0x402c56d87490806 0x37842e98043167a)) (q (w 0x390418681f1050a 0x14416784170b7e 0x5c0a284ef0026 0x16da142c5b1023a) (w 0x95c0e880b70c22 0x40407c870f15a2 0x1cc40b2816100da 0xa143bd8781145a))) (q (q (w 0x5144ed82cf082e 0x5c20086310496 0x16c402883d9023a 0x3e408880f6816f) (w 0x1442f185e9048a 0xfa420080b7023a 0x3dc1dc876c816f 0x3de20b88471556)) (q (w 0x7c418688c50efd 0xb3c108807d05be 0x474318814500a2 0x13bc48d8013125e) (w 0x2dc5ae8d0d002e 0x106446f40f993b6 0x276c05b8b5d01f2 0x33ec023831a816f)))) (q (q (q (w 0x5c02882e102b6 0x2dc4b9811d16ba 0x2dc445404793b6 0x4c3038047000e) (w 0x2552003c01709de 0x2dc0038c6d1b06 0x1f247e98472800f 0x4e2bb8ccd1352)) (q (w 0x34f200bc3150015 0x11e32086490866 0x270c0db826d11ed 0x386c0af40518016) (w 0x13340ab8500816f 0x1044264821881f3 0x4761d38f23162e 0x225a0afc1f91c09))) (q (q (w 0x247d9421986e2 0x13a466d84291b52 0x9165c983a7000e 0x146c2908e7b0365) (w 0x16c51680110f16 0xbac223846500be 0xb3c1988411081a 0x2854097808b06a6)) (q (w 0xe9c12280fd113a 0xa1627788cf1126 0xa3215fc2bf1989 0xf8a146c4cb0b06) (w 0x15c47ce42df9b3a 0x6a443a42f3800e 0xd7637c8876862b 0xea41dcc79f1a2d)))))) (q (q (q (q (q (w 0x26342378ab287b3 0xf4465f43e98b0e 0x30d4272889d088e 0x2152200c3a3098a) (w 0x100e07e8a151346 0x106633886951869 0x120646f853f10e9 0x2c2a24fc58d0d5d)) (q (w 0x31f443a44cb8b1a 0x13661e489de899f 0x10d2271c1151f05 0x3d7446a44358a16) (w 0x1a8c00386370c66 0x1e1c27c859111ba 0x1cac3948999131e 0x235400388dc89f3))) (q (q (w 0x4052293c20109f7 0x12ec29b84f70f72 0x1446b83590246 0x1e1c35240058286) (w 0x1e243c5898f1332 0xd4c0024123870a 0x121c27c81610246 0x50c6908a510e4a)) (q (w 0x18dc31e88d71192 0x13ea002c04911b6 0x140b284f9078a 0x18c400081430a4e) (w 0x161d987a28003 0x1862024c2851199 0x129447441238aea 0xf162c58b2a850b)))) (q (q (q (w 0xdfa27cc8d70415 0x2adc0b044fb865a 0x13ec1b98b4b123a 0x1e4c59189991836) (w 0x16743f787e51eee 0x22d40ad88d71192 0x2a5c46d88cf0a6e 0x6c04044fb91be)) (q (w 0x5840b380eb008a 0x2c8c3a08a5b0332 0x20cc5a88cb08a4f 0xcb455b85270f9e) (w 0x237c29b88c910ea 0x14444e9455b82b6 0x13ec246855a8ae3 0x237c54b88db09f2))) (q (q (w 0x19c465144fb919e 0x4ac519455b9366 0x1e8c66d817b10ea 0x21d2303c89307be) (w 0x3394684884101ea 0x141400386070c36 0x26cc266858b02a6 0x181c18a8a028c0f)) (q (w 0x2a5c46788db083a 0x13ee27d885511be 0x2334115848713f9 0x21d420085650a7e) (w 0x163c50a889d1b1e 0x134c54b88db0842 0x13142268ed701fa 0x2072200c8df09f6))))) (q (q (q (q (w 0x1ddc1c28a85054e 0x1fbc039806d0f26 0x121c2b2859b1906 0x235c46488cd1ca2) (w 0xb3c5314607800e 0xcac1538a1d0d12 0x11f445a8d3f070a 0x647fd85650b32)) (q (w 0xa9c3b28715015e 0x34fc7d083850656 0x296c0cc882b0f16 0x22d443a873f13e6) (w 0xe8c68b85290456 0x224c46b88c90c0e 0x3b5c07e842f083a 0x3fea057c4c5089a))) (q (q (w 0x2bc00581310b16 0x1314226840110aa 0x224c54b88db09f6 0x1bdc4d140af91be) (w 0x31f21d1c8d10f1a 0x10fc50e87ef0ad2 0xdc420182a31646 0xdfc1c28283028a)) (q (w 0x215443a853f0746 0x232407e8ed7142a 0xe8e26988d111ae 0x2c8c4c78ce110ad) (w 0x235c26787ef0fc6 0x235421781451a42 0x2f3a200c8d1000e 0xdbc75f86e104ae)))) (q (q (q (w 0xb54196837f07aa 0x10042b285690ed2 0x235c46481451a42 0x10bc05788d11126) (w 0xc9468443d591be 0x28441c286e111b6 0x2154501867f1e9a 0xe8c00584d307aa)) (q (w 0xf5646f842f015e 0x1006005842910a9 0x3fc64787870d4d 0x235c43a832d0a7e) (w 0x1c46a8d21085e 0x7405788d111be 0x1bdc200814502c2 0x1e2c3c6898f1332))) (q (q (w 0x2bc46883d50f12 0x100629687b487ab 0x2cba201c5691025 0x50c09f8e390036) (w 0x5840b38c7d14b6 0x8ac39587e50e7e 0x10a629f810d1056 0x19ac16882831fe5)) (q (w 0xd3c2968d3f070a 0x20ac4c7879105d6 0x1cac3948731145a 0x9745de42d186a6) (w 0x66414185670ad2 0xdfc1c28c7d14b6 0x8ac3c587e50e7e 0x133e1a9853f1056))))))) (q (q (q (q (q (q (w 0x10bc46b88c910ea 0x2cbc1678f1e89f7 0x235c464897b1c72 0x376a303c00711aa) (w 0x181c64786890ace 0x235c29f8105022e 0x12e443a800711aa 0x13ec21780fd089a)) (q (w 0x2bc46f83d511a2 0x237c18a8ba887ab 0x124218ac3d5119e 0x2ffc7f380670002) (w 0x1f0459187e302ca 0x13dc3af87db131e 0x323c2b48e39165e 0x348466a81130206))) (q (q (w 0xc5442a8145172e 0x235421788d71192 0x237c29b84bb000e 0x2bc46883d5119e) (w 0x234478781c680cf 0xc561a98770815f 0x21d41968bad18f9 0x263c3f2883112f2)) (q (w 0x1f144f68a3f0f26 0x232425d81c70f9e 0x3f400388d511be 0x167421b819c87ab) (w 0x20ac11587e50e7e 0x3b5c43a853f099e 0x235c46483d5142a 0x3b321eac0fd11be)))) (q (q (q (w 0x36340aa8d6f0b06 0x124646784c5113a 0x133e74b84d91d99 0x2744766858707ad) (w 0x4ac09287a302aa 0x124429b83150016 0x19c46f83d511a2 0x13e446d43d581fa)) (q (w 0x269461e86e1119a 0x161c2398d6f0a0a 0x124644989d11d9a 0x1fbc2cb845d0ae1) (w 0x1cac591843113da 0x4ec4658161045e 0x13bc46b88c90922 0x19c46f84918a6e))) (q (q (w 0x13e61ea885501fa 0x162c6c78d070ff1 0x13e61ea84f9119e 0x3c6424285271065) (w 0x10543c587e5109a 0x105629f84291056 0x6742ce84370745 0x235c464853f082a)) (q (w 0x2bc4678ed711a2 0x1fbc39589c501fa 0x14ec41544859646 0x21d2168c72b05a2) (w 0xb441d18413090a 0x1c46a88d71192 0x2bc4678ed711a2 0x3f446889a301fa))))) (q (q (q (q (w 0x237c1ea885509f2 0xe8e54b88da815f 0x1f944f68999130a 0x30f460343d59cee) (w 0x104e44989d11d9a 0x4ec4658431045d 0xf544668e910826 0x120c4c4422f8a6e)) (q (w 0x8bc267885487ab 0x2ea2209c8df00ce 0x39dc3f28d7306a6 0x215420988cd0736) (w 0x8be46f8067045e 0x1eca209c1b50c05 0x37645648af90d12 0x26646928875065a))) (q (q (w 0x33c43f787e50f26 0x1e8c209883b0912 0x229422c858907ae 0x232474b81531d9a) (w 0x237c29b800711ae 0x233403380af045e 0x2a6c26b43d7919e 0xa9465e866b102e)) (q (w 0x3ddc1058287123a 0x27b43c187930a6e 0x404c40087e51332 0x3b32143c7ef1646) (w 0x3b32152cd670652 0x20ec65385090c46 0x33c423c847b13a6 0xdbc1438bff14f2)))) (q (q (q (w 0x1b841e28257054a 0x235444988c90b16 0x236c29b84ef000e 0x215446788d70416) (w 0x8bc46f88cd07ae 0x1242117c8cf00ce 0x8bc2678855156e 0x8be03388df119e)) (q (w 0xa1e21385811b8d 0xa9628d85891d99 0x2e9c6c781570009 0x289c3848067054a) (w 0x2a002c0af045e 0x14b4563422f85b6 0x19c24f42a58d12 0xdfc383878880cf))) (q (q (w 0x21542ca804885b7 0x20ac353810d0cc6 0x1c46a899916d2 0x1243f28c7c8093) (w 0x120419683a311a2 0x12646f800510ea 0x2d2c08b81051489 0xdc4555813b061a)) (q (w 0x163c20c8e2f059e 0x235443a88b50c62 0xa0c1b7877b000e 0x1de4419877706fe) (w 0x235c02485690ace 0x342446881b51192 0xcb41d1878b070a 0x2bc00280670902)))))) (q (q (q (q (q (w 0x43420a406791be 0x75c3a28e3887af 0x380450f81170bea 0x215403389991056) (w 0x15a40d488cf07ae 0x235c46488b50092 0xcb41d1887511a2 0x12646f80050902)) (q (w 0x3424033c48d01e9 0x280c31883251076 0x301435543d78016 0x1cac59189990fde) (w 0xd1220aca6b02c2 0x23242ce8f110002 0x607f810b11ae 0x17d431c86351eb5))) (q (q (w 0x1e4c4cc83850d56 0x43f787e50fc6 0x348420a810b01fe 0xf5c42a81451f1e) (w 0x21d419683a30092 0x2bc00288d10902 0x1c46a88df11ae 0x2a543328b048003)) (q (w 0x4341a7400586a2 0x8e417c823c8093 0x4f400d86fc815f 0x5840b3819d0282) (w 0x1e4c591874117ae 0x1f3c4198b2c847b 0x8f61ac823c865b 0x151419687410339)))) (q (q (q (w 0x7760ee800a8747 0x2a18bc3170015 0xc0400542fd85fa 0xbfe17f800a8603) (w 0x2a097c12f0015 0xc1400543038606 0x4ce1708132860b 0x2a092c1250015)) (q (w 0x4ac00541298252 0x4c6098800a8257 0x2a17cc2f90015 0xb841b341e383c6) (w 0xbc6178800a86cf 0x2a17ac2f50015 0xd8c00542d985b2 0x7960f2800a86c7))) (q (q (w 0x2a0f4c1e90015 0xb8418d41ed83da 0xc7e170831e8637 0x7ba18ec2e10639) (w 0xb8411641ef85c2 0xbde17b800a845b 0x2a1b2c3650015 0x2ed400543d796b2)) (q (w 0x10663d7800a882b 0x2a240cac30015 0x2e94005416b82d6 0x12465d8800a890b) (w 0x2a24fc8ad0015 0x26dc00544cf90b2 0x13ee609800a89f3 0x2a136c26d0015))))) (q (q (q (q (w 0x243400545099916 0x14b6644800a8a4f 0x2a2b8c2e11c69 0x1d8400541cd839a) (w 0xe061c0800a8b07 0x2a2c4cc630015 0x37bc0054595940a 0x181e79c800a8c07)) (q (w 0x2a101c2e10405 0xb845f64137826e 0x386070800a8c1b 0x2a30ccf5f0015) (w 0xb84198429d853a 0x187e1708ad68663 0x3b3a312c2e111b1 0x3274005463585c2))) (q (q (w 0x18e6510800a8c6f 0x262a31ec2e11dd1 0xb847e1464785c2 0x19ce63c800a8c93) (w 0x2a13cc2790015 0x3f5c005467f99ea 0x1abe17090048d5b 0x2a35dc2e11fb1)) (q (w 0x128c005425384a6 0x18e031800a8947 0x1f6221cc4390015 0xb843ee46c385c2) (w 0x1b266f4800a8d8b 0x2a366ca4f0015 0x2ebc005452b8a56 0x1bfe472800a8d9f)))) (q (q (q (w 0x2a170c2e11f65 0xc94005470991ce 0x2e057800a864b 0x3572057c4a901c9) (w 0x16c469844a9859e 0x197c22285bc8e23 0x203c36b44458bfe 0x1b7c00947198db2)) (q (w 0x3f3c5364013990e 0x1c9658688dc8e47 0x1d2634b82d90cf5 0x2923aec82d1619) (w 0x19d453640a58926 0x104402b852d0ce6 0x3ca2249c637080e 0x1d8602084e908ae))) (q (q (w 0x18dc48c81ed0262 0xd0c52989748ef3 0x237415987251546 0x3b46c68f848e4b) (w 0x15dc2628e65178a 0x1c944b8477f9f32 0x1e0659b892c8e4b 0x39b21a4c3491721)) (q (w 0x19d46a547878b16 0x1bf23d0c3cf09fe 0xf521adc99f06b6 0x162c4a547a38a76) (w 0x146c22388228f4b 0x10341e4890f0f57 0x1b479f8c908f5b 0x1fbc3c98b2302ca)))))))) (q (q (q (q (q (q (q (w 0x13145f747af960e 0x1ebe0a287ae8f73 0xefc15382b31cf1 0xe0c5f0834706aa) (w 0x263c1bf830f0e0e 0x1f3631487188f83 0x2f9c21d8cd900fd 0x176c1de8e550cce)) (q (w 0xdbc3e689610fbe 0x245c4b48f4b0f82 0x1fcc4c78971090e 0x16344ab8c850546) (w 0x1e0c3c987e31886 0x20443f38a8f0fde 0x1ebc243859d0fd2 0x14a44b4891712e2))) (q (q (w 0x4b4517407f92ae 0x1ebe3318dda8877 0x1f0651689991691 0x38b207bc0f71295) (w 0x13fc60583df0b9e 0x13147cc81b9202e 0x287422c831f01ee 0x1c947d082af1096)) (q (w 0x2a0436c86e512e2 0xa0c14f836f02b6 0x1f043c5837f1546 0x1a242f48687021a) (w 0x245c2a385290d16 0x255c2bf8efb127a 0x1ddc41986ab0a7e 0x3de1a886651372)))) (q (q (q (w 0x152c00a8dcf1369 0x29ba0dcc90f0aa2 0xe9c53684091c16 0x29461e8575098a) (w 0x15442a5824b039e 0x22640dcc1b9121e 0x243c0dc8d87201e 0x150c247800c8373)) (q (w 0x30f218fc8270062 0x2f9a2a3c54d0aaa 0x152e3f983090cd2 0x173e34a85810da1) (w 0x1e7a10fc04b043d 0x13147318d6f091e 0x1c9637681fc8bd3 0x3da23e0c5771f3d))) (q (q (w 0x35da3e6ca2d13da 0x1d723ecc2cf06a2 0xcc4122852901fa 0x2d7c4a4894d11a2) (w 0xe9c4558a9713b6 0x358c70b42459262 0x1c044a48845095e 0xbbc516878b161a)) (q (w 0xcc646881d103de 0xedc109821b0b8d 0xe143bb8dbb05de 0x1e2c3fa88330ca6) (w 0x1d744158a1f1292 0x16b42f986b1129a 0x1c4a18a9f0b7a 0x24c45cd8529074e))))) (q (q (q (q (w 0x84c01d83308427 0x19f4468800701fa 0x24c41d386c31736 0x240188da88427) (w 0x1c10982e10f86 0x36ea109c931074e 0x447fa8495079a 0x16d43f086b108a6)) (q (w 0x19d426381ed0cfa 0x18dc53687c309da 0x29ca10dc931074e 0x1ac44a681cb169e) (w 0x19f42f984e50a52 0xbe454f85bd0cea 0x24c41d3821b0d06 0x2e6c5568a1e8437))) (q (q (w 0x139429486b1129a 0x16f433a867d0be6 0xcc649883a7153e 0x10343578447018d) (w 0x2d7c1198da90822 0x31e1098683000e 0x3f41988931074e 0x103407185b48427)) (q (w 0x139411986750822 0xcc410986c31c0e 0x24c41d3868301fa 0x1f0c06384ec81c7) (w 0x31e49883a701c6 0x31c00b821b11a1 0x7942de40c78d06 0x84e7ac841081c7)))) (q (q (q (w 0x252a10dcd831295 0x2ea44a5433196be 0x1b0e10c8eec8d63 0x19a380ccfb1291) (w 0x22044a587010562 0xcc446881b5108a 0x13a033c21b1282 0x3a433089210bbe)) (q (w 0x1a9c6e9830d048a 0x2da44158e0103aa 0x26640338317059e 0x1e243c589930fe6) (w 0x72c29f81f91546 0x1c4a18901128a 0x220410d89411296 0x23440da88450562))) (q (q (w 0x276c4a5404f8662 0x13c074c94d00cf 0x72e54b8948809f 0x57a380ca971295) (w 0x1dec3a98e8f042a 0x14dc18a80fd0e9e 0x2504033894d009e 0xcc446881f90436)) (q (w 0xb3c4a580071286 0x2482027c7011292 0x2504027824504d2 0x19c4a683530436) (w 0x1c044a482b31296 0x72a027c33111a2 0x1c4a1804f0bba 0x1ac419888d11296)))))) (q (q (q (q (q (w 0x16ec13d8040809f 0x336c53b406783d6 0x1d720e5cb931ea6 0x20aa0f5c53f06be) (w 0x320210ac35f0a7e 0x1194131421b8a5e 0xe9c2da840d0892 0x3d4c66d84c70cea)) (q (w 0x73a0e5c1cb1726 0x3c8c2a88db317d6 0x1efc0458b17074e 0x9160e587991726) (w 0x6aa134c49717d5 0x146c2908ce502e2 0x17c02d84b7039e 0x1efc1228a6d08ca))) (q (q (w 0x2c5c22387991726 0x1efc045840d0396 0xe9c0e587991726 0x2e4c3df808b0822) (w 0x9ee0e58799074e 0x1044203808b0725 0x1034050861e8663 0x2e4c7a98393072e)) (q (w 0x72c3cc83a707ae 0x1a0c0b882de896f 0x148428d8da314da 0xcc424a84470022) (w 0x2c5c7a98b930f32 0x22c20683d10396 0x120b8c3a704f6 0x255c07e81b306de)))) (q (q (q (w 0x16c0b88975111a 0x146c290854f00be 0x12dc0458011081a 0x2c5c2238a6d07ae) (w 0x1e6419884950956 0x3d4c1d38b930396 0x17f4800405b84f6 0x1b4202fc55f0626)) (q (w 0x2d92045c64d0ca6 0x21b44ba888d06be 0x3de40e882330d06 0x22e032805b0116) (w 0x22c26980c71295 0xbc05186350a0a 0x146c2a7851f14da 0x12bc24a805f098e))) (q (q (w 0x103420384470956 0x6aa045c05b074e 0x35c32e40c78b42 0x1b1453640d78b52) (w 0x5c61d38099005e 0x173a0e5c23103dd 0x10442de864d0ca6 0xe9c017803b0426)) (q (w 0x18d428042139be2 0x13146f8805b0426 0x148c1f142138b16 0x17cc50f427b883a) (w 0x8c43bb865b1066 0x11bc70b81ef1f96 0x36a41f1840502e2 0x84c0458529074e))))) (q (q (q (q (w 0x744446805b10da 0x724696423192ea 0x17c263851f14da 0x9ec11883cb201e) (w 0x196a0e4c2130116 0x11bc6d48e170396 0x310c1018c5d0076 0x7247078a370bfa)) (q (w 0x16c436808b074e 0x1bd201dc2131296 0x197406b80a30caa 0xe4c31a80ef018e) (w 0x11c4459846f14da 0xf8c33a840502e2 0x2a7c2de8da90176 0x3d4c01d8be31d46))) (q (q (w 0x84c045805b074e 0x17f437386568077 0x10142378d871166 0xec0038da907c6) (w 0xee1d3808b0426 0x2345e388210abd 0x29b451b82e10cea 0xec00486bb0d5e)) (q (w 0x4ca01dc05b074e 0x13b433a84c91506 0x16c1d3803b09ca 0x4424a89c88077) (w 0x1394255805e8117 0x107c2128395080e 0xec31b8f530726 0x1284738405f874e)))) (q (q (q (w 0x19d427c408b8116 0x22c02f40a38c0e 0x17e01d80a3074e 0x109c02d81bd05bd) (w 0x39c425785211e46 0x28c2158d8d0b62 0x139428d86371ea6 0x17c26383a70076)) (q (w 0x194c17c85bc8117 0x378a05dc67d0d06 0x255c42580c796e2 0x22c20688a910da) (w 0x3f4791805b0176 0x131c272852914da 0x10ac73884af08f2 0x18dc7a980a300be))) (q (q (w 0x21b2045c3a70076 0x255c42588dd018e 0x79417c86530d0a 0x12bc0458a9f0b6a) (w 0x3f42948e7108f2 0x131c2158a6d09ca 0x18dc051805f1e46 0x16c1d38f530076)) (q (w 0x132426382628077 0x22e0a28e4e80bf 0x11dc41780c904a9 0x16f2051c6230b1a) (w 0x1b6205dc60103d2 0x14fc44640c78c96 0x7e475789608193 0xd4c3ae40d783e2))))))) (q (q (q (q (q (q (w 0x2c347d0889482e3 0x59c398879106a2 0x21b44468065021a 0x6f601d897100b6) (w 0xadc4548bdd0d9d 0x237444a809903ca 0x16c436803b12e2 0x64478d41c980ca)) (q (w 0x1c6c4f98de301a6 0x1e343c787910dee 0x3c6a0e5c48d0566 0x12340c9818f0e3a) (w 0x65438d80d2831f 0x63c0b380f10e5e 0xacc24681cb1f42 0x64e7888344831f))) (q (q (w 0x65610883210c71 0x2ad40b3838d0325 0x1e343c886f713e6 0x39c0ca8343161a) (w 0x212c04980871232 0x245c26981c9031e 0x21b4446806512d2 0x6f401d897100b6)) (q (w 0x13143d28500810f 0xbc45480ed1296 0x63e043894b1be2 0x35bc62181eb12e9) (w 0x25c41d3863701da 0x1314487888d0076 0x21c4a58df101fa 0x1e9470540ed831e)))) (q (q (q (w 0x37c401780ed0f7e 0x21e01d80871296 0x3d4c01781330925 0x3c8c052805b074e) (w 0x3b604389570076 0x3b46c486810e45 0x21c4ab803b074e 0x1946ef822a81db)) (q (w 0x14a402d886d021a 0x330c4ba835f09ca 0x3b431b888d0992 0x21e0438957074e) (w 0x37c428481290f7d 0xf343bc40ed8076 0x2942048553201e 0x21c1d3803b1e46))) (q (q (w 0x3c8c05284928267 0xec0c7c3a71ea6 0x3f425c8b8c8327 0x2aea0dec4ed09ca) (w 0x6f20e4c7910fde 0x21b4487894b074e 0xe9c20683b700b6 0x120c64741bd810e)) (q (w 0x264c4f98d370b3a 0x17bc3c487910ace 0x72e0fc82b3161a 0x7441668de502bd) (w 0x72c1a1830505fe 0x3acc0fc8c7300e2 0x1c60a282b30bba 0x352c2da83a90fed))))) (q (q (q (q (w 0xe9c03889610b62 0x25c40de852912d2 0x21b40c989570076 0x1bdc3eb407180b6) (w 0x29ac3c685f5027e 0xd645518b950bde 0x212c13483a912ea 0x4a4078888d1232)) (q (w 0xe9c03880fd0262 0x255c0438969122e 0x21b40de85290326 0xec4b882b300b6) (w 0x3b43d28a0680e3 0x2822038c0711296 0x2374071838108a6 0xec1d381bd00e2))) (q (q (w 0x238448c4071810e 0xc0c367800b0262 0x114c3088dc504de 0x4c417d89188017) (w 0x1adc62183030d9e 0x2a7c33b800b027f 0xec1d381e501c6 0x3584446400b810e)) (q (w 0x25c41d3813f12ea 0x237429480870076 0x2ce2071c5f30016 0x167442587ef1646) (w 0xf342058479092e 0x4fc0ca8672827f 0x18446f88c431296 0x7a417c82f70b66)))) (q (q (q (w 0xec1d38f5301c6 0x1c4043805b10da 0x237409989570a52 0x2a7a071c4530016) (w 0x3aca09fc67705e2 0x25c42ee8193876e 0x16741fe884a832b 0x6542058479092e)) (q (w 0x255c2ee85291886 0x1bbc651419592e2 0x1cb442584970f56 0x11e42ce87ef0eb6) (w 0x255c4b085dd0a52 0x64c20541bd92e2 0x17744a58195037a 0x74417c89611be2))) (q (q (w 0x16d42de866f0b62 0x25c41d3813f01c6 0x21c02d886d0076 0x2c46e813300e2) (w 0x1cc459181c88017 0x268c62f82a301c7 0x21b44b48917028a 0xbe44468be312c2)) (q (w 0x252c02d807101fa 0xec4b8800b121e 0x1c402d83208267 0x1c40f28a9e80e3) (w 0x2c1d381331c22 0x1c408e895680e3 0x2e0438f530016 0x255c79180a50821)))))) (q (q (q (q (q (w 0x1c6043803b074e 0x4762048cc71fd5 0x1eb47f586ef1f39 0xec1d383cf0822) (w 0x4ce038858f010e 0x47209fc3d50851 0xe9c09f894b0266 0x21b448b803b12e2)) (q (w 0x2c043896900b6 0x14a44ba80710b1e 0x2c4ba8f17111a 0x22341af813e823b) (w 0x25c44b4886d122e 0x25d401d80c912ea 0x474487894b0016 0x13ca064c05b00e2))) (q (q (w 0x11e479783b71376 0x28b44c787ef0b36 0x21c39587291646 0x16c436800b00e2) (w 0x60c195837e823b 0x67479d850f0e72 0x1cfc4f9878b032e 0xd441778775145a)) (q (w 0x4740b3801f0036 0x4440018969122e 0x2c038886d111a 0x47602d803b12e2) (w 0xbba071c0e31345 0x271451681970046 0x25a448b80e28047 0x2c01d89710222)))) (q (q (q (w 0x159c2b4805b10da 0x38e4468071023a 0x310c1e486351209 0x38c4a58df1121e) (w 0x21c02d83a70032 0x1032071c0c90016 0xe9c4878c430792 0x3ee2043c0c9010e)) (q (w 0x59c5868fa10286 0x2234086835102c2 0x38c005891707ca 0x21c4a5805b10da) (w 0x1ca43c4803b12e2 0x3c4468881d6823b 0xabc51687ef05de 0x29ac3958b230566))) (q (q (w 0x2234086835102c2 0x317c08e898f137e 0x252c064820312c2 0x2c03880e3010e) (w 0x245c02d886d12d2 0x252c0a2803b12e2 0x1c602d886d010e 0x3142043c6e51aa9)) (q (w 0xfa41ec40c98276 0x47605285a281c7 0x39aa000c9db0001 0x45472241338a8a) (w 0x50e6c188dc827f 0x64e52b857d07bd 0x3dc20cac2811cf9 0x19c427f85a32032))))) (q (q (q (q (w 0x6f6106821e832f 0x64e00384270325 0x3e0a0e4c23d0659 0x10d20e5c4e10862) (w 0xc0a0f5c45d06a6 0x446e4203967e 0x40a188d28003 0x12ec0878f2a8003)) (q (w 0x93a0a1c21f0a8a 0x1b6c4948ca51a2a 0x26ac71d4213800e 0x28fc26f866b0cc6) (w 0x1eec08e42318456 0x252a08ec5770dbe 0x3b1211ec92d1a16 0x217a131c823000e))) (q (q (w 0x1d92134ce311d3e 0xdcc1b8841706b6 0x1824593829a84f7 0x23042a986df1a6a) (w 0xb3c6df42819eda 0xb3c1a88a7085bf 0x30ec29489ce85c3 0xa841f580ab04b2)) (q (w 0x1da420d8a1d12e2 0x27cc78c8abb1c72 0x15a42b382eb0eea 0xb7c1b88373059e) (w 0x245c4b482e1070a 0x2ae4c7899306a2 0x25c42fe86dd0cb1 0x2a1c2e585db0c26)))) (q (q (q (w 0x8f44bb83070cce 0x13bc4c787f30156 0xa7c16f83bd07ca 0x2ae1a882e1070a) (w 0x100c50e852f0f69 0x1db43f1834f1e32 0xdcc1b882e10156 0x25a448b83bd05be)) (q (w 0x2aec2b3859a8157 0x121c3c487e30806 0x20e0da8082847b 0x25c414f82b71096) (w 0x2bac130833c85bf 0x1da43ff88071de2 0x3c64201859d0a5e 0x1e4451689f305ce))) (q (q (w 0x264c16f83850f16 0x3a2c4b88487047a 0xf9434d80ab12c2 0xd4407e8969122e) (w 0x4b409389190086 0x3db4446804b1432 0x2ae277828112ae 0x10ec3cf82990729)) (q (w 0x13242a984ed1182 0x3db40558bc5098e 0x354c259426189de 0x109c21084510072) (w 0x924719818b09d6 0x1144276403984a2 0x6d40d788b90503 0x3041248f0b011e))))))))) (q (q (q (q (q (q (q (q (w 0xa441458bc885bf 0x25c470880db0fa2 0x315422d83af0166 0xe416f856509fa) (w 0x4ec0558f6d07ca 0x3c2c04784ef029a 0x3040da826112ae 0x1fc24e8efc8073)) (q (w 0x3db401c8c430aae 0x6d4130813b09de 0xf840514039911a 0x279412680371bce) (w 0x1fc061849d057e 0x3db446083e51886 0xde0da826109de 0x1fe1d985fd199d))) (q (q (w 0x28e78580b10501 0x23045e0882f0575 0x13bc7b68e5b049b 0x279406d846708d2) (w 0xa0604781b50186 0x27940d281a71495 0x13ac1d7800d0966 0x175431741a7836a)) (q (w 0x89e5e0824d044e 0x3b64408883d1de9 0x263c3c782af061a 0x3d2c75f85bf1326) (w 0x1f64309862f047a 0x9c41b3882f059e 0x39422486bf0902 0x1044b888c1044e)))) (q (q (q (w 0x1d342778f6d075e 0x25a448b842f0ed2 0x255c642888d0546 0x89c2b289d6844f) (w 0x19c425c867500be 0x28c14083dd034e 0xdc03f8971090e 0x9844ab888d0072)) (q (w 0x3db41f281b5011e 0x544785813b0156 0x15c435e403789de 0x2c3201cc68f0d26) (w 0x1fe435886f06a6 0x252a051ca4312e5 0x3e9a01bc153006e 0x50437940ab8d12))) (q (q (w 0x297c29a41a7827a 0x8f61e78f62844f 0x316a126c66b172d 0x2130c07d0eae) (w 0x3ccc39741e583ca 0x2d141b481670b82 0x9c615985dd00fa 0x1f4625832318ed)) (q (w 0x8c2140c2b3090e 0x6d458542318236 0x8fe11f80008577 0xc0215fc67905fd) (w 0x401a16fc125045e 0x55448c42e19f22 0xafc28142e7829e 0x5560aa817b00ae))))) (q (q (q (q (w 0x304215fc5c5043d 0x199456942eb97be 0xbc61bf8d770f16 0x33ac0bf80310f7d) (w 0x226044800085ef 0x229217dc1f9163d 0x1aaa0a7c007029e 0x1f92186c35f0a7e)) (q (w 0x19842cf4313842a 0x8ee11d80008647 0x6fe27781bf05c1 0xb861c28ab917f9) (w 0x73a198c4ab1491 0x36aa0e7c5810b0e 0x142c152433d8dca 0xe4459487be868b))) (q (q (w 0x29625580a486b7 0xbca146c6990519 0x1dbc10f42f38dc6 0xe060038e5086cf) (w 0x1e821c6c41d16fd 0x1c65143918b0e 0x4de01d81368797 0x7d21e6c03b1fe9)) (q (w 0x92c0a541f58bba 0xf562f1896e8297 0x16221ecc0071861 0x92c33943e38dbe) (w 0xff62f187b287d7 0x87a201c5690ef9 0x1c38c44059f1e 0x8e08b8022880f)))) (q (q (q (w 0x87a204cb351431 0x12341ba43ef87de 0x102e0ea891086eb 0x8c220fc25f11d5) (w 0xb3c4d6423186be 0xc6618c8000884b 0x2160c2c10001 0x77c00042c38586)) (q (w 0x7760ee800083bf 0x2163c2c70001 0x26c00042bd857a 0x27e04f80008137) (w 0x2050c0a10001 0x2440004095812a 0x21604280008123 0x2046c08d0001))) (q (q (w 0x81400041e383c6 0x81e1038000840b 0x2104c2090001 0x79c00041e183c2) (w 0x26604c800083cf 0x2119c2330001 0x8dc0004017802e 0x8d611a8000846f)) (q (w 0x2ba2000c2390001 0x8440f742398422 0xc86108832083df 0xc6a164c2110591) (w 0x84418e431b8422 0xa062f082808423 0x16e2168c35305a1 0x1b843df431d83ca)))))) (q (q (q (q (q (w 0x7ba214c9190cfa 0x7be2da85b904ea 0x1032215c3190d05 0xa4c11c44358142) (w 0x246418c8cfa8527 0xe5c0f744478f7e 0x24645d4835b088e 0x92c1c985d083df)) (q (w 0xd6e1cb87bf0c3a 0x34ac5ff8431191d 0x1f3c3ed87ef057e 0x337471281030226) (w 0x51469084bb05aa 0xe5e00b86848727 0x10c616181e10001 0x2c4160809101c9))) (q (q (w 0x2be16380ae81cb 0x21b4446810d1c9d 0xd640e4444786a6 0x25a44468f010393) (w 0x18ac203445190da 0x3e5c37e437786ee 0x2dd480844679f62 0xe945f9446986e6)) (q (w 0x16f41d58c0b0b7a 0x841f88af288df 0x27b437b8d3b02ce 0xcac1bf878b0f1a) (w 0x10dc3b187350306 0x165c2ce851508ba 0x38521f8c539021e 0xcac141825d008a)))) (q (q (q (w 0x2c8c1bf838502ce 0xfc43f78f770f26 0x25a40758539021e 0x19ac39e43f1922e) (w 0x7c010801b139a 0x860f88000803f 0x256a21bc5170305 0x952238c969000e)) (q (w 0x355a241c2c3057a 0x255c4b88e23090e 0x79c1d58f04892f 0x12be050840e8943) (w 0xa6c294824d0615 0x264c64386df06de 0x12de2bb81610e52 0x223448b854508a1))) (q (q (w 0x11742888f4a88a3 0x2fec29c85970b3a 0x1cc43c8872b13da 0x13ce0b08b230fde) (w 0x230422884b712e9 0xd9c4a584f312ae 0x3c040b0872b13da 0x245c4b8888d02b6)) (q (w 0x994123445192d2 0x12fc21b86a90e6a 0x1f1c0cc819d0cc6 0xdc4267897506b2) (w 0x934228830b06e6 0x26644e289691182 0x28b42f687291326 0x1cac4f683671296))))) (q (q (q (q (w 0x22340ad8f0102c2 0x17fc1d685bc848f 0xc2e0a2844684cb 0x8940fd802b078d) (w 0x1f545628bf50b9a 0x2a3c5a6807d077a 0x5440a6842883f7 0xf1e33a8bc686cf)) (q (w 0x54c1e584730da1 0xc6c34144378b16 0x1f41598c9e88a3 0x1e2458644b78bb6) (w 0x39fc21244f386a6 0x1a242fa87b70ed2 0x13f61a986a70d56 0x32f40af83710815))) (q (q (w 0x264c5c483091a6e 0x7e4167876d0ee6 0x38e26280e28613 0x1fcc4198e1f17cd) (w 0x2aa2205c76d0eee 0x3ac45f386130cd2 0x140e0fc89930fe6 0x14261e982090bad)) (q (w 0x340a20ac3b30829 0x79c5b5450b99be 0x1aec1ef450f8b62 0x18d21efc41d089a) (w 0xedc06745159a5e 0x141446381b0819f 0x4ac0f183048a2f 0x146e1598c9a83c7)))) (q (q (q (w 0x8ea285c4c50a15 0x8fa28fc23f1e06 0x10cc2b545218586 0x14d60c689568867) (w 0x157e27b846109e9 0x17d44ae83c30835 0x3afc4b343c3986e 0x32b22b8c2a91882)) (q (w 0x1874284457d810a 0x9540ee823e8a13 0x197202ac20500aa 0x18822c3c6230f92) (w 0x9243174589840e 0x336c6ad84288493 0x10a22c6c4cd13ce 0x360068011002a))) (q (q (w 0x702008c5550a9a 0x120c2da8d97038a 0x286c4d383370cde 0x229a00ac5fd0496) (w 0x4414d41c18aea 0x15dc12580df038b 0xfa43e4858c81bf 0x15dc4d4801108ea)) (q (w 0x46125811d0a8e 0x47630082c30cbd 0x242214dc1e50b79 0x10a21f4c577202e) (w 0x18fc23acdaf1b4e 0x5a453f84288a8f 0x3e6426290170c7e 0x2c247f641698f82))))))) (q (q (q (q (q (q (w 0x258a2a6c61d1842 0x15411b45558c0a 0x22404a842880ab 0x9bc13a823e8b1b) (w 0x167e5c2841a84eb 0x1b0a12dc25b1d05 0x332c27f45a1804e 0x1b5436b86711b4a)) (q (w 0x16a6749896c89ff 0x19bc1e28ed1018d 0x162c18e829b0176 0x31e33c83028177) (w 0x321a2d9c66719cd 0x339c61b45c19cf6 0x172e142800c8b8b 0x21c2e6c3290019))) (q (q (w 0x1b941e245cf8dca 0x187e3008e4a8ba3 0x13640a989d10019 0x4636f80108c43) (w 0x80a0eec1dd0a41 0x16f42db83990cee 0x4742e842038be6 0x25aa08ec6e50496)) (q (w 0x14dc4f6899916a2 0x2f0c06385068a43 0x147a063c3d102b2 0x320acc23b00c2) (w 0x14d443143d18b0a 0x37e36f80de8b0b 0x28421a83ab037d 0x6fe1938209079e)))) (q (q (q (w 0xe5221ac1e70e21 0x291c10b84cd00a6 0x14e70683cf047a 0x15347be84a50019) (w 0x1b942bb8d4f0cde 0x1acc18242179d2a 0x113c6e28304847b 0x7942db85b9141e)) (q (w 0xb6418045d18b62 0x7942c48a0f04aa 0x18e612585b10e12 0xd6a325c2d905f9) (w 0x16246a5825505ba 0x1c240f285230e22 0x71216ec5090b62 0x37120e2c5770dbe))) (q (q (w 0xedc281435b889e 0x141628085050ce2 0x1902284cba30276 0x184c3fe8dcb196e) (w 0x190630489ae8a47 0xdbc10c85230db1 0x148e15983831e42 0x3652326c74904a9)) (q (w 0x34f2329c7bf144a 0x36343df46558d16 0x197616c8b3a8caf 0x104a334c6790cad) (w 0x13541ff467382a6 0xffe2438b0704e2 0x9ec26ace991d01 0x26a423981c484f7))))) (q (q (q (q (w 0xa5c3158238838b 0xe9461283270b62 0x5743a1871e852f 0x35120aecc2f034e) (w 0x13d2193c4cb07a2 0x3ae422f86ab0866 0x2c642fb86630d12 0x26ca1e8c2b306ae)) (q (w 0x36c21e3c621078e 0xa44c344338432 0x26642908d730d56 0x15041ea445f8a6e) (w 0xa4a239c6a70d4a 0x3d1a149ceaf1d16 0x67c2e544f5859e 0x67e2bb86e50d3e))) (q (q (w 0x21c36a86950019 0x3022043c5770dca 0x3ec44a9434b8696 0xf622e5c4170dfa) (w 0x17fc00686950b02 0x1874769829300c6 0x15c62b88b7a80c7 0x1b9474a885b0019)) (q (w 0x55419c46858c3a 0x556293812f0d6a 0x1efa03cc079142d 0x32042c0850122) (w 0x3eb465480918a9e 0xecc05d433988b6 0x1a4e0f280008a9f 0x16c438482070c99)))) (q (q (q (w 0x161a326c24b1d5e 0x188c36886970906 0x1b940dc84c507d2 0x92c10b45878496) (w 0x31fc28142178b0e 0x92c3bf45879746 0x7be09681ee8c47 0x1a66262812f0899)) (q (w 0x3afa34fc1e70b79 0x2c8c3bb85cb069e 0x1ddc1a746a98f26 0x744751434f8f26) (w 0x45448582ef0732 0x27c41b46af945a 0x32a422d8bde8d63 0xe3441146b38496))) (q (q (w 0x93c30481ce871b 0x55c21446b5937a 0x1af62fe865a8d6f 0x302c4e88d6f0f3d) (w 0x1afe2628d2f09ca 0x24f2362c0230f15 0x1c449646bf8d7e 0x1afa36acf430da3)) (q (w 0x1afe294888d0a72 0x73c01c860f0c19 0x26f412789d50db6 0x217a01cc24b000e) (w 0x2df401c424f8856 0x183635f85290073 0x18d435d890f0a15 0xd761ae8d168a17)))))) (q (q (q (q (q (w 0x24e2307c5290496 0x190c1b882af004e 0x34fc1c28cbd15a2 0xd4c3c987830eee) (w 0x183c11346bf859e 0x3b4c1c6460d8c1a 0x183e54b81ce871b 0xdda36bc9470fdd)) (q (w 0x204424b46e18b16 0x33bc2cd83430fd2 0x25c424385e10b1e 0x289c697850a892f) (w 0x64a285c007098a 0xf2a373c6ed13d2 0x168c05287c9032e 0x29637182f30aee))) (q (q (w 0x65e24d84a70019 0x34c2052c0070149 0x129419e43cb83ce 0x29409186e7001a) (w 0x151401c8b5c814b 0xe605285291106 0x294125835d1265 0x2942948038814b)) (q (w 0x1a7a01cc60d0a52 0x70400640a58756 0x48e37582851ee6 0x139a0e0c24b2019) (w 0x24f42628f990a2a 0x15e40e089750a8a 0x223430689570a52 0xa7c29241c18072)))) (q (q (q (w 0x3474a8286850b 0xcf443884ab094a 0xd76125876a867b 0x24f47cc843b05cd) (w 0x7041ae89750a8a 0x183401c8957111a 0x92c35a40398a52 0xae01583a08383)) (q (w 0xd762b785750771 0x16e42f985ad1531 0x10441db80310b7a 0x35ba018c3ab192e) (w 0x65450e43a185ce 0x1fcc4088ce71a7a 0x1984344868b0bee 0x2b2457c87e30fd2))) (q (q (w 0x24b42438b071336 0x3fba0cac91712d2 0x23fa1dcc4bf097a 0x2aaa24dc39d00e6) (w 0x1cc5e944a794ca 0xd3c0b3889b027a 0x2c8c3c984871f8a 0x1aa2039cb070fde)) (q (w 0x3f143f78f770282 0x454566848d1e36 0xcac0758fa8869f 0xe147e281670506) (w 0x4341bf80490332 0x1ddc3a0888d06a2 0x2c1c3f787931646 0x255c4968971090e))))) (q (q (q (q (w 0x12601c8969122e 0x7c3e787771039 0x138c15782a7008a 0x11f41c2816102ce) (w 0x2fec2ce878b0e56 0x1c449e8aa70f9a 0x25a401c8351021a 0x7e4b8886d122e)) (q (w 0x165c2ce84bd1fc1 0x27b43f784db17f6 0x2232022c72b1646 0x255c4368049003e) (w 0x2a8c12f8ebe803f 0x1e2c39580f71742 0x8542538141027a 0xce44ba8447000a))) (q (q (w 0x245c4b480390b16 0x21b4446810d06a2 0x310c35940498496 0xfc40ce40eb9f5a) (w 0x17b43ba873f0332 0xe4024893d048e 0x21b4446810d06a2 0x126496801f12ae)) (q (w 0x1fbc2cb81eb0b39 0x1cc459189990f22 0x28fc0e541eb8e56 0x16743ba872b08ba) (w 0x2a9c2f687cd0b2e 0x25a401c803b127a 0x124446810d06a2 0x7e4ab886d003e)))) (q (q (q (w 0x2da024cebb07f9 0x3205bc35f021a 0x12820e5c9b5091e 0x92c12a42478132) (w 0xa0e1258b1084ab 0x2f3a19cc24b0901 0x92c1ca43f18496 0xff6125852c872b)) (q (w 0xf8a223c24b10d1 0x92c2ca43e38496 0x4de125813688bb 0xa72240c24b1b41) (w 0x92c7fd429d8496 0x12861258ed0891f 0x32a2253c24b19b5 0x92c43b44bd8496))) (q (q (w 0x14561258fec89c7 0x127a1e2c24b0789 0x92c249449f8496 0x14b61258a248927) (w 0x3b82109c24b0425 0x92c241456f8496 0x15612580548907 0x153205dc24b0175)) (q (w 0x92c029454d8496 0xb7612582dc80a7 0x7122cac24b0ca5 0x92c26741c58496) (w 0x92e125854e899f 0x214473286350bd1 0x58409d81c48a9f 0x153c49e87cd0e56)))))))) (q (q (q (q (q (q (w 0x21b4086801f0072 0xcba2a7c88d06a2 0x299c07b84410006 0x1c5439b87451c26) (w 0xa9c19587651696 0x6746ec8aa306fe 0x22d439f878b0332 0x153c4ba822b1056)) (q (w 0x4344b889690072 0xe446835110da 0x48a07bc97f1279 0x212a091c55306ba) (w 0x126409f865f058e 0x543578f310e56 0x1bac2fe8123127a 0xc496886d003e))) (q (q (w 0x48e2bb8216802b 0x544ba80f7003e 0xd44001886d0072 0x1f343954003911a) (w 0x7a00ac93d0f02 0x4ec05b40f78c46 0x5407b89751f32 0xe4446810d06a2)) (q (w 0x24b4001807d003e 0x14c009400390da 0x9421e8a7a802b 0xdfc0cc819d0656) (w 0xadc153878b0e7e 0x20d41188b690456 0xd444b48971116a 0x12ac08e402592ea)))) (q (q (q (w 0x454446854f004a 0x21b400f81b9127a 0x9207bc0030072 0x24f408a888d002a) (w 0x21b400f80030372 0x4ec18f40158072 0x186c07c8ba30852 0x454321876d1326)) (q (w 0x3dc43681b9127a 0x1b944f0857712ea 0x7c21689610a9e 0x3d9a001c0150006) (w 0x13146b789d10752 0x7e5cc818a802b 0x24f207bcd510005 0x167208ec0031aa2))) (q (q (w 0xe408e813f954e 0x25c44ab848706a2 0x6ca08ec88d125a 0x1b640cc8dd50302) (w 0xdbc39f81530b16 0x9458287750d1e 0x1c449e811b0bda 0xd440018039059e)) (q (w 0x39b20ccc11d111a 0xc0508a2b17be 0x17b449e4217879e 0x2c343c5805b145a) (w 0x4740cc821706a2 0x4764b8888d0006 0x2ac1db839b0645 0x8c41b081330696))))) (q (q (q (q (w 0x20cc2e089751f4a 0x28b43bb87f30f16 0x354449e85ed0eda 0xd4400189170072) (w 0x25844b8892d1e86 0x1a7a055c88d023a 0x8c477d83990be6 0x52c4ba850f127a)) (q (w 0xc01c857701be 0x223408e80ab059e 0x84422380aa81bf 0x2ae08e80df0006) (w 0xb3c00180110c8d 0x2ae08e80ab0372 0x170c2e383bb1179 0x2bbc1ce839b0cce))) (q (q (w 0x1fd43ba8a3f09c2 0xb3c3e684a90ef6 0x7841e240df8236 0xe6436e85fd0b7a) (w 0x17b43ba8a3f09c2 0x3dc49e811b0072 0x191a08ec0ab111a 0x177c06f4199859e)) (q (w 0x24f40cc811d03f2 0x24b44b4803901ee 0x2aa08ec88d06a2 0x48c055419f833e) (w 0x149414f8cd28247 0x13fc2b0836f094a 0x15dc3728287067a 0x2234091893d033e)))) (q (q (q (w 0x258408e89570156 0x1b940b483e88247 0x4744ab80ab098a 0x14220b4c00312c2) (w 0x17b43b689930aee 0x48c2ef8169127a 0x24b4446811d12ae 0xa1410e411d92c2)) (q (w 0x16bc49e82eb06de 0x2ac36e80eb0c3a 0x662075c88d023a 0x2aa075c0eb01ee) (w 0xe00180eb078e 0x2ae24a83c9095d 0x23c2075c8111469 0x247c03e885f04d2))) (q (q (w 0x138207bc85f1276 0xee4614411d949a 0x1cbc4f68b6d09b6 0x47603e811d0e56) (w 0x48e49b88fd00e5 0x19ac3a381d716cd 0x204426d846704b6 0xfcc3bb89ed0f9a)) (q (w 0x1fbc3f287e900da 0x2c1c5bc8389073a 0x84a0b4c487147a 0x107c1c241998b16) (w 0x2b241a2866119ce 0xd2c1a98a1f1336 0x1f8c3c989990fe6 0x24d458387ef0fca)))))) (q (q (q (q (q (w 0x45449b88fd000e 0xacc36b419f890e 0x24d449d8b0704e2 0x23c44af41b980fa) (w 0x4e40e7858683af 0x264c26d83430972 0x1cac39489ed0f9a 0x45403e868f02ce)) (q (w 0x1f40dc811503ae 0x2e7209cc0071c56 0x1fbc30987931452 0x2f9a0dcc59d19d2) (w 0x17ac4b2811d07ce 0x27b43f984db0cce 0x59c471872b0e52 0x1ccc03f41d780fa))) (q (q (w 0x5a608a816880ff 0x3eda10bc9db0005 0x22d408888ed0d86 0x256c4b1807306a6) (w 0x105c039421d882e 0x2b541db898c80e7 0x3f427483990f3e 0x266454785a900e6)) (q (w 0x131458387e50fce 0x1ce003821d0bb6 0x5a449f819f0245 0x1c143803900e6) (w 0xe02039c2170006 0x2c0c2c584e31166 0xc10b80730b1e 0x38042d0837e80e7)))) (q (q (q (w 0x1fbc3f287931056 0x48e1a988b50b3a 0x1a9c7b283b71afd 0x1ddc1b788330b16) (w 0x20ac3218b050fea 0xb3c1a9800710ca 0x363c0ab87f082d3 0x11343cf860f1ade)) (q (w 0x5a407e8a7f09d2 0x1dc20abc86f098a 0xd4c0ab885f1d3e 0x21942ed82870072) (w 0x85c4378003000e 0x164a039c07310d6 0x2db43f78b47019e 0x33e243872f1646))) (q (q (w 0x454243807d16f1 0x1b6c07140f781ee 0x4e4071c007050e 0x2d1c54e8592822b) (w 0x340c5d383b70aca 0x363c35b4139890e 0x13a41cc8c470aca 0x4ec0b180fd14fe)) (q (w 0x121c03e80cf0272 0x3dc0038e2b098a 0x1f40f58166819f 0x2ff207bc9731226) (w 0xedc09d83fb16de 0xe643cf898d1112 0xa1c07b80fd09d2 0x131403e80071c56))))) (q (q (q (w 0x33e08a80cf1606 0x340c44483df0019 0x3de0038287098a 0x121c03f831b1481) (w 0xe403980cf10d6 0x11647c340738006 0xdcc50f86a70702 0x1afc6bb88330b16)) (q (w 0x23e407b813b059e 0x21740038925124e 0x276c497892b06a6 0x33c4bf891e819f) (w 0x217401c89db125e 0xe02039c0730006 0xc28588b30b16 0x33e00182171b06))) (w 0x360c07bc97f1265 0x85c5ae80cf0ada 0x1ce03980030072 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,792724804889280552),(1,16644759605),(2,4612122901679660310548),(3,2040039),(5,136353737678900),(6,14631420108),(8,9335133488917090214041),(9,1139542662556950743),(10,1139542661550219414),(11,136901613223976),(14,153933305790469),(15,1071961177402335378),(16,792723703497818151),(17,15384854802590412783621),(18,623996742055499298837094440980),(21,1459212463857246245),(22,62871669742819887916654734),(24,515043809772496720318817951792),(26,66800826099900788803436679),(27,9335169478127395151945),(28,14429167669),(29,16174981321),(31,118211795525765),(34,5699636905115111187587728019046420),(35,500914421643819640010615308132436888911916),(36,58488567393068270474153901433129812012),(37,16979255381),(39,14362550358),(40,72543851117035610220593204),(41,127008694264009),(42,56221839806623085169639464),(45,14295834777),(47,117112150016204),(49,623994626103868126539005984809),(51,8338811121961370976389),(56,16644743369),(57,1080982121491922997),(60,18610672720312785016853357644136726537),(63,5111761477281838157448016935854104),(64,178283314408939000453610389508),(65,72543814219039465127682183),(66,1080944184649654312),(67,1085491219684491454),(68,84121834545192),(69,391846156487041044),(70,110510113611816),(72,1139532216055480524),(74,84121834528808),(76,110510113595432),(77,84122371432488),(79,110510650499112),(80,110511187370024),(81,11807051246229122359344),(82,129755862048808),(85,8892299031260832145448),(86,4612194978516963762205),(87,72845344517507293060857896),(91,4611924725152235044872),(93,1085485720850038824),(99,4503227310308048425094374008873012),(100,999917329072046103),(101,67103315809224227145515142),(107,136355615416359),(111,144297005627751489766992126907514024673309),(112,633901773380059437864664465460),(113,9335174029560073855176),(114,7674624745369370665000),(116,14362312790),(117,1052348176230763088830032846865),(118,968391031362994228),(120,34155733486817281222803473),(121,136903559741526),(122,563003285104361501),(123,67707667880909222787325977),(124,14899929235),(125,117661972979867),(142,382494994799704625304445704581106295316500),(143,31435871731112847163596822),(145,309519165886895825372150407208),(146,84122639949876),(148,117107988783156),(149,84122639835188),(151,117108257234996),(152,117107988668468),(153,1711436586065502237),(155,139104395796532),(159,29319845709414272862691357),(161,47834460299289),(165,8855477608954727702660),(167,1121514518138265747),(170,77682818931132251730288692),(172,8486398591398317195304),(174,6003850754158260474279089695547413),(175,1333127619021185060),(181,828760197904244788),(182,16912982191),(184,4612194975766372753428),(198,16711360608),(199,1080987619922878516),(201,1121520016971981000),(202,5030532795504429712797690642530364),(203,123709689569425),(204,9335174029560677851348),(208,421967749017640905964050751747907429482500),(211,1751936540608749572),(212,68725181423645),(220,633901768841637914395745583152),(222,47834460495901),(223,1040449724912705576),(224,1139547611030323415),(225,1585335794821365789),(226,139103322169494),(227,1531277205459083284),(228,2535581006945266102475023456608276),(229,1013428127350202518),(230,8892330547110898663476),(231,131956362371276),(235,39878949499191223899336049375060369428),(236,1315079681179164676),(237,1030000268750879033680193593366),(238,8892159400976323084328),(239,95118829854760),(240,11611185192),(241,6936804518167793008680),(242,11073388584),(243,11074052136),(244,11611185204),(246,11074052148),(247,959350843269857414),(250,13208377720165357707305),(253,69952732903821922914033695318264324121),(254,140754199715892),(256,468430991934038023),(257,102765631381665463088619572),(258,96218475716648),(259,127005338427432),(260,127004801294376),(261,37783101304552712588304409),(262,562997787881807901),(263,126455515504774),(264,136351857418281),(265,76473745650161073428029652),(266,15385147560757058314260),(268,213862125658156),(269,2150175606465101724096830399414301),(271,8322211925),(272,51509735027125421816706388805197905924),(275,138552692973661),(276,391846156487073817),(277,15790975927630359339028),(278,16912982069),(279,12013690932),(280,4612100396326914007069),(281,101715899654184),(282,6789194543930004275240),(283,828759099600830504),(284,95668719894569),(285,828753601908244520),(286,77682819030195499271618612),(287,828759099466383400),(290,1080987619922878617),(291,9298239987571034726440),(292,1080995317645164717),(293,8892299034554802798632),(294,3394583743570108399636),(295,1121512861085270040),(297,6936804515419081547828),(298,12483674284),(304,3800358064499370172436),(305,119860593524838),(306,132505447014564),(307,126034501461787381667758092),(310,7416419867933874888756),(312,34155954870281757134102548),(313,999895335282360465),(314,1067454278367510568),(316,1017911383931650100),(317,3791529595687020867757387427270124113179779090),(320,626472919680074479722222108697),(321,16845750444),(323,126458535796936),(324,154484739457046),(326,120960977658043),(327,10478448742390829391884),(329,132506654859305),(330,8523413693230765957263),(331,1040449725181534249),(332,123708950913159),(333,129755525840936),(334,9445872508950931685428),(336,1819630178432000029),(337,436899197472710678),(338,563003286044237884),(341,119688268305299409180672066),(348,29233155003409967067571155160699942528771351003140),(349,8191286718313780134033),(350,132503030849576),(351,1531277205459083332),(352,97318390079528),(353,132503030833192),(355,132503030603816),(356,1080961229026328617),(360,5699666615676275420161756730138644),(361,16710893592),(362,8389091350),(364,12550823988),(365,391851654649446422),(366,1085494517278605352),(367,828752501658509364),(368,2693494877130267500566),(371,1117010915356762244),(372,29059702844),(374,923348437818286216),(376,563009331210453014),(377,136905305628891),(378,98417364869172),(379,72542338321878785312587922),(380,101715899752500),(381,257522660963022026932721360904),(382,846777896962129972),(383,846777896961998900),(384,828760198978109492),(385,846774597487591476),(386,846777896022474804),(388,93393689006828953293725737),(389,9150269676428613558297),(390,14020088505352818434077),(392,257522661221316976362240917526),(393,13023964319322235707412),(394,563000536660877332),(395,136901614051380),(396,136901614051368),(397,101715026550825),(398,124257967702056),(400,136351858229289),(402,8855265901834593771572),(403,77378779582696838617284753),(404,17181663422),(406,15938549880221713530900),(408,1139543212849635529),(412,139100905914420),(413,67103426629303556386209934),(415,1017931177758515355),(420,1842040974185308206),(421,1711436584052023349),(422,1711436584052023325),(423,279806488991798457998504042513),(429,1135039063399112893),(430,1013432526470570197),(432,14020088508101261893661),(433,139100906020916),(434,139100905906228),(435,10268893316),(436,34154847844943360432480276),(438,109411205955716),(442,508960090515537937),(443,1080990919196131503),(445,31434358976487867199832072),(451,1013428127752880263),(453,119998505593084561550655492),(454,9150670555078358393045),(455,27381252195),(456,127008023109833),(457,2535563674878206218898587181719577),(458,116008275722372),(459,140754198888488),(463,1459208065542299652),(464,9150553449942435963012),(465,4612068857383009550348),(474,1040455772696813703),(481,28135300469020532069232304747031250388287192449030),(482,140753663353004),(483,132505581199513),(485,124258303909928),(486,1135024217777578132),(488,34714767689252523369448274614165209183604563058710),(490,4132561606655657492524),(491,959382182505422900),(492,9298285040065083850942),(494,963883583378350214),(496,1035945575462789254),(497,16980385844),(501,8855455086004157857844),(503,255044968012293737145826770982),(504,1153054010657718444),(510,959376132037197876),(511,58492684724692180905938662918667444249),(512,563003285842878534),(513,3837359664329499680776),(514,391859898771775510),(515,8855509139100526166206),(516,102767844941436704780861492),(517,765084727047614655724807225385),(521,689133216293068933),(522,968391028141760564),(523,67),(524,9445872477611964604468),(525,15053020595190753755202),(529,562984041838952484),(530,122105418761066290992218134),(532,9798992004),(533,16711360552),(536,1085462629093277736),(537,3910993498993204699140),(538,127007082979368),(539,9445859002551438598297),(540,138548733771828),(541,120960574496901),(543,154489773064237),(544,1207024624592855044),(545,139104327958624),(546,1153054009516753060),(549,1135039054674141225),(552,136899398639657),(554,1013431975707672717),(555,138554573168781),(557,139104395894989),(558,139104932839476),(559,1032479775828377674836450181164),(561,4612068857384486019092),(564,123615801299352330577321992),(565,7637744768020833730696),(566,9224335917139552092294),(567,9150648028283591532708),(568,876646),(569,7707625171273826057926338605858860),(570,8892344071655152361618),(576,139103322210515),(577,132503634845736),(578,1022420481855488052),(583,999917329071644804),(584,1022418281489924148),(585,8855396536463914467380),(587,626472622134646526739017703465),(589,3579051196402100281349),(591,8117526743274465820724),(592,1564844),(593,1013430326977044532),(595,950370032562618505),(600,9445818456959444263057),(603,4169428071556313325593),(606,139104395968732),(613,932349587208978577),(615,139104395911220),(616,981902380739747986),(618,6896752157180290783000830541111301),(620,118211393167513),(622,16912449632),(633,1855551773537116201),(634,1387177408263987241),(636,959382182840803380),(637,1139542110049198132),(638,4237311747681774469810706184014048685703135236),(639,9445768915713806368958),(641,124830815247103615857901609),(642,124829782197935579566235689),(646,841831266642862133021270769670),(647,127007888285736),(648,1531276106215890964),(650,1130534363857297580),(651,69521425950593788385951894),(652,1139534415078768841),(653,508963386902781974),(655,8486331026406911295528),(656,15385147560759206051860),(657,61150978796216418289091032581023277085),(659,990910129816936500),(661,72543482182154136499462196),(662,968384434159108228),(665,1157564207623282852),(666,15033639008),(673,132504910110884),(675,1085491219684466841),(676,1540282755446284295),(677,1022632168038130917407990292518),(678,9445863501752415559888),(682,76170812696489731849265177),(684,594278926857269683802431062151),(685,77380107928441622281961625),(686,138553499295956),(687,1540278906820091926),(689,1747458235386396716),(693,32040076422541273222185026),(695,140753663287468),(696,122113315093458882312609830),(697,1153045214363558048),(702,6493974569610130808872),(705,77380587507737847567384628),(706,15033171992),(708,1085494518957334568),(710,84122438541352),(714,72543740499635859618939012),(719,279806488733480985624857493553),(729,13208377720164351336521),(738,487305120910400206264725352912827751809070),(740,124825649627337670324174911),(741,14943123754331322499076),(742,140751314452670),(743,132506252312766),(744,623994323872359171437967605800),(755,69517404073944176476626992),(759,436900847075950640),(760,4169292956419257212948),(764,1639371844329504812),(765,1648379043718479918),(769,139103388934196),(770,463918595274252313),(771,124258303909940),(773,9150274191577006022788),(776,1135039063399170220),(780,1062973771168653364),(781,14430052487),(783,72845602970112947383468164),(784,118211191840921),(786,1139537709519003701),(790,16778911919),(791,1080995317645164718),(795,117111142899764),(796,72846303982416546102673448),(798,4612194984565083119657),(799,123709487784083),(800,139103322210509),(801,169333179719700),(804,9297843628468399939605),(805,846779546632224820),(806,1085494517882585128),(808,4612194978516494000157),(810,2535605767862373051758914044444716),(811,8855437072709455069316),(814,1017933926738911284),(820,8855437072707374694532),(822,1896082519909613618),(825,968358042457481349),(831,132506319167540),(832,1139534415078654100),(834,132506655137998),(838,1010265462141191375150966825026),(841,792724803009544232),(844,968391031631585332),(854,1139508573870653492),(856,7416275740093831118864),(860,3210102804130436554759),(861,83572884037685),(862,1139543212849496240),(863,1072093857122443874072489533465),(864,3800421132487279058966),(865,3910993494594889752580),(866,11843079940438178873349),(868,950360687451996212),(870,138546787024920),(871,959370085729984564),(872,16644743240),(873,140754468593854),(874,1117019165720191081),(880,1080990919196074159),(884,136904298405940),(888,2804229396311381688324),(892,122609976647877),(893,1751958533056086060),(894,1823994134176776196),(895,9298118361792853803060),(897,68723637919782),(898,132506252288153),(899,1860034479557951510),(900,132506654711860),(901,11843318661460032880688),(902,31435023117833409453539336),(903,6247145584145743035067464222392326),(907,3318031),(909,3481873),(912,3252501),(914,1121528813467148340),(915,1139547055904784456),(920,3514649),(923,3318043),(925,2629917),(927,3514653),(928,3547421),(930,3252517),(932,124258908332084),(933,3252519),(938,2892073),(940,954875284611965063),(941,3547433),(942,37783101241481974692257812),(943,14499618272979467206722),(944,623994323208204307396761288837),(946,1819512527466643500),(947,1842030525603495980),(948,14942340130748496445506),(955,3547445),(960,10331293683938851233812),(961,3547447),(962,4612122914324513988633),(963,14430027929),(969,3547457),(970,3252549),(973,3318085),(975,119861063303365),(977,563012082338471996),(983,563003286044172317),(987,14610298737421724516418),(988,118211795869897),(990,34155954870293305093595161),(991,131951194325124),(993,117111478583444),(995,12544348966810663755796),(997,1135039062661013700),(1000,34155954870293305093595158),(1004,34088417468438),(1007,12618036865013211799574),(1013,136905372737720),(1014,14906410421716085211177),(1016,684627416702812184),(1017,3383655),(1032,3481969),(1036,114855812059160868717305916),(1037,16911933493),(1041,136354073264332),(1045,15385147558008749203476),(1047,15973728443),(1050,562996686222655517),(1054,111225344864155832655675433),(1062,7708187255893969360900892949757981),(1064,1139534415213011092),(1065,136345952165973),(1085,138001058529332),(1096,1153060607123661005),(1103,15100739608),(1104,1153060609002791125),(1112,37480722203628425615786028),(1113,138553499295951),(1114,68727060791341),(1117,14942159953224739758086),(1123,126457260597391),(1143,500950147141244817284760284631219472728112),(1145,905324690909896839),(1149,4612068861781056102408),(1153,31435650392705809278074888),(1155,968389374981496855),(1162,140754468716734),(1164,136349240836228),(1165,138552828133500),(1213,3579091739247999860806),(1214,117112150016197),(1217,37783433282871452972195881),(1223,3383639),(1225,3383607),(1226,279244069295800328),(1228,3416445),(1229,4612194978516762697788),(1230,153934379556871),(1231,262463237744544753136515039236),(1232,131401304367238),(1233,153937466564628),(1241,14430126233),(1244,11363757328498918924313),(1249,1013411081497002120),(1250,3416349),(1251,2892061),(1253,31133234447846165530722324),(1257,32040039506532928642973762),(1261,2072825),(1262,3121461),(1265,14430150806),(1266,62870046267194771252543621),(1269,8296391996328656499407974377340932),(1270,3416405),(1271,2892117),(1273,3514721),(1274,2892097),(1276,113260906021007),(1277,1085491219684073617),(1280,123709488251030),(1281,101715093651496),(1285,1013428127148458119),(1287,1017930077441392789),(1289,227053312294950),(1294,262470492037476332793191841836),(1295,1711436585126035509),(1301,112713432350856),(1302,3416373),(1304,4612068869479248314397),(1308,118211594494087),(1311,3514709),(1312,16980582584),(1316,1139543212849635536),(1320,123314603042287727034376258),(1321,139103322153148),(1322,140752589553817),(1324,270242367599198216),(1325,85838345315539249942134796),(1326,20871364668),(1327,116556621946973),(1328,905307647808536721),(1333,270242367599198228),(1334,117112082866324),(1338,15167946861),(1340,1585335794821480533),(1343,118211795386501),(1344,140754267414718),(1348,4612194984565083177001),(1350,9187433413538822389784),(1351,3449161),(1353,3121473),(1354,563017030140674077),(1355,2040049),(1358,2892105),(1361,175930249445405),(1365,169328817643540),(1367,31435650392705809278091272),(1368,31435650401713008532832264),(1375,130870057179804107303755784),(1378,3449129),(1379,4612235510914550038588),(1380,4612235510914415722556),(1384,169328817643556),(1388,1153045214095081632),(1391,1035911484024725525),(1392,12581147889260707692582),(1393,170428463489062),(1398,8302034753246343667857),(1400,3210102802479491235860),(1403,51509734935510302828009201757075947524),(1404,4612172460519632535612),(1405,124257968619629),(1407,436900847075967036),(1408,37782510954696407897251876),(1409,76171182027723709994508341),(1410,279256165802983444),(1411,1585329197751697481),(1414,175929444237353),(1417,8855401035659521876039),(1422,34155733401252737667211269),(1424,34155733401264832295256072),(1425,3547417),(1426,1441214007326769193),(1427,136354543165644),(1431,1787965337157812228),(1432,532377689667675874589113917465),(1433,15385147554161062486037),(1438,127008760733831),(1440,563003285439946777),(1441,1639371844329504829),(1442,34155733401264832295149588),(1445,1783483730447679532),(1449,15385147558010427047996),(1450,202866405638224),(1451,34156139369260889183748144),(1453,141303955292272),(1454,138555176222816),(1456,1860038328989302809),(1457,3579051200253008257044),(1465,1139548159443697837),(1468,3579082725447514095624),(1470,16980582641),(1475,4169459615996366520337),(1477,31433842382078812268707848),(1479,1139547061341249638),(1482,4612194984565418565661),(1484,15973703870),(1487,1139543211977023664),(1488,1002816059322052934992117514246),(1491,122060220833942),(1492,16711360564),(1493,110514073043025),(1499,62870636617056572025143429),(1500,1013423728363749521),(1503,131951059410985),(1506,1139534415078768788),(1507,132506319429833),(1512,138551887462461),(1514,29059702832),(1515,1819630178902294588),(1516,188022797295635),(1517,170430141284371),(1519,136354408882380),(1522,8191210140627239051399),(1523,13208337187768711561257),(1531,122060220809239),(1533,1585329197751640141),(1534,1261048030589820950),(1535,1585335794821406800),(1537,208915598762076),(1541,136353871487108),(1546,1139534964834541732),(1547,37783101155903134801010710),(1548,1711436584051941421),(1549,208915598639163),(1550,1261054627659587589),(1555,132506655056073),(1557,207993875794555024665588318212),(1562,9298167939327208341652),(1563,309519165997544756919495245870),(1564,139104395690157),(1565,16980517084),(1569,1139547059999383758),(1572,11843278096073809510408),(1574,130857119236286),(1575,16644022333),(1577,1531276106215891012),(1578,16644825292),(1583,4169428084752130891798),(1584,1153060609002537147),(1589,15089733919008555704326),(1591,8296352310013454361379438493581316),(1593,31433842382079911780335624),(1595,279805884528897655133587054600),(1598,1585335794821480477),(1602,436896997912944662),(1608,53174799185892145231764116699022016518),(1612,13023869716791220813832),(1616,1121506268646277172),(1621,1013420430231478408),(1630,170431214927919),(1632,421967749342159459622477478531062644752388),(1634,7674638256168252850309),(1635,14698602694),(1640,119859452272786),(1650,101165338599559),(1652,34156213156237184021954608),(1654,37782510954696409709248534),(1655,4169401061504159547433),(1656,1585320401322975249),(1657,2292184663154700393794777030926374),(1660,15839584420),(1665,118211795796118),(1676,10478448742390829391892),(1677,13208377720715449483311),(1680,563003285842878486),(1682,1711543788650594349),(1683,9445818456959444656288),(1684,462804790350056340991316879557594156417028),(1686,137454457340082),(1691,170430141087763),(1695,175930249560117),(1696,11363464594521126412293),(1697,140753663410351),(1701,127008761307337),(1702,11438305440071300743187),(1703,1153058959735447774),(1704,14430150809),(1708,132506252345497),(1711,1648378493358686247),(1712,4612194984565083021341),(1714,140753462108350),(1715,140753663287486),(1723,34088887402518),(1724,68723637919766),(1725,963853888912793621),(1728,138551150084251),(1729,2040033),(1731,16712081633),(1732,123709353992340),(1733,140752589553809),(1734,122060220809351),(1735,122060220833927),(1739,139104396001444),(1747,1013428127148482695),(1748,8486466154740724072582),(1750,120960574455955),(1756,140751515803838),(1762,1135039063399170237),(1765,13577312605488242360361),(1766,15680241429891399680048),(1770,131957436235919),(1771,1139548160853287132),(1772,1441220607818833937),(1773,563017030140936221),(1774,34155991763780352061521928),(1782,1017926229218066568),(1784,118211795820692),(1786,1157556511042060466),(1788,16980517052),(1790,1153045214430617760),(1792,15385147558008749203492),(1796,122060220457095),(1801,1315075283132653581),(1804,25692699261630871540932613),(1809,139104060407996),(1811,124833028351989302738337814),(1812,14056914437307206254614),(1813,1080990367828746281),(1815,75566719199019676841803926),(1817,14161494171),(1820,119687567288493311217205314),(1822,262470492295739760873408970758),(1825,2535563670948496279326199803977774),(1827,1040453574143393927),(1831,270245116378267668),(1834,99136086636478846428848196),(1835,89464680084040121072164881),(1838,1117002668414541833),(1840,7859141725702904266899),(1841,1139534415213011140),(1842,1139534415213011077),(1849,3837386685926659637273),(1851,1585320400853246025),(1855,1787976885251268612),(1858,1116976278860898357),(1861,16175128711),(1869,1000345016090395721732169203716),(1870,140753663287471),(1872,16175128774),(1875,14020088496555383365692),(1878,7637857366808617689224),(1879,16175128742),(1881,3837386685926659661849),(1882,1139537714419056815),(1885,1585335794821341257),(1887,222108462866476),(1888,8377269058707474375088808988762134),(1891,1008889885857849365),(1897,132506655056079),(1902,136347831148597),(1905,88520953921552),(1912,13504412838869617721397),(1915,973052910991602402545413726274),(1919,62871780490838325389951121),(1920,136349643087893),(1922,76171181955672715442585733),(1925,136349710737540),(1926,1117016417277452433),(1932,1585320400316342301),(1933,1585329197751697425),(1934,9150670551779823460556),(1936,175924880678941),(1938,9445818456958840709280),(1939,8855446084306689687696),(1942,1382790498151249048521751127997607798269591556),(1946,1117024113858846924),(1947,1117003218775326857),(1953,1117019159009239113),(1956,1819630178902294557),(1959,3657466509564528247290731527540701578840817730),(1968,1059710829693804739066778370077),(1973,1261054628464893974),(1974,139104865665236),(1975,71946615422696261560994911438455848964),(1976,8486484173537817460935),(1977,1153060607929049303),(1978,34155733486834874482630678),(1979,1589821251701121029),(1981,562997785734127641),(1984,1010196854899879905402200621122),(1988,63140865380791356107833936900438474781),(1990,31133049917337438513209366),(1994,17614238560735380225243086713983975468),(1996,123709488275606),(1997,1153045214095057056),(2002,123709488152729),(2014,3579082721601572380689),(2015,563009333223620637),(2016,1819512527802212369),(2018,3579082725447514112020),(2030,4612194984564613259293),(2035,14647043593583743614985),(2036,1085494518152282312),(2048,1062973771504853198),(2049,76171182036763894597722162),(2055,1117016417478811854),(2061,1153045214564819104),(2066,32039854998555396451901444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596569 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15d41ae85510019 0x1cc2158002819f 0x4e61a8813e822b 0x54c2bc81b70a2d) (w 0x2b647cd8f70827f 0x10da0abc1b71f4a 0x22120b1c68f0db6 0x253c49a84870272)) (q (w 0x1bc286893e8273 0x57c111835305ca 0x1f142f28615161a 0x141467987890ea2) (w 0x54c3c3858b076e 0x1be0fc82b31c56 0x54c2c5850509e5 0x4e4715806f12b2))) (q (q (w 0x360c00381631aa2 0x24ec06f888a80df 0x257c71581f91aa2 0x58c4b9835312ca) (w 0x1be037800712aa 0xa1c03786e302ad 0xc03980070072 0xd4c497406f822a)) (q (w 0x1e2421b8b0d0db6 0x54c4d985050ce2 0x1c4928e2b0b16 0x1cc08a806f1256) (w 0x27c655406f8006 0x26e44ee830c80e7 0x1b641248610813f 0x1044337836f0892)))) (q (q (q (w 0x2641e587d90b7a 0x2e9c247813b007e 0x37c4003888f0b16 0xfe4ed87b9074e) (w 0x16f42b281e7091d 0x287c31d85f30b32 0x1e2c3f28833070a 0xfc321882b0eee)) (q (w 0x37c41d380fd1036 0x4ec4f1403f93b6 0x220c431810d1c9e 0x276c6c1881b007e) (w 0x4f400c8080807f 0x3dac0b387bf0282 0x162c022861b01f2 0x25b449f8649069e))) (q (q (w 0x11620b83e509de 0x287c3df85f30149 0x162c419861b01f2 0x2d0449a89370d7e) (w 0x105c4ed8007008a 0x3dc4ac4045807e 0xfc4ed8d83008a 0x14b42c580f8808b)) (q (w 0x16f400c8233081a 0x137c3cd8399073e 0x17d42fb86630eca 0x287c1a586a70be6) (w 0x1dec51f8833197a 0x190c415822b0eee 0xd4c43382cf07ca 0x186c07c87f08103))))) (q (q (q (q (w 0x3f412380a58b16 0x276c43786830102 0x114432803f10be 0xc0378039000e) (w 0x1c4c0668440807f 0x1efc10c80b70032 0x3e452d8c190276 0x1cfc0518833174e)) (q (w 0x1e2c3bb858b0c36 0x8544dc809f0456 0x222c167810d000a 0x25544b98b0306a6) (w 0x276c01f886b12ca 0xc03780391b06 0xe5201cc00308a2 0xe946f6403f899a))) (q (q (w 0x188433a84cd094e 0xe603780391366 0xe01c8a970005 0x31ac7f383bf0e19) (w 0x38e4045841b0202 0x390c0a28487190a 0xe62b485670a76 0x11625d8a311119)) (q (w 0x167c3db8fe714b1 0x1b440a2899b190a 0x3484727893d0202 0x25d41a98b4105aa) (w 0x25c44b489170c4a 0xc4a5886d028a 0x2067c6888c80df 0x21b40a28961125a)))) (q (q (q (w 0x1bc045c0031296 0xc4ba8f6d00e2 0x1b544f5868c8147 0x1fbc3fd81110202) (w 0x1afc727893d0fb6 0x258405183531682 0x25a448b814500de 0x21b4001894b12e2)) (q (w 0x28e168816080df 0x189405bc30b12e9 0xc4a5886d12c2 0x252c0a28080819b) (w 0x146449640818006 0x2dc2a984810102 0xc4a5886d019a 0xe12037c06f12ae))) (q (q (w 0x3a1410f40818e16 0xc4a5806f127a 0x2de01d893c80df 0x196432f88911e69) (w 0x5147c640cd9142 0x25d47bd886c81bf 0x2234001894b0c4a 0xec7b6408b8116)) (q (w 0x3de045806f0006 0x1bc04581a9016d 0x1be44680f712ea 0x2ac2045c1870f3d) (w 0x268205bc3bd0bbe 0x27e42e985d507a6 0x7ba07bc5b11a96 0x22c275410d824e)))))) (q (q (q (q (q (w 0x456047860a8117 0x3bc42d88a750c89 0x200c0158e5512c2 0x74471c875f0f2a) (w 0x20444f982ef1e32 0x1e444c98a2d151e 0x1e243c5878d0f1e 0x25a448b82b7070a)) (q (w 0x252c2b4856706a2 0xae49684890006 0x33c46b382e90fdd 0x1b7425e85291886) (w 0x34c0348b2e8273 0x3c6c78c81911c72 0x1e3c3c8871b13e6 0xac1c28105022e))) (q (q (w 0x245c09c8971056e 0xd44001894b12d2 0x24b4244856509a6 0x34fc08b86c28057) (w 0x1f943c9882b1c02 0x3d467882ad0fde 0x25a401589750a7e 0xae496848906a2)) (q (w 0x20c0d882c10941 0x2582034c1b5017e 0x252c0de893d0a1e 0x6d471740838006) (w 0x1041d784b281a7 0x39405881df08d6 0x128406941638582 0x6d404185bf02c6)))) (q (q (q (w 0x1a4086868f0136 0x1594015884b006e 0x24b40de893d0b1e 0x20e03780031296) (w 0xaec0d68c430115 0xfe2045c4c9036a 0x2cbc1cc81171a82 0x3c642948e3909d6)) (q (w 0x28b454789f30b3a 0x13c43c5878d0f22 0xdbc6bb837f0292 0x246407384c90116) (w 0x121c034810d0106 0x163c4b4891712e2 0xdc2b282cf06a2 0x24f4015884b00de))) (q (q (w 0xc4a5892d037a 0xb60168c38806f 0x310c2b7849d0186 0xb1c36e845b097a) (w 0x212c0da8565006e 0x252c0de893d0056 0x48a01bc06f0006 0x20e29f8069890e)) (q (w 0x2be2045c0b3015d 0x77c23c827d0be6 0x952059c0e50162 0x6b441180c10312) (w 0x34e0da82bb0362 0x66a072c49d1dfd 0x11e4053859d138e 0x6040d28cc501b6))))) (q (q (q (q (w 0x193c5db800081b7 0x9cc10783f10db2 0x208c34a83d901b6 0x2cc25080d301ca) (w 0x6d42c780090116 0xb1c4ba853f0136 0x66c39d837e8117 0x6ac053836f0302)) (q (w 0x29e05f857d0362 0x95441180b5015d 0x6b40608185030e 0x26c0da82bb0362) (w 0x1e2c516870e815f 0x35dc1bf82570292 0x39c057836f0942 0x22c78580a70852))) (q (q (w 0x14fc0418971058e 0x6d401b8975045a 0x245c2b2802b1096 0xb3c1a8806f12d2) (w 0x252c49681bd127a 0x14bc0ce402b8006 0x1d141778e130306 0x1bf45a581170046)) (q (w 0x1cdc1b98371055e 0xdfc1c28bd90a92 0x1ddc3a0898f17ae 0x1fbc3f287e30f26) (w 0x8e1a884870b36 0x310c57f836f1acd 0x116c62a84bd0a52 0x1ddc38740378dba)))) (q (q (q (w 0x1fbc0a3814904b2 0x31f467685ef1602 0x25c401b89750a7e 0x25a448b802b0046) (w 0x6f449e82cf06a2 0x8e001894b125a 0x200c0e9815f1de1 0x20f478c875f1162)) (q (w 0x264c562881113e6 0x1e3c3c880f50102 0xacc2f087890f1a 0xae1a88487161a) (w 0x127406182c50059 0x212c62181b50ade 0x1b7422d8139097a 0x260c7ca402d927a))) (q (q (w 0xdcc1ec86871592 0x1f6416a896106de 0x24b44b489170d82 0xd442c780031296) (w 0x22e4ba853f059e 0x1da473f86c50541 0x61c411842f1c72 0x6040868175022a)) (q (w 0xaec0d881ad017e 0x15941a88969122e 0xc4a585690ace 0x29e09d806f036a) (w 0x95c34581d5133d 0x128454a84230e06 0x22c0a380a706de 0x25d429f8fbd1096))))))) (q (q (q (q (q (q (w 0x15a40158971005a 0x25a448b85650ace 0x24f4167835100de 0xc4a5892d037a) (w 0x3dba016c0230422 0x1fbc0a3837303aa 0x33b457f8b010d16 0x25d429f8ddb18fa)) (q (w 0xb46778971006e 0x25a40de893d0046 0xd44001894b125a 0x14fc3d7897a8047) (w 0x2a3c56280ea805b 0xe1201bc78d0f1e 0x22e1a98d3f1f82 0x48426187df1a99))) (q (q (w 0x190c56880271cfe 0x1e2c4c9898f145a 0x1c843a5808b0f12 0x159c1a98e390ed2) (w 0x8c44640278ad2 0x1a2c54a402380e2 0x1c63b48a1d1d7e 0x22e672810d02fd)) (q (w 0xd4c1c28a9309f9 0x2be73f8b4a814f 0x17bc676868b054e 0x87a059c8b5158e) (w 0x252c011893d1dba 0x3c3425a40238006 0x154c2d58dfd1122 0x34e08b80a6816b)))) (q (q (q (w 0xadc1b78b05116a 0x25d442584591b72 0x2d478688230a52 0x15cc80d85a714aa) (w 0x25c41678969122e 0x24f42bf81b706a2 0x255c001894b037a 0x8205ac06f0046)) (q (w 0x128457182c103c2 0x212c05f81b106de 0x28b44c9878b1bb2 0x3f408686430eda) (w 0x15fc36f897502ee 0x255c21d8f0b036e 0x36b2010c06f0046 0x1bc010858d02e6))) (q (q (w 0xecc0f3876081b7 0x20aa073c1771e16 0x22d43c580a7022e 0x26c42582b71bb2) (w 0x116414c810d01ce 0x245c06d8529201e 0x6dc1a8897112d2 0x1bc4a581bd127a)) (q (w 0x223405a86df12ea 0x29e01189570006 0x847858e610b19 0x8c4ab81b70876) (w 0x254785402180de 0xa6408680e702f2 0x1b7c0538021201e 0x25c40de893d016a))))) (q (q (q (q (w 0xc4a5888d036e 0x86011895700de 0x1bc0118957048a 0x46c2a28024814f) (w 0x1c9c4ba80a7127a 0x22340db802107ca 0x86011895700de 0xaac4c7856b0715)) (q (w 0xc543b685410a62 0x157a012c21f0c86 0x190c012876d131e 0x24f2012c21f0976) (w 0x15cc78e40a7848a 0x6dc3728d591e4a 0x8c4ab802101b7 0x1d642de402180de))) (q (q (w 0x10c40f08601041e 0x24f4022821e81cf 0xc4a58021008b 0x15141184021859e) (w 0x436222861e81d7 0x376208dc2110041 0x454516884b0f16 0x5e407e81270c86)) (q (w 0x1b7c0db89c312ea 0x8c4ab8971016a 0x46e446811b00de 0x112090c3bd05f5) (w 0xb3c001894b0236 0x20cc3c98dd88237 0x45401988191096 0x25d4096817f05ee)))) (q (q (q (w 0x1b7c0db814d1e16 0x46c4b880b506a2 0x8c4ab80210422 0xf4205ac88d00de) (w 0x3dbc3ed88151066 0x1bf421282430482 0xd4c35c80250212 0x24f425d821f1c32)) (q (w 0x46c09d82b3016a 0x25a448b89710bc2 0x24b401180211296 0x255a012c2cf0006) (w 0x94037802301b6 0x2d62ef8120804b 0x252c16780250089 0x15346a740258006))) (q (q (w 0x11ca022c57b0932 0xe6420841099332 0x25d441a80a6822b 0x941f281b70e4e) (w 0xad4011895700de 0x2234425802112e2 0x24f408a80ea8043 0x274256888d048a)) (q (w 0x840dd872712ea 0x8c01283e512ae 0x1bc012870500de 0x276c010c02312ae) (w 0x1c06f894e8047 0x121c18981c2804b 0x25240278d7b129a 0x3dec4b1406f8006)))))) (q (q (q (q (q (w 0x1fc041409d90ca 0x37c433886f0a7e 0x1fe2438007013a 0x256c4b180ad0105) (w 0x82041c487000e 0x15a4015409d8856 0xacc67785e70ace 0x20c2ed8351013a)) (q (w 0xae010800700fe 0x1fe04d83190115 0x8c03784170055 0x20e215886a8057) (w 0x45c057408b9ef6 0x2aac27a837306e2 0x7e4360840b0e06 0xd7c29f808b1c56))) (q (q (w 0x257c4b289731626 0x105c00182cf0056 0x84003802300de 0x1f4401c81228057) (w 0x514243888710f2 0xef473981ff0c0a 0x220400388850bb6 0x223c44580210006)) (q (w 0x3b8c03f88388073 0x89c29d8537004e 0x213c4438879111e 0x194771817c804f) (w 0x1f4455883750276 0x221c18c8069004e 0x22142ed83bd090e 0x213c4478353000e)))) (q (q (q (w 0x15a41b983c2804f 0x20438181470292 0x7e43608cef0612 0x21e420080270566) (w 0x176c1de8487110e 0x223c1a98007110a 0x22044458039059e 0x8c01080030056)) (q (w 0x24847bd885c804f 0xacc06981708057 0x249c47c85690856 0xe629f892b116a) (w 0x2cc3f281170429 0x249c47c803918fa 0x24ac29f835f1242 0x21f401080030056))) (q (q (w 0x8e0138023125e 0x248c4a080251105 0x8c01080030b0a 0x36a435d8a6c8047) (w 0x16f42da82330cea 0x17cc34183a70636 0xb3c3c2809f1262 0xd7c0278861000e)) (q (w 0x8400189db129a 0xd4411440258046 0x246c02d886e804f 0x9c001802113b6) (w 0x2192015c0250046 0x1ac4208403980b6 0xc32034c479091a 0x166441985691f12))))) (q (q (q (q (w 0x190c3f283730eee 0x14fc1af8215000a 0x114c33a9000800b 0x29b4276841d0842) (w 0x1a400280fd079a 0x1a0c18c869b074e 0x834010824f082e 0x167bd80210106)) (q (w 0x1f0c49a81f50341 0xd340e882e30cc2 0x1fcc4cc8e010d4e 0x178c3c4878b1326) (w 0x20d407e8105022e 0x1d7431e8b0d116a 0x1c20b835f0566 0xb3c02d900280d3))) (q (q (w 0x3dec002806910d6 0x14fc34d80230006 0x1601080250056 0x30dc63786630d49) (w 0x1fbc41983730d1a 0xb5408881010fb6 0x28c35f8d791a42 0x317c4ed888f1036)) (q (w 0x22144438879028a 0x21fa012c88b000e 0xc440821f00b6 0x2ccc26b402b909e) (w 0x297c43f89ed0976 0x2c3402d8aab0f16 0xac1a9842b0612 0x1c44280031102)))) (q (q (q (w 0x94010884f110e 0xc44080230042 0x2502002c0051116 0x220c0018585004e) (w 0x65c6c54003800a 0x8e0278860800b 0xe0018d830041 0x2532002c005106d)) (q (w 0x234214402593b6 0x11fc55740278132 0x27d42cc402b8a76 0x1be021842880d3) (w 0x1c1a03fc5670549 0x2a5c01040839d82 0x30412a40038006 0x22e72384288043))) (q (q (w 0x11fc29d8ea707ed 0x2462ab8090811b 0x3e0204ec0bf0851 0x3dcc0ab409f8a76) (w 0x1b9402286848147 0x1a044be8bc4808b 0x7f418b8154814f 0x105404883a10006)) (q (w 0xc21c84c50a4e 0xce474e8090815b 0x2be36e8df91876 0x10ec24f8299014d) (w 0x31542998914814f 0xc1b281e50942 0xc142488c150856 0xc09781e51406)))))))) (q (q (q (q (q (q (q (w 0x2be00180ae8167 0x2d5c1aa83470435 0x186478540d38102 0x12840608c4d0362) (w 0x159471183650672 0x6d402d892d092e 0x10cc0af40df8006 0x1e4c3ad83831e42)) (q (w 0x37c294859d0fde 0x212c44680d30be6 0x1ec30986150c2e 0x7e405a8cf300ea) (w 0x17844b48417077a 0x24b405984870566 0xc057897100b6 0x1d24314805e81a7))) (q (q (w 0x18242508255080e 0xddc19c8e2316e6 0x1a3c2c784970aca 0x101a02fc0030b62) (w 0x315431487ef17aa 0x14a42ab80910b3a 0x121c069896100be 0x16c49689710566)) (q (w 0x13c057858f0166 0x13c18b8a40809f 0x154c053404f8006 0xc097804f0a6a) (w 0x13e0018439015a 0x954048c0030cb9 0x3b4c2c4831d0f3e 0x29e00185b10e12)))) (q (q (q (w 0x143c32684c906d9 0x2b60018e8b1d42 0x2be1048b3d0001 0xc2628a3901d9) (w 0xecc37c808a8167 0x1be46c6408b898a 0x4a40988429098a 0x5c34140d38006)) (q (w 0x25ca075c00301bf 0x21bc2628a971662 0x24bc2ef8b5d009e 0x3ac00389630166) (w 0x133c4b840ed92ea 0x29fa080c00301d6 0x5460581058262 0x3ac08086310006))) (q (q (w 0xeb41c3401581da 0x399473181291232 0x38a080c95710a2 0x21b4071cb7d0166) (w 0x3b2088c0ed009e 0x31ca08ac003099e 0x7e463b8b21120e 0x121c2f082b300fa)) (q (w 0x2c49684c512c2 0x3245c541178006 0xc1412981d107b6 0x7cc10d40c98006) (w 0x2de41a3835508c2 0xacc2f88b4506d2 0x1784243807d18ee 0x32437083388237))))) (q (q (q (q (w 0x31dc2b2811b01fa 0x121c44681170642 0x4544b882b30bc2 0x25a4076804f0b1e) (w 0x2c496807d122e 0x4040018111002a 0x38c00180ed098a 0xd8c241401581da)) (q (w 0x17f436e8df9019a 0x2a7472a40c98006 0x13a42948399160e 0xce2066c48709ce) (w 0xc0c60a88230c5a 0x33433c8675098e 0xc347800b125a 0x1cc429e8f60819b))) (q (q (w 0x38e0a289a31f8a 0x15a42b380cd01fa 0x223448b89690f7a 0x3244b8848703ca) (w 0x336001800b125a 0xce412a82d90605 0x38c62a80fd06ee 0x180c0a28c850546)) (q (w 0x3344b085b1182a 0x22340648971090e 0x24b448b89690b1e 0x252c027886d0016) (w 0xc0f28975002a 0x1e243948c908193 0x3d0c1de82010106 0x9fc75a814512c2)))) (q (q (q (w 0xce44468971164e 0x294c36f8c3b0c82 0x25a406489570aa6 0x21b4005892d122e) (w 0x25d400a894b009e 0x18145c740c98006 0x2c4968df90672 0x13479640cd8006)) (q (w 0x377438685670216 0xef405b82711642 0x1f42f08403090e 0x14a40a28f74809b) (w 0x2234026896100be 0x245c4b480cd12e2 0x13c436800b125a 0x3244ba80151296))) (q (q (w 0x189c524404d8006 0x1a44070879f0932 0x1bac6eb829d0ce2 0x1344ab85530bfa) (w 0x258202fc00312ea 0x2c3475a878d03f6 0x19041a18339164e 0x25c415985e114a6)) (q (w 0x1344ab855300be 0x24b448b84d30192 0x252c027886d0016 0x1360018975002a) (w 0x1554497405f81d6 0x13401280070076 0x17c027886f002a 0x1bfc45985588077)))))) (q (q (q (q (q (w 0x3acc27484e5076e 0xe9c24987cb0cea 0x13c4378d83125e 0x25cc2ee8015004a) (w 0x17c026800712c6 0x9401d85550006 0x1c027886f002a 0x13200ac05f009a)) (q (w 0x318200ac01513b6 0x290201dc00306c6 0xc1cb404d802e 0x8d402e817a809f) (w 0xecc13584290112 0xb7c1eb82d906d6 0x280c18286c90602 0x79400a869b025e))) (q (q (w 0x12142db405d8006 0x33e41ad85b880bf 0xc0f280150d36 0x1a8c1a4809e816f) (w 0x9fc32d85f30d4a 0x11b411c86870a2a 0xa4c30e845908ca 0x3fa47508eaf1d16)) (q (w 0x3260018709082e 0x34b2066c3b31e09 0x10a43638e33045e 0x4bc20984cb0356) (w 0xc314882f0186 0x2f7c173850081c3 0x8c2628699082a 0xac405a40e38006)))) (q (q (q (w 0x40624480ed80f6 0x1e24088c9930a95 0x2b2208ac1f906fe 0x17ec33088031dee) (w 0x105c3f985c917ce 0x45e1de84010bbe 0x1e9c790808d1439 0xdc408b87891052)) (q (w 0x10042b4811506e6 0x22341ac853f005a 0x25a420b85df077a 0x19c461a402d8c62) (w 0xa4c7f4846d084e 0xb44b08ea11d16 0x24b409780150d36 0xc02d84ef0a6a))) (q (q (w 0x23607a888c805b 0xb44b882b3090e 0x16c49680150a6a 0x376403d8c48805b) (w 0x33208dc2b30bc2 0x2ee4785816f03da 0x30c52a84770d96 0x46c4258f0d064a)) (q (w 0x1a6c2df81f907c2 0x2c9c02d892d002a 0xa6444680db12e2 0x128c0978d891046) (w 0x1c5c40340cd8006 0x3446e580bd1abe 0x7dc0f9871b1022 0x122c03d811b0f1e))))) (q (q (q (q (w 0x2f615985e11bb2 0x3c2c30c845713c9 0x3c340618a5501c2 0x25842d880bd1096) (w 0x11644468299019a 0x6dc593882312e2 0xb42518d8901b6 0x17449680e309de)) (q (w 0x5434d812f00b6 0x22a016c86d0006 0x16c405b831d0d9e 0x22e001810480bb) (w 0x3afc0d9825d051d 0x1d041bf8aa306de 0x2f61ac853f0f26 0x12841818d810365))) (q (q (w 0x17e42db82570cee 0x20cc75d86ab0be6 0x1ffc06980bd0fde 0x141c5d088c70176) (w 0x1a6c09d813d0282 0x13144968969082e 0x9945ef80a70016 0xd6429f802d03ca)) (q (w 0xc00a8971111a 0x83c0b686ce817b 0x302c28380611232 0x29c262869b0496) (w 0x540f2826517be 0xb1c34940618006 0x29e00180651cba 0x18405380bd02c9)))) (q (q (q (w 0xc016800b12e2 0xdc41b983d480c3 0x1fbc355837f1d76 0x2c8c21f89990f22) (w 0xd64030872b0e62 0x24b400a888d0a7e 0x1864ab80030016 0x17600181e500b9)) (q (w 0x223429f83590329 0x18c402e8f4312c2 0x2c4968061002a 0x3e6202ec00312ae) (w 0x174030c08b1816 0x10fc50e405d9296 0x7fc05381650056 0x25a420b8e7303e2))) (q (q (w 0x5146428d2105aa 0x1aaa015c92d077a 0x1e4c4cc82b904be 0x70c07a87ef0fca) (w 0x740b083f501fe 0x51416a841702ca 0x1aaa00ec3590a7e 0x10fc4cc87ef0092)) (q (w 0xac00e872b1646 0x2584446853f06b2 0x25a420b8971015a 0x51400a8c851a42) (w 0x2c496802d00ba 0x3d3a00ec00312ae 0x20c3d387e31d76 0x25841de87d10aca))))))) (q (q (q (q (q (q (w 0x121c4b484171e86 0x9bc05789188057 0xc7422786110d9e 0x16c467c850f016e) (w 0x7431886ef0056 0x79400a869b09a6 0x2c02e8145125a 0x760018957005a)) (q (w 0xb6a015c36f0b9d 0x24b41de8145189e 0xb4005805d002a 0x740f282650056) (w 0x313c17840498006 0x258467c85f3028a 0x54132802b0092 0x74016805d03ca))) (q (q (w 0x1714352401d8006 0x198c33384c10fe6 0x105c4d18af10e52 0xd641de814505aa) (w 0x17dc0c882668057 0x1d940ec82af06c2 0xac08588bb0e8e 0x22341ac81db1332)) (q (w 0x8041de8e7303fe 0x25a420b8f4312c2 0xb544b8800b125a 0x1740a28015003a) (w 0x3732015c003005a 0x1cbc24582b70c26 0x15c0b2884b0bae 0x8240008065010a)))) (q (q (q (w 0x1844367826f07d6 0x2dc18e85f3089e 0x1a6c01585b119f2 0x51449681e5002a) (w 0x25c402e802d0016 0xa82000c003003a 0x105c3c487291742 0x62a00ec141027a)) (q (w 0x1a5c34a887b0252 0xdbc0d9801d0a06 0x340c1db88c7022a 0x162c2ef85bf0276) (w 0x3aec2b1401d8006 0x26643f782190d56 0x26543958b23087e 0xd64190801d02ca))) (q (q (w 0x24b403e896902b6 0x223400a81f90a7e 0xc000800b005a 0x22ec3ad8e9a803b) (w 0x240c3f783c10052 0x121c5838ddd16f2 0x105c0fc85df003a 0x2c000892d00fa)) (q (w 0x223400a853f005a 0x160436c401d8006 0xe3430e82930d2a 0x59409d8d028053) (w 0x37743f783b71646 0xa44b885e1160e 0x5429f801d12c2 0x4005892d00fa))))) (q (q (q (q (w 0xc4a5888d005a 0x740308956803b 0x21ec236401d9296 0x3a84149832107fa) (w 0x2584277815b1d16 0x4016801d0c0a 0xa6001800b125a 0x22340148c1712e1)) (q (w 0x2c496801d028a 0xc01680150002 0x2e1598aa28003 0x400ecba910b9) (w 0x363a014c0b30006 0x53c34c8429039e 0x1a4586402b8006 0x123c1ac853f0aca))) (q (q (w 0x131434d8c35109e 0xac431886b090e 0x22c0038015050e 0x2a5c01480eb0166) (w 0x3e421440298002 0xae0c980cf1b1e 0x8c04580b30052 0x2a5c00040298002)) (q (w 0x162c2478c34805b 0x1314003869b050e 0x54059808b0056 0x3ac000402b8002) (w 0x16f42f98d608093 0xbe4294888100af 0x1f2c33a8a6d09ca 0x1a6c1d386830926)))) (q (q (q (w 0xc4a48001002a 0x2c741e08c2a80bb 0x9c459080f518e6 0x174490807d090e) (w 0x1774159801509a6 0x400389431292 0x7e401680f30006 0xac4a184170092)) (q (w 0xa600080070052 0x7e45e88a5d061d 0x63a015c1450c0a 0x305c442405d8006) (w 0x1864a7805d124a 0x14a402bc057109d 0x19d453684e505f2 0x1a0c249886b0f96))) (q (q (w 0x5434d805b074e 0x7202dc0030002 0xc94424401d8006 0xef408f40698006) (w 0x1a40328b208107 0x7e4097831702f6 0x1a60018101077a 0x1a44358651109d)) (q (w 0x38ac00e80830276 0x1c014801500b6 0x16e01680490002 0x1a60018ca1113d) (w 0x21600186e90001 0xbcc427811b0009 0x1a4042886b0dc6 0x7e402d858500ba)))))) (q (q (q (q (q (w 0xb40248001002a 0x121c07a8884800b 0x257c49282b3031a 0xb4002803910ca) (w 0x1240008007002a 0x3f42948fc4800b 0x1f2c33a8a6d09ca 0x1a6c1d3849308f2)) (q (w 0x11a01cc003002a 0x202c586859706ae 0x7e45b087890fc6 0x146c1b98c370566) (w 0x202023c14518be 0x16e2c8809f0692 0x2a245ab834914a1 0x11e61b804700b6))) (q (q (w 0xacc62f851b06e6 0xe4715892b124e 0x105c00a8d2105aa 0xb40a28001000e) (w 0xa402480050c0a 0x22cc1db855880d3 0x13e42728eb30852 0x1f2c4aa86750bba)) (q (w 0xe9c249805d0c6e 0x17600180150d36 0x1e2430989931c4d 0x21f41b7800b1aca) (w 0x24ac49186e30056 0x1a6c034805d1c56 0x5140008007002a 0xa40028605005a)))) (q (q (q (w 0x16a015c04903f2 0x31cc63b86a103e6 0x3dd424382e1190a 0xe4715892500fa) (w 0xa40028145082e 0x257c02482b308e2 0xb400080070056 0x140a28061002a)) (q (w 0xac4af80490052 0x540168001000e 0xc501886c8003 0x213c23c8b62800b) (w 0x13ec09286bd10be 0xaf402a82370852 0xce41b180fd007a 0xa6c24284910732))) (q (q (w 0x79400085fd1b2e 0xa3424140158006 0x2842a1823f001a 0xa600181e50156) (w 0xae21480950a3d 0xc043f280fd0a41 0x120c42582d919e2 0xac044823f058e)) (q (w 0xa41ac892d0c72 0x14dc16f855d111a 0x54366893d10da 0x7942c78001000a) (w 0x3c9a00ac0030046 0x192c12a402981b2 0x8ec20c82050672 0xb60018089047e))))) (q (q (q (q (w 0x78c11d82070671 0xb4214802b012a 0xa2016c00305be 0x564704840f1456) (w 0x14ac015823f0476 0x79416f81bf0142 0x1a2432a40298006 0x1e8c5648ce90bee)) (q (w 0xa7c446835915f2 0x105c0158089047e 0x346c2e2403992c2 0x1984344868b0fe6) (w 0x2be42ce8ac90fc6 0x25847a1888d06b2 0x121c36685d10a6e 0x449e892d12e2))) (q (q (w 0xce4101403d8006 0x8ec14f820516ae 0xb7c0158089047e 0x16743f289ed03ca) (w 0x223429c8f430006 0x1262438001127a 0x33e4507823d0059 0x24b401e80490b62)) (q (w 0x105c000802912e2 0x5400281e50b1e 0x5643680030046 0x1ec1588c9919e1) (w 0x1e243328a128053 0xb61ac8a9506fe 0x6d4016836f0a2d 0x212c446858b02a6)))) (q (q (q (w 0xf1c49685df0052 0x18c29b896103f2 0x4267893d0d9a 0x252c00180150b1e) (w 0x331c131402990da 0x25841c88297079e 0x162c26c855a807b 0x163c377803d0b7e)) (q (w 0x202c291404990da 0x54c282888d0f12 0xf434785dd0b16 0x25a400a80490d36) (w 0xa44b8894b10da 0x121c04686cc807b 0x1260018971125a 0x223429c8b550a45))) (q (q (w 0x17844a589690b16 0x24b42438001127a 0x167202ac68f0d36 0x1543c889f310a6) (w 0xf449684870092 0xa449e89710566 0x143200ac001002a 0x3f4095812500de)) (q (w 0x62466840298006 0x1640e681b305fa 0x31540a884a10906 0xac0ee823f0476) (w 0xb7c16e80a10a86 0x33c201ec00303ca 0x5ec425840913de 0xac044815119ca))))))))) (q (q (q (q (q (q (q (w 0xb7c01e892d0c72 0x12ec43681e5000a 0x449e821f0a6e 0x117a002c003002a) (w 0x31f42f787e50552 0x409201ec3590a6e 0x12ec0e384d70232 0x2132024c21f0a6e)) (q (w 0x1f3c51f87931062 0x1fc29b859d0092 0x117a024c21f06b2 0x1fbc3f287931e42) (w 0xd6401e85690092 0x25a41f2888d043e 0xf63188001127a 0x25843f289990191))) (q (q (w 0x87c29b810119e2 0x13bc000893d12d2 0x1f1415f4049925a 0x51c2b48e3d022e) (w 0x14dc04183ef0292 0x39202ac21f00fe 0x3a2c11c828b083a 0xc3848eaf1fd2)) (q (w 0x25842ef805480b3 0xd64016837300b2 0x12442581b5111a 0x1406b803d125a) (w 0x87c43684170c62 0x13bc000893d12d2 0x11f40384005802a 0xb407a88b506e6)))) (q (q (q (w 0x10d41048428805b 0x9ac13a805e807b 0x12600181e5047e 0xb2c0da82ed064d) (w 0x5640a880490942 0x8ec145803d0056 0x79416f80a1047e 0x3d0c01c403d8006)) (q (w 0xf449685d1090e 0x14dc0f28a0305be 0x1bbc4b8893d043e 0x163c00084ef1eda) (w 0x7cc03840398006 0x1e8c03f847d005a 0xacc1ac80f5116a 0x25c401c888d005b))) (q (q (w 0x21b410f8537000a 0x105c000893d12d2 0x34943f64005802a 0x26644ce85cb1836) (w 0x1f947bb87931646 0x2d0c35340158fde 0x11ba01cc9990d46 0x6c660403d8cea)) (q (w 0xdcc1b8825d027a 0x2a8c0b0816712c2 0x1dec3958c2706fe 0xe8c231894b0f16) (w 0x25d41ac81430a42 0x25a4000893d026e 0x133c4a5401b8006 0x449e821f12ea))))) (q (q (q (q (w 0x1e0403c40498006 0x59c1b9825d027a 0x1cac1bf8aa302c2 0xd6429083a30f16) (w 0x24f400d892d0092 0x24f478089710002 0x14446815b0002 0x934144401b882e)) (q (w 0x19e4280405582c2 0x181c01f867a80b3 0x19d4280403f8006 0x25d43478059007e) (w 0x24f410f894b0b16 0xeac5d5405b8002 0x4ec6058fc50132 0x128406281b280bb))) (q (q (w 0xd9419c83631c66 0x3c00480c70b2a 0x252c2c5805d00b6 0x3c040f2821f12ea) (w 0x24f4446853902b6 0x14e40e480030002 0x56c20b888d1e02 0x25a4000893d000a)) (q (w 0x195a02dc01b0c62 0x16e430383a517be 0xbf433c822f0006 0x87c4a58631090a) (w 0x1760018001127a 0x94c17f800f0cd1 0x6ca007c0030c62 0x4d407783410042)))) (q (q (q (w 0x1284605800f05ea 0x1a3c02e81e903da 0x87c4a5858b12ea 0x3e0018001127a) (w 0x4ec0d989c51a31 0x29ac25080c10f16 0xd0c1b28339161a 0xc84159858b001e)) (q (w 0x223429c80f11096 0x6c02d815b1e02 0x87c4a58975000a 0x3e0018001127a) (w 0x3c010c5390391 0x2234780841712d2 0x140ad8001127a 0x1e4c7a4400f8036))) (q (q (w 0x1b409e87ef0dfa 0x126c5bc8fc5160e 0x105c4468f010a72 0x449e800502b6) (w 0x3c496848712d2 0x2ea443540058036 0x45468682801f 0x37c002401b8006)) (q (w 0x15bc2e6405b8006 0xc5e3867f0942 0x17e54b800480bb 0x3e0018005001e) (w 0x15602a867517ed 0x2962030cb5b0cf9 0x14045df83430276 0x194049802f0606)))))) (q (q (q (q (q (w 0x181c20886770cea 0x3e421481ed0756 0x29e423c85650c36 0xe4c00a894917fe) (w 0x2594030853701d6 0x449d800712be 0x162c22e402f8006 0x24ec10f802512e6)) (q (w 0x422030c0030002 0x1cac21f837306f2 0x2ff416a899518e6 0xe2031c07d0a6e) (w 0x5740d387530ffa 0x11ec4e9851300c6 0x44c5ff8a791cee 0x7e430281d7002a))) (q (q (w 0x257c4b2805b1c56 0x14dc017892b000e 0x105c002800f00c2 0xc000805f1276) (w 0x6e00d8004801f 0x1b6c0e085290371 0x144ed86cc805f 0xeac02b40398006)) (q (w 0x1a0c00b80a503da 0x213a02bc0031752 0x8c18b8867005a 0x1a0c001853700ae) (w 0x6c01c841700b6 0x19b2016c005001e 0xb5c25f815f071e 0xdcc13d84330ece)))) (q (q (q (w 0xe0c26a8c1b0d3a 0x1d6c4f68999161a 0x1f943f385e30f26 0x121c2ce8b570fde) (w 0xc29b88b50566 0xb402d8e2b003a 0x18c400280070072 0x1f1a00dc01b001e)) (q (w 0x7607e80290b66 0x16f42f98b9510fd 0x24fc21481ed0756 0x162c36d861b01f2) (w 0x1a0c00b867d0002 0x1b6c44740298006 0xb6014867d0a72 0xe678d87551cad))) (q (q (w 0x223c303810f00a9 0x162c30d80f90852 0xa433e802d0db6 0xc341801703f2) (w 0x24c7ee8838805b 0xeac01884110c66 0x159430d80f90852 0x545ff8a7908f2)) (q (w 0x1a6c29b80390896 0x18c40fc85dd005a 0xa434180170566 0x2b7c01040178006) (w 0x11c436d8963110a 0x1c33e8029002e 0x1b4c006401782b6 0x11a006c6db0652))))) (q (q (q (q (w 0xbb4006893f1a42 0xdc403280771086 0x31cc1db836f06e6 0x51462f8e730a36) (w 0x5c00089371262 0x362ee81f90566 0x300a012c21f0049 0x5141c985e51c52)) (q (w 0x82014c53703f2 0xa44a28881021e 0x16c2ee800d004a 0x14007801b002e) (w 0x1014442400d882e 0x3449a8943028a 0x1c20b8001002e 0x3600d800f000a))) (q (q (w 0x24fc0a080f51855 0x1f41408b1d18e6 0x38ac48f848704e2 0x7e41598631000e) (w 0x1fbc1ff40178006 0x12dc03e8abf0f62 0x26742e540218566 0x1dec3958571183a)) (q (w 0x11a437d40298f16 0x34a43cb879d00d6 0x306c0898103073e 0x27b44cc851118a6) (w 0x167423e89d30052 0x22d400a8a7917f6 0x7e415985370726 0x940cc892e802b)))) (q (q (q (w 0x5c0108927002a 0x163c20b805b1c56 0x3c3188005000e 0x56000801b001a) (w 0x2494105804d12c5 0x1c000893508e2 0xacc01740178006 0x258c01280171c56)) (q (w 0x24d449284870416 0x4006801508e2 0x6c3188005000e 0x2a343f54005801e) (w 0x24cc49e80030002 0x3600280011276 0xc0a007c00305f9 0xc09240158006))) (q (q (w 0x6e001812a802f 0xb62010c003045d 0xc0f440258006 0xb600181ec8053) (w 0x1022017c0030dd1 0xc0b540318006 0x11e00184908073 0x160a026c00304d9)) (q (w 0xc1f140558006 0x16e001860680af 0x1ab202fc00304f1 0xc36640618006) (w 0x1a6001870880c7 0x1c92035c0030e91 0xc0f2406d8006 0x1c60018a0280df))))))) (q (q (q (q (q (q (w 0x14203bc00305bd 0xc05d40518006 0x1fe00185d080f3 0x952001c0030865) (w 0xa44010801700c2 0x2e7c19884750076 0xee5be89570dd6 0xec4ab86eb0145)) (q (w 0x87c0748b7d0b7e 0x360318005001a 0xee4318d8710d9 0x142218005001a) (w 0x10ac4ab400d80c6 0x1843728a8080c3 0x940078333066e 0xac044823f0906))) (q (q (w 0x16fc002807100ee 0x1bb4027400f80de 0x14007886310da 0xae0028534801f) (w 0xac403d835906f5 0x13fc425888d06de 0x177c37289fb0aee 0x16fc0368547125a)) (q (w 0x3b4425404f83f2 0x15fc52a84b108f2 0x186036892d0dca 0x182031c1f90221) (w 0xac02780230e0a 0x1401d800d001e 0x25540178970801b 0x36006886b000a)))) (q (q (q (w 0xd9c214801702f1 0x255a007c8f3009a 0x34002894f000e 0x3402289608047) (w 0x21b2011c02300da 0x340118865000e 0x4038807e8047 0x257c0038970805f)) (q (w 0x2552003c00d0046 0x360028957152e 0x21a011c1431105 0x150c69381cb0346) (w 0x39a01dc5770dca 0xb0c08684450066 0x41e280791a86 0x1b942bb803b00de))) (q (q (w 0xce037800d0b7e 0x9542ff809104c5 0x1a4769858919f2 0xcc03789610b62) (w 0x122019c00d1b0e 0x180401e403b9b0e 0x361c1e2805d0052 0xf9c031403d8dca)) (q (w 0x177c1308003023a 0x2582022c729073a 0x23ec3c0804500d2 0x95c4468f010a8a) (w 0xf4496807d078a 0xec49e89690dca 0x56c0008d870066 0x2232019c007001a))))) (q (q (q (q (w 0x24f44a5803b8286 0x1c0198d830002 0x360c4b84007801a 0x142003c007001a) (w 0x3643680710142 0x1643388675007d 0xce2bb8a0b1402 0x1e2c33289990265)) (q (w 0xf61ac837f1aee 0x11e42f98613170d 0x10442de8c4d1096 0x9c1d5805b00e6) (w 0xf41b780f91816 0x24f4037888d06b2 0x400984dd0aee 0x14c00280070c62))) (q (q (w 0x255c49680330276 0x32009c94b000a 0x4c4ab892d0076 0x24f40038631000a) (w 0x6c173400d8002 0x15dc36f81c500aa 0x6dc463833a8027 0xa1c3c3813f02a6)) (q (w 0x9e31f857707ca 0x21b40388013005e 0xf9403780070c62 0x252c0028957001a) (w 0x13742a281c88027 0x1c002841700ae 0x24f4780888d12d2 0x4c019c15b0002)))) (q (q (q (w 0x2bea009c00512ae 0x743558399008e 0x1fcc4f6899916a6 0x762a287890f16) (w 0x2b8409d803102e9 0xa7c11a81f10622 0x272018c07106fa 0xf60ba81b10036)) (q (w 0x1e0c4cc83610441 0x1f6c3e98107059a 0x272c00c801b0072 0xf409d83670fbe) (w 0x212c04d803106de 0x15fc0db801d1bb2 0xef4446854506b2 0x1dc0178f4312c2))) (q (q (w 0x1c318841700e2 0x87c25d83e500de 0x25a44ab800d0096 0x4002893d0026) (w 0x3401d886c801b 0x360098001127a 0x32009c0231281 0x5c214400d81d6)) (q (w 0x16ec33a89b2803b 0xb41d5804108ae 0x369c79b84290036 0x18c4496863f0022) (w 0x16fc0134011800e 0x38ca011c00512ae 0x19e40658015066a 0x26cc0a981b70ce6)))))) (q (q (q (q (q (w 0x52c004801b005a 0x442bb802312c2 0x144ab80070c62 0x3762004c86d1296) (w 0x5dc42580651892 0x460db82b314c2 0x67426f80a90de1 0x264c4e289ed1a6e)) (q (w 0x3efc3c4878b0bea 0xd642a284bb1bb2 0xd45764023843e 0x10c011884b095a) (w 0x3f400b81730852 0xacc10f83670022 0x18ba007c1b7001e 0x2e41648c4d1d5a))) (q (q (w 0x5413b816d0942 0x115c22a85bb0cee 0xb404b83ab0082 0x15fc0db800f0036) (w 0x16fc0fc85dd111a 0x3e49686310096 0x17cc25080290b6d 0x16c407b8fbf0362)) (q (w 0xed400e40118afe 0xd9c00884ad14c2 0x16c4468545036e 0x24b400789610b62) (w 0x24159893d043e 0x4002895710da 0x2d2007c00d000e 0xda008c07b0916)))) (q (q (q (w 0x199457b40158bc2 0x4cc1a68361073a 0x264c4cc8b5317b6 0x151459287890f16) (w 0x95200ec21f06b2 0x8e010818500be 0x2d2c1d882570c21 0xb473f85b90b6e)) (q (w 0x1c31884170032 0x10a400b8022804f 0x2fc0608c4d004e 0x212c0d681b11baa) (w 0x16fc04180110276 0x15fc2f082b30096 0xdc41b9836f036e 0x25a4007888d003a))) (q (q (w 0x1c006893d0c62 0x255c4368009082e 0x3762008c001000a 0x1d6c1964015802a) (w 0x1bf403a81190446 0xa5412a82571d7e 0xc1c0d681b1067e 0x409d8149028e)) (q (w 0xd642a283e509de 0x8e2d8836f043e 0x3540108df514a9 0x6dc20981770852) (w 0xf7411c85d9017e 0x2ee407d8295017e 0xdbc1f281ad0362 0x87c00a884b0b62))))) (q (q (q (q (w 0x6dc00e801112c2 0x25a4007888d0afe 0x24436800709de 0x449e800512ae) (w 0x372a010c417001a 0x184c23c8b53101a 0x19c5cc80dd0732 0xcfc12a818b0162)) (q (w 0x2032013c001035e 0x16ec6e5839916a6 0x10842d28dc508f2 0x1ac1a084d10a3a) (w 0x412a8283004a 0xfb447740258c62 0x1f4c406822509ee 0xe645a987530f52))) (q (q (w 0x9412b80670006 0x30c1ee85d90c26 0x13bc11c8027034a 0xacc025821f0976) (w 0x3400385e107ca 0x642d8836f0afe 0x7c1394003805a 0x23c00182510c56)) (q (w 0x841b38151029a 0x212c1b783590a8a 0x2584011821f002a 0x15fc0db801d0022) (w 0xacc00785e1111a 0x24436800712d2 0x449e800512ae 0x10a2001c417001a)))) (q (q (w 0x6c00b836717ca 0xdbc00a884b0006 0x22342bf81b7003a 0x2410f8969001e) (w 0x1420b895710da 0x449e800d000e 0xe00289570066 0xd642a287930659)) (q (w 0x3b1c10989590016 0xc00386311106 0xac2c580011266 0xc6c1800d000a) (w 0xc00282d2800f 0x400989328013 0x360c0048007000a 0x6))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h27 h28 h32 h44 h58 h59 h64 h78 h79 h108 h114 h116 h122 h123 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z956 27),Z1845,(R u114 Z2792 114)⟩,⟨⟨Z164,(R Z3951 u78 78),Z164,Z164⟩,(R u21 Z1130 21),Z2023,(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z462,Z4083,Z462,Z462⟩,(R Z1338 u122 122),(R (R Z2219 u108 108) u123 123),Z3328⟩,⟨Z618,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u127 Z2420 127),Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1013 u28 28),(R u101 Z1891 101),Z2839⟩,⟨⟨Z187,Z3993,Z187,Z187⟩,(R u32 Z1187 32),Z2049,Z3178⟩,⟨⟨Z481,Z4104,Z481,Z481⟩,(R (R Z1445 u91 91) u96 96),(R u101 Z2311 101),Z3415⟩,⟨(R u79 Z755 79),(R Z1737 u50 50),Z2477,Z3647⟩⟩,⟨⟨⟨Z87,Z3906,Z87,Z87⟩,(R u21 Z1044 21),(R u37 Z1915 37),(R Z2881 u64 64)⟩,⟨⟨(R u79 Z334 79),(R Z4012 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1220,(R u57 Z2076 57),(R Z3210 u122 122)⟩,⟨⟨(R u27 Z520 27),Z4124,(R u27 Z520 27),(R u27 Z520 27)⟩,Z1496,Z2346,Z3458⟩,⟨(R u21 (R u1 Z836 1) 21),Z1775,Z2613,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3930,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨⟨Z403,Z4036,Z403,Z403⟩,Z1288,(R (R Z2143 u44 44) u58 58),(R u127 Z3295 127)⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4151 u60 60),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1520,(R Z2380 u78 78),Z3521⟩,⟨(R u114 Z922 114),Z1815,Z2666,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,(R Z1866 u108 108),(R u114 Z2796 114)⟩,⟨⟨Z175,(R Z3956 u78 78),Z175,Z175⟩,(R u21 Z1143 21),Z2029,(R u57 Z3111 57)⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2276,Z3337⟩,⟨(R u79 Z660 79),(R u37 (R u1 Z1666 1) 37),(R u79 Z2426 79),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1017,(R u101 Z1896 101),(R u127 Z2849 127)⟩,⟨⟨Z258,Z3997,Z258,Z258⟩,(R u32 Z1193 32),Z2053,(R Z3183 u58 58)⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,(R u21 Z1456 21),Z2329,Z3432⟩,⟨(R u79 Z771 79),Z1753,(R Z2486 u108 108),Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3914,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R Z2885 u64 64)⟩,⟨⟨(R u79 Z346 79),Z4020,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1230 u96 96),(R u121 Z2100 121),(R u127 Z3245 127)⟩,⟨⟨(R u27 Z532 27),Z4129,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u32 Z1504 32),Z2354,Z3500⟩,⟨(R u85 (R u65 Z862 65) 85),Z1796,(R Z2619 u59 59),Z3710⟩⟩,⟨⟨⟨Z148,Z3935,Z148,Z148⟩,(R u85 Z1103 85),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z4040,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2167 u108 108) u122 122),Z3302⟩,⟨⟨Z592,(R Z4156 u60 60),Z592,Z592⟩,(R (R Z1549 u78 78) u96 96),Z2387,Z3528⟩,⟨(R u114 Z927 114),Z1821,(R u37 (R u21 Z2720 21) 37),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,(R (R Z1870 u108 108) u116 116),Z2803⟩,⟨⟨Z179,Z3981,Z179,Z179⟩,(R u85 Z1159 85),Z2034,(R u121 Z3137 121)⟩,⟨⟨Z473,Z4093,Z473,Z473⟩,(R (R u27 Z1367 27) u59 59),(R u37 Z2287 37),Z3352⟩,⟨Z689,(R u101 (R u65 Z1692 65) 101),Z2437,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1027,(R u37 Z1906 37),Z2859⟩,⟨⟨Z285,Z4003,Z285,Z285⟩,(R u32 Z1199 32),Z2057,Z3198⟩,⟨⟨Z505,Z4114,Z505,Z505⟩,Z1470,Z2335,Z3437⟩,⟨(R u79 Z775 79),(R u114 Z1757 114),(R u121 (R u114 Z2516 114) 121),Z3660⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3920,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1066 85),(R u101 Z1938 101),Z2894⟩,⟨⟨(R Z378 u16 16),Z4024,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u57 Z1242 57),Z2112,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u79 Z543 79),Z4135,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u32 Z1512 32),Z2366,Z3508⟩,⟨Z883,Z1800,(R (R Z2641 u116 116) u123 123),Z3716⟩⟩,⟨⟨⟨Z155,(R Z3941 u78 78),Z155,Z155⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z440 65),Z4045,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1316,Z2188,Z3317⟩,⟨⟨Z603,(R Z4162 u60 60),Z603,Z603⟩,(R u32 (R u27 Z1554 27) 32),(R u127 Z2411 127),Z3566⟩,⟨Z936,Z1831,(R u101 (R u85 Z2746 85) 101),Z3774⟩⟩⟩,⟨⟨⟨⟨Z35,Z3835,Z35,Z35⟩,Z999,(R u37 Z1882 37),(R Z2830 u63 63)⟩,⟨⟨Z183,Z3989,Z183,Z183⟩,(R u85 Z1169 85),Z2045,(R u121 Z3150 121)⟩,⟨⟨Z477,(R Z4098 u60 60),Z477,Z477⟩,Z1440,(R u37 Z2296 37),Z3390⟩,⟨(R Z694 u16 16),Z1712,(R (R Z2459 u16 16) u64 64),Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3896 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1038 u116 116),(R u37 Z1910 37),Z2872⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4008,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1205,Z2064,(R Z3205 u122 122)⟩,⟨⟨(R Z511 u78 78),Z4119,(R Z511 u78 78),(R Z511 u78 78)⟩,(R u85 Z1484 85),Z2342,Z3449⟩,⟨(R u79 Z812 79),Z1770,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3926,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1077 21),Z1958,(R Z2907 u116 116)⟩,⟨⟨Z399,Z4029,Z399,Z399⟩,(R u121 Z1268 121),(R Z2139 u44 44),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u79 Z556 79),Z4139,(R u79 Z556 79),(R u79 Z556 79)⟩,(R u32 Z1516 32),Z2376,Z3514⟩,⟨(R Z907 u50 50),Z1810,(R Z2646 u123 123),Z3722⟩⟩,⟨⟨⟨Z159,(R Z3947 u78 78),Z159,Z159⟩,(R u85 Z1111 85),Z2011,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z449 65),Z4079,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1328,(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨(R Z614 u108 108),(R u32 Z1608 32),(R u79 Z2415 79),Z3572⟩,⟨(R u27 Z945 27),(R Z1840 u44 44),(R Z2776 u50 50),Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3820,(R u1 Z5 1),(R u1 Z5 1)⟩,Z959,Z1848,Z2793⟩,⟨⟨Z172,(R Z3952 u78 78),Z172,Z172⟩,(R u21 Z1131 21),Z2025,(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z463,Z4084,Z463,Z463⟩,(R Z1339 u122 122),(R (R Z2220 u108 108) u123 123),Z3331⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u79 Z2421 79),Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1014 u28 28),(R u101 Z1892 101),(R u127 Z2840 127)⟩,⟨⟨Z188,Z3994,Z188,Z188⟩,Z1189,Z2050,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z484,Z4105,Z484,Z484⟩,Z1447,(R u101 Z2316 101),Z3417⟩,⟨(R u79 Z756 79),Z1749,(R Z2482 u108 108),Z3649⟩⟩,⟨⟨⟨Z88,Z3907,Z88,Z88⟩,(R u21 Z1046 21),Z1931,Z2882⟩,⟨⟨(R u79 Z335 79),Z4013,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1221,(R u57 Z2080 57),(R u127 Z3239 127)⟩,⟨⟨Z521,Z4126,Z521,Z521⟩,Z1500,Z2347,Z3488⟩,⟨(R u21 (R u1 Z842 1) 21),Z1782,(R Z2615 u59 59),Z3691⟩⟩,⟨⟨⟨Z139,Z3931,Z139,Z139⟩,(R u21 Z1085 21),(R u37 Z1972 37),(R u57 Z2924 57)⟩,⟨⟨Z404,Z4037,Z404,Z404⟩,Z1296,Z2148,(R u127 Z3296 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4152,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1533,(R Z2381 u78 78),Z3522⟩,⟨Z923,Z1817,(R u37 (R u21 Z2710 21) 37),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,Z981,(R Z1867 u116 116),(R u114 Z2797 114)⟩,⟨⟨Z176,(R Z3957 u78 78),Z176,Z176⟩,(R u85 Z1156 85),Z2030,(R u57 Z3112 57)⟩,⟨⟨Z470,Z4090,Z470,Z470⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u37 Z2278 37),Z3339⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 (R u1 Z1672 1) 37),(R u127 (R u79 Z2427 79) 127),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1018,(R u101 Z1898 101),(R u127 Z2850 127)⟩,⟨⟨Z264,Z3998,Z264,Z264⟩,Z1195,Z2054,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z499,Z4110,Z499,Z499⟩,(R u21 Z1461 21),Z2330,Z3433⟩,⟨(R u79 Z772 79),(R u114 Z1754 114),(R Z2487 u108 108),Z3654⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3915 u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u85 Z1061 85),(R u101 Z1935 101),Z2887⟩,⟨⟨(R Z349 u69 69),Z4021,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1232 u96 96),(R u121 Z2102 121),(R u127 Z3246 127)⟩,⟨⟨(R Z534 u15 15),(R Z4130 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,Z1507,Z2356,Z3501⟩,⟨(R u85 (R u65 Z868 65) 85),Z1797,(R Z2620 u59 59),Z3712⟩⟩,⟨⟨⟨Z149,Z3936,Z149,Z149⟩,(R u85 Z1104 85),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z417 1),Z4041,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1311 u28 28) u58 58),(R Z2168 u122 122),Z3304⟩,⟨⟨Z594,(R Z4157 u60 60),Z594,Z594⟩,(R (R Z1550 u78 78) u96 96),(R (R Z2406 u15 15) u63 63),Z3546⟩,⟨(R u114 Z928 114),Z1822,(R u101 (R u85 Z2736 85) 101),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,Z990,(R u37 Z1873 37),Z2806⟩,⟨⟨Z180,Z3982,Z180,Z180⟩,(R u85 Z1166 85),Z2042,(R u121 Z3138 121)⟩,⟨⟨Z474,Z4095,Z474,Z474⟩,Z1434,(R u37 Z2290 37),Z3372⟩,⟨Z690,(R u101 (R u65 Z1698 65) 101),(R (R Z2456 u44 44) u64 64),Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1029,(R u37 Z1907 37),Z2862⟩,⟨⟨Z286,Z4004,Z286,Z286⟩,(R u32 Z1200 32),Z2058,Z3199⟩,⟨⟨(R Z506 u78 78),Z4115,(R Z506 u78 78),(R Z506 u78 78)⟩,(R u85 Z1475 85),Z2336,Z3439⟩,⟨(R u79 Z776 79),(R u114 Z1758 114),(R u114 Z2574 114),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3921,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1068 85),(R u101 Z1939 101),Z2899⟩,⟨⟨(R Z379 u16 16),Z4025,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u57 Z1245 57),Z2117,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u79 Z545 79),Z4136,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u32 Z1513 32),Z2367,Z3509⟩,⟨Z894,Z1801,(R (R Z2642 u116 116) u123 123),Z3718⟩⟩,⟨⟨⟨Z156,(R Z3942 u78 78),Z156,Z156⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z441 65),Z4046,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1317,(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨⟨Z605,Z4163,Z605,Z605⟩,(R u32 (R u27 Z1558 27) 32),(R u79 Z2412 79),Z3568⟩,⟨(R u27 Z941 27),Z1834,Z2753,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3837,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1002,(R u37 (R Z1888 u5 5) 37),(R Z2832 u63 63)⟩,⟨⟨Z184,Z3990,Z184,Z184⟩,(R u85 Z1170 85),Z2046,Z3158⟩,⟨⟨Z478,Z4099,Z478,Z478⟩,(R (R Z1441 u91 91) u96 96),(R u101 Z2304 101),Z3395⟩,⟨(R Z695 u16 16),Z1723,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3900,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1039 u116 116),(R u37 Z1911 37),Z2875⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4009,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1214,(R u57 Z2067 57),(R Z3206 u122 122)⟩,⟨⟨Z512,Z4120,Z512,Z512⟩,(R u85 Z1487 85),Z2343,Z3452⟩,⟨Z821,Z1771,(R (R u114 Z2592 114) u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3927,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R Z2908 u116 116)⟩,⟨⟨Z400,Z4030,Z400,Z400⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u58 58),(R u127 Z3291 127)⟩,⟨⟨Z565,Z4148,Z565,Z565⟩,Z1517,(R Z2377 u78 78),Z3515⟩,⟨(R Z908 u50 50),Z1811,Z2653,Z3724⟩⟩,⟨⟨⟨Z160,(R Z3948 u78 78),Z160,Z160⟩,(R u85 Z1112 85),Z2016,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4080,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1331,Z2211,Z3323⟩,⟨(R Z615 u108 108),(R u32 (R (R Z1627 u16 16) u28 28) 32),(R u127 Z2416 127),Z3574⟩,⟨Z946,(R Z1842 u44 44),(R Z2778 u50 50),Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,Z968,Z1851,Z2794⟩,⟨⟨Z173,(R Z3954 u78 78),Z173,Z173⟩,(R u21 Z1140 21),Z2026,(R (R (R Z3103 u108 108) u116 116) u123 123)⟩,⟨⟨Z465,Z4085,Z465,Z465⟩,(R Z1340 u122 122),(R (R Z2221 u108 108) u123 123),Z3333⟩,⟨(R u79 Z656 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u127 (R u79 Z2424 79) 127),Z3589⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3869,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1015 u28 28),(R u101 Z1894 101),(R u127 Z2841 127)⟩,⟨⟨Z191,Z3995,Z191,Z191⟩,(R u32 Z1190 32),Z2051,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z488,Z4107,Z488,Z488⟩,(R u21 Z1449 21),(R u101 Z2320 101),Z3420⟩,⟨(R u79 Z761 79),(R u114 Z1750 114),(R Z2483 u108 108),Z3651⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3908,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R Z2883 u64 64)⟩,⟨⟨(R u79 Z343 79),Z4014,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1224,(R u121 Z2093 121),(R u127 Z3240 127)⟩,⟨⟨(R u27 Z522 27),Z4127,(R u27 Z522 27),(R u27 Z522 27)⟩,(R u32 Z1501 32),Z2348,Z3491⟩,⟨(R u21 (R u1 Z847 1) 21),Z1785,(R Z2616 u59 59),Z3707⟩⟩,⟨⟨⟨Z141,Z3933,Z141,Z141⟩,(R u21 Z1086 21),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,Z1305,(R (R Z2164 u108 108) u122 122),(R u127 Z3298 127)⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4154,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1544,Z2382,Z3524⟩,⟨(R u114 Z924 114),Z1818,(R u37 (R u21 Z2716 21) 37),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z983 u91 91),(R (R Z1868 u108 108) u116 116),(R u114 Z2798 114)⟩,⟨⟨Z177,(R (R Z3958 u60 60) u78 78),Z177,Z177⟩,(R u85 Z1157 85),Z2031,(R Z3129 u63 63)⟩,⟨⟨Z471,Z4091,Z471,Z471⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u37 Z2284 37),Z3341⟩,⟨Z678,(R u37 (R u1 Z1677 1) 37),(R u127 (R u79 Z2428 79) 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1020,(R u101 (R Z1904 u69 69) 101),(R u127 Z2852 127)⟩,⟨⟨(R Z268 u5 5),Z3999,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u32 Z1196 32),Z2055,Z3187⟩,⟨⟨Z500,(R Z4111 u60 60),Z500,Z500⟩,(R u21 Z1462 21),Z2332,Z3434⟩,⟨(R u79 Z773 79),(R u114 Z1755 114),Z2488,Z3656⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3916,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1062 85),(R u101 Z1936 101),Z2888⟩,⟨⟨Z365,Z4022,Z365,Z365⟩,Z1235,(R u121 Z2106 121),(R u127 Z3251 127)⟩,⟨⟨(R u79 Z539 79),Z4131,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1510,Z2358,Z3505⟩,⟨(R u85 (R u65 Z873 65) 85),Z1798,Z2636,Z3713⟩⟩,⟨⟨⟨Z150,(R Z3937 u60 60),Z150,Z150⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4043,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2169 u108 108) u122 122),Z3307⟩,⟨⟨Z597,Z4158,Z597,Z597⟩,(R (R Z1552 u78 78) u96 96),(R (R Z2408 u15 15) u63 63),Z3563⟩,⟨(R u114 Z929 114),Z1825,(R u101 (R u85 Z2742 85) 101),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u37 Z1875 37),Z2812⟩,⟨⟨Z181,Z3983,Z181,Z181⟩,(R u85 Z1167 85),Z2043,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z475,Z4096,Z475,Z475⟩,Z1435,(R u37 Z2291 37),Z3378⟩,⟨Z691,(R u101 (R u65 Z1703 65) 101),(R (R Z2457 u16 16) u44 44),Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1036,(R u37 Z1908 37),Z2863⟩,⟨⟨Z289,Z4006,Z289,Z289⟩,Z1201,Z2060,Z3200⟩,⟨⟨(R Z507 u78 78),Z4117,(R Z507 u78 78),(R Z507 u78 78)⟩,(R u85 Z1481 85),Z2340,Z3446⟩,⟨(R u79 Z808 79),Z1760,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3922,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),Z2900⟩,⟨⟨Z386,Z4027,Z386,Z386⟩,(R u57 (R u27 Z1248 27) 57),Z2135,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨Z547,Z4137,Z547,Z547⟩,(R u32 Z1514 32),Z2369,Z3510⟩,⟨Z897,Z1808,(R (R Z2644 u116 116) u123 123),Z3719⟩⟩,⟨⟨⟨Z157,(R Z3943 u78 78),Z157,Z157⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),(R Z4047 u60 60),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1322,(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨⟨Z612,(R Z4165 u60 60),Z612,Z612⟩,(R u127 (R u79 Z1595 79) 127),Z2413,Z3569⟩,⟨Z943,Z1837,Z2767,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1010 u28 28),(R u101 Z1889 101),(R u127 Z2837 127)⟩,⟨⟨Z185,Z3991,Z185,Z185⟩,(R u85 Z1171 85),Z2047,Z3167⟩,⟨⟨Z479,Z4100,Z479,Z479⟩,(R (R Z1442 u91 91) u96 96),(R u101 Z2307 101),Z3399⟩,⟨(R Z697 u16 16),Z1727,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3901,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1040 u116 116),(R u37 Z1912 37),Z2878⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4010,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1215,(R u57 Z2070 57),(R Z3207 u122 122)⟩,⟨⟨(R u27 Z515 27),(R Z4121 u60 60),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u85 Z1490 85),Z2344,Z3454⟩,⟨(R (R Z829 u78 78) u96 96),Z1773,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3928,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1079 21),(R u37 Z1960 37),(R Z2910 u116 116)⟩,⟨⟨Z401,(R Z4031 u60 60),Z401,Z401⟩,(R u121 Z1280 121),(R (R Z2141 u44 44) u58 58),(R u127 Z3292 127)⟩,⟨⟨Z567,Z4149,Z567,Z567⟩,Z1518,(R Z2378 u78 78),Z3517⟩,⟨Z920,Z1813,Z2654,Z3746⟩⟩,⟨⟨⟨Z161,(R Z3949 u78 78),Z161,Z161⟩,Z1128,Z2019,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z459,Z4081,Z459,Z459⟩,(R Z1336 u122 122),Z2214,Z3325⟩,⟨(R Z616 u108 108),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u79 Z2417 79),Z3575⟩,⟨(R u27 Z953 27),(R Z1843 u44 44),(R u114 Z2790 114),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3824,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z969,(R (R Z1865 u108 108) u116 116),Z2795⟩,⟨⟨Z174,(R Z3955 u78 78),Z174,Z174⟩,(R u21 Z1142 21),Z2028,Z3105⟩,⟨⟨Z466,Z4086,Z466,Z466⟩,(R u27 Z1358 27),(R Z2222 u123 123),Z3335⟩,⟨(R u79 Z657 79),Z1659,(R u127 Z2425 127),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3872,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u101 Z1895 101),Z2842⟩,⟨⟨Z247,Z3996,Z247,Z247⟩,(R u32 Z1191 32),Z2052,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,(R u21 Z1452 21),Z2325,Z3427⟩,⟨(R u79 Z768 79),(R u114 Z1752 114),(R Z2484 u108 108),Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3909,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R Z2884 u64 64)⟩,⟨⟨(R u79 Z344 79),Z4017,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1227,(R u121 Z2096 121),(R u127 Z3241 127)⟩,⟨⟨(R u27 Z528 27),Z4128,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u32 Z1503 32),Z2349,Z3495⟩,⟨(R u21 (R u1 Z849 1) 21),Z1788,(R Z2618 u59 59),Z3708⟩⟩,⟨⟨⟨Z146,Z3934,Z146,Z146⟩,Z1102,(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z406,Z4039,Z406,Z406⟩,(R Z1309 u28 28),(R (R Z2166 u108 108) u122 122),Z3301⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4155,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R (R Z1547 u78 78) u96 96),Z2383,Z3525⟩,⟨(R u114 Z925 114),Z1819,(R u37 (R u21 Z2719 21) 37),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z988 u91 91),(R (R Z1869 u108 108) u116 116),Z2799⟩,⟨⟨Z178,(R Z3959 u78 78),Z178,Z178⟩,(R u85 Z1158 85),Z2033,(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z472,Z4092,Z472,Z472⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u37 Z2285 37),Z3351⟩,⟨Z688,(R u37 (R u1 Z1678 1) 37),Z2435,Z3617⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3876,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1023,Z1905,Z2855⟩,⟨⟨(R Z270 u5 5),Z4000,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1197 32),Z2056,Z3194⟩,⟨⟨Z501,Z4112,Z501,Z501⟩,(R u21 Z1467 21),Z2333,Z3436⟩,⟨(R u79 Z774 79),Z1756,(R Z2511 u50 50),Z3658⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3918 u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1064 85),(R u101 Z1937 101),Z2893⟩,⟨⟨Z372,Z4023,Z372,Z372⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2109 121),(R u127 Z3252 127)⟩,⟨⟨Z542,Z4134,Z542,Z542⟩,(R u32 Z1511 32),Z2361,Z3506⟩,⟨(R u85 (R u65 Z875 65) 85),Z1799,Z2639,Z3715⟩⟩,⟨⟨⟨Z151,Z3938,Z151,Z151⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z437 65),Z4044,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1314 u28 28) u58 58),Z2170,(R Z3316 u96 96)⟩,⟨⟨Z599,Z4159,Z599,Z599⟩,Z1553,Z2409,Z3564⟩,⟨Z930,Z1830,(R u101 (R u85 Z2745 85) 101),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3833,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,(R u37 Z1878 37),Z2813⟩,⟨⟨Z182,Z3984,Z182,Z182⟩,(R u85 Z1168 85),Z2044,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z476,(R Z4097 u60 60),Z476,Z476⟩,Z1436,(R u37 Z2294 37),Z3388⟩,⟨(R Z692 u16 16),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1037 u116 116),(R u37 Z1909 37),Z2871⟩,⟨⟨Z292,Z4007,Z292,Z292⟩,(R u32 Z1202 32),Z2061,Z3204⟩,⟨⟨(R Z508 u78 78),Z4118,(R Z508 u78 78),(R Z508 u78 78)⟩,(R u85 Z1482 85),Z2341,Z3447⟩,⟨(R u79 Z810 79),Z1765,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3923,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1076,(R u101 Z1941 101),(R Z2906 u116 116)⟩,⟨⟨Z396,Z4028,Z396,Z396⟩,(R u57 (R u27 Z1251 27) 57),(R (R Z2138 u44 44) u58 58),(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u79 Z551 79),(R Z4138 u60 60),(R u79 Z551 79),(R u79 Z551 79)⟩,(R u32 Z1515 32),Z2372,Z3512⟩,⟨(R Z906 u50 50),Z1809,(R (R Z2645 u116 116) u123 123),Z3721⟩⟩,⟨⟨⟨Z158,(R Z3944 u78 78),Z158,Z158⟩,(R u85 Z1110 85),Z2009,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z446 65),Z4048,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1325,(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨(R Z613 u108 108),(R u127 (R u79 Z1599 79) 127),(R u127 Z2414 127),Z3570⟩,⟨(R u27 Z944 27),(R Z1839 u44 44),Z2768,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1011 u28 28),(R u101 Z1890 101),Z2838⟩,⟨⟨Z186,Z3992,Z186,Z186⟩,Z1182,Z2048,Z3168⟩,⟨⟨Z480,Z4103,Z480,Z480⟩,(R (R Z1443 u91 91) u96 96),(R u101 Z2310 101),Z3412⟩,⟨(R u79 Z751 79),(R Z1735 u50 50),Z2475,Z3645⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3904,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1041 u116 116),(R u37 Z1913 37),(R Z2880 u64 64)⟩,⟨⟨(R u79 Z331 79),(R Z4011 u60 60),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,(R u57 Z2074 57),(R Z3209 u122 122)⟩,⟨⟨Z516,Z4122,Z516,Z516⟩,(R u85 Z1493 85),Z2345,Z3456⟩,⟨Z830,Z1774,Z2594,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3929,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1080 21),(R u37 Z1961 37),(R Z2911 u116 116)⟩,⟨⟨Z402,Z4032,Z402,Z402⟩,(R Z1282 u91 91),(R Z2142 u58 58),(R u127 Z3293 127)⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4150,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1519,(R Z2379 u78 78),Z3519⟩,⟨Z921,Z1814,Z2657,Z3752⟩⟩,⟨⟨⟨Z162,(R Z3950 u78 78),Z162,Z162⟩,Z1129,Z2022,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,(R Z1337 u122 122),(R (R Z2217 u108 108) u123 123),Z3327⟩,⟨(R Z617 u108 108),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u127 (R u79 Z2418 79) 127),Z3577⟩,⟨(R u27 Z954 27),(R Z1844 u44 44),(R u114 Z2791 114),Z3816⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
