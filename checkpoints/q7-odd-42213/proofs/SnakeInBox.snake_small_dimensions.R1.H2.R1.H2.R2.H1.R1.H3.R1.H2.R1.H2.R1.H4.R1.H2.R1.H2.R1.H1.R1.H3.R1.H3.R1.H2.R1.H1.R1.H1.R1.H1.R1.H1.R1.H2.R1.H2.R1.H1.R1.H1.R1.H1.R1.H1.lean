import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136350717116456) (lf 57349) (lf 57349)) (lf 16040468655) (lf 114912455614601) (lf 1941613)) (node (lf 13892722831) (lf 103915996995733) (lf 62127843385361) (lf 1007667)) (node (lf 2214764557) (lf 68723839311931) (lf 122610110882003) (lf 3219847)) (node (lf 1035923583082487942) (lf 106115557171377) (lf 123710025162959) (lf 3293521))) (node (node (node (lf 9463472261) (lf 126456051843126) (lf 9463472261) (lf 9463472261)) (lf 35737416605713) (lf 14631420108) (lf 139104127393965)) (node (lf 7674638256168252833928) (lf 34088551858198) (lf 132506252353737) (lf 16711876792)) (node (lf 999903581619536014) (lf 139100906021045) (lf 136904298930389) (lf 3277083)) (node (lf 92919941079177) (lf 117111747322053) (lf 53332622835744) (lf 3244397))) (node (node (node (lf 10134560903) (lf 131954818023496) (lf 10134560903) (lf 10134560903)) (lf 97318390276241) (lf 15906480269) (lf 140203907735759)) (node (lf 3556941843) (lf 136901614297269) (lf 14430150867) (lf 2072701)) (node (lf 1315079681447600132) (lf 69823216672815) (lf 14832853147) (lf 3260715)) (node (lf 3288703013) (lf 56630687948871) (lf 1892579) (lf 100065222246416))) (node (node (node (lf 9740205138888510980100) (lf 139652339056726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11289668611578937106450) (lf 14966972615) (lf 508967238281003088)) (node (lf 12282159251) (lf 8254890043) (lf 121510599237781) (lf 69827243532351)) (node (lf 56627600613383) (lf 12819292335) (lf 1135028616763703500) (lf 3227973)) (node (lf 12684992653) (lf 1035941177416278150) (lf 131407143297191) (lf 1753174)))) (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 7969930299079227113608) (lf 68726792233005)) (node (lf 13892968591) (lf 103915996881045) (lf 123709085573321) (lf 67076786634802)) (node (lf 10805797015) (lf 35738221977645) (lf 999917878962176198) (lf 3293443)) (node (lf 26940786663461) (lf 869299194305118384) (lf 15101321423) (lf 3211615))) (node (node (node (lf 11074117765) (lf 109964048269376) (lf 11074117765) (lf 11074117765)) (lf 62125695639569) (lf 7315497029) (lf 62129856897103)) (node (lf 5570207763) (lf 101717107957927) (lf 8855446076609906966728) (lf 8389615675)) (node (lf 6509830161) (lf 139100905971885) (lf 1117012018962530504) (lf 3195173)) (node (lf 792726454291169416) (lf 13490495621) (lf 123710025212121) (lf 3244399))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 132503030833297) (lf 6376005711) (lf 140203773452463)) (node (lf 5704425477) (lf 106115288703145) (lf 14430134419) (lf 68727664902204)) (node (lf 12148088997) (lf 106115691405495) (lf 16846119067) (lf 3211569)) (node (lf 4094009381) (lf 12027736550504854511622) (lf 15168209060) (lf 117657408552976))) (node (node (node (lf 110512261111943) (lf 139653010145376) (lf 110512261111943) (lf 110512261111943)) (lf 12550856883) (lf 16040714383) (lf 508967238012370992)) (node (lf 14429642887) (lf 4501284810151336230938) (lf 990910679573217428) (lf 69827176415294)) (node (lf 10847144907794660253702) (lf 9371810785588751548590) (lf 69825498701915) (lf 3211591)) (node (lf 3288719399) (lf 44535120453701) (lf 130857387475110) (lf 2031736)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 35737416622121) (lf 972891882211803272) (lf 16175177933)) (node (lf 1771031555610981269512) (lf 846776247694688404) (lf 123709085573265) (lf 1859795)) (node (lf 14966595727) (lf 68723839311917) (lf 999917328870719638) (lf 3211529)) (node (lf 26940786647049) (lf 869298094524989600) (lf 17114587355) (lf 3318163))) (node (node (node (lf 13221798021) (lf 126456722931776) (lf 13221798021) (lf 13221798021)) (lf 91882494649641645491191824) (lf 14832771277) (lf 69826438291535)) (node (lf 12013707411) (lf 100617327796375) (lf 8855446076609772716176) (lf 13946306041455445753914)) (node (lf 12953329809) (lf 1135012671898681516) (lf 6376087635) (lf 3326245)) (node (lf 385069) (lf 954875284611965060) (lf 1013431976714764496) (lf 3252619))) (node (node (node (lf 13356032135) (lf 136353669906516) (lf 13356032135) (lf 13356032135)) (lf 8855301943827497320616) (lf 5302181903) (lf 1080995317645164718)) (node (lf 117110136283269) (lf 864792845495992488) (lf 5704925252) (lf 139104127525053)) (node (lf 12148056197) (lf 12953575607) (lf 139103053766869) (lf 3211583)) (node (lf 3984766962290204639244) (lf 127008023060679) (lf 61029942616135) (lf 138548129792016))) (node (node (node (lf 756683911430455428) (lf 139653412798566) (lf 756683911430455428) (lf 756683911430455428)) (lf 33538661720085) (lf 62127843434569) (lf 132507124990160)) (node (lf 1269787) (lf 12819325083) (lf 1761367) (lf 140204511707358)) (node (lf 127005338443943) (lf 35738356162593) (lf 69825364451415) (lf 3342663)) (node (lf 3154436111) (lf 468418346611163204) (lf 62129454243881) (lf 100066832859176)))) (node (node (node (node (lf 2483134469) (lf 109963377180726) (lf 2483134469) (lf 2483134469)) (lf 62125695688721) (lf 181425459019852) (lf 132507057627309)) (node (lf 7674566190327676371080) (lf 34638307680279) (lf 114912724066449) (lf 2039929)) (node (lf 855771900466610318) (lf 8389107765) (lf 123709622509769) (lf 3227927)) (node (lf 468396903785332744) (lf 46734143692805) (lf 17114587343) (lf 3228003))) (node (node (node (lf 4764803079) (lf 116561655005256) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 15906480325) (lf 13503584176538181550126)) (node (lf 12013756563) (lf 855785096552431766) (lf 5704933395) (lf 17114816731)) (node (lf 1351717) (lf 35738356211759) (lf 549490837693284378) (lf 3326247)) (node (lf 1532077) (lf 43435608825863) (lf 1013431976446263456) (lf 3309947))) (node (node (node (lf 40134925950983) (lf 126458199326806) (lf 40134925950983) (lf 40134925950983)) (lf 3959857203) (lf 14027448519) (lf 62129856946257)) (node (lf 47832446984211) (lf 1116998273120764072) (lf 121510599237843) (lf 1139548160517701820)) (node (lf 25841275035655) (lf 17114341567) (lf 139103053717709) (lf 3326271)) (node (lf 15906250925) (lf 118211393151111) (lf 495453140528414758) (lf 1490998))) (node (node (node (lf 112161729912964) (lf 138555109113976) (lf 112161729912964) (lf 112161729912964)) (lf 32988905898004) (lf 44535388905489) (lf 132507124760752)) (node (lf 119859250946194) (lf 9224227824150620029082) (lf 51682885648454) (lf 1148555359906676926)) (node (lf 127005875364007) (lf 35738289045536) (lf 12913288357382577635406) (lf 3293515)) (node (lf 4058562945784431820814) (lf 468418346611146760) (lf 66528037642313) (lf 117659019165736))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 12819226791) (lf 119310502125705) (lf 68727060930637)) (node (lf 113811198713999) (lf 103916265447589) (lf 62128917192721) (lf 811091)) (node (lf 4093911061) (lf 4094124085) (lf 119311441748167) (lf 3227907)) (node (lf 1035927981128999046) (lf 106115557171361) (lf 140202833862871) (lf 3227987))) (node (node (node (lf 10000343173) (lf 131953610063926) (lf 10000343173) (lf 10000343173)) (lf 62126769446957) (lf 1679437) (lf 1135039063399170220)) (node (lf 1204243) (lf 30239925518358) (lf 123709085524113) (lf 2056315)) (node (lf 999903581216882830) (lf 106115557138605) (lf 136903762026697) (lf 3211553)) (node (lf 101716168319113) (lf 13758963909) (lf 6510329888) (lf 3309933))) (node (node (node (lf 11208302727) (lf 136352864600136) (lf 11208302727) (lf 11208302727)) (lf 132503030833321) (lf 8707854109071898083468) (lf 140203907735727)) (node (lf 5704425491) (lf 106115288719529) (lf 14698586323) (lf 8389607532)) (node (lf 99517413531813) (lf 11732417495893935570990) (lf 14967070931) (lf 3309867)) (node (lf 4094042157) (lf 56630687883271) (lf 15906414757) (lf 105562780467216))) (node (node (node (lf 9740205152082650513412) (lf 126458870415456) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12282405043) (lf 16040714439) (lf 508967238281003056)) (node (lf 14429642899) (lf 4228341787) (lf 119311307415701) (lf 69826438225983)) (node (lf 56628540203047) (lf 140200551833775) (lf 1135030266232471756) (lf 3293509)) (node (lf 15906349229) (lf 1035945575462789254) (lf 130857387704518) (lf 1835104)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 16040452239) (lf 936859236700815496) (lf 1639371844329504812)) (node (lf 927837190414786694) (lf 846777897163571364) (lf 132505178595529) (lf 2056419)) (node (lf 12819112091) (lf 4362575925) (lf 999917878962176150) (lf 3326211)) (node (lf 22542605918217) (lf 869299194305118368) (lf 17114603743) (lf 3244383))) (node (node (node (lf 13221601413) (lf 116561118134336) (lf 13221601413) (lf 13221601413)) (lf 62126769446929) (lf 5167947789) (lf 62129856897071)) (node (lf 3422740499) (lf 101717107957911) (lf 8265082710607389065360) (lf 8523833435)) (node (lf 6510092321) (lf 864795044787683500) (lf 1117015867454570696) (lf 3227941)) (node (lf 828755251310133384) (lf 14295867589) (lf 123710025179345) (lf 3285391))) (node (node (node (lf 13355835527) (lf 123159530176596) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 7449747535) (lf 131407143362735)) (node (lf 5704687637) (lf 136902151184565) (lf 14698569875) (lf 8389492796)) (node (lf 11342749829) (lf 12953575611) (lf 9224371956933029675162) (lf 3244337)) (node (lf 3020201997) (lf 118211393167559) (lf 129757540286628) (lf 126453501706256))) (node (node (node (lf 110510650499205) (lf 131956831289446) (lf 110510650499205) (lf 110510650499205)) (lf 12282388627) (lf 8781650092566125265038) (lf 508966138500743216)) (node (lf 14429905047) (lf 12819341499) (lf 972894631594852500) (lf 69826371108926)) (node (lf 10847144912193109417990) (lf 1581121) (lf 53332690001999) (lf 3227975)) (node (lf 4228259887) (lf 40136939708425) (lf 1071983720075411622) (lf 2064508)))) (node (node (node (node (lf 1409359877) (lf 138550545711156) (lf 1409359877) (lf 1409359877)) (lf 26941189333009) (lf 647245) (lf 16175177901)) (node (lf 2951695233922430500872) (lf 846777897163456660) (lf 132505178595473) (lf 1859763)) (node (lf 12819062935) (lf 8389140541) (lf 123709622509781) (lf 3211535)) (node (lf 57727112224777) (lf 1613893) (lf 140202699579599) (lf 3342687))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 106114751783081) (lf 15906513101) (lf 69826438291503)) (node (lf 14161191059) (lf 855785096552530086) (lf 1728595) (lf 17114833147)) (node (lf 15100813457) (lf 1564735) (lf 8255168603) (lf 3211559)) (node (lf 483373) (lf 1630279) (lf 8302034753247350751392) (lf 3187075))) (node (node (node (lf 1122313) (lf 138552693194836) (lf 1122313) (lf 1122313)) (lf 8855234388183685070992) (lf 7449862223) (lf 1144046262788145326)) (node (lf 98966046916740) (lf 1116998273120780468) (lf 5704925204) (lf 139105000063196)) (node (lf 810742502202318980) (lf 140200686117047) (lf 123709890928845) (lf 3244351)) (node (lf 11879686309) (lf 118210990497927) (lf 61029808365607) (lf 139647641436176))) (node (node (node (lf 900812293645844612) (lf 136355548954736) (lf 900812293645844612) (lf 900812293645844612)) (lf 32988906012708) (lf 62128917192783) (lf 132507124990128)) (node (lf 1270064576834265106) (lf 16845889723) (lf 52232641470487) (lf 140204511707326)) (node (lf 100616656707719) (lf 35738221944865) (lf 69825364418639) (lf 3162443)) (node (lf 7449468967) (lf 360328107062231048) (lf 66527500755017) (lf 105564391079976)))) (node (node (node (node (lf 2483200005) (lf 116560447045686) (lf 2483200005) (lf 2483200005)) (lf 35737416605737) (lf 1695949) (lf 16980484301)) (node (lf 7674638247921714299016) (lf 30239992635415) (lf 132506252353741) (lf 2040024)) (node (lf 999887088542466190) (lf 8389107757) (lf 136904298930391) (lf 3277079)) (node (lf 468400752277372936) (lf 46734412128261) (lf 1843297) (lf 3309923))) (node (node (node (lf 2617434119) (lf 117661166649416) (lf 2617434119) (lf 2617434119)) (lf 132504104607919) (lf 13758931085) (lf 140203907735783)) (node (lf 14161240211) (lf 855784546461073558) (lf 6107619411) (lf 17114816699)) (node (lf 29140078370853) (lf 69823350956087) (lf 14967087323) (lf 3162411)) (node (lf 1532079) (lf 56630687899719) (lf 1013430876934635680) (lf 3342715))) (node (node (node (lf 40134925950981) (lf 131955757547606) (lf 40134925950981) (lf 40134925950981)) (lf 3557187603) (lf 14966989007) (lf 62129856946225)) (node (lf 47832446984199) (lf 1531963) (lf 119311307530437) (lf 139104060407996)) (node (lf 56628003282983) (lf 12819325111) (lf 1008927827197329612) (lf 3350935)) (node (lf 12684992677) (lf 127007486173319) (lf 468430992672604198) (lf 1572928))) (node (node (node (lf 1216014783430647814) (lf 139654620758136) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 103916265447603) (lf 62128917192781) (lf 132506990543024)) (node (lf 2214813717) (lf 1548349) (lf 51682885648406) (lf 3162371)) (node (lf 127005338427527) (lf 35738154827808) (lf 123710025195735) (lf 3342667)) (node (lf 11879702695) (lf 114912455614661) (lf 66528037642281) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 139649252048936) (lf 155655) (lf 155655)) (lf 11745419407) (lf 119311039013061) (lf 68727060930605)) (node (lf 11745222791) (lf 103916265447573) (lf 101553901283135817486237712) (lf 811059)) (node (lf 4093812749) (lf 68723570860085) (lf 122610110881991) (lf 3252619)) (node (lf 1035927981531652230) (lf 106115557105825) (lf 15101321431) (lf 3277139))) (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 35737416572945) (lf 5436448837) (lf 1957999)) (node (lf 1543675923) (lf 34088551759894) (lf 132505178546321) (lf 8523849851)) (node (lf 1318945) (lf 139101174472885) (lf 136904298930377) (lf 3244321)) (node (lf 6789194545579406164104) (lf 14295834821) (lf 53332622835744) (lf 3342701))) (node (node (node (lf 13355786375) (lf 138551887888456) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 1695823) (lf 132507191861423)) (node (lf 46732801122323) (lf 136902151184567) (lf 14295916691) (lf 68727664902204)) (node (lf 11611218085) (lf 11732696719620923932718) (lf 16846151899) (lf 3326251)) (node (lf 3288702989) (lf 12027664488512367419398) (lf 15839543492) (lf 109960827043856))) (node (node (node (lf 92918464454791) (lf 131956428636256) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 13893165199) (lf 4169459615997977296944)) (node (lf 118209782145171) (lf 8254906427) (lf 121510330671253) (lf 69827176546398)) (node (lf 56628540137479) (lf 17114325175) (lf 1826911) (lf 3342661)) (node (lf 8707709976289488437388) (lf 1035945575865442438) (lf 130857387704486) (lf 1884262)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 972888033719779464) (lf 1639378441399271468)) (node (lf 1187857) (lf 846777897163571348) (lf 114912858284177) (lf 2056403)) (node (lf 12819112087) (lf 68723839311925) (lf 972895731106496662) (lf 3350935)) (node (lf 26940786663433) (lf 869299194305052832) (lf 140202699612375) (lf 3277151))) (node (node (node (lf 11074183301) (lf 117660629778496) (lf 11074183301) (lf 11074183301)) (lf 91880723694654925561987088) (lf 486432745389064204) (lf 69826572574799)) (node (lf 10134659219) (lf 105015777091751) (lf 8855378520966094717072) (lf 8523833403)) (node (lf 53330676293649) (lf 1135012671898730676) (lf 1117015867454554312) (lf 3260709)) (node (lf 828759099802173576) (lf 13758931077) (lf 123709890961617) (lf 3309935))) (node (node (node (lf 11208417415) (lf 126458065109076) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 6375989319) (lf 140203773255855)) (node (lf 46732801122309) (lf 136901614280873) (lf 981902380739747986) (lf 139105067180253)) (node (lf 12148121765) (lf 140200686117051) (lf 123709890978005) (lf 3277107)) (node (lf 7315234853) (lf 127007486189767) (lf 15839297700) (lf 131951059927056))) (node (node (node (lf 110512261111941) (lf 136354877866086) (lf 110512261111941) (lf 110512261111941)) (lf 837769598330101906) (lf 1712209) (lf 132507192107217)) (node (lf 118209782145159) (lf 12685107355) (lf 990909030104334484) (lf 140204578824415)) (node (lf 100617059377319) (lf 35738356260913) (lf 69825498701911) (lf 3260743)) (node (lf 7449485359) (lf 44535120453641) (lf 66528037642343) (lf 2080894)))) (node (node (node (node (lf 2483101701) (lf 139650057355316) (lf 2483101701) (lf 2483101701)) (lf 62125695688745) (lf 745549) (lf 139104396091597)) (node (lf 2951695242168969052172) (lf 1499191) (lf 123709085556937) (lf 1728691)) (node (lf 12819030159) (lf 4094074925) (lf 119311441764553) (lf 3244303)) (node (lf 216195324652584968) (lf 46734412161093) (lf 14967038159) (lf 3162467))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 97318524493969) (lf 14027432077) (lf 13503521126143398363182)) (node (lf 10403111059) (lf 855785096552530070) (lf 5839167571) (lf 16980599003)) (node (lf 15101075617) (lf 35738356244535) (lf 6376087579) (lf 3227943)) (node (lf 163831125229612) (lf 47834058006599) (lf 1013431976714764448) (lf 3195259))) (node (node (node (lf 22541129293831) (lf 139652204838996) (lf 22541129293831) (lf 22541129293831)) (lf 1466419) (lf 7449731087) (lf 1144045712428351662)) (node (lf 116558232961156) (lf 1116994424628740264) (lf 46734747664404) (lf 139105000063164)) (node (lf 1368103) (lf 12953575599) (lf 139103322218709) (lf 3277119)) (node (lf 12685025453) (lf 127007083520135) (lf 61029808136231) (lf 1376296))) (node (node (node (lf 1155085) (lf 138554572243056) (lf 1155085) (lf 1155085)) (lf 32988906012692) (lf 53331750395977) (lf 1085498367919390896)) (node (lf 14698111123) (lf 12550824091) (lf 47834326425623) (lf 140204511576254)) (node (lf 127005875314855) (lf 35738289143856) (lf 12913153249393756520526) (lf 3195211)) (node (lf 4228243471) (lf 468414498119122952) (lf 66527500754985) (lf 109962437656616)))) (node (node (node (node (lf 4630683653) (lf 117659958689846) (lf 4630683653) (lf 4630683653)) (lf 26941055115281) (lf 1794253) (lf 16980484269)) (node (lf 7674638256168252850316) (lf 34638307581975) (lf 123709085556881) (lf 2039992)) (node (lf 999903581619568790) (lf 106115557187765) (lf 136903762043081) (lf 3326231)) (node (lf 468400752277356552) (lf 1459208065542299652) (lf 53332689952801) (lf 3342691))) (node (node (node (lf 4764917767) (lf 123158724870216) (lf 4764917767) (lf 4764917767)) (lf 132503030849681) (lf 15906611405) (lf 132507192058063)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 5839151123) (lf 16846119099)) (node (lf 29139809902597) (lf 69823350956079) (lf 14832853203) (lf 3195179)) (node (lf 12483674284) (lf 47833655336967) (lf 1859683) (lf 1179664))) (node (node (node (lf 40134926016521) (lf 136353804124246) (lf 40134926016521) (lf 40134926016521)) (lf 3959873587) (lf 16040730831) (lf 62129856716849)) (node (lf 1252030384766599174) (lf 4228358203) (lf 117112149942421) (lf 2089087)) (node (lf 30239321546759) (lf 140200551866551) (lf 1135030266232520916) (lf 3178821)) (node (lf 11611185293) (lf 127008023044231) (lf 495453140528185382) (lf 1638472))) (node (node (node (lf 9731956871) (lf 139654889193596) (lf 9731956871) (lf 9731956871)) (lf 101716973740197) (lf 62128917192777) (lf 1007715)) (node (lf 4093911067) (lf 35738222026805) (lf 47834259308566) (lf 3187075)) (node (lf 127005875298439) (lf 106115691421881) (lf 140202833862875) (lf 3178833)) (node (lf 12819243183) (lf 119310502125765) (lf 62129453998121) (lf 126455112319016))))) (node (node (node (node (node (lf 141838207991812) (lf 100067638165556) (lf 141838207991812) (lf 141838207991812)) (lf 16040452263) (lf 972891882211819716) (lf 62129722466349)) (node (lf 113811198697607) (lf 101716973625493) (lf 101553901350691461298487312) (lf 679987)) (node (lf 32987496529932) (lf 8389107771) (lf 119311441649815) (lf 3260675)) (node (lf 1384489) (lf 7121298999747529801888) (lf 140202833862863) (lf 3293523))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 62126769446953) (lf 7315529805) (lf 69826572574823)) (node (lf 3422724115) (lf 105015777091763) (lf 132506252353681) (lf 8389615707)) (node (lf 4362346513) (lf 139101174472877) (lf 1008925627905638600) (lf 3178789)) (node (lf 828759099802173604) (lf 117111478853765) (lf 6510215200) (lf 3211631))) (node (node (node (lf 10134610055) (lf 139651399532616) (lf 10134610055) (lf 10134610055)) (lf 132504104607917) (lf 5436465223) (lf 140203773452495)) (node (lf 3556941829) (lf 136901614297257) (lf 14698602707) (lf 8389607484)) (node (lf 99517145063557) (lf 11732696719070832541742) (lf 14698569883) (lf 3178801)) (node (lf 7315267629) (lf 12027736546106405347334) (lf 15839543460) (lf 116557896908816))) (node (node (node (lf 110510650499207) (lf 138553498501216) (lf 110510650499207) (lf 110510650499207)) (lf 12148170899) (lf 16040845519) (lf 508967238280806448)) (node (lf 12282159239) (lf 8254873627) (lf 990910679573217476) (lf 69827176546366)) (node (lf 10846928735012546469894) (lf 17114325167) (lf 53332690034775) (lf 3162439)) (node (lf 1433647) (lf 1646665) (lf 127008761233574) (lf 1966192)))) (node (node (node (node (lf 9798992004) (lf 126455917625396) (lf 9798992004) (lf 9798992004)) (lf 1450033) (lf 972891882211819656) (lf 16980517101)) (node (lf 26940249612297) (lf 828761849185206420) (lf 132506252353743) (lf 2056371)) (node (lf 14966595735) (lf 4362575917) (lf 999917878962077846) (lf 3178761)) (node (lf 57727649128487) (lf 869299194036617376) (lf 14967070935) (lf 3293535))) (node (node (node (lf 13221666949) (lf 123158187999296) (lf 13221666949) (lf 13221666949)) (lf 91882494582086001678942224) (lf 14027432133) (lf 69826572574767)) (node (lf 10403094675) (lf 101717107859607) (lf 8855446076609906933904) (lf 8255135803)) (node (lf 1297089473536073744) (lf 1135012671898730668) (lf 1794139) (lf 3309861)) (node (lf 828759099802157192) (lf 14295801989) (lf 123709890961569) (lf 3342703))) (node (node (node (lf 13355901063) (lf 131955623329876) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 7449731143) (lf 1144046262788341966)) (node (lf 117110136283283) (lf 136902151184553) (lf 1744981) (lf 139105067180221)) (node (lf 11611185285) (lf 106115691372719) (lf 139103322218715) (lf 3162431)) (node (lf 7315365933) (lf 113812943986823) (lf 1892455) (lf 136349106503696))) (node (node (node (lf 110512261177481) (lf 138553901154406) (lf 110512261177481) (lf 110512261177481)) (lf 1482805) (lf 53331750412361) (lf 132507057660081)) (node (lf 963870385950048390) (lf 16845873339) (lf 990910679573102740) (lf 140204578824383)) (node (lf 96218610196615) (lf 35738356260897) (lf 69825498701903) (lf 3293511)) (node (lf 4228243495) (lf 44535120437257) (lf 62129454243913) (lf 98967321215016)))) (node (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 62126769446959) (lf 745551) (lf 139104396091565)) (node (lf 6493974569610265067656) (lf 34638307680295) (lf 132505178579145) (lf 137454121795762)) (node (lf 14966841495) (lf 68723570810925) (lf 136903762043093) (lf 3211543)) (node (lf 468400752277372964) (lf 42336097181701) (lf 17114587351) (lf 3195235))) (node (node (node (lf 2617319431) (lf 139650862661696) (lf 2617319431) (lf 2617319431)) (lf 132503030849705) (lf 14832738501) (lf 13503584177088541343790)) (node (lf 14161207443) (lf 828762948696850582) (lf 6107603027) (lf 16980598971)) (node (lf 123708011454609) (lf 69823350956091) (lf 8255135771) (lf 3309863)) (node (lf 1433773) (lf 56630151028807) (lf 1013431976714698912) (lf 3219847))) (node (node (node (lf 40133315338247) (lf 123159664394326) (lf 40133315338247) (lf 40133315338247)) (lf 3691421747) (lf 4058707078566841466894) (lf 1974385)) (node (lf 1237015) (lf 1116998273120780456) (lf 5704810516) (lf 139104999932092)) (node (lf 30239724216359) (lf 140200686117039) (lf 139103322218701) (lf 3309887)) (node (lf 11879686285) (lf 127008023109831) (lf 495453140528414790) (lf 1474612))) (node (node (node (lf 95117487743109) (lf 139654083887216) (lf 95117487743109) (lf 95117487743109)) (lf 29140413874196) (lf 62127843418185) (lf 1085498367919390896)) (node (lf 14698373275) (lf 16845856923) (lf 52232641372183) (lf 140203706269886)) (node (lf 127004935774343) (lf 35738289143840) (lf 12913288357932669026382) (lf 3244363)) (node (lf 7449600047) (lf 468418346611163144) (lf 57731273269289) (lf 116559507521576)))) (node (node (node (node (lf 4630814725) (lf 123157516910646) (lf 4630814725) (lf 4630814725)) (lf 62125695672361) (lf 1794255) (lf 15906480301)) (node (lf 7674638256168252850312) (lf 34088551858214) (lf 132505178579089) (lf 16711876792)) (node (lf 999903581619568782) (lf 139101174472891) (lf 123709622493385) (lf 3244315)) (node (lf 101716168335525) (lf 1459212463857246212) (lf 6510329936) (lf 3178861))) (node (node (node (lf 4765048839) (lf 126457259802696) (lf 4765048839) (lf 4765048839)) (lf 106114751766697) (lf 14832738445) (lf 132507192058031)) (node (lf 1220629) (lf 101717107974313) (lf 12470404365078758055954) (lf 1144052860663316666)) (node (lf 1315075283132653572) (lf 69823216705591) (lf 16846135515) (lf 3244331)) (node (lf 1417261) (lf 56629748359175) (lf 23757373539) (lf 92368640737296))) (node (node (node (lf 9740061023700435124228) (lf 138552827412566) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3691405331) (lf 14027448463) (lf 62129722499121)) (node (lf 1252047976952643590) (lf 4094124083) (lf 121510599237829) (lf 69827243663455)) (node (lf 56628540153895) (lf 17114325179) (lf 1135030266232520908) (lf 3195205)) (node (lf 15906218149) (lf 963883583378350214) (lf 127008828350631) (lf 1736788))) (node (node (lf 11745239183) (lf 103915996995749) (lf 53331750363153) (lf 1007699)) (node (lf 4093861909) (lf 4362575931) (lf 51682885550102) (lf 3195139)) (node (lf 819750800968704134) (lf 106115691389105) (lf 15101321435) (lf 3211601)) (node (lf 11879702671) (lf 119311039013063) (lf 66527500509225) (lf 131952670539816))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad243fc3bb09f1 0x1a94374488184c6 0x221625a84fa9107 0x1b0c443c67f09a1) (w 0xd341ab81bc9113 0x222e33f86e8869b 0xa8a446c5930a11 0x13fa447c5db0d0a)) (q (w 0x55c14f48918776 0x1cfc09f81b50682 0x1c0c37e87050e4e 0x22a449c0070df6) (w 0x1a4c2f248958416 0x226631386e6912f 0x1a5426e81490521 0x227634686f09137))) (q (q (w 0x1ad444fc60f0da5 0x228e34082a09143 0xa82452c68709f5 0x1acc36948a784ae) (w 0x22ae25a84d29153 0x22b62c083cb0a1d 0x22be06883a709d5 0x22c6135826901f1)) (q (w 0x61610182ad0309 0x22ce3f688a90fd5 0x22d6408860f1025 0xd2e1a583550379) (w 0x1fa43ee85230fbd 0x22e629287e2916f 0x1b5a45dc7e90fba 0x12d427c48bd8d66)))) (q (q (q (w 0x230630788a8917f 0x230e41a88371066 0x1ffc40288c11005 0x1f9c30788b2918b) (w 0x1edc3ba48b38fd6 0x232619288bc918f 0x232e3ed87eb0fda 0x233635983290dad)) (q (w 0x19a2467c3670379 0xd9415c48d18bda 0x23561b282b491a7 0x1f643ea82c30fb5) (w 0x14dc17380f291af 0x14de1e8850c85cf 0x1f543ed82cf0fd1 0x236e2c2850a91b3))) (q (q (w 0x13e446ec67f0dc9 0x1f5416487da91bf 0x238e1d084e691c3 0x2352472c6b30da9) (w 0xcec37448e784c6 0x23ae38b80dc91d3 0x37a476c1430379 0x8fc0de48ef8e2e)) (q (w 0x7d40f8829e91e3 0x23ce12b827683e3 0x1b5247ac60f0db5 0x1e443bc48f78d1e) (w 0x23e60da84190e86 0x6f247dc0b1001d 0xc7c19388fd8c86 0x2406067800e91ff))))) (q (q (q (q (w 0x1146228845511bd 0x1b5a22ac3d3001d 0x1c343a248df864a 0xd640904745836a) (w 0x241635b81bc9207 0x1c62483c33306f1 0x1c3438e47198f62 0x24260e981bc8e3b)) (q (w 0x1432485c6150db5 0x9ac007490d87a6 0x24460b682b8921f 0x1a721aec35d0379) (w 0x12d426a4913859a 0x245e35586e8922b 0xada48cc60f0ce1 0x1ad42a5491b8d2a))) (q (q (w 0x247e2ab85b0923b 0x6d2490c60f0ce5 0x243c15b47438e86 0x19e2487c17507aa) (w 0x162c4814923849a 0x222c27d4903826a 0x249e12681ac924b 0x1b1a494c1bb04d9)) (q (w 0x344480492b8632 0x24b61d284ea9203 0x1b1a497c12506f5 0x10cc2e249318d4a) (w 0x12a449ac42f1267 0x1f5c16087d8926f 0x24ee30886749273 0xde249ec6a30d8d)))) (q (q (q (w 0xcec14f493f8676 0x250e12b82729283 0x8ac4a2c12d06f5 0x25261d285c8928f) (w 0x25224a5c6bd0d2d 0x1a04363494d804a 0x2546291869a929f 0x13e24a9c68704e9)) (q (w 0x11f42d249558ada 0x2566156812292af 0x4824adc1bb0d7d 0xe4c1f8495d824a) (w 0x2586189837a92bf 0x24fa4b1c2270256 0x1a0447449658256 0xdea4b3c56d1282))) (q (q (w 0x48409289698616 0x25b633c820f12d7 0x25b43f3822712d5 0xabc16382ad0faa) (w 0x5544b389390fb2 0x25b612b829e92d7 0x5fc166896f8fae 0xccc15682030fb2)) (q (w 0x5544b587ed0dee 0x25c635986f092d7 0x35c09081250b49 0x1f9c2b6847d0546) (w 0x95c37b86790fda 0x1f5c3ec820303f6 0x61c16582c502fe 0x1a644b588d90fb6)))))) (q (q (q (q (q (w 0x1743de496b82aa 0x25d63d8870292e7 0x17124bbc0070e7e 0x1d741cf49798726) (w 0x25ee20c87730dfa 0x17142e481df0c45 0xc8419481bc92fb 0x1c4ba877692ff)) (q (w 0x180436249758832 0x1bfc38088ea9303 0xccc14f4701800e 0x260e0aa82a291d7) (w 0x1a724c2c0e1001d 0x119422c846112d6 0x1a6c28b87e107be 0x178402889510fba))) (q (q (w 0x261e1c984d092d7 0xe4c4c4c61b0b89 0x263630d85c69317 0x169a4c7c14d0515) (w 0x1c3438549918256 0x1c3613380bc8e17 0x1b0a4c9c0bf09ad 0x265e35289958c02)) (q (w 0xa341ad81db0379 0x26661318881051e 0x1b1a4cdc2690d2d 0xc4c1ba499d8626) (w 0x268609285a6933f 0x13424d1c3510569 0xc4c365497992f2 0x1bf43ae839c934b)))) (q (q (q (w 0x26a620c8773134f 0x1b0a4d5c2690379 0xcec4b649ad8d4a 0x26c623e859e935f) (w 0x134a4d9c6b50d2d 0xecc4aa49b58196 0x26de4b587df096a 0x1f9c4dcc227133d)) (q (w 0x1a9436186010ce6 0x150409149bb8676 0x1ad434b827b0dae 0x250434384d084f7) (w 0x9ee13d84211316 0x1faa4c5c681053d 0x80c0fd89bb04f6 0x1f6c3ea817f040a))) (q (q (w 0x24e416582c1059a 0x178402881550fae 0xf5c4b587df0bbe 0x1a6c28285070a06) (w 0x9ee34e89b70fc2 0x26ee12b81551281 0x1ef44dec47f0b4d 0x25743ee81210262)) (q (w 0xb3c0bf82050406 0x14414a89bb0fb6 0x1a6c282850707a2 0x9ec34e89b70fc2) (w 0x89c1bd495d8fda 0x26fe36187ea9377 0x10cc30084210d6a 0x270635186790ce6))))) (q (q (q (q (w 0x1f9c4e0820f06f5 0x5d43ea85e11376 0x9ec16287db0616 0x1a74154869707ae) (w 0x26dc3f0869b0a06 0xb143ed812b0bbe 0x1fb434e895d0fb2 0xab414f87d884f7)) (q (w 0x1a7428286f70666 0x1a1c25a87e10d36 0x24f4378450382aa 0xff42e4495d8a0a) (w 0x1f5c186895d0a4e 0x61c166819f11b2 0x9ec2ef859b0d32 0x1a7434d85e112d6))) (q (q (w 0xab449e86f292bb 0x9bc1b5830d05a2 0x141427c87e0936f 0x5fc10186f70aca) (w 0x1f6a4e0c0510766 0xa541628939136e 0x9ec281895d1382 0x1a6c2f0896b0fbe)) (q (w 0x22fc3f045038d3a 0x1a6c37885050aca 0x1faa4aec3b30d66 0x1f7c13d895d0a06) (w 0x1b1a13dc5e112d6 0x11f42d34503861a 0x116430c842092bb 0x19c24b5c6790ce6)))) (q (q (q (w 0x1a6a4dbc67903b2 0x1a6a4e0c6f70a0a 0xc341bb49c38a2e 0x271e2b284fe938b) (w 0xfda4e4c6bb0379 0xa8a4e5c5fd08fa 0x181436249cd84ae 0x274623685a6939f)) (q (w 0x1c0e3828703000d 0xe22382c68709a5 0x9da4e9c20303f6 0x7ec1c649d58e0a) (w 0xe4c44449d78406 0x27662e385c90c02 0x1eba4a5c4c71295 0x10a436149db8e8a))) (q (q (w 0x277e3cf860a93bb 0x278620c87730dfa 0x5e44f1c9ab0569 0x279e131828a93cb) (w 0x6f24f4c267001d 0x25dc0da49eb82e2 0x27b621c83b092ef 0x9d24f7c68104e9)) (q (w 0x27ce18689f184ae 0x6d24fac47d07e1 0x1a1414f473f8e7e 0x134c33f86c293ef) (w 0x1dde3bb841893f3 0x1b1a4fdc31d0379 0x27fe26889fd8cfe 0x6f4500c61f0b8d))))))) (q (q (q (q (q (q (w 0x1ae435d819f0842 0x80c15686f102fe 0x1a6c34e89c10a0a 0x76c1464a0380a2) (w 0x2e605c826c940b 0x281e23e84830f89 0x1b62504c2c113cd 0x18742e34a0b8c3a)) (q (w 0x283e1c984d4941b 0x1a508c6810dd1 0x1bea37ec6fd0df6 0xe1a37dc007134e) (w 0x35c27f49a785f6 0x28562b285a29427 0x285e35c85910df1 0xbe250cc7510685))) (q (q (w 0x12d427e4a1b84d2 0x287e35986f2943b 0x26d2510c3330549 0x148c1ef4a23896a) (w 0x289e0f1832a944b 0x28a636b86d305da 0x3a515c4c5001d 0xebc2e44a2d82a2)) (q (w 0x28c634384fc945f 0x168a519c031001d 0xd9437c4a358ada 0x26061868980946f) (w 0x9d24a7c94f04e9 0xecc5094a398632 0x28ee34389549427 0xad251ec6a51255)))) (q (q (q (w 0xe942084a3f84aa 0x290e1d284e69483 0x2012522c0d70241 0x1a5a523c7f90ada) (w 0x1be2524c4c504d6 0x270c5124a4b86be 0x32c13a4a258d36 0x13042854a4d8632)) (q (w 0xbdc17a8696949f 0x181418b86c485ef 0x294e112837a94a3 0x231e20c88c70f11) (w 0x1aec5254a558af2 0x22e102808a9497 0x169a52bc22b06f5 0xbdc07c4a598906))) (q (q (w 0x27ee19189fa94b7 0xa3a52ec1db065d 0x6ec1974a5f82a2 0x6e41984a61836e) (w 0x22e41ef432d865a 0x270437b84610d36 0xcc6028817f0406 0x1bdc199896f0fb1)) (q (w 0x1f8c29283df08c2 0x22e602881550d36 0x22e24b7c5250d35 0x178413d83311226) (w 0xcc41eb8a028663 0x1712198c5e10bbe 0x10841ef83fd0c3e 0x1ae44e484610d36))))) (q (q (q (q (w 0xab44e086f30dee 0x177c028833102f2 0x1a72198c69d0bc2 0x4e413c45df8582) (w 0xcc619887ec9173 0x19aa2d9c5850b65 0x9420849c18902 0x298e26084ea9407)) (q (w 0x299633c84330ce5 0x1a82533c5170d41 0x1a0c2eb4a698a4a 0x1a7a536c4fd14d7) (w 0x1fc04f4a6f8a36 0x29ce31386e494e3 0x179a53ac5210d3d 0x16042844a778b82))) (q (q (w 0x131c2bd850894f3 0x29f6264850c94f7 0x3940074a7f81ca 0xd4c2c186f49503) (w 0x2a162c586f49507 0xada3afc7b70ebd 0x16c2543c04f00a2 0x118c3294a898ac2)) (q (w 0x18c431988f89517 0x2a3e34185da951b 0x602548c5c10bc9 0x1a5448d82b50406) (w 0x2a560af85dc9527 0x175a54bc23b071d 0x12542dd4a998cfa 0x1a943724a9b8aae)))) (q (q (q (w 0xe44123834a953b 0x123c2dc4a9f8716 0x2a8e2c285b89543 0x2a9624785810b71) (w 0x1894553c3b30bd5 0xa341758a5c9553 0x12041fc4a5d851e 0x9141a54aab80ba)) (q (w 0x832556c38b0722 0x91c0de4aaf80fe 0xe2c1c88349069e 0x2ace0bc82b29563) (w 0x19e255aca8f09f9 0xecc2ed4ab78942 0x2aee1a481bc9573 0x293a55ec3530565))) (q (q (w 0x941494a4f8a26 0x17d441f4abf8046 0x18042e54ac18bfe 0x2b1630786d49587) (w 0x179a484c1fd1211 0x9944844ac7808a 0x24261c8828d0526 0x1bca564c6271539)) (q (w 0x1a4c1454acb8d16 0x2b3e349828e959b 0xfe2385c70b000d 0x8ec4fd4ad180ba) (w 0xe3c1a789fa95a7 0xeec27e4ad58722 0x2b661dd85dc95af 0xaca1aec36306b9)))))) (q (q (q (q (q (w 0xd8c3798adb840e 0x80c15b4add8d66 0x19a256fc2631102 0x103a570c4810c4e) (w 0x28141474ae387aa 0x55419982b8940b 0x2b9e313866295cb 0x1a5a574c6250df1)) (q (w 0x74c1284aeb85de 0x266656f899895db 0x1f9a577c2fb1261 0x2202578c7bd0452) (w 0x189c56c4af386a6 0x98c56e897e95eb 0x2be64e486f295ef 0x2bee3e38229109d))) (q (q (w 0x1f1257ec4a1081d 0xe3a3e2c8410452 0x35257fc1350696 0x1ef206ac00d0012) (w 0x15542744b018902 0x18441d185c49607 0x2c1e10089c8960b 0x2c26193831f0379)) (q (w 0x1b9a585c5c10bc5 0xf5457e4b0d8d4a 0x1bd432189c895fb 0xc4c4374b0f8dee) (w 0x2c4e30189a89623 0x2c562ff85fb1081 0x18ec52588cf161d 0x2b545698ab0962f)))) (q (q (q (w 0xc8c123839095ab 0x2c6e34585ca9633 0xd7c37a4b1d8da6 0xe2a58fc9c9037a) (w 0x2252484c3251212 0x124045489588d2 0x22b628c88ac8117 0x2bca05cc2f50171)) (q (w 0x4c455642f5857a 0x11462b98450955b 0x2b82579c5ef15e9 0x1c240034ae18bde) (w 0x1bfe37f80068e13 0x6d2003c707000d 0x1cf40da47078e76 0x6d63a081b48e77))) (q (q (w 0x1062130c74d04c1 0x1dd420c473d8ee6 0x1d363bc84188e83 0x12fa20cc77b0831) (w 0x1e0c25f47738f0e 0x12fe3c284be8eeb 0x16fa3bcc7990b7d 0x1e5c2df477b8f3a)) (q (w 0x1e163cd85be8f07 0x1ac22dfc7950b7d 0x1ed435847878f76 0x1ac63dc86b08f2b) (w 0x1d9a3a7c7b30e9d 0x1ecc38347678f66 0x1cf63d9873c8e0f 0x1ca22dfc7b30b7d))))) (q (q (q (q (w 0x1edc37f47298f6e 0x1cee3db873a8dff 0x1e0a3a0c7b70e81 0x1edc3ca47838f6e) (w 0x1cae3d8872a8f2b 0x1d8239ac7b10e69 0x1ec43b547618f62 0x1dd63d887748ed7)) (q (w 0x1cb23bcc7b10ef1 0x1eac3b6472d8f56 0x1e3d580068edb 0x1d8a0dac7ab0369) (w 0x1e443b747638f22 0x1e063c887808edf 0x1c223c7c7910f1d 0x1e443a647098f22))) (q (q (w 0x1dce3c887728e9b 0x1cc23acc75b0eb1 0x1d6c39c47318eb6 0x1d6e4f282b88e73) (w 0x1b2a3c8c5fd1555 0x1e5e27586911586 0x13bc26283a7001d 0x25da3ccc55509d2)) (q (w 0x9d409e825b04b2 0x1284520479b84f2 0x1eae0ba85e68f3b 0x19ec35b82430655) (w 0x1ec630786db0da6 0x1ece308849b0ce1 0xad23dac1e30dad 0xe4c27547b786ba)))) (q (q (q (w 0x18ec33947b98966 0x12f41de87028f77 0xde24f2c4fb09fe 0x51c1474a418456) (w 0x16c257ac2631557 0x17e44e04b21891e 0x1bdc0ea8b069383 0x2c1e1c7838b0dea)) (q (w 0x2aea591c59706b2 0xe441c58239048a 0x2c961a7838e9577 0x2c9e55d8b090472) (w 0xdea594c39309d9 0xb41454b2b85f6 0x12e425b8974965b 0x2cc623e83f8965f))) (q (q (w 0x1b6c36b81d91209 0x56c0b08976920b 0x2cd635986f49667 0x6f259bc6250cc5) (w 0x245a59cc2450472 0x11ec20c4b3b8ad2 0x1a3c36c4b3d88e6 0x132407180bc967f)) (q (w 0x1d343d1860c817b 0x2d0e21484d69683 0x268a5a2c25f0541 0x98c15e89a381d6) (w 0x2d262b485a2968f 0x209a5a5c5971669 0x279a5a6c35106b2 0x16342104b4f857a)))))))) (q (q (q (q (q (q (q (w 0x2d4e34382a096a3 0x1b5a5aac20115d9 0x1f40904b578d6e 0x2d6e1ac8b3496b3) (w 0x10ec03c4b5d8b2e 0x2d860af85da96bf 0x1b5a5b1c3cf0811 0xf2c4464b65887a)) (q (w 0x238e2ac88e296cf 0x19825b4c15d0545 0x189c2eb4b6b8c02 0x2d660748b5896db) (w 0x169a5b7c2bd0569 0x189c3304b7188f6 0xd140da875496e7 0xe325bbc2dd16eb))) (q (q (w 0x14542744b798666 0x2436074890c96f7 0x1b1a5bec25d0d11 0x2e061838b7f8d52) (w 0x2e0e07180e9001d 0x1b9a540c0ed1501 0xb5a5c2c1eb03da 0x2e1e149829104c6)) (q (w 0x2e125c4c34b0719 0x262e0f581e91316 0x8c43a3c7070e8d 0x1df639e877c9717) (w 0x14225c6c33f053d 0x9745c64b8f87a2 0x98c15e828c971b 0x130428a850a9723)))) (q (q (q (w 0x2abe1b08aae9727 0x25fa5cac3651669 0xc8c5874b97840e 0x2e6615e83530712) (w 0xa925cdc6850bb5 0xa7a5cec1eb03d2 0x70c3654b9f83d6 0x2e8e1808b7e9743)) (q (w 0x176a5d2c597106d 0x18ec4374ba7807a 0x2eae19282909753 0x2eb622684530bad) (w 0x2e9a5c8c3251721 0xb941a24ba78076 0x2ec631d8678975f 0x2ece15e832513cd))) (q (q (w 0xd2a5bdc4c116f5 0x1a3c36b4bb58c2e 0x1ba25dcc291176f 0x2ef619b8bbb8d5a) (w 0x178a5dfc63b0ded 0x2f0e31d8bc187a2 0x1b925e2c4c109d9 0xcdc1bb4bc78896)) (q (w 0x2dbe1318b6e9793 0x2e825e5c01b0331 0xe4c5e24ba1838e 0x130428a8536979b) (w 0x2f3e0be82ba8a6f 0xaea5e8c0d70a1d 0x15942874bd381d6 0x2f5e06b8bd58766))))) (q (q (q (q (w 0x1b9a5ecc7a90c69 0x185c4724bdb8d5a 0xf5c2354bdd8652 0x165404084930c7a) (w 0x1094213888897bf 0x2f8e3d7863497c3 0x2f961c68bb50cf5 0x2f225f3c6a70d8d)) (q (w 0x86c3a14bc98602 0xcf41bc4be98422 0x18fc0bc85e497d7 0x2e641238b0e97db) (w 0x1d541a34b9986a6 0x2fbe34586f8868f 0x1bd25f8ca810a15 0x13042884bf386ba))) (q (q (w 0x3fe07f853897eb 0x2c3a5fbc4b709a1 0xd3457c4bf9869a 0x1bda57cc2470476) (w 0x4c41c64bfb86b2 0x4c45f24bfd849e 0x29925f2c24f094a 0x2ffe31d8af90c76)) (q (w 0x2e3e28a84c1171d 0x143a600c6250dc9 0x301606b8c038766 0x1b52603c41f0abd) (w 0x82458f4c098d6e 0x302e5ee8b3512e2 0x6f44bf86170da9 0x303e0ac819a981b)))) (q (q (q (w 0x18ec378868b0bc9 0x304e34585e29823 0x18ec13d8c158de2 0xd9c5874c119822) (w 0x2ae655c8510982f 0x30662b785690e99 0x306e2b785690eed 0x3076260851709d1)) (q (w 0x235260fc6250dd5 0x118c37c48d581d6 0x91c11d81bc9843 0x3096347828e9847) (w 0x35c613c3b30a21 0x144434885e69853 0x30b61e584209857 0xdea617c4c1115d))) (q (q (w 0x81c0bf4c318622 0x101a619c5e70bc6 0x13aa207c40f004e 0x2cb41464c35819e) (w 0x30de0af8196965b 0x25c461cc2090ca1 0x2d944724c3b966a 0xf4c076850e96cb)) (q (w 0x30f6264800e87a7 0x1bca46ac26311a9 0x8f44e481bd06be 0x15644544c3f8492) (w 0xd9c3794c418c2a 0x1f404b4c438c86 0x30fe61f8678988b 0x1a5a272c4e50521)))))) (q (q (q (q (q (w 0x11342d24c478a7a 0x1692624c46f07e2 0xfc1e24bad975a 0xe743b187a29897) (w 0x73c00e8c4d8c16 0x58c14f4c4f89a6 0x5941514c518672 0x112c22385d698a7)) (q (w 0x2725d6cbad18ab 0x142262bc09f0042 0x18942ec4c598b1a 0x1b1c351867d0df2) (w 0x178c19885e498b7 0xc3436243318dba 0x317e23183e098bb 0x15762b1841d0ab9))) (q (q (w 0x5a22b1c47f0b49 0x8403c4c6181b6 0x168a010c09d013e 0x35c15c4c638256) (w 0x319e24485b898cb 0x11841f24c698b12 0x31b61e88a7e98d7 0x2c92637c55509dd)) (q (w 0x2ac418f8b091846 0x31c631d8af89563 0x2b1a639c6010b99 0x184433d4ac78086) (w 0x81c2f0818098eb 0xe4c5614c7780a2 0x142c23083e098f3 0x18a41db85d698f7)))) (q (q (q (w 0x31fe31386ea98fb 0x320658c834d0715 0x320e3fa85f30ff9 0x113c31786ad11f1) (w 0x321627c86eb0dd2 0x21fa643c4c309d9 0xae40aa8c89951e 0x322e448833301ae)) (q (w 0x3236309814d0b8d 0x13b2647c5f90ffd 0x1a5436c8c918b86 0x1792649c28d0d1e) (w 0x171a64ac5e304f6 0x17042e24c978b82 0x326e1c986011933 0x2b6a64ec9ff0d96))) (q (q (w 0x39c0074adb8412 0x34452f4c9f81c2 0x328e260850c9943 0x29da652c3a509dd) (w 0x1340c04ca782fa 0x32ae0aa82b89953 0x115a656c5c11929 0x18b41da845188a2)) (q (w 0x32be26084e688af 0x290a4c7c323131d 0x147c6524a438a3e 0x32c60fd8180994b) (w 0x19ea659c5550db5 0x4dc5934cb58942 0x32de4bf86d4964f 0xdea65cc5670b45))))) (q (q (q (q (w 0x16e265dc3111742 0x134a65ec5190942 0x170434b4cbf8a62 0x139c01784e89983) (w 0x33160af82a29987 0x318a663c3131261 0x190c37b4cc98ada 0x333610581209997)) (q (w 0x14642d84ccf8dee 0x129c2db4cd18942 0x33561e685e299a7 0x18ec3784cd78c8e) (w 0x336e2c386f699b3 0xc2c13a4cdd8c82 0x95c670c0cb19bf 0x33960ef815299c7))) (q (q (w 0x339e0a482c90525 0x1032674c58b0ded 0x166437b4ceb87a2 0x1b52677c64119db) (w 0x33c630e86b3064e 0x1732679c72b027d 0x12442dc4cf5874a 0x142c230850c99ef)) (q (w 0x33ee30d86da99f3 0x146c46d4cfd8aae 0x33fe19d837691b7 0x3406274843709d5) (w 0x175a681c22506f1 0x1a944744d058c4a 0x342619d88989a0f 0x142a685c1330b71)))) (q (q (q (w 0x143a686c509009e 0x1442687c0e907b2 0x146c34d4d1181d2 0x345630785c69a27) (w 0x54a68bc00d01f1 0x1a946844d198c3e 0x347614185c69a37 0x347e004800d01a5)) (q (w 0x30e63788c390de9 0x341a4b3c15f12cd 0x2fc3cb4d218ada 0x1e5e13982750272) (w 0x238a691c25719bd 0x3e2471c4c10a2a 0x179a2a4c6b70a92 0x34961ea85c102ee))) (q (q (w 0x28e2693c68d1a19 0x189c5864a3984ae 0x34ae2c585b69a53 0x19c2696c24d0cf5) (w 0x49c1bd4d2f8402 0x30263078c089a63 0x24b2699c1fd0ced 0x17042e44d35898a)) (q (w 0x24762bd891c9a6f 0x1bda69cc33b06e9 0x101a69dc45b08ba 0x1a343694d3d874a) (w 0x10bc21984e71a7f 0x350e12b8a4c9a83 0xa824e7c311139d 0x351e12b8d458676))))))) (q (q (q (q (q (q (w 0x19a2685c58b1a15 0x188a6a4c22b0902 0x131c6864d4b83c6 0x353e11386689a9b) (w 0xb426a8c3330239 0x1c6406f4d5384de 0x355e2b286ea9aab 0x19e26acc2cb0d39)) (q (w 0xbec1bb4d5b8916 0x357e05f89f09abb 0x34f61e5848b1a79 0x25a26b0c6450ce5) (w 0x4ac1bb4d638256 0x359e1f085089acb 0x32ba6b4c149192d 0x163c2854caf874a))) (q (q (w 0x131c2854d6b898e 0x35be34885c49adb 0x1a442e48ce50b89 0x35ce25084109ae3) (w 0xaea0d5c1750355 0x15542734d7586ca 0x35e62aa88a89aef 0xa3a6bdc175056d)) (q (w 0x7740a94d7d84c6 0x360615f828c9aff 0x360e15f81491af9 0x10225e1c5c11785) (w 0x22941514d8580d6 0x142c1ee8c3c9b0f 0x2944bb4c3d8a1e 0xa7c62882a3066a)))) (q (q (q (w 0x362e10086529b13 0x36360a482650515 0xf92478c23311e1 0x101c2088463008a) (w 0xcfc1a088f89b1f 0x364e290869a9b23 0x76c6cac03102a5 0x1a2c2e38d978b8a)) (q (w 0x366630788f50da6 0x1b0a6cdc5c10f55 0x17bc63e4d9d8c06 0x2c8e09a8b2298fb) (w 0x24762a784c71239 0x10826cfc2f101f1 0x21aa6d0c489092a 0x6f26d1c5f30bf2))) (q (q (w 0x1b5c36981e305d6 0x31662638c589b4b 0x21ac6d3c3d114ed 0x172a6d4cb150bea) (w 0x2da409f4dab8c3e 0x1cfc384872b01b6 0x7343654dad8e86 0x82c23486509b5f)) (q (w 0xc5c6d782729b63 0xa8c01f84fc9b5f 0x111c1e34db381b6 0xcec2b689249b6b) (w 0x36de2b68a72924b 0x30ba555c0d11555 0x5245d94c2f8a2a 0x2a460bc8a909b73))))) (q (q (q (q (w 0x13ea3d4c76b0f51 0x53450648dd91ba 0x130428a892c9b77 0x36fe31d8a1e9b7b) (w 0x3706241812d0b4d 0xfc26e1c5c11781 0x159437b4dc58852 0x1a342884dc78c4a)) (q (w 0x142a6e5c6f91b93 0x15945394dcd8d1a 0x36de3528db69b9f 0x3746352856d0dc9) (w 0x36326e9c60b0d89 0x167a18ec2c9063a 0x49450a4d8d87d2 0x27ec1a68a969bab))) (q (q (w 0xf7a54bcc811632 0x375e2f28c8188c6 0x1eaa6ecc3a509d9 0x19046ad4dd79bae) (w 0x376e1d28d8e9ab7 0x1a826eec63b0661 0xb1c34e4ddf858e 0x378e26f8c989bc3)) (q (w 0x16ea11ac23514e1 0x147c2dd445b88b6 0x2aa446e4a718942 0xacc06b869309fe) (w 0x1952554c56d0572 0x3796339867b08ba 0x19ea6f3c0310761 0x16e26f4c6150936)))) (q (q (q (w 0x144c5814deb894e 0x40c2d14b038982 0x37be35186f49bdb 0x1e72657c515195d) (w 0xafc57a479d8a3e 0x35062188d4095eb 0x228269ec5151a79 0x147c3cc4df18aa2)) (q (w 0x2d963598b648f33 0x2b526d4c5fb1b51 0x106c6034ad5857a 0x37ce1118c30980f) (w 0x12ba22bc57308ad 0x115a257c4b10836 0x2b453e445788e2 0x2ee43468c908963))) (q (q (w 0x320a53ec6d70db6 0x25cc3ee4bb99582 0x320e075881692e7 0x3246385877b0d11) (w 0xef41dd80d90532 0xe6427c84fb1106 0x37d625a84d1096a 0x1b6a6fbc4050ce1)) (q (w 0x10dc6f34df98872 0xa7a6fec5c71bf7 0x17626ffc2dd05be 0x7b40f589f793ee) (w 0x380e1dd85d69c03 0xfc4702c4b31651 0x1acc34b4e0789f2 0x185c19486da9c13)))))) (q (q (q (q (q (w 0x383634184d29c17 0x383e3a087890aed 0x1342708c4c70a21 0x97c1514e138df6) (w 0x27742684e1581b2 0x38660f986389c2f 0xed445f844907ed 0x386e0e08140917f)) (q (w 0x1be270ec7270281 0x116c2da4e1f8c92 0x38862c1851088b7 0x388e1a882c30571) (w 0x38960f481f30cd1 0x2a12713c5131aed 0x71c5a04e2986b2 0x12fa715c6610cd2))) (q (q (w 0x98c6c044bf8a62 0xa7c01d80de8a63 0x1142874d818542 0x38c61e4e2d8082) (w 0x29ea717c00b0b0a 0xe9c6c24e3187a2 0x1aac2b886e49b0b 0x38d6099811a9c67)) (q (w 0xf1a451c8a30dcd 0x15cc47c4e378ee2 0x12442104e398ae2 0x18743694e3b893a) (w 0x38fe34884ec9c7b 0x39063f485170fc1 0x390e384873702d1 0x391634c8e410fbd)))) (q (q (q (w 0x391e2e081750bc9 0x19d2724c06f0f79 0x74c33a4e4b8caa 0x1bf43874e4d83be) (w 0x4fc384872e9c9f 0x1cfc39a81669ca3 0x395623e86689ca7 0x395e30a84970ce1)) (q (w 0xddc1bd833517d1 0xa2c55f89e89cb3 0x14ec233842093d3 0x232421e8a1f166a) (w 0x26a255fc32511ca 0x1a142ec4e5b88fa 0x397e0af8e5d8546 0xd32730c5990841))) (q (q (w 0x2afe55f8cf199e2 0x398e0b1834112d9 0x399626480e50a15 0x37e2733c60f0cf5) (w 0x23fc50f4df9886e 0x2b0e3498ac291ff 0x2c063f38b010fb9 0x3e2734c9eb0bd1)) (q (w 0x3942735c0bb0a8e 0x394613982750036 0x18b437284490cc1 0x15cc1da84f89cdb) (w 0x6dc0dd832a9cdf 0xd1e0da83469ce3 0x179a739c2bf13cd 0x159c3bb4e7587ba))))) (q (q (q (q (w 0x7b431a4e778ad6 0x26ae0b689aa9cf3 0x39ee16382b9056a 0x26ae15c89ab0f6d) (w 0x1be273ec0cb129d 0xe544ba4e7f86ba 0x134406480c31d03 0xef41da84b51156)) (q (w 0x2aae15f8aaa9d07 0xf7a553c155154d 0x1c1c3ae4e85808a 0x3a2605f88f29d0f) (w 0xf1a745ca870bd5 0x1dda3b5c7770ed6 0xf746884e8d8ef2 0x174e2e9829e9d1f))) (q (q (w 0x37d2748c15f053d 0x66a6fac6a50ada 0x95c7484e9382be 0x3a5609485a69d23) (w 0x23e2601cc030bb9 0x57c4e64e978c0a 0xacc65482b49d33 0x3a6e1dd83f09953)) (q (w 0x48274ec4830cd1 0x4d40904e9f809a 0x38de3858e369d43 0xec2509ca130575) (w 0x36542e24ea3805e 0x1de43444ea58b8e 0x3aa637086889d4f 0xa7a755c0d909f5)))) (q (q (q (w 0x14941ef4ead9422 0x13047134eaf8a36 0x15542608cc29c4f 0x246e48d850a9d63) (w 0xdd2759c4f70549 0x222c43f4eb5861a 0xc3409e82729d6f 0x57c5cd89409d73)) (q (w 0x3af638587709d77 0x23ba75fc3a90815 0x4f40ce48ef8dfe 0x32261dd8c889d83) (w 0x2ad2727ce4f00c1 0x322255ac3c301b6 0x1cac39f4ec382be 0x3b1e35386c29d8b))) (q (q (w 0x33a2764c3651509 0x2e6c14f4ecb8666 0x15947564b9b82be 0x3b3e13182d89d9b) (w 0x3ab2632c33318c9 0x57c19d8ebb1d66 0x3b4602883e09d67 0x23e2769c13904e5)) (q (w 0x1a943624ed58c56 0x142c25984d29daf 0x3b6e25a84d09db3 0x2b62579c15f15e5) (w 0x1a0c7014edd82be 0x15b42cf4edf90fe 0x157c2734ee188fa 0x3b9602583e09dc7))))))))) (q (q (q (q (q (q (q (q (w 0x143a773c22706e9 0x4e42e54ee98a26 0x3bb601681529dd7 0x1b92777c25904e5) (w 0x1e7a778c56f0c62 0x1df42434ef38e0e 0x3bd619b8bda8efb 0x1a222d9c5190b65)) (q (w 0x7bc0cd4ef784be 0x1cfc0ae87029df3 0x3bf61ac86f89df7 0x3bfe35483050d89) (w 0x2202780c62f0e7d 0x70c47c4f03857e 0x3c1e11183749e0b 0x3c2633481c70cc1))) (q (q (w 0xfc2785c73b0e65 0x293a786c449089a 0x3c2c0b44f0f81d6 0x3c4605f84e89e17) (w 0x3c4e19e83370e85 0x3c563138a991131 0x3c5e34186e309f1 0x66c06d80150e05)) (q (w 0x385a78cce15032e 0x5542ee4f1b896a 0x3c7e33e85d89e3b 0x19a2790c62714e6) (w 0x36c3814f2383ee 0x3c9e0c4896c9e4b 0x2ad2679ccf30e7d 0x7dc2ec4f2982ca)))) (q (q (q (w 0x6241394f2b83de 0x1c6a796c37512da 0xec238dcd81000e 0xe6426b4f2f804e) (w 0x3cce0e7866a9e63 0x340a79ac3131ac9 0x1a1c4da4d03825a 0x4fc4794f3799c2)) (q (w 0x3cee06687029e73 0xf1c01c803f0335 0x114c22486689e7b 0xdec1878f129e7f) (w 0x3d0e2c58b949e83 0xdd27a2c01f0339 0x13f27a3c3790206 0x36c3854f49889a))) (q (q (w 0x3d361e184fc9e97 0x1d9420c839d17ed 0x12410281809e9f 0x113c54e4f518242) (w 0x3d562b984f91ea7 0x36fa6dacdb509f1 0x39e45ed4f5786ca 0x39e639f8f130ae6)) (q (w 0x5aa7acc78d0aed 0x3d6e0cc819d03d2 0x374a7aec03f0331 0x35d26e9c79f0d52) (w 0x1aa43624d7584c6 0x66c0d8816a9ebf 0x3d6e7ad8e1b0282 0x35d640b8d75106d))))) (q (q (q (q (w 0x169a7b0c20f0719 0xcec3734f63884a 0x1ac635886889ecb 0x1c24399872f1eb5) (w 0xe5471b4f678dfe 0xa940ae8f698832 0x11342b8833b1d66 0x6627b5c4b509fa)) (q (w 0x1cbc0af8e931c36 0x66a7b6c7091c6e 0x1bea7b7c1991c36 0xa927b8c01707d6) (w 0x15dc19d88a30baa 0x113437f8e370f12 0x3dd6115866a9ee7 0x2ef45f48f4106f1))) (q (q (w 0x20347a188149e83 0x1062406c8071026 0x15c42b986a51e36 0x3de621286fa9eef) (w 0xe3448289d70575 0x3df67a187d89ef7 0x3dfe3248367143d 0x10827c0c4a1080d)) (q (w 0x4d44eb4f838afa 0x1b943f286250bd6 0x18743f381bd14e6 0x1a8c35b86db11ea) (w 0xecc19288df0d16 0x3d6a4ebc4b509f2 0x16fc3bd87270e72 0x307e60f85e89f0b)))) (q (q (q (w 0x204c40a88c11021 0x3e260a081969f0f 0x25d27afc3011ebd 0xe427c5c399076a) (w 0x5c7a24f8d864a 0x1fac55f87ec9e8b 0x2b9463f4f8f8fae 0x5f42f34ae59e42)) (q (w 0xd241a781bc9f23 0x2f2a7cac2b51f27 0x3243804bcb8026 0x12d427c803d014a) (w 0x6c0ce4f97910a 0x34e406e4f998026 0x2ef47a08be90206 0x1c0206ec0a50fb6))) (q (q (w 0x1c5c06e4bbd807a 0x13e401e87090dfe 0x221405284d1003a 0x3dba06ec4b51156) (w 0x3da27a0c7090e5e 0xa747b4c15f122e 0xc6c0fb873e9f37 0x24c454e88831702)) (q (w 0x2e465c887d89f3b 0x275e3f189d701b9 0x974109c2130e7d 0x3d0414f83eb00c2) (w 0x1bfc388870309a2 0xccc1a581bf1ed2 0x1c2c268820f071a 0xa7c07c8d509e83)))))) (q (q (q (q (q (w 0xa4412a826504ce 0x3d047cd81970272 0x153c21084450b12 0x1f8c09a89d70aae) (w 0x134400e870b01ae 0x29425a84f9007a 0x3745c88325110a 0x37613788ab017e)) (q (w 0x245a4ebcf9d0fd5 0xe547b78f8b053a 0x13e401e87090e5e 0x275a48bc885096a) (w 0x7401e870301ba 0x221405284d109f2 0x9e206ec8ab096a 0x6724ebc13b0612))) (q (q (w 0x747b34d51838e 0x13e41f589169e83 0x3743eb4917896a 0x2ede5db8f7a81bb) (w 0x2560ce80951c9d 0x224a7b3c33f1775 0xe327b4c2570276 0x288c06e424f849e)) (q (w 0x3dee30e85ca81bb 0x3de27cdcb910fad 0xf4268859f122e 0x221405284b509f2) (w 0x7426849179f2e 0x37425a88ab122e 0x1ab416e86e881bb 0x12d44da80dc922f)))) (q (q (q (w 0x3e7631d8b0a81bb 0x3a327cfc13d0e01 0x1ac27d0c3b50776 0x1ac61da8fa10e9a) (w 0x1cfa7d1c7850d11 0x84a7d2c21f042a 0x183c2e64213843a 0x7a47278198843b)) (q (w 0x3e9e381873f0426 0x3d02777c3051ddd 0x1c027a0c3bb07d6 0x13e401e8fa9814a) (w 0x3e5e7cb88aa9f57 0x3eb63f58b091179 0x23ca7d7c6d10b95 0x1ea7d8c0cd027a))) (q (q (w 0x10a43654fb383ea 0x3ede70984d11f6b 0x13427d7c5c11f5d 0x41a7dcc19d07d6) (w 0x3db40798e4f024e 0x134437d8413082a 0x364381871f096a 0x3e3c3ed40f381b6)) (q (w 0x3ef617286889f77 0xb9c0834fbf853e 0xa6c1ba8689025e 0xfa47b78093053a) (w 0x6c403d84d107d6 0x3ee40a081c90396 0x1c0c392871f0e2a 0x3e2a7dcc7090e5e))))) (q (q (q (q (w 0xa6c3448be90d5e 0x13441f583951ede 0xeec3c28fb90e5e 0x13e451183b50e12) (w 0x3e5c44280d901b6 0x4bc0834fc1896a 0x84c0e181c51f87 0x1a2417386af0e7e)) (q (w 0x3e2c7b781570536 0x3f0426883eb072a 0xed41dd87851f72 0x1c7c25a84f91446) (w 0x1c2439787030e4a 0x3e5c44280db01b2 0x10ac0e480f2838b 0xcd437d81970e7e))) (q (q (w 0x3d1c268829d0672 0x36c06c8703096a 0x221425a84f91f76 0x134420986fa81e7) (w 0x3641128e4f1eda 0x22ac0e280f301b6 0x221425a84f91446 0x41a079c0dd1f2e)) (q (w 0x9746ff829f05c6 0x57c727808f0426 0x104c2158e371eda 0x3eea0e2c7030df6) (w 0x37606e8a2301e6 0x12d45f386a701fd 0x57c18d8f8881e7 0x7142098f3d1f6e)))) (q (q (q (w 0x13440798e830df6 0x13e451188ab01ba 0x1cbc3858771096a 0x221406d80d90e12) (w 0x1a0436140dd9f2e 0x22ac06480dc81ff 0x71610e883281bb 0xb8e01e801d1f51)) (q (w 0x1c7e7c388df1185 0x3db42d081291c9d 0x363437d8413084a 0x13e400e803d05c6) (w 0x12d444280a509a2 0x37651188ab01ba 0x2c72171c0490301 0x183c47a82fb1172))) (q (q (w 0xe541de8f8a8b43 0x25c417588fc8e4b 0x2b1410e81db161e 0x11b456848b98d66) (w 0x37fe01c8f5c9b1b 0x13f401d80350331 0x1c0c3d04dff9bfe 0x3d76214866a8f43)) (q (w 0x1fb27b6c9a9084a 0xa46bf4f7d9efa 0x2cf47ae84189aff 0x3e1e1a98b349ebb) (w 0x9e27c4cb95102d 0x13f27c5c13b062a 0x57c71b4f9781b2 0x1b8c2ee4fb98546))))))) (q (q (q (q (q (q (w 0x3ee27e0c15f1d22 0x18ec3794fb989ee 0x1645f48c0e9f8b 0x303e4d4874d11f2) (w 0x66c3cf82110e0d 0x353c01a803b0c16 0x1134224845309fa 0x18ec2f24c0f981e)) (q (w 0xd4c37a4fc78b82 0x1b2c2148c0e9f93 0x303e25a8ba317ce 0x3f2e1de805907e9) (w 0x13f456b83eb1eb5 0x1b7c3138fa29eb7 0x3f360e6819c9f47 0x3dbc1ce87630e5d))) (q (q (w 0x13f401a803b07ee 0x3f3e000844d0892 0x1647b7803b09f9 0x1d344d4872f077a) (w 0x3d6a7e8c0011f9e 0x3d6e052872f0e6e 0x12d43808f4109f9 0x302c4114f41803a)) (q (w 0x1fb43f5880d172a 0x3f4e7a086fa901b 0x1f8c7a383331509 0x203411387ed0d66) (w 0x2022406c7eb0aca 0x3f5640a88071f0e 0x3f545c8cb910fb5 0x2fc2b287eb101a)))) (q (q (q (w 0x1d347ad8f40901b 0x12d400e83951fa2 0x13447cc8f6d1eb7 0x3d6c4d44f6d844e) (w 0x1a2c2e24fd5803a 0x1f9c7ebc60f113e 0x32da7edc3931fb3 0x19c42e286450d16)) (q (w 0x1f74210860f0942 0xe4c7ed854f0fce 0x15cc7ea84231eb6 0x203476d87e30ae2) (w 0x15c425a8f6d0fae 0x1f5a406c80d0ae6 0x1fac05f880d1722 0x20364558a2301ba))) (q (q (w 0x159440a8b95100d 0x10944c84cb78ada 0x159c2b58fd51eb7 0x32dc5c884b509a2) (w 0x22ac40687eb017e 0x2a52406ca2301ba 0x1acc7144b918c4a 0x3db63248970996f)) (q (w 0x227c4358fdb92fe 0x17127eec6b30dae 0x21dc2e08fdf8c1e 0x3cfa7f0cfdd10e2) (w 0x114c54a8fe1044e 0x16da7f1c565089a 0x3645a24fe58936 0x22f47ed8830968b))))) (q (q (q (q (w 0x3aa45a24fdb9192 0x5c0cc4fe784be 0x3fa670a870b003e 0x20427f5c2271e8d) (w 0x3fb640a880f1f8e 0x3fbe00e87251c6d 0x3dba7f8c01307f1 0x3fd60ae8ff38072)) (q (w 0x36c0ae8ff309f9 0x54a7f9c7290dfe 0x288c3eb4ff78c3a 0x3fee113866a9ff3) (w 0x3ff61f48ad71fba 0x3fa43b3815f078d 0xe74398875d1fea 0x3ff27a7c4151e9e))) (q (q (w 0x3ff635986d30c02 0x8741488faf10d5 0x2fa47f5819d0272 0x3dbc12a825d052e) (w 0x1c243bd87270d12 0xe4c05f870b0dfa 0xef47fe80c3003a 0x3ebe1f584b515ae)) (q (w 0x19ac0ce86011dd5 0x3f7c43b4eeb844e 0x3ebc43885c11dd6 0x3d3c1f48ad707d6) (w 0xe4c2b284b509ee 0x3faa775c533003a 0x1dec7ee86890532 0x1a1447586f69f5f)))) (q (q (q (w 0x57c54a85db0c4a 0x310e6218b1e9fbb 0x4e414886d10b99 0x97414d8be9032e) (w 0x1dec7d7868904aa 0x1c2c1c980bf1fba 0x159400e80a50e12 0x12d427e80db01ba)) (q (w 0x3742998eeb0fda 0xe541e34eeb9446 0x13f40af8e0f1f5f 0x1db400280d91c2a) (w 0x15dc3c4878d1fe6 0x288c06e84b51dd6 0x153c2104eeb803a 0x3f8c3f18fdf8aae))) (q (q (w 0x22ac1c98eeb088a 0x13447fc80dd101a 0x5743854eeb896a 0xcec5a28f6b054a) (w 0x84410d8e789ed7 0x3fac38187091e8e 0x3fcc3d38f6b01b6 0xcec5a284b5003a)) (q (w 0x12d473cc4d11d66 0x5547e34eb39156 0x3acc77587ea9ed7 0x3ace06e8a23101a) (w 0x1f944b886470841 0x1fb43f18eeb8aae 0x19927f0cfed1fc2 0x1cfc7f08fa51f9a)))))) (q (q (q (q (q (w 0x9740aa81571c32 0x1dec39386891ede 0xfac38587030dfa 0x14cc7a783bd07d2) (w 0x1e243d385770a5e 0xe4c2b284b51fe6 0x3d621f4c01d0186 0x2b5c70a80071e9e)) (q (w 0x13dc1f4815f0786 0x1c7a1f4c01d096a 0x41a332c6b31dd6 0x65c0a081cb0392) (w 0x1f8c09786651f4a 0x97414d8f6f00ba 0x14cc29a86fb0d12 0x1c9c2bb84150a5e))) (q (q (w 0x1bf439187890ef6 0x36c7f9870b0e06 0xfa427e8fdd014a 0x1fb400e8565096a) (w 0xfa665b88088397 0x3f6a29ac5570841 0x3f743f183e91fbe 0x1fb40e58445089a)) (q (w 0x22d464c41cb8aca 0x7045c543e9901e 0x9743958b9d0426 0x36cc6ff8ff51e7a) (w 0x3fcc3b48fef0e4a 0x1d32332c01d096a 0x3f9c3c2876f1f5e 0x15c425a8665000a)))) (q (q (q (w 0x3e9238fc4f70ae6 0x3cf412e88b58e56 0x1c943b48db31fea 0x7425a8ff31fde) (w 0x1d343038662996f 0x1e143bc873f1f4a 0x3f9c0ab86e3067e 0x1c7c65b8e15168a)) (q (w 0x72c2b98571096a 0x72c268471f9156 0x37451188ab1d66 0x72e25a86c1101a) (w 0x19ac7d1825d1f49 0x2e341094eeb8cc2 0x2e363818e4f031a 0x3e9c10981c31f85))) (q (q (w 0xa6c34486ad05ce 0x1c0c70d8b8d1ede 0x1bf439380070e42 0x25408181d09eb3) (w 0x55c0c5807b0e86 0x1a2435686e1053e 0x2eac0e240958e12 0x95414d81970272)) (q (w 0x41c049812e8317 0x224c0ab81c900f6 0x1ab4173819d0336 0x3d640c58689012a) (w 0xe54214842b1dd6 0xe4c05f8419084a 0x1c8438487030e16 0x1ee00e80a5000e))))) (q (q (q (q (w 0x106421284291dd5 0x1c8c3bd807b07d2 0x1c2c38187090e26 0x13f405280db1fe6) (w 0x3b6c1c9801d0e3e 0x288c40688ab096a 0x15cc2b886c11d66 0x2a5203dc0dd0396)) (q (w 0x9547dc829f0dc6 0x4e40e283250522 0x10a45c68eeb032e 0x12d420c8425072a) (w 0x15cc2b880bf1d66 0x1c0c7f483930396 0x1bf43938f6f0e12 0x1ec0af8e15156a))) (q (q (w 0x37451188ab003a 0x288c3eb86c1101a 0x3efa03dc4b509a2 0x62c344409384ba) (w 0x393c04987870426 0x1c0c38586c11ede 0x672049c6fd0e4e 0x41c0948e4f0462)) (q (w 0xb9c0d982e10282 0x55c14d86890f0e 0x1c8438586c10126 0x1e37e8727000e) (w 0x198433581ed0c71 0xe54214842b000e 0x1dec20c84fd084a 0x15b42b5870b1fde)))) (q (q (q (w 0x2fc06e807b0ace 0x3fcc3d387490726 0x288c360880d003a 0x32dc3324007896a) (w 0x12d400380db09fa 0x15ac360880d1446 0x1e06e807b0ace 0x24e4048b5b1029)) (q (w 0x1d6404acbaf0d11 0x62e3b487710f06 0xe547d08fbd0d61 0x13f40ab818b078e) (w 0x3640538e15168a 0x12d40498007000a 0x1b0440685651446 0x1ec2b3856d0ad6))) (q (q (w 0x7dc14f400781ba 0x2a542ed86370d0a 0x3a54727418b82be 0x15ac20c8425072a) (w 0x3fa406e807b0ace 0x2ad437e87271ede 0x740af8a231c2a 0x134400386c1101a)) (q (w 0x1e25a84d3096a 0x1c2c0958f630831 0xdc479e41c5803a 0xa9421283950b4e) (w 0x36c0ae8fd109fa 0x12d47f98769038a 0x15ac360880d1446 0x1ec00380dd0ace)))))))) (q (q (q (q (q (q (q (w 0x1e5434441cb803a 0xe5435841d18f06 0xcd40e88769078e 0x3640538b4509fa) (w 0x203425a81cb000a 0x159c2b6856b0d82 0x134400380dd00f6 0x72e25a84d3096a)) (q (w 0x3dbc21283ef0df5 0x4ac39384d10b4e 0x2ad42698bcb0dfa 0x1c0e5815f1c2a) (w 0x12d4360880d00f6 0x2545a240079446 0x3fa43858157014e 0x3f4403dc759003a))) (q (q (w 0x15ac20c8e770ef2 0x169a04ac5670ada 0x74636581cb8206 0x1c21284290fd6) (w 0x288c06e84b5012a 0x109421481d0812b 0x2544068fd503a3 0x3742b3856b1446)) (q (w 0x84e0e68140812b 0x25625a809509a1 0x16fc34482df04c1 0x2f9c10987270e5a) (w 0x20347ea85331d8e 0x3f3c6ff8005003a 0x8c625a80dd1446 0x13f434483eb1f09)))) (q (q (q (w 0x12d47a080a5014e 0x1a22130c01d1446 0xe74053875d0b7e 0x3f5429982611c26) (w 0x7451180dd096a 0x3ea47a440a78462 0x7406e8231014e 0xd47b740a7896a)) (q (w 0x3cf427e803b0463 0x13f2130cdff1c36 0x1db41308fa9078e 0x15dc3c4878d0e52) (w 0x10541ca8429135a 0x37425a80a70826 0x29e00e880d1446 0x29a16fc2bd0fb1))) (q (q (w 0x85433540a7812a 0x1342170c6610c72 0x3d3a053c4b5014e 0x36c7e884fd077a) (w 0xb9e51180dd096a 0x20cc31d84a7187d 0xdc641b88310f86 0x1b0c5f381cf0c15)) (q (w 0xfae09a8dea87d3 0x3e941708213032d 0xa6c7b783ef07d2 0x97406e85331446) (w 0x1b240e68d508537 0x3dbc0ab87430636 0x97414d84fd1ee2 0x106439385330d12))))) (q (q (q (q (w 0x1bec3d28f770ef6 0x1c2c38186fd0e12 0x3fcc3d380dd05ce 0xfaa14dc4b51446) (w 0xdc43f387bd0a52 0x2e047d242e18fc6 0x22fc02e82e11e7e 0x3f3c38186fb07ce)) (q (w 0x133c061829b0ae6 0x288c34c84b509e2 0x29c04a80dd0aca 0xa6e00387eb003a) (w 0x1e0c3b6826100f5 0x1e243c687930e52 0x1faa03dc01d0aee 0xe54214807b135a))) (q (q (w 0x12d414d8413082a 0x2540038a2301ba 0x1ee25a84d1014e 0x182a04ac6a916f9) (w 0x19f436186c70636 0x1643cf8ba71396 0x1cf43858ad70776 0x30c0e884191352)) (q (w 0x7406e85670ad6 0x65a053c4b509a2 0xa4c1c38139041e 0x1fac053807a83a3) (w 0x8c427e40a7800e 0x1ca437f83c302c2 0x1f645cc87e68463 0x98606e85650fda)))) (q (q (q (w 0x74214dc1350fc5 0x2e0430282fb1666 0x15dc1308ec717ce 0x8c43c480bf01ba) (w 0x12d451180c30192 0x74614d8b4d05be 0x11347e78fa909f9 0x7443ed42318826)) (q (w 0x134411880a700f6 0x12d406e8a230192 0x3f520e8ca230fae 0x15c42b986a51e36) (w 0x37425a84d103a2 0x18ac1a241d19446 0x1a140c58b81053e 0x57c54a85db08a6))) (q (q (w 0xeec7a785768317 0x1d44053818b089a 0x3ddc7f987a70f12 0x2f2c26880dd0e16) (w 0x57c70a8ab51446 0x1fac25a81d100f6 0x83c1c34007800e 0x1e00388aa80f7)) (q (w 0x303a053c0e70571 0x4ac18981c51976 0x3742b3856b0186 0x12d4268801d000e) (w 0x10a47e88fd28317 0xc4c2688be70d96 0x37425a80c30192 0x65a0e8c0071446)))))) (q (q (q (q (q (w 0x2fa41098f47053a 0x1bf438484fd0e4e 0x1a042bb8db3089a 0x2f9c36386cb0f12) (w 0x3245c083131fe6 0x288c06e84b50186 0x62e0e8818b000e 0x12d40c58e7903a1)) (q (w 0x62e0038a2301ba 0x22aa0e8c3390e85 0x3f440e2418b8316 0x134c26884250186) (w 0x288c25a812b0b4e 0x3acc06e85670ad6 0x1f62003c0070316 0x2b6c4bf40dd9732))) (q (q (w 0x1c3ea418b9cfe 0x8c612b8db2838b 0x9862d38b711cb5 0xbec1478ac30d95) (w 0xb24673814905c3 0x12d426882e78726 0x1fac1b8c0bf038a 0x32c3eb43e99156)) (q (w 0xfa645583e907d7 0x1732215cdaf1ca1 0x2052299c1450c26 0xb8414945bf8196) (w 0xfa61f487da85c3 0x26aa170c14905c1 0xd74587466586ca 0x1b040658f8e8d63)))) (q (q (q (w 0x19821f4c3e91156 0xc7447846c98852 0xd2447846e19f1a 0x2c921a4c3910716) (w 0xd2418f8b0911e2 0xfa61f487da8693 0x25fc389c3671995 0x1c865ee8c428e3f)) (q (w 0xbe2396c61d11c9 0x26ac0de82690212 0x1c0c06d8b9c8f07 0x1e1e19c8b4506f2) (w 0x10aa3c4ccbb0e85 0xc3411880c504ae 0x1c3ec87eb0fae 0x1e22215c4b51156))) (q (q (w 0x3b4c2e647899746 0x1b1c30086810f1b 0x1e1e3c387888f27 0x1e241bd81eb06ed) (w 0x1e5618686ca8f13 0x1fac3ec812b0f0d 0x159c2b58e770e9a 0x1e1e25a84d1003a)) (q (w 0x2fc1c982e10fd5 0x71445584b509a2 0x2036340827285c3 0x10ae1f482e10855) (w 0x140e3eb85030fd5 0x26ae1b286f50d46 0xfa42b282e10856 0x13447ad878685c3))))) (q (q (q (q (w 0x10ae1f488ab096a 0x20123c3c2bf0389 0x1c3c382e11b06 0xb8621588ab017e) (w 0xfa42b289ab0fd9 0xe72170c2e10856 0x1e24093805f117e 0x1bf438487650e1e)) (q (w 0x10ae06d83130e16 0x12d426884291349 0x13f4052842a8f13 0x741f48007089a) (w 0x10ae45584b509a2 0x10ac707831317cd 0x1e241f482e10fb2 0xf0c7b942e187d2))) (q (q (w 0xb8617087ea8857 0x9cc72881c106e9 0xbf418487428f13 0x26966c181c4917f) (w 0xb8617088ab017e 0x1e324d5c1390b99 0x1a043ca830d0c02 0x13441c985030fae)) (q (w 0x140e17084b507d2 0x204a3c6c80d0d8d 0x12d428182e1136a 0x191c29a8da485c3) (w 0x140e4b88b350c92 0x38dc01f8a211669 0x140e35985028a6b 0x134c00e812b04c1)))) (q (q (q (w 0x159c2b584b509a2 0x10ac29a426187d2 0x134c00e85650e4a 0xb841f484b509a2) (w 0x1bea215c4f70fda 0x140c3f283c315ae 0x13dc21584150a5e 0x743f682e10aca)) (q (w 0x1f8c25a84d109a6 0x25c43268b1e8857 0x1b542ab861d0842 0x108229ac6b3117a) (w 0xd9c59a47258c36 0x15dc297853512fe 0x13f406d87030f16 0x1f8c00e85650856))) (q (q (w 0x1f9c13080c30fda 0x5242688393043a 0x1f6426982e1038a 0x1e843064261896a) (w 0x13f4330822301b6 0x113422484531e7e 0x1f9c06182610826 0x134400e8393043a)) (q (w 0x12d43ec814909a6 0x71417086c107d2 0x14c4502818a84c3 0x1fb435988ab017e) (w 0x9843c38263038a 0x13f20c5c2e10aca 0x4140484261877a 0x29041158fb306f6))))))) (q (q (q (q (q (q (w 0x10ae1b38cce85c3 0x134a298c3670ded 0x62e25a818b07d6 0x1bda2bbc3671c3d) (w 0x10ac58f478b8c4a 0x288606d82608f43 0x29062d384830f79 0x39ca38fc71f1179)) (q (w 0x2dac3694ab58292 0x2c960a48d369587 0x2dae11b82430379 0x1c9c09f4b7d8352) (w 0x2eae7be87ea971b 0x1f643f58f870fb5 0x1fc47c387f2975f 0xd6c0de4bdd9006))) (q (q (w 0x8fc3c14c0f86c2 0x1e0e1a983890466 0x22ac26880bf05cd 0x12d43eb87db1f76) (w 0x318c1f442e7838a 0x8044bf43e98316 0x125c72b86d50cf6 0x16447304c3f8c2a)) (q (w 0x32de0ed86da9887 0x1f62667c97f0dad 0x239c3ec4ce79b06 0x1f5c0c5888501ae) (w 0x37ae353853891cf 0x239c3eb87870fb1 0x3a0c21486fa8f0f 0x32418980f30d96)))) (q (q (q (w 0x12d427c84d309a2 0x1e1c44280db01b2 0x1ef2079c18b05ce 0x494099837b0456) (w 0x233445e87a105f6 0xfe2473c7e70b16 0x1c843f34e1388da 0x1ef2390c6b30b16)) (q (w 0xb86092813305c2 0xb84215897f0a69 0x1f9422283bb00c6 0x153c2ab85030842) (w 0x1c44390865711ce 0x32438186ff0e2a 0x162c00384b509a6 0x35c07987eb0fae))) (q (q (w 0x12d427c80db01b2 0x1e1c3f182e7110a 0x18e51183e90316 0x3ce2c3857d0e49) (w 0x62e31d82430ce5 0x1fb2170c62b0cd1 0x98c6bd406380c6 0xce410b837885cf)) (q (w 0x35ec34987aa87d3 0x14d60f781688857 0x1faa38ace15168a 0x24c2390c7db1f36) (w 0x15b42d187878206 0x23c41a5838891cf 0xa3414982650286 0x238447387eb064a))))) (q (q (q (q (w 0x1c05f87d70fb6 0x12d42698063038a 0x71405f8ce691cf 0x22ac1b887da99cf) (w 0x35ee34982b286e3 0x23821b8c3710fad 0x1faa70dc7d7000e 0x2ada70fc29b0dc2)) (q (w 0x387a72bc24d1b1e 0xdc60e288e706e2 0x1f6a473c173014d 0xdc670d87d706e2) (w 0xd2270dc2f90379 0x23c40d74e1f826a 0x179272dc149063a 0x8fc1a54e7393d6))) (q (q (w 0xc7c4788afe9cf3 0xe6c2684e83864e 0x5a439987410dfe 0xa942ea81f3007e) (w 0x3a5625a84fd1146 0x3fc2740c3991d01 0xf1c31a84d508ee 0x1bfc3b787af0736)) (q (w 0x1ccc39b87390e82 0x113c2ea81f302d2 0x3643758ead0d56 0xf4003833b11d2) (w 0x18c44284b509f2 0x1cde4d287d88737 0x15cc2b880071d29 0x1e031833b168a)))) (q (q (q (w 0x2d147bb80c90e15 0x1cdc00380db0676 0x1ce6455806306e2 0x17043f38b730fc9) (w 0x10a40a485c9043a 0x743858419084a 0x71425a84d10726 0xcec5a285730ae2)) (q (w 0x1ce43f5806301b6 0x221639b8371000e 0x17043f38b6d0fc9 0x5242e4821d0b7a) (w 0x1fac44284d50726 0x1cdc00384f70e72 0x18c0e28371096a 0x18e05f88aa800f))) (q (q (w 0x18bc3734007800e 0x13f401a83f4838b 0x19f444c4737877a 0x339c45547399c06) (w 0x1e1b880070736 0xdc66cd8a8b1c8d 0x9ca003c0070fad 0x3c4c586439b839a)) (q (w 0x269624785b6910b 0x33325b6c62f0cc5 0x1eac2f28a8b06c2 0x286639d8a18999b) (w 0x10aa673cfd90fd5 0x288c003442b921e 0x243e611838c800f 0x2ba274aca8b0bc9)))))) (q (q (q (q (q (w 0x25fc52e4ae98aca 0x5145064a5d851a 0x3b4e31f85e49d67 0x19da775c5891349) (w 0x1c3f44f3d8c8a 0x3d2621383f09e83 0x2cfa7a7c4370761 0x171a59fc28b0c02)) (q (w 0x3d6e2e48f5993da 0x27b27b1c1c10cc5 0x27b62e485c7005e 0xa34149826511d9) (w 0x18ac0b185d891db 0x3a5e3018e969ee7 0x2b827bbc3130fd5 0xd6437a4f7d841e))) (q (q (w 0x3e360f986e69f0b 0x2c7a7c7c3b112f9 0x8dc55b4c17982e 0xe8c2e64f9b8c86) (w 0x170468a4fa18c22 0x3ebe1af8b6a9f4f 0x10f47d9c53b0ab5 0x3ef630e834a9f73)) (q (w 0x27be18689ef18b9 0x17927dfc21716d9 0x18942f44fc3966e 0x3f3e32383de9f9b) (w 0x3f460908db10df1 0x3f4e0a583a90b99 0x3f5631383bb14d9 0x380a7eccce31049)))) (q (q (q (w 0x2a1c0074fdb8cfa 0x3f8e0f78b769fc3 0x2b62779cef30c15 0x18947014fe78c4a) (w 0x3fb62318e849fd3 0xaea6dacdb50b3d 0x126c2dd4fef86c2 0x3fce24b867a9fe3)) (q (w 0x3fd602983b30815 0x1f627fec5270d35 0xf044ba4fff9a86 0xecc7e643c38786) (w 0x4006040809e9f9b 0x742801c3df0bd5 0x1a2c68a41d1866a 0x8cc4825005913e))) (q (q (w 0x9a476981bca00f 0x402660782bb0d26 0x123c805c49b0841 0x227c3d886b5201b) (w 0x387e1618e1e8f63 0xb0c1a486b30f05 0x3db42a78da48f07 0x140e3598b350a06)) (q (w 0x61c46cc8d90d39 0x39e41c54f6d8d32 0x30066008c949cf3 0xe42807c2fb1559) (w 0x39e609a8e831cf2 0x3d32741c13d1ed1 0x3f0427c4f4d81b6 0x3f060fe89049ed3))))) (q (q (q (q (w 0x1082808c20f0339 0x40560de90138c96 0x2b9280bc2c50d39 0x1f6280cc4fb01ae) (w 0x11fc568501ba02e 0x407e67886f4a03b 0x1acc37984671669 0x408e6ac87d6a043)) (q (w 0x1b747dd50259446 0x1acc5c886f2a04f 0x40943ed4b918776 0x32066408c32a053) (w 0x2aec1c7831f1671 0xae255dc3510262 0x3e2c3cd502b840e 0x25fc3968b1ea05b))) (q (q (w 0x1942396cb3506ce 0x185c1a6502f840e 0x40ce0378234a063 0x2ed636a8bb50711) (w 0x37e281ac63d0cf1 0xc46ca83b1064e 0x170430785c50b8e 0x3d068148f40a06f)) (q (w 0x3fde2e28ff70b91 0x18ec6df90310ce5 0x5442e4503198e2 0x1342f350398752) (w 0x40f66fc83b0a077 0x40a43f4503f82a2 0x410631e8420a053 0x91c56286730d6a)))) (q (q (q (w 0x17141d18d95064e 0x1f9c2e0860f0b8e 0xe326cac7d50bf6 0xc9c1a550439612) (w 0x1084245867aa08b 0x171435a8c230746 0x2c2431f8920a08f 0x41266048c229243)) (q (w 0x411a825cb150fe9 0x183c5628c090d16 0x20142fd8876a08f 0x413e6118920a09b) (w 0x33c45848649143d 0x414e32485e4a0a3 0x171c2e2903f1015 0x133c2e0860f208e))) (q (q (w 0x17ec3f350559446 0x17ec3f750578faa 0x415482b50599022 0x416282ad0291e82) (w 0x415418f8325209e 0x413e51190291e82 0x69a82ac1491f4d 0x52475988f113d6)) (q (w 0x1f5c47085c1063a 0x1f948278a23030e 0x3ee67dc88e4a09f 0x171c2e28325207d) (w 0x1ffc2e0860f206e 0x40f42e2503f9772 0x170468a860f0296 0x40fc3f287e7099e)))))))))) (q (q (q (q (q (q (w 0x133c1f385ff0bf2 0x1f9c1268920a07b 0x17e481f903d0fca 0x133c82783e70bfe) (w 0x21aa490d0291e82 0x283a7a0c7fd0bf6 0x57c7904a0f817e 0x1f7482387e6a07b)) (q (w 0x40a400385ed207f 0x32c4f8504f9242 0x413c1928ff8a0b3 0x2b143458978a09f) (w 0x17cc003505b8c1e 0x2486490904f2052 0x102274ace950bcd 0x1284733502980a6))) (q (q (w 0x401e803838ca09f 0x4176339863f1611 0x62a490c9210fb5 0x27ac829418b8c2e) (w 0xe8c4c45053837a 0x40d624590349313 0x1b6c82fc6170379 0x1b5c34586b717da)) (q (w 0x418e1af81bca0c3 0x419630b81d50ce5 0x19ca66ac63d19a9 0x1914338506783f6) (w 0x419e1039066a0d3 0x32ae0cb8c0f1955 0x171c20281d30cf5 0x170464c84059d4a)))) (q (q (q (w 0x170464c869b1bfa 0x101620285c49bfb 0x41ae75281d30b8d 0x233a836c1551f99) (w 0x2fb40de48cf86be 0x379a837c68b0d6e 0x1a2c2e285c71bf2 0x176a838c60f158a)) (q (w 0x1a8c60050738b7a 0x4ac1bd4c018d16 0x287e3288a1ea0eb 0x41de24485890b61) (w 0x1b5a83ccc0f0eb5 0x16442104b2b9656 0x41f619d8e90a0f7 0x41fe369868b1d49))) (q (q (w 0x2b9a840ccc91241 0xcf43cd50838be2 0x420445d869aa10b 0x421e7418272a103) (w 0x17f465686251a9d 0xccc748508988fa 0x3ff62678ffca117 0xcaa50fd021143d)) (q (w 0x40847c1508d85d6 0x3fbe0bc8fee9f07 0x24847c3b11fed 0x187465b8a0ca123) (w 0x424e02c89ca996f 0x89c84ac5fd1ca9 0x426623b83f0a12f 0x3ea284dc217117d))))) (q (q (q (q (w 0x1924548509d877a 0x3b563148ed4a13f 0x1332850c13b04e5 0xbe42a3c0bb0a8e) (w 0x66a17cc2691336 0x189451b50a380b2 0x2141059002a14b 0xac5af40858112)) (q (w 0x2d7e28c8e308113 0x2aaa708c58d1c21 0x144c7584aab84c6 0xb9e15f82e69c63) (w 0x2b9a605c5971815 0x17d47494ae78bda 0x396e1648e5a9d63 0xd22370c2c90dc1))) (q (q (w 0x81404243498586 0x38060b18e00810b 0x3dc238ac0050e29 0xc6473e4f718072) (w 0x99462384209cfb 0x25fc0de8b650dae 0xcc432386490d66 0x3fe42e08dbb0fda)) (q (w 0x2b741b28ca8988f 0x3fe43f682630582 0x15943964add988e 0x10844bf8b64a007) (w 0x429e2cc859106ce 0xe8c5b282830b99 0x285439650a98c36 0x1f8a855c9210256)))) (q (q (q (w 0x1fb43ee90ab12de 0xd7c60650ab9ff2 0x42be2c5872ca15b 0x2084858d00310fd) (w 0x429c39650b3896a 0x42cc3f285f71722 0x42c43fe4b918fda 0x2b743f690ab1722)) (q (w 0x2b767fc84b5188e 0x2e463078d1d1589 0x2b72623c3a30841 0xa0c64b5081a102) (w 0x133c34e860f20e2 0x177c3ec50a787ce 0x42c602d870aa157 0x25d623b805b12e9))) (q (q (w 0x4e47fd83ef0339 0xe4c2e285c90c02 0x41ca859c2270bfa 0x171c0af83bb0bee) (w 0x183c83882830fca 0xf9c26790a70d3a 0x42cc26b5073a156 0x41cc49085c10fce)) (q (w 0x1f9c57987e4a14f 0x41ce8559073214e 0x429e2fe85f710d5 0x2b7484090730fa9) (w 0x1adc82f4add9ff2 0x345282fc6d70db6 0x244c7fc50738292 0x3f7c4604add95ba)))))) (q (q (q (q (w 0x363e6c78670a103 0x3332534c2c514d1 0x1a3c15d4ccd82ea 0x356c7d786f6a167) (w 0x189c71b4faf8c82 0x73c3314e378c5a 0x2b7656e87e8a16b 0x25fa3d4c7a90c69)) (q (w 0x126c6fc86710c7e 0x325c2e281510762 0xfd285bc60f0b82 0x25d62fe83f112ea) (w 0x1fb24edc9db0c71 0x42ee09590b9946a 0x4ac67f50bd8fc6 0x248285fc7ed19ff))) (q (q (w 0x190c6fb50bda17a 0x1a6c60685cd0a4e 0x2b1434e83210506 0x37de35984cf0c1e) (w 0x1a7439690a91885 0x1f9c09589570fba 0x24842788df72006 0x1cb63f490bd1ff2)) (q (w 0x156c0fe853b0ded 0x227c3078c3f0ce6 0x1acc562897f0c86 0x17043238330987f) (w 0x1cb639687e29bef 0x1f9a801c4910b6d 0x25bc3ee4feb9fd6 0x16b48348420a153)))) (q (q (q (w 0x1a6c44f854f0aae 0x25fc14185c70d16 0x3fac30790710d3a 0x1f5419d90a907ce) (w 0x2b7426790ab0fda 0x3fae7fc89210e5a 0x3faa854c227032d 0x1cb63968ff9215e)) (q (w 0x1fa27f5c3b32051 0x1294819472d8e5a 0x2b761f58adca067 0x2b722b1c12d0ac5) (w 0x1cb63f4872d1226 0x2b763fd85f510c5 0x1f54855c5f50fc9 0x43066648adca17b))) (q (q (w 0x430e2f685f50ffd 0x431640285f510e1 0x323e58a8c8f2095 0x2554756906d0dd5) (w 0x16fc48a504b8ada 0x183c2e085c50726 0x431e66a84208b7f 0x10bc1d850c98d6a)) (w 0x190c33843fb87f6 0x30fc56284a112fe 0x61fc60f0d66 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(16,62871669684270893737582734),(49,9999933525),(61,7121298999747529670705),(66,8523413693230765957263),(68,13221855373),(69,113260906021007),(73,9335052399378812108852),(74,563003834994483255),(83,855785096552431751),(92,100067639189659),(94,968371786755506323),(106,14228299911),(110,9408924967160811790390),(121,1148557009107034335),(127,8389492787),(194,1035932930072174726),(197,9408979020804250771625),(213,8523224525001905701000),(218,220455974060076),(226,572024230469156911),(229,53331683155989),(232,1819489987813892140),(248,30239925592079),(265,1315111018065862660),(270,139104395755684),(280,391858251249393671),(282,7674633757517434462344),(295,8892199942722308800657),(304,391858252457099271),(317,1121523314164293729),(333,12953329760),(367,106115288703030),(368,4169432591649823129647),(369,1035923583082487951),(371,1040432131384615062),(378,1148524020133961878),(379,124258908332187),(380,619038331847659695132846284983),(398,106115422920873),(406,138551351550132),(408,1148554810150936802),(419,4648863265240792809516),(420,1139516820879122592),(421,12953575596),(422,140200686117036),(430,140200551833772),(440,9372026980360896495785),(461,490925348289396781),(481,31133160660864922755940356),(489,8191327264457543311495),(500,508942495712141344),(501,12080291861),(509,954878033323925636),(514,72846488512917024972112040),(519,972891882211819653),(524,224306412503116),(533,69822882502625414171771012),(552,38387453479846891496267846),(554,968384434159108228),(555,572019280922140745),(557,1013430876934627488),(599,1080987069898621072),(600,972895730300788883),(607,14757823148216879308818),(626,66801010733996155004666020),(641,1148557008704381150),(664,140203706269871),(665,132504305901737),(666,10847144917140509089798),(667,1040449725718405270),(675,117661972979867),(676,139105066508434),(686,138553499295956),(689,436900845800923153),(699,1148555359436914863),(720,9335137989766662234132),(729,8302025743298780012704),(735,628950013407434878950484664405),(745,4095641109555126394930),(751,16711606453),(818,9408668240540165546134),(856,1148550411030290604),(868,4169459613797343404101),(880,1139516820744904864),(893,2804229396311381688324),(894,213856219611140),(895,216055242866692),(896,243207025469734916),(897,218254266122244),(898,5704671252),(899,213858904293420),(900,222652312633348),(901,224851335888900),(902,7748447747163028619411),(905,140203907596463),(906,10847144930335655264275),(908,3252503),(909,25994192765705135744663556),(910,3350807),(911,9408979020803647176885),(912,666600918867165236),(914,139104127500494),(916,3219749),(917,3252517),(918,139096274690133),(920,3350821),(922,3252519),(923,3837314625584044212231),(924,314470926191642830306598789182),(925,216057927548972),(926,213861052039244),(927,217707194990636),(928,216060075294796),(929,222105241501740),(930,224854020571180),(931,167679415926828),(934,222657145061452),(935,3187007),(940,3350847),(941,8523251547150365327510),(943,3219781),(944,3252549),(945,3318085),(947,3187015),(949,30830929165428868883472390),(950,3285319),(951,3318087),(953,14942268070955837972498),(954,14647120165776485146642),(955,217709342736460),(956,26643054691),(957,27381252195),(958,33853465129440271045066768),(960,3318097),(961,9408978994413086105769),(962,27112816739),(963,69827377242133),(964,160950945671151469604966121478),(965,140202632265839),(966,68723503702052),(967,3318111),(968,508946894631018513),(969,882774253756710965),(970,68726725025845),(971,65289853454939626171441202),(972,9335065928324669931654),(973,18135842856281025699545094),(974,1085491219550249096),(976,1148539962314195094),(980,12064675088394053337134),(981,1040455772025577641),(984,76473450434699698627838121),(985,132507124900045),(986,1139548160584810669),(987,9408668240540568223894),(988,972894627433177157),(989,1148550411970207920),(994,8855337954475728314409),(1030,67623992074276),(1087,463922444504809545),(1088,855785096552554646),(1089,69827377741886),(1090,14905541237436853002284),(1091,8255086660),(1092,68726725189700),(1093,69825297276990),(1094,9408812373322977894598),(1095,3837386676579804168214),(1096,463922444504735766),(1097,2576009637332894140240437096529924),(1098,131401304367238),(1099,130857387319462),(1100,572024230469492798),(1101,7859263343236157448361),(1102,140203706269907),(1103,139105000104156),(1104,139104395952347),(1105,572017629976780822),(1106,51682885394454),(1107,34088551882774),(1108,140204713017564),(1109,5839167508),(1110,1013428127551529110),(1111,7969952822025367494789),(1112,119859049816219),(1113,120954735788144),(1114,1319616817119240233),(1115,119305065365576),(1116,1148557009375445188),(1117,119305065463880),(1118,140204712886460),(1119,1819489987679658030),(1120,140204713058524),(1121,8117432152838212812864),(1122,8117324066447155920936),(1123,192970331111500),(1124,1148557007965921461),(1125,990891432280555584),(1126,1148557007965823149),(1127,17114325164),(1128,4464621033075656753200),(1129,1148519072331514006),(1130,1148536114828992693),(1131,101709120978984),(1132,136897251246120),(1133,1121520016703504534),(1134,572017632124526614),(1135,1139548159443738805),(1136,101716972797992),(1137,1139528917520589001),(1138,140204713017532),(1139,855785096552456327),(1140,572024229194113079),(1141,105007051849766),(1142,6936804533563708219540),(1143,387322213545590788),(1144,106115355779241),(1145,30240126828564),(1146,139104395952316),(1147,139104060145843),(1148,3320765255823988736044),(1149,98416291004548),(1150,1148550412171165868),(1151,9408979020801700774077),(1152,117110136283270),(1153,1148541612990840974),(1154,1139531664621707438),(1155,105007722922016),(1156,9334921797192333394068),(1157,1139543211641512124),(1158,972895731106521223),(1159,8892199942722309013664),(1160,7010591510958125162646),(1161,16711590057),(1162,47834460618772),(1163,69825297096763),(1164,139104396099792),(1165,67103352950426848959185046),(1166,1139534415481462938),(1167,9335065933273479381197),(1168,139094060081216),(1169,1085498366040219817),(1170,4685909891719199383574),(1171,8892199939422498898056),(1172,819754100241850514),(1173,8389607477),(1174,972894631594893460),(1175,88515048603696),(1176,8523849788),(1177,124258841370820),(1178,15168315597),(1179,8855455092055700259016),(1180,136901613240372),(1181,1085498366040318128),(1182,16845348924),(1183,571992890495336480),(1184,571992890495352870),(1185,32989040255012),(1186,436884902009765905),(1187,508960088569380881),(1188,124259109773476),(1189,1017933926738911410),(1190,1017930627264094341),(1191,68723503702036),(1192,16711852233),(1193,45633759518740),(1194,572010484829143110),(1195,508960090515644448),(1196,67102209108169743096004750),(1197,1144052860663316655),(1198,62128917127200),(1199,887266306565939270),(1200,68723839205408),(1201,563012082338373673),(1202,572010483352526896),(1203,38387195238940657437827113),(1204,35737685065760),(1205,8892402620099441590445),(1206,34088551882790),(1207,16711950537),(1208,140204713033950),(1209,109960826789897),(1210,2292135137996457148764911801876486),(1211,2140029502323630850052),(1212,129757539377234),(1213,3320792278522472734724),(1214,1135039062660972740),(1215,139100905971886),(1216,1067421839351357493),(1217,91812912316438),(1218,100615448477828),(1219,13221142610),(1220,139103389196489),(1221,69822679752751),(1222,139103389196452),(1223,869295895300423853),(1224,6510215233),(1225,9999917124),(1226,15905824890),(1227,15905841277),(1228,828762948898046100),(1229,1126024165750956215),(1230,8389607489),(1231,68723839320112),(1232,10805321808),(1233,968380035106267314),(1234,8892344075504718569632),(1235,7121298997547969544253),(1236,3320765255824928448516),(1237,15839297573),(1238,8523849836),(1239,571992890495377446),(1240,62128917299273),(1241,1139534965237235890),(1242,5704925237),(1243,132507124760749),(1244,563012080190865449),(1245,508942496047636512),(1246,53331213156369),(1247,16912433260),(1248,4464621031974131597329),(1249,16711868629),(1250,562985691710398496),(1251,122601385541654),(1252,140204578291884),(1253,4169401049959085973512),(1254,30240126844950),(1255,563017031214440493),(1256,14026547232),(1257,869298094524981415),(1258,46732801245204),(1259,292763115857453076),(1260,124255820816469),(1261,38085258954455229361668140),(1262,68727664648261),(1263,1747458235386396716),(1264,4132561614353581309996),(1265,7010591510958058078358),(1266,14647138180724011745284),(1267,846777897297813668),(1268,6936804533563036868742),(1269,1040433780048076967),(1270,1017930077441392789),(1271,563009331411722260),(1272,32989040254996),(1273,562985691240636436),(1274,4169432588350818664516),(1275,4058752127206357917734),(1276,68726725189652),(1277,106115557138606),(1278,8389287996),(1279,68725181546556),(1280,124258572673188),(1281,7969930299079092641925),(1282,828761849185280148),(1283,900799097895395409),(1284,1121499673590669476),(1285,1139548159443697837),(1286,139103388934308),(1287,108311895253074),(1288,69825297104947),(1289,60151070112832410555760727),(1290,14966071328),(1291,140203706245310),(1292,2361467000100808409132),(1293,9224227824150620070042),(1294,47834460635158),(1295,9408979020254427988142),(1296,391858252457369607),(1297,5839167541),(1298,1121513419029667974),(1299,1067458677488173236),(1300,9335178522163041173659),(1301,117112149426308),(1302,99516876472454),(1303,124259109470341),(1304,47833453846550),(1305,108312969494662),(1306,69825498636320),(1307,1148555359906676919),(1308,68723168157716),(1309,572010484829044787),(1310,8523849781),(1311,855785096552300595),(1312,79172421296160),(1313,1013430876733325513),(1314,999903581619470359),(1315,9371909852130196578344),(1316,1126024165952250003),(1317,140203706269883),(1318,68725181423666),(1319,1013431976379195542),(1320,563017031214342189),(1321,292766963879641105),(1322,4649007398023202455628),(1323,508942496047562769),(1324,62128916791313),(1325,1017933376647291026),(1326,58035486826500206619902100),(1327,828761849185075333),(1328,138551351550127),(1329,972895731307806868),(1330,132507124736176),(1331,136903627808952),(1332,1121520015763841207),(1333,495453140528291910),(1334,4058752127208035762198),(1335,136904298913976),(1336,8892344074404737130656),(1337,572024230469492830),(1338,136904298897592),(1339,15503769766),(1340,8302007728900404797638),(1341,1013430327178879174),(1342,9335043410325660934292),(1343,972895730301067411),(1344,118209782145156),(1345,9408965501208202059959),(1346,140204511600830),(1347,896317493198864519),(1348,623989790068521253647528100044),(1349,1144046262788087982),(1350,38387490413869084560539692),(1351,468430991665971238),(1352,130857387352239),(1353,69521019982603231002017926),(1354,4058752127206894788649),(1355,9408924951217289207968),(1356,554003234286264390),(1357,9335065929974206242976),(1358,69827377872990),(1359,1085473625686343840),(1360,8892344075504450134176),(1361,1013428677844271264),(1362,8892344072205848141984),(1363,1071983720074371111),(1364,571985728915503451014106456151),(1365,959367338091946117),(1366,106115490054289),(1367,8781474434586324025489),(1368,9335137974922451017888),(1369,8523251547150365376687),(1370,103366375415977),(1371,1085498367181136048),(1372,549710364953821236456986525734),(1373,1139516820946346129),(1374,9408708773487305965734),(1375,140204712665269),(1376,1035937873579024425),(1377,76473782453516197887279184),(1378,139105000104124),(1379,127008760733831),(1380,572025879736934494),(1381,140203706310846),(1382,1022420481855627428),(1383,1022418282630906004),(1384,3837283095438514528273),(1385,1085473625753428145),(1386,1085473625350774944),(1387,463918595878494230),(1388,4058752127208035786790),(1389,1076461478293684399),(1390,8486511172590022500448),(1391,828762948898250902),(1392,4685981958109867147281),(1393,8523368653936024158343),(1394,455617248347862551842549194846),(1395,4686017992406793510960),(1396,1148555356684542047),(1397,1017928977191755954),(1398,8855301943827497287845),(1399,12684615805),(1400,131951059410985),(1401,38387564200843729929953321),(1402,824258248953725061),(1403,9408978992213794414773),(1404,1148550412104114353),(1405,8855391997672062066729),(1406,72846304040972138493051015),(1407,1013416031379914924),(1408,131954818285649),(1409,1139534415213011092),(1410,132506319429833),(1411,9408839382824771846304),(1412,139101174472878),(1413,15973802182),(1414,69827377872958),(1415,1148550411030347948),(1416,1135033556780195901),(1417,309519165997544756919897989124),(1418,1080973869852729385),(1419,1148550411634589868),(1420,8892199939423304261792),(1421,138004548583588),(1422,1139540462862368932),(1423,140202632134828),(1424,8892344075504718643407),(1425,1148541614467588280),(1426,127006747828393),(1427,9335065917328413089937),(1428,990909030103941189),(1429,9335178522154517266464),(1430,846777897163571333),(1431,3136320334185749331972),(1432,4169432588350818648072),(1433,31131979875570177766735876),(1434,140204712902846),(1435,1076422440597127216),(1436,106115355779217),(1437,69825498669118),(1438,1837530776884428881),(1439,76472675504795624666333293),(1440,4575283472122610548780),(1441,59929088598036),(1442,47832917008403),(1443,118210453495989),(1444,69825498669088),(1445,140204712845502),(1446,106115690905654),(1447,869298094457921700),(1448,1148540514956067020),(1449,45633893752854),(1450,8855513621256522236069),(1451,139102986404027),(1452,8191322747111268819079),(1453,140204712902849),(1454,140204712845505),(1455,1040455223679312073),(1456,3837386691973973729321),(1457,65289669037080275546341511),(1458,140204712763580),(1459,9408812373322977894601),(1460,247725470047715335),(1461,132503634845865),(1462,4685981960860726591535),(1463,869299193969549462),(1464,62128917159968),(1465,4685981960860727042128),(1466,4648867771589467684908),(1467,4648867771589669011500),(1468,869298093987987519),(1469,990910129817329812),(1470,8892168405978568753288),(1471,8389099579),(1472,1024059),(1473,14429642884),(1474,69827176046639),(1475,74960485212607560323203220),(1476,869298093988085920),(1477,33852284393686771224117264),(1478,1747420847360221188),(1479,1040453574143418569),(1480,9335178533710195007669),(1481,999917329072070806),(1482,140204712902839),(1483,1139542110049312935),(1484,9408924967160811806901),(1485,3837386676580274069545),(1486,30239858483222),(1487,247725470584791078),(1488,8389009453),(1489,8389140539),(1490,1004420927289540672),(1491,468430992672219143),(1492,9408974517205159870566),(1493,123703514857526),(1494,3837386691975785865248),(1495,1148539959092183094),(1496,1148550411634475184),(1497,1139516820879220900),(1498,76473782548135775762317488),(1499,626464157919780223451028258966),(1500,1035937876733272169),(1501,69825297104955),(1502,319785261900906500),(1503,1148550411634589886),(1504,1071983720075550921),(1505,1148550411634532553),(1506,990910129817288852),(1507,572024229194244175),(1508,572025876515348512),(1509,468396903785209861),(1510,990910129816895557),(1511,8523251546600273789063),(1512,999917878962077719),(1513,968378385771675814),(1514,972895727079120967),(1515,972895723387936791),(1516,14610325770565971460142),(1517,69826370846779),(1518,77077212111474248343011368),(1519,1085494518219399313),(1520,68725181653069),(1521,15053047628335000698926),(1522,9335137979321101549713),(1523,8389353532),(1524,1819489987478298665),(1525,571992890025566240),(1526,1085494518957400239),(1527,1148548762098712766),(1528,8191327264458147291268),(1529,1148555358832615596),(1530,999917329072046230),(1531,6107603012),(1532,1148550411030372524),(1533,140203706269889),(1534,1085473625820594321),(1535,1148550411634450625),(1536,9261387048311526793310),(1537,549710667369743584149977751590),(1538,999917878961037335),(1539,138553499295951),(1540,139104395690171),(1541,1148557009375387829),(1542,9335178533707510620334),(1543,12819292332),(1544,9408961006405741690977),(1545,138004683088070),(1546,1148548762367148230),(1547,140203907596460),(1548,1824027674583752780),(1549,1783495277937418316),(1550,1121517267924459668),(1551,8523287566048020906046),(1552,9408965499558397796542),(1553,132504104681649),(1554,1130504673687797908),(1555,999917328870326343),(1556,999917328869679127),(1557,8523395679381877997718),(1558,981902929958609095),(1559,968391031363379333),(1560,562985690770808864),(1561,8523413684433464918150),(1562,7969952822025031950483),(1563,3837386668332997222436),(1564,9408965509455546138830),(1565,9408979020254428250318),(1566,8523395679932774531204),(1567,9408979020802975932597),(1568,1148557009375371469),(1569,17114587340),(1570,6493974569610130817159),(1571,119860593500357),(1572,3837359659931050475552),(1573,12027664488512367419431),(1574,33853944681730844303654916),(1575,277331515164825509708756983869),(1576,463906499438460975),(1577,463901001544548359),(1578,468430992672694351),(1579,7674638256168252850309),(1580,1148538315999994054),(1581,631416522428858307262317821990),(1582,563017030878896181),(1583,1076486768202145926),(1584,727939573918184966781059522583),(1585,6510329921),(1586,828762947890700311),(1587,8302034751047723458720),(1588,1013428677307343008),(1589,1035950524204638342),(1590,8523368657784315240595),(1591,9335065929974743072916),(1592,1148550411634352305),(1593,13154680941),(1594,132505111470256),(1595,131404995559591),(1596,124255820685381),(1597,569517707998579934010404946054),(1598,508963389319012425),(1599,572019281996005438),(1600,591805162583386717836973244550),(1601,968379483134885942),(1602,2576145822525718206518734099038252),(1603,990912328840544404),(1604,3837386689776091471910),(1605,3732416484562157569832648654241855),(1606,132506319233197),(1607,1080973873006977129),(1608,36876001003359885020151812),(1609,626464158657640977000998150292),(1610,1121527164602957921),(1611,15839584420),(1612,15839584452),(1613,15503040581),(1614,127001982312508),(1615,12282159236),(1616,959367887847833733),(1617,972895731307823254),(1618,1013430876733251732),(1619,127006882062471),(1620,69520245219352135872135336),(1621,455617249159622868925638058020),(1622,136905171460193),(1623,120960709206217),(1624,1035925232349929606),(1625,1139540463198052540),(1626,1085497267669508272),(1627,139103389319341),(1628,53332421566496),(1629,68723839180832),(1630,8892344075504382976160),(1631,52232909922324),(1632,137454457340082),(1633,990910679573217413),(1634,463901001544704022),(1635,8523849793),(1636,69825498636353),(1637,1148550411030347951),(1638,5152326320370186281180438895788182),(1639,1139548159443640494),(1640,8892344075504718635209),(1641,8892344075504718184593),(1642,1085494518957596873),(1643,1148544913740783817),(1644,1148555360108077278),(1645,1148548761964372158),(1646,1148550411231813822),(1647,35737685082132),(1648,46733606690866),(1649,46733606707253),(1650,1067452079008948356),(1651,120959433408624),(1652,140203706294462),(1653,8523368657784315347080),(1654,140203706147006),(1655,140203907473598),(1656,140204712665279),(1657,2140029502325107499012),(1658,129756667912356),(1659,8302034751047723122833),(1660,972895731106570390),(1661,139102986543292),(1662,139103322087612),(1663,572010483352567863),(1664,972894631594926228),(1665,436884902143926289),(1666,1076417492459208774),(1667,572025878461554743),(1668,4686022496006085025847),(1669,1148541614534819985),(1670,999917878962176135),(1671,999917878962151559),(1672,999917328870719623),(1673,16711950551),(1674,139104396001444),(1675,119859250946183),(1676,8744680027829260558468),(1677,4686036006804967137335),(1678,1062973769558466741),(1679,12080816263),(1680,4686035998007800373303),(1681,35737819324436),(1682,127007083274375),(1683,1130525566757953671),(1684,572025879736934462),(1685,1148541614803255456),(1686,1085497266528592041),(1687,1085497266528460975),(1688,35738154827793),(1689,8892402629995650343087),(1690,972894630990479507),(1691,15503753380),(1692,571992890830938160),(1693,140201759989950),(1694,1085485721992159433),(1695,139104060408019),(1696,1139529467276435661),(1697,68725181440053),(1698,571992890495352854),(1699,571992890495377430),(1700,4169459613796873543697),(1701,1135039063399170237),(1702,999919528296767623),(1703,4169459613797343305769),(1704,4021858607171692167176),(1705,864792845495894069),(1706,1787976332609732614),(1707,122604070223934),(1708,16711688373),(1709,1148550410023805104),(1710,103908211408928),(1711,81917643251765),(1712,1085497266461343919),(1713,53330676457520),(1714,53330676531260),(1715,569519521424225367597751271558),(1716,129757875708073),(1717,120411020517526),(1718,999919528296767638),(1719,15839420612),(1720,950367285595668612),(1721,8892344072204908527752),(1722,58035117810536893215408182),(1723,9335065929974743187652),(1724,1148557009039925461),(1725,1022421581367271590),(1726,828762948898160788),(1727,98967322140813),(1728,10256777048639016419346),(1729,100617462030484),(1730,65289853509024612403519621),(1731,423386197419933718),(1732,2089249138005804045390101610545156),(1733,1144046262788145329),(1734,7711207437308577259537),(1735,596758434045385724710295773380),(1736,38386715538020300621275180),(1737,16711950549),(1738,626467482760945575260440174697),(1739,8707881120222623891621),(1740,1139543211641307304),(1741,127006882062505),(1742,68727664943181),(1743,119859586490514),(1744,123709689569481),(1745,1080990362527146057),(1746,1139548159443722414),(1747,127008023060646),(1748,8855405520568055570473),(1749,1017926228882333860),(1750,1764713253186827332293595865694212),(1751,68723033915437),(1752,131957436235919),(1753,391858251249369095),(1754,807167736801559848777069166598),(1755,4686036006804967399511),(1756,1139516820879220905),(1757,139103388999853),(1758,118211795820692),(1759,1148557009375518910),(1760,62128917061649),(1761,130857387614409),(1762,4021858626415561875526),(1763,140200484135007),(1764,1130525566690705558),(1765,77077802650529023699435670),(1766,1130525566757953686),(1767,1004372544080191591),(1768,572025879535558743),(1769,117270416693082401068769324),(1770,14966595681),(1771,571996610354761197641585180806),(1772,990909030104375444),(1773,72241804197143181134528713),(1774,1148554810352263394),(1775,136903694672041),(1776,16711606441),(1777,1062976520485282005),(1778,9372031486712457068718),(1779,954875284611965093),(1780,1139543211977056432),(1781,563001636575395866),(1782,53332622680085),(1783,140202632265851),(1784,139104395944149),(1785,563012080190726176),(1786,38388006895679902000422967),(1787,140204444541135),(1788,139101979844796),(1789,995412079304810661),(1790,616566986052654814122634281128),(1791,3837314625581896466439),(1792,468430989786751023),(1793,4058752127208774099017),(1794,990909025942659141),(1795,4462657519994195737160312458649670),(1796,1148557008368713906),(1797,1139543211641315501),(1798,6644473876),(1799,4649011904371877331020),(1800,1148538315932745878),(1801,941309501624582152),(1802,47832447107091),(1803,563017029335531597),(1804,13503584176538181550119),(1805,75564874335436931207626906),(1806,1747425245675167748),(1807,1139534413736370345),(1808,9408852905719624155286),(1809,869295344739205270),(1810,508963937866604583),(1811,1139534415213011140),(1812,140204511600833),(1813,307043285955930541509908742220),(1814,999917878961578119),(1815,1040455223477985427),(1816,1139534415213011077),(1817,69826371084375),(1818,8302034716959037333646),(1819,314470926228392185669124931588),(1820,38386900045993434027507756),(1821,123709689569425),(1822,139104999932077),(1823,1022438075987951764),(1824,119311306784854),(1825,30829305680793252013326340),(1826,136903760986196),(1827,130857387352233),(1828,110512261111824),(1829,628946386445504106124769886382),(1830,1085498366040055973),(1831,2656412220204165152772),(1832,18135842874295424141901830),(1833,17531416839961858464342022),(1834,4169459613798484222000),(1835,40047658884367738124248332023035863209),(1836,14905261978522136944672),(1837,106115020169352),(1838,4058752127205888016406),(1839,4058752127205888040982),(1840,140202699604172),(1841,572013781216305199),(1842,999917878961954963),(1843,139104395854000),(1844,8781690619463803961513),(1845,14161494171),(1846,4686022496006420889679),(1847,572004986935435337),(1848,105565801316527),(1849,8781690634856966750377),(1850,1040455773166289031),(1851,1783478785128718412),(1852,1139534413736378537),(1853,9187334333253415149718),(1854,8389304373),(1855,9408965508355497320620),(1856,27203967239142594794635270),(1857,314454301432251563378183651334),(1858,963883583378350217),(1859,178674532204588),(1860,81917307691044),(1861,589329282504680839952236593287),(1862,459421593857802316),(1863,1040453574143393927),(1864,463904850171043881),(1865,3837386668332997222408),(1866,9372026980363782176934),(1867,37783101318059662709833774),(1868,463901001746030614),(1869,3837386685927331012676),(1870,4169459613798484017169),(1871,8191210144476200812679),(1872,8302034738402198470798),(1873,954875284611965077),(1874,1062973768954380456),(1875,1787996129121157170),(1876,4685914399718014181426),(1877,423386199232012307),(1878,572008833883758630),(1879,9187491977934352736390),(1880,4464575966839121977352),(1881,139103388934313),(1882,562985691710398512),(1883,4685936917166730846270),(1884,4611978781543580901381),(1885,38387232159441056772317225),(1886,179771359150084),(1887,936859236700323973),(1888,3837161484502867968005),(1889,31435871762645741338026025),(1890,161082346160172),(1891,8389492827),(1892,140204511600823),(1893,140203706294335),(1894,1004372540053184550),(1895,9150449853405500694696),(1896,1035941177416278183),(1897,1085494518957334694),(1898,34156250045217882449068076),(1899,69827377856572),(1900,8191327264454119956500),(1901,5839167556),(1902,33249297426088229165522985),(1903,4058752127208505663561),(1904,572019281593294921),(1905,623989487689483388551901577412),(1906,1035941177416278159),(1907,508942496182009897),(1908,8302034750498370273430),(1909,1085491220020060320),(1910,810742502202318997),(1911,68723436593188),(1912,572024229798355023),(1913,4132561606655657492524),(1914,69826370871355),(1915,549493036112338963),(1916,3837206520499544596488),(1917,143617668984422448746939432964),(1918,1148555359906676929),(1919,68726724976693),(1920,14610393325660497461292),(1921,855784546662424726),(1922,27203708975711765798461486),(1923,508942496182009901),(1924,508967238012370989),(1925,30829748429675369062522886),(1926,468426593351049284),(1927,1013431976379195575),(1928,990910679573217301),(1929,1819524072808636460),(1930,4685981958661636407358),(1931,4685972948712528855103),(1932,982955826473883111824445194263),(1933,563017029469773901),(1934,752161617890566214),(1935,554003234286264358),(1936,4685981958661636603942),(1937,4169432579004298559535),(1938,14647106637931078631428),(1939,2287643992259836583973),(1940,468430991934283783),(1941,468430992672546863),(1942,19647332235249081842548777),(1943,954875284611965065),(1944,46734143291397),(1945,4169432579004164341805),(1946,68725986828350),(1947,5704785973),(1948,88253614212431009995194372),(1949,14647097629632178044934),(1950,8892393607403165581487),(1951,508963938873499696),(1952,8855473075661977755750),(1953,140204712927415),(1954,468412297619251205),(1955,35738289045525),(1956,4021858624766025973828),(1957,15089828495700107870212),(1958,463918595878346759),(1959,995412079304810628),(1960,69521425837986203972141206),(1961,572025878461669447),(1962,572025877991931983),(1963,1148557009375518903),(1964,8338883194402104443012),(1965,1017930077441392772),(1966,1010193228048634083570570797104),(1967,68726725025851),(1968,869299194304921649),(1969,4169459615997977010213),(1970,572024230267854903),(1971,69825297080375),(1972,2576123542324983460817662684602409),(1973,140203907670055),(1974,16711491648),(1975,88255421988844984502124548),(1976,342312608973602825),(1977,4169432591651031146543),(1978,4169450606598088564753),(1979,16911966269),(1980,2988696837048477204484),(1981,1139534963693428900),(1982,6530719421375177105425),(1983,140204712976559),(1984,8892344072204908544196),(1985,9408979012007621132478),(1986,140204511576257),(1987,1148557008100139191),(1988,9408979010356272169014),(1989,29140078370836),(1990,572024227046481959),(1991,76171182090807096301387908),(1992,1040455772025577607),(1993,106115691372716),(1994,7121271975400583823510),(1995,391858252256043027),(1996,468400752277233669),(1997,9408924968810616053929),(1998,140203907670214),(1999,16322454104337234301960198),(2000,132504910110884),(2001,122106193763040056035655730),(2002,1783487578738401321),(2003,139104396042404),(2004,243207025671061508),(2005,28412966863737468869582852),(2006,1148538864211968124),(2007,9408924967161751478441),(2008,382836208453361669),(2009,1008928926910283980),(2010,68724644683836),(2011,309510702520602199842837544964),(2012,77078356061862833830920380),(2013,69277554573364),(2014,139104127295679),(2015,4685981960860726730799),(2016,1139531664823124145),(2017,69823804758725819355693104),(2018,1148555360108077246),(2019,140203907670182),(2020,1148555358832697527),(2021,3837314620635906121735),(2022,127004733988935),(2023,77077839584549018143350918),(2024,631424986754742959875395158166),(2025,129755862343813),(2026,38387564205356126590017558),(2027,139104395952324),(2028,9297978736457221152821),(2029,4538394495273078022217),(2030,77077211823232327721869353),(2031,139103322218702),(2032,7342632904285098229892),(2033,4648867771589668995111),(2034,8892344075504718553248),(2035,8818012098225100103718),(2036,8818012098225838415945),(2037,7969930299079091871753),(2038,1076477972109123721),(2039,1040432131183337622),(2040,8892344074404938490016),(2041,1085497266327330992),(2042,936859236565573641),(2043,9335070422577039343748),(2044,12080308309),(2045,4169450606598088564777),(2046,1121519466880499797),(2047,100063947431989),(2048,7674777876553801015432),(2049,8302034753246746378385),(2050,139104395952292),(2051,76472675527316921807872160),(2052,8892371075658784489622),(2053,1085491219885859022),(2054,132506252427473),(2055,106115221299261),(2056,797194311400980488),(2057,1076487319165960367),(2058,8818584118607547416748),(2059,16711688375),(2060,3732416491513850012543034375987282),(2061,16711688246),(2062,3837359656632179826705),(2063,1148557009979424961),(2064,140204712779966),(2065,16711688244),(2066,136902150381653),(2067,140196054564916),(2068,7969930299079227113481),(2069,8818399452329718177942),(2070,2213848004916915896326),(2071,1080995317645164711),(2072,1148557009375518913),(2073,8892235963271715487889),(2074,1085494517682479280),(2075,626470506182384835645664559272),(2076,124258304303237),(2077,1040455772025315463),(2078,38387564205356127059632169),(2079,1139516821214199880),(2080,1085498917339742412),(2081,9334921800490532847776),(2082,139101174489277),(2083,1139543210366345404),(2084,1139543209829433521),(2085,69820151992636555179573303),(2086,9372026945722454581353),(2087,1139543211977023664),(2088,1148557008704118973),(2089,9408879933363091505321),(2090,1139543212379513001),(2091,131952670613609),(2092,46733271162933),(2093,1139543209493045330),(2094,76473450484245341910048944),(2095,1139543211641372846),(2096,9335137995815587905719),(2097,140200551760044),(2098,1139543212849340589),(2099,132506990272679),(2100,1085497266528706735),(2101,1062973768954421416),(2102,127001042673703),(2103,9335183037310157906092),(2104,1139543211104600252),(2105,1139543212043968681),(2106,53330676514864),(2107,1013430876934627529),(2108,1040432681274671254),(2109,140202699505868),(2110,4685936901221664596009),(2111,9335115471767452614824),(2112,1148557009375469774),(2113,4685981960860659482665),(2114,2576026970911664750211264705363974),(2115,2576014589999930154452790685089798),(2116,75264155175732809044598825),(2117,860244157368016937),(2118,864796144500637868),(2119,626465972009548977187404972164),(2120,626465972009548977187404972167),(2121,4169401049959085973511),(2122,4169459609948582707241),(2123,4169459609948582846505),(2124,4169432577355702386756),(2125,14905478154053432549425),(2126,26296830121038208045326340),(2127,140203236188335),(2128,270245118056177705),(2129,3837251556495415623687),(2130,1148555358832615535),(2131,1080990361453142057),(2132,4169432570756484874276),(2133,126451958226985),(2134,77078356178966317733683374),(2135,140204712927413),(2136,15089765437608407670790),(2137,1130507972356915350),(2138,4169459613796068098093),(2139,76473450461724046513471669),(2140,139644487000096),(2141,139644487000129),(2142,126455112474729),(2143,1143967636028620855),(2144,569520124115851378133966708801),(2145,1080956277666685031),(2146,9371981909726180876393),(2147,8892371099301371805897),(2148,76473819441644816452649161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x112421285671351 0x134c2d385a3003a 0x432e25a812b09a2 0x43362a7857f0b69) (w 0x16fa867c33b2095 0x1704307906b0f76 0x1eee8338ed28b7f 0x183c2e0905b12fe)) (q (w 0x12d42e08978a0cf 0xf47bc49798c1e 0x13ec27c859f014a 0x741c988b90aca) (w 0x43141f384d309a2 0x12d44bc8bb915ba 0xad256ec72d000e 0x25e48604f798d26))) (q (q (w 0x1cb44908add000e 0x2b76320842092f3 0x2304338854f0aae 0x183c5dc90c50942) (w 0x1b4c2a79040a0d7 0xe8c25090c90ce2 0x17042df85c5216e 0x1cb400384cf20d6)) (q (w 0x325a2dfc9790c1e 0x47a6cbc5c11b2e 0x119c199812505da 0x11a41ba837b037a) (w 0x83c0ea82010caa 0x2ee4250904f0ce2 0xbec36e860f1b2e 0x1284697904e85db)))) (q (q (q (w 0xbb4833897f1772 0x183c4bc85bf20b6 0x1cb40038921096a 0xbb6396800720ae) (w 0x62e6df818b06b9 0x1baa2dfc0f70a95 0x1a4c31282bb0666 0xecc06b85e70bd2)) (q (w 0x24862b6895509f6 0x433c4aa8bbd09f5 0x274433d49798ada 0x13e25dec37b041e) (w 0x261c10e45d18ba2 0xbb47fc84b50292 0x25fc5ab81bc9a5f 0x410634586d696af))) (q (q (w 0x1f9482dc5ed0fcd 0x41ae3b181d0a0cf 0x3fe459283931db5 0x419c00342ed85da) (w 0xbb6697872d05da 0x1cb642085ed107d 0x10120b5c03702d5 0x10162e0869b0c1e)) (q (w 0x183c6cc8de30a4d 0x364c6fe4d2f8d36 0x34be3078d991a5e 0x147c7fb802d18dd) (w 0x31be2e083a51292 0x378e3078d9711e9 0x37f62a885590841 0x34bc3f190890fcd))))) (q (q (q (q (w 0x1f7c4a88d930fba 0xbb427887e90faa 0x43261a99020a183 0x24e2b2856d0125) (w 0x208c41982c514e9 0x1fb2868c865109e 0x434e2b2856d1f0e 0x2aec86ac1290f79)) (q (w 0x435e82888bc9577 0x43043ec90170fb5 0x28bc01684eea183 0x8e448250d9875e) (w 0x43043f44239871a 0x1acc3da88a8920b 0x43063858b3c8f6b 0x1adc4cd84d9080d))) (q (q (w 0xe3459c85c1074a 0x9d41998a3ea1b7 0x36d425d8b3c947f 0x95415d4db58b3e) (w 0x13fc71b88dca1bb 0x285466c4e378ada 0x89c4b44a158d66 0x42e43ea8a150fce)) (q (w 0x1f5c3ed812b0fb6 0x3e4c0bc90dc942b 0xbec1938b0904ea 0x18740bc81bca1bf) (w 0x1adc37483330576 0x1b5c36d868f0d46 0x285486985a2a1c3 0x1ef41a8824ea1c7)))) (q (q (q (w 0x436a127c1250252 0x120c1e687bd06a2 0x167c21087dd08da 0x43842a885591dc2) (w 0x93c3f3812521a6 0x93e17687df21be 0x22f486dd0c91bf9 0xbb43ef824f0fda)) (q (w 0x35c871824fa1be 0x43863ec8a150fae 0x2aec12782af0bcd 0x13fc1d985a30b82) (w 0x1f6450a90d321c2 0x8445f5424f8fae 0x2fae30e8cb2942b 0x3c4c1bb909b06f1))) (q (q (w 0x32cc30e9078a137 0x16240408120a1c3 0x43962e08948a1c7 0x439e30d83ab0b95) (w 0x8e2874c13921c9 0x3f041c850eb8666 0xb6487043918716 0xe4c39b4fc18d32)) (q (w 0x415c30e8b1d0e02 0x31bc6f1832b0fba 0x4e409e82b505d6 0x9e412a868704b6) (w 0x1f547e082fb04ea 0x1f8c2aa87d90fae 0xb6417687df049e 0x1cde06b89050d32)))))) (q (q (q (q (q (w 0xdd41de90851755 0x1f743f3822709fa 0x9d43438c6f1bc6 0xbb43ef85550d82) (w 0x1f5c12787e313ae 0xc2c39b87db0faa 0x16da39bc7d70fb6 0x17ac23084590536)) (q (w 0x6f421081790c96 0x1adc35a861d0c36 0x155465990410dae 0x241617687df0fc6) (w 0x40b463782610fb9 0x9d406b81e70d0e 0x241417d90df1612 0x1f643ef87e30e6e))) (q (q (w 0xbb412787d70faa 0x9866c581a8849f 0x375a0fec1fd0379 0xb3c34e473782ea) (w 0x275e1118f12920b 0x2eae2e0814b145d 0x18942f488971425 0x19fc44586e50666)) (q (w 0x982490c56d1242 0x9dc3d5813908c6 0x5d412a8693112e 0x1cdc036800e84c3) (w 0x1a4c1358261158e 0xbfc187874284c3 0xddc4eb837a9427 0x12ec355853893af)))) (q (q (q (w 0xc543a14c6f8ae2 0x41443c14dd78606 0x2cd42ac8c428f07 0x2d347e0d0d71bc7) (w 0x6c445f502d904e 0x3fba45fd09b13ae 0x1cdc13089d781ce 0x290a130c5c106e2)) (q (w 0x1ef21b8cbab1456 0x982515ccd3024e 0x98636e84f107ce 0x1f746cd83d506e1) (w 0x1f7c2aa87d904c2 0x98612787d705da 0x155413c81392009 0x418417d82ed0fbe))) (q (q (w 0x1f7c2aa87d904c2 0x35e2130c7d705da 0x1fb4079c50301e6 0x98617687df04c2) (w 0xdc61ae82690575 0x9d2842c1751241 0x11f44c8509b84b2 0x3a870c7e321bf)) (q (w 0x17045d58d251492 0x1f9c87087dd1a4b 0x42143f686b30316 0x1f8c17687df0fb2) (w 0x62e12787db04c2 0x18941998d7b0bd5 0x13fc46e888b0766 0x387c3f190d309f6))))) (q (q (q (q (w 0x1e0c3f682c302ea 0x98406b8e2284c3 0x93c3ec81750316 0x93e83688dc8317) (w 0xc2413c81c106f5 0x62c69187da84c3 0x3ef48034e238fae 0xbec1c886db05aa)) (q (w 0x1f5c14a89f10536 0x3ef654d84208723 0x1f7c2cd85550721 0xe46711818b05da) (w 0x1b943128eb31ce5 0x1b5c82086a30d6e 0x11b431e89229ce7 0x3b842cf84210fce))) (q (q (w 0x1f7c73985510ab2 0x248e3f1856d05da 0xf344f586210841 0x1b9431285e30bca) (w 0x410435186b70d6a 0x4002310c6d70db6 0x11b43de824b00de 0x167c21081250252)) (q (w 0x18842a885590b46 0xbb43ef89230fba 0x167a310c7e30ada 0x1ef487287dd08fe) (w 0x15b431082d5155a 0x388c17687df052a 0x27c417d88f30272 0x62c3eb83910fc6)))) (q (q (q (w 0x248e1ac8fc08723 0xbb43ef83910fda 0x222c82543919c46 0xfc27f4e738ada) (w 0x10827e0c0db0546 0x433422d85bb1a82 0x40062aa859b0536 0xbb4803cd930fbd)) (q (w 0x351c63089aea097 0x1b5c26f85c8a0db 0x9d413b82fb0272 0x15b42e0869b1802) (w 0x95c1c8904b0fc6 0x62c3eb82ed0fbe 0x300665b907e8317 0xd9c3238dfd1b49))) (q (q (w 0x1f7c2b28b3512e2 0x1082825c6b305da 0x435c2a885591bee 0xe440c587ed1c46) (w 0x33320c5c2ed0fbe 0x17046cd8737009e 0x33362fc86608723 0x179c2f284630841)) (q (w 0x1ad427689eb0756 0x388e2e0868d0d6e 0x1082876c13319a5 0x38fc3d550ef8756) (w 0xfe41fb83930766 0x381670283f48f57 0x23744f2844f17b1 0x7dc4454bd989fe))))))) (q (q (q (q (q (q (w 0x2f665ec88dd09f6 0x43c612b813b1b59 0x1ad42618a290a95 0x16dc24e84910842) (w 0x381427c4a298aaa 0x1c2c4f28035077a 0x108421184190eee 0x38162b285890afe)) (q (w 0x30407d8c6f1452 0x17e43eb8457018e 0x1fb42aa87e90fce 0x49c3de818b017e) (w 0x1f7c3f1812506d6 0x7345a04a2985da 0x1e444e0819d0852 0xf9c3de8af112e6))) (q (q (w 0x3f2a3c8c7e70bf2 0x1bfc3a086250d92 0x1c8c0bc807f041a 0x8e40978b090702) (w 0x11b43c8808d164e 0xd4470f85b70faa 0x4943608a290fb6 0x30407d8c6f1c0a)) (q (w 0x17e43eb8457018e 0x1f8c2aa87e90fce 0x2fc17687df0fda 0x85c721420d8316) (w 0x34e44d780db044e 0xc7c73446c99a8e 0x1f5460986d71c7a 0x124422e84590f22)))) (q (q (q (w 0xbb43ef85550d82 0x1c8c21687409383 0x13b409786010726 0x1ad4261808d0da6) (w 0xf9c4e08421095a 0x4943ed85b708da 0x15543f385f91c0a 0x23617687df0fc6)) (q (w 0x10bc2198d3f09d9 0x1b242db808d025f 0x4942e7820d0fb2 0x31bc70281010206) (w 0x115c06380c101f6 0x1fa43f385f90fae 0x1f7c3f687e30aaa 0x2360c580bf05da))) (q (q (w 0x406371865d1c0d 0x4047198e050721 0xef43ea87bd0266 0x1c241bb82270456) (w 0x31c060830b12d2 0x17e41f380bf09e2 0x1fb43f388bf08ae 0x1f7c3f48555011a)) (q (w 0x1f8c0c587d705da 0x15c425d84fa8203 0x1cfc39a906c841b 0xbf41848227042e) (w 0x1f6419d837706f2 0x1f5c3f685cf0202 0x2b0a046c08d0fce 0x5e455786b50c4a))))) (q (q (q (q (w 0x12741c08b090842 0x1e4459382390922 0x1b0470285b708da 0x17e417687df0aaa) (w 0xd4409a87e708ae 0x13ea080ce1f0faa 0x15c425d84f9213a 0xa5406380c10202)) (q (w 0x27042104101817e 0x32cc36b84330d6a 0x85e17687df0aaa 0x3bc0208089012d) (w 0x152c09084ed01ea 0x108403f86b50986 0xf9c27889c1095a 0xe041be8b09064e))) (q (q (w 0x17e470285b7042e 0x1f7c2aa81350fce 0x2ce41c740ef85da 0xd2c4e080ef095a) (w 0x85c193831f025e 0x1f7c2aa8e050b6e 0x1f9c2fc83e705da 0x8c464840ef826a)) (q (w 0x173c07784bb0d56 0x1f6412b87e708ae 0x1f6c08080c1018e 0x1f5c0c580bf011a) (w 0x2363f187e90fda 0x2fc0468ca50fb9 0x1f7c3f185550316 0x494515408d85da)))) (q (q (q (w 0x15e02b87aa81df 0x8843ea87430e12 0x16dc3de846d044a 0x15a080c55519a6) (w 0x1d0c47c870908f2 0x1ef411282210faa 0xcf419b81010266 0x3814077837706f6)) (q (w 0x15e17687df0aaa 0x15c425d8fab17b1 0x381c33f8bc681df 0x15c2b983b51cde) (w 0x15e17687df0aaa 0x15c2ff87b10fa9 0x31c060830b01de 0x62c05f85cf052a))) (q (q (w 0x1fa417687df0aaa 0x15e1b586570fae 0x9cc4c5818902d1 0x1bfc399830b1e8e) (w 0x3be4d7833b04ae 0x6c13982fb11e9 0x351c06d80d901de 0x173c02b87d904ae)) (q (w 0xbb43ef85550316 0x228421040578fae 0x4d477585b70936 0x18fc33b40ef8aaa) (w 0x32cc35b8b091846 0x16ac21086150da6 0x400477580ef0afe 0x155402b87db026a)))))) (q (q (q (q (q (w 0x2b1a02bc2ed0fbe 0x1e642748afd0d22 0x23402b87dd0a3e 0x15543f6818b017e) (w 0x15e17687df0fc6 0x19ac33486071e01 0x2363bb8fa508ee 0x9ca077cfa91c6d)) (q (w 0x43a46ff86871bda 0x42143ea905701de 0xa543ee87e70ada 0x3b843f480c1018e) (w 0x1f7c3f680570fce 0x3be176818b0fae 0x36d2080c4bd1d55 0x31c37f870b0ed2))) (q (q (w 0x1f6412b8fc10202 0x3b842b685cf01de 0x1f5c3f680570fce 0x1ee44aa40ef8316) (w 0x2f64380803d1f96 0x2fc2e780c70182 0xa542b682ed0fbe 0x13c41f3852b0bfe)) (q (w 0x9ca097c7e90b36 0x62618589790d0e 0x15442ac90350841 0x2c240cb9061041e) (w 0x85e3ea90e91b2a 0x43a406380c10311 0x1f6c17687df0fba 0x24840aa8179042e)))) (q (q (q (w 0x42143ea812f0fba 0x1fa417687df0316 0x1dda097c6570fae 0x3ec23a846f18de) (w 0x31c38185a30b3e 0x95c2b68fc10202 0x17a42008b7c8313 0x27ac31f81390cf2)) (q (w 0xc9c18f8b0904e6 0x85e126862105f6 0xbec1c581250b45 0x85c16a90e904e6) (w 0x39cc199833b0fb6 0x1f6412b81890fba 0x166c2b680ef025e 0xbb43ef818b00ae))) (q (q (w 0x255202bc7d70fda 0x222c37581551f9a 0x3be19d856d1282 0x364c3f18ee10fcd) (w 0x15c3f682ed0fbe 0x6261138d62825f 0x1f72077c25701dd 0x1f7c02b812f12a2)) (q (w 0x3784697412f85da 0x1f7c34d852309e2 0x85e02b812f05da 0x8861a0815712d9) (w 0x3bc3ed89051a5d 0x1a6c29182170fb2 0x1f8c3eb84f1025e 0xbb43ef80571b26))))) (q (q (q (q (w 0x3cc3ef40578fda 0x1f6a077c05705da 0x3ce23e87831322 0x6243ed90d30b3d) (w 0x15c23e80f30faa 0x3ce3eb80ef0fc6 0x1acc1768d250fbd 0x15ac1e3412f8fba)) (q (w 0x2943b384fb09fa 0x184727870f097a 0x3e640cb819d006e 0x435a01bcdc1044e) (w 0x43a401b4061a1b6 0x4bc01bc7d520ae 0x173c3f380f30fba 0x1f6c07787e30316))) (q (q (w 0xbb43ef805700c2 0x3ce02b8f570fd2 0x83c1158e49035d 0x4ac139837b0272) (w 0xdc3f387d70616 0xdac16990e10fba 0xbb43ef818b0b9e 0x1f6412b80ef0fc6)) (q (w 0x1f9c3eb87e901e6 0xbb449187de806f 0xc2c1998d6481e7 0x3cc3ed80371b7e) (w 0x15c3eb80ef0fc6 0x412c09585a4806f 0x364c3f187e708fa 0xdc02b89510fba)))) (q (q (q (w 0x1f6a077c2ed0fbe 0x3be02b80ef01e6 0x3bc8188c630fb5 0xdc6c987e32096) (w 0xde17687df00ae 0x3be113822b0f7d 0x1b5c3698269144d 0x232097d0b30576)) (q (w 0x62e27d84bb13ca 0x2da210bc45d0841 0x13cc7d1423181b6 0x1ab45ed82a10dd2) (w 0x8c47418709067e 0x3fbc0de42d384ae 0xe463a28be28703 0x375c06080c70e11))) (q (q (w 0x1a3c35b8380877b 0xe0636d86d70c3a 0x183c1d28d6f1259 0x154426184e68803) (w 0x11e667890208867 0x244224ecdc71911 0x3e1c1618a1f021e 0x4fa2d5c3590692)) (q (w 0x154445e40198032 0x190c3208b090842 0x17a462186f68bd3 0x1bd22f4cc4106b2) (w 0x18863598c411886 0x185c320906511c9 0xd7c2a881bd0842 0x310c38986211b4a)))))))) (q (q (q (q (q (q (q (w 0x1082364cc410d66 0x183c6cb470f8aa2 0x1e0e34184f88e47 0x1e463e984930ced) (w 0x1e6612682c90711 0x1eae16481430515 0x1eaa272c4e50b95 0x1e645da834b0d1e)) (q (w 0x1eae192824d0592 0x1ec6193834d11fd 0x19da3dcc4c30d2d 0x369245fc61703aa) (w 0x2b1247fc6b306ce 0x137c2e249218d16 0x3f5c35a90ee9247 0x22848774979913e))) (q (q (w 0x32b464c863d09be 0x1682450c69b0c1e 0x19da4e0c4ed017e 0x123c4d289e588ce) (w 0x172c77684ec943f 0x28a609a8a1e944f 0xe1651483851dd5 0xc7c5848c231e79)) (q (w 0x28ae2be8cd89453 0x2abe2aa88c10fd9 0x417a561c5990e25 0xd646774afd9612) (w 0x2df66fe897896d3 0x3acc5b58d610379 0x2ed6307868b0d6e 0x2f1e1268d611611)))) (q (q (q (w 0x25e25ecc35719b5 0x2ed62aa889f176a 0x2fc3148b2912e9 0x8c44f88a951c2a) (w 0x2ca61dd825702be 0x2f8e2b286251dbd 0x1f92609cdc714d9 0x1b0445940f381e6)) (q (w 0x3ca459c5550dba 0x1f545d787dd1652 0x22f417d836b0d82 0x1b044598fbb0aaa) (w 0x15f4297836b0dba 0x1c942618a43191e 0x2f62079c5551af2 0x22f458488b38c9a))) (q (q (w 0x2d407c4b298aaa 0x17aa05ac121023e 0x5ee325817b07b6 0x36c453680d71205) (w 0x17e41dd86f70c4a 0x140c3ee83570fca 0x2ebe3608fad0fce 0x2eba396cda30e59)) (q (w 0x1c94261857d1486 0xa2a5d7c5551af2 0xb2446f81490d1e 0xccc3c54bd9864a) (w 0x2b4069478b94da 0x334e0b68b089923 0x23d46cc868b1a39 0x3476307889f0d3a))))) (q (q (q (q (w 0x43bc3928d3f1aed 0x17c441f4d258aaa 0x1ff2697d0a71082 0x34bc3ff87f50bde) (w 0x35867058b569a7f 0xeec2ff8a8f1ed1 0x42dc81b4a8f82be 0x35be11d8b089ac7)) (q (w 0x1d0a6bbc9b706b9 0x2b0c8314d95867e 0xa744454d9799de 0x3666644889110fe) (w 0x169a6d1ca131cb1 0x8441bc4dc188ea 0x42b26d1cda30672 0x2b0e3598cef1586))) (q (q (w 0x7cc22787a9078d 0x284414f89550baa 0xcec06d888b0dd6 0x1fb23d4c56d124a) (w 0xcfc84349258d92 0x37b612b82310202 0x183c192832720fd 0x3a0a6ffc7db11ea)) (q (w 0x37b413982311776 0x10825ddc2570202 0x28a62ac85511452 0x1b9431290490ced) (w 0x183c5148ac50d46 0x7840104a298ada 0x28a43ed41e1813a 0x15b46ff859f08da)))) (q (q (q (w 0x83c33b4925924a 0x16941bd846d1453 0x124e24987bc9bdb 0x4b424988bf0655) (w 0x15b437286251bda 0x9bc4e090ef0fda 0x1a3430788c106d6 0x227c35a86b70d46)) (q (w 0x13b2195c8f505f6 0x1e42144cb1d0512 0x19141bd820f044a 0x3584095828921de) (w 0x195c36088c5102a 0x1ad434688c10c1e 0x124e47a82fb113e 0x1b94312812b1bd9))) (q (q (w 0xbec19584930ada 0x183c44f88f50d46 0x108432087ec8657 0x169c107846d0cee) (w 0x183c09582fb06f6 0xcae19585590aa2 0x183c19588e50fd9 0xcae3f189251992)) (q (w 0x14c211ec23d0379 0x193467644938aca 0x20c010479186ae 0x4a423687bf1672) (w 0x291c2d1859f024a 0xc7c1938b090f22 0x156427887f31bfa 0xd3432686f68f23)))))) (q (q (q (q (q (w 0x14c21a6c3271612 0xe22298c64d1886 0xe94295464d85aa 0x1f9a3dfc4e909da) (w 0x22fe01b87e50c4e 0x9cc0608f631ca1 0x95c4f88f290c4a 0x168c2b28bdd0dee)) (q (w 0x430c3c888a90c02 0x33c482887ef0ffa 0x1ffc3f98805064a 0x1f9a3c8c2fb0d82) (w 0x31c38547fd8656 0x40412b89f10462 0x4c40f048c5967a 0x205c6218bf2924b))) (q (q (w 0x31c06090c0948f 0x2f7612b89f10462 0x36c4492cb391249 0x40b43e0831f0dee) (w 0x120c5ee8817169a 0x159c17d85a708da 0x1f062b286b317e6 0x33b654a84f71cb9)) (q (w 0x33b2049c7c10125 0x124c418862502be 0xc847c481bd1efe 0x22a430d8093064a) (w 0x1fb42b285fb0f6a 0xcac3c887fd0b46 0x169c17d8bdc8127 0x1082249c5a30ace)))) (q (q (q (w 0x2f767c487c1869a 0x2024210853112fd 0x2f7424987c11013 0x2492249c5a30aca) (w 0x10843e9831f0102 0x11b42418493106e 0x24c2a885590b4e 0x24e19587910ffa)) (q (w 0x1abc7488f2b0e85 0x12ec29c8db50cfa 0x3ec2cf847d118a 0x1c2c384813b13e2) (w 0x4f408086ff0ed2 0x17ec12b823104e6 0x18e484586f68927 0x1984335862503da))) (q (q (w 0x15942b5859d0f5a 0x27c406084930e12 0x95c139813d0462 0x22a430082fb0bf6) (w 0x2fcc864907a8927 0x291c3da86b30fb2 0x186c3da86b30926 0x1fb43608fbb1152)) (q (w 0x37f42cc834c8927 0x14e60ea8250869b 0x14e40f0845d12e1 0x4a43e18c430102) (w 0x9bc1a68e710842 0x15642a881250656 0x202473087c083c3 0x1fb42ac855103c2))))) (q (q (q (q (w 0x1f543fe80930926 0x33c46f188bc8127 0x19320f0c7f3100a 0x1bdc3128663041e) (w 0x9bc34c834d86b2 0x1f6c2fd85a30aca 0x168c2b28bf30fce 0x11e421044938d66)) (q (w 0x2fcc1a645399066 0x186c30e86011cc2 0x1acc36b855111ca 0x841af8d3a869b) (w 0x1f0c12881bd0102 0xd3421081290a62 0x124c09285390bf6 0xcac0f0869904de))) (q (q (w 0x239430d861d0c02 0x24c35986d70aa2 0x24e3f686c11f76 0x31fc53982e50685) (w 0x9cc09e8fa883c3 0x1a0433e8ba704ea 0x15c3f286e511ba 0xbec2b686dd117e)) (q (w 0x2eec3f385fb064a 0x1f543eb82fb0ada 0xb961958093064a 0xd36539867f2031) (w 0x21fa172c2e50fb5 0x24a249ca730cfe 0x8a43354531946a 0xd2c7b045398906)))) (q (q (q (w 0x1a8c53987e48b3b 0x1d640f046398dae 0x38cc0f7815f167a 0x1f9445f8f2118fe) (w 0x15b436e80570b3e 0x3c0bd842083c3 0x1efc0bdc0cf01a2 0x186c34686b516ae)) (q (w 0x1b5c82086390c3a 0x15b434c84f10db6 0x1f9c3ea85fb03c2 0x18e604982e50656) (w 0x102c01080532021 0x43941e68139029a 0x1f7421083a50102 0x4942b6903d0fca))) (q (q (w 0x167c556846d05be 0x18e42a8855921aa 0x1f542fd8ee103c2 0x24c2b6832b0fce) (w 0x24e3ed853105ca 0xbec04989bb0fa9 0x786049812b0ffa 0x18043318dc70b45)) (q (w 0x7dc1a342e591ca 0xccc17287ec8a63 0x1f54095822706f2 0xb963fe81e10126) (w 0x1b5c2e08cd71bf9 0x430c64786b31e82 0x78419582e5209a 0x2d5c35a817a83c3))))))) (q (q (q (q (q (q (w 0x5ee2e086d714fa 0x1f8c0498cc903c1 0x7863138e5e8127 0xdec1bb822303a1) (w 0xcae0808f4a85cb 0xdea2acc47b0b3d 0x237231cc30f0436 0x7dc31a464d853a)) (q (w 0x19fc44586af8dca 0x13ec01e876a8eb3 0x18044d5476b89f2 0x2b44335819d0726) (w 0x1082114c22900ba 0x24a3c8c499091a 0x130c21047ad8b36 0x2cec4458c848f6b))) (q (q (w 0xb941f48a128f7f 0x31c4f847c18e9a 0x6fc3df47c38616 0x183c4e88d2c8f7f) (w 0x1ff606c8f248fa7 0x2ef2404ca1305c9 0x183c3598ac505f6 0x22fe47f86f6906f)) (q (w 0xfdc1f88017073d 0xeec70c82a2918b 0x1e9c71588c509ee 0x15b473b87410ec2) (w 0x237623e85670ad6 0x39da47fc3350e75 0x3e5a492c8c50ec2 0x17c38886ff097a)))) (q (q (q (w 0x3ca41f883f7002e 0x1a2c2f5405f8776 0x1c465b887c08bd7 0x1f9a4d5c01b027d) (w 0x370446e49d18d92 0xbb4360895704ae 0x17c3f248dd93a2 0x274423e88dd0252)) (q (w 0x9bc01b87ad030e 0x1f9c2f487da91bb 0x92c037809e93a3 0x11b424187bd0262) (w 0x15945fd8db10b4e 0x1eb43ee87db0b46 0x195c46e826f006e 0x154464349d193a2))) (q (q (w 0x123404b84210112 0x8d403f80bf0932 0xbec1938b0913e2 0xd64125806f071a) (w 0x4943ed87dd21aa 0x3eec3d688dd13a2 0x25da044c6dd0d82 0xce419a81c11e52)) (q (w 0xddc13987e50182 0x25a43e1830b13e2 0x9bc01b82570256 0x32e438842358112) (w 0x1c7c561870e8933 0x12643f347119882 0x168c2b2856b0e22 0x4ac11a80890fae))))) (q (q (q (q (w 0x8d685c80898112 0x43548198b0917c9 0x193463f4499824a 0x12643f38f210c4e) (w 0x15c3f28d990fba 0x1fb42b687ad04de 0x1efc1a5464d8112 0x156412583870666)) (q (w 0x23843d587e721aa 0x61c32687d7064a 0x1f6c11a81250f5a 0x8d604487ed0ada) (w 0x13e42ea90cf0fc9 0xcec756888b0dd6 0x8d404487ed0ada 0x1842f485aa8113))) (q (q (w 0x1f9a030c7db0f5a 0x1f943e98235869a 0x1f6c869826f00ae 0x61c46b80610fda) (w 0xd3604487d90f5a 0x1eb43ed8db90fad 0x8d22acc0890fb2 0x15c09287e51562)) (q (w 0x1fb42ac826f069a 0x235c3ed90d300c2 0x2243ec87ad030e 0x1861d2840a80af) (w 0x2243ec85651729 0x4ac2d1856d0fda 0x1a472d405780ae 0x8d61d985dc8113)))) (q (q (q (w 0x1c3a1a6cc0f11cd 0x34b45e38ce7092e 0x1f7481f860f074a 0x15c2f985ed0d82) (w 0x15c82d87db0f5a 0x16ae01b87e48ab3 0x1f9c41b85598ab2 0x17562d580570bda)) (q (w 0x17cc3ec87a90fd9 0x17542ac80570bda 0x6a43fe89828ab3 0x15642d545d58e7e) (w 0x1f6c1928acc8ab3 0x61c470814920e6 0x1f741d2821c8bd3 0x15c2f987ad0292))) (q (q (w 0xe943d588288c9b 0x17cc3d68149043a 0x19342ac471180ae 0x1c7e3d588308c9b) (w 0x15643d690550fc9 0x419c02b464d8c9a 0x1f9c2fc87dc8f53 0x99444d86968f57)) (q (w 0x1efe35990530642 0x1ea43e1d0e50f55 0x193402b87ad0292 0x17cc3ee45598ab2) (w 0x1f6a3e9c0570c9b 0x1eb42d587d30932 0x1264388871e8933 0xda24cc5590f5a)))))) (q (q (q (q (q (w 0x126624c87ad0bd2 0x126624c812b0ab1 0x419c01b81490f85 0x126602b87ad0932) (w 0x156641885f31051 0x19cc6f88d41042d 0x1564307824d1a5a 0x411a10bc6990a56)) (q (w 0xb0c7c982b319a6 0x14cc2e286930fb6 0x13c43078217074a 0x126402b87ad0b36) (w 0x156682a8036842f 0x211a10bc7ad042e 0x202a2f4c8710be6 0x20da388c80f0be6))) (q (q (w 0x19343f2471f8256 0x1c7c66485e88c9b 0xaea02bc21700ae 0x67e3498f79033e) (w 0x8742e28c0f193e 0x15c1d28fd30a66 0x15643d6860f0932 0xda02bc7a90f5a)) (q (w 0xda10bd0e50292 0x85c1ef804f05ce 0x15c7238d9b08c6 0x15e27887ad0932) (w 0x1f743f28a8f0fa9 0x1a345218aaf0fae 0x24c2aa860f0da6 0xe148778a26842f)))) (q (q (q (w 0x85c40b832705cf 0x1a3435a868b1966 0x24c2aa860f0da6 0xe1619287da842f) (w 0x24c3078cb3042e 0x287c80585b6842f 0x34e4474820f0aca 0xbec19d8377024a)) (q (w 0x1b4c35a86a31966 0x2abc3ec85550c1e 0x9ca049c2170126 0x1a0c25e8ba71f3e) (w 0x85e43f88910d0e 0x121c1cf82251d81 0x1d043bb877f0ec2 0x15c41fa83f7084a))) (q (q (w 0x15c3f143f58ae6 0x12663848a12890f 0x1a2c34686b505cd 0x183c47a889f064e) (w 0xb9e24385550fb6 0x1554173838511e9 0x4cc4b942e7890e 0x15941fa90ef134a)) (q (w 0x1f9410b89c10776 0x15c17687d70fba 0x1a3447a82fb0cae 0x1f542aa889f0d6a) (w 0x121c0498295155e 0x19da10bc2e71772 0x303c859864503f6 0x123c7058c9f1ac2))))) (q (q (q (q (w 0x1ad414483af21de 0x183c47a889f0d1a 0x121c2aa8093042e 0x85e09a87f28127) (w 0x128430783a51b1d 0x13c424380930a3e 0x30043008ccc8127 0xa262db85bd08da)) (q (w 0xa22079cb2901e5 0x189c2b28e030536 0x15c3f387ed0926 0x323c3ee80f30aaa) (w 0x121c04985ab0fb6 0x85c199811e81e7 0x124c04386e70aca 0x10844808b570c4e))) (q (q (w 0x21e2aa87f5100a 0x2bc419981370719 0x189c57386e7041e 0x33c07c80871196) (w 0x29f430d861d0fce 0x1adc35188c90d82 0xc9465986010d6a 0x121c079855511be)) (q (w 0x16da043c7e50126 0x21c3ed40f38266 0xdd43128eca810f 0x22f430082fb0cc6) (w 0x89c2aa87ed1af2 0x16dc0e7892e842f 0x1594213846d1682 0x124c5738d4f1c66)))) (q (q (q (w 0x89c10b862708ae 0x155436087d50fce 0x121c0498c8f0fba 0xa40a94087810e) (w 0x21e04387e48053 0xe9421990771a49 0x101a049c51f0aaa 0x121a144c411008a)) (q (w 0x2b5a043c0870126 0x1ff4629409396a6 0xcd40e8873f0e12 0x19f427b85d685cf) (w 0x25e45e388c2870b 0x183c360855511ea 0x2f1c47243f58cae 0xfd4417886916fa))) (q (q (w 0x188443443f58c1e 0x1904832908c8ab3 0x21a45be855911ca 0x183c1fa836b176a) (w 0x2ca45d743f584de 0xfd424387ed0fb6 0x88c331455980ae 0x22fc06086251ca2)) (q (w 0xbec4f887e70b16 0x15546bc88bd0c02 0x1bd2310cf2904ae 0x1acc6bc861b1f06) (w 0x1dfc1ae87d88eff 0x1fb46bc861d0c42 0xfd40c38559090e 0xfd48338057010e))))))))) (q (q (q (q (q (q (q (q (w 0x17721fac08700ae 0x1f722acca6d053a 0x400428f85590776 0xfd43ed87e70c4e) (w 0x18860438487176a 0x188446b8e790fb5 0x18860438487030e 0x4004701851f0fb9)) (q (w 0x1f9c31386e70cfa 0x121c5da86210fb6 0x31fa310c3f5010e 0xcec6a38899070a) (w 0x181c57343858c4e 0x394c39982230e82 0x29b42ee803b02ce 0x189c71983bb08ae))) (q (q (w 0x34a0b3c33d066e 0x329434884c521b2 0x181e2aa851f1486 0x380c33e81671131) (w 0x189c1c286070fba 0x18842438bb50fce 0xfd41378087030e 0x419c5da87e282cf)) (q (w 0x189c19d8738870b 0x11b40798b0087eb 0x162c37b86250cc2 0x3ce3f383e706ce) (w 0x181e52186911291 0x233430080f316ad 0x1f5c2aa87ed1af2 0xfd63f383f501e7)))) (q (q (q (w 0x33c194834d001d 0x360c5558ab5057e 0x181c3ee83f50fb2 0x1f5c0a48bd90fb6) (w 0x59c2438555176a 0x1f940438057070a 0x250463082a080af 0x59e64f8fee810f)) (q (w 0x85e3ea82170fcd 0xd360d482830359 0x23e2043c33b010d 0xc3c17f847718de) (w 0x3efc69c866b01fa 0xfd601b8056870b 0x170e36c85c30521 0x6740ab805b0931))) (q (q (w 0x12662ff8d39032e 0x5ea303cc93170d 0xc9436d861b0c3a 0x121c1fa85550fb6) (w 0xebc2e5417b80ae 0x170430787ba8c43 0x1f9c1138d388e73 0x323c3ea80f381e6)) (q (w 0x121c0bd83f504de 0x15c17d897f0e72 0xa5416b860707ea 0xdac1fa85550d32) (w 0x47a303c48702f6 0x62c27685651cd6 0x39c0078011075e 0x2147f780d701c2))))) (q (q (q (q (w 0xdd40928333066e 0x89c22b826306f6 0x13c43f382170fb2 0x323c1fa87d50b82) (w 0x15c24385550e72 0xc8417d860702f6 0x59a042c3f512fe 0x3a0b3c7f104c6)) (q (w 0x2f3c007418b93ae 0x1adc1ad8c9f1492 0x1fc40b38263037a 0x62a0b3c0570b82) (w 0x5ac39986ff0146 0x5ae3ec85cf03ce 0x1adc36c86011f85 0x1640aa816b037a))) (q (q (w 0x98c0ce819700b6 0x17043f387d9044e 0x4e42aa88f500ae 0xfd40a6815102ce) (w 0x21447a8b87191e 0xfd42aa86990c0e 0x216243817b06d6 0x1f542ff873901e5)) (q (w 0x15c13782fb12fe 0x3ce243817b07ea 0xde409c8b3f0709 0xcc11384570932) (w 0x2d143ea800f0fce 0x23d464782170676 0x1a6414a82d701e6 0x21406880cf0aaa)))) (q (q (q (w 0x121c0bd836b07ea 0x5e456d8e8a81e7 0xa144bf87d9001e 0x33c02b85c10502) (w 0xe020b3c3f501a2 0x33c3ec800f01ce 0x214079816701a2 0x121c2aa805707ea)) (q (w 0x14c70940858fba 0x225c10081a881e7 0x59e4f581bd158e 0xfd42aa8bd90fb5) (w 0x820b5c487010a 0x83c03f834d01e6 0x49409383750f7a 0x1eac3f6833b06ee))) (q (q (w 0x27ac592839305f6 0x1f642e08eb30642 0x59c00740f392fe 0x170a0b3c26704ca) (w 0x15546c18e2301e6 0x2ed43df816b21ce 0x5245928167090e 0x2145d58eb307ea)) (q (w 0x1a5a079c0570b82 0x5240b385c70d9e 0x6a20b3c5c11d66 0x49c10787bd00ca) (w 0x38e20bdc37706ea 0x284415284f72132 0x1cec399808702d2 0x3efc0bd830f05fe)))))) (q (q (q (q (q (w 0x1eac3f387ed0676 0x173c0198149030e 0x1f640bb8b250726 0x13740078167156a) (w 0x2ed43df80f3019e 0x18045928eb31756 0xfd42e081490b8e 0x5ac02b8487010a)) (q (w 0xf5420340858fba 0x10cc067800f1b42 0x121c2aa851f194a 0x43941d283f502a2) (w 0x194202bc057010a 0x81c2f0808588c6 0x1bdc34690b30a22 0x25ac0de40878dea))) (q (q (w 0x1ae435d8bed0bc6 0x18ec63886f30d16 0x17d42eb40f386a6 0x1304289850882cf) (w 0x246c1998d5682d3 0x18f4585416b8572 0x62e87784e682f7 0x144210bc0eb0569)) (q (w 0x254c26942818966 0xe061139074869b 0x3bea1c2c015032d 0x10a430543f582ae) (w 0x31542248782890f 0x178c028817e8933 0x2b4c57f45c38bca 0x3a303cb19153e)))) (q (q (q (w 0x37c42564739a072 0x153c521841d083e 0x24740848d6c8eff 0x1dfa3c1c54f0b6a) (w 0x12b23bfc8510986 0x1e0c42e47a9913e 0x4cc2d8877f05da 0x1ea23bfc54f0b6a)) (q (w 0x1ad42a7841d083e 0x4cc2d8877f12de 0x2caa3bfc54f0b6a 0x1ea4250884f0456) (w 0xbb402b882b0f8e 0x153c35a841d083e 0x1eb652b885a8f07 0x12846b6882d0f92))) (q (q (w 0x4cc092877f0f06 0x4d408482fb0b62 0x1ad42a786d70b6a 0x4cc20e841f0f52) (w 0x1ad42a785b10b6a 0x1f2444f87ac8213 0xbec084891d105a 0x1dfc3c186b50dae)) (q (w 0x16d40998125026a 0x1b5a084c54f0b62 0xb0c488477f8d6a 0x1ea602b87de8f07) (w 0x144c3ef47ad8fc2 0xb623d6c1090f5a 0xad40b682051d42 0xda21b0c3610576))))) (q (q (q (q (w 0x14415d43698412 0x1fc59c90428f77 0x225444b82ba8f7f 0x12c1f087bf0116) (w 0xd4407581210a22 0x2474263841f01ee 0x4d42bd81090a32 0x1f0e2be8fc881ef)) (q (w 0x1f823d6c57f0f59 0x2b8441c40f781ee 0x29a43e390d115f6 0x213442a8b271562) (w 0xa541b5859b10a2 0x3df443947c785da 0x2c9c558838f0f9e 0x210c436887b1f26))) (q (q (w 0x1f1e3e38a750a3e 0x1efc3e4ca451fa9 0x124c2b285b7095a 0x210c44f85f710e6) (w 0x2144436887b0a3e 0x107c3e382c506fa 0xc7c09a87c3083a 0xdc17686d7064e)) (q (w 0x3dc35a854f11be 0x20021bec135219a 0xd243fb44ad8692 0x12b4162869f0a42) (w 0x3dc176813506fa 0x3de07b82ed0f5a 0xc940a68f930715 0x1f221becbb3057a)))) (q (q (q (w 0x124c2b285b708be 0x34fc436887310f6 0x116c28f85211086 0xc9c3928f932192) (w 0x155444f86d70da6 0xdf401b87df00ae 0x300222dc34901ee 0xdf434583490d9e)) (q (w 0x3df43e743498aaa 0x21cc7c98239071a 0x1874436887b1086 0xd2436d8d9311ea) (w 0x1a3402b85551486 0x1f7c1be80370d66 0xaca1a4c13508b6 0xe24824825313a6))) (q (q (w 0x98c192814d1f26 0xdf615e8b271766 0x1b6c58e83270051 0x12541d1861b0886) (w 0x110e1628a6e8053 0x38c4692858117e1 0x3dc3f084c10a26 0x1b9a1a4c3490fbe)) (q (w 0x118c33b445b9e3e 0x12b617687e088bf 0x103c007469f8692 0xf2c1e98e650f5b) (w 0xf2e2c085190912 0xf4e34f84430fd1 0x2edc45883611611 0x4d41a880eb023a))))))) (q (q (q (q (q (q (w 0x1a7c22180f70b0a 0x1f5a1b0ce1f06fa 0x4fa221ce1f06fa 0x358c5dc4489862a) (w 0x358c3f247bf991e 0x8540f687e70bb2 0x1646eb81590336 0x12dc59782750e9a)) (q (w 0x134c1ca86870d06 0x11144ea813d09ae 0x1efc3ea87dd0842 0x155c1f58443099e) (w 0x387c07b837d06c2 0xa20acc34907a6 0x160463340298aae 0xdf401443498a32))) (q (q (w 0x1082014c1591c3e 0x1a7c0ac80290796 0x1164210402981ee 0x5662c08cf681ef) (w 0x2dda1b0c57b0211 0x1baa1bec3130636 0x3a6a1e9c56f0c5a 0x141c1f144438bde)) (q (w 0x191c1eb85e287c7 0x1efe3028e508d3f 0x1f1e54e8fcd09f1 0x38e23e4c21b1861) (w 0x1cfa3e7c3110602 0x2cd23e9ccbb1746 0x6ec12947f38b06 0x1447e347f58372)))) (q (q (q (w 0x154c273480f9f3a 0x428241bc42121de 0x2b3c5174839862e 0x1204114484f82a2) (w 0x1d143d2860c8453 0x21462b684928c1b 0x217664a86251ba1 0x2e0436386a71d2d)) (q (w 0x12ec2b8887e90d3 0x6ae16381aa90db 0x4e434089810b99 0x2256186827904ea) (w 0x226e20d842f1c95 0x22c617680571095 0x12761dd849d0bb9 0x25c245fc8c70ae9))) (q (q (w 0xcec45148c38b06 0x23263598ac4918f 0x95c06280cd0e35 0x8be3a5822e8e37) (w 0x48423284691b95 0x232e0628f3a8e97 0x1772466c3bf0e05 0x134a0b2c165077e)) (q (w 0x239e06288dd8972 0x1904474c3e10a21 0x244637a86f70d1a 0x189c6948c6514d9) (w 0x24be4fe84d29237 0x2f6a3a3c7470459 0x180c4444953867e 0x312c2eb4979872a))))) (q (q (q (q (w 0x160c52749818bb2 0x269609a8aa29307 0x16d24e0c4310b69 0x4d469549d18a9a) (w 0x3ac1a882ba93a7 0x128e25185b293af 0x179c2f182070ca5 0x28462f8903c8b67)) (q (w 0x3e1250fc51309cd 0x159c2cf4a278b2e 0x3432523c47d148b 0x19fc27e4a578af6) (w 0x1ee635c87b894d3 0xcba439c5fd10e5 0xcbe17581b706ae 0x1b121abc93312f9))) (q (q (w 0x24ce3a28e970636 0xaf417a804d1579 0x4b45294a7384c6 0x294e33e86c6825b) (w 0x42a20bdc3d702f5 0x35c253ec15f0be2 0x18442e24a8f874a 0x2a3e547892c955f)) (q (w 0x3ad2561c30d1285 0x119c2844acf844e 0x119c2874adb8bc6 0x15e42cf4ae188c6) (w 0x2bee81d8c328af3 0x108253cc3d714f1 0x2c2e2a98aff8a9a 0x3fc258ec42f0ced)))) (q (q (q (w 0x71c1bd4b278aa6 0xccc4534b29839e 0x2cf62628c349657 0x2cfe1ea80670815) (w 0xc6c5a9c6050d95 0x168c224848496af 0x4a44de44858b4e 0x2df61898d30937b)) (q (w 0x22525c3c57b1ad9 0x43ba5cac9150726 0xf447c04bab8b1e 0x131406784e8975f) (w 0x2ed61928d4a9767 0x9e25dbc51d0d35 0x23ea5ddc1c30382 0x2f842d348fb805a))) (q (q (w 0x2f1e30c8ff2977b 0x36f25e7c0fd0d8d 0x4342dc4bdd815a 0x163c616850c821b) (w 0x3ac26088e31726 0x2e0e5c18c3c97cb 0x16d42dd857b2019 0x17740aa891a8b77)) (q (w 0x2a945938afe9237 0x16ee09a85130b76 0xfd2565cacb1929 0x16545d54aff84ba) (w 0x6dc3008ea49757 0x87c3354bf18cc2 0x189454e421f8bfa 0x2fee24b8c7497e7)))))) (q (q (q (q (q (w 0x8ee11d8b092091 0x2c428585450d2d 0x184464c40b1815a 0x30c621090ef0a8b) (w 0x30d662c8d4d07c1 0x144261ec12b1ab9 0x17e44084c4381d6 0x203c1ef48119016)) (q (w 0x10c42af4c4b9f3a 0x12e41fa82a298ab 0x22744464c598d0e 0x1b2a446c45d08b2) (w 0x1d844624c6198e6 0x2e9e5d38c5298cb 0x1344269801d1351 0x1a54158851098a7))) (q (q (w 0x32bc5b38dfc8563 0x81c2f34c678982 0x193c32983d10b82 0x31ce2c18c3a8c9f) (w 0x190463ac59312e1 0xe6400d84d4990b 0xe542684c878282 0x1abe35786e89927)) (q (w 0xfc41fc80390791 0x15bc237859e8793 0x14361ee850c994b 0x332613580e5056d) (w 0x18603483cf00c1 0x245c47c83110685 0x1a943748a9d03ee 0xe7a48bc74d0eae)))) (q (q (q (w 0x70c1bc439f8ec2 0x2f607a80bc99a7 0x2f1266bc6b91871 0x8244b84ce7875e) (w 0x33b635986f51b4a 0x116a47ec8fd1cfd 0x33c619d845b8c4e 0xec2104c2090ca5)) (q (w 0x1efa67bc02b0876 0x1b1c365867d174e 0x95c2f689f10182 0x111c24c47bf8632) (w 0xbac0ea81fc888f 0x12ec25e897483ab 0x273c340883883fb 0x17fc11487e68933))) (q (q (w 0x2f4a4bac7e90faa 0x143c34a83b31e3a 0x3082695c0eb0a16 0x3e42610c3df08c2) (w 0x14fc8634d3187aa 0x534276843d0c46 0x13140678a490b8a 0x40e400783a521ca)) (q (w 0x2f0269dc5c11a62 0x17ec48a885f166e 0x2fc4018879044e 0x2ad45048875106a) (w 0x78c3098b4f0522 0x17242e383930c02 0x214c13185c1029a 0x8242f248039a76))))) (q (q (q (q (w 0xbe414682ad06ba 0xabc386487984c6 0x3d6a386c263051a 0x200e2e0814d1006) (w 0x10841ef8b0510f1 0x179c15d846305d6 0x6e400682630b82 0x2cc26484c50d1a)) (q (w 0xa3243cc4cb016e 0xbae13182eb055a 0xec4504d0c70c45 0xa0c2e485c70872) (w 0x170417c88810642 0x131434681b90016 0xbe626580b70992 0xbe417588790bc9))) (q (q (w 0xf7a175c5c10166 0x2a2c0728421160a 0x179c2f282bb08c6 0x272417986bd001a) (w 0x170413182eb0d2e 0x282217cc1b90376 0x27b42e485c70872 0x33c0568881050e)) (q (w 0x1af417982f90e1a 0x1a5c17b86b705de 0x98c2e081b905d6 0xbe6189882a85d7) (w 0x200c34b86a30d85 0x78c14880cf0166 0x5346dd85c70c02 0x98c2e08179037a)))) (q (q (q (w 0x822386c2eb0016 0xa1c37785c70c26 0xaec15b8697037a 0x98c05680b31fde) (w 0x17942f3846305d6 0xa42059c5c10e1a 0x78e0a685c703c6 0x78c0de80e11fdd)) (q (w 0x98c2e082eb0166 0x40e44f68a5e8167 0x5f400742eb82a2 0x17041758fe10bce) (w 0x2baa386c0b304c6 0x107c14881bd099a 0x171c1ef89ed0c26 0x200e00481512072))) (q (q (w 0x41bc36b8f4f0b89 0x3fbc329897f0c1e 0x179c2f2804f07b6 0x36ec1318d3102fa) (w 0x21e6059800f0b82 0x20f439ccd310e71 0x212c3fd80070bfe 0xafc05985c11ba2)) (q (w 0x211a3fdc7e10fd2 0x21ec00385ff0e72 0x1fec430880510aa 0x1c3405985c1057e) (w 0x192c1ef85e68e1b 0xa444bf81791522 0x240a8903913da 0x1fee13185c110f2)))))))) (q (q (q (q (q (q (w 0x6f2386c70d0fd6 0x78c14886230642 0x17242e389ed075a 0x3c0a890391006) (w 0x17942f18a9102fa 0x200e05982630b82 0xd742a3897f1c35 0x1fec70486b30c92)) (q (w 0x200c13185c11b76 0x28cc69883b08a8f 0x188c4be85c702a2 0x272434b84cd083a) (w 0x151c05982630b82 0x3a3fdc8030c76 0x172401789ed1a62 0x98c2e0814d03c6))) (q (q (w 0x19b42d8483d8166 0x14f420e83b10b8a 0xbcc34b84cd0a86 0xb0415d85290e1a) (w 0x179c543804f1516 0x98c2e08d3102fa 0x3c40186250166 0x20f43fd81bd0166)) (q (w 0x150c29e85b090ab 0x18f433686970842 0x1c34294862305de 0x27b416083ad0522) (w 0x40e417585c90b8e 0x6f43fd885502a2 0x200c31282630b82 0xf7a175c83d0a8e)))) (q (q (q (w 0x179c027800f2072 0xbac0bc864b1fde 0x200c05982630b82 0x43bc557842085d7) (w 0xbcc34b84c30a87 0x17841ef804f0576 0x2fb464681bd04c6 0xbce31e82eb0b82)) (q (w 0x3a2a3c17d1459 0x5f42a385e1945e 0x2cc17985e70a8f 0x1782179c2eb0b82) (w 0x17922f0c00f02a2 0xbac05985c10a8e 0x78c26e85c88a8f 0x1bbc1ae8697029a))) (q (q (w 0x13c7f782bb1516 0x17042f0817d0bce 0x151c17580b304c6 0x78c39c82f283c7) (w 0x78e05985c10a8e 0xbae2e080b30bc1 0x188a179c3dd1f21 0x171c21083210c7a)) (q (w 0xbc51983ad0522 0x1722017c5c1001e 0x6f44a5802f145a 0x179c2f18179107a) (w 0xbcc17580b304c6 0x188a017c5c103c6 0x1a5c0bc8ed30d9e 0x10844a584c7037a))))) (q (q (q (q (w 0x171c4f683ad0522 0x20f400781510b92 0xbcc17580b304c6 0xbc1eb83d10b82) (w 0x131c4d9402f83c6 0x78e18987da8167 0x25d43de42eb8fd6 0x1c3f044dd8fba)) (q (w 0x53419482908a8f 0x1afc20f86528cdb 0x1c360a68daa8d9f 0x3e4c4fd814d169d) (w 0x191c3dc84208e73 0x1fee25687de8f73 0x1fde3fb82ed0ff1 0xaea401c14d1ef5))) (q (q (w 0x3a377c6970dde 0x43bc2e2483d994e 0x6f4294861f10ab 0x1bcc13482c50c92) (w 0xd4c85982bb0572 0xdc40de48618b82 0xdc669b909f028a 0x43bc1b882d911a5)) (q (w 0x13c430802f0a52 0x5f421083dd07aa 0x1a3c1538a848a53 0xcc4266869d0dde) (w 0x5f42e085290a42 0x3c41e804f07ba 0x34dc6728c98854f 0x149c6f08529a1de)))) (q (q (q (w 0xf7401782a70a56 0xa9e007883d07aa 0x323c40088731085 0x20f6186812c9003) (w 0x234c017869b05b1 0x3c02782a702fa 0x25c21a809e9087 0xb1426e8b390262)) (q (w 0xd4c15d82b904d2 0xf54210817d1086 0x3c025804f008a 0x10d687783708097) (w 0x9a42e3814520a5 0x17041b886ef0872 0x12c21a84cd1c8e 0x10840be83dd009e))) (q (q (w 0x347c275404b801e 0x346469b43718986 0x10d62e090ef10aa 0x10ee220843b1931) (w 0x1f743f389731395 0x11045aa809a8883 0x256c54544418faa 0xaec76782b89087)) (q (w 0x21ce186893090c3 0x23e243cc22516f9 0xddc36581eb084e 0x21ee65d8ba306f6) (w 0x2d20acc13702b1 0x2d63fa825303fe 0x183c64c8dfb1f4d 0x94e340894083ff)))))) (q (q (q (q (q (w 0xa8a3fac6871441 0x1be229ac2a10a6a 0x234e351867d1a0a 0x3d224adc477117d) (w 0x1d0c38489ad072e 0x1b121cbc633151a 0x25d61888375038e 0x13cc12e85d30129)) (q (w 0x2d140498571072e 0x24e79483bb1106 0x40443f84bb072d 0x3ca4049833f0dc6) (w 0x109c6e240938776 0x7dc54e4095935a 0xf8a1cbc8830203 0xb2c53743e3809e))) (q (q (w 0x21fe2c28f0e8ba7 0x438a3c1c34f0f05 0x34442749b38266 0x1f0e35c87c2909f) (w 0x128a504c4c714ad 0x14645d744a38266 0x22362c9888c945b 0x1d2a1a7c34f0e71)) (q (w 0xf5c56d47398b32 0x295e2fa8a948e97 0x78244dc4391135 0x17f404641e18be2) (w 0x21142f9886e811b 0x17cc55b87dc94bf 0x27ac10387e520ce 0xc74478832313f6)))) (q (q (q (w 0x29be2508bb093d7 0x2a1640c85f31041 0x69a044c089001d 0xc7414588f113d6) (w 0x1c04482670292 0x1b472d40898592 0xbb43f540898112 0x2260448ff891e3)) (q (w 0x2244f5d057000d 0xc4c0648fb68113 0xe4c3c98794950f 0x2e543ed4793861a) (w 0x22413788f107d6 0x1e564c38b248113 0x1c25a90670fae 0x1a22044c08913d6))) (q (q (w 0x287419980d721ba 0x27ae25a86a5161a 0x314a50ec6131969 0x1512548c4b50ae2) (w 0x14bc62945458746 0xf9c3528f1b1eaa 0x431c0444adb896a 0x15144788adb15d7)) (q (w 0x2fda56dc5c10112 0x10545f38ec7189e 0x17045754415896a 0x17940fd85c295d7) (w 0x15145754b4f8cea 0x1ae45154aeb8112 0x22457587ed1457 0x3d546294adb95b6))))) (q (q (w 0x1fac575c6a51e36 0x14bc1f384b505da 0xc743eb4b558fda 0x19ec30989b5037a) (w 0x17d43ea8f9b049a 0x2a1a18ec4a10fca 0x12d426980c31e9a 0xc743ed87e507ce)) (q (w 0x12d40448adb16aa 0x1f6417687eb000e 0x74c4c385cc863b 0x1bd41ae8613196a) (w 0xc745aa86b90afa 0x18ec4b50112 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(12,1315075283132653581),(16,62871669684270893737582734),(20,139103321989303),(23,15503646901),(27,139103724535895),(37,5172608729973542731650409788752004),(43,139102516093015),(47,257522661221307970811783872528),(48,7859249837935705792647),(49,9999933525),(61,7121298999747529670705),(66,1080995317645107374),(67,77077876437505318000713878),(68,8855450575805782614101),(69,113260906021007),(70,980486898678163469707078221865),(73,2576175538225112369901912153579564),(74,4686036001855420047430),(83,855785096552431751),(88,68312389455026564260602003),(89,1139534965237276850),(90,4868328016147311339566398491066512),(92,100067639189659),(94,986406527840714899),(106,14228299911),(110,9408924967160811790390),(119,756683909819277361),(121,1148550411634352311),(123,119860794851527),(127,8389492787),(128,572025878461538351),(132,1139534415682822360),(134,8302034751047790485655),(150,436884902009708561),(151,626464157882886732554628808854),(172,8302007728900203356305),(178,4058752127207096115207),(179,4464607518428148318249),(180,1013431976379195590),(181,534855083523314634201018392686),(189,132506655056079),(194,1035932930072174726),(196,508960088569323561),(197,8117549295912521187534),(207,8375677594009993519254),(213,9187518980837935972488),(218,220455974060076),(226,572024230469156911),(229,53331683155989),(232,1819489987813892140),(234,12819341489),(240,4685981958108659130390),(241,12885925949),(248,30239925592079),(254,2292127711867563191954186176897030),(255,9335137995815655211208),(260,1144046262788145343),(262,69825095983126),(265,1315111018065862660),(267,968378385838825650),(270,139104395755684),(271,4169450593403479105577),(272,571987392802971689),(276,508963937396793361),(279,119687788433222472697184272),(280,391843407506776071),(282,896276805966422054),(284,76472675527316921807798417),(285,139104395731121),(286,1085469776657350801),(295,69820151979125755559075862),(297,572024777003687974),(304,292763115857379348),(317,1121523314164293729),(320,999917328065019987),(324,972891882211803271),(333,12953329760),(339,631419243545384495551876317316),(344,8191322751510859112615),(361,2576145820408806596963043438116868),(367,106115288703030),(368,4169432591649823129647),(369,1035923583082487951),(370,14905478154053365456928),(371,17115575176317557277088818839498670084),(373,16913006653),(374,16979255381),(377,1040455773166428295),(378,1148524020133961878),(379,124258908332187),(380,954868682508107837),(398,8302021231996731842645),(405,15089860038491833032708),(406,138551351550132),(407,1148556456263917743),(408,1148554810150936802),(419,4648863265240792809516),(420,1013428127551529120),(421,12953575596),(422,46733271146516),(423,106115691372725),(427,1135039062661013700),(430,140200551833772),(432,1139534415481471191),(436,9372022455321329352886),(440,8080646798915438805127),(446,567522276753776686),(448,508960088569380905),(450,3837138962656239099909),(456,33854018585804027250196524),(459,69827377741871),(461,490925348289396781),(463,1787975236655292420),(478,274748717414916102),(481,31133160660864922755940356),(484,807168341448901064183173947460),(485,1013428127551529143),(489,572019281593229374),(497,1035947224730230935),(500,508942495712141344),(501,12080291861),(506,17531453724441157293981700),(509,954878033323925636),(512,9335137987568781041812),(514,76473745654668519936524456),(519,972891882211819653),(522,4612190471619271630920),(524,224306412503116),(533,69822882502625414171771012),(537,1139531116745236676),(538,571994192466255513928947007620),(541,15503827085),(544,2676414768330436041903656266501253601455513670),(545,4169428079254102941764),(547,468430991934496847),(552,38387453479846891496267846),(554,968384434159108228),(555,572019280922140745),(557,4685981958661636341798),(559,8892393607403165769904),(572,140204712779969),(578,101553901355192311743774736),(579,1639371844329447468),(580,10773173287763390537732),(585,4685981958111276752969),(588,4612194960922965811241),(590,77076031231611611451564070),(593,1013430876867469457),(598,16980295765),(599,1080987069898621072),(600,972895730300788883),(607,14757823148216879308818),(622,1117024662406365328),(626,584376011005927966967250436260),(641,1148557008704381150),(646,8523368657784918950023),(660,69823509822540954612334724),(664,4649079440771954163756),(665,132504305901737),(666,88859811125191751070040070),(667,1040449725718405270),(668,4169450606599229218833),(673,1085491769641705678),(674,132506654974153),(675,117655865196629),(676,139105066508434),(684,33249297426088228964261943),(686,138553499295956),(689,436900845800923153),(699,1148555359436914863),(700,105785658232685275244003406),(718,869298093719552049),(720,9335137989766662234132),(725,139100301344855),(729,9372026980363782439110),(733,1085491219684565185),(735,9224371956933029675195),(737,8781690634856698331304),(744,4095650118955552137298),(745,1121520016703365301),(746,239586869580403555611867036174440257126404),(751,16711606453),(752,1017930625921990790),(756,9371981927318366920809),(757,1130534363857469606),(771,8892344059559383834784),(774,4575283464424686731308),(784,1062973771168907397),(796,35737148137504),(806,126457259958377),(807,9372026984761090752713),(818,9408668240540165546134),(822,1139510223473844372),(847,1148544913740849359),(855,110621398517234025747955790),(856,1148550411030290604),(868,140204713058517),(871,76776087835077566113726638),(880,1139516820744904864),(887,631421661692140092147467862166),(893,2804229396311381688324),(894,213856219611140),(895,216055242866692),(896,243207025469734916),(897,218254266122244),(898,5704671252),(899,213858904293420),(900,222652312633348),(901,224851335888900),(902,1017926228882399405),(903,1139532216055480524),(904,8486403092796035375156),(905,140203907596463),(906,10847144930335655264275),(908,3252503),(909,25995041347460474903633926),(910,3350807),(911,1148557009374421057),(912,666600918867165236),(913,9335137995813507465384),(914,139104127500494),(916,3219749),(917,3252517),(918,1080990367828877417),(920,3350821),(922,3252519),(923,69823804974946435258982534),(924,9408807865323961450646),(925,216057927548972),(926,213861052039244),(927,217707194990636),(928,216060075294796),(929,222105241501740),(930,224854020571180),(931,19344953156848290564997136),(933,8523413694331284504783),(934,222657145061452),(935,3187007),(940,110621398472192531379150926),(941,8523251547150365327510),(943,3219781),(944,3252549),(945,3318085),(947,3187015),(949,252568181091784311385539313736),(950,3285319),(951,3318087),(953,14942268070955837972498),(954,14647120165776485146642),(955,217709342736460),(956,26643054691),(957,27381252195),(958,33853465129440271045066768),(959,139102986657980),(960,3318097),(961,869295345141883030),(962,27112816739),(963,69827377242133),(964,160950945671151469604966121478),(965,631416519255919238044409389078),(966,68723503702052),(967,3318111),(968,119860794826897),(969,68724107780149),(970,1040431031066992722),(971,65289853454939626171441202),(972,8892199942722308972713),(973,18135842856281025699545094),(974,1085491219550249096),(976,1148539962314195094),(980,139096341798996),(981,131954818097257),(982,7969930299079226704006),(984,1148557009375207613),(985,132507124900045),(986,117112150016204),(987,9408668240540568223894),(988,77077839584555616085573810),(989,7342659925882862485639),(991,37783396483986385854177320),(992,34155475169369098644021280),(993,1148541614736023735),(994,8855337954475728314409),(995,69821590973803184872153170),(996,562985690569449504),(999,314474552415622775944287592494),(1001,1783494176277905440),(1017,1148557008301646014),(1018,391853303447052295),(1019,1139528367697362984),(1021,16980295892),(1022,1787976884513071108),(1024,1117024662406365289),(1025,1139534963693494445),(1028,14905478154053029838880),(1030,67623992074276),(1031,140203907670151),(1032,8855337974270226407476),(1051,8302016736649616703694),(1052,562979093835259945),(1054,4612122903328927850513),(1057,76776087835077566113988807),(1063,117110337872005),(1064,4685981958111478079561),(1066,1062973771504853198),(1070,75264155684656063101804631),(1072,74960485221615859089588374),(1076,4612194985113899466798),(1078,572013783632502857),(1081,69827377504309),(1084,68723839148049),(1085,37782252641724884561920032),(1087,123709488275639),(1088,855785096552554646),(1089,69827377741886),(1090,14905541237436853002284),(1091,8255086660),(1092,68726725189700),(1093,69825297276990),(1094,1148536666665394383),(1095,3837386676579804168214),(1096,463922444504735766),(1097,2576009637332894140240437096529924),(1098,882774250803863572),(1099,130857387319462),(1100,572024230469492798),(1101,76775681912113108056670382),(1102,140203706269907),(1103,139105000104156),(1104,9335174030110903410785),(1105,572017629976780822),(1106,51682885394454),(1107,34088551882774),(1108,140204713017564),(1109,5839167508),(1110,1013428127551529110),(1111,7969952822025367494789),(1112,1139533859148005463),(1113,1148541613930717359),(1114,1319616817119240233),(1115,119305065365576),(1116,1148557009375445188),(1117,119305065463880),(1118,140204712886460),(1119,3542202753600629358668),(1120,140204713058524),(1121,1148557009174143191),(1122,97926828689898649003040838),(1123,572017630178107414),(1124,140204713058492),(1125,1787975784867209222),(1126,14647178705423942434820),(1127,17114325164),(1128,4464621033075656753200),(1129,77077212210552893074104390),(1130,1148536114828992693),(1131,101709120978984),(1132,136897251246120),(1133,1121520016703504534),(1134,5704417299),(1135,1139548159443738805),(1136,101716972797992),(1137,1139528917520589001),(1138,140204713017532),(1139,5704687635),(1140,569519521387309359252768997510),(1141,105007051849766),(1142,6936804533563708219540),(1143,387322213545590788),(1144,8322211925),(1145,30240126828564),(1146,139104395952316),(1147,139104060145843),(1148,3320765255823988736044),(1149,98417364869254),(1150,77078245457959033134047404),(1151,14499433610549794291756),(1152,117110136283270),(1153,1148541612990840974),(1154,16711688361),(1155,105007722922016),(1156,9334921797192333394068),(1157,1139543211641512124),(1158,972895731106521223),(1159,8892199942722309013664),(1160,5172611205551537461992838841680006),(1161,16711590057),(1162,47834460618772),(1163,314474552378742799696000426038),(1164,139104396099792),(1165,30575955898485086412284305518407376966),(1166,1139534415481462938),(1167,9335065933273479381197),(1168,139104396009660),(1169,1062973771706212565),(1170,2109610787862593415526467190202438),(1171,8892199939422498898056),(1172,819754100241850514),(1173,8389607477),(1174,972894631594893460),(1175,68725181480980),(1176,8523849788),(1177,1012672735568818532255474860078),(1178,15168315597),(1179,8855455092055700259016),(1180,136901613240372),(1181,1085498366040318128),(1182,16845348924),(1183,571992890495336480),(1184,571992890495352870),(1185,32989040255012),(1186,436884902009765905),(1187,508960088569380881),(1188,124259109773476),(1189,1017933926738911410),(1190,1017930627264094341),(1191,68723503702036),(1192,16711852233),(1193,69826370822199),(1194,572010484829143110),(1195,508960090515644448),(1196,67102209108169743096004750),(1197,279803466603453438483109625929),(1198,62128917127200),(1199,887266306565939270),(1200,68723839205408),(1201,563012082338373673),(1202,572010483352526896),(1203,38387195238940657437827113),(1204,35737685065760),(1205,8892402620099441590445),(1206,34088551882790),(1207,16711950537),(1208,140204713033950),(1209,109960826789897),(1210,563017027993190445),(1211,2140029502323630850052),(1212,563012081533165641),(1213,3320792278522472734724),(1214,1135039062660972740),(1215,139100905971886),(1216,807170154911494033511581073480),(1217,1148541614467752086),(1218,100615448477828),(1219,13221142610),(1220,139103389196489),(1221,69822679752751),(1222,139103389196452),(1223,869295895300423853),(1224,6510215233),(1225,9999917124),(1226,15905824890),(1227,15905841277),(1228,828762948898046100),(1229,1126024165750956215),(1230,8389607489),(1231,68723839320112),(1232,10805321808),(1233,968380035106267314),(1234,1013428677844271297),(1235,7121298997547969544253),(1236,3320765255824928448516),(1237,1315075283132653589),(1238,8523849836),(1239,571992890495377446),(1240,62128917299273),(1241,1013423728363749521),(1242,5704925237),(1243,132507124760749),(1244,563012080190865449),(1245,508942496047636512),(1246,6510157841),(1247,16912433260),(1248,8302034751047857709216),(1249,16711868629),(1250,562985691710398496),(1251,122601385541654),(1252,140204578291884),(1253,4169401049959085973512),(1254,30240126844950),(1255,563017031214440493),(1256,8302034752697594978464),(1257,1148541614803255489),(1258,46732801245204),(1259,968380035039117478),(1260,124255820816469),(1261,38085258954455229361668140),(1262,68727664648261),(1263,1747458235386396716),(1264,4132561614353581309996),(1265,7010591510958058078358),(1266,8892393615649570152624),(1267,846777897297813668),(1268,6936804533563036868742),(1269,3712091991949305388066358099091526),(1270,1017930077441392789),(1271,563009331411722260),(1272,32989040254996),(1273,562985691240636436),(1274,4169432588350818664516),(1275,4058752127206357917734),(1276,68726725189652),(1277,106115557138606),(1278,8389287996),(1279,68725181546556),(1280,124258572673188),(1281,7969930299079092641925),(1282,828761849185280148),(1283,900799097895395409),(1284,1013430327178879111),(1285,1139548159443697837),(1286,139103388934308),(1287,108311895253074),(1288,4685981958111276490793),(1289,222105711386670),(1290,571992889958408224),(1291,140203706245310),(1292,2361467000100808409132),(1293,9224227824150620070042),(1294,1085491218744737965),(1295,8302025743299115630788),(1296,391858252457369607),(1297,5839167541),(1298,1121513419029667974),(1299,140204511518913),(1300,1085498367919390769),(1301,1148550411634614491),(1302,8892371098751414640836),(1303,124259109470341),(1304,47833453846550),(1305,108312969494662),(1306,69825498636320),(1307,1148555359906676919),(1308,68723168157716),(1309,572010484829044787),(1310,8523849781),(1311,55617339886178502481190932),(1312,79172421296160),(1313,1013430876733325513),(1314,53332421566544),(1315,508960090314432585),(1316,1126024165952250003),(1317,140203706269883),(1318,68725181423666),(1319,1013431976379195542),(1320,563017031214342189),(1321,8389419068),(1322,4649007398023202455628),(1323,4464607518426269147177),(1324,62128916791313),(1325,1017933376647291026),(1326,58035486826500206619902100),(1327,9298194951023394496617),(1328,138551351550127),(1329,972895731307806868),(1330,132507124736176),(1331,136903627808952),(1332,67625804152854),(1333,495453140528291910),(1334,4058752127208035762198),(1335,9408924972110761762992),(1336,8892344074404737130656),(1337,1148524020133961863),(1338,136904298897592),(1339,15503769766),(1340,8523409190731657134287),(1341,1013430327178879174),(1342,4169428067157797052452),(1343,972895730301067411),(1344,118209782145156),(1345,9408965501208202059959),(1346,8486403093895547002934),(1348,623989790068521253647528100044),(1349,1144046262788087982),(1350,38387490413869084560539692),(1351,65289853477487868126593156),(1352,38386900045998383172255816),(1353,69521019982603231002017926),(1354,4058752127206894788649),(1355,9408924951217289207968),(1356,554003234286264390),(1357,9335065929974206242976),(1358,69827377872990),(1359,1085473625686343840),(1360,8892344075504450134176),(1361,1013428677844271264),(1362,8892344072205848141984),(1363,1071983720074371111),(1364,571985728915503451014106456151),(1365,959367338091946117),(1366,106115490054289),(1367,132506319429828),(1368,9335137974922451017888),(1369,8523251547150365376687),(1370,103366375415977),(1371,1085498367181136048),(1372,549710364953821236456986525734),(1373,9334921797192467095585),(1374,9408708773487305965734),(1375,140204712665269),(1376,1035937873579024425),(1377,562985691240636452),(1378,139105000104124),(1379,127008760733831),(1380,572025879736934494),(1381,9408961004756473987169),(1382,1022420481855627428),(1383,4612194960923569856553),(1384,3837283095438514528273),(1385,1085473625753428145),(1386,1085473625350774944),(1387,463918595878494230),(1388,4058752127208035786790),(1389,8523409182479010685013),(1390,1148550412171428044),(1391,828762948898250902),(1392,1076479072627450006),(1393,8523368653936024158343),(1394,455617248347862551842549194846),(1395,4686017992406793510960),(1396,1148555356684542047),(1397,38388006864154704608903240),(1398,8855301943827497287845),(1399,12684615805),(1400,131951059410985),(1401,38387564200843729929953321),(1402,824258248953725061),(1403,9408978992213794414773),(1404,1148550412104114353),(1405,8523413684433464918167),(1406,1139543211641413806),(1407,16624611785777595736539140),(1408,131954818285649),(1409,1139534415213011092),(1410,132506319429833),(1411,9408839382824771846304),(1412,139101174472878),(1413,123709890928846),(1414,69827377872958),(1415,1148550411030347948),(1416,1135033556780195901),(1417,309519165997544756919897989124),(1418,1080973869852729385),(1419,1148550411634589868),(1420,8892199939423304261792),(1421,138004548583588),(1422,8892402629995449065648),(1423,140202632134828),(1424,8892344075504718643407),(1425,1148541614467588280),(1426,127006747828393),(1427,8892344072205713907872),(1428,59927746158624),(1429,105007051874326),(1430,846777897163571333),(1431,3136320334185749331972),(1432,4169432588350818648072),(1433,31131979875570177766735876),(1434,140204712902846),(1435,1076422440597127216),(1436,106115355779217),(1437,69825498669118),(1438,972894630655205523),(1439,8523332621290379026567),(1440,4575283472122610548780),(1441,59929088598036),(1442,47832917008403),(1443,118210453495989),(1444,69825498669088),(1445,140204712845502),(1446,106115690905654),(1447,596759038729724021500877914280),(1448,1148540514956067020),(1449,68727060529197),(1451,8389533741),(1452,8191322747111268819079),(1453,140204712902849),(1454,140204712845505),(1455,1040455223679312073),(1456,3837386691973973729321),(1457,65289669037080275546341511),(1458,140204712763580),(1459,9408812373322977894601),(1460,140203907473601),(1461,132503634845865),(1462,4685981960860726591535),(1463,869299193969549462),(1464,62128917159968),(1465,4685981960860727042128),(1466,4648867771589467684908),(1467,4648867771589669011500),(1468,869298093987987519),(1469,990910129817329812),(1471,8389099579),(1472,1024059),(1473,1040453574210543748),(1474,69827176046639),(1475,1013430327178879126),(1476,869298093988085920),(1477,33852284393686771224117264),(1478,1747420847360221188),(1479,1040453574143418569),(1480,9335178533710195007669),(1481,999917329072070806),(1483,1139542110049312935),(1484,9408924967160811806901),(1485,3837386676580274069545),(1486,30239858483222),(1487,247725470584791078),(1488,8389009453),(1489,8389140539),(1490,1004420927289540672),(1491,3837386691972967055367),(1492,9408974517205159870566),(1493,122609976647877),(1494,3837386691975785865248),(1496,1148550411634475184),(1497,990910679572979859),(1498,8855504620655411175605),(1499,16711868617),(1500,1035937876733272169),(1501,29140346839060),(1502,563003285440143392),(1503,1148550411634589886),(1505,1148550411634532553),(1506,990910129817288852),(1507,1085480223628460205),(1508,572025876515348512),(1509,468396903785209861),(1510,990910129816895557),(1511,68727664287771),(1512,999917878962077719),(1513,968378385771675814),(1514,972895727079120967),(1515,972895723387936791),(1516,1139531664957284521),(1517,69826370846779),(1518,968391031363133587),(1519,1085494518219399313),(1520,68725181653069),(1521,8818548027131586863177),(1522,9335025397028340965559),(1523,8389353532),(1524,1819489987478298665),(1525,1139534415078588589),(1526,1085494518957400239),(1527,1148548762098712766),(1528,559603305875991635232797032528),(1529,131400163369054),(1530,999917329072046230),(1531,6107603012),(1532,1148550411030372524),(1533,132504910110896),(1534,1085473625820594321),(1535,1148550411634450625),(1536,9335115475068671918248),(1537,549710667369743584149977751590),(1538,999917878961037335),(1539,138553499295951),(1540,139104395690171),(1541,1148557009375387829),(1542,9335178533707510620334),(1543,12819292332),(1544,9408961006405741690977),(1545,631406847849362325410199158806),(1546,1148548762367148230),(1547,140203907596460),(1548,1824027674583752780),(1549,1783495277937418316),(1550,1121517267924459668),(1551,8523287566048020906046),(1552,77078245336349749439611014),(1553,132504104681649),(1554,1130504673687797908),(1555,999917328870326343),(1556,999917328869679127),(1557,8523395679381877997718),(1558,981902929958609095),(1559,968391031363379333),(1560,1085494518420775118),(1561,8523413684433464918150),(1562,631418941461512557183219908808),(1563,3837386668332997222436),(1564,9408965509455546138830),(1565,9408979020254428250318),(1566,103910358917182),(1567,9408979020802975932597),(1568,1148557009375371469),(1569,999917328870719671),(1570,6493974569610130817159),(1571,119860593500357),(1572,3837359659931050475552),(1573,9408924972110023606472),(1574,33853944681730844303654916),(1576,463906499438460975),(1577,3320796784321257635912),(1578,1135030266232520913),(1579,7674638256168252850309),(1580,210474894029341685010047090692),(1581,631416522428858307262317821990),(1582,563017030878896181),(1583,1076486768202145926),(1584,107763146399804),(1585,6510329921),(1586,119989724897865631441428550),(1587,9408979007059282010313),(1588,1013428677307343008),(1589,1035950524204638342),(1590,8523368657784315240595),(1591,69825095983130),(1592,1148550411634352305),(1593,77078356133924276428005582),(1594,1148557009174061263),(1595,131404995559591),(1596,124255820685381),(1597,569517707998579934010404946054),(1598,508963389319012425),(1599,572019281996005438),(1600,591805162583386717836973244550),(1601,968379483134885942),(1602,1148557009375387855),(1603,88254721147695765486141477),(1604,3837386689776091471910),(1605,3732416484562157569832648654241855),(1606,132506319233197),(1608,98966181159044),(1609,46734747738185),(1610,1121527164602957921),(1611,15839584420),(1612,15839584452),(1613,15503040581),(1614,127001982312508),(1615,12282159236),(1616,959367887847833733),(1617,972895731307823254),(1618,69825498570825),(1619,127006882062471),(1620,69520245219352135872135336),(1621,455617249159622868925638058020),(1622,136905171460193),(1623,120960709206217),(1624,1035925232349929606),(1625,1139540463198052540),(1626,1085497267669508272),(1627,139103389319341),(1628,53332421566496),(1629,68723839180832),(1630,8892344075504382976160),(1631,52232909922324),(1632,137454457340082),(1633,990910679573217413),(1634,463901001544704022),(1635,8523849793),(1636,968375087236694163),(1637,1148550411030347951),(1638,4464621033075992297545),(1639,1139548159443640494),(1640,8892344075504718635209),(1641,292768064733552672),(1642,1085494518957596873),(1643,9408920467961177399502),(1644,1148555360108077278),(1645,1148548761964372158),(1646,1148550411231813822),(1647,35737685082132),(1648,46733606690866),(1649,46733606707253),(1651,990910129816895621),(1652,140203706294462),(1653,8523368657784315347080),(1654,140204712902876),(1655,140203907473598),(1656,38387564205356125113475110),(1657,2140029502325107499012),(1658,129756667912356),(1659,116561655931021),(1660,972895731106570390),(1661,139102986543292),(1662,139103322087612),(1663,572010483352567863),(1664,972894631594926228),(1665,436884902143926289),(1667,572025878461554743),(1668,4686022496006085025847),(1669,1148541614534819985),(1670,999917878962176135),(1671,999917878962151559),(1672,999917328870719623),(1673,16711950551),(1674,139104396001444),(1675,119859250946183),(1677,4686036006804967137335),(1678,1139547611097432232),(1679,12080816263),(1680,4686035998007800373303),(1681,35737819324436),(1682,9335065931074456166606),(1683,1130525566757953671),(1684,572025879736934462),(1685,549710667369923768267649646695),(1686,1085497266528592041),(1687,1080990367828746281),(1688,1040455772226904199),(1689,8892402629995650343087),(1690,972894630990479507),(1691,15503753380),(1692,571992890830938160),(1694,1085485721992159433),(1697,68725181440053),(1698,571992890495352854),(1699,571992890495377430),(1700,4169459613796873543697),(1701,1135039063399170237),(1703,4169459613797343305769),(1704,4021858607171692167176),(1705,864792845495894069),(1706,1787976332609732614),(1708,16711688373),(1709,1148550410023805104),(1711,81917643251765),(1714,53330676531260),(1715,569519521424225367597751271558),(1716,129757875708073),(1717,120411020517526),(1718,999919528296767638),(1719,1139543209829441713),(1720,950367285595668612),(1721,8892344072204908527752),(1722,58035117810536893215408182),(1723,9408924975957911527607),(1725,1022421581367271590),(1726,828762948898160788),(1727,98967322140813),(1728,10256777048639016419346),(1729,100617462030484),(1730,65289853509024612403519621),(1731,423386197419933718),(1732,2089249138005804045390101610545156),(1733,1144046262788145329),(1734,7711207437308577259537),(1736,38386715538020300621275180),(1737,16711950549),(1738,14905541203348301398060),(1739,140203907473580),(1741,127006882062505),(1742,68727664943181),(1743,119859586490514),(1744,123709689569481),(1745,1819489987276906528),(1747,127008023060646),(1748,8855405520568055570473),(1750,1764713253186827332293595865694212),(1751,68723033915437),(1752,131957436235919),(1753,391858251249369095),(1755,4686036006804967399511),(1757,139103388999853),(1758,118211795820692),(1759,1148557009375518910),(1760,53331481927712),(1761,130857387614409),(1764,1130525566690705558),(1765,77077802650529023699435670),(1766,1130525566757953686),(1767,1004372544080191591),(1768,572025879535558743),(1769,117270416693082401068769324),(1770,14966595681),(1771,222105442885678),(1772,990909030104375444),(1773,72241804197143181134528713),(1774,1148554810352263394),(1775,136903694672041),(1776,16711606441),(1778,9372031486712457068718),(1779,954875284611965093),(1780,1139543211977056432),(1781,563001636575395866),(1783,140202632265851),(1785,563012080190726176),(1786,38388006895679902000422967),(1787,140204444541135),(1788,139101979844796),(1790,139103053717710),(1792,468430989786751023),(1798,6644473876),(1799,4649011904371877331020),(1800,1148538315932745878),(1802,47832447107091),(1803,563017029335531597),(1806,1747425245675167748),(1808,9408852905719624155286),(1810,508963937866604583),(1811,1139534415213011140),(1812,140204511600833),(1813,307043285955930541509908742220),(1814,999917878961578119),(1815,1040455223477985427),(1816,1139534415213011077),(1817,69826371084375),(1818,8302034716959037333646),(1820,38386900045993434027507756),(1821,123709689569425),(1823,1022438075987951764),(1824,119311306784854),(1826,136903760986196),(1827,130857387352233),(1830,1085498366040055973),(1831,2656412220204165152772),(1832,18135842874295424141901830),(1833,17531416839961858464342022),(1834,4169459613798484222000),(1835,40047658884367738124248332023035863209),(1839,4058752127205888040982),(1841,572013781216305199),(1842,999917878961954963),(1843,139104395854000),(1846,4686022496006420889679),(1847,572004986935435337),(1850,1040455773166289031),(1853,9187334333253415149718),(1854,8389304373),(1855,9408965508355497320620),(1856,27203967239142594794635270),(1857,314454301432251563378183651334),(1858,963883583378350217),(1859,178674532204588),(1860,81917307691044),(1862,459421593857802316),(1863,1040453574143393927),(1864,463904850171043881),(1865,3837386668332997222408),(1866,9372026980363782176934),(1867,37783101318059662709833774),(1868,463901001746030614),(1870,4169459613798484017169),(1871,8191210144476200812679),(1873,954875284611965077),(1874,1062973768954380456),(1875,1787996129121157170),(1876,4685914399718014181426),(1879,9187491977934352736390),(1880,4464575966839121977352),(1883,4685936917166730846270),(1884,4611978781543580901381),(1885,38387232159441056772317225),(1886,179771359150084),(1887,936859236700323973),(1889,31435871762645741338026025),(1890,161082346160172),(1891,8389492827),(1892,140204511600823),(1894,1004372540053184550),(1896,1035941177416278183),(1897,1085494518957334694),(1898,34156250045217882449068076),(1899,69827377856572),(1900,8191327264454119956500),(1901,5839167556),(1902,33249297426088229165522985),(1903,4058752127208505663561),(1905,623989487689483388551901577412),(1906,1035941177416278159),(1907,508942496182009897),(1908,8302034750498370273430),(1911,68723436593188),(1912,572024229798355023),(1913,4132561606655657492524),(1914,69826370871355),(1915,549493036112338963),(1916,3837206520499544596488),(1918,1148555359906676929),(1919,68726724976693),(1921,855784546662424726),(1922,27203708975711765798461486),(1923,508942496182009901),(1924,508967238012370989),(1925,30829748429675369062522886),(1926,468426593351049284),(1928,990910679573217301),(1929,1819524072808636460),(1930,4685981958661636407358),(1931,4685972948712528855103),(1932,982955826473883111824445194263),(1933,563017029469773901),(1935,554003234286264358),(1937,4169432579004298559535),(1939,2287643992259836583973),(1940,468430991934283783),(1941,468430992672546863),(1942,19647332235249081842548777),(1943,954875284611965065),(1944,46734143291397),(1945,4169432579004164341805),(1946,68725986828350),(1947,5704785973),(1948,88253614212431009995194372),(1951,508963938873499696),(1953,140204712927415),(1954,468412297619251205),(1955,35738289045525),(1960,69521425837986203972141206),(1961,572025878461669447),(1962,572025877991931983),(1963,1148557009375518903),(1964,8338883194402104443012),(1966,1010193228048634083570570797104),(1967,68726725025851),(1970,572024230267854903),(1971,69825297080375),(1973,140203907670055),(1974,16711491648),(1975,88255421988844984502124548),(1976,342312608973602825),(1977,4169432591651031146543),(1978,4169450606598088564753),(1979,16911966269),(1984,8892344072204908544196),(1986,140204511576257),(1987,1148557008100139191),(1989,29140078370836),(1990,572024227046481959),(1991,76171182090807096301387908),(1993,106115691372716),(1994,7121271975400583823510),(1996,468400752277233669),(1998,140203907670214),(2000,132504910110884),(2002,1783487578738401321),(2003,139104396042404),(2004,243207025671061508),(2007,9408924967161751478441),(2008,382836208453361669),(2009,1008928926910283980),(2010,68724644683836),(2012,77078356061862833830920380),(2013,69277554573364),(2014,76472860107361944447033504),(2018,1148555360108077246),(2019,140203907670182),(2020,1148555358832697527),(2021,3837314620635906121735),(2023,77077839584549018143350918),(2024,631424986754742959875395158166),(2028,9297978736457221152821),(2029,4538394495273078022217),(2030,77077211823232327721869353),(2031,139103322218702),(2033,4648867771589668995111),(2034,8892344075504718553248),(2035,8818012098225100103718),(2036,8818012098225838415945),(2037,7969930299079091871753),(2038,1076477972109123721),(2039,1040432131183337622),(2042,936859236565573641),(2043,9335070422577039343748),(2045,4169450606598088564777),(2046,1121519466880499797),(2047,100063947431989),(2049,8302034753246746378385),(2050,139104395952292),(2051,16711950420),(2052,8892371075658784489622),(2053,1085491219885859022),(2054,132506252427473),(2055,106115221299261),(2057,1076487319165960367),(2058,8818584118607547416748),(2059,16711688375),(2061,16711688246),(2062,3837359656632179826705),(2063,1148557009979424961),(2065,16711688244),(2066,136902150381653),(2067,140196054564916),(2068,7969930299079227113481),(2069,8818399452329718177942),(2071,1080995317645164711),(2074,1085494517682479280),(2076,124258304303237),(2082,139101174489277),(2083,1139543210366345404),(2087,1139543211977023664),(2088,1148557008704118973),(2091,131952670613609),(2092,46733271162933),(2094,76473450484245341910048944),(2099,131956831363177),(2100,1085497266528706735),(2101,1463705617251622956),(2104,1139543211104600252),(2106,53330676514864),(2108,1040432681274671254),(2109,140202699505868),(2110,4685936901221664596009),(2112,1148557009375469774),(2113,4685981960860659482665),(2116,75264155175732809044598825),(2119,626465972009548977187404972164),(2120,626465972009548977187404972167),(2121,4169401049959085973511),(2122,4169459609948582707241),(2123,4169459609948582846505),(2125,32989308690452),(2127,140203236188335),(2129,3837251556495415623687),(2130,1148555358832615535),(2133,126451958226985),(2135,140204712927413),(2136,15089765437608407670790),(2137,1130507972356915350),(2138,4169459613796068098093),(2141,139644487000129),(2142,126455112474729),(2143,1143967636028620855),(2146,9371981909726180876393),(2149,436896998315589697),(2150,1139534415481471136),(2154,9664471073),(2155,1148557008704340161),(2156,1017934476562047109),(2159,62128917127233),(2162,127007888842916),(2165,76472675527315820416999487),(2166,1085491220154384529),(2167,119861063303365),(2168,1764713253186938012756388855562244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cf454687cf1ba5 0x1f3e3a688850c66 0x5246c18a0f0b99 0x283e3008ed6910b) (w 0x221655a888505f6 0x1f6a2e8c5d11539 0x9343ec87d71586 0x2a1e7d081490272)) (q (w 0x2fec3f68d5b0841 0x3eba5aac31d0112 0x2a1c3f684210b0e 0x23c418e808916aa) (w 0x2fcc55b4a878faa 0x2a461f3824d1522 0x341c19d89750f9d 0x1f943ea8a910fb6))) (q (q (w 0x105478d8f550fb2 0xf9c25a8a870d4a 0x23c456d80890cae 0x1f3e56d80072156) (w 0x19040e98fa10841 0x128430989b7196a 0x2243f6858b0d62 0x2baa0e9c7cf063a)) (q (w 0x195c0e9831d882a 0x23c425a83e70112 0x74e78d8c528113 0x1a2c4e481fb0bc9) (w 0x28ac80689b68f9f 0x61437a4a878c76 0x1ae42be81a9035e 0xec40048421004e)))) (q (q (q (w 0x51433d848f0936 0x2ee412186130a66 0x133c4678185950e 0x162c58780070112) (w 0x22400384cf030a 0x21142fc8874830b 0x39f43ca8810950f 0x2a1c39686991002)) (q (w 0x61417684b50f2b 0x1a220c2c0070112 0xbb43ca48119d1a 0x3d623cac4b5000e) (w 0x2a1e2e08b250292 0x391c1d9862513d5 0x32448a49eb9b36 0x201c12f870b1d02))) (q (q (w 0x204420c878513d6 0x1f1c73785710e9a 0x204c40586a51e36 0x5dc5438a23102a) (w 0x61425a82ed099e 0xcc00485cf0112 0x1c2ff87dc8f8f 0x1f1e3e387d50112)) (q (w 0x201e40c802f1015 0x17fc3f8802f0fdd 0x73c4ef47ef900e 0x30c4d686c70dfa) (w 0x1f623f8c6a50192 0x1f1c04484f10e6e 0x24ac3f748078b82 0x1c04486a5100e))))) (q (q (q (q (w 0x201439b88268fdf 0x13c42ff8a210fde 0x6140448007096a 0x211a39bc5c10f8e) (w 0x195c25a8737063a 0xc7604481850f2a 0x22aa39bc1850fd9 0x3c6c32b87c78fe2)) (q (w 0x2243ca831d0d4a 0xc7617687eb0e6e 0x1a9478d8a210f8d 0x17a41768a5f096a) (w 0x1e5432b8007063a 0x1c4239bc089030a 0x1cdc54288851cfa 0xbb452f84b51772))) (q (q (w 0x1c0c280890bd2 0x10546294711863a 0x1a9478d8f550e22 0x195c18e85e914be) (w 0x12d404481850f2a 0x250a0c2c00705da 0xc7618b8ed7039a 0x17a620c86a51265)) (q (w 0x28b40bd8b5f188d 0x3407288e88e23 0xaf47c982b28e6f 0x2c00680728f2b) (w 0x1fbe5cf81968f8f 0x7dc32c844b0721 0x220c54e859f151a 0x20161d485c88fe3)))) (q (q (q (w 0x201e3078b1b1589 0x2d3a405c5831a19 0x178c0a8814907f6 0xfee64c8c970b82) (w 0x2a8a350c2cd0d41 0x2132409c5851382 0x22fa40ac2ed00ae 0x12541f04827997e)) (q (w 0x106c2d88d270a12 0x11347a944958d1a 0x112c2248a9c910b 0x7bc0fb85dc8897) (w 0x24562bf89d091d3 0x2722499c225127d 0x57c678493f8c92 0x94e12986e69383))) (q (q (w 0x13324e8c3df0b65 0x35c44be800b083a 0x57c44749df8d22 0x290a510c5f513d7) (w 0x3e3a516c4c30a9a 0x16cc619841b0012 0x31441734a438b82 0x297e31d8aca85cf)) (q (w 0x2a1635c85910de9 0x1f5a543c13d0e15 0xef44794a91805e 0x322c75b4acb9286) (w 0x3a0256dc3bb0ada 0x135c26984b70972 0x2d3e13182b695d7 0x5540af8fc710dd)))))) (q (q (q (q (q (w 0x364438e8d8096ab 0x1a1c25b84b90832 0x168c07e89308e3b 0xe5a07ec56d18de) (w 0x2ba43344b7d8ada 0x56c2ec4ae98b3e 0x28c41504b958c56 0x8f6124823c9463)) (q (w 0x926348894d1ae1 0x312a4a6c6130ce5 0x11bc2d24b9f9bee 0x16f47f486f2975f) (w 0x272437c4bb98d16 0x182c7634bc18ca2 0x29c25f9c7a50832 0x27244cd4a71826a))) (q (q (w 0x3ac043499b837a 0x311e67b81e4810f 0x2e4e07585971725 0x169a223c4470831) (w 0x313e189887b90f6 0xde40f481ed0bb9 0x109c3614c5391d2 0x13146ec4c6f8b3e)) (q (w 0x323e296850e9917 0x176a672c74517e5 0x12cc34182a31852 0xce43834cf18d0e) (w 0x32fc00e839c9a0b 0xcfc12e82e89a0f 0x181410f42e98d5a 0x34ee5b48c4a9a33)))) (q (q (q (w 0x167a69fc5691d2d 0x313a6a0c4730ad6 0x30141524c4f8256 0xcec0af85f51d76) (w 0x269628c89a4980b 0x335a6a6c1350b71 0x71c3a34cd7883e 0x20423a3c6610cd2)) (q (w 0x11947724d5784ba 0xe2c569838e88cb 0x1fbe0ab87ee95a7 0x170e31d85c10b85) (w 0x21626aec9fb0fad 0x128472b4d619b7e 0x35e619287d69ac7 0x94e19d815f04a5))) (q (q (w 0x32326c7c0570fd5 0x9141c64d998b82 0x1ae437a4d9b8646 0x1fd63fa82309b4b) (w 0x2bfa6d5c2ef0379 0xd2c5694aff84be 0x1f5c3f382cb1632 0x2c662c68cd695a7)) (q (w 0x37926dac48709ad 0xdfc1a583550c26 0x36e651187e086ab 0x1f74569869b0a3a) (w 0x371645b869a95a7 0x3ffa569c69915a6 0x1f7a6e3c69d058a 0x1f746e38dd392a2))))) (q (q (q (q (w 0x371c82387ea9b8f 0x2b4c3ee869d0706 0x3a22569c7e72046 0x38040fc4dc78272) (w 0xd040f8863302c6 0x7e64c581f89bc7 0xd040f8863302c6 0x37b61828b7e9bcb)) (q (w 0x1b2c6f8c4291899 0x19fc06684d11b5e 0x37ee12b86c7129e 0x31322f5c5eb0df1) (w 0x23cc4fc84d7003e 0x35b62c68d6c989b 0x169a6ffc3cf080d 0x2ef42424e038892))) (q (q (w 0x2f9628a8be49c0b 0x1f5a703c5951885 0x10c2044e09857a 0x13c204405180a2) (w 0x384e2c186b09c17 0x2f1a4d2c4a11349 0x2243f04bc7848e 0x38664d280898fbe)) (q (w 0x29c670c855314e1 0x153427780231ae5 0x35ce1d3851f0842 0x353270cc3cd1f01) (w 0x386400484a118d6 0x103c28f83a71ae6 0x29c404484a10a3e 0x1f5a207c7e7134a)))) (q (q (q (w 0x147c7c04a7195aa 0x12842dc8461074a 0x10415c4d4d8a3e 0xf3c0384d738086) (w 0x12841d2879d080e 0x376a1e7c1370a3e 0xf3c1268ab7206a 0x3534210851f0942)) (q (w 0x22451680890842 0x10821e7c40f0fce 0xf2c5408d4d970e 0x15ec6684ddb8a32) (w 0x103c6ed83ce99a3 0x2f1c0a98fa0879f 0x21640c2884c9bb7 0x386e5cc87d6909b))) (q (q (w 0x1952493c2c3124d 0x1e0c55b8bc70cca 0x106c161824d0856 0x4d456a8dda8857) (w 0x103c1e78c9f0856 0x1f5a1e7c7dd0fce 0x30343eb440f968e 0x3b5c0e682788857)) (q (w 0x43c17a4665862e 0x43e15e8a971732 0x15b43c1cb470fc1 0x26b463787f0952f) (w 0x24c418d830701fa 0x2a5c3c180fd8d4a 0xf3c3f187eb0fae 0x1e646388cb08f07))))))) (q (q (q (q (q (q (w 0x182439d47998712 0x113c31b87a70e82 0x19f435385d90bb6 0x21c436586c71702) (w 0x5b408790c510fa 0x27ec7c981e71566 0xbec13182bd02aa 0x2af43f6410f8646)) (q (w 0x43e0878263057a 0xd4c53987991579 0x1f9c3c1810f0fda 0x43e3eb8263057a) (w 0x1f5c0878325208d 0x3a087c7dd0fce 0x205442c42bd8046 0x113e4588856864b))) (q (q (w 0x188a304ca191105 0x170469b85c70756 0x2bec286478382a6 0x10cc21043dd87ba) (w 0x1e6613680b28a1b 0x1f5a3f8c1ff1a39 0x170442e48159cfa 0x228420287f090af)) (q (w 0x217628e8c6c8fe3 0x377440a90bb1c89 0x1a6c3f585c1005e 0x228684487f890fb) (w 0x1f723c9c79313fd 0x14a2458c227212a 0x292436786b91bee 0x1e0c0dc81b70b82)))) (q (q (q (w 0xd945424529805e 0xf6c54582a713f7 0x6dc294800f194e 0xbc6f085270f06) (w 0x21f42e08c950b36 0x132c66042a78d36 0x2dc73d43db8d72 0x187c1ae899b02a6)) (q (w 0x10841d18c991a6e 0x17046fb909f07b6 0x3a921d1c26b005e 0x11a44ac43db8c46) (w 0xff432985e708ce 0x2dc05d89df1fde 0x148c13585c1192a 0x21f46f0869d0d36))) (q (q (w 0x106c1ed40b7805e 0x1afc42181b90b66 0x325401780b70d2e 0x21f46f0826b0b82) (w 0x16cc1fe897c816f 0xe8c05b841f083a 0x17041538d31001e 0x144205bc69b10fa)) (q (w 0x194c37786ed04f6 0x3fbc34b8f8f0836 0x2a04007826b0992 0x2dc28e851705e6) (w 0x1a6c43e85c1192a 0xd7428086f4816f 0x170484f899b1392 0x82c1d984408177))))) (q (q (q (q (w 0x325405d86530b66 0x24dc21d869b06d6 0x21f42e0859b0836 0x52c0128c990c3e) (w 0xa9e05b83ad1a6e 0x1fac3de830d1289 0x1f5c69b814b01de 0xe8e05b83ad005e)) (q (w 0x21d43ff883d0f99 0x1f5c69b814b0746 0x2dc43e83ad005e 0x26c08886f48747) (w 0xd7457683a30142 0x179c2d981791392 0x52c01282a707be 0x24dc64c8d370c3e))) (q (q (w 0x170420d843b075a 0x2443e836b0b36 0x27ec3294111816e 0x170464a84690842) (w 0xe8e22e84a8854f 0x32541d182a70135 0x1f5204dc59b0b82 0x325431287e71162)) (q (w 0x25f451980270356 0x2c43e85c10222 0x1f7a05bc0b70012 0x148c3f58111902a) (w 0x2de017869b016e 0x943fd851d19d5 0x170405b83a9100a 0x3c42e87fa8357)))) (q (q (q (w 0x170469880b70356 0x3bc50386668357 0x94576809b8136 0x326469b86011afe) (w 0x423c1b58c950c4a 0x170405b8de1005e 0x1804128809a81df 0x9c01585c7141a)) (q (w 0x423c26480ef1466 0xabc20d84670a22 0x18942f385b302f2 0x378405b836b192a) (w 0x1704179869d005e 0x48c2a0812e8057 0xaac6b5836b0a0a 0x3a9430d84210166))) (q (q (w 0x2a2c10481b70416 0x325401583d718ee 0xbc6f080b70b82 0x422441d402b8d3a) (w 0x76c472409b8fee 0x1a6c05d8a0d0c3a 0x6ac6f0809b0056 0xbc05b80370b82)) (q (w 0x20ea015c7d90fce 0xdc42d8de11142 0x25444e1802f016e 0x1fc2015c7d90056) (w 0xbc05b802b1bc2 0x1c8c838402b8fb2 0x1f6a04dc02f1bc2 0x244e8402b8056)))))) (q (q (q (q (q (w 0x25f40ef81530836 0x2de2e08c991a6e 0xae3ec90170055 0x3b5a05dce7d1095) (w 0x146c3f140ef8626 0xac0d5c69b025f 0x946154869c8413 0x6e426686bf0d2e)) (q (w 0x107c1d883db0016 0x149475780b70836 0x5f42f1802f0a42 0x1afa153c5c10bca) (w 0x136c1ed8cc10372 0x289405b841b083e 0xaa405d85c10a46 0x1f5c34d82a70d3a))) (q (q (w 0x17940be85e3005e 0x118c75740bb8b82 0x13341288cc0854f 0x3e3c0dc800b0d9e) (w 0x5e420d841f07b6 0xbc2e085e70b66 0xf6a0bcc5250a42 0x2a2c0db8ea50872)) (q (w 0x170429280b702f2 0x1a6c05d87e3005e 0x107402540b78fd6 0xa9c00680091f1e) (w 0x14842e083311bee 0x15f46d240bb8a4a 0x94618989ba82f3 0x4943f387db0faa)))) (q (q (q (w 0x171421b842f0b6e 0x162c37a89c90c3e 0x179c15681790842 0x427c3f1869d0176) (w 0x1a6c2e080b71bee 0xac80b87eb0412 0xdc3f040b78fb2 0x1f640178209016e)) (q (w 0x1014491809a816f 0x1704307869b1a3a 0x14843f1409b805e 0x1fac01781108177) (w 0x3302017c0bb0136 0x1a6a04dc6bd0a7a 0xac3ec80b7005e 0x1f6a015c7d91bc2))) (q (q (w 0x2c3cc402f858a 0x30cc20d9090816f 0x2ee2e08a8b0ca6 0x82613380cf0521) (w 0x1804153c3190d95 0x130428b84e68553 0x10845b58a648557 0x297c2c8859906be)) (q (w 0xab63f3863b1822 0xc34157c6030d95 0x1d3409582e4858b 0xc342b58567058a) (w 0x88c03785d4858b 0x1f7419c8335041e 0x4e44ab837706f6 0x95c13a82730036))))) (q (q (q (q (w 0xb144a387bd0256 0x24143ed830d055a 0xab636e802b0fda 0xbec36586011ad1) (w 0x192459284e311da 0x1f5c16686a1195a 0x1f6a156c7df055a 0xab43f6802b1a42)) (q (w 0xb1666387ec855b 0xdc198c9c30fc1 0x165c5c1435f8fbe 0xab419887de8747) (w 0xb34167835f0fd6 0xab46c987e2855b 0x1e4a156c69d0fbe 0xec38d42cf861a))) (q (q (w 0xcc612b82a1053e 0x26bc06b81551855 0xfac66f435f9a8e 0x244c3eb82ad04ae) (w 0x1f82156cf6d0056 0x1f8a1edc1ab204a 0x1fea1edc3db200e 0xf6c17544059a26)) (q (w 0x364c64e87de85d7 0xbae3f182eb0fd6 0xf6e19d833913b5 0x10ee1508aff0549) (w 0x1f8c1758d930809 0x10163238cda85d7 0x1082220c2571e59 0x1fb205bd08f016e)))) (q (q (q (w 0x215c17544a99ba2 0x1ee420e84348997 0x35643c181b904da 0x1b0426587ed1bee) (w 0x3204004800d0fb6 0x13c415682eb195a 0xac14a83e70b82 0x356401b426d8cae)) (q (w 0x1f9c5cf84a8886b 0x189421a87eb04da 0x13c41f387db195a 0x13c47fe87df05d6) (w 0x9b61f382eb0b36 0xa546fb864b0175 0x24a474a44a98056 0x3ecc13d80b3203e))) (q (q (w 0x186c3668c330ab6 0x3fdc64c800b0012 0x39141f584d70726 0xa5434d89c31ab2) (w 0x1f6c156859b0056 0xbac2e0826d0fc2 0x166c4e1855c8017 0x9ee13687e105d6)) (q (w 0x2fc4545400b8016 0x1f9c31285c11486 0x1fac5268e4487d7 0x95c3ed90d70d36) (w 0x2da265c02b0fae 0x2ec254861b0376 0xac14a83eb1802 0x17f423e87e107ce)))))))) (q (q (q (q (q (q (q (w 0x32b42e082ad0faa 0x1f9c00584cb05d6 0x2c400740b784da 0x43641ee874b21de) (w 0x390426082ab183a 0xab401582950d32 0x356405b40b18b82 0x1f843ed800b0162)) (q (w 0x39f43f5400b84da 0x1f5c1568d1d0163 0x1f6c4e187df1ab2 0x2de13687e10016) (w 0x270c05b81ff04f6 0xf9c13687e10016 0x1a6c28e87e08017 0x2c3ee87db086a))) (q (q (w 0x25446ac8110816f 0x2c05b87eb0fba 0x258c175400b8fb6 0x2de156800b0faa) (w 0x2c2e08ddd0589 0x41a05bc0b70fce 0x2b1c57140bb81e2 0x99404d842081e3)) (q (w 0x25fc66781bd16ca 0x1a7432482d11b76 0x17046568df70d66 0xab401582950fd6) (w 0x2dc005836b05d6 0x14f426c855a8137 0x15042838122820f 0x10842d987fb0b1e)))) (q (q (q (w 0x34dc325820b09be 0x99413e8369037a 0x1a6c2cd81071982 0xb442e08b911b76) (w 0x1fac34e836b052a 0xac156800b016e 0x1f72083c2eb195a 0x34dc53b909707fa)) (q (w 0x41c36b8283172e 0x1fac3ea8b910fce 0x32b431285c1016e 0x1a74168869b05d6) (w 0xdac156802b052a 0x1adc80a41078016 0xbac65681070d6a 0xa5434e82d11b76))) (q (q (w 0x2c1b582ad0056 0x41e2e080b70fd6 0x263464c82831bf1 0x1a7416881070c36) (w 0xdac156802b052a 0x170405b87eb0016 0x330413f86d88017 0xae35a85510986)) (q (w 0x1fea005c09b0015 0x2b1c206409b8a3a 0xc4c41640b787aa 0x44635588be820f) (w 0x3fa0ddc64718e9 0x82e150843b0c0a 0x435a136c62d1d2d 0x4d4409427b9bfa))))) (q (q (q (q (w 0x9fe1ca8d9084fb 0xa0e18b839b0d89 0x230c446810d15c1 0x2a22086c58318e6) (w 0x30e4378841b08ba 0xb343eb42ab99ae 0x1324071850a855b 0xb3606b88a6858b)) (q (w 0x19ea168c3351a09 0x308c3098aaf085e 0x1a2c35d8bf90842 0x165c5b48359150a) (w 0xdac46c42eb944e 0xb2c3eb43698d32 0x2c2be8cd68597 0xf565c286688737))) (q (q (w 0x2baa1eec6031189 0x36cc72843eb98fa 0x1b1c4f8867f0182 0x10be12b83191b5e) (w 0x74a21ac61317f1 0x2e7479141d3896a 0x132e59687d68953 0xe2a266c68d09d5)) (q (w 0x1f5a26cc38f1ade 0x364448b450191c2 0x15bc2cf45059106 0xd042f4451d8896) (w 0x2c344a98d9d0ae6 0x14963528e33153a 0x1ca294c0e30a1d 0x247a039c09f18ae)))) (q (q (q (w 0x43bc64c453d8936 0x34cc379455d8c1e 0x165c60b45b38c86 0x178e186894e8bab) (w 0x194e20f858d1869 0xa0a133c2670fad 0x75404b42838d0e 0x18bc1ea4097823e)) (q (w 0x199e67d842087ab 0x2032350c1cd15cd 0x2ca41bd8c5d0382 0x11dc1fc46bd8612) (w 0x2ac27e46bf93ba 0x1c0c47481fd1022 0x2346ce83ed07de 0x1a942ff81c507aa))) (q (q (w 0x23602d805908ae 0x115c0468e971359 0x1c240558ea6811b 0xfb468c87430e7e) (w 0x13e4249839709f6 0x1a9404684bb0ae2 0x1f5a046c05b00b2 0xa2c3eb41438286)) (q (w 0xa2e14787d683fb 0x1f5a147c8810fad 0xb043eb428d851a 0xc8e19187d68583) (w 0x1f5a148c2910fad 0x9bc06942938526 0x33e06787d681a7 0x1f5a142c2850fad)))))) (q (q (q (q (q (w 0xa1c3eb40d181a2 0xb2616487d6850f 0x1f5a0a3c1470fad 0x98c3eb42bf857e) (w 0x99613287d684c7 0x1f5a190c3210fad 0x5343eb41498292 0x5460a887d6829b)) (q (w 0xb5216cc26f05b1 0x9bc0a942d584de 0xcb6137832c82a7 0x1f5a194c3290fad) (w 0x26643eb439793ce 0x2e613780b88927 0x1f5a2efc5df0fad 0x28143eb42f585ea))) (q (q (w 0x1b364bf87d68d8b 0x1f5a367caf70fad 0x2b343eb46ed95be 0x1c6e48487d68ddf) (w 0x1f5a391cb6f0fad 0x22bc3eb47839816 0x1e6646a87d68f27 0x35c23dcc8df0fad)) (q (w 0x30bc3eb47cd84de 0x1fde6c187d68fe3 0x1f5a3ffcd7d0fad 0x2aac3eb48059202) (w 0x204e4f487d6901b 0x1f5a40acabf0fad 0x35d43eb483d9e06 0xb7e16f87d69087)))) (q (q (q (w 0x1f5a06ec0dd0fad 0x2ad43eb485794ba 0x1b8637087d690bb 0x1f5a43ad0af0fad) (w 0x40e43eb487d9b76 0x22865ec87d69103 0x1f5a457cc3f0fad 0x9bc01b44e589ca)) (q (w 0x16ae13785aa806f 0x1f5a427c84f0fad 0x9bc64846078c0e 0x23565d987d69163) (w 0x1f5a46fcbb50fad 0x2cf43eb45d38ba6 0x239653987d691c3 0x1f5a1a7c34f0fad))) (q (q (w 0x1c343eb45e18bc2 0x23b664687d68e1b 0xdc2336c66d0fad 0x9bc68f437184de) (w 0x241665087d69203 0x1f5a401c8030fad 0xfec3eb47958f2a 0x24265a787d687f7)) (q (w 0x922489cc250fad 0x2bd43eb424984de 0x247e6cd87d6922f 0x2a3a104c2090fad) (w 0x36643eb426f84de 0xae01587d69247 0xa423ebc98f0fad 0x367c04e81dd04ce))))) (q (q (q (q (w 0x20471a837f0696 0xbec82c409d9366 0x220c22988be83bb 0x2c4a45fc6a50dce) (w 0x17e411449299e8a 0x66c55383f6926f 0x251e09d8278928b 0x3b1c16e8b851e09)) (q (w 0x2c3476b8e6d0cc6 0x4324a8c6a51b3a 0x1a5a086c7f30a32 0x335a34bc6bb04ca) (w 0x16e465e8da116be 0x13040c549598b06 0x1a44496418b8a26 0x104402288050bc2))) (q (q (w 0x1c22208c8e1080e 0x84a4b1c3f52146 0x2d9a109c6051d8a 0x3c4a4bfc4c10a2a) (w 0x4ac3a68d650c72 0x266618c894e931f 0x15342108bdd1159 0xaf24d9ccaf0aa6)) (q (w 0xe9449684091c5a 0x368461685810982 0x154c2a685190842 0x13fa15ec9b3195e) (w 0x2c32127cd87049e 0x163437849b39b22 0x71c76b49d18d72 0x71e09d8317032e)))) (q (q (q (w 0x10dc3478ea30521 0x23d45629047100e 0xa43ec49df9af2 0x10824f4c7e313cf) (w 0x14641a48a9b0212 0x1f6c4f487ea8213 0x43ba1a4c33d0682 0x144c7138cf9170e)) (q (w 0x193c6e149e98982 0x27e45a18c4c940b 0x283609d8d50940f 0x134c26b84290e39) (w 0x289e0a485cc944b 0x136626c9045153d 0xcc44a182d11719 0x189c6a74a33819a))) (q (q (w 0x4a452c4a4388fa 0x293610790949493 0x7ce0f981f712d9 0x1b1c6d786a919e5) (w 0x8540f9866883ef 0x303c15c4a598bf6 0x41c464885e94bb 0x97c06f4a5f85f6)) (q (w 0x2e6c4a082a5007a 0xe4438c815f0bea 0x181a1c8c33b0e7e 0xc2c4164607826a) (w 0xb8610a82e094e7 0x2662246c48d16c5 0x43542d34a89817e 0x1294547c7e31517))))))) (q (q (q (q (q (q (w 0xe94203846d0942 0x24b447d8cc0952f 0x15142af84c30a7e 0x15c60383e521ca) (w 0xf962cd8a9709e2 0x34f41d288e30a19 0x1f846de8a890fd6 0x155422743e587ca)) (q (w 0x14fe1f287e28a1b 0x4dc496802300e1 0x31ac6b185b90492 0x1c63ce84a1074a) (w 0x1b401182491259 0x22543ed4249874a 0x1fac05f8e1900e2 0x9240078d350842))) (q (q (w 0x14fc3ce8a2d0aa6 0xf9454b83a50a1a 0x1c415e87e280e3 0x1a6c3f4407187ca) (w 0x157a038c0710493 0x1a440348b050f3a 0xdc4496840104de 0xe9403880091202)) (q (w 0x131486c80d280e3 0x1c427384ef0d22 0x122c0304071874a 0x131421087cd001e) (w 0x122c6ff4061874a 0x238400740d38842 0xa22137c3a500e2 0x1e4a069c0d3092e)))) (q (q (q (w 0x9ba1b8c8810d22 0x1c41b883a501a6 0x28b42368a8e81a7 0xdc40078289094a) (w 0x34c1d2807111c2 0x11b42528a8a80e3 0x9be02b87e081a7 0x1f8a144c30d0f19)) (q (w 0x34e038851f01a6 0x102c02180410575 0xf96582842086e3 0x1eea200c68b0d72) (w 0x5342e6448b809e 0x147c3f144978c26 0x265c3f544e780e2 0x34b453944ef8c1e))) (q (q (w 0x31bc282450d9b1e 0x1f942b684bb1de2 0x1a9418e86890fc2 0x289c12b82730a1a) (w 0x139c06980710a2a 0x4e42e285bd1932 0x14161d284ef0b9a 0x15c2b680fd0fd5)) (q (w 0x6647fa85da8a1b 0x21642fa853f82be 0x4e4282850d0ff2 0x171464c85cd0b7a) (w 0x1c428a83a509de 0x14fa277c4e701a6 0xe943ea87e5217a 0x18044df450581a6))))) (q (q (q (q (w 0x141433e85bd0b8a 0x19e2282c057074a 0x102c029819b041e 0x2d842ec83b30c4a) (w 0x1f543f290bd02be 0x141409c89490b7a 0x2ec2282c0d3074a 0x1fb42e18fc703f6)) (q (w 0xa5427780d30a0a 0x19c4233870e83f7 0x183c62088b91182 0x14543f04505874a) (w 0x7ee0fd850d80e2 0x14fe320859917dd 0xe940fd8533119d 0x2a14210453f8a7e))) (q (q (w 0x14cc4678fa10a7e 0x1faa299c3a503f6 0x5240c3853f885e 0x143402b81fb0a66) (w 0x14cc27787ec8a67 0x186261806089df 0x13bc4a4853f0291 0x7ec0c3850d00ae)) (q (w 0x23f41968a1a83f7 0x1ae429d854117f2 0x4e4630432d86ba 0x1fac1d28289061a) (w 0x1c428a87e100ae 0xcb456e86f289df 0x26b43ed87ed06b2 0x184c3ec84ef0fd6)))) (q (q (q (w 0x25242e6868b0c02 0x7ec1d28fa1043a 0x1fac18c878c865b 0x1952196c32d0272) (w 0x9bc19644ef980e 0x1f62137c0710a2a 0x804277432d83f6 0x26b4300867b0ce2)) (q (w 0x28a2277c7ed0fd6 0x5542ec81970c4a 0x17d464f8c0f10c2 0x4e40a887f90b7a) (w 0x87402b83250b8a 0x43c3fb84ef0c1e 0x195c1f3832d1522 0x34c28f85230a2a))) (q (q (w 0x9bc24b807109c2 0x78c3654325874a 0x109c2b389e083c7 0x169c2d18cbb0892) (w 0x195c0f187db0256 0x43c28a87e10fd6 0x139c13783e70cae 0x1c406983250a0a)) (q (w 0x1faa0f1c1fb0fb2 0x14140fdc0bf1332 0x122c1b8426f81a6 0xdc651d8276864b) (w 0x2972277c7e10766 0x13bc20581a30342 0x145405f80d3015a 0x9bc3f6813900e2)))))) (q (q (q (q (q (w 0x1714309815309ce 0xcb44a4802d074a 0x2b64a4802d001e 0x217c14489271059) (w 0x1a420583b306e2 0x184c0a980ad02e6 0x4e401687ed0c1e 0x34c1d289490b8a)) (q (w 0x9bc05f832d09ce 0x54a034c0710a2a 0xccc06b8e4d033e 0x1b9437488a50c4a) (w 0x9dc340850d0ada 0x1a405f832d01a6 0x9bc3f6802d0272 0x8740fd402d89ce))) (q (q (w 0xc92016c3a5005a 0x217a034c00f181e 0x39fc3f68955135a 0x102c1d98c6b08c6) (w 0x184c66a8009004a 0x1ed403086010c1e 0x1714582868d0966 0xb471f8dd91292)) (q (w 0x34c0388515074a 0x2619681e309ce 0x376444084c500d1 0x125c0f180d31c7e) (w 0xcb40048263074a 0x303c1928804805b 0x98c1d2849701a6 0x261968009005a)))) (q (q (q (w 0x22da016d0690d99 0x1c400484cf07ce 0x186033848c8013 0x1a61a78e090571) (w 0x3a038ca810e45 0x2b66de87f1019e 0x1b2c36386591531 0xf0453584f881a7)) (q (w 0x3f20cfc56b0c52 0xe438540fd8ada 0x30640808b3a8343 0x1e7c3d189e10e0e) (w 0x4060e7860b194a 0x169c627844918c5 0x1e220f1c6c70d4e 0x73433141fb968a))) (q (q (w 0x876184822304e6 0x426a01fc03f1ca5 0x73c1ba426f85fa 0x402111c2230cc6) (w 0x1b1c4d68c6f05ba 0x23e2080c6a51106 0x1ecc210428997ce 0x5ec192c63b1456)) (q (w 0xdc60e08942865b 0x3332205c44917e5 0x235c15c448d88fa 0x3bda262c36b052a) (w 0x28241f044e78972 0x3c7a277c51b14f6 0x141631383d51c4a 0x14361ca847507e1))))) (q (q (q (q (w 0xd32299ccd306ed 0x1c14670453b8196 0x16c424a80f68a7f 0x260207bc68d0a12) (w 0x1b9c39d867d0ed2 0x7a478f449597b6 0x107c27741e9970a 0x18cc58644ef8016)) (q (w 0x132407285108aa7 0x25b401d88a68b87 0x95c6d78a328c53 0x3af22f1c30d0bc6) (w 0xf2425c8039019a 0x324c28684d71662 0x2baa066c47d072a 0x3c4c6b244b99196))) (q (q (w 0x1c8e4c982908a1b 0x1a6a0e9c1d311e1 0x2fc14847898a32 0x2bac22284208f27) (w 0x400a3cec5570a9e 0x186c37484210aca 0x1ee436d86a30d6a 0xa7a3d1cd79026e)) (q (w 0x1c1601487d90e0a 0x4223ddc5ff2145 0xcfc45a41098b0a 0x16438287bb1ede) (w 0x17fc01487d902ba 0x1e7487587a28f9b 0x1f9c11487bd0f9a 0x243a3cecd790bfe)))) (q (q (q (w 0x277c604814d0696 0x1f742678d790f3a 0x403c3de479d8212 0x13643f3822920b2) (w 0x17fc1cc879d05aa 0x1f6414d81090fba 0x1a64014859b0faa 0x1e762ab890a8053)) (q (w 0xa6c8668c691f79 0x1e8e2cd87fb0a3e 0x166c3d1829b0211 0x1164458850e8213) (w 0x130428985b109d2 0x15c3f085811c62 0x1e8e2aa8d930fd2 0xc7c1938b390169))) (q (q (w 0xa6c26c838b071e 0xa426a438b8666 0x1442014c4b30196 0xa474887e507ae) (w 0x166c1c588a701ae 0x1fec2c087df083e 0x1a6416a87d50f46 0x11e43f64029852a)) (q (w 0x457540298052 0xc543838727027e 0x32c82c88f30606 0x111412b8de30717) (w 0x11e43f68029030e 0x4243ee87a30fbe 0xa7c1a4838a8967 0x166c2e085e702aa))))))))) (q (q (q (q (q (q (q (q (w 0x61c22282570d82 0x1fb425987e507ae 0x4243ee802908f2 0xa63d187fb0fbe) (w 0x17e43f2817b0fcd 0x1f743fd80290be6 0x1fa2014c7a30212 0x1e8c3fd838b9a26)) (q (w 0xd8441b40298052 0x1f7a259c4c10a26 0xa425944d58196 0x3492259c0570fc2) (w 0xa420e87e90a42 0x12cc3f4441d8966 0x14841c189148967 0x1ad436b84b314ea))) (q (q (w 0x1554014841d0842 0x9f613e84208707 0xe0c3ef81dd19f9 0x10842a7877e883b) (w 0xa43ef81dd083a 0x35e45f540298706 0x162439241dd8052 0xd2c1c68239016a)) (q (w 0x1ad46bc8cb303ba 0x4d437085550f72 0xa46bc88f50052 0x3da0eec7df0aaa) (w 0x8e6346858114f2 0xa41c1cd790ccd 0xd8401487b90472 0x4d455284208473)))) (q (q (q (w 0x107611c855706c2 0x1f743f382290f79 0x4d437084dc8967 0x56408480290ba6) (w 0x155c1b0841d0842 0x16bc45041598472 0x8e60ac80290dc2 0x1fa220ec62508d5)) (q (w 0x6f226cc0290ba6 0x8620d80210106 0x840a68c471005 0x1b5434586b71672) (w 0x3e471a40839af2 0x27c03987c70082 0x27e4b1874280e7 0x141c3008b3708d5))) (q (q (w 0x2d4040809d0106 0xccc1c6823b0fce 0x16b42d4854f0212 0x136411c87d50bfe) (w 0x5642d780bf0e36 0xa46bc81dd099e 0x141c20e88a281f3 0x2d4040809d01ae)) (q (w 0x16a42a7823b06fe 0x1fb40df82390b5a 0x16bc05f871b08f2 0x2e240148d7902b2) (w 0x35e40ac85af01f2 0x1eea04ec1bf0052 0x27457580b582ba 0x8e43ea81dd088a))))) (q (q (q (q (w 0x574382409d89b2 0x8e43ea81dd15d6 0x5642d7859c81f3 0xdfe0df80291af2) (w 0x11ae00280c315d5 0xb6c30e8b390041 0x65c4b983f50106 0x2d437e4021833a)) (q (w 0x27401081410e4e 0x5642d685af099e 0x8e43ea85ff08d6 0x42401484d9088a) (w 0x2844b9402183ba 0x5440cc807900a6 0x954148866d0272 0xa043444079853e))) (q (q (w 0x1c2c35683d70ef6 0x5741fa8aff0fca 0x2fc3f6807902be 0xccc07c843b01ae) (w 0x84107837f071a 0x16b42d485af0aae 0x11ac6bc847902b2 0x111411c87d50bfe)) (q (w 0x774084802909b2 0x40648aea8043 0x1f740ee84450042 0x155c2a784210212) (w 0x1ee435a83828043 0x12ca03cc0290042 0x183c09a85b70922 0x846bc86db0212)))) (q (q (q (w 0x8e43ea85ff0052 0x1e603c858109b2 0x11b424887c50cd5 0x1f9c09a85810b6e) (w 0x183c30d84211002 0x1b6c35a860100f2 0x8e43ea80210f72 0xa46bc81090ba6)) (q (w 0x8425681dc8043 0x1ccc19c88fe8043 0x140528535114e 0x12f456b400584ae) (w 0x25b2014c2e7053a 0x23c203cc3411f1a 0xcf471c40839bea 0x34a45648d9d1dea))) (q (q (w 0x27635289cf0c4e 0x2d63bb877d18c9 0x112c318857308a1 0x42666387da81f3) (w 0x1fea0acc7ed0fd6 0x566278815900ae 0x1f720ceca130a19 0x26743ed41dd9362)) (q (w 0xa0635283510473 0x293a173ce470fa9 0x21743ea437f9502 0xa041b287ec8707) (w 0xfc400981a08503 0x272457441a187f2 0x2bc474e4245848a 0x3d921fcc7e70f7a)))))) (q (q (q (q (q (w 0xc746ca443b910e 0x3f3c2f344458682 0x5243ea44518bca 0x106c20f855a8293) (w 0x2ce4098838e88d7 0x12ce2408f74895b 0x1c20d7c1af0fa9 0x385c672434f869e)) (q (w 0x2e045ab874289b3 0xa2a26ec0c30e12 0x147438e450784ce 0x167600d81948a3b) (w 0x21a2146c68f0519 0x1a2d4c6cb1a82 0xeec48d45ad8bf6 0x17d4003461b8c4e))) (q (q (w 0x19b62f680068ccf 0x1082356c5f71d85 0x336235bc17b14ca 0x1b562c9869f0d16) (w 0x1ade31d89d10d6d 0x7120f2c24703c9 0x109c30646e18692 0x1c163018b72884f)) (q (w 0x1c2e05f892f0fd5 0x1c6e0c285df0fd1 0x98c2658a611951 0x245471d8d0a8e3b) (w 0x1f744fe8ad68efb 0x1f7c3be87e30a3e 0xc4c09387bd0e36 0x49406b80eb0fc2)))) (q (q (q (w 0x1f8c7a187eb0fca 0x3d4415d471b8256 0x162c1b2871b107a 0x4ac3f1812504c6) (w 0xb8e03f82e28e37 0x1c6a3bec12b0fc5 0x5643f0471b9522 0x21fc06a86c482b3)) (q (w 0x1c6c1b5826302b2 0x3523bfcc0f0efa 0x1dfc3f4849314ea 0x39c14780e70efa) (w 0x1b340a6839681cf 0xa3c60782810fd6 0xdac0ac80eb0dda 0x377c549477f8e36))) (q (q (w 0x2c07588db0a36 0x1bb46f081808f47 0xade0058263056e 0x203448b80630fbd) (w 0x8c04b40638fc2 0x45c089811500ee 0x1c745308c0f10ae 0x132c0318a750ff6)) (q (w 0x1e8c15b80e1001e 0xdac13181270f7a 0x2c073877d024a 0x482011c77f0fd2) (w 0x18e07582bb05c6 0x75c6cf87c70131 0x20445680730236 0x18a039c4910b0a))))) (q (q (q (q (w 0x49413180639522 0x1fa40ac8585057e 0xdac38d80230582 0x1de09387bd0efa) (w 0x155c2a780730841 0x1b8479f88f880e7 0xe5433f84b71116 0x3d1c17f84d709a6)) (q (w 0x1f9c3ee82271dce 0x1cc87684a320ae 0xccc607835b037e 0x1f5409286c100ee) (w 0x3ac3f6812b057e 0x1f7c09387bd0b0a 0xdac38d815910fe 0x8c16087e90efa))) (q (q (w 0x1fac140806280e7 0x161409387bd00e6 0x98c3be87e902b2 0xafc38d812506d6) (w 0x2462011c0230582 0x18a457540638942 0xbec39140738662 0x1ec4464407793fe)) (q (w 0x266291809a812f 0x256204dc5951a1d 0x2c61c40e78a32 0x45e78d88f0822b) (w 0x1e520acc009115d 0x132439b41d784c6 0xb8e2f88b94856f 0x23c2170c5f105c1)))) (q (q (q (w 0x7b40f4435b882a 0x7b6317826c83d3 0x3e2016c6d10059 0x4f487840f98782) (w 0x24e2f9809284db 0x1a3c3628dab0519 0xf0651e88f0851b 0x1f5211fc23f0fa9)) (q (w 0x90c3ea42418482 0x50e0a187d48487 0x1f52119c2330fa9 0x9343ea424b8496) (w 0xb1e16387d4849b 0x1f52161c2c30fa9 0x8dc3ea42c98592 0x1be03787d4846f))) (q (q (w 0x1f52032c0650fa9 0xafc3ea4147828e 0x5b60b687d4857f 0x1f520b7c16f0fa9) (w 0x5dc3ea417182e2 0x5d60ba87d482ef 0x1f520a2c1450fa9 0x1b43ea414b8296)) (q (w 0x68e0d187d480db 0x1f520b9c1730fa9 0x69c3ea42ad855a 0x6960d287d4834f) (w 0x1f520d6c1ad0fa9 0x61c0c141a98352 0x5fe0c3817e8307 0x54a0c0c1870301))))))) (q (q (q (q (q (q (w 0x61c16b4153830e 0xb660c382d885af 0x354a16ac18705a9 0x4e43c94187830e) (w 0xc5c5068ed6882b 0x128e2cb8bf48923 0x1722264c60101fd 0x77c0a945238292)) (q (w 0x6b20efc5c90b8a 0x5d42f3454f849a 0x18cc79586e68aaf 0x80e101817e8bcf) (w 0x1312362ca0f0b99 0xb0c1c744c582ea 0x2f9c43d46d1849a 0x6a238dc5a70892))) (q (q (w 0x3324007471d828a 0x153a012c0250346 0x192437b41a38586 0xff4285436786ce) (w 0xb241c443fd8a22 0xf561ea88f88a9f 0x6f239bc00b0fc9 0x2af211bc243046e)) (q (w 0x17323bfc1750586 0x287a3c9c6110756 0x13c3ad47958982 0x155c7c982c307be) (w 0x1d6e126867a87bf 0x60224dc49b0c22 0x24fc37a47a380fa 0x1ea43f547b98dee)))) (q (q (q (w 0x3bbc4d582748f53 0x1ca439d830504b2 0x1ca60a581a684b3 0x1f160b980ed0571) (w 0x1eb23e3c3091e0d 0x1704327845d01e2 0x1be2078c3d11b86 0x2d84312868511d6)) (q (w 0x328a327c15f152a 0x52c51747ad98f6 0xd4c03847cd8b82 0x340448083e080e3) (w 0x55460147d58836 0x189c572816b0aca 0x31fc5ea8f1482d7 0x1fde7668c048fe3))) (q (q (w 0x5aa145c1490515 0x13043d6416b81d6 0x1040228ca28f5b 0xa2e133828a8ff3) (w 0x9a415c816d0379 0x32aa400c7b706ba 0x20360df813b0436 0x7ea3ffc1490ffd)) (q (w 0xce412b84410c52 0x6b60ba81ac83f7 0x23ca220c621001d 0x426a310c01f003a) (w 0x113427d482d860a 0x2a1c20c444d89fa 0x13ee74b86031dde 0x20de68c89db0cc1))))) (q (q (q (q (w 0x1ddc000839f1f95 0xa21cfc60309f6 0x5d453b4029852e 0x13ee0328c44852f) (w 0x75615981d5034d 0x2d4219ec33d0aa5 0x41440dd8b5b16ca 0xac42a4553889e)) (q (w 0x23d482381ff02f6 0x35e43078fa70b82 0x117e22c845e907b 0x153a42bc9e50a21) (w 0x2166126854f86b2 0xc8c6ae816d03ad 0x219c3c1844e83af 0x1b3421885b290bb))) (q (q (w 0x1acc30a8b650da6 0x3cdc2a8884a8b67 0x3cdc42546159182 0x321430a84211882) (w 0x219c417885d089e 0x37f45a88cec8c2b 0x20ba369cc851882 0x113c369884b1e6e)) (q (w 0x190c4e8444f90ce 0x32142d986cd0842 0x20ae29d882a8da7 0x1ec446082fb0aa2) (w 0x20aa42ec8c90da6 0xbec42e84211882 0x232436987b1190a 0x35b41ff8e108da7)))) (q (q (q (w 0xf845fa8c8e87ff 0x10842c684349057 0x184458e85ca886b 0xd4c16187c490bb) (w 0x176c20983c490bf 0x1a0c59986fb0ed2 0x26d426b88dd0dfe 0xc5418189d5027a)) (q (w 0x21862fa80cb069a 0xeec7ee85650d59 0x66402e87d090f7 0x211433b8139093e) (w 0x10845fd861110ba 0x1bcc37b868b0b26 0x19e224fcaf913a2 0x7fa2c9c641111a))) (q (q (w 0x183c82e88f5208e 0x1fe40d246798476 0x1b5c215816f09c2 0x3443478265001e) (w 0xb24104829303fa 0x215a0b7c24d1af2 0x5c476944e188be 0x6ee0dd827a8daf)) (q (w 0x27da13dcce310e9 0x321484047d182be 0x34546f48de68ff3 0xbbc34582370b8a) (w 0xbbe30788f5113e 0x345242bc5811641 0x524016885d9242 0x32dc0188152805b)))))) (q (q (q (q (q (w 0x184c121867a8063 0x19ee0a485cc82a7 0x222e2c1880b1acd 0x2ec444ac9b70f9d) (w 0x51450048a18c76 0x1aec2108649037a 0x170437a8da50dee 0x229609b891e9147)) (q (w 0x187c0a783ad1635 0x22cc14686f0829f 0x222c4058463100a 0x160c260851302d2) (w 0x1bdc231888a851b 0x160c260851302d2 0x22be35c8420875b 0x22ce2c18cdd0dea))) (q (q (w 0x189406b889d1c41 0x3f743e882a50766 0x1f7244ec58302be 0x1f7a45ac7e51dba) (w 0x388245cc7eb1cfa 0x53c00780ed0916 0xadc346868f1c26 0x337421085831506)) (q (w 0x1e8a15bc7c306a6 0x75c1c147a380fe 0x24542c4842083af 0x5143098c9691b7) (w 0x16d42a68da091d7 0x16d62c5851f0b72 0x160c5fc8bc70869 0x10d61268d5b196a)))) (q (q (q (w 0x187630e81450b8d 0x3f421cbc143072d 0x20aa47dc59706ca 0x143c34a84630916) (w 0x165c1b2850b146e 0x5cc07689088917 0xca41cb40ed857e 0xb3c4124329857e)) (q (w 0x1b3e3678382872f 0x206e40d80071039 0x21e2cb8365010d 0xb3c424482b8fb2) (w 0x1b3e15f86ce9093 0x3cca47ec2bf0f31 0x5240d248ff8386 0x242e3be895c834b))) (q (q (w 0x24f437a490f8fce 0x1f7248bc33306de 0x1422487c7db121e 0x1bdc3468d2718be) (w 0x243c3f145098dea 0x246e18681e2921f 0x19ee30083930cf5 0x321432985b30841)) (q (w 0x14b44878f370fc2 0x122a329c0070d32 0x1a6407585971b9a 0x1c2f187ea8917) (w 0x122c42487ea8bc7 0x1a6429685e3072e 0x20921cbc653000e 0x19ec763448b91fa))))) (q (q (q (q (w 0x2ef40038a5517ee 0x178e2d385a30892 0x178a33dc4970ba9 0xe5c36e87eb0efa) (w 0x78a1cbc64d0ca6 0x1c7c429812b05f2 0x78e3ed8397121e 0x19ea17cc3951de5)) (q (w 0x78c3f143978726 0x1f647a187ea83c7 0x178e73e8ce303c6 0x9ec3ec46538fb6) (w 0x194c0f187eb0d9e 0x1ffc17d870a84f7 0x1372367c2bf0706 0x1a0433e8c51174e))) (q (q (w 0x24bc4ce870b8192 0x1f9c3f286cf0fb2 0x194c189872d0d82 0x9ee3ef87db04f6) (w 0x250c0fd801b03ed 0x1814835465393e2 0x1c7e24084b307ba 0x321430b8fdf0db5)) (q (w 0x6f4178891c8db7 0x1e7436d86430842 0xbc63f988c3190a 0x1fac6428fdf05dd) (w 0x19ea36dc27b03c6 0x50c1218613188e 0x125a0a1c2fb0baa 0x50c2ea89ff0726)))) (q (q (q (w 0x1f8436d85e304f6 0x1f6c3ef81e3030a 0x78e5ae87ea8287 0x9ee1ac85970a11) (w 0x9ea2f1c6cf0fb1 0x50c34c827b8a5a 0x1b6e4f387ea8d9f 0x2d343f980871049)) (q (w 0x1f623cece7d0dba 0x1faa0ebc79d03ae 0xd646f7479d8042 0x2c8a424c2fb0d8e) (w 0x75c3ce8d430592 0xbc20ebc1430d9e 0x126c45947b18f62 0x1b3c0eb87d906a6))) (q (q (w 0x350c3f5449b8286 0x1b3c0eb849b0f62 0xc8c2a7449b8286 0x126c0a1824d0a9f) (w 0x1b3c2c181d717f2 0x4c47941438286 0x75e3108b31002a 0x1a0a1c1430fbd)) (q (w 0x1f7c0a187e10c9a 0x3dcc5d389768287 0x1a0c18a83030c42 0x26d482c88dd09ae) (w 0x95c41888330196 0x95c6d78a068937 0x1ec636988348d9f 0x1f7c429cf370fb5)))))))) (q (q (q (q (q (q (q (w 0x12840a985d49167 0x24760c287e09187 0xacc265816d0d99 0xca43db835d1502) (w 0x22cc3ec8263057e 0x1c6a194c8b30916 0x8c1aec5a30626 0x22cc19487d90fc6)) (q (w 0xca447e88168653 0x241c37c43299166 0x1dbc4c086250cba 0xfa400388090b4e) (w 0xe4c291448b975a 0x112452a85bd17ee 0x1b74631848b0b4e 0x165c5b8800707ce))) (q (q (w 0x3c07483fc8917 0x1a5413385231102 0x1df424543fd8d26 0xca445981430d66) (w 0x122e3f287e30fd6 0x1d8447c8d0717ed 0x37cc2d387d30892 0x2e8c1f48b710b46)) (q (w 0x1f8c1f3877d07d3 0xca619481430916 0x122e3f581590fcd 0x112452a839717ed) (w 0x1b745de85a30b4e 0x122c3f3877d000e 0xff41c98076872f 0x219c0a485970cf6)))) (q (q (q (w 0xca41cb886502b2 0x151c3ed88b30286 0x436086814280ef 0x2674189870b125d) (w 0x1fac2f187e50653 0x22cc03b8657021a 0xe4c3498722872f 0x18041fec5cd0b8e)) (q (w 0xe5e1cb87da8917 0xe5c0a188c30fcd 0x1de00387e100ee 0x1df41ae4397a0ce) (w 0xe5c0ac87eb0fc6 0xe5e3ed88b30286 0x50c03b88c320cd 0xe4c63044cb872e))) (q (q (w 0x1fac52f85e393fe 0x17b442d81590292 0x132c1cb8185109a 0x1f7c459814300ee) (w 0x5660958cb880ef 0x10f434584370b89 0x36842d882ab0ac2 0x39f443343979632)) (q (w 0x1dc5ae80b08997 0x6ba2f6d0670a8e 0x2902037c24b00de 0xbec245465da1aa) (w 0x1bc32e87e28917 0xb240a187e70292 0xe5a2f6c0770bda 0x17b42c18519021a))))) (q (q (q (q (w 0x419c2a3410d8286 0xffa086c7df021a 0x1bd40a98333059a 0x10842c686b917f2) (w 0x1f641268d5b17f6 0x36e403b810d0286 0x11b40a98bf8859b 0x1f8c2d185a70aca)) (q (w 0x9341a9838f024a 0x1dc16682c3021a 0xb3421a891c859b 0x1f7c03b810d0286) (w 0x332c532907a859b 0x356c6ae832f0c86 0xb3412688591af2 0x1de0a18077021a))) (q (q (w 0x156a086c1ff1181 0x2d6c86b8b650b1a 0x1fac429807720a2 0x1a4c2ab41439cfa) (w 0x23c43f042cd8efe 0x11420a1c143065f 0xd4c15c82cd009e 0x1dfc34982c302ea)) (q (w 0x50e73e8142859b 0x18ec4e886d50841 0x1a7c1ac88a2872f 0x50c48e85830b82) (w 0x1f620a1c07710a6 0x5244ec43ff9522 0xd9c0de44358b82 0x10842c684c70d2e)))) (q (q (q (w 0x52430e869f131a 0x1fac03b81430b82 0x318c70187c086cf 0x10d403b44c796e2) (w 0x15da1b3c3670286 0xcba2adc6d70d16 0x50c03b843506ce 0x10e446f829280ef)) (q (w 0x5242e385c913da 0x1ada0a1c2c90b82 0x160c281432f849a 0x11cc2b585a486cf) (w 0x4ac0ac8b710f82 0x1de03b87de82b3 0x25aa21ac4051145 0x292c58b8c15046e))) (q (q (w 0x140e515863b0b16 0x39fa2bbc4391a95 0xd8e0db83632056 0xad437c80850561) (w 0x21616c83630572 0x35c1d98dc90de9 0x3a4474c8fdd0666 0x16361df909286c7)) (q (w 0x320c40b83650109 0x3cdc34c8b5d0b2e 0x126a042c0770d66 0xbb43f080850bf6) (w 0x1f845ae80771e6e 0x2d74419408585da 0x3cdc17687e1010a 0x170c2018e64810b)))))) (q (q (q (q (q (w 0x19e0358067001e 0x48485987a30115 0x1ae07588fb0e72 0x193a042c0850161) (w 0x142c287868d0766 0x16340eb88ee8117 0x1aa201c5fb1d32 0x35c045406b86ca)) (q (w 0x8140c0408b9d32 0x1641dc83f6840b 0x23fc5bb43b988e2 0x154e2a9882e8937) (w 0x1f6a2d2cce31055 0x16963f585a516ba 0x393a2f6c9171235 0x42540cd8483006a))) (q (q (w 0x2dd40f9821514b2 0x165c4b689cd0bda 0x37b441c88e707ea 0x95c2fd86dd0b4a) (w 0x169603b882b1f62 0x16942658ce30aa5 0x132e3f380851056 0x1fac26583670109)) (q (w 0x17044c440859cfa 0x16b404287e08997 0x1832042c7e700ee 0x1b64235865103ce) (w 0x1be431286630c02 0xde417d82ff0666 0x4ac5b889bb0c72 0x1acc03b85fb044e)))) (q (q (q (w 0x79e3f585970fc6 0x115600784551a21 0x21436e81e71f75 0x108426587dc83cf) (w 0x191c2d18a550a5e 0x169c37b847d08e6 0x1b745b883790666 0x1dc11381e709e2)) (q (w 0x21436e8fbb0efa 0x79e3f587e30b2e 0x7bc0cb8415197d 0x1a3c1f48a55068e) (w 0x1594224847d0dea 0x168c2d382fb0666 0x37cc5de89bb06f2 0x2e8c11384f10dba))) (q (q (w 0x2140f3812b0bf6 0xb7c3cc43e980ee 0xf472744158fb2 0x397c54a8eb1014a) (w 0x26a476386590cbe 0x33c426984d11796 0x11ec23e85fb02be 0x169c22487e50906)) (q (w 0x11ae3ed84150b46 0x2141f484150fb5 0xd640818c5a882b 0x1f940af8cf109a6) (w 0x11ac3ed84150bf6 0xfa40f3808500ee 0x197c49443e98b2e 0x17ec23e89f909ae))))) (q (q (q (q (w 0x2fdc64d8ec688d7 0x169c224847b14aa 0xfa427886dd0b46 0x2a4440b44cb83ce) (w 0x134c25b846a8a5f 0x31e4763446b88e6 0x31e4330455397ee 0x154c52a84531e1a)) (q (w 0x2cfc597898688a7 0x19245e5817f0066 0xa546d38dc302aa 0xe8c0a884528aa7) (w 0x1a641f389790a5a 0x1dc2fd84f10dba 0x2d640bf44538b82 0x370c312864907f2))) (q (q (w 0x49422987dd1b4e 0xa5409587db06b2 0xfa4265859f082a 0x79c03b85fb010a) (w 0x1f742a987bc88a7 0x11cc23d848308d6 0x17ec229846d08fa 0xfa420a807703ce)) (q (w 0x6620f3c7e30b2e 0x1ee21f4c3f500b2 0x8c128441586b2 0x9463ec87eb0fb6) (w 0x79c2c1806b00ed 0x1ae04283ff0fb2 0x1aec1ffcb390f79 0xccc37a838d0452)))) (q (q (q (w 0x160c3f287dd113a 0x114e42480770bf6 0x1fac3f983331139 0x17ec3f287db0652) (w 0x1b742298fba8653 0x1dc194836b0b06 0x39c0f3806b010a 0x9944a5432983ce)) (q (w 0x114e1ac88a484cb 0xce406180c9013d 0x89c1898ee7125e 0x11ae2fd8b571702) (w 0x1f6c20ac4530829 0x1fac49b87bd08d6 0xd9c03b85830fba 0x2140f3832900d6))) (q (q (w 0x3dda035c1e701ce 0x26ec1bc83330fe6 0x1ac09287db044e 0x79c09a807703ce) (w 0x1f82035c7e700d6 0x39e03b806b0b5a 0x1d9209acf991e61 0xe742b5844d0656)) (q (w 0x25f400e84231352 0xd6c26883931156 0x21ac2e08a911046 0xbb443285f50bfe) (w 0x216c0c28007096a 0x1dc042806b01ce 0xc341c0406b8fbe 0x95c3f78aca810b))))))) (q (q (q (q (q (w 0x79e09e8e4e81cf 0x2d4a024c0490409 0xe140cd42058622 0xca614e8f1885db) (w 0x2112195cd610fd5 0x17fc0358ac11b7e 0x3ee445e436780ee 0x4ac59a837b05f6)) (q (w 0xe0619987e30fd6 0xd9c5e186d310dd 0xd9e03580770bea 0x409c45c86d300d5) (w 0xe04229c7e1070b 0x24d449d438191e2 0x132e73e838088d7 0x154e40c8bc31041))) (q (q (w 0x1a8c361860107f5 0xfbc6f845a58dea 0x66c5fb8ec7002a 0x11240f78a55032e) (w 0x32ec5de85a3068e 0x2e8c3ec80230b4e 0x1dc03586570dba 0xfbe1c084cb09e2)) (q (w 0x8c1bd8a911621 0xfbc2fa85ff0aa6 0x132c03b86c100d6 0xf341f243ef8702) (w 0x18ec7ce85c1142e 0x17d42ff88211032 0xf3603580771036 0x2a4403b85f51621)))) (q (q (q (w 0xf34011837b0a8e 0xe04360833307de 0x8c4b043e58996 0xe0426583e5103e) (w 0x3cc5e188288703 0x386c6ea8a7087cb 0x1f643ed83ef80d6 0x1f8c1c084cb0893)) (q (w 0xd447388ee8703 0x132e7d88eb11d32 0x3f622d6cb4b10dd 0x1dc26585ad1b7e) (w 0xe0414a833300d6 0x16cc5a845ed89e2 0x1fac2d9cb35190a 0xccc03585ed0c3b))) (q (q (w 0x190e1688e1c8bdb 0x121e4ff84870d95 0x2ef42d1840b0b4d 0x1d143cf848706de) (w 0xb4619c833505a2 0xb46168812b1975 0x1ac32b83810bda 0x190c0e4907486df)) (q (w 0x57c0cb80150996 0x23c419585f51d62 0xe0403b833300d6 0x195c1c082d106de) (w 0x78c41a42d180d6 0xccc47887e11696 0xd4477436f85a2 0x102e4738fb1006b))))) (q (q (q (w 0x17fc6fd82710d9d 0x2734205819b032a 0x37b4473883907ea 0x1fba205cfb104ae) (w 0x37c43838731190e 0x1a04354879f0f4a 0x121c36589fd1f32 0x132e49786c713fe)) (q (w 0x12122f6cdb513f1 0x1bf44b18bbd00aa 0x1e942f680c30206 0x1c9c39787310f02) (w 0x3f8c0cb819b0282 0x135a02ac4cb05ba 0xa8a265cf451f32 0x15212fc25f014a))) (q (w 0x1bfa02ac4cb0816 0x5741a287510186 0x24bc36581cd032e 0x5760d881b30996) (w 0xe742098be10af1 0x15418d815c839b 0x1b2c00e8df080ab 0xaec92f13fe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,66527433515093),(4,16174981321),(5,2040039),(12,1315075283132653581),(16,139103321989175),(17,100609676443681),(18,64986515060305552884154408),(20,2089303612808252278287980057387012),(21,76473265994280010949894196),(22,76473450416678704054173736),(23,136901614297152),(24,76472897009846843007737897),(26,387322213545615364),(27,139103723774005),(31,21460573363691889757585447),(36,126455045546025),(37,5172608729973542731650409788752004),(40,7969930299079092658311),(42,11510719355271045536086354320963176934121234890793),(43,139102516093015),(47,257522661221307970811783872528),(48,7969925795479465107591),(49,1139543212849635529),(50,79723788034088),(51,8191322753160126275721),(52,869295344537747508),(53,140203840405625),(54,110510113595432),(55,7416460413525399052328),(56,9408807857626910064692),(57,25995041419527965150470197),(59,140201960611880),(60,572024226576769071),(61,7121298999747529670705),(65,4685909891720541708343),(66,4612194978515957227561),(67,140203840430263),(68,1013427578131259513),(69,5172564159598545494521264617201705),(70,2576175541247758888266520236204041),(73,2576175541247685173355517024067628),(74,4686036001855420047430),(75,140204713058497),(76,139104932798665),(77,118761685901447),(78,4686036006804967317569),(79,17281444704722641977908873823422398468),(83,855785096552431751),(86,968391031362994228),(88,16912130101),(89,1139534965237276850),(90,18611301549299293467516058235602255888),(91,8523413694330344865927),(92,100067571884085),(93,85216177946636),(94,986406527840714899),(102,18777455063629804117056425609992413237),(103,117107988783156),(104,117107988668468),(105,37783101295548811599986748),(106,14228299911),(110,9408924967160810750004),(115,3837170494450902007814),(118,968374534258720808),(119,69827377856577),(120,76775645023134608787054738),(121,1148550411634352311),(123,621515421257923492424391000279),(124,572025879065714767),(126,69827377766487),(127,8389492787),(128,4686036006254808907849),(131,963875881762865213),(132,12885942397),(134,9408979020804251091144),(135,7121267437711665987636),(136,38387933104204405648506956),(138,9408965514404019552462),(139,67076048461901),(150,436884902009708561),(151,136903762042976),(154,3837305613435309203461),(161,72544072527512889412976680),(162,11611185192),(163,90718635196456),(164,11073388584),(165,11074052136),(166,11611185204),(167,138002468020357),(168,11074052148),(169,132505111207976),(172,508960090045816887),(174,4612190468319729909804),(178,4058752127207096115207),(179,4464607518428148318249),(180,1013431976379195590),(181,534855083523314612758058434663),(182,100617059360808),(183,626470505592093525036348375080),(184,127005338427432),(185,100616522227752),(186,127005875298344),(187,127004801294376),(188,140202833830078),(189,132506655056079),(191,819750800901324841),(192,1035923583015108649),(193,1035927981061619753),(194,123703179010133),(195,864792845494951977),(196,508960088569323561),(197,8302025744948517314766),(206,14905541222040670158892),(207,4169432591650964299855),(208,123616502338691271628070930),(209,8892199938872541511720),(210,6789194543928124538920),(211,828759099600830504),(212,792724804889280552),(213,16711868512),(214,8523224525002375233576),(215,828759099466383400),(218,220455974060076),(221,9408979015305619218625),(226,572024230469156911),(227,38388006927186405009727526),(229,53331683155989),(230,476449149979036262331280800020822529449988),(232,1819489987813892140),(233,4501410925786054639688),(234,57128534202866953104949288),(235,34155991763769905492959237),(238,109958746873950),(239,1017921276784058409),(240,4685981958108659130390),(241,140202162528380),(242,72846488364282292471103628),(243,178279385437004310549113151494),(244,572014334193311791),(246,38388006967750691788636218),(248,30239925592079),(249,61026586763311),(251,309503145664219365248434741252),(252,38387453335714109019439118),(253,3210026235790281318447),(254,846777896962129972),(255,9335137995815655211208),(257,860287595594170409),(258,68727060570157),(260,959370085729984564),(261,37783101106371236286611460),(262,69825095983126),(265,309519165997400627436425879556),(267,968378385838825650),(270,34156213156219589218418733),(271,4169450593403479105577),(272,571987392802971689),(273,4169459613796336648237),(276,508963937396793361),(279,119687788433222472697184272),(280,391843407506776071),(281,106114751782952),(282,896276805966422054),(283,132503634845736),(284,12885926010),(285,139104395731121),(286,132503634845841),(287,106114751766568),(288,97318390079528),(289,132503030833192),(290,347120085738851651889423527074708750729264),(292,1769592),(293,106114751537192),(294,132504104607784),(295,8522967770889374326806),(296,9298023766404100423721),(297,4685968447310448222249),(300,14499703821029274386472),(303,30239120072723),(304,292763115857379348),(305,12282388532),(306,1017933926738911284),(307,12013690932),(310,215419098289421144135301373970),(311,35738087759892),(317,631424381922871245642038575297),(318,8302016736649750888641),(319,2576088874563385199977861585756204),(320,12819292285),(321,563017029201076269),(322,103916265185332),(323,101715899752500),(324,37781809897339221321302060),(325,828743705162055720),(326,5172583969359257645684273605705780),(327,855785096552300596),(328,846774597487591476),(329,846777896022474804),(331,127006882062376),(333,12953329760),(339,8389492789),(340,15905824821),(341,5172638446277694988786426493731028),(342,136901613223976),(343,68727060668476),(344,8191322751510859112615),(347,631422266302691423639804846263),(350,123709488275657),(351,101717106917416),(352,136901614297140),(353,106115288719400),(354,122060287959187),(355,136901614297128),(356,106115287646248),(357,136902151184436),(358,77077544360074948073938984),(359,68725181521973),(360,5172569110146308797006785318215728),(361,2576145820408806596963043438116868),(362,1116994424627699753),(363,1116998273120780329),(364,1116998273119723561),(367,106115287662644),(368,508963388110790697),(369,508963389318750249),(370,14905478154053365456928),(371,130857387352104),(372,571990141984759834),(373,140203907539137),(374,468400752277372933),(375,76473450434699699970179112),(376,9408979020803848462524),(377,1040455773166428295),(378,1148524020133707828),(379,124258908332187),(380,277331515164784973462880239660),(398,572025875844210733),(400,139100906020916),(401,106115557072948),(402,1148550411634614478),(404,982955826473919144470224642071),(405,77077913294950920075657302),(406,1148550411634614487),(407,9408924972110090608680),(408,3173222820734921252885),(414,572025879065534511),(419,4648863265240792809516),(420,572025328839942191),(421,12953575596),(422,46733271146516),(423,968380035038740532),(426,9372031483411439280313),(427,1135039062661013700),(429,504453191883726920),(430,68725986828320),(431,571995401465826033167269027893),(432,1139534415481471191),(433,631416523351100934802643525673),(435,631414407620623465876586045504),(436,16711688232),(439,5172569110146419585564217044361264),(440,270246217769164845),(446,567522276753776686),(447,8302034750498370150532),(448,631417127703406828973571096624),(449,103366374359080),(450,9408807868068311015488),(453,15101255800),(456,1416262035383727805107925148599386072104140841),(459,1148550411634532556),(461,1148554810285105371),(463,11419241682131789795780449785863671153231011323922),(465,1148544913069760644),(470,77077507516134644235436222),(476,4169432578455213776903),(478,274748717414916102),(480,69824827531317),(481,31133160660864922755940356),(484,807168341448901064183173947460),(485,1013428127551529143),(486,77076917161763744397598774),(487,8301904128510815764552),(489,572019281593229374),(490,21103969166863069256719845256314961964),(493,274853519207739438184538759212),(494,6571810230749138825169523169632326),(495,4685796232026425168583139261775912),(497,1035947224730230935),(498,77077913371525861595480128),(500,17281444704722641830312398836019027972),(501,34155954874791955978682374),(503,77076843289215204254818356),(506,17531453724441157293981700),(508,8855085734207045771305),(509,72846562344937013403631668),(510,1062952877158998068),(511,106115355779088),(512,1148555909863686345),(513,20106865603577032933510752903809540114),(514,1148544913673674942),(517,2535600815799062037046435386884137),(519,118210453495860),(520,7969952820925855989812),(522,77077544409626638602608692),(524,224306412503116),(526,8191291231262276173935),(531,4575283467173465800748),(533,9335178533707510562868),(535,562997785868541992),(537,1139531116745236676),(538,9408879932815751757864),(541,4685968437415044980791),(544,8707881133415689502854),(545,4169428079254102941764),(546,14905541237433698803765),(547,123314270987379752888311884),(548,77076842964908748258590772),(549,69827377635407),(550,47834259382294),(551,631422266081181825934505541685),(552,77077544414125840653402246),(553,9408794308890715668544),(554,8191322758109136568452),(555,572019280922140745),(557,4685981958661636341798),(559,1085497266461532336),(562,126457260597391),(565,1085498367248277680),(572,140204712779969),(578,101553901355192311743774736),(579,13429792697192330788908),(580,10773173287763390537732),(581,738650267977228340),(582,4464621033075992436809),(584,38388006927186405009727496),(585,828762946817654836),(586,21103725755664602350500046195415957548),(587,132504305901620),(588,4612194960922965811241),(589,311995045891603033039141576750),(590,77076031231611611451564070),(591,347129889829874496508275085935817877954598),(593,1148536116775272598),(596,34155991687203214269472790),(598,869299194170900625),(599,1080987069898621072),(600,972895730300788883),(601,4169450606597618802705),(604,14647097643379563339782),(607,14757823148216879308818),(610,8523265061247782141992),(611,4169401059304599380000),(612,15905824819),(613,468421093712273413),(614,1130522268021588116),(618,14227513365),(620,2535603291679103700820683603165228),(622,37783101209949078571499524),(624,596758433491956377602642804886),(626,584376011005927966967048994868),(627,549493036313665555),(631,1121520016971981000),(637,6493974569610130808872),(640,101709120962600),(641,1148550411634614312),(642,4685981958661636489263),(643,828752501322965044),(644,77077507502624395243356350),(646,14905541222040670273580),(654,2576175533993207837397064383651884),(657,124257967702056),(658,4686036006805437079607),(660,999917878962077843),(663,1040437071334260788),(664,4649079440771954163756),(665,35738289020960),(666,88859811125191751070040070),(667,1040449725718405270),(668,4169450606599229218833),(669,5704745013),(670,9335137992517187469517),(671,46733606690836),(673,1085491769641705678),(674,132506654974153),(675,117655865196629),(676,139105066508434),(679,9408708769088587333672),(681,77077913299450120179875894),(683,1040455772025577512),(684,33249297426088228964261943),(685,9408924972110560223272),(686,9335137995815453892814),(689,436900845800923153),(699,1135039063399112893),(710,4169428084751191056391),(713,9408924963863753515184),(718,1771072099552969424901),(720,9335137989766662234132),(722,42374031015687955858614013334681264180),(724,4612194978517433679918),(725,139095066730549),(726,9408875423716418224230),(729,9408979020803177168948),(730,1148541614333436064),(733,1085491219684565185),(735,9224371956933029675195),(737,999917328065290387),(744,38388006931717495716503634),(745,1121520016703365172),(746,140203907539116),(751,16711606324),(752,1017930623573082164),(753,90168342782012),(755,4686022491058282971183),(756,314474553079719074496963362862),(757,77077802691065268636467366),(758,13429792697192330657812),(771,1085491218207932468),(772,314474552378625695109095997484),(774,4575283464424686731308),(778,77077913339988015861145696),(781,3732416491514292774933750411354185),(782,9408924963312319299636),(784,37936842579973),(788,34088551882759),(796,35737148137504),(806,126457259958377),(807,631424986090092654239806840873),(809,309511306356268662709341798440),(814,9664602209),(818,572025875709927444),(819,544992185599828009),(822,544997684231725141),(828,1139543212379766977),(847,1148544913740849359),(848,38387859393793699971702821),(854,3800452665382795665449),(855,110621398517234025747955790),(856,1148550411030290604),(862,562985691106353184),(863,37783433377475084505653256),(866,882795695441944636),(868,140204713058517),(870,139100905914420),(872,8892199942721973256232),(873,1148557009375387712),(875,1085494518957334568),(877,123708011151414),(880,4686031508153813434415),(886,828762948495392820),(887,1022420481855488052),(893,2804229396311381688324),(895,216055242866692),(896,243207025469734916),(897,218254266122244),(898,38388006967746843095203917),(899,213858904293420),(900,222652312633348),(902,1017926228882333748),(903,1139532216055480524),(904,1085494518890553545),(905,140203907596463),(906,10847144930335655264275),(908,3252503),(910,792728653314195496),(911,20771479603941441459990818221829054481),(912,666600918867165236),(914,139104127500494),(916,828759099600576552),(917,3252517),(918,1080990367828877417),(920,3350821),(922,3252519),(923,2039910),(925,216057927548972),(926,213861052039244),(927,217707194990636),(928,216060075294796),(929,222105241501740),(930,224854020571180),(931,2292184663456304618860934349520912),(933,8523413694331284504783),(934,222657145061452),(935,3187007),(940,110621398472192531379150926),(941,1085497266528591912),(943,3219781),(945,3318085),(947,3187015),(949,252568181091784311385539313736),(950,3285319),(951,3318087),(953,14942268070955837972498),(954,14647120165776485146642),(955,217709342736460),(956,26643054691),(957,27381252195),(958,15032918049),(960,3318097),(961,1148557009375387700),(962,27112816739),(963,69827377242133),(964,136904298913993),(965,631416519255919238044409389078),(966,68723503702052),(967,3318111),(968,119860794826897),(969,132505447014564),(970,1013430876867567812),(971,65289853454939626171441202),(973,18135842856281025699545094),(974,123708011151415),(976,1148539962314195094),(980,68177841807444),(981,131954818097257),(982,69521204589672051367919750),(984,9408924963312453517376),(985,132507124900045),(986,117112150016204),(987,9408668240540568223894),(989,4464440855001540378631),(991,37783396483986385854177320),(992,34155475169369098644021280),(993,1148541614736023735),(994,7932955736791659372584),(995,508942496181952557),(996,562985690569449504),(998,127007888285736),(999,9408970011955728621740),(1000,4058752127206357917737),(1002,569517707924792960464413319221),(1003,869295895099056180),(1015,3837170492802037260324),(1016,534855082268683806469490794558),(1017,1148557008301646014),(1018,391853303446970375),(1019,35893516918730857462395918892006711334),(1020,1148557009375469783),(1021,16980295892),(1022,1787976884513071108),(1023,828762946682650664),(1024,9408668240540165390376),(1025,1139534963693428788),(1026,117107988676660),(1027,1139543210030760100),(1029,9408852906269715611783),(1030,455617248347758942659417579561),(1031,140203907670151),(1032,36876001039406278252265522),(1033,6936804524215376068660),(1034,140204712665140),(1037,7896161326732369788982),(1043,29017724939481407440912404),(1046,68723436593172),(1051,1405117107468425925369971755242266612084359209),(1052,562979093835259945),(1054,9335137995815252402228),(1057,58034564336143889590566964),(1060,1148539963723718781),(1062,8486515701484524347494),(1063,117110337478708),(1064,4685981958111478079561),(1066,1062973771504853198),(1067,8892344074404938571983),(1070,139104395690148),(1071,9408807857626910089256),(1072,299612622520139929459181821958),(1076,4612194985113899466798),(1078,572013783632502857),(1081,69827377504309),(1082,140204712927284),(1084,68723839148049),(1085,77072858387118536748621865),(1086,139103388934196),(1087,123709488275639),(1089,69827377741886),(1090,69827377619015),(1091,8255086660),(1092,68726725189700),(1093,631418941572179510276503748808),(1094,1148536666665394383),(1095,3837386676579804168214),(1096,463922444504735766),(1097,2576009637332894140240437096529924),(1098,77078282351455979666276529),(1099,130857387319462),(1100,572024230469492798),(1101,76775681912113108056670382),(1102,631417430045465645774994333737),(1103,139105000104156),(1104,1148555909863891152),(1107,34088551882774),(1108,140204713017564),(1109,5839167508),(1110,1013428127551529110),(1111,140204578554060),(1112,83023128199221),(1114,69520613820923800820572201),(1115,119305065365576),(1116,16913170485),(1117,119305065463880),(1119,38388006891177951707627582),(1122,97926828689898649003040838),(1123,572017630178107414),(1124,140204713058492),(1125,1787975784867209222),(1126,14647178705423942434820),(1127,17114325164),(1128,4464621033075656753200),(1129,77077212210552893074104390),(1130,990910679572701236),(1131,101709120978984),(1132,136897251246120),(1133,8302039254647753506976),(1134,5704417299),(1135,8855504620655411175476),(1136,972894630654926900),(1137,1139528917520589001),(1138,1148524020133584948),(1139,5704687635),(1140,468430990793498671),(1141,132506654711848),(1142,132506319167540),(1143,387322213545590788),(1144,8322211925),(1145,30240126828564),(1146,139104395952316),(1147,139104060145843),(1148,3320765255823988736044),(1151,508963937866719277),(1152,10000326709),(1153,1148541612990840974),(1154,959367887646138420),(1156,828762947891413044),(1157,1008868445448118337),(1158,972895731106521223),(1159,131956429357248),(1160,5172611205551537461992838841680006),(1161,1130504672546816052),(1162,1013430327178862752),(1164,139104396099792),(1166,123709420413013),(1169,132506654711860),(1170,2109610787862593415526467190202438),(1173,8389607477),(1175,68725181480980),(1176,8523849788),(1177,4685765758937326682129),(1179,544997682218082321),(1180,136901613240372),(1182,16845348924),(1184,571992890495352870),(1185,32989040255012),(1186,4827785482275393497908434744713224),(1187,270245117720600596),(1190,132507124498605),(1191,68723503702036),(1192,4686036006805437251688),(1193,69826370822199),(1194,572010484829143110),(1195,508960090515644448),(1197,279803466603453438483109625929),(1198,62128917127200),(1199,887266306565939270),(1202,572010483352526896),(1203,38387195238940657437827113),(1204,35737685065760),(1206,34088551882790),(1207,16711950537),(1208,140204713033950),(1209,109960826789897),(1210,563017027993190445),(1212,563012081533165641),(1213,3320792278522472734724),(1214,1135039062660972740),(1215,1148536116775346377),(1217,1148541614467752086),(1218,100615448477828),(1221,69822679752751),(1222,139103389196452),(1223,314466089750377500406322790441),(1224,6510215233),(1226,15905824890),(1227,15905841277),(1228,8389042196),(1229,9408857406568660320428),(1231,68723839320112),(1232,10805321808),(1233,968380035106267314),(1234,1085491219684466881),(1235,7121298997547969544253),(1236,3320765255824928448516),(1238,8523849836),(1239,571992890495377446),(1240,62128917299273),(1241,314474552969038610054706028588),(1242,5704925237),(1244,563012080190865449),(1245,508942496047636512),(1246,6510157841),(1248,38387564205356125113475113),(1249,16711868629),(1250,562985691710398496),(1251,122601385541654),(1252,140204578291884),(1253,4169401049959085973512),(1254,30240126844950),(1255,563017031214440493),(1257,1148541614803255489),(1258,46732801245204),(1259,968380035039117478),(1260,124255820816469),(1262,68727664648261),(1263,9335137985368415305780),(1264,4132561614353581309996),(1265,7010591510958058078358),(1268,1139534415213011094),(1269,3837386676579804192790),(1270,1017930077441392789),(1271,563009331411722260),(1272,32989040254996),(1273,562985691240636436),(1274,4169432588350818664516),(1276,68726725189652),(1277,17114554551),(1279,68725181546556),(1281,7969930299079092641925),(1282,9372026980363044241609),(1285,1139548159443697837),(1288,4685981958111276490793),(1289,222105711386670),(1290,571992889958408224),(1291,140203706245310),(1292,2361467000100808409132),(1294,1085491218744737965),(1296,4464575975085928947734),(1297,5839167541),(1298,314469716380293918000402497556),(1301,1148550411634614491),(1302,123709756711113),(1303,124259109470341),(1304,391851654649405462),(1306,69825498636320),(1308,68723168157716),(1309,572010484829044787),(1310,8523849781),(1311,55617339886178502481190932),(1313,314470925970277394522982326313),(1314,53332421566544),(1315,508960090314432585),(1316,7584096273),(1317,140203706269883),(1318,6530656369330723823657),(1320,563017031214342189),(1321,8389419068),(1322,4649007398023202455628),(1323,4464607518426269147177),(1324,36574175367821401210085417),(1325,1017933376647291026),(1329,972895731307806868),(1331,136903627808952),(1332,67625804152854),(1334,4058752127208035762198),(1335,9408924972110761762992),(1336,1085473625350602804),(1340,8523409190731657134287),(1342,4169428067157797052452),(1343,972895730301067411),(1344,118209782145156),(1346,17114554558),(1350,38387490413869084560539692),(1352,15503646772),(1354,4058752127206894788649),(1358,69827377872990),(1360,8892344075504450134176),(1361,1013428677844271264),(1364,571985728915503451014106456151),(1366,106115490054289),(1368,9335137974922451017888),(1372,549710364953821236456986525734),(1373,9334921797192467095585),(1374,9408708773487305965734),(1376,1035937873579024425),(1377,562985691240636452),(1378,139105000104124),(1379,127008760733831),(1380,572025879736934494),(1381,247727119650816006),(1383,4612194960923569856553),(1384,3837283095438514528273),(1385,136902150586440),(1387,463918595878494230),(1388,4058752127208035786790),(1389,455617247499208736162452267081),(1394,455617248347862551842549194846),(1395,4686017992406793510960),(1396,631424984909541566470609829936),(1397,382848854179086342),(1399,12684615805),(1400,131951059410985),(1401,38387564200843729929953321),(1406,1139543211641413806),(1408,131954818285649),(1409,1139534415213011092),(1410,132506319429833),(1411,9408839382824771846304),(1412,139101174472878),(1413,123709890928846),(1414,69827377872958),(1415,1148550411030347948),(1418,1080973869852729385),(1420,1148549861811642583),(1421,138004548583588),(1423,140202632134828),(1424,8892344075504718643407),(1427,8892344072205713907872),(1429,105007051874326),(1432,4169432588350818648072),(1434,140204712902846),(1437,69825498669118),(1439,8523332621290379026567),(1440,4575283472122610548780),(1442,47832917008403),(1444,69825498669088),(1446,106115690905654),(1450,77078319244881443110068263),(1451,8389533741),(1454,140204712845505),(1456,3837386691973973729321),(1460,140203907473601),(1462,4685981960860726591535),(1464,62128917159968),(1465,4685981960860727042128),(1466,4648867771589467684908),(1467,4648867771589669011500),(1468,869298093987987519),(1469,990910129817329812),(1470,572025878663061551),(1471,8389099579),(1472,1024059),(1473,1040453574210543748),(1474,69827176046639),(1477,33852284393686771224117264),(1479,1040453574143418569),(1481,1148536116775297207),(1485,3837386676580274069545),(1488,8389009453),(1489,8389140539),(1490,1004420927289540672),(1492,9408974517205159870566),(1493,122609976647877),(1495,436900846203641888),(1499,16711868617),(1500,77077396677983184741916745),(1501,29140346839060),(1502,563003285440143392),(1503,1148550411634589886),(1504,631421964071223004235155488940),(1505,1148550411634532553),(1506,990910129817288852),(1508,572025876515348512),(1509,468396903785209861),(1510,990910129816895557),(1511,68727664287771),(1512,999917878962077719),(1513,968378385771675814),(1515,972895723387936791),(1519,1085494518219399313),(1521,8818548027131586863177),(1522,1139528917520556215),(1524,1819489987478298665),(1526,1085494518957400239),(1527,1148548762098712766),(1529,15053106175678301700140),(1532,1148550411030372524),(1533,132504910110896),(1534,1085473625820594321),(1535,1148550411634450625),(1539,138553499295951),(1540,139104395690171),(1543,12819292332),(1545,631406847849362325410199158806),(1548,1824027674583752780),(1549,1783495277937418316),(1551,8523287566048020906046),(1552,77078245336349749439611014),(1555,999917328870326343),(1556,999917328869679127),(1558,981902929958609095),(1560,1085494518420775118),(1563,3837386668332997222436),(1564,9408965509455546138830),(1565,9408979020254428250318),(1566,103910358917182),(1568,1148557009375371469),(1569,999917328870719671),(1572,3837359659931050475552),(1573,9408924972110023606472),(1576,463906499438460975),(1577,3837386676580475330592),(1578,1135030266232520913),(1580,210474894029341685010047090692),(1581,631416522428858307262317821990),(1585,6510329921),(1587,9408979007059282010313),(1599,572019281996005438),(1601,968379483134885942),(1602,1148557009375387855),(1604,3837386689776091471910),(1605,990909029499961491),(1609,46734747738185),(1611,15839584420),(1612,15839584452),(1613,15503040581),(1617,972895731307823254),(1618,69825498570825),(1623,120960709206217),(1628,53332421566496),(1632,137454457340082),(1633,990910679573217413),(1634,463901001544704022),(1635,8523849793),(1636,968375087236694163),(1637,1148550411030347951),(1640,8892344074405139898569),(1644,1148555360108077278),(1646,1148550411231813822),(1647,35737685082132),(1649,46733606707253),(1651,990910129816895621),(1652,140203706294462),(1654,140204712902876),(1655,140203907473598),(1656,67103315556994605969236006),(1657,2140029502325107499012),(1658,129756667912356),(1659,116561655931021),(1660,972895731106570390),(1663,572010483352567863),(1664,972894631594926228),(1665,436884902143926289),(1668,4686022496006085025847),(1670,999917878962176135),(1673,16711950551),(1675,119859250946183),(1676,4612194969170645196841),(1677,4686036006804967137335),(1680,4686035998007800373303),(1681,35737819324436),(1683,1130525566757953671),(1684,572025879736934462),(1685,549710667369923768267649646695),(1687,1080990367828746281),(1692,571992890830938160),(1693,9408924972110023557313),(1695,2576175538829759720132764454305838),(1696,62128917241935),(1697,68725181440053),(1698,571992890495352854),(1700,4169459613796873543697),(1702,8302007728900136337558),(1703,4169459613797343305769),(1706,1787976332609732614),(1707,302088200514816231442559230007),(1711,81917643251765),(1714,53330676531260),(1717,120411020517526),(1721,855785096552194183),(1723,9408924975957911527607),(1724,139101174472756),(1725,1022421581367271590),(1728,10256777048639016419346),(1730,65289853509024612403519621),(1732,2089249138005804045390101610545156),(1733,1144046262788145329),(1734,7711207437308577259537),(1736,38386715538020300621275180),(1737,16711950549),(1739,140203907473580),(1742,68727664943181),(1744,123709689569481),(1745,1819489987276906528),(1747,127008023060646),(1748,8855405520568055570473),(1750,1764713253186827332293595865694212),(1751,68723033915437),(1752,131957436235919),(1755,4686036006804967399511),(1756,14361993269),(1758,118211795820692),(1759,1148557009375518910),(1760,53331481927712),(1761,130857387614409),(1762,136897251409992),(1763,90719708962869),(1765,77077802650529023699435670),(1767,1004372544080191591),(1769,16711753812),(1771,222105442885678),(1777,4685941425712012869679),(1778,572013781216280623),(1781,563001636575395866),(1782,8389091381),(1784,4132561604457372418052),(1785,563012080190726176),(1790,139103053717710),(1792,468430989786751023),(1794,831933489464146070302791827472),(1795,968389382498730167),(1796,106115288719412),(1797,65289669010055925983150215),(1798,6644473876),(1799,4649011904371877331020),(1800,1148538315932745878),(1802,47832447107091),(1803,563017029335531597),(1810,508963937866604583),(1812,140204511600833),(1813,307043285955930541509908742220),(1815,1040455223477985427),(1816,1139534415213011077),(1820,38386900045993434027507756),(1821,123709689569425),(1824,119311306784854),(1826,136903760986196),(1831,2656412220204165152772),(1832,18135842874295424141901830),(1833,17531416839961858464342022),(1834,4169459613798484222000),(1839,4058752127205888040982),(1841,572013781216305199),(1843,139104395854000),(1850,1040455773166289031),(1854,8389304373),(1857,314454301432251563378183651334),(1858,963883583378350217),(1859,178674532204588),(1863,1040453574143393927),(1864,463904850171043881),(1865,3837386668332997222408),(1866,9372026980363782176934),(1867,37783101318059662709833774),(1868,463901001746030614),(1871,8191210144476200812679),(1876,4685914399718014181426),(1880,4464575966839121977352),(1884,4611978781543580901381),(1885,38387232159441056772317225),(1887,936859236700323973),(1891,8389492827),(1892,140204511600823),(1896,1035941177416278183),(1898,34156250045217882449068076),(1899,69827377856572),(1900,8191327264454119956500),(1901,5839167556),(1903,4058752127208505663561),(1905,623989487689483388551901577412),(1907,508942496182009897),(1908,8302034750498370273430),(1912,572024229798355023),(1913,4132561606655657492524),(1914,69826370871355),(1916,3837206520499544596488),(1918,1148555359906676929),(1919,68726724976693),(1924,508967238012370989),(1925,30829748429675369062522886),(1928,990910679573217301),(1930,4685981958661636407358),(1931,4685972948712528855103),(1939,2287643992259836583973),(1940,468430991934283783),(1943,954875284611965065),(1946,68725986828350),(1947,5704785973),(1948,88253614212431009995194372),(1951,508963938873499696),(1955,35738289045525),(1962,572025877991931983),(1963,1148557009375518903),(1966,1010193228048634083570570797104),(1967,68726725025851),(1970,572024230267854903),(1971,69825297080375),(1973,140203907670055),(1976,342312608973602825),(1986,140204511576257),(1987,1148557008100139191),(1989,29140078370836),(1993,106115691372716),(1994,7121271975400583823510),(1996,468400752277233669),(1998,140203907670214),(2000,132504910110884),(2002,1783487578738401321),(2003,139104396042404),(2004,243207025671061508),(2008,382836208453361669),(2010,68724644683836),(2013,69277554573364),(2018,1148555360108077246),(2019,140203907670182),(2020,1148555358832697527),(2029,4538394495273078022217),(2030,77077211823232327721869353),(2031,139103322218702),(2033,4648867771589668995111),(2034,8892344075504718553248),(2035,8818012098225100103718),(2037,7969930299079091871753),(2038,1076477972109123721),(2045,4169450606598088564777),(2050,139104395952292),(2052,8892371075658784489622),(2053,1085491219885859022),(2057,1076487319165960367),(2059,16711688375),(2061,16711688246),(2062,3837359656632179826705),(2065,16711688244),(2068,7969930299079227113481),(2071,1080995317645164711),(2083,1139543210366345404),(2087,1139543211977023664),(2092,46733271162933),(2099,131956831363177),(2104,1139543211104600252),(2108,1040432681274671254),(2110,4685936901221664596009),(2113,4685981960860659482665),(2122,4169459609948582707241),(2127,140203236188335),(2130,1148555358832615535),(2133,126451958226985),(2136,15089765437608407670790),(2137,1130507972356915350),(2138,4169459613796068098093),(2143,1143967636028620855),(2149,436896998315589697),(2154,9664471073),(2159,62128917127233),(2162,127007888842916),(2166,1085491220154384529),(2167,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x41408180911c09 0x1cc43c087a50bda 0x17fc0c981410e5e 0x27e46f884d68123) (w 0x13446f880fe820b 0x97c01a8c590546 0x7d40488195020a 0xb742058fe316ea)) (q (w 0xd602a85ff02ba 0x1c1c3cf80c90bd9 0x7c00b81948123 0x135c009859c820b) (w 0xd40488157020a 0x1542ff815d05ba 0x1d743a78344806b 0x27fc3658429073a))) (q (q (w 0x24603b85ff0dba 0x1d5c3af878f0399 0x3b1c44483450ea2 0x13c436e8091039e) (w 0x6c40d980770bfe 0x24bc00e89fe8123 0x27e400e8888820b 0xd40488105039e)) (q (w 0x195c36e84f100aa 0xb441c0807700d6 0x40c5de403586de 0x385407f82310df6) (w 0x1b740ae8fe31be2 0x1c2ff806b0cae 0x1dc4558edb003a 0xf1c340823080ab)))) (q (q (q (w 0xe7422684fd022e 0x1d4c3af876d0ffa 0x6c41a287510eaa 0x17fc00e80550366) (w 0x12d44558edb0bea 0xdbc01a87e1000e 0xe0403b86dd05a2 0x1fcc3f540358fc6)) (q (w 0xd4082c3330123 0x45e01a81850fc2 0x1cc43d2860b0d85 0x65c0cd80150282) (w 0xc34180834703de 0x1dc32b86dd0d8e 0x108421186a3022e 0x33742c186f50d72))) (q (q (w 0x64e03580350666 0x3b2435181070d8d 0x41e1b58035030a 0x18ec7e2889514dd) (w 0x41c40e41958942 0xd40c281170326 0xf3c1f382b6820f 0x1ac32b8825106a)) (q (w 0x64e67b81e4822f 0x1ac3ed88b901b9 0xccc3f981cd8b06 0xd408381850fc2) (w 0x7960a681fc820f 0xbec186869905ae 0x1fac1b582950d8e 0x2c3c37a868f0d46))))) (q (q (q (q (w 0x1dc03587f30b06 0x7920fac3330fc2 0xa5441882d706c6 0x1c340a6819283cb) (w 0xb540c9cb050c32 0xbec0f282470712 0x1dc14a86990d8e 0x18ec351868f0d16)) (q (w 0x1bd435c84210dee 0x1f842c18b0f19ba 0x1fac0f2c06b030a 0x41c0fa87e10fe6) (w 0x41e1998035030a 0xcb437a84011581 0x1ac66e80770b06 0x21340ca883a83eb))) (q (q (w 0x1dc2fa85ff03ea 0x160c587419580d6 0x65408381bf0fc2 0x1ac1998035030a) (w 0x41e0958378806b 0x41c40f844f0045 0xc4c1bc836b00d6 0x1ec20fac03506ea)) (q (w 0x7d43ed4097812e 0x39f41f787d883fb 0x7d41c281fd0fc6 0x16cc74885ac83fb) (w 0xd403587eb1b7e 0x35c6e5424780ee 0x2e6c15286250766 0x91a15bc15f0fa2)))) (q (q (q (w 0x7f401a83750626 0xadc5d486f6848f 0x1ac2cb82d1966a 0x239c1fa42d780ee) (w 0x108216ec96d1bda 0x190434586b90326 0x2fe442486f70dea 0x16920c9c06b1062)) (q (w 0x132c16e81930c76 0x1dc14a806b056e 0xd40fe824705ae 0x232403541938b2e) (w 0xd41ba82fb03fb 0xb761b28824848f 0x20d2123c193048e 0x25c18dc82506a6))) (q (q (w 0x25e0c9824700d6 0x1b745a68365102d 0xd404b899f048f 0x203c10140978326) (w 0xd408342039f8e 0xdac1898614820f 0x41c01a837500d6 0x1b4c1ac8834820f)) (q (w 0x3dc4268434580d6 0x134c06186811c2e 0x57c5cd829f19e2 0xd64418436f9d62) (w 0xdbc1cec2030703 0xd41a2829500d6 0xd645d2436f80ee 0x25c0c986dd06de)))))) (q (q (q (q (q (w 0x25e00387e1020e 0xbec18881fd0fd5 0x41e04b803506ea 0x1e320c9c00708a5) (w 0x1dc09d8193062e 0x65c0e48c5a83fb 0x2e94418884302aa 0x1f641f7852f1906)) (q (w 0x64c0fe80770dba 0x41c00387e10fc6 0x7260838247012e 0x1c3f0834505ad) (w 0x91e12b883883fb 0xb5e36381cf0d85 0xe743f085970de9 0x1a04351829f02be))) (q (q (w 0x25c01a81fd05ae 0xa54003806b020e 0xb7204bc1c900ee 0x2441ba82fb05e2) (w 0x1f8404b803500d6 0x24601a899f000e 0xbc444e832d10dd 0x1dc048837505f6)) (q (w 0xc4c04b806b006a 0x2462a3803506ea 0x2cd437b863b022d 0x1fe418d858300d6) (w 0x732083ce7d00d6 0x1ac00387e10ff2 0x1f6a08bc0970122 0xb4206ec58301ba)))) (q (q (q (w 0x1c3f0858303ca 0x80a0e4c06b00ee 0x22740e48381052a 0x1f8401a811700ee) (w 0x1ac04b80070122 0x25e03b90ab0123 0x4365e1810d1089 0x45e03b85ff00d6)) (q (w 0x72654882030799 0xd4c0878e7d06cd 0x195c2a983e51062 0x1dc2ff85f500d6) (w 0x20c473e810e839b 0x1dc2ff85f51042 0x195c0e687e111e2 0x1184457410f80d6))) (q (q (w 0x2efc5ff8f9d1f8a 0x1a8c0e942d1902e 0x13e42b2856b0dea 0x3cc4178f9d0766) (w 0x80a079c4b505a2 0x17fc1ad80f306ca 0x195c0e687e100ee 0x7d4079c10f00d6)) (q (w 0x385c77941cd8122 0x3dac4b641d381fe 0x1ac04b81cd006a 0xfec308839683eb) (w 0xb76035863b05a3 0x55464c84c9053d 0x23c476d83931f8e 0x25c0fa82dd0fc2))))) (q (q (q (q (w 0xd403581cd052a 0x17d41b28820806b 0x2440c2819500ee 0x36846bb41cd806a) (w 0xcb451582031076 0x1dc2ff81cd0c76 0x2440c2819500d6 0x80c04b41cd806a)) (q (w 0x6140ca81cd052a 0x1ac03b8091006a 0x1ac79b861c806b 0x209461e88c88123) (w 0x1854048833306ca 0x2fca048c36b00d6 0x2ef42d3848508de 0x1e043cf848706e6))) (q (q (w 0x2e8c3a187070e8a 0x84410d87e3012f 0x1dc112806b0cae 0x11220cac091006a) (w 0x6560ca83851cfa 0x73600387e10fc6 0x1294733809710dd 0x894108821b0f96)) (q (w 0x17d4560810f10c6 0x1ac32b8077039a 0x1faa087c035041e 0x151c0358ce30f06) (w 0x2fec13d41cd821e 0xecc06b8e110842 0x18943208a571cbe 0x21bc5aa8835093e)))) (q (q (q (w 0xd410786990da6 0x1ac00387e100ee 0x73408781fd0666 0x8941088096839b) (w 0x195c01a80979742 0x74a0fac07700d6 0x74e340868704ba 0xa7c5ba8b7716fd)) (q (w 0x2e840af8e0103a6 0x195c36e81f50fca 0x1f8c03b803500d6 0x1da087c10f039a) (w 0x3fc14f41cda156 0x15400e8df101ff 0x1563f088ab1db6 0x1faa087c1cd021d))) (q (q (w 0x24440d81cd9eae 0x2460c9810f00d6 0x5ec50b846b0841 0x83c03b85c10406) (w 0x1ac087863b006a 0xcaa0c9c091052a 0x1ac0c981d38406 0xa54003810f0b9e)) (q (w 0x24673e80770122 0x18ec0488a9105a1 0x1c03587e1021e 0x45c0e6881c8123) (w 0x173c0e9411780d6 0x23c408b8295021a 0x2442ff810f00d6 0xb3c0e4410d80ee))))))) (q (q (q (q (q (q (w 0x43403b810f00d6 0x3ce04880f3032a 0x45e4b681eb16ed 0x57408b82dd00a9) (w 0x3cc14a8ba1012e 0x1ac32b86dd021a 0x2440c785ff021e 0x1563f18077006a)) (q (w 0x1fac02a87f900d5 0x24602a81850fc2 0xa0437a83131279 0x15404887d90b06) (w 0xccc1b68c5a812f 0x160c3f2815f113a 0xd403b80970122 0x154035832d00aa))) (q (q (w 0x17d419687e4812f 0x1dc02a806b012e 0x37204bc055123a 0x25c0c287e1020e) (w 0x79206ec06b00aa 0x2443f2889d0666 0x25c3f0807701ba 0x2fe2048c055030a)) (q (w 0xcb43f040dd943a 0x3ce02a818500d6 0x17d456080dd1061 0x1f842c180f30122) (w 0x83c02a8185012e 0x1f7c0358077006a 0x18ec10186f6806b 0x142c06b8b2a80ab)))) (q (q (q (w 0x1de01a84c10a12 0x319a048ce011425 0x27cc40240978a2a 0x343461c84cd017e) (w 0x1f643f585970982 0x10841d08515006a 0xd44bf80971632 0x376043890f0fb6)) (q (w 0x3104642870f19d9 0x3cc1ae87ea81e7 0x1f8c06e877d006a 0x13428841078fb6) (w 0x24f437c410d9da2 0xc343ec88a70666 0x5a4231898301ae 0x118c4b887eb006a))) (q (q (w 0x1b1a087c03502d2 0xa04186811791a6 0xecc08787e50fd6 0xd40b4846312e2) (w 0x1304445872d0fb6 0x34a087c0350a26 0x1f941f8815d8626 0x1fac39687dd0fce)) (q (w 0x202c4028a630726 0x1f6c01a85130982 0x118c1d98971021e 0x374289888b02d2) (w 0x1faa087c0350982 0x11e43f5418f9876 0x4820c7c10f031e 0x11941f0804f1342))))) (q (q (q (q (w 0x250a027c7dd08fa 0x229c0b1849b03ee 0x64e25180d7139a 0x75c23e8359009e) (w 0x1f9c3f187e504ae 0xd436e87d90fba 0x63c396810f06d6 0x1b0c30085c4809f)) (q (w 0x27d44698bef0726 0x64c1ac83b308c6 0x1f8c3f281d708fa 0x1f6412b87dd0fce) (w 0xd436e818f009e 0x13e396810f06d6 0x13c28980770fb1 0xf84621404f806a))) (q (q (w 0x13c087885f0982 0xf8c7714077806a 0x1be41c9868f056a 0x13041d9846313ea) (w 0x1dc621841f0836 0xb0c1a984c10fc6 0x43c7c387e70fba 0xeb43968035009e)) (q (w 0x43c01a804f06a6 0x8cc1ac8bc0809f 0x1140d24077847e 0x692022c3e11da2) (w 0x114288810d0082 0x51c4898c38808b 0x114402828b001e 0xb2401a84c100ee)))) (q (q (q (w 0x3954257841c808b 0x1040d2820f0496 0xf64288804d008e 0xb2439680350982) (w 0x3c6038ce68083 0x11402088050516 0xb2440a80350fc6 0x43c02787e70fba)) (q (w 0x43c02782c9051a 0x2f344fa4041806a 0x1f92022c3b3100a 0x78c3f387d90f7e) (w 0x10401a82bd01ba 0x2b401a80411726 0x130402085151a1a 0x1dbc1724041806a))) (q (q (w 0x1df462483c90616 0x348c05f8bc50726 0x11e3f1847d09e2 0x1363f3890b0fb5) (w 0xd40208b8f121d 0x1de095835c809f 0x43e3f180dd8fb6 0x330442a80b90a95)) (q (w 0x3bf205cc6010b82 0x2e0a0a3c6610c4a 0x1f342e085c509be 0x13040a386010172) (w 0xd45c787dd08fa 0x2f146e385c88173 0x108442a843d21de 0x10405c868b0d72)))))) (q (q (q (q (q (w 0x17aa05cc7e7006a 0x229c4e6833302aa 0x191c1eb851101ae 0x2e40a3c0350982) (w 0x1f8c020804f0fb2 0xd40208b8f0f56 0xd43e683a2809f 0xd402780410a26)) (q (w 0x5dc73a404f810e 0x3304133800f010f 0x1a7c2e490ef0d72 0x13c3e681490b82) (w 0x10601a84c10082 0xf8c1f08d170245 0x24ac0f1404f88ca 0x41c1ac86f50d46))) (q (q (w 0x3ce07987ea8173 0x10419780dd006a 0x2fe205cc7e30172 0x104083824d0a9e) (w 0x248c0de41078172 0x41c31d855b1496 0x3bfa05cc0410172 0x164a083c1b313c2)) (q (w 0x190437886bb046e 0x144c15e84c11116 0xd402080b9065a 0x3a64614864e8083) (w 0x1fac35987d90fca 0x10456080350982 0x1f9c04287da8173 0xd8c43140858082)))) (q (q (q (w 0x1045608085103e 0x126c3cd40858172 0x163423e825f14b2 0x1f74201815f1d22) (w 0x2b0412387e70fca 0x10436e84f10fb2 0x2e404287e306d6 0x1f6404587e4810b)) (q (w 0x145468681831b52 0x10401a84c1010a 0x173c02387da810b 0x2e3c58a81471bfa) (w 0x1f740208035010a 0xd45c787d90fd6 0x6ec3f54047810a 0x1f9c0428035008e))) (q (q (w 0x1d0c1dc8708808f 0xa9c5c088690182 0x11f452c83191332 0x2e3c58a824703ae) (w 0x11c3ee8041006a 0x21401a8b8f0fb2 0x353a023c7e30fce 0x1f6c359847d214a)) (q (w 0x11c02087eb0fba 0x1faa042c041162a 0x1f9c02380851f0e 0xd404b87ea810b) (w 0x25c04287e2812f 0x64479f8a54810b 0x1e342cf86030d4e 0x272c18c82a70d8e))))) (q (q (q (q (w 0x1f7423e8c430766 0xd427884c10dba 0x11c0428041162a 0x11c01a8b930fce) (w 0xd407980478fc6 0xd8c02a87e4810b 0x11c02085ff0fb2 0xd402380090fba)) (q (w 0x21606e808480ab 0x2fe40dc804f1885 0x2efc2848fc90d72 0x2141a986f70c82) (w 0x15401a80470982 0x1f8c01a80470012 0x1f9c4858fba808f 0xd407980470dba))) (q (q (w 0x3434056404f8fba 0x130402780558a2a 0x374027c047006a 0x2dd41ac82b6810b) (w 0xdac36e82e11702 0x25e23e80411a32 0x10fc050820f0489 0x272c2af8c5500a6)) (q (w 0x4741d9807f0a82 0xd6423e85110242 0x82c2548b748143 0x35c071800f0022) (w 0x144405080448023 0x4945c08e8f0022 0x346404b87e512ba 0x1f9c23e89370f7a)))) (q (q (q (w 0xd426086dd0fb2 0x10458a804f0d82 0x1f74023808506d6 0x2ff44de87bc8023) (w 0x2145fc832306b2 0x463ee8011008e 0x1c2022c4c100a9 0x98c0428e09120a)) (q (w 0xd402380450022 0x41445340118fc6 0x444c180d70fb2 0x2c2c7884045806a) (w 0x1f943ed8a7913e6 0xd400885130982 0x5e4202827c808f 0x229c1998047075a))) (q (q (w 0xaf402287d90116 0x444c180d70a26 0x11602085ff006a 0x29e43ec8fdd0fc9) (w 0x13a4680854d0842 0x1042ff8045100a 0xecc28984c11016 0x1f7401a801102d2)) (q (w 0x21fc01a8011057a 0x462cb8011006a 0x1f72020d0ef1789 0x1f72022c7eb11c6) (w 0x22c427440478012 0x1034203806d0862 0x145426083d10a6e 0x30644ab404f8742)))))))) (q (q (q (q (q (q (q (w 0x1b600887ec80ab 0x32c4ea84890699 0x306c39784b90002 0x15a42b78dc10e9a) (w 0x1f743ef85a300da 0x1ee03d866880e3 0x2161a081f30dd5 0x32940928b7900e5)) (q (w 0xccc371807a8117 0x25e0b68b0880f7 0x3ac29680cb1db1 0x1f642b2859b0d32) (w 0x1f6c55887e68143 0x1f642cf847d0162 0x1c4092812b11ae 0x1c2050c7dd0142))) (q (q (w 0xc5413f40b98256 0x416403984d7096e 0x20a465280cb136a 0x92c17d808a80e7) (w 0x1f7406590d513e2 0x1c4278806d00e6 0x1b63ef80b90142 0x68c1798025034d)) (q (w 0x962e082c3049a 0x21c4706858d07d5 0x1c642380cb10ee 0x12dc181839507a9) (w 0xd3426b8ca50cfe 0x11f40658f8b136a 0x179c47c407380e2 0x19fc25b8303072a)))) (q (q (q (w 0x32941a684d71c1a 0x21ac0658f8b136a 0x1762039c07100e6 0x189c045c68302c2) (w 0x210441f89b510c2 0x1b4278807100e6 0x14c456740718022 0xc0c1ea40739a9e)) (q (w 0xd3433f84b7019a 0x32c7c589b5194a 0x1c43f685cf08fa 0x1f9c008806d09e2) (w 0x19f40b3406d8fba 0x1c67788631076e 0x28602c81610331 0x4e417d88070161))) (q (q (w 0x135c4ea834d0726 0x4252036c06d0196 0x1f7205cc62f042a 0x1eb2066c7e50bde) (w 0x3ce4588901195e 0x42ca082cc0f13c5 0x1bd4488868d021a 0x2c1b280eb19de)) (q (w 0x48e0c3869c821b 0x4360c385970219 0x51e8058cd109dd 0x16c444680f70229) (w 0x1a7207bc39b0b06 0x2c07b410d821a 0x2c840a340f78a36 0x146c2c180f70b62))))) (q (q (q (q (w 0xf4453f80f081ef 0xd8442b8420828f 0x4e47d341678a7a 0x4140b682b882d3) (w 0x5b618b8946820b 0x1bca0bcc2190cd1 0xad415c868f205e 0x63e6d886f68307)) (q (w 0x130474787cd001d 0x15ec2c0818a8323 0x3c6c587288317 0xbcc66485e507ae) (w 0x64e2e081750aae 0x7e20cac3b70ae9 0x68e1a081f11c4a 0xe220d2c0e30a21))) (q (q (w 0xd4404bc2b9012e 0x25a0dcc2c301d6 0xc5c39f40978586 0xe544f041bb860a) (w 0x134c26b86c3096e 0x1a5402482ba8393 0x3532024c4651886 0x59a0e6c519115a)) (q (w 0x59e28985550316 0x1e418a830319e5 0x95c065905904ee 0x126024812083a7) (w 0x40720f1c30b19fd 0x167c2fb8c19072a 0xda43ed41e588fe 0x7c64ae87e683d7)))) (q (q (q (w 0x14fc42541f58fba 0x7d63be84d503ea 0x1fa428d851703d6 0xbec526838c83ef) (w 0x189c74890590666 0x1f640178aba83f3 0x2c3f2812503f2 0x1f7c4ae81f50fb6)) (q (w 0x23e20fac5170a36 0x11f44a7830505c2 0x15a43528ef10e0a 0x11f45648b730c0a) (w 0x163446541f98fca 0x2b243828c1b03f2 0x11f43f281f50fd6 0x145c3ef800b1a5e))) (q (q (w 0x126075804883eb 0x66a0fac1f50fb9 0x1f9a0adc15b03d2 0x7dc3f6812f03ea) (w 0xbec29d412f8fd2 0x146c5ae804c83d3 0x13c40588e44809b 0x4bc3f187dd009a)) (q (w 0x13612487e90a36 0x1f62058c7d50841 0xb3c3f5412f90fe 0x7de39b87e883eb) (w 0x1320fcc4d51a45 0x34aa026c7e9176e 0x2d820fec6271b9e 0x226c797420b8b7a)))))) (q (q (q (q (q (w 0x184c0a281af0b9a 0x1fa210cc1b70486 0x7a483841eb83d6 0x7943de41e98fbe) (w 0xbec182874317fa 0x20e473183550d8e 0x1f7c0f487eb0d4a 0x2c34e87e50fda)) (q (w 0x95c4e1865715a6 0x1fa402681eb2036 0x6ae3ed87e90356 0x6ac086804d05d6) (w 0x6ae02687e903d6 0x86460780eb0209 0x270c0fc87d9058e 0x33e405841058016))) (q (q (w 0x61c0758ca31ad6 0x2c260851714ce 0x3cdc3ef40b186d6 0x1fa408280b1030f) (w 0x432058c1ab009a 0x135413a410586d6 0x95c4e1907105f6 0x7d434e82c70fb2)) (q (w 0x2c408289c30fbe 0x2edc02687e90356 0x192c1ef404d8fd2 0x5d474a85e5036e) (w 0x180464b40b18b82 0x5d46bd8556820b 0x5d4804410d8586 0x6de2fb8c888357)))) (q (q (q (w 0x2ea0f2c4f71249 0x1f427d811b00ea 0x2ee5d188f880eb 0x188a08dc5f71d25) (w 0x7a60d785c7047e 0x7d613983bd04ed 0x7e63f388510fb9 0x1f920f1c1e30fb1)) (q (w 0xb1c34e41f983f2 0x1fb400581f88433 0x1f8c3f4804d0fc2 0x37f439288a883f3) (w 0x1f6c7c285910b32 0x1340f8812b0ff6 0x1f8c3ee81f90d66 0x8de02687e08467))) (q (q (w 0x1b2c4d8860303c9 0xc641b48cc51446 0x17bc23e82570fd6 0x1f6a0f2c00b0fca) (w 0x8dc3f481e521be 0x7963ec87e70466 0xd4c4d88565160d 0x49409587db005e)) (q (w 0x1fa40fc87e712ba 0xf0c069402f83ca 0x1f8c01787dc81a7 0x2d0410a8b6c805f) (w 0x1fa45118dd283cb 0x63a017c237005e 0x35c481858b06b2 0x189c2ac8d28831f))))) (q (q (q (q (w 0x364c51187de83f3 0x1343f0802f0fd2 0x8ce4b787e8805f 0x18621980610841) (w 0x48a11bc13f1285 0x25346cb4123852a 0x224211fd0ef0c82 0x2a8421042458ada)) (q (w 0x1484593891511b6 0x33743208d7684ef 0x1fb410c81e284f7 0x1f620f1c1eb0fd2) (w 0x1cdc3ed90170d5a 0x1f843f487ed0ada 0x8f20f5c1e3009a 0x189415d867304d2))) (q (q (w 0x13fc76f815501ae 0xc2c6b28333036e 0x1ef41dd85f70c1e 0x259c3ec856d0ac6) (w 0x1343f0800b0fca 0x1f8210cc02f0fd2 0x1c0211ec04d048a 0x5840db42459d72)) (q (w 0x15b44aa84bd048a 0x1343f083bb12ce 0x8643f58a3b047a 0x1fa400587e50776) (w 0x1343f081eb03c6 0x1b2401741618fda 0x11b44af85cc836f 0xeec0a981450c26)))) (q (q (q (w 0x7ae3c58a3083c7 0x44c07a8075001d 0x152c255812b0216 0x136c3458641150a) (w 0x19cc26f83af047e 0x184c3c985cd0b8e 0x2c7c1218153028a 0xc3434d85650e26)) (q (w 0x166c1f381b70fd6 0x1fa4017816111b2 0x1f7c3f488d918c6 0x3e14345854280eb) (w 0x2da41ac8a850aca 0x1fa439b86ad005e 0x406c3ed804d0fc2 0x5843ef87e90fb6))) (q (q (w 0x48c3f440f580ea 0x2ee42a1410b86d6 0x1f841b289fb19de 0x1f642fb802f009a) (w 0x1d407a81610216 0xba03ac7df03ee 0xbe3ef8075008e 0xbc3f18d930fd1)) (q (w 0x1346dc402f8fbe 0x11c3ef402f805e 0x7040518e50809b 0x27d433581910072) (w 0xe4c3008bab1662 0x11f42e085c90b8e 0x1eac3f387e50fc6 0x95c1f386990a56))))))) (q (q (q (q (q (q (w 0xe601789430272 0x17043a58dfd09d1 0x1f8426087e50fd6 0x95c13a80bf0072) (w 0x1fb40828ed68073 0x250c09c80758fca 0x1ea201cc0390147 0x4e4267803900ea)) (q (w 0xf2201cc02f1286 0x18bc31681bb0f52 0x18041c98767091a 0x171c2e487270e56) (w 0x11f447f8139027e 0x1d63f285c1005e 0x133c03a81cb11e5 0x1f9c0eb847d0fda))) (q (q (w 0xbc1f387ab0fc6 0x1566e0805480eb 0x3d612b81f30345 0x1f8201cc0750071) (w 0x1f8c3ef800700da 0xf9c01780390f56 0x7cc7008e548073 0x42d203ac02f0be6)) (q (w 0x75c79c41058386 0x8dc0e5873f0e56 0x3c2439f872b03ae 0x189c03a895308fa) (w 0x17cc3f387e30fda 0x1b9201cc02f0072 0x64a03ac62d0ade 0xac2058c0b10586)))) (q (q (q (w 0xae42b28155046a 0xd444d180eb15ca 0x3ac3f0410b8c4e 0x1f6c1a884c51552) (w 0x5d43f687e311ae 0x1f9486f80390fb2 0x1f6a089c7e30fce 0x42e3ec88d70216)) (q (w 0x3bd43a1812b00a9 0x14143f08f090216 0x11f408988510c4e 0x1eac3f387e30fda) (w 0xe601783e70072 0xc7c193834b0959 0x2bc2a44055955a 0x6f41c98a0b178a))) (q (q (w 0x3be40e240af9612 0x1b43ef410b842a 0x3c9c7ae406d805e 0x1d142b4807b0792) (w 0x1f6c4d88ca50ede 0x2e40c48dd70606 0x257409287eb0b56 0xbec479869905aa)) (q (w 0x11f43ec89f111fe 0x18a2089c02f0bfe 0x3a0c3b9877b1d52 0x4ec2b487430e8a) (w 0x3ec4a189b105d2 0x95c05c81030182 0x1f8403684cf0226 0x25743f583e70b56))))) (q (q (q (q (w 0x44e01785ff0fb2 0xbdc4fa8dfd015d 0x4741d983d700fe 0x170426085110242) (w 0x2be2b289b080ff 0x1f6c1a8812500fe 0x1b43f3818921aa 0x3ac1f3802f0bfe)) (q (w 0x44c01c87e30fd6 0x1fac2d587e112ba 0x1f9c01c87e30fda 0x1fe3f68a3d0fca) (w 0x97c09889a713e1 0x3a440af84030666 0x214434c87d905aa 0x83c2ff8a430fb6))) (q (q (w 0x44e0178627212a 0x173c09880af0091 0xd441f388510fc2 0x1f6c31383f90226) (w 0x1f8c3f6807f1486 0x1f9c01780390bfe 0xf240d087708073 0x2be25d8e0e80ff)) (q (w 0x44e1dd8c131121 0x1f6208ec1f10fc5 0x133c3d4842f059a 0xe400887e100d6) (w 0x1f6c3f2802f07ce 0x2ba208ec11d0efa 0x24ac2d486a3042a 0xed446241238632)))) (q (q (q (w 0x1f6c1ac8122828b 0x443f0847d0f52 0x47403b802f099e 0x133c3d487e30fce) (w 0xe400887e100d6 0x47601783e70f56 0x5e1fb801712f5 0xec0c6805f1ca5)) (q (w 0x18ac5d0808f0bb6 0x1984335867d14d2 0x180c5b88d9d1bda 0xeec22183f7002e) (w 0x1ea4523811d033e 0x1f9c3f187e108fa 0x1ac00884cf0f56 0x5e1f3802f0072))) (q (q (w 0x31fa01cc1e511f1 0x1b8423884770222 0xee2fc85050692 0xbc5dd86a104f1) (w 0x3c54355819480d7 0x23e313833b1eca 0xfe2eb803f0bb1 0x1ae313810500d5)) (q (w 0x10d2088c35919d1 0x1c7208ec58b06b2 0x12c261899b0482 0x427c3238e85001a) (w 0x1f34173829708a2 0x3a006c1750b82 0x5f4053404b9d1e 0x23e44748b0c814f)))))) (q (q (q (q (q (w 0x21b404a8665151a 0x20b41dd85f301f2 0x1e7436d4153805e 0x406f853482c3) (w 0x2c43ec40038006 0x1b7418c80a28163 0x1b74058801702c2 0x1fb2051c3e70fca)) (q (w 0x1f9400b80a3023a 0x3cfc355895a8147 0x262c37080f5010a 0x27c407d8376810b) (w 0x21478582fd05d2 0x250419d87c70c52 0x404c74a408584ae 0x170417380b3131a))) (q (q (w 0x9e412a813902ea 0xc2c017801104ea 0x1f9405187db0fd6 0x2143ec887f09aa) (w 0xf9c3d580170b36 0x1fb43f380a30fb6 0x21cc01787e10022 0x1f6c3f080110fda)) (q (w 0x1faa042c02f0146 0x2ce2d580b190e6 0x3d605187db010a 0x188c0df80051b59) (w 0x172430084391ebe 0x4e400d85c1192e 0x95c4f98ac303f6 0x16ac3f5830d0fca)))) (q (q (q (w 0x18946a487bc800b 0x1f9c1f382e7001a 0x3d43f680050fb2 0x21427881850fbe) (w 0x5c3f280a30fb6 0x1601783e70f56 0x1d0c63f878f011d 0x95c628833b043a)) (q (w 0x5843ed8ef50b36 0x189c1f387ab002e 0xbc3f080110fda 0x27a2006c0050fce) (w 0xfa042ce311502 0x189c34086850dc2 0x3bd42cd806b19be 0x189c3d581610fb6))) (q (q (w 0x1f9c01780110fda 0x1f6404287df0196 0x1f8400b87eb001a 0x1fb2006c3e7000a) (w 0xfe0178011147a 0x36006806b8fc2 0x2743ec88d70c35 0xeec1f387ab03f2)) (q (w 0x143f3866d0f52 0x44a047c00d005e 0x173c00b8359031e 0x28e01783e70f56) (w 0x28c3ed830d0ca5 0x1f9c33687a904ae 0x1fb4006802f000a 0x161c7e440a3811e))))) (q (q (q (q (w 0x35c15a81830d1e 0x5c3ed88d70226 0xa041f387ab0b9e 0x143f3866d0f52) (w 0x1fb43ec800d005e 0x162c08b40cb811e 0x1f6414080cb061a 0xf9c3d580170146)) (q (w 0x1f9c33687a90776 0x1fb4006802f000a 0x28e40b04005811e 0x130453c8b0b1e22) (w 0x1fac06b89e8801b 0x343ed88731a8a 0x443f687e504ae 0x34e2006c513005e))) (q (q (w 0xbc00887ed0616 0x5c0b087db044e 0x3b9a047c7e7000a 0x1f9c18580a3947e) (w 0xb6426a80eb000a 0x21fc0178699000a 0x23c3ec80170fb6 0x3642047c01702c2)) (q (w 0x224c6c084b70772 0x1c643bc84e70d12 0x27c4479882d0376 0x88412b86a514a2) (w 0xa22065cfb112f2 0x1641dc819904e2 0x111419f870907ea 0x3ec406580c50662)))) (q (q (q (w 0x88400687df12f2 0x29441f387ab002e 0x23c00887ed0d4a 0x1f9c01780050fc2) (w 0x62c661837e801b 0x144c2608a791616 0x1b0400687d91172 0x1f9400b87e1011e)) (q (w 0x3641068810801b 0x180c09e82d3097a 0x1a9412b8ed71286 0xe3a047c4570632) (w 0x38a449b86bb07fe 0xb5404787ed06b2 0x143f386990fb2 0x16ac3f5802f002e))) (q (q (w 0x38e4304408f801a 0x294404686bf0216 0x1eac6f6802f0d4a 0x1fac00287e707ce) (w 0xdac017800d0b56 0x166c14d808f052a 0x2c2c4e940c5802e 0x4443e186471c76)) (q (w 0x24dc3de80c50fda 0x1f9c2cd829b011e 0x6143ef87e5000a 0x23e0178017001a) (w 0xcd419c80c104d9 0x1102062cac313e6 0x9e430080e10272 0x28e18689ef0146))))))))) (q (q (q (q (q (q (q (q (w 0x3ea427e80af09fd 0x7bc0cd87bb07da 0x1cc1a3847108ee 0x89c7cc8acf0932) (w 0x29c0518ded005e 0x170451e80c50fb2 0x1f6c16c8acf0666 0x1eac2cd8699011e)) (q (w 0x1f9400287e707ce 0x6143ef85ab0fd6 0x360178017001a 0xec075880d0c19) (w 0x2b9c34c82d90b36 0x3bd483e87d9044e 0x1fb43138d4f08ee 0x1eac00687e10022))) (q (q (w 0x5c0b087db07ce 0xee3f3802f000a 0xbc01d866d0f51 0x1ac01dc00d0fce) (w 0x2d8433e892a80e7 0xec00283e70f56 0x3403983bb005e 0x23a4052839e811f)) (q (w 0x189c694895114da 0x19b422b886d02a6 0x24aa051c3bb005e 0xeec00b858b11a6) (w 0x1cc05187ed0502 0x1f9c002800d0076 0x1f6401783e70f56 0x5d40124005811e)))) (q (q (q (w 0x5e0ff82ee801b 0x1dd425f84170eb1 0xee22586ae804b 0x3ca039cf93012d) (w 0x23e2898e310aaa 0x3a447588e0116e9 0x16140244097805e 0x30645d7874c8093)) (q (w 0x4fa051cdc11692 0x1c6439587350006 0x1fac35280790376 0x23cc09c8fa713e2) (w 0x443f687e5000a 0x1f6412b802f0fc2 0x1f943f087db001a 0x3e9c3f54003800a))) (q (q (w 0x23cc18e80a58272 0x343ec8003000a 0x1fb43f280050fb6 0xe01787e10022) (w 0x1d0a053c12b0145 0x25a40538681170a 0x443f6812b19be 0x21400b40af805e)) (q (w 0x1f8a00bc00507ce 0x5e1378017015e 0x9d4057c25517a5 0x1faa062c30d0502) (w 0x1f640ba80c5002e 0x1f8400187e51a46 0x9e433280a4802f 0xc00b8309000a))))) (q (q (q (q (w 0x1f8400887ed0fca 0x154457e4003805e 0x183c36b801790aa 0x28a052c17b0b82) (w 0x29433c40c5a1aa 0x1a240548024814b 0xb6c39f81b50ef2 0x195c26788eb037a)) (q (w 0x1e412c87a709aa 0x343ec82570006 0x1fac35285c10dae 0x1fb400287e5014a) (w 0x1f6c01787e10022 0x29418e87ea804b 0x1f6c00687d9004a 0x443f687e5000a))) (q (q (w 0x1432006c02f0fc2 0x1f8c012c30b014e 0x443f68b03014b 0x3400180bf0fc2) (w 0x34e2054c4d5005e 0x6aa065c30906e2 0x6fc06587d901d6 0x2c4054800281c3)) (q (w 0x1f8400887ed001a 0x1fb400680e1005e 0x1401787e10022 0x3fb444b40038fca) (w 0xd440d682b3021a 0x9343ec88d702ea 0xec1f9400d8fb6 0x1a2429a84f509e6)))) (q (q (q (w 0x1de40008621002a 0x23cc416873f1b5a 0x1ccc38a87a704ae 0x6352807904b2) (w 0x112c310801307e5 0x1abc39f87fd110a 0x1a9403c8f67049e 0x934577838c8027)) (q (w 0x18d414d8b0d0666 0x400985730ada 0x1a9403c82590f4e 0x1f6c2d587eb0cae) (w 0x143f284f1001a 0x1f6a000c00307ce 0x143f284f11a76 0x2009c00307ce))) (q (q (w 0x3400987ed063a 0x13c43f2800507ce 0x600185ab0fd6 0x1f8a006c0030166) (w 0x1f9400280dd0a06 0x41b585ab0fd6 0x600687ed0006 0x27c409c82fb10b9)) (q (w 0xe00287eb11e6 0x5944a988931595 0x30406386730c4a 0x42f980050c1e) (w 0xc01782570fda 0x1fac12682571bca 0x1fb43ed8001000a 0xe01787e10022)))))) (q (q (q (q (q (w 0x1fac00181b90fb1 0x143ed824d0fc2 0x2943f6400380d6 0x2c0a006c02f0022) (w 0x173c0068013811e 0x1f840c387eb0002 0x1fb400188730006 0xe01787e10022)) (q (w 0x19cc58486450e1d 0x183c42e8793200a 0x36002824d0272 0xee00183151285) (w 0xec3ec80eb00e5 0x5843f1806d001a 0x42f983e70fd6 0xc0df802f0fc2))) (q (q (w 0x3600287db049a 0xee072826b1f29 0x52c0d780270d89 0xd443e2803b001e) (w 0xc5c18e87d911ae 0x143ed824d001a 0xbc3f080110fda 0x176a006c003037e)) (q (w 0x3bc40aa8777119a 0x954340868517a6 0x30406381c104e6 0x9844b48dc11692) (w 0xbc2f983090256 0x4c3f181bf181e 0xc06587d90b9e 0x443f6800d0002)))) (q (q (q (w 0x340c387e1005e 0x9c49887ea804f 0x1fb4001800d0612 0xe01787e10022) (w 0x25407c80931365 0xbc2f9886d0776 0x2b6c14d86d0801b 0x343ec88d706a2)) (q (w 0xc00387a9000a 0x1f6c01780010be6 0x36418c8e50801b 0x95c79483590226) (w 0x17cc00180070f52 0x1bca013c02f0002 0xae434781551fce 0xd4408980d7056a))) (q (q (w 0x1fb401387d911ae 0x42f98003001a 0x1d6a006c7db005e 0x18043ae88c508da) (w 0x2544368ed70e7a 0x1f6c1dd800501f2 0x1c3d4800d062e 0xc01780010be6)) (q (w 0xee12b8dae804f 0xec3ec88d71001 0x1fb41ac811301ae 0x1f6c00681bf004e) (w 0x42f980070f52 0x8ba006c003005e 0x27141ba8703024e 0x6c6c48029168a))))) (q (q (q (q (w 0x3ca462889f31586 0xc3401785f304ae 0x11d47da83f08037 0x1ea403b800c804f) (w 0x42f98003000e 0x18943d94029805e 0x15942be8edf0842 0x1ce66e81e30d62)) (q (w 0x21cc3f680290fc6 0x195c00d87d90502 0xc00387a9000a 0x3401780010be6) (w 0x1a9414189548037 0x23e3c3815280f3 0xec3ec828100e5 0xa43f1808f0fda))) (q (q (w 0x1ea4006801b0d7a 0x42f98003000e 0x250a000c005005e 0x5a001c00502d2) (w 0x5ec2e0860f17da 0x1b400280030fb2 0xf9c01780010bfe 0x23d41d5870e801b)) (q (w 0xbec0bd860f1932 0x5843f1806d001a 0x17fc00283e70fb6 0x5e3f5802f0002) (w 0x76c2a886b51415 0x185c2e08fa710aa 0x1f645ef80eb20f2 0x1409680030f7a)))) (q (q (q (w 0x1b434c836b05b2 0xbc00085ff07ce 0x6e0bd855c8007 0xc2001c30b0005) (w 0x3e9c3078c991fbe 0x14014c17b0b82 0xc3f140318002 0x28f43f580170062)) (q (w 0xbc00887ed0fca 0x1540628742802f 0x3a4411082d5067e 0x443f68699052a) (w 0x1f8400b802f0002 0x130422f8e068077 0x227c35a804080ab 0x2fc87785a08083))) (q (q (w 0x37f444f80410d6a 0x8ec01d87d900aa 0xf9c03680050c1e 0xbc00085ff0fc2) (w 0xee3f581610fc6 0xbc00880250fd9 0x1f8c0098186804b 0x1f6c00b85cf004a)) (q (w 0x28f43f087eb0076 0xbc3f080110fda 0x1f6c18a800c8027 0x1f8401887e30006) (w 0x2ae2001c7eb0026 0x275c37481550aca 0x1f643ed80eb0686 0x1a0434287090eae))))))) (q (q (q (q (q (q (w 0x7d406380c104aa 0x6c40d98f8b01ce 0x1fb4009813b0142 0x17fc03684c10022) (w 0x1f841f3802f0002 0x1f943ed81610fc6 0x554057400d8006 0xdd40cb82730666)) (q (w 0x41f410d83090fb2 0x17fc3f080110fda 0x4009813b005e 0xe00187e5001a) (w 0x9540aa828117a5 0x91c41c81c70fb2 0x443f680130006 0xbc00085ff0fc2))) (q (q (w 0x1c51e87a88007 0xbc00085ff0006 0x141f38d3a801b 0x1fb2009c00309e2) (w 0x1f943ed8013001a 0x1c3d48077001b 0xc01780010bfe 0x101413d82028027)) (q (w 0x1f8c00bcc4b091e 0x13c400283e70026 0x4e00180010fca 0xc3400989310fd9) (w 0xc00387a9001a 0x3601780010bfe 0x4e5be8ded0e85 0x41c02e815b11f1)))) (q (q (q (w 0xbc2ff8095016a 0x3e404a874d0026 0xbc2ff800710da 0x3b1c22340138776) (w 0xbc0038ef3118a 0x963a287650776 0x42cc7e48be30de5 0x12740aa815f0fb2)) (q (w 0xc1ac811301ae 0x3401780010bfe 0x1e402e80b48063 0x3e404a80130922) (w 0xbc2ff800710da 0x23a41ba40138776 0x18dc7ed403b8422 0x1d1420987af0d8e))) (q (q (w 0xbc2ff8ded004a 0x1c0456b40258026 0x284343825b1f32 0x5b412388390436) (w 0xc3401d80250276 0x4c3f680310fb6 0x1c3d4800d0776 0x195c00085ff0006)) (q (w 0x5e2000c02f000a 0x120c11640038906 0x1cec33086630e92 0x13c21040058c1a) (w 0x365c785950b1e 0xd7c0aa8565183d 0x482009c33b135e 0x370c50284690b2a))))) (q (q (q (q (w 0x2cec0f689ac804b 0x180467a4031961a 0x38bc078403b8272 0x170450181de8083) (w 0x1a04528404fa1ca 0x3e840e640559072 0x9e43ec813901d6 0xaf43ef84d51a86)) (q (w 0x11a036c0010fba 0x13541a640738002 0x1f9c03980798fbe 0xc2c82387da80e7) (w 0x1ac3f580010fba 0x1ce03982fb0fce 0x3a047c00d20cd 0x30b42ca809b0a52))) (q (q (w 0x13ac2a88dfd074e 0x296260851516f6 0x1145f287d91abe 0x1f7403c806b0fd6) (w 0xba035c7e10002 0x1f8400087dd011e 0x1f7203cc0730cae 0x10b2006c001001a)) (q (w 0x33d423d86210c02 0x1c9c002813f0032 0x1f943138de30e0e 0x1e44798139001a) (w 0x2943ec80bf04ae 0x43ee804517ca 0xbc3f080110fda 0x5843f187eb00e6)))) (q (q (q (w 0xb0c1c340058fb6 0x74c3ec400d86a2 0x1ef41258131001a 0x135c524867f003e) (w 0x1f7c26a89d509a6 0x1f6c0b087e3000a 0xc64181830b062a 0x443f6806b05f6)) (q (w 0x16039802f0fc2 0x1f743f180090111 0x1401784f10002 0xdc51e87ea801b) (w 0x11c01a4019800a 0xbc00c801f8fda 0x12d42e840198002 0x15b402688f1000e))) (q (q (w 0x3400c87e50002 0x400f802f000a 0xaa42e2400d805e 0x43ee85c1074a) (w 0x1f7c1e087ec8033 0x1400cc019006a 0xec3c6401f805e 0x43ee8319054e)) (q (w 0x7c3f2866d0fbe 0x1400687e7005e 0x7e47887a8801b 0x160178005001a) (w 0x1952006c30d00d9 0x246401bc3cb0402 0x343f58029209e 0x1f9c1e784a10fb6)))))) (q (q (q (q (q (w 0x4400280010fba 0x7f43f2400d805e 0x1f743528281028e 0x142fd86570002) (w 0xa601780110fda 0xb640a3816b0fc9 0x195c2fd802902c2 0x14640028699001a)) (q (w 0x1fb400087dd0fc6 0x1f6a006c02f0022 0x1c443f2907d134a 0x1fb400280010fba) (w 0x102014c02f0022 0x2f5c54a403b8a32 0x1f943138a111d32 0xa43f385fb0076))) (q (q (w 0x14643f6800d0fb2 0x1400087dd0022 0x222006c7e3005e 0x1f74017800d008e) (w 0x13a014c7e30002 0x147c5168da1074a 0xbc0068089000a 0x1063f180010fba)) (q (w 0x28640858feb11d1 0x17ec3528d29013a 0x37b45168da100aa 0x7c01487e7074a) (w 0x22428f80050fc2 0x43ee802f001a 0x11602087e50fc6 0x1541a38a5305c5)))) (q (q (q (w 0x11402087e51bda 0x1f9c3ed830d159e 0x343f08005003e 0x16d2014c029005e) (w 0xa402287ed0536 0x1f8c00087dd0112 0x1e5a014c02f001a 0xe9401482570632)) (q (w 0x1f84044801f0a3e 0x43ee87e3001a 0x385c3b5400d805e 0x15b435285f51eaa) (w 0x1fb41ad8007096a 0x7c02380350fbe 0x1400087e700e6 0x3a014c00d005e))) (q (q (w 0xfe42e180671d7e 0x189422e817d08ce 0xf446e18da7140a 0x195c00680010fba) (w 0xbc01485fb0022 0x36140074041800a 0x18461684b10f22 0x238c6de83a50866)) (q (w 0x22c43040458a2a 0xfe402287df136a 0x195c02087e50c4e 0xa42fd80110fda) (w 0x1f8401f87eb000a 0xbc00680010fba 0x3a41998024807f 0xfe40bf896d0262))))) (q (q (q (q (w 0x189432581550fb6 0x370c6d38a050026 0x3400087dd07a2 0x1f8400887ed0cae) (w 0x1401780290bf6 0x1f7a009c03f0fb2 0x1a0c2878515136a 0x176406b85650766)) (q (w 0x3a643138a110bba 0x1f6400987e502be 0x1f8400887ed007e 0xa42fd80010fba) (w 0x7a009c005005e 0x6601780130032 0x48c353860301a5 0x266415380c70182))) (q (q (w 0x1fb414083191256 0x7c00c87e51b6e 0x34002802f0bf6 0x7a012c0130052) (w 0xfe01780131bda 0x7cc3f7800303cd 0x385401f809716ea 0x1f940af8db71d22)) (q (w 0x95c11881590032 0x7c02a80250fb2 0x3401485fb0026 0x60178001000a) (w 0x1b82001c8a119b1 0x161c00140058cfe 0x28a001c325091e 0x57c3fb400d8252)))) (q (q (q (w 0x284c4c740138676 0x86c17686fe8033 0x2ac06f83910e2e 0x250415283bf04ba) (w 0x18c40af8ebb0c66 0x9619d85ff04a6 0xa60de800104c9 0x5ec36b852321de)) (q (w 0xbe00085c11246 0xe9428f83570821 0x3a01fc0010b82 0x145448640418a0e) (w 0x11600084c1015a 0xaf46578c071409 0x33fc0488378809b 0x13e19d877d014e))) (q (q (w 0x1f94027816f0fb5 0x59c01787e30c9a 0x1f7400887ed0292 0x402b87e1008a) (w 0x231c06b87f0805f 0x1f02027c6270676 0xf4c59d877d1b82 0x1f6c19d87e70fc6)) (q (w 0x15c3f080110fda 0x20140c58d0c80ab 0x15458185550a26 0x402b87e10982) (w 0x1d0c006874680ab 0x189c28289531e12 0x21c3f2400d88fa 0xa4c3778805001a)))))))) (q (q (q (q (w 0x5846bc82c90fc6 0x1f9c3d5805506d6 0x443f68149005e 0x15c3f080450fba) (w 0x1ffa017c0010fd6 0x1f6415f80ed100a 0x1fac02b87e1005e 0x5240ea402f8002)) (q (w 0x41c182bf04c6 0x145404d8dfc808b 0x1fac3ee8caf015a 0xac7d340618002) (w 0x6e000860f0036 0x2b428a85c1016d 0x17d458a886b074a 0x12a015c0010bf6))) (q (q (w 0x12e26083af1756 0x13042718bab1a19 0x406780d1001e 0x1ae068834e80cf) (w 0x6641a58bfd12e5 0x1a2c2728139029a 0x35e447a8ac511ee 0x1f940af80250fb6)) (q (w 0x15c32b860f0036 0x17fc00887ed07ce 0x1594613401b8002 0x7845088a5701ae) (w 0x1fb426087e50c4e 0x1b600d87e70022 0xecc0258bab0349 0x1ce260839313ea)))) (q (q (q (w 0x20408f80e314b5 0x159409285110696 0x37f44d885a707ae 0x1e623e84c10aa2) (w 0x3a3c08c858f14b5 0x4c41a5807d01d2 0x1e45e280cf100a 0x1b42e080731006)) (q (w 0x1f9c02a82290f7a 0x42ff84c10036 0x35e416f83888037 0x43ec83510476) (w 0x29c31c819c80db 0x1b43ed8023142a 0x6c3ec80110fda 0x1ac390406d8002))) (q (q (w 0x1b43f38a430fb6 0x6c3ec8a910fca 0xbc03085ff0fd6 0x6e00080110fda) (w 0x2140b380550fb1 0x1fac00d87e302c2 0x1fac02b87e100c2 0x1fa4720869a8037)) (w 0x17c4f10036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53),(1,140203907670241),(2,4686031503204870152239),(3,66527433515093),(4,16174981321),(5,2040039),(6,2576145825548512415932271150161960),(8,17114521721),(9,534855081420106551980911419433),(11,77077913371531361235042345),(12,8194407945965025228775095842226217),(13,14295203961),(15,8322490455),(16,139103321989175),(17,100609676443681),(18,2576165635006992571706332051595305),(19,37782769222615993248432188),(20,1017933926738804908),(21,8855405546406578823209),(22,76473450416678704054173736),(23,14430150780),(24,4686036006804564459578),(26,17114497145),(27,628945781761210855775486271665),(28,21104009731682276560051684850843090985),(29,9372026980363715403977),(31,9298240004068877181129),(32,6789140490836857880628),(34,12282282024),(35,16174981192),(36,569520428081629025431142531113),(37,1040449725718372498),(38,76776087785533020799934665),(39,534855081420070523736198488119),(40,7969930299079092658311),(47,257522661221307970811783872528),(49,1139543212849635529),(50,79723788034088),(51,118211795787925),(52,869295344537747508),(55,7416460413525399052328),(56,38387859348754407243718697),(58,572024230469443663),(59,8389402689),(61,32071438946926878123630532403470663743),(63,2109623164542644893753822012416018),(65,4685909891720541708343),(70,2576175541247758888266520236204041),(73,2576175541247685173355517024067628),(74,4686036001855420047430),(76,139104932798665),(77,118761685901447),(79,17281444704722641977908873823422398468),(80,3837386678228132069383),(83,1824027674583572545),(92,4685981954811332255785),(93,37782252628212986168066092),(94,986406527840714899),(102,126457259892841),(106,14228299911),(119,69827377856577),(123,1148554809278431447),(124,572025879065714767),(126,69827377766487),(127,563009331210412070),(128,4686036006254808907849),(130,508967238012215341),(132,12885942397),(135,15033958525),(136,140203706294465),(138,9408965514404019552462),(141,3800358072196757004296),(151,123709488275510),(154,3837305613435309203461),(161,72544072527512889412976680),(162,802216580738348213673103294537),(164,11073388584),(166,11611185204),(167,138002468020357),(168,11074052148),(173,4685941425711475925000),(174,37783101295548811599986753),(176,15101075580),(178,4058752127207096115207),(184,127005338427432),(185,100616522227752),(187,127004801294376),(189,132506655056079),(191,819750800901324841),(192,1035923583015108649),(194,123703179010133),(199,9408920467961378512919),(207,4169432591650964299855),(211,828759099600830504),(212,792724804889280552),(215,828759099466383400),(226,572024230469156911),(228,309521886191296836279728439316),(232,1819489987813892140),(238,109958746873950),(240,4685981958108659130390),(241,72844163673661903215337512),(244,5111761499650913878471174930890792),(245,631416519255919238044409323542),(257,9408924972108479905833),(258,68727060570157),(260,959370085729984564),(261,8375290240454929866793),(262,69825095983126),(265,309519165997400627436425879556),(267,968378385838825650),(271,4169450593403479105577),(273,4169459613796336648237),(276,508963937396793361),(281,15101141112),(284,12885926010),(292,1769592),(293,106114751537192),(294,132504104607784),(296,9298023766404100423721),(303,30239120072723),(305,12282388532),(307,12013690932),(315,1121528813467639968),(320,12819292285),(322,103916265185332),(323,101715899752500),(324,37781809897339221321302060),(327,855785096552300596),(328,846774597487591476),(329,846777896022474804),(333,12953329760),(341,5172638446277694988786426493731028),(342,136901613223976),(343,68727060668476),(351,101717106917416),(352,136901614297140),(354,122060287959187),(356,106115287646248),(357,136902151184436),(363,8389607469),(367,106115287662644),(368,508963388110790697),(378,1148524020133707828),(380,277331515164784973462880239660),(400,139100906020916),(404,982955826473919144470224642071),(414,572025879065534511),(421,12953575596),(427,1135039062661013700),(446,567522276753776686),(449,103366374359080),(453,15101255800),(456,1416262035383727805107925148599386072104140841),(461,1148554810285105371),(493,274853519207739438184538759212),(494,6571810230749138825169523169632326),(500,17281444704722641830312398836019027972),(508,8855085734207045771305),(509,72846562344937013403631668),(510,1062952877158998068),(519,118210453495860),(520,7969952820925855989812),(522,77077544409626638602608692),(524,224306412503116),(531,4575283467173465800748),(533,9335178533707510562868),(541,4685968437415044980791),(545,4169428079254102941764),(554,8191322758109136568452),(555,572019280922140745),(557,4685981958661636341798),(581,738650267977228340),(585,828762946817654836),(586,21103725755664602350500046195415957548),(587,132504305901620),(590,77076031231611611451564070),(601,4169450606597618802705),(611,4169401059304599380000),(620,2535603291679103700820683603165228),(622,37783101209949078571499524),(624,596758433491956377602642804886),(627,549493036313665555),(640,101709120962600),(644,77077507502624395243356350),(654,2576175533993207837397064383651884),(657,124257967702056),(658,4686036006805437079607),(665,35738289020960),(668,4169450606599229218833),(674,132506654974153),(699,1135039063399112893),(710,4169428084751191056391),(730,1148541614333436064),(733,1085491219684565185),(735,9224371956933029675195),(745,1121520016703365172),(746,140203907539116),(751,16711606324),(752,1017930623573082164),(753,90168342782012),(756,314474553079719074496963362862),(771,1085491218207932468),(781,3732416491514292774933750411354185),(796,35737148137504),(806,126457259958377),(814,9664602209),(819,544992185599828009),(854,3800452665382795665449),(863,37783433377475084505653256),(868,140204713058517),(870,139100905914420),(886,828762948495392820),(887,1022420481855488052),(895,216055242866692),(900,222652312633348),(904,1085494518890553545),(905,140203907596463),(908,3252503),(911,20771479603941441459990818221829054481),(917,3252517),(918,1080990367828877417),(923,2039910),(927,217707194990636),(928,216060075294796),(929,222105241501740),(930,224854020571180),(934,222657145061452),(945,3318085),(951,3318087),(955,217709342736460),(956,26643054691),(957,27381252195),(961,1148557009375387700),(962,27112816739),(963,69827377242133),(964,136904298913993),(969,132505447014564),(970,1013430876867567812),(976,1148539962314195094),(981,131954818097257),(986,117112150016204),(987,9408668240540568223894),(996,562985690569449504),(999,9408970011955728621740),(1000,4058752127206357917737),(1003,869295895099056180),(1018,391853303446970375),(1020,1148557009375469783),(1021,16980295892),(1023,828762946682650664),(1026,117107988676660),(1031,140203907670151),(1032,36876001039406278252265522),(1033,6936804524215376068660),(1043,29017724939481407440912404),(1051,1405117107468425925369971755242266612084359209),(1054,9335137995815252402228),(1063,117110337478708),(1066,1062973771504853198),(1078,572013783632502857),(1082,140204712927284),(1084,68723839148049),(1085,77072858387118536748621865),(1086,139103388934196),(1089,69827377741886),(1090,69827377619015),(1091,8255086660),(1095,3837386676579804168214),(1100,572024230469492798),(1109,5839167508),(1114,69520613820923800820572201),(1115,119305065365576),(1117,119305065463880),(1119,38388006891177951707627582),(1127,17114325164),(1128,4464621033075656753200),(1130,990910679572701236),(1134,5704417299),(1135,8855504620655411175476),(1136,972894630654926900),(1138,1148524020133584948),(1140,468430990793498671),(1142,132506319167540),(1143,387322213545590788),(1144,8322211925),(1146,139104395952316),(1148,3320765255823988736044),(1154,959367887646138420),(1156,828762947891413044),(1166,123709420413013),(1169,132506654711860),(1170,2109610787862593415526467190202438),(1176,8523849788),(1177,4685765758937326682129),(1180,136901613240372),(1184,571992890495352870),(1186,4827785482275393497908434744713224),(1192,4686036006805437251688),(1193,69826370822199),(1198,62128917127200),(1202,572010483352526896),(1203,38387195238940657437827113),(1207,16711950537),(1209,109960826789897),(1210,563017027993190445),(1212,563012081533165641),(1214,1135039062660972740),(1218,100615448477828),(1224,6510215233),(1226,15905824890),(1227,15905841277),(1234,1085491219684466881),(1236,3320765255824928448516),(1238,8523849836),(1240,62128917299273),(1244,563012080190865449),(1245,508942496047636512),(1246,6510157841),(1248,38387564205356125113475113),(1249,16711868629),(1251,122601385541654),(1252,140204578291884),(1255,563017031214440493),(1260,124255820816469),(1262,68727664648261),(1263,9335137985368415305780),(1264,4132561614353581309996),(1269,3837386676579804192790),(1270,1017930077441392789),(1282,9372026980363044241609),(1288,4685981958111276490793),(1290,571992889958408224),(1296,4464575975085928947734),(1298,314469716380293918000402497556),(1302,123709756711113),(1303,124259109470341),(1306,69825498636320),(1314,53332421566544),(1315,508960090314432585),(1332,67625804152854),(1336,1085473625350602804),(1340,8523409190731657134287),(1342,4169428067157797052452),(1344,118209782145156),(1346,17114554558),(1352,15503646772),(1354,4058752127206894788649),(1358,69827377872990),(1361,1013428677844271264),(1374,9408708773487305965734),(1378,139105000104124),(1379,127008760733831),(1384,3837283095438514528273),(1385,136902150586440),(1387,463918595878494230),(1388,4058752127208035786790),(1397,382848854179086342),(1400,131951059410985),(1401,38387564200843729929953321),(1408,131954818285649),(1413,123709890928846),(1414,69827377872958),(1415,1148550411030347948),(1421,138004548583588),(1423,140202632134828),(1437,69825498669118),(1439,8523332621290379026567),(1444,69825498669088),(1451,8389533741),(1456,3837386691973973729321),(1466,4648867771589467684908),(1472,1024059),(1473,1040453574210543748),(1477,33852284393686771224117264),(1485,3837386676580274069545),(1499,16711868617),(1502,563003285440143392),(1508,572025876515348512),(1509,468396903785209861),(1511,68727664287771),(1512,999917878962077719),(1513,968378385771675814),(1524,1819489987478298665),(1540,139104395690171),(1548,1824027674583752780),(1552,77078245336349749439611014),(1560,1085494518420775118),(1563,3837386668332997222436),(1566,103910358917182),(1573,9408924972110023606472),(1577,3837386676580475330592),(1585,6510329921),(1605,990909029499961491),(1609,46734747738185),(1611,15839584420),(1612,15839584452),(1613,15503040581),(1618,69825498570825),(1628,53332421566496),(1635,8523849793),(1637,1148550411030347951),(1655,140203907473598),(1660,972895731106570390),(1665,436884902143926289),(1668,4686022496006085025847),(1673,16711950551),(1676,4612194969170645196841),(1677,4686036006804967137335),(1680,4686035998007800373303),(1683,1130525566757953671),(1684,572025879736934462),(1695,2576175538829759720132764454305838),(1696,62128917241935),(1700,4169459613796873543697),(1703,4169459613797343305769),(1706,1787976332609732614),(1707,302088200514816231442559230007),(1714,53330676531260),(1721,855785096552194183),(1724,139101174472756),(1728,10256777048639016419346),(1734,7711207437308577259537),(1736,38386715538020300621275180),(1737,16711950549),(1739,140203907473580),(1742,68727664943181),(1744,123709689569481),(1745,1819489987276906528),(1747,127008023060646),(1760,53331481927712),(1761,130857387614409),(1762,136897251409992),(1781,563001636575395866),(1785,563012080190726176),(1792,468430989786751023),(1797,65289669010055925983150215),(1798,6644473876),(1802,47832447107091),(1813,307043285955930541509908742220),(1821,123709689569425),(1831,2656412220204165152772),(1839,4058752127205888040982),(1859,178674532204588),(1867,37783101318059662709833774),(1871,8191210144476200812679),(1880,4464575966839121977352),(1885,38387232159441056772317225),(1891,8389492827),(1898,34156250045217882449068076),(1907,508942496182009897),(1908,8302034750498370273430),(1912,572024229798355023),(1913,4132561606655657492524),(1914,69826370871355),(1930,4685981958661636407358),(1931,4685972948712528855103),(1946,68725986828350),(1955,35738289045525),(1998,140203907670214),(2002,1783487578738401321),(2013,69277554573364),(2031,139103322218702),(2034,8892344075504718553248),(2045,4169450606598088564777),(2050,139104395952292),(2065,16711688244),(2068,7969930299079227113481),(2083,1139543210366345404),(2087,1139543211977023664),(2099,131956831363177),(2104,1139543211104600252),(2113,4685981960860659482665),(2136,15089765437608407670790),(2143,1143967636028620855),(2149,436896998315589697),(2154,9664471073),(2159,62128917127233),(2166,1085491220154384529),(2167,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x401202ac01b0fd1 0x1a7202bc0010292 0x1ae0008061855a 0x24e416589670fb5) (w 0x1f946c9869d0fc6 0x1f84000806b0016 0x3712017c02f00aa 0x4ac36487e712ba)) (q (w 0x1f8c01787ed1f76 0x1546c9801b099e 0x302200dc0010fd6 0x6a017c0010642) (w 0x172a02ac7db198e 0xbec14986ef00ce 0x6c4d689310c02 0x1f8402a82c90002))) (q (q (w 0x3ba036c0010292 0x1ce3f28c970c02 0x11c58689750126 0xcec00d81490d4a) (w 0x34a403940798002 0x1f6c19d80790fce 0x1b40a4801b0fd2 0x430340738002)) (q (w 0x147c6d0841080f3 0x1f600083a5145a 0x237c0f48ac71025 0x170464b85230872) (w 0x149431387e50103 0x3f43f180790fce 0x52403680730592 0x1b6000801b0d82)))) (q (q (q (w 0xefc0558d550e7d 0x2e6c152829f0c66 0x1ce0af85ff161a 0x65c395805b0281) (w 0xd045c5873f1d62 0x42ff815f00e6 0x19c13380bc810b 0x5ec64c88550096)) (q (w 0x180404287e50b82 0x26f44d682d71702 0x1f841b586a50fc6 0x400d80470cae) (w 0x1f8a033c7e10b76 0xa8c2b480d71dd2 0xecc44286851b22 0x36742ec85650c0a))) (q (q (w 0x189c5088951152a 0x21e352815f1a52 0x26c2018cb810061 0xc419f89ad1a7e) (w 0x6c35280b900ea 0x235402540318fba 0x144c53c8b0b0f2a 0x1f9402680310fc6)) (q (w 0x19c3f3802b010e 0x6c36087e10982 0x176a015c0010dba 0xeec0af8b9b1e2e) (w 0xc62ff87e5116a 0x16dc1c98d8d0f79 0x1ed458584ed21da 0x1364cb86708097))))) (q (q (q (q (w 0x12e5858fe50095 0x12c247863d0099 0x15fc618404b8bfe 0x138c2dc404d8b12) (w 0xe3464b85c90cde 0x1340258285050e 0x3f43f1829b00f2 0xc42e089230696)) (q (w 0xac00d8009008e 0x189c29240098002 0xa8427988108063 0x15c435285e904ba) (w 0xc435288831b3a 0x12e292862f08ae 0x66c34487791f49 0x12ec106829d0532))) (q (q (w 0xcfc04686bf0bd2 0x115c292862f0096 0xc43f2803f0fba 0x1f9c2fd80fd0fc6) (w 0x1543f4802b0012 0x6c35286c100da 0x325c2bb85c88013 0x40a4801b0d82)) (q (w 0x10c40280408057 0x93442781a7035e 0x202018c0010292 0xc40a4801b0d82) (w 0x265433a40418002 0x116461086a30f9e 0x3e7440782030c76 0x12e00089231896)))) (q (q (q (w 0x1e9c3a0837d004d 0x159c5cd88e90c6e 0x1ab41dd8ad90ad6 0x20da013c5ff02be) (w 0x2882026c66b042a 0x54451740558776 0x1dc00d40678002 0x206037865c80db)) (q (w 0x1f9c03687db0a02 0x40a487dd008e 0x1b603687e2810f 0x1f9423e89bd00bd) (w 0xc402087e70f56 0xf9c03687db0a02 0x443f087e3010e 0x43f480090fda))) (q (q (w 0x1f603e87dc810f 0x1ed44e485bf0379 0x162c6658b0b0842 0x19340f188cf1b2e) (w 0x5243c980030fca 0x443f0807d07ce 0xc0474340898002 0xdd4315860507ba)) (q (w 0x8ac6a484b30e3e 0x57402f408b8902 0x1f8426783bb0116 0x1eac3f387ed0022) (w 0x1940d4405f87ce 0x7642f087bd02ee 0x10e431182090966 0x325c01585230c02)))))) (q (q (q (q (q (w 0x1eac02f87e50b82 0x52436080890fce 0x6c3f6807d07ce 0x271c0f5402b8002) (w 0x1eac3f2818f0776 0x1f6c28080310082 0x21c03e83e70056 0x243f680110fc2)) (q (w 0x3fa015c0010fd2 0x29141708e9716ea 0xca43e8403182be 0x3b543bb82151cbe) (w 0x37aa020c5fb11f2 0x159c35385a3179e 0xc423d80410976 0x1f840cf8b8116ae))) (q (q (w 0xc62fd87ed0022 0x2cfc4028c8b001d 0x180421e85390f7a 0x19c1ab85c512fa) (w 0x1b401887e50b82 0x11c1d287e70bf6 0x1f8c01586c10fba 0x400d87e90012)) (q (w 0x9c02587e48063 0x443f082950cae 0x2772013c3e70fda 0x110c5b089250cfa) (w 0x10623e83bb0d5a 0x106470a90b10335 0x3a5c301821502ae 0x1046a08b81009a)))) (q (q (q (w 0x9c3f3847d148e 0x1f8c01885ff0fea 0x443f0801b099e 0xac3f480090fda) (w 0x223c06d8e4e804f 0x5420483b310f2 0x89c53e8eb100a6 0x57c70a87dd0a3e)) (q (w 0x563f680110fc2 0x2bc41d990291d61 0x16d40c78137111e 0x36840af80150fb6) (w 0x147c3f387e520ce 0x11c1d2803f145a 0x1fb400d86c10fba 0x5c43d87e4802b))) (q (q (w 0x1cfa00bc3e70fc2 0x89c19a89cf0652 0x18ac33e81110fb6 0x22d45b08b9b0c4a) (w 0xf9c2e783bb00aa 0xc600887e10bfe 0xf6c30187630289 0x34646a78ffb03a2)) (q (w 0x814144403f866a 0xcd401f847708e2 0x133c1898ee70672 0x443f080310bfe) (w 0x105201fc7e90fda 0x1f9401f87db0b16 0x1f9c11487bd0062 0x9c00a85ff002e))))) (q (q (q (q (w 0x1fa43f680110056 0x2600080090036 0x1ffc40281730089 0x4600087d9057e) (w 0x400d82df021d 0xa04540828e802b 0x1f641318015120a 0x4bc00087e10036)) (q (w 0x1f6200ac0090fc2 0x382c03440178012 0x241400780511ae6 0x2612013c25105be) (w 0x1fb448287b711ca 0x1f6c07e82df0fae 0x5c13187e300ee 0x400d80150012))) (q (q (w 0x23846d080268057 0xe94516851f0fce 0x1b043ee80470502 0x413180110036) (w 0x2545e488f8804f 0xeec62980f910da 0xaec0aa849c8063 0x8c3e480310fda)) (q (w 0x414085ff04c6 0x1f9c14d8a708063 0xbd401fc7ed0c36 0x166c01887db05be) (w 0x454887e50bfe 0xb7c55e803e8063 0x1a0c2ed81550472 0xc406b8ad714d2)))) (q (q (q (w 0x9c2ff87e50776 0x2a44131802b0b36 0x24008801b002e 0x263f48001002a) (w 0x1f643f28d090fcd 0x1f844e180088023 0x5e34d8008802b 0x22013d0df0fcd)) (q (w 0x1ef2015c00100c2 0x9dc09281331266 0xac00a8d210fc6 0x4200ac0090036) (w 0x6c35280090016 0xeec4f54011802a 0x2a148778496802b 0x15941998b0f19de))) (q (q (w 0x1fb41898c631aca 0x6c29087e30022 0x9c0008009002e 0x5c29088b70fc6) (w 0x1f640048699099e 0x4481187da8023 0x22008c0010012 0x2600080110bbe)) (q (w 0x30f4008c00107f9 0x122c4d640178c1e 0x5c3f5801b8bc6 0x1f7c01a87ed0676) (w 0x52400487e90fb2 0x4ac26340178002 0xd43f6833b1676 0x9e3f487d90fce))))))) (q (q (q (q (q (q (w 0x9a00dc0010035 0x30da00bc009002e 0x285400c40278bea 0x4ac0538dc11692) (w 0x109444386e68033 0x169c2b78c190722 0x168c6d1863905fe 0xcec0958377142a)) (q (w 0x1f643ef80350fda 0x5c00486570fd2 0x1fb411389648057 0x2401a80170fce) (w 0x5e3f487d90056 0x204a015c9df0fb5 0x6bc0d382fb0086 0x1fac3ed824d1262))) (q (q (w 0xac00085010292 0x1fb400081490012 0x3bca015c009006a 0x28947008787177a) (w 0x26b40e78ef1004e 0x9e35286c7060e 0x1514210863f0051 0xa62e0817b1b86)) (q (w 0xa43f285f5004d 0x18041fe8139029a 0x1f7c36389ad05f6 0xd43f687eb0d4a) (w 0x9e00086570012 0x9c3ed8d79208d 0x1e1c5de40278002 0xb5c2b481c913c2)))) (q (q (q (w 0x1f740808ca5135a 0x243f586a50fbe 0x1b8c1f6859e8053 0x37c72f82a51442) (w 0x16c12f86ff0e2e 0x57c050819915d6 0x4e43f28ca50bfe 0x1f743ed89df107a)) (q (w 0x1fb401380290fbe 0xac32b8009006a 0x3602013c0010fb2 0x97c477402984ba) (w 0x784575802b9796 0x32942fd858d02be 0x135c061807e8063 0x1f9c0a48080807f))) (q (q (w 0x343f240418002 0x1043ee87ab0286 0xd43f687d90a02 0x1f6c3f080270fce) (w 0x360008009002e 0x744d481031691 0x180c512851d09a2 0x24c44d6807505ae)) (q (w 0xd43f687eb0d4a 0x1bfa00ec0090fbe 0x134c3b48bcb04be 0x15bc01e8683078a) (w 0x28440f08a950bb2 0xf62fd862702be 0xfe40bf81311d3d 0x119c32584690696))))) (q (q (q (q (w 0x28146e1887d0c4a 0xf43f285c11b4e 0x1f6c3f683e7003a 0x1f8401387e70bf6) (w 0x243ef80350fb2 0x355c74b401d8002 0xc465285690a3a 0x25e40ee89ad1a32)) (q (w 0x2e423e87eb0d4a 0xf600487df0fba 0x87c27380290071 0x1b7c37187850e32) (w 0x38ac3a687770c02 0xfc1c983950b96 0x15a42e08b8302a2 0x32944d887e50aca))) (q (q (w 0x11f401e86c10062 0x17ec00e852d0fba 0x9c3ef87e7001a 0x166c00480350fda) (w 0x400b87e10fb2 0x348400f400d8fd2 0x2401a87d90fda 0x2ea00bc7e9001a)) (q (w 0x26446f9833908e6 0xabc65c812b1e6a 0x28d200ec12b0626 0x524280806f21aa) (w 0x1f92013c0010fb6 0x17d426889ad1936 0x1c00f84b5004e 0xd43f680830fba)))) (q (q (q (w 0x1f6400680090fbe 0x1a6a003c7e9002e 0x5e3f5800d8132 0x1f6a00fc0090fbd) (w 0x1e0c81182fb217e 0x1f9c000800920e2 0x23c43f080170fd6 0x1a7200bc007003e)) (q (w 0x400380171272 0x2edc86587e0802f 0x7c1f38ad30fb6 0x408c0844027800e) (w 0xa60008017000e 0x175437a868b11d9 0x1f6c79a83330b2e 0x1fb434d90230a4e))) (q (q (w 0x1c2cd80090052 0x1f9c0008027002e 0x9e4ae87dc802f 0x5c00387eb001a) (w 0x2edc00e87e0801b 0x360038017001a 0x360068027002d 0x165c04d8d270229)) (q (w 0x36095800c802f 0x1f6c00ec0012045 0x1e3ec8007001a 0x15c7ef848f0059) (w 0x3600080070fc6 0xa42013c0010595 0x413140298002 0xc6000814c805b)))))) (q (q (q (q (q (w 0x140201cc00102a1 0x4249403d8002 0x10600085de807f 0x1bb2021c0010d99) (w 0x421540458002 0x12e0008874808f 0x23b2026c0010ba5 0x454840518002)) (q (w 0x15600083fa80a7 0x248a02bc0011211 0x4207405f8002 0x19600082c080c3) (w 0x148a033c0010425 0x40a440698002 0x8e000802280db 0xe0a037c001057d))) (q (q (w 0x43ff40758002 0x1fac00687e68003 0x146401287dc801b 0x344c3ed87e90026) (w 0x243f187fb02c2 0x7c47887eb000e 0x1fe43f6400d801a 0x1c00487e30ff6)) (q (w 0x363f3800d0fd6 0x2401a801b0fd9 0x1f8c68987e900da 0x4e00f800d000e) (w 0x1f840c2806b0fd1 0x7c00387e30026 0x1a1c12e84d88027 0x250419e888512ea)))) (q (q (q (w 0x1a940af8ebb0676 0x2e0417c401b8bea 0x26b416b8ad102b6 0x11b425387bd12e6) (w 0xa6c4d28aa30fba 0x2401a87ed0d4a 0x1f8c68987e90bea 0x97416b8072804b)) (q (w 0x1ce352815f053e 0xe3402e820f0335 0x24c416b82fb010a 0x1cc199833f0536) (w 0x1f6c01285190fba 0x17d43f686a50036 0x13c468987e9006a 0x57c00f800d0012))) (q (q (w 0x3600980070fc6 0x3aea00dc1850491 0x142012c5f70776 0x162c3898b1f0416) (w 0x1e2028c5f70776 0x1fb401287db004e 0x1fa400d88bb00a2 0x1f8c00687e1030a)) (q (w 0x1f9c00f80070026 0x4e00387e2801b 0x17c02a863f0379 0x183c01787e50012) (w 0xd04779401b8fd6 0xec43128423161a 0x180401c8c9900aa 0x2e044d689d905ae))))) (q (q (q (q (w 0x1fb43f086a50e22 0x17043f48003030a 0x2400d87e50016 0x1f9c009800d003e) (w 0x17f44e040038fb2 0x189c70685d8801b 0x419c027401b8bf6 0x195c3ed85190fca)) (q (w 0x9600980210006 0xedc0b18c9311f1 0x3c5422d867f0d56 0x254c19d82231132) (w 0x843ee87db0c4e 0x1fac012872d0026 0x1f9400f80030cae 0x10c12a8028804b))) (q (q (w 0x17940aa81711282 0xe4c3ed843b0c4a 0x170401d806913da 0xc32b8009004a) (w 0x1fac010806d0dba 0x4c1c5801f0026 0xea41628454804f 0x171c2e685850d22)) (q (w 0x146400189510c02 0x1b432b90670026 0xc3f28627004e 0x2c02014c0130466) (w 0xbec1c3807b0496 0x34a4199829b1262 0x346c54e87db007a 0x1c39687e50c4e)))) (q (q (q (w 0xa400180270cae 0xa60098d130fd2 0xa42e089970b8d 0x27a013c06d004e) (w 0x4d446e84d3000a 0x1f743c487e8800b 0x9c0098003001a 0x1fac01087e50fb6)) (q (w 0xa8a006c0250026 0x177434283b317a2 0x1f72012c5850bb2 0x4c36e80298076) (w 0x1201cc0030cae 0x3b9c7a382ff061e 0x242fd80390fbe 0x89c19d800d000e))) (q (q (w 0x2c3f480270006 0x843ed4005801a 0x1600280130fd6 0x14013833b1371) (w 0x1464012400d8006 0x1f943ee815f0c4e 0x220c31688268043 0x17ec0104025961a)) (q (w 0x860018013004e 0x78400d81650055 0x17ec3f2815f0c4e 0xc2788021003e) (w 0x1b74014801b804e 0x8600186570026 0x3b1c32c865b1289 0x1afc58688bf0c4a)))))))) (q (q (q (q (q (w 0x1372014c5fb0d4a 0x94014805900b6 0x964bc86a5038a 0xa61cc80c909ad) (w 0xa403383e90e11 0x1d143a1877b09ce 0xcfc1a086c316ae 0x17ec2e786a5004a)) (q (w 0x1704010801f09e2 0x1401380070036 0x1343ed40058006 0x4c00680050fd2) (w 0x4c48e801e800b 0x25bc006c7e9000a 0x3200dc7dd0026 0x2bcc39b402180d6))) (q (q (w 0x6c010800d0fc2 0x1fb2002c003000a 0x363f48009006a 0x86035801b800a) (w 0x1fb2012c05d0235 0x53c0074005800a 0xb1446782ab0ac2 0x25bc284804b002e)) (q (w 0x141cd80f70b06 0x2c00186570012 0x3e00d80130a36 0x187c21b8b1b0229) (w 0x16dc01885610836 0x1ef40998e3b0f42 0x1f6c2c58227004a 0x33400a80d7031e)))) (q (q (q (w 0x25bc3f287fb0fba 0x1f8c3f080050736 0xc32b80070012 0x3c00d800b0042) (w 0xa0410b40038fb2 0x16001806f005a 0x10a003c8ab0fc1 0x1bc3f580eb008a)) (q (w 0x16002800300ea 0x1400080bf000d 0x6001806f003e 0x23448418105084d) (w 0x8c4dd8a151dea 0x400185f1044e 0x15bc24a40058c4e 0x129433a85a30c4a))) (q (q (w 0x14cc681820f0f7a 0x8c50a84f106f2 0xf9c00085f50006 0xcc1e240078c1e) (w 0x81c2b785dd0302 0x129433a85a30c4a 0x8945f487bd0ede 0x14c2788023041e)) (q (w 0xf9c00085f50006 0x42005c1550c1e 0xdec0cb82fb0272 0xcdc5e981550016) (w 0x183c3f180070666 0x1fac011801f005a 0x1f9c00180010bea 0x1f740388018800f))))) (q (q (q (w 0x1f9400080070fc6 0x343f4800300a6 0x18c01b904e800f 0x11a005c00300a6) (w 0x3f7c32284e10d1a 0x1ef425390ed0cee 0x3e2c2820f044a 0x3f7c34685af19f1)) (q (w 0xccc47a8ac50092 0x3c1bd837905f6 0x14c000802301d6 0x2c017860f0006) (w 0x1c3f387eb0dba 0x143f24007801a 0x1c3f4800300a6 0x331c0064005801a))) (q (q (w 0x2406a4005800a 0xfc02b80450302 0x194000805301d6 0x163f08003000a) (w 0x14c3f286670fd1 0x600f80010006 0x160018041000a 0x43f080610fb5)) (w 0x1f6a000c0050006 0x740004003800a 0x6 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h78 h79 h114 h116 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4031,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1159 85),Z1851,Z2753⟩,⟨(R u79 Z335 79),Z1320,Z2030,(R u57 Z2925 57)⟩,⟨(R u14 Z682 14),Z1504,Z2197,Z3320⟩,⟨(R Z985 u81 81),Z1643,Z2413,Z3694⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4058,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1196,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2799⟩,⟨Z405,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2054,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u79 Z775 79),Z1533,Z2261,Z3446⟩,⟨Z1018,Z1749,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4110,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1220,(R u101 Z1941 101),Z2840⟩,⟨(R u14 Z465 14),Z1424,(R u121 Z2093 121),Z3158⟩,⟨(R (R Z908 u17 17) u50 50),Z1571,(R u101 Z2311 101),Z3522⟩,⟨(R u21 Z1077 21),Z1782,(R u121 (R u114 Z2516 114) 121),Z3902⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4132,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1256 u17 17),(R u101 Z1995 101),(R (R Z2880 u64 64) u184 184)⟩,⟨(R u79 Z550 79),(R u21 Z1456 21),Z2156,Z3227⟩,⟨Z946,(R u79 Z1596 79),(R Z2380 u78 78),Z3635⟩,⟨(R u85 Z1110 85),(R Z1814 u97 97),Z2639,(R (R Z3930 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),Z1866,Z2773⟩,⟨(R u79 Z346 79),Z1331,Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z751 79),Z1511,(R Z2217 u123 123),Z3325⟩,⟨Z990,(R Z1654 u128 128),(R u79 Z2417 79),Z3752⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4067,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1201,(R u37 Z1911 37),Z2812⟩,⟨(R u1 Z415 1),Z1369,Z2058,(R u57 Z3112 57)⟩,⟨(R u14 Z792 14),Z1544,(R Z2273 u76 76),Z3489⟩,⟨(R Z1038 u116 116),(R u114 Z1754 114),Z2462,Z3821⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1224,(R u37 Z1960 37),Z2850⟩,⟨(R u14 Z477 14),Z1431,(R u121 Z2106 121),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨(R u114 Z924 114),Z1580,(R u101 Z2322 101),Z3546⟩,⟨(R u21 Z1081 21),(R Z1791 u33 33),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3908⟩⟩,⟨⟨⟨Z177,Z4140,Z177,Z177⟩,(R u121 Z1274 121),(R u101 Z2000 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u79 Z556 79),(R Z1470 u157 157),(R Z2166 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z959 u17 17),Z1601,Z2385,Z3644⟩,⟨(R u21 Z1130 21),Z1819,(R (R Z2645 u116 116) u123 123),(R (R Z3937 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4046,Z35,Z35⟩,Z1187,(R Z1870 u116 116),(R u114 Z2791 114)⟩,⟨(R Z374 u136 136),(R Z1339 u122 122),Z2046,(R u121 Z2942 121)⟩,⟨(R u79 Z759 79),Z1515,(R Z2222 u123 123),Z3352⟩,⟨Z1001,(R Z1658 u128 128),(R u79 Z2424 79),Z3756⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1206,(R u101 Z1933 101),Z2823⟩,⟨(R u65 Z440 65),Z1381,Z2063,(R Z3129 u53 53)⟩,⟨(R u79 Z811 79),(R Z1552 u78 78),(R u37 Z2287 37),Z3496⟩,⟨(R u21 Z1044 21),(R Z1760 u97 97),(R Z2482 u128 128),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1230,(R u37 Z1971 37),(R Z2855 u117 117)⟩,⟨Z505,(R Z1441 u76 76),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3204⟩,⟨(R u114 Z929 114),(R u79 Z1585 79),Z2361,Z3608⟩,⟨(R Z1102 u150 150),Z1799,Z2600,Z3916⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4153,(R Z188 u76 76),(R Z188 u76 76)⟩,Z1305,Z2017,(R (R Z2906 u116 116) u128 128)⟩,⟨Z618,(R u85 Z1487 85),Z2170,(R (R Z3258 u123 123) u128 128)⟩,⟨Z969,Z1614,Z2394,Z3651⟩,⟨(R u21 Z1141 21),(R (R Z1839 u44 44) u164 164),Z2654,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4053,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1192,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795⟩,⟨Z401,Z1353,Z2050,Z3052⟩,⟨(R u79 Z771 79),(R u14 Z1519 14),Z2254,Z3425⟩,⟨(R (R Z1013 u28 28) u148 148),Z1727,(R u79 Z2428 79),Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4103,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,(R u101 Z1937 101),(R Z2832 u53 53)⟩,⟨(R u65 Z449 65),(R Z1392 u123 123),(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨Z883,Z1558,(R (R Z2299 u46 46) u173 173),Z3506⟩,⟨(R u85 Z1062 85),Z1772,(R Z2486 u128 128),Z3871⟩⟩,⟨⟨⟨Z151,Z4126,Z151,Z151⟩,(R u57 Z1242 57),(R u101 Z1985 101),Z2862⟩,⟨Z528,(R Z1446 u76 76),Z2144,(R Z3209 u122 122)⟩,⟨Z942,(R u79 Z1589 79),Z2372,Z3612⟩,⟨(R u85 Z1106 85),Z1809,(R (R Z2616 u59 59) u179 179),(R (R Z3924 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4165,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2024,(R (R Z2910 u116 116) u128 128)⟩,⟨(R (R Z669 u69 69) u78 78),Z1496,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨Z980,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2408 u15 15),Z3668⟩,⟨(R Z1154 u151 151),(R (R Z1844 u44 44) u164 164),Z2664,Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1166 85),Z1853,Z2767⟩,⟨Z336,Z1325,Z2031,(R u57 Z2926 57)⟩,⟨(R u14 Z683 14),(R u14 Z1506 14),Z2198,Z3321⟩,⟨(R Z986 u81 81),Z1644,Z2414,Z3701⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4061,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1197,Z1905,(R Z2803 u117 117)⟩,⟨Z406,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2055,Z3105⟩,⟨(R u79 Z776 79),Z1537,Z2263,Z3470⟩,⟨Z1029,(R u114 Z1750 114),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1221,Z1957,Z2841⟩,⟨(R u14 Z466 14),Z1425,(R u121 Z2096 121),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z920,(R Z1574 u15 15),(R u101 Z2313 101),Z3524⟩,⟨(R u21 Z1078 21),Z1785,(R u114 Z2586 114),Z3903⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4134,(R Z165 u12 12),(R Z165 u12 12)⟩,(R u121 Z1265 121),(R u101 Z1996 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u79 Z551 79),(R u21 Z1461 21),Z2158,Z3231⟩,⟨Z954,Z1597,(R Z2381 u78 78),Z3639⟩,⟨(R u85 Z1111 85),(R Z1815 u97 97),(R (R Z2641 u116 116) u123 123),(R (R Z3931 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1171 85),(R Z1867 u116 116),(R (R Z2776 u50 50) u53 53)⟩,⟨(R Z349 u69 69),(R Z1336 u122 122),Z2043,(R u121 Z2939 121)⟩,⟨(R u79 Z753 79),(R u14 Z1512 14),(R Z2219 u123 123),Z3327⟩,⟨Z992,(R Z1655 u128 128),(R u79 Z2418 79),Z3753⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4068,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1202,(R u37 Z1912 37),Z2813⟩,⟨(R u1 Z420 1),Z1370,Z2059,(R u57 Z3117 57)⟩,⟨(R u14 Z793 14),(R Z1547 u78 78),(R Z2274 u76 76),Z3491⟩,⟨(R Z1039 u116 116),(R u114 Z1755 114),Z2466,Z3823⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,(R u37 Z1961 37),Z2851⟩,⟨(R u14 Z478 14),Z1433,(R u121 Z2109 121),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u114 Z925 114),(R u79 Z1582 79),Z2325,Z3547⟩,⟨(R u21 Z1082 21),Z1796,(R (R u114 Z2592 114) u122 122),Z3911⟩⟩,⟨⟨⟨Z180,Z4150,Z180,Z180⟩,(R u121 Z1277 121),Z2009,(R (R Z2885 u64 64) u184 184)⟩,⟨(R u79 Z557 79),(R u85 Z1475 85),(R Z2167 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z962 u17 17),Z1606,Z2387,Z3645⟩,⟨(R u21 Z1131 21),Z1822,(R Z2646 u123 123),(R (R Z3938 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4048,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1188,(R u37 Z1873 37),(R u114 Z2792 114)⟩,⟨(R Z376 u136 136),(R Z1340 u122 122),Z2047,(R u121 Z2943 121)⟩,⟨(R u79 Z762 79),(R u14 Z1516 14),Z2250,Z3384⟩,⟨Z1005,Z1712,Z2425,Z3757⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1213,(R u101 Z1934 101),Z2824⟩,⟨(R u65 Z441 65),(R Z1389 u123 123),Z2064,(R u121 Z3132 121)⟩,⟨(R u79 Z812 79),Z1553,(R u37 Z2290 37),Z3500⟩,⟨(R u21 Z1046 21),Z1765,Z2483,Z3866⟩⟩,⟨⟨⟨Z141,Z4122,Z141,Z141⟩,Z1231,(R u37 Z1972 37),(R Z2856 u117 117)⟩,⟨(R (R Z506 u76 76) u78 78),(R Z1443 u76 76),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z930 u81 81),Z1586,Z2366,Z3609⟩,⟨(R u85 Z1103 85),Z1800,Z2607,Z3917⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4162,(R Z191 u76 76),(R Z191 u76 76)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2019,(R (R Z2907 u116 116) u128 128)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1488 85),Z2183,(R (R Z3259 u123 123) u128 128)⟩,⟨Z970,Z1620,Z2399,Z3661⟩,⟨(R u21 Z1142 21),(R (R Z1840 u44 44) u164 164),Z2655,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1193,(R u101 Z1889 101),(R u114 Z2796 114)⟩,⟨Z402,Z1355,Z2051,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u79 Z772 79),(R u14 Z1520 14),Z2255,Z3427⟩,⟨(R (R Z1014 u28 28) u148 148),Z1730,Z2435,Z3773⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4104,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1217,(R u101 Z1938 101),Z2837⟩,⟨(R u65 Z450 65),(R Z1393 u123 123),(R u57 Z2076 57),(R u121 Z3144 121)⟩,⟨Z894,Z1560,(R u101 Z2304 101),Z3517⟩,⟨(R u85 Z1066 85),Z1773,(R Z2487 u128 128),Z3872⟩⟩,⟨⟨⟨Z157,Z4129,Z157,Z157⟩,(R u57 Z1245 57),(R u101 Z1986 101),Z2863⟩,⟨Z532,Z1447,Z2145,(R (R Z3210 u122 122) u128 128)⟩,⟨Z943,(R u79 Z1591 79),(R Z2377 u78 78),Z3613⟩,⟨(R u85 Z1107 85),Z1810,(R (R Z2618 u59 59) u179 179),(R (R Z3925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u15 15),Z4166,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1315,Z2025,(R (R Z2911 u116 116) u128 128)⟩,⟨(R u14 Z672 14),Z1500,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3317⟩,⟨Z981,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2409,Z3670⟩,⟨(R u85 Z1156 85),Z1845,Z2665,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4033,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1167 85),Z1855,Z2768⟩,⟨(R u79 Z343 79),Z1326,Z2034,(R u57 Z2927 57)⟩,⟨(R u14 Z688 14),Z1507,Z2201,Z3322⟩,⟨(R Z988 u81 81),Z1646,(R u79 Z2415 79),Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1199,(R u37 Z1906 37),Z2806⟩,⟨(R u1 Z408 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2056,(R u57 Z3106 57)⟩,⟨Z777,Z1539,Z2266,Z3471⟩,⟨Z1036,(R u114 Z1752 114),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,Z1958,Z2842⟩,⟨Z469,Z1427,(R u121 Z2100 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u114 Z922 114),(R Z1577 u15 15),(R u101 Z2316 101),Z3525⟩,⟨(R u21 Z1079 21),(R Z1787 u33 33),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3906⟩⟩,⟨⟨⟨Z173,Z4137,Z173,Z173⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R Z2882 u184 184)⟩,⟨Z554,(R u21 Z1462 21),Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z956,(R u79 Z1598 79),Z2382,Z3641⟩,⟨Z1128,(R Z1817 u97 97),(R (R Z2642 u116 116) u123 123),(R (R Z3933 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4041,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R Z1868 u116 116),(R (R Z2778 u50 50) u53 53)⟩,⟨Z353,(R Z1337 u122 122),Z2044,(R u121 Z2940 121)⟩,⟨(R u79 Z756 79),Z1513,(R Z2220 u123 123),Z3328⟩,⟨Z995,(R Z1656 u128 128),Z2420,Z3754⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4069,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1203,(R (R Z1931 u46 46) u166 166),Z2814⟩,⟨(R u65 Z434 65),Z1372,Z2060,(R u57 Z3118 57)⟩,⟨Z797,(R Z1549 u78 78),(R Z2275 u76 76),Z3493⟩,⟨(R Z1040 u116 116),(R u114 Z1757 114),Z2472,Z3824⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R u37 Z1969 37),Z2852⟩,⟨Z479,Z1435,(R Z2112 u97 97),Z3192⟩,⟨(R u114 Z927 114),Z1583,Z2356,Z3559⟩,⟨(R u21 Z1083 21),Z1797,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3914⟩⟩,⟨⟨⟨Z183,Z4151,Z183,Z183⟩,(R Z1282 u81 81),Z2011,Z2888⟩,⟨Z558,(R u85 Z1481 85),(R Z2168 u122 122),Z3251⟩,⟨Z967,Z1608,Z2388,Z3647⟩,⟨(R u21 Z1133 21),Z1825,Z2652,(R (R Z3939 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4049,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1189,(R u37 Z1875 37),Z2793⟩,⟨(R Z377 u136 136),Z1341,Z2048,(R u121 Z2944 121)⟩,⟨(R u79 Z767 79),(R u14 Z1517 14),Z2251,Z3385⟩,⟨(R (R Z1010 u28 28) u148 148),Z1723,(R u79 Z2426 79),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1214,(R u101 Z1935 101),(R Z2829 u53 53)⟩,⟨(R u65 Z443 65),(R Z1390 u123 123),(R u57 Z2067 57),(R u121 Z3137 121)⟩,⟨(R u79 Z813 79),Z1554,(R u37 Z2291 37),Z3501⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1770,(R Z2484 u128 128),Z3867⟩⟩,⟨⟨⟨Z147,Z4123,Z147,Z147⟩,Z1235,(R u37 Z1974 37),(R Z2858 u117 117)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1444 u76 76),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3206 u122 122) u128 128)⟩,⟨Z936,(R u79 Z1587 79),Z2367,Z3610⟩,⟨(R u85 Z1104 85),Z1801,Z2613,(R (R Z3922 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,Z4163,Z247,Z247⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2022,(R Z2908 u116 116)⟩,⟨(R u79 Z657 79),(R u85 Z1490 85),Z2185,(R (R Z3260 u123 123) u128 128)⟩,⟨Z971,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2404 u15 15),Z3663⟩,⟨(R u21 Z1143 21),(R (R Z1842 u44 44) u164 164),Z2656,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1194,(R u101 Z1891 101),(R u114 Z2797 114)⟩,⟨Z403,Z1358,Z2052,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128)⟩,⟨(R u79 Z773 79),Z1527,Z2257,Z3430⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z1735 u33 33) u50 50),Z2444,Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4105,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1218,(R u101 Z1939 101),Z2838⟩,⟨Z455,Z1421,(R u57 Z2080 57),(R u121 Z3150 121)⟩,⟨Z897,Z1562,(R u101 Z2307 101),Z3519⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1774,Z2488,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4130,Z160,Z160⟩,(R u57 Z1248 57),(R u101 Z1987 101),Z2869⟩,⟨(R (R Z533 u12 12) u15 15),(R u21 Z1449 21),Z2152,Z3211⟩,⟨Z944,Z1592,(R Z2378 u78 78),Z3632⟩,⟨(R u85 Z1108 85),Z1811,(R (R Z2619 u59 59) u179 179),(R (R Z3928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4167,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1316,Z2028,(R u57 Z2923 57)⟩,⟨(R u14 Z674 14),Z1501,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3318⟩,⟨Z982,Z1633,Z2411,Z3689⟩,⟨(R u85 Z1157 85),Z1846,Z2666,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4034,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1168 85),(R Z1865 u116 116),Z2769⟩,⟨Z345,Z1328,Z2035,(R u57 Z2928 57)⟩,⟨(R (R (R u14 Z695 14) u46 46) u142 142),(R u14 Z1510 14),Z2205,Z3323⟩,⟨Z989,Z1653,Z2416,Z3704⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4064,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1200,(R u37 Z1908 37),Z2811⟩,⟨(R u1 Z414 1),Z1368,Z2057,(R u57 Z3111 57)⟩,⟨(R u14 Z791 14),Z1541,(R Z2271 u76 76),Z3488⟩,⟨(R Z1037 u116 116),Z1753,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3820⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1223,(R u37 Z1959 37),Z2849⟩,⟨(R u14 Z476 14),Z1429,(R u121 Z2102 121),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z923,(R Z1579 u15 15),(R u101 Z2320 101),Z3545⟩,⟨(R u21 Z1080 21),(R Z1788 u33 33),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3907⟩⟩,⟨⟨⟨Z174,Z4139,Z174,Z174⟩,(R u121 Z1271 121),(R u101 Z1998 101),(R (R Z2883 u64 64) u184 184)⟩,⟨(R u79 Z555 79),(R u21 Z1467 21),(R Z2164 u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z957 u17 17),(R u79 Z1599 79),Z2383,Z3642⟩,⟨Z1129,Z1818,(R (R Z2644 u116 116) u123 123),(R (R Z3936 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4043,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1182,(R Z1869 u116 116),(R u114 Z2790 114)⟩,⟨Z370,(R Z1338 u122 122),Z2045,(R u121 Z2941 121)⟩,⟨(R u79 Z757 79),(R u14 Z1514 14),(R Z2221 u123 123),Z3351⟩,⟨Z996,(R Z1657 u128 128),(R u79 Z2421 79),Z3755⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4070,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1205,(R u101 Z1932 101),Z2815⟩,⟨(R u65 Z437 65),Z1375,Z2062,(R u57 Z3124 57)⟩,⟨(R (R Z802 u12 12) u15 15),(R Z1550 u78 78),Z2276,Z3495⟩,⟨(R Z1041 u116 116),(R u114 Z1758 114),Z2474,Z3825⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,(R u37 Z1970 37),(R Z2853 u117 117)⟩,⟨Z495,Z1438,Z2117,Z3193⟩,⟨(R u114 Z928 114),Z1584,Z2358,Z3606⟩,⟨(R u21 Z1085 21),Z1798,Z2594,Z3915⟩⟩,⟨⟨⟨Z186,Z4152,Z186,Z186⟩,Z1288,Z2016,Z2901⟩,⟨(R Z562 u76 76),(R u85 Z1482 85),(R Z2169 u122 122),Z3252⟩,⟨Z968,Z1609,Z2390,Z3649⟩,⟨(R u21 Z1140 21),Z1831,Z2653,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1191,(R u37 Z1879 37),Z2794⟩,⟨Z400,Z1352,Z2049,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u79 Z769 79),Z1518,Z2252,Z3424⟩,⟨(R (R Z1011 u28 28) u148 148),Z1725,(R u79 Z2427 79),Z3767⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4078,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1215,(R u101 Z1936 101),(R Z2830 u53 53)⟩,⟨(R u65 Z447 65),(R Z1391 u123 123),(R u57 Z2070 57),(R u121 Z3138 121)⟩,⟨Z823,Z1557,(R u37 Z2296 37),Z3505⟩,⟨(R u85 Z1060 85),Z1771,(R Z2485 u128 128),Z3868⟩⟩,⟨⟨⟨Z148,Z4124,Z148,Z148⟩,(R u57 Z1239 57),(R Z1983 u167 167),Z2859⟩,⟨Z512,(R Z1445 u76 76),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3207 u122 122) u128 128)⟩,⟨Z941,Z1588,Z2369,Z3611⟩,⟨(R u85 Z1105 85),Z1808,(R (R Z2615 u59 59) u179 179),(R (R Z3923 u12 12) u76 76)⟩⟩,⟨⟨⟨Z285,Z4164,Z285,Z285⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2023,(R Z2909 u128 128)⟩,⟨(R u79 Z660 79),(R u85 Z1493 85),Z2188,(R (R Z3262 u123 123) u128 128)⟩,⟨Z972,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2406 u15 15),Z3665⟩,⟨(R u21 Z1144 21),(R (R Z1843 u44 44) u164 164),Z2657,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1195,(R u101 Z1895 101),(R u114 Z2798 114)⟩,⟨Z404,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2053,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨(R u79 Z774 79),Z1530,Z2260,Z3445⟩,⟨Z1017,(R (R Z1737 u33 33) u50 50),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3810⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4107,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1219,(R u101 Z1940 101),Z2839⟩,⟨Z459,Z1422,(R Z2086 u33 33),(R Z3155 u117 117)⟩,⟨(R (R Z906 u17 17) u50 50),Z1566,(R u101 Z2310 101),Z3521⟩,⟨Z1076,Z1775,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3900⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4131,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u57 Z1251 57),(R u101 Z1988 101),Z2875⟩,⟨(R (R Z534 u12 12) u15 15),(R u21 Z1452 21),Z2154,Z3225⟩,⟨Z945,(R u79 Z1595 79),(R Z2379 u78 78),Z3633⟩,⟨(R u85 Z1109 85),(R Z1813 u97 97),Z2636,(R (R Z3929 u12 12) u76 76)⟩⟩,⟨⟨(R u79 Z334 79),Z1319,Z2029,(R u57 Z2924 57)⟩,⟨(R u14 Z677 14),(R u14 Z1503 14),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3319⟩,⟨(R Z983 u81 81),Z1637,(R u79 Z2412 79),Z3690⟩,⟨(R u85 Z1158 85),Z1849,Z2667,Z4030⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
