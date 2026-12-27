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
private def s2613628 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766697) (lf 62128917192783) (lf 16711876792)) (node (lf 2951623176328392572936) (lf 136902151184567) (lf 999917878962176150) (lf 3162407)) (node (lf 999903581619568790) (lf 140200686117047) (lf 140202699612375) (lf 100065222246416)) (node (lf 483373) (lf 127008023044231) (lf 132507057627309) (lf 126458065109076))) (node (node (lf 9463472261) (lf 3691405331) (lf 123709085556937) (lf 8389500989)) (node (lf 10403111059) (lf 12819341499) (lf 1117015867454570696) (lf 3326257)) (node (lf 29140078338053) (lf 35738289143840) (lf 1013431976446263456) (lf 2031736)) (node (lf 12685025453) (lf 114912455614601) (lf 132507192058063) (lf 131956831289446))) (node (node (lf 10134560903) (lf 103916265447573) (lf 5839151123) (lf 140204578824383)) (node (lf 1237015) (lf 68723839311925) (lf 745557) (lf 3195211)) (node (lf 56627600613383) (lf 46734143692805) (lf 495453140528414790) (lf 105565196386356)) (node (lf 4058562945784431820814) (lf 663629) (lf 62129856716849) (lf 4058562945784431820814))) (node (node (lf 110510650499207) (lf 34088551759894) (lf 118761551708308) (lf 3178761)) (node (lf 119859250946194) (lf 1135012671898730668) (lf 69825498701911) (lf 3178861)) (node (lf 1035923583082487942) (lf 43435608825863) (lf 57731273269289) (lf 117660629778496)) (node (lf 62125695672361) (lf 5302181903) (lf 1007667) (lf 62125695672361)))) (node (node (node (lf 1106053) (lf 132504104607917) (lf 62128917192777) (lf 8389615675)) (node (lf 7674638256168252850316) (lf 136901614280873) (lf 123709622509781) (lf 3309863)) (node (lf 4362346513) (lf 12819325111) (lf 14967038159) (lf 136349106503696)) (node (lf 1532077) (lf 1646665) (lf 1135039063399170220) (lf 139652204838996))) (node (node (lf 11074117765) (lf 12148170899) (lf 123709085556881) (lf 139105000063164)) (node (lf 1220629) (lf 16845889723) (lf 745555) (lf 3326271)) (node (lf 11611218085) (lf 106115691421881) (lf 1892579) (lf 100066832859176)) (node (lf 15906218149) (lf 936859236700815496) (lf 132507191861423) (lf 136355548954736))) (node (node (lf 13355835527) (lf 846777897163571348) (lf 14295916691) (lf 140203706269886)) (node (lf 1252047976952643590) (lf 4094074925) (lf 794709) (lf 3342667)) (node (lf 10847144907794660253702) (lf 117111747322053) (lf 127008828350631) (lf 131953475846196)) (node (lf 16040468655) (lf 893005) (lf 508967238012370992) (lf 16040468655))) (node (node (lf 756683911430455428) (lf 105015777091751) (lf 1761367) (lf 3211535)) (node (lf 4093911061) (lf 69823350956091) (lf 12913153249393756520526) (lf 3244399)) (node (lf 468400752277372964) (lf 56630687948871) (lf 66527500509225) (lf 136352327729216)) (node (lf 62126769446953) (lf 14027448519) (lf 67076786634802) (lf 62126769446953)))) (node (node (node (lf 1089541) (lf 132504104607889) (lf 101553901283135817486237712) (lf 17114833147)) (node (lf 5570207763) (lf 1116994424628740264) (lf 136904298930391) (lf 3244331)) (node (lf 1297089473536073744) (lf 140200551833775) (lf 6510338129) (lf 1490998)) (node (lf 3288703013) (lf 44535120437257) (lf 62129856897071) (lf 136353804124246))) (node (node (lf 13221798021) (lf 1482805) (lf 132506252353681) (lf 2089087)) (node (lf 3556941829) (lf 1548349) (lf 16846151899) (lf 3293509)) (node (lf 12148121765) (lf 7121298999747529801888) (lf 15168209060) (lf 117659019165736)) (node (lf 3288719399) (lf 745551) (lf 140203773255855) (lf 139654620758136))) (node (node (lf 1122313) (lf 1499191) (lf 981902380739747986) (lf 3195139)) (node (lf 12282159239) (lf 106115557187765) (lf 8389304397) (lf 3277139)) (node (lf 127005338443943) (lf 13490495621) (lf 127008761233574) (lf 109963377180726)) (node (lf 16040583343) (lf 15906480325) (lf 132507124990160) (lf 16040583343))) (node (node (lf 112161729912964) (lf 855785096552530070) (lf 51682885648454) (lf 3326231)) (node (lf 270233571573268492) (lf 69823216705591) (lf 140202833862875) (lf 3252619)) (node (lf 101716168335525) (lf 118211393167559) (lf 62129722466349) (lf 117661166649416)) (node (lf 91882494582086001678942224) (lf 14966972615) (lf 1859795) (lf 91882494582086001678942224)))) (node (node (node (lf 4630618117) (lf 3691421747) (lf 114912858284177) (lf 17114816699)) (node (lf 10134659219) (lf 4228358203) (lf 136903762026697) (lf 3178801)) (node (lf 123708011454609) (lf 35738356260913) (lf 123709958062288) (lf 1753174)) (node (lf 3020201997) (lf 468418346611163144) (lf 69826438291503) (lf 131956428636256))) (node (node (lf 4764803079) (lf 32988905898004) (lf 5839167571) (lf 69827176546398)) (node (lf 117110136283283) (lf 4094124085) (lf 6510305365) (lf 3227975)) (node (lf 30239724216359) (lf 869299194036617376) (lf 61029808365639) (lf 136350717116456)) (node (lf 3154436111) (lf 1794255) (lf 1144045712428351662) (lf 3154436111))) (node (node (lf 40134926016521) (lf 34638307581975) (lf 119311307530437) (lf 3260675)) (node (lf 963870385950048390) (lf 139101174472885) (lf 1826911) (lf 3195235)) (node (lf 127005875364007) (lf 954875284611965060) (lf 62129454243913) (lf 136351656640566)) (node (lf 35737416622121) (lf 6376005711) (lf 132507124760752) (lf 35737416622121))) (node (node (lf 11745222791) (lf 106115288719541) (lf 122610110882003) (lf 3195173)) (node (lf 12819062935) (lf 12953575611) (lf 15101321431) (lf 3277179)) (node (lf 828755251310133384) (lf 118210990497927) (lf 16175177933) (lf 136352864600136)) (node (lf 132503030849705) (lf 16040714383) (lf 2039929) (lf 132503030849705))))) (node (node (node (node (lf 155653) (lf 97318390276241) (lf 62127843418185) (lf 2056315)) (node (lf 2951695233922430500872) (lf 136901614297257) (lf 972895731106496662) (lf 3211559)) (node (lf 999903581619568782) (lf 12953575599) (lf 14967070935) (lf 109960827043856)) (node (lf 483375) (lf 963883583378350214) (lf 16980484301) (lf 131955623329876))) (node (node (lf 10000343173) (lf 11289668611578937106450) (lf 132505178579145) (lf 68727664902204)) (node (lf 14161207443) (lf 12685107355) (lf 1117015867454554312) (lf 3309875)) (node (lf 1315075283132653572) (lf 292768064666468384) (lf 123709555343520) (lf 2064508)) (node (lf 15906250925) (lf 119310502125705) (lf 132507192058031) (lf 136354877866086))) (node (node (lf 11208302727) (lf 101716973625493) (lf 12470404365078758055954) (lf 140204511707358)) (node (lf 47832446984211) (lf 4362575917) (lf 1024091) (lf 3244363)) (node (lf 56628540203047) (lf 46734412128261) (lf 495453140528414758) (lf 109963242962996)) (node (lf 11879702695) (lf 7315529805) (lf 508967238281003088) (lf 11879702695))) (node (node (lf 110510650499205) (lf 105015777091763) (lf 972894631594852500) (lf 3211529)) (node (lf 2214813717) (lf 1135011022429913260) (lf 69825498701903) (lf 3309933)) (node (lf 1035927981531652230) (lf 56630687899719) (lf 66528037642313) (lf 123158187999296)) (node (lf 35737416605713) (lf 7449862223) (lf 811091) (lf 35737416605713)))) (node (node (node (lf 1204357) (lf 132503030833297) (lf 53331750363153) (lf 8523833435)) (node (lf 7674638256168252850312) (lf 136902151184553) (lf 119311441764553) (lf 3326247)) (node (lf 6509830161) (lf 140200551866551) (lf 17114587351) (lf 139647641436176)) (node (lf 1532079) (lf 44535120453701) (lf 1957999) (lf 123159664394326))) (node (node (lf 13221601413) (lf 12550856883) (lf 132506252353737) (lf 16980590780)) (node (lf 3556941843) (lf 12550824091) (lf 1007707) (lf 3350935)) (node (lf 99517145063557) (lf 106115557171377) (lf 15906414757) (lf 105564391079976)) (node (lf 12684992653) (lf 972888033719779464) (lf 140203773452495) (lf 138554572243056))) (node (node (lf 11208417415) (lf 828761849185206420) (lf 14698602707) (lf 1148555359906676926)) (node (lf 12282159251) (lf 68723570810925) (lf 8389402701) (lf 3178833)) (node (lf 10847144912193109417990) (lf 13758963909) (lf 131407143297191) (lf 138550545711156)) (node (lf 12819226791) (lf 14027432133) (lf 508966138500743216) (lf 12819226791))) (node (node (lf 900799099506311300) (lf 101717107859607) (lf 52232641470487) (lf 3211543)) (node (lf 270357) (lf 35738356211759) (lf 12913288357932669026382) (lf 3285391)) (node (lf 468396903785332744) (lf 56630687883271) (lf 1941613) (lf 138551351017536)) (node (lf 62125695639569) (lf 14966989007) (lf 2056419) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 8855301943827497320616) (lf 101553901350691461298487312) (lf 16980599003)) (node (lf 1812127763) (lf 1116998273120780456) (lf 136903762043081) (lf 3260715)) (node (lf 12953329809) (lf 17114325175) (lf 6510338081) (lf 1572928)) (node (lf 4094042157) (lf 468418346611163204) (lf 69826572574799) (lf 138552827412566))) (node (node (lf 1105927) (lf 32988906012708) (lf 8855446076609906966728) (lf 69827243663455)) (node (lf 5704425477) (lf 35738222026805) (lf 14698569883) (lf 3342661)) (node (lf 12148056197) (lf 869299194305118384) (lf 129757540286628) (lf 123156577386536)) (node (lf 4228259887) (lf 181425459019852) (lf 1144046262788341966) (lf 4228259887))) (node (node (lf 40133315338247) (lf 34638307680295) (lf 1744981) (lf 3219847)) (node (lf 14429642887) (lf 139101174472891) (lf 696397) (lf 3211615)) (node (lf 100616656707719) (lf 14295867589) (lf 130857387475110) (lf 123157516910646)) (node (lf 16040452239) (lf 13758931085) (lf 132507124990128) (lf 16040452239))) (node (node (lf 1216014783430647814) (lf 828762948696850582) (lf 51682885648406) (lf 3277083)) (node (lf 10805797015) (lf 69823216672815) (lf 15101321435) (lf 3162491)) (node (lf 101716168319113) (lf 127007486189767) (lf 1639371844329504812) (lf 123158724870216)) (node (lf 91882494649641645491191824) (lf 16040714439) (lf 1859763) (lf 91882494649641645491191824)))) (node (node (node (lf 2483200005) (lf 3959857203) (lf 132506252353743) (lf 16846119099)) (node (lf 10403094675) (lf 4094124083) (lf 136904298930377) (lf 3211569)) (node (lf 1351717) (lf 35738221944865) (lf 1013431976446263456) (lf 1835104)) (node (lf 7315234853) (lf 468418346611146760) (lf 13503521126143398363182) (lf 136354475212896))) (node (node (lf 2617434119) (lf 103915996995749) (lf 6107603027) (lf 69827176546366)) (node (lf 117110136283269) (lf 68723570860085) (lf 8389402715) (lf 3293511)) (node (lf 56628003282983) (lf 869298094524989600) (lf 61029808365607) (lf 138549740404776)) (node (lf 7449468967) (lf 14631420108) (lf 1974385) (lf 7449468967))) (node (node (lf 9740061023700435124228) (lf 34088551858214) (lf 117112149942421) (lf 3293443)) (node (lf 1270064576834265106) (lf 139101174472877) (lf 53332690034775) (lf 3228003)) (node (lf 127005338427527) (lf 1630279) (lf 62129454243881) (lf 138550679928886)) (node (lf 62125695688745) (lf 7449747535) (lf 132506990543024) (lf 62125695688745))) (node (node (lf 113811198697607) (lf 101717107974313) (lf 122610110881991) (lf 3227941)) (node (lf 12819030159) (lf 140200686117051) (lf 140202833862863) (lf 3309947)) (node (lf 828759099802173576) (lf 127007083520135) (lf 16175177901) (lf 139651399532616)) (node (lf 106114751783057) (lf 1712209) (lf 2040024) (lf 106114751783057))))) (node (node (node (node (lf 155655) (lf 132503030833321) (lf 44535388905489) (lf 8523849851)) (node (lf 6493974569610265067656) (lf 106115288703145) (lf 999917878962077846) (lf 3227943)) (node (lf 999903581619536014) (lf 140200686117039) (lf 17114587355) (lf 116557896908816)) (node (lf 163831125229612) (lf 1035941177416278150) (lf 16980484269) (lf 136353669906516))) (node (node (lf 11074084997) (lf 12282405043) (lf 114912724066449) (lf 139105067180221)) (node (lf 14161240211) (lf 16845873339) (lf 1794139) (lf 3211583)) (node (lf 1315079681447600132) (lf 35738289045536) (lf 1859683) (lf 2080894)) (node (lf 12684992677) (lf 972891882211819716) (lf 140203907735759) (lf 138553901154406))) (node (node (lf 13355786375) (lf 103915996881045) (lf 14430150867) (lf 140204511707326)) (node (lf 47832446984199) (lf 68723839311917) (lf 6510256205) (lf 3260747)) (node (lf 56628540137479) (lf 1459208065542299652) (lf 468430992672604198) (lf 123157382692916)) (node (lf 12819243183) (lf 630853) (lf 508967238281003056) (lf 12819243183))) (node (node (lf 110512261111941) (lf 101717107957927) (lf 117112082825364) (lf 3326217)) (node (lf 221205) (lf 1564735) (lf 69825364451415) (lf 3342701)) (node (lf 1384489) (lf 47833655336967) (lf 66528037642281) (lf 126456722931776)) (node (lf 62126769446957) (lf 7449731087) (lf 811059) (lf 62126769446957)))) (node (node (node (lf 1204359) (lf 106114751733905) (lf 62127843385361) (lf 8523833403)) (node (lf 1204243) (lf 864792845495992488) (lf 136903762043093) (lf 3162411)) (node (lf 6510092321) (lf 17114325179) (lf 17114587343) (lf 1376296)) (node (lf 12483674284) (lf 40136939708425) (lf 69826572574823) (lf 126458199326806))) (node (node (lf 11074183301) (lf 12282388627) (lf 123709085524113) (lf 139105000063164)) (node (lf 5704425491) (lf 16845856923) (lf 6376087635) (lf 3178821)) (node (lf 12148088997) (lf 106115557171361) (lf 15839543492) (lf 109962437656616)) (node (lf 15906349229) (lf 972891882211819656) (lf 140203773452463) (lf 139654083887216))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 14430134419) (lf 3162371)) (node (lf 14429642899) (lf 8389107765) (lf 794701) (lf 3211601)) (node (lf 100617059377319) (lf 14295834821) (lf 130857387704518) (lf 139650057355316)) (node (lf 11745419407) (lf 15906513101) (lf 132507192107217) (lf 11745419407))) (node (node (lf 9887797121270329483268) (lf 100617327796375) (lf 47834326425623) (lf 3227927)) (node (lf 499745) (lf 69823350956087) (lf 12913288357382577635406) (lf 3309935)) (node (lf 468400752277372936) (lf 12027736546106405347334) (lf 68727060930637) (lf 139650862661696)) (node (lf 62126769446929) (lf 16040730831) (lf 2056403) (lf 62126769446929)))) (node (node (node (lf 2483101701) (lf 8855234388183685070992) (lf 123709085573321) (lf 16980598971)) (node (lf 3422740499) (lf 1116998273120764072) (lf 123709622493385) (lf 3309867)) (node (lf 15100813457) (lf 17114325167) (lf 53332622835744) (lf 1638472)) (node (lf 7315267629) (lf 360328107062231048) (lf 69826572574767) (lf 139652339056726))) (node (node (lf 1543577607) (lf 32988906012692) (lf 8855378520966094717072) (lf 69827243532351)) (node (lf 5704687637) (lf 4362575931) (lf 16846119067) (lf 3162439)) (node (lf 810742502202318980) (lf 869299194305118368) (lf 15839297700) (lf 126455112319016)) (node (lf 7449485359) (lf 1695949) (lf 1080995317645164718) (lf 7449485359))) (node (node (lf 40134925950983) (lf 34638307680279) (lf 5704818709) (lf 3227907)) (node (lf 14429905047) (lf 139100906021045) (lf 1024085) (lf 3293535)) (node (lf 127005875314855) (lf 13758931077) (lf 1071983720075411622) (lf 126456051843126)) (node (lf 8781505959783715618958) (lf 1695823) (lf 1085498367919390896) (lf 8781505959783715618958))) (node (node (lf 9731956871) (lf 855785096552431766) (lf 47834259308566) (lf 3211553)) (node (lf 12819112087) (lf 11732417495893935570990) (lf 123710025162959) (lf 3187075)) (node (lf 828759099802173604) (lf 113812943986823) (lf 1639378441399271468) (lf 126457259802696)) (node (lf 106114751783081) (lf 13893165199) (lf 1728691) (lf 106114751783081)))) (node (node (node (lf 4630683653) (lf 3557187603) (lf 123709085573265) (lf 1144052860663316666)) (node (lf 12013707411) (lf 4228341811) (lf 1008925627905638600) (lf 3244337)) (node (lf 29140078370853) (lf 292768064666468384) (lf 123709958062240) (lf 1884262)) (node (lf 7315365933) (lf 114912455614661) (lf 13503584176538181550126) (lf 138553498501216))) (node (node (lf 4764917767) (lf 103915996995733) (lf 5704933395) (lf 69827176415294)) (node (lf 98966046916740) (lf 35738221977645) (lf 794715) (lf 3342663)) (node (lf 30239321546759) (lf 1613893) (lf 56631493189671) (lf 139649252048936)) (node (lf 4228243471) (lf 1679437) (lf 62129856946257) (lf 4228243471))) (node (node (lf 9740205138888510980100) (lf 34088551858198) (lf 119311307415701) (lf 3326211)) (node (lf 14698111123) (lf 139100905971885) (lf 69825498701915) (lf 3309923)) (node (lf 127005875298439) (lf 47834058006599) (lf 66527500755017) (lf 139650191573046)) (node (lf 62126769446959) (lf 6375989319) (lf 1007715) (lf 62126769446959))) (node (node (lf 13892968591) (lf 136901614297269) (lf 118211661586583) (lf 3309861)) (node (lf 14966841495) (lf 106115691372719) (lf 15101321423) (lf 1179664)) (node (lf 828759099802157192) (lf 127008023109831) (lf 139104396091597) (lf 117661971955796)) (node (lf 132504104607919) (lf 53331750412361) (lf 2039992) (lf 132504104607919))))) (node (node (node (node (lf 141838207991812) (lf 106114751766673) (lf 62128917192781) (lf 8389615707)) (node (lf 7674638247921714299016) (lf 136902151184565) (lf 999917328870719638) (lf 3260711)) (node (lf 1318945) (lf 17114341567) (lf 140202699579599) (lf 117657408552976)) (node (lf 1433773) (lf 1035945575865442438) (lf 15906480301) (lf 138552693194836))) (node (node (lf 13221568645) (lf 12550840499) (lf 132506252353741) (lf 16980590828)) (node (lf 7748434236364146507923) (lf 12819325083) (lf 778331) (lf 3309887)) (node (lf 99517413531813) (lf 35738154827808) (lf 23757373539) (lf 98967321215016)) (node (lf 11611185293) (lf 7969930299079227113608) (lf 140203907735727) (lf 139653412798566))) (node (node (lf 11208351879) (lf 846777897163571364) (lf 14698586323) (lf 140204511576254)) (node (lf 1252030384766599174) (lf 8389140541) (lf 8389402709) (lf 3293515)) (node (lf 10846928735012546469894) (lf 1459212463857246212) (lf 495453140528185382) (lf 126455917625396)) (node (lf 11879702671) (lf 7315497029) (lf 508967238280806448) (lf 11879702671))) (node (node (lf 110512261177481) (lf 101717107957911) (lf 118761551593620) (lf 3178765)) (node (lf 499739) (lf 35738356244535) (lf 69825364418639) (lf 3211631)) (node (lf 26940786663461) (lf 56629748359175) (lf 62129453998121) (lf 131954281152576)) (node (lf 35737416572945) (lf 4058707078566841466894) (lf 679987) (lf 35737416572945)))) (node (node (node (lf 9798992004) (lf 132504104607913) (lf 62128917192721) (lf 13946306041455445753914)) (node (lf 1543675923) (lf 1116998273120780468) (lf 123709622509769) (lf 3195179)) (node (lf 53330676293649) (lf 12819292335) (lf 1843297) (lf 1474612)) (node (lf 1417261) (lf 44535120453641) (lf 62129856897103) (lf 131955757547606))) (node (node (lf 13221666949) (lf 837769598330101906) (lf 132505178546321) (lf 16980476092)) (node (lf 46732801122323) (lf 9224227824150620029082) (lf 14967070931) (lf 3227973)) (node (lf 11342749829) (lf 106115557105825) (lf 15839543460) (lf 116559507521576)) (node (lf 1433647) (lf 972891882211803272) (lf 131407143362735) (lf 138555109113976))) (node (node (lf 13356032135) (lf 846777897163456660) (lf 14698569875) (lf 3187075)) (node (lf 118209782145171) (lf 8389107757) (lf 1024097) (lf 3227987)) (node (lf 96218610196615) (lf 117111478853765) (lf 130857387704486) (lf 105565330604086)) (node (lf 16040452263) (lf 14027432077) (lf 132507057660081) (lf 16040452263))) (node (node (lf 95117487743109) (lf 855785096552530086) (lf 52232641372183) (lf 3277079)) (node (lf 499733) (lf 69823350956079) (lf 123710025195735) (lf 3342703)) (node (lf 468400752277356552) (lf 12027736550504854511622) (lf 68727060930605) (lf 116561655005256)) (node (lf 91880723694654925561987088) (lf 14027448463) (lf 2056371) (lf 91880723694654925561987088)))) (node (node (node (lf 4630585349) (lf 1466419) (lf 132505178595529) (lf 17114816731)) (node (lf 3025491222364862709779) (lf 1531963) (lf 136904298930389) (lf 3326251)) (node (lf 15101075617) (lf 1581121) (lf 123710025179345) (lf 1736788)) (node (lf 4094009381) (lf 468414498119122952) (lf 69826438291535) (lf 126458870415456))) (node (node (lf 2617319431) (lf 29140413874196) (lf 1728595) (lf 69826438225983)) (node (lf 46732801122309) (lf 68723839311931) (lf 1126021967331868826) (lf 3211591)) (node (lf 1368103) (lf 869299194305052832) (lf 1892455) (lf 131952670539816)) (node (lf 4228243495) (lf 1794253) (lf 1144046262788145326) (lf 4228243495))) (node (node (lf 40134925950981) (lf 30239992635415) (lf 46734747664404) (lf 3252619)) (node (lf 118209782145159) (lf 106115557138605) (lf 1024077) (lf 3318163)) (node (lf 127004935774343) (lf 14295801989) (lf 66528037642343) (lf 131953610063926)) (node (lf 1450033) (lf 5436465223) (lf 1085498367919390896) (lf 1450033))) (node (node (lf 11745239183) (lf 855784546461073558) (lf 51682885550102) (lf 3178789)) (node (lf 14966595735) (lf 106115691405495) (lf 140202833862871) (lf 3219847)) (node (lf 792726454291169416) (lf 127008023060679) (lf 16980517101) (lf 131954818023496)) (node (lf 97318524493969) (lf 16040845519) (lf 137454121795762) (lf 97318524493969)))) (node (node (node (lf 4630814725) (lf 3959873587) (lf 132505178595473) (lf 2072701)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 1117012018962530504) (lf 3309873)) (node (lf 29139809902597) (lf 35738289143856) (lf 123709957996704) (lf 1966192)) (node (lf 11879686309) (lf 119310502125765) (lf 140203907735783) (lf 139653010145376))) (node (node (lf 4765048839) (lf 103916265447589) (lf 6107619411) (lf 69826371108926)) (node (lf 116558232961156) (lf 4362575925) (lf 8389353557) (lf 3162443)) (node (lf 56628540153895) (lf 46734412161093) (lf 61029808136231) (lf 100067638165556)) (node (lf 7449600047) (lf 5436448837) (lf 62129856946225) (lf 7449600047))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 118761551708356) (lf 3350935)) (node (lf 14698373275) (lf 864795044787683500) (lf 53332690001999) (lf 3342691)) (node (lf 819750800968704134) (lf 56630151028807) (lf 66527500754985) (lf 116561118134336)) (node (lf 35737416605737) (lf 7449731143) (lf 1007699) (lf 35737416605737))) (node (node (lf 927837190414786694) (lf 106115288719529) (lf 999917878962176198) (lf 3326245)) (node (lf 855771900466610318) (lf 12953575607) (lf 17114603743) (lf 92368640737296)) (node (lf 385069) (lf 127007486173319) (lf 139104396091565) (lf 123159530176596)) (node (lf 132503030849681) (lf 62127843434569) (lf 16711876792) (lf 132503030849681))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11c23d9c36308e1 0x1d5a3dac36909be 0x9c23dbc7550aae 0x181431e47b9844a) (w 0x1ef621c84728f77 0xbee17d83050319 0x11fa3dfc5df0c79 0x179412f47c18a0e)) (q (w 0xd8c23b47c38a8a 0xbcc09c825a8f8b 0x19dc3488123030a 0x193432a864f0cae) (w 0x74c03f47c7800e 0x1f2e2f9854e8f93 0x9323e6c58d0c75 0x1f3e2fa845b025a))) (q (q (w 0x189a3e8c5ed0c85 0x1f5630987d38aee 0x11ca3ebc5e104b9 0x17b423047d98bce) (w 0x86412e47db8c4e 0x1f7e30886268fbb 0x1f8627a83710909 0x1f8e05d834f08c5)) (q (w 0x1f96116822b01c1 0x1c8a343c6eb0d0d 0x1d2a3f3c7250fbe 0x1daa3f4c7490aee) (w 0x6323f5c79d022e 0x1c5a17cc2f90606 0xc0e39087150932 0x1c543f6c49b0e35)))) (q (q (q (w 0x184431547ef8e42 0x1e6c08b87688fe3 0x1fce21c84708f37 0x1cec3fac5770fbd) (w 0x1b023fbc7370e7a 0xecc33487f98dee 0x1fc2039c00100e6 0x1c8c392866985b2)) (q (w 0x18aa3fec7130ff7 0x6323ffc61105ba 0x155c2e44801862a 0x201618982749007) (w 0x1c44386827f0e25 0x20261bb8482900f 0x1c34389828b0e41 0x203627c84809017))) (q (q (w 0x11c4407c5df0c71 0x1c3414287129023 0x20561a4845e9027 0x18f240bc6110c51) (w 0x19ac063481985da 0x2076093818c9037 0x63240fc66b0191 0x6e412d48218402)) (q (w 0x86411b41b9837a 0x208e2b5862c837b 0x1b1a412c5770c5d 0x6141d986950dae) (w 0xb6c2d3818c904f 0x8a4124482985a6 0x2e4007482b8172 0xf841f28810905b))))) (q (q (q (q (w 0xf9616c862a87c3 0x1a5e0c2865f0d2d 0x632408c3070209 0x1bc4336482f8c2a) (w 0x19c632f86708cdb 0x3a418c57d0c5d 0x53413a4833845a 0xc2e185818c906b)) (q (w 0x115a41bc2890bf9 0x182c31e48398872 0x20f62bb85d09077 0x12da41fc5f504e5) (w 0x15dc2e948418c26 0x21162f384569087 0x9ca34ac6950309 0x211e0aa837b1066))) (q (q (w 0x204608b84ff1021 0x118a424c0bb1059 0x41c193484b869a 0x213e1e6852c909b) (w 0x2146387827d0e21 0x8ca429c2ed04b5 0xd3429848558432 0x216630d85f690af)) (q (w 0x17ea42dc0a90471 0x1384238485d8932 0x2186204851490bf 0x218e1d987f90dcd) (w 0xcf41c948658b36 0x214c2f0881890cf 0xafc193486989c2 0x21b6082810710d7)))) (q (q (q (w 0x21b2437c5d903ae 0x1c34437871f03d2 0x1c44135828304d2 0x21b609b886910a2) (w 0x1c3c437c21904b5 0x1c440af828910e3 0x192417282690396 0x21b609b886d0e4a)) (q (w 0x1452439c6110c85 0x97c0608105020e 0x1c9438f84e10812 0x70c10c86490bb2) (w 0x57c38787110396 0x1c4c0b282870502 0x4dc2fc886d1016 0x21d602c86fc90db))) (q (q (w 0x1a4443bc6f10ca9 0x6a42c44879800e 0x63243dc52d0a62 0x1b0a43ec2d505ba) (w 0x21de1d9800710ee 0x206a43fc56b0c45 0x194e00386510ca6 0x3a40dc2e504b5)) (q (w 0x21b42fe48818196 0xe0c1fa83e907e2 0x1c542fd848d0e32 0x21b62a5804f10ba) (w 0x14ba441c5830a59 0x197c32e48858b06 0x29e11480a68cbb 0xc2432fc1a50319)))))) (q (q (q (q (q (w 0x8943dc824b0492 0x222611585f6910f 0x9c2445c2c7063d 0x1ab41a2488d85fe) (w 0xecc35f888f8c9e 0x224e115818c9123 0x17da44ac2ed10dd 0x7a444548978c26)) (q (w 0x178412d488b8e3e 0x226e26487169133 0x7a4193486d90da 0x227e2638722913b) (w 0x174c1f485810775 0x68c2e848a18bb2 0x11ec2fd48a38bb2 0x12342fd48a58c92))) (q (q (w 0x22a61608320914f 0xc9a455c4d908ed 0x632456c1e90582 0x10241cc48af8c32) (w 0x86412f48b18ace 0x22d62b786229167 0x145245bc5bf0c45 0x195400348b9881e)) (q (w 0x70c19946558cae 0x70c19b46578396 0x112c42c48bb8396 0x22f634b86ee90b3) (w 0x1afc32786e10ae5 0x224c13848bf8766 0x89412348c182b2 0x2316114800e9187)))) (q (q (q (w 0x612463c1510319 0xf441ac487990f2 0x232e2f082349193 0xb04466c2190469) (w 0x23462048392919f 0x96a348c6910309 0x1b0c1d948d38bca 0x2356168818c8d87)) (q (w 0x63446bc5870a5d 0x185c30c81710776 0x72c134864302be 0x17ec2fe88a508f6) (w 0x694124447b809e 0x1024207870291b3 0x236e13e88c28e07 0x14ba46ec5850c59))) (q (q (w 0x178431e48df8b0a 0x193c326800691c3 0x1c447864c8c9f 0x223e15883308c9b) (w 0xbd2471c0c108ed 0x10e423a48e58d4a 0x23a6308864491cf 0xb7a475c4990705)) (q (w 0xba445e48ed835a 0x18e431e81bf0b36 0x23c6054846091df 0x3a479c449001d) (w 0xd5c29848f58266 0x23e62f3847491ef 0x192a47dc031001d 0xb0443f48fd8626))))) (q (q (q (q (w 0x23fe166823490ff 0x217a471c35b11c5 0x85c13849018bce 0x24161a683ae9207) (w 0x412483c34d08bd 0x8b42fb49098182 0xc34325490b8892 0x17ec45388ea921b)) (q (w 0xb3405a823491d7 0x24462228480921f 0xaae15682ab0bed 0xab62b782cb0c45) (w 0x1b4a489c0c108e9 0x13b43fcc3b30ff2 0x243630c890c89db 0xc9a03fc1cd00fd))) (q (q (w 0xaac070491583da 0x235616b88d4922f 0x92a48cc1a505c1 0x62c170491b8266) (w 0x1fb41c142e1830e 0x229432483f10bf6 0x1fb6027815f0396 0x192417288710e21)) (q (w 0x1c6c24d838307e2 0x21c602781370bf6 0x21c248ec49b0bf5 0x152c43687ed106e) (w 0x1fb41be847a8fdb 0x14b223dc54b0a92 0xeec1c1839f0b0e 0x185c45783f10bf6)))) (q (q (q (w 0x9a445286450c92 0x1524027847b02b2 0x17f223dc5fd0a96 0x46c11c454984fa) (w 0x1c92438c5310fdb 0x13e428d447b88f6 0x247e1f4851a914b 0x172a490c56b0b89)) (q (w 0x941d74923881a 0x249e2228462924b 0x1502494c49b0c01 0x17fa495c4750bc6) (w 0x1dc045492d8922 0x24c62c68638925f 0x1542499c4970bfd 0x13bc23f49358a52))) (q (q (w 0x113424149378896 0x3a49dc0cf1273 0x13fc323493d819e 0x1340278272927f) (w 0x250e1f985b69283 0x25162cb8599104d 0x153a4a3c5e30a89 0x72c0b049498a52)) (q (w 0x252e2fa883f04e2 0x15024a6c13f0a8d 0x1084291494f8bba 0x254e302863892a3) (w 0xcd419d820905f1 0x162c1ad855492ab 0x924150891892af 0x10341cd49198496))))))) (q (q (q (q (q (q (w 0x81c17c495980b2 0x7524adc3350676 0x8240c641d580ee 0xcd419d82f705fa) (w 0x257e4a3847492bb 0x15124b0c42b0bb1 0xbdc0c6496386b6 0x259e180826e92cb)) (q (w 0x93a488c4891221 0x1dd24b4c023004a 0x18a24b5c5690abe 0x1142a8496d8aee) (w 0x25c62c6895292df 0x92a4b9c5f3048d 0x197400349758be6 0x25de02c839a8cbb))) (q (q (w 0x23524bcc1fd11a9 0x25ee19d833905fa 0x151a4bec36308e9 0xc44185497f86c6) (w 0x26060e7826e8617 0x260e30883110c8a 0x8943dc81cb04e5 0x261e30a818d130b)) (q (w 0x2626206858d0b91 0x262e31385770ecd 0x92a4c6c37b0759 0xb9413a48d991b2) (w 0x16342e2498f826e 0x264e15285f69323 0x84a4cac1c304e9 0x26144434997833e)))) (q (q (q (w 0x1bf40f5871e910f 0x266e18087b89333 0x2676112898310f9 0x1e0a4cfc8af0c89) (w 0xeb24d0c70503d6 0xbe419c49a38856 0x2405f49a5822e 0x103437e49a7801a)) (q (w 0x15e41a5852c9353 0x26b60e488ae9357 0x26be16d82d30319 0xb8e0c3818b05c5) (w 0xce24d8c5290a99 0x18ea4cac2fd132a 0xdec4d149b38c0a 0x191c2d388ae9347))) (q (q (w 0x15dc3ed49b58c92 0x15a42b287768fb7 0x243440089b4936f 0x25e44ae49b98b3e) (w 0x82419d497b92f6 0x17ac29949bb85ae 0xc3432349bd8c4e 0x1f224dfc8af031a)) (q (w 0x11c03f47c987f2 0x1f8624787e080ff 0x256a4cdc2791335 0x139c1f0495b8226) (w 0x26262ac898887c3 0x1a32dc65b000d 0x196400346518ca2 0x19663468184800f))))) (q (q (q (q (w 0x612346c68f0309 0x1a8c11141858d26 0x1a3e35f83b28447 0xeca349c6c10765) (w 0x1b1c1d946a38d8a 0xece36483b28d7f 0x110a360c6cf0885 0x1b6c29344438da2)) (q (w 0x1b1e36f85268d8b 0x149a364c6d90a4d 0x1be430745278dba 0x1b4637d860e8d9f) (w 0x1a02307c6f30c1d 0x1bd435a46818dea 0x196637a86588d6b 0x183a347c6f50d1d))) (q (q (w 0x1bdc33c460f8dea 0x194637b86508cf3 0x1a4a346c6f70d19 0x1bdc36446938dee) (w 0x19ee378867a8d93 0x1aba342c6f10d09 0x1bc435c46af8de2 0x1b0637886c08d73)) (q (w 0x1a362c6f10d89 0x1bac0c240078dd6 0x1a8e37586a2830b 0x1aea358c6d70d61) (w 0x1b5c36a46bb8dae 0x196e36b865a8dab 0x1aa235fc6d70d7d 0x1aac33f46a98d56)))) (q (q (q (w 0x1a2e355868a8cff 0x1a82332c6ab0cc9 0x230413a46a18d56 0x1b5e2b389588d57) (w 0x119c224834f001d 0x86c43c46d988c2 0x8d408f86db843a 0x10ac48246dd8472)) (q (w 0x1bae0aa85508dbf 0x176c30a820505bd 0x1bc62bb862f0c4e 0x1bce2bc84270ba1) (w 0x9c237ac1ad0c55 0xcf423146f78616 0x167c2e946f9886e 0x11041b286548df7))) (q (q (w 0x92a460c47308ee 0x106c28c412b8256 0x248e2b18922920b 0x191c32481a11359) (w 0x142c1838339066a 0x7ec103896492b3 0xce24b2c33b066a 0x26bc0fd89ad85fa)) (q (w 0xcf423249c192ca 0x271615883269387 0xe6a4e3c02d048d 0x211411a49c98812) (w 0x18ac0d1882e908b 0x50443c482f8c5e 0x184432349cb8276 0x273e2c585c4939b)))))) (q (q (q (q (q (w 0x274610381fb0319 0xeca4e9c4dd1075 0x15d2203c401080e 0x9724eac6bf0dc6) (w 0x35444649d78442 0x27661128279111b 0x276e17f83070eb9 0x9724eec2791185)) (q (w 0x185431549df8bce 0x278e18389cc93c3 0xf4c03849e58a16 0x279e09f854487a7) (w 0x97a4f4c375074d 0x15ac2e149eb827a 0x1aa430682f493db 0x27be2c685408d53))) (q (q (w 0x11824f8c27904e1 0x87c2f449f38916 0x24f606b893c93eb 0x27de0d981b50c75) (w 0x27e60d981b50c7d 0x93c12682250525 0x6c444c89f693f7 0x196434c48998366)) (q (w 0x1b2e34786ca8d33 0xddc23f44118822 0x89413c824893fb 0x1114245848093ff) (w 0x75618781d49403 0x21f2501c3131399 0x17942a24a05839e 0x6cc0d88260940f)))) (q (q (q (w 0x282e0d9825a9413 0x1502506c03d0a89 0xb644ff4a0f87c6 0x283601d8a0c93ff) (w 0x230a508c59f0bb1 0x27ca509c27905b2 0x15fc17c49f3888a 0x285e2f7862a942b)) (q (w 0x183431e4a19849a 0x153250ec2e91437 0x11142324a1f86ee 0x288e1ed86389443) (w 0xc82512c4e30a2a 0x8944f84a2785d2 0x1114245880893e3 0x28a60ae82769013))) (q (q (w 0x9da515c2e50c79 0x13642424a2d81aa 0x28c60608a2f86b6 0x18ea374c6e90b35) (w 0x15fc40b4a338c1a 0x1bbc2cd4a3585ba 0xcdc50a85da946f 0x289e15b8a269473)) (q (w 0x28ee0ec81df0d29 0x153a51ec2ef0649 0x120251fc5a302b2 0xc2c3234a41927a) (w 0x291650e88269487 0x267a523c2fb1369 0x267e10481fd05f6 0x972524c3070c91))))) (q (q (q (q (w 0x44c51c4a4b85e2 0x27f2108c211085e 0x18e24fec48b088a 0xd6c2424a398b16) (w 0x18a2527c0c1149b 0x7444df4a518c2a 0x28d651a89cd10e6 0x190c529c5eb0a99)) (q (w 0x295e18a89b494ab 0x1afa4b1c963090d 0x1b0a52cc4e309ba 0x118252dc4e309ba) (w 0x18fa52ec445091a 0x7f40c64a5f8b16 0xd6c2434a618412 0x121c2f8855094c7))) (q (q (w 0x299e1b883ba94cb 0xc9a534c4450fc5 0x73c0af4a6b858a 0x1452536c5510a9a) (w 0x9c1d24a6f89b2 0x2e423143ad875a 0x271e4e3824888c7 0x21cc538c1d10b69)) (q (w 0x35c2424a73939a 0x1134007437986f2 0x29de2be87de94eb 0x96a507c35f141d) (w 0x97a53cc2eb0286 0xf5c2a04a7b828a 0x5341374a7d87b6 0x2a06280847e94ff)))) (q (q (q (w 0x18c42a6847b0a9d 0x2a0e160862288f7 0x1452542c3f30709 0x3140a44a878816) (w 0x22c01080709513 0x30413a40218112 0x2a2e20a852080e3 0xddc49d4a8d89fa)) (q (w 0x26bc53089ac951f 0x267a4aec95d05a6 0x10c4b7499f8b3e 0x73c2a5816092df) (w 0xfc41c24a91809e 0x163431f4a938902 0x1cb42ae8734952b 0x2a664ba8530952f))) (q (q (w 0xf7c2ca860d104d 0x2a6e238863f0c7a 0x1eca54ec44708c9 0x9d409b8a9f928e) (w 0x2a863e282e50182 0x2a8e2bd81310a5d 0x1192552c5630e6d 0x17d43168aa78a56)) (q (w 0x153a554c2490bde 0x14ba436c54d10da 0x14a42964aab8a52 0x26060e88980955b) (w 0x2abe06580d1001d 0x120a558c0bb1235 0xd342334ab3888a 0x2ade0ae8934956b)))))))) (q (q (q (q (q (q (q (w 0x9d255cc04b02c1 0x14a44364abb826e 0xf861f083e6957b 0x117a1f3c59306ba) (w 0x12544834abf888a 0x2ad624a8ab49583 0x2702561c42b0bb5 0x14a42fb49c18232)) (q (w 0x117c0178460958b 0x22de45b863a958f 0x412564c5a70c91 0x2b363248acb83a6) (w 0x2b3e215848f0a31 0x1532218c4310a3d 0x167c321437386e6 0x247e27a891e95a3))) (q (q (w 0x1694569c4fb0c91 0x2b5e15f823495ab 0x2b6e10c8ad9816a 0x192256ec1a90269) (w 0xddc1d54adf89fe 0x1694286864895c3 0x184416d862895c7 0xfc42414ae58b0a)) (q (w 0x160c3174ae78902 0x2036248880c95d3 0x1502575c2ed0641 0x181440c4aed8b16) (w 0x2bc617687cc95df 0x1202579c1150a41 0x121a57ac47f009a 0x12442fd4af781a6)))) (q (q (q (w 0x2bee2bb852e95f3 0x14ba57ec5870269 0x3405e4aff847e 0x29c43234b018012) (w 0x4fc43446438c86 0x29c62708aee90d3 0x8d4581c0a908cd 0x2c1e10c8ad6960b)) (q (w 0x2056222848b1029 0x12d630a84b501c1 0xdec29481570aa1 0x2c2e2f68af49613) (w 0x26ca47fc21911fd 0x13fc28f4b0d8b1a 0x2c4610785da961f 0xc9a589c1c90ba1))) (q (q (w 0x15dc5284b158212 0x2c5e294853094a3 0xc7a420c4ef1081 0x17b43134b1985da) (w 0xf3458ec45f1637 0x8644874b1f8796 0x22d616288b49643 0x864591c2ed04b9)) (q (w 0x2bce27f8af2964b 0x2c9e0f6840d0b91 0x2bd2594c1ad0b11 0x7a42e44b2b8896) (w 0x2cbe26c863e965b 0xc82598c2870bf9 0x2a44664b338562 0x2cde2d485d2966b))))) (q (q (q (q (w 0xc8259cc10d10d5 0xd3455f4b3b821a 0x2cf62258480957f 0x9ca59fc42b075d) (w 0x8941254b4182aa 0x69e0d381349687 0x2d1613d812d1685 0x97a5a3c063074d)) (q (w 0xe0453a4b498fb2 0x21e253ac4850902 0x29e412f82e7011e 0x7242db4b4b84b6) (w 0x4b41138246969b 0x20860fa8820969f 0xebc1f98045070d 0x129c1d94387874a))) (q (q (w 0xbcc4134b518792 0x125c2fd4b5385e2 0x2d5e018813496ab 0x14bc5acc52d034a) (w 0x15dc41286270bd6 0x15140dd814696b7 0x14a43754b5d8a82 0x100c1e2839296bf)) (q (w 0x256608b895896c3 0xeea420c44b1081 0x1e825b1c4150842 0x23a25b2c55d0ac6) (w 0xa840c64b678616 0x2da63158627035a 0x188c00d865d16a1 0x8d25a8c233046a)))) (q (q (q (w 0x112c54046db8db6 0x87400f86529503 0x115411a82390432 0x2db61bb893496d7) (w 0x19ec06289eb0245 0x2dbe34a86910cb6 0x2dc60e983f90b69 0x31412f803f08e9)) (q (w 0x2dd61eb836c96e7 0x29a2095c0bb0255 0x4b45094a698916 0x25260ac894896ef) (w 0x237a407c80f08e5 0x167c4744b798262 0x15ac158862c96f7 0x103c08785cb064e))) (q (q (w 0x14a450f4b7d83da 0x162c26c864896ff 0x2e0e2f684869703 0x13644984b858c96) (w 0x18142708638970f 0xa141688b4e9713 0x2e361f983829717 0xd342324b8f8a9e)) (q (w 0x2e4e5c786ea9723 0x18025cac34d070d 0xa0c2fe46018506 0x7de0fb892e972f) (w 0x217a497c3eb0a45 0x289651283d70bbe 0x17cc23b8957101d 0x138413a826f0182)))))) (q (q (q (q (q (w 0x115c19e8aac92af 0x2e6e01883589733 0x2e762be84270bb5 0x2e7e222848908c1) (w 0x1b7a55fc48b157d 0x125436c46df892a 0x25ee13c897a8db3 0xf9e1ff84e707cd)) (q (w 0xeca49cc0991271 0x2a9a5d0c4b9098a 0x18ac3178a190bda 0x25ae4b58a969433) (w 0x17a243ac8750e29 0x2a9e32e8a978d8e 0xd941b180c304aa 0x2e8e23884730f76))) (q (q (w 0x127a5d2c3d10c5d 0x2e9e28e851f0856 0x6cc469c8d30a85 0xd8c2a04ba9836a) (w 0x2eb621b89c29757 0x17da5d7c4710726 0xb743174bb18c22 0x1b4c2754bb38afe)) (q (w 0x88412f4bb58d26 0x6ec2ce4bb78186 0x1fcc1ec83989773 0x6440924bbb86ba) (w 0x24be497851c977b 0x9d25dfc4f7090d 0x17225e0c2ff04fe 0x117a5e1c1b10376)))) (q (q (q (w 0xc1c49f4bc58912 0x17240ca89d4978f 0x12b42214bc98b86 0x96c01d80c88887) (w 0x33453a44ad84ba 0x24da5e5c00b09f2 0xd3c5a34bcd86ee 0x182c2728638968f)) (q (w 0x1f5e3eb863a979f 0x209a35ec6bd06d9 0xeea5e8c4e509ce 0x189a5e9c429083a) (w 0x17c42324bd58b0a 0x2f661e0851497af 0x2f6e390848d0e31 0x209a5eec3670a89))) (q (q (w 0x1c5a208c41103c6 0x153a5efc5f917b6 0x1bf25f0c52902aa 0x193c3304be380ce) (w 0x48c32d867c8c9f 0x1a44342814697cb 0x2fa620485c897cf 0x231612389691189)) (q (w 0x25a612f85e50a85 0x14341dd4beb827e 0x2b9657282fa97db 0x2fbe0a182f310dd) (w 0x2fc622680cf0901 0x23a25f9c5770bb5 0x26a438a48299052 0x231c2a949a98e3e))))) (q (q (q (q (w 0x29425980e097eb 0x29d41c2848497ef 0x8d400d8be494eb 0xf642e14bf98466) (w 0x11c25fdc5930c72 0xb7a5fec4e706ba 0x230a5ffc1870316 0xe042a84c0184f6)) (q (w 0x137c26d86c29807 0x301e0da859a980b 0x9d437b814d1125 0x3026185864a9127) (w 0x4aa605c33f10ed 0x1141c1412b84f6 0x303e32c86ac981b 0xdb2608c9410aa9))) (q (q (w 0x1b0a609c6c30d72 0xe0457b4c158d8a 0x14ee29d825a95ef 0x5b260bc13f04b5) (w 0x86460b4c19827e 0x29365268546982f 0x22ca60dc56f104d 0x17945d548b3827e)) (q (w 0x9bc55c8270983b 0x307e20785c89573 0x1af2610c1170209 0x238c13b46bd8cba) (w 0x14b2611c55511c7 0x17a2612c52f16ae 0x18d42f44c278d8a 0x30ae06184729853)))) (q (q (q (w 0xe0a616c8e104b5 0x2f12617c4910936 0x11145634bc5888a 0x20fe41f84809863) (w 0xc7a619c46f04c1 0x6fc4134c358582 0x30e63df87b2986f 0x30ee160811f0465)) (q (w 0x30f609f8a0710a5 0x207a1d4c3510751 0x47c0b7481f8ca2 0x2a7e1b18a9e987f) (w 0x257a327c64f00b9 0x2a7a4afc36b018a 0xb9456f4c41827e 0x4fc503825a9887))) (q (q (w 0x311626c8c2c940f 0x1c2623c0af0ca5 0x30cc616407185ca 0x30ce09f82ed187a) (w 0x188a624c591104d 0x196c3444c4b8c0a 0x313e09f897e989b 0x31463d985e31755)) (q (w 0xe12629c3070c89 0x7a418f4c558092 0x3166244848498af 0x8d262dc02d0269) (w 0x86c1194c5d8562 0x138c2cb863898bf 0x318e32c86e098c3 0x104a632c53f02d5))))))) (q (q (q (q (q (q (w 0xba451946cb8d96 0x31a624788a498cf 0x5b2635c2210bd1 0xaec3114c6d836e) (w 0x16543484c6f8c12 0x31ce13d87b898e3 0xc7a63ac193104d 0x6542e14c7783ca)) (q (w 0x20e263dc5c918f3 0xbfc19c4c7d867a 0x1a343414c7f84fe 0x15b41e085c29903) (w 0xf641ee83929907 0x321e06a8910990b 0x1a52640cc810291 0x1f32644c2ef05d2))) (q (q (w 0x11c24a7c58d129e 0x1952645c5e30c6e 0x5a40b680c5002a 0xf7c1d94c8d976e) (w 0x324609b8546991f 0x24c4649c5dd0a85 0xb9c4134c958b1a 0x32660628654992f)) (q (w 0x8ca64dc14512bd 0x327618f886f02ce 0x327e25680070cdd 0x6f2650c19d0b95) (w 0x2dc32a4ca38246 0xe401f816c994b 0xf642e44ca786da 0xb0c6444ca987c6)))) (q (q (q (w 0x13fc5014cab864e 0xc94074831e995b 0x32be062865c81d3 0x582658c36b08e9) (w 0x32ce0828047039a 0x254a65ac4ab0bd1 0x139c2388cb787be 0x32ee1898b7a9973)) (q (w 0x32242738c071465 0x1d3c656876c997b 0xa74111476d8ec6 0x5bc0d8814a997f) (w 0xb405f4cc182d6 0x1db2661c9ff1426 0xfc0b54cc589ce 0x4940c08222998f))) (q (q (w 0x18b430186389993 0x333630486229997 0x4940b6817f0295 0x3302092ccc1177a) (w 0x14fc31d4ccf8d16 0xbb431d4cd18c1a 0x335636885e899a7 0x2ef60b58bbd02d9)) (q (w 0x335e00b838d0c99 0xc9266cc1ed0b95 0x32ae50e8a3b1956 0x1d2c3a28cad0e99) (w 0xf7c413473f8e7e 0x12ac6474cdb92a6 0x3224647c63d0c7e 0x22ec13b4cdd8cb6))))) (q (q (q (q (w 0x336a66fc337105e 0x336e4a987bb037e 0x30c670ccad0e21 0x16b418a88e899c7) (w 0xecc1b4871d19cb 0x1fc443e8ce30cba 0x339e21c8471007a 0x17a2674c42b0749)) (q (w 0x12ac5e7836d0a72 0x42402e4ceb8762 0x22441b48cab024a 0x1ad433f866519d6) (w 0x1ab435986b10d02 0xf143268345012a 0x1b1a332c471007a 0x4dc2f48bbd0cfe))) (q (q (w 0x162c3298555012a 0x492340c4ab179e 0x1a3c36186770d0a 0xd8c38e85290d02) (w 0xf14332835d071a 0x1996238803d06b6 0x19342558bbb0d85 0x30c40c865519ae)) (q (w 0x11c401e83c50cca 0x2fca255c7bd0872 0x7a437e871f085a 0x1c540b781d703ce) (w 0x12ac1a08017003e 0x52a255c71b0e46 0x66c34581690a7e 0xb141ef86230766)))) (q (q (q (w 0x2bbc302817f03be 0x12ac25f8cdb12a6 0x11c401e83c5143a 0x5ba255c7bd0872) (w 0x339c38f801f03d2 0x18442608cd70fa6 0xf41e2872319c6 0x1c3c3de843908e2)) (q (w 0x12ae25587250e36 0x12aa332c4f10775 0x12ae21c845709aa 0x162c2aa81171175) (w 0x63449886390e3a 0x18bc41285850e3e 0xf942f586030c2a 0x10e4238835b05b2))) (q (q (w 0xd8c5d181248d03 0x19fc3028891071a 0x304a45dc3b30d16 0xd0400b801f18ca) (w 0x12fc4a983df1176 0xf41e286810e46 0x1c3c3de843908e2 0x2bbe26a87229177)) (q (w 0x1c4c45d87250cd2 0x115c387871b0956 0x297c2a944ab8872 0x297e12b85e89177) (w 0x1d2c3a687f50e91 0x14f466786c68e97 0xadc6664ba382d6 0xd041ae88769777)))))) (q (q (q (q (q (w 0x32ae16c833a98cb 0x209a666c65d19b9 0x31a667c3690276 0x2e8444886710006) (w 0x1c3a338c4b9078a 0x132425547fb8ff6 0x32544c78a948957 0x2e860ae8550931f)) (q (w 0x28ae3018a2b04e1 0x335e17b82fd0319 0x134c43b4cdd84e2 0x194a671c0b30982) (w 0x11c401e808f0166 0x12ac675c7bd0872 0x4c00d816e99db 0x18fc1ef8ce299df))) (q (q (w 0x11c401e808f05da 0x1c4c67687bd0872 0x339c3924ced8956 0xda43634ce78e36) (w 0x95436885e919c6 0x3ac21c831d05ce 0x197426a84c101de 0xf404780b30cb6)) (q (w 0x134c2608ce6863b 0x135439187bd0166 0x1c6a363c4ab19da 0xf7c2e146818d02) (w 0x1a0439146d187ae 0x1a0611886c709aa 0x11c4673c03d0ca5 0x33c63de8ced8872)))) (q (q (q (w 0x8e24ffc9ff0e21 0x2382679c11d057a 0x8dc11c816f0632 0x2b6218cc017003e) (w 0x33cc18c8ccd043a 0x11c401e8457078a 0x333638787bd0872 0x3334623c0b7188d)) (q (w 0x1ef421c8471007a 0xaf458c4ccd8e1e 0x195432d86911476 0x2dc18c845699eb) (w 0x30c44a813919ea 0x1c3c3898a1d199a 0x10e4238803d0d02 0x64c11c43198f7a))) (q (q (w 0x6540b74ccd823a 0x16345e7889099eb 0x20ea67bc36306d2 0x19343e38c6505e2) (w 0x86406181bd023a 0xf143de8471007a 0x330241dc43908ae 0x1a043874cf99262)) (q (w 0x337e50b8cde8d03 0x8d415882ff022e 0x33e267dc0c1043a 0x2094346871f0d06) (w 0x86c15881930362 0x8e40b7816b0bc2 0x33c408f8017046e 0x11c401e871119f6))))) (q (q (q (q (w 0x33e621c84570f7a 0x20ee0de811f1075 0x330267cc0b519f2 0x194a67dc38d06c6) (w 0x286a67ec03d016e 0x4743e34cff85e2 0x33e418c4d018432 0x161429943198d02)) (q (w 0xc6618c871a99f3 0x1c8c25f82bb19b5 0xf14238821d046a 0x333a66dc43908ae) (w 0x1a443428cc10982 0x86c666c1b1199a 0x5c11b816b02de 0x1ef4238803d023e))) (q (q (w 0x333e21c8457078a 0x87411b811d19b5 0xf46238ccf19e2 0x333e3de843908e2) (w 0x1a0466780b51075 0x27fc38743198632 0x32fc1ef86be8d03 0x20ee2f088e10c72)) (q (w 0x18f218cc4c90631 0x26c2667c60d0532 0x33ec3264cdb8b3e 0x340e08f865299e3) (w 0x47c32684c118c9 0x1a0c6784d05878a 0xf422b83c50ca2 0x33c63de843908e2)))) (q (q (q (w 0x5c0b58ccd02dd 0x341411b821b19e2 0x11c401e8457078a 0x3052666c7bd0872) (w 0x3352678c35d06c6 0x33561ae8cf10d7e 0x183c678c5270bd1 0x224435686b106d2)) (q (w 0x130415c8cd5068a 0xc10e823509aa 0x11c422b83c5199a 0x183e18c84ab0872) (w 0x33360f081db0d21 0x1b0a66ac3c90ae9 0x14d2682c4d1097e 0xaec62f4d078aee))) (q (q (w 0xc64363874a98bf 0x11c40478cfc8d8f 0x33f604786528e97 0x183a684c471007a) (w 0x149c65a460f99d6 0x86422b83c518ca 0x193265ac3630872 0x1fc2326c457078a)) (q (w 0x342e3918ceb935e 0x343605b811f0379 0x196c21c8cb50c99 0x30c06280b51a1a) (w 0x34463fd87129a1f 0x1b1a3a2cbc70e89 0x3442363c31703d2 0x1ef421c8471063a))))))))) (q (q (q (q (q (q (q (q (w 0x11c468784ab0d8e 0xc6430787bd0872 0x10e42388d0f1a22 0x135430783190f7a) (w 0xc2c4e643198992 0x1f4c31387570b0a 0x86c51d431d8c22 0x183e02381608957)) (q (w 0x209415887ed1379 0xd9463246c78aee 0xfec4bb433f867e 0x319601c8cc68fdb) (w 0x11d401d803502d5 0x12ac18f4c6598ca 0x1afc64482bf15b2 0x1c8c363871e8957))) (q (q (w 0x10e405a8457067a 0x144425584ea998f 0x275434985cb0da6 0x115c2538cf3078a) (w 0x1c92255c1e91952 0xa40d34ce199c2 0x10e405a84aa8053 0x27320d3ccc70632)) (q (w 0x273439244ab8602 0x1c8c26c876d13b6 0x344e501874e9a1f 0x69c18c84c91a1d) (w 0x345602a83989a1f 0x5c00c80730105 0x224437e89990b2a 0xfec1c4842d1792)))) (q (q (q (w 0x45c28e851f093e 0x136423484530e36 0x139c27284e10b76 0xb2411c40838e26) (w 0xf140414d17823a 0x69c21c85f908ae 0x2d46638d0f0632 0x25e06180968107)) (q (w 0x17a41f185470a4d 0x1b3c65a83b30272 0x193432e8d0116de 0x39c04b80070cb6) (w 0x129c5b98d0d0572 0x115c1e28219046a 0x1e0de811d0872 0x151a0d3c0c308e9))) (q (q (w 0x1b3e09f8c170c6e 0x1a54bc635152d 0x1e0418319016a 0x20e294859f0a9d) (w 0xe5a65ac3010c8d 0x1a663c36500aa 0xe34092400789aa 0x197404a847512fa)) (q (w 0x334423a438d868a 0x1b4c33580c709d6 0x1afc3448cc10d26 0x2f240f94cd182d6) (w 0x11d419080810a7e 0x19c4288851300e6 0x6040c1829b19a2 0x32fc0b5816f1982))))) (q (q (q (q (w 0xd0400b80190446 0x1ab41c68003003e 0xecc33e86890d3e 0xf1425386bf0d1e) (w 0x330200cc43908ae 0x19bc00f80170d0e 0x150404a80c70ca6 0x641ee83e308ea)) (q (w 0x6621c84570bca 0x3452039c67d1991 0x1afc1a283dd07b2 0x463280730d62) (w 0x129c1e28019000a 0x1c18c843908ae 0x1ce1e28bb48033 0x1c8c596831d0e49))) (q (q (w 0x136403983d907c6 0x2ffc30a865e80e7 0x1fa43178627137a 0x15dc11f89bc8103) (w 0x244a0c1c71f104a 0x26f408d898719f6 0xcf42bb8bb30fa6 0x1c4419e81830e3e)) (q (w 0x224418b833d0102 0x2061e286bf0d12 0x28ec29f8c891465 0x5bc0b5847503be) (w 0x7c00b80c71982 0x2020c1c6890006 0x1a4c3358183000e 0xc6427384390d7e)))) (q (q (q (w 0x16346784081878a 0x66c0b741f38c66 0x2cb42e2839113aa 0x88e35f81e903e6) (w 0x224411180810e45 0x1afc349866b0306 0x129c00c807309ce 0x10e422b83c50632)) (q (w 0xd14358867c80e7 0xd401d8399177a 0x41ee83d908ea 0x2ef401d84748103) (w 0x224433e836500aa 0x20600080810d7e 0x20920c1ccc30e25 0x60c3ab874f05b2))) (q (q (w 0x1b407841838e1e 0x18ec17a81810532 0x44409d80930bba 0x4945de84750a82) (w 0x2f241c8838b081a 0x2244046818303e6 0x1a2433e84530cba 0x199c33a86bf0d4e)) (q (w 0x1a4c36984eb0d1e 0x129c1e280810766 0xf92036c43908ae 0x1c4c38785e90c06) (w 0x5c06384751746 0x19ac0368003003e 0x129c1e280810d26 0x1cc391843908ae)))))) (q (q (q (q (q (w 0x115c25383c50102 0x10e418c80070032 0x1c8c3fd8cc48033 0x204039801909ce) (w 0x10e422b84a7078a 0x6626480070632 0x3bc036c0eb064d 0x24e4ff871280e7)) (q (w 0x14b2039c1e900e5 0x15dc3e980c78bd6 0x338a092c71f0223 0x79c37e4183815a) (w 0x41c08a82b1064e 0x17e438f8ba7104a 0x136438d846908a6 0x24c387407380e6))) (q (q (w 0xc6439180a900e6 0x662648019000e 0x2c64039c0ed0649 0x88e2c5894c8127) (w 0xc7643e85ad10e5 0x184431587d30f42 0x14a42bb852c8717 0xe361c587a70f5a)) (q (w 0x25341c681e91951 0x2ed426c83dd07c6 0x1446213851e871b 0x28ea32fc0c313ad) (w 0x5bc0ef81e9197a 0x1bb432e801f002e 0x139c04086bf0766 0xe341768c330cbe)))) (q (q (q (w 0xc743b2438d867a 0x253439286690fe2 0x13645da83dd07c6 0x884614865e863b) (w 0x19be1f2898a8ccf 0x5ac1b6825708e9 0x197400f8341002e 0x10e429386670bd2)) (q (w 0x5c0b5425789ce 0x19c65db865d003e 0x5c0b781e10cdd 0x183432e8bd1003e) (w 0x149c12b86670c06 0x1adc3388139027e 0x20435f86930766 0xe3418e84e70872))) (q (q (w 0x115c1e284a70e1e 0xe6a040c7230872 0xe45de42578026 0x11d21c6c13d063b) (w 0x1944062813d063a 0x161409a413d8cf2 0x199e003870e863b 0x1922338c1e90b95)) (q (w 0x15142c585e51036 0x2ed233ac13f129a 0x19f625383dd09a6 0x13ac36980b30279) (w 0x19f423a808f094e 0x1c92059c0810872 0xf8c4a68b2d0716 0x136433e80b307b2))))) (q (q (q (q (w 0x199c18c80070032 0x3bc07583208167 0x204275c2ed0717 0x199c05987228ccf) (w 0x2ce18c80070032 0x329c10f867b1999 0x199e35b8b73071a 0x184438986690e89)) (q (w 0x187c00380b30e4a 0x23c0628ce28cfb 0x139c003808108ea 0x187c00c83190cfa) (w 0x18344fa46878872 0x1adc35d86950d92 0x33bc1b68a0903c2 0x199c35e469f8002))) (q (q (w 0x60a333c69f027a 0x94c3eb469f998e 0x1bb4301859b0bd2 0x1adc35d866f0d92) (w 0x33bc1b6816b1412 0x19be00080130036 0x19ec50481910d21 0x31941c68ca7043e)) (q (w 0x4f435e86b716e6 0x139c34f86670cde 0x1a1c23784390cfa 0x187c00c80810166) (w 0x2040568319000e 0xc6430f8019000e 0x20422a80070e1e 0xc6430f80070032)))) (q (q (q (w 0x4fc4af8182815b 0x20433e84e7015a 0x187c00c80070632 0x1d044f1874c800f) (w 0x1e26480068033 0x2bba040c2790e21 0x18244fa4007800e 0x2ce08b871a815b)) (q (w 0x9d209ec1d70661 0xbac34a431981a2 0x18260c18456871b 0x31fa333c0070e19) (w 0xb44410466f841e 0x2cc1838339066a 0xb4640987130e4a 0x1c3a33ec21916e5))) (q (q (w 0x2d43a64687816a 0x1ade18988928d3f 0x2082364c30b1369 0x2082369ccab1716) (w 0xbde19d833505ee 0xb4c4d788211359 0xc5456446ed85ee 0x1eb62c288168e8b)) (q (w 0x63411580f3055d 0x28345ae47e99126 0x224e0968a989037 0x199a489c5e10465) (w 0x64418f495f84f6 0x5224c3c23317f2 0xaf434a498b8a7a 0x2d1433349ad8566))))))) (q (q (q (q (q (q (w 0x275e08d8534936b 0x21cc4e685ad16d1 0x160c1dd49f58c22 0x28261b2847493ff) (w 0x192251dc3151599 0x162c3244a99862a 0x28ee51d89be959b 0x30025aec0c51411)) (q (w 0x27b43134b73825a 0xf8c51a871f13db 0x13642698bb507b2 0x13245778611094e) (w 0x2ef60968b169747 0x1c3a53fc30b14fd 0x5545b84ba39746 0x7e4102818c9803))) (q (q (w 0x1c6a63fc1771853 0x33843914ca78992 0x32f65af871c9957 0x143c3f581170ed9) (w 0x1d6c4f1874e997f 0x2044600864893c7 0x30063b583131782 0x278c60084ab0ed9)) (q (w 0x1db62878cbf174e 0x13544f1ccab194d 0x1c8c2558712974f 0x2d7c3b24c018e22) (w 0x1ca4255872a997f 0x262c2f44cc18e76 0xb2404b8be49317 0x8d422b801f01ce)))) (q (q (q (w 0x19f410c80b5037a 0x1c21c8ba3174e 0xc3c184818c812f 0x25e04b872481cf) (w 0xccc0fa82010fd1 0x7c32647e98602 0x2e9e2828bec9747 0x18ba5f2c10f1171)) (q (w 0xb443874bed834a 0xb4626480070cce 0x1c42661c87d0c55 0x257c3884cc5968a) (w 0xc9c0f686fc9993 0x28ec1588107022a 0x1c7c27f87ff0fe2 0xfec1cd4a3b946a))) (q (q (w 0x135451d872299a3 0x1ef427f80c10e1e 0x132404b871b05a2 0xd7419f860885a3) (w 0x1932304c4c10872 0x115c10e801f067e 0x12fc21c82350472 0x115c5d182369477)) (q (w 0x11a427f876c9747 0x17e422984d50182 0x329c33380970f7a 0x1a1c3048ba28edb) (w 0x19f43de80c308e2 0x25c21c876d0432 0x28ea3b6c2d10462 0x278c01e82c1188e))))) (q (q (q (q (w 0x10e404b87bd08e2 0x1e9204bc2d10eda 0x2b6c3b647a596be 0x174a04bc09705a2) (w 0x1d6a168c59f040a 0x26544d7476d8f4a 0x25c39242f785ee 0x1e961128b40812f)) (q (w 0x265617581dd0649 0x278e5a085f30dd5 0x52251dc1ed10d5 0x2edc32f8b41836e) (w 0x1c4c3408722988f 0x33160548cc48d03 0x17cc1374ce18cce 0x1c3c003881299c7))) (q (q (w 0x2cc369872299e3 0x33ee33384c909aa 0x1c4a687c1530631 0x262a67dc70f19f6) (w 0x97412f863505e6 0x33c66788cfa9317 0xa742f485390a4d 0x63214ec6050c72)) (q (w 0x39c41a4527855e 0x1bb267dc2dd10fa 0x231c2a74d15822e 0x346e10082f89a33) (w 0xb6c16988211349 0x1aec304836c9a3b 0x6ec01f81490d12 0x11d43eb82610a7e)))) (q (q (q (w 0x4c1cb46098872 0x302a68fc34108ae 0x100c12b4c0b8682 0xd0c1b6859b08ae) (w 0x1a4c32886bb0dde 0x52434186890d16 0x182c1ef853f0376 0x2064061863f185a)) (q (w 0x11c401e800705da 0x95e04b87bd0872 0x18221a1c9b50e21 0xbb432f84e7000e) (w 0x139c0c14609812e 0x33c43048097018a 0x27bc38e41838686 0x341c29285290e3e))) (q (q (w 0x115c19e812d0a62 0x11bc26a87230306 0x33c421c83430c12 0x2dca0c1c0970cce) (w 0x2fc04c834399f6 0x224205fc4530022 0x32f2377c4e709ca 0x11d41ad86ef12fa)) (q (w 0x1bbe38880bf0872 0x257c37780c10685 0x135404b87110e46 0x10e40548457078a) (w 0x15143198a5e8687 0x1494294871d0a82 0x1824237812d0a62 0x2a422b833d0686)))))) (q (q (q (q (q (w 0x199c67884390306 0x165431d4183812e 0x11d401a83968687 0x17743e6460986ca) (w 0x257c3d246339756 0xd8c377c7110e3a 0x10e423880c10cce 0x115a3d2c1830f7a)) (q (w 0x20ea448c43919c2 0x304c29c85e9012a 0x254c26883df097e 0x10e4238803d0c0a) (w 0x199a29cc0970f7a 0x20ee448833d1126 0x20ec38880bf0e45 0x1e9429c8ced0cce))) (q (q (w 0x2fe66481830f7a 0x33dc38f812d1a0d 0x2fc00187230dde 0x10e423880c10cce) (w 0x1e9429c833d0f7a 0x224404b83c50306 0x2fe678818304ae 0x60e21c868708ad)) (q (w 0x95e5af894317c1 0x60a05fc0bf0e1d 0x14e605f81838462 0xc7a377c19b0465) (w 0x1c4a3d2c63b180e 0x147a41dc7231a2a 0x171420948918836 0xd408486370732)))) (q (q (q (w 0x66423a80f1063e 0xcfc06d819b0322 0x87410d81231816 0x10e415f8ad90472) (w 0x115427080bf000e 0x1a8c33986930d9a 0x13941e283b30cfe 0x36e1a0809709ce)) (q (w 0x48a078c9f7063d 0x188c11c819b003e 0x16542e241998582 0x8e400f83448683) (w 0x115405f80db057e 0x139c1e2868f0d5a 0x20ea06dc09709ca 0x1c06d871b100e))) (q (q (w 0x135429c809709c2 0x250c1878aca81b7 0x1c421a2c6eb0a9e 0x341206dc66701b6) (w 0x115c05780b70caa 0xa740cc82f48a73 0x1a4c35f867b0d4a 0x134422a84bf1a0a)) (q (w 0xf7c29c81bf0c0a 0x10e4238803d12a6 0x25c00387bb0f7a 0x115a0ccc0db017e) (w 0x2fc21c87bd0e96 0xafc5b5429d81b6 0x1ef421c8471007a 0x19ce05f80db0a73))))) (q (q (q (q (w 0x32fc13f80b305ed 0x30428783630eda 0xbde21c847106b6 0x10e4238835b197d) (w 0x1eac3f5866e8cff 0x1c4c13f8d150a1e 0xecc0db86a88cdf 0x2a541b48c951262)) (q (w 0xa741e280970cfe 0x19fe06d843908e2 0x1834351c68d11c9 0x18e431f89f9032a) (w 0xf5c1ef86d10b92 0x19fc13f898f1826 0x19cc17b84c10cde 0x1ef40608471007a))) (q (q (w 0x66406d80970872 0x1c8a17bc29d078a 0x211c4f14125824a 0x1e6410783328cdf) (w 0x1e5c41a898f135e 0x1d8c13f89e305fe 0x14e426480c10f3a 0x10e4238835b053a)) (q (w 0x66417b80bf0f7a 0x199c388809701b6 0x9743458a9681b7 0x10e423783631316) (w 0xf041c941998432 0x197460583b3053b 0x66423a8d1f0186 0x36c21c867d000e)))) (q (q (q (w 0x25c27384e5017e 0x17a429e836c8333 0x97434486350d76 0x139c237898b04be) (w 0xf1400f887685ef 0x323a29cc457046e 0x197432a869105e6 0x8dc667801f032e)) (q (w 0x65e22a83c516d6 0x11d406186870a71 0x1394273819905ee 0x8641188097000e) (w 0x2fc06d84390cfa 0x30c0cb8182800f 0x86400387f30f7a 0x2fc04b84390cfa))) (q (q (w 0x2e3c2a8400781b6 0x2fe4a1854e812f 0x36e124887d1231 0x153a0c1c12911bd) (w 0x13f444841978b46 0xbde00387208333 0x2d3c4b988df0319 0x5e40be81c310fa)) (q (w 0x14c4464852e82f3 0x5e6096817888ab 0x232229cc1910b89 0x14f6298852f005e) (w 0x207231ac83705ed 0x199e124824f044e 0x1c8a339c56d1835 0x18d4387467f858e)))))))) (q (q (q (q (q (q (q (w 0x1a260eb89888c6b 0x18ea345c3070c8d 0xf6c2e246a58376 0xd6443d46a98b96) (w 0x1d2e52b89be8da3 0x1db62bc834b0a69 0xbe23f5c52915f5 0xbbc07847f38b0a)) (q (w 0xb044658a8281e3 0x20ee0ee8340903b 0x154a423c9cf0a9d 0x16ac1c148938b16) (w 0x4145b8864a9193 0x16341b1892a9197 0x24664a0800e91cb 0x257e26884bf104d))) (q (q (w 0x25fa4c5cc630ae5 0xfcc606497f8b16 0x278e1878276936b 0x176a4f7c15504ae) (w 0x12742fd49f98846 0xdac1b4887694af 0x224e1ad889286d7 0xe3252fc3830aa9)) (q (w 0x17ac57d438d85ce 0x7d44174a978fa6 0x8ac0cb818c83eb 0x2b2e07382770be6) (w 0x106c5a7c4270775 0x1f4c378861316d7 0x2e3e13f8d148de3 0x9fc37686110fd1)))) (q (q (q (w 0x301e56d87108fd3 0x18d617b8635172e 0x172a605cb970e21 0xb7c315431b8636) (w 0x250c1dd818b0c26 0x24d42a7809706fe 0x14c42c2858302e2 0x11a422b833d155a)) (q (w 0x25e29485fd0872 0x2e5c3a9891d0ea1 0x1d4627f89f482e3 0x306e392871d0e36) (w 0x594631c80b0bf9 0x346c19a4c8f8bf2 0x28e651c886c997b 0x45c68e8cbd0675))) (q (q (w 0x32fe08f8d00997b 0x11c2658c0c51961 0x71441746cf8d9e 0x12e419f84709993) (w 0x10e427080c308ae 0x193219fc4e10f7a 0x30c0628237023e 0x17f440582190872)) (q (w 0x1fbc27087bd0bf2 0x8c434385f90bf6 0x19362d783ba8973 0xfa428f47bd831a) (w 0x245368c2f07e2 0x14b42988585026a 0x17ec0598457067a 0x2d419f871b0a52))))) (q (q (q (q (w 0x323c21c871d0972 0x2e8a19fc2510462 0x32c405a8bb70432 0x1b3a25cc13f0872) (w 0x202c19f84b906c6 0x1c4c2fc84390bfa 0x12e614085fc867f 0x2e8e23980c1131d)) (q (w 0x1c4c19f84b90e21 0x314e3088c52867f 0x32c62fd84c90fdd 0x6bc2da4ce18bf2) (w 0xac41fb8b6f12da 0x273414c811d023e 0x2edc11b82350c8a 0x8643088307182e))) (q (q (w 0x342a676c71d027e 0x1c446298ced0b5a 0x2d42fe861f0502 0xcfc647870d0e4a) (w 0x19141fb89cc867f 0xcfc3894c538c22 0x33b6598870e867f 0x88c322433f867e)) (q (w 0x1c4a111c3630c22 0x2e34536433f867e 0xce416989d0971b 0x259617f811312ca) (w 0x1b72678c1cf04e9 0x1eb44df4cf79a2e 0x1eb64e6831510fa 0xbea4dfc1cf0b69)))) (q (q (q (w 0x19c0fb4cfb8afe 0x159c5ad871e9a03 0x17ec2fc87ef1016 0x13242fe828b1662) (w 0xcca19fc713067e 0x1762314c629142a 0xb6c5d247ef8b42 0x14bc0188b5706b2)) (q (w 0x202e29485770a5a 0x14c217bc33f05ed 0x174a18ec52d063a 0x267c2cf8b7b19f6) (w 0xd440998530933f 0x12e0258550942b 0x4cc67dcba506b1 0xcfe19f87209a0b))) (q (q (w 0x174c30985a10775 0x2d5c16d820912da 0x15dc297852d0696 0x1c342b2871f0a52) (w 0x34564d7833696af 0x8d20fac1f5066d 0x2cc0fa82b10d0e 0x201c10c82f90992)) (q (w 0x2d5c294818302ca 0xcfc38e87150462 0x32f438d4d1b85ee 0x1c545ab8d1b0992) (w 0xbdc19f82310e3a 0xeec20b85da96af 0x14b43098a610696 0x26bc2d188429a37)))))) (q (q (q (q (q (w 0x34765288a609087 0x21c268fc9b70e59 0x346a438c839067a 0x15dc4b68a510bd6) (w 0x348653088429a37 0x2b944d785ad11d1 0x34962d6854e9a47 0x14bc2968d050e85)) (q (w 0x114c29485771a36 0x159438f4d2796ae 0x15943934d298e1a 0x349c6944d2b8e92) (w 0x34aa693c33f05ee 0x349c16982d91a42 0x34865ab833f05ee 0x5d2693c12d0fd5))) (q (q (w 0x4b40c18821118e 0x1c3c40985291716 0x1c746908b5702ca 0x14b416c8d0496af) (w 0x14a42bb880b0a5e 0x14b2405c96b0e6e 0x2bec2bb812f19f6 0x1c7438f84530a52)) (q (w 0xe242b485631016 0x83c4214b8b88a6 0x202c5c5871d0e3e 0x2d5c1c485690ac6) (w 0xbde19f82f708a6 0x202e39a85650f41 0x210e1a8812f162d 0x1c7a5abc13f1929)))) (q (q (q (w 0x1c2ab87151a36 0x23325c5c2f7067e 0x2b0c6534cfb816a 0x1c3438f88210aee) (w 0x157c5c582d30e2a 0xbdc19f80070aae 0xcfc2ae80069043 0x154217bc2f71042)) (q (w 0x1441d340bf817e 0x20862158bf2867f 0x2b0e2e985a3135d 0xb4217bc2f70e25) (w 0x231c69242d18afe 0xd2c4414b8b831a 0x1fba5f9c3bb1107 0x15fc0c647ef882e))) (q (q (w 0x17ac30a8a3f0c5e 0xc340c64d058c56 0xdce2d083729a37 0x34860e781c30ba5) (w 0x2aee0b480e71575 0x67e612819f0a5d 0x2512692c1371125 0x34ae31e863905d2)) (q (w 0x632186c30d1001 0x20062f58615147e 0x14b42978ba51735 0x34b62bb896d0bd6) (w 0x28e2697c5250a89 0x23a251cc5eb0c06 0x13f428c4d318b6a 0x39c3554d33882a))))) (q (q (q (q (w 0x27164e2862a9a6b 0x305a69bc5050775 0xf442f4d3985da 0x189c2f58c249a77) (w 0x34fe2ad89909a7b 0x1b726a0c21d0469 0x32fc11946dd85de 0x2af42c58b2c9a87)) (q (w 0x52a6a2c4090ace 0x32b41464c4d989a 0x35262298a569a8f 0x17f46a3838908d2) (w 0x351e39282f7062e 0xb7a698cc531a61 0x35365ea8d4b8542 0x278a332cc530cc9))) (q (q (w 0xd6418e49e382b2 0xe0a6a8c0091a9f 0x16dc2a7854d02ba 0x11440058d4e9aa7) (w 0xb7c4448d530772 0x18ac2c2858317fe 0x237a6a9c5290c4e 0x25225f6c58517da)) (q (w 0x34f40c685830c9a 0x354c309861517da 0x114c29485fd051a 0x18c41c4831708d2) (w 0x189a6a9c2f71a8e 0x6942994d559242 0x18540c685850c5e 0x18ba6aacd550bd6)))) (q (q (q (w 0xcf46aa8bff1242 0x7a438e858d08ae 0xbdc18b871f0ace 0x1a1c6a38d530872) (w 0x15445849218e1a 0x2ffe2b38be89163 0x100c1c94d4783d2 0x35560ee89ac9aa7)) (q (w 0x32c26abc36519f9 0x2522490cb5b1242 0x163c6244d598b5a 0x356e08e82329893) (w 0x29605284b308a1 0xabe1158889055e 0x1f403c81d314bd 0x1f601583d280f3))) (q (q (w 0x4aa0e9c48f1799 0x1224618412b844a 0x12ce2ab899087a7 0x1b4a4c8c55f1831) (w 0x9fc37646d3850a 0x1e60e680788ddb 0x28aa52fc1431751 0x146234a2b8bde)) (q (w 0x2f363088cc29753 0x14a4392847b0b5a 0xc4c55c4c319242 0x1c94112827d1306) (w 0x1eb24c1cc311242 0xc545e64c4789b2 0x1eb627f87ac979b 0x1d54623cc470f65))))))) (q (q (q (q (q (q (w 0x2f341114cc38872 0x1c6a111c71d0ac2 0x88c6614bcd8f5a 0x311c39a42238e4a) (w 0x260c3928ce10446 0x88e49084391862 0x260e2bb8aff12d9 0x2aaa618c34b0775)) (q (w 0x17f42bb8d2d047e 0x1c42623c38908a6 0x15c43b4cc38a92 0x1cc18f48778806) (w 0xd8c2b08d2e80e7 0x8fc38e852f027e 0x311c2fe85771a5a 0x311e661838908a6))) (q (q (w 0xbb438f81e900e5 0x1ce62382f71986 0x311e2b385610f41 0x88c65880730e19) (w 0x13243a940739242 0x5c2111c5fd0506 0x5c603982230a1e 0x17ec24d8adb0e85)) (q (w 0x20dc0b88ca705ee 0x1fd438f417180e6 0x143c60d85590447 0x11a4229872514ae) (w 0x5c417b86350712 0x15dc5cc492180e6 0xc5c21c871d012e 0x34b204bc63105ee)))) (q (q (q (w 0x1c3c38f821918ba 0x25c2ac838908a6 0xe244908c0b0c6a 0x20dc17b807302e2) (w 0xe1c2e8409780e6 0xe1e140892882e3 0x9da1a2c1550689 0x31c31646358bde)) (q (w 0x163435e40c7867a 0x6742e249218b26 0x25e04b87209253 0x2e942e885a310f9) (w 0x14b40998359084e 0x295e2bb85291556 0x159c1c98877072d 0x167645e859c90ef))) (q (q (w 0x11ea45ec10d15d5 0x5a2575c5290b56 0xd6c19f4b9983d2 0x1ce03987209817) (w 0x24ac2a3803b0ca5 0x10be2178d009837 0x2a1a04bc687012d 0x20dc04b4a87821e)) (q (w 0x199a039c72100e6 0x31c41c409790fa 0x1ccc2af8796818f 0x157c39b46678992) (w 0x157c3d34c5d8aae 0x2a9468f47a78e7a 0x349431f4aa5936e 0x32c6270885f185a))))) (q (q (q (q (w 0x14b419e869f1071 0x23ba34fc5770a52 0x138442f8ccb07be 0x18b430182f70872) (w 0x14a41b98bf291df 0xdce1b983ba97e7 0xf2c1ac4cc38c26 0xafc438439d873a)) (q (w 0x13cc28e4871816a 0x34061768cb099c3 0x15dc0cf86fb0d3d 0x20044b6419f8a52) (w 0x28fc5bc869f90fa 0x34840cb46fb8a52 0x14a4412887d1003 0x15a43b94d1f8aee))) (q (q (w 0x13243fa879e9a43 0x1e9e3fa87a68f3f 0x184c3998bf31a41 0x63c0d2896d11de) (w 0x15dc55585370b76 0x23be039879f000e 0x20e426484eb0ea5 0x1bec3cf852d067a)) (q (w 0x15dc29488ef184a 0x1cc003866705ee 0xd2c66186268ccf 0x14a40cf852d14ae) (w 0x1cc00384530f4e 0x2aaa0cfc6670aee 0x40a1a5c52916b2 0xfdc17281070546)))) (q (q (q (w 0xfe418f8327031a 0x75c0d081c90b72 0x25ac21588210ba2 0xac431885770696) (w 0x10ac58988208547 0xa8c68f887d12d6 0x15dc333819f104a 0x67e039800705ee)) (q (w 0xa8e294887105ed 0x1cc003819f1a51 0x2dec168830a833f 0x174606f84b685a3) (w 0x162c13b82e50c7d 0x3042a885530be6 0x138442f847306b6 0x217c67384728ccf))) (q (q (w 0x341a37dc4e11a02 0xac419e82390236 0x15dc21c80c708ae 0x632063c70f016a) (w 0x2a5a3cfc87d13c2 0x31e0cf80c7025a 0x95a3d3c5eb0c55 0x155c38f487183a2)) (q (w 0x155c3a348ef8e3a 0x21c413b47478e92 0x8dc15882170fe2 0xcf458b811b0472) (w 0x5545f080c71072 0x2d7c1ad88e70182 0x27ba4f0c687033e 0x210c1bd86311066)))))) (q (q (q (q (q (w 0x1d242b187430e7e 0xd6c47380c113c2 0x1cc003861f16be 0x329c28780c7033e) (w 0x31c38f473f84a2 0x1d0c2ab871c8e87 0x1cc003873f0e87 0xa8e151870e8e7f)) (q (w 0x1eda3a4c6b10719 0x1c151874715b6 0x1cc17b873f018e 0x31c63e8bbc818f) (w 0x13ac17b42a3833e 0x67c06382a3198a 0x143c5e68724833f 0x1d0c0638ca7033e))) (q (q (w 0x1dd2039c073000e 0xc92063c7770aae 0x12a4238419f9912 0xa8e35d86bf16ea) (w 0x119a0a5c0370295 0x125418e802d805a 0xbde294834d10ae 0xc762bb834b1049)) (q (w 0x2d6c38d8d450e3d 0x1c5c42e8b550e2a 0xd2e03987210e1a 0x62254c30118a5) (w 0x24ca00cc4d909c2 0x1e0c3ab87670502 0x12ac39244eb8f32 0x1bf239fc4d909c2)))) (q (q (q (w 0x1d1e4b287438216 0x1c4a3abcd230fe1 0xd2e1a587110972 0xb61ab802d11ed) (w 0x7ee19b81fb105d 0x28aa1a5c34b0e41 0x1bd43ef476789c2 0x197420346f58c22)) (q (w 0x1af442f843f0f6f 0x1af627085150802 0x20be11a82e51205 0x289428a48338642) (w 0x239e10b82769087 0x138423b8921101d 0x189c0d68d349207 0x1d9e39287670c56))) (q (q (w 0x32ec38f81e910d5 0x1c4c3b389218e1a 0x30da3b3c713021a 0x203c21f87bf07be) (w 0x28745ec847308ee 0x2484392496589c2 0x1d9c060810d12ca 0x1c3c389829519e6)) (q (w 0x239a3b3c5f90e1a 0x26bc11a8cd702b2 0x632473c2b105b6 0xb9413b858502b2) (w 0x17bc30186150c7a 0x332a490c62b0c5e 0x1c924f0c56b0b7a 0x239c39f87571242))))) (q (q (q (q (w 0x27be38787671243 0x27ba515c7f10e49 0x27be388834b0182 0x203c3df8ccf186d) (w 0x14541eb87570e4a 0x295e239843f17b2 0x1d1c490826b0aa1 0x8d408e8a570a52)) (q (w 0x11dc3ec835b046e 0x1c443b3873f13de 0x1d1e1a5870f0e1a 0x18ba3b3c1d91479) (w 0x355419249218b0a 0x34d24f7cc890642 0x215a51ec62f0b0a 0xd4c2994a578a52))) (q (q (w 0x46c52b4b138b06 0xcd4664833a96b3 0x17e414a8a3c8677 0x182619e8608947b) (w 0x34a42c289bd0ca6 0xbdc18e82df0e2a 0x46c08f82710542 0x8e410b85e7043a)) (q (w 0x1c3451e82b1046a 0x1d1c38d87110e1e 0x17e414a80730e2e 0x32aa1a5c0c10696) (w 0x11d418f83650dba 0xc7438a871f03d2 0x187c11a85e705ee 0x1c6c67980730e2e)))) (q (q (q (w 0x1c4c386870f0e8e 0x1c3c38982bf0696 0xfa4059851e863b 0x5642d7855507e2) (w 0x16142c1818d0776 0x1e9c31586150c26 0x1c521a5c71b0c5e 0x179c67b82f71412)) (q (w 0x26bc11a80c1035e 0xc741a582b111ce 0x1c3438887170e36 0xbde03987470e1e) (w 0x63218ecb4d02ed 0x5545c941c5838a 0xa2e14585fc8697 0x23da36ec1e51911))) (q (q (w 0x238a3a3c529025e 0xb942c585530f96 0x199c2ef87bf0c72 0xfcc18e466789c2) (w 0x1f2c11b86eb0236 0xc760aa82170be6 0x25bc1a58065001d 0xc762f9822d063a)) (q (w 0x1a522f9c87117c1 0xc9a438c2b50586 0x1a5236ec3210dba 0x1fa2471c2b90592) (w 0x1d5c3ae47e99a46 0x1b740bf89ac8ebb 0x3444f148e793de 0x95c1a5831d135b)))))))))) (q (q (q (q (q (w 0x23cc56042578a52 0x42437e431d8e8e 0xe2412b48f38862 0xc7212bc63108d2) (w 0x95c38a8b5f06f6 0x1c3c03987170e22 0x46c54b425785ee 0x34141588239063b)) (q (w 0x95e387871104ae 0x95e12b87510e49 0x27be185822b04ed 0x8d2504c1550ccd) (w 0x209c1588a3d8436 0x7742b583c90c5a 0x162c5f485c303ca 0x136426f84db11fa))) (q (q (w 0x10242b1810d0a2a 0x3a47ec6110e36 0x14a43a38b091216 0x1c7c47e87151613) (w 0x2824392861105a2 0x1c6c03987170e22 0x1c3c17b871304ae 0xb94671855484af)) (q (w 0x203c3df835b0b16 0x1c6c39f847308ee 0x1c9413f8155171e 0x3045e042d18fd2) (w 0x1c440aa825705a2 0x2e5c390425785ee 0x95e17b871104ae 0xc9a168cd25101d)))) (q (q (q (w 0xbde15e82390322 0x1c3c12b8b070e25 0xa443f981f491fb 0x2cc158833b0c5e) (w 0x7d63878251119a 0x7d23f9c9510775 0x7d647e82570a1e 0x18e42c581831a31)) (q (w 0x18ac3d386030c2a 0xcea5bac71b09c2 0x1c542058515020e 0xa444ad86fd14ae) (w 0x1c5c12884e116ea 0x6f408d88fd00e6 0x7d438d88cd0562 0x1c920fac2570e1e))) (q (q (w 0x7d647e81f50eae 0xcee27087bf1961 0x31412f803f08ed 0x148c58f83ba8817) (w 0x143c0598ce1125e 0x2e4e5aa8716963f 0x2a2444a4bc180e6 0xac43154bcd964a)) (q (w 0x1c6c2708a39046a 0x1c3c10c81f51782 0x2fb469e425784ae 0x2da618a8b689473) (w 0x184426c8bc1939a 0x1c943ab88fc97e7 0x1341a2425784ae 0xd162948b5f0696))))) (q (q (q (q (w 0xeea1a5c5630b85 0xd4c2a8854f07e6 0x18543098465118e 0x10c247ec5290bda) (w 0xd4c1dd4b5f822a 0xd6c5eb86ea986f 0x1bae1cd8399067a 0x1ba25d6cbad072d)) (q (w 0x11dc40788c107be 0x11cc0df87be8dd3 0x2dba374c6e9101e 0xb0c0cf4bd7823a) (w 0x2f5a0cfc6dd03d2 0x4dc13746dd8432 0xd945d6847097af 0x1b0c32e88c1006a))) (q (q (w 0x13cc1dd83bd0766 0x27521dec4d909fa 0x248c0b783c70336 0x1bf44cc88750dae) (w 0xf1e38f85630712 0x18ac5ea82d317e9 0xfa41e3870d14a6 0x1b5e30f841d07da)) (q (w 0xf2c1e68b1b08c9 0x294e07582569247 0x2c6e31b85c1175d 0x2c6c5e783bd0689) (w 0xd9438686fd022a 0x196c19081e903da 0x2c405582bf10d6 0x158c1c480a908d2)))) (w 0x1c9438f88e707ce 0x1cc38b872114a6 0xd1638d82570e1e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,66527433515093),(12,76471199355393227235000372),(16,62871669684270893737582734),(20,98967322140813),(22,124259311198341),(37,1040455772025315463),(54,35738154827797),(56,828762947890700311),(57,16979255381),(60,8523413693230765957263),(62,13221855373),(63,113260906021007),(64,106115288703030),(65,140203907670182),(73,571992890965155888),(75,9334881263145949929620),(82,117661972979867),(83,7748447747163028619411),(86,563003834994483255),(89,12953329760),(95,9372026980363782176934),(99,8855473093254163800136),(109,58035486826500206619902100),(115,12819292332),(116,35738289045525),(120,572024227247915055),(136,16980517060),(146,13154353264),(149,959367338091946117),(158,7121298999747529670705),(165,10847144912193109417993),(184,596758434045385724710295773380),(188,1139511872942579848),(193,139103388934313),(194,220455974060076),(203,1085494518957334694),(204,132506252337312),(207,14905541230836763140128),(211,391858252256043027),(220,30239925592079),(222,30240126828564),(226,105015844151468),(233,1040455223679312073),(234,8781474434586324025489),(249,122106193763040056035655730),(250,9335169521010294317076),(251,7674633757517434462344),(253,9334921800491338039441),(264,9335137979321101549713),(273,17114833008),(299,1139537711398051860),(325,16711688361),(334,468416697343721540),(337,8214628457659907598521783131111430),(341,124258908332187),(342,563017031214342189),(343,619038331847659695132846284983),(360,69820151979125755559075862),(368,138551351550127),(369,138551150149807),(379,292763115857379348),(380,12953575596),(381,140200686117036),(385,119305065365576),(389,140200551833772),(390,17114325164),(396,855785096552431751),(397,34156139369251541522817057),(398,16980516901),(413,8522967772538641825847),(415,7969930299079227113481),(416,4685981960860726591535),(417,572024230469156911),(418,345768926657672039589958833496355626360897),(421,4464621033075992297545),(437,31133160660864922755940356),(441,8892371099301371805897),(444,8191327264457543311495),(451,1121520015763841207),(453,4362584085),(454,1819489987813892140),(462,954878033323925636),(468,936859236700323973),(470,972891882211819653),(473,224306412503116),(478,306291186779746828911820728942211065069572),(483,594254744761826173920008020009),(489,123709488275589),(496,38387453479846891496267846),(498,139104999710901),(499,572019280922140745),(515,1837530776884428881),(517,423386197420032007),(520,18611017558423014092934938014148599854),(535,8892235963271715487889),(536,1085491220153893009),(545,14757823148216879308818),(554,1017930077441392772),(561,7969952822025031950483),(573,1148554810150936802),(596,1148557007093506231),(597,1148557008100139191),(598,10256777048639016419346),(601,4686017992406793510960),(602,139105066508434),(604,16711688375),(629,75264487212621987171532854),(630,4649007398023202455628),(648,1085491220154261664),(659,75564874335436931207626906),(668,4169459615997977010213),(669,4095641109555126394930),(670,1017930077441392789),(676,16711606453),(718,38085258954455229361668140),(744,1126021967331868859),(761,9372026980361433440425),(768,136903694672041),(772,7268485587237069201415),(775,1035923583082487951),(788,76473782548135775762317488),(793,314470926191642830306598789182),(794,1130507972356915350),(801,9408965509455546138830),(806,1076487319165960367),(807,2656412220204165152772),(808,216055242866692),(809,243207025469734916),(810,218254266122244),(811,869298094524981415),(812,213858904293420),(813,222652312633348),(814,224851335888900),(815,47832917008403),(818,9408979012007621132478),(819,8523220012053610373207),(820,140204712665269),(822,3252503),(823,69822882502625414171771012),(824,4169450606598088564777),(825,37783101318059662709833774),(826,77077211823232327721869353),(828,3219749),(829,3252517),(830,391858251249393671),(831,16911966269),(832,666600918867165236),(834,3252519),(835,12080291861),(836,6530719421375177105425),(837,140204511576257),(838,216057927548972),(839,213861052039244),(840,217707194990636),(841,216060075294796),(842,222105241501740),(843,224854020571180),(844,167679415926828),(847,76473450461700954688700588),(848,3350833),(849,2361467000100808409132),(850,572024227046481959),(852,508966138500735024),(853,8523251547150365327510),(855,3252549),(856,3318085),(858,3187015),(859,9408668240540165546134),(860,3252551),(861,3318087),(862,21103786597939839796506819550280466436),(863,222657145061452),(864,14647120165776485146642),(865,217709342736460),(866,26643054691),(867,1139543210029654036),(868,1148550411030290604),(869,33853465129440271045066768),(871,2576123542324983460817662684602409),(872,76171182090807096301387908),(873,1139516820744904864),(874,3318111),(875,344405636849657027136348402160422202490953),(876,1013427027636813958),(877,18135842856281024290144260),(878,1764713253186938012756388855562244),(879,1085491219550249096),(884,314470623664994976676645617668),(885,4685764036214863353385045470027784),(886,1139516820879122592),(887,490925348289396781),(888,9335137992515173908649),(889,132507124900045),(890,17114833069),(891,9408668240540568223894),(892,972894627433177157),(893,571966685123678660031265521668),(897,900799097895395409),(927,9334921796636939903063),(929,9664471073),(930,140203907596463),(931,127007888580741),(932,1463705617251622956),(933,140203907596460),(936,140204712976609),(939,140204712976577),(942,9335092938926042628150),(947,571992889958408224),(950,132504910110884),(973,1116981226327769152),(975,139100369043628),(978,7423676388582859890083266424193084),(979,16980402364),(982,140204712927413),(985,463922444504809545),(986,463924093772251215),(987,34155733477832071730741252),(988,855785096552554646),(989,69827377741886),(990,8818584118607547416748),(991,69825297276990),(992,9408812373322977894598),(993,3837386676579804168214),(994,463922444504735766),(995,2576009637332894140240437096529924),(996,131401304367238),(997,130857387319462),(998,572024230469492798),(999,7859263343236157448361),(1000,140203706269907),(1001,16980590833),(1002,16980517083),(1003,572017629976780822),(1004,51682885394454),(1005,1139543211373142164),(1006,34088551882774),(1007,17114833132),(1008,1013428127551529110),(1009,7969952822025367494789),(1010,119859049816219),(1011,15838724220),(1012,9408979015304142577833),(1013,139104396042404),(1014,7711207437308577259537),(1015,1085494517682479280),(1016,17114833084),(1017,8302016736649146867872),(1018,17114833137),(1019,756674014953209896),(1020,192970331111500),(1021,106111328813108),(1022,99514259046464),(1023,140204712566957),(1024,1085497268072366255),(1025,4464621033075656753200),(1026,1148519072331514006),(1027,101709120978984),(1028,1040449725718405270),(1029,8855473075661977755750),(1030,1121520016703504534),(1031,572017632124526614),(1032,1148541612990840974),(1033,101716972797992),(1034,118211795853513),(1035,140204713017532),(1036,572024229194113079),(1037,727940178971584252433408524311),(1038,563009331411722260),(1039,387322213545590788),(1040,1139543211977023664),(1041,139104999669869),(1042,16980517052),(1043,3320765255823988736044),(1044,9408979020801700774077),(1045,959370087072440467),(1046,959366236432547972),(1047,55617339886178502481190932),(1048,139104395829436),(1049,455617248347583299525170954260),(1050,7010591510958125162646),(1051,16711590057),(1052,47834460618772),(1053,4685981960860726730799),(1054,139104396099792),(1055,67103352950426848959185046),(1056,1139534415481462938),(1057,4685909895568966672416),(1058,382843355748802580),(1059,69823804758725819355693104),(1060,117110136283270),(1061,972894631594893460),(1062,88515048603696),(1063,124258841370820),(1064,136901613240372),(1065,571992890495352870),(1066,32989040255012),(1067,124259109773476),(1068,1017933926738911410),(1069,81917643235364),(1070,16711852233),(1071,572010484829143110),(1072,508960090515644448),(1073,201766424133708),(1074,33854018585810625662386222),(1075,887266306565939270),(1076,38387195238940657437827113),(1077,35737685065760),(1078,1121527164602957921),(1079,34088551882790),(1080,222105711386670),(1081,140204713033950),(1082,109960826789897),(1083,2292135137996457148764911801876486),(1084,2140029502323630850052),(1085,1135039062660972740),(1086,139100905971886),(1087,1067421839351357493),(1088,100615448477828),(1089,139103389196489),(1090,139103389196452),(1091,828762948898046100),(1092,1126024165750956215),(1093,1080932634408239145),(1094,968380035106267314),(1095,7121298997547969544253),(1096,1085491220154278048),(1097,127004733988935),(1098,571992890495377446),(1099,1139534965237235890),(1100,69822679752751),(1101,1736801),(1102,508942496047636512),(1103,16912228437),(1104,8892402620099441590445),(1105,132507124760749),(1106,1013428677844271264),(1107,16711868629),(1108,562985691710398496),(1109,122601385541654),(1110,4612194960922965778464),(1111,140204578291884),(1112,4169401049959085973511),(1113,463901001746030614),(1114,563017031214440493),(1115,38388007008284184792236081),(1116,508960090515308561),(1117,8523287566048020906046),(1118,572010483352567863),(1119,4132561614353581309996),(1120,14647138180724011745284),(1121,846777897297813668),(1122,6936804533563036868742),(1123,1040433780048076967),(1124,77077839584549018143350918),(1125,631424986754742959875395158166),(1126,32989040254996),(1127,562985691240636436),(1128,4169432588350818664516),(1129,4058752127206357917734),(1130,106115557138606),(1131,124258572673188),(1132,828761849185280148),(1133,1121499673590669476),(1134,139104999669933),(1135,139103388934308),(1136,69825297104947),(1137,222105442885678),(1138,38387564205356126590017558),(1139,14905541230836763238432),(1140,140204713033918),(1141,1121513419029667974),(1142,1067458677488173236),(1143,131956831363177),(1144,118761551708181),(1145,8892344075500690874401),(1146,99516876472454),(1147,124259109470341),(1148,47833453846550),(1149,108312969494662),(1150,76473819396598920950128788),(1151,68723168157716),(1152,572010484829044787),(1153,2576145823432301823178280070594564),(1154,1085491220154351823),(1155,118761551708361),(1156,999903581619470359),(1157,1126024165952250003),(1158,140203706269883),(1159,68725181423666),(1160,1013431976379195542),(1161,67623992074276),(1162,508942496047562769),(1163,1017933376647291026),(1164,7342632904285098229892),(1165,828761849185075333),(1166,16711950537),(1167,8302007728900203405472),(1168,16980082861),(1169,1139527817740525716),(1170,7969930299079092641925),(1171,972895731307806868),(1172,4169459613796068098093),(1173,4058752127208035762198),(1174,136904298913976),(1175,123709555335328),(1176,572024230469492830),(1177,136904298897592),(1178,15503769766),(1179,1013430327178879174),(1180,972895730300788883),(1181,972895730301067411),(1182,118209782145156),(1183,140204511600830),(1184,896317493198864519),(1185,1144046262788087982),(1186,38387490413869084560539692),(1187,468430991665971238),(1188,130857387352239),(1189,69521019982603231002017926),(1190,4058752127206894788649),(1191,4685981958661636407358),(1192,1013428677173125280),(1193,69827377872990),(1194,1085473625686343840),(1195,571985728915503451014106456151),(1196,1148541614467588280),(1197,106115490054289),(1198,9335137974922451017888),(1199,4612068867280560570412),(1200,1085498367181136048),(1201,549710364953821236456986525734),(1202,38386973832963680612122646),(1203,9408708773487305965734),(1204,4058752127205888016406),(1205,1035937876733272169),(1206,139105000104124),(1207,127008760733831),(1208,572025879736934494),(1209,1022420481855627428),(1210,1022418282630906004),(1211,3837283095438514528273),(1212,1085473625753428145),(1213,1085473625350774944),(1214,463918595878494230),(1215,8818012098225100103718),(1216,1076461478293684399),(1217,9335178533710195007669),(1218,828762948898250902),(1219,160950945671151469604966121478),(1220,4685981958109867147281),(1221,4132561606655657492524),(1222,8523368653936024158343),(1223,455617248347862551842549194846),(1224,4464575966839121977352),(1225,1017928977191755954),(1226,508942495712141344),(1227,8855301943827497287845),(1228,131951059410985),(1229,1148524020133961878),(1230,9408978992213794414773),(1231,1148557009375518913),(1232,8855391997672062066729),(1233,72846304040972138493051015),(1234,1013416031379914924),(1235,14228299911),(1236,131954818285649),(1237,132506319429833),(1238,1040432131183337607),(1239,139101174472878),(1240,15973802182),(1241,69827377872958),(1242,1076477972109123721),(1243,1080973869852729385),(1244,1148550411634589868),(1245,8892199939423304261792),(1246,139104060211364),(1247,1080995317645164711),(1248,9335065917328413089937),(1249,117112082432069),(1250,1139548149040676896),(1251,846777897163571333),(1252,4169432588350818648072),(1253,31131979875570177766735876),(1254,140204712902846),(1255,1076422440597127216),(1256,106115355779217),(1257,69825498669118),(1258,4575283472122610548780),(1259,15839297573),(1260,118210453495989),(1261,106115690905654),(1262,869298094457921700),(1263,45633893752854),(1264,76471494638416292490231889),(1265,1040432131183337622),(1266,140204712845505),(1267,3837386691973973729321),(1268,65289669037080275546341511),(1269,247725470047715335),(1270,9335178463333665538128),(1271,9408681751339047633046),(1272,869299193969549462),(1273,118211795820692),(1274,140204712976606),(1275,69827176046639),(1276,1085497266327330992),(1277,74960485212607560323203220),(1278,1040453574143418569),(1279,139104127500494),(1280,999917329072070806),(1281,140204712902839),(1282,1139542110049312935),(1283,3837386676580274069545),(1284,8523220013702877814871),(1285,247725470584791078),(1286,468430992672219143),(1287,3837386691975651647561),(1288,1148550411634475184),(1289,1139516820879220900),(1290,124258304303237),(1291,16980082867),(1292,1139527816331042964),(1293,69825297104955),(1294,69825297129531),(1295,1071983720075550921),(1296,118211795779732),(1297,572024229194244175),(1298,4685909891720273322016),(1299,572025876515348512),(1300,8523251546600273789063),(1301,16980082814),(1302,968378385771675814),(1303,972895727079120967),(1304,972895723387936791),(1305,69826370846779),(1306,1148557009375445173),(1307,15053047628335000698926),(1308,1139540463264891048),(1309,508942495577800721),(1310,32989308690452),(1311,1085494518957400239),(1312,8191327264458147291268),(1313,1148555358832615596),(1314,314465183056012789434441646124),(1315,1148550411030372524),(1316,140203706269889),(1317,571989591960469526),(1318,549710667369743584149977751590),(1319,999917878961037335),(1320,139104395690171),(1321,1139537711398051873),(1322,1148548762367148230),(1323,127007888842916),(1324,1824027674583752780),(1325,1783495277937418316),(1326,136903627808916),(1327,468430989786751023),(1328,132504104681649),(1329,999917328870326343),(1330,8523395679381877997718),(1331,981902929958609095),(1332,968391031363379333),(1333,562985690770808864),(1334,8523413684433464918150),(1335,122602056712224),(1336,4686035998007800373303),(1337,9408979020254428250318),(1338,549710667369995835210221011076),(1339,140204713058509),(1340,463906499438460975),(1341,463901001544548359),(1342,468430992672694351),(1343,77075810226508335091646633),(1344,1148538315999994054),(1345,563017030878896181),(1346,1076486768202145926),(1347,436900845800923153),(1348,727939573918184966781059522583),(1349,8302034751047723458720),(1350,1013428677307343008),(1351,8523368657784315240595),(1352,131404995559591),(1353,569517707998579934010404946054),(1354,572019281996005438),(1355,16980517028),(1356,140203706269871),(1357,2576145822525718206518734099038252),(1358,120410819035284),(1359,3837386689776091471910),(1360,3732416484562157569832648654241855),(1361,132506319233197),(1362,1080973873006977129),(1363,36876001003359885020151812),(1364,76472417250378592732618900),(1365,15839584420),(1366,15839584452),(1367,12282159236),(1368,959367887847833733),(1369,972895731307823254),(1370,123709353959572),(1371,127006882062471),(1372,69520245219352135872135336),(1373,455617249159622868925638058020),(1374,136905171460193),(1375,14430150857),(1376,123709354033353),(1377,76473450484245341910048944),(1378,137454457340082),(1379,118761551708293),(1380,1148550411030347951),(1381,8892371075658784489622),(1382,140202632265839),(1383,1085491220154343625),(1384,1148555360108077278),(1385,1148548761964372158),(1386,1148550411231813822),(1387,35737685082132),(1388,46733606690866),(1389,46733606707253),(1390,1067452079008948356),(1391,140203706294462),(1392,8523368657784315347080),(1393,140203907473598),(1394,140204712665279),(1395,972895731106570390),(1396,16980222140),(1397,140204444541135),(1398,1076417492459208774),(1399,2064469),(1400,4686022496006085025847),(1401,1148541614534819985),(1402,999917878962176135),(1403,1040453574143393927),(1404,16711950551),(1405,139104396001444),(1406,8744680027829260558468),(1407,1062973769558466741),(1408,12080816263),(1409,118761551593493),(1410,7969952814319322701874),(1411,35737819324436),(1412,9224412485480177131689),(1413,1130525566757953671),(1414,572025879736934462),(1415,140202833739936),(1416,1085497266528592041),(1417,1139534964834541732),(1418,35738154827793),(1419,15503753380),(1420,571992890830938160),(1422,1139540462594072772),(1423,1139534415280120001),(1424,68725181440053),(1425,571992890495352854),(1426,571992890495377430),(1427,4169459613796873543697),(1428,1135039063399170237),(1429,999919528296767623),(1430,4169459613797343305769),(1431,122604070223934),(1432,16711688373),(1433,103908211408928),(1434,81917643251765),(1435,1085497266461343919),(1436,53330676457520),(1437,53330676531260),(1438,999919528296767638),(1439,8892344072204908527752),(1440,10847144917140509089798),(1441,828762948898160788),(1442,100617462030484),(1443,65289853509024612403519621),(1444,423386197419933718),(1445,2089249138005804045390101610545156),(1446,1144046262788145329),(1447,1085491219885859022),(1448,2535603286540910613948541442342918),(1449,38386715538020300621275180),(1450,16711950549),(1451,38387564205356127059632169),(1452,127007888842789),(1453,139104395624616),(1454,391858252457369607),(1455,132506252460177),(1456,508963937665491014),(1457,123709689569481),(1458,1080990362527146057),(1459,1148557009173799084),(1460,140204713132223),(1461,132506252427473),(1462,127008023060646),(1463,1764713253186827332293595865694212),(1464,131957436235919),(1465,103366375415977),(1466,76473081495297031079452759),(1467,1139516820879220905),(1468,139103388999853),(1469,1148557009375518910),(1470,76473781971626089083576337),(1471,130857387614409),(1472,140200484135007),(1473,1130525566690705558),(1474,77077802650529023699435670),(1475,1004372544080191591),(1476,572025879535558743),(1477,9408879933363091505321),(1478,591805162583386717836973244550),(1479,1139534413736370345),(1480,117112082866324),(1481,16711950420),(1482,72241804197143181134528713),(1483,16711606441),(1484,4169432570756484874276),(1485,954875284611965093),(1486,1139543211977056432),(1487,123709488275604),(1488,1040455772025577607),(1489,3732416491513850012543034375987282),(1490,139101979844796),(1491,17114587340),(1492,10847144930335655264275),(1493,4058752127208774099017),(1495,527407190828243891917175726150),(1496,1148557008368713906),(1497,139104395632813),(1498,4649011904371877331020),(1499,47832447107091),(1500,13503584176538181550119),(1501,68726725025851),(1502,127006747828393),(1503,9408852905719624155286),(1504,140204713132254),(1505,508963937866604583),(1506,123709488275652),(1507,140204511600833),(1508,307043285955930541509908742220),(1509,1040455223477985427),(1510,5963342891074388017636401578623016),(1511,69826371084375),(1512,38386900045993434027507756),(1513,123709689569425),(1515,855785096552529959),(1516,53332622811168),(1517,119311306784854),(1518,3837386691974174916615),(1519,136903760986196),(1520,130857387352233),(1521,110512261111824),(1522,508960090515578897),(1523,17531416839961858464342022),(1524,4169459613798484222000),(1525,4058752127205888040982),(1526,16980394157),(1527,572013781216305199),(1528,999917878961954963),(1529,17114832991),(1531,14161494171),(1532,18135842874295424141901830),(1533,4686022496006420889679),(1534,572004986935435337),(1535,4169459609948582707241),(1536,1148539959092183094),(1537,1040455773166289031),(1538,1783478785128718412),(1539,100061262913589),(1540,9408965508355497320620),(1541,7969930299079091871753),(1542,963883583378350217),(1543,178674532204588),(1544,589329282504680839952236593287),(1545,30830929165428868883472390),(1546,459421593857802316),(1547,463904850171043881),(1548,3837386668332997222408),(1549,272378244514514771674629554180),(1550,4058752127208035786803),(1551,4169459613798484017169),(1552,8302034738402198470798),(1553,4827785482278566801817606686490711),(1554,1062973768954380456),(1555,1787996129121157170),(1556,132503634845865),(1557,423386199232012307),(1558,572008833883758630),(1559,9187491977934352736390),(1560,119860593500357),(1561,38387232159450402621153321),(1562,562985691710398512),(1563,119861063303365),(1564,4685936917166730846270),(1565,4611978781543580901381),(1566,38387232159441056772317225),(1567,3837161484502867968005),(1568,31435871762645741338026025),(1569,140203706294335),(1570,1004372540053184550),(1571,1080990361453142057),(1572,34156250045217882449068076),(1573,69827377856572),(1574,30829600855720029130375172),(1575,33249297426088229165522985),(1576,4058752127208505663561),(1577,140204712779966),(1578,1035941177416278159),(1579,508942496182009897),(1580,8302034750498370273430),(1581,810742502202318997),(1582,1080956277666685031),(1583,68723436593188),(1584,572024229798355023),(1585,136897251246120),(1586,3837314625581896466439),(1587,69826370871355),(1588,1013428127618637984),(1589,549493036112338963),(1590,3837206520499544596488),(1591,68726724976693),(1592,14610393325660497461292),(1593,855784546662424726),(1594,27203708975711765798461486),(1595,508942496182009901),(1596,4169459613797343174701),(1597,508967238012370989),(1599,8892168405978568753288),(1600,30829748429675369062522886),(1601,563012083211108429),(1602,468426593351049284),(1603,1013431976379195575),(1604,1819524072808636460),(1605,4685972948712528855103),(1606,982955826473883111824445194263),(1607,16711491648),(1608,752161617890566214),(1609,554003234286264358),(1610,4685981958661636603942),(1611,222852783929048802568687697964),(1612,14647106637931078631428),(1613,468430991934283783),(1614,19647332235249081842548777),(1615,25994192765705135744663556),(1616,4169432579004164341805),(1617,88253614212431009995194372),(1618,14647097629632178044934),(1619,1835093),(1620,508963938873499696),(1622,140204712927415),(1623,15089828495700107870212),(1625,69521425837986203972141206),(1626,1148555358832697527),(1627,572025878461669447),(1628,572025877991931983),(1629,1148557009375518903),(1630,1139534413736378537),(1631,314454301432251563378183651334),(1632,77077212111474248343011368),(1635,3837314620635906121735),(1638,1783487578738401321),(1640,941309501624582152),(1641,572024230267854903),(1642,200119438647340),(1643,106115691372716),(1644,4169450606598088564753),(1645,140203907670214),(1646,7121271975400583823510),(1647,76471679389625042762727574),(1648,123709756735648),(1649,1022421581367271590),(1650,140204712976559),(1652,8892344072204908544196),(1653,140204712665262),(1654,16711688244),(1655,468400752277233669),(1656,8818399452329718177942),(1658,4021858607171692167176),(1660,1139534963693428900),(1661,46733271162933),(1662,243207025671061508),(1663,69825297080375),(1664,69820151992636555179597879),(1665,16322454104337234301960198),(1666,1139543212379570359),(1667,139104395755684),(1668,28412966863737468869582852),(1669,140200685977724),(1670,382836208453361669),(1671,855785096552456327),(1672,69277554573364),(1673,9408979010356272169014),(1674,9334921800490532847776),(1675,29140078370836),(1677,140200551760044),(1678,1139543209829433521),(1681,1148557008704118973),(1683,1139543212379513001),(1684,131952670613609),(1685,314473646016437503046470606892),(1688,9408979020254427988142),(1689,123709555335369),(1691,140202699505868),(1692,4685936901221664596009),(1693,4685909891720339972103),(1694,1139540460177817768),(1695,4685981960860659482665),(1696,32988905766931),(1697,2576014589999930154452790685089798),(1698,75264155175732809044598825),(1699,4169459609948582846505),(1700,1121519466880499797),(1701,864796144500637868),(1702,9335178506769811349684),(1703,626465972009548977187404972164),(1704,626465972009548977187404972167),(1705,4169432577355702386756),(1707,26296830121038208045326340),(1708,140203236188335),(1709,270245118056177705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd96272843f08e5 0x77434886851799 0xc9415982bd03d2 0xd1438882ed0642) (w 0x1c7c38787250a6e 0x162c4f6434594a6 0xeec0ac81d50c26 0x1074214832b135e)) (q (w 0xfec1e389c103f6 0x1c5c30f83bd0a3e 0x1c7c1f3856300e6 0x2e3c38682ff022e) (w 0x11c46ab847283ab 0x2ac0ea84e5087e 0x75605482510162 0xf3430986d70775))) (q (q (w 0x2121e3c62f0c56 0x37406c804100fa 0x111c25b810508ca 0x10d41dd80770c26) (w 0xb6c1c484690dae 0xf1c1958329135e 0x1c7c2b183bd0a3e 0x3660398717022e)) (q (w 0x36421a89d10671 0xb4c49182f90dae 0xef428f83c705b6 0x158c1c480730e2e) (w 0x2a9a06cc1170e3e 0x36421f860b0cfa 0x86438f83e70a6e 0x75405580b10e22)))) (q (q (q (w 0x95c05483450e26 0x1c6c39087250e1e 0x37651d86fc81b3 0x2a406c8ab50e29) (w 0x1cc38b871b04ae 0x75608388f281b3 0x196c029c0530dd5 0x79c0f1870d0d2a)) (q (w 0x10c428f86fd07f6 0x196c20280528657 0x78c3868695104e 0xcac08a86fd03ce) (w 0xc8419382ef05d2 0x1cc38b83bd03aa 0x10fc68486e880a7 0x177c51141d589ca))) (q (q (w 0x139c1ae8bfd175e 0x14e039871700a6 0x14c2b486f10e19 0x2c405582bf03aa) (w 0x95c054853704a2 0xc5c2dd870f0e42 0x22640b3814880a7 0x1a0c15f80e90466)) (q (w 0x225417682190ca2 0x756158882481d3 0x30c074801b0466 0x1c4410c8b25018a) (w 0x1c3c12b853700a6 0x109c3ea83ba80a7 0x3a608b81990a3e 0x26bc53085a30bad))))) (q (q (q (q (w 0x15f4313862f0c2a 0x3a427985170776 0x1c4c08b8b1f0332 0x14e039871700a6) (w 0x11844d185f112dd 0x14c38a84950db2 0x1c9412b80a901b2 0x14e03987170e36)) (q (w 0x172c2e4857118e1 0x3663618ccd0806 0x3a627080eb10c1 0x8ca0f1ccfd1205) (w 0x2d6463285e701de 0x28243868d2903c6 0x2c412887150e3e 0x1c7c07487210156))) (q (q (w 0x1c3c38b872500a6 0x30aa0f1c07304ae 0x3ac35e432b8882 0x864205832b0162) (w 0x138429b81e30e22 0x1c94029871f01d2 0x217a0f1c2570e1e 0x194c01e8cc70df2)) (q (w 0x14dc05880ab0dd2 0x138403987170152 0xe24250856904a2 0xd16390850f08d2) (w 0xafc37d85e70465 0xf1e4d78d04877b 0x2d6405880ab0779 0x1c4c03987170e2a)))) (q (q (q (w 0xd143338159078e 0x1c3c12b8a090e1a 0x12843ed43458b76 0x1c5c05484690712) (w 0x31fa1dec50f00e6 0x46c2ec85530742 0x26bc11988c70b46 0x2dd415882db05a6)) (q (w 0x347419943a1841e 0xa445ac82330562 0xb9417687130742 0x8641de87150676) (w 0x143c0f183450e22 0x1cc38b825700a6 0x217a029c70f0e4a 0x1efc31f81371126))) (q (q (w 0x78e17684e110a6 0x2d5438d80e90e3d 0x95c39280730e2e 0x7a459c40e980a6) (w 0x78e10c81e28677 0x14c074885d0e29 0x2d6a074c0730e2e 0xd1602980e9172e)) (q (w 0xe86179813910dd 0x78c389828b16b5 0x1c3c07483450e22 0x1c5c0298b550e36) (w 0x1d44029c72500e6 0x197421b860881d3 0x13341d9846108ce 0x43443084df09b6)))))) (q (q (q (q (q (w 0x1fa438980b10156 0x158c03987170152 0xa2e3ab871283c7 0x12840f1870d0676) (w 0x14c12b84690712 0x1c3c39080e90e36 0x1cc584871683c7 0xdb21a2c7150c22)) (q (w 0x1ad4239847509be 0x193c3308441011e 0x5a40b7803700ba 0x2d645be81e919de) (w 0xd1401bc70d1a52 0x14dc38f81e30e2a 0x3a438d861104ae 0x1c5c02987570e26))) (q (q (w 0x14c65d872100e6 0xb9c266882680bb 0x64426f84db0366 0x8cc43083270642) (w 0x1c6c10c82bf021a 0x7b45f1817c83c7 0x8cc193811b03ae 0x1c7c38782bf021a)) (q (w 0xa3c0f18715006e 0x1c5c12b8537062e 0x1c6c029861100e6 0x174388821901d2) (w 0xde38f870f0e42 0x2dec15f82e51675 0x1c6c3ab8713006e 0xde029870f01d2)))) (q (q (q (w 0x10245f9810d0a29 0x1c545aa871b0e3e 0x1c5c01b805310ba 0xde029828b00e6) (w 0x2dec4cf8d4d0c55 0xde0298611006e 0x1760f481ed0dfd 0x18ac313822b11d9)) (q (w 0x362074c63504ee 0x78e239843f1182 0x27aa12bc5f304dd 0x11ac0f9428b818a) (w 0x1834519825d0c7a 0xa2c65f865b05e2 0x278c0c641f38432 0xd1634b8a36851f))) (q (q (w 0x238c05580b10cb5 0x17bc30a828e86db 0xa3e317862b0b0a 0x314a1dec44708bd) (w 0x2e0454f43c795ca 0x34c407b8834879b 0xc1c37684ab04fe 0x10162d38cea81ef)) (q (w 0xc1c2028ba70c91 0x178c238440594ee 0x1c2c20f85d6883b 0x83c14283328853) (w 0xa1409382468863 0x10c431482f90bde 0x49e16c820f050a 0xbee16d82fb1051))))) (q (q (q (q (w 0x175a218c4470bed 0xfac21bc57f0342 0x12ae3088b6887d7 0x30da25bc5eb12d9) (w 0x4463e981110c26 0x145e23280a90d8d 0x106c44883f70bad 0x14cc62d84648aa7)) (q (w 0x176608b85528afb 0x6662ec832f0331 0x16945b383eb10e5 0xfae2788ad0865f) (w 0x1d122ecc7f50e49 0xc1c57145f38a1a 0x30a459b818c8c13 0x15dc2f586150306))) (q (q (w 0x19861828ad28c53 0x442333c4270bad 0x21da314c7d30c52 0x2edc054858f1386) (w 0x4fc14588cd129a 0x314233ec3630432 0x24aa35ec4d90b16 0x1d5c38e46d79702)) (q (w 0x1c3460087150cfa 0x1fc415883170c3e 0x18c430f82231a22 0x2a9427884a5062e) (w 0x1f7c4ff84471582 0x26bc2d88660894b 0x28407046618fe2 0x1552050c1050206)))) (q (q (q (w 0x56e2d7815b06fe 0x2dc449580c11021 0x158c1b186490b16 0x27d438a83050e3a) (w 0xc1630f8d0b0e3e 0xc12063cb65018d 0x27fc22384f11582 0x17bc12343058fbe)) (q (w 0xb6414283e5025a 0x24ac1728acc8aab 0x1b6604c80bc8cfb 0x20945ad85eb15fd) (w 0x1ba62bb87d30bfa 0x1bae61b89ff1639 0x311c3bb855b0ee9 0x1cb42ac87348de3))) (q (q (w 0x1e7a378c6f10e6e 0x251c36746f99766 0x1b3e09f83630ad2 0x1a5237dc8a30615) (w 0x17cc68d46ff85e2 0x9643df45f395c6 0x1c2e54f87c50f66 0x1d1653b8ba71469)) (q (w 0xa2c19582f11a85 0xb6c69e47758432 0x1c4c412857705b2 0xa2c50d8cbe8eef) (w 0x86419587750466 0x2240d580208eeb 0xfec0eb85d68113 0x1bf20d5c515064e))))))) (q (q (q (q (q (q (w 0x10dc16f441f883e 0x162c0d5810f083e 0x30dc39284e10c72 0x1fd418b82310a2e) (w 0x185430185ed0aee 0x209415887d30c26 0x26f41228464821f 0x75c0f38428848b)) (q (w 0x91461b85a9064e 0x1fdc3a686f9021a 0x1fd42bb85bb0c3e 0xac43e986130bda) (w 0x4340d5441f904a 0x107c27086390b16 0x209430182b1021e 0x1c6c3bb85770fa6))) (q (q (w 0x6ae0ff818c821f 0x1bf20ffc4d91531 0x128220fc71f1172 0x10a62308465069a) (w 0xdc38e858d0e3d 0x1d365e786be886f 0x209c151843f1a75 0x6340c789651912)) (q (w 0x1cd43948c2302b2 0x24c440c82e50b16 0x180c30a863d0c72 0x18ac3d3883b0bde) (w 0x2f6443089e1144a 0x1afa151ca1d0a2a 0x67e5ec819f097a 0x111c0c8885b08c9)))) (q (q (q (w 0x16c42e283bb03de 0xd3435088e90b16 0x12f4207872d080e 0x1cac572851510c2) (w 0x1f7c2c1856b035e 0x2ac29c8bf88b63 0x233464d858b0466 0x136466086490432)) (q (w 0x31743ef856b0b62 0x2b9469187270e6a 0x1cac39e89af05b2 0x14e6158861f0e6e) (w 0x19722d8c10f0e3d 0x864466828b0162 0x101c38886a18656 0xac42e2858b16ce))) (q (q (w 0x1f7c2b586f50a2a 0x101a39bc565097a 0xa5c41346a18d42 0x14144ff42df85be) (w 0xb7c3888a430952 0x7843ef86f50c22 0xac439b86a103b6 0x12f428a840117b2)) (q (w 0x1d0430f87fa8d43 0x22608980888e6f 0x290a350c6a10e6d 0x1a8239bc74f174e) (w 0x1a86392861f0ffa 0x6d40f08a4905bd 0x170c2e584cd0b16 0x2ac3db42df8aca))))) (q (q (q (q (w 0x864466828b0162 0x2dc44e880888e83 0x1d7438082d30c92 0x103c3a0874f13b6) (w 0x137c15882df07f6 0x13643088a4309b6 0x253423789688113 0x66044801885bf)) (q (w 0x1d942c5813f05bd 0x344c0c68ce503fe 0x160c00c82d905aa 0x159437a87df0ad6) (w 0x16c4350872509b2 0x233200cc10f0a72 0x7fe158808981d6 0x1c4452184a91a6d))) (q (q (w 0x7fc39b86f50c22 0x1f7c2c186f50c22 0x64392861f1a22 0x33f200cc7250fe2) (w 0x283411a8233023e 0x18e440785e10bba 0x18c421b80530e3a 0x159416c82b109c2)) (q (w 0xac427087750e3e 0x6416c870d0e1e 0x177c5d141ff821e 0x7fc38942df9262) (w 0x24c42ef87b283ff 0x2a40fa8734886f 0x17b43018b911262 0x1cb42fc82310c56)))) (q (q (q (w 0x1c720fac4e110c2 0x14e631586031262 0x1a86270863100a6 0x2ec007815b0775) (w 0x1e7c214815b8172 0x16142c185ed0c26 0x18bc31587a70a72 0x1a8427085f908d2)) (q (w 0x640ff810f0e3e 0x6444e870c8033 0x6408685b10562 0xa8a214ca2b03ff) (w 0x56a151c10d09c2 0x18ac50c879f0c26 0x7d4393815b8a52 0x14b452b81a91106))) (q (q (w 0x202c086834d0a52 0x7d61518c5d154a 0x138428a8401033d 0x16c421481f5021a) (w 0x1c6c087801903fe 0x43e2c68bea8033 0xc9c19081e50719 0x3b40758238833f)) (q (w 0x7fe1958cae83eb 0x19740ff87d90815 0x77c19341ff8656 0x96440742a38586) (w 0x18e40df859a8817 0x14e62ef87bf0853 0x11c4239803d1825 0xcf42b589d68b63)))))) (q (q (q (q (q (w 0x1644bb85cb02de 0x10641dd41eb83d6 0x143c00c46a1884a 0x178c40d84768e03) (w 0xeea393c7b306c6 0x1efc54d4735888e 0x3b4044473793a6 0x145425e84068113)) (q (w 0x275444c8340880f 0x6f4466812111c6 0x101c35f81ff0162 0x7fe5ec8843097a) (w 0x10fc3428c610d85 0xd063d987270bbe 0x21ac19081b30821 0x21c20d9c4bd057e))) (q (q (w 0x67e35f819f132a 0x101e15f80b11199 0x2a6a393c18f0e6d 0xb9417c87bf031e) (w 0x174c1f681108e6f 0x4462bb820f1622 0xd1a3a0c0c31931 0x1d761cc8393002e)) (q (w 0x11bc1b18bb904bd 0x1abc3738bc90eba 0x137c2708c050d26 0x1a3226dc40909b6) (w 0x11040d3477585ce 0x5c02d86630ca2 0xd8c64d83930732 0x16e05588cc802f)))) (q (q (q (w 0x48a0cfc4cd033d 0x133426d41a78036 0x1cc30f88610432 0x5c38e44db8446) (w 0x88c20484db0216 0x8c401b870102ca 0x1c7c20287128447 0x19c0fb89ae89b7)) (q (w 0x1c4c37e87f10226 0x198e28a83fb081e 0x1dde2e1856b0fcd 0x44c10680670115) (w 0x1ddc1fd840f0dfa 0x1364524858b16e2 0x187c38a87130cc6 0x8c401b86310e02))) (q (q (w 0x136e26d85bb0446 0x2141dd807d1539 0x1dc05484250832 0xb6c4d788cd03ee) (w 0x83403383370562 0x1c4c38a8743060e 0x1c0411184db020e 0x1f6318861f1a22)) (q (w 0xb9c0c88c9b10f1 0x8cc38e80ab05d6 0x101c15f88cd0642 0xdc10c810d10d6) (w 0x67a0fbc07d0462 0x1c7c2008223897a 0x1c3c03e85150e8a 0x88c38f440783ee))))) (q (q (q (q (w 0x101c26c84df146a 0x4340fb807d0e1e 0x44438f407d80fa 0x1384380861f03fe) (w 0xcc20fbc07d0e4a 0x107c089820d0e6e 0x204c25e81270e3e 0x2f640fb870f05b2)) (q (w 0x1384389870102ca 0x8420fbc07d0e4a 0x41c3a1842f135e 0x16342058a9483ff) (w 0x1c540ff871f192a 0x8c4029871d0e16 0x1f439284e10e02 0xb9439382f883ff))) (q (q (w 0x1d0c266820d0662 0xb6440981270e3e 0x1c040b281ff0e1e 0x138438981f7020e) (w 0x1c72093c07d0e4a 0x18fc238853f1a02 0x13841768c2d0f7e 0x1f6093807d0e4a)) (q (w 0x1c043ab840501ed 0xb7c38f40f78e26 0x8c4029871d0222 0x3dc39287130e7e) (w 0x1c443808165100e 0x2ddc387405380fa 0x1f438887010e26 0x14144e6405380a6)))) (q (q (q (w 0x1bd41978d4b0776 0x306a07bca770fe2 0x8d405580b106d6 0x7940ee86950436) (w 0x21ac15f86bf0b82 0x3dc38f8401097a 0x1c7418b807d0e22 0x14545ec8231006e)) (q (w 0x6cc28a40f780a6 0x44650e884317b2 0x444473858d0e99 0x3dc39288430682) (w 0x8c401b871d17b2 0x14c03e870102ca 0xb7453f887c81ef 0x1c045b9822504f6))) (q (q (w 0xd02088c07d0e22 0x20b404b412797b2 0x9ec13a883502a6 0x343c44040978256) (w 0x25e095827b012e 0x10444a282c30645 0x1ed42cc851517b2 0xb944e987bf0c7e)) (q (w 0x59450e8127012e 0x1f4388870100a6 0x3dc38781110e4a 0x25c504871c812f) (w 0x1c9403e87110e02 0x25e07b870f0222 0x2f9437e806702f1 0x19e13d84370e2a)))))))) (q (q (q (q (q (q (q (w 0x19c38e815504ad 0x44439280970b76 0x3dc387827b044a 0x14c03e87110e02) (w 0x1c4426c8a0280cf 0x19c270872500fa 0x151a029c053021a 0x39c687406786b6)) (q (w 0x1c541a6812480fb 0x14c2ae85570c3e 0x3de01b871c812f 0xd346834097812e) (w 0x1574380812d0e2a 0x1c72088c09700a6 0x44404b87011a4e 0x49647780528223))) (q (q (w 0x49e38f85630e29 0xb5411387cf0bed 0x49a0bcc6111716 0x1c04096812514ae) (w 0x14e04b811100a6 0x25e38e855d0e29 0x1c5438e86cf0e19 0x17b456085d90e1e)) (q (w 0x44600c85770c4e 0x4960cc8c370af9 0x18bc088874f05b6 0x189c2f686130bd6) (w 0x1c4a088c0190aee 0x18bc088819985b2 0x2d3c28f41118aee 0x20640eb84d90aa6)))) (q (q (q (w 0xbb419081071632 0x184c301862f0562 0x176438885770c4e 0x8ca00cc1110032) (w 0x178c2208a0d1a06 0x4463d987c50bce 0x104c1a381e7187d 0x1a4c36186cd0d5e)) (q (w 0x13941cb8399077e 0x14c38d41b389ce 0x17b4309812483bb 0x20943e982db0bd6) (w 0x4960ee87130aee 0x49609281991049 0x30dc448811510e9 0x145c1b184d90366))) (q (q (w 0x1c3c38a871d0222 0xac42dd805300e6 0x1f4c30985ed104a 0x6412885d90e1a) (w 0x446092896b03ba 0x18d42d481c30bad 0x2ecc55786f901ce 0x9141ab8c370836)) (q (w 0x20943e985ed0c26 0x77400c81110aee 0x44608b872a8033 0x10ac2bb834d02e1) (w 0x11a40ee8019092a 0x28e42b5834a8033 0x49628f852507f6 0x4920b8c6610949))))) (q (q (q (q (w 0x163426c8bab0166 0x14c38f8725086e 0x1c4c552871502e2 0x14e0ee801901ee) (w 0x136408882e50205 0x163421b807b0c76 0x1cf41dd88490f3e 0x46419b407b8e5a)) (q (w 0x18ec0eb899905ca 0x1ec3fe858d0966 0x161438f80b901c2 0x19a430f8a190b06) (w 0x15ac30986150c06 0x14c1f282d90c5e 0x14e38e801903ba 0x1c4a03dc1150a3d))) (q (q (w 0x162c621405380a6 0x15ac15885c5063e 0x7a439287df0fe2 0x147c0ce884c81c3) (w 0x13641e183fb13aa 0x10dc2598b2d179e 0x7a4070858d07ce 0x1c5430f870d0e3e)) (q (w 0x14c0ee8019154a 0x34cc37540198e3a 0x14e24a834d077a 0x4461d780450749) (w 0x6600c805303b9 0x29ea029c9df12f9 0xe34348865b0e82 0x11bc2a0412585ce)))) (q (q (q (w 0x198418241718bba 0x18a40ee87250e26 0x2fe40f285c48333 0x13fc43980ab0b16) (w 0x15ac15888cd0e3e 0x326c10c87df0fe2 0x160c33286468367 0x1c420fbc6110fbe)) (q (w 0x16140d981f70616 0x6640ee87250fbe 0x23bc00c862902ca 0x151a0ccc0190c52) (w 0x1c520d9c92b04b2 0x2c7c24a81b306c6 0x664389871f0b1a 0x7de00c81dd0c52))) (q (q (w 0x7dc4038cbd0e25 0x7de00c81dd02ca 0x2c7c5d584950e29 0x1c7c2c6863b0bba) (w 0x77431481f70e26 0x2a520fbc1990032 0xbb459287cd02e2 0x15c425941718b1a)) (q (w 0x2f9c34181e50d26 0x24ac2a3803b028e 0x16345e7836307ce 0x2f20a3c2ef05d2) (w 0x2ad42f88449005a 0x1f320ffc4951582 0x1c545d585dd028e 0x1c7c2c6817103fe)))))) (q (q (q (q (q (w 0x5940fb81dd0c52 0x51e0cc82310032 0x18ca0b8c62911dd 0x26a20ccc58d05da) (w 0x162c2e183fb00f6 0xe2418a84ff0c92 0x17c442b407b8e3e 0x1ec3cf41f79582)) (q (w 0x1c943ef87ff0ad6 0x1c7c0cc807b8e1e 0xb7403e800e8333 0x4ac5b9827b0172) (w 0x1c540cc8711168a 0x4b42aa871303ee 0x51c0ee86290e1e 0x6638e801902e2))) (q (q (w 0x1f64298a8904b9 0x1c7a0a3caaf13c5 0x5ea070c70d01c2 0x1f20b8c177047e) (w 0xdc00c407d85da 0x18b4295824c8333 0x7fe55489fa83ef 0x18bc2c1858502b5)) (q (w 0x640cc871305b2 0x8361ab853282b7 0x84629485771001 0x1ec38f81e91631) (w 0x8c4552870d00f7 0x8440ee815b0332 0x66400c82b110fa 0x17e4128829303fe)))) (q (q (q (w 0x7fe0ad83170332 0x119426c8bf70205 0x3c008835703c6 0x278c06080cb01a2) (w 0x41c17282e900f2 0xf9c1128327063e 0x1c7c070871103d2 0x664386852908d2)) (q (w 0x640ee8211154a 0xb5415881ff02b6 0x51a008c19910fa 0x3a03cc729044a) (w 0x28a40074147935a 0x18541848aaf1216 0x1ca403c8225031a 0x51a03cc0190a52))) (q (q (w 0x52c3418651011a 0x51e3888537035e 0x1854316856b108d 0x15409b8147031a) (w 0x8940b7816900ae 0x14a438f871103d2 0x1e408d88250032 0x2a940cc81310266)) (q (w 0x7fc008882513f6 0x56c18b81990bf2 0x15a4108807a8023 0x8c4158887d0e1a) (w 0x7740ad81990032 0x1c7c0f4809280f3 0x2a9407082ed0e1a 0x7740ad8079104a))))) (q (q (q (q (w 0x5644c08c1080f3 0x90443e8711001e 0x2e400c8529047a 0xa3a03dc1990176) (w 0x2e4388800f01a2 0x4403c807b0176 0x4638a80190332 0x5da03cc05119a1)) (q (w 0x6344b787cb0392 0x1554389407b918e 0x82070c0110332 0x75c03b817100f2) (w 0x41c084831f0dfa 0x49c39282ed0642 0x231c5de833d0562 0x1c44294818305aa))) (q (q (w 0x1ec007402190fa 0x7da03cc229044e 0x2c4c5a288fd0042 0x1e4314817901c2) (w 0x60c0cc812d177a 0x6429480110e8e 0x14bc31285f68043 0x14a40c1812d00f2)) (q (w 0x1bf402f817680f3 0xc8418f810903ae 0x11bc6a98bd080f7 0x1f40a488e104c2) (w 0xb0c15a868d0d06 0x1c94176883b00f6 0x4b40b281270e3e 0x2ef419e85370066)))) (q (q (q (w 0x1e45b9871102ae 0x8405c845b001e 0x60c3a3862902f2 0x4b4297856b177a) (w 0x6400881990a52 0xe92008c71501c2 0x2e40078b6306f6 0x77424a8ab5077a)) (q (w 0x295c1a681990266 0x16d2008c0190022 0x73c2a5801987e6 0x19242f68635090e) (w 0x122423f40218c8e 0xb945974033888a 0x26c203cc275107e 0x30dc22f407b8b42))) (q (q (w 0x38606a827080fb 0x1b0a0a3c01502d1 0x10720a4c6550986 0x57a0a5ca7d07b2) (w 0x56e2a7854d009e 0x26ec4aa89791349 0x5c650a800e82df 0xedc1dc87d50869)) (q (w 0x2cf20c1cac102f3 0x66628e884101e6 0x60e3c284470305 0x1e420d7c7d30869) (w 0x14640c180730332 0x5e20c1c51d022a 0x45428c8183123a 0x7b44e241798a3a))))))) (q (q (q (q (q (q (w 0x1c140d7842b0f06 0xee403980110ebe 0x1e3a0c1c613076e 0x1d843838199922a) (w 0x5e40c1842b167a 0xac428c8115020e 0x18ac28e811701e6 0xedc1dc81af0c26)) (q (w 0x184c28c851d022a 0x1c1c3e9819881e7 0xac407988410ec2 0x5e40c186130c56) (w 0x147408a8107022e 0x184c31540f38a32 0x60e13f883482f3 0x1c640ccc0110e2d))) (q (q (w 0x6bc2448716835f 0x308414a41af81e6 0x9dc138814d039a 0x274468a41dd861e) (w 0x1f2c13b41e380ee 0xe140f1807f0f92 0x35408284870092 0x112c1dc80df05fe)) (q (w 0x13bc079848f1082 0x13c465a40df822e 0x6be27981ae83ef 0x1dba06fc0df0e31) (w 0x1c1427589a11312 0x1e244e0895d070e 0xc5c28787850f02 0x1ea20ffc07304a2)))) (q (q (q (w 0x257419c87090d12 0x1e8c3d88cd71382 0x7fc49984950ef2 0x84648488e483ff) (w 0x136428f843503c6 0x1f4c2b087a9086e 0x1e8c3d884950ef2 0x7fc14083290f0a)) (q (w 0x45c0fb83b70772 0x1cc31582db05a6 0x37c30983e5006e 0x1ce20f1c11719c2) (w 0x1bb439741ff8dda 0x7fc14085ff092e 0x37c039811703c6 0x37e06f8073035e))) (q (q (w 0xb640988cd70669 0x8420d7ca1304f2 0x10dc26c851f07de 0x1bc43d187a90f62) (w 0x24bc24a84970ef2 0xb6c4ff8cd70952 0x443e9862b0c4e 0x37c0d780370e2e)) (q (w 0x189451c41e38dda 0x7fe0d785eb0dda 0x7ec19b86890e11 0x1ec43bc87a919ae) (w 0x2d5441285850f46 0x4456081ff0c5e 0x6bc01b86110bda 0x6be08b81e30e2e))))) (q (q (q (q (w 0x347410a865704dd 0xb640988cd70666 0x9e44e08a13044a 0x7fe140892c83c7) (w 0xf4c37584f51481 0x37c38c84450912 0x18ea0d7c1af0e2e 0xfcc2eb42119926)) (q (w 0x8f603987188447 0xeb400741af835e 0xdc41bc8bf1048b 0x95e27a848f082a) (w 0x337c3f281dd135d 0x45c17f80d50202 0x6bc0ff80df09f2 0x2a2a06fcb8f03c6))) (q (q (w 0xeea0d7c48f09ea 0x13bc07941dd87d2 0x138c2c9863e83c7 0x16ac1be854c83ff) (w 0xa4e0ef8a6a851f 0xad616282b717a1 0x852161c4f71399 0x20a16ec1890316)) (q (w 0x356a16fccdb009e 0x25d447b43058596 0x10340f543098266 0x1a5c3728574861f) (w 0xca627084368647 0xcbe436858b1711 0xcc621f84e50f65 0x46c2f0887f0a69)))) (q (q (q (w 0xcd61608239046a 0xd0603980110efd 0xdae1b183cd0a8d 0xdc621f84a708e1) (w 0x13a214ec3c50539 0x13dc43943798ff2 0xe5e17687d6870f 0x327a1d6c59706f1)) (q (w 0x2de10c80af016e 0x2e120f8c69d03e1 0xefe08283f507f2 0x19521e6c0af1949) (w 0xd9c2a343ef86ce 0xe140194145828a 0x2c34038892a8067 0x1a640f740718b1a))) (q (q (w 0x10161788a328803 0x2292203c4f71221 0x13bc019440b822e 0x22dc58c40338772) (w 0x2c3a208c60505da 0xbfc13b4413822e 0x10b4634441581aa 0x15340e785b6883b)) (q (w 0x156c5ab441f8aa2 0x10b62778af4884b 0x10c2217c5df08e9 0x213c43d44318c2e) (w 0x19cc1678622886b 0xdf403d42cf8d2e 0x4fc2ad8b9880f7 0x12a62bc852c894b)))))) (q (q (q (q (q (w 0x30d226dc2c110a9 0xfdc23f44df83d2 0xfdc24244eb8a9a 0x12c536451787e6) (w 0x6740ca83268097 0x118e22484628a4b 0x1b1a295c2c71629 0x2cf229fc457067a)) (q (w 0xcf419a455389de 0x15562818c36866b 0x11822b8c37719d1 0x2ca22bac4490172) (w 0x64411c457d85b2 0x16044fc45a98326 0x3d607a85208b03 0x28042818a670905))) (q (q (w 0x16d606a8445102a 0x147429184ef16d5 0x151c09b80708a47 0x148e244852280e3) (w 0x14242aa45c1822e 0x61c2b58c248aab 0x7842e545d78b86 0x26bc68e41e18ace)) (q (w 0x12c42fb41fd83fa 0x27604c809d0902 0xeec61b85791559 0x2a0459583848963) (w 0x18a606a84868bff 0x18ce66d82df0705 0xfb41f487d10f81 0x1986357875c8caf)))) (q (q (q (w 0x9b62fa826d090d 0xddc29481cf0aa1 0x29ca0e7c5b30b6e 0x141c43945b389ee) (w 0x10a431e46638b4a 0x18e41ef83928853 0xdba1efc4e307fa 0xdbe1c9839b0072)) (q (w 0x9ca241c3810905 0xd1a31cc22d019e 0x185c32146658d5e 0x1a263088bc08cd3) (w 0x16da108c58d0421 0xf5c0a541d183a2 0xa840d081c48297 0x10fc22088768343))) (q (q (w 0x15a4187871e838b 0x28b21ebc7210e1a 0x12142fa835b1922 0x2e82240c0d50902) (w 0x2e4232469386f6 0x2854007834d0892 0x287a34cc5290d26 0x159441c8793139e)) (q (w 0x2a439d87af03d2 0x2dcc46d87ab0ed6 0x6b42bd89dd049a 0x14c4297833d0ad6) (w 0x1e1c11285290262 0x7442a746998d32 0xabc12482690616 0x9ac053469d844a))))) (q (q (q (q (w 0x1152053c2250492 0x115629481310d32 0xeec1c189ab0d39 0x154413b83f30542) (w 0x62400682250a52 0x27c22684490bda 0x92234cc44f0146 0x92611282a104d2)) (q (w 0xd64150c3730b11 0x8fc298852f07a2 0x14a415787b905aa 0x11242f681890016) (w 0x28e22780a3089a 0x28c12486990a9d 0xe0a051c529013e 0x250c06783bb1356))) (q (q (w 0x15442a7827707e6 0x22bc154861b001a 0x14a411280a30bee 0xa82124c1890316) (w 0x14f4298852f07a2 0x2e404c87b90486 0x186c1548249014e 0x17dc1558615054a)) (q (w 0x89429481890146 0x1354163875e8147 0x11542fb86030c46 0x9344ee80b9013e) (w 0x2de4297856b035a 0x14a40ac818d0262 0x29e051800b044a 0x1904297857b03a1)))) (q (q (q (w 0x9cc2fb818d0486 0x26404f89e304ee 0x15441f980a3044a 0x26629480a70a9e) (w 0x4c429781ad0499 0x63406589e2813f 0x14a40518099013e 0x14f448d4099844a)) (q (w 0x3a051c133142a 0x28c48c855102ba 0x29e04c82250a52 0x9340c684511325) (w 0xe0c29e857b0772 0x240998a150a5e 0x278c34f85b6835b 0x15442a7804d06fe))) (q (q (w 0x14a45bc822502ba 0x5c2124c099001e 0x15a43b981718d26 0x2e243bf8733000e) (w 0x1c8413d80990a52 0x5c43bd42a18e32 0x1e243d880070ad2 0x9ec15087950e7a)) (q (w 0x29e05380990a52 0x25242d783830aa1 0x14f4126887d02b2 0x9240048133142a) (w 0x1c8c124c2250a52 0xb540c640a7814e 0xd5404f824d0b12 0x6b4298852f0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x5740078133142a 0x14a42a7854d1292 0x149a0d6c099044a 0x16b418580a510fa) (w 0x2de41248bb10c22 0x2960d682250a52 0x4cc47d869306b1 0xedc2c4887b0a5e)) (q (w 0x14a445785f708a2 0x167c0528099044a 0x1a4c0074249835a 0x27c298802f0a7a) (w 0x26411285290262 0x14b42e685188543 0x114425783b706b2 0x127c05382a90bee))) (q (q (w 0x1344a1827d04ee 0x1a4c0ae85511282 0x162c04c82250a52 0x63404c800f035a) (w 0x1462157c2a10492 0x17342fb83bb095e 0x127c2c482a50b42 0x9f41aa824d014e)) (q (w 0x28c298852f0a7a 0x9241578133142a 0x162c1128529031a 0x28e15080a5035a) (w 0x1340078a150705 0x5642d789e30aa2 0x26411285290146 0x12a41dd40a3835a)))) (q (q (q (w 0xaa42fb8447186e 0x152c1c1804d04ee 0x28fc551818d044a 0x2962d080a30a52) (w 0x3a053c15d11e9 0x57405381ad91ee 0x2640528551014f 0x6b2052c0a30a52)) (q (w 0x153a0d6c00f0266 0x28c04c8529014e 0x27c22d8530814f 0x190418585f70262) (w 0x1344f182771286 0x14a40d6815d0aa2 0x29c0518099044a 0x27c0b880a4813f))) (q (q (w 0x27e04c8529014e 0x28e29480990359 0x1622052c3811741 0x14bc1dd82d50b42) (w 0xbc47d8355049a 0x14c2017c529001e 0x63442c802f11ea 0x15442a681590542)) (q (w 0x2940518099044a 0x1622017c529013e 0x17dc0ac81970c4a 0xeec42c844b031a) (w 0x14bc29e8355049a 0xa8400781330a62 0x2940518099044a 0xbc1be83770a52))))) (q (q (q (q (w 0x112c44b402f813e 0x27e16387128133 0x28e38a83d70df9 0x29e30e83b90b6d) (w 0x335c46a813113b9 0x16ac21883ba82e3 0x8f611e87168493 0xa8639780730e61)) (q (w 0x9da154c13119f1 0x3a157c5f70c82 0x30dc2964355956e 0x63424f858706e7) (w 0x191411582810b5a 0xc0431a827704ea 0x27bc0c6437f8a52 0xf5e58b8d590252))) (q (q (w 0x30dc1eb82951009 0x1341bf802f093e 0x5741dd838106f6 0x17bc131893e86ff) (w 0x11ec22885fd055e 0x574294837f092e 0x3c1aa804d0702 0x2c5c56e8aac84c7)) (q (w 0x128424e8b97186e 0xdec1c0802f04c6 0xa52131c00f06aa 0x574402802f0bf6) (w 0x98e007804d04c6 0x44c04283cf0115 0x8ac14080a313a2 0x98c180827704ea)))) (q (q (q (w 0x1141bd83bb02ba 0x1260078049009a 0x2e2a045cc3707ad 0xf44115852f0252) (w 0x2f8429483d7055e 0x134024808b08a2 0x3c1dd815d0702 0xdcc57e8b168093)) (q (w 0x2192045c529186e 0x6d42df83e3094e 0xf2418f863d0c76 0x28e16086051506) (w 0x282131c1e70a55 0x28616e8215038e 0x218a0e3c5e110a5 0x181431187a50792))) (q (q (w 0x26cc3dd83e3094e 0xa062f38b5c842b 0xabe12e8b4104bd 0x180c2ee8aed0c95) (w 0xd56201837885bb 0x188a1b9c29d1289 0xb16162831f032a 0x11ac10f853b0159)) (q (w 0x1eec02984e506e6 0x10fc1b9405386c6 0x14c17886370f66 0xf9c2b9405386c6) (w 0x1b94238843f0d7e 0x2b634a869717a2 0xdce3dd81bf12a5 0x321a1bfcc5d1015)))))) (q (q (q (q (q (w 0xbf40c143cf89f2 0xc2605d83088307 0x10b20fbc61703ed 0x45420e43d78896) (w 0x10b62478570883b 0x5c2218c5070cad 0x14341df417185fa 0xefe1be84ea85fb)) (q (w 0x43a227c55f1299 0x159c06c410f8ab6 0x7ae2b381ea81b3 0x135422ac0730e45) (w 0x153c0e1815a88b7 0x185c1f5415b8baa 0x12762b58c4a87d7 0x17ac45781c30a9d))) (q (q (w 0x127e60a85e88387 0xb2c625819b10a9 0xecc30282ce8953 0x1ec0e98c30859f) (w 0x282c0b441d3885a 0x12be1a88530885b 0xa6e14d829904b9 0x56a275c4f715e9)) (q (w 0x1534099812d073a 0x4ce5568aab0a52 0xde20adc4f90a39 0x10841c2439d894e) (w 0xed428c8b0b08fe 0xf7465b45078bda 0xf6c1ec895287bb 0x6dc0df854687b7)))) (q (q (q (w 0x14762d688ae836f 0x107a0e3c1c70c75 0x4fc3e145278706 0x2b0229dc55f0a57) (w 0x24368454b888e 0x14a420f8a6d076a 0x49653c81248ae3 0x168630b85050c8d)) (q (w 0x1c3a2dfc11f0cb9 0xdb40de45cd805e 0x2a8461c45d590aa 0x9ca301c36309c2) (w 0x13841b9461b844a 0x164409d85428c4b 0x190647c825c8c77 0x18ca0d5c20b0355))) (q (q (w 0xff428a420b95d6 0x195e25f83b287fb 0x222232ec5251895 0x8234cc18d115e) (w 0x52c1d9402181aa 0x6c40da85468d3b 0xa7a34fc1b7064a 0xa7e30682f1043e)) (q (w 0x18ca0f0c56f03c1 0x293c13046098c12 0xbb409f855f187a 0x58e02181628c1b) (w 0x188a205c48f0815 0xc6e201856d0636 0x1002334c3b90cd1 0x10062e185c9032a))))) (q (q (q (q (w 0x3152208c2c70821 0x4e421643f587ea 0xb6616c870e8273 0x71e176813f038d) (w 0xcda216c5291545 0x191a103c2d7040e 0xa0414546af8c2e 0xa2e18185fa8503)) (q (w 0x702366c85d0e2d 0x6e42cc814314be 0x22640e046cf85e6 0x6e42cc81430383) (w 0xdd41d246e585e6 0x16d624585b48ddb 0x1c3a378c5090c51 0x10c1d3427984f2))) (q (q (w 0x1341d3404f809e 0x1be61668c4a8deb 0x1602205c42b0815 0x116c38c42098412) (w 0x2cfa380c7170b03 0xd3c24a84670046 0xd3e38f840b0e02 0x33a2382c97b0e1d)) (q (w 0x14841f8834d092a 0x9d21f8c4950856 0x1a2020c0430082 0xd3436f83a506ea) (w 0x1a608c84950856 0x83c4b087ef1729 0xeec24a842b00d2 0x152c38083bb07e2)))) (q (q (q (w 0x1a61a7871f0e02 0x24f41bac5530775 0x2b3a1f8c48f04ae 0xfc403446df89de) (w 0x4d43b64069869e 0x116c3c043f18412 0x1adc2dc47078f1a 0x19bc0c189610412)) (q (w 0x60e1da827f041e 0x60c08b897b07e1 0x1c7c1a78069155e 0x276438740698e2a) (w 0x312c0cd82388307 0x133c39142098596 0x1e2c003877e869f 0x19be011800e87e3))) (q (q (w 0x1eea1a0c3410f15 0xd4c2c446b78d46 0x4d42948b170a5e 0xe0402584828e13) (w 0xe0611780988097 0x2a3a197c529065d 0x351439844838926 0x168618985a08e17)) (q (w 0x191a393c5891849 0x1a64457830b08f2 0x16da23cc5291ab2 0x21b41fc83bb0b42) (w 0xfb421945a18a52 0x10cc2d080868867 0x21e287852910da 0x1c8c219c4d50e2d))))))) (q (q (q (q (q (q (w 0x8f42498ae08b43 0xd3c1a884af004a 0x120c11e43518a52 0x1a4c1a78351001e) (w 0x1c0c2e343518a52 0x265c02ec08700ba 0x2c5c2b58029004a 0xc5c436858b155a)) (q (w 0xd3c5cb802f1a9e 0x84c02e40298a52 0xac29788df0ad6 0x113401488fb004e) (w 0xed41fb84871a9e 0x154420f815904d6 0xd3c18b886d0b16 0x2942fe802f172e))) (q (q (w 0xc5c07440298a52 0x160c1dd809904ce 0x250c0e88187184a 0x21b4014837d1522) (w 0xbc5cb834f0a52 0x35143b840298bfa 0x69440b402b8542 0x17ec23c88df0b0a)) (q (w 0xd445cb802b0052 0xbc1a780370a52 0x1dc2014c7110e3e 0xdc3c78b970e16) (w 0x2174453802f069e 0x1ba2014c7110052 0x1c441a78029172e 0x2429340298e26)))) (q (q (q (w 0x21ec0d48135076a 0xae2948aad162e 0xa638884b90051 0x312a02ec4d50efd) (w 0x11f413b4087858e 0x124438d40e98bea 0x17f20d2c0290bf6 0x18742fb81d184ca)) (q (w 0x1c9c005818908a2 0xac1da83b906b2 0xbc24b849b185e 0x14a42a7815d0a9a) (w 0x2b140c4861c8427 0xed41dc84590e4e 0x14a424c88eb0056 0x84c2fe826500ba))) (q (q (w 0x5742a6802f0bf6 0x30ba02ec5290a9e 0x744562421387e6 0x62400580a708a2) (w 0xed41dc87270da2 0x14a42a8841f02b2 0x29e24d8497005e 0x61c61283d10e4d)) (q (w 0x126c01580a71286 0x17438d802f0a52 0x122015c7230bf6 0x3400486d1076e) (w 0x14a423d8aeb0426 0x1aba02ec49b092e 0xb1c44e40a789e2 0x1c7c389870d02b3))))) (q (q (q (q (w 0x14b41e5851f020e 0x13fc32388af0b0e 0x154413480a70776 0x356438d85fd00ba) (w 0x17ec294802b15d6 0xa425c8723034a 0xdc38c402b8e22 0x1c4401781a50056)) (q (w 0xbe24b871a8057 0x17ec01786e90b41 0x1c445cb80290056 0xae52c88e68053) (w 0xe02017c96f001d 0xed46a8400b8016 0x14a44a185b714da 0x8a405c824c80bb))) (q (q (w 0x1114246845e814f 0xdc4538718834b 0x746144834f0e2e 0xb04176838b1199) (w 0x7445aa871a8427 0x2da0e8c5fd0e2e 0x86412e825b0076 0x30409b8a64816f)) (q (w 0x2b5a132cb25112a 0x1c3c0e882190d0e 0x7466478029106e 0x1354133cb930e35) (w 0x114c57c823c84d3 0x9a4391871b04ce 0xbb4175859c84cf 0x9ae2d58ad284d3)))) (q (q (q (w 0xb04150c2191939 0x353c00583ba86a3 0xd665c487248017 0x22a197c32f04cd) (w 0x6241178249076e 0x1c945758b310e12 0x34389861f065e 0x99c55e8b8d0012)) (q (w 0xe24294846903a2 0x262dd802904a2 0xd6201bcb31006d 0x1c8c004871f0416) (w 0x1c4c55e858b006e 0x1c5c13384690712 0x99c28784691a92 0x16bc02e40098712))) (q (q (w 0x22e014825115d6 0x14a42b885d71285 0x2f7a0c4c71f0b16 0x1d5c2fd8723121e) (w 0xa438782190e26 0x160c0c5800a8417 0x62451c805d0116 0x1c641c4802904a2)) (q (w 0x74438685670812 0x82c1338abd0a52 0x3a005c0090e3e 0x12c1df8c37013a) (w 0x11140d28a5d005a 0xa412885f917b6 0x2a025c52903a2 0x1c64389804b1662)))))) (q (q (q (q (q (w 0x1ba4577400b8012 0x2c453871703a2 0x1c62004c0090e32 0x1c4c01b85fb0926) (w 0x10ca005c0090e2a 0x2c391871510ba 0x133c13340098012 0xde17683508017)) (q (w 0x1c52025c96f1319 0x2c5c49a8d47073e 0x1c7c315823f140a 0x2c391870d1306) (w 0x99c55e858b0a52 0x9442fe828d0bf6 0x2418b81d10052 0x184c30a87bc80bb))) (q (q (w 0x2de41338abd00ba 0xa412885fd051a 0x1c8c004831703a2 0x2e9202ec5290016) (w 0x160c4428aad047e 0x9442fe828d00ba 0x2418b81d10052 0x26294800b0e46)) (q (w 0x111c562823b0c59 0x25bc1d5400b8c26 0x182c1bc402986f6 0x22e08b815a80bb) (w 0x27616586ef0c45 0xe1c21880f50a2d 0x1c3a07ac4f70b66 0xcd4422415b8512)))) (q (q (q (w 0x152c5b183ae8313 0xc5c631418b869a 0xa1c38741a58bf2 0x24278866883a3) (w 0x8be4fb85c88417 0x249a11dc56d0eb9 0x271c387423f86ae 0x99e409870e8493)) (q (w 0x152c24a8b630a35 0x139c17982ce850f 0x254c4d984051906 0x19746444289979e) (w 0xcbe2138518851b 0xcd62bb8c371559 0x17fa1a8c50b0e95 0x1c3a1acc3b90a02))) (q (q (w 0x179c04e42298452 0x40c0d0808486f3 0x40e2ca822e810b 0x244a117c19b0965) (w 0x14941938a830322 0x100c1cd437b857a 0x25423a4381878a 0x19540db81c5093e)) (q (w 0x364641838f0722 0x15a42ca83430206 0x15c02a83e70c0a 0x71426b82ce838b) (w 0x25461341c587ce 0x78434a86910cb6 0x10dc1b98473071e 0x71421f84e508e2))))) (q (q (q (q (w 0x71602b80550c0a 0x1c3a123c2470e1d 0x1ee4387424b8496 0x9f613e870e86e7) (w 0x1c3a16bc2d70e1d 0x93c387424d849a 0x2f611880bc849f 0x1c3a05cc0b90e1d)) (q (w 0x2ec38742418482 0x90e121870e8177 0x1c3a142c2850e1d 0x894387427b84f6) (w 0x89e113870e844b 0x1c3a16ac2d50e1d 0x4c4387412d825a 0xa5611882948263))) (q (q (w 0x4d2148c2310521 0x230c38741358462 0xe46443870e871f 0x1c3a1cdc5490e1d) (w 0x2364387439f9336 0xefe43e870e876b 0x1c3a1e5c99d0e1d 0x25cc38743f3930a)) (q (w 0xb8e11882e2883f 0x1c3a21bc9f10e1d 0xf9438744518fc6 0x1166534870e87cb) (w 0x1c3a23acb430e1d 0x4ac38744799092 0x11ee462870e8257 0x1c3a23ecc730e1d)))) (q (q (q (w 0x36c38740818102 0x120e5b9870e81b7 0x1c3a249c6d30e1d 0x285438744998f5a) (w 0x3de11880f68937 0x1c3a184c3090e1d 0x8c436c416f82de 0x145e2ba870e895f)) (q (w 0x1c3a28dc57d0e1d 0x20ac387446388c6 0x5c60b8870e8a4b 0x2c020d6c1ad0e1d) (w 0x2ac438742318462 0xaa6154870e8a4f 0x1c3a099c1330e1d 0x81c38745498c36))) (q (q (w 0x29e053870e840f 0x1c3a216c42d0e1d 0xac467d400b8016 0x159e2b1830e8a9b) (w 0x31d22b8c11d0471 0x1714253829913ee 0x254c4d98c4b17f6 0x3d214cc6051906)) (q (w 0x17da07ac2c3091e 0x1f22bac619044e 0x212a2bec489088a 0x11423c81ad0be2) (w 0x11623183a5075e 0x2ad422482310cdd 0xeb20c5cac10316 0x135c4d987bb0986)))))))) (q (q (q (q (q (q (q (w 0x2d241688476874b 0xeb65a989b285a3 0xb2c0b481951895 0xb6441243af823a) (w 0x161e06f87108b07 0x3cc1dd459d8e36 0x3ce24781af12a2 0xbcc389859d0e45)) (q (w 0x154c61b41af85de 0x11142448bc515ce 0x16760e78b7e8aa7 0x15ca2d9c11d19e9) (w 0x163459645738792 0x6fc43745b78812 0x88406441bb8376 0x281c4298261007a))) (q (q (w 0xd14336813f0abe 0x31ba01ec2ed0d22 0x5ba1a2c1810ae6 0x18ec36d416f822e) (w 0x8d408e811f0bca 0x10644f445738472 0x112401680bc8833 0xd3422f84670be2)) (q (w 0xeec20b86ec805b 0xb4231800e817b 0x108c0884417869a 0x17c422840bd817a) (w 0x2f420b41118936 0xb60168111069a 0xb60168447120d 0x122c1a780110e31)))) (q (q (q (w 0xb424a871b005a 0x114c1c48302817b 0x1062016c02d017a 0x9e413a411180c2) (w 0x24f421b427982e2 0x116405c800e8607 0x2f44b5441793e6 0xa3614683208833)) (q (w 0x1712211c65f130d 0xaf40f282330336 0xfe01f8be68337 0xc7a21bc2b31479) (w 0x6760f285c5033a 0x167c1f586f30775 0x11260c8885483cb 0x170a1a5c4090695))) (q (q (w 0x201c13a445187fe 0x31aa22cc31704a2 0xf5c1c2443d887a 0x324a1c2c491126e) (w 0x40e2c681031786 0x2d456c85e70a7d 0x146428381dc87af 0x319a0eec5ed08fe)) (q (w 0x117e45f898b07c6 0x6c64fb81b11925 0xf661ec8c791951 0xe1600483b90709) (w 0x121a1dcc5991365 0x1f72226c44d019e 0x2cea01dc86f0076 0x13e407944679912))))) (q (q (q (q (w 0x338454687f281e7 0x143c11e84950166 0x126c05980f28937 0x12bc24240f38a1e) (w 0x122428c846107d2 0x1c6427a83d3088a 0x126e5aa87210022 0xb2426084d3104d)) (q (w 0x1b3c260ccfb0572 0xf1c39283d50432 0x1302269c49b0e2e 0x154409b825b035e) (w 0x86430f850f0a52 0x134c38e837d07aa 0x8f438b83c70e4a 0x1ec38f425b8936))) (q (q (w 0x96c2ae85630e3a 0x126c0798715047a 0x96e57c872081e7 0x3ce079849b047a) (w 0x111424481e300f9 0xf1e05a871680fb 0x4438c80f300f9 0x1c8424b86ea80fb)) (q (w 0xede03e80f3076e 0x338203ec07d0e41 0x1f44998497065a 0xedc1dd86130c56) (w 0x1534574407d81e6 0xeea196c07d0e2e 0x1c5c2a6832d02f2 0x248203ec07d01e6)))) (q (q (q (w 0x27fa079c07d05b2 0xcdc0fd80a109fa 0xb6431780f305f2 0x45c24983e50c26) (w 0x1f416c882500fa 0x1c840ad893280fb 0xbac3ba40a1847a 0x23c15787dd0d06)) (q (w 0x25f2002c219000a 0x3ce09282590882 0x49617986a510dd 0x1c4c38f88ad0e45) (w 0x7ee2e688ee82f3 0x320c63382ef17a1 0x22d42c68b0d12e2 0x173438e432d8c0a))) (q (q (w 0x16ec0fd832d076f 0x34aa0fdc7130e4a 0x1b2c33043d588be 0x139c1f043e58d86) (w 0xf921f0c3db0b2e 0xf8435f828d0212 0xa741638371099e 0x2f438a855d06c6)) (q (w 0x1c7438f871308a6 0x1c5a05ec7230b9a 0x7ec05e828d88b6 0x8f205ec7250e46) (w 0x2f623480bd0022 0x22fa0fdc87108cd 0x129c04f8c4b0792 0x1eec4d982c50b2e)))))) (q (q (q (q (q (w 0x181417f871305ca 0x117e1638214813f 0x2f8438644938e26 0xb9404f84928937) (w 0x28c1db409f85fe 0xb9404f89b30b1a 0x1c3204fc2ff0e26 0xc4c39243b78906)) (q (w 0x272c5ee409f813e 0x86c10e811f0ae6 0x158411a82390bca 0x1bf44cc8c1e8907) (w 0xbb405144938e3e 0x177c1c584568983 0x1bfa22bc2ed19a6 0x1542269c2f30952))) (q (q (w 0x1c32283c54f1192 0x44c19c412d825a 0x103466c453f93a2 0x5f60be870c8a9b) (w 0x92a0b8c1710605 0x159400342298452 0xc0e26b8bb48497 0x1c21bfc41906fd)) (q (w 0x1a038c58d06c6 0x155c00344198abe 0x171e2b08c408ae7 0xd0a2ebc8f11199) (w 0xf0c19145f1835e 0x17de13e89328787 0x89412482e11571 0x33845e98af28bff)))) (q (q (q (w 0x10fc50783028c2b 0x1c544be87c50bc6 0xdfc30a871b092a 0x1c5c09585f70e42) (w 0x3c08486fd08b6 0x35406880cb0e32 0x1c7431881070182 0x43438d8cad0e46)) (q (w 0x11f465982768607 0x89427f83130606 0xc0e086871b020e 0x1c6a1bfc0770c1d) (w 0x1734181447d821a 0x2f605e87188607 0x2f41e789a70769 0x11f41818317044a))) (q (q (w 0x24cc4d343b581ce 0x11f41da87210722 0xed6068837301a2 0x1c8c1df8131071d) (w 0xfcc1b980e7013e 0xc0c18b80bd01aa 0x1244300894a8263 0xdce00480d5101a)) (q (w 0x9cc1f98b9702c1 0x1682139c009044a 0x212050c0a10256 0x3e407d806f0046) (w 0xb8407380db01fa 0x284499823d0bfe 0x9cc065800f0492 0x89408486fd06e6))))) (q (q (q (q (w 0xed423e8107062e 0x8e09887210012 0x35413b837f0209 0x9ec08382250b9a) (w 0x9f439080bd09f2 0x11f418b83030046 0x315a037c1090dfa 0xb945af871f01da)) (q (w 0x13e413d870d00de 0xc0c05e81090dfa 0x9f4390847d062e 0x2432140238046) (w 0xce55f803280df 0x6c2042c4bf08a9 0x181407840a1836a 0x36e1b483e0817b))) (q (q (w 0x14a076c11f0db9 0x12540c540538aba 0x3e6100870c81e3 0x1c3207dc2030e19) (w 0x83c38640fd840a 0x4c6141870c8257 0x1c320c5c27f0e19 0x7e438641b1850a)) (q (w 0x17e02f870c836b 0x1c320fcc27b0e19 0x53c386414d829a 0x5460a8870c829f) (w 0x1c320abc1570e19 0x4a4386415582aa 0x4be097870c8253 0x1c32032c0650e19)))) (q (q (q (w 0x54c386417382e6 0x56e0ad870c82a7 0x1c320bac1750e19 0x5dc386417b82f6) (w 0x57e0b2815e82ef 0x4d20b0c16502c1 0x59414a413582ca 0x5960b282908403)) (q (w 0x80e16585b31895 0x4d2102c12d0a61 0x6a6298852d0352 0x1542107c12b02f5) (w 0x72c0af424982aa 0x9ce24e85348397 0xce213dc15508b1 0x5da13fc12b0316))) (q (q (w 0x18e400742838252 0x83a012c02502e6 0x16b432441738316 0x6c4199420f862a) (w 0xa46004871c850b 0x6d607e81b50319 0xa562bc83530a69 0x62c1c1804d0d55)) (q (w 0x176a026c24919ae 0x109c2bc82e18256 0xc5603a81608607 0x191a1a9c58f08a1) (w 0x1c8a1b4c6490a3a 0x69c11a41998332 0x1a3415d821b18be 0x4bc0ba41a78cf2))))))) (q (q (q (q (w 0x54c06b827486e7 0xe0e15e8c7686ff 0x73c1f6804b0489 0x12e1bb8b7f0a52) (w 0x2aca0e7c89d0f31 0x4bc47b42459526 0x2b1c257438f8a52 0x136409b8a4c876b)) (q (w 0x1e62c6898f00f2 0xf8624283f50209 0x109e54a8a2f129d 0x1e2228cc450c19) (w 0x1114122407981aa 0x9d40a6818c848b 0x116637b830b0456 0x2aea1e0c3c11769))) (q (q (w 0x12760c7811d03be 0x108a23ac12d08e9 0xbac10c82a10076 0x5ee0aa817a8543) (w 0x6f2106c20d001d 0x28f200fc01f003a 0x16fc1d944238576 0xece339856d18be)) (q (w 0x1b0c0008665198d 0x3ca1d9c56d0766 0x55449a40f384a6 0x9bc0d0817484a7) (w 0xbbe17783b88343 0x88a1a0c9e50681 0xc1c142422387d2 0xee653b83ba850b)))) (q (q (w 0xd8c33a84d90b8d 0x15dc561882487d3 0x285c123451d83fa 0x65a123c2d90362) (w 0x2b6c24c419782a2 0x154609f88d28933 0x14b457d8b9d1735 0x1f4c15285eb036a)) (w 0x152c577104a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,252559415088166876883751968787),(3,66527433515093),(4,2040039),(5,76473265994280010949894196),(8,139102516093015),(11,257522661221307970811783872528),(12,1080995317645107374),(15,37936842579973),(16,9408920463562660888759),(17,100609676443681),(18,64986515060305552884154408),(20,8523413694330344865927),(21,314470925711986937148620578848),(22,16174981321),(23,1040455768535539844),(25,8486515704233505497222),(27,4686035980413466746921),(29,34088551882759),(30,1416262035383727805107925148599386072104140841),(31,21460573363691889757585447),(32,855785096552194183),(34,7969952820925855989812),(36,5172608729973542731650409788752004),(37,76775645023134608787054738),(38,4685796232026425168583139261775912),(39,7969930299079092658311),(41,2576175541247685173355517024067628),(45,32989040254995),(46,38387933104204405648506956),(47,79723788034088),(50,110510113595432),(51,896276805966422054),(52,1013416031312281672),(54,35738154827797),(55,9408965514404019552462),(56,3732416491514292774933750411354185),(57,16979255381),(60,534855083523314612758058434663),(61,132506655056079),(62,139103321989175),(63,113260906021007),(64,106115287662644),(65,140203907670182),(66,6107619413),(67,69827377856577),(68,3691421729),(69,123709555400897),(73,571992890965155888),(75,126457259958377),(76,1139534965237276850),(78,563017027187785773),(79,12819292285),(80,572014334193311791),(81,4686036000755103023157),(82,1040455773166428295),(83,959370085729984564),(86,2576135916889267167259876921819180),(89,12953329760),(91,3173222820734921252885),(92,117107988783156),(93,117107988668468),(94,572025876515356719),(95,9372026980363782176934),(99,1080990367828877417),(108,980486898678163469707078221865),(109,572025879065714767),(110,648580473110831136),(111,139103321989303),(112,968378385838825650),(115,12819292332),(116,7933050320630641516710),(118,215419098289421144135301373970),(120,123709353959477),(121,2089303612808252278287980057387012),(122,77078356133924276428005577),(123,139095066730549),(124,106114751766568),(125,97318390079528),(126,132503030833192),(129,4685981958661636489263),(135,4685981958108659130390),(136,7969925795479465107591),(146,572024226576769071),(147,131954818097257),(148,11611185192),(149,132504104607784),(150,11073388584),(151,11074052136),(152,136901614297128),(153,72846562344937013403631668),(154,774709854475821097),(156,3837170492802037260324),(158,7121298999747529670705),(162,4058752127207096115207),(163,3837138962656239099909),(164,4612037340980972666884),(165,468430991934496847),(166,100617059360808),(167,96218475716648),(168,127005338427432),(169,100616522227752),(170,127005875298344),(171,127004801294376),(172,563012080190693408),(173,136901613223976),(175,819750800901324841),(176,1035923583015108649),(177,1035927981531652233),(178,1116994424627699753),(183,1085491218207932468),(184,968380035038740532),(185,8892199938872541511720),(186,828759099600830504),(187,792724804889280552),(188,9298239982616856305696),(189,8523224525002375233576),(190,828759099466383400),(193,118210453495860),(194,220455974060076),(196,4612068860133869264916),(197,106115288719400),(203,1085494518957334568),(204,68177841807444),(205,34156213156219589218418733),(206,4169459613796336648237),(207,34155733477830425617817632),(208,57128534202866953104949288),(210,16711688232),(211,14499703821029274386472),(212,1017921276784058409),(213,132503634845841),(214,1017930623573082164),(215,572025328839942191),(216,106115287646248),(217,33249297426088228964261943),(218,132503634845736),(219,468430990793498671),(220,30239925592079),(221,61026586763311),(222,30240126828564),(224,38387453335714109019439118),(225,9408970011955728621740),(226,2576175541247758888266520236204041),(227,4685968447310448222249),(229,860287595594170409),(231,72543813750604074743832608),(232,136902151184436),(233,1085494518890553545),(234,16980516925),(238,75868581696523863687102679),(240,4612194969170645196841),(241,1139534415481471191),(242,1148550411634614478),(245,508950743257260049),(248,119687788433222472697184272),(249,2576145820408806596963043438116868),(250,3557064737),(251,1148541614736023735),(252,101717106917416),(253,14905541222040670158892),(254,139104395731121),(255,572019281593229374),(256,1116998273119723561),(257,38388006927186405009727496),(258,124257967702056),(259,7121298991499581726772),(260,572025875709927444),(261,1148554810285105371),(262,8707881133415689502854),(263,140203236507823),(264,4685981958661636341798),(265,572025876515315765),(266,38388006963242141405921340),(273,1085497266461532336),(274,12282388532),(275,12550823988),(276,828752501322965044),(279,38387859393793699971702821),(280,10000326709),(285,6571810230749138825169523169632326),(286,16980295892),(287,972895731307413637),(288,103916265185332),(289,101715899752500),(290,69521204589672051367919750),(291,1139516819603095592),(292,1040455772025577512),(293,544997683157966889),(294,846774597487591476),(295,846777896022474804),(297,127006882062376),(299,1013428127551529143),(301,15101255800),(305,68723839148049),(306,571995401465826033167269027893),(307,101709120962600),(308,274853519207739438184538759212),(309,1148544913673674942),(310,8191322751510859112615),(313,882795695441944636),(316,869295344537747508),(317,8523265061247782141992),(318,136901614297140),(319,8892199942721973256232),(320,391853303446970375),(321,792728653314195496),(322,9408708775685858426920),(323,1013431976244879520),(324,38388006967750141697253431),(325,136897251409992),(326,1736791),(327,1148544913740849359),(328,2039910),(329,562985690569449504),(330,132505447014564),(332,4686036006805437251688),(333,33539064520726),(334,57179772624966),(335,571990141984759834),(336,3210026235790281318447),(337,35737148137504),(338,9335137992516516249640),(340,1139534963693428788),(341,124258908332187),(342,563017031214342189),(343,88859811125191751070040070),(346,314474552415622775944287592494),(353,1148557008301646014),(354,563017027993190445),(359,314474553079719074496963362862),(360,8522967770889374326806),(362,139100906020916),(363,106115557072948),(364,139101174472756),(366,77077212210552893074104390),(367,140203907670151),(368,1085497266528591912),(369,138551150108725),(375,572025879065534511),(379,292763115857379348),(380,12953575596),(381,1148557009375207613),(382,9408807865323961450646),(385,1085491219013312552),(386,562979093835259945),(388,117110337478708),(389,140200551833772),(390,17114325164),(391,508963937396793361),(394,8486285992060509085737),(396,855785096552431751),(397,309521886228275892270311940129),(398,16980516901),(401,4575283464424686731308),(404,4685981958111478079561),(405,51682885427219),(406,38388006967746843095261249),(407,1085491220154351821),(408,572013783632502857),(410,9335137995815453892814),(413,508960088569323561),(415,7969930299079227113481),(416,9408979011455851372640),(417,572024230469156911),(418,1639378991356272693),(421,4464621033075992436809),(423,2064481),(424,140203907539116),(425,4169450606599632183369),(426,279803466603453438483109625929),(428,9408875425917187055816),(434,69825095983126),(436,1148544913472209068),(437,77076031231611611451564070),(438,274748717414916102),(439,807168341448901064183173947460),(440,6107619398),(441,828759099600576552),(442,8302007728900136337558),(444,563017029201076269),(445,562985691106353184),(447,7932955736791659372584),(448,508963937665490952),(449,508942496181952557),(450,1121520016971981000),(451,1148557009174143191),(453,4362584085),(454,1819489987813892140),(455,127007888285736),(456,828762946817654836),(459,572017630178107414),(461,16711606324),(462,432397796801888332),(463,1148524020133707828),(464,571987392802971689),(466,4686036001306939408446),(468,936859236700323973),(470,314474552969038610054706028588),(471,38388006927186405009727526),(473,11419241682131789795780449785863671153231011323922),(474,7969952822022011789365),(475,103366374359080),(476,1148557009375412430),(478,120411020501188),(479,139100905914420),(480,4649011904371877355598),(481,4575283467173465800748),(483,14227513365),(485,9408978992213794414644),(486,1787975784867209222),(487,123709488275639),(489,123709488275589),(490,21103969164388700815083983805457219628),(491,1139543202580668469),(492,4169459613798350053421),(493,69827377635407),(494,69827377619015),(495,38387896246746154290192452),(496,569519521424225362099119063190),(498,18611301549299293467516058235602255888),(499,572019280922140745),(500,77072858387118536748621865),(501,1148550411634614491),(503,14647178705423942434820),(504,8265105231898489978976),(505,828762948495392820),(506,126457260597391),(510,436900846203641888),(512,2292184663456304618860934349520912),(514,69826370822199),(515,1148541614467752086),(517,1085491219684466881),(520,572025879736623159),(521,140202833739969),(522,968380035039117478),(523,968391031362994228),(524,544992185599828009),(526,123709488177297),(527,1022420481855488052),(529,68723436593172),(530,4685981958111276490793),(531,534855082268683806469490794558),(532,110621398517234025747955790),(534,132506654711860),(535,67625804152854),(536,1148536666665394383),(537,1736829),(538,1135039062661013700),(539,35738087759892),(542,549493036313665555),(545,14757823148216879308818),(548,270246217769164845),(550,999917328065290387),(551,4464607518426269147177),(552,35893516918730857462395918892006711334),(554,8322211925),(555,4685968437415044980791),(556,9408668240540165390376),(557,712789),(559,4686036006255144214590),(561,972894630654926900),(563,14905541222040670273580),(570,828762946682650664),(572,117107988676660),(573,6936804524215376068660),(574,15032918049),(576,549710667369923768267649646695),(577,279805581411845898707698786324),(585,8855085734207045771305),(588,9408979011998358970423),(589,130857387352104),(590,455617248347758942659417579561),(591,36876001039406278252265522),(594,4169428067157797052452),(596,572025875844210733),(597,17114833087),(598,10256777048639016419346),(599,83023128199221),(600,1085494518420775118),(601,4686017992406793510960),(602,139105066508434),(603,139104396009660),(604,16711688375),(608,4686036000755102965813),(617,14905541237433698803765),(621,562985691240636452),(623,4612194960923569856553),(629,9408852906269715611783),(630,4649007398023202455628),(643,77077544414125840653402246),(648,1085491220154261664),(651,118761551192116),(653,8855504620655411175476),(654,139104396042433),(657,1085491219684565152),(658,959370087072161844),(659,959367887646138420),(661,3837386676579804192790),(668,110621398472192531379150926),(669,4464575975085928947734),(670,1017930077441392789),(671,869299194170900625),(676,828762947891413044),(677,123709756711113),(678,4169450606597618802705),(680,4058752127206357917737),(681,123709488275606),(682,122609976647877),(691,544997682218082321),(696,270245117720600596),(697,544997684231725141),(698,1148542163887808564),(702,1013429777355940046),(704,1753173),(705,139104395730996),(707,139103321989174),(718,9372026980363044241609),(720,2064596),(724,29140346839060),(728,252568181091784311385539313736),(730,118211795820727),(731,314470925970277394522982326313),(736,1085491219684565185),(739,3800452665382795665449),(742,15503646772),(744,1126021967331868859),(746,247727119650816006),(747,7969952822015904112693),(748,16980516990),(760,4686031508153813434415),(761,140203907473580),(769,455617247499208736162452267081),(772,9408924972110023557313),(774,4503229787092090940668270696914985),(786,572025878663061551),(788,999917328870719671),(793,9408924972110023606472),(794,1130507972356915350),(796,968375087236694163),(800,391851654649405462),(806,1076487319165960367),(807,2656412220204165152772),(808,216055242866692),(809,243207025469734916),(810,218254266122244),(811,1837537373148790860),(812,213858904293420),(813,222652312633348),(815,47832917008403),(817,1148557009375387855),(819,8892402629996791308464),(822,3252503),(824,4169450606598088564777),(826,77077211823232327721869353),(829,3252517),(830,631416519255919238044409389078),(831,16911966269),(832,666600918867165236),(834,3252519),(836,17114833118),(837,140204511576257),(838,216057927548972),(839,213861052039244),(840,217707194990636),(842,222105241501740),(843,224854020571180),(844,9408857406568660320428),(846,123314270987379752888311884),(847,3837386676580475330592),(848,119860794826897),(849,2361467000100808409132),(852,508966138500735024),(855,140202632503486),(856,3318085),(858,3187015),(859,314474552378625695109095997484),(860,3252551),(861,3318087),(862,8818548027131586863177),(863,222657145061452),(864,14647120165776485146642),(865,217709342736460),(866,26643054691),(867,1139543210029654036),(868,1148550411030290604),(870,16711753812),(871,4685941425712012869679),(874,3318111),(875,631406847849362325410199158806),(879,1085491219953017033),(882,572013781216280623),(888,968389382498730167),(889,132507124900045),(890,65289669010055925983150215),(892,69827377856565),(893,9408924975957911527607),(896,1753300),(898,1085473625350602804),(899,126458200227942),(922,117112150016204),(928,1787976884513071108),(929,9664471073),(932,1463705617251622956),(936,140204712976609),(939,140204712976577),(942,97926828689898649003040838),(947,571992889958408224),(950,132504910110884),(973,1116981226327769152),(985,463922444504809545),(989,69827377741886),(993,3837386676579804168214),(994,463922444504735766),(995,2576009637332894140240437096529924),(997,130857387319462),(998,572024230469492798),(1000,140203706269907),(1001,16980590833),(1006,34088551882774),(1007,17114833132),(1008,1013428127551529110),(1013,139104396042404),(1014,7711207437308577259537),(1018,17114833137),(1025,4464621033075656753200),(1027,101709120978984),(1028,1040449725718405270),(1032,1148541612990840974),(1034,118211795853513),(1038,563009331411722260),(1039,387322213545590788),(1040,1139543211977023664),(1041,139104999669869),(1043,3320765255823988736044),(1047,55617339886178502481190932),(1048,139104395829436),(1049,455617248347583299525170954260),(1054,139104396099792),(1056,1139534415481462938),(1064,136901613240372),(1065,571992890495352870),(1066,32989040255012),(1068,1017933926738911410),(1071,572010484829143110),(1072,508960090515644448),(1075,887266306565939270),(1076,38387195238940657437827113),(1077,35737685065760),(1079,34088551882790),(1080,222105711386670),(1090,139103389196452),(1093,1080932634408239145),(1094,968380035106267314),(1095,7121298997547969544253),(1096,1085491220154278048),(1098,571992890495377446),(1100,69822679752751),(1101,1736801),(1102,508942496047636512),(1103,16912228437),(1104,8892402620099441590445),(1105,132507124760749),(1107,16711868629),(1108,562985691710398496),(1109,122601385541654),(1111,140204578291884),(1112,4169401049959085973511),(1113,463901001746030614),(1114,563017031214440493),(1117,8523287566048020906046),(1118,572010483352567863),(1119,4132561614353581309996),(1125,631424986754742959875395158166),(1126,32989040254996),(1127,562985691240636436),(1128,4169432588350818664516),(1131,124258572673188),(1134,139104999669933),(1137,222105442885678),(1139,14905541230836763238432),(1143,131956831363177),(1144,118761551708181),(1151,68723168157716),(1152,572010484829044787),(1154,1085491220154351823),(1158,140203706269883),(1163,1017933376647291026),(1166,16711950537),(1167,8302007728900203405472),(1170,7969930299079092641925),(1172,4169459613796068098093),(1173,4058752127208035762198),(1178,15503769766),(1180,972895730300788883),(1181,972895730301067411),(1186,38387490413869084560539692),(1190,4058752127206894788649),(1191,4685981958661636407358),(1195,571985728915503451014106456151),(1196,1148541614467588280),(1197,106115490054289),(1199,4612068867280560570412),(1201,549710364953821236456986525734),(1203,9408708773487305965734),(1207,127008760733831),(1208,572025879736934494),(1214,463918595878494230),(1215,8818012098225100103718),(1221,4132561606655657492524),(1223,455617248347862551842549194846),(1224,4464575966839121977352),(1226,508942495712141344),(1228,131951059410985),(1235,14228299911),(1239,139101174472878),(1241,69827377872958),(1242,1076477972109123721),(1243,1080973869852729385),(1244,1148550411634589868),(1247,1080995317645164711),(1252,4169432588350818648072),(1256,106115355779217),(1257,69825498669118),(1261,106115690905654),(1266,140204712845505),(1267,3837386691973973729321),(1273,118211795820692),(1274,140204712976606),(1275,69827176046639),(1278,1040453574143418569),(1279,139104127500494),(1281,140204712902839),(1283,3837386676580274069545),(1288,1148550411634475184),(1296,118211795779732),(1299,572025876515348512),(1302,968378385771675814),(1304,972895723387936791),(1314,314465183056012789434441646124),(1315,1148550411030372524),(1317,571989591960469526),(1320,139104395690171),(1322,1148548762367148230),(1323,127007888842916),(1324,1824027674583752780),(1325,1783495277937418316),(1326,136903627808916),(1327,468430989786751023),(1329,999917328870326343),(1331,981902929958609095),(1335,122602056712224),(1336,4686035998007800373303),(1338,549710667369995835210221011076),(1340,463906499438460975),(1345,563017030878896181),(1346,1076486768202145926),(1347,436900845800923153),(1354,572019281996005438),(1355,16980517028),(1359,3837386689776091471910),(1365,15839584420),(1366,15839584452),(1375,14430150857),(1379,118761551708293),(1380,1148550411030347951),(1381,8892371075658784489622),(1384,1148555360108077278),(1386,1148550411231813822),(1387,35737685082132),(1389,46733606707253),(1391,140203706294462),(1399,2064469),(1400,4686022496006085025847),(1402,999917878962176135),(1403,1040453574143393927),(1404,16711950551),(1405,139104396001444),(1409,118761551593493),(1410,7969952814319322701874),(1411,35737819324436),(1413,1130525566757953671),(1414,572025879736934462),(1417,1139534964834541732),(1420,571992890830938160),(1424,68725181440053),(1425,571992890495352854),(1427,4169459613796873543697),(1428,1135039063399170237),(1430,4169459613797343305769),(1433,103908211408928),(1434,81917643251765),(1437,53330676531260),(1443,65289853509024612403519621),(1445,2089249138005804045390101610545156),(1446,1144046262788145329),(1447,1085491219885859022),(1448,2535603286540910613948541442342918),(1449,38386715538020300621275180),(1450,16711950549),(1455,132506252460177),(1456,508963937665491014),(1457,123709689569481),(1462,127008023060646),(1463,1764713253186827332293595865694212),(1464,131957436235919),(1471,130857387614409),(1473,1130525566690705558),(1475,1004372544080191591),(1487,123709488275604),(1492,10847144930335655264275),(1493,4058752127208774099017),(1495,527407190828243891917175726150),(1498,4649011904371877331020),(1499,47832447107091),(1501,68726725025851),(1503,9408852905719624155286),(1505,508963937866604583),(1506,123709488275652),(1507,140204511600833),(1509,1040455223477985427),(1512,38386900045993434027507756),(1513,123709689569425),(1515,855785096552529959),(1517,119311306784854),(1524,4169459613798484222000),(1526,16980394157),(1527,572013781216305199),(1528,999917878961954963),(1532,18135842874295424141901830),(1535,4169459609948582707241),(1537,1040455773166289031),(1539,100061262913589),(1540,9408965508355497320620),(1541,7969930299079091871753),(1542,963883583378350217),(1543,178674532204588),(1547,463904850171043881),(1548,3837386668332997222408),(1550,4058752127208035786803),(1561,38387232159450402621153321),(1563,119861063303365),(1565,4611978781543580901381),(1566,38387232159441056772317225),(1572,34156250045217882449068076),(1573,69827377856572),(1574,30829600855720029130375172),(1575,33249297426088229165522985),(1576,4058752127208505663561),(1579,508942496182009897),(1580,8302034750498370273430),(1583,68723436593188),(1584,572024229798355023),(1587,69826370871355),(1588,1013428127618637984),(1590,3837206520499544596488),(1591,68726724976693),(1597,508967238012370989),(1600,30829748429675369062522886),(1601,563012083211108429),(1602,468426593351049284),(1604,1819524072808636460),(1605,4685972948712528855103),(1606,982955826473883111824445194263),(1610,4685981958661636603942),(1611,222852783929048802568687697964),(1613,468430991934283783),(1616,4169432579004164341805),(1617,88253614212431009995194372),(1619,1835093),(1620,508963938873499696),(1622,140204712927415),(1626,1148555358832697527),(1628,572025877991931983),(1635,3837314620635906121735),(1638,1783487578738401321),(1641,572024230267854903),(1642,200119438647340),(1643,106115691372716),(1646,7121271975400583823510),(1649,1022421581367271590),(1654,16711688244),(1655,468400752277233669),(1656,8818399452329718177942),(1662,243207025671061508),(1663,69825297080375),(1670,382836208453361669),(1672,69277554573364),(1675,29140078370836),(1692,4685936901221664596009),(1695,4685981960860659482665),(1696,32988905766931),(1708,140203236188335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bea2bcc4f51209 0xc409a44b7896e 0x176a09acbed0063 0x70a07ec57b01fa) (w 0x70e2cf8a111146 0x16b40c6812911ad 0x1abc32486190776 0x81a2d6c5290c8e)) (q (w 0x185c1dd42078232 0x16ce27b8ad50c8e 0x162c06087d1177d 0x19d42a8826106b6) (w 0x1aa2a8c4f7027e 0x313c38a406b829e 0x1dc18a414f8e3a 0x4a42bd8aaa862b))) (q (q (w 0xa1e27f82868b7f 0x16162c281290a5d 0x176e28583131195 0x7e40a980d70a91) (w 0xf2e1e583b681af 0x8628583130041 0x131c3be45f78e22 0x17fc00387168bff)) (q (w 0xfc4063823d0e46 0xf2a1f8c0c70bee 0x64c65043cb83f2 0x18bc1738b328bff) (w 0xf642e1856b0646 0x265425384ed07c6 0x102400384c510c2 0x31c1f886310e46)))) (q (q (q (w 0x1c54263871f08fa 0x11fa1ecc7130e2e 0x19242f68b0b150a 0xf6438d43f18c8e) (w 0x198c1ac83b887b3 0x17e425183d90e32 0xd6604b889f000e 0xf643fa84cf0f0d)) (q (w 0x1c8a1acc71b06b2 0x2b6c1ac8711195a 0x18841a943b989aa 0xee61dc871286a7) (w 0x1c8c1e584990e21 0x325a1acc3b906b2 0xc7c2b781bf0b1e 0x6fe0f6854d164e))) (q (q (w 0x1c5c38984d506b1 0x2ed4195814886b3 0xa740df80170296 0x233442a801b06e2) (w 0x8ec2b78748837f 0x18ba195c40d0a9a 0xa9c42043b98afe 0xee42d383bb031a)) (q (w 0xb0c1c386631062 0xc1c28583f0854f 0xe1e1ac85f90946 0x1d6a1dcc5870e45) (w 0x18c44ed82c30042 0x1f439143cb89aa 0x2c840d8895887b3 0xd641c383cb07b2))))) (q (q (q (q (w 0xa9e17d82a68797 0x1c4418083030b65 0xbee1ac83870796 0xbec1538b210e45) (w 0xa9e1ac83870796 0xd6409582d70509 0x13dc1e58a47054e 0x6f2142c359070e)) (q (w 0x7c4e480150026 0xa161428716854f 0xa1438c8097000d 0x3f41a842858e2e) (w 0x13243c542d78856 0xc0626a879c85f7 0x16ec57780f50509 0xb5c38f40f5994e))) (q (q (w 0x3d665380f5050a 0x2bba142c0070e32 0x1c1c2ab878f0fea 0x1c5c14280f508b6) (w 0x1e5c2b9878a81eb 0xae402d8654850b 0x1a6202dc8270d86 0x14a42c2830b01d2)) (q (w 0x3a60aa89351ab2 0x2bba16bcc070e25 0x160416b80f501d2 0x3a43ab80f481d3) (w 0x1c62074c4d50e46 0x173438842d788aa 0x15d4107818c8607 0x22141dd85010896)))) (q (q (q (w 0x14a40968585051e 0x135439180f501d2 0x3a638d84c705ae 0x3d2107c4f713e9) (w 0x1c5c57780e90ea2 0x3d613585ac81d3 0x26e452a81b51141 0xfac2cf84ff121a)) (q (w 0xa3e1e88b28836b 0x61c1888cf11811 0x192c00c826c8617 0x142c185827504e2) (w 0x1d4c100831301aa 0xc5c07485f90992 0x227c03982fb0c22 0x1e6401082848033))) (q (q (w 0x6656d80190ea6 0x3041ad8b830c8d 0x305c459867505ca 0xa161b388b080e7) (w 0x3c22683a317e1 0x1fa030c06300c2 0xbf40828635062a 0x207a031c0d50bb6)) (q (w 0x15944598285054e 0xc041a0876280ff 0x18a00cc4c90032 0x13dc50140638626) (w 0x135400c87110e46 0x157c00c84f700e6 0x25643b2407381d2 0x843aa816515b6)))))) (q (q (q (q (q (w 0x6407485f900e6 0x860e681608033 0xe6200cc0190b01 0x1ce1ff805506c2) (w 0x17da0e6c7570ec5 0x2794389428595b6 0xa162638723050a 0xa141808adb0399)) (q (w 0x620e6c0190bee 0x135439181cd041e 0x1c7c074824b0e32 0x162c41185c48033) (w 0xc9415882e50c96 0x15940f4810d113a 0x142c38d861101d2 0x643188d110e46))) (q (q (w 0xda20e6c71b098e 0x8c0ac4285860e 0x56638887230e26 0x73427b806301d1) (w 0x6600c83030e22 0x1542031c9d10df9 0x135439182c305ca 0x6407485650e3a)) (q (w 0x89c42c4019839a 0xa141838206844f 0x641078aee840f 0xb0c33f4019839a) (w 0x7a444e832505ca 0x73400c81070e26 0x640e6811701d2 0x92c38c40198e3e)))) (q (q (q (w 0x1e3a074c0e90032 0x1c5c00c80e908b6 0x86409c85d48033 0x86023802081d3) (w 0x19c435483c108e5 0x22d42b785df0c0e 0x51c0b6404783d2 0x4e612c8c8c822f)) (q (w 0x51e2d087f50031 0x736110808f04bd 0x83e17282c30e45 0x20e04182df0395) (w 0x1d720e5c2190609 0x297c43842218d62 0x1c6c344834e8497 0xb0e23c8460850b))) (q (q (w 0x300a16fc4cf0e35 0x22fc63742fb82ae 0x83c3ee42fd8302 0xa1420380c10e22) (w 0x23c4467420f828e 0xa1424484450e26 0x83c388808b028e 0xb0c0a382850912)) (q (w 0xa14244844509d6 0xa140a383cf028e 0x30dc510408b8a16 0xa160168714841f) (w 0xeac03284af08c1 0x122c22283771012 0x296443040658692 0x4f609e85c88587))))) (q (q (q (q (w 0xc0617981bb0c7d 0x4f617286370279 0x5d20a6c14d135d 0x4ac0b980a5004a) (w 0x5aa012c5290316 0x2ffa0b5c0550282 0xf7a0b9c59503b6 0x47c45f86b1068e)) (q (w 0x31bc1a28c5f0dc6 0x12ec26586050302 0x1c742ac87148607 0x8c455f82448617) (w 0x29745638245895e 0x226c188c445091a 0x14b2189c7210012 0x1f4c2f58afb0062))) (q (q (w 0x2418840318aee 0x2d3c36f83848623 0x10c40ee806e862b 0x2410584f70a32) (w 0xc4438b406f8922 0x189c2f58bec83bb 0xafc0e780310afe 0x1d4c06a88328063)) (q (w 0x23343a98131119a 0x135415f87230062 0xc52018c0b508fa 0x13dc0378519120a) (w 0x2be4018406f8922 0x12a018c31303ba 0x1c820e7c3771276 0x15e41dd40318062)))) (q (q (q (w 0x11820eec32f03c6 0x229c44d41e3876a 0xb2c2b843118e36 0x17bc4df86448627) (w 0x192218ac27104ea 0xc44390432f96e2 0xd061c7800e8623 0x1d621a3c44515ee)) (q (w 0x247a06fc07d01be 0x8c42428a750f36 0x143c563846103c6 0x1e142448abf088a) (w 0x1da406f87af09aa 0x15f2118c3110062 0x1e141a4c4ef09ea 0x1da406f87af09aa))) (q (q (w 0xc618882310062 0xdf40078b4d06e5 0x92405286390a9e 0x13a2052c52902aa) (w 0x2be401840df86be 0x2f0c0e040318622 0x121a0dcc2f30372 0x53419941c1819a)) (q (w 0x35417f814d84ea 0x62c0a642318316 0xaec1658690829b 0x17d4010827685e7) (w 0xdd2010c3f50c52 0x772188c48f0fc2 0x4121a8c4890692 0xafc45e40218042))))))) (q (q (q (q (q (q (w 0x6960d2871286b3 0x5b2010c0d50041 0x3a050c13b0142 0xf3c388413b847e) (w 0x16345c38480847f 0x6960d2872086c3 0x58e0ba816302f9 0x153c0c385af0099)) (q (w 0x1362948155017e 0x9220c3c56b1555 0x9260c5815519c6 0x2a7a1b4c1551595) (w 0xd6c12943738ac2 0xdf62b08c1886eb 0x5f429780f90b11 0x8cc1b6823681f3))) (q (q (w 0x1c7c1948714846f 0xd661ac871086db 0x17f21b6c36d0e39 0x241b641318262) (w 0x1c8401887190e4a 0x29bc344436d8e36 0xe161b6871f0812 0x141428689ff0fbd)) (q (w 0xe1408687130d16 0x1c6c38a836d0c22 0x1b321b6c71b069e 0xdb61b687210992) (w 0x1c6a1c2c5df0c45 0xc1c197436d86da 0xcbe060881109fe 0x6ce2c681b31619)))) (q (q (q (w 0xdb43908b550519 0xeea146c0310e32 0x2152088c3bd0222 0x13843e2436d8246) (w 0xe8e174898a870f 0xeae56a85a50df5 0x1c84392813106b1 0x171c3884131834a)) (q (w 0x138414887130972 0xc438c87210e4a 0x8ac0d541a58262 0x3042c582770ba6) (w 0xdcc23b8c51026e 0x15dc15f8b3b05ca 0x2a1c37e83630ac2 0x1c74434871109c2))) (q (q (w 0x1c8401887190012 0xe1c38c41ab851a 0x30ec329422b8062 0xa440a083728523) (w 0x21a4270885f0882 0x8ac018871906c6 0xd8c0d587231202 0x4c439080090e3a)) (q (w 0x1c940188719034a 0x5063fa828c8263 0x15ec1fd88670a69 0x3f61b180fd0252) (w 0xd3a094c67d0c81 0xa32098c1310282 0x4c638b8131050a 0x4c438d8b550e41))))) (q (q (q (q (w 0xc42c041318e2e 0xb040c440318262 0x50614287168263 0xe40c8808d17f1) (w 0x272446885cb068e 0x14bc19e856b0aaa 0x1c6c20485290a62 0x1284093871f0e3a)) (q (w 0x46c10c83890bf2 0x118201cc03110aa 0x2a401c8719088a 0x312a01cc219046a) (w 0x23638e8725030e 0x6620c3c8550236 0x46c2298039011a 0xdba01cc03110aa))) (q (q (w 0x16542c982f30332 0x15ac19e86b50696 0x14bc29886770cf6 0x10242ff811b0246) (w 0x23638e85290062 0x114c04680ef0379 0x1c6c38f82a70e4a 0x2360188389024e)) (q (w 0x6e20c4c4cd0585 0xe20d2c2190376 0x226c38d4039811a 0x297c5f440398072) (w 0x236018855d0376 0x328a0c9c1931251 0x3bc348867b054e 0x1a4433d82a706da)))) (q (q (q (w 0x234202840918f6 0x1c7c38d87250b1a 0xe601880390aba 0x136026818b0149) (w 0x138c35d83c506dd 0x19c136402b8056 0x263c13a84d9026e 0x163417f888d01aa)) (q (w 0x255c06a871880cf 0x201c38982ff04f6 0x1c440aa87250e36 0x1384015408d8072) (w 0xae204886111ce 0x1c7c38e808d021a 0x1c941c481270e36 0x19c389408d8062))) (q (q (w 0x622033c711100e 0x19c6338695021a 0x1634081871918f6 0x1c94204808d0652) (w 0xe4093871f0e36 0x14fa01cc0310712 0x256c16982db05f2 0x288404d84b480cf)) (q (w 0x26bc0c6833d11ba 0x76c6368342811b 0xec266805a8137 0x7ac37e8113027a) (w 0x5cc46682b10bfe 0x218420484e309ba 0x1c4415385f902ca 0x292a02dc0310ad2)))))) (q (q (q (q (q (w 0x1ae424380d90182 0xcf4468836f06b6 0x111402d80a91442 0x137426c80f70e32) (w 0x15a4015871309c6 0x86401888610812 0x2a46a0402b8e22 0x2964510865511c6)) (q (w 0xcf402a805714b6 0xd6c4688399053a 0x218426c802b0c52 0x226c22281730812) (w 0x3dc38c80310ad2 0x1c44044802b8e46 0xaac04688d080b7 0x414080835b00ee))) (q (q (w 0x1de2948445090e 0xeec0fa811b1625 0x14a403b85030a12 0x1d0c38982ff020e) (w 0x15a444d871f0676 0x1c6c39180d50062 0x1c64015805b0072 0x1c6c392872301ee)) (q (w 0x133c38e871f0072 0x223c466402b8e36 0x1fc17281cd0226 0x1c440b28c17027e) (w 0x16dc38983290bf2 0x16345ff81d70ad2 0x59c0fa405b8062 0x8426c8c950a2a)))) (q (q (q (w 0x2ffc29b84090226 0xbfc1c483290e32 0x1c4c2c6849300b6 0x1c6c392802b0b6e) (w 0x1c7c01880390ad2 0xe658184228057 0x16e1b186d70f89 0x1c6403bc4cf0331)) (q (w 0xac00c84530116 0x1d7200cc71b0062 0x17454a402b86ba 0x6bc2f883ff0806) (w 0x8e202ec5630206 0x1fe01885a9045e 0x334c4a7860b01bd 0x150a044c58d05da))) (q (q (w 0x1fa01fc541007e 0x11ca03fc58d0326 0x2b7a046c43f094e 0xc1c07a40a5860e) (w 0x3ec14140d989fe 0x3402484470d32 0x141c6ac85ab181a 0x14a41c7849b04a6)) (q (w 0x2bdc007400d82aa 0x37e0ae83188093 0x251441381b71365 0x36c198829d0412) (w 0xc421183630aba 0x3d61ec83b881df 0xc00080c9055d 0x13602687108007))))) (q (q (q (q (w 0xb3424484450bad 0x18c4166818681f7 0x18c4026801901ea 0x1c92026c3890e3a) (w 0x1c7400c804d01b2 0x32a43058354809b 0x22642f881a50602 0x2334071832081b3)) (q (w 0x36464082b3053e 0x214c17683830076 0x193405f403b8432 0x14a424d8099110a) (w 0x8e410b811b02aa 0xafc018808b046a 0x1c7402687130e46 0xec38883cf078e))) (q (q (w 0xe2409380190a1e 0x1c9438f804d0e26 0xee01887190116 0xf3c38b80b50261) (w 0x1c9401d84c10e22 0x1c4c00c87190116 0x2b201dc031009a 0x22d4388856d06ea)) (q (w 0x130462580bd05d2 0x1c7c38e80a30c0a 0xec07b87230582 0x2dba04cc04d0e26) (w 0x2eec2c4818f000a 0x2aac298856b07a2 0xa8408d801b0a52 0x1c7410c88cf09b6)))) (q (q (q (w 0x1607b87230582 0x342c58b270df9 0x1c4438f83890936 0x1c5c04c8725000a) (w 0x1c4c01d846908b6 0xe24093871d009a 0x1b5404440058062 0xbb40cd8695152a)) (q (w 0x319c287821914f2 0x49c00c80f50e26 0x22c392858d0712 0x1438f80310e32) (w 0x17942f8803e801b 0x1fc56b858d0bc2 0x3d43898c670a1e 0x22c392858d024e))) (q (q (w 0x1c5c05a871f0062 0x640068711079e 0x361c480050e32 0xf341ce83531199) (w 0x51434880fb0e2e 0x143c10c86cf080a 0xab44b88c830032 0x16341c481270c0a)) (q (w 0xc438c808b0e4a 0xf3c2d0403b8e3e 0x187c01d803f8e22 0x1438c8019001a) (w 0x1c444038070801b 0xe2409381b3065a 0x1c7c2b9819906c6 0x1360068031000a)))))))) (q (q (q (q (q (q (q (w 0x64183832f00b5 0xc41c481270a6e 0x1c4c16081be80ff 0x642878c9b00fe) (w 0x6641b18389024e 0xc4002871f0ae6 0x1fe0268725001a 0xc542f784fb1969)) (q (w 0x201c02d80c104e2 0x49c29b80190e26 0x15cc0cc809f0712 0x3401880050e3e) (w 0x22602687250e22 0x108c11a8c491839 0x7401a8cfc8133 0x163c64283991256))) (q (q (w 0x761b18bb507fe 0x7462885bd175d 0xdc404c80a9003b 0xb741568a8316c2) (w 0x27c04482c109fe 0x64287807f0e22 0x1c5c1b18389024e 0x1438f85730332)) (q (w 0x134392800d0062 0x23c447f80f4800b 0x3042a9400d888a 0x86400687131646) (w 0x1224018808b0e4a 0x1c9415f8b18801b 0x1c4c0f480310116 0x1c7c002801901ea)))) (q (q (q (w 0x1364178c56806b 0x354002871f057e 0x17e40028201078e 0x6438983cf0062) (w 0x6407a80350e22 0x10ec0398b52806b 0x10f42f487c7095a 0x108c179866d0d8a)) (q (w 0x181415688cd037a 0x343426883a10432 0x196c039895e80ff 0x2bc05b84d305e2) (w 0x3438b8d0d00fe 0xe2409380190742 0x22c3928605055a 0xc40028719006a))) (q (q (w 0xd430f803f0e3e 0x127a006c0190e32 0x1104061803586ca 0x21542b6811f03e6) (w 0xb3430282191896 0x18c19c403f87ce 0xc1c5e385670c32 0x1c440b2803f0e4a)) (q (w 0x64002871f0bf2 0x3407b87230062 0x26c5e886b6807f 0x181415681c50702) (w 0x110401a40638062 0xcf4663814919fa 0x15ac2b685290a66 0x317c637811b023e))))) (q (q (q (q (w 0x1814031821b0846 0x1c7c1c4812707ce 0x3dc391871d000a 0x94418b8031001a) (w 0x6428780b3007e 0x7dc5e98412806b 0x159c37e80350e4a 0x1c7c28780b3007e)) (q (w 0xd60188019000a 0xb9c17580ab01d9 0x83201fc4db119e 0x8e42b580cb0236) (w 0x3ac160881d009a 0x14a401f871101be 0x8040bc84df05ca 0x1c7c2fc80350e26))) (q (q (w 0x3dc391871d000a 0xc4006845b0e2e 0x35424e8322801b 0x17e4100850f00ba) (w 0x34e438881e90966 0x1634596840318ce 0x3438c808b0e4a 0x3d43898389024e)) (q (w 0x1c7c01880050032 0xd42b98198806b 0xd6006871f0062 0x136437e81150041) (w 0x1c9404f89710ace 0x1c6401d808b0e22 0x1438f83890032 0xd4018800d0a6e)))) (q (q (q (w 0x1ecc1668b508043 0x2edc2c785dd0bc6 0xa0409f814f13ce 0x141c481270432) (w 0xc438f80350a6e 0xee006802106c6 0x24ac0db808f0765 0x3bc2c68b0d0532)) (q (w 0xc42b983e70662 0xdc400e403f86c6 0xb3424186230152 0x13fc16e82ad16c2) (w 0x1c5c1b180190a1e 0xfc392809f0ae6 0x1400680350042 0xc41c481270e3e))) (q (q (w 0x92002c03b0e22 0xec429c400d82aa 0x10a200cc6c10886 0xf241d1401d87b6) (w 0x9666b814c8043 0xd624483d30489 0x12f452c83fd0d7d 0xc091403b899a)) (q (w 0xbcc336867b0d0a 0x23343918605024a 0x140de811b0fd6 0x1c6404587250e3a) (w 0x3438882190062 0x1438e87190e26 0x46c3f587228007 0x140de84a9007f)))))) (q (q (q (q (q (w 0x1c4c00687110006 0x22c392871d000a 0xea001c0310e32 0x27dc34a404d821a) (w 0x2b5c435804d0bc2 0xc40458725021a 0xe241e782a480bb 0x17438d4063800a)) (q (w 0x28b202ec43700c6 0x27c11a8063842e 0x17439140738582 0x2c1c388815500e6) (w 0x17638c80030e3a 0x1411c8209007d 0x1c74001805d057a 0xc438c808b0e4a))) (q (q (w 0xfe3a1803a8007 0x1b142f480910031 0x63414b8691030a 0xf1c2dd84530b7e) (w 0xc09281a70dce 0x65c00687110432 0x147439186050a52 0x22c39280050e3a)) (q (w 0x6638980310e32 0x6428e84a90e45 0x14389800d0e22 0x1c6404587250e3a) (w 0x134233400d8062 0x17638d8019857e 0x1c640458725173e 0xc400680030152)))) (q (q (q (w 0x2f40104073878e 0xaf42248b188043 0x1c4406a836880ff 0xa044c18f00fe) (w 0x1c94006808900e6 0x1401887190116 0x26d43e540038e3a 0xbfc0bd826f0492)) (q (w 0x4ac388880702aa 0x741ca400d8e26 0x17a4157846d08d6 0x1b14000801f002a) (w 0x6f4211869116de 0x1a0c5d486e70432 0x63028125034e 0xf6c00f80130729))) (q (q (w 0x10a4348874107ba 0x18140928cff05a2 0x101426b8bd08027 0x400984e70b36) (w 0x181409281a70dce 0x3407b87230b76 0xe24002871d08d2 0x182438940018006)) (q (w 0xe24002871d08d2 0x12a400040138006 0xe2400680130e4a 0x1c8c234871d000a) (w 0xd02000c00301ee 0x63c1b480d10196 0xf2422d87171316 0x312c05e871105d2))))) (q (q (q (q (w 0x1c742dd84c10146 0x3dc39182c1000a 0x1c6a000c0030002 0x1c7400284cf036a) (w 0x1c9400180f70e46 0xac425b40018002 0x1c8c0de88cd0236 0x1f1c2ea4003800a)) (q (w 0x174c2c58145080a 0x142bb80ab0162 0x86439280010aba 0x86437280030062) (w 0x400287230256 0x1c6404587250e26 0x8c438840038062 0x4ac38c87230006))) (q (q (w 0x12001c0050e26 0x165c32b400d8b82 0xf341b38145053a 0x1a4434b800d0e2e) (w 0x1574045872517de 0x39414f400d8062 0x1c6c47f800d0576 0x1c640458725099e)) (q (w 0xc400080030e26 0xeec2dc8666801b 0x1224019856b0af2 0xb3438b82e31896) (w 0x133c38d8aef0666 0x22c39280010a6e 0x187c002812b0062 0x1c4417f880706fe)))) (q (q (q (w 0x1c64001800d0e26 0x22c02e87248007 0xd45cf400d8062 0x429b800d0027) (w 0x1c5c1eb8004801b 0x1c64391800d003b 0x144c513400d8006 0x318425d8a45104e)) (q (w 0xf3c38d401f8c0a 0x1c5c25f83d48067 0x84c388801f0066 0x181400fca830792) (w 0x16ec001800d05de 0x22c3928001000a 0x12001c0310e32 0xb2442a400d863a))) (q (q (w 0x35401240338006 0x1c8c00680330e22 0x4ac001818f0e32 0x3372006c0050e26) (w 0x9ca012c0cf045a 0x3c097817d004e 0x201c17f837f004a 0x3416584a90e22)) (q (w 0x1c9400287130256 0x63c01887190116 0xfbc2a2400d8006 0x28b463081370d86) (w 0x8cc10b85e10bca 0x12f405580b10322 0x43417b886b099a 0x39c018855d057a))))))) (q (q (q (q (q (q (w 0x14dc009871b031e 0x4001807f0e22 0xc40458725001a 0x96006801d0e32) (w 0x312c104819500d9 0x3415e80250e46 0x1c6404587250006 0x14c1d640038062)) (q (w 0xcc41b1829d01b6 0x9fa006c0310aba 0x201c17f86030166 0x664002800d0e22) (w 0x42ae8003000e 0x2fe2006c7130062 0xc1c02d80c3059a 0x1c0cc82191936))) (q (q (w 0xc4000855d0006 0x4dc4bf8644804b 0x30413882750bde 0x1c4440382ff00b6) (w 0xc0068725004a 0x1c4c01880010aba 0x1d741fd82e0801b 0x312c347856b0d5a)) (q (w 0x1406d829d0662 0x34165871306c6 0x42ae80070332 0x1eca012c0030062) (w 0x177c0a48bab07c6 0x274090829d0bba 0x86464d88550186 0xb2c018855d06c6)))) (q (q (q (w 0x1c444038458804f 0xc1c02d80c1004e 0x340c780250e4a 0x157400381990e26) (w 0x3600180310002 0xc7c32a810903e1 0x2d2c079865f1152 0x29e446784db0036)) (q (w 0xc42ae82191936 0x32241c5401b8582 0xa7419880ef0d7e 0xc42ae836301b6) (w 0xce0038076804b 0xc4000855d0006 0xeec2c586f2806b 0x1b2426c84f118a2))) (q (q (w 0x1c6c02ecad501fa 0x27c0128725006a 0x142dd801b0e22 0x157400180070332) (w 0x6e00680310002 0x96302837910bd 0x272036c0eb01dd 0xd8c10c8027085e)) (q (w 0x1c4404f805c804f 0x1c6c0368725004e 0x3400d837b006a 0x157400180070332) (w 0x600280310002 0x2ab2001c07b0669 0x14a43f58577026a 0x1c8c0008005001b))))) (q (q (q (q (w 0x9e38e84cf0037 0x111424481e30aa5 0x1c7400d861f0b42 0x1a52013c0270e36) (w 0x5941788067007e 0x17e41288c170742 0xc4000808b0e4a 0x1bc201ac719004e)) (q (w 0x83a01fc4450446 0x1b1a02ec7d30c26 0x17430980a9186e 0xd4388803f0fa6) (w 0x226c002857703fa 0x1c8c07a871b0e32 0x22c00c8724806b 0x4c00e40198062))) (q (q (w 0x9c29b80190e36 0x1c6439180350e26 0xc42b483028027 0x7626780128033) (w 0x7438d80b30a45 0x16843898719000a 0x7a00ec0130c3e 0x142dd801d05de)) (q (w 0x1c940098605004e 0x4e01887190116 0x18f409b84d912c5 0x1c4c06a82f5082a) (w 0x179432d86a70e22 0x2c405582170bc2 0x60468b80e9046e 0x4c08e816b02fe)))) (q (q (q (w 0x226c222808b0e4a 0x1c6401880010ad2 0x1c7438980f50e36 0x4dc031401d8036) (w 0xc7c0b4823305ca 0x34e40ef82bd0e22 0x15a438c808b0e4a 0x4009811d0062)) (q (w 0x6e00d871d003a 0x85c09b809f1459 0x72c18283af0e22 0x22c39280130036) (w 0xc400085690e32 0xf741ed83928027 0x130c55688bf067a 0x16ec37c856b0792))) (q (q (w 0x15a400980070332 0x1c7400280310002 0x141c486088037 0x313200ec01308d2) (w 0xebc10e805500ae 0x2740bf82030396 0x7439286050036 0x4c00381990e26)) (q (w 0x1c7401880010ad2 0x8540108c4a8037 0x42b48032803b 0x20a00fc0130062) (w 0x18cc20d826b0756 0xe2400f871b0043 0x438e8469000a 0x85c5eb401f8026)))))) (q (q (q (q (q (w 0x2741728711075e 0x181410a8037003a 0xb04100801f0e4a 0x16ec2fc801b062e) (w 0x4c0038199000a 0x6e01880010ad2 0x1c31280190d29 0x209a00cc0310ad2)) (q (w 0xf9417e80590142 0x640188569053a 0xcc406d829d0d7e 0xd8c0188569000e) (w 0x1d741b8869c8033 0x1acc1b18031000e 0x52c110401d8d2e 0xdc41a288bf0dc6))) (q (q (w 0x15a40038c6f053a 0x191200fc3630062 0x1c4431a8cb50d7a 0x3041b58137027e) (w 0x15a4009830700b6 0x9e00d80310002 0x80c012805907c9 0xcc406d829d0032)) (q (w 0xd8c0188569000e 0x7640db831e8033 0x7c14e801c804b 0x761b180310ad2) (w 0x874677865312f9 0xc140ef816b0bce 0x7408e83130396 0x9c38982c1004a)))) (q (q (q (w 0x6c1b180190e4a 0x15a400980070332 0xc400285bb0002 0x1a6c20781ee8003) (w 0xc8c34685c30b8a 0x140c03283ba800b 0x22ea009c9fd0a12 0x2254132813709b2)) (q (w 0x1424082401985da 0x6e5bf859d07f2 0x6a200ecbcb0095 0x7e52b8529124a) (w 0x9618285e10559 0x46c06a876d0621 0xf1c59082390e22 0x438a8abf0e2e))) (q (q (w 0xce166871f004f 0x438f84c70281 0xa12019c0330e36 0xcc38c40358002) (w 0x123c27c81dc8067 0xde39180010e2a 0xdc38d80351135 0xce38c871f0066)) (q (w 0x31a420e810701b9 0x1c5406a83110842 0x135407a87130002 0x1c5c1e388cd0e22) (w 0xd60008715157e 0x27ca01bc01311dd 0x226c2da8711166a 0x438a80350e36))))) (q (q (q (q (w 0xc201ac0330e32 0x1c640008715006e 0x1c5201bc0330b76 0x12009c0010026) (w 0x1c742c686cf099a 0x1c4410c80370026 0x1c9400087150b6a 0xcc01887190116)) (q (w 0x226c38980f50e36 0xb2438980f50e36 0xd416682b9057e 0x1c540168700800b) (w 0x11a407887008027 0x1438d80010e2a 0x11540cc4035899e 0xc40028035006f))) (q (q (w 0x9e1608026800b 0x20f412b81c90b71 0x9c391800d1042 0x1c7c034842b0e26) (w 0x22c00280010e2a 0xd8438e400d8062 0x1c54302809f039e 0x142b285bb0002)) (q (w 0x9e018808b0e4a 0x8040e780790e39 0x16ec2b2802701ea 0x123c00285f9001a) (w 0x1c9400087150e36 0x1c4a006c0310116 0x74c38e8d390816 0x1c9400280010e2a)))) (q (q (q (w 0x72013c0310116 0x28c44a6401d891e 0x1c742c684251166 0x9c38f8565003a) (w 0x123c392800d0e22 0x1400087150116 0x4c006c71b0062 0xd3400f40138002)) (q (w 0x1424a854b16c6 0x438a800d0e02 0x302c0db401f8e36 0x2c3419686a30136) (w 0x2d8c01285650c0a 0x1c7c1a680390a96 0x1438c80370026 0xc40068701092a))) (q (q (w 0x1c7438d80010e2a 0xa1c392401f803e 0x140bc8107003e 0x1c5438d87010022) (w 0xc400687190002 0x2cc14340138026 0x1c04009801f0e4a 0x3438d80010e2a)) (q (w 0x8641668b048027 0xdc24a834d0026 0x1c6c00687190e02 0x3601880010e2a) (w 0x13442d84013899e 0x10e4270855f1972 0x1c5c3928085000e 0xcc01b8285028e))))))))) (q (q (q (q (q (q (q (w 0xc400280010e3e 0xea40074007801a 0xfdc249844d00c2 0x16742c583ed02ba) (w 0x1c541bb8b7f16da 0x22c2dd800d0002 0x1401880070aca 0x1a845a3800e803f)) (q (w 0xef40888a671272 0x122c40a89f3069a 0x1c742c684931136 0x22c39285bb003e) (w 0x1c6400280070aca 0xc400680010e2a 0x34c172801a803f 0x124c0af886f0226))) (q (q (w 0x162c2d781370e26 0x2dfc5b6859d0032 0x34000871506ee 0x1c6404587250b76) (w 0x1401880070aca 0x226a00cc01f0e22 0x13641ad84850916 0x163421285470182)) (q (w 0x6438e813f1166 0x22c392801f0e22 0x3400087150e32 0x1401880070aca) (w 0x400980368003 0x70c56840018062 0x160f2841b09f6 0x1142003c10b0075)))) (q (q (q (w 0x1942006c2ed027e 0xf433581df022e 0xd9c10f80950192 0x30f42cc885304c2) (w 0x15a40e38597027e 0x4113401385da 0x65c1028c37031a 0x4294842d00f6)) (q (w 0x125421a80448033 0x6e0008529069a 0xba00fc229001d 0xf4459480f90a4a) (w 0x14a4555838f040a 0x9600081b1025a 0x13445e824b0649 0x1c4a013c2ed08fa))) (q (q (w 0x25c38e8027048e 0x4b41a880190e36 0x2afc38a808b0e4a 0x9e00080110e32) (w 0xbb41cb80c1084d 0x11f40cf402f8b1a 0x1c7c38d81ff13a6 0x22c392871305da)) (q (w 0x2bd2018c0110e32 0x2e7c24484790692 0x4438c84450062 0x1c20040318002) (w 0x40c2028c7b0d2a 0x1c72003c4090b1a 0x107c23c800705f6 0xb640d8871b049e))))) (q (q (q (q (w 0x49c018831701ea 0x1c9409680270e3e 0x1c6455f87150116 0x1e00087230022) (w 0x7e406b847908e9 0x4438c80070e22 0x682003c0010e46 0xedc0fc8225025a)) (q (w 0x2afc38a40278002 0xc00587ea8067 0xa2001c0010aee 0xd3420b848b0a52) (w 0x15942af89b70f42 0x1554024400b8002 0x5c2014c44506ae 0x160c38940358176))) (q (q (w 0x16ec001871d0026 0x404587250022 0x30426c8a628007 0x16340878425089e) (w 0x22c39284450e3a 0x70201bc0030e3e 0x23441ad80290aaa 0x245a01cc445067a)) (q (w 0x34c57b80ff0a06 0x11e408982f900ea 0xe41548a210172 0xc3c37e80370a52) (w 0x1114001871f0062 0xcca001c0010ad2 0xbfc0fe82d90102 0x7ea01bc0010e22)))) (q (q (q (w 0x8c3b3804d0546 0x22c39280370e26 0xde00080030e22 0x16dc38980350d01) (w 0x173438e80370e3e 0x15a439180030e22 0x22c39280070066 0xc438840038002)) (q (w 0x1c6c07a83cf06a2 0x4438c87230006 0x2f6c2fd40038e46 0x1e23480030e42) (w 0x2a5a008c0030e41 0x17f2018c001025a 0x1c4a019c00102b6 0x1c6c42881d110d2))) (q (q (w 0x2438e8b550bfa 0x4438c80010066 0x12ac3224007800e 0x7a41458bff0b16) (w 0x344430887f50e3e 0xcc38d80070e4a 0x445aa800308a6 0x2942001c0010e46)) (q (w 0xa003c00105aa 0xe9438e4011899e 0xd638c80030032 0x4401a84110e3d) (w 0xd6001871305da 0x58c0be811900d5 0x4ac291830902ea 0x6c455f812d0032)))))) (q (q (q (q (q (w 0x11e409d40198002 0x13e41f080d3019a 0x1c7458682e50166 0x122400c871f004a) (w 0x2afc01a80110e36 0x944001861f0e32 0x15ac04340198002 0x14c012c71d1556)) (q (w 0x181414289b3058a 0x41768003025a 0x1c7c5868024806b 0x1c8438982ed006a) (w 0x400c812d0006 0xd6000816e804b 0x152c24a8b630089 0x11ea01bc001069a))) (q (q (w 0xf4428d80f912de 0xe62948aab040a 0x49c144858d0e3a 0x1c6c01a871f006e) (w 0x940d88721099e 0xc30f812d0032 0x183422f40198002 0x1364267871b0912)) (q (w 0xbb400185bb0f76 0xbb4001888b0e32 0x15a4619845e804b 0xbb400185bb050a) (w 0xc6c38a403b804a 0x6c62b8325056a 0x1eec4d9871d0b2a 0x1c7c2b281e915e2)))) (q (q (q (w 0x94538871b0076 0x187c390871305da 0x9600c80030c0a 0x170401dc2df0005) (w 0x316438d403d8e32 0x2d4c12f84dd0182 0x15bc1ad83dd0bca 0x2534641854309b2)) (q (w 0x2c342c684250532 0x145c014403f827e 0x4438d8489178a 0x1c7c005803f0e3a) (w 0x40018719007a 0x281c64585448017 0x1c740a78363027e 0x1fb437e40118ad2))) (q (q (w 0x11945af851f067a 0x15a444885110e6a 0x13f427984b08053 0x173c22e8520807b) (w 0x90c19b8aab0a62 0xd401e80290482 0xbe4267871b0166 0xa140088529085a)) (q (w 0x40058003005a 0x15942c682888023 0x974235849e8053 0x139430282cf043e) (w 0x11bc14d81c4805b 0x15b45b083811896 0xf9c01487bb005a 0xb62b282890b2a))))) (q (q (q (q (w 0x5b42f486c51999 0x10fc1b2825904aa 0xbc40e28381059e 0xf9c1448595005a) (w 0xa438e801b0e2a 0x1c7c2b284cf0e36 0x94390800b0022 0xc302861f0032)) (q (w 0x2aac14785308017 0x409680030c3e 0x10c23c801e8023 0x4ac184817502fa) (w 0xe200cc001025a 0x6409680030c3e 0xd8c29d401f8002 0xa601b8714804b))) (q (q (w 0x1cd445785d10319 0x17cc27f8ac90776 0x1c7404b80fd061a 0xe240968295000a) (w 0x404587190052 0x8ec15b8c0e800b 0xcac18f85910ade 0x10340f68b270a9a)) (q (w 0x11c42de8384805b 0xb1c2618bb518a2 0xb400b840307fe 0x1c64287845306c6) (w 0x49c38f87250116 0x17c0bb40178712 0x68c0d686fd02ae 0xf442c480a70a9a)))) (q (q (q (w 0x2aac00882050ad6 0x49c00b871d0a52 0x4b430f80050e3e 0xc39280290712) (w 0x22ac09440058002 0x49c38e832f06c6 0x1c4c1338019003e 0xec0148389000a)) (q (w 0x2c392808b0e32 0x193a002c0010e42 0xd6c13187c3018a 0x26440288015074e) (w 0x1c5424a81e9094a 0x22c38c813f176e 0xcfc4c840118e4a 0x4643e1899906b6))) (q (q (w 0x443898287065e 0x1c744778b63027e 0x6c2a584950e3e 0x187c38a8285069a) (w 0x1c72008c7250006 0xe2438c802107d2 0x22d409c8690802b 0x29438981e905ce)) (q (w 0x281c2c585910bba 0xd8c012814f13ce 0x1c642b483890a6e 0x1ac401540178116) (w 0x19c41c682690ada 0x6617381e1165a 0x1b0c34886071169 0x11c04688268037))))))) (q (q (q (q (q (q (w 0x100c1ff801b0272 0x315c17582e70032 0x143c22981e9058e 0x22c38c80170ad2) (w 0x81a00cc7210e4a 0x1c7400c871309fe 0x1c7c18786fd002e 0xec0088569002a)) (q (w 0x1c84392808b000a 0x16000800b0006 0x11d423c8153004d 0x2e000871103f2) (w 0x1438c823f0075 0x5600287108023 0x13c02086f504f1 0x5640408527001e))) (q (q (w 0x125438f846316c6 0xa1404f834d0a96 0x2c001861f0e2a 0x209a007c001044a) (w 0x36c198829d144e 0xdaa00bc3630d3e 0x5c3928277026e 0x15a411280230526)) (q (w 0x1c1200bc001013e 0x1c94038871f0166 0x1c4c040839f0033 0x1c742b4850f002e) (w 0xf9200bc0010b9a 0x1c4c0ac826309ae 0x6e00085690c3e 0x6c04089670031)))) (q (q (q (w 0x178c21f8545026e 0x1f144be892b07c6 0x1c741b180170182 0xec287800f0ad2) (w 0x114c00a85cd044a 0x44002800b0006 0x17ec002c7210002 0x3e1b1852a8017)) (q (w 0x2c001849705bd 0x1644d8003800a 0x33b2005c0030e2d 0x412640118002) (w 0x5e0008224802b 0xe6a00cc0010721 0x41df401b8002 0x8600083f2803f))) (q (q (w 0x4ca012c0010b99 0x42a440278002 0xae000842c8053 0x9f2016c0010305) (w 0x410240358002 0xe6000812c806f 0x7e2011c0010045 0x41db403b8002)) (q (w 0xf617680928003 0xc639180310e3d 0x3424780130e29 0x3d457c87130e42) (w 0x14001871b047a 0xc400584550e46 0x342ec8722801b 0xc219400d8e3e))))) (q (q (q (q (w 0x1c6a006c00d0027 0x168c0c64031800a 0x1c74001802b004e 0x10cc3918577000e) (w 0x1c4438f800d0006 0x1c74477802e800f 0x1c2dd8713091e 0x170a006c03100fa)) (q (w 0x196420186e119aa 0x182c1af8143104e 0x6743e6894f0422 0x1c4c2c6840505da) (w 0x31c018807d0e2a 0x1c2dd8723001a 0x85c00a400d8e3a 0x4dc0a88853003e))) (q (q (w 0x1c4c22b858b0a9e 0x7401b853d067a 0x16ec001800d0a52 0x1f401c8631000e) (w 0x96c00580310e46 0xf2006c0130062 0x36006800703d2 0xc4391807d0e25)) (q (w 0x2a006c013001a 0x1c92006c00d0b02 0x563908003028e 0x9e019801d801a) (w 0x1c92015c05906f9 0xc4037800d801a 0x2f4c28f402f803a 0x7a401586fd022a)))) (q (q (q (w 0x3c197871309fe 0x247438e87150616 0x1c6c38c800d0416 0x9c00385bb000a) (w 0x1c44017801d0012 0x5c04f80e0800b 0x7a003c0050076 0xec39180d50042)) (q (w 0xb5c00380050002 0xf0a000c0130016 0x319c4018d3f0326 0x7a4011889d0ece) (w 0x163400080050ab6 0x79c5af86fc800f 0x754193400989f2 0x1400080230012))) (q (q (w 0x26018871f0e46 0x1401280070e39 0x4c00a80090e42 0x58400189a6800f) (w 0x35400c80290042 0x1c01a8001004a 0x1c82001c719000a 0x14012871d0832)) (q (w 0xc000c00b0002 0x1c4a001c0050036 0x140008719005a 0xc38940018006) (w 0xc00880008007 0x0 0x0 0x0)))))) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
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
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h78 h79 h114 h116 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1219,Z2019,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R Z375 u136 136),Z1427,(R Z2219 u123 123),Z3498⟩,⟨(R u79 Z773 79),Z1586,Z2420,Z3902⟩,⟨(R u21 Z1046 21),Z1811,Z2795,Z4117⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1251 57),Z2048,(R u46 Z3178 46)⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),(R Z2274 u76 76),Z3551⟩,⟨Z900,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2486 u128 128),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u85 Z1104 85),Z1851,Z2838,Z4150⟩⟩,⟨⟨(R u65 Z116 65),Z1326,(R u57 Z2080 57),Z3252⟩,⟨Z512,Z1513,(R u46 (R u14 Z2336 14) 46),Z3663⟩,⟨Z946,Z1727,(R (R Z2615 u59 59) u179 179),Z4035⟩,⟨(R Z1154 u151 151),(R u46 (R u37 Z1907 37) 46),Z2869,(R Z1154 u151 151)⟩⟩,⟨⟨Z174,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2166 u110 110) u122 122),Z3351⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1550 u78 78),Z2388,Z3810⟩,⟨(R Z985 u81 81),Z1772,Z2657,Z4069⟩,⟨Z1195,(R u37 Z1971 37),(R u57 Z2925 57),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1223,Z2028,(R u57 Z3112 57)⟩,⟨Z403,Z1435,Z2250,Z3505⟩,⟨(R u14 Z791 14),(R u79 Z1591 79),(R u79 Z2426 79),Z3915⟩,⟨(R u85 Z1062 85),Z1818,(R Z2803 u117 117),Z4123⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1271 121),Z2052,(R (R Z3206 u122 122) u128 128)⟩,⟨Z459,(R u85 Z1488 85),(R u46 (R u37 Z2281 37) 46),Z3612⟩,⟨(R u114 Z922 114),Z1633,(R u121 (R u114 Z2516 114) 121),Z4018⟩,⟨(R u85 Z1109 85),(R Z1867 u116 116),Z2842,Z4162⟩⟩,⟨⟨(R u65 Z127 65),(R Z1337 u122 122),(R u121 Z2100 121),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1517 14),(R u46 (R u14 Z2342 14) 46),Z3670⟩,⟨(R Z959 u17 17),Z1749,Z2636,Z4046⟩,⟨(R u85 Z1159 85),(R u46 (R u37 Z1913 37) 46),(R (R Z2884 u64 64) u184 184),(R u85 Z1159 85)⟩⟩,⟨⟨(R Z188 u76 76),Z1372,Z2170,Z3384⟩,⟨(R u14 Z683 14),Z1557,(R Z2404 u15 15),Z3821⟩,⟨(R (R Z1011 u28 28) u148 148),Z1782,Z2667,Z4076⟩,⟨Z1200,(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z1200⟩⟩⟩,⟨⟨⟨Z35,Z1228,Z2034,(R u121 Z3132 121)⟩,⟨(R u1 Z415 1),(R Z1444 u76 76),Z2255,Z3521⟩,⟨(R (R Z802 u12 12) u15 15),Z1597,(R u46 Z2437 46),(R (R Z3924 u12 12) u76 76)⟩,⟨(R u21 Z1077 21),Z1831,Z2813,Z4130⟩⟩,⟨⟨(R u65 Z71 65),Z1288,Z2057,Z3211⟩,⟨(R u14 Z476 14),Z1500,(R u101 Z2316 101),Z3639⟩,⟨(R u114 Z927 114),Z1653,(R (R (R u114 Z2591 114) u116 116) u122 122),Z4024⟩,⟨(R u21 Z1130 21),(R u37 Z1879 37),Z2852,Z4166⟩⟩,⟨⟨Z141,Z1341,(R Z2112 u97 97),Z3319⟩,⟨(R u79 Z555 79),Z1527,(R u46 Z2346 46),Z3703⟩,⟨Z969,(R u114 Z1754 114),(R (R Z2644 u116 116) u123 123),Z4053⟩,⟨(R u85 Z1170 85),(R u101 Z1937 101),(R (R Z2906 u116 116) u128 128),(R u85 Z1170 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1390 u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3430⟩,⟨(R (R u14 Z692 14) u142 142),Z1566,Z2411,Z3854⟩,⟨Z1017,Z1796,Z2769,Z4104⟩,⟨Z1205,(R u101 Z1995 101),(R u121 Z2942 121),Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u57 Z1239 57),Z2044,(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),(R u21 Z1449 21),Z2263,Z3545⟩,⟨Z823,Z1608,(R (R Z2482 u110 110) u128 128),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u21 Z1082 21),(R (R Z1843 u44 44) u164 164),Z2824,Z4137⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u57 Z2067 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z495,(R u14 Z1506 14),(R u46 Z2330 46),Z3645⟩,⟨Z941,(R Z1657 u128 128),Z2606,Z4031⟩,⟨(R u21 Z1141 21),(R u101 Z1895 101),(R Z2858 u117 117),(R u21 Z1141 21)⟩⟩,⟨⟨Z160,Z1358,Z2145,Z3323⟩,⟨(R Z562 u76 76),Z1539,Z2382,Z3767⟩,⟨Z980,(R Z1760 u97 97),Z2653,Z4062⟩,⟨Z1187,(R u37 Z1960 37),(R (R Z2910 u116 116) u128 128),Z1187⟩⟩,⟨⟨(R u79 Z343 79),Z1421,Z2197,Z3489⟩,⟨(R u79 Z762 79),(R u79 Z1582 79),(R u79 Z2415 79),Z3870⟩,⟨(R Z1039 u116 116),Z1800,(R u114 Z2791 114),Z4111⟩,⟨Z1215,(R u101 Z2000 101),Z3052,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1220,Z2023,Z3105⟩,⟨(R Z376 u136 136),Z1429,(R Z2220 u123 123),Z3500⟩,⟨(R u79 Z774 79),(R u79 Z1587 79),(R u79 Z2421 79),Z3906⟩,⟨(R u21 Z1050 21),(R Z1813 u97 97),(R u114 Z2796 114),Z4120⟩⟩,⟨⟨(R u65 Z63 65),(R Z1256 u17 17),Z2049,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R u85 Z1481 85),(R Z2275 u76 76),Z3560⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1630 u64 64) u160 160),(R (R Z2487 u110 110) u128 128),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1106 85),Z1853,Z2839,Z4151⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R Z2086 u33 33),(R (R Z3258 u123 123) u128 128)⟩,⟨Z528,(R u14 Z1514 14),(R u46 (R u14 Z2339 14) 46),Z3665⟩,⟨Z954,Z1730,(R (R Z2616 u59 59) u179 179),Z4038⟩,⟨(R u85 Z1156 85),(R u37 Z1908 37),(R (R Z2880 u64 64) u184 184),(R u85 Z1156 85)⟩⟩,⟨⟨Z180,Z1368,(R Z2167 u122 122),Z3352⟩,⟨(R u14 Z672 14),(R Z1551 u78 78),Z2390,Z3816⟩,⟨(R Z988 u81 81),Z1773,Z2664,Z4070⟩,⟨Z1196,(R u37 Z1972 37),(R u57 Z2926 57),Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1224,Z2029,(R u57 Z3117 57)⟩,⟨Z404,Z1438,Z2251,Z3506⟩,⟨(R u14 Z792 14),Z1592,(R u79 Z2427 79),Z3917⟩,⟨(R u85 Z1066 85),Z1819,Z2806,Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1274 121),Z2054,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u14 Z465 14),(R u85 Z1490 85),(R u46 (R u37 Z2284 37) 46),Z3613⟩,⟨Z923,Z1643,(R u114 Z2586 114),Z4019⟩,⟨(R u85 Z1110 85),(R Z1868 u116 116),Z2849,Z4163⟩⟩,⟨⟨(R u65 Z128 65),(R Z1338 u122 122),(R u121 Z2102 121),(R Z3263 u123 123)⟩,⟨(R u79 Z550 79),Z1518,(R u46 Z2343 46),Z3689⟩,⟨(R Z962 u17 17),(R u114 Z1750 114),Z2639,Z4048⟩,⟨(R u85 Z1166 85),(R u101 Z1932 101),(R (R Z2885 u64 64) u184 184),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z189 u76 76),Z1375,Z2183,Z3424⟩,⟨(R u46 (R u14 Z684 14) 46),Z1558,(R Z2406 u15 15),Z3823⟩,⟨(R (R Z1013 u28 28) u148 148),Z1785,Z2753,Z4077⟩,⟨Z1201,(R u101 Z1986 101),(R u121 Z2939 121),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1230,Z2035,(R u121 Z3137 121)⟩,⟨(R u1 Z417 1),(R Z1445 u76 76),Z2257,Z3522⟩,⟨(R u79 Z811 79),(R u79 Z1598 79),(R u46 Z2439 46),(R (R Z3925 u12 12) u76 76)⟩,⟨(R u21 Z1078 21),(R (R Z1839 u44 44) u164 164),Z2814,Z4131⟩⟩,⟨⟨Z88,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2058,Z3225⟩,⟨(R u14 Z477 14),Z1501,(R u101 Z2320 101),Z3641⟩,⟨(R u114 Z929 114),(R Z1654 u128 128),(R (R u114 Z2592 114) u122 122),Z4025⟩,⟨(R u21 Z1131 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2853 u117 117),(R u21 Z1131 21)⟩⟩,⟨⟨Z148,Z1352,Z2117,Z3320⟩,⟨(R u79 Z556 79),Z1530,(R u46 (R u14 Z2347 14) 46),Z3752⟩,⟨Z970,(R u114 Z1755 114),(R (R Z2645 u116 116) u123 123),Z4056⟩,⟨(R u85 Z1171 85),(R u101 Z1938 101),(R (R Z2907 u116 116) u128 128),(R u85 Z1171 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1391 u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u79 Z751 79),Z1571,(R u79 Z2412 79),Z3865⟩,⟨Z1029,Z1797,(R (R Z2776 u50 50) u53 53),Z4105⟩,⟨Z1206,(R u101 Z1996 101),(R u121 Z2943 121),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1242 57),Z2045,(R u121 Z3150 121)⟩,⟨(R u65 Z437 65),(R u21 Z1452 21),Z2266,Z3546⟩,⟨Z883,Z1620,(R Z2483 u110 110),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R (R Z1844 u44 44) u164 164),(R Z2829 u53 53),Z4138⟩⟩,⟨⟨(R u1 Z102 1),Z1319,(R u57 Z2070 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1507,(R u46 Z2332 46),Z3649⟩,⟨Z943,(R Z1658 u128 128),Z2607,Z4032⟩,⟨(R u21 Z1142 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2859,(R u21 Z1142 21)⟩⟩,⟨⟨(R Z162 u12 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2152,Z3325⟩,⟨(R (R Z644 u5 5) u15 15),Z1541,Z2383,Z3769⟩,⟨Z981,Z1765,Z2654,Z4063⟩,⟨Z1189,(R u37 Z1961 37),(R (R Z2911 u116 116) u128 128),Z1189⟩⟩,⟨⟨Z345,Z1422,Z2201,Z3491⟩,⟨(R u79 Z767 79),Z1583,Z2416,Z3871⟩,⟨(R Z1040 u116 116),Z1801,(R u114 Z2792 114),Z4113⟩,⟨Z1216,Z2011,(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1221,Z2024,(R u57 Z3106 57)⟩,⟨Z400,Z1431,(R Z2221 u123 123),Z3501⟩,⟨(R u79 Z775 79),Z1588,(R u79 Z2424 79),Z3907⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1814 u97 97),(R u114 Z2797 114),Z4121⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1265 121),Z2050,Z3193⟩,⟨(R u65 Z450 65),(R u85 Z1482 85),Z2276,Z3608⟩,⟨(R (R Z908 u17 17) u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u85 Z1107 85),(R Z1865 u116 116),Z2840,Z4152⟩⟩,⟨⟨(R u65 Z118 65),Z1331,(R u121 Z2093 121),(R (R Z3259 u123 123) u128 128)⟩,⟨Z532,Z1515,(R u46 Z2340 46),Z3666⟩,⟨Z956,(R (R Z1735 u33 33) u50 50),(R (R Z2618 u59 59) u179 179),Z4041⟩,⟨(R u85 Z1157 85),(R u46 (R u37 Z1910 37) 46),(R (R Z2881 u64 64) u184 184),(R u85 Z1157 85)⟩⟩,⟨⟨Z183,Z1369,(R (R Z2168 u110 110) u122 122),Z3359⟩,⟨(R u46 (R u14 Z678 14) 46),Z1553,Z2394,Z3817⟩,⟨Z989,Z1774,Z2665,Z4072⟩,⟨Z1197,(R u37 Z1974 37),(R u57 Z2927 57),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1225,Z2030,(R u57 Z3118 57)⟩,⟨Z406,(R Z1441 u76 76),Z2252,Z3517⟩,⟨(R u14 Z793 14),(R u79 Z1595 79),(R u79 Z2428 79),(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1822,Z2811,Z4126⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1277 121),Z2055,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u14 Z466 14),(R u85 Z1493 85),(R u37 Z2287 37),Z3632⟩,⟨(R u114 Z924 114),Z1644,(R (R (R u114 Z2588 114) u116 116) u122 122),Z4022⟩,⟨(R u85 Z1111 85),(R Z1869 u116 116),Z2850,Z4164⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R u121 Z2106 121),Z3317⟩,⟨(R u79 Z551 79),(R u14 Z1519 14),(R u46 (R u14 Z2344 14) 46),Z3690⟩,⟨Z967,(R u114 Z1752 114),(R (R Z2641 u116 116) u123 123),Z4049⟩,⟨(R u85 Z1167 85),(R u101 Z1934 101),Z2888,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1381,Z2185,Z3425⟩,⟨(R u46 (R u14 Z687 14) 46),Z1560,(R Z2408 u15 15),Z3824⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z1788 u33 33),Z2767,Z4078⟩,⟨Z1202,(R u101 Z1987 101),(R u121 Z2940 121),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1231,Z2042,(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R Z1446 u76 76),Z2260,Z3524⟩,⟨(R u79 Z812 79),(R u79 Z1599 79),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3928 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),(R (R Z1840 u44 44) u164 164),Z2815,Z4132⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2060,Z3227⟩,⟨(R u14 Z478 14),(R u14 Z1503 14),(R u101 Z2322 101),Z3642⟩,⟨(R Z930 u81 81),(R Z1655 u128 128),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4027⟩,⟨(R u21 Z1133 21),(R u101 Z1889 101),(R Z2855 u117 117),(R u21 Z1133 21)⟩⟩,⟨⟨Z151,Z1353,(R u46 Z2135 46),Z3321⟩,⟨(R u79 Z557 79),Z1533,(R u46 (R u14 Z2348 14) 46),Z3755⟩,⟨Z971,(R u114 Z1757 114),(R Z2646 u123 123),Z4058⟩,⟨Z1180,Z1958,(R Z2908 u116 116),Z1180⟩⟩,⟨⟨(R u79 Z331 79),(R Z1392 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3470⟩,⟨(R u79 Z756 79),(R Z1574 u15 15),Z2413,Z3866⟩,⟨(R Z1037 u116 116),Z1798,(R (R Z2778 u50 50) u53 53),Z4107⟩,⟨Z1213,(R u101 Z1997 101),(R u121 Z2944 121),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1245 57),Z2046,(R Z3155 u117 117)⟩,⟨(R u65 Z440 65),(R u21 Z1458 21),(R Z2271 u76 76),Z3547⟩,⟨Z894,(R (R Z1627 u28 28) u160 160),(R (R Z2484 u110 110) u128 128),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1085 21),Z1845,(R Z2832 u53 53),Z4139⟩⟩,⟨⟨(R u1 Z103 1),Z1320,(R u57 Z2074 57),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),Z1511,(R u46 (R u14 Z2333 14) 46),Z3651⟩,⟨Z944,Z1712,Z2610,Z4033⟩,⟨(R u21 Z1143 21),Z1905,Z2862,(R u21 Z1143 21)⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2158,Z3327⟩,⟨(R u79 Z657 79),Z1544,Z2385,Z3773⟩,⟨Z982,Z1770,Z2655,Z4064⟩,⟨Z1191,(R u37 Z1969 37),(R u57 Z2923 57),Z1191⟩⟩,⟨⟨(R u79 Z346 79),Z1424,Z2211,Z3495⟩,⟨(R u79 Z769 79),Z1584,(R u79 Z2417 79),(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z1041 u116 116),Z1808,Z2793,Z4114⟩,⟨Z1217,Z2016,(R (R (R (R Z3100 u116 116) u122 122) u123 123) u128 128),Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1222,Z2025,(R u57 Z3111 57)⟩,⟨Z402,Z1433,(R Z2222 u123 123),Z3503⟩,⟨Z777,(R u79 Z1589 79),Z2425,Z3908⟩,⟨(R u85 Z1060 85),(R Z1817 u97 97),(R u114 Z2798 114),Z4122⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1268 121),Z2051,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z455,(R u85 Z1487 85),(R u46 (R u37 Z2278 37) 46),Z3611⟩,⟨Z920,(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4017⟩,⟨(R u85 Z1108 85),Z1866,Z2841,Z4153⟩⟩,⟨⟨(R u65 Z126 65),(R Z1336 u122 122),(R u121 Z2096 121),(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1516 14),(R u46 Z2341 46),Z3668⟩,⟨(R Z957 u17 17),(R (R Z1737 u33 33) u50 50),(R (R Z2619 u59 59) u179 179),Z4043⟩,⟨(R u85 Z1158 85),(R u37 Z1911 37),(R (R Z2883 u64 64) u184 184),(R u85 Z1158 85)⟩⟩,⟨⟨Z186,Z1370,(R (R Z2169 u110 110) u122 122),Z3372⟩,⟨(R u46 (R u14 Z681 14) 46),Z1554,Z2399,Z3820⟩,⟨Z990,Z1775,Z2666,Z4075⟩,⟨Z1199,(R Z1983 u167 167),(R u57 Z2928 57),Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1226,Z2031,(R Z3129 u53 53)⟩,⟨(R u1 Z408 1),(R Z1443 u76 76),Z2254,Z3519⟩,⟨Z797,(R u79 Z1596 79),Z2435,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1076,Z1825,Z2812,Z4129⟩⟩,⟨⟨(R u65 Z70 65),(R Z1282 u81 81),Z2056,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z469,Z1496,(R u101 Z2313 101),Z3635⟩,⟨(R u114 Z925 114),Z1646,(R (R (R u114 Z2589 114) u116 116) u122 122),Z4023⟩,⟨Z1129,(R Z1870 u116 116),Z2851,Z4165⟩⟩,⟨⟨(R u65 Z130 65),(R Z1340 u122 122),(R u121 Z2109 121),Z3318⟩,⟨Z554,(R u14 Z1520 14),(R u46 (R u14 Z2345 14) 46),Z3701⟩,⟨Z968,Z1753,(R (R Z2642 u116 116) u123 123),Z4050⟩,⟨(R u85 Z1168 85),(R u101 Z1935 101),Z2901,(R u85 Z1168 85)⟩⟩,⟨⟨Z285,(R Z1389 u123 123),Z2188,Z3427⟩,⟨(R u46 (R u14 Z690 14) 46),Z1562,Z2409,Z3825⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z1791 u33 33),Z2768,Z4103⟩,⟨Z1203,(R u101 Z1988 101),(R u121 Z2941 121),Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1235,Z2043,(R u121 Z3143 121)⟩,⟨(R Z429 u137 137),Z1447,Z2261,Z3525⟩,⟨(R u79 Z813 79),Z1606,Z2466,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u21 Z1081 21),(R (R Z1842 u44 44) u164 164),Z2823,Z4134⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2064,Z3231⟩,⟨Z479,Z1504,(R Z2325 u110 110),Z3644⟩,⟨Z936,(R Z1656 u128 128),Z2594,Z4030⟩,⟨(R u21 Z1140 21),(R u101 Z1891 101),(R Z2856 u117 117),(R u21 Z1140 21)⟩⟩,⟨⟨Z157,Z1355,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨Z558,Z1537,(R u46 (R u14 Z2349 14) 46),Z3756⟩,⟨Z972,(R u114 Z1758 114),Z2652,Z4061⟩,⟨Z1182,(R u37 Z1959 37),(R Z2909 u128 128),Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R Z1393 u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨(R u79 Z757 79),Z1580,Z2414,Z3868⟩,⟨(R Z1038 u116 116),Z1799,(R u114 Z2790 114),Z4110⟩,⟨Z1214,(R u101 Z1998 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 Z1248 57),Z2047,Z3158⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),(R Z2273 u76 76),Z3550⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2485 u110 110) u128 128),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u85 Z1103 85),Z1846,Z2837,Z4140⟩⟩,⟨⟨(R u1 Z104 1),Z1325,(R u57 Z2076 57),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1512 14),(R u46 Z2335 46),Z3661⟩,⟨Z945,Z1723,Z2613,Z4034⟩,⟨(R u21 Z1144 21),(R u37 Z1906 37),Z2863,(R u21 Z1144 21)⟩⟩,⟨⟨Z173,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2164 u110 110) u122 122),Z3328⟩,⟨(R u79 Z660 79),(R Z1547 u78 78),Z2387,Z3774⟩,⟨(R Z983 u81 81),Z1771,Z2656,Z4068⟩,⟨Z1193,(R u37 Z1970 37),(R u57 Z2924 57),Z1193⟩⟩,⟨⟨(R Z349 u69 69),Z1425,(R Z2217 u123 123),Z3496⟩,⟨(R u79 Z771 79),(R u79 Z1585 79),(R u79 Z2418 79),Z3900⟩,⟨(R u21 Z1044 21),Z1810,Z2794,Z4115⟩,⟨Z1218,Z2017,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1218⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
