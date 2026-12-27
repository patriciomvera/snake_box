import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s2727957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126455112319016) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 6376005711) (lf 1007699)) (node (node (lf 9731907717) (lf 15772450916) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 1108003719927611542) (lf 69826438225983)) (node (lf 14429642899) (lf 12685107379) (lf 53332690051105) (lf 3260715)) (node (lf 15100813465) (lf 56630687883271) (lf 15638257833) (lf 10939924496))) (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 8560118009301034107016) (lf 16040714383) (lf 1126035161941164210)) (node (node (lf 1216014783430647814) (lf 139654620758136) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 11879686289) (lf 1810525) (lf 17249067233)) (node (lf 101165808427144) (lf 16980091067) (lf 6913040483) (lf 3293509)) (node (lf 55528088969221) (lf 13356277897) (lf 1941739) (lf 92369177608216))) (node (node (node (lf 882795696314450053) (lf 15033983072) (lf 882795696314450053) (lf 882795696314450053)) (lf 1417261) (lf 14027432081) (lf 2056315)) (node (lf 7674638247921714299016) (lf 32988906012708) (lf 1810637) (lf 3178761)) (node (lf 120958896783500) (lf 17114325167) (lf 1044961022799544484) (lf 3293521)) (node (lf 8412490009117514285188) (lf 745539) (lf 9298226494919463764140) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 125358687682646) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14765670596) (lf 68727731888189)) (node (lf 1237015) (lf 30239925518358) (lf 15101321435) (lf 3293463)) (node (lf 999903581619568782) (lf 1614019) (lf 131407143297191) (lf 3244397)) (node (lf 127004935774343) (lf 7315497029) (lf 17248936173) (lf 876579)))) (node (node (node (node (lf 286727) (lf 138549740404776) (lf 286727) (lf 286727)) (lf 101716168335497) (lf 5302181903) (lf 679987)) (node (node (lf 92919001391241) (lf 15435915366) (lf 92919001391241) (lf 92919001391241)) (lf 8781505959783715618958) (lf 6376104027) (lf 69826371108926)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 53332488618016) (lf 3211569)) (node (lf 319523) (lf 15503843527) (lf 16712016101) (lf 9664225296))) (node (node (node (lf 2483101701) (lf 14362001462) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 53331750395921) (lf 17114783975)) (node (lf 13892706439) (lf 3691421747) (lf 1567320846287716428) (lf 17249018081)) (node (lf 1794203) (lf 16980091053) (lf 59930162520101) (lf 3293511)) (node (lf 88255274378863047984037892) (lf 15637979273) (lf 1941613) (lf 13087473688))) (node (node (node (lf 4764803079) (lf 15436636262) (lf 4764803079) (lf 4764803079)) (lf 4094009381) (lf 15101206673) (lf 8523833435)) (node (lf 1204243) (lf 101716973740197) (lf 53332690034775) (lf 3293449)) (node (lf 14966841505) (lf 4228259873) (lf 61029808365639) (lf 3342675)) (node (lf 30239724216359) (lf 1794253) (lf 13503516619794991923246) (lf 548899))) (node (node (node (lf 22541666164743) (lf 136353804124246) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 1802436) (lf 68727664771132)) (node (lf 47830433718279) (lf 136901614280857) (lf 140202833862863) (lf 3326241)) (node (lf 2214797329) (lf 1613893) (lf 8781695141208057757862) (lf 3244399)) (node (lf 1035923583015338118) (lf 14027432133) (lf 17248919785) (lf 16644333688)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 101716168319113) (lf 14027448519) (lf 2023635)) (node (node (lf 6198790635083801870468) (lf 139653412798566) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288703017) (lf 8255168603) (lf 9445881521099197104318)) (node (lf 17593863946248) (lf 68723570860085) (lf 141302345474209) (lf 3277117)) (node (lf 1368227) (lf 15503777927) (lf 16712016041) (lf 125353990062096))) (node (node (node (lf 4630683653) (lf 876598) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 14027448465) (lf 141303956299961)) (node (lf 2951623176328392572936) (lf 3691405331) (lf 16980353243) (lf 3195139)) (node (lf 14832378011) (lf 8523341883) (lf 55531914428452) (lf 3244363)) (node (lf 99517145063557) (lf 127556637982856) (lf 13429788191944845393964) (lf 126454038577176))) (node (node (node (lf 9597689991) (lf 1925315) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 12470404365078690807826) (lf 16980599003)) (node (lf 12013723795) (lf 103366442524850) (lf 69825498701903) (lf 3227925)) (node (lf 14966546575) (lf 34088887386144) (lf 60480052543526) (lf 3342685)) (node (lf 56627600613383) (lf 1794243) (lf 16040911023) (lf 14362001443))) (node (node (node (lf 9739988966106397196292) (lf 126458870415456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7449600047) (lf 52232641372183) (lf 141304224522429)) (node (lf 10256632912558071889926) (lf 136351858458776) (lf 14967070935) (lf 3309861)) (node (lf 1297089471455625232) (lf 1876165) (lf 15638257893) (lf 3252619)) (node (lf 26940786663433) (lf 15906480325) (lf 17248690353) (lf 17046986878)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 16040714439) (lf 2056371)) (node (node (lf 13758505101) (lf 16913358972) (lf 13758505101) (lf 13758505101)) (lf 97318524493969) (lf 14832853147) (lf 17249067261)) (node (lf 87971199107208) (lf 68723570810925) (lf 9445746397716005126304) (lf 3178821)) (node (lf 29140078370853) (lf 127008023044231) (lf 893035) (lf 138548129792016))) (node (node (node (lf 13221568645) (lf 17046683702) (lf 13221568645) (lf 13221568645)) (lf 1925295) (lf 15101206733) (lf 1153058410315186360)) (node (lf 114910844559501) (lf 12550824083) (lf 16980386013) (lf 3293443)) (node (lf 14832607373) (lf 69823216705591) (lf 128108474179749) (lf 3178833)) (node (lf 125906229502117) (lf 745549) (lf 16980484301) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 16913031292) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14698602707) (lf 16846119099)) (node (lf 29138736029701) (lf 34638307680279) (lf 12913288357932669026382) (lf 3162391)) (node (lf 14966841495) (lf 565315) (lf 131407277777063) (lf 3293535)) (node (lf 88859811084653856798556166) (lf 5436448837) (lf 140203773452495) (lf 15301640227))) (node (node (node (lf 92919001325703) (lf 138553498501216) (lf 92919001325703) (lf 92919001325703)) (lf 11879702671) (lf 51682885550102) (lf 1139548160517701820)) (node (lf 118207768879251) (lf 8254890043) (lf 17114587351) (lf 3326247)) (node (lf 10805780625) (lf 15369543813) (lf 1908967) (lf 3309947)) (node (lf 26391030841352) (lf 15906480269) (lf 1153052362329948336) (lf 13087604776))))) (node (node (node (node (node (lf 286725) (lf 11275165736) (lf 286725) (lf 286725)) (lf 101716705222823) (lf 7449747535) (lf 1007667)) (node (node (lf 92919001325701) (lf 136354743648356) (lf 92919001325701) (lf 92919001325701)) (lf 12819226767) (lf 1108007568553853078) (lf 69827176546398)) (node (lf 14429642887) (lf 12685107355) (lf 53332622934096) (lf 3309867)) (node (lf 123705863905425) (lf 12027664488512300269574) (lf 16712016101) (lf 92368640737296))) (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 8781650092566125265038) (lf 17114800375)) (node (node (lf 9731956871) (lf 139654889193596) (lf 9731956871) (lf 9731956871)) (lf 11879653521) (lf 68725987057755) (lf 17249050873)) (node (lf 155035032051730) (lf 12685058221) (lf 15504023779) (lf 3342661)) (node (lf 55528894341157) (lf 15638077639) (lf 1958123) (lf 98966247473176))) (node (node (node (lf 1105927) (lf 15301640259) (lf 1105927) (lf 1105927)) (lf 3288703013) (lf 1843409) (lf 8523849851)) (node (lf 7674638256168252850316) (lf 32988906012692) (lf 2072797) (lf 3211529)) (node (lf 120958896832652) (lf 139650796044462) (lf 1062975421309026468) (lf 3342673)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 1957999) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 126458199326806) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 1802450) (lf 68726792364093)) (node (lf 30238247673875) (lf 34088551759894) (lf 123710025162959) (lf 3326231)) (node (lf 999903581619536014) (lf 1630403) (lf 135805189808295) (lf 3309933)) (node (lf 783718705347707014) (lf 7315628109) (lf 17248936169) (lf 1925155)))) (node (node (node (node (lf 548871) (lf 139649252048936) (lf 548871) (lf 548871)) (lf 101716705222821) (lf 7449862223) (lf 67076786634802)) (node (node (lf 10268844169) (lf 15772467302) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 6241869907) (lf 9445881521099734106334)) (node (lf 18143619768329) (lf 1548349) (lf 123710025212065) (lf 3227955)) (node (lf 417827) (lf 13893165191) (lf 136904835899561) (lf 13087408144))) (node (node (node (lf 4630585349) (lf 15033172022) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 1513254010252525584) (lf 17114783959)) (node (lf 13892968591) (lf 3959857203) (lf 15101305051) (lf 1157564759124410592)) (node (lf 14698111123) (lf 1135011022429913260) (lf 59930162274341) (lf 3342663)) (node (lf 99517413531813) (lf 127557309087940) (lf 68726792429645) (lf 117657945423896))) (node (node (node (lf 2617434119) (lf 876611) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1728595) (lf 8523833403)) (node (lf 1543675923) (lf 103915996995749) (lf 69825498701915) (lf 3326217)) (node (lf 10403111055) (lf 4094042145) (lf 56631493189671) (lf 3178845)) (node (lf 56628003282983) (lf 1695939) (lf 13503584176538449985582) (lf 1597475))) (node (node (node (lf 13745036271621) (lf 138552827412566) (lf 13745036271621) (lf 13745036271621)) (lf 3154436111) (lf 1761367) (lf 68726725247036)) (node (lf 47832447000599) (lf 136901614182553) (lf 15101321423) (lf 3178789)) (node (lf 53328528744465) (lf 1459208065340948484) (lf 9076843046387410583718) (lf 3285391)) (node (lf 1384489) (lf 14832771277) (lf 17248919761) (lf 16912449571)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 101716705222793) (lf 14966989007) (lf 2023603)) (node (node (lf 9731940485) (lf 16643981419) (lf 9731940485) (lf 9731940485)) (lf 3288702993) (lf 4501428942933745877018) (lf 9445881518900173848766)) (node (lf 17593863929864) (lf 4094074925) (lf 1153045214564942032) (lf 3277119)) (node (lf 1466531) (lf 127008023109831) (lf 1908905) (lf 126453501706256))) (node (node (node (lf 2508919334607006007301) (lf 1925174) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1532077) (lf 15101206735) (lf 136905775456441)) (node (lf 2951695242168969035784) (lf 92484965266054652776169490) (lf 1810651) (lf 3227907)) (node (lf 12684845197) (lf 4228309039) (lf 486444291670442020) (lf 3260747)) (node (lf 125906229469349) (lf 127557309087880) (lf 16980484325) (lf 10201423896))) (node (node (node (lf 10134560903) (lf 16643981379) (lf 10134560903) (lf 10134560903)) (lf 15906250925) (lf 1761491) (lf 16980598971)) (node (lf 12013756563) (lf 101167217918116) (lf 69825364451415) (lf 3277077)) (node (lf 14966841499) (lf 4161142816) (lf 56631426072614) (lf 3162463)) (node (lf 56628540203047) (lf 1925339) (lf 17114718415) (lf 14362632278))) (node (node (node (lf 9740061023700435124228) (lf 15033262176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4058562945784431820814) (lf 51682885648454) (lf 1153060609606910172)) (node (lf 10256777027746147745798) (lf 136351858360472) (lf 17114587355) (lf 3211559)) (node (lf 1319065) (lf 1613957) (lf 136904835916005) (lf 3187075)) (node (lf 26940786647049) (lf 13758931085) (lf 1153052362330144976) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 12080472116) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 13893165199) (lf 1859795)) (node (node (lf 11610988677) (lf 17046683755) (lf 11610988677) (lf 11610988677)) (lf 11879702697) (lf 14967070875) (lf 141304359002337)) (node (lf 101165808427158) (lf 11658900734477227950124) (lf 1153045214564843680) (lf 3195205)) (node (lf 55528357437477) (lf 8486466157489704943750) (lf 909419) (lf 139647641436176))) (node (node (node (lf 11074117765) (lf 14362001475) (lf 11074117765) (lf 11074117765)) (lf 1532067) (lf 1712333) (lf 140754200477880)) (node (lf 97317584773257) (lf 837768498751226002) (lf 1843421) (lf 3318163)) (node (lf 103364831690892) (lf 69823216672815) (lf 130307497435301) (lf 3211601)) (node (lf 125905692565637) (lf 876621) (lf 16980484269) (lf 139648178307096))) (node (node (node (lf 13355835527) (lf 17046683715) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 14430134419) (lf 9372081034554964132026)) (node (lf 1243006692703223812) (lf 34638307581975) (lf 12913288357382577635406) (lf 3211543)) (node (lf 855771900466610318) (lf 581699) (lf 128108608413863) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 6241787981) (lf 140203773452463) (lf 15302156388))) (node (node (node (lf 10268778631) (lf 139653010145376) (lf 10268778631) (lf 10268778631)) (lf 16040468655) (lf 1108007568553951430) (lf 1153060608667254972)) (node (lf 10268893319) (lf 4228341811) (lf 17114587343) (lf 3162411)) (node (lf 15100813465) (lf 1630279) (lf 15638257833) (lf 3342715)) (node (lf 26391030824968) (lf 8707854109071898083468) (lf 1153052362061512880) (lf 117659019165736))))) (node (node (node (node (node (lf 548869) (lf 15771959336) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 6375989319) (lf 811091)) (node (node (lf 10268778629) (lf 138553766936676) (lf 10268778629) (lf 10268778629)) (lf 16040583343) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 1253401) (lf 16845873339) (lf 53332622934048) (lf 3326251)) (node (lf 1335331) (lf 12027736546106338197510) (lf 1908965) (lf 98965710602256))) (node (node (node (lf 1089541) (lf 548918) (lf 1089541) (lf 1089541)) (lf 385059) (lf 1712209) (lf 16712130791)) (node (lf 11745239183) (lf 797232803100295312) (lf 68725987057741) (lf 141304224751841)) (node (lf 1269907) (lf 139100905971885) (lf 8634112179769926238370) (lf 3211591)) (node (lf 55528894275589) (lf 15637995657) (lf 1925347) (lf 10200989720))) (node (node (node (lf 1543577607) (lf 15302418532) (lf 1543577607) (lf 1543577607)) (lf 4094042157) (lf 15101206673) (lf 8389615707)) (node (lf 7674638256168252850312) (lf 29140413874196) (lf 16980353229) (lf 3227913)) (node (lf 10805797007) (lf 4228358193) (lf 1062977070777794724) (lf 3162451)) (node (lf 8412526040113556504708) (lf 1695949) (lf 69826438291535) (lf 442403))) (node (node (node (lf 1122313) (lf 14362173526) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 1720516) (lf 68727664902236)) (node (lf 47830433718291) (lf 101716973658265) (lf 140202833862871) (lf 3293467)) (node (lf 999903581216882830) (lf 1728707) (lf 9076870068535266394310) (lf 3342701)) (node (lf 1035923583082487970) (lf 6241755149) (lf 17248936145) (lf 1335403)))) (node (node (node (node (lf 286739) (lf 12080037940) (lf 286739) (lf 286739)) (lf 97318121808009) (lf 7449731087) (lf 2056439)) (node (node (lf 11342585993) (lf 136354877866086) (lf 11342585993) (lf 11342585993)) (lf 3288719401) (lf 8255152219) (lf 9445881521099734106302)) (node (lf 17593863946260) (lf 4094124085) (lf 123710025113761) (lf 3309875)) (node (lf 811043) (lf 15503909063) (lf 15638241449) (lf 117657408552976))) (node (node (node (lf 1409392645) (lf 15301640246) (lf 1409392645) (lf 1409392645)) (lf 10994736881380318609442) (lf 15101206735) (lf 16577781975)) (node (lf 927837190414786694) (lf 3557187603) (lf 139103322218715) (lf 3162371)) (node (lf 12550627475) (lf 1564735) (lf 59380406698052) (lf 3162443)) (node (lf 95119098552453) (lf 114362498449544) (lf 68726792429613) (lf 123155503644696))) (node (node (node (lf 4764917767) (lf 1925187) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 6107619411) (lf 114248139091603012690067514)) (node (lf 5570207763) (lf 103916265447589) (lf 53332690001999) (lf 3326223)) (node (lf 12819062935) (lf 4161241136) (lf 61029808136231) (lf 3277149)) (node (lf 30239321546759) (lf 1794255) (lf 17114718439) (lf 1335363))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 52232641470535) (lf 141304224653533)) (node (lf 47832446984211) (lf 101716906541208) (lf 17114603743) (lf 3195173)) (node (lf 6509830169) (lf 1679557) (lf 9076870068535266164902) (lf 3309935)) (node (lf 26940786663461) (lf 15906513101) (lf 17248919729) (lf 16912769148)))) (node (node (node (node (lf 1335429) (lf 123157382692916) (lf 1335429) (lf 1335429)) (lf 128105521225897) (lf 16040730831) (lf 2056419)) (node (node (lf 112709673787525) (lf 16644923512) (lf 112709673787525) (lf 112709673787525)) (lf 3288670225) (lf 14967087323) (lf 9408965512754617893054)) (node (lf 101715094462601) (lf 8389107765) (lf 1013431976714698912) (lf 3309887)) (node (lf 1859747) (lf 118211393151111) (lf 16712016041) (lf 15771762704))) (node (node (node (lf 9463472261) (lf 16643981366) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 123709085573265) (lf 141303956185273)) (node (lf 97316510998665) (lf 12550840499) (lf 16980353243) (lf 3252619)) (node (lf 14832328845) (lf 8523341879) (lf 59380406452260) (lf 3293515)) (node (lf 125905424130181) (lf 127557309071496) (lf 15906676941) (lf 15771828248))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 1794259) (lf 17114816731)) (node (lf 945853788618670227) (lf 103366241173668) (lf 69825364418639) (lf 3293461)) (node (lf 12819030159) (lf 4026925088) (lf 60480052314150) (lf 3211615)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 17114718383) (lf 15033172003))) (node (node (node (lf 84122371432583) (lf 15772418144) (lf 84122371432583) (lf 84122371432583)) (lf 11879702695) (lf 51682885648406) (lf 1153060609606910140)) (node (lf 10256777044238822162438) (lf 4228358203) (lf 140202699579599) (lf 3227943)) (node (lf 1319057) (lf 15369609413) (lf 15638257893) (lf 3219847)) (node (lf 26391030841380) (lf 15906611405) (lf 1153052362330144944) (lf 11274731560)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 8560118005452542083208) (lf 16040845519) (lf 1859763)) (node (node (lf 13758734477) (lf 17047576702) (lf 13758734477) (lf 13758734477)) (lf 11879702673) (lf 14698569883) (lf 17249067257)) (node (lf 101165338640520) (lf 12685107381) (lf 1153045214430625952) (lf 3227973)) (node (lf 29139809902597) (lf 14027382981) (lf 876643) (lf 10200834072))) (node (node (node (lf 13221601413) (lf 14362894422) (lf 13221601413) (lf 13221601413)) (lf 1925307) (lf 15101206733) (lf 136905708339384)) (node (lf 6493974569610265067656) (lf 1482805) (lf 16980386013) (lf 3326211)) (node (lf 120957017735308) (lf 11732696719070832541742) (lf 1062977070778040516) (lf 3244369)) (node (lf 125906229436549) (lf 647235) (lf 15906480301) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 17047249022) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 14698569875) (lf 2072701)) (node (lf 1243022086067363858) (lf 34088551858214) (lf 123710025195735) (lf 3227927)) (node (lf 999887088542466190) (lf 680003) (lf 131407143526599) (lf 3178861)) (node (lf 96218610196615) (lf 7315529805) (lf 140203773255855) (lf 15435874339))) (node (node (node (lf 11342520455) (lf 126459138850916) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 999917328870719638) (lf 2089087)) (node (lf 14429659287) (lf 8254906427) (lf 9371954918371161194702) (lf 3195179)) (node (lf 15100813457) (lf 56630687948871) (lf 16712016103) (lf 83572547584016)) (node (lf 97318121824421) (lf 1695823) (lf 1153051262549885104) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 136350717116456) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 7449731143) (lf 811059)) (node (node (lf 11342520453) (lf 139653278580836) (lf 11342520453) (lf 11342520453)) (lf 16040452239) (lf 1794139) (lf 69827176415294)) (node (lf 18143619768341) (lf 12819325083) (lf 53332622835744) (lf 3178801)) (node (lf 303139) (lf 14430101703) (lf 15638241449) (lf 9664118800))) (node (node (node (lf 1409359877) (lf 1597494) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 53331750412305) (lf 16712130775)) (node (lf 13892722831) (lf 1466419) (lf 1567305453124927564) (lf 17249050849)) (node (lf 1532059) (lf 16980091061) (lf 1876069) (lf 3227975)) (node (lf 88253503491431971867082756) (lf 14027366537) (lf 2056427) (lf 10201096216))) (node (node (node (lf 2617319431) (lf 15435874371) (lf 2617319431) (lf 2617319431)) (lf 7315267629) (lf 1712273) (lf 8389615675)) (node (lf 7674638256168252833928) (lf 32988905898004) (lf 1826911) (lf 3260681)) (node (lf 14966595739) (lf 4228358177) (lf 1892455) (lf 3277139)) (node (lf 1368103) (lf 1679555) (lf 69826438291503) (lf 1335350))) (node (node (node (lf 13745036271623) (lf 15772336214) (lf 13745036271623) (lf 13745036271623)) (lf 7449485359) (lf 14765670596) (lf 68727664902204)) (node (lf 30238247673863) (lf 136901614280873) (lf 15101321431) (lf 3178785)) (node (lf 1318945) (lf 1859779) (lf 9076870068535266394278) (lf 3211631)) (node (lf 8486285992611741450374) (lf 7315496973) (lf 17248936113) (lf 1925283)))) (node (node (node (node (lf 548883) (lf 12080144436) (lf 548883) (lf 548883)) (lf 128104984289445) (lf 4058707078566841466894) (lf 2023651)) (node (node (lf 11342651529) (lf 138553901154406) (lf 11342651529) (lf 11342651529)) (lf 3288719377) (lf 6376087635) (lf 9445881521099733975230)) (node (lf 13745371906056) (lf 8389107771) (lf 141302345474257) (lf 3178813)) (node (lf 1351843) (lf 14430036103) (lf 2040041) (lf 123154966773776))) (node (node (node (lf 2483200005) (lf 15435874358) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1712335) (lf 2039929)) (node (lf 1187857) (lf 3959873587) (lf 15101305051) (lf 3187075)) (node (lf 14698373275) (lf 4228341815) (lf 59380406698020) (lf 3195211)) (node (lf 125905692598437) (lf 1044949476048404616) (lf 13429720636300764741676) (lf 125354526933016))) (node (node (node (lf 4765048839) (lf 1597547) (lf 4765048839) (lf 4765048839)) (lf 11879686309) (lf 5839151123) (lf 17114833147)) (node (lf 3422740499) (lf 846777897163571364) (lf 69825498701911) (lf 3178773)) (node (lf 14966546583) (lf 4161241120) (lf 60480052543558) (lf 3293533)) (node (lf 56628540153895) (lf 1925327) (lf 16040911055) (lf 1597603))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 4228243471) (lf 52232641470487) (lf 141304224653501)) (node (lf 47832446984199) (lf 136351858458792) (lf 140202699612375) (lf 3227941)) (node (lf 6509830161) (lf 15369609413) (lf 9076870067985174806694) (lf 3342703)) (node (lf 22542605918217) (lf 14832738501) (lf 17248886961) (lf 17046683683)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (lf 6789194545579406164104) (lf 14966972615) (lf 2056403)) (node (node (lf 11611021453) (lf 16912449643) (lf 11611021453) (lf 11611021453)) (lf 11215841098488869093392) (lf 16846135515) (lf 141304359002361)) (node (lf 828750302635278472) (lf 8389107757) (lf 1153045214564941984) (lf 3350935)) (node (lf 1351717) (lf 127007486173319) (lf 1925227) (lf 136349106503696))) (node (node (node (lf 11074084997) (lf 16912449590) (lf 11074084997) (lf 11074084997)) (lf 1532079) (lf 14027448465) (lf 140754200477928)) (node (lf 114908697043081) (lf 12148170899) (lf 15101305037) (lf 3260675)) (node (lf 14832607387) (lf 8523341871) (lf 125909316706469) (lf 3342667)) (node (lf 99517413499013) (lf 647245) (lf 15906676909) (lf 136349643374616))) (node (node (node (lf 13355786375) (lf 16912449603) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 1728659) (lf 17114816699)) (node (lf 29138736029715) (lf 103366442524836) (lf 12913153249393756520526) (lf 3326229)) (node (lf 14966513807) (lf 1597507) (lf 495452590436827174) (lf 3244383)) (node (lf 88858040197222780681601030) (lf 1679437) (lf 16040714415) (lf 15033720928))) (node (node (node (lf 9731907719) (lf 136354475212896) (lf 9731907719) (lf 9731907719)) (lf 12819243183) (lf 47834259308566) (lf 1153060609606779068)) (node (lf 10268893331) (lf 4094124083) (lf 14967038159) (lf 3309863)) (node (lf 1843361) (lf 13758931077) (lf 16712016103) (lf 3277179)) (node (lf 22542538801160) (lf 14832738445) (lf 1071986469257216176) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 136351522422836) (lf 1335443) (lf 1335443)) (lf 8560118009301034123400) (lf 14966972559) (lf 1728691)) (node (node (lf 918828891648401540) (lf 138555109113976) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 9224371956933029675162) (lf 141304358969569)) (node (lf 828750302635278472) (lf 139100906021045) (lf 1859683) (lf 3260741)) (node (lf 55528894308389) (lf 15637995717) (lf 1007723) (lf 10939990040))) (node (node (node (lf 13221798021) (lf 15033172035) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 123709085556881) (lf 140754200363192)) (node (lf 7674566190327676371080) (lf 29140480991253) (lf 16980353229) (lf 3350935)) (node (lf 120958896832666) (lf 17114325179) (lf 1062977070778040484) (lf 3260753)) (node (lf 6641602578041397330052) (lf 745551) (lf 139104127590573) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 123159664394326) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14832787653) (lf 68727732019293)) (node (lf 1243022085866012676) (lf 34088551858198) (lf 140202833862875) (lf 3277079)) (node (lf 999903581619568790) (lf 811075) (lf 127008828350631) (lf 3195245)) (node (lf 127005338443943) (lf 6241755205) (lf 9372022478413690945710) (lf 15436374118))) (node (node (node (lf 84122371432581) (lf 15301697636) (lf 84122371432581) (lf 84122371432581)) (lf 11745419407) (lf 1108007568553951382) (lf 69827243532351)) (node (lf 118207768879239) (lf 12819341499) (lf 1843297) (lf 3244331)) (node (lf 10805780625) (lf 56630151012359) (lf 136904835915945) (lf 9663963152)) (node (lf 101716168335525) (lf 5436465223) (lf 1007715) (lf 125355600674856))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e2326c59f0c99 0x229e18588a58986 0x1a1a454c1b105ad 0x180434348ab8c86) (w 0x58c02f8422915b 0x22be13b827b09d6 0x22c603d80850045 0x11ea459c3f3013d)) (q (w 0x141245ac62b09ea 0x72416e48b7894a 0x1bfc0d4822d0676 0x1acc35786b50dd6) (w 0x2b245cc0110d5a 0x185c34548bb850e 0x180c16f48bd8c22 0x13ac27083d4917f))) (q (q (w 0x230e30484749183 0x19cc462c61708c5 0x232615482de918f 0x11fa465c64f0ce5) (w 0x233e07e88cd8c56 0x8a468c1250275 0x120a469c0f701f6 0x119223ec47d0c22)) (q (w 0x188c31e448386e6 0x235e290854e91ab 0x1cba46cc58f0c7d 0x193c33b48db8eea) (w 0xb94174880691bb 0x23860bd811891bf 0x18fa471c6970c6d 0x16cc29e48e58b2a)))) (q (q (q (w 0x1202474c37111cf 0x139c23f48eb871a 0x23be300868291db 0xdb423048f188e6) (w 0x1fcc175881e91e7 0x193c33a48df91be 0x6cc440823e91eb 0x11f247bc18f0356)) (q (w 0xcd434348f9871e 0x23f634d88dc91f7 0x3c208fc173023d 0x5cc0ad48ff8db6) (w 0x240e30982d09203 0x9ae137826b05b9 0x572137c36d08d1 0x110c28e490582e6))) (q (q (w 0x242615482c4920f 0x242e311862710d9 0x1b82486c5b30cf5 0x1d6c39a46bb8d76) (w 0x1b8611683c30e06 0x1026204840d11e1 0x8a206c5950c79 0x1afc38248f1871e)) (q (w 0x114c2314705845a 0x24464568472921f 0x19da489c6070a61 0x13e44674915864e) (w 0x1fec1728812919f 0x24660b98118922f 0x118a36ec7710db9 0x13041ea491b8986))))) (q (q (q (q (w 0xb943fa491d8966 0xfa41d9491f901a 0x1afc37149218762 0x1fa442a80228dc7) (w 0x248e1c7848090ab 0x24961b684c108d1 0xdc416a861f08cd 0xd8c47849278366)) (q (w 0x63c0c8821c91e3 0x24ae2d4867a9253 0x8b2496c6490d0d 0x12e447e47038e06) (w 0xfc61f885f291fb 0x4ae22e812b093d 0x234a497c8ad08e9 0x234e07e87d3107a))) (q (q (w 0x118a498c2a705c1 0xaa4161491d923a 0x24d624b86209267 0x247422a892507a9) (w 0xed41f58468926f 0xf54458893986da 0x17da458c45508ae 0xe741ea84b10b82)) (q (w 0x1194231836d06e2 0x462458c3631162 0xde4232493b8116 0x24fe229847e927b) (w 0x19a24a0c6430cd1 0xcd41a949438c82 0x251e19a82dc928b 0x13f24a4c19f0581)))) (q (q (q (w 0x56c20b849b8936 0xe24458494b82c6 0x15862b0855b0322 0x8b436787730df5) (w 0xdc42a048b181b6 0x253e32c8620929b 0x24da4a8c6030cd1 0x25561b189538712)) (q (w 0x133c23949578f6a 0xf0c46d876692b3 0x23ea4aec5c912b7 0x25864a3895f8c06) (w 0x5d40b14963899e 0x259e15482dc92cb 0x1aca4b4c64f0d15 0x25ae00886ff0ee2))) (q (q (w 0x7d24b6c325047d 0x1284233496f833e 0xc7e18f896c92e3 0xb024b6c3150ccd) (w 0x1dc439849738552 0x25de2ff852e92eb 0x25e609484b5093d 0xc861908329047d)) (q (w 0x67c298497b8286 0x574183834292fb 0x1afc35e430782c6 0x1afe15b80d48d7b) (w 0x6cc29f85ed0441 0xcd44b345ed85ce 0x10442de83d492ff 0x16f61b185fb0bea)))))) (q (q (q (q (q (w 0x94e2fd82530be5 0x17024c0c315069d 0x26024c1c5f304a6 0x80c0f1498582da) (w 0x195c11f498784ea 0x262e18a83549313 0xb824c6c0eb08f1 0x133c4c6498f8552)) (q (w 0x26461458354931b 0x1ace35a86b30021 0x17d42fd83ed0b81 0x264e093815e8d6b) (w 0x253a4cac06f0221 0x1c143b7494f88b2 0x26661f08664932f 0x8fa4cdc28b06a5))) (q (q (w 0x25ac116499d83be 0x1bfe37f822c92d7 0x14b24cfc60705b9 0x1cc41e149a18bfe) (w 0xc8c18e823e8e63 0x269634e889c9347 0x269e34e86a31145 0x13cc4d4c129093d)) (q (w 0x95416849ab8caa 0x34e06982ba935b 0x50a15dc16d0a0d 0xa9c16a49af8126) (w 0x26ce2df853e9363 0x424dac6030d0d 0x11da356c6af0d5a 0x169c4c446af81d6)))) (q (q (q (w 0x26de07381109313 0x261a4dcc64f0d19 0x189431b49878322 0x265a4dec55b1377) (w 0x1a1c13885c90662 0x36408949bf8d06 0x270e25084629383 0x24dc419896310cd)) (q (w 0x71c1b1838d0712 0x271e07582e0938b 0xd8c4e2889d12a5 0x18f24a9c9bd0d2e) (w 0x27162ad862505ce 0x272623b860905c1 0x27224e5c4cf08f1 0xde42a049cd81d6))) (q (q (w 0x27463048476939f 0x27140f1823912a9 0x24724aac0610322 0xd8c4bf84531066) (w 0x20da48ec393038e 0x24da4e2c86b131a 0x49409f493786c6 0x27560e3897e93a7)) (q (w 0x49c32d80d30c41 0xf3420d841702ca 0x112c070832d126e 0x133c4ac84791156) (w 0x27144ea88331052 0x18941bd867d123a 0x254c4ab855f0322 0x25c06140d392aa))))) (q (q (q (q (w 0xe244d2893682cb 0x38417040d381a6 0x157e26785048837 0x202a48ec37908d1) (w 0x25624a9c7fb099e 0x49406a49c5889a 0x204c4e6880c93ab 0x255c1bd81c701a6)) (q (w 0x18941c6863712aa 0x1fc05f40d38ab6 0x255e175863c92ab 0x4fa4ebc4571235) (w 0x8e42b049d98252 0xbac4c381e3045e 0x18431281910c7a 0x46a069c0d30ab6))) (q (q (w 0x5cc0b1455b82e6 0x276e14a83548ac3 0x38423b49dd8f36 0xf0c46d875493bf) (w 0x2556049895491b7 0x9444f0c3030655 0x9fc05649e3827a 0x279e047812093cb)) (q (w 0x21ea4f4c2e90c79 0x27ae4de80d30d52 0x24da4f6c36908d1 0x26f44f5869f10ea) (w 0x119249bc38901a6 0x181c29749bd88a6 0x17d24f7c2c513d7 0x204a4f8c5fb07da)))) (q (q (q (w 0x18142a749f388f6 0x2ac0b049f588ee 0x27e605280c493ef 0x18942b985230ad5) (w 0x27f604b814293f7 0x17f24ffc5db047d 0x1a3a2acc5f90ab2 0x14842a84a0189da)) (q (w 0x1c6e3ba871a9407 0x162431e4a058e76 0x17142e386e0940f 0x282e30285529413) (w 0xb4a506c57d0c79 0x1472507c121006e 0x16a433a4a118872 0x285632186829427))) (q (q (w 0x2306408881d1181 0x48250bc4af0a2d 0xe42324a19810a 0x287601c84689437) (w 0x287e31285730c79 0xc22505ca0b08ed 0x12e433d4309824e 0x288e1b485309443)) (q (w 0x15aa512c03705ad 0x18543464a2780ae 0x28ae30e82d29453 0x42516c62d0add) (w 0x18a42b346bd8d7a 0x28c63218664945f 0xb4a519c0a30189 0x184423149ad935a))))))) (q (q (q (q (q (q (w 0x28de2888120946b 0x154a51cc03b0285 0x29c2114a3b8a42 0x110c2bc83b2947b) (w 0x63c0c982d2947f 0x290e25c84629483 0x1a12522c5230ac9 0x17544c44a478c86)) (q (w 0x1c72524c6930d1e 0x1a3a4bac3c312ea 0x292e4c4823f067e 0x1a46348860d0d25) (w 0x1a4e01d82570381 0x22ca210c4211175 0x1644f248b3807a 0x1a4e0c786929177))) (q (q (w 0x196a0f2c19103c9 0x168c2ef465b8b4e 0xe6e1b1839a8bbf 0x78a292c3670a49) (w 0x6440f441e38322 0x79e0c881e683d3 0x7022e0c5a10b81 0x63c0df41c1831e)) (q (w 0x70e0c781c2837f 0x18da0e2c18f0389 0x189c31e49e58c4e 0x293e35488d8949b) (w 0x16ba2d8c5990b61 0x6240eb45af8b32 0x76e0c481da83af 0xaca0ecc18903b1)))) (q (q (q (w 0xd7422842b38316 0xe0e1ad838288a3 0x69a1c2c35b0709 0x166c2e541a7830e) (w 0xdae1ac836a8b97 0x6a22e4c59b0b91 0x5fc4aa41a9830e 0x28363128a0c92ab)) (q (w 0x10222dec2350b79 0x166c504440989aa 0x9e613c88ae9413 0x42457c1871171) (w 0x1ac400846b98d72 0x4635b80108d63 0x8b235bc6fb0459 0x1c0411646fb8dfa))) (q (q (w 0x1bf638582b2845b 0xf0a159c70d0565 0x1cbc1e147018e5a 0x1c3639983c28e17) (w 0xf0a396c7350785 0x1d1c22843c38e6e 0x1cce3a484508e5f 0x1932228c74508a1)) (q (w 0x1dec32647358eee 0x19363bc864c8e6f 0x1d4a36cc7730db1 0x1dcc35b47458ee6) (w 0x1c063b987008d6f 0x1bb2228c77308a1 0x1dd43af46ed8eea 0x1ac63ba86b08e8f))))) (q (q (q (q (w 0x1c2a37dc7750df5 0x1dc4362470b8eea 0x1b463b886d08d8b 0x1bd2377c7710ddd) (w 0x1dc438e46f58ee2 0x1c9e3b887268e3b 0x1b1a37ec7710df9 0x1dac38f46c78ed6)) (q (w 0x1cfe3b5873e8e3f 0x8b2008c76b0021 0x1dac386422d8ed6 0x1b263ad86c88e1b) (w 0x1b9236ac75b0da9 0x1d6c39046e58eb6 0x1ca63ad87288e43 0x1d3a3a0c75b0e81))) (q (q (w 0x1d6c3ac47498eb6 0x1ae63ad86b88e9f 0x1b32396c75b0e59 0x1c5c37c46cd8e2e) (w 0x1b2e38b86ca8df3 0x1ba236bc7170dad 0x214401146e98e2e 0xf2e1e580228e2f)) (q (w 0x8a1b2c3650045 0x1f2c011436186c2 0x1d6642780228ea7 0x8a1abc3570045) (w 0xd9c011436386c6 0xf1e1e3802286cf 0x8a1e8c3d10045 0x2114011475b8ff2)))) (q (q (q (w 0x1dae42c80228ebf 0x8a3b8c85d0045 0x209c0114773907a 0x1dde42480228eeb) (w 0x8a3bcc7a90045 0x2044011477b9082 0x8e3c580228f53 0xf52010c02107a9)) (q (w 0x5c1ea478b8f9e 0x7600e83d4802f 0x1c5a1eac7e70f15 0x65429247178fce) (w 0x6160c287528a4b 0xd5a3a9c7e50eb1 0x6541b343578f9a 0x1d663df875a86cf))) (q (q (w 0x1daa3adc7db0ebd 0x1fc43b8475f8fda 0x1dc63e987728ed7 0x1dda3b9c7c70ee9) (w 0x1e7c3bc47758fbe 0x1de63eb877a8eef 0x8a3bdc7c30f51 0x162c2f640238f02)) (q (w 0x17b60cf89ee8b17 0x1e0600e801706c9 0x1e2e22b88bd0ba6 0x186c33585a90a85) (w 0x150e23484650942 0xb023d4c19f0a69 0x1e023e5c19f1226 0x16842dc878b09d2)))))) (q (q (q (q (q (w 0x118c463845708aa 0xdcc1b247818972 0x12e4231846908ae 0xab4155896a8f17) (w 0xb1c161819d0f9f 0x16141b883b48ff3 0xdc0e048118886 0x2152413c2d3135a)) (q (w 0x225400b801d0042 0x21064f582c0907b 0x211626f84e90039 0xeca424c25d0ced) (w 0x2146221884f8b26 0x144a42cc1b105a5 0x2256274885d8866 0x118c45cc45706c1))) (q (q (w 0xda429648c788d2 0x27be03781fa9227 0x119a528c4c30ced 0x170c3424a5386d2) (w 0x295630a86410ade 0x199252bc6930285 0x25aa52cc52f0bfe 0x1a3a52dc1cb03a2)) (q (w 0x38c3594a5d8c9e 0x24b6265892c94bf 0x280a249c6490925 0xad41844a61839e) (w 0x44416d81f88613 0x6240c381f494c7 0x13c422c897894cb 0x40406a49798ca2)))) (q (q (q (w 0xadc534c45b14cf 0xac416f4a6b824a 0x2972537c0e314db 0xb7a538c62b09f2) (w 0x8b43884a738c12 0x114c48d4a758636 0x14bc0d0836a94ef 0x1d2c2544a798a5a)) (q (w 0x93453a4a7b8e02 0x29fe0e7855294fb 0xe1c45a4a818a42 0x2a0e25f88f2916b) (w 0xb82542c60305b9 0x743b54a87839a 0x31a544c89d002e 0x28ca545c0930102))) (q (q (w 0x14bc4434a3380ee 0x63429787d8951b 0x39c52f47d9830e 0x2a3e08188f894bf) (w 0x16642cf8667112d 0x2a4e250890e9523 0x248a54ac59f0cc9 0x1b41b549238206)) (q (w 0xd4a54bc1fb0a6a 0xabc3054a9984e2 0x7427b847c9537 0xdcc3ad8103071e) (w 0x118c23284b30982 0x2a76535888108a6 0x1a1254fc6470cd1 0x1d7a550c26504ce))))) (q (q (q (q (w 0x29ac2238a8b1466 0x2a8e17982d69467 0x1a4088804b03ed 0x5ac5198798954b) (w 0x1d742d84a3382ce 0x91c1ee8aa78e02 0x16645534aa98b32 0x28ce53b8a32954f)) (q (w 0x2a82555c247154d 0x2a161328263150a 0x14d2556c6b70e0d 0xa2c5194aaf8062) (w 0x10ac38087389467 0x1c2c1af8a789563 0x2ace215873b0e36 0x14d430381ed05b9))) (q (q (w 0xe3423d4ab58a5a 0x91c2d84ab78c5a 0xdac35e87229573 0x37a55dc3590062) (w 0x29e255ec6ad0d9e 0x1d1c55c8ab30b3a 0x2ace215873b0e36 0xb8255fc69912d1)) (q (w 0x44a560c11103e2 0x68403685350062 0x2b0407180e70d62 0x2ae43ec8a790c0e) (w 0x1cec1e0871b0e8e 0x24fa1e0c42b1566 0x65c4d8471b8c56 0x1b4e36980de8e8f)))) (q (q (q (w 0x1bfa4d8c59d0a5d 0xf0217dc2fb0dfa 0x20dc19a8ab507b2 0x10042658aa9052a) (w 0x181c2a943c190ae 0x2b0444781f114f3 0x3841bd838d0222 0x20dc229893f08f6)) (q (w 0x29dc1e088a30c56 0x28cc2848505098e 0x99413182e28783 0x2a562cc8a949467) (w 0x1aac34285c30bf1 0x19f432e828b068a 0x61c0fb4ab58c86 0x16a455a4ac18312))) (q (q (w 0x13fc32189410cca 0x19aa55ac509084a 0x2b162d68ac3848a 0x17da563c30f153d) (w 0x26843324ac98af2 0x10aa565c5ab07b2 0x2a543818acd8e82 0x2b1c2848acb0802)) (q (w 0x2816502842a959f 0x61c0c6853106d6 0x2b141468acf0006 0x5b42848acb0802) (w 0x14a6294860a958b 0xf061e082951589 0x1412562c1971545 0xf061e08ad182da)))))))) (q (q (q (q (q (q (q (w 0x280a569c04d0aa5 0x14ba56ac26704c6 0x102c2a74ad78a42 0x1c8c1b54ad9880a) (w 0x2b4e0258ad295b7 0x2b760d080310a61 0x17ea56fc3d906d5 0x14842964ae18b9a)) (q (w 0x2abe0d08aae95c7 0xefe1df83b90855 0x2b961ef83e30a69 0x1b4a573c3e31555) (w 0x1c143b246d3845a 0x1a0a55cc5991572 0x1b4a574c59f0b36 0x2a8c185834f0662))) (q (q (w 0x68408881130196 0x4140cb818703e6 0xa4414681eb057a 0x24b2369cae902da) (w 0x2b9e55c8ae70662 0x14bc56b85ff137d 0x14ba573cae915ce 0x1a0c19885ff1572)) (q (w 0xf6c57384030d12 0x2bae325868695cf 0x1b4c5734aed8662 0x173434846d38a0e) (w 0x15e422385f695cf 0x2bc61c6856495df 0x1a52579c52115a5 0x111c1d74af589f2)))) (q (q (q (w 0x141c201868295ef 0x16644d84af989a2 0x16b412286669363 0x2bf6198834e95f7) (w 0x199a294c65f0a51 0x32c55e465f9342 0x2bfe01f83609343 0x2bea1e0ca930781)) (q (w 0x26da580c5ad12ee 0xbc0fb49b780d2 0x8400e875a9607 0xf0454e4b05802e) (w 0x2a761238ac28783 0x7d2561c5cd0d29 0x29d2583c269158a 0xd4c1aa82f514ca))) (q (q (w 0x76c37c87229613 0x2b945528ad7152e 0x2c240cd824d03ea 0x1b40fd4a9786aa) (w 0x7bc1704aa58342 0x2b1656281fa83df 0x2a8a584c45308cd 0x63c57f4a5794ae)) (q (w 0x7ac0828ac495ff 0x2c2e2688686958b 0xc2c18b8b070df5 0x4141aa8353158e) (w 0xf0454a8a6503d6 0x1004565842b0e76 0x1bc54985090a0a 0x1bfc36e80f48e77))))) (q (q (q (q (w 0xd4c5638a6304d2 0x7e40258a9514ca 0x66c08881130196 0xf0439d80f583f6) (w 0xf64502473b9526 0x9a453e4a0595be 0x29940fa89b10a6a 0xcdc53a4a6385ea)) (q (w 0xefc21584db0776 0x1c3c38887450e7e 0x2994531819b0636 0x1bc50282f50802) (w 0xd541a9830b158a 0x14142008aa5057a 0x2a4c1e0831b8a12 0x167429643bb8e76))) (q (q (w 0x192c34244db8b32 0x1c462dd88f48e1f 0x5b41dd4325864a 0x29c21b80c28777) (w 0x1d16081875a8e77 0xd8a46ec69911b9 0x11ec00e88f58042 0x12cc2608483116a)) (q (w 0x18ac44087db08a6 0x243c2508505098e 0x20b2502c3bb02da 0xd4c5028887066a) (w 0xeee1dd83c102da 0xf0639687630b5d 0x119a502c76f0b91 0x147e30d851f1226)))) (q (q (q (w 0x1c64333830f0d6d 0x14d4297836b0bfe 0xa44146806d03e6 0x268407388289227) (w 0x244c0888113155e 0x15e42e685f70b52 0x219441d87d1057a 0xa543c684470516)) (q (w 0x298e0d085309227 0x2b4c06589a11576 0x29f629081110226 0x280c1b5840712e9) (w 0x7cc0f885311476 0x218c2908a7d00da 0x20ec3e882bd1226 0x17342b3491390ca))) (q (q (w 0x7d443181c70af2 0x2a8c28f819715ae 0x244c1aa830b0cc6 0x7ac08284a50946) (w 0xd3c19689b88a3f 0x1a6418f830b0baa 0x219c28f886b11ba 0xa3454c451f8fa6)) (q (w 0xe0c39387690b96 0x73c5308a3b080e 0x18a44318829136e 0x175418f49138cfa) (w 0x25d646e869912d2 0xa541468291159d 0x2c1c5674a7d8a0a 0x3d4185831700de)))))) (q (q (q (q (q (w 0x3d653e835506a6 0x1414263897510d6 0x7ac08289130a3e 0x147e3e887d310ce) (w 0x1c0a4bac30f15f9 0x1b8253ec28d0522 0x2a661a98317066e 0x1cb44ba8a7d06aa)) (q (w 0x190c25284a315f2 0xa4414686d2958b 0x2b3e1938aa28da7 0x29ea57ecae5032e) (w 0x2b14369848909a2 0xcd419b8a968da7 0x21ac57e86d306a6 0x7ac15e8105158a))) (q (q (w 0x1b4e432883b0fa2 0x2a6254bc33706a5 0x25045638acb156a 0x1004432883b0fa2) (w 0x218428284cb0a12 0x251c4144a998776 0x14d429681ed0c0e 0xa545548ab307b2)) (q (w 0x10042658a990636 0x21b436985050a12 0xeec430883b0a3e 0x7ac08280f48637) (w 0x218a07ac5050fa2 0x170c2e6882914c2 0x21ac489869912d2 0x128428284c701ea)))) (q (q (q (w 0x3d61dd88610636 0x21aa192c6990649 0x21b454c851f8986 0xeec18d84a101ea) (w 0x5c00e877081eb 0x3d218dc8670042 0x16ac33540f582da 0x1b4e389833c8777)) (q (w 0xd3a389c33306a5 0x1992489c30f065e 0xa3414886e10b56 0x190c26884cb06a6) (w 0x2a6647d8ac7066a 0x1b82554c6150d29 0x257c16f4ab395da 0x2ad630b846092bf))) (q (q (w 0x1722562c5210a61 0xf743324afd8eda 0x2c362178422960f 0x148453084070aa5) (w 0x114c55b4b0f839e 0x15e41c683b2956f 0x10bc21d883c9623 0x10dc0ba80be9627)) (q (w 0xcd44554b15814e 0xc7c2dd8674962f 0x12842824b19847e 0x2c7600e8afe9637) (w 0x173434586150acd 0x159258fc5770d3a 0x1734069868b0c2a 0x2c7e34e8577163e))))) (q (q (q (q (w 0xc8c4d183411491 0x134426587308647 0x2c8630189469493 0x2c8e2e783890ad9) (w 0x2a2644e80211511 0x1422592c4f910b5 0x190c54c4b278852 0xe1c1c788f49533)) (q (w 0xb54349813a91eb 0x2cae22984829653 0x11ea596c31706a9 0xeca597c38709ee) (w 0xf541b04b3180ee 0x13c4080846506da 0x2cbc595847b0902 0x12cc1ea4b3388a6))) (q (q (w 0x1194487836d06c6 0x114c5978b2b1666 0x257a599c62714d6 0x248c599495f866a) (w 0x78a491c62708a6 0xa062b585650502 0x2cce03b84470765 0xeaa292c5a50a49)) (q (w 0x3d259ac3b30072 0x73c0fa49239246 0x3841714b37832e 0x284e1858a129673) (w 0xd9232dc4970cb5 0x40c3b54b3b88b6 0x2cfe2e98982967b 0x2d062dc84bf1195)))) (q (q (q (w 0x2d0e14e80a50185 0x1a362ea83410d19 0xb425a2c3691589 0x248c4144b479346) (w 0x188c34e86369693 0xc6a5a6c0f51697 0x115c22a83650716 0x2a044314b4f8fa6)) (q (w 0x1c9402a83831646 0xff4217870b0766 0x1dc418d8b4f0086 0x115c22a836d06e6) (w 0x128c23184690c22 0x219441d84a1094a 0x219441d87d11532 0x248c5a4816d10c2))) (q (q (w 0x248c4358b4d10da 0x18da491c0f50b1e 0x3d435184c3146a 0x188c47149239246) (w 0x3d42c7892291c7 0x74c4cb85ca81eb 0x265e56a83529247 0x2a0601786ef034d)) (q (w 0x141a54cc1e10435 0x13c1c14ad595b2 0x2ab6556829695b3 0x2c8e19981d305b9) (w 0x297c5a4c1d505c1 0x2d3638186ff0d72 0x2d3e20183ff0a9d 0xd7c2964ad595aa))))))) (q (q (q (q (q (q (w 0x17342fb4b5186b2 0x2d56149835496a7 0xdfe1bf81d50aa5 0x1d6a5abc4ef08f5) (w 0x92c0d34b598202 0x17342bc856496b7 0x2d7e300866896bb 0x19f42b289370acd)) (q (w 0xdc40e04b618c46 0x2d9620b839a96c7 0x2d9e07b80fb0eb1 0x19ca5b4c51108d1) (w 0x131c2394b6b8d4e 0x2dbe25c846896db 0x11925b8c5b30ce5 0x2dce50780390c3e))) (q (q (w 0x289a476c0fd11d9 0x16a42964a2780aa 0x2dde03f812096eb 0x1d625bcc07b06c9) (w 0x2dee07b80fb00fe 0x7025bec4c7151d 0x48229cc03f0a72 0x2d8a5bfc11b00a6)) (q (w 0x26b40e04b6386e6 0x25c0634b8185a6 0x16dc0dc853e9707 0x18e62bb8638970b) (w 0x34e2b280d30acd 0x11a25c3c5230a7d 0x148c0694b8996c6 0x103a5c5c6250ae6)))) (q (q (q (w 0xe341d544098812 0x2e364d68538881f 0x17f25c7c37108c1 0x13242824b918886) (w 0x2a741aa4b938946 0x110c28d4b95862e 0x6240c582dc972f 0xd741ad86ae9733)) (q (w 0x2e7619a885a9737 0x20ea5cfc16d0219 0xaa43054ba19736 0x190c5d1c35f06ba) (w 0x2e9e35787a6974b 0x58a5d4c5d50d21 0x11a2143c691050e 0x2e741a74bab86e6))) (q (q (w 0x19e4339830b0d32 0x2eb6321860a973b 0x2b0a5d7c0fd08fd 0x155c4238ac38c52) (w 0xd7c1de835b0b96 0x2ec6382876f10b6 0xcb442587c9172a 0x2ece19783350666)) (q (w 0x1e245dac07f0231 0x2ece0b98bb302de 0xa4c11f80a50f11 0x2ec442687cd0482) (w 0x2ecc280866106aa 0x5cc092816306ae 0x131c3058641024e 0x11cc07082d905b6))))) (q (q (q (q (w 0x1f241ae835b08ee 0xccc196835f1096 0x25ea16cc32f066a 0x21343e68093014a) (w 0x193c51a869492f7 0x10864bd84209767 0x2ecc21089df02c5 0x5cc09284c306ae)) (q (w 0x216c196835d06b6 0xa4c5d84421866a 0x15925d8c84b0f92 0x18a42ec8bb38712) (w 0xb642108856976f 0xc9c4d7835685b3 0x5bc3c481250986 0xd6c5b682d88843))) (q (q (w 0x247442142d986ba 0x115c1b285a916a2 0x193c3e684630cf2 0x2d461a7830b0986) (w 0x2db631485cd0d15 0x2ee61ae835b12b1 0xb645dc8b5110b5 0xbbc14c832096a3)) (q (w 0x24c08b80bd0286 0xd5c070807f12f6 0x203c09284c31192 0x59c0b784210f12) (w 0x18bc42687cd16a2 0x22c2210c82505b2 0x191c2808a9d04c6 0x182c1a7834d0586)))) (q (q (q (w 0xd74154831512ce 0x3c002884b0f92 0x2ed41ab400586be 0x59c0b78789024a) (w 0x29c22080169163 0x1fc04980bd018e 0xa2c42682950f12 0xb94454478982e6)) (q (w 0x4941ab87890fee 0x22c41a9834f0616 0x11cc0708005101e 0xb64210885708ee) (w 0x414094835d06b6 0x1b7437f42d9904a 0x1f24464830d01e6 0x2e007800b1096))) (q (q (w 0x2c42587c914e9 0xd3c1a98245150a 0xbe454d400f820a 0x1b761af835d0843) (w 0x29ac1538aff05a9 0x190c407860b137a 0xd74542800f0016 0xc2c41d810506be)) (q (w 0xd3c36e8353048a 0x3e22988ce8017 0x20ec00586dd90b6 0x1e2607e88b08017) (w 0x1e2400583350db9 0x20fc16c883b107e 0x18b4578400b904a 0xd741ad847685b3)))))) (q (q (q (q (q (w 0x11a401c81188dbb 0x20ec0bd86dd01c2 0xbba3c4c00b121e 0x22a608c811b011e) (w 0x1e263e68789118d 0x1a42458c1fd0acd 0xd5a467c5d309d2 0x1e224bdc021002e)) (q (w 0x1202005c00b0976 0xd644be47898c5a 0xdc42324a9b86be 0x2bc612c81be953b) (w 0x4722a1c3710a85 0x18b44754b51811e 0xd7c1ad8a7e91d7 0xd7c1ac85309777))) (q (q (w 0x2efe5b18464977b 0x1a425decbbd1085 0xe341d84bc189da 0x174c27d86909787) (w 0x2f1e357883a978b 0x20ea5e4c6410c15 0x2a725e5cb9b14ee 0x2cac41d4bcd88a6)) (q (w 0x209400587a71736 0x2c09283568017 0x65c0d98bbc8017 0x2f3e291894c977b) (w 0x4622a2c3710a89 0x5cc1ae835b13be 0x11a441d803913bf 0x2f2c3d384c3121e)))) (q (q (q (w 0xbac2064bcb86ae 0x2f46327868c881b 0x12025e5cbcb1049 0x11fa5e9c47f082e) (w 0x5e449d4bd58c4e 0x2f662c78b4a97af 0x2f6e0bc8089022d 0x26ea5eecbb910b5)) (q (w 0x2ee441f4bdf8afa 0x2f2e0928bca97c3 0xfbe23183ef08c9 0x1a740a7814d0d1d) (w 0x203c5d1864310b6 0x5cc090811905d2 0xd5c5e58857010a 0x185c308800b10a6))) (q (q (w 0x25f44074bcb904a 0x48417582e90fee 0x4c41bc80391086 0xd645e5846308ca) (w 0xd5c005885306be 0x4c618a82c08017 0x1fda5e5c48306ad 0x2f1a5f1c8471776)) (q (w 0xd741ad8bcb08a6 0x494412800b0f4e 0x2f1e14a83528017 0x216a476c45311d9) (w 0x2f2e26384ed162e 0x273a4ddc5731375 0x114c23d4be5837a 0x11ec02f847e97cf))))) (q (q (q (q (w 0x2fae313845317d3 0x2c962638b171649 0x725f6c2eb1499 0x120423e841308b2) (w 0x17431383b31242 0x1aa431b4bef80aa 0x2fce02e848097e3 0x11ca5fac1770a2d)) (q (w 0x144a5fbc35d06b6 0x3ac16f4bf989d6 0x2ff61b8853c97f7 0x2f725ffc1cf12fd) (w 0x17ea5eec6370c46 0x3ac0884c018546 0x30162678b169807 0x20945cd89df0f4d))) (q (q (w 0x277c03d8ba693bf 0x2094005835d06b6 0x12845be850493bf 0x2c0b6845308c6) (w 0x277e3d389df1076 0xed25bec4531505 0x3ec08c4ba7885e 0x1ec604c173180f)) (q (w 0x127424c84629817 0x302e605800a893b 0x20ea606cb9b01e9 0x14142508b9b1612) (w 0x304627b8a8e981f 0x20fa4efcc0b13bd 0x185c5f44c0b8d4e 0x139c5474c138c1a)))) (q (q (q (w 0x301a60acb9b1076 0x30543d3817b00f6 0x209400589df107e 0x277e36e883a8017) (w 0x1462603c4bb08c5 0xdc42344c158976 0x15c42c38be2982f 0xadc22d80d49833)) (q (w 0x115c2314c1b81f2 0x307e22988ea983b 0x25ee426801d12f5 0x2a72610c0e10231) (w 0x13ac28a4c2388ae 0x309e0328118984b 0x46407e80e113bd 0x25ea01ac09f006a))) (q (q (w 0x11cc41d84dd09c6 0xd42228515098e 0xd3201ac35d06b6 0xfcc01a49df866a) (w 0x11a409f813d0652 0x145a01ac4bb0016 0x1abc41d84e71816 0xd741ad80350f4e)) (q (w 0xd641284bb09fe 0x4fc09e825b1165 0x2f2c28a844508d2 0x2094005803510ae) (w 0x2eb201ac1770976 0x19ca194c35f06ba 0xfa41f684610c2e 0xfce0bb851487db))))))))) (q (q (q (q (q (q (q (q (w 0xaa45d6c33505bd 0x216a605c0eb1797 0x15fc31e4ba5974a 0xfb61f583ec9853) (w 0x15aa22dc45b11d5 0xe34313828117de 0x2f3407a4bef8afa 0x18f43d382e70fee)) (q (w 0x163c01a883f13d2 0x2e92615c62708d6 0x279435188570d3a 0x163c4128c2b101e) (w 0xd4602883e974b 0x2d2c42d4c2b904a 0x2e9441d858f1856 0x209e04788269857))) (q (q (w 0x163c01a8bdd107d 0x215c3518ba51076 0x73c4b14ba59856 0x110404c80c692c7) (w 0x30ae21785fa97bb 0x2ab25e8c69917a1 0x299a556c84b0f92 0x2c5958357056e)) (q (w 0x2a746064a6788a6 0x20fc4128bbd0fee 0x127a5dec453006a 0x25ec25084c71826) (w 0x109421785090a0e 0x164c03e89210766 0xd441f800b071e 0xd441f816d08a6)))) (q (q (q (w 0x131c5f4497b94ce 0xdc44a68c0f0c1e 0x25ec3fb8c0d1832 0x20fc0b68825177a) (w 0x2e845338453006a 0x130c5ce497b904a 0x299e32088250b66 0x86455681c71761)) (q (w 0xccc14581970486 0xd3c1aa82c1065a 0xc543218647164a 0x5b460c8a6710ae) (w 0x2e8c320810505e2 0xd441f8b9b1076 0x2e944bd880f0552 0x862533c1eb104a))) (q (q (w 0x1a545d885e3038e 0x68c3158aad0d1e 0xcb4199828b032e 0xd3c1aa82c110b6) (w 0xc543218647164a 0x7ac32088250552 0x130c5ba8b9c8bc7 0x299c42185e310ae)) (q (w 0xbc40b6835f06b2 0x20ec5d18641020a 0x203c01a883f1736 0x178e4128ba512f6) (w 0x1fdc54d8a9d1085 0x2e6c41d84530bc6 0x178e412897b101e 0x17d24bdc3710755))))) (q (q (q (q (w 0x15e45f14a678bae 0xe241d94aad8b26 0x3fc07c8356964b 0x153c0d1892296eb) (w 0x182c29886471476 0xd741de835b0652 0xd7c1ac884b0f92 0x12194c8250552)) (q (w 0x131c34a8005865a 0x19042f18035107e 0xca442385cd0c52 0x20945d1864310b6) (w 0x11cc007883a8653 0xd741ad8329077b 0x190c42d85e30f4e 0x130c42b88251746))) (q (q (w 0xd741ad83bc9097 0x2dd21dec5e30f4e 0x114c315847f127a 0xd4002883e9247) (w 0x57a002c5e3104a 0x1b74070800502e6 0xef426389231076 0x216c2f187a70016)) (q (w 0x215c4128ba30c86 0x1642588430986 0x178c3d380fd0231 0xe403d8356877b) (w 0x59c60d89bd077a 0xd6c23985051076 0xd441f800b06ba 0xd5a1dec5e30f4e)))) (q (q (q (w 0x306c2418b7511f2 0x178c3d3800b08a6 0x1e9a425c3bd098e 0x1afa47cc5e302e6) (w 0x144042835708ae 0x38447c815d0232 0x2c425883b0dba 0xef426385e30f4e)) (q (w 0x1284002880f077b 0x212e0f18566800b 0x159247cc005182d 0x115c1ab89238722) (w 0x118c1b986110c36 0x211c2e88aad08d2 0x268c17287f71776 0x14a415382d505a6))) (q (q (w 0x14c42968197077a 0xd641ae884d0f9a 0x1e9c002882506be 0x215c47c88430bc6) (w 0x114c0028462877b 0x20ec1948472904b 0xd6c1b88843104a 0x203c002846906ba)) (q (w 0x4fa194c857077a 0x5cc0af83410642 0x1e9c005884d0f9a 0x216c19480050bc6) (w 0x131c36e80e112b2 0xd441f835b08e6 0x209441d400586ba 0xdc45844005800a)))))) (q (q (q (q (q (w 0xd622c847e8017 0x186c2a08af10a79 0xef622183b48653 0xd322f1c17b0235) (w 0x1a9c48646dd865a 0x16cc34c86728f4f 0x9b42e548258c9e 0x24f604783b491f3)) (q (w 0x232a556c4b908c1 0x1452578c4b90d36 0x6cc1694b75898e 0x209e413811c9737) (w 0x2cfa5cec52311d1 0x2cfe35083c50866 0xc225d0c8c305c1 0x26244d18309867e))) (q (q (w 0x2e8e150829d047e 0x11f423f83991675 0x32c4b54b3b8c5a 0xb7459182e1065e) (w 0x174414d85f4974b 0xe6a5d8c67b0642 0xeac1da841900ae 0x2ef631485649777)) (q (w 0x2f8e2e686290ad9 0x2fa619c833b0dc1 0x954606c03f037d 0x9b40eb4c0f8a7a) (w 0x28f2609c54f0aa6 0x843bb4a3d8862 0x30663da8017003a 0x306e21684390039)))) (q (q (q (w 0x30b607588c305bd 0x974617c2ff047d 0xb0a618c6770ce6 0x11645ab47cf8f9e) (w 0x12dc4794b578c56 0x3bc54381a891e7 0x1c0c37f86b90dde 0x1cde24887369867)) (q (w 0xc64160824b0cd5 0x8bc11b832a986b 0xb840278476846f 0xffc1c24c3781de) (w 0x30ee4a387ee9873 0x30f619a84cf125d 0x1f040c3818b0261 0x31062c7863c987f))) (q (q (w 0x2502621c37b08f1 0x288c2334c458942 0x311e39387689447 0x312622481830189) (w 0x44a625c8ef08e9 0x139452e4c4d80de 0x2e643f7832d0c56 0x313e0c58189128e)) (q (w 0xb4a628c4b90ce5 0x6241704c538c3e 0x3842f14c558316 0x178c62a87c48bc7) (w 0x62434d8c3a98ab 0x840c24c3b8316 0xfdc24a8017003a 0x31c28d851d083e))))) (q (q (q (q (w 0x1dfc0c184491892 0x2994032828b052a 0x1ef461d87e31582 0x60e3e28c5505ca) (w 0x251a3f1c4c7156d 0x1f12560c1890316 0x3ac3e84c3b9876 0x62c0c48c4f05c2)) (q (w 0x1f140c1879d1876 0x30ee1968b988307 0x271e0c58189138d 0x2b043e24c498f3a) (w 0x173431489b8989f 0x1dbc365807098ab 0x7dc53285cb052a 0x6242a8855306fa))) (q (q (w 0x6340c380090006 0x5bc3bf4225844a 0x299621284470a0e 0x17cc2d485b30fb1) (w 0x170c238859314ca 0x6340c485510aa6 0x1f4407582250f7a 0x1fbc0c187d514e2)) (q (w 0x6243e282e1065a 0x60e3e28b990316 0x60c3ee8c3b18a9 0x60e62787c50fde) (w 0x60a3ecc30b0cf1 0x313c3f741838d32 0x1c3439741838306 0x170c263869094cb)))) (q (q (q (w 0x30ee03281f694e3 0x313e31e861305a5 0x315e32184cf0d05 0x1afa62cc4cf11f5) (w 0x61462dc457024a 0xb9408f808300f2 0x6243e282e101c2 0x2f2434a41858316)) (q (w 0x6340c584c708de 0x11bc58d84629793 0xb840c6860b0896 0x11be3e2818b0312) (w 0xa5408c808f0f79 0xffc1aa8ab102e6 0x141423984a50cc2 0x271c3ce87e10f92))) (q (q (w 0x6240c582e101c2 0x11bc32286010f8a 0x1f720c1c1830fd6 0x2f242e185cd0aae) (w 0x6340c1846f88e2 0x1fbc0c5818905c2 0x1f145cc832d1582 0x60c23785068307)) (q (w 0x62c0c482e1031a 0x2e641968ac10fde 0x2f5c3bf41838f8a 0x271c3ce818302de) (w 0x6240c582e101c2 0xb945ed41838f8a 0x1f744e3822488df 0x2b043f781830c52))))))) (q (q (q (q (q (q (w 0x6143de41838f8a 0x1f144e3879d0306 0xb942f182e08307 0x1f543e2818b0312) (w 0x2b9c3ee41858306 0xcb411284ed0d42 0x1ef45608b990fde 0x1f543e28105030a)) (q (w 0x60e3e28c490306 0x60c3e884f90e35 0x62c0c482e101c2 0x60e3e28ac10fde) (w 0x174c6154185987e 0x155e0758ba0844b 0x24aa2f1c5cd16c1 0x62c16246618616))) (q (q (w 0x1c6e0c187c1030e 0x29423bfc30b14a1 0xc2c4bf87ef0c9e 0x6143f581870582) (w 0x62c0c481830f82 0x1ef614c89f88f3b 0x1e744bf86990fdd 0x1f040c287eb0312)) (q (w 0x185c48d41898306 0xb040c287eb0efe 0x60c3e081870316 0x1f16209851c8f3b) (w 0x1e740c286a70fd5 0x1134324860a8fbb 0x24ba0c6c18d0316 0x141c495c34701e2)))) (q (q (q (w 0x271e267800d0012 0x1412254c3db0951 0x6344e384a91256 0x1d4434c87ef099e) (w 0x36c36786d70db2 0x1f743ea871b0582 0xc0c581890f3a 0x1fac0c3800d0012)) (q (w 0xe0c187c1030a 0x1f52004c4cf15a1 0xc004800d8fba 0xffc30089588313) (w 0x1d2c38086d795f2 0x5b428384a907b6 0x1f843e484cf031a 0x340c48003030a))) (q (q (w 0x130c34c86768007 0x1fbc32782c10616 0x1fac0c3818b0006 0xe0c187c1030a) (w 0xd52006c69d0c71 0x15dc2f1418382da 0x3e607c845a830f 0x17d42fe84150bbd)) (q (w 0xc53b87d08313 0x62e1968a5c8007 0x1faa0c6c4531485 0x2f52001c1850006) (w 0x1a6462a418588a6 0x36314800c88b7 0x2c7a2f1c6a11129 0x189406945fd8c52))))) (q (q (q (q (w 0x18e61728b9a81a7 0x2cfa36cc2e9189d 0x1a843c0471b879e 0x1e763068a548f03) (w 0x2ec23e0c2431601 0x183c2b647c98af6 0xadc31c45698ad2 0x18e61ed8aca8adb)) (q (w 0x1f46403808d0f2d 0x25f23eac19f1211 0x8458e47dd8a42 0x130c46289148fc3) (w 0x32c569896a8fd7 0xb14160826505ea 0xaa44b382e103ea 0xb023f7c003039e))) (q (q (w 0xaa43f781f5048a 0x9c16247ef839e 0x7dc00282a90fde 0x166c0cf8521039e) (w 0x1c741b547ef94c2 0x69416248958e62 0x74403481f6922b 0x25ae34d89689257)) (q (w 0x184c2328b8d05a5 0x18ee174863b0c22 0x25f622780e508ed 0xbde17a82f705b9) (w 0x99c132899f0aa1 0x271e075810e933f 0xb42528c8811609 0x32c55d4a5585ca)))) (q (q (q (w 0x2b0600181130222 0x1362565c0e508e9 0xb82573c70b0eaa 0x1a52580c0ed0562) (w 0x3dc3bc4b058bb6 0x168c4ff4b1b81f6 0x145a4ffc6290ade 0x1a5c4b447c58f8a)) (q (w 0x19e625e8678963b 0x121631584e50909 0x2d52247c48f0e5d 0xd044fb4b1f82d2) (w 0xa0c12d8c2e93ef 0x57c482813d027e 0x1924269868284b7 0x2cfe45f86848507))) (q (q (w 0x1b825b0c72b0709 0x2e3600184d309aa 0x14125ccc61b08cd 0x18da1edc50707b6) (w 0xc4df4b9b8d46 0x28260018a08937f 0x296a3fcc0030ff1 0xc3564a5b8006)) (q (w 0x4600180108d5b 0x1af2358c0030d61 0xc35946bd8006 0x1ae600186b88d67) (w 0x1c12381c0030e05 0xc37f47058006 0x1ade00186b68dff 0x8b237dc0030df5)))))) (q (q (q (q (q (w 0xc559422d8006 0x1b8600186e09567 0x29f217dc00305f5 0xc53a4a7d8006) (w 0x2aee0018aba94eb 0x268255ec0031579 0xc55c49a18006 0x297e0018a5e9573)) (q (w 0x2e925a6c0031699 0xc5f44ba58006 0x1f3e00187ce9763 0xec2001c0031865) (w 0x1bdc0ec4bc986e6 0x1c343a64bd58d72 0x2f3c4314be98952 0x1ae43814bcf90c2))) (q (q (w 0x30be35987689857 0xa4c3704c338b92 0xf842d84c3f9562 0x67c29087dd0a5e) (w 0x96412785f69893 0x1b0635686c0989f 0x1ae43784c5580e6 0x1bd40eb4c5d8352)) (q (w 0x188c58e4c5f8dfe 0x188c3128890963b 0x5c00e877898c3 0xf0a631c8750042) (w 0x12d460c4c658d7a 0x29f2262c4c5096b 0x319e1a78355065e 0x31a617086070aa1)))) (q (q (q (w 0x51e0a081470285 0x1b82635c19f0589 0x19ac32386450b56 0xdc10c4c6d8cd2) (w 0x6444ce4c6f843e 0x1c043a584a6933b 0xb0c0178c5c98e3 0x1ac447f4c5d8582)) (q (w 0x1b4e11686d291ff 0x1cc2639c1a30581 0x172263ac4cd0992 0xaa45fd4c7784ce) (w 0x31e60cf81fa97f7 0x31ee2d085a70ce9 0x16942d0857517f9 0x168c10788b098fb))) (q (q (w 0x168c49148b18b4a 0x1c9c1c249238b4a 0x73c16e4c7f8e62 0x2ff2641c2a91903) (w 0x7e25fec5a50b42 0x161429e4c85839e 0x281e3138a06990f 0x3ac644c1cf131d)) (q (w 0x169c2d08c509917 0x32360e7855698a3 0x18fa647c1cf12dd 0x1a04171463b8c76) (w 0x324e2418b809923 0x15a264ac58d17f9 0x113c55e4c9786f6 0x326e07a881c9933))))) (q (q (q (q (w 0x22625b0c6bd16c1 0x18243574c9d914a 0x27344194c9f85c2 0x159c2b281c706f6) (w 0x168c2d282d910ce 0x31f663e88809943 0x328e2d085a70ce5 0x303629f8c0d0a79)) (q (w 0x182a652c1fd0a7d 0xde40204ca7889e 0x3b423a4ca98126 0x17c02d85609957) (w 0x32b602e81e28ac3 0x118a657c4bb0a29 0x78a658c4730896 0x32ba491c5671246))) (q (q (w 0x2c5c1a984c702ce 0x22641458833066a 0x17cc350889d0d4e 0xa942d185a10892) (w 0xc1a659c239046a 0x259265ac05f00b6 0x78c27e805d00b2 0x15a45de862d0686)) (q (w 0xf3c11e85a30aca 0xa9465985a507a6 0x257a02cc239046a 0x2f5a4b2c4cf01d6) (w 0x1ed44e58cb781c2 0xa94659887512ca 0x227402c837b046a 0x212a659c2391066)))) (q (q (q (w 0x32cc433862d0732 0x1642d282390b46 0x212e0bf811880b3 0x168c02c86291245) (w 0x1662bc82390b4a 0x1ed44338453175d 0x18b4263816d099e 0x279a5d7c4cf10ce)) (q (w 0x227431485670406 0x5b43da8579175e 0x1642d285a302ce 0x1a54196899a975f) (w 0x2ebc2d185a70c52 0x2adc4334baf90ea 0x21d45d7889d099e 0x220447b853e975f))) (q (q (w 0x16942d0823d0472 0x272c070884a91ef 0x15a4316837b10ce 0x5b43da80890ace) (w 0xcd41a9816f0f2a 0x168c2bc889d1066 0x16443a828b0b4a 0x272e4da82dc9097)) (q (w 0x227419a884b038e 0x2072425c833175e 0x259c1858baf85ae 0xcb40e38203069a) (w 0x18a434a88b10ace 0x169c2bc88331096 0x16414585a50b46 0xd3418582d69097)))))))) (q (q (q (q (q (q (q (w 0x18a434a832d1967 0x80c14585a30b4e 0xb3a65cc05903fa 0x251c1858cbb854e) (w 0x7f465c889d13be 0x16414581c70406 0x3ac53986ae9973 0x32f617289e694e7)) (q (w 0xd4c0b38a730f6a 0xdec44e8867066a 0x159c2b486290c5a 0xa2c2d285a31972) (w 0x19e444c4cb980b2 0xd341858cbf862a 0x330614585a10b4e 0xcd444e86290d29))) (q (q (w 0x330e2d185a7065a 0x212c65c8cc11039 0xc5464e4cb99986 0x327618585a10b4e) (w 0xc2c10a88b1175e 0xa2c02c8cb9069a 0x32fc40e48b19986 0x22c41078613059e)) (q (w 0x32e410a834d0616 0x16414585a10b4e 0x83e4198cc31096 0x18a444e83351221) (w 0x212e2bd8058859f 0x15a2458c9611139 0x22c2425c5a31096 0x212c0e38207177a)))) (q (q (q (w 0x1642d285a31066 0x472425c20f098e 0x32843da8ba101c2 0x158c1028867098e) (w 0x83c1c681c70406 0x16442585791066 0x164167856680b3 0x15e41c688671066)) (q (w 0x83c263884b06f6 0x31ca02cc5a50b46 0xa8c3ca420f8626 0x21d42b1c16f059f) (w 0x226418a881c9097 0x5a43da867914aa 0xc2c42582a30f2a 0x169c19a89df06a6))) (q (q (w 0x212e309828b0b42 0x20ca167c169059d 0x82c16a48b19096 0x1c5a105c30b05a2) (w 0x83408b80fb01ee 0x1ed417282d310b2 0x82c1aa8167059e 0x31b2488c6130516)) (q (w 0x124439a84d90a02 0x11dc23a860b06fa 0xb840ea86b3089e 0x8b437f8521109a) (w 0x12462cb86fb0eaa 0x124407782db1749 0xb0c19781a3034a 0x165c1a683550582))))) (q (q (q (q (w 0xaa4591828b109a 0x3274248c0591116 0x65c64e82c08eab 0xaa43aa88810a7e) (w 0x219c4198911103a 0x1684458889d0c56 0xaa441947558b4a 0x14fc0cb88b18582)) (q (w 0x24462d285a1193a 0x258619a8af51139 0xcb42d185a71066 0x22744ef883294ab) (w 0x327452a834c95eb 0x20ca52ac7550516 0x13b434a4baf866a 0x12f4353867a98e7))) (q (q (w 0xa2c64e834c9973 0x32742488832997f 0x29544338cbf175e 0x1c5a248c9111102) (w 0x87407d80f70362 0x5bc3ca808908de 0x244614582e506aa 0x21d448881830f69)) (q (w 0x169c34a828b09da 0x124440e87550b46 0xa2c57a828b0dba 0x244623882e28dbb) (w 0x69a167c2cf06a5 0x2a040864a55805e 0xb7c19783470dfe 0x87417287b501d6)))) (q (q (q (w 0x7ac2cb81970492 0x141c43a4a81903a 0x227434a84c709da 0x169c1968335068e) (w 0xb9408b4af58b46 0x59c07080eb0f6a 0xa9c145835305be 0x219c36e88330416)) (q (w 0x11ca65fc491103a 0x1cb4263837b089a 0x10945a78695075e 0xcd457a8703113a) (w 0x93465f832d065e 0x14c4297836907c2 0x165c2d185a71502 0xa9c5918521109a))) (q (q (w 0x23dc36e88330416 0x124440e80591116 0x1c5a47bc8670eaa 0x23dc1098a2500fa) (w 0x1b74185820b056e 0x2582105c491103a 0x1b762d185a7065a 0x23de124824d0a5d)) (q (w 0x1ed417280fd022d 0x59c151879502d2 0x207414586dd06a6 0x82c24887551066) (w 0x20cc36e8cb292c3 0x82c4b08213041a 0xa2c3aa8491103a 0xcd4315889c8417)))))) (q (q (q (q (q (w 0x1aa443a44918dba 0x1d5622988668dbb 0xaea4b0c08b0765 0x5b41a942bb899e) (w 0x73c53c8946944b 0xe0c35e872a94f3 0xa41588471080e 0x7d41718685008a)) (q (w 0x2c5c642894714f2 0x20cc32181cf066a 0x11242f986a71132 0x21342d085a310ea) (w 0x8e411a82a50516 0x164445820b100a 0x32ce49d87b49503 0x201465fca791065))) (q (q (w 0x330610580591116 0x1ed40b68baf06a5 0x111c660837b12c2 0x8e411a82a50516) (w 0x17ca4b0ca810416 0x16842d184490d42 0x5b40708cb29503 0x12441a982e302ce)) (q (w 0x1b040384cb38516 0xb8c0b680ef00e3 0x3bc50546c186a6 0x9241aa4a0b8702) (w 0x1acc03886ff02da 0x1b0419783331416 0x165c65988671602 0x222c057828b109a)))) (q (q (q (w 0x20cc659c02900b2 0x201414581f503f2 0x258444e8a8110ea 0x8e411a820b054a) (w 0x25840e7883292c3 0x82c40280591116 0x321465981f48417 0xa941458833039e)) (q (w 0x1644458239046a 0x164c10542a583d6 0xa96152880512c3 0xd52540c0f717b5) (w 0xcb463948a7914e 0x31ce2f7820a97b7 0xb541538c811065 0x31ec44c8315103a))) (q (q (w 0x222c145834d0616 0xcb45e04c7b80b2 0x241a640c5a31783 0xd4c0b38cb38976) (w 0x21d46398c810516 0x3f423e42a5854a 0x227419a899a98e7 0x139c43a8563054a)) (q (w 0xa94425889c8ac7 0x32ea2b1c563127e 0x7d4185881d032e 0xa2c4ef89471906) (w 0x73c152889d066a 0x1644458563100a 0x212e0e782e28ac7 0x1ed442582cf1009))))) (q (q (q (q (w 0xa2c2b180e101fa 0x227419a80591116 0x65c63d42cf854a 0x20140e785ef03ea) (w 0xa2c19a82cf042a 0x227402c888b0416 0x272a105c833054a 0x73c19a8a791222)) (q (w 0xb3e2c28880842b 0x20cc4b082151009 0xa9444e80591116 0x79a105c20b10ce) (w 0x2fca102c055040a 0x81c65242a580c2 0x158e10585a50b42 0x8e402c81e50415))) (q (q (w 0x28ec1bd885083cb 0x82c11c8205038e 0x158c44080591116 0x1c143b745ef83ca) (w 0x23dc13885cb1223 0x5bc1aa835305ea 0x148414585970f2a 0x21d451d8a03080e)) (q (w 0x7942b188810bde 0x82c0e380591116 0xd422f7c1e50546 0x1a045048aa7061e) (w 0x141c125848907c6 0x1094298852d0a12 0x5bc1d883b306d2 0x8e4102828b109a)))) (q (q (q (w 0x28ec1bd85c50a42 0x81c50182a30f2a 0x158c440820b038e 0x79402c888b0bde) (w 0x81c4288874840f 0x158c4408a3b06f6 0x82c10281c703ca 0x16602c888b0472)) (q (w 0x14fa0f2c1970581 0x2b5a102c5a50b42 0x1642fa4207833e 0x199a105c5a10b46) (w 0xcd434443518c86 0x17be351820a8ac7 0x17bc44c8b171065 0x22745268867099e))) (q (q (w 0x25fc4d2468191aa 0x20cc402881d039e 0x222c34082eb05d2 0x82c2d285a301a6) (w 0x1b72340c20b0dba 0x189c419886718b2 0x235444e86430c7a 0x24fe2f788990416)) (q (w 0x22c24b0c69d0415 0x3d2458c81d062a 0xb9c419880518b2 0x190c49f86810f6a) (w 0x258444e85ef1132 0x1a0415d87b49337 0x25842fb8425113a 0xaee2d085a300b2))))))) (q (q (q (q (q (q (w 0x2822340c9c31281 0x114c34049a58946 0x207418a82bb10ce 0x227444c85271336) (w 0x1d5215dc9610bde 0xb24419862118b2 0x82c49f86310b4e 0x22742f788990c86)) (q (w 0x220410285a512c2 0x8140cb88b10576 0x17bc44c82bb1102 0x8162c7820b0dba) (w 0x82e31082a70581 0x2d3215dc5930be9 0x219a2f7c0d901ae 0x38426384cf08fa))) (q (q (w 0x1bc0b581110a0e 0xe8c22388050f2a 0x17e421285f50b26 0xe8e02c85a10b46) (w 0x14b2340ca5f0dfd 0x1c5a36ec53116b6 0xb023aac0c90146 0x38423a48b18556)) (q (w 0x13442e28682927f 0x266e15586d292c3 0x30aa504c4e70a29 0xd4c53785c70f82) (w 0x21342cb8335148e 0x12ec50447c192ea 0x293635b875c9413 0x7ea5f9cc711281)))) (q (q (q (w 0x304a63dc19b0522 0x1484579847101d6 0x14b406b8b5a88e3 0x19c1b586bd0a62) (w 0x11c4088810d004e 0x1bdc38e890f10ce 0x1cb41e187310de2 0x2ff4440852115aa)) (q (w 0x141c25084a3094a 0x5b442685970a12 0x222c3148ca088e3 0x21d4355879508e2) (w 0x17dc2128443088e 0x16842d181eb0b26 0x11c6102865d00b2 0x321418781cb0679))) (q (q (w 0x1bc1aa81f906a6 0x298c35e433d852a 0x44c0658af31576 0x298e290884d0222) (w 0x1a406287550d79 0x164426806500da 0x161453188808eab 0x5d42fb8a8b0eaa)) (q (w 0x1c5419e8795088e 0x219c266872d0786 0x128425184a5121e 0x165c2d185090a0e) (w 0x5b402c884d0b42 0x2b043ee433d8cfa 0x1c560b6811115e6 0x207407a80eb1065))))) (q (q (q (q (w 0x22040b681110e2a 0x132418a8c9a8e2b 0x191425185050cd2 0x2b5438a806f1562) (w 0x161444085210c72 0x168c19e84250bee 0x16442685a10b2e 0x15e4491471582da)) (q (w 0x1aac38a888b0c52 0x169411c85a309fe 0x11c440282050cba 0x296c53e81f8840b) (w 0x2b7442685970d72 0x44c63d8af30196 0xd3a38ac5210222 0x1f044194923975e))) (q (q (w 0x25d438a806d00d2 0x1f063da888b100a 0x7e2504c1671411 0x11d4239810b0a9a) (w 0x199c2d58c710916 0xd241a385c51282 0x145426388ab0d06 0x190c42685970976)) (q (w 0x21d4504886702ce 0x7441c08a3a8217 0x201408587c083a3 0x15e444087b51116) (w 0x1a842fb889d0b0a 0x11c410288750886 0x1ed402c85a10b46 0x21d422487948217)))) (q (q (q (w 0x2272102c16d02d2 0x222c43a833d0746 0x10942fa85790886 0x1642d085a30bf2) (w 0xcf42c98804867b 0x16842d1810b0bea 0x1d52085c7b500b2 0x10ac3a181751516)) (q (w 0xf6c38a806f0f2a 0x2b542678aed0a0e 0x222c2c288810a42 0x168c02c85f70af2) (w 0x248a19ec16d0b42 0xcf407a881d193a 0x16842d185f70b0a 0x1a6444e880500b2))) (q (q (w 0x2264353887502da 0x29ea19ec7b50216 0xa5403780b307ca 0x141c3ca848909a2) (w 0xcf421284470a12 0x2274402884d0b2e 0x1a9c43a816d0d32 0x2ce3da810b1132)) (q (w 0x168c05984430bf1 0x328a19ec0590b42 0xcf443a85090942 0x2cc2fc8425040a) (w 0x1ed402c85a10b46 0x29ea059c10b1132 0x1344244884d0b2e 0x2ff45718880840b)))))) (q (q (q (q (q (w 0x222c10283df07c6 0x141c267886705b2 0x164c2fb84250a12 0x1642d285a10b46) (w 0xb6619388a4840b 0x227219ec6b10e11 0x21d40b68699040a 0x2cc15d88990d4e)) (q (w 0x1642d085a30216 0xcc438740b38f6a 0x169c19386788217 0x122463842058b42) (w 0xf9622285148747 0x11c637f81cd0d65 0x1b82005c4c30015 0x168457844d1862e))) (q (q (w 0x191424486648beb 0x39407486bc8cf3 0x191c18886668e2b 0x1d5619a834e8e87) (w 0x3ac0248047193d 0x31d436280728f6b 0x76437d86f28f83 0xcdc19887029247)) (q (w 0x81610288989413 0x1aca52dc6a718a1 0x7d40fc80ef0052 0x9b41718a639602) (w 0x1c2c3b385c918ee 0x2b7642685970e62 0x464028808b0159 0xc1c05983cf0472)))) (q (q (q (w 0x146059817b0472 0x7240e680251865 0xb7c17187170562 0x14407080f701f6) (w 0x131c33e884d042a 0x2cc32186850816 0x8144198335162e 0x45c03c80ac80a3)) (q (w 0xb941e7823908de 0x73611c83070166 0x71c04181b1042d 0x3dc07d82e30e2e) (w 0x201417281cd01c2 0x2cc02c817b00a2 0x2c5c26383350cfa 0x2cea028c2051066))) (q (q (w 0x2b4445811900fe 0x20141bd8cb514f2 0x5ec18381cd08fa 0xf3c11c87e701fa) (w 0x20cc58b84c70cfa 0x2cc0288867040a 0x2b652d889880a3 0x2ca0e6c0390241)) (q (w 0x2b443a420582f6 0x1a1420583a2815b 0xf8c4198335162e 0x190c18a86671282) (w 0x20744268597015a 0x3022028c87500a2 0x22cc38b80ad80ea 0x4fc0a18125007a))))) (q (q (q (q (w 0x2cc11a84bb08d2 0x1a8422485588747 0x7e40f382950f2a 0x168411c806500aa) (w 0x79e40281c700b2 0x4822acc1c705c5 0xe942b34a5b8302 0xa54642888b13fe)) (q (w 0x168c11a808b0f2a 0x2cc2d2823d0fce 0x184460343a580ca 0x20cc0f383a515e3) (w 0x8140598119100a 0xe9625d846883cf 0x168c2b78567073e 0x2f6c171456f8b4a))) (q (q (w 0x169c2b7888b039e 0x32b457880e10b46 0x20cc11c880503ce 0x32f443a8051113a) (w 0x79e43a80b3040a 0x17d419582050745 0x227443a823d046a 0xb02028c1e700a2)) (q (w 0x5bc3ca41e78486 0x14421284470a0e 0x28c0928716840b 0xc1c0af8795004a) (w 0x1d9c0b3816f0d62 0x101c56e85c907b6 0x1a2449681c912b2 0x3bc07689cb115a)))) (q (q (q (w 0x8544af833501c2 0x8f411c88330686 0xf3c27f84fd109a 0x2274267846b07a6) (w 0x17da1d1c80500a2 0x17fc2a843cf840a 0x168c2c983ce87a7 0x133c1e7c0590b42)) (q (w 0xe8e44e83a300a2 0xaa4160819f18f9 0xc0e78b008adf 0x67c0cc80039116) (w 0x24cc160856f005e 0x15be154884d0b2e 0x17d637f86d101b5 0x18a416a8b371115))) (w 0x6d18c26 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,175868887271766493773301175741142147869037709108748292),(2,67),(4,572010485164728345),(5,16980418775),(6,140204444541112),(7,17114521753),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,1108007568822427798),(40,1925216),(44,1925297),(56,19948161548430509430849540),(86,10268844167),(89,1925272),(105,9187550532977523703905),(122,8412530502476195242009),(124,127008022667411),(133,8523726907),(143,101165338640520),(149,1126021967399051411),(152,68723033915428),(163,122610311987340),(178,7674638263316085088398),(193,53330340872217),(194,136904097587350),(195,140204444541154),(196,77380624464302782478155950),(197,9445881522749001416767),(198,16980386007),(211,10773132750418941878276),(212,10773348923201055662084),(223,810742502202318980),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(230,887310292400414853),(232,463926292795170823),(235,10846928735012546469894),(236,10847144907794660253702),(237,10847144912193109417990),(241,95668787273862),(242,90713736257586),(243,270245118056210477),(244,126455515504774),(247,2029367050631890780169),(258,15772295262),(259,486445391383273513),(261,75566940541927557052145700),(263,55528894382125),(266,572013783363805225),(274,1153061707910340784),(278,1806001728584532012),(283,138551150149807),(297,1153052362061512877),(301,579423041885843644115089301654),(309,30239925592079),(311,1802445),(316,68009752131199995640807559),(320,74357498236005667501834374),(321,69826371084375),(323,77380661294717441678770326),(338,1108003719927357575),(345,14905230450026009223186),(349,1153052362329686185),(359,15772491876),(364,139105000063157),(379,33539064520742),(381,262462330902642123870004674578),(387,9371945884229978734734),(388,1148555356550946997),(397,981902380337037398),(399,9335106447525834768546),(400,1139539361270186146),(401,633902378211967181994618953890),(402,140204712566957),(404,70126147096801536703266948),(414,1373634171439726596),(424,69827377856572),(427,80273342496835),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(437,178125984538628),(447,463924642990972935),(449,1468220762757849094),(450,1468229558850871302),(461,1035945575865442438),(465,17047576663),(466,1843396),(477,563005484933161020),(478,127558449922184),(479,184724061036560),(480,269902968788186869195566759980),(481,15053020595190753755202),(483,923326993851793540),(485,932334193106534532),(487,15771967582),(488,986377388634980484),(489,67627347927078),(490,119860593524899),(493,53332622811168),(498,1013431976714305681),(502,140754468610253),(503,1720525),(504,9445804950007913750725),(505,123709958095056),(516,38387453479846891496267846),(518,136905707823257),(519,1044962121573073092),(525,83016819294246),(528,441397847553171511),(552,1751949738842415122),(557,140204712976574),(567,815244451555491985),(568,17613609726801645310645872814238875652),(574,122060220711062),(577,1720453),(578,9408852905719624155286),(583,1801492083522560018),(584,129207045185591),(585,4685896383670841393178),(589,9371954918370892693659),(590,1794203),(596,1567320846287716433),(602,9335047910078071111704),(610,1139532215585275928),(616,2535563670948496279326199804018734),(621,7181475908),(655,121510397182038),(658,15436906723),(660,37782953708079925550268453),(668,1049447026616762533),(673,125905088258108),(674,129757943210148),(683,423386197419933721),(684,91813382119446),(685,12349284502),(687,572010485164728352),(688,999908531435151495),(689,69826371108919),(692,1071984270166769830),(694,1031423831812808851),(695,581858114814575875250798837801),(709,77682671420237203461447816),(727,1639370194458083372),(728,1639378441399271468),(734,77380034150470326601253037),(736,1135037413527748780),(740,1648378493358686254),(741,1648386740299874350),(751,1144045712428351662),(753,140202833838287),(758,486444288650321940),(759,144296838723706290810587421937615168020501),(762,262460819450183656762079592452),(766,1148554809681100897),(796,68726255394893),(797,9445854463213723517081),(806,14905536733288342437946),(813,1144052860663341242),(815,563009333827764284),(816,1153060607592603709),(828,68726725271643),(832,2150098843603716468584700197396484),(838,1153061709118619823),(840,1153061708313116862),(841,125355601207437),(854,1751936540138848260),(855,391858252256043033),(856,1769950938648330244),(857,1787965337157812228),(858,633901471222454571343560442028),(859,1751958533056086060),(860,1823994134176776196),(861,3318039),(862,1842008532686258180),(863,945855437886111891),(864,132044015058570839814289889998822478782468),(866,3252489),(867,3285257),(868,3318025),(869,3350793),(870,3350799),(872,631424079875721634433020067881),(873,38085074311363111413989420),(874,3318037),(875,4685909891720273322016),(876,1121523862712123545),(878,88255311515560969450618884),(880,262470492037476332793191841836),(881,3350807),(882,3318043),(884,3350817),(886,3219749),(887,3252517),(890,3252519),(892,3350823),(893,1769972931565568044),(894,14646976032994075500562),(895,1783483730447679532),(896,14352044320389790793794),(897,1819512527466643500),(898,1842030525603495980),(901,14499618272979467206722),(902,14794766178158820032578),(903,69826370846779),(904,1153061709319471277),(905,30239791374368),(906,15089828501747556081668),(907,129202415255684),(909,9408974512256620175567),(910,3252549),(911,3285317),(912,3318085),(915,3252551),(916,3318087),(918,14942340130748496445506),(919,1801489334743490578),(920,14610298737421724516418),(921,1837518131762454546),(922,14757962780698666025018),(923,15053110685878018891834),(925,932341890627543180),(927,3285329),(928,3318097),(929,68726724976693),(930,8412683654554367066212),(931,103366240133157),(932,3318109),(935,3318111),(937,80273342496875),(938,69823015346208),(940,756685010740740136),(941,1026900988382969956),(943,1134987379439861884),(949,1143994578694602878),(952,963850593599782998),(953,80273342496822),(954,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(957,810728206269186100),(959,140754468945981),(960,140204712927394),(964,1040449725517054102),(965,139103321735302),(974,9261305965378909757502),(979,1139536614907412668),(980,486444289657053225),(986,391843405828792327),(990,7674633757517434462344),(992,144295842390971137499199861702962712723460),(994,1153045214430617760),(996,633901773380122498155723169954),(997,454900949786730537),(999,2150098844208105591415719610859524),(1000,1116968032187777040),(1002,454893802491289620),(1004,1139548160517701693),(1006,463926291520200745),(1008,8634058124478226407589),(1009,15503908959),(1013,17181941941),(1015,463926290647785513),(1020,2150098844208105591415721020260358),(1032,15369773192),(1042,140204712960220),(1043,8412544059460740653206),(1054,1117012568181407864),(1056,486444289120182308),(1058,9408893443614701092999),(1060,9445872513899875238061),(1061,463904850170945558),(1063,114362498228360),(1064,123708347064456),(1066,1116972980930379896),(1068,828761849185247365),(1070,1153045214564942031),(1098,32039854985043497856811012),(1106,139105000063164),(1107,1139548160516292640),(1108,1116991674373054614),(1109,69827377741886),(1110,69825297276990),(1111,1416241616446957777358985134688689933623803908),(1112,32989308690468),(1113,108313439240333),(1114,140202162667727),(1115,563003286044123168),(1116,950367834143244420),(1117,113260906021007),(1118,1153061708313116883),(1119,67624126308374),(1120,1013432525396541492),(1121,51682885394454),(1122,2056412),(1123,120957151789188),(1124,34088551882774),(1125,1153061709319864540),(1126,1148539965200285846),(1127,1153061707440578750),(1128,103364831633548),(1129,84122774044758),(1130,140204444549304),(1131,60480052568134),(1132,17181909176),(1133,12950091770787864870978),(1134,140204712886460),(1135,833250051756556328),(1136,123705327009928),(1137,140204713124072),(1138,140754199969961),(1139,1139538264443338948),(1140,139103792046306),(1141,127008023134358),(1142,135255031472281),(1143,69826371108947),(1144,968383332164452484),(1145,15101214925),(1146,70730204196258027511496836),(1147,55531914371117),(1148,1648386740299874343),(1149,69827176415287),(1150,140204712927420),(1151,19949268380100378662846468),(1152,855768601864618126),(1153,135802304004277),(1154,999883789940473998),(1155,140752589652128),(1156,30240126828564),(1157,136905774579798),(1158,1153060608197492924),(1159,1802455),(1160,1652879341253935148),(1161,68723436609568),(1162,454892702778163205),(1163,7896039713597162946600),(1164,10268885128),(1165,2072786),(1166,15369732229),(1167,833250047327371304),(1168,127557107761288),(1169,262474118076930293647676858374),(1170,205),(1171,1031445273564848297),(1172,1044936279962443912),(1173,463893304023654407),(1174,69825498669118),(1175,572008835561537558),(1176,98409981984790),(1177,32989040254996),(1178,9076816019291618558130),(1179,1121523314164293758),(1180,15570935944),(1181,87971199107217),(1182,1044949475913965721),(1183,83019436843090),(1184,69827377725500),(1185,137997098647612),(1186,69822679744544),(1187,69822679760934),(1188,454896551270432809),(1189,628941247698974383220416757902),(1190,127558718603428),(1191,9076816018191838306482),(1192,68725651243059),(1193,9371909852130196578344),(1194,936832844864536709),(1195,1121531562716111001),(1196,572010484829143110),(1197,13540387581146570522690),(1198,274854729019115366590001463342),(1199,69825297047574),(1200,572024229798355023),(1201,4685936918815998140457),(1202,572010484828921881),(1203,34088551882790),(1204,9445881522749001547998),(1205,9408979023553500029150),(1206,68727664902197),(1207,454892702644117542),(1208,14094467165),(1209,32989040255012),(1210,69827377455136),(1211,67627213692964),(1212,16980336855),(1213,127558718456006),(1214,47833453633555),(1215,69822679785510),(1216,68723637919776),(1217,633901471222454571343560704204),(1218,563003283896442905),(1219,101716705206406),(1220,1148555905367113890),(1221,68723033899040),(1222,4685909891719534927897),(1223,30240126844950),(1224,11878760480),(1225,999903583431557270),(1226,184665178586136593),(1227,463926291117498400),(1228,563017029805252677),(1229,311992928758668593755471593516),(1230,8634116660276118233255),(1231,463901001477644326),(1232,2435204417556077133828),(1233,1053946228801650850),(1234,21104030009139818081447655068085469228),(1235,141303955308668),(1236,1126021967399051474),(1237,140202498285778),(1238,101167217918125),(1239,990895282853126277),(1240,7181475876),(1241,9335097462319832473764),(1242,69825297104947),(1243,247720521641435143),(1244,9445881522749001547966),(1245,140754200355045),(1246,1761476),(1247,38387896255756103330676780),(1248,238708374114467845),(1249,1720413),(1250,572010485097619526),(1251,391843405828882440),(1252,391851654179504150),(1253,572008833883758630),(1254,391851654179504153),(1255,1044961022799282309),(1256,47833453846550),(1257,120958896832659),(1258,115460667523219),(1259,2072723),(1260,120960977436832),(1261,32988100558865),(1262,9371594577064052989984),(1263,69823015346224),(1264,1135011022027194523),(1265,76170444054393367708303500),(1266,140754200363223),(1267,101166412464281),(1268,1121531562716209305),(1269,59380406312996),(1270,1802309),(1271,216195324518277137),(1272,1153052362061488304),(1273,74357129206533206764601396),(1274,495452589698629654),(1275,9408839390520346411162),(1276,7674638264415596716168),(1277,1121523316177813670),(1278,990895283725664401),(1279,631419243840446821342454792354),(1280,9445881521099733999806),(1281,60480052568102),(1282,1837529677708247086),(1283,136904567349432),(1284,1819524075560099884),(1285,463918594066268167),(1286,16711999672),(1287,6789217068524942598277),(1288,1153045214430601376),(1289,1153060609605869629),(1290,69827377872990),(1291,1153045214564933792),(1292,101165808427141),(1293,14093983877),(1294,14765072517),(1295,136904701681848),(1296,1153060608667295932),(1297,990907373521223716),(1298,53330475089945),(1299,9076843046387410083975),(1300,9445881518900173889726),(1301,124806919266468),(1302,8781690634858913120422),(1303,9408911461862038323366),(1304,69827377856604),(1305,30239858483222),(1306,2023644),(1307,9482639885311252045960),(1308,990895283188793477),(1309,56631627399206),(1310,1071978770998018193),(1311,127008694124680),(1312,12349513891),(1313,16980386002),(1314,9076870068535266418886),(1315,69827377872958),(1316,119688342092277903713206338),(1317,633902378211967181993612247202),(1318,1643872141999194156),(1319,16711950520),(1320,1026940575633997924),(1321,14765670469),(1322,10773132750418941878293),(1323,614087176374680818892150145176),(1324,563009333827960868),(1325,123707407409288),(1326,9445881522749001416894),(1327,14647012062339038109700),(1328,495452590638030889),(1329,982950687764386498554651525143),(1330,262470492332655769768214151186),(1331,9445795942808591663279),(1332,118209446625427),(1333,14429888659),(1334,34088551628819),(1335,34088551653395),(1336,1153061705090981983),(1337,391851654649405465),(1338,37480611392548597437677612),(1339,2072791),(1340,572013782222954537),(1341,37480611536681379444654146),(1342,1819512527466668073),(1343,463924642386993193),(1344,828755250437578897),(1345,16980263117),(1346,69822679752751),(1347,247725470047715335),(1348,1144034165945630846),(1349,936845490254913669),(1350,9371972879435973804068),(1351,14899929223),(1352,16912310332),(1353,1761373),(1354,8389484636),(1355,69822209974304),(1356,70126220726137000102527111),(1357,55529833930793),(1358,1876178),(1359,68725651243067),(1360,69827176046639),(1361,9150431836806961201304),(1362,454889953395154949),(1363,37480722203628425615786028),(1364,9408947493957323702462),(1365,37480722203628425615786033),(1366,139103322128580),(1367,486444287844851717),(1368,32039854998555396720312336),(1369,2576128491365168170659189658861612),(1370,16846127300),(1371,15503966423),(1372,37480722140567033904218156),(1373,342311506240749574),(1374,2435204416456364179460),(1375,1148557009711120606),(1376,2804215865172004241414),(1377,1148555359436914878),(1378,56631627382820),(1379,8389361723),(1380,1071986469190107312),(1381,423386199231766547),(1382,1824002384541089808),(1383,9335169493521698947224),(1384,53332622934041),(1385,56631425687559),(1386,463924644199129120),(1387,59380540940324),(1388,1468220762757849127),(1389,224305472905220),(1391,178126320082948),(1392,9445881511203122577584),(1393,59380540940356),(1394,55531578957860),(1395,311992929976338370547801489474),(1396,8523702366),(1397,69825297104955),(1398,8523595835),(1399,1071986469189845137),(1401,56631627014151),(1402,9076856474162224930871),(1403,1044943978355630216),(1404,572024229395554336),(1405,563017030409003053),(1406,1819515279198765102),(1407,108312969494662),(1408,47832447107091),(1409,184668476852469765),(1410,77078245480481981489201327),(1411,563017029805285453),(1412,14765711556),(1413,572024229395554366),(1414,1071978770998018190),(1415,463926292258414633),(1416,127008023117960),(1417,136354073288824),(1418,113809185407112),(1419,69827377741879),(1420,633901773896631307477961785506),(1421,1008890439305035872),(1422,1148557009912447198),(1423,32988368936977),(1424,69827243204646),(1425,56628540227631),(1426,1044962121103302792),(1427,436899746557460497),(1428,68915708509054978114191514),(1429,1761413),(1430,68722698330144),(1431,135254360342735),(1432,1044949476047986823),(1433,127556637565063),(1434,127557309087877),(1436,83017289097254),(1437,8523395679379461947524),(1438,9371914346387263750270),(1439,572017629976780822),(1440,140754603188429),(1441,936844940499099788),(1442,108308808376356),(1443,8633904988345255444642),(1444,463901001544548359),(1445,17114800360),(1446,144296838723706290810476723457673614475268),(1447,56631426162767),(1448,101166412406934),(1449,9408902454662783434928),(1450,32988368994321),(1451,140202431144134),(1452,8412683654553561759844),(1454,1148553160413692102),(1455,68725651431484),(1456,30830486412040401280090116),(1457,108313439436965),(1458,1035950524204638342),(1459,756688860172288040),(1460,141302345269409),(1461,1139548160517742812),(1462,1153061709118496990),(1463,16980385988),(1464,1153060609606852828),(1465,6789217058628868055173),(1466,1013430876397371487),(1467,828750302635237509),(1468,7785255666367503343748),(1469,6198795142532256833576),(1470,16980304077),(1471,101165808427143),(1472,8412544059460740776068),(1473,7674638263316085088392),(1474,1044961022799421613),(1475,1062977070912282788),(1476,120957823156389),(1477,1121527164602982497),(1478,2576128491667288936085707345477676),(1479,15369732306),(1480,1153051262550024368),(1481,563003285842878496),(1482,68725651120160),(1483,140752589668512),(1484,15235514564),(1485,139104933036264),(1486,139103792062693),(1487,53327991848980),(1488,423386197419933718),(1489,9408893419422357930129),(1490,17614360195764021198591594200123359236),(1491,127557241962632),(1492,1153061707239112879),(1493,1802373),(1494,69822679760918),(1496,2576128490155799620174094440783916),(1497,9076870068535266394319),(1498,720660063086321797),(1499,1148545463832297679),(1500,69825498636355),(1501,8818588628804915822788),(1502,9408911461862038323398),(1503,115460265017509),(1504,1153061708313141311),(1505,1044962121572974728),(1506,140754602811582),(1507,34087612186641),(1508,127556637491333),(1509,69822679785494),(1510,1876183),(1511,8560253110688288637014),(1512,140204713099439),(1513,1108003719927685270),(1514,252559716987521837668862312452),(1515,10268885137),(1516,2089209),(1518,923334691372802184),(1519,17181909223),(1520,123153825849411),(1521,1148545463832068262),(1522,1044961022799421573),(1523,135254830145734),(1524,307041169708493862060008505410),(1525,136904097587335),(1526,1121523864993865881),(1527,9187532518028922773672),(1528,136905708339425),(1529,2576175536713659888926703575646268),(1530,140752589668572),(1531,6308945987),(1532,1153045214430625999),(1533,391847256133115929),(1535,572013781216305193),(1536,9445804950007913455761),(1537,391843406298685448),(1538,572025878663061559),(1541,572004985123282969),(1542,71335183677961894102401192),(1543,584377824689863841435209760933),(1544,14430101639),(1545,88859848212345678522023942),(1546,1153045214564843680),(1547,1876188),(1548,981897982155882520),(1549,1053966022494265479),(1550,1802387),(1551,15503909014),(1552,87971198992407),(1553,1876115),(1554,1013430876397756576),(1555,87971199107081),(1556,1121531562649125033),(1557,262463237744553761983627837444),(1558,423386197889835033),(1559,1652857348336697348),(1560,633901773896631326170330546338),(1562,563000534513369133),(1563,391858251249369095),(1564,1468229559052197894),(1565,75319298277412),(1566,572010484828921878),(1567,2150158271677774314969489413120046),(1568,16712122552),(1569,109407715909654),(1570,121504558719036),(1571,3006791),(1572,110016824841387825380556841),(1573,572017632124526614),(1574,184665178586120209),(1575,1071984268623061157),(1577,116010826244260),(1578,19948751844240868136501252),(1579,572025879535558743),(1580,572024229395619895),(1581,12147933331),(1582,2028404386586195586886435954900998),(1583,262460819745340580137078677510),(1584,136905774579814),(1585,1008926177124515936),(1586,262470492037476332790507159556),(1587,14905446626106859135008),(1588,495452587550883862),(1589,454892702778335252),(1590,2535563674273558801107693089439788),(1591,8560118009301034123397),(1592,32040076413534073967444034),(1593,122060220711065),(1594,119687567288493311217205314),(1595,1648378493358686257),(1596,454892702644117512),(1597,55528357437448),(1599,262474119257666047147430658054),(1601,463904850171043881),(1602,463901001410486280),(1603,129757741859012),(1604,463901001746030614),(1605,3800421122591875735577),(1606,3800452665381587591193),(1607,3800484172986658979881),(1608,4685972946511357853718),(1609,8412661154700521259176),(1610,15772459177),(1611,1071984270166507591),(1612,26297199033400584453537796),(1614,15771082805),(1615,3210048751038498021398),(1619,549493036447842323),(1620,1031414484353220741),(1621,423386199232012307),(1622,95668787273879),(1623,123709957996704),(1624,120952588001350),(1625,17181712544),(1627,10268844055),(1628,139104060448956),(1630,99517145022617),(1631,1058415738333216809),(1633,1058472920923758647)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20742d085a705b1 0x20cc36883a285b3 0x168c1028ac88da3 0x27fa102c0590b42) (w 0x8d40e382db1886 0x1f9e2d2823d0fce 0x66c44085710a7d 0x65c01486b90e06)) (q (w 0x2e840fa81f901de 0x16842cb87e71602 0xcbc1d1884d0b4a 0x1c22d2c8330666) (w 0x321458081f50052 0x169444581cf1416 0x414426816f0692 0x1c602888330166))) (q (q (w 0xffc23c808b1841 0xa5425187950e5a 0x319c282850707b6 0x165c0b9807106aa) (w 0x14441980b3109a 0xa41258c2a80e3 0x140464281f50cd6 0x14442685970692)) (q (w 0x222c0e78333065e 0x19aa2d2c4c71986 0x1cb4252850907ba 0x282c58085a518ce) (w 0x1324661888b039e 0x165c03884c7099a 0x1c60288833109a 0x222c0e78cb705c5)))) (q (q (q (w 0xa543ca80b3040a 0x20144198071069a 0x7c401986b88b4b 0x30dc07680dd03da) (w 0xf841f386d505ba 0x29f43708603117e 0x2b1c5af86690cd6 0x165c26684c90a02)) (q (w 0x22640598105109a 0xd34146829105b2 0x16940288833069e 0x201416c889900e2) (w 0x1e5404580c480e3 0x1b8409f842702a2 0x14141ed84a10946 0x2bd434a8425098e))) (q (q (w 0xccc1a283470da2 0x165c2d185a7065a 0x20cc1d18059109a 0xc5c187830b00a2) (w 0x1b020f8c0b302e6 0x321458081f50052 0xd2c102888b039e 0x144419884d02de)) (q (w 0x2b522d2c80503e2 0x814239888b0c0a 0xa3425186e107fe 0xd4c283850507b6) (w 0x14442685970b4a 0x20140f88317061e 0x16842d18aee840b 0x1d1c0fa45a580b2))))) (q (q (q (q (w 0x169444581cf05ba 0x20cc0b7834b0f2a 0x20140f8830b00a2 0xb3c2fb45a59132) (w 0x129428484250c72 0x16941a9828d0dc2 0x7c410284cd0992 0x168c038830f062e)) (q (w 0x16442685a10b2e 0xb6444c8051103a 0x13243704071900a 0x168c34c82ba83e3) (w 0x7a2102c0590b42 0x6c411082170af6 0x11bc54080fb0e2e 0x5bc3ca82178112))) (q (q (w 0xb9402880590472 0x8e410b42bb8166 0x85e05982e500b2 0x1b82167c4a5164d) (w 0xd3c1328293065e 0x20cc426859706aa 0x1c14147871285b3 0xf0c16c830f062e)) (q (w 0xf3c26684c9059e 0x226415d82170f2a 0x21342cb8071040a 0x207441983a300a2) (w 0xcbc199856e80e3 0x8160388833069a 0x2e8410bc0ef0d65 0xcbc37f42bb9602)))) (q (q (q (w 0x7b415d896705b3 0x8140ce8199051a 0xaa442685970582 0x201464e80711066) (w 0x330c001420580e2 0x21342cb832f0666 0xd340f689668007 0x6740cf81990006)) (q (w 0x19d2001c2a90582 0xc2c18a88990d32 0x201410284c70006 0x20cc1d185a10b4e) (w 0x68c381400380e2 0xe0464a86b91102 0x11d423c888b089e 0x21342cb82db0fce))) (q (q (w 0xb0401780030746 0x1c441982a90586 0x1ab436780da840b 0x2c045d080ef0577) (w 0x21341978333040a 0xb0401780b3020a 0x1c441982a90586 0x3bc07682ba840b)) (q (w 0x414426820505be 0xb0c160802f0166 0x327403888330552 0x754505420580e2) (w 0x1bbc63681a8879f 0x165c37086ff094a 0xd52237c051109a 0x11bc1218c350a02)))))) (q (q (q (q (q (w 0xccc34886991132 0xaa42d1832d065e 0xa5a237c051098e 0x5bc07780ed067a) (w 0x259c16f82630486 0xbc237834d069e 0xe8c42682c30582 0x7ac03888330552)) (q (w 0x81426484cd0006 0xe0388c9d00a2 0x1c613482710aa1 0x24ea102ca6b0e2d) (w 0x59c0b7879501fa 0x124402880b3069e 0xcf6419800310ce 0xd344b381ed0581))) (q (q (w 0x1d410243a38552 0x5bc08c87950072 0x243c250850502ce 0xc43380b3137a) (w 0x2cc07e881d00a2 0xcf464e800310ce 0x8160b78bc680a3 0x2274445837b197d)) (q (w 0x201423e847f0c5a 0x219c2638453119a 0x86a19ec0510006 0xdcc1cf82e5038a) (w 0x11940478b51192a 0x16411c823503d2 0x158202cc0b308a6 0x233431680590686)))) (q (q (q (w 0xcf4229847d08fe 0x219c059823d0472 0x3f402884c70006 0xe059800310ce) (w 0x14603480e9021d 0xe14024804f03f1 0x1af41c0847680b3 0x101c2e540b38e2a)) (q (w 0x123430542359476 0x11cc2038a148473 0x16b4333423d89aa 0x11be02781f6867b) (w 0x182a248c6470ccd 0x153417145618a96 0x25ba2cbcb3f0adf 0x1ae415945a18a9a))) (q (q (w 0xc4c0d182c68567 0xcf618b833c8b47 0x15e42d2c4430755 0x1b0603d875e8b4f) (w 0x2c0a248c30f0921 0xbc0fd46d1804e 0x16743054713804e 0x15e45f147178b3e)) (q (w 0xaa40cc88ae8e8f 0x28c0314795833e 0x192c17a86868fcf 0x20760c08906900b) (w 0x182a419c3111161 0x180c332484d85fa 0x219e3a3888e8ccb 0x207243ac2ab14f9))))) (q (q (q (q (w 0x124237481d897a 0x12c02281f688df 0x1d82237c46f08ee 0x1f6416148818d66) (w 0x222e35388148fb3 0x20aa44cc6150a79 0x176c4b5489d8d4e 0x15c429e48af8c52)) (q (w 0x22fe0768a6c9163 0xe120dfc5bf037d 0x148c45845bf839e 0x8fe001823e9163) (w 0xc8235ac0030d69 0xc4d143218006 0x24ee0018982919b 0x292a18fc003063d))) (q (q (w 0xc00b49838006 0x76001801c802f 0x2112010c0030041 0xc58c48458006) (w 0xc8e00183229347 0x23d24ffc003168d 0xc61848f58006 0x292e0018bee9417)) (q (w 0x2e8a3e4c0030f91 0xc60d4a6d8006 0x96e001825a9503 0x26723f0c0030fc1) (w 0x2a5444b40038006 0x1406588fe933b 0x2b7607b875e9593 0x1dea577cb7f0236)))) (q (q (q (w 0xccc3814af1802e 0x2b9e5d88ae695eb 0x2c0e00b80210ee5 0x5c58cc0210ebd) (w 0x2c9e21c842d1502 0x1dd259bc32711b9 0x2d1e00b8021003a 0x2bc25adc5810755)) (q (w 0x14fa5d1c021003a 0x16de2c381af0b6e 0xee61db83b909b1 0x136600b80210eb1) (w 0xc7c5d4c3411751 0x2ebe1a0823e863f 0xb025d8c3150cd5 0x7458c4bc78c06))) (q (q (w 0x90c1a64b19802e 0x1c0a5edc2c118ba 0x19a25f7c30d0626 0xd041434bfd978e) (w 0x18a41a08b04850f 0x301e30e856a960b 0x2372604c5931721 0x2f218fc699063e)) (q (w 0x50c0a583210532 0x2f20a5c093027a 0x19c0884299814a 0xa6c14f823e9837) (w 0x25c093823e9843 0x30c61908143027e 0x96a619c5211825 0x164c2fd425b824a))))))) (q (q (q (q (q (q (w 0x7426c4c378886 0x2c0e00e8b0289b3 0x22fc621c26903b1 0x3dc12d4c519602) (w 0x10cc28c425b803e 0x2a841a64c6d8d4e 0x161c2d9889898fb 0xaa438b489996e2)) (q (w 0x26ce0d789b29903 0x325607b80fb10a9 0xc2264dc5d10acd 0x432184c23f1312) (w 0x13ac41e4c9d81d6 0x328e279883c9943 0x14fa652c4f30d21 0x1dca65ac5b30b0e))) (q (q (w 0x1aa431f4cb781ee 0x3dc3ad4cbb8b22 0x330646682d6997f 0x330e2c886a30c7d) (w 0x8fa614c6251851 0x3dc3bd4cc584c2 0x33262d68b8c998f 0x2fd234ac5dd0d29)) (q (w 0x18a44b54ccb897a 0x13ec651496b8bb2 0x333619f8c209947 0x326e11f80031935) (w 0x2b7263ec33718f9 0x10441cd4add81f6 0x15a21cdc3b1076a 0x3ec65b4ccf8b86)))) (q (q (q (w 0x3ec07b876a996f 0x334e0b7842a99a3 0x7a266ac0470aa5 0x29342d74cd784ea) (w 0x264e19f8992949b 0x2fd266cc2eb1975 0xbac4724cdb89da 0x337637a8c7491cb)) (q (w 0x337e1c0837d18c9 0x312667c37b199d 0xcbc57a4ce1814e 0x176c1a089b895eb) (w 0x1ac4e049b98c52 0x1f1c0a58cb699c7 0x184c06a414b8112 0x13cc27d8b0299cb))) (q (q (w 0x33a6190867699cf 0x13142dd84fb1305 0x1a3419086770cea 0x32d2262c79f0c9e) (w 0x6743ca4675831e 0x19ec2d487a88f2b 0x26560b58994996b 0x2c0a626c16b1899)) (q (w 0x19842f64ceb89c2 0x162431b45ed858e 0x33b62e785688cc3 0x15023dec08d0f79) (w 0x15aa0dfc53d037e 0x23c4944cef80ba 0x176e2ed85669253 0x33b2678c5b31059))))) (q (q (q (q (w 0xc2ed4ced8712 0x1ac2001c629047e 0x173c54445db804a 0x16ec11f4cf38b9a) (w 0x33de19f823e99eb 0x2eca4fcc29d13f1 0x71c6674bb38b9e 0x2ebe19f8bae999f)) (q (w 0x2fe25c3c571170d 0x109c2834bf9885a 0x33ee35c8bee99f3 0xb0267ec4f309b1) (w 0xdc2a04cff8f2a 0xcb45004d018072 0x1a603481109a07 0x341633b89b90641))) (q (q (w 0x33b20ccc1990581 0xf7c55d4ced8af2 0x27de27d89f69a0f 0x19d240ec6a71039) (w 0x15e45d94675832a 0x2ae61238ab89767 0x2d8247fc00511fd 0x23341844b6186b6)) (q (w 0x31fe1ad8c7e8613 0x267a1adc35b19bd 0x1c628499f83a6 0x131634c84c498a3) (w 0x26fa0a5c1750295 0x187c23149bf95d2 0x337e19384c305a2 0x282a684c6a511b1)))) (q (q (q (w 0x3062457ca5d115e 0xcfc4d14a5d89e6 0x193c3ed83411347 0x2fe467585129a17) (w 0x1384256851299d7 0x19ec3298cf49a1b 0x328267ac3210cee 0xc843884ca189c2)) (q (w 0x1a644c98287047e 0x8946668690850f 0x2ea467a42258ba6 0x1c462c288e68643) (w 0x1722473c07b0765 0x268c22d4c47988e 0x26e634c864f1372 0x442666c19d0589))) (q (q (w 0x1a52687c06f02d2 0x146234ac4fb0682 0x1ef228cc1771942 0x1a8c5ef47bd888e) (w 0x21140108af09a23 0x333c344484589be 0x2bc626789591396 0x2bc2689c42d1849)) (q (w 0x303c5c34d15866a 0x16f40014b878a46 0x2ef427980039842 0x116c2e68b6d067e) (w 0x26e22dec64f0d32 0x173451749b98f8e 0x28be0c881950fe2 0x74010801706cd)))))) (q (q (q (q (q (w 0x345e30a8676981f 0x3466111830d18b9 0x1fa2663c0fb198d 0x2ae25cdc5791736) (w 0x5b40894d1b861a 0x17b60cf85ec9a3b 0x26fa68fc2ad0589 0x432690c60315f2)) (q (w 0x115c4ea4d2381ca 0xb1c0d287ce93ab 0x122c23947cf8b46 0x3496394872d1872) (w 0x122c693c0e908e9 0xd3a694c72d1a4a 0x1a9431b4d2b9412 0x76e02381da9a5b))) (q (q (w 0x34be32786971a09 0x14f412c866d1711 0x19b61b8894d0c6e 0x23a6291857511d1) (w 0x15c42d98b870f4d 0x12c425f84d88f4f 0x253451c81be970f 0x148c261857506e2)) (q (w 0xd540f982c6837f 0x193c42488ca83e7 0x28e61868a7c9093 0x20b2698c6d70a0d) (w 0xd4c0df826912de 0xc345f78a7d02ea 0x20c43fa81f30616 0x1b407286b9101a)))) (q (q (q (w 0x144089810d0f0e 0x5b400287f5189a 0x7ce23788fe837f 0x21ea0dfc1bf0f49) (w 0xf9247fc6a70d32 0x1e9c41643e582ee 0x1fd440684b90bda 0x6fe0df882b113a)) (q (w 0x25323d3c0a702c5 0x3122bac5230aea 0x34ce05381630826 0x86463782590389) (w 0x34d613b823e98df 0x2fbc093809b1989 0x9435c813f0286 0x18942bf8d2c998b))) (q (q (w 0x18540ca8a0a9a6f 0x1a9c25c89069a73 0x34f60248b609a77 0x1f3a69fcbef0f9d) (w 0x124a6a0c337068e 0x339a249c4d3089a 0xdb45814d43897e 0x351e01585309a8b)) (q (w 0x16e4541861716d5 0x1a9c2218ceb1507 0x13b44574b6b8972 0x22be32786290d36) (w 0x2824039828f1449 0x1ac435c86c31a7e 0x348448a46c38b46 0x1b0e0b685a30d86))))) (q (q (q (q (w 0x133c3618b9d1059 0x44c41880050a8e 0x5b408680e901ca 0x2db46a18d388d87) (w 0x1a642de845b0d1a 0x1b0c41c864f0c52 0x1f1c0f58b6b1056 0x1e940df880d0b02)) (q (w 0x16f615582c2837f 0x2cfc2e18c9714e5 0x1566075855901d6 0x12e445746c38af6) (w 0x1f0c0758b9f102a 0x1b0a5cec823122b 0x160410e46c3866a 0xb844e381c700ca))) (q (q (w 0x3ac1548909032e 0x18bc17886c3173a 0x1c5c37d4581837e 0x7645ea86f3089e) (w 0xa43da824905ea 0xb844e3893304d2 0x14154890917f6 0x333c62542f581d6)) (q (w 0xbd25cec98d1742 0x3ac154890903de 0x11145ba895e83df 0x245440a84b91046) (w 0x3ac0868167173e 0x7bc3f9806f0f0a 0x6fc2a38581138e 0x160660581be83df)))) (q (q (q (w 0x22be3f488af1141 0x34ba48ac4b91a6e 0x21dc3eb887b0986 0xd524afc0eb173e) (w 0x2dd618982c70486 0x341248ac91512bd 0x160448a495f8986 0x2e722c0c1bf03de)) (q (w 0x205248ac4cf01d6 0x15fc6968b9d973e 0x3ac2c0881f0c4a 0x22ba2c0c1ef037e) (w 0x22be07584b91796 0x3ac4578b9f10ed 0x16040df82ed141a 0x34245ce48af83de))) (q (q (w 0x7bc40f80eb05da 0x7be0df8581115e 0x9b460c83d70dc1 0x1a141cb84d309aa) (w 0x1904328879d11f6 0x71c19a87b3000a 0xe5c3538676872f 0x3bc0768cc50eee)) (q (w 0x1eec4e98bcb12fe 0x1e7c00288fd02ee 0xc4c186830b0f66 0x31643dd43978986) (w 0x34522c0c6410c9e 0xcd426788ad0af6 0x1e7434c87ba8f3b 0x130c3d685810cee)))))))) (q (q (q (q (q (q (q (w 0x15d43d745818616 0xe5c2c087a10faa 0x6fc48481971266 0x33820dfc1ef0f46) (w 0x22b457841ef811a 0x13c23c4397899e 0x33a22c0c0ef05c2 0x77c67a47d58986)) (q (w 0x185c5c748af8322 0x12e40bb890691fb 0x21025cec82b15e3 0xa540fd4841833e) (w 0x74010836098b3 0xdd61bc837507aa 0x22bc2d9829b18dd 0xbc426187c919ea))) (q (q (w 0xd3a1bcc57b0f8e 0x67c4f747c982da 0xa2c14e882d0f0e 0x15e42f985fb0b66) (w 0x5b428385d1084a 0x130c3e387f519ea 0x22745ce8379099e 0x312c2038d3c86f3)) (q (w 0x35c06c810908f2 0x271425445f3899e 0x1c5439587511872 0x242f9811101d2) (w 0x1974002816d0a0e 0xde426780d90a8e 0x5dc6364379837e 0x1d4622584748be7)))) (q (q (q (w 0x2032034c0e900d1 0x11544d4437986f2 0xe5a44ec4c30ca2 0x15e42ac48af866a) (w 0xd8a1bcc379066a 0xdb422b845507aa 0x118c1c4839106e6 0x27162be83b3076a)) (q (w 0x15ac513819106c9 0xe41d0861b08ae 0x15f44e2846308d2 0x34441bc49c58c4a) (w 0xd3c1988a7c86f3 0x193c4af4b9d86aa 0x30e65f78c6692bf 0x2bc43eb895f10f5))) (q (q (w 0x29ea625c37911fe 0x5b40884c6787fe 0x30e2636c0eb0f6a 0x31b435c8bd502da) (w 0xaa45fd82e104d2 0x151c44d883901d6 0x6fc06b80d906f2 0x257a0dfc0051896)) (q (w 0x116c1968bfb0f8e 0x2c720dfc1bf0d32 0x12fc5d14b1d89f6 0x282c27984fb1873) (w 0x1a6422d8b6d0d1a 0x1a36314864f0f86 0x6fe0df83791046 0x11d261cc4b11871))))) (q (q (q (q (w 0x31b62698c4b889a 0x74637c1771a25 0x118c5b7845506da 0x1e2e25c879f0f16) (w 0xaea5b7c1bf0f5a 0xbc16042bb800a 0x113c6554c978576 0x33160ba8c309957)) (q (w 0x2dbc3d28579115d 0x11d2457c1bf0f76 0x2b2615d8ac9089e 0x259a5b7c0cb0575) (w 0x1312667c33b0392 0x6fe4578629037e 0x1a1c4da86410fb1 0xfa420a801c898b))) (q (q (w 0x10560778a8687d3 0x2522320c30b0f95 0x16a442047d993d6 0x19ce5b8867310de) (w 0x27a420ca530f95 0x27b43e5409f8466 0x27b63828a0493d7 0xaa4502cc971265)) (q (w 0x2a1e154894894a7 0x324e30886131925 0x325e16382ad1575 0x28ba670c36915c5) (w 0x18142394ce98af2 0x112c3028a2299d7 0x56c24d81629447 0x265224dc0a51a66)))) (q (q (q (w 0x11543104d0581d6 0x34260c9819507aa 0x282a58ec5d31639 0x246a68ac64f0682) (w 0x163c31b4d218c22 0x81c50989489a5b 0xbac6614d2f8552 0x226432883749987)) (q (w 0xba431d489996e2 0x6540c387de8c77 0x210430b86729a67 0x119c1b487a88ce7) (w 0x19dc33d86170b52 0x19ce339830b08cf 0x2ea2420c4df16d9 0x28d45e84d3789f6))) (q (q (w 0x318a5e8c7d719ea 0x8fa67ac4b1097e 0x194c4d98c2114ce 0x194e2c385b30c2a) (w 0x35c06c87b50d71 0x299e6868a889367 0xccc19789b30e05 0x2fec107810d0222)) (q (w 0x17ca4d9c2a901d6 0x27322f9c4b909d6 0x10e42894d0d839e 0x34f61ea83649a73) (w 0x87a4b5c4e912d5 0xce43814d3f8546 0x35263f588149a87 0x33de5e28d3719ed)))))) (q (q (q (q (q (w 0x2942538c32d14e1 0x25226a5c4fb09e6 0x257a3bfc8010efe 0x193c33e877f19d2) (w 0x21f46a58b6c8eff 0x2d0432782a90efe 0x29f423786b88eff 0x182415582ad0062)) (q (w 0x26c44a487cb058e 0x13cc18f487d833e 0x2f1452884b11a9b 0x119a685c8171a16) (w 0x202c4a4830b0986 0xa341a944678552 0x46422b8b789a9f 0x128465a4d5188c6))) (q (q (w 0x32d61ed85051576 0x232c18585a90fb1 0x1f66327819f0cee 0x32c65a8abb0c81) (w 0x17b4511847508de 0x67c1ed85050942 0x232e5d58d508c83 0x11a407d80f706c1)) (q (w 0x136265acbab1196 0x34542318bc508aa 0x1fbc26187bf1682 0x32d2233c4670efe) (w 0x1f643f887ef82e6 0x2b5c1f087309aa3 0x224423786b30fba 0x22bc51180d901ae)))) (q (q (q (w 0x1f642f68d510f76 0xaf426684c90986 0x17b60cf89b11536 0x130c3ec8d510f75) (w 0x1fd42f6864102da 0x34dc4d1446788ce 0x35322f6c64f178a 0x2d042f684d9170e)) (q (w 0x1cc63df880b0fe6 0x29845d185c31949 0x1a3468a8819178a 0x1a3641187c31682) (w 0x1a323ecc30b13b5 0x1a3626187310fd6 0x2032398c52115a9 0x119c34689a38fd6))) (q (q (w 0x101c623838488cf 0xb744ac854d04da 0x3bc4568689136a 0xe162678c3d066a) (w 0x1f3c55c82bf15ad 0xe143fa42bf86aa 0x1a361a5887c880f 0x26d243ec7131591)) (q (w 0x11c43e8c6b1a82 0x5b4346896f03f6 0x2ee4203819f0c82 0x101e1c284cf15d2) (w 0xacc320c06d18f5 0x101c4d1468d85f6 0x2e92203c467070a 0x24cc0e784150da2))))) (q (q (q (q (w 0x20b414882a90efe 0x130c33b830b06aa 0x101c3ff884310fe 0x130c65a44678c9e) (w 0x59c0b687af0da3 0x119c685477f8fb6 0x101c3bf87db1682 0x21f60b988ca88cf)) (q (w 0x119c44383851059 0x19cc6a44407880e 0x101e203886f0ffa 0x101a233c3371a9d) (w 0xce467f44078986 0x19ce15484151956 0x1e5247ec8fd16e1 0x19cc160841515d6))) (q (q (w 0x19ce57482a91956 0x101e20384c311f9 0x7ca3cac29d047d 0xab446181070062) (w 0x67c4a482c70c12 0xaea0f9c6730f96 0x22c1da46739956 0x24fe225893e91fb)) (q (w 0x2b324d1cab50ced 0x141c1ed8a090dae 0xd541488295069e 0x130c3f74a23899e) (w 0x155a55ac7f11537 0x38443e4acd9922 0x1b5c5f4844d08ea 0xf6c43ec5050a0e)))) (q (q (q (w 0x200c3df87f70cba 0x1a644a9880b0986 0x2bae23584ff080e 0x2e1e40589df0fe9) (w 0x1d400e84370189 0x274c09487590132 0x30f609f89af0286 0x32c0d2804d0575)) (q (w 0x22b426282c112b2 0x1fcc1a489b5125e 0xc2c3378327170e 0x3314052829d187a) (w 0x1efc0b3816f0f06 0x1a644a9880b0986 0x41423584ff080e 0xefa262c7ff15d6))) (q (q (w 0x2fbc3a086b919c6 0x394496833702da 0x2d82337c44d08ea 0x9340e08ad7004a) (w 0x29d455182410492 0x18bc185866f0fe6 0x1b5c57688030fee 0x24b419b816d0a0e)) (q (w 0x11d40728959009a 0x9263d087ff089a 0x4244008ac115c5 0x1fdc15e87cf06f2) (w 0x4263d0816d1006 0x2b5c560802b16c1 0xc9c55181970a6a 0xd5455c81090fe6))))))) (q (q (q (q (q (q (w 0xcdc576862f0492 0x3944ac804d125a 0x1b5c5f4844d08ea 0x200c0b683db0a0e) (w 0x19743fb880b0012 0x13fc203869912a6 0x13143d087ff08d6 0x9262618b368213)) (q (w 0xfea1bccae514f5 0x24fc46544c586da 0x325c3e5480188c6 0x45a3e5c19f1292) (w 0x1b438a492f80ea 0x2ae603689c0927f 0x2ac2575c37d11ad 0x29ec282850302de))) (q (q (w 0x2d860028b378cba 0x1fc428381671969 0x17a44534b878986 0x185c3cd88e7052a) (w 0x246c0b3817f06ca 0x10944008bab13ae 0x1a643f884c3170e 0x17a6226847306f6)) (q (w 0x1dbc0fa86f903b5 0x26fc2e4819b18f6 0x68415948a791f6 0x153430581f5019e) (w 0xd1c0f988a70a42 0x11d4239804d0692 0x34920f9c33711f6 0x288c5f783450b42)))) (q (q (q (w 0xace2838505066e 0x20021a3c7c30fdd 0x141425087c702e6 0x24b414188fb03e6) (w 0x11342f48aed0c92 0x42427f840716c2 0x2ba444d4349800a 0x17a63f886d08b43)) (q (w 0x1fbe1ed81670d32 0x66c2ff8521137d 0x2b941ef852d114f 0x229c29a4b6187c6) (w 0x140c1ee83d90a5a 0x4241a487ef16c2 0x13fc20386990b42 0x1e6c0bf88008693))) (q (q (w 0x1fc42618b87084e 0xe143e388008a5b 0x34c40b385030942 0x13fc20386990a5a) (w 0x23bc4ac47ef8692 0x14b43f783ff0806 0x13fc20386990692 0x133c34c8ab48693)) (q (w 0xd2627f84070692 0x1c5428489950855 0x1c041e18a7b0e72 0x141466985028e73) (w 0x16845fb8b368fdf 0x200627f84070d32 0x1a0c3438aed03e5 0x140c0b6848d0f76))))) (q (q (q (q (w 0x229e2268bf70a0e 0x108c60c85b90989 0x50c0a38141028a 0x1e8c1938aa30d26) (w 0x24b414185c30566 0x16845fb862f0f76 0x11d4026837b090e 0x229c212844d08e6)) (q (w 0xd2427f84070d32 0x200428284a10212 0x2b0401588808283 0x22bc44887dd1892) (w 0x197415e87cb0626 0x51e14a89ee828b 0x1a4c0a181750f36 0x208c1938aa3032e))) (q (q (w 0x34a457e4145828a 0xacc346860b0a42 0x2bb4496828308ce 0x50407580e5028a) (w 0x18bc28284a1091a 0x11d402685a117ee 0x2004453844d08e6 0xd2427f84070d32)) (q (w 0x7cc14141418212 0x1eec5768649125a 0x2004226814102da 0x101c34c83490212) (w 0x5120a0cbf709fe 0x1eec23c80e901ca 0x141c36b84a107fe 0xd24084862f0a0a)))) (q (q (q (w 0x2fdc27f84070d32 0xc9c52b41458282 0x171457541f38986 0x1eec0f988af0f62) (w 0x5040a2816702da 0x101c34c83490c5e 0xf643d4414189fe 0x7cc28187a307ba)) (q (w 0x59c0b687bb16c2 0x18bc0a083b707b6 0x101c34c83490212 0x2aac557414189fe) (w 0x1ce40368aa50226 0x67c5678822828b 0xf6429a42b3832e 0xacc1bc850907ba))) (q (q (w 0x216c44d816d028a 0x133c26684c90f76 0x18bc32e86990282 0xd2408484ff080e) (w 0x21fc32e887c8283 0x221c26788430fb6 0x130c27f84070d32 0x5160a0877f0282)) (q (w 0x288a159c4cf1a61 0x11d4074816d0cde 0x1e421a4c4cf089a 0x2a8c0ba8197028e) (w 0xd2440b832703e6 0x1974282850714f6 0x5b415984cf0c5e 0x1a6444381450f5e)))))) (q (q (q (q (q (w 0x21fc42184ff080e 0xf6a084c1410212 0x221c26781090efe 0x50427f84070d32) (w 0x5062e185f68213 0x51634182710b91 0xdc41a4c4c308d1 0xb02084c10906f3)) (q (w 0xc2c50243b790ea 0x136c38143d98cee 0x90c19786b918ba 0xd3c683802f04ca) (w 0xaa449982c106aa 0xecc1bd8cb0880f 0x424262c08f0b26 0x14142508507084a))) (q (q (w 0x193c15483d88d1b 0x1b5e08284c307b3 0x1e6c26187bd1861 0x5bc36b87f10e73) (w 0x1a340b38cab0212 0x1ce23d4c2a90b02 0x59c34c87f102de 0x130c65e83468e73)) (q (w 0x1ea40b381090f7b 0xe14084868d0e72 0x339c0a58286870b 0x130c0a5c7c70f0e) (w 0x2222143c6991682 0x2b7a346c89b08b6 0x1c044d884db034a 0x1d3438f852115aa)))) (q (q (q (w 0x213a26dc4a90e96 0x1134239837b011e 0x42432e84db0e3f 0x10941ed8505000a) (w 0x14b45f444db8a0e 0x1a3453d452d8b42 0xd3c0a5832d084e 0x2d0446e830b02e6)) (q (w 0x1284002865d0d32 0x141c002865d0a5a 0x136c38f83db0a0a 0x4242838425105a) (w 0xa1c2f4414b870a 0x4240a5816702de 0x1284262414b870a 0xa1e2838505084a))) (q (q (w 0x247c143816713cd 0xe1408481eb0296 0x2fbc5aa83be8297 0x1b7c35d86fb0e7e) (w 0x15244df42878db6 0x32c0678b750c16 0xcdc026828701e2 0x24b4141847508e6)) (q (w 0x2bb453d844d0c92 0x34c45748105000a 0x1361ed85050a0e 0x13448f8cdf068d) (w 0x7ac32e85050942 0x1360a583850212 0x59c067c7c70da1 0x2092026c385009a))))) (q (q (q (q (w 0xde402640f18986 0x52e0768216809b 0xb84199832f1245 0x1f1c3ea42179192) (w 0xa1e32786991752 0x2db45d487df0fa9 0x62a1a3c64f0d32 0xc2c231834f0c22)) (q (w 0x131c261869911ba 0x83c3bf418b809a 0x152c3058735045a 0x22fc6408477065e) (w 0x1b5c22780ed1602 0xf3c26484cf0cba 0x62c34c83471646 0x3c4154804d098e))) (q (q (w 0x4240b987bc81e3 0x1342678ab501e2 0x4bc424823e809b 0x2c0c2588455093e) (w 0x164c5d487c7044a 0x3c632786991682 0x1360268173019d 0x33e06c80d70d79)) (q (w 0x1414203830b11b9 0x1408481eb1956 0x6fc26187b1079e 0xc82097c04d057a) (w 0x896263818b8d32 0x1343cf84c3025e 0x11d422684a8825f 0x1582190c5070a0a)))) (q (q (q (w 0x19342e589f508da 0x1d2c19084cd0992 0x1ac435686b90ece 0xccc19787b517aa) (w 0x44417080d901ae 0x4bc0758b9f17f6 0x1408481eb0cba 0xf62097c2a90cfa)) (q (w 0x130c3d883cf0d32 0xaf40df812f02da 0x130c1128cab009a 0x134097816d0f3e) (w 0xc7c2f68a5c825f 0x12843cf86991682 0x4bc02687a30a0a 0xc7c2f684b4844b))) (q (q (w 0x131c3cf86991682 0x4bc02687a3044a 0x146558abc844b 0x1f0c3ea431f804e) (w 0x193c34c8ba90fd6 0x4443da831f098e 0x4bc11280eb173e 0x5b412487a2844b)) (q (w 0x4be026812f044a 0x14141ed844d18cd 0x168423c84750a0e 0x15343ce87b0844b) (w 0x272c456868908e6 0x4243dd84cf066a 0xd5218fc04d025e 0x2f545a68bef03ce))))))))) (q (q (q (q (q (q (q (q (w 0xb8468c83330d72 0xaa44d98bfb01ae 0x79e075816d000a 0x1cc190c8f7163d) (w 0x182c39a86c7045a 0x7ac2a58927110e 0x33ca116c44f1136 0x1bcc2b4870b07ae)) (q (w 0x8b44488c510af6 0x71c134832f06f6 0x2c041588a6f0d5e 0x208c55e8327089e) (w 0x1334264889d03ce 0x9c11284c3098e 0x2594088889b0f6a 0xc7c0b680eb173e))) (q (q (w 0x7ac32e8005025e 0xdc41d7412f8212 0x1343d241e78b1a 0x36462a4225825e) (w 0x11d40868111089e 0x8b623c838117ee 0x2fdc23a844d14f5 0x3c218fc3db0a0a)) (q (w 0x42434c8b4119ce 0x109c18f40f1825e 0x3262116c507045a 0x11d423c80270092) (w 0xc7e5fb8111021a 0xa2c15f8cf10bed 0x170c2a483550c16 0xa0c3378473066e)))) (q (q (q (w 0x2fa4226848d125a 0x20e41598aed0b26 0x3a421283db17ee 0x16842838505045a) (w 0x351a116c65d03d6 0x8b215fc9c1034a 0x8b61128109025e 0x1cf447b8b1f077d)) (q (w 0xd1e30586fd05f6 0x4bc078822d1019 0xa0c19b85c8845b 0x34a43b68be9125a) (w 0x3c444882b306f3 0x14141ed822d1112 0x89432e8bf70a0e 0xa1a026c04d037e))) (q (q (w 0x134078c4c7025e 0x133c0978838845b 0x924026c22d009a 0x15241a3882c845b) (w 0xa0c4938473066e 0xc9c226848d125a 0x20e41598aed17d2 0x12841ed8507025e)) (q (w 0x168418f80e50a0a 0x42402682bd045a 0x3c4084c2250cba 0x4bc08484cf1072) (w 0x19741bc40f1800a 0x141c15980f11062 0x8b441c83db0a0a 0x20e2084c225025e))))) (q (q (q (q (w 0x20bc08484cf1372 0x14078804d025e 0xd92026c22502da 0x1a9c3f540f1802e) (w 0x131c3a88a428213 0x1a9c07584b917ea 0x89625c8a82825f 0x26aa116c7bf1535)) (q (w 0x1f5c54d424988aa 0x1343d68287809a 0x1ae40a58b48863f 0xd1e1978af50dfe) (w 0xc7c3c5881d063d 0x21ec2618bd0863f 0x29ca1bcc04d11fe 0xe1607583350b2e))) (q (q (w 0xebe217843b002d 0x1341bc83851055 0x4be18f812f077f 0x894221878114cd) (w 0x4bc3e386a70be6 0xefa097c31f077e 0xc7c097838516d6 0xc7e2278aca825f)) (q (w 0x13443886a715e1 0x51c3c7412f825e 0x7cc5678175032e 0x1ff414387ad037e) (w 0x51e026812f0c5e 0x7ce0978287037d 0xb943d686c306f1 0x4bc0f98cdf1056)))) (q (q (q (w 0x1562026c147009a 0x20740df4147866a 0x134084804d025e 0x134474812e809b) (w 0xa5c35b8706809b 0x4be0b981208213 0x7ce32583390d0d 0x69437d830d0581)) (q (w 0x83c0ec8bd50de6 0x259c45f82df01de 0x15dc5a542878552 0x16644b6889686f3) (w 0x25b440d43858b3e 0x16742cd8550877f 0x101e2e78a4487b3 0x21e2236c1c908e1))) (q (q (w 0x12ac28a44718d52 0x1004675448d89c2 0x297c17044a9969e 0xaa406b80d908da) (w 0x12b62568bf4896b 0x13160c981950c41 0x217226dc04d0fa5 0xf4c34244e389c6)) (q (w 0x14fc12b8c0c87a7 0x137626e84ac8a5b 0x432124c4b30491 0x2732013c111004e) (w 0x2cb20eac1d50702 0xc3c5c642918522 0xb3c1e14381862e 0xa3c3828c2d099a)))))) (q (q (q (q (q (w 0xd3c1a98317061e 0x2b1c37f454b9726 0xa840634559972a 0x15cc2b24561888e) (w 0x8a2c6c6250a46 0x165e045808501ee 0x2b220ccc3190331 0x128c1e1459d8ce6)) (q (w 0x11c02485528b43 0x2ac22e4caf30222 0x28cc1a945e9851e 0xabc0238c2a8bdb) (w 0xb7c17180270222 0x11ea2f9ca6f0bda 0x1daa326c36306ca 0x19be2e185cd0d0a))) (q (q (w 0x19ce4a0800f0ed5 0xc2c193875f0942 0x276a346c771121e 0x6542b546bb82d2) (w 0x18b41c686c38322 0x13440946c78fa6 0x1b5e3548bde8da3 0x1b6e15483151291)) (q (w 0x66c56b824703e9 0x6540c88a2c8337 0x1bf619a86848dbf 0x19ba262c4530989) (w 0x6c00a801f066a 0x1dca337c7df0c86 0x1c7e00d8015003e 0x6443ef866f0acd)))) (q (q (q (w 0x1cd63f88627032a 0x25fc0e78bed0f7d 0x27a43bd871f0e6a 0x189c00d8015003e) (w 0x1d6239ac00f0fe2 0x5400f859117fe 0x15dc3ef47398036 0xba452047398e72)) (q (w 0x1cd439c87c30e7f 0x3e38f800f0fe2 0x3c39aca770fd9 0x1d6436d87ec801f) (w 0x7c46c89290d46 0x1b6e2c7801b002a 0x1b6c1758c830eb1 0xcd400d8015003e))) (q (q (w 0x1cfc3bd87f10e3e 0x1b6e00f80150036 0x1b6a39cc69d1a59 0x19bc3f646db97b2) (w 0x159c69987f11736 0x6543f486250aee 0x1b6c38f87df0322 0x17845ef466f8fd2)) (q (w 0x14fc0c886250ace 0x1b6e0ca818f0b06 0x1fc43ac89630fad 0x2d2c17586a90ee6) (w 0x5400f863d0c6e 0x1fc238fc5830036 0x1dd438f862306a2 0x16cc3f683150db6))))) (q (q (q (q (w 0x1f6c2c1853f0b52 0x1f4c0ca818f0cde 0x1fa439f877b001e 0x1e7c00f80150036) (w 0x131632784c4801f 0xc2c18a82d50f85 0x1dca337c18f0326 0xf8c63846db866a)) (q (w 0x1cfe46d84d68e3f 0x34223a5c335167d 0xf8c664474d8caa 0x285419883370cce) (w 0x28bc52386431282 0x1b1c33785750eb6 0x6c00a801f0af2 0x1d463f287cd031e))) (q (q (w 0x6c00a801f0db5 0x1d463a887de8db7 0x134363c5790d8d 0x1f7c2e187510fda) (w 0x1b7e1c686de8eff 0x199c63b85ab12b5 0x134c2ba875b069a 0x63c455866f09aa)) (q (w 0x1b6c3a887e50f9a 0x1343f686430fbe 0x1f4c00a801f0036 0x19aa36dc7df0dbe) (w 0x159a36fc4690942 0x1b6c3b586290af2 0x6540c887df0efe 0x1b6e00d8015003e)))) (q (q (q (w 0x1f5a3a8c5930f7d 0x2c042f1835b0946 0x185c0e78d090aa6 0x68423187730c22) (w 0x148429885930eb2 0x11a43ad836906da 0x19a41f184a1182e 0x6c00a801f0cce)) (q (w 0x19464245538fca 0x5cc0118119052a 0x73c17080e117ae 0xb4c17287590ee6) (w 0x6c36d818f0326 0x1d423bfc015003e 0x1dec2a1875b1292 0x19bc2a986030efe))) (q (q (w 0x1343f686db031e 0x150e00d8015003e 0x180c3bf89490ef5 0x23c25087590cd2) (w 0x19bc235839b08d2 0x6540c7894d0eb6 0x1343f686db0a8e 0x154e00a801f0036)) (q (w 0x5bc3eb84bb0285 0xd5401188b302ce 0x23c10d828b0546 0x1dec19589490f7e) (w 0x8ec0c882310efe 0x1343f685530cde 0x6540c7894d0eb6 0x8ee00d8015003e))))))) (q (q (q (q (q (q (w 0x5400f82a90ee5 0x16843eb47518036 0x2c3c15885e30d7a 0x1dcc68481d10342) (w 0xb9430886170eb2 0x1d443e182d308c6 0x8ec30186690942 0xdb457185310b56)) (q (w 0x1d6c290855306d2 0x63c0c9894d0cde 0x1b6c3f287cd032a 0x5400f804d0fda) (w 0x1dca11dc5430036 0x164c10ac759042a 0x150e00a801f0036 0x5400f801b0429))) (q (q (w 0xa2c4ef8772842b 0x19bc10a808f0436 0x1343f68191031e 0x150c00a801f0036) (w 0x1e7c36d823b0fe2 0x14ac36f4215801e 0xdfc386423b86d2 0x122c066872f0022)) (q (w 0x14843f287cd0a52 0x8ec32f85ab0ce6 0x19bc1548973034a 0x6c00f80150ee2) (w 0x6c00f80150ee6 0x7c49987728023 0x19bc008801b002a 0x543b886db0e6a)))) (q (q (q (w 0x1312008c01b003e 0x2f343ed41a58c56 0x5400f87710022 0x1a3416a40118036) (w 0x63c0c980110f86 0x4600d8015003e 0x64e27784f507a9 0x1e7c00782150021)) (q (w 0x63c2c2894c801f 0x12dc5084011832a 0x8560d28770832b 0x8ee1e683c90e99) (w 0x153a19cc3390e1d 0x1f0a1bfc55115b2 0x165431b44c59482 0x1a7c25d8cda8a57))) (q (q (w 0x154e25d890e8a87 0x1ae422684d31a4d 0x1d2406c80d7094e 0x12dc25583d4894f) (w 0x1a3631688ec8ce7 0x1b8236dc57d0501 0x1b7e25284a3099a 0x2ef236dc6250db5)) (q (w 0x185432a86570006 0x1a845b685cd0af6 0x195e30084768007 0x118c2f2861b01a5) (w 0x1dc2387c577138a 0x1dc2397c07f00ea 0x1ac239ac0790106 0x2fec55e46b181ae))))) (q (q (q (q (w 0x265a3a4c005117e 0x25223a6c52100e2 0x5bc4ed475192a2 0x10d421f8a888eff) (w 0x99419786de887f 0xd541a785090a0e 0x314466e8caa8dbf 0xba44818c408f03)) (q (w 0x11943088c408f17 0xba45c0803f0f3b 0x472165c78b0596 0x20e40e78cd11876) (w 0xb2c50f81bd1122 0xb2e40582e9032e 0x6c41748cd116a1 0x1192165c8230596))) (q (q (w 0x165431e8611168a 0x221c1738c291122 0x228441181b3032e 0x1e2e60180f48b2b) (w 0x9541668b630f39 0xe4c20342cd9142 0x13dc5f5876a880f 0x188424b837514d6)) (q (w 0x114c0de84650a6e 0x21b448580f5121e 0xdec68645379016 0x7444880a90846) (w 0x17ac2f085b501a6 0x141429e876b098e 0x119430d845708aa 0x2e2440584a116c6)))) (q (q (q (w 0x6e629b81b9037a 0x1c3c0decac51121 0x221c0cb846906d2 0x33cc2178c4e8bd7) (w 0x15741d9470f8fc2 0x1bc3cd8447189e 0x18842928c0300ca 0x117c0e082330cb6)) (q (w 0x1e6a119c80b007e 0x19403783b5088e 0x6e42f582330222 0x20e4075880b0c6a) (w 0x6e669682c90a6e 0x8bc12782590311 0x18cc2328b630313 0x6e430886250c62))) (q (q (w 0x6243088bbe8373 0x34444d38d2d0b1e 0xb2c3dd81b90cba 0x24c416841899046) (w 0x6e641180eb039e 0x22840dc8a0d1121 0x281c07a41b99016 0x6e441c423390da)) (q (w 0x62440587bb0466 0x208c1658595059a 0xb2c3dd816d1142 0x10fc61241899142) (w 0x4fc349812906ea 0x1e6c25d84690286 0x221a0dcc16702d2 0x119454e8369158a)))))) (q (q (q (q (q (w 0x65c5f8861118c2 0x22840c4887b0b1e 0x8ce01f84688313 0x25ca164c31512e5) (w 0x28dc11942cb832e 0x334408d42cd806e 0xb4401b812085a3 0x40459e42d182f6)) (q (w 0x114c01f8464887f 0xc5448d88a28a6f 0x65c41c89730abb 0xc5445288a28b2b) (w 0x165430b883912e6 0x65c0e2825904aa 0xd244514259857a 0xfc41c8973062a))) (q (q (w 0x9660c4819704b2 0xb2e0c482cb1071 0x185c452853b08d1 0xc5445184c308c6) (w 0x62412c82cb0616 0x125420b83748313 0x18b42298b3b0902 0x159420e847a84b3)) (q (w 0x33bc14042cb8c5a 0x130425980168693 0x65c47581bc8903 0x10fc1b4888708a6) (w 0x6f4443403f807e 0xfe5e6803e837b 0x26f229dc4c308c1 0x91c1aa403f807e)))) (q (q (q (w 0x115c232424d849a 0x364188846c8b2b 0x24244b9819901ae 0x208c2f5c2a905c2) (w 0x228c0cb885b1136 0x18c640580eb009a 0x28cc0368c2f0b95 0x2c040fa81f718d2)) (q (w 0x3ac68681cf06fa 0x11dc2028c7e80db 0x16ac243841508ea 0x14d438786070c0a) (w 0xda45b1836d0a62 0x121e2bc8547032e 0x2a741b48531110d 0x14d6225860508ca))) (q (q (w 0x27fc1bd8903180d 0x27e423b81c7119a 0x2af40ba844f1602 0x228c07585eb0fe2) (w 0x226c42d8197009a 0xbcc01f886d0c62 0x624317810503d6 0x1b422388910af2)) (q (w 0x4444db802700ca 0x3ac4ca816d0f36 0x216c0cb803f10da 0xdc424388868bd7) (w 0x226c03688910b4e 0x134451819710b6 0x11bc1bd81eb01d6 0x17ac43d853508ee))))) (q (q (q (q (w 0xfc436819701d6 0x9540dc406d8312 0x43443d84bb1712 0x7ac075806d173e) (w 0x2a32036c03f10da 0x199c41185ff0366 0x37a0dcc19712e6 0x43da89c718a2)) (q (w 0x1bec36a86f31886 0xccc19782e115ea 0x17b2000c0eb05be 0x31c43708af502da) (w 0x19e41ef83170e5a 0x226c33286670a66 0x208c0d9888710b6 0x1b440581970592))) (q (q (w 0x101415786070c06 0x3ac461860908ee 0xfc436804d1146 0x16ac55d40df8312) (w 0x181c15880df0a62 0x2e7c41181b3110e 0x202c0b681110f6a 0x3ac0cb82c900da)) (q (w 0xfc436804d1146 0x1e045ea40df8312 0x121e52c8ad715ca 0x16ac00087310dc1) (w 0xcbc19984870b5a 0x1ed406f82df05c2 0x5b45c98111004e 0x221c075885b1136)))) (q (q (q (w 0x228c16488230366 0x62401f886d009a 0x37e036880b032e 0xef45dd820d0bed) (w 0x110c2a381bd06d2 0x16a42d680010b26 0x208c0d988871136 0x21b402688a30592)) (q (w 0x202c0cb8189007e 0x6f606f887b00da 0x6e456b83170001 0x6cc443889b037a) (w 0x13445182c91046 0x65c0c4803f10da 0x1692000c06d1016 0x11dc1b4837b0b26))) (q (q (w 0x430386090a62 0x6cc44380df10f6 0x1b440582c91046 0x134451819701d6) (w 0x60c4803f10da 0x1c240748c1b052d 0x99438186fb0d72 0x1b4a036c355069e)) (q (w 0x100421540df84ca 0x20e20d9c5090a0a 0xb4443d40018002 0x19462c880a8373) (w 0x22c3cd808f037b 0x5cc12d420d832e 0xb46668811884b7 0xb1a215c20d02e6)))))))) (q (q (q (q (q (q (q (w 0xab4149828f0bea 0xc5409883550556 0x10ac01281b11046 0x1eec45181971136) (w 0xfc436804d0002 0x2bec06f442b8312 0xd5430182ab069e 0x221c18a81310592)) (q (w 0x226c0d881b51046 0x21b402688a3032e 0x45a06fc189007e 0xb2441182e519a2) (w 0x45e41c804d1146 0x10ac3cd817f01be 0x1eec106886d032e 0x37e0c4803f0002))) (q (q (w 0x8fc14582990f35 0xc2c12a83550efe 0x1fc409e81430606 0x2fc167879a836b) (w 0x226c13080ab0dc2 0xc543a840bf90b6 0x6dc0dd8823110e 0xc745fe8822836f)) (q (w 0x8fc093813b0616 0x133421280bf036e 0x2b1c2848a890992 0x13042598505172a) (w 0x65c3f881b50942 0x2fe01d804d1146 0x2fc43d84bb0465 0x37c405817305a2)))) (q (q (q (w 0x21b400087bb041a 0x1e6a05fc189007e 0x21ec544816f162a 0x8cc25d84c10966) (w 0xb4206fc0370076 0xca0dac0df02ce 0x1ae406e83e107ce 0x11bc1fe86d50e5a)) (q (w 0x2d7c5448a7d0c8a 0x2b1c5fe866b0cd2 0x226c25084c10966 0x7ec1a5800110b6) (w 0xfc436804d1146 0x118c05f81970312 0x1d43b580c908ae 0x6d403281bd0f36))) (q (q (w 0x43dd819701be 0x45a019c80b017e 0x50a06ec167032e 0x6c40d6813d13c2) (w 0x59c02680dd0076 0x1e6c01d8b1481bb 0x21ec544816f022e 0x37425d84c10966)) (q (w 0x6e201dc167032e 0x844044879b02de 0x62405f80330076 0x43dd803f10da) (w 0x1aa42c1863e8003 0xee25984628067 0x252c24d82750fcd 0x14440e6403f8146))))) (q (q (q (q (w 0x22e205fc46308ca 0x2dfc09084630072 0xe60c084bb074a 0x119428883a90241) (w 0x14e45b440dd88c6 0xd944d682d316fe 0x37606e861f08ae 0x3741668c53017d)) (q (w 0x3763508ae0817f 0x5a06fc58912f5 0x2e8a08bc8f5070e 0x34846964181896e) (w 0x20840d6c6a30313 0x6de3518d2c836b 0x2d0a0dcc6a311b1 0x19320ddc0990882))) (q (q (w 0x6f659d81030202 0x2e8a0e6c30b0ea9 0x7e2106c433087a 0x138c5d14211852a) (w 0x28a406942338972 0x133c4f942998c46 0x34431042cd898e 0x118c232849704b2)) (q (w 0x966291862d08a6 0x22c2168c62d080d 0xd2e1ba83038b6a 0x1e8a1d4c1010ef5) (w 0x14221f3c16b18e6 0x10c440a878502de 0x12842128ba3085a 0xd2203c4b307d6)))) (q (q (q (w 0x5b42a5403581fa 0x2c401681128857 0x189c01a402d80d6 0x2c63138be6806b) (w 0x10c64118c051019 0x2d22219c5931279 0x13dc5d1443d95a6 0x222c26e448789e2)) (q (w 0x6d440f86d1102a 0x2c36844978cba 0x2e32e81b5103e 0x2de224dc38d08f9) (w 0x2df436844dd810a 0x138e32e81b5103e 0x45a288c62b157d 0x1f0c299c97916fa))) (q (q (w 0x19740da881f0da2 0x111c2c98c008a6b 0x125c27182328a73 0x207c36888151116) (w 0xea2119c65d036a 0x131c24bc47d151e 0x1b4422c84628a97 0x30e432e81b5103e)) (q (w 0x324222cc4e31746 0x20643f98a61039e 0x2cd431680e10b26 0x20342a582cd08fa) (w 0x14d440b86d1098e 0x2c1198459085e 0x2e32e81b5103e 0x208a166c5d30a21)))))) (q (q (q (q (q (w 0x1b4422c82cd0016 0x2e32e81b5103e 0x14142508bab092d 0x14d451e878507ce) (w 0x6d440f86d108b2 0x158a119c2330cba 0xb3441182330b86 0x6d440f86d108b2)) (q (w 0x13dc005880d0cba 0x19740da881f0da2 0x13d4288400b88b2 0x114c00542338ba6) (w 0x19740da881f0da2 0xb362b882d08017 0x2d020a2c1450d0d 0x101c28b42d18d32))) (q (q (w 0xe643c443e78a36 0x1f41c581e6880f 0x11f41f7848683cf 0xe3e0818453071e) (w 0x121a22cc103080d 0x40c1d444878982 0x4b60968a688753 0x3392243c487121d)) (q (w 0xea408b847f0932 0xe3c1b9877b092e 0x118c24384530f86 0xe3e229846508a6) (w 0xe3a038c0710d09 0x13421c7c45307de 0x1a1c50a8271100a 0x12cc4d443a98c86)))) (q (q (q (w 0x121e19a87c888ff 0x17cc243824506a5 0x17ca24bc16d066a 0xa144b44499848a) (w 0x1346327868f1416 0x8120c0c4ab0301 0xbac3dc44e3866a 0x36435844f59012)) (q (w 0x12a61ff84a88a23 0x14d617f82511a69 0x270406c80291211 0x2241758d3e8a97) (w 0xae015836a8ac7 0x2561bb809507f5 0x24d21fdc04d10ad 0xdd429e445d88ba))) (q (q (w 0x102c244895c8a7b 0xd34343868504ce 0x25b41f1865d1522 0x99e18a89410c86) (w 0xec22b8c17b0919 0x16261b183610af2 0x1b822d3c4a11969 0xd3c335826507ba)) (q (w 0x17ae5ca8ac706aa 0x11e02480471391 0xf161e283c909f9 0x1f221e4c0fb125d) (w 0x13410a45f58cde 0x85600d8015003e 0x188651d88f911ad 0x13b401184491829))))) (q (q (q (q (w 0x1f5c0b381690d42 0x1fb433785f5069e 0x5400d800f042a 0x1d2210ac32d003e) (w 0x32741718027009e 0x26222fac0eb14e6 0x37606e8b6d04ee 0x2442318c107069d)) (q (w 0x199a319cc77150a 0x18d618b834d048e 0x58213fc27f03c5 0x12e467a464d824e) (w 0x199631389e88cb7 0x4b201ac4f10069 0x12dc69c412d8572 0x165e02985968573))) (q (q (w 0x158a23fc45508fd 0x19d432945638b22 0xb2e1c982ca8ca7 0x27b20dec62d0379) (w 0x35c68f46678b36 0x17b619985ec8cd7 0x8a661f82290bd1 0xea22acca950ab1)) (q (w 0x2a542f543a995d2 0xefe2cc83be8bd3 0x2102181c36f0605 0x7ba2f5c6a10caa) (w 0xc5c58f41ef8546 0xfc61f8893a8ceb 0x124a33cc16906a5 0x92c4b941238246)))) (q (q (q (w 0x19a2249c31906a2 0x30a2322c6450912 0x13845a3468f85ce 0x1a9425e87c50a2e) (w 0x145e431804d111a 0x1434256842d168d 0x223435283ed0a2e 0x14721f6c863009a)) (q (w 0x12f435283ed02ee 0x139c431804d111a 0x28521f6c6a71996 0x2022201c4030802) (w 0x138450b44ad809a 0x145e10483b2897b 0x10742e0822f0bbd 0x37c109893b1812))) (q (q (w 0x23cc2218bdf10a2 0x37e2c886370c22 0x2c425b84ab022d 0x1394352c7ed121e) (w 0x1c3e65d88088d63 0x2082352c4e70d49 0x1a9443582e71816 0x202438784f5106e)) (q (w 0x1a942a188a28d4b 0x1c3e25b8b188d4b 0x1cc60bd84bd164d 0x146c27084eb0e1d) (w 0x14760bd87310a3a 0x1472387c0850231 0x2c9a238c4ff08e2 0x12ec4e2846308aa))))))) (q (q (q (q (w 0x1474425888e8a3b 0x11c43dc86a501d6 0x154c435451d866a 0x195458c451d8a3a) (w 0x13b45fc8a010572 0x12ec0e782e3065a 0x188c34f8bdf111e 0x3ac352851d1146)) (q (w 0x228a15cc4710f72 0xae443586b10a3a 0x12ec5d542b9906e 0x3344268a6e88e3) (w 0x1bac35b86ad055e 0x2b8c017824b0dba 0x127a28ec521158a 0x2e3a24fc129095e))) (q (q (w 0x2fd2257c4550956 0x12ec1f9469f8976 0x1a9617e873687e7 0x8ac111832f0be5) (w 0x158604b85608457 0x1b021a3cb23068d 0x173414c45f3810a 0x2dcc56e42998d3a)) (q (w 0x11a358c11b0242 0x316c2f94047808a 0xebc1d645f38232 0x115423b837b075b) (w 0xdcc241886b0896 0x38408a8add01fa 0x314a2f9c6b10be6 0x17ca01bca1b006e)))) (q (w 0x5e41e445f382e6 0x142a58cfa8793 0x1be43b78c768d63 0x42c58581d983b2) (w 0x42e53a82f905ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17047003262),(1,9408879932815751585954),(2,67),(4,572010485164728345),(5,16980017204),(6,140204444541112),(7,1335320),(8,1876131),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,17593863946245),(21,178125984538633),(22,2951623180726640427013),(25,136904567431352),(26,136903896260761),(27,101167217582213),(28,123707407483033),(29,1794258),(31,42207532655818064186526375102639046791),(35,47832446869511),(38,16979533911),(40,391835709247488007),(44,12027736546106338050089),(52,391835709717291015),(54,144294180267719673645361034118545182703620),(56,4686022494356817854511),(74,8707854109071897665669),(79,918837137985609860),(86,10268844167),(88,136904097587398),(89,1012666085185398941849200246788),(95,636371608423541608465388814489),(103,15089733919008555704326),(105,9187550532977523703905),(110,42540468454040241105413871514684850338),(111,5192925808246298729413015441449129),(120,65894242622850079749456006),(122,8412530502476195242009),(124,127008022667411),(132,32038674262801896899411984),(133,95044010285572292696866359847324067596830375978270726),(139,981902929958592674),(143,101165338640520),(145,85233956170207278378991634),(149,1126021967399051411),(150,14429937811),(151,12349284488),(152,68723033915428),(160,1062977069368344687),(162,13503588686185123004494),(163,8560329651539981819929),(165,14647106643980540108804),(178,7674638263316085088398),(192,1013431426019131444),(193,53330340872217),(194,136904097587350),(195,140204444541154),(196,17181942009),(197,1148557008100360354),(198,16980386007),(201,1148540514956050595),(202,140752589529248),(204,562979093835259945),(205,463926289976598566),(210,140204712845475),(211,10773132750418941878276),(212,10773348923201055662084),(214,2072825),(217,12396648917279309037584),(218,136901278269492),(219,16980582646),(220,16980582584),(221,112711687209105),(222,1040453574143000708),(223,1139537711398584407),(224,1026915284316102788),(225,1026919682362613892),(226,1026919682631049348),(230,103912372101152),(232,463926292795170823),(234,463918594066161671),(235,10846928735012546469894),(236,274853519207667371243443904518),(237,10847144912193109417993),(241,95668787273862),(242,90713736257586),(243,1031438677770051719),(244,126455515504774),(247,936862533289246865),(248,17614238573116594006839822205619388460),(249,69825297080375),(258,53330475032593),(259,486445391383273513),(261,75566940541927557052145700),(262,1013429776953016372),(263,55528894382125),(264,22542538645512),(266,140200551669881),(267,2150187974379776882291625731211270),(274,16980385997),(276,262470492148165809932799000625),(277,2435235960346393124886),(278,139099496456232),(281,140204712845519),(282,110621361574201334557949990),(283,138551150149807),(284,441403896880578610),(285,140204243116195),(286,572025877991931983),(287,102266259734690),(292,2089179),(294,7315234848),(297,1153052362061512877),(300,69823915677937120580886660),(301,122060555886739),(307,4686036000755170132021),(309,30239925592079),(311,1802445),(316,68009752131199995640807559),(319,92370185085062),(320,74357498236005667501834374),(321,69826371084375),(323,17614340000019892293831591029203386408),(328,68722496970784),(332,9408961001457939103841),(338,1108003719927357575),(345,572010484829118496),(348,138555177050236),(349,108097937136992260),(351,3726683684792017559557),(356,68723168157732),(357,8560329705974398599375),(358,127008962699471),(359,563003284902903825),(360,17114833101),(364,14610298722576773791788),(378,30830818381368988665061396),(379,33539064520742),(381,262462330902642123870004674578),(385,15504023757),(387,9371945884229978734734),(388,1148517422460141730),(397,981902380337037398),(399,51682885181459),(400,454917441454284817),(401,77380661402821425861402786),(402,140204712566957),(404,70126147096801536703266948),(412,69826370822199),(414,68727664844845),(419,17614360247760827874246398087079804932),(420,74357498236005667501834391),(421,1040457422635385037),(424,69827377856572),(427,80273342496835),(429,262474421489161483201370275844),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(437,178125984538628),(442,125908712800453),(444,17114800359),(447,12027772588649064611918),(448,2576175536713622981926657091674158),(449,1468220762757849094),(450,16912310325),(455,14429880372),(459,70126220505421030774784055),(461,8560325195776425787526),(465,279256165937225769),(466,1843396),(468,314474552378742799696000467005),(470,981893583572369541),(471,14631444613),(475,122105418761066291059302436),(476,1576329145255452749),(477,563005484933161020),(478,127558449922184),(479,98964436107371),(480,269902968788186869195566759980),(481,15053020595190753755202),(482,1144037465621446861),(483,923326993851793540),(484,101165338599559),(485,932334193106534532),(487,56630687752199),(488,986377388634980484),(489,572017632728301606),(490,119860593524899),(492,7181492262),(493,53332622811168),(498,123709958094993),(499,9445746397713320378420),(500,1076480171736342663),(502,139103657795686),(503,1720525),(504,77380550686333686760734917),(505,15101313232),(509,68177841807427),(513,69827377635407),(515,1040449725516660871),(516,38387453479846891496267846),(518,136905707823257),(519,1044962121573073092),(522,391843407506776071),(525,83016819294246),(528,441397847553171511),(533,2535563673064448460006931931799569),(536,9371756706103365918772),(537,114362364010649),(542,463924641380319239),(543,1144032512986611838),(552,1751949738842415122),(556,127008023134343),(557,140204712976574),(558,9076816019291618295955),(563,69822142816288),(566,2150098843603716459575852614696964),(567,391858250309730311),(568,1843333),(574,122060220711062),(575,16779034843),(576,14832746629),(577,1720453),(578,9408852905719624155286),(579,572010483016982553),(582,123709756670112),(583,1801492083522560018),(584,8389492795),(585,572025875844210733),(587,38387305919393554151710742),(588,2150098844812863689663359781904406),(589,127008492937366),(590,1794203),(591,1126023616800710866),(595,67294743390343628106073905321132367893),(596,56630687965263),(598,756672915240050728),(599,15369773275),(602,65965089389670053909351535265074847765),(606,140752589643936),(610,12349366324),(616,77380661434359819607441570),(620,981897982156013608),(621,139102583545977),(622,950348592085876873),(625,572010482681323537),(634,9298280511169976664088),(648,14499438108649850052614),(651,8560226107787792687271),(652,77380403053827703516528760),(654,1182079708640177267210661022146486275846348806),(655,121510397182038),(658,15436906723),(660,37782953708079925550268453),(661,140754200477865),(662,71335183677961894102368397),(665,139102650949794),(666,105016045478050),(667,14429757573),(668,140753461649553),(669,16980263108),(670,8707908163813708087502),(673,17114800353),(674,129757943210148),(677,247727118711201797),(681,1843415),(683,423386197419933721),(684,1783494178089844768),(685,12349284502),(686,1144029762529239093),(687,572010485164728352),(688,95118494408840),(689,1121489227089125521),(692,1071984270166769830),(694,1031423831812808851),(695,4095641094161963606038),(696,123709756670105),(698,15504023716),(704,423386197420032007),(708,8523125425466923597956),(709,77682671420237203461447816),(710,1121527164602982598),(714,1605779),(715,84122774085648),(718,3468379712220525805572),(720,1010196854899879905402200621122),(721,55528894341140),(722,127558449938628),(723,89071180521565),(727,1639370194458083372),(728,1639378441399271468),(731,125909249401001),(734,32989308690452),(735,98530332310453589293457414),(736,1135037413527748780),(740,3800484196624749502471),(741,1648386740299874350),(749,1769987775509184518),(751,1144045712428351662),(753,140202833838287),(756,309512818435974972918718758944),(757,140203236532443),(758,30239724142614),(759,144296838723706290810587421937615168020501),(761,138550613057660),(762,391847256132943897),(766,1148554809681100897),(784,13503584172140067930182),(792,279256163923714069),(793,2576140874392781205153698860638252),(794,68727664525357),(796,68726255394893),(797,1153058405952585881),(800,454888304127713285),(802,68725852823612),(806,999903583431557262),(809,9445872514449094074537),(811,67625804152854),(813,139103053660256),(815,563009333827764284),(816,140754200477925),(818,1121523864993964185),(819,4095636594410358423596),(821,29139474259987),(822,76473745677187069708615848),(823,10939768893),(825,123709890871459),(826,68722496839697),(828,34088081891345),(832,2150098843603716468584700197396484),(838,127008694263961),(839,136904701288617),(840,1153061708313116862),(841,125355601207437),(842,1148555360443424943),(847,17181712606),(850,15053110685878018891839),(854,1751936540138848260),(855,391858252256043033),(856,2150086463296555463088087417110534),(857,1787965337157812228),(858,77380550686333686760472748),(859,1751958533056086060),(860,1823994134176776196),(861,32988100501521),(862,1842008532686258180),(863,945855437886111891),(865,1108013067185733795),(866,3252489),(867,15503482966),(868,3318025),(869,3350793),(870,3350799),(872,1139528365549494324),(873,38085074311363111413989420),(874,3318037),(875,16711999713),(876,1121523862712123545),(877,9187519004479382159494),(878,88255311515560969450618884),(879,20771337609743962300903637598471553056),(880,262470492037476332793191841836),(881,3350807),(882,3318043),(884,3350817),(886,3219749),(887,3252517),(890,3252519),(892,3350823),(893,1769972931565568044),(894,69827176546359),(895,1783483730447679532),(896,14352044320389790793794),(897,1819512527466643500),(898,1842030525603495980),(901,14499618272979467206722),(902,14794766178158820032578),(903,87971199107205),(904,139103590695108),(905,26391030702085),(906,15089828501747556081668),(907,7181320242),(909,9408974512256620175567),(910,3252549),(911,32947139726638968994381890),(912,3318085),(915,3252551),(916,3318087),(918,14942340130748496445506),(919,7895895594564756512854),(921,1837518131762454546),(922,7895967656007152246870),(924,17114800374),(925,932341890627543180),(927,262472306053458114634320543810),(928,3318097),(929,68726724976693),(930,8412683654554367066212),(931,140203236311206),(933,69826370789398),(934,56631627210784),(935,3318111),(936,4612140932571314167849),(937,80273342496875),(938,69823015346208),(940,756685010740740136),(941,1026900988382969956),(943,1134987379439861884),(949,1143994578694602878),(952,963850593599782998),(953,80273342496822),(954,1035908187637710950),(955,684627416702812184),(956,1008886589873487968),(959,53330340814865),(965,564555365386387038145450549256),(970,837766849014022289),(979,8191286718314249896081),(986,391843405828792327),(992,144295842390971137499199861702962712723460),(996,53330475188249),(997,3726584609449915523078),(999,262473816140686350512724017158),(1000,1116968032187777040),(1002,1153060609606402210),(1004,103906600550417),(1006,463926291520200745),(1009,15503908959),(1015,12396648918379894784076),(1020,2150098844208105591415721020260358),(1032,15369773192),(1038,16980385945),(1043,8412544059460740653206),(1049,68723436593188),(1054,1117012568181407864),(1058,77077323039681759478710324),(1066,1116972980930379896),(1068,828761849185247365),(1075,9408974493560760926310),(1098,32039854985043497856811012),(1100,9445872502353862181033),(1106,139105000063164),(1108,1116991674373054614),(1109,69827377741886),(1114,140202162667727),(1115,563003286044123168),(1117,113260906021007),(1118,1153061708313116883),(1119,47832917008403),(1120,1013432525396541492),(1122,2056412),(1123,120957151789188),(1124,34088551882774),(1125,990880989202030742),(1126,103915996954786),(1127,1153061707440578750),(1128,103364831633548),(1129,84122774044758),(1130,140204444549304),(1131,60480052568134),(1134,140204712886460),(1135,833250051756556328),(1136,123705327009928),(1137,140204713124072),(1138,140754199847065),(1139,1044949476048052359),(1141,127008023134358),(1144,968383332164452484),(1145,15101214925),(1147,55531914371117),(1149,69827176415287),(1150,1044949475913834641),(1151,141304223744096),(1152,855768601864618126),(1153,135802304004277),(1154,999883789940473998),(1155,140752589652128),(1156,30240126828564),(1157,136905774579798),(1158,1153060608197492924),(1159,1802455),(1161,68723436609568),(1162,70126220505421030774726681),(1163,7896039713597162946600),(1164,10268885128),(1165,2072786),(1166,15369732229),(1168,127557107761288),(1169,262474118076930293647676858374),(1170,205),(1173,463893304023654407),(1174,69825498669118),(1177,32989040254996),(1179,1121523314164293758),(1180,15570935944),(1181,77380550686333686760734924),(1183,123615875086324775648419849),(1184,69827377725500),(1185,137997098647612),(1186,69822679744544),(1187,69822679760934),(1188,454896551270432809),(1191,9076816018191838306482),(1193,9371909852130196578344),(1194,936832844864536709),(1195,1121531562716111001),(1197,13540387581146570522690),(1198,274854729019115366590001463342),(1199,1153061709319823522),(1200,572024229798355023),(1201,4685936918815998140457),(1202,572010484828921881),(1203,34088551882790),(1205,1148557008704381135),(1206,68727664902197),(1207,454892702644117542),(1208,14094467165),(1209,32989040255012),(1210,69827377455136),(1211,67627213692964),(1212,16980336855),(1214,47833453633555),(1215,69822679785510),(1216,68723637919776),(1217,77380661402821424854696098),(1218,563003283896442905),(1219,101716705206406),(1221,68723033899040),(1222,4685909891719534927897),(1223,30240126844950),(1224,11878760480),(1225,1148539963320828054),(1226,436871705521209361),(1228,563017029805252677),(1229,311992928758668593755471593516),(1230,16912310364),(1231,56628540219439),(1232,2435204417556077133828),(1233,1153060607593316540),(1234,21104030009139818081447655068085469228),(1235,141303955308668),(1238,101167217918125),(1239,990895282853126277),(1242,69825297104947),(1243,247720521641435143),(1245,140754200355045),(1246,1761476),(1247,4686022489958167199788),(1249,1720413),(1250,136904701608144),(1251,391843405828882440),(1255,1044961022799282309),(1256,47833453846550),(1257,120958896832659),(1258,11946606739),(1259,2072723),(1260,120960977436832),(1262,9371594577064052989984),(1263,69823015346224),(1265,76170444054393367708303500),(1266,140754200363223),(1268,1121531562716209305),(1269,990847447385677865),(1272,1153052362061488304),(1274,495452589698629654),(1275,1148531716178313370),(1276,936844940499099784),(1277,1121523316177813670),(1278,990895283725664401),(1279,828761849185288354),(1281,60480052568102),(1284,1819524075560099884),(1286,16711999672),(1287,6789217068524942598277),(1289,1153060609605869629),(1290,69827377872990),(1292,101165808427141),(1294,14765072517),(1295,136904701681848),(1296,1153060608667295932),(1298,53330475089945),(1299,9076843046387410083975),(1301,124806919266468),(1303,127558852305022),(1304,69827377856604),(1306,2023644),(1308,14905446626656480796713),(1310,1071978770998018193),(1311,127008694124680),(1313,16980386002),(1315,69827377872958),(1316,119688342092277903713206338),(1317,1121523315976626344),(1318,32947139744644019507281964),(1319,16711950520),(1320,1026940575633997924),(1321,2213857015963320467462),(1322,10773132750418941878293),(1325,123707407409288),(1328,495452590638030889),(1329,982950687764386498554651525143),(1330,262470492332655769768214151186),(1333,14429888659),(1334,1148517422661386385),(1335,34088551653395),(1336,1153061699789250623),(1337,391851654649405465),(1338,37480611392548597437677612),(1339,2072791),(1340,572013782222954537),(1341,37480611536681379444654146),(1342,1819512527466668073),(1343,463924642386993193),(1344,123709689569415),(1346,69822679752751),(1347,454896551404675113),(1348,1144034165945630846),(1349,936845490254913669),(1351,14899929223),(1353,1761373),(1355,69822209974304),(1356,70126220726137000102527111),(1357,16979869849),(1358,1876178),(1359,68725651243067),(1360,69827176046639),(1362,454889953395154949),(1363,37480722203628425615786028),(1364,9408947493957323702462),(1366,139103322128580),(1368,32039854998555396720312336),(1369,2576128491365168170659189658861612),(1370,139654956523646),(1371,15503966423),(1372,238713322386694149),(1373,342311506240749574),(1374,2435204416456364179460),(1376,2804215865172004241414),(1377,1148555359436914878),(1378,56631627382820),(1379,8389361723),(1382,38387490341792246518718486),(1384,53332622934041),(1385,56631425687559),(1386,463924644199129120),(1387,59380540940324),(1389,224305472905220),(1393,59380540940356),(1395,17614218290707897049534109230584750124),(1398,8523595835),(1399,9297987763452249145468),(1402,1819512527802261548),(1403,1044943978355630216),(1404,572024229395554336),(1407,108312969494662),(1408,47832447107091),(1409,119860593524790),(1410,1148555359436914863),(1411,563017029805285453),(1412,14765711556),(1413,572024229395554366),(1414,1071978770998018190),(1415,463926292258414633),(1416,127008023117960),(1417,136354073288824),(1418,113809185407112),(1419,69827377741879),(1420,1135026966690889852),(1421,1008890439305035872),(1422,140204713124047),(1424,69827243204646),(1425,56628540227631),(1426,1044962121103302792),(1428,68915708509054978114191514),(1429,1761413),(1431,135254360342735),(1432,1044949476047986823),(1433,127556637565063),(1436,83017289097254),(1437,8523395679379461947524),(1441,936844940499099788),(1445,17114800360),(1446,144296838723706290810476723457673614475268),(1449,9408902454662783434928),(1450,32988368994321),(1451,140202431144134),(1452,8412683654553561759844),(1453,1040445876421034153),(1454,1148553160413692102),(1457,108313439436965),(1458,1035950524204638342),(1459,756688860172288040),(1462,1153061709118496990),(1463,108099036849946628),(1464,1153060609606852828),(1465,6789217058628868055173),(1466,29140078297108),(1467,828750302635237509),(1469,6198795142532256833576),(1470,16980304077),(1471,101165808427143),(1473,7674638263316085088392),(1474,1044961022799421613),(1477,1121527164602982497),(1479,15369732306),(1480,1153051262550024368),(1481,563003285842878496),(1482,68725651120160),(1483,140752589668512),(1484,15235514564),(1486,14905541226988136898592),(1487,53327991848980),(1488,423386197419933718),(1489,981897982156111924),(1490,17614360195764021198591594200123359236),(1491,127557241962632),(1493,1802373),(1494,69822679760918),(1495,140200551743650),(1496,68726725247029),(1497,135255434215631),(1498,720660063086321797),(1499,1148545463832297679),(1500,69825498636355),(1501,8818588628804915822788),(1504,1153061708313141311),(1505,1044962121572974728),(1506,140754602811582),(1507,67623992074276),(1508,127556637491333),(1509,69822679785494),(1510,1876183),(1511,8560253110688288637014),(1513,1108003719927685270),(1514,252559716987521837668862312452),(1515,10268885137),(1516,2089209),(1517,2028404387190916764624879892971526),(1518,923334691372802184),(1519,17181909223),(1520,123153825849411),(1521,1148545463832068262),(1522,1044961022799421573),(1523,135254830145734),(1525,136904097587335),(1527,1819512527668027438),(1528,136905708339425),(1529,2576175536713659888926703575646268),(1530,140752589668572),(1532,140752589652175),(1533,391847256133115929),(1535,572013781216305193),(1538,572025878663061559),(1541,572004985123282969),(1543,124809201172684),(1544,14430101639),(1545,88859848212345678522023942),(1548,981897982155882520),(1549,144128933447737351),(1550,1802387),(1551,15503909014),(1552,102266461036706),(1553,1876115),(1555,87971199107081),(1558,423386197889835033),(1561,88859848225856477404135430),(1562,563000534513369133),(1563,1153052361591488681),(1568,16712122552),(1570,121504558719036),(1573,51683154124822),(1574,436871705521192977),(1575,1071984268623061157),(1576,10847144930335655264275),(1577,116010826244260),(1579,572025879535558743),(1583,262460819745340580137078677510),(1584,136905774579814),(1585,1008926177124515936),(1586,262470492037476332790507159556),(1588,495452587550883862),(1590,69825095983126),(1591,15101296847),(1594,119687567288493311217205314),(1596,454892702644117512),(1598,69827176136751),(1603,129757741859012),(1604,463901001746030614),(1605,3800421122591875735577),(1606,3800452665381587591193),(1607,3800484172986658979881),(1609,1112514464635592872),(1610,1116976830361927800),(1613,609136625549358421578226147490),(1614,391843406298685460),(1615,3210048751038498021398),(1616,1117016417612955768),(1617,1148554259388268664),(1619,549493036447842323),(1620,1031414484353220741),(1621,51682885427219),(1622,95668787273879),(1623,123709957996704),(1625,17181712544),(1626,120957152002201),(1627,84122774044726),(1628,139104060448956),(1631,8412404431376664789092),(1632,828761848916770978),(1633,139104932405401),(1634,1139531663682060433),(1635,810732055700734004),(1638,238718270792957957),(1639,571987392802971689),(1642,463924642386616327),(1643,126455716831366),(1644,136904298537113),(1647,16980050101),(1648,108309143937125),(1651,140202699489334),(1652,15503483006),(1654,15503843494),(1657,1076487319165960318),(1659,1153061706232332450),(1660,436900846203306001),(1661,262463237855265752722788368388),(1662,9408843893572164190248),(1664,1044961022799061125),(1665,9445881521099733999679),(1666,3579060193706555678737),(1670,3800421130838347161625),(1671,22541666271249),(1672,16980582631),(1673,123709823770784),(1675,1153060608063275196),(1677,37480722140568683440119854),(1678,53327991832584),(1681,391830761445163027),(1685,14905541226988136923168),(1686,17181909238),(1687,633901773896041289189075361833),(1689,140204443983974),(1693,16980385952),(1694,65894242622850078675615876),(1697,122106193731488467680346156),(1698,119860593467446),(1701,1148543264271990884)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x291c1878b0b0c65 0x42c12283350c86 0x125c07386b1048a 0x29bc4a28a85000a) (w 0x42e0b68487066a 0xbe6086893f0225 0x7ba24bcbd9103d 0xb3c5d1878502ea)) (q (w 0x2bd4406463387ae 0x18cc114872d144a 0x100426484250492 0x2e5456385050a12) (w 0x1fcc0b6880f1036 0x2462114c38f1026 0x1e8c0478bab198e 0x2645d144018bea))) (q (q (w 0x111c0ba80c703de 0xa2c1498785011a 0x100457a831706aa 0x203400588211036) (w 0x1404266872d0492 0x12843f9880f1036 0x2c41084a50946 0x10ca0f7ca931026)) (q (w 0x9246638373075e 0xa4e3f9808f1232 0x156c6638085025d 0x18bc14981eb05de) (w 0xfe42e0412f892e 0x23dc1a8425f84be 0x94c06e42938b5a 0x17342f58691041a)))) (q (q (q (w 0x2fd206ec6a10f86 0xe44598420d8d42 0xfe62be840e84a7 0x2302200c445195d) (w 0xe3c409440f832a 0x10ce4e882de884b 0xf9a1bbc37708d1 0xa843ca43e782ee)) (q (w 0x1aa40bb840e8543 0xca21f3c6a907ce 0x10c2207c61b1a02 0x18bc1f38815092e) (w 0x6d60da838f1026 0x315a1f3c58f11a9 0x9341a844318b86 0x250438f8350888b))) (q (q (w 0x134c1c08bf2892f 0x22ac26383f28703 0x6d440f86d11042 0x17a4284455b871e) (w 0x18ce25d820c8bd3 0x140a348c02706b5 0x1ada281c4a5160e 0x1d1c40c46b18666)) (q (w 0x25f40e381cf06f6 0x4340138abd1602 0xe3c4db881301d6 0x208c09787a302da) (w 0x1fcc4068815101e 0xe3c60288128d83 0x2054360880d0e3f 0x2082360c00b1042))))) (q (q (q (q (w 0x203440a800b0e3e 0x2c09788228017 0x1b040f582288e3f 0x20543d1800b1046) (w 0x207c23586d11042 0x5b440a4229836a 0x7bc65547318f46 0x4340138047157a)) (q (w 0x3ac11487310222 0x7ac406880f0f46 0x205400588230d82 0x156a005c4250e3e) (w 0x203419a800b0886 0x4be097882303df 0x131c2728c2d1025 0x372114c00b101a))) (q (q (w 0x1e8c00582290af2 0x3760f78823025e 0x374114cbc10015 0x7bc41186a10b9a) (w 0xdec24240dd8016 0x3840758a7f1026 0x22f416e82e30c0e 0x20340e784ed0452)) (q (w 0x185c68144258016 0x204c16e862b090a 0x384075837b0c0e 0x170c63485550aa2) (w 0x73c3d1800b084a 0x1a8406e8819101a 0x2c3f981ef1046 0x1f0c4c140dd825e)))) (q (q (q (w 0x18ac00584e50d42 0x88402a81e8884b 0xa7c2c381af0432 0x235c1bd8be6835f) (w 0xbc421281af102e 0x170c06e81b5025e 0x18ac00584e50baa 0xdb442241af9032)) (q (w 0x110c2c98bbb17ea 0x3742e981af0302 0x1e120c0c00b0d42 0x30dc29c828b0cf2) (w 0x8a406e812f0f46 0x6060c0800b0d42 0x2084523856f14e5 0x207c40986d101d6))) (q (q (w 0xcd41c7880d036a 0x203440c81811046 0xa097c12f0f46 0x4bc0f7882309da) (w 0xe00587c301ba 0x148c32c85b71935 0x37627683f28017 0x231a097c0eb1599)) (q (w 0x14d42fc418196e6 0x143428585b90cf6 0x17344b58b6d0636 0x193c3e9845b0bd6) (w 0x6d61ef8998835f 0x7a626f84e90635 0xcd40e78b210d09 0x8a60718b4c83df)))))) (q (q (q (q (q (w 0x1a92018c0311129 0xbf617e867f0e0a 0x36c45f833305b1 0x6a437886ef0daa) (w 0x16042ce42d9805e 0xf7e07d8cbe871f 0x10964168c05110d 0x1d6c22a830101a9)) (q (w 0x2940518a51047e 0x3563ed815b014e 0x294423f8305047d 0x1f6c0538157014a) (w 0x1eba0abc099012e 0x20b41ef830192ca 0x55c0b08d4b110e 0x5d404b809301aa))) (q (q (w 0x2942182c0990266 0x2d6223fc4e109d6 0xc1443084858206 0x55c0b0847f10de) (w 0x26404b817501aa 0x294206ac1330126 0xc020abc4f709e2 0x294420980c500ea)) (q (w 0x118c22a845706ca 0x11fc437815710c2 0x21ba180c0a50fb6 0x1ebc18587c90802) (w 0x294180815d07be 0xbfc4168343110e 0x3541968baf0a6a 0x5d43ed81330272)))) (q (q (q (w 0x3560498099012e 0x18c05bc0b70845 0x58c1ca827d050a 0x1d6c0948103003a) (w 0x24c0ba89d3027e 0x2640ab80a501aa 0x4d4242815c8207 0x2640ba81570206)) (q (w 0x20b2081c0a50126 0x27dc2124133980a 0x4d44428a5110de 0x4d626184b30976) (w 0x9e621a82790189 0x177414480b90845 0x9e44378965110e 0x17c02e87af105a))) (q (q (w 0x740a683df00a6 0x29409a89d30eb6 0x26404980d502ea 0x15c05b405d8252) (w 0x18c20880c480af 0x9f4142827700ae 0x4a400e805d02c6 0x4d44e9813f0eb6)) (q (w 0x354049809902ea 0x15e0818861014a 0xa2202ec4b313b1 0x53c01f80b500aa) (w 0x221201fc0a502a6 0x4fc031c4c30266 0x221c0818861007e 0x107423f886f1a96))))) (q (q (q (q (w 0x5d406a805d14a2 0x274a01fc0570132 0x21bc01f875b00c6 0x15c6a5847f110e) (w 0x2640ba810310c2 0x58201fc0d50126 0x1d1202bcbaf09f6 0x20b46028861025a)) (q (w 0x2182031c12702ba 0x221c03181570266 0x12ec442886f00ae 0x8fc093813f0986) (w 0x24c04b87db007e 0x35402e8a51014e 0x232201fc09902ea 0x18ec001405781c2))) (q (q (w 0x18e270849e80bb 0x171c0e9899f04e5 0x23c205ac33b04d6 0x2de32a84ef0256) (w 0x1d4205cc311153d 0x12dc13740d58942 0x4ae1c583aa8207 0x4b61e18c7519f1)) (q (w 0x4ce0af841f02b5 0x170209ac2ad194d 0x8bc2e0414d87ea 0x55e12582c6829f) (w 0x29ea0adc5f30f71 0x134431415d87b6 0x9ae026885e82c3 0xaa137c04d10c1)))) (q (q (q (w 0x9ce56b8ac507c2 0x269213bc3e11575 0x11542314279894a 0x2c22a820a84fb) (w 0x173c29f853d032e 0x20ac18a80d30bc2 0xc35186a9106e 0x15cc291862505ce)) (q (w 0x2e50f89bb0f8e 0x170c34e8c571071 0x15cc291882b01a6 0x1aa441b88291376) (w 0xd2420340d39376 0xdd42ca420b8732 0xb2c3e3877304b2 0x15cc00584530416))) (q (q (w 0x273a005c6250a46 0x15cc291800b0a6e 0x2e4dd86a301a6 0x2e72069c3fd1605) (w 0x1ae4105c46717de 0xa1618a877e84b3 0x21e2156c60312d9 0xc5c38242b98572)) (q (w 0xab615682c2858f 0xc5406ac0d513d5 0xbfe07a80028597 0x262a180c61b11d5) (w 0x2fc4415430582d2 0x1e921a4c5770c4a 0xdd6414866501ea 0xe56217843b1605))))))) (q (q (q (q (q (q (w 0x8243fa837505d9 0xdb408a8b0319da 0x2c1ca83f91622 0x18942bb863d0692) (w 0x2adc2788829183e 0xe246a241159052 0x9fa1bac3b50766 0x33b4211820900aa)) (q (w 0x18f41b68b030b9e 0xe541ba86250756 0x2494581427f8aee 0xea13fc27f0712) (w 0x9fe13f839988aa 0x78c0a7c14f0bed 0x15410483df930e 0xe542e78ced06ea))) (q (q (w 0x1a741e2839909fa 0x2c312863d1a5a 0x19741a484ff0aee 0x2e13f811508d6) (w 0x2e0058d11106d 0x456117829d0d69 0x15a213fc48108c5 0x120214ec5cf0726)) (q (w 0x120c5d5861b1766 0xdd635d878c8693 0x1b6c02a85e50765 0x10fa1c9c52313f6) (w 0x307c2be8bc306e6 0xfbc24a8a88872b 0x8242b4841d08c6 0x2adc229838d072a)))) (q (q (q (w 0xe56312857d0c7a 0x2d6a1e2c4b31839 0x3074679836d07d6 0x1dac1048569078a) (w 0x15f431e808700fa 0xe8423243f58c4a 0x21c3b5845707ea 0xa8c3cd43a180fa)) (q (w 0x24dc10d828b060a 0x228c3dd80030002 0x1a3c1ca886d037e 0xe84312857d12ae) (w 0x10bc1e28a88860b 0x15f418289210766 0x17c454c43058742 0xecc1d883730b12))) (q (q (w 0xdcc2f883b4872b 0xe4449b85890436 0x43f88305072a 0xc161d0857d17be) (w 0xaa40cf855d0581 0xe5622b880b0006 0x21ec0b6844713b9 0x12cc54443a18a1e)) (q (w 0xe841d9838907eb 0x1eec16a83ef0616 0x115c1ca89e9056e 0x221c182880b183a) (w 0x18942be80010aea 0x1e2a1cac00b17be 0x1eec36b887b02da 0x202c1ca806513d2))))) (q (q (q (q (w 0x2c312857d060a 0x2a221d0c0010aea 0x78c25984c119da 0x6433883a1046e) (w 0x8de5ef8305183a 0x31e21d0c2b705a9 0xbb4045879b052a 0x221c312857d0c7a)) (q (w 0x194182880b0aea 0x8dc1d08003072a 0x1dc3b542378002 0x120423443958102) (w 0xec41c883890b12 0x10bc1fa43f98fe2 0xe441d9836d07eb 0x8dc1fc83730b12))) (q (q (w 0x2a22200c57d0fe2 0xecc1b6842f04fa 0xfe41b985890722 0x10042be87f1046e) (w 0x11a41f583f484fb 0xb521d3c27d074e 0xbb40b483f58fb2 0x1194042861f0f76)) (q (w 0x41d583910ed6 0x202c312857d0c7a 0x9f41ca879b060a 0xfd21d3c3a7046e) (w 0xc14176880b0002 0x15f4513861d0c7a 0xe543cd81690c4a 0xdcc3b5807b0f76)))) (q (q (q (w 0x8de13e8237074e 0x312a13ec3151265 0x12041bb43058992 0x30844f84377802e) (w 0x13cc27d833f1832 0x342fe829905d6 0x151c699869d0b9a 0xfa41d9433f8afe)) (q (w 0xa1e1318286872b 0xcfc1d3cc05046d 0x130460c433f8016 0x6f43bb84f1183a) (w 0x71c22c829d04fe 0x114c1bc823712fe 0x15fc005833f0f56 0x6f617380030f3e))) (q (q (w 0x7ac0de8d1109e9 0x1b5c3d641bd85d6 0x6f617581bd04ff 0x2bd4077802f0d71) (w 0x2c0416082c3041e 0xaa4002896705c2 0x6f60de8a0c867f 0xfd60058335046d)) (q (w 0xfe600182e91419 0xa1fac37907e9 0x9fc31289e90746 0x2c0de87fd07ea) (w 0xc541fc43f58aee 0xae213fc27f07ea 0xe8a13fc27f1a22 0x1b5c13f43f5862a)))))) (q (q (q (q (q (w 0x33b447383de84ff 0xf7e2e7842f0712 0x174408a869d074d 0x1974007827f119a) (w 0x45629385770016 0x1ddc1d0869311a1 0xbb41a48253022a 0x15dc0de8625141a)) (q (w 0x5bc3be84470a4e 0x54c594411584fe 0xcb4293834f0616 0xa64176861d037a) (w 0x8dc00681870bfa 0x2c13f8115180a 0xa62006c577037a 0x15dc13f85fd0292))) (q (q (w 0x2c13f800d074e 0xd2c60c400d8f56 0x148c0c383a6822b 0x343d7827f0016) (w 0x179c063400d8f56 0x9fc5c58bdf0116 0x52619a83f4818f 0xde44f482370006)) (q (w 0x2c31287ff0aee 0x340bc80c7037a 0x27a42f0852c818f 0x15cc291862517be) (w 0xfc13f81bd1716 0x15d201fc00d018e 0xc154831503ca 0x34005862513d2)))) (q (q (q (w 0xa1400140c78ae6 0x1ffc312857d13d2 0x1e440a9c27f037a 0xfe006803f018e) (w 0xfe2063c4f30bf9 0x31c11b833507ea 0x1e4421b844114a2 0x6f400587ff02a6)) (q (w 0x31e01f800d04fe 0x9fc5c585e517bd 0x1fec4a4803f018e 0xc5400582a9037a) (w 0xcd414c8236807f 0x15dc13f800b065a 0xfc4f48002818f 0x3600686250aee))) (q (q (w 0x8da01fc97712d9 0x2c602815386f2 0x292a006c00d04fe 0x53c65641798602) (w 0x10dc5e982a5130e 0xe6460c85cf053a 0x114c102877d07de 0x189433287a10c7a)) (q (w 0x3413f865d037a 0x61e29380c70aee 0x30c0a88c450279 0x2ed422080991676) (w 0xa7401a80fd09b2 0xfd40e387a10f06 0x15dc006800f12fe 0xa2c1a7816f02ce))))) (q (q (q (q (w 0xc18a827f069a 0x2c0de80c7030e 0x14f2061c379046e 0x2e2c4dd80350bc2) (w 0x71c3ff829d0a46 0x1994001897f07ea 0x3413f800b037a 0xd606180c70aee)) (q (w 0x8fc15a894f0229 0xb340018b850ba2 0x1ebc1fa85231716 0x3c31280350f42) (w 0x3413f800b037a 0x54c06180c70aee 0x1ee435189ba801b 0x2c6201ac00d0f5e))) (q (q (w 0xe4c20c83030cda 0x18942918b8b1376 0x15f4006827f037a 0x22140078a9a8187) (w 0xd406180c7801a 0xd606380348187 0xd406184551539 0x30e34b84d0806b)) (q (w 0xe6449283df1631 0x18942be863d0a4e 0x6f468880350f72 0xe4c2c6400d801a) (w 0x2a0407840358afa 0xec2063c439085a 0x34f2078c391144e 0xe242608115802e)))) (q (q (q (w 0x115c22f80f10db6 0x15f4347861b08aa 0x263451740f18c4a 0xdec1b187790ee2) (w 0x61e259802082a3 0xe44232836d02a2 0x340058389071a 0x6f607884830afa)) (q (w 0x173c1d08c4f16c5 0x54c4a0830b085e 0x165415c868f0afa 0x12cc01084a10986) (w 0x5e20f2c59506da 0x3407a87fb0202 0x94e2ca83710d1e 0x13ec5828cad0ad1))) (q (q (w 0x157c11b81870bb2 0xdb4250857d02da 0x6436d86150b2a 0x2d8a0c3c00d0d1e) (w 0x4dc0f183a1045e 0x245411b85d90ad2 0x61c35f849d0042 0x16541b681e504a6)) (q (w 0x1a3c006800b0032 0x660de80f10afa 0x34005891502a5 0xe545e141538afa) (w 0xa9402984950ad2 0x1fec3ac8179156e 0x1a3c006803501ea 0x15f4312848317be)))))))) (q (q (q (q (q (q (q (w 0x640de80f102a6 0x7201ac0030dae 0x72029c3eb085e 0xecc1b6805519da) (w 0x12cc2be80530756 0x6f400c80350ef2 0x1b5c00180f10906 0x11541f485648033)) (q (w 0x189423184690c36 0x1b6a01ac9c50afa 0x2eac60e803506ce 0xe440a840358d1e) (w 0x30745d58035071a 0x2c2be86d70032 0xa00cc003001a 0x7408a4035919a))) (q (q (w 0x1561e2802080a7 0x54400b84550905 0x2c02a838d0722 0x1622005c00d0afa) (w 0x15ac0f082091792 0x154176800b0d86 0x6415e800d020a 0x2ecc2be86250c7a)) (q (w 0xec607400b8c4a 0x145a005c00b0c36 0xbb41c48ced085e 0x6415e800d020a) (w 0x2c2be86250c7a 0x2f8a005c6d7124a 0xc543aa400d838e 0x1bfa01dc16d0033)))) (q (q (q (w 0x140cc8933096a 0xb9c00140558552 0x18dc3088a4281e3 0x456354859101eb) (w 0x9ec11785c11721 0xfc410983bc82a3 0x177a0a9c4430bf6 0x1f4408815302a2)) (q (w 0x18445b2841711e6 0x45431b89e501be 0x16442a1800b149e 0x1aa434f40df8d52) (w 0xc544a040df81be 0xed422b80c6822b 0x5461b884af171e 0xe6a0a9c32f0d61))) (q (q (w 0x130c5d5417986e6 0x6f627d8cfc830f 0x1d620f2c4fb0f4d 0x2cac547847d0202) (w 0x2eac5b388ca8413 0x274c3ac42138f7e 0x11145044237935e 0xe740a088d684a7)) (q (w 0xe0a0a0c37b073e 0x188c696427b87fa 0xa1639d84d884ff 0x136214cc45307dd) (w 0xa9624a829d89ee 0x1d6408b80d108b9 0x1efc0c28beb0162 0xdcc29282a50c4e))))) (q (q (q (q (w 0x2c4de890f179a 0x2c5c3fa40b1924a 0xa068c4c71016 0x13ec0684185856e) (w 0x202424a80d189b2 0x60409042a5924a 0x5b43d088df16fe 0xc31787bf02ce)) (q (w 0xade25185048303 0xa94231845501a1 0x108a068c9251012 0x2f64217880b0862) (w 0x1d6426c80a90716 0x24945d58399183a 0x128405887fb01a2 0x278c05e42a59012))) (q (q (w 0xaf43ac8a1d007a 0x60412d8469046e 0x1e8406880ad02ce 0xf60b7878302da) (w 0x9444828b7b0179 0x2c5205ec097026e 0x4ec092875900fe 0xf40568097017a)) (q (w 0x5b43d080d1014e 0xf60b7878302ce 0x193411f89430d29 0x202c311803d175e) (w 0xa943df83151282 0x59c40480d1014e 0x2d9a01ec16f0f06 0xf446f811b16ee)))) (q (q (q (w 0x5bc3c181670c5e 0x136201ec16d0f42 0xf6492803d0732 0x136412489530a09) (w 0x46c01b8b66815b 0xde00188df0242 0xcb405ec69d1789 0x14144a98981026f)) (q (w 0xde3178173006e 0x157c405813717f5 0x249405680370f42 0x202415280b10ff6) (w 0x1cea09bc7f5007a 0x1e0c127825702ea 0x1fd430c842b05aa 0x1a2c191832d175e))) (q (q (w 0x188c2e9869d017a 0x2f63df88030fee 0xc05e895315a1 0x2b401b87a1026e) (w 0x2c43fd80d1124a 0xde01e82a51012 0x59404a80a30eb1 0x49c195825104ba)) (q (w 0x4f40a18cc5024a 0x2645a180990f7e 0x2560268896807b 0xd544b68243178d) (w 0x307a04cc313049a 0x6ac00140a381fe 0x2f61748002815b 0xa068c2d30005)))))) (q (q (q (q (q (w 0xb5c00140ff85aa 0x4f61728002826f 0xa0c0c1b10005 0xc7400141ab856a) (w 0x8de15e82ec8363 0xbba126c2bd05e1 0xaf40e1424f857a 0x71615e81c48387)) (q (w 0xa128c3270005 0x26b4001425b8b16 0xa96507800284bb 0xa15aca2b0005) (w 0xc9400142b994d6 0xb4e4ff8002859b 0xa16ac8590005 0xaf419442d7904e))) (q (q (w 0xb9e2b6800285cb 0xa174ca6d0005 0x240c00142ed8db2 0xbc6184800285df) (w 0xa180ccc10005 0x2f94001430399be 0xc7664980028613 0x22a20dfc2bd037d)) (q (w 0x2fc0014323857a 0xc9615e83be817f 0xa193c2bd081d 0x56c001432998a6) (w 0xe1d0800282b7 0x1cfa01ec2bd0079 0x190c34288ab0816 0xcae06c8ccc857b)))) (q (q (q (w 0xbc21a4c6390dc1 0x3fa1a5c03513fa 0xb1a0d8c1ab0362 0x114c45a42c7861e) (w 0x73c0978c6886f3 0xe4e30980d0825f 0xdbe1b785b5190d 0xa5c05084290059)) (q (w 0x23f41b988d2805b 0x5bc3c6844717ae 0x163c24387ab0eaa 0x147a050cbd910da) (w 0xf8c2d74395862a 0xc54334896d0737 0x1fec0a48828873b 0xe8657c86e0873f))) (q (q (w 0xe9e2c283af0769 0xc2c18a8a2110d5 0x20a410385a9150e 0x2c43187fb0d52) (w 0xef643480df10c2 0x17405f831d0c79 0xef43e980df017a 0x150c436405d90d2)) (q (w 0xcc05e82a9128e 0x2c4318829039e 0xce434805d0ff6 0x176173873504b5) (w 0xce4348cd90065 0x71c0b785630f19 0xcc42f897f1302 0x21a402e8869066a))))) (q (q (q (q (w 0x174307863c80bb 0x176434859105d6 0xb5a05fc40d10d1 0x184c17582d511a6) (w 0x176434805d017e 0x217c02e83150141 0x21a2019c8690066 0x2fa019c03311ca)) (q (w 0xce43480331216 0x21a40198cc310d5 0x160c47140339052 0x174697886080bb) (w 0x218c436864f0d2e 0xcc3fd88690016 0x20a40e7897f1052 0x1fec434800b10c6))) (q (q (w 0x2a1c414405d8066 0x21ac18a87fb10c2 0x198205fc03300ba 0xe7c485886d0d3a) (w 0xcc05f805d10d6 0xa9c20d405d90d2 0x2f40b982a50236 0x218c3fd81cf00ba)) (q (w 0xce01988690016 0x5cc01988d30235 0x20a4434805d017a 0x9b413889668067) (w 0x2fe0c289d480bb 0x20cc3a1819f0735 0x16141da425b8446 0xdc4611801109ba)))) (q (q (q (w 0xfac217805284e3 0x11a41388c2308aa 0x9aa138ca9d06e2 0x2ec2fd42a58972) (w 0xc9c54e40bb8a36 0x7216ac371010e 0xd941b7807d174e 0x307430d845505ca)) (q (w 0xdc40088461123a 0x10bc0f342e78b0a 0x115c02982e506ca 0x79e2c283710022) (w 0x4ae00e842f0255 0x130425981e71539 0xb541d341e785ce 0xdc417384b303ce))) (q (q (w 0xc241e541e78b0a 0xe6430d80530256 0x16140088925153a 0x4ae1b881e70b2a) (w 0x14e22b845500a5 0x2aa2097c0eb025d 0xb5627d81e78c1e 0xab2172c5d70bed)) (q (w 0x327441a42e7862a 0xbe403480ce8613 0xc7622183f285f3 0xd3a193c443195d) (w 0x65426c425384a6 0xdc635088ce86df 0xdba1cdc4bb18dd 0x40c26c436f897a))))))) (q (q (q (q (q (q (w 0x1384193439b8736 0x1fd2193c1770736 0xffc23c839b81d6 0x1ff40b684cd0a0e) (w 0x12435e439f864e 0xe6c23c80270222 0x14141ed84a30786 0x12b43fb8803063e)) (q (w 0xe7c19387fd02da 0xe9e3da87f48093 0x1ca1dec9c30cd1 0x2bd437086c9059e) (w 0x12943e043bf82da 0x17d41df8675172a 0xe9c3fa822b0bda 0x1fdc40180270222))) (q (q (w 0x13241cf816d095a 0xe6c19387fd0092 0x25c26082848093 0xbc412482e90696) (w 0x169c28240978f7e 0x1e840b987bf02de 0x8ae19387fd0092 0x3840f281bb09b1)) (q (w 0x29414481c71742 0xba404b83410baa 0x32d2052c2490f7e 0x1e0a0ddc7bf0982) (w 0x3014405822b014a 0x1243d08173095a 0x29619387fd0fea 0x24e17480930e75)))) (q (q (q (w 0x1c14115c2c716a9 0x5bc16789130786 0x58c5b380930f06 0xd040dd84d90156) (w 0x1fdc3df880304c2 0x132426684c70492 0xd4c14782c68157 0x1cb41e18af5069e)) (q (w 0x9043c1816f059e 0x132405582f1012e 0x202c0b980a5099a 0x1efc40187f5180a) (w 0xc9c3fe84ad0fee 0xc1204bc0490f42 0x109c37f872d0296 0x1b7c1978af5005e))) (q (q (w 0x99416782c91266 0xc540b7834f1316 0x200c0b780990fea 0x25c19387fd0fee) (w 0x110401e40a5895a 0xa840b2403d8982 0x2d9c0f28993175e 0x6f4053843712aa)) (q (w 0x2943c1803d09b2 0x1e840b980970f7e 0x84a01ec2490092 0x202c18a89410942) (w 0x25c2568173007a 0xe8201ec0490f42 0x1294251824712ea 0x25b40b68c7d06aa))))) (q (q (q (q (w 0x12632183151282 0xa7204bc4cb056d 0xa643fd40a589e2 0x45c10440ab807a) (w 0x1fec3df80ab014a 0x12cc48740a5807a 0xf601e87fb014a 0x29601e80b1100d)) (q (w 0x5dc23180c70a29 0x1efc1cc84bb183a 0x1ff411680368157 0x2c601e88070156) (w 0x1e82061c6230185 0x1fec3fa80b112ca 0x130c061880b014a 0x201c05587fd006e))) (q (q (w 0x201a052c7bf007a 0xdba055c03d035a 0x1ff405284eb02ee 0xf440380ab006e) (w 0x2ac01b87fd0d52 0x317a01bc03d100e 0xc342de403d809e 0x2ae1218972814b)) (q (w 0x2322058caff0a7d 0xdfa025c9670096 0x30e39287670b96 0x85a063c04b1245) (w 0x1e15480070196 0x9620a5c6bd15b5 0x135420441639572 0x99a0b2c4030b8a)))) (q (q (q (w 0x124c6a141bb866a 0x22ec48041bd8676 0x3d2099c1730266 0x18fa07ac58f0d46) (w 0x18bc01986a3046e 0x58a0f2c1eb0b1e 0x4ac17f41639256 0x217c31780330f56)) (q (w 0x22620f2c1e501ea 0x282104cb710ca6 0x1a8c30686770616 0x130c41480f510be) (w 0x79401b86a30a56 0x5f41ba87aa8143 0x12e4486830b103a 0x7a4106417d8d4e))) (q (q (w 0x5820f2c4b905a2 0xda418d8ae31766 0x268c2d4860d0ca2 0x73465c8d170cee) (w 0x2184483822502ce 0x79443686a70972 0x5f469d41cd9052 0x12e40e68209006e)) (q (w 0x2a8454b417d8d4e 0x1cb41e18253058e 0x190c0b782cf012e 0x7961108036839b) (w 0x1622104c18501a1 0x2e0c17842138d8e 0x21ba10bc9f905d2 0x1e401b422184e2)))))) (q (q (q (q (q (w 0x8b6138882c80f3 0x84a10ec21d006d 0x1a0207cc46b01f2 0x327a109c333065e) (w 0x15942b3837b038e 0xdec006425381d6 0x79c1968a7305c6 0x18a42e680eb04a6)) (q (w 0x9661438966801b 0x318a01fc19f007d 0x199a133c4f709e2 0x180c4da86fd0816) (w 0xa1e0178b6e850b 0xa6646482898096 0xa763be816d0f1d 0xb1e0b4816f0f59))) (q (q (w 0x6d62d581b515c5 0x22ac2e385c50701 0x21ba193c6430d0a 0x154c43d43418256) (w 0xdbe02688288697 0x242407180e704ed 0x67c1038c890fba 0x154c3bc427785fe)) (q (w 0x11ac3ba827706eb 0x9de01b875b0eee 0x15e4316838d0501 0x1c4213bc36704ee) (w 0x9dc2d985850162 0x1f7417f40b186ce 0xa06008836084ef 0x5dc2468d1307a9)))) (q (q (q (w 0x19bc22189410942 0x21521c0c36d06c2 0x19cc5ec8371042a 0x137c1ea421586c2) (w 0xd8410a820d0bc6 0x3d43f4421586da 0x1dac1c087ed009a 0xd842a98771042a)) (q (w 0x132c57686b681eb 0x8562d88aa70eba 0x8541ee83e30a11 0x1d4c0b6874d15aa) (w 0x2b14125852106ae 0x1d6c1b4877515c6 0x69407a87790ed6 0x1b1c1b087ed0ee2))) (q (q (w 0x1b1c1b041a586c2 0xdc632282b6842b 0xd5414b87090e16 0xe060b6874d0cde) (w 0x1fc4315819308f5 0xe0414581cd0282 0x5b43378ad506aa 0x92c2d485ab06da)) (q (w 0x1484562827715c6 0x1d4c0d282150eea 0x1de41b0836906ae 0x1dc4229875b01ea) (w 0xd820c9c361001e 0x25c55941a5801e 0x25e32184cf15f2 0x50427d85d31479))))) (q (q (q (q (w 0x33a4124877507aa 0x16ac01180970fe2 0xd3c145824704ca 0x19bc0c1865f0efe) (w 0x1d4c026875f0b82 0x1d6c118836906ae 0x1de40b6836d0326 0x25e0d2836101ea)) (q (w 0x2f643b589650f8d 0xd8404b87e90283 0x64c07a8779034a 0x85607587c6812f) (w 0x44403285930435 0x19bc0c1828b042a 0x2bfc026875f02da 0x1de40d283610322))) (q (q (w 0x25c01b819301ea 0x3d40a08778812f 0x25c3f481a50326 0x1f1a04bc28106c2) (w 0x2c600781050162 0x2ab425080090ef1 0x2d2c308876b08c2 0x136c3f4858f036e)) (q (w 0x2c400780970ee2 0x25c4de40b18ebe 0x8ec58e83d481eb 0x1de20a0c62305a2) (w 0x5043b5896501be 0x1dc426d87e90ee6 0x1d7c00780b101ea 0xd9404b853a8163)))) (q (q (q (w 0xda058c75f0162 0x19fc35240df8b26 0x64627281e88283 0xa720c9c4e704cd) (w 0x167c19241a5858e 0x8562cf82fc83d3 0x2932118c4bb07c9 0x166c4ae423b8b32)) (q (w 0x92e2cc83c0848f 0xc2133c3591129 0x1a6c0d7403186b2 0x460088150835f) (w 0x24a0a8c64318f9 0x112405d4093802a 0x5961be81648177 0xda13bc5210b91))) (q (q (w 0xa7631f828185d6 0xda163c591006d 0x2b401b429f853e 0xbae2c38036815b) (w 0xda17ec57b006d 0x7f401b42a38546 0xa6e14d803683fb 0xda101c203006d)) (q (w 0x23401b40898112 0x23e0478036811b 0xda041c083006d 0x60401b407d80fa) (w 0x7760ee80368303 0xda0efc1df006d 0x21c01b41e183c2 0x7fe0ff8036810f))))))))) (q (q (q (q (q (q (q (q (w 0xda100c201006d 0x3c401b413d827a 0x86610c803681e3 0xda10fc21f006d) (w 0x7ac0f140378436 0x7060f581c083c7 0xbca0e1c1eb0385 0x7ac048421b83d6)) (q (w 0x8de0f582368123 0xd3a0f5c1eb049d 0xec2127c3530932 0x23457b42f3811e) (w 0x171c038432581be 0xd66175854080e3 0xd221b0c62916b9 0x1d6c1b087750e9a))) (q (q (w 0x142426684c90256 0x5b45638b950a0a 0xd8c1b3875306ae 0x25c058836512e2) (w 0xa3c4cd43498ef2 0x8c09881830f92 0x7140e18241064a 0x1d4c60c82c90256)) (q (w 0xf1c1b18197012e 0x1de40c783cb07a2 0x63e05883150cfa 0x70e1b2809708c9) (w 0x70a066c0cd0575 0x1592007c105001e 0xd9c2e68a2f06c6 0x1cf40d941c38ed6)))) (q (q (q (w 0xdac560871d00de 0x2adc3ba87dd1256 0x16ac3318505098e 0x1d6c06a803f033e) (w 0x3c3bb8ab90256 0xbf40e1406f8162 0x35c2528c648367 0x2b5415f87cf0bd2)) (q (w 0x6cc3ba852104ee 0xd543e4826506e2 0x18ac0c783590eb6 0xc5403780490ed6) (w 0x1d4c1ab84ff02da 0x1ddc0588367012e 0xe92037c375001e 0x19d469541c3812e))) (q (q (w 0x1824237424182d2 0x1562147c2c10f96 0x1ae43598a7d04b6 0x2ae43b287f901ae) (w 0xaee18a82f900d2 0x156414b84a50259 0x144435986bd0e12 0xdc43e780d901ae)) (q (w 0x2614132816d062a 0x6ce31481b2825b 0x1d6c09682770eea 0x26413282bb06b2) (w 0x262c3b5818f130a 0x1d4c1ab816d0092 0x1de41b380970162 0x1dc400787770386))))) (q (q (q (q (w 0x2d9405d406f80de 0xed45dd83ab0122 0x163c527844301e2 0x2c037800f012e) (w 0x30143b540918d52 0x1de205dc0b117b2 0x1dcc23580bb0122 0x3d43b8409190aa)) (q (w 0x2a8408440918122 0xabc13682848177 0x1daa084c2df05c6 0x51c3b8418f8366) (w 0x1dcc007877701ea 0x1b720a3c18f05fa 0x271c3b941b384ce 0x1bc52a80290387))) (q (q (w 0x3d43b8800f0eee 0x9cc01881c284cf 0x1c640d98267158a 0xd5c39687010de2) (w 0x1484149806f0ea6 0x1dd40b28643036a 0x3d43b880b1028e 0xbea0b2c00f0eee)) (q (w 0x11d4455831f01d6 0xa0c269860b0b8e 0x190c1498165089a 0x1dd4290806f0ea6) (w 0x2c40078777028e 0x1de20b2c0f50ee2 0x1abc182837b0b4a 0x25c226877301d6)))) (q (q (q (w 0x3c3bb80f50ee2 0x6d434841b381be 0x8c2d2877902d6 0xac4357837b064a) (w 0x25c3a986030c12 0x51c3ba81b301be 0x3d43b880eb0162 0x14720e1c00f0eee)) (q (w 0x5ac64e82cf0062 0xc942d280230ef2 0x1d4c1ab837b06fa 0x6cc06f806f012e) (w 0x70c17081d3079e 0x1ddc0a3877501d6 0x3d43b880b1001e 0x6d44ad86208047))) (q (q (w 0x27d432b84790816 0x1d4c1ab80eb0046 0x51c3ba81650366 0x1dc4058800f0eee) (w 0xb8a011c77301ea 0x73c5308c8d14e2 0x15e4129403181d6 0xc43ba85cd0c52)) (q (w 0x3d43b8802306ce 0xd22018c00f0eee 0xc4350821b098a 0x18bc037800f0eee) (w 0x8c07a87710122 0x1bf419e81088063 0x4bc04bc643066a 0x1dcc07580310ed6)))))) (q (q (q (q (q (w 0x3d43b880b10046 0x4ac3ad800f0eee 0x8e5018884801f 0x36408780290589) (w 0xc6047821e8053 0x2c614f829b047d 0xeca084c01302f1 0x3fa087c08f01be)) (q (w 0x1343dc412f854e 0xb0c01781a8828f 0x1bec18882ab1066 0x2a940a541658dda) (w 0x5e62408baa8297 0x5e45ab84b3016d 0x92463140b786f2 0x3dc00741b3924a))) (q (q (w 0xb1c31e40fb81f6 0xe440f085688387 0x94e53b887883a7 0xdc06082570389) (w 0x2ccc151805b00c2 0x872009c013088e 0x79202dc1e519ae 0x11ac08440c1853e)) (q (w 0x95e163808f0016 0xa04133cb1b0239 0x47a12bc257011e 0x20ac0e783351672) (w 0x21c431e862310f6 0x47e2c782570016 0x149c647818505ad 0x24414a8b1b0442)))) (q (q (q (w 0x22c042882b0f1e 0x21c4317811f00f6 0x2f2048c2570016 0x24441581cf12fe) (w 0x246005887104ae 0x2460488bd910f5 0x4ac43781b5064d 0x21cc41f882b066a)) (q (w 0x11ac13588790c86 0xa3a08fc09110ee 0x91a12bc3e3033e 0x1bf411384910b56) (w 0x54433342278c86 0xcd432186350dfa 0x190c31a8666848f 0x2a4631428589aa))) (q (q (w 0x8fc04d809d001e 0x50c09f8129024e 0x318a04dc7d713a6 0x4a400780a90982) (w 0x27a04ec307024a 0x57c09d834307ee 0x5c401280af013a 0x16ac1e186e90d7a)) (q (w 0xc1c04d84a11462 0x25c1a980e101de 0x5cc1428261150a 0x135411382470616) (w 0x1bf445f84c709a6 0x9c4437833511f6 0x19f4321811f1056 0x21e40828873107e))))) (q (q (q (q (w 0x24443b846b04d6 0x72409782dc8137 0x7d204ec137027a 0x65c056828d0392) (w 0x1f5c199809d05e2 0x20ac130809b10f6 0x27613087d7006a 0x22fc591825917b5)) (q (w 0xaa41d1804b069a 0x27418a882b0666 0x9ac43c8873107e 0x276048887708d6) (w 0x11d204fc3110b79 0xda054c477080a 0x4f41648197011e 0x11ac13588791056))) (q (q (w 0x2be06f809110ee 0x99a08fc209001d 0x37c01841298302 0x80408f4031815e) (w 0x4a2057c0790106 0x21e40f281970592 0x24443b846b04d6 0xcb40928132823f)) (q (w 0x2bc0078b1b12ce 0x47c03c80830112 0x3bc1434089838e 0x4f4164827d131e) (w 0xc40e380df0112 0x9ac43c81051056 0xc6235809110ee 0x2ebc4c780e10265)))) (q (q (q (w 0x21ec3eb8301024e 0x7f441581c70136 0x2c6c08d40898406 0x37c10e81730106) (w 0x20ac17882c9032e 0x9ac43c809b10f6 0x224235809110ee 0x1f5c05882a30536)) (q (w 0x2b9a044c031053e 0x113c32283b90152 0x21e404d883f1956 0x11ac048887704d6) (w 0x36c4398af50e9e 0xcfc57a82db0daa 0xc5408288730346 0x9ac43c82c9005e))) (q (q (w 0xd04048887708d6 0x20ac15482c3069a 0xa2c044813d062a 0x21dc13588790062) (w 0x1192018c46b0122 0x11b40d0853106d2 0xb8416f833d065e 0x18042258605089e)) (q (w 0x21e4439883f0c12 0x24443b846b04d6 0x21ec30a83608113 0x71c3a340af8136) (w 0x2bc561832d05c6 0x11dc23a837b098e 0xc404d887b0112 0x33b40d940899056))))))) (q (q (q (q (q (q (w 0xa545eb878e815f 0x68405781c703ea 0x5cc61381f8815f 0x47e5eb878f052a) (w 0xc5c236412581c2 0xa540b84127861e 0xb6c093834f069a 0x2bc35686e7024a)) (q (w 0x22407080ed01de 0x414439883f10e2 0x21e4018809b10f6 0x24443b846b04d6) (w 0x176c3b340899056 0x2c0408f85cb1636 0x7440e78a61161e 0x27404d883f0112))) (q (q (w 0xc6110882b0062 0x2262d681a30a5d 0x196c26884ef18c5 0x18ac11987d705a2) (w 0x74a048c87904d6 0x3a04dc0df0b9a 0x5e010801d002e 0x137c00b401d832a)) (q (w 0x860ca8b9709d2 0x1be03c808300dd 0x1d8203cc03110bd 0x5a041c1a90dde) (w 0x2dd4114409d97ba 0x3b62458238815f 0x24643c86990121 0x5a041c0830739)))) (q (q (q (w 0x8ec17340a7814e 0x20c41940ef813e 0x3bc06c86d30c8e 0x5943848297059e) (w 0x2640c1834f04ca 0x30d2041c31502da 0x2ec2077c0990a02 0x3bc1c7411f8b56)) (q (w 0xb2401782a905b2 0x2b406040ef84fa 0x23c09e8a5a815b 0x874030805a8183) (w 0x2c040e3803680b7 0x49603c87ac80c3 0x1be09080f700dd 0x3de03e8087031d))) (q (q (w 0xbf414d81df043d 0xa640a986ce8243 0x1c06dc02f01b6 0x1aca093c1a3000f) (w 0xd3a094c6f518a2 0x298a097c3531472 0x9a40ed413385b6 0x4de0cf896f03f6)) (q (w 0x32e15880cb05c1 0x15209dc2a90331 0x156199832f062a 0x27209fc28d0575) (w 0x33e203fc09300fe 0x4cc182872d099a 0xc3c1998af50dfe 0xa543bf8205059e))))) (q (q (q (q (w 0x4fa049c16f0522 0x2760b681830132 0x2e7a099c2990591 0x5b41548b23015e) (w 0x4ce099827c815f 0x2ba09fc4b1002d 0x5b42a58933061a 0x5400d800e815f)) (q (w 0x249408b4015803e 0x6e23d8015016e 0x1e164800704f9 0x6e229862b0035) (w 0x7e111824b0e85 0x6a02ac05507e9 0x5fc5ee401b89f2 0x50e17e8b52822f))) (q (q (w 0x54e06f808f1271 0xe341d583eb08c5 0x2ea0afc36d08a6 0x31205dc975039a) (w 0x29e0ba8bdd014e 0x10dc00b40c58546 0xa8c5ee80a702cb 0x166c37e883082e3)) (q (w 0x174344418f8b3e 0x12c67d405d8676 0x65666783350746 0x6660cc89490475) (w 0x1e5a0b8c17502e1 0x31658987d1018a 0x22d405b89251079 0x5a05bc01508a6)))) (q (q (q (w 0xeb20d1c4c10966 0x21c1b983cd070e 0x29dc44f417982f2 0x2dc4508a93022a) (w 0x45628783b4816f 0xd20d4c015047d 0x541e54035802a 0x72600a82d28367)) (q (w 0x1f520e9c01505d1 0x5466241db802a 0x7e600a895e83eb 0x32d20fdc0151535) (w 0x5415041fd802a 0xe600a80388407 0x85a0c5c0150315 0x5467b4217802a))) (q (q (w 0x88600a8532843f 0x5a00ac0150161 0x30440d940b180c6 0x88e25b80168367) (w 0x114c59781a3121d 0x223a05bc0b70c4e 0x89e41781498292 0x8a6267831d10ed)) (q (w 0x110c06e4233898e 0x5ae0b58c1a81bb 0x8e61688ca30315 0x130c119818b1141) (w 0x8ce2638869113e 0x2dc263822910d1 0x1edc0b683088453 0xeea11dc0b710d2)))))) (q (q (q (q (q (w 0x1c5411fc3c3094a 0xc5444988530222 0x21a426684c902da 0x2dc119812b1106) (w 0x91e3db823b01b2 0x19e03380cf047d 0x19c3cb8991014d 0x2c4c11d824700ca)) (q (w 0x133409582491106 0x224c429816d0992 0x8cc18a87b710d2 0x8ce11488a1016e) (w 0x2284119863310ed 0x1ae2114c4c70452 0x259441a423380d6 0x146211fc0b710d2))) (q (q (w 0x21dc22186a7044a 0x89644f84c30476 0xc5403586b90481 0x8a458b883480d7) (w 0x21da112c2251142 0x89411d824181ba 0x1edc11f88a0844b 0x5dc6508cae8477)) (q (w 0x8ec43b84430206 0x8ec26182388477 0x2e641b0888c8473 0x11e41b6837b06fa) (w 0x44211fc3fd107a 0x1414250823f00ce 0x8a415b889310a6 0x220c05b886902da)))) (q (q (q (w 0x8e444f83150256 0x1edc1128249018a 0x22dc1e140678476 0x224c429883d07fa) (w 0xf5c67c83c2847f 0x3140338715047e 0xadc06c889310a6 0x2dc434816d0452)) (q (w 0x8941248239113e 0x20d2033c23b0f6e 0x220c033819f12e6 0x8e444f83150256) (w 0x7ec033c23b0482 0xe2c47340c5913e 0x89606f815300a6 0x21a44508c050189))) (q (q (w 0x130c0fa40c5816e 0x316062883483eb 0xdcc0f580df0769 0x2c4c64a80851432) (w 0x3140b982490646 0x3254470408580ce 0x21443b806708e2 0x19a062c067011e)) (q (w 0x7ac04288770072 0x9c44424067818a 0xcc3d540858f72 0x286050886a8067) (w 0x46a062cc0b1055 0x13d4037c17300de 0x57428242298f72 0x67c335816282bb))))) (q (q (q (q (w 0x8e6140806e82c7 0x1f6043807d001d 0x21e154820f0dc1 0xff404384a5023d) (w 0x1eea11dc017010f 0xa0431e862300de 0x8fe11687a480df 0x19c050803b1051)) (q (w 0x18441de403b816e 0xec42f86a90c6e 0x28418a82c70c86 0x1ce201dc0b700ce) (w 0x2dc01d886d1216 0x4ac430403b80ce 0xec06a80b70483 0x2dc03380a1062a))) (q (q (w 0x1aa40bb8cb28077 0x91e605803a8143 0x9fc03381891145 0x68a0c4c24700ce) (w 0x18441998463010e 0x26044898b93110e 0x21ec0b6812b1a5a 0x19c01d80051136)) (q (w 0x91c0c4806704fe 0x7740e28036810f 0x1f4007822f0536 0x4ac0c389d703b6) (w 0x1aa0c4cd2d0c1a 0x28d4696406b9a46 0x5b401d855f0942 0x9fc41c41c580ce)))) (q (q (q (w 0x19c043882b038a 0x18c5fc801c810f 0x183430884bb02ee 0x21c03382c70c6e) (w 0x18e6058836803b 0x14a035c06b1a39 0x33c23183c307fa 0x10c009878700d6)) (q (w 0x307403e800f1272 0x1284252812b1756 0x20ac267855f056e 0x1416380191062) (w 0x7435186a900c6 0x312009c0670076 0x74354801302da 0x221a009c0670076))) (q (q (w 0xccc49283990476 0x2e4c489834f0256 0x21ec44d831502da 0x1400989a71072) (w 0x19c00e86a90d3a 0x6e411340138076 0x20b200cc0670016 0x2594418812b02c6)) (q (w 0x6401d800502da 0x760098105046e 0x645278bff1055 0x4140098237003a) (w 0x3184620401980ce 0x4c03382370032 0x4ac443401d820a 0x322c1f3883880d7)))))))) (q (q (q (q (q (q (w 0x19c11b80190076 0x4e00e81050026 0x1eea00cc1510ff1 0x19c16384cf00de) (w 0x7605b80130066 0x62201dc12b0f5d 0x8a403382c70d46 0x1eea037c0670026)) (q (w 0x43a043c013162e 0x23c0f2805b0be2 0xa0414e8b170002 0x19c163800b010e) (w 0x1e9200ec01d00de 0x4c033801d0472 0x7603382c71696 0x163c35182370c7d))) (q (q (w 0x16e03380130f72 0x81c3068a13150d 0x2c0fd888e80df 0x258c035408780ce) (w 0x7405b80130066 0xcc03781b68067 0x16c03380870d46 0x2f5c3cc4033803a)) (q (w 0x323c5e5829501c2 0x21c01988a3010a 0xce009801d00b6 0x20dc00e81fb00b5) (w 0x52444840338066 0x1aa02dc0670016 0xc5402d8bff150e 0x35411f405b8cba)))) (q (q (q (w 0x4c019805b062a 0x760338bd9003a 0x2dc00980a10249 0xb0a009c01d00ce) (w 0xddc007401d8c62 0x16e0b0888e8067 0x19e5e580e30329 0xf62a7803d0aa1)) (q (w 0x96c1f184a70ec5 0xfb4447406b8e86 0x224400d886280df 0x28634c81f8810f) (w 0x2de414801b1071 0x316451801b10d5 0x14a2037c06f10e1 0x16b41a840e394ca))) (q (q (w 0x29240a2410f8632 0x315c43941458ed2 0x12441541498b36 0x302c0b0c1e9000a) (w 0x217c00d887a82c7 0x65615485ee8313 0x2e425180e3003d 0x7e15588330e86)) (q (w 0x2eb40258cfb0039 0x36415480b5066a 0x24443d40b581ae 0x6c44d40918026) (w 0x6c42d40e390ca 0x13443c41b79076 0x7161b788368373 0x55e18c81570559))))) (q (q (q (q (w 0x636062818d0121 0x2ae18980ab13bd 0x2f2c13e828912e5 0x25d20edc315066a) (w 0x128c55986e10a02 0x2220eec64312c2 0x12fc09f40898a42 0x4340228112827f)) (q (w 0xcd4063897e808b 0x221c00d8860818f 0x236046817083f3 0x81e55b8b7d0325) (w 0x1412113c10b105d 0x8a655b84c71526 0x5b408582271052 0x1e3c3538b968217))) (q (q (w 0x65c10c82a30f32 0x59c0b481071212 0x17454284c706a6 0x740e3830d018e) (w 0xcd44bf8bcb049a 0x76009862f0552 0x20a4103855310f1 0x42c03782fd003a)) (q (w 0x21c0b68228803b 0xc2c1ca88dc80bb 0x21b422d832d0f92 0x8202ec08700ba) (w 0x23fc0c6886d035e 0x21c062805d0122 0x1f8c341401d803a 0x166c444886501c6)))) (q (q (q (w 0x5a00ec01d0b3e 0x2df40bc89d70366 0x57c00b402192f2 0x17655b84f709e2) (w 0x6e2048cc0b0389 0x5b426387990462 0x13c088847902d2 0x263c1998bd50f6a)) (q (w 0x3ac5fd80d901ae 0x13e00983fb05ea 0x42e5db85d905a9 0x7120afc0dd0371) (w 0x11ac026804f809e 0x223a00ec013003a 0xbf402e416994ee 0x2f3a0b4c16902f3))) (q (q (w 0xc4c1078973032e 0x16c0df82fd003a 0x7600982a902d2 0x16c00e81bf1051) (w 0x21aa00ec01302d2 0x4c0b4801d009e 0xaa41958066803b 0x120c21f404f800a)) (q (w 0xca033c453183e 0x1164597810109e2 0x18b42298c1f156e 0x72019ca77111e) (w 0x16c0df8865009e 0x6fc41480130066 0x13e009803300b6 0x13c0df80a110d9)))))) (q (q (q (q (q (w 0x13e009803300b6 0xcc027809110d5 0x15d444240918026 0x5a64b98a87032e) (w 0xcbc06b831308d9 0x2fec5cf8169131e 0x2ae444b885701d6 0xd141db416982da)) (q (w 0x1ae437b812f026e 0x4ac442819f0cd6 0x5b40348ab902d2 0x225c42b805b003a) (w 0x4c019804f10d6 0x21ac04888a302be 0x760098033009e 0x14189830d0329))) (q (q (w 0x652019c2a91646 0xd3c4b98243065e 0x5b4057803306aa 0xce1548b23000a) (w 0x712027c09510c9 0x29dc009804f0066 0x4ac1374091803a 0x4040c380f4815f)) (q (w 0x64c1108a8f08fa 0xcdc1e940f596fa 0xe0a080c5c70396 0x1ca401e8c130b8a) (w 0xf637d86f30e06 0x1d5a07ac09101e9 0x10141bf84d70e4e 0x1a242ff86490a9e)))) (q (q (q (w 0x4be2e383370d0a 0x5f201ec5a30079 0x4209bc0131816 0x29401e401185d6) (w 0x9ec619403d8a42 0x2494379872500a6 0x218401e85111486 0x1f400780430022)) (q (w 0x13c25c89d708e2 0x46009826b026e 0x44c02280e50465 0x134008403d821a) (w 0x13409740118026 0x24407a80130022 0x154c41d4011803a 0x10e00983fb107e))) (q (q (w 0x2bc5ff85531055 0x346c0a540458026 0x19ac56b83e10f96 0x1140cf87dd1256) (w 0x10c00881010086 0xd2a008c01d0122 0x40c0c840438036 0x21b434d84430a26)) (q (w 0x10c135804d054a 0x4604880110026 0x7444b8033106d 0x18c43540438022) (w 0x4402188790aa6 0x1d3401e87028087 0x4ac04688850f32 0x9240b680a516ea))))) (q (q (q (q (w 0x228c44b8857018a 0x75c2e58022807b 0x2b5428886f30ece 0x221429082770e9a) (w 0x5b4019803d0256 0x44021889710ae 0x37443c4023803a 0x10c4518023007b)) (q (w 0x322c41b40238022 0x10c062801d0046 0x1402440118022 0x44200ec01103d2) (w 0x1944c2854b0426 0x65c145824303ca 0x18bc164824d0306 0x5b400883150026))) (q (q (w 0x38c04382fd016e 0x1b2011c01d000a 0x142a5832f01ae 0x7a44c2831505ea) (w 0x1e4a021c16d0132 0x4b404680e902d6 0x211c44882490106 0x26418a818303d2)) (q (w 0x5a022c04302da 0x2494031c10b0492 0x10c02282fd1072 0x740118985065a) (w 0xbac2a2401d8022 0x10e27f81608047 0x7e42908ad5003d 0x12940cb85a90046)))) (q (w 0x2e4419874301ae 0x10c36981b7013e 0x60c04c803304ca 0xc540b6898503d2) (w 0x12200fc01d0022 0x8e27f8bb90292 0x141a021c4a50b41 0x22c4cd0952)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047003262),(1,103365100068916),(2,67),(3,309517050118948374554175930392),(4,572010485164728345),(5,2040039),(6,77077581330136376671658009),(7,9798992004),(8,83571205644313),(9,983093),(10,12483698728),(11,14631420108),(12,21104029996749233759523193965762478086),(13,2089175),(14,5608269618899566526489),(15,5608247094854115721241),(16,16980303912),(17,4686035998007800274969),(19,17593863946245),(20,238718269719232517),(21,178125984538633),(22,27771541841931476980144017406425353823809196572677),(24,123155570753623),(25,3911173667718049472537),(26,12685000756),(27,8560081975006121230376),(28,15101001881),(29,10201366552),(30,140204644991072),(31,563009333827641385),(33,123315045764145496264917058),(34,463924093772226592),(35,47832446869511),(37,34088551882759),(38,16979533911),(39,117656066662507),(40,391835709247488007),(41,14161658060),(42,4612163430228016046105),(43,83017289097269),(44,12027736546106338050089),(45,1035945570361876582),(46,15571149015),(48,574457377015624084795383152659),(49,1148545463832117438),(51,139653480636542),(52,391835709717291015),(53,172884213530612483844347676568154527703061),(54,144294180267719673645361034118545182703620),(55,126452159529056),(56,572024229798363183),(60,123159664861280),(62,9799016488),(63,631415312986687511497087688756),(66,138546787418136),(67,126452293746774),(68,563006585048571949),(70,14630920232),(71,10268778536),(73,309517049934625056152720056337),(74,68177841971287),(75,4686036000757518884886),(76,68723033874464),(77,140203235794984),(78,2535563673064448460005832286085145),(79,68723436593172),(80,17114833127),(81,127008022667399),(83,981899079788404872),(84,47834259382294),(85,69822679785517),(86,8560118007649551155240),(88,1126023615995297996),(89,1012666085185398941849200246788),(90,314468810313032924497208090645),(91,8456421430),(92,68725651234869),(93,172884214057987323003069829895270974160928),(94,136901614051380),(95,10067533876),(96,123705326207016),(97,118479379365664877389135918),(98,138546921832534),(99,2576128493781839114672293441536040),(101,30239120072723),(102,373811964620619780),(103,15089733919008555704326),(104,101167016476724),(105,119860458283062),(106,563005482785480745),(109,262459913014073369969159217170),(110,2089185),(111,1908776),(113,8456593494),(118,53882311630898),(119,2535563673971511854171121753849880),(120,136901613223976),(123,1040411787466358824),(124,8523364120095464931460),(125,10268893316),(127,103366039732276),(129,1843405),(132,1044961571749560453),(135,572025878931218477),(138,9482671412710150275208),(139,923334690903040136),(143,563005484933161013),(144,1040432680737505320),(145,85233956170207278378991634),(146,123159664394264),(147,2150187988282497608344755736084501),(148,982955222011022847953982242820),(149,229),(152,68723033915428),(153,562984041973194776),(154,549493036447866899),(157,562980193548214313),(158,101715093651496),(159,16980353230),(160,1837536825943253055),(161,9408902454111483854888),(162,8032148676692188641883245681147970),(163,684615321202122776),(164,1008876143908839511),(166,1135037413527888044),(167,623993719446414914264226988207),(168,69827377463343),(169,13758570536),(171,68723033874452),(173,138546787024920),(174,307041169856085833995996643360),(176,8264713370897656225817),(177,8264713370899870818329),(178,119860794851473),(184,119856499327016),(188,15503908904),(192,90718635196456),(193,53330340872217),(194,12013690932),(195,2072709),(196,123153758814294),(197,140204712902876),(199,1040491),(204,2535571094356827459098052686889001),(205,463926289976598566),(209,1810638),(210,123155504037921),(211,10773132750418941878276),(212,12483674284),(213,12550823988),(214,2072825),(216,12550701108),(217,118211392716932),(218,563017030543646797),(220,1008874494372872279),(221,4686036000755170074677),(222,122106193817080500637327413),(223,1139537709519003701),(224,1026915284114505769),(225,136905707946024),(226,117656066662454),(228,101167016558644),(230,38388006936217795735076881),(232,463926292795170823),(233,140199611998260),(234,463918594066161671),(235,10846928735012546469894),(236,274853519207667371243443904518),(237,572025875844210712),(238,21104029996760417688593852319094128684),(239,127005338427432),(240,127004801294376),(241,95668719894569),(243,1148548762098712766),(244,8389484597),(245,136351857418281),(247,572017632728244265),(248,17614238573116594006839822205619388460),(249,69825297080375),(250,16979968145),(252,125352782102614),(253,2072729),(254,14765260953),(255,101716034101288),(256,91820295004200),(257,12483698833),(258,53330475032593),(260,101166076813364),(261,14905541226987667136544),(262,140202833854684),(263,55528894382125),(264,22542538645512),(266,4575346525265165926444),(267,9408776314285026508852),(269,136351858229289),(270,8560118003803140194344),(271,140754602811564),(273,123709890969806),(274,950373880853225512),(277,123617277219021112790482961),(278,10268475446),(282,110621361574201334557949990),(286,572025877991931983),(288,14362116182),(292,2089179),(294,136351858229301),(295,32038969469258818404950038),(296,16980090932),(297,123159731732576),(299,32946955245684132468400169),(302,101167016550452),(303,138554371768461),(311,1139536064412590180),(312,1876121),(313,1459222910895161353),(315,463926289104052231),(316,2576175538225075449395465035399212),(318,68723168157716),(321,69826371084375),(323,166646381895917574),(328,68722496970784),(329,572025878931587117),(333,11879702568),(345,572010484829118496),(346,124806919127092),(348,14429610036),(350,2576175536713659888931101622157374),(355,16712015912),(356,68723168157732),(357,68726255165481),(358,140204712501300),(359,563003284902903825),(360,17114833101),(370,8707908152267560583343),(374,1121523861571182644),(375,135802304004148),(377,1044943978355695656),(379,33539064520742),(381,262462330902642123870004674578),(382,15638257704),(383,8412152194057900466201),(385,16980049972),(386,53332421566486),(397,981902380337037398),(399,51682885181459),(400,454917441454284817),(401,1116980678786990133),(404,116010826104884),(412,69826370822199),(414,68727664844845),(415,32040260853936719080628262),(419,17614360247760827874246398087079804932),(424,69827377856572),(429,262474421489161483201370275844),(449,1468220762757849094),(450,16912310325),(455,28412966742138079974432772),(457,135802035404852),(459,70126220505421030774784055),(460,219),(468,314474552378742799696000467005),(471,14631444613),(481,15053020595190753755202),(484,101165338599559),(487,56630687752199),(492,7181492262),(493,53332622811168),(506,562984041973194793),(522,391843407506776071),(528,441397847553171511),(537,391851654649405462),(542,463924641380319239),(552,1751949738842415122),(563,69822142816288),(577,1720453),(583,1801492083522560018),(585,572025875844210733),(587,314474552821491685659997913148),(589,127008492937366),(595,67294743390343628106073905321132367893),(625,572010482681323537),(641,563017030140936269),(681,1843415),(683,423386197419933721),(684,1783494178089844768),(688,95118494408840),(695,4095641094161963606038),(696,123709756670105),(715,84122774085648),(735,98530332310453589293457414),(736,1135037413527748780),(753,140202833838287),(757,140203236532443),(758,30239724142614),(762,391847256132943897),(794,68727664525357),(800,454888304127713285),(819,4095636594410358423596),(826,68722496839697),(838,127008694263961),(857,1787965337157812228),(859,1751958533056086060),(860,1823994134176776196),(862,1842008532686258180),(866,3252489),(869,3350793),(870,3350799),(873,38085074311363111413989420),(880,262470492037476332793191841836),(881,3350807),(882,3318043),(892,3350823),(893,1769972931565568044),(895,1783483730447679532),(897,1819512527466643500),(898,1842030525603495980),(902,14794766178158820032578),(903,87971199107205),(905,26391030702085),(906,15089828501747556081668),(907,7181320242),(909,9408974512256620175567),(912,3318085),(915,3252551),(916,3318087),(918,14942340130748496445506),(919,7895895594564756512854),(921,1837518131762454546),(925,932341890627543180),(928,3318097),(931,140203236311206),(933,69826370789398),(934,56631627210784),(936,4612140932571314167849),(952,963850593599782998),(959,53330340814865),(986,391843405828792327),(1015,12396648918379894784076),(1038,16980385945),(1075,9408974493560760926310),(1106,139105000063164),(1109,69827377741886),(1122,2056412),(1124,34088551882774),(1129,84122774044758),(1139,1044949476048052359),(1161,68723436609568),(1163,7896039713597162946600),(1165,2072786),(1170,205),(1174,69825498669118),(1181,77380550686333686760734924),(1184,69827377725500),(1187,69822679760934),(1200,572024229798355023),(1202,572010484828921881),(1206,68727664902197),(1209,32989040255012),(1214,47833453633555),(1218,563003283896442905),(1223,30240126844950),(1226,436871705521209361),(1230,16912310364),(1232,2435204417556077133828),(1243,247720521641435143),(1247,4686022489958167199788),(1259,2072723),(1281,60480052568102),(1284,1819524075560099884),(1290,69827377872990),(1292,101165808427141),(1298,53330475089945),(1311,127008694124680),(1321,2213857015963320467462),(1328,495452590638030889),(1335,34088551653395),(1338,37480611392548597437677612),(1339,2072791),(1340,572013782222954537),(1346,69822679752751),(1347,454896551404675113),(1349,936845490254913669),(1368,32039854998555396720312336),(1370,139654956523646),(1374,2435204416456364179460),(1378,56631627382820),(1379,8389361723),(1385,56631425687559),(1386,463924644199129120),(1398,8523595835),(1399,9297987763452249145468),(1402,1819512527802261548),(1404,572024229395554336),(1408,47832447107091),(1412,14765711556),(1413,572024229395554366),(1414,1071978770998018190),(1417,136354073288824),(1425,56628540227631),(1426,1044962121103302792),(1429,1761413),(1481,563003285842878496),(1482,68725651120160),(1487,53327991848980),(1490,17614360195764021198591594200123359236),(1493,1802373),(1497,135255434215631),(1515,10268885137),(1516,2089209),(1520,123153825849411),(1533,391847256133115929),(1538,572025878663061559),(1550,1802387),(1574,436871705521192977),(1579,572025879535558743),(1590,69825095983126),(1604,463901001746030614),(1620,1031414484353220741),(1621,51682885427219),(1625,17181712544),(1627,84122774044726),(1642,463924642386616327),(1648,108309143937125),(1651,140202699489334),(1654,15503843494),(1657,1076487319165960318),(1666,3579060193706555678737),(1670,3800421130838347161625),(1671,22541666271249),(1673,123709823770784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1c543028cd50221 0x10c1ad80cf0166 0x35c06c84a50946 0x1160f4816d008a) (w 0x1141ae835f0c15 0xaac04f80b90c8e 0x26401982650da6 0x5b44c281e90306)) (q (w 0x7400f8023062a 0x5e442f401d8022 0x14c058401f90e2 0x12ec0818d13118a) (w 0x37441c403382ee 0x1260198162808b 0x35c036808d0349 0xcbc1248029041e))) (q (q (w 0xaa45fd80eb04fa 0x21ec095886f1056 0xc540248033107e 0xa6008801d03d2) (w 0x62400f80b51055 0x740198873107e 0x12ac111401f8052 0xcc13e882a8053)) (q (w 0x7600f8011003a 0x4ac106871b0051 0x374436401f81be 0x902014c1890aa6) (w 0x4400e85530596 0x63c02a81608093 0x1260088049003a 0x1440ab83150031)))) (q (q (q (w 0x31b411e84968033 0x82c0cc81070c12 0x54403583e3094e 0x190c18a894112da) (w 0x660a4801880a3 0x52400c802300a1 0x44024803317c2 0x3540fc4019803a)) (q (w 0x7400883150256 0x37444340238032 0x1d42024c2cb0256 0x12201fc03f04ae) (w 0x66008801d0032 0x27201fc315007d 0x4ac18a886f1086 0x8c00e8011007e))) (q (q (w 0x4600881e90032 0x224252807103b9 0x1743d885211282 0x37c3d980050076) (w 0x1eb400d87bb0c86 0x1eac18a80110aa6 0x843dc40198022 0x6600887ab0032)) (q (w 0x443d9820f000d 0x1ee401d87a50552 0x4400c8547037e 0x71c03e821c800f) (w 0x294c19f81970192 0x18bc12683150592 0x51c01d80df0f66 0x4c00c87a5079e))))) (q (q (q (q (w 0x1e00880070f62 0x4400382cb0f5d 0x6453b87b88033 0x6609580110f56) (w 0x64008803f028d 0x4401d8013000e 0x1e440e886a800f 0xe2421683b28023)) (q (w 0x17ac0a980168033 0x6441481bb10da 0xbf40038005011e 0x1c03c801110c6) (w 0x4434680068023 0x20bc0ed806e8033 0x640438007020a 0x140dd82528033))) (q (q (w 0x4400c882b0312 0xe242b880168023 0x23c2218a3f02a6 0x440038031000e) (w 0x2eac1b981148033 0x78402f856a803b 0x5ec07d83228043 0x42400380130c5e)) (q (w 0xc4235801901be 0x46003808f0022 0x28c179837301f1 0x6617e808f071a) (w 0x1e1a011c0071052 0xcb4046834f02de 0x54c17e80630492 0x11ac41c81c5062a)))) (q (q (q (w 0x4c01185470022 0x32dc191403b800e 0x12845d5804982e6 0xec0e283151282) (w 0x1c317802308d6 0x41407740238026 0xb2413e8127000e 0xee0088007020a)) (q (w 0x41416082870585 0x7d43c64051800e 0x5bc263849b10d6 0x98c13683530d12) (w 0x14418680c704c2 0x2ac4a3804b031e 0x151c00888c901c2 0x6ec01183350552))) (q (q (w 0x12e0118547000a 0x5540ac83891619 0x5cc12483230636 0x1c009862f00c6) (w 0x6443681530b9a 0xc8a00cc2fd000e 0x18c0b9832d00ae 0xe1401d88a3124a)) (q (w 0x151c3178019009a 0xbf400380230026 0xcd41cb804b0033 0x4401182fd0032) (w 0x4141c740118a8e 0xb0c160802f000e 0x10c08f40198552 0x133426487050e5a)))))) (q (q (q (q (q (w 0x4cc00c832f15ea 0x2c8c077820f062a 0xaa40038105000a 0x223c444803a8047) (w 0xe14011403b8022 0x8e009804d0076 0x1c011803300f1 0x32ac0a081348047)) (q (w 0x9419783470e0a 0x1407080fb1192 0x961548b23000e 0x94025c1730645) (w 0x83c29080070c5e 0x13c04280130552 0x41401d8023004b 0x8e009804d000e))) (q (q (w 0xd540b388d30645 0x4240e380370516 0x65c01780df174a 0x18bc18a827d12e6) (w 0x10f4432808f000a 0x7e4154820f0a42 0x8c043800704e2 0x21aa017c0130022)) (q (w 0x1c017803783f6 0x12400340238046 0x37c08480130c5e 0x1c04780230022) (w 0xea437281228047 0x7cc0de896104f2 0xec2498cab0032 0x190c3438c57000a)))) (q (q (q (w 0x9e44a0402f899e 0x8b418a8aed021e 0x315c281802f105e 0x1c00284cf070a) (w 0x4c321804d0022 0x3ec06f801c805f 0x18bc0bd83231966 0x1e40098007011e)) (q (w 0x760038023005e 0x71400381050049 0x7402d8013009a 0xaf2008c0130022) (w 0x22ac1f184890a02 0x141a783511282 0x20a419a831510ca 0x89200ec0110046))) (q (q (w 0xe64007831b085e 0x61c49289d71236 0x4400e886b000e 0x18bc07e804a8023) (w 0x4400ec0070026 0x1c00e80368023 0x5cc50c8aee8047 0x4c0038023009a)) (q (w 0x4c008862f03d6 0x1cbc65487708047 0x65c1e480db0192 0x2a1c4b9878d10c2) (w 0x41418a827d0efe 0x4ec0f4801d000e 0x16423b40258022 0x32244c780cd03da))))) (q (q (q (q (w 0xa1c0ce8729099a 0x9f40988af50032 0x1c08283f5062a 0x4415484150276) (w 0x440f481eb004a 0x66009862f0046 0x44003803f0459 0x8c00c801d1052)) (q (w 0x6401c80788033 0x74317800703d6 0x2292003c0130022 0x228a008c00704a2) (w 0x187c07f4013807a 0x6600382511236 0x4626188c50021 0x2fa00ec0070181))) (q (q (w 0x45c0b24023800e 0x8c0078075042e 0x5cc0e9807f01f6 0x1e4c012c0070492) (w 0x1444488910126 0x2c2c05d8a24805f 0x1419a816d0c6a 0x1c10440378c86)) (q (w 0x25f405485be8073 0x1c9c359844f1602 0x21c201dc0eb000a 0x6cc0d1403d8066) (w 0x1c22984630572 0x12633a86e0807f 0xe0c07986e30e55 0x17142a482b115a6)))) (q (q (q (w 0x7bc53c894705c6 0x51a025c335039e 0x5d410b404f980a 0x2040074051800e) (w 0x1c068405380ee 0x15e00380fe80ab 0x69a02cc0070309 0x1c0d5405d800e)) (q (w 0x18e003891680bf 0x97201ac0070069 0x1c15a406b800e 0x1be00382cc80db) (w 0x29d2038c00705f5 0x1c55e4075800e 0x1e600389a080ef 0x72203fc00705fd))) (q (q (w 0x1c0e94081800e 0x21600382ec8107 0xca2044c00705dd 0x1c0ad4091800e) (w 0xe00380028133 0x2f204ec0070605 0x1c0d8409f800e 0x29600383928147)) (q (w 0x4f2055c00701e1 0x1c0c040af800e 0x1e00380ac8163 0x2b650c80fb0235) (w 0x62202fc05f0351 0xfa018c7ad0062 0xdcc07d403f9656 0x15e42238bd7076a))))))) (q (q (q (q (q (q (w 0x218c271878d0116 0x12e3d580630096 0x12c031c1730159 0x12e01f88290f56) (w 0x1b3435e802d0e19 0x1144399848f0e0e 0xb6095816d00fe 0xb4210852103b1)) (q (w 0xbdc19c81f315f2 0x39c12280750c96 0xd3c5378a85125a 0xcd401b8a25049e) (w 0xfc414886110ca 0x12c002807f02da 0xfc42f402d8256 0x13c3db402d805a))) (q (q (w 0x1edc0168063015e 0xde0168099009a 0x259401b8c050059 0x17c0404037805a) (w 0x1e17e8121000e 0x13404c404b811e 0x13e01b802d106a 0x1fba02fc12b1059)) (q (w 0x140c50482790e82 0xcc42cd85c50526 0x133c29088ab142a 0x1402f80758c86) (w 0x2bc025882e80bf 0xb4027805f0f4a 0x11ac0e2404b806e 0xde0168037106a)))) (q (q (q (w 0x141c0e684a31561 0x2f840a48af90012 0xb4267816d0a06 0xde01b804b0c86) (w 0xdc055809d0131 0x20da025c02d12ca 0xdc02580ab013a 0x53421782e48097)) (q (w 0x118c035829b0346 0x1844309812b0102 0x197416380ab0386 0x70201bc04b006e) (w 0x61c00880190b76 0xdc04c80118256 0x15340cd80708033 0x24b414180ed08e6))) (q (q (w 0x12e29084cf089a 0x1aca027c16d02b9 0x12c0a286670c82 0xf6c02786490506) (w 0xc7c57682b30012 0x225c42b846700d2 0x4ac0b684cf110a 0x644b2802d0022)) (q (w 0x26fa004c037005a 0xcf41cc892501a6 0x190c267882d00ea 0xb40958c05000a) (w 0x660b981fc8023 0x702004c0110011 0x22431e401180d6 0x120c0e04037813e))))) (q (q (q (q (w 0x21401b861104aa 0x163c095809f0c7a 0x12e0a387b6806f 0x2212027c1c51069) (w 0x17e095888304de 0x21da00cc4a10031 0x21e401681b9035a 0x15bc04b406b8012)) (q (w 0x3ac19a874b0866 0x24235812510de 0x1ac415812b005a 0x9c01d40098012) (w 0x22016c0eb136e 0xac56240098066 0x1c8c35c81a103ee 0x152015c7050e06))) (q (q (w 0x172008c12b0022 0x18a01dc6b70dd6 0x4ac3d78055815e 0x2a4167804880bb) (w 0x9240b8844f0f22 0x9c03287b500ee 0x2e7c2f681111226 0x3ac443816d1726)) (q (w 0x2409581f910fe 0x21bc276801e8093 0x7e402688870092 0x17c02e80090256) (w 0x220c41688870036 0x7e004812b000a 0x1263d5801b0f75 0x280a02ec009015e)))) (q (q (q (w 0x12202fc009046a 0x24424140498012 0x23c08e88d30162 0x1ae02e809c80c7) (w 0x1ac02580af0139 0x13cc0c5404b8132 0x1bc10f813f002e 0x21b4035c2d10d32)) (q (w 0x24062800914ee 0x182c190821480df 0x234158844f0f32 0x228c124815d00ee) (w 0x9c5cf800902da 0x2b5412780eb02da 0x14840b683050e9a 0x3ac0ea8095009a))) (q (q (w 0x13c004804d0026 0x7c002806f08d6 0x2406140138096 0x2403588a08097) (w 0x18a009c013113e 0x126024804f80ba 0x23437d86750f19 0x21b412480e30096)) (q (w 0x2b543a68009007e 0x5b4489852102da 0x7c02480b70026 0xa600480290012) (w 0x2b5401fc6fb0095 0x1262908ac70e9a 0x12843318ce11611 0x1762e085f88097)))))) (q (q (q (q (q (w 0x18e00480550f75 0x128c021822b0dc1 0x14145ca81f080df 0x1d3456a82cf00de) (w 0x694037c5211226 0x154124808d0efa 0x18c02a87b309fe 0x5c2f187ba80c7)) (q (w 0x12ec081801d0732 0x4c00280630062 0x760048029003e 0x1e92031c16f00dd) (w 0x156200ec01d00aa 0x1cc36586c50086 0xac4227871700c6 0x1d34088802700ee))) (q (q (w 0x14840b68ad5173e 0x9ca021c1d501d6 0x9c57a803b0e42 0x244c2fa874d0222) (w 0x2343c781a50cea 0xcc43d88730492 0x1402180eb020a 0x75c02f403b8012)) (q (w 0xf0c39686f90eda 0x2343c382cf1726 0x2b540b68831000a 0x5b43a682770a42) (w 0x2401d88390492 0x20ac00480448087 0x4c00e803b0086 0x2242009c029003e)))) (q (q (q (w 0x24436801300ce 0x474010800e803b 0x2bc04782fd0906 0xe4052809100da) (w 0x2bc00988910002 0x1da00fc0090f76 0x194023801500c2 0x5b45cf8111004e)) (q (w 0x401980a310f6 0x1bfa010c00901d6 0xbf401040298cea 0x20e4448801d003e) (w 0x7600480050026 0x7400d804f0f55 0x33b40d18462803f 0x77c01a80568043))) (q (q (w 0x16422b802103fe 0x5412f8142806b 0xdcc1d780a30082 0xd403e800f0162) (w 0x92400ac12b0136 0x4c05787b1009a 0x4c02a87b0806b 0xe410080208077)) (q (w 0x2400380f708ae 0x7c01a803b000f 0x54003401f803a 0x21c003c2490142) (w 0x5600e80090026 0x11c09480290f25 0x244c2f68027011a 0xf4124816d0222))))) (q (q (q (q (w 0x3ac00d805b1112 0x71c1bd87468043 0x34263855708f2 0x1401082fd01d6) (w 0x34003882e801b 0x7c00e80150026 0x4c003888c801b 0x1e004800d1142)) (q (w 0x3631180ab0385 0x1c05580a50385 0x1c00680090002 0x360048ab4800f) (w 0x5bc436804b0091 0x66c44d80930efe 0x1c0048887039e 0x158402e40138256))) (q (q (w 0x1e6c0bf808b0406 0x249453085c30026 0x1c004812b110e 0x15e4679893a8027) (w 0x5c21780131122 0x1aac49280a30732 0xdc41c800d0132 0x143dd887b0002)) (q (w 0x3600380090256 0x4e006806b0131 0x2e5457a84c90e59 0x8140b782cf0a0a) (w 0x5c3c884a107fa 0xe64012817303fa 0x21fc3d781f9124a 0x240958007000a)))) (q (q (q (w 0xccc197803e802b 0x3845eb878c803b 0x66c00e82e3040a 0x1c4328521039e) (w 0x78c13a814e803b 0x15e4676838911ce 0x10bc2e9801d010e 0xe64492801707fa)) (q (w 0x1c095801b0cba 0x8c007401d8012 0x5cc387811900f6 0x180c0da802a801f) (w 0xb8c1708333065e 0x66c1ec800f01c2 0x1c0e881cf1602 0x7e00a801d000a))) (q (q (w 0x197404980191339 0x15e45924019800e 0x10bc007802f0b2e 0x1c4928399002e) (w 0x7400f80190012 0x42007c015000a 0x144545805300b2 0x46041844702ea)) (q (w 0x1ecc3d580930efa 0x6c002800f0436 0xc40068013000e 0x18a45d9400f8012) (w 0x339c3a681e7105e 0xa44187832d0da6 0x20c40b7877f040a 0x1c00485d3105a)))))))) (q (q (q (q (w 0x943c340158256 0xe644928017002a 0x4c018800f0f4a 0x345ec8009001a) (w 0x4e4001400d8066 0x5c029873b183a 0x111c1cc8925014e 0xe051820302ea)) (q (w 0x17b401682910dfd 0x1fc075816d1226 0x228c007c12b000e 0x2403f889b009a) (w 0x1e6a009c12b000e 0xecc00180650422 0x343400b837b085e 0x22441cc8925039e))) (q (q (w 0x4c450800b0b1e 0x1c006807f0002 0x2441c812b0012 0x4019887a8003) (w 0x3c43340018012 0x1c5c1bd81c7039e 0xac4227897d0196 0x2e7c034802700ee)) (q (w 0x1c03f80eb02da 0x1fc02680050256 0x1e2001c12b000e 0x31344ca82950e26) (w 0x443c34009800e 0x86c0b680690012 0x18bc00281050006 0x34095800700fe)))) (q (q (w 0x343c00340038002 0x14008878e800b 0x3ac31781050436 0x1c415801b10be) (w 0xe00680010006 0x16003812b00fd 0x4443cb806500a1 0x2c4c00380eb1a0a)) (q (w 0x145ec816d0492 0x2f6441a800d0002 0x21da002c0030002 0x4001800517b2) (w 0x66 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h64 h74 h78 h79 h91 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4027,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨⟨(R u100 Z180 100),Z4143,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R Z2220 u108 108),Z3231⟩,⟨(R u79 Z551 79),(R u85 Z1478 85),Z2439,Z3522⟩,⟨(R u78 Z816 78),Z1785,(R u100 Z2683 100),Z3899⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4166,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u120 Z1224 120),Z2329,(R u120 Z3298 120)⟩,⟨(R (R Z617 u74 74) u108 108),(R u78 Z1536 78),(R u57 Z2490 57),Z3639⟩,⟨Z899,(R u100 Z1848 100),(R u101 (R u85 Z2736 85) 101),Z3922⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4086,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1076,(R u120 Z2053 120),Z3105⟩,⟨Z402,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 (R u78 Z2373 78) 106),Z3351⟩,⟨(R u78 (R Z722 u74 74) 78),(R u79 Z1599 79),(R Z2591 u122 122),Z3694⟩,⟨Z932,(R u37 Z1882 37),Z2804,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4125,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3168⟩,⟨Z512,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3428⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1692 65) 101),Z2639,Z3813⟩,⟨Z972,(R u37 Z1911 37),(R u120 Z2887 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4032,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1023,(R u37 Z1971 37),(R u57 Z2928 57)⟩,⟨⟨Z184,Z4148,Z184,Z184⟩,Z1180,(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z567,Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1797 100),(R u100 Z2687 100),Z3904⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4055 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),Z2026,(R u121 Z3036 121)⟩,⟨(R u79 Z344 79),(R u57 Z1239 57),(R (R Z2354 u14 14) u42 42),(R u120 Z3307 120)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1546 78),Z2548,Z3649⟩,⟨Z906,(R u100 Z1860 100),Z2753,Z3927⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4090,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1081 21),(R u120 Z2057 120),(R u57 Z3117 57)⟩,⟨Z406,Z1316,Z2383,Z3357⟩,⟨(R u79 Z760 79),(R u32 Z1614 32),Z2606,Z3706⟩,⟨Z941,(R u101 Z1891 101),(R Z2829 u56 56),Z3989⟩⟩,⟨⟨⟨Z149,Z4130,Z149,Z149⟩,(R u21 Z1140 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,Z1436,Z2416,Z3475⟩,⟨(R u32 Z794 32),Z1712,Z2643,Z3821⟩,⟨(R Z988 u91 91),(R u101 Z1932 101),(R u120 Z2896 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1029,(R u101 Z1985 101),(R u121 Z2937 121)⟩,⟨⟨Z188,Z4153,Z188,Z188⟩,(R u32 Z1193 32),(R u37 Z2290 37),Z3261⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1507,Z2477,Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1801 100),(R u120 Z2691 120),Z3910⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4059 u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u100 Z2044 100),Z3085⟩,⟨(R Z375 u136 136),(R u57 Z1251 57),(R u106 Z2361 106),Z3319⟩,⟨(R u78 Z701 78),(R u32 Z1557 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665⟩,⟨Z923,(R (R u100 Z1868 100) u108 108),(R Z2777 u56 56),Z3933⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4094,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R Z2086 u42 42),(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),(R (R Z1337 u74 74) u122 122),Z2390,Z3415⟩,⟨(R u79 Z765 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3749⟩,⟨Z946,(R u101 Z1898 101),(R u120 Z2839 120),Z3997⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4134,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1144 21),Z2188,Z3200⟩,⟨(R Z533 u15 15),(R (R Z1443 u91 91) u96 96),(R u79 Z2421 79),Z3495⟩,⟨(R (R Z799 u14 14) u15 15),(R u106 (R u100 Z1752 100) 106),(R u120 Z2674 120),Z3854⟩,⟨Z995,(R u101 Z1937 101),(R u120 Z2905 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨⟨(R u78 Z288 78),Z4159,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1214,(R u101 Z2311 101),(R u120 Z3292 120)⟩,⟨(R (R Z613 u74 74) u108 108),Z1518,Z2485,Z3632⟩,⟨Z894,Z1811,(R u37 (R u21 Z2710 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1068 85),(R u100 Z2048 100),(R Z3100 u122 122)⟩,⟨Z395,(R u121 Z1280 121),(R u106 Z2367 106),Z3325⟩,⟨(R u78 Z717 78),Z1566,Z2583,Z3689⟩,⟨Z927,(R u37 Z1875 37),(R u120 Z2793 120),Z3938⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4100,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z473,Z1353,(R Z2406 u15 15),Z3422⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1666 1) 37),Z2627,Z3755⟩,⟨Z959,(R u37 Z1906 37),Z2849,Z4001⟩⟩,⟨⟨⟨Z175,Z4139,Z175,Z175⟩,(R u85 Z1158 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3209 u122 122)⟩,⟨Z542,(R u21 Z1456 21),(R u79 Z2427 79),Z3506⟩,⟨(R u79 Z808 79),(R u106 Z1758 106),(R u120 (R u100 Z2679 100) 120),Z3871⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R u120 Z2909 120),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4028,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1020,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨⟨Z181,Z4145,Z181,Z181⟩,(R u85 Z1169 85),(R Z2221 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3524⟩,⟨Z821,(R Z1787 u36 36),(R u120 Z2684 120),Z3900⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),Z2009,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z331 79),Z4167,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u120 Z1227 120),Z2332,(R u120 Z3301 120)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u78 Z1543 78),(R u121 Z2516 121),Z3641⟩,⟨Z901,(R u100 Z1850 100),(R u101 (R u85 Z2742 85) 101),Z3923⟩⟩,⟨⟨⟨Z88,Z4087,Z88,Z88⟩,(R u21 Z1077 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z3106 57)⟩,⟨Z403,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 (R u78 Z2374 78) 106),Z3352⟩,⟨(R u78 (R Z723 u74 74) 78),(R (R Z1601 u91 91) u96 96),(R Z2592 u122 122),Z3696⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),Z2806,Z3984⟩⟩,⟨⟨⟨Z139,Z4126,Z139,Z139⟩,(R u21 Z1130 21),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3178⟩,⟨Z515,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2413,Z3430⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1698 65) 101),Z2640,Z3816⟩,⟨(R Z983 u91 91),(R u37 Z1913 37),(R u120 Z2890 120),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4033,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1026,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u100 Z185 100),Z4149,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1182,(R u37 Z2281 37),Z3258⟩,⟨Z570,Z1500,Z2465,Z3557⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1798 100),Z2688,Z3905⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4056 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R (R Z2034 u36 36) u56 56),(R u121 Z3037 121)⟩,⟨(R u79 Z346 79),(R u57 Z1242 57),(R u106 Z2356 106),(R Z3313 u96 96)⟩,⟨(R u78 Z651 78),(R Z1548 u96 96),Z2560,Z3651⟩,⟨Z920,(R (R u100 Z1865 100) u108 108),Z2770,Z3930⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),Z2064,(R u57 Z3118 57)⟩,⟨(R u1 Z408 1),Z1319,Z2385,Z3359⟩,⟨(R u79 Z761 79),(R u32 Z1620 32),Z2610,Z3742⟩,⟨Z943,(R u101 Z1894 101),(R Z2830 u56 56),Z3990⟩⟩,⟨⟨⟨Z152,Z4131,Z152,Z152⟩,(R u21 Z1141 21),Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1440,(R u79 Z2417 79),Z3488⟩,⟨Z795,(R (R Z1734 u36 36) u42 42),Z2644,Z3823⟩,⟨Z989,(R u101 Z1933 101),(R u120 Z2899 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1032,(R u101 Z1986 101),(R u121 Z2938 121)⟩,⟨⟨(R u78 Z284 78),Z4156,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u32 Z1196 32),(R Z2299 u173 173),Z3262⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1511 32),(R Z2482 u108 108),Z3610⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u120 (R u100 Z2692 100) 120),Z3911⟩⟩,⟨⟨⟨(R Z61 u130 130),(R Z4060 u91 91),(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1062 85),(R u120 Z2045 120),Z3087⟩,⟨(R Z379 u136 136),Z1256,(R u106 (R u78 Z2362 78) 106),Z3321⟩,⟨(R u78 Z705 78),(R u32 Z1558 32),(R (R Z2566 u58 58) u178 178),Z3666⟩,⟨Z924,(R (R u100 Z1869 100) u108 108),(R u120 Z2790 120),Z3934⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),(R u121 Z3138 121)⟩,⟨(R u65 Z449 65),(R (R Z1338 u74 74) u122 122),Z2394,Z3417⟩,⟨(R u79 Z766 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3750⟩,⟨Z954,(R u101 Z1901 101),(R u120 Z2840 120),Z3998⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4135,(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1154 u151 151),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨(R Z534 u15 15),(R (R Z1445 u91 91) u96 96),(R u79 Z2424 79),Z3500⟩,⟨(R u79 (R u78 Z804 78) 79),(R u106 (R u100 Z1753 100) 106),Z2675,Z3866⟩,⟨Z1001,(R u101 Z1938 101),(R u120 Z2906 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨⟨(R u78 Z290 78),Z4160,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u120 Z1215 120),(R u101 Z2317 101),Z3293⟩,⟨(R (R Z614 u74 74) u108 108),(R Z1525 u14 14),(R Z2486 u108 108),Z3633⟩,⟨Z896,Z1817,(R u37 (R u21 Z2716 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4083,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1069 85),(R u120 (R u100 Z2049 100) 120),(R (R Z3101 u108 108) u122 122)⟩,⟨Z396,(R Z1282 u91 91),(R u106 (R u78 Z2368 78) 106),Z3326⟩,⟨(R u78 (R Z718 u74 74) 78),Z1571,Z2586,Z3690⟩,⟨Z928,(R u37 Z1876 37),(R u120 Z2794 120),Z3939⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u121 Z2106 121),Z3155⟩,⟨(R (R Z481 u14 14) u42 42),Z1358,(R Z2408 u15 15),Z3424⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1672 1) 37),Z2630,Z3756⟩,⟨Z962,(R u37 Z1907 37),Z2850,Z4002⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4140,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1159 85),(R Z2217 u108 108),(R Z3210 u122 122)⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),(R u79 Z2428 79),Z3517⟩,⟨(R u79 Z810 79),Z1765,(R u120 Z2680 120),Z3872⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1957,(R u120 Z2910 120),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4029,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨⟨(R u100 Z182 100),Z4146,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1170 85),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3525⟩,⟨Z830,(R Z1788 u36 36),(R u120 (R u100 Z2685 100) 120),Z3901⟩⟩,⟨⟨⟨Z35,(R Z4051 u91 91),Z35,Z35⟩,(R u21 Z1049 21),Z2011,(R u121 Z3027 121)⟩,⟨(R u79 Z334 79),(R Z1229 u96 96),Z2343,Z3302⟩,⟨(R u79 (R u78 Z645 78) 79),Z1544,Z2537,Z3644⟩,⟨Z903,(R u100 Z1854 100),(R u101 (R u85 Z2745 85) 101),(R Z3924 u91 91)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4088,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1078 21),(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨Z404,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2375 78),Z3353⟩,⟨(R u79 Z752 79),(R u32 Z1608 32),(R Z2593 u122 122),Z3697⟩,⟨Z934,(R u101 Z1889 101),Z2823,(R Z3985 u91 91)⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u21 Z1131 21),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z516,Z1434,Z2414,Z3447⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1703 65) 101),Z2641,Z3817⟩,⟨(R Z984 u91 91),(R u37 Z1914 37),(R u120 Z2893 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4034 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1027,(R u37 Z1974 37),(R u121 Z2935 121)⟩,⟨⟨(R u100 Z186 100),Z4151,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u32 Z1187 32),(R u37 Z2284 37),Z3259⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u32 Z1501 32),Z2470,Z3560⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1799 100),(R u100 Z2689 100),Z3908⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4057 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z2042 100),(R u121 Z3039 121)⟩,⟨(R Z349 u69 69),(R u57 Z1245 57),Z2358,Z3317⟩,⟨(R u79 Z656 79),Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩,⟨Z921,(R (R u100 Z1866 100) u108 108),Z2771,Z3931⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4092,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3129⟩,⟨(R u1 Z415 1),Z1325,Z2387,Z3390⟩,⟨(R u79 Z762 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2613,Z3746⟩,⟨Z944,(R u101 Z1895 101),(R u120 Z2837 120),Z3991⟩⟩,⟨⟨⟨Z155,Z4132,Z155,Z155⟩,(R u21 Z1142 21),Z2181,Z3198⟩,⟨Z528,(R (R Z1441 u91 91) u96 96),(R u79 Z2418 79),Z3489⟩,⟨(R u32 Z796 32),(R u106 (R u100 Z1749 100) 106),Z2645,Z3824⟩,⟨Z990,(R u101 Z1934 101),(R u120 Z2900 120),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1033,(R u101 Z1987 101),(R u121 Z2939 121)⟩,⟨⟨Z286,Z4157,Z286,Z286⟩,(R u32 Z1199 32),(R u101 Z2304 101),Z3263⟩,⟨Z599,(R u32 Z1513 32),(R Z2483 u108 108),Z3611⟩,⟨(R u85 (R u65 Z875 65) 85),Z1809,(R u100 Z2693 100),Z3913⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4062 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),Z2046,Z3096⟩,⟨Z391,(R u121 Z1268 121),(R u78 Z2365 78),Z3322⟩,⟨(R u78 Z706 78),(R u32 Z1560 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3668⟩,⟨Z925,(R (R u100 Z1870 100) u108 108),(R u120 Z2791 120),Z3935⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4098,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),(R u121 Z3143 121)⟩,⟨(R Z455 u74 74),(R (R Z1339 u74 74) u122 122),Z2399,Z3418⟩,⟨(R u79 Z767 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3752⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),(R u120 Z2841 120),Z3999⟩⟩,⟨⟨⟨Z172,Z4136,Z172,Z172⟩,(R u85 Z1156 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨(R Z538 u15 15),(R u21 Z1449 21),Z2425,Z3501⟩,⟨(R u79 (R u78 Z805 78) 79),(R u106 Z1755 106),(R u100 Z2676 100),Z3868⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u120 Z2907 120),(R Z4018 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨⟨(R u78 Z293 78),Z4161,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u120 Z1218 120),(R u101 Z2320 101),(R u120 Z3295 120)⟩,⟨(R (R Z615 u74 74) u108 108),(R u78 Z1532 78),(R Z2487 u108 108),Z3635⟩,⟨Z897,(R u100 Z1845 100),(R u37 (R u21 Z2719 21) 37),Z3920⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4084,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1073 85),(R u120 Z2051 120),(R (R Z3102 u108 108) u122 122)⟩,⟨Z400,Z1288,(R u78 Z2371 78),Z3327⟩,⟨(R u78 (R Z719 u74 74) 78),(R Z1579 u15 15),(R Z2588 u122 122),Z3691⟩,⟨Z929,(R u37 Z1878 37),(R u120 Z2795 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4102,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u121 Z2109 121),Z3158⟩,⟨(R (R Z482 u14 14) u42 42),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2409,Z3425⟩,⟨(R u79 Z772 79),(R u37 (R u1 Z1677 1) 37),Z2632,Z3810⟩,⟨Z968,(R u37 Z1908 37),Z2852,Z4003⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4141,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1166 85),(R Z2218 u108 108),Z3211⟩,⟨(R u79 Z545 79),(R u21 Z1462 21),Z2429,Z3519⟩,⟨(R u79 Z812 79),Z1782,(R u100 Z2681 100),Z3895⟩,⟨Z1016,Z1958,(R u120 Z2911 120),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨⟨(R u100 Z183 100),Z4147,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1171 85),Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z566,(R u85 Z1487 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1796 100),(R u120 Z2686 120),(R Z3902 u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4052 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),Z2020,(R u121 Z3028 121)⟩,⟨(R u79 Z335 79),Z1235,(R (R Z2351 u14 14) u42 42),(R u120 Z3304 120)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u78 Z1545 78),Z2541,Z3645⟩,⟨Z904,(R u100 Z1857 100),(R u101 (R u85 Z2746 85) 101),Z3926⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4089,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1080 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z3112 57)⟩,⟨Z405,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2382,Z3355⟩,⟨(R u79 Z754 79),(R u32 Z1609 32),Z2594,Z3703⟩,⟨Z936,(R u101 Z1890 101),Z2824,(R Z3986 u91 91)⟩⟩,⟨⟨⟨Z146,Z4128,Z146,Z146⟩,(R u21 Z1133 21),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,Z1435,(R u79 Z2415 79),Z3469⟩,⟨Z777,(R u101 (R u65 Z1704 65) 101),Z2642,Z3820⟩,⟨Z985,(R u37 Z1915 37),(R u120 Z2894 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4036,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1028,(R Z1983 u167 167),(R u121 Z2936 121)⟩,⟨⟨(R u100 Z187 100),Z4152,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u32 Z1190 32),(R u37 Z2287 37),Z3260⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1504 32),Z2475,Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1800 100),(R u120 (R u100 Z2690 100) 120),Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4058 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u120 (R u100 Z2043 100) 120),Z3052⟩,⟨Z353,(R u57 Z1248 57),(R u78 Z2359 78),Z3318⟩,⟨(R u79 Z660 79),(R u32 Z1554 32),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663⟩,⟨Z922,(R u100 Z1867 100),(R Z2776 u56 56),Z3932⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R u121 Z3132 121)⟩,⟨(R u1 Z420 1),(R Z1336 u122 122),Z2388,Z3412⟩,⟨(R u79 Z763 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3747⟩,⟨Z945,(R u101 Z1896 101),(R u120 Z2838 120),Z3992⟩⟩,⟨⟨⟨Z158,Z4133,Z158,Z158⟩,(R u21 Z1143 21),Z2183,Z3199⟩,⟨Z532,(R (R Z1442 u91 91) u96 96),Z2420,Z3491⟩,⟨(R u32 Z797 32),(R u100 Z1750 100),Z2646,Z3825⟩,⟨Z992,(R u101 Z1936 101),(R u120 Z2903 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4042,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1036,(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨⟨(R u78 Z287 78),Z4158,(R u78 Z287 78),(R u78 Z287 78)⟩,(R Z1205 u56 56),(R u101 Z2310 101),Z3291⟩,⟨(R Z612 u74 74),(R u32 Z1515 32),(R Z2484 u108 108),Z3613⟩,⟨Z883,Z1810,Z2700,Z3915⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4063 u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1066 85),(R u120 Z2047 120),(R (R Z3099 u108 108) u122 122)⟩,⟨Z392,(R u121 Z1271 121),(R u106 Z2366 106),Z3323⟩,⟨(R u78 Z707 78),(R u32 Z1562 32),Z2577,Z3670⟩,⟨Z926,(R u37 Z1873 37),(R u120 Z2792 120),Z3937⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),(R u121 Z3144 121)⟩,⟨Z462,(R (R Z1340 u74 74) u122 122),(R Z2404 u15 15),Z3420⟩,⟨(R u79 Z768 79),Z1659,(R (R Z2620 u59 59) u179 179),Z3753⟩,⟨Z957,Z1905,(R u120 Z2842 120),Z4000⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4138,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1157 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3207 u122 122)⟩,⟨(R u79 Z539 79),(R u21 Z1452 21),(R u79 Z2426 79),Z3505⟩,⟨(R u79 (R u78 Z807 78) 79),(R u106 Z1756 106),(R u120 Z2678 120),Z3870⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R u120 Z2908 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4047,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1040,(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4165,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1221 120),Z2325,Z3296⟩,⟨(R Z616 u108 108),Z1533,Z2488,Z3637⟩,⟨Z898,(R u100 Z1847 100),(R u37 (R u21 Z2720 21) 37),Z3921⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4085,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2052,(R (R Z3104 u108 108) u122 122)⟩,⟨Z401,Z1296,(R u106 Z2372 106),Z3328⟩,⟨(R u78 (R Z720 u74 74) 78),(R u79 Z1595 79),(R Z2589 u122 122),Z3692⟩,⟨Z930,(R u37 Z1879 37),Z2797,Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u106 Z2148 106),Z3166⟩,⟨(R (R Z484 u14 14) u42 42),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2411,Z3427⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1678 1) 37),Z2636,Z3811⟩,⟨Z969,(R u37 Z1910 37),Z2858,Z4004⟩⟩,⟨⟨⟨Z178,Z4142,Z178,Z178⟩,(R u85 Z1167 85),(R Z2219 u108 108),Z3227⟩,⟨Z547,(R u85 Z1475 85),Z2435,Z3521⟩,⟨(R u78 Z814 78),Z1784,Z2682,Z3898⟩,⟨Z1017,(R u37 Z1959 37),(R u57 Z2923 57),Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
