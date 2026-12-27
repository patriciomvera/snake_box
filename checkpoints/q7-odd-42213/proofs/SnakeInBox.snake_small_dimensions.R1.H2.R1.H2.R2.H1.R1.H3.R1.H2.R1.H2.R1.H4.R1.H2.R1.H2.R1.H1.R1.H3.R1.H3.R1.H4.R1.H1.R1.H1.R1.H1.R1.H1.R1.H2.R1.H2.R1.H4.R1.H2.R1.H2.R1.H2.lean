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
private def s2727957 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925187) (lf 57349) (lf 57349)) (lf 128105521225897) (lf 16040730831) (lf 2040055)) (node (lf 92918464454789) (lf 11879686313) (lf 6241869907) (lf 141304224751841)) (node (lf 1237139) (lf 1548349) (lf 1013431976714698912) (lf 3227975)) (node (lf 1335331) (lf 13893165191) (lf 1925347) (lf 125354526933016))) (node (node (node (lf 1597587) (lf 139652339056726) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 15101206735) (lf 8523833435)) (node (lf 13758734477) (lf 29140480991253) (lf 16980353243) (lf 3227913)) (node (lf 828750302635278472) (lf 1135011022429913260) (lf 128108474179749) (lf 3277139)) (node (lf 55528894275589) (lf 127557309087880) (lf 1957999) (lf 14362632278))) (node (node (node (lf 882795696314450053) (lf 136354877866086) (lf 882795696314450053) (lf 882795696314450053)) (lf 15906218149) (lf 12470404365078690807826) (lf 68727664771132)) (node (lf 97316510998665) (lf 16577405079) (lf 53332690001999) (lf 3178789)) (node (lf 990895282853200012) (lf 34088887386144) (lf 9076870068535266394310) (lf 3162479)) (node (lf 8412526037914533249156) (lf 1794243) (lf 17248936169) (lf 98967321215016))) (node (node (lf 1122313) (lf 11745419407) (lf 47834326425623) (lf 69827176546366)) (node (lf 29138736029701) (lf 136901614280857) (lf 14967070935) (lf 3227955)) (node (lf 999903581619536014) (lf 1459208065340948484) (lf 1908965) (lf 117657408552976)) (node (lf 22542605918217) (lf 15906480325) (lf 679987) (lf 125356405981236)))) (node (node (node (node (lf 286727) (lf 16644595832) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 13893165199) (lf 16577781975)) (node (lf 11342520453) (lf 1466419) (lf 16846135515) (lf 3162371)) (node (lf 14429642887) (lf 4094074925) (lf 1153045214430625952) (lf 3195211)) (node (lf 811043) (lf 118211393151111) (lf 68726792429613) (lf 136349643374616))) (node (node (node (lf 2483101701) (lf 15772418144) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 1712333) (lf 16980598971)) (node (lf 11745239183) (lf 29140413874196) (lf 16980386013) (lf 3293455)) (node (lf 828750302635278472) (lf 1432213954964701230) (lf 1062975421309026468) (lf 3342685)) (node (lf 99517413531813) (lf 876621) (lf 13503584176538449985582) (lf 15302156388))) (node (node (node (lf 4764803079) (lf 16644923512) (lf 4764803079) (lf 4764803079)) (lf 8707709976289488437388) (lf 14698602707) (lf 141304224653501)) (node (lf 7674638256168252850316) (lf 1107989974287270038) (lf 69825364418639) (lf 3211559)) (node (lf 14966595739) (lf 4161142816) (lf 9076870067985174806694) (lf 3309935)) (node (lf 56627600613383) (lf 5436448837) (lf 15638077617) (lf 123156577386536))) (node (node (lf 13745036271621) (lf 8781505959783715618958) (lf 47834259308566) (lf 9445881521099734106334)) (node (lf 1237015) (lf 4228358203) (lf 17114587351) (lf 3277117)) (node (lf 6509830169) (lf 1613957) (lf 15638241449) (lf 15771762704)) (node (lf 26391030841380) (lf 1695823) (lf 2023635) (lf 136351522422836)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483375) (lf 1712209) (lf 140754200477928)) (node (lf 11342651529) (lf 11289668610479358230546) (lf 1810525) (lf 3252619)) (node (lf 18143619768341) (lf 11658900734477227950124) (lf 15504023779) (lf 3342667)) (node (lf 1859747) (lf 14027382981) (lf 15906676941) (lf 11275624488))) (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 4094009381) (lf 14027432081) (lf 9372081034554964132026)) (node (lf 927837190414786694) (lf 103366442524850) (lf 16980386013) (lf 3277077)) (node (lf 1794203) (lf 1564847) (lf 61029808136231) (lf 3318163)) (node (lf 125906229469349) (lf 876635) (lf 17114718415) (lf 1925155))) (node (node (node (lf 10134560903) (lf 17047576702) (lf 10134560903) (lf 10134560903)) (lf 7449485359) (lf 14765670596) (lf 1153060609606779068)) (node (lf 1543675923) (lf 12416622761) (lf 140202833862875) (lf 3162411)) (node (lf 14966546575) (lf 581699) (lf 128108608659625) (lf 3219847)) (node (lf 127005338443943) (lf 7315497029) (lf 1153052362329948336) (lf 15771959336))) (node (node (lf 9740061023700435124228) (lf 3288703017) (lf 1108007568553951430) (lf 9445881518900173848766)) (node (lf 1252047976952643590) (lf 12819341499) (lf 53332690051153) (lf 3350935)) (node (lf 1843361) (lf 15369543813) (lf 16712016041) (lf 10200834072)) (node (lf 26391030824968) (lf 6375989319) (lf 2056371) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 14362173526) (lf 1597573) (lf 1597573)) (lf 1433773) (lf 1513254010252525584) (lf 2056315)) (node (lf 112709673787525) (lf 1532083) (lf 1567320846287716428) (lf 3326211)) (node (lf 13745371906056) (lf 12685058221) (lf 59380406698052) (lf 3260753)) (node (lf 29139809902597) (lf 127557309087940) (lf 15906480301) (lf 1597475))) (node (node (node (lf 13221568645) (lf 138553766936676) (lf 13221568645) (lf 13221568645)) (lf 12685025453) (lf 15101206673) (lf 68727731888189)) (node (lf 2951695242168969052172) (lf 12416606375) (lf 16980353229) (lf 3211543)) (node (lf 14832607387) (lf 4228358193) (lf 60480052314150) (lf 3244397)) (node (lf 125905692565637) (lf 1925325) (lf 140203773452463) (lf 16912449571))) (node (node (lf 11208417415) (lf 7449600047) (lf 1802436) (lf 69827243663423)) (node (lf 12013723795) (lf 16711622825) (lf 140202833862863) (lf 3309867)) (node (lf 855771900466610318) (lf 1630403) (lf 16712016103) (lf 92368640737296)) (node (lf 15503581351) (lf 14027432133) (lf 1007699) (lf 12080144436))) (node (node (lf 92919001325703) (lf 97318524493969) (lf 1108007568553853078) (lf 17249067257)) (node (lf 1253527) (lf 16845889723) (lf 53332622835744) (lf 3293509)) (node (lf 10805780625) (lf 12027664488512300269574) (lf 876643) (lf 10201096216)) (node (lf 97318121824393) (lf 7449731087) (lf 1126035161941164210) (lf 15302418532))))) (node (node (node (node (node (lf 155653) (lf 1597547) (lf 155653) (lf 155653)) (lf 8560118009301034123428) (lf 14027448463) (lf 17114783975)) (node (lf 9731907717) (lf 11879686289) (lf 8255152219) (lf 17249050849)) (node (lf 14429642899) (lf 4094124085) (lf 1153045214564941984) (lf 3293511)) (node (lf 303139) (lf 15503909063) (lf 2056427) (lf 126454038577176))) (node (node (node (lf 873787397950718084) (lf 125359358771296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 123709085573265) (lf 8523833403)) (node (lf 918828891648401540) (lf 33538661720085) (lf 1810651) (lf 3293449)) (node (lf 87971199107208) (lf 1564735) (lf 1062977070778040516) (lf 3178845)) (node (lf 88253503491431971867082756) (lf 127557309071496) (lf 69826438291535) (lf 15033172003))) (node (node (node (lf 1105927) (lf 138553901154406) (lf 1105927) (lf 1105927)) (lf 12684992653) (lf 1761491) (lf 563017030879117372)) (node (lf 114908697043081) (lf 12819161239) (lf 69825498701911) (lf 3195173)) (node (lf 120958896783500) (lf 4161241136) (lf 9076870068535266394278) (lf 3211631)) (node (lf 8412526040113556504708) (lf 1925339) (lf 17248936145) (lf 11274838056))) (node (node (lf 13745036271623) (lf 16040452263) (lf 52232641372183) (lf 69827176415294)) (node (lf 1243006692703223812) (lf 136901614182553) (lf 17114587355) (lf 3277107)) (node (lf 1318945) (lf 1679557) (lf 15638241449) (lf 123154966773776)) (node (lf 26940786663433) (lf 13758931085) (lf 67076786634802) (lf 126455917625396)))) (node (node (node (node (lf 548871) (lf 16912449603) (lf 548871) (lf 548871)) (lf 368675) (lf 16040845519) (lf 2023655)) (node (lf 92919001391241) (lf 3959857203) (lf 14832853147) (lf 3187075)) (node (lf 1761431) (lf 8389107765) (lf 1859683) (lf 3244363)) (node (lf 1351843) (lf 127007486173319) (lf 13429720636300764741676) (lf 138548666662936))) (node (node (node (lf 4630585349) (lf 136354475212896) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 14027432081) (lf 17114816731)) (node (lf 13892722831) (lf 32988905898004) (lf 1843421) (lf 3326223)) (node (lf 101165808427144) (lf 1564859) (lf 1062977070777794724) (lf 3162463)) (node (lf 95119098552453) (lf 745551) (lf 17114718439) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 16912449643) (lf 2617434119) (lf 2617434119)) (lf 1433647) (lf 14430134419) (lf 141304224522429)) (node (lf 7674638256168252850312) (lf 1107986675349635222) (lf 12913153249393756520526) (lf 3227943)) (node (lf 14966595735) (lf 4026925088) (lf 15638257893) (lf 3342703)) (node (lf 10846892702916925472774) (lf 6241787981) (lf 1153052362330144976) (lf 125355600674856))) (node (node (lf 22541666164741) (lf 1450033) (lf 51682885550102) (lf 9445881521099734106302)) (node (lf 47830433718291) (lf 8254890043) (lf 17114587343) (lf 3211583)) (node (lf 6509830161) (lf 15369543813) (lf 2040041) (lf 136349106503696)) (node (lf 216195324652584968) (lf 5436465223) (lf 2023603) (lf 138550545711156)))) (node (node (node (node (lf 1106053) (lf 123159664394326) (lf 1106053) (lf 1106053)) (lf 876591) (lf 53331750412305) (lf 1153058410315186360)) (node (lf 6198790635083801870468) (lf 1482931) (lf 68725987057755) (lf 3260675)) (node (lf 13745439023113) (lf 12685107381) (lf 8634112179769926238370) (lf 3178833)) (node (lf 1351717) (lf 15637995717) (lf 15906676909) (lf 12080021539))) (node (node (node (lf 2508919334607006007301) (lf 15301697636) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 7315234853) (lf 1843409) (lf 2072701)) (node (lf 1187857) (lf 101167217918116) (lf 16980353229) (lf 3293461)) (node (lf 14698111123) (lf 17114325167) (lf 60480052543558) (lf 3342691)) (node (lf 125905424130181) (lf 12175328519692063703106) (lf 17114718383) (lf 1335403))) (node (node (node (lf 11208302727) (lf 138555109113976) (lf 11208302727) (lf 11208302727)) (lf 4228243495) (lf 1802450) (lf 1139548160517701820)) (node (lf 3422724115) (lf 12416622745) (lf 15101321435) (lf 3195179)) (node (lf 12819030159) (lf 680003) (lf 16712016103) (lf 83572547584016)) (node (lf 11342766215) (lf 7315628109) (lf 1153052362061512880) (lf 136350717116456))) (node (node (lf 84122371432583) (lf 3288702993) (lf 999917328870719638) (lf 9408965512754617893054)) (node (lf 10268893331) (lf 12685107379) (lf 53332690051105) (lf 3178821)) (node (lf 10805780625) (lf 1630279) (lf 1925227) (lf 10939990040)) (node (lf 97318121824421) (lf 7449731143) (lf 1859795) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 15772336214) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 15101206735) (lf 8523849851)) (node (lf 11611021453) (lf 1466515) (lf 15101305051) (lf 3350935)) (node (lf 17593863946248) (lf 139100905971885) (lf 59380406698020) (lf 3293521)) (node (lf 55528894308389) (lf 114362498449544) (lf 139104127590605) (lf 1335363))) (node (node (node (lf 11074117765) (lf 139653278580836) (lf 11074117765) (lf 11074117765)) (lf 15906250925) (lf 1728595) (lf 68726792364093)) (node (lf 2951695242168969035784) (lf 12819308695) (lf 1826911) (lf 3227927)) (node (lf 103364831690892) (lf 4228358177) (lf 131407277777063) (lf 3260781)) (node (lf 125906229436549) (lf 1695939) (lf 140203773255855) (lf 16912769148))) (node (node (lf 13355901063) (lf 11879702695) (lf 1761367) (lf 69827243532351)) (node (lf 14161207443) (lf 16711622809) (lf 15101321423) (lf 3326251)) (node (lf 999887088542466190) (lf 1728707) (lf 136904835915945) (lf 98965710602256)) (node (lf 15503515783) (lf 14832771277) (lf 1007667) (lf 13087703092))) (node (node (lf 10268778631) (lf 11879702697) (lf 9076798001593970114710) (lf 141304358969569)) (node (lf 14429659287) (lf 12550824091) (lf 53332488618016) (lf 3342661)) (node (lf 15100813465) (lf 12027736546106338197510) (lf 1007723) (lf 13087473688)) (node (lf 128104984289447) (lf 4058707078566841466894) (lf 17114800375) (lf 15435874371))))) (node (node (node (node (node (lf 286725) (lf 1925315) (lf 286725) (lf 286725)) (lf 8560081976655523119240) (lf 14966972615) (lf 17114783959)) (node (lf 92919001325701) (lf 11879653521) (lf 8255168603) (lf 17249018081)) (node (lf 14429642899) (lf 8389107771) (lf 9445746397716005126304) (lf 3342663)) (node (lf 319523) (lf 14430036103) (lf 1941613) (lf 10201423896))) (node (node (node (lf 1089541) (lf 126458870415456) (lf 1089541) (lf 1089541)) (lf 1925307) (lf 14027448465) (lf 17114833147)) (node (lf 1216014783430647814) (lf 32988906012708) (lf 16980353243) (lf 3326217)) (node (lf 101165808427158) (lf 8523341883) (lf 1062977070778040484) (lf 3277149)) (node (lf 88255274378863047984037892) (lf 647245) (lf 69826438291503) (lf 15033720928))) (node (node (node (lf 1543577607) (lf 139653412798566) (lf 1543577607) (lf 1543577607)) (lf 15906349229) (lf 1794259) (lf 68726725247036)) (node (lf 6493974569610265067656) (lf 855785096216887446) (lf 69825498701903) (lf 3227941)) (node (lf 120958896832652) (lf 4161241120) (lf 9076843046387410583718) (lf 3244399)) (node (lf 1368103) (lf 1053962173398220994) (lf 17248919785) (lf 13087604776))) (node (node (lf 22541129293831) (lf 12819226767) (lf 51682885648454) (lf 69826371108926)) (node (lf 1243022086067363858) (lf 1116994424494424216) (lf 140202699579599) (lf 3309875)) (node (lf 2214797329) (lf 15369609413) (lf 16712016101) (lf 125353990062096)) (node (lf 26940786647049) (lf 15906611405) (lf 2056439) (lf 12080472116)))) (node (node (node (node (lf 286739) (lf 16913031292) (lf 286739) (lf 286739)) (lf 483373) (lf 14966972559) (lf 2023639)) (node (lf 10268844169) (lf 3557187603) (lf 14967070875) (lf 3195139)) (node (lf 14429642887) (lf 8389107757) (lf 6913040483) (lf 3260747)) (node (lf 1368227) (lf 127008023044231) (lf 13429788191944845393964) (lf 139648178307096))) (node (node (node (lf 1409392645) (lf 138553498501216) (lf 1409392645) (lf 1409392645)) (lf 4094042157) (lf 15101206733) (lf 17114816699)) (node (lf 13892706439) (lf 103916265447589) (lf 139103322218701) (lf 3178773)) (node (lf 1269907) (lf 17114325179) (lf 1892455) (lf 3211615)) (node (lf 125905692598437) (lf 876623) (lf 16040911055) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 16913358972) (lf 4764917767) (lf 4764917767)) (lf 3288719399) (lf 14698569875) (lf 1153060609606910172)) (node (lf 7674638256168252833928) (lf 1107989974287171734) (lf 12913288357932669026382) (lf 3309863)) (node (lf 10403111055) (lf 1597507) (lf 136904835916005) (lf 3252619)) (node (lf 10847144907794593103878) (lf 7315529805) (lf 1153052362330144944) (lf 126455112319016))) (node (node (lf 22541666230281) (lf 3288719401) (lf 118211661586583) (lf 9445881521099733975230)) (node (lf 47830433718279) (lf 4228341811) (lf 9371954918371161194702) (lf 3277119)) (node (lf 1319065) (lf 15369609413) (lf 16712016041) (lf 138548129792016)) (node (lf 22542538801160) (lf 6376005711) (lf 2056419) (lf 139650057355316)))) (node (node (node (node (lf 1204357) (lf 125358687682646) (lf 1204357) (lf 1204357)) (lf 876603) (lf 53331750395921) (lf 136905708339384)) (node (lf 1207006484530044932) (lf 12550840499) (lf 68725987057741) (lf 3293443)) (node (lf 18143619768329) (lf 139100906021045) (lf 1876069) (lf 3211601)) (node (lf 29140078370853) (lf 15638077639) (lf 16980484301) (lf 12080930868))) (node (node (node (lf 9463472261) (lf 15772450916) (lf 9463472261) (lf 9463472261)) (lf 7315365933) (lf 15101206673) (lf 68727732019293)) (node (lf 44533509398537) (lf 103366241173668) (lf 1810637) (lf 3326229)) (node (lf 12684845197) (lf 2089151) (lf 60480052543526) (lf 3178861)) (node (lf 99517413499013) (lf 1695949) (lf 16040714415) (lf 1925283))) (node (node (node (lf 13355786375) (lf 139654620758136) (lf 13355786375) (lf 13355786375)) (lf 7449468967) (lf 1720516) (lf 1153060608667254972)) (node (lf 3422740499) (lf 16711622837) (lf 140202833862871) (lf 3244331)) (node (lf 14966841495) (lf 811075) (lf 1908967) (lf 9663963152)) (node (lf 15503532199) (lf 6241755149) (lf 1153051262549885104) (lf 138549740404776))) (node (node (lf 92918464454791) (lf 3288670225) (lf 1108007568553951382) (lf 17249067261)) (node (lf 10268893331) (lf 12685107355) (lf 53332622934096) (lf 3195205)) (node (lf 15100813465) (lf 56630687948871) (lf 893035) (lf 92369177608216)) (node (lf 101716168335525) (lf 5302181903) (lf 1859763) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 136353804124246) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 1712335) (lf 8389615707)) (node (lf 13758505101) (lf 1482805) (lf 139103322218715) (lf 3178761)) (node (lf 17593863929864) (lf 16980091061) (lf 55531914428452) (lf 3342673)) (node (lf 55528088969221) (lf 1044949476048404616) (lf 139104127590573) (lf 1597603))) (node (node (node (lf 13221601413) (lf 15435915366) (lf 13221601413) (lf 13221601413)) (lf 12684992677) (lf 6107619411) (lf 68727664902236)) (node (lf 97316511015053) (lf 16577454265) (lf 53332690034775) (lf 3277079)) (node (lf 120957017735308) (lf 4228259873) (lf 128108608413863) (lf 3309933)) (node (lf 6641602578041397330052) (lf 1794255) (lf 17248936173) (lf 17046683683))) (node (node (lf 13356032135) (lf 12819243183) (lf 52232641470535) (lf 69826438225983)) (node (lf 945853788618670227) (lf 101716973658265) (lf 17114603743) (lf 3211569)) (node (lf 999903581619568790) (lf 1859779) (lf 15638257833) (lf 9664225296)) (node (lf 8486285992611741450374) (lf 15906513101) (lf 811091) (lf 117659824472116))) (node (node (lf 11342520455) (lf 11879702673) (lf 1794139) (lf 17249067233)) (node (lf 10268893319) (lf 16845856923) (lf 123710025113761) (lf 3162439)) (node (lf 15100813457) (lf 14430101703) (lf 1941739) (lf 117657945423896)) (node (lf 128105521160359) (lf 14027448519) (lf 16712130791) (lf 15436636262))))) (node (node (node (node (node (lf 155655) (lf 16643981379) (lf 155655) (lf 155655)) (lf 8560118005452542083208) (lf 16040714439) (lf 2089207)) (node (lf 10268778629) (lf 797232803100295312) (lf 14967087323) (lf 1157564759124410592)) (node (lf 1237127) (lf 68723570860085) (lf 1153045214564843680) (lf 3162443)) (node (lf 417827) (lf 15503777927) (lf 68726792429645) (lf 15771828248))) (node (node (node (lf 1409359877) (lf 15033262176) (lf 1409359877) (lf 1409359877)) (lf 1053944579064430754) (lf 15101206733) (lf 16980599003)) (node (lf 9731956871) (lf 32988906012692) (lf 15101305037) (lf 3326221)) (node (lf 101165338640520) (lf 8523341871) (lf 1044961022799544484) (lf 3293533)) (node (lf 88255274414894044026257412) (lf 745549) (lf 13503516619794991923246) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 16643981419) (lf 2617319431) (lf 2617319431)) (lf 15906218125) (lf 1728659) (lf 141304224653533)) (node (lf 7674566190327676371080) (lf 1107989974287270054) (lf 69825364451415) (lf 3309861)) (node (lf 10805797007) (lf 34088887386144) (lf 9076870068535266164902) (lf 3285391)) (node (lf 56628003282983) (lf 1679437) (lf 17248886961) (lf 117659019165736))) (node (node (lf 22541666164743) (lf 16040583343) (lf 51682885648406) (lf 141304358985919)) (node (lf 1243022085866012676) (lf 1531963) (lf 14967038159) (lf 3178813)) (node (lf 53328528744465) (lf 1876165) (lf 136904835899561) (lf 126453501706256)) (node (lf 216195324652584968) (lf 8707854109071898083468) (lf 2023651) (lf 15772057652)))) (node (node (node (node (lf 548883) (lf 17046683715) (lf 548883) (lf 548883)) (lf 385059) (lf 8781650092566125265038) (lf 2039929)) (node (lf 11342585993) (lf 3959840787) (lf 9224371956933029675162) (lf 3227907)) (node (lf 1253401) (lf 68723570810925) (lf 106993846205060452603936802) (lf 3293515)) (node (lf 1466531) (lf 8486466157489704943750) (lf 16980484325) (lf 11274616867))) (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 123709085556881) (lf 16846119099)) (node (lf 13892968591) (lf 846777897163571364) (lf 15101305037) (lf 3227925)) (node (lf 1532059) (lf 17114325179) (lf 61029808365639) (lf 3244383)) (node (lf 99517145063557) (lf 745539) (lf 16040911023) (lf 876579))) (node (node (node (lf 4765048839) (lf 17046683755) (lf 4765048839) (lf 4765048839)) (lf 4228259887) (lf 14832787653) (lf 1153060609606910140)) (node (lf 1204243) (lf 1107989973884518550) (lf 12913288357382577635406) (lf 3326247)) (node (lf 14966546583) (lf 565315) (lf 15638257893) (lf 3187075)) (node (lf 11745435815) (lf 6241755205) (lf 1071986469257216176) (lf 11275165736))) (node (node (lf 9739988966106397196292) (lf 3288719377) (lf 122609976533143) (lf 9445881521099197104318)) (node (lf 1252013892092182534) (lf 8254906427) (lf 1843297) (lf 3309887)) (node (lf 1319057) (lf 13758931077) (lf 1908905) (lf 139647641436176)) (node (lf 26391030841352) (lf 7449747535) (lf 2056403) (lf 14362001475)))) (node (node (node (node (lf 1335429) (lf 126458199326806) (lf 1335429) (lf 1335429)) (lf 10994736881380318609442) (lf 1513262256791076940) (lf 140754200363192)) (node (lf 9731940485) (lf 12148170899) (lf 1567305453124927564) (lf 3318163)) (node (lf 17593863946260) (lf 16980091067) (lf 59930162520101) (lf 3244369)) (node (lf 55528357437477) (lf 14027366537) (lf 16980484269) (lf 548899))) (node (node (node (lf 11074084997) (lf 136354743648356) (lf 11074084997) (lf 11074084997)) (lf 11879686309) (lf 1712273) (lf 68727732019261)) (node (lf 2951623176328392572936) (lf 103366442524836) (lf 2072797) (lf 3162391)) (node (lf 14832328845) (lf 17114325167) (lf 56631426072614) (lf 3195245)) (node (lf 125906229502117) (lf 1679555) (lf 140203773452495) (lf 16644333688))) (node (node (node (lf 11208351879) (lf 139654889193596) (lf 11208351879) (lf 11208351879)) (lf 4228243471) (lf 14765670596) (lf 2089087)) (node (lf 5570224147) (lf 12416524441) (lf 15101321431) (lf 3260715)) (node (lf 14966841487) (lf 1614019) (lf 15638257833) (lf 10939924496)) (node (lf 11745419399) (lf 7315496973) (lf 1007715) (lf 139649252048936))) (node (node (lf 9731907719) (lf 11215841098488869093392) (lf 1108003719927611542) (lf 141304359002337)) (node (lf 10268893319) (lf 16845873339) (lf 53332622934048) (lf 3227973)) (node (lf 15100813457) (lf 56630687883271) (lf 909419) (lf 98966247473176)) (node (lf 92919941079177) (lf 7449862223) (lf 1728691) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 138552827412566) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 14027448465) (lf 8389615675)) (node (lf 13758472325) (lf 33538661834789) (lf 15101305051) (lf 3211529)) (node (lf 101715094462601) (lf 16980091053) (lf 59380406452260) (lf 3195219)) (node (lf 55528894341157) (lf 127556637982856) (lf 9298226494919463764140) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 5839151123) (lf 68727664902204)) (node (lf 97316511015049) (lf 12416508055) (lf 69825498701915) (lf 3293463)) (node (lf 120958896832666) (lf 4094042145) (lf 127008828350631) (lf 3342701)) (node (lf 8412490009117514285188) (lf 1925327) (lf 16040960209) (lf 17046986878))) (node (node (lf 7305658333200028598407) (lf 12819226791) (lf 52232641470487) (lf 69827176546398)) (node (lf 29138736029715) (lf 136901614280873) (lf 140202699612375) (lf 3195187)) (node (lf 999903581619568782) (lf 1613893) (lf 16712016101) (lf 13087408144)) (node (lf 1384489) (lf 14832738501) (lf 811059) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 97318390276241) (lf 6376104027) (lf 17249050873)) (node (lf 14429659287) (lf 9224227824150620029082) (lf 1153045214564942032) (lf 3211591)) (node (lf 123705863905425) (lf 15503843527) (lf 1958123) (lf 123155503644696)) (node (lf 101716168319113) (lf 14966989007) (lf 16712130775) (lf 876611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21661ba84c108c9 0xc0442dc4b70ca5 0xb142f582cc90bb 0x6d418c82b6858b) (w 0x217e14982c8859b 0x4ea430c61b0cc5 0x198a431c23d047e 0xf8c05148658bb2)) (q (w 0x1814272847090cf 0x21ae24a84f690d3 0x21b62f585f50a85 0x21be2f485ef0cd1) (w 0x21c626d84d30789 0x114a439c5e108cd 0x21de32688758bde 0x11d243cc6250c99))) (q (q (w 0x21f607d887b8c0a 0x11ce23985e908f1 0x115223cc2c10561 0x163c3f0487f86d2) (w 0x5d409448818fd6 0x221628685329107 0x1c2230bc56b0c2d 0x1d1c39d48878ea2)) (q (w 0x222631286508e77 0xb8616e82e10fa5 0xb12445c1750245 0xcd4164488d866a) (w 0x163c291488f8c0e 0xe0c23b489186ce 0x225626b84749127 0x119444bc5d90cbd)))) (q (q (q (w 0x226e1b184509133 0xb843e082e30fd1 0xb8e312864e85c3 0x3ba44ec38508e5) (w 0x17ac158489f8d72 0x228e1b184589143 0x1422452c16d02b5 0x17fc41048a78866)) (q (w 0x180430a48a98bf6 0x1afa456c5711157 0x1cc438746978d2e 0x1afe10b83b30db2) (w 0x22be2bf85b3044d 0xac2458c1d30595 0xfe444c48b3852e 0xe1401143f587ea))) (q (q (w 0x226619182c887f3 0x1b6e10b869b0db5 0xb2245ac44308a5 0x177c28e48b78c0e) (w 0x22ee18e86509173 0x48a43ec4e910f9 0x1d3435d48bd82da 0x22fe25b84528d77)) (q (w 0x230625184b50789 0x1f02461c2930561 0x89a462c2d305ae 0x20240114237846e) (w 0xe1423b48098f6e 0xd8c25a8458918f 0x232e30585469193 0xc7415848cd83aa))))) (q (q (q (q (w 0x23460e782c4919f 0x89a467c293119d 0xd641fc432d865a 0x62c0c6820687f3) (w 0x23562c2865491a7 0xb2a46bc6210cc5 0x85a46cc5e90bee 0x137428346d98db2)) (q (w 0xf842e548db82ea 0x1134099848e87c3 0x165c14085d48267 0x237e432846691bb) (w 0x6340c7860d0595 0x3f407a802291c3 0x230422948e39022 0x239624485f89183))) (q (q (w 0x230422288c90789 0xe8c1ed84589183 0x23409148e786c6 0x23ae221847491d3) (w 0x1902476c61b0c81 0x66c15248ef8c32 0x123624684ec91e3 0x23ce0b08159080a)) (q (w 0x190247ac3670a4d 0xdfc46048f78bb6 0x130c23248f986b2 0xecc443874291f7) (w 0xc9c47ec5a7110f 0x24060c981e891ff 0x19a2481c16f02c1 0x1d3434749058c4a)))) (q (q (q (w 0x89a483c0110daa 0x66c0f449098636 0x243624884569217 0x18fa18ac3151211) (w 0x1d3438549098616 0x24462eb851a921f 0x123a489c2930565 0x148a48ac131094a)) (q (w 0xc04158459b8b36 0xc5c18f8226922f 0x24660cd851c862f 0x37234cc69b0d31) (w 0x8f4113469b852e 0x217c15982b10656 0xa642fc491b8526 0x247e04183a2923b))) (q (q (w 0x172a490c299044d 0xd1211dc5d30476 0x8ec2cf49238616 0x5a449149258b96) (w 0x249e31682269247 0x5a4494c30b0695 0x24b60b7875c9257 0x46a497c26b0695)) (q (w 0x1a3c008493181d2 0xf742cf468f8d22 0x572348c5cd0ba6 0x1b408d4933825e) (w 0x24de36d874a926b 0x18f249cc0e9022d 0x2484164493b87a2 0xaba490c18d03b2)))))) (q (q (q (q (q (w 0xbe42fc493d8526 0x63411389210532 0x744113493f83b2 0x2506191866083a3) (w 0x244a483c907042d 0x1b5410b494385aa 0x25162eb85188dab 0x89a385c70b0765)) (q (w 0x21424a3c3190626 0x19fc42b49498cf2 0x4c4247494b8cf2 0x253e31584e3129b) (w 0xac24a8c16f0199 0x5a427c4953847a 0x255e04b814492ab 0x14924acc2d51279))) (q (q (w 0x176c331495b8b3a 0x1a2c344801092bb 0x1a2e074846a8d13 0x19aa493c583124d) (w 0x17f4308495f8c4a 0x24da4b1c53d12c3 0x198c12c85a7064a 0x38408e49378cbe)) (q (w 0x259e248845292cb 0x18524b4c74f0d81 0xdc4293496b85aa 0x25be19a867292db) (w 0x4fa460c3591181 0x26c0644971825a 0x1a2e1b9868a92e7 0x3224bac4c309ed)))) (q (q (q (w 0xdc422c49778506 0x1f1c26187d692f3 0x111c14d85f892f7 0x25fe09680dc92fb) (w 0x19ca4c0c4470536 0x23ec4a44983865e 0x160c40d85f90876 0x184429f837311f2)) (q (w 0x17f430a82b90706 0x1fc063453d8a7a 0x23e616d86148a7f 0x4fa4a4c447117d) (w 0x5b409249858262 0xbf417d85f8930f 0xbf613a834a85f7 0x14fa4c4c0e908d1))) (q (q (w 0xbd4190453f812e 0x263609e82391317 0x2c24c1c62d1305 0x24409540b184c2) (w 0x14f4342882e931f 0xd7c22c499192c6 0x19ec41488c09327 0xdfc29e89631322)) (q (w 0x230622184548cf7 0xaa44b1c5df0a35 0x11e614984789323 0x15124cac0a90195) (w 0x265e2fe854d0a22 0x1b424ccc09b0289 0x69e10b81a712d2 0x1834082844b08ed))))) (q (q (q (q (w 0x266e221847692d3 0x14ee2e8853b0ba9 0x1bd24cec50d0a69 0x267e38a86f58ea2) (w 0x268602d805d0595 0x268e2d185a50d7d 0x7724d2c5110a85 0x17dc46c82c904be)) (q (w 0x4ac01b82b2934f 0x26ae21385089353 0x186c32f49ad895a 0x1f6c3f38870935f) (w 0x26c626b850690e3 0x140a470c0ff11c1 0xdcc2a449b3893e 0xc8c43049b58b42))) (q (q (w 0x26e601c8458936f 0xb1a4ddc0a904d1 0x4bc17f49bd83b2 0x26fe254865485ff) (w 0x21324e0c35f0a39 0x97411b49c38c9e 0x27163048548846f 0x150a34cc6990021)) (q (w 0x186c31e49c78c06 0x272e05481609393 0x7724e6c0a70195 0x19ac16385b30b56) (w 0xccc19649cf8c0e 0x27460dd82b2865b 0xb2a131c263058d 0x274e149885f04be)))) (q (q (q (w 0x217a4eac60b1379 0x254c15949d78c16 0x21ee26a887a92a7 0x217a4ecc5e908a5) (w 0x10e406649db865a 0x277e286853693bb 0x276a48dc9d31235 0x2ac20749db8c0e)) (q (w 0x10cc2aa83a093c3 0x62c0c782b293c7 0x279e254845293cb 0x27a62c883650a45) (w 0x278a4f5c61b0cc1 0x243c37b49e3870e 0x3e4447490f8766 0xcbc33649ed8526))) (q (q (w 0x19c24f7c927044e 0x6fa337c66f0bca 0x219a338c03b047e 0x15c0584867807a) (w 0x19c60c586708163 0xe3a318c5830c61 0xd74289438f86b2 0x7760c681dc8a27)) (q (w 0x6fa2cfc57d0b3d 0x62c0de41bf8316 0x7060c581c0837b 0x18420e1c18b0385) (w 0xb4c4f649f18bfe 0x8de0c5823693db 0x16324f9c6850c2d 0x15d42c5458d8aea))))))) (q (q (q (q (q (q (w 0x72e0c281ca8b17 0xa420e6c1850399 0xd4c2204291830e 0xde61a883788883) (w 0x68a1bdc35106f5 0x15dc2d441a38306 0xd861a783608b53 0x143a2d3c5770b4d)) (q (w 0x60c0d2450f8af2 0x238e3df88e2834b 0x14fa4fac2d51185 0xb64456453f82f2) (w 0x24863058920915b 0xfd24d3c5e9134d 0x15dc4d143f58992 0x24fe305893e9347))) (q (q (w 0x4234ac6950021 0x1a4c008468d8d1a 0x1a4e36882168023 0x85a368c6d3042d) (w 0x1b8414842178dae 0x1b5e37182908da7 0xa4236fc6df0521 0x1c1c1d942918dca)) (q (w 0x1b8e38483b28dc3 0xeca372c70d0765 0x1c441d947078e1e 0x1c2639084408767) (w 0x143a220c71f0881 0x1d3c35b450f8e66 0x1bf63a786fc8d6f 0x1d02386c74f0e55)))) (q (q (q (w 0x1d3c349470f8e9e 0x1b863a786e08d27 0x1cda361c7510d85 0x1d4434647118ea2) (w 0x1b463a886d08d1b 0x1b8a36fc7510dbd 0x1d4422046e38ea2 0x1a863a686a08883)) (q (w 0x1b12357c74d0d5d 0x1d3436546c58e9a 0x1bde3a686f68d97 0x1b4a380c74d0e01) (w 0x1d1c38c46d38e9a 0x463a380108e33 0x1b9210bc747042d 0x1cc435146e58e8e))) (q (q (w 0x1aa639886a88d47 0x1be2359c7310d65 0x1cc438146f98e62 0x1c6e398871a8e07) (w 0x1a5238fc7310e4d 0x1cc438346958e62 0x1aae37886aa8e0f 0x1a92367c6f10d9d)) (q (w 0x1bc435a46a58de2 0x1a9e37886a68d6b 0x8a378c8050045 0xd6c01143bb8776) (w 0xd5e1ab802286b7 0x8a390c7990045 0xd3401147279006 0xd661ac8022869b))))) (q (q (q (q (w 0x8a1aec35d0045 0xf0401143b7876e 0x1cae3e280228783 0x8a398c7f90045) (w 0x20440114733901a 0x1d063f880228e6f 0x8a3a3c7fd0045 0x1fd4011474d8ef6)) (q (w 0x1d463ed80228e9f 0xf12011c75f0045 0x1e741e240218042 0x6600c83c48ebf) (w 0x1d7a00ec01d0789 0x1ed437843c58f6a 0x144e0c885128de3 0x1c9a390c1810e41))) (q (q (w 0x1e6c1a647278f66 0xd760c8835c869b 0x1caa287c1890a1d 0x1ea4398472b8f22) (w 0x1cce3dd87328e63 0x1d0239bc7bf0e6d 0x1eb43a347418f42 0x1d363b9874c8e8f)) (q (w 0x1d423a7c7a50e9d 0x1d5c01147518f2a 0x1d5e49082c48047 0x26423afc5df0551) (w 0x641ad477b8336 0x21bc2d88799803a 0x1614294479d888e 0x115424885f30c8a)))) (q (q (q (w 0x66c28f47c588b2 0x66c45c82a48fb7 0x1e7426c87988fe3 0x111c222857d0b2a) (w 0x1e66254845310ee 0xd6a3cec07b13c5 0x114c22c844706d2 0xa2c48347f58952)) (q (w 0xa9c0cc87f9851a 0xd9c1d147fd8556 0x6fa401c4330ac2 0x20161598953006e) (w 0x6400e80211011 0x3d41ab480d9092 0x258c152481181fa 0x21be30585449093))) (q (q (w 0x914328487783aa 0x10cc2b783a09173 0x8bc1e886be9243 0x264628d851d0aea) (w 0xa4c4fbc1af0565 0x136421084fe93f3 0x114c223835693f7 0x155c43649fd88b2)) (q (w 0xd7c28c49ff8b56 0x280e0ea85429403 0x1b40f84a058b56 0x282625b8650940f) (w 0xd2a505c35f08ad 0x19c40a24a0d8602 0x146c2eb863c941f 0x284e0c9851c9423)))))) (q (q (q (q (q (w 0x241e0e381c9120d 0x7a250ac6250cd9 0x12fc46b4a17838a 0x286614a82fe91af) (w 0x286e0c2818303d1 0x189c27084491229 0x112c08180dc922b 0x1af214bc12d052e)) (q (w 0x1942008c0f10022 0x85c3744a1d8c52 0x110c45f4a1f8622 0x146c0ce83609443) (w 0x1c8c24c4a238a32 0x8d450f4a258dc2 0x21a61be8868944f 0x1cda514c4b31135))) (q (q (w 0x28ae4288019003a 0x28b604b80830199 0x3124e6c0771399 0x20ea517c0a70136) (w 0x146c3d34a318a36 0x23aa519c1830312 0x13a44754a358216 0x227251bc60d0216)) (q (w 0x18fc425489d8212 0x22d251cc5750af6 0x15ec31e4a3b8922 0x231e08488c6947b) (w 0x147c51fc06b06c1 0x139c2394a4183e2 0x1cc40848385003a 0x115425184b506d2)))) (q (q (q (w 0xa5c41a844308a6 0x291630f86409487 0x291e51689cd1011 0x292612782510cc1) (w 0x10dc51689cd0e65 0xa4c15a4a4b852e 0x46c02581ec949b 0x292c3b64a4f80ce)) (q (w 0x1632525c16302ce 0xf34528c6e10e6a 0x2942529c575045e 0x28845254a518aea) (w 0x29561178a509497 0x292a52bc0310a3d 0x1b843894a4b84d6 0xd545114a598832))) (q (q (w 0x106438a86f50dc6 0x18241c1847094b7 0x297e117858c94bb 0xc41b086990df5) (w 0x1ab40734a61869e 0x15e45114a638d12 0x1bd43888a5f14b6 0x26ea37ac4190e2a)) (q (w 0xcd450a47118662 0x288e3068a349377 0x146a358c6b101cd 0x1b4c36a4a358af2) (w 0x12ec5114a5b85da 0x292e52584f71447 0x28f2532c19d03d9 0x16842e84a3d8aea))))) (q (q (q (q (w 0xce43438a678cc2 0x186c32b863304d6 0x186c476863d0b0a 0x29a627d841109de) (w 0x1624535c22d0c89 0x29be1828a4494db 0x18f236fc6df0bc5 0x29c62c383c9128a)) (q (w 0x1b64539c71b0831 0x13ec53883ed147a 0x267c20c4a7594de 0x62428e8361133f) (w 0x9b453a80050306 0x13ec53883ed14da 0x145c2f14a6d82d2 0x292c13a8a6c8a2f))) (q (q (w 0x29b60c98a4c9497 0x292c53bc16909ed 0x29e602685369497 0x29ee128824d1339) (w 0x14ca53ec50d0a35 0xd8253fc3f107ee 0x12c53c4a818df6 0x674018851c94f3)) (q (w 0x2a161e483609507 0x1462543c5ab0ba5 0x67452b4a898a1a 0xeac1d3841894af) (w 0xf3c1e9851e874f 0x2a361e98a549517 0x1cfa358c2170d61 0x297e2ba8a5f0db6)))) (q (q (q (w 0x2a3e2bd85770cbd 0xc041a283250d61 0x46c08e80d1149a 0x64c0c181e5033a) (w 0x5a4138826d053a 0xc9446b46b1951e 0x24da546ca5f151a 0x2a3428d8a7d0bae)) (q (w 0x297c28d4a8d951e 0x199432f83250bae 0x2a361e58a8d07de 0x2a4619286230cc5) (w 0x1ac627c86b11519 0x29e2546c3830a81 0x13a43394a938a1a 0x2a5e21b839c952b))) (q (q (w 0x131427c83ef0cbd 0x28d62ba8a349533 0x8b62c4822d0c7d 0x145a54dc3250689) (w 0x251431f45178c6a 0x25160ec89468c6b 0xd5a54ec0d114c5 0x28ec5254a9f807e)) (q (w 0x1624488822c9497 0x2a8e01781ec9543 0x64010801d0e61 0x290e5258a42954b) (w 0x19ca525c22f14d5 0x29b40f44a6b8b56 0x286c50f4aa784a6 0x2aa61a4834b05d2)))))))) (q (q (q (q (q (q (q (w 0x29040e686cf0df5 0x7a45458a4f14fa 0xd2c5548197046a 0x67403581f09483) (w 0x29b653681f0949f 0x2932554c44308ad 0xc8c3314a0f941e 0x2a7e0c58a9e9557)) (q (w 0xc041868aa70da1 0x286c1a5834914de 0x106438a8a43147a 0x13ec27b83ed14e2) (w 0x3c238ac06d1476 0x29bc12986d50d76 0x12c51e8a1b0692 0x46c08e80d103de))) (q (q (w 0x1c5435dc1f1032e 0x267a38aca3b1486 0x289a4cfca850792 0x7a451a851f04a6) (w 0x287a513c2e91436 0x106426783a9064e 0x1ba43868719074e 0x289c0cb83110dce)) (q (w 0x267c17483ed1436 0xd241808a6d00da 0xfb4527829d0696 0x290c188c4fb09ee) (w 0xb8a267c7151476 0x133a171c31b0b2e 0x109406444cf82d2 0x16844a046e78156)))) (q (q (q (w 0x1c3633a88888dd3 0xd6238ac1c5059d 0x11c400e88898042 0x128c25a887f10d2) (w 0x181441a87a90886 0x22d424884f70976 0x69a4a0c4cf02d2 0x1ac0e281e90462)) (q (w 0xa4c0858a6d059e 0x250441d83270c1a 0xc041a4832305d2 0x290c14e81690696) (w 0x69e26787a71066 0x133e383873d0b15 0x1cc24a0c74b0b4d 0x5bc21b8a2d139a))) (q (q (w 0x142c5008456933f 0xc143494a018be6 0xd842eb86f30c7e 0x1ac0f2851f0a36) (w 0x2932513c27104da 0x289c0f68193128a 0x16145008543038a 0x206c2aa85ab0b9e)) (q (w 0x9ac40c879f0f42 0x251613a8761086e 0x2984513c19d0a39 0x47453c80d1153a) (w 0x243a521c50d0236 0x277c4ce836107e6 0x1ac0f281e30a3a 0x251440b850d1486))))) (q (q (q (q (w 0x20643f7879f053a 0x15542d5854283c7 0x29f40f48817038a 0x18ec5268a010326) (w 0x124c0f1834b0602 0xc8c4af41e3892a 0xc5418085b3068a 0x78c40f870d0cea)) (q (w 0xc520f1c7a11036 0x1c3433a89050b66 0x9b41388a74921f 0x29d24a2c4f704ea) (w 0xc04186806d154e 0x25141a583490d76 0x12ec487881f0d77 0x206c30381e309ee))) (q (q (w 0x2a6a0f1c79f0f42 0x9c436c490f860a 0xc9c35f494584da 0xd2c500c349061a) (w 0x2a64383890f128a 0x290e30d84950926 0x1ac6138826d0d61 0x64c536c31d1499)) (q (w 0x13145124a759516 0x1ac652186b108fe 0x1ac41a483271481 0xa74521881f14ea) (w 0x1ac640c87ef0f3e 0x2802520c3270691 0x23b45378a7114d2 0xfb440c87ef0f3e)))) (q (q (q (w 0x205427b84bf09f6 0x7642a14a01834e 0x293418a8a438b5e 0x143440b860b0aaa) (w 0x147c28c81930a16 0x9d452986f50792 0x12fc500881f0622 0x1ac427b84fb07da)) (q (w 0x1e8440d81e31042 0x78e0d388150fde 0xc4627b879f0d75 0x1e8440d832d1429) (w 0x19d417186070cea 0x13dc25d8311103e 0x69c40a81e30922 0x280425b881e8623))) (q (q (w 0x78c24883111042 0x743a041a7834e 0x78e40d80210032 0x291a0d3c169034d) (w 0x161c322431182de 0x1ac637683288a17 0x231a35dc5ed0ce5 0xcb433646ed8c1a)) (q (w 0x1bd6312867505c6 0x1142463ca910d7d 0x143428e4a018bde 0x294e3a485a6948f) (w 0x297231ec3cd0c79 0x168432f4a5d8886 0x1074214880c94d3 0x10940b780c694eb)))))) (q (q (q (q (q (w 0x124427b4a9b8156 0x2ab62d0899c954f 0x2abe26284bf0e15 0x2ac62d6837f0a8d) (w 0x28ae42880211455 0xaba559c41509f5 0x2222157c18f0316 0x322444c37d070a)) (q (w 0x110c43f4ab584fa 0x2ae6186834a956f 0x2aee1be84e708e1 0xd5a55ec0770741) (w 0x40c22a8363078a 0x2adc238847709c2 0xf1255fc4431576 0x22d41b183590946))) (q (q (w 0x2aec55b8abf08aa 0x10dc04183a0957f 0x2b0e21b83a09583 0x16042894ac580ee) (w 0x110c1c984548a27 0x12262448630958f 0x2492564c1090e6d 0x2740a24acb8b62)) (q (w 0x16542598878959b 0x9f405480c8959f 0x16cc19b866a95a3 0x2b561af8a4695a7) (w 0xac24dec3311379 0x15ac0d34ad7928e 0x69c16a86010c2a 0x17ec33c861095b3)))) (q (q (q (w 0x2b7653d834895b7 0xde253fca7f09f1 0x1841024adf809e 0xfbc1f5853295c3) (w 0x267253fca7f15c7 0xd40644ae58b52 0x16ac2e740358196 0x9cc1a54ae78aae)) (q (w 0x2bae26f847095d3 0x68a576c1030e61 0x15542a04aef8466 0x155c5024af18b56) (w 0x2bce2d08534940b 0x150a57ac5d90c81 0x17ec32b85410cf6 0x199c17c86308cf7))) (q (q (w 0x199e1b381be85f3 0x2bde26d841b0a0d 0x1caa57cc60712bd 0x193257dc0f301ee) (w 0x12ec2324afd8d06 0x2c06254845895ff 0x1152581c58f0c99 0x2c164d480390bee)) (q (w 0x2252321c5870c85 0x14c093489581f6 0x75c1624b078596 0x2c2e03f812a9613) (w 0x11da586c0730e55 0x1ec1ad4b0f91b2 0x3dc03f872a9623 0x1440954b1381e6))))) (q (q (q (q (w 0xda43334b15824a 0xacc4a981be8ccf 0x2c6604d80cc962f 0x150a58dc44508ad) (w 0x149258ec5410a7a 0x157c3094b1f8a22 0x98e13382629643 0x2c8e08081070e55)) (q (w 0x265a592c66708b1 0x1640ee499783b6 0xfd61fa83fa80b3 0xaca1fdc36708a1) (w 0x4344cd4b27964a 0x52c0a7813c9337 0x124c25e84f69653 0xc34525834a9657))) (q (q (w 0x2cb628885f89497 0x19ba597c169022d 0xda422c4b318b66 0x2cd621c85049667) (w 0x180c5354b378d06 0x2ce603f812294d7 0x26261a983511311 0x16dc59dc37f0a81)) (q (w 0x16ac3344b3d8c06 0xd4447d46698c06 0x110c43e4b3f86a6 0x2a363048a8c90fb) (w 0x2d061a9835108d1 0x2d0e22c80390245 0x2d162d884d90cdd 0x58246dc67d11b5)))) (q (q (q (w 0x182423b44038806 0xd541a78918968f 0x2d2e1b384549693 0x1f125a6c2410379) (w 0x24409347c586ce 0x224e3048892969f 0x19ba5a8c9df0ff5 0x1fba5a9c5b109d6)) (q (w 0x110c5a54b559442 0x2d661b3852a96af 0x11da5adc62515a5 0x11d2202c475080a) (w 0x5cc4744b5d8bfe 0x2d862b58ada96bf 0x1fca2acc55912c1 0xf7c22a4b63967e))) (q (q (w 0xc2c1524b6588a6 0x2da613a834896cf 0x258244ac4431129 0x6ec4b649618a9a) (w 0x2db626b87ee96d7 0x11c25b7c1770a0d 0x16c23a4b718886 0x2dce2ff844308e2)) (q (w 0x140a5bac6850c21 0xd442324b7782e2 0x12ec27f4b7986a6 0x2df626d84fe96f7) (w 0xac25bfc3670a45 0x115422c85f70c96 0x2e0607488bc8c97 0xe8a5c1c4431451))))))) (q (q (q (q (q (q (w 0x17bc3284b85883a 0x5b407b8122970f 0x2e2e273889c9713 0x14125a0cb410fdd) (w 0xd9c22c4b8d8956 0x2e462238452971f 0x2d2a5c9c4431125 0x136c2804b95888e)) (q (w 0x12ec2328b6c972f 0x19325b6c35306a2 0xf641ee84510bde 0xf760b8850087b3) (w 0x18525ccc4dd16dd 0xf6c1ec455b8ab6 0x2e6e048880487b3 0x2e76218809d0199))) (q (q (w 0x17325adc67516b5 0x3fc4754b9f8b6a 0x2d342914ba18c1a 0xd325a6c5f30a4e) (w 0x2e8e043807b172a 0x11a25d2c4330745 0xd4c1a88ba31702 0x203a5c0c8c10fde)) (q (w 0x4925d1c4c313da 0x3f45834ba782ea 0x2ea619a82ce960f 0x2d0607480ff1681) (w 0x19325d5c60d059d 0x2eb6312858f0cea 0x2d425d7c2550b51 0x1f0c5a8c1c503aa)))) (q (q (q (w 0x3a43ec8b49111a 0x1194234880f1746 0x22361a9835111f6 0x1f0a5d1cb810fee) (w 0xb5c3ec8bb19692 0x2e043fb8ba305a6 0x2e8c46087ee9747 0x2ece04883a29747)) (q (w 0x2e043fb80911761 0x1f0c18587f09763 0x2e8c44a87f2976b 0x12a422848958c1a) (w 0x12a433b8878976f 0x1f0c16b88829773 0x2e8c3f98bb11692 0x1fbc4c48b810fee))) (q (q (w 0x7541654883912a 0xb4c50982b2912b 0x1fdc44187d90526 0x220e1aa834f1702) (w 0xacc01f8811174d 0x262614988830f36 0x1f6247cc60111f1 0xd3c16982d7176a)) (q (w 0x2d461a88b509427 0x2e06191826b0685 0x64c5a882c50406 0x80e1aa834f0a3a) (w 0x80a5d1c5f50595 0x284c5a487c30ade 0x22344c487f28407 0x1f6448d860d0fde))))) (q (q (q (q (w 0x284c400879b0406 0xc2c46187d88407 0x80e50982030602 0x220c10183670fed) (w 0x2d2416b87c28407 0xd9c1cb87f70252 0x12a444181750a02 0x4a6101880b16da)) (q (w 0x1f621cbc2d31311 0xb12094c3970252 0x2d243e182d716a2 0xcd444183670fee) (w 0x203c47d8b54872f 0x1fcc1a98351072e 0x80e101880b0252 0x246c47d860d0fdd))) (q (q (w 0xb4c4a989db101e 0x1fcc10187d90526 0x20043cd83510252 0x49a094cb4106a6) (w 0x1b2c0e642039736 0x220e11f81bc872f 0x2ea2446c60712dd 0xb4415848c38c0e)) (q (w 0xb440d889129313 0x276e041839a9227 0x19f41da84211595 0x284e1978a18876b) (w 0x9f41138927128e 0x182c1634a198506 0x101c02a838e9597 0x15025a0c3990746)))) (q (q (q (w 0x11fc1d94b518c06 0x182c48e4b5587a6 0x16ac3018546923b 0x6f601f81bc8a8f) (w 0x14cc29b82550395 0x278620f89e096db 0x6400e80210e99 0x109c00e4b9b8f0e)) (q (w 0xcb457c4ba98836 0x2ec6178822695f3 0x2ed6328864d048a 0xa9a5ddc0f90589) (w 0x112457547f98ff2 0x129c44d4aeb8c0a 0x2efe1f5837a977b 0x1e4c0c1818716cd))) (q (q (w 0x2f0e2b586149783 0x1c825e2c2d50c02 0xb544554bc7820e 0x23b25e5c5531793) (w 0x2f3e22b8bcd8922 0x168c370843d06f1 0x1bf43d585350a6e 0x161c1b086f30aaa)) (q (w 0x178c3d38a330a3a 0x140c381850ac2 0x1e5c0c481830012 0x22c25e8c61b0f5e) (w 0x1c3c2d448b1821a 0x26741b083750de6 0x1eac28e858713be 0x15842aa87a71466)))))) (q (q (q (q (q (w 0x6240c18005030a 0x2b1c4b4420f841e 0x1c3c37687208e1f 0x2f44107879f0886) (w 0x2adc107879e8e1f 0xb2a107cbd10e1e 0xb44467470f8216 0x2b1e10787b91467)) (q (w 0xb4c10788cf0f71 0x2bcc3d54bd18ee2 0x19d42aa82e315f2 0x6243d88181030a) (w 0x1062171c20f0f72 0x1cf43d5871b14fe 0x5a427c858d0aaa 0x7b4036820b0312))) (q (q (w 0x130c1e88183030a 0x1e9c0d3851d0a36 0x2f4417187bd0ac2 0x6240c18ac70f1e) (w 0x17420d3c20f178a 0x15542c287ab15e6 0x6142b087a70a36 0x10cc34181890306)) (q (w 0x83c3dc8a1b04d6 0x1e3a0d3c1a70f46 0x27e20d3c1a7158e 0x182c4de420b85a2) (w 0xb8e4fb8720841f 0x73c390c3310589 0x27064e08456937b 0x23b42f184910876)))) (q (q (q (w 0x61c18a87b90c36 0x6240c187b10302 0x4045e341818602 0x6040e78331058a) (w 0xa4c15882b3035e 0x60648987a705a2 0x223c080810705c5 0xb4414981810f7a)) (q (w 0x19cc25d84668303 0x1ec60ec89a485c7 0xd12489c5850a35 0xc8c0908163122e) (w 0x7b4030829310be 0x6043c78183030a 0x2b0c3aa49a585a6 0x1eac29b837304ea))) (q (q (w 0x69c0c489a50c16 0x6140f680611436 0x3e40c0878f0306 0x269644b84668f57) (w 0xd7c1b3851d0f4d 0x10dc0c481830746 0x1b43aa8061034e 0x6140f687ab0ee2)) (q (w 0x6060c0878f0306 0x4720c2caa70ca5 0x12a432641a780da 0x1dc62fb82b28eab) (w 0x257a3c7c5f311e9 0x194a3d3c5ab0c06 0x1b9438447ab8602 0x186c261865e8e13))))) (q (q (q (q (w 0x111c096869a93ef 0x286e0c08bc093f3 0x185233dc5ab0cf5 0x2352563c60105b2) (w 0x61c15448d58602 0x2bce0c087930306 0x2652504c3011411 0x2440914bc184f2)) (q (w 0x12a45c389e6978b 0x28242f788be970f 0x61c1528a1b0f72 0x28260c087930306) (w 0x1ee25e3c3ff0a11 0x2f465048a1b0d06 0x61c21e86210bc5 0x3bc46f41898312))) (q (q (w 0x2427c8bd38676 0x12625eac4c3001a 0x2f4c27b4bd78796 0x130c0c48bd517ae) (w 0x1adc39486750f7a 0xa9407186ad0d6a 0x28245e887a315e6 0x340048005030e)) (q (w 0x1e4c50d87b90306 0x130c53b40058302 0x365e887a28013 0x23ea35bc0050012) (w 0x1e8e54c83eb0bb2 0x2f5c1e587230dc2 0x130c0c4816909f2 0x1450d87af0f2e)))) (q (q (q (w 0x182c3d840058d6e 0x16002800c8313 0x1942006c29905fd 0xa9418084b70cea) (w 0x61c00287bd0c4a 0x1e4c50d87b90306 0x26d44d240058302 0xb1c07485f508d6)) (q (w 0x606261860b058a 0x19ea0c1c1690695 0x28843cf41878aa6 0x1650d87b9000a) (w 0x143a094c1290ef1 0x110c5ae42ff86aa 0x19ee33a87a68a1f 0x2c7235bc67d13f5))) (q (q (w 0x180c50247798bfa 0x1e5e306899a8f27 0x2d523cfc60d1161 0xefc1da47a78aea) (w 0x1e6633e8798876b 0x2da237ac6070de9 0x8ac55047af82ca 0x1ee64a98b268f63)) (q (w 0x1daa3dec3cb14e1 0x2462458c7d3011e 0x21d445d49198a1a 0x1bdc1b048bb896e) (w 0x684154499b8e16 0x72403381ec936b 0x281633e8b3493f7 0x184e30082d90c25))))))))) (q (q (q (q (q (q (q (q (w 0x11a230bc2d50c2d 0x184a504c43f01d6 0x181c4dd46138ada 0x286e41a8aa49377) (w 0xac2538c6070bf1 0x34453042dd85ba 0x29de002811d0236 0x81a550c0eb08cd)) (q (w 0x133203cc07903a6 0x203c42786e30e5a 0x1464119858c899b 0x84011472d8a3a) (w 0x2a963b4801d0032 0x194a579cbc70a05 0xa4c4c44b1d8962 0x2cd60b28ae8964f))) (q (q (w 0x4fc13282431761 0x90e0ae88a5027a 0x197a132c36913b5 0xdea4edc621098e) (w 0x132435f4b558e0a 0x625aec005098e 0x26ea5d8c42f0846 0x17cc22b4bc78cee)) (q (w 0x13e41e584f697a3 0x2f4e33f86108797 0x1449b4bd58bfe 0x268e00289a2926f) (w 0x241a3fec0050ff9 0x144c84907800a 0x1a2600286889323 0x1a62346c0050d19)))) (q (q (q (w 0x143474699800a 0x1a5600286948d1f 0x1b6a36cc0050db1 0x1436a46db800a) (w 0x1a4e00286928dab 0x85a368c0050da1 0x140084217800a 0x231e00288c68023)) (q (w 0x296a35fc0050d7d 0x144a24a5b800a 0x287e0028a1e928b 0x298a530c00514c1) (w 0x1454e4a63800a 0x297e0028a5e953b 0x2b1a002c0050ff1 0x19fc30945678ace))) (q (q (w 0x2f5c37287248ff3 0x2f6634a86d88dcb 0x2f6e52c82730d7d 0x246428d83d10b19) (w 0x1a725eec19b0a1a 0x2f7e038869d8d12 0x2f860d286950d8d 0x2f8e36a86cb0395)) (q (w 0x8400c801d0e9d 0x10a42e54be59052 0x1a641d94be78b2a 0x2fae2528b9a97d3) (w 0x41423a4bed8972 0x512225c44b0c1a 0xaa20a4c1430292 0x17c43264bef8336))))) (q (q (q (q (w 0x91c122814497e3 0x7460c681d0848f 0x1c8e3708723092d 0xa94153802f17c1) (w 0x227e346889e97c3 0xa92358c2170d61 0xb4449e4bf3833e 0x130425e870a97eb)) (q (w 0x2fe612885a697ef 0x22525fdc32d0ce5 0x160c32748958c16 0x153c5bf4bfd8afa) (w 0x1bca5ffc5810afa 0x182c5014c018d26 0x1c2c380837a9807 0x301e0cd8a1a980b))) (q (q (w 0x1bc2604cbfd1099 0x2dfa605c0f501fa 0x148a5bfc5810afa 0x15f43aa4c0d8ac2) (w 0x15f44df47558b06 0xb1c02c82c8981f 0x304608582c480b3 0x160c221860d0bf1)) (q (w 0x298a609c2930b02 0x2b643f34c15887e 0x2d5634c8b54982f 0x1524345c68b059d) (w 0x216c4264c198c16 0x15fc2c08a029837 0x15f42c1864c9407 0x14940de8522983b)))) (q (q (q (w 0x16042be821f037b 0x7ce0f98524983f 0x2132610c43f0bc5 0x172a611c4910ca6) (w 0x1de441486850872 0x30962c0857d0afe 0x1194613c43b0bf1 0x140425d84d71036)) (q (w 0xd2c32081630922 0x186c13585810b06 0x16042c18c269853 0x30ae2558500984f) (w 0x5f461384650976 0x87c143843906e6 0xe0c40d4c2d8446 0x150c15c8c2d185f))) (q (q (w 0x30a215cc57f0b02 0x30a61b98293122e 0x1194616c43b08a5 0x190424885010976) (w 0x5dc61487e70616 0x186c15c83831036 0x19f44288683109a 0x15fc2be84390b96)) (q (w 0xdcc111821f050e 0x182c2a042b98c16 0xae4614c57f0b02 0x160c25d896e8573) (w 0xa4c613496f8afe 0x307c41a4c318fce 0x30ce16987e70336 0x2d7a61ac3831851)))))) (q (q (q (q (q (w 0x160c0c24c3781f2 0x9ac50681690afa 0x130c61b878702d2 0x1a1c111821f050e) (w 0x30d440d84370b96 0x20a42be857f10a2 0x87c1438c250572 0x66c61841858446)) (q (w 0x11945ff883503d2 0x150c0e2837312de 0x30bc2bf85810c06 0x1f441358c29030a) (w 0xae616982b2830b 0xb4c58b4a0d8526 0xc2c6044bff8526 0x15540c24c098602))) (q (q (w 0x16042bf8c02830b 0xc2c58e884c9807 0x160c1a18301184b 0x160c1858c1a9853) (w 0x1f9a60dc3010afa 0x110c5db4c25984a 0x30c646c8474985f 0x6160c285551805)) (q (w 0x2f8c5f9c30917e5 0x30d614287689807 0x1f9a61bc82902d6 0xb7461cc84d0616) (w 0x160c0b28787163a 0xd2418085eb0afa 0x218461142dd84d6 0x20a461b84c309ee)))) (q (q (q (w 0x15f42c1830105ba 0x30d41a1860d1036 0xb5c5dd42dd84d6 0x308e0b28c349777) (w 0xd2c1918bbb0f0e 0x12440044c3584d6 0x213458e86531052 0xc042be85830616)) (q (w 0x2c744c487e6963b 0x2eec3c38c350602 0x183440d82dd0646 0x308c1a542dd8bd6) (w 0xb7430388509313 0x5a45dd878685bb 0x1e1c60d8988963b 0x2626191826b1776))) (q (q (w 0x2eee25886830ca9 0x9ac2be89891851 0x9ac60d83429313 0x306c58e834a9847) (w 0x26244148c230646 0xa4c163498984d6 0xb745c082d1163b 0x68a16ec9890fce)) (q (w 0xc045934b81805e 0xb764c487e705ba 0x262611882350a35 0x1b6a611c2590d7d) (w 0x20a2614c3030612 0x130c4aa4c358d0a 0xa2c146890692ab 0x20a4495884c9877))))) (q (q (q (q (w 0x1f9c13586850cfe 0xb6c16a87870c22 0x24ae30086150c02 0xd5a61ec1690691) (w 0xe645608969158a 0x112e26b844a9583 0x247c1c283690de1 0x2b041c2844b0de2)) (q (w 0x87c14384390f6a 0x112e16e88290446 0x20c1c783690739 0x1ed60c283bf0026) (w 0x20d448c89f90fcd 0x61441f835f16fe 0xe3c37881010732 0x1ed63da8185077e))) (q (q (w 0xc8c526813502b1 0x246425d87e70cc6 0x199c25588350a02 0x31c5d2835f16fe) (w 0x1ed40838077014e 0x213430d844b02ee 0x20a421c85cb0d06 0x87c143857d0afe)) (q (w 0x20fc16e87d10446 0x10fc483444b830a 0x20042b988fb13be 0x29c083805e8f6b) (w 0x169436a4ac180ee 0x33c483868f133a 0xdcc56083770de2 0x14740cb819d0f6a)))) (q (q (q (w 0x2dfc1b488350a1a 0x87c14388010ae6 0x1f442618a910446 0x112c16e8185107e) (w 0x111c48647b586be 0x20c3c386f10012 0x10dc1ce8ac1011a 0xb74111821f050e)) (q (w 0x1ed640d87b50896 0x29c43283231205 0xdcc1c7805b11f6 0x206c27684c30f6a) (w 0x87c14383c3077e 0x61416e86570446 0xb9202dc44b09de 0xb143dac29311d2))) (q (q (w 0x23a43c349039756 0x240c191834902d2 0x24ac135810b02de 0x87c16e82870896) (w 0xb1202dc05b0446 0x172a225c7d11866 0x15f42bf84390cfa 0x1be34e806e9207)) (q (w 0x20d2225c0f90895 0x29645bf8ae30a1a 0x13e427b83cb0926 0x20fc400857302d2) (w 0x2d9c3f3469d830a 0xb1416782d30512 0x1a743c380f90896 0x181c19a86730976))))))) (q (q (q (q (q (q (w 0x10dc2e58675109a 0x2cc2be857f0b06 0x16c42889031052 0x88c10f82dd050e) (w 0x181c19a866a80b7 0xd2a16ec57f0b06 0x171c16e444b90ba 0x1b1436a469d80b6)) (q (w 0x12ac453485d8346 0x24ae2b5805a9207 0x30e2608c3231821 0x160c61882d30c9e) (w 0x30c6180860d0afa 0x30c425d88611385 0x26c441481690f0e 0x171c2be85830216))) (q (q (w 0xd240b1805b0b92 0x214413583430602 0x1ed416749b18d3a 0xc8c608810b02de) (w 0x88c10f82871362 0x30da3dac60d1256 0x15f42c18293184a 0xd241a1870f0602)) (q (w 0x9ac3da82011822 0xd0a3dac60d00b6 0x9ac1628323122e 0xdc01f839a922f) (w 0xe3c37882b30b92 0x6141df81070202 0x245e48b87b500b6 0x20a24d8c097018d)))) (q (q (q (w 0x119c25d84c316de 0x12ec5c649c381d2 0x20a45fe884d10c2 0xd0c0b181690602) (w 0x270c16783230692 0x171c143826b184e 0x88c10f82010b92 0x206c48b82d30f0e)) (q (w 0x1a74428805b0f6a 0x240e0bb890296df 0x88c10f85c7050e 0xc040a24bfd80b6) (w 0x5841a58491017a 0x20a427681690012 0xaf41608bfd02de 0xb4c143878716de))) (q (q (w 0x88c10f89170402 0x16c13583c3077e 0x1ed440d869d10a2 0x115c1b88834817b) (w 0x1784152819b0956 0x41c08089c30de2 0xa143e882e5058a 0x5a40b288290ed2)) (q (w 0x30241a1834b0646 0x17243f3826b0bd2 0x1ed440d869d10a2 0x16c2e387871256) (w 0x245e10082e4857b 0x21340b48c0f1051 0xd241a183010616 0xaf448b82c70646))))) (q (q (q (q (w 0x2f43f3826b0f0e 0xaf602d85c71256 0x13b40b080bf0245 0x1a743da83c3077e) (w 0x23b442643c382c6 0xf0c28484910952 0xd2c0b183430646 0xa1c34e885104d6)) (q (w 0xd0c19182c50402 0x172415e80f91812 0x9ac111821f0b8e 0x2f602d80bd0fce) (w 0xa940cd85611069 0x171c14987e71812 0x2f4144805b0fa2 0x77202dc05b0ade))) (q (q (w 0x1e5a05ec05303f2 0x7ca0fcc1dd00ba 0x16c2c0857d03f6 0xd2c31d8a1e83e7) (w 0x130c0b480091522 0x20a2100c26b0ae6 0x2ffc3c382011206 0x65c28c87e70b4a)) (q (w 0x20d42868919133a 0xe841af83670b8e 0xa1c21b80bd0736 0x77402e8013043e) (w 0x7a411181f91036 0x1f44135805b038a 0x2b12100c185107e 0x181c19a866b0b8e)))) (q (q (q (w 0x15fc2c1820110a2 0x77402e821f050e 0x176111818500b6 0x7144ef83731241) (w 0x20fc02d8223017a 0x1740f98835030a 0x16a436d874a8403 0xd24174898904b2)) (q (w 0x15cc3b4816b0696 0x26741f9850d04d6 0x20d4100882913be 0x61441f805d03e6) (w 0x174142805b038a 0x294418283468403 0x11fc1e9865d1346 0x146427d84f90466))) (q (q (w 0xe841af84110a3a 0x9ac400816b073e 0x168c2868223017a 0xa143b489df06e6) (w 0x16c0e281fb133a 0x20fc10081f3106a 0x20a20fdc05d030a 0x277c1b981fb1242)) (q (w 0x71402e81f3106a 0x20fc111805b017a 0x2004528405b830a 0x15fc02d85cc80bb) (w 0x186c31f40bd8afa 0x7ce33f80bc830b 0x1b320fdc96f09f1 0x8060758b6d0d2a)))))) (q (q (q (q (q (w 0x1e1a143c6790179 0x104442888f912aa 0x15fc02d82870b9e 0x259c47642bd8afa) (w 0xf0e24989a2868f 0xaf440d8443068d 0x21345e487e70616 0x30d414381f310a2)) (q (w 0x64c15540bd817a 0x2f62b580bc83e7 0x206a143c56f0b99 0x3a425d84c308e6) (w 0x1b40b3811b09f2 0xe5421b87d10ed2 0x174420885cd0ade 0xaf602d857d0afe))) (q (q (w 0x26d21a3cc131035 0x2bbc28c439581c2 0x29c37844ed8a3a 0xa2c15245c7819e) (w 0x1a7607484668b93 0x1e5e26285a30cbd 0x1ac23dac0311539 0x299453149038516)) (q (w 0x135c2804917838a 0x1a4c39a49218956 0x255639188ec9257 0x26d60cb827103e1) (w 0x1434549846316d9 0x146406f8aee9387 0x18c1b086990a3a 0x270c08d8117004e)))) (q (q (q (w 0x1b3437b88b51036 0x1c1c1d9870b0d8e 0x2dfc41a850d14fe 0x13e42488493092a) (w 0x5a4400857309f6 0x20fc3018a029387 0x20a434387691386 0x173c2088433086e)) (q (w 0x15f42bf81df0ade 0x270e05e863300b6 0xd2418281c70651 0x9d4036834b03de) (w 0x298451386989407 0x46c08e80d11526 0x1a62513c50d1002 0x1ac03380cb0b8e))) (q (q (w 0x171e02d880100c2 0x171c2b08a271069 0x10dc0b785cf145a 0xecc3778a030ed2) (w 0x22d440d84c10e0e 0x13e42488493092a 0x15f42b9857f09f6 0x195c0b4805b1002)) (q (w 0x2a4c53b89188ddf 0x230a501c1690236 0x280c3f38293122e 0x4740748a9301a2) (w 0x20d40b488010236 0x12f41858c16922f 0x187424984f70c82 0x29fc48b806d14b2))))) (q (q (q (q (w 0x158441a850d0f7a 0x15fc37784110b9e 0x16c400857d0ae6 0x10440fd491782d2) (w 0x20fc30185550b9e 0x13bc0b48687122e 0x18cc02d857d0afe 0x7ee4e187d1017a)) (q (w 0x1a54483894503dd 0x34454188010ae6 0x46c08e89b51526 0x30441a249178a1a) (w 0x1f9c172830b1407 0x2f411181f91826 0xa6c080897e944f 0x994378897f888e))) (q (q (w 0x5dc06580a7071e 0x1840368769144e 0x16c1df890f122e 0x9963c3883f0fa2) (w 0x7ba1dfc1631241 0x119c23281150a62 0x18fc2c387230902 0xcf419d85a311da)) (q (w 0x140425d88610cbe 0x186c40085730956 0x20a41df881b02c6 0x7241bb89de822b) (w 0x1f4408a82648393 0x20d43c3883f1052 0x173c42885610aaa 0x7ec41484330cfa)))) (q (q (q (w 0x16c2be857f1386 0x10e43b441158f0e 0x7ee0b481651052 0x20a437782bd10a1) (w 0x17342aa8433107e 0x15f42bf85d10822 0x15bc3e8426580b6 0x15fc08a85cd04ca)) (q (w 0x4563c3805b0afa 0x1c740b78a2d0b8d 0x245c03687690832 0x130c54884f90796) (w 0x158441a850d14fe 0x16c2e78555107e 0x9960b4857d0afe 0xb940fc8c1b1405))) (q (q (w 0x99440d8ad90fce 0x15fc2e785610aaa 0x1f4402d857d0446 0x20a40b4867510a2) (w 0x2f408a884d0d06 0xf5451241f98f0e 0x131413a806d0176 0x13ec27c876908fe)) (q (w 0x15cc0fc8411086e 0x19d442887d11002 0x2134341882902d2 0x174205dc787022a) (w 0x15f42bf80bb0866 0x124460e41f980b6 0x7ec0fc882909f6 0x15fc05d85d10822)))))))) (q (q (q (q (q (q (q (w 0x21343c3805b0afa 0x15cc51240bb822a 0x7e6262847f1002 0xf4c5bf8a891069) (w 0x2a3441f81f9079e 0x13ec27c84c31036 0x15fc2b785cf0822 0x214402d85810afa)) (q (w 0x1a0c41481690cea 0x45405d8287109a 0x1e1c02d857d0afe 0x4560e282c68177) (w 0x1afa0fcc0d3022d 0x15f45dc41fb861a 0x3ac076869884cb 0x187c183863e850f))) (q (q (w 0xefe168885e857b 0x25ba16ec2dd10a1 0xf5626188510c0e 0x131619383250db1) (w 0x160605d82d30249 0x16022e3c6830ea9 0x160605d80f902ea 0x7bc0cc8195120d)) (q (w 0x666400857303e2 0x2ea2e3c5c71099 0x171c41446ef82ea 0x28e05181448b8f) (w 0x20fc38ec60b059d 0xc940f78199038a 0x1da20ccc3430646 0x1840cc827516be)))) (q (q (q (w 0x1bc4067829b0246 0x1f9c0ba80f90616 0x6663e880bb0b02 0x87c09180730145) (w 0x66424880bb0772 0x5d407c830b11da 0x2ec16b85810fce 0xc2c47684911686)) (q (w 0x16043f3817501f2 0x2ec07c8ba70176 0x87c11286330642 0x28e41485c70b02) (w 0x1bc40ccc0731711 0x514096803d10ce 0x87c2558459027e 0x10e429d43b98176))) (q (q (w 0x77413a87690cfa 0x88c030805303de 0x1f440e2805b0afa 0x14ee33e85d08447) (w 0x2ec09382230595 0x5ec4d442238c0e 0x2ec16982231816 0x2d3c05d42238526)) (q (w 0x2140bd812a8b03 0xb4c11185811816 0x12ac22c42238176 0x28c11188508b03) (w 0x1bbc1dc42239052 0x89410f82650642 0x88c05188511052 0xb4c2b082028147))))) (q (q (q (q (w 0x87e05d80f90526 0x10dc27c816b0ed1 0x1744111c0a30822 0x99611185ce844b) (w 0x16c2be857f043e 0x87e05188510986 0x7c4146803100dd 0xcec19e82a50556)) (q (w 0x2ec087880102d6 0x9c452f406f8146 0xc9c0378c1b0696 0x29f41e881c91522) (w 0x158441a89190336 0x88c2e78555107e 0x15f42bf805b0986 0xc2402e406f8146))) (q (q (w 0x257446b8859054a 0x29f41e8806f10ca 0x20fc41a819b1232 0x88c2e785550ac2) (w 0x130c02d857d0afe 0x1f9c42886330146 0x89202ec7d1043e 0x15f42bf805d0d0e)) (q (w 0x214426184ef00b6 0x14d202ec0bd0146 0x15bc132406f8bae 0x2f602d857d0afe) (w 0x214402e80a30986 0x1b5435780e280bb 0x21cc018889e843f 0x246415282ab051a)))) (q (q (q (w 0x20fc41a81c90336 0x88c2e785550ac2 0x16c400857d0afe 0x28c1ea80bb021e) (w 0x1f4433a884d0616 0x27b43f3865705ba 0xf5405e805d0176 0x1254559405b8146)) (q (w 0x1a2435680e280bb 0x94c12c8534817b 0x89614b86f08447 0x1c52132c05b068d) (w 0xb7615281e90512 0x74c3788085024d 0xb5c16482c50536 0x20d42b08c1e824f))) (q (q (w 0x1f4413287e70336 0x13e41e58a72868f 0xcf413a89451532 0xd1c15282dd0bb6) (w 0x3fc2b988511522 0x16c40d860d0176 0x9943f380a30646 0x15fc2c18a950fa2)) (q (w 0xc8c02d881b0c1a 0x183405d80ff024e 0x49e191805b1036 0x206c05d80ff11d1) (w 0x5ac3b4816300b6 0x49e09380a3068a 0x1da401c80730449 0x13dc0b1816b0246)))))) (q (q (q (q (q (w 0x2ec46088b50922 0x1f9c051805b1036 0x16c40d80bb01f6 0x2da2051c1271836) (w 0x12ec5d0412782d6 0x28c05d805b1036 0x19c076811880b7 0x12402781ee8147)) (q (w 0x13745e340bb86f6 0x1a641bb846883df 0x9840ee4225850e 0xcd4132c16100ae) (w 0x178a16ec1711186 0x120c2f143478dae 0xb7626e82dc8773 0x11941eac3f3135d))) (q (q (w 0x29c1c745738992 0x10261ce80cb0812 0x28122bec1770a11 0xfc405d457f89ba) (w 0x19f433740bb88d2 0xcd433d4583866a 0x1b5e2c4863e8b8f 0x1bbe0ec85af1195)) (q (w 0x18fa378c04f03d9 0x14c448547158c3e 0x1da644787ec8eab 0x1fac3ef81ef0fd9) (w 0xa4634a82908f0f 0x1f46184819f0555 0xe6236bc30d0dad 0x20062aa87e78866)))) (q (q (q (w 0x233a40dc07b0e65 0xe5c36a482985a6 0x20d60ed8544872f 0x179430c8aab0591) (w 0x21360138aa2907f 0x2146013802f03e1 0x21662bd85790bc5 0xaaa2a3c5550a8d)) (q (w 0x1632433c1950612 0x66c3bd82ab046a 0x23a6053805e919f 0x188e31182e90cc5) (w 0x152c2d5851116a1 0x208c0f7883a920f 0x5ee0bd88a6922f 0x14aa490c607059d))) (q (q (w 0x17224b7c58f0ac2 0x95c05245c9860e 0x95e1458944814b 0x5ea4d4c6751375) (w 0x124378417b8962 0x12c02281ec8de3 0x1ce2025c6f108d2 0xec44146f18d1e)) (q (w 0x63c0c682c69107 0x1eae3d582a69387 0x1f7a37ac6f5109d 0x1ecc37a4a038d06) (w 0x27b43bf46f580b6 0x289e2f68522940b 0x2996288854b0a45 0x1d5a113c05b044d))))) (q (q (q (q (w 0x16c49f475780b6 0x246e02d891a927f 0xc5a348c05b0d21 0x16c4a3431780b6) (w 0x249602d8924928f 0xcb211bc05b046d 0x16c18a432d80b6 0x27be02d89ee862b)) (q (w 0x7200cc05b0031 0x16c010401d80b6 0x2a0e02d8ad68043 0x2ed2444c05b1111) (w 0x16c57c4a8d80b6 0x286602d8a18952b 0x2ec2551c05b1751 0x16c1214ab380b6))) (q (q (w 0x2b5e02d8bfa8487 0x212a02dc05b03a1 0x34444f41d1947a 0x3cc3994aef8252) (w 0x1f7c502882e95f3 0x2d0e00c8750940b 0x1c425a7c1070589 0x76413e8b698b5e)) (q (w 0x2dfe010873296df 0x64010801d0e8d 0x2e9e1b984689713 0x2d0e010801d1685) (w 0x158c0d685930a49 0x64010872a9753 0x2cc619b8b309763 0x1025daca7916d9)))) (q (q (q (w 0x176c1524bb9812e 0x6400e8b7e978f 0xc0c18486d896ff 0x2fee5e386409793) (w 0x1caa5fec3090d7d 0x48c5518c09810e 0x9e40624c0b8a02 0x4f40a2814d062e)) (q (w 0x2a40624279812e 0x3046031811a981f 0x304e13d8281044d 0x89a60bc56f040a) (w 0x4fc04d8c1b825e 0x89a60ec317028a 0x2db2195c3310656 0x4b41214c1f8a1a))) (q (q (w 0x10cc2b785d28487 0x309614d88948ba7 0x155c2d582810b99 0x2ec600e8bb0984f) (w 0x2d3a618c2931129 0x3cc1214c3383a6 0x404083874e8487 0x90e00f8242986b)) (q (w 0xc545fa81a90655 0x19845fc834297eb 0x1a0c2108504986f 0xcac49982269873) (w 0x31065248342987f 0x2c0c2b1858f144d 0x41c0808808944f 0x184e34286129887))))))) (q (q (q (q (q (q (w 0x256a2adc6010ab5 0x16bc2a141ad835a 0x108c217880c92b7 0x89c4938a12988b) (w 0x311e26d880c9427 0x28ba624c4e31019 0x1a0c5814a2f80ea 0x163c2b185249897)) (q (w 0x313e2ce8226989b 0x89a628c0f30e61 0xac415b82950352 0xade13f8a2e852b) (w 0x2d72079c0f30ea1 0x12bc0104a2f8b12 0x16ec33944af893e 0x314e2588b768b77))) (q (q (w 0x31562c883650a55 0x2d0a624c4eb1891 0x3102256c49d095a 0x3dc57c4c41864e) (w 0xe8c1fe838e95f3 0xdac2954c57873e 0x10621b5c5690366 0x26841ac4c5982d6)) (q (w 0x316e02385369343 0x317608081070e65 0x24ca495c92b0b15 0xcc4167432f865e) (w 0x317e098813c9267 0x31861bb837517d1 0x692631c0ab0195 0x319615382a90612)))) (q (q (q (w 0xd22633c6950989 0xcdc4af4c6984de 0x25924afc6030b72 0x256c1134c6b80d2) (w 0xcac16785f50532 0x17ac06e4c6d8c16 0x165c27589ee98df 0xc5c328864f17da)) (q (w 0x27be3b9862515a6 0x1f6a5f6c18b1899 0x146a626c6550b0a 0x102c50a4c718336) (w 0x24d2639c6250cd6 0x59c0d3493582ce 0x31d618082aa834f 0x235615588d50ef5))) (q (q (w 0x234a63bc5ad1195 0x16e42a148d38122 0x7ae0e281ea98f3 0x31da63dc289041d) (w 0x165c6134c7786fe 0x89c02d8c78984f 0xd942cd405b8c06 0x31e613d85ce8b37)) (q (w 0x31f62d585ad1455 0x195463fc597044d 0x19442f686291486 0x320e0ec83169903) (w 0x17362cb82390b99 0x2cea4cac27d1329 0x341134b3b8b5a 0xc7c2d98a94801b))))) (q (q (q (q (w 0x12943294c85862e 0xc944d144a58c4e 0x2c7a4d1c6630cbe 0x106c5be4b1f8a96) (w 0x321e195875696fb 0x472644c41309f1 0x2f22645c06d02ca 0x18a46274c8d8d2a)) (q (w 0x1674195800c989f 0x138c5d8400d8ca6 0xe401b8526991f 0x324e033811a9923) (w 0x12b428189ad10e1 0x257c18b44ad95ee 0xa2c35f495f8ca2 0x19446278654935b))) (q (q (w 0x7644994af7862e 0x16e62dc81889267 0xa92627c58514f9 0x182c4994195832a) (w 0x30c61688c309267 0x31da62ac56118a9 0xb5c03c4c778aaa 0x5ee341817a80f3)) (q (w 0x2fb22bfc1770afd 0x182c5214bed8322 0x2cee2aa8b3a9487 0x2b5a52fc22f14bd) (w 0x4a444f4ad78c0e 0x2d561a88b54913f 0xa52509c9471425 0x19d46424295855e)))) (q (q (q (w 0x32164f2891a855f 0x3182602c3511809 0x17c441f4c6186a2 0x27be33a89ee907f) (w 0x302a49bca8f126d 0x5c13c4bc5978a 0x302e2fb845284f3 0x3215bc16f056d)) (q (w 0x5bc13c400d862e 0x3256340855884f3 0x325e269849d09fd 0x31fa64cc18d0629) (w 0xc5c32886550c52 0x18a40d6822698ff 0x172a006c00d0bda 0x25c62145cb9682))) (q (q (w 0x17942f882ce9683 0x311e2698c469937 0xe82598cb3118fd 0x272c61f43a180f6) (w 0x4c40ae49cb8656 0x1b40b2811a993b 0x9c43118a1e993f 0x5a461e834504da)) (q (w 0x46c030839c9943 0x13ac19b85ba9947 0x5c462385048b77 0x329e33f8558994b) (w 0x193a14ac3150529 0x16ac19685970b9a 0x173631286750cf6 0x2e5a327cc971435)))))) (q (q (q (q (q (w 0x17d41644ca98836 0x309c1964cab8bce 0x1e4a613c6750cf6 0x1992613cc270322) (w 0x17d42d082cf0646 0xdcc07485451196 0x130c30588fb08ce 0x32be0838736995b)) (q (w 0xc5618a8a1d044d 0x6443df85ab138d 0x641ae49c7831a 0x194250ec01d0042) (w 0x13245aa4cb18bda 0x17d414c805a9967 0x3ce07b80f2996b 0x32de42a894b0c21))) (q (q (w 0x31fc2de8a010ca5 0x32e618b84f70922 0x32ee30584b71901 0x16f425283631019) (w 0xc5c59d85411972 0xdcc47d4cb98cfe 0x290c18b8cbb1972 0x32e626181690c16)) (q (w 0xb9442d8597190d 0xc5a65eccbb0cfe 0x3a41b98cbd0dde 0x17b4261846711f6) (w 0x2f4c41546ef9972 0x1f4c5f788369973 0x7646564cbd8fd2 0x173465b8cbb062e)))) (q (q (q (w 0x1eda65dc6330c16 0x1e2265fc55517a6 0x32fc65d4bd397a6 0x32f265dc5550c16) (w 0x182c65d85e10c22 0x31d46404cbb8aaa 0x1f4c41b84a90336 0x32ec65c8c950fd2)) (q (w 0x31d62aa860b197e 0x173465b86ef17a5 0x1a0c65c8633197e 0x173663a85550c16) (w 0x19fc2e685e11979 0xc0c52f45cd98ea 0x197c54c88fe8ddf 0x2dbc63f48ff90ca))) (q (q (w 0x4725b7c763096e 0x66c46a4bd382d2 0x31d614682a891ab 0x45a64ac4c50691) (w 0x6840024cb781d6 0xc9c65cc7d10556 0x2efc24084649977 0x119a5dfc7030e0e)) (q (w 0x2efc2408cbd81da 0x13141a24cbf8e0e 0x73602381cc9983 0x148c12086471649) (w 0x9061b388f50c22 0x191e288854f1121 0x83a448c3671601 0x191c2e64cc38bee))))) (q (q (q (q (w 0x331603b88e88b9b 0x2b060ed83871581 0xaaa64ac9451929 0xf12663c34b03ca) (w 0x15546408b3b0b2a 0x189c32a8cb10c16 0x130c41f4cc98ca2 0x189445c88789997)) (q (w 0x1d443bd87309173 0x182c60582c8999b 0x2512667c60f05ca 0x30f434a8cd18606) (w 0x1da4427880f068a 0xcd419185f11996 0xc5c2cb865299a7 0x6341654cd5990e))) (q (q (w 0x334c66a4cd7831e 0x47403580a3199e 0x321c10c84b701d6 0x3a4172860b19ae) (w 0x333e2e6860f022e 0x321c10c85f119a9 0x332c66a4cd98f22 0x336444787d719b7)) (q (w 0x12dc3c88c870432 0xb94667811701d2 0x13e2667c5cd0c1e 0x330c22b4cd98f46) (w 0x25c0a28369062e 0x76c1c38cc49987 0x333e0b48cce998b 0xaac58f819b0f01)))) (q (q (q (w 0x165c3298301047a 0x9b41f788c6963f 0xc8c1a488d70cca 0xf2c2488b1f0eae) (w 0x130c66584f709f2 0x219c3c281290f1a 0x12ec55388b88eaf 0x189433d8669065a)) (q (w 0x1d5c58fc6750ee6 0xc7c0a247578eea 0x337604d84b71997 0x58c0b58c870ea6) (w 0x308a3abc7730eae 0x269421e886507e6 0x2a441e5846708d6 0x2c7c3c64c238986))) (q (q (w 0x2c7e3c281291846 0xc0418b8c7b054d 0x1d3425b8097028a 0x5ac08381010ea6) (w 0x1d5c0748b1f02c6 0x1ddc3b982e510ce 0x227a3abc60f0eea 0x333c3ab489f8096)) (q (w 0x10d42be47578b9a 0x15f6417876f0952 0x17c41658597127d 0x194432a893f8bde) (w 0x331c180860b1962 0x47407482e5096e 0x165c4df4b1f8c1e 0xd145f888989847)))))))))) (q (q (q (q (q (w 0x12a46118301048a 0x335c58f87c9190e 0x183c30582e501d2 0x1a0c33a882e9133) (w 0x1a541818c94963f 0x209c3f98867198e 0x3ac0358b1f0d06 0x219e44c811d01da)) (q (w 0x226443386830f91 0x12b2433c5cd0eae 0x1b43ad81771406 0x219c3e087df023a) (w 0x208a256c1170eae 0x12dc10c88d515ee 0x219e3058cd7190e 0x26fc658893f0ca1))) (q (q (w 0xb2a44cc4a90c16 0xc0415382891906 0x182c66b88671132 0x332a433c60f05ca) (w 0x337464348998136 0x183c1728cd70ec6 0x59449fc6830c16 0x12b43ab886702c6)) (q (w 0x1d6a57bc5cd01d2 0x5942548c871132 0x3a466b8af70fbe 0x173430782e50eae) (w 0x2bde30584ad02c6 0x1d8c61a84b71985 0x22446664bf18f4a 0x83c1238227002e)))) (q (q (q (w 0x19442c285f10c52 0x11a2123c4a9137e 0x178414688731966 0x15f41238301054e) (w 0x14b4083810103de 0xb943ab886717e2 0x1b405184ad02c6 0x183c57b811900d6)) (q (w 0x335c64342478b9a 0x58c49f457d8c16 0x274603486780da 0x53c43981410552) (w 0x10d428084bb09a6 0x5c3fa414f9952 0x12a4448814f0046 0xfc45aa414f80da))) (q (q (w 0x1784146887308d2 0x41c080814e8553 0x2fc415482a70602 0xb943ab824710ce) (w 0x1b405184ad02c6 0x14b457b811900d6 0x28a20a7c5cd0c1e 0x12ec43884670876)) (q (w 0x1d6c25484350a02 0x464036814f0fbe 0x12b40b1875715ee 0x1e4444c8c86829f) (w 0x2acc06342478952 0x18409e8131029a 0x3a45918119012e 0x5942548759048e))))) (q (q (q (w 0xb943ab814f0f92 0x12b40b185cd0c1e 0x91e0558160829f 0x255c3a742a989b6) (w 0x153c47a44ad9302 0xffc06548678a22 0x1e0244cc0ab02c2 0x83c11348919122)) (q (w 0x18a43bd87810b3a 0x26fc32885850be2 0x167625487730eea 0x1dfc155819b1121) (w 0x53c3ba87770eae 0xc04341859c8ef7 0x1ddc30782e50ef6 0x17340a787570efe))) (q (w 0x167616c855a829f 0x23722e6c25d044d 0x1d5e0ea8c6d0866 0x52e453814b16ed) (w 0xa9c54c832717f9 0x17842ec843d10ca 0x130c6568a910796 0xef7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,572010485164728345),(6,76473118411320769157341346),(8,3173137230899041058820),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(26,7674638256168252850309),(37,391858250309730311),(44,74357424264358696855126184),(45,631419546256495266526410383522),(46,563003284902903825),(55,67627347927078),(60,1044928033289609351),(81,391835709247488007),(82,1216014784571498502),(88,113260906021007),(93,807167736727741344533778341910),(94,2435078315666797805572),(121,810732055700734004),(138,1107989974287269927),(147,53330475032593),(148,548888),(153,1126021967399051411),(164,122610311987340),(165,140752589652119),(167,76473081297127651217694740),(189,16980385945),(192,69822476674246443893792855),(193,53330340872217),(194,69827377856572),(195,140204444541154),(196,1071984270167023791),(202,270245118056177705),(204,10268844167),(209,10773132750418941878276),(210,10773348923201055662084),(211,436871705521192977),(214,9335097462319832473769),(222,71335183677961894102401192),(223,1026915284316102788),(224,1026919682362613892),(225,1026919682631049348),(228,463926292795170823),(229,1324083581899038726),(230,1324114368627269641),(232,16912310364),(238,1035923583082487942),(241,981902380337037398),(245,752127528801697800),(247,17114833121),(249,90713736257556),(252,229701174859841555),(253,2535563670948496279326199804018734),(256,17115798337294675199987862034934972420),(257,8412544059460740653206),(261,12148088965),(263,127005942497455),(267,1806001728584532012),(271,262460819450183656762079592452),(273,56631426015279),(274,1012666085185398941849200246788),(275,102266259734690),(278,563017030409003053),(283,105015844151461),(285,1153052362061512877),(288,76473745677187069708615848),(289,999920074293977235),(291,8191286718314249896081),(299,14905446622258300067881),(305,1108016912322150575),(306,69521425837986203972141206),(316,76472675419209087388287109),(323,15089828501747556081668),(328,19949416080169151068422148),(330,9334881263145949929634),(331,14429888659),(340,8301967182756507205777),(343,140204712632482),(347,95119098388615),(348,99517749035161),(350,68726724976693),(354,104465954029718),(358,101167217877125),(366,9408875429213171417238),(368,833250051756556328),(369,631424986976139899957829845014),(380,1157563659545428159),(381,1108009767241474203),(382,32988100558865),(383,224307217989731),(392,9150521906049252991096),(394,77380587498728999716487330),(395,139100905914530),(405,12819202210),(406,140200551743650),(407,1148539963320828054),(419,120897083408414749952999442),(422,80273342496835),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(432,178125984538628),(437,129757741392005),(444,1468220762757849094),(445,1468229558850871302),(455,1035945575865442438),(458,454892702778204165),(459,32040297616812779986280454),(464,1044949476048052359),(467,184724061036560),(473,15053020595190753755202),(474,9408974512256620175567),(475,923326993851793540),(476,441403896880578610),(477,932334193106534532),(479,1107989974085869718),(480,986377388634980484),(481,21104030009139818081447655068085469228),(482,119860593524899),(485,53332622811168),(490,572025878461669447),(492,140754468610253),(494,123709958095056),(496,9445804950007913750725),(506,38387453479846891496267846),(508,968383332164452484),(509,15369732306),(513,8191295734861366821014),(514,1108003719927685270),(516,4706088545150464891001834642219144),(544,1769964137351897106),(549,1139548160516292640),(569,122060220711062),(572,135802303979671),(580,1144052860663341242),(582,9371954918370892693659),(594,139104060399804),(598,554663635456625597887691145312),(599,123709890871443),(610,1819524075560099884),(614,76771438557433324471173196),(615,269902968788186869195566759980),(630,88255311515560969450618884),(645,563005484933161020),(647,136904097587350),(649,15436906723),(651,37782953708079925550268453),(669,9408911464060658778288),(670,1121523314164293729),(671,936832844864536709),(675,140203236311206),(684,17181909223),(685,136904701313193),(691,16711983273),(697,572025877991931983),(702,127005942448278),(703,140202833838225),(704,1843396),(705,140203706294494),(709,1639370194458083372),(710,1639378441399271468),(717,1139538264443338957),(718,16711999657),(719,1135037413527748780),(723,1648378493358686254),(724,1648386740299874350),(732,1148545463832322223),(733,1148555360443424943),(739,17114833127),(740,68723436593188),(741,77379960363500629839708356),(742,860289795288826018),(745,1153052361591488681),(777,16711950505),(779,17181909173),(785,69825297096763),(792,1144052860663316666),(794,563009333827764284),(798,563017029805285453),(801,4612235513113438953532),(803,16980435173),(805,1157564205609975989),(807,633901773084934047934401052772),(819,108313439436965),(820,1153061709118496990),(823,1153061708313116862),(824,125355601207437),(829,140204712976574),(836,1751936540138848260),(837,74356280566222827522080855),(838,1769950938648330244),(839,1787965337157812228),(840,77380550686333686760472748),(841,1751958533056086060),(842,1823994134176776196),(843,3318039),(844,1842008532686258180),(845,945855437886111891),(846,83019436843090),(848,3252489),(849,3318025),(850,3350793),(851,3350797),(852,3318031),(853,3350799),(855,3252501),(856,4649056922773817245740),(857,3318037),(858,3350805),(859,140202833838287),(861,9408947493957323702462),(863,262470492037476332793191841836),(865,3219749),(866,3252517),(869,3252519),(871,3350823),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,68727664844845),(876,1819512527466643500),(877,1842030525603495980),(879,118781463224089148897263634),(880,14352044320389790793794),(881,14499618272979467206722),(882,307041169708493862060008505410),(883,932341890627543180),(884,131404458352762),(886,14430126215),(887,37480722140568683440119854),(888,1643850149081956356),(890,1139532763663155307),(891,3252549),(892,3318085),(894,3187015),(896,3252551),(897,3318087),(899,14942340130748496445506),(900,262470492332655769768214151186),(901,14610298737421724516418),(902,140204712886460),(903,1108003718182617254),(904,1071953480082833553),(906,68726724984891),(908,3285329),(909,3318097),(910,1040435979473961110),(911,3318109),(912,101166815166614),(913,32040076413534073967444034),(915,80273342496875),(917,756685010740740136),(918,13429788187546262011972),(920,1026900988382969956),(921,1134987379439861884),(923,1143994578694602878),(925,3285357),(928,963850593599782998),(931,1035908187637710950),(934,684627416702812184),(935,1008886589873487968),(936,810728206269186100),(938,33551491978487742350098473),(939,633901773232535031465207152790),(943,54429382639636),(948,6789212564924643917876),(952,116010826244260),(956,9187550532977523703905),(957,315820421328203646556110790078042390921236),(963,810717210481524788),(967,127558718480548),(969,140203236540585),(971,572024229798355023),(972,140204712927394),(974,127008693756039),(975,968375086901174407),(977,4685909891720273322016),(979,15053034108739421585474),(981,76473782525632611971645460),(983,34087612129297),(984,68726255132717),(986,2545947948336170573830),(988,990893085239427240),(990,68726255394893),(994,125905088258108),(1000,55528894341140),(1005,486444289657053225),(1011,127558449938628),(1016,454900949786730537),(1018,139103321735302),(1020,16980582569),(1022,2150098844208105591415721020260358),(1024,127008694124740),(1025,15369773192),(1026,8412544059460740776073),(1028,1116972980930379896),(1030,1117012568181407864),(1032,887298197302730884),(1037,9297848144166145523836),(1044,16980025497),(1050,9076843046387410583687),(1055,1130504671607119966),(1060,486444289120182308),(1062,22542538678277),(1064,26391030702085),(1068,7181320242),(1069,139105000063164),(1070,262460819671553603842240454660),(1071,1107989974287294614),(1072,69827377741886),(1073,95118830076058),(1074,69825297276990),(1075,15504023716),(1076,140202162667727),(1077,563003286044123168),(1078,1071984270166614182),(1079,1044962122311188646),(1080,1013432525396541492),(1081,51682885394454),(1082,2056412),(1083,1044962122311188649),(1084,1153061709319864540),(1085,1148541614467727510),(1086,17114521753),(1087,1720453),(1088,1067452076055625780),(1089,98967322140813),(1090,60480052568134),(1091,13540387581146570522690),(1092,8043748802220791185540),(1093,123705327009928),(1094,140204511707358),(1095,140200082030742),(1097,127008023134358),(1098,1040432680939102358),(1099,69826371108947),(1100,62568921720526574835605640),(1101,14765670605),(1102,14899929223),(1103,215426351327753424556980846596),(1104,135802304004277),(1105,1802445),(1106,999883789940473998),(1107,140752589652128),(1108,136905774579798),(1109,16712007864),(1110,2039977),(1111,1148549309102653602),(1112,1116968032187777040),(1113,103366442524819),(1114,1802455),(1115,1148522370933604502),(1116,1153061709319733421),(1117,17181941941),(1118,10268885128),(1119,2072786),(1120,1761476),(1121,140199679279254),(1122,101715093651496),(1123,2576128491365168170659189658861612),(1124,205),(1125,1071984270166769830),(1126,1071984270166769833),(1127,110016824832366882230444052),(1128,855785096015585430),(1129,1044936279962443929),(1130,77380587498685011130130452),(1131,69825498669118),(1132,116010826121366),(1133,140202833739929),(1134,9445872504002324045993),(1135,572008835561537558),(1136,118209849352345),(1137,1143998428126150782),(1138,9076816019291618558130),(1139,15570935944),(1140,7305658333200229924999),(1141,135254830145686),(1142,69827377725500),(1143,137997098647612),(1144,454896551270432809),(1145,628941247698974383220416757902),(1146,127558718603428),(1147,68725651243059),(1148,16712007833),(1149,572010484829143110),(1150,274854729019115366590001463342),(1151,172883715272960446481466885057711763374112),(1152,90712930852902),(1153,38085074311360362433593388),(1154,9445881522749001547998),(1155,140203236565190),(1156,68727664902197),(1157,454892702644117542),(1158,14094467165),(1159,69827377455136),(1160,67627213692964),(1161,130298906689572),(1162,16980336855),(1163,1139536058506838112),(1164,463926291520200745),(1165,1107986675550929046),(1166,1126026915603955899),(1167,1044949475913769093),(1168,1148522370530853014),(1169,563003283896442905),(1170,77380550686333686760734924),(1171,1148555905367113890),(1172,68723033899040),(1173,32947139744644019507281964),(1174,10805075984),(1175,11878760480),(1176,83015275585544),(1177,127005539819670),(1178,436871705521209361),(1179,4686022489958167199788),(1180,83015275585556),(1181,563017029805252677),(1182,103366442524836),(1184,1837529677708247086),(1185,16711590052),(1186,1819512527466668073),(1187,103915996954786),(1188,2072723),(1189,141303955308668),(1190,1126021967399051474),(1191,140202498285778),(1192,936845489248239752),(1193,101167217918125),(1194,2576175536713659888926703575646268),(1195,990895282853126277),(1196,136901815607460),(1197,9076843046387410395302),(1198,69825297104947),(1199,77380661434362019234676898),(1200,140754200355045),(1201,59380406312996),(1202,238708374114467845),(1203,1720413),(1204,14430027923),(1205,136905708339381),(1206,1044961022799282309),(1207,139103590449316),(1208,120958896832659),(1209,7674638263316085088398),(1210,572010485164728352),(1211,7674624745369370738828),(1212,15369732229),(1213,9371909852130196578344),(1214,137455464104083),(1215,147),(1216,1228947),(1217,1148553160883421371),(1218,120960977436832),(1219,12349284502),(1220,55531914371117),(1221,1135011022027194523),(1222,76170444054393367708303500),(1223,101166412464281),(1224,2048766033420227578026672261546020),(1225,1802309),(1226,936844940499099784),(1227,1121523316177813639),(1228,990895283725664401),(1229,32039854985043497856811012),(1230,60480052568102),(1231,1026917481862799460),(1232,74356280539201229489848452),(1233,314473646016437503046470615084),(1234,572017632124526614),(1235,69521019982594984262156422),(1236,17114833118),(1237,1153045214430601376),(1238,2150158270771006118239079124811820),(1239,69827377872990),(1240,7674566190327676338309),(1241,1153045214564933792),(1242,55528357437448),(1243,105011884302430),(1244,14765072517),(1245,140754603188446),(1246,101166815191190),(1247,1153060608667295932),(1248,990907373521223716),(1249,135252682408099),(1250,8781690634858913120422),(1251,127558852305022),(1252,69827377856604),(1253,8191129076934129139857),(1254,936845490254913671),(1255,5192928283519737489893227177984134),(1256,1031425481885761669),(1257,1107986675551035542),(1258,1040435979876712623),(1259,1040435979876737174),(1260,2023644),(1261,69826371084375),(1262,8301827554674377588872),(1263,56631627399206),(1264,1071978770998018193),(1265,127008693616775),(1266,12349513891),(1267,16980386002),(1268,127558718603469),(1269,69827377872958),(1270,17114243225),(1271,1148557009710415896),(1272,140754200363223),(1273,16711950520),(1274,16711647413),(1275,572025879535558743),(1276,12147933331),(1277,463893304023654407),(1278,120957151789188),(1279,1148544910586355878),(1280,16846127300),(1281,1157564204535513140),(1282,1008875592206417944),(1283,216195324518277137),(1284,47833453633555),(1285,14765670469),(1286,12148048025),(1287,8412706192895818137760),(1288,563009333827960868),(1289,1148517422460141730),(1290,9445881522749001416894),(1291,91812442480676),(1292,1148517422661386385),(1293,1026940575633997924),(1294,124809201172684),(1295,37480611392548597437677612),(1296,2072791),(1297,1761375),(1298,37480611536681379444654146),(1299,9445872502353862099113),(1300,16980263117),(1301,1144034165945630846),(1302,936845490254913669),(1303,172884213794315999365151217887529065201710),(1304,9371972879435973804068),(1305,16980025513),(1306,7181475876),(1307,2089175),(1308,16912310332),(1309,1761373),(1310,8389484636),(1311,11953832471271372431369),(1312,69822209974304),(1313,127558852821167),(1314,68725651243067),(1315,56631627382820),(1316,69827176046639),(1317,68725651120160),(1318,12617949348),(1319,454889953395154949),(1320,37480722203628425615786028),(1321,1819515279198765102),(1322,37480722203628425615786033),(1323,486444287844851717),(1324,32039854998555396720312336),(1325,32038858743756181790359570),(1326,15503966423),(1327,4575283464424686755886),(1328,342311506240749574),(1329,2435204416456364179460),(1330,129757876101316),(1331,77379960255384546129690686),(1332,131400163344478),(1333,1148555359436914878),(1334,16980025508),(1335,8389361723),(1336,1148555359101272242),(1337,1824002384541089808),(1338,136354073288824),(1339,2804215865172004241414),(1340,56631425687559),(1341,56631627227183),(1342,59380540940324),(1343,463924644199129120),(1344,224305472905220),(1345,828761849185288354),(1346,178126320082948),(1347,9445881511203122577584),(1348,59380540940356),(1349,55531578957860),(1350,77380587633858430155210914),(1351,8523702366),(1352,8523595835),(1353,56631627014151),(1354,9445881522748464136354),(1355,1044943978355630216),(1356,572024229395554336),(1357,113809185407112),(1358,2435204417556077133828),(1359,108312969494662),(1360,423386199231766547),(1361,123709689569415),(1362,981897982155816976),(1363,121502545199136),(1364,14765711556),(1365,105011884277854),(1366,131398552559654),(1367,119688342092277903713206338),(1368,1108013067185807526),(1370,7674633752568625479820),(1371,1761413),(1372,68722698330144),(1373,135254360342735),(1374,1044949476047986823),(1375,1108003719927185542),(1376,15503335559),(1377,127556637565064),(1378,127556637565063),(1379,16712007849),(1380,9371914346387263750270),(1381,1040435979876712614),(1382,990904630581133457),(1383,140754603188429),(1384,936844940499099788),(1385,1153061709118619823),(1386,108308808376356),(1387,9408965508355497230498),(1388,8412530502476195242009),(1389,17114800360),(1390,463926291117498400),(1391,1468220762757849127),(1392,8560081976655523119113),(1393,56631426162767),(1394,110621361538171436483854374),(1395,9408902454111483855017),(1396,32988368994321),(1397,140202431144134),(1398,8412683654553561759844),(1399,108099036849946628),(1400,1148553160413692102),(1401,1153045214430617760),(1402,68725651431484),(1404,1134991228871409788),(1405,756688860172288040),(1406,1139548160517742812),(1407,122601385640006),(1408,16980385988),(1409,1153060609606852828),(1410,6789217058628868055173),(1411,1107986675349528711),(1412,855785096015429767),(1413,828750302635237509),(1414,50780529785106249844555816),(1415,9076766467048984592534),(1416,7785255666367503343748),(1417,6198795142532256833576),(1418,101165808427143),(1419,8412544059460740776068),(1420,7674638263316085088392),(1421,14765744324),(1422,1107989974287294630),(1423,141304223744096),(1424,1153058410315161784),(1425,92369111253032),(1426,120957823156389),(1427,12617949353),(1428,122610311684236),(1429,563003285842878496),(1430,9224480049372071608498),(1431,53327991848980),(1432,9445881522747390787746),(1433,1802373),(1434,32988368936977),(1435,9335065933273747423377),(1436,720660063086321797),(1437,135255434215631),(1438,1148545463832297679),(1439,69825498636355),(1440,1116975730447720568),(1441,981897982156111924),(1442,1153061707440578750),(1443,1040449725517054102),(1444,55529833930793),(1445,1876178),(1446,70126147096801536703266948),(1447,104465954029703),(1448,9408911461862038323398),(1449,140754602811582),(1450,3763487110841554223108),(1451,1876183),(1452,129757943210148),(1453,140204713099439),(1454,2576128491667288936085707345477676),(1455,10268885137),(1456,2089209),(1457,123153825849411),(1458,1720525),(1459,68723033915428),(1460,1040428282691240081),(1461,1044961022799421573),(1462,10847149439983603220486),(1463,77380587548292234311630864),(1464,135254830145734),(1465,136904097587335),(1466,136905708339425),(1467,140752589668572),(1468,6308945987),(1469,1153045214430625887),(1470,140752589652175),(1471,1135026966690889852),(1472,10773132750418941878293),(1473,16980304077),(1474,127557241962632),(1475,140754468741308),(1476,1035947774888738918),(1477,14430101639),(1478,1153045214564843680),(1479,1876188),(1480,1802387),(1481,15503909014),(1482,1876115),(1483,1013430876397756576),(1484,1153061707440586897),(1485,981897982155882520),(1486,923334691372802184),(1487,9445795942808591663279),(1488,14899929241),(1489,1108010315252285590),(1490,127558449922184),(1491,109407246106646),(1492,125909249401001),(1493,968378385436033174),(1494,140204712960220),(1495,1648386740299874343),(1496,981897982156013608),(1497,1044949475913965721),(1498,10847149439983603220503),(1499,139103322128580),(1500,882795696649994373),(1501,139104060448956),(1502,15101214925),(1503,551275048751903001356574278560723528859654),(1504,7674633757517434462344),(1505,16712122552),(1506,4564091872698032134110991810183208),(1507,67623992074276),(1508,1819512527668027438),(1509,16711999669),(1510,121504558719036),(1511,945863682411175996),(1512,15235514564),(1513,53327991832584),(1514,139104932921559),(1515,1567320846287716433),(1516,262463237744553761983627837444),(1517,2150158271677774314969489413120046),(1518,110016824841387825380556841),(1519,19948751844240868136501252),(1520,2028404386586195586886435954900998),(1521,32038674249289998237229062),(1522,1008926177124515936),(1523,1153060608801571021),(1524,262470492037476332790507159556),(1525,9335047910078071111704),(1526,139103590228131),(1527,454892702778335252),(1528,626467483609455259258175881232),(1529,55528894382125),(1530,9334912788343341523106),(1531,119687567288493311217205314),(1532,1648378493358686257),(1533,563000534983155748),(1535,1026920232118329476),(1536,1463728156904374316),(1537,2150185499406392676243147325759494),(1538,32040297760945562395926534),(1540,6198795139782940868648),(1541,1802419),(1542,129757741859012),(1543,6494042131851214160008),(1544,144128933447737351),(1545,102266461036706),(1546,26297199033400584453537796),(1547,6862949995027451101320),(1548,589329282504707858800415850583),(1549,95669055668379),(1550,9335043388883439190161),(1551,10847149441632870662150),(1552,549493036447842323),(1554,1040432680334966931),(1555,140204712976553),(1556,1842030525804879918),(1557,123709957996704),(1558,1802323),(1559,139103322169540),(1560,127005741097110),(1561,104465954054279),(1562,123155436830816),(1563,110621398517228526578942012),(1564,9335065933273747808416),(1565,2150190453584401461496005454520324),(1566,53330475089945),(1567,8191138089631076319382),(1568,69827176136751),(1569,136349576364152),(1570,9150598490336890331256),(1571,1117016417612955768),(1572,1148554259388268664),(1573,1139548160047980764),(1574,633901772789619450735701172265),(1575,130299040931876),(1576,8412404431376664789092),(1577,140754468741342),(1578,15369609380),(1579,8560325195776425787526),(1580,12396648911232129663009),(1581,463924642386616327),(1582,138548599619708),(1583,120960977207436),(1584,262474421489161483201370275844),(1585,7674777876553801015432),(1586,88255274419400942389723140),(1587,314468808947960346194156240900),(1588,34088014839825),(1589,238708374114541573),(1590,8560329676284295921814),(1591,1112504567017422995),(1592,486444291670319145),(1593,9445881522749001294014),(1594,29139474219027),(1595,15503843494),(1596,8781713156155114905769),(1598,1076487319165960318),(1599,1153060607593136290),(1600,633901773749048372430659616930),(1602,135252279730326),(1604,436900846203306001),(1605,22541666254865),(1606,262463237855265752722788368388),(1607,9408843893572164190248),(1608,1044961022799061125),(1609,184665178586136583),(1611,1153060607929049296),(1612,1139514621721690279),(1613,138001461330070),(1614,999919526551486614),(1615,22541666271249),(1616,2576173060833618229659902002143257),(1617,70125372275003635812999190),(1618,77380403053827703516528760),(1619,16980582631),(1620,123709823770784),(1621,124807321944214),(1622,70126220681077909587943506),(1623,1143997328278978686),(1626,77077581330112742876848290),(1627,391830761445163027),(1628,262473816140686350512724017158),(1629,2576128493479902843706461279911942),(1630,423386199231766535),(1631,551275048751903001356574278560723528859673),(1632,14905541226988136923168),(1634,127003660525703),(1636,1153060608331710652),(1640,14905446626656480796713),(1641,22929436907272731930147819401537055644594009587716),(1642,626473226265514988560958374038),(1643,135252279582870),(1644,4685909895568966672416),(1645,42041521148065642309917027256517795927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2727957,get4 s2727957 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2727957 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b82448c4b71991 0x24fe1a5811d04d6 0x594559c7a516dd 0xaac0c9893f02d2) (w 0x24e46364ae183aa 0x130c27c841111ba 0x1e543ef87ed02d2 0xc0461381d515c2)) (q (w 0x138c5a14ae19122 0x9bc52f851a95ef 0x31f461e876f078e 0x1cdc2a18323056e) (w 0x6ac2f68c9b0ebe 0x194c252883b0326 0xa042cb800d040a 0x1efc63689810432))) (q (q (w 0x12960ea860b0c66 0x2a3c65683530ef5 0x12dc252477b8986 0x18408b80e90606) (w 0x7540b4877b023a 0x7ce0f9893e894b 0x12960ea8169094a 0x186464d86e90a85)) (q (w 0x31b42cb86530bda 0x9e43b146e98c16 0x45c08c816500c2 0x12dc37480e9186a) (w 0x2c7c25287a503aa 0x2da208cc675094a 0x1e943b18317050a 0x64c49f816902ca)))) (q (q (q (w 0x75408c83010556 0x176421e88fe8233 0x5a426183cb195a 0x1f943ec87df0fda) (w 0x75429686750232 0x1a2a08cc14f15c2 0xc8c2d088cb10da 0x32b42ec88650cbe)) (q (w 0x224213cc60b0986 0x7540f983010d06 0x129625488a683e7 0x17661ae835910ed) (w 0x12960b186830949 0x1e543ab41f383e6 0x12a4341814b0d06 0x1245aa41f383e6))) (q (q (w 0x4640f9814e8eaf 0x7ce5e48cb88233 0x1dee193833b1971 0x4660a7855d0231) (w 0x2bf2448c02b0a39 0x232e2ca8a290bde 0xd14191814b059d 0x155c64083011816)) (q (w 0x75430587730d06 0x53c08c84a50952 0x7542ae82788297 0x23fe14582a6894b) (w 0x1dfc2528c270f19 0x46608c814f0296 0xc8c2a485f51595 0x269443283730b42))))) (q (q (q (q (w 0x52e305846708d6 0xc24155822b0695 0x152625b895e829f 0x318a49fc8670f01) (w 0x2e9c43b495f811e 0x17cc2294a298876 0x155c63f8a431597 0x2da63d28ae1896e)) (q (w 0x17c430c8a691831 0x29a630c8aab0bda 0x229a555c5ef07f5 0x2da45b7c4a902e2) (w 0x21260cd884896d3 0xd5a5d3c27503e1 0xdb41e2801d0042 0xd6c22b437186e2))) (q (q (w 0x301e0ec8c7e97fb 0x1b40b289310af9 0x12dc63f8ab30432 0xb945b787c90f4a) (w 0x75413c493196d2 0x2da625289309567 0x1944074831f0af9 0x301a0a5ca690296)) (q (w 0x5a41a24a69831a 0x130c534814a980f 0x24c45b482e5096e 0x1ba418f8c6c8297) (w 0x28a2374c1d50aae 0x30d41b4845717a2 0x1e942ab86e901d2 0xc7c25646e9896e)))) (q (q (q (w 0x5bc5f8857d198a 0x3232256c4b70ec6 0xd2c08d832701da 0x1b413a81650692) (w 0x1ba417287c9095a 0x38434187f3104e 0x12b60a5811901be 0x150c18b85bd0ca5)) (q (w 0x194e2f785f312b6 0x11ac4d283f30ead 0x130c06f80e10226 0x24c60748cda8dd3) (w 0x14b437481690236 0x9e40c681d9096e 0x12b425282e50aaa 0x5c461c44ad8232))) (q (q (w 0x28a621d84668dd3 0x29625b4c0ed1925 0x119c4d283f3087a 0x24c4261846b126a) (w 0xf2c191818103b2 0xb943e08ca109f2 0x130c0b484b7094a 0x1f94319814b1406)) (q (w 0x52e25687950fb2 0x12dc31384451299 0xfce21d88be8303 0x25120a5cca70295) (w 0x12b61a58345064a 0x15220f7c1ef0f7d 0x2dbc3d2882f0c4a 0x1d5a2a4c14b163e)))))) (q (q (q (q (q (w 0xfcc23384690982 0x194c45f43f38236 0x182c2ab81d515c2 0x194e25b85c70f7e) (w 0xb221f9c52d07e5 0x86466a85f119a6 0xfcc07480ed0afa 0x37c07082e502d2)) (q (w 0x1f5c25b87bf0c16 0x171c08c85490ca6 0x5a408d41198296 0x466653811887e7) (w 0x13ac259c4b31685 0x19a45698a8d09c6 0x18943ca86750cf6 0x4640a587ed0c06))) (q (q (w 0x128625084b28233 0xe601e8039018d 0x131c259c43d08cd 0x194e0b88ca88a93) (w 0x2c042228363003a 0x12a43b987f508a6 0x1fd608c877f0eaf 0x24fa05ec1290179)) (q (w 0x3072498c1930336 0x1945df493f82de 0xd2c0f384131792 0x13dc1e584f9064e) (w 0x1d4c0b5812704ea 0x4a429684b7127e 0x24c426187850ee6 0x7640e284a50eea)))) (q (q (q (w 0x4643bb855504f2 0x19608c878d0fea 0x2f4577843f08cd 0x1296534827883cf) (w 0x194301811913dd 0xb5c07a8c248233 0x24c605380c68feb 0x198c4ae86190f55)) (q (w 0x269618087f08f57 0x23c21f1c3e308ad 0x1614424496392c6 0x1936581864d1046) (w 0x208a424ca0b0fe1 0x27be2c2858f18e2 0x25024c9c9930fe1 0xa3453049418db6))) (q (q (w 0x15544e34a038556 0x17a42fb82c69417 0x2a362ee846494d3 0x270621d85dd1381) (w 0x22640ac848d02c1 0x22ec3f6448d8152 0x2b4e3a485a89133 0x6441e284450bf1)) (q (w 0x8e42e84ae1831e 0x22fa2e8c3ff0b2e 0x15ac3084aef8bd2 0x289c31383709603) (w 0x17bc3264a279606 0xd7c3ed464d9092 0x2fc62f7858508ae 0x193418086510caa))))) (q (q (q (q (w 0x177c4898afc8c9b 0x12a442488f10bde 0x2fc432848498336 0x12a44248301137e) (w 0x2a542e889049093 0x6022e8c5b10c0e 0x2dda482c7d709a2 0x2414424883b09a2)) (q (w 0x134433449058952 0x286c4248bb09227 0x2a5625486b6937f 0x2fc641d88490fad) (w 0x165448289bf152a 0x12a443c8bf0920b 0x27645ad4905920a 0x89a4ecc7a518fe))) (q (q (w 0x18a40d68c13173e 0x6b62b1858f0bda 0x1ba2314cc971455 0x289a374c4a909b6) (w 0x28a422b41ad835a 0x2a5621384fe944f 0x103a5adc3c506b5 0x22ec3ef4b9f815a)) (q (w 0x13ac2718a1a97e3 0x251402586949817 0x1784145828d0062 0x28d447887f10556) (w 0x22ec3e04c198336 0x2a4c2f08c02983b 0x309613683489847 0x2c42613c8bb0fc1)))) (q (q (q (w 0x318e2298123088e 0x13dc53084911899 0x16144b14c4d8796 0x66c32888790602) (w 0x29844d248798c4a 0x119c02580d1189a 0x13dc24888d51382 0x318a4b1c19b0796)) (q (w 0x204422c49a59666 0x323a408cb33134a 0x2b3c19a89bb16a6 0x5b44084a618fae) (w 0x318e43c87bf189b 0x246453e83d10e15 0x37c422804b0d1e 0x1e3403289c101c2))) (q (q (w 0x12dc43c88d518c6 0x2d2414e84c1097a 0x1e3246ac19b146a 0x5a425b887918c6) (w 0x21e653088d512c6 0x26ea46ac50d14fd 0x22ec3ca85d115ee 0x12dc56786250ca2)) (q (w 0x29f22e8c8791132 0xd2c65c8a5f0542 0xa7c62786548543 0x178c02682a10602) (w 0x10f431088fb08ce 0x18cc2868a7f0dca 0x13e45488a8f167e 0x195626183cb09ee))))))) (q (q (q (q (q (q (w 0x1f32252c5550949 0x31fc12584a50caa 0x20443ba46558f22 0x1e4432a816302d2) (w 0xcfc60c4655896e 0x226642881e690f3 0x22645f7877b12b9 0x21e448581f1008e)) (q (w 0x19540cd896302d2 0x19562618a8f167e 0xa443bdc06b1369 0x22444da487994b6) (w 0x35452d8291032e 0x12943f1850d0bc6 0x119c193804d1176 0x10f431088d711f6))) (q (q (w 0xf2c24887a30dca 0x2cfc31984f909ee 0x30742618a91151e 0x20443bb44a58caa) (w 0x5a425b88bb0f2a 0x174432a84a502c6 0x12dc1578650894b 0x174631284a50f52)) (q (w 0x1e0432ac4b71021 0x258e3d4816302d2 0x1d924ddc16d1349 0xc044cf834b04ea) (w 0x20fc162865104b6 0x3a44c089bb05ca 0x10f446b84670646 0x12443d186e518fe)))) (q (q (q (w 0xa7427b84f90796 0x1ea4419860f0c66 0x130c4b187cb0fee 0x12942e8883b184e) (w 0x1f243268bf0894b 0x3092252c4a51046 0x12dc25245d1864e 0x12dc5558b02894b)) (q (w 0x9f411344a5894a 0x7c40e681e88c9b 0x444018889e9383 0xaac2f0828d10e6) (w 0x227e3f8819b11e2 0x29ca34ec43b0d39 0x13e41e584c50f46 0xd2c1388275068a))) (q (q (w 0x12dc6264a618986 0x246a555c7bf14e7 0x22da57bc2d301f2 0x26ea581c28901d2) (w 0x1b9421e846701d2 0x26ee27b84f90f46 0x1e443e186330796 0x25ec3eb84b70f9e)) (q (w 0x116c27784a50cea 0x123403f8b0c9693 0xd0c19180f91302 0x7421280ca961b) (w 0x4c4395809d00e6 0x4fc4ab814512e2 0x68402680bc97e3 0x1eac15288fb01a2))))) (q (q (q (q (w 0xcf44ae88df10ca 0x192418e8b0d0f82 0x2a413e8bf10602 0x58c0b58759127e) (w 0x25ec3eb84b70f22 0x116c27784a50cea 0x2f63e58b49021e 0x1c6c34a8c6b074d)) (q (w 0x235c19381691792 0x192621e846701d6 0x6fc53e802516a9 0x29341148231046a) (w 0xc0432487c1143e 0x1e8c54887cf0f86 0x235c193816909f2 0x119c07588fb009a))) (q (q (w 0x8c63ba87cb087a 0x44c3e68a771511 0x1f0c14e8cb90296 0x44e3ba81690f9e) (w 0x29f453b802b16a9 0xc7452681930a3e 0xd2c52f81130f82 0x235c1938a910462)) (q (w 0x119c07588fb009a 0x13e43d186e5087a 0x243e781690796 0x25ec31987c30fae) (w 0x116c27784a50cea 0x2f605e87750f96 0x5bc51689cd0e55 0x52e5458a248227)))) (q (q (q (w 0x2692118c36307cd 0x1fc234ec4530d3a 0x1eae0cd88f11406 0x25923f8c06b050d) (w 0xdd44424a0380d6 0x7c4023889894bf 0x22660cd88cf1216 0x13dc27a816b14b1)) (q (w 0x4a4467c633144a 0x58c4084b0d821e 0x204625b87bf09f2 0xe8413a85c50895) (w 0x5e41ad85ef0ede 0x2ccc4a488bf02c6 0x12dc40884110d3a 0x11941b986750f7e))) (q (q (w 0x1b3c0e643a1887a 0x65c4da874b03d2 0xa42225c9370b4e 0x178c0f480d5033a) (w 0x227c225850d0a62 0x1194026833d0676 0x2efa06ac32708ce 0x29845e483390eaa)) (q (w 0x112e27c84f7064e 0x171641487951899 0x35427b84910896 0x2a4431088d713b6) (w 0x1194233804d0742 0x13bc2528b0d087a 0xe860878129017a 0x19523aaca8f109d)))))) (q (q (q (q (q (w 0xf2c0b186750f7e 0x175c28689368cab 0xf3c28c8829832e 0x147a44fc3d31516) (w 0xf341e485191052 0xe8432a889f09ea 0x129433a8755017a 0x5e434e43a189de)) (q (w 0x12dc40884130ede 0x22642e245198f7e 0x1c9438f873b128a 0x18cc27a84910932) (w 0xe943aa810f017a 0x19d428c8a910756 0x12661d084ef094a 0xfac1f7889711f5))) (q (q (w 0x19d41d085190932 0x2aaa1d0c4ef094a 0x12941d084c30cea 0x24d420c43a189de) (w 0x2894389828709f6 0x13d224cc6e10766 0x233a28cc4f718b2 0x129433a875516f2)) (q (w 0x2a4406a45c589de 0x120c3c6865f0cc6 0x2de427c84f502d2 0x16541184655887a) (w 0x50c0a3840f1736 0x293433881450292 0x16842258777063a 0x2de43c688d713b6)))) (q (q (q (w 0x1341b9847d0eaa 0x104421e846508ce 0x13bc25286750caa 0x13dc24880bd0742) (w 0xac37841438b8a 0x211448c8bdd14ee 0xa743d5830900ca 0x9d450341478c66)) (q (w 0x5140b7876f0463 0xc7452681930ce2 0x294a0a3c1470fda 0x21e42f1850d197e) (w 0x235c4ed85d10896 0x50c07581471522 0x2de427b84910906 0x1194233804d0eaa))) (q (q (w 0x19d42e28655087a 0x2f41d084ef094a 0x235c06a89da8287 0x5a43c68a910c42) (w 0x2f42e2843d0286 0x13bc25286750742 0x3ac0a340d596f2 0xfac3c6846b01da)) (q (w 0x13dc27c87a30922 0x129433a83a1017a 0x50e06a8b7909de 0x51e25b831d141d) (w 0x1943c185a314bd 0x58c0b4878d028e 0x19d41d080d50286 0x1f6a032c4ef094a))))) (q (q (q (q (w 0x13d43bb83cd0792 0x5a43c6889f028e 0x1941d283cb02c6 0x129433a83a1017a) (w 0x295452b406589de 0x12640358a4f023a 0x66c53687ec81ab 0xf2428f41438326)) (q (w 0x50c0a584fb079a 0x203c427816901aa 0x130c26084bd0f1a 0x1294319867500ca) (w 0x1961d080bd09de 0x1ea441986331375 0x19d441d84c30fee 0x19425b84ef094a))) (q (q (w 0x336206ac06512c6 0x192453041438986 0x10f423380ed02d2 0x8c43b2414b8986) (w 0x51c526816f0326 0x28940a587e1063a 0x130c31984f709f2 0x3543c081690286)) (q (w 0x13bc25286751076 0x19405e88330fee 0x2f44b183ca817b 0x129433a883b0986) (w 0x173a032c06509de 0x9642d340bd8b42 0xa3407740d58cbe 0x52e17685e281df)))) (q (q (q (w 0xe86215841f1761 0xe961b384b708b1 0x2f44291406580ca 0x95e12b82a48897) (w 0x12661b984631945 0x163c1b385610895 0x171613e848c8897 0x20f22e7c01d06b5)) (q (w 0xe9a32ac84f0cf6 0x1b4438c8bc915d2 0x19ee35c86bd0d2e 0x1d4234ec2d7131d) (w 0x5b434e46b9804a 0x1a6235ec0650d3b 0x2cc2378c0e101be 0xabc38647138cea))) (q (q (w 0xd9c1ce47198ee6 0x1af438c47258ad2 0x178a39dc4f70922 0x14bc026867b01de) (w 0x276c2338465064e 0x1b9421e848311ae 0xf2c27b84f90252 0x1cec3c68a9119b2)) (q (w 0x18cc14e81190f06 0x192026c6bd0f0a 0x1af402687771466 0x177422e8532809b) (w 0x14be25d89a881df 0x1af402684c30f1a 0xa9401781e6809b 0x12dc38c41e7854e)))))))) (q (q (q (q (q (q (q (w 0xcec0f3467b8d7a 0x11ac46f837703cf 0x23c561473b90e6 0x79a3d1c3730ade) (w 0x17842ee886514f2 0x1e8c23241e78e76 0x1e0c33d878d03ce 0x1d4c03281190eee)) (q (w 0x13635e804d02d6 0x13426187190f19 0x1af403284b71466 0x10fc0708bde809b) (w 0x2de423381170236 0x28920f3c46b06ee 0x13dc5bc8467087a 0x642e7467b8796))) (q (q (w 0x89c17984e30bf2 0x19ac63985b315c2 0x301c4be8323142a 0x2eb445c83010a26) (w 0x46433a8acf0e1a 0x181c312804d0d7a 0x79c209867a8b67 0x29fc37241e789f2)) (q (w 0x16ca2e7c5dd087a 0x30522d9c4f70922 0x119c23580270092 0x19ae5bc811b022e) (w 0x224233dc1cb1339 0x1cb238cc9650342 0x1a6437d873f150a 0x1a52396c50d0e32)))) (q (q (q (w 0x2cd405a84c512ca 0xd2c135899f0eca 0x20ec46b86491302 0x19263aa84f916f2) (w 0x7fc0fb85e71745 0xd9c392852b0a46 0x10442b786490b1e 0xdcc076872d01d2)) (q (w 0x77c0f380eb0dca 0xf2c3aa8b7900ca 0xdd402684f709f2 0x29c39b41e78c66) (w 0x173c0f3846483ef 0x13e41e58b790c66 0xe9a0f3c75509ee 0x296c38b8989166a))) (q (q (w 0x321d3c5e30da6 0x18cc3f0888118f2 0x14341d345cf8f2a 0xc9c2d085cf087a) (w 0x1b9424188d713b6 0x124427c84110ade 0x3ac548814309ee 0x2de41e586330cd6)) (q (w 0x16cc3aa81e70fda 0x169a0f3c04d00ca 0x1b9446b89db064e 0x21140a18cbf0e92) (w 0xf2c0f3883d0b66 0x18cc5bc84f909ee 0x79e35e8119009a 0xa1c014875f1769))))) (q (q (q (q (w 0x1b3c08b811d08c6 0x38406f8224874f 0x14bc0f343a7874e 0x3bc5d785368907) (w 0x1d0c1d385dd08ba 0x9a22d3c6e30766 0x9ec19885b5015e 0x2a2441d800d039e)) (q (w 0xf4c0c08a2b0ade 0x19427d8491079e 0x79c26187bf0976 0xd9c2044269878e) (w 0x23c0b7883b0813 0x1dbc544856f050a 0x104420a83cd0792 0x213c40785a704d2))) (q (q (w 0x1940ef845b0906 0x130426186bd0232 0x9a602681e7097a 0x12ec13489a90fd9) (w 0xa9a134c1e70986 0x26a442243c9935a 0x79c25d84c304d2 0xb120f3c6bd0232)) (q (w 0x301c19188d11932 0x9a659382d10602 0x134032866b01d2 0x23d220ac1e7053a) (w 0x14bc20a44838ad2 0x169e0808cae8a5f 0x130c297820b04d2 0x79c0268065082a)))) (q (q (q (w 0x25ba026c04d02d2 0x641ad406586ce 0x32ac0fa82ce83cf 0x22ea134c5f50bce) (w 0x28a44f344158d06 0x14be2548b770976 0x1a4c19385a50cc1 0x2f7442d87350c32)) (q (w 0x1eac18083030612 0x7244f78a7d07a2 0x18cc286819b1232 0x208a2d9c04d104e) (w 0x1f243ef85b3074a 0xe9602684a5163e 0xacc32589530ccd 0x29da2d9c29305a6))) (q (q (w 0x14740b18a7d07a2 0x208c0a381930a1a 0x1dfc18e844b149a 0x112c0a345b5809a) (w 0x16d4036876302de 0x112e026877f0f92 0x27ec411819300c9 0x1dfc225804d0392)) (q (w 0x16cc25b804d0f92 0x13441284a5074a 0x1d6c424876480cb 0x15842e543a58d06) (w 0x2412225c58f06ce 0x26fa252c7c10d06 0x2df464b8afd0b2a 0xb9429780e9107e)))))) (q (q (q (q (q (w 0x183c3e084a502ea 0x2ddc25d88a70866 0x2e1a252c4a90d06 0xe9413a834b0602) (w 0x5fe0b1868302fe 0x18cc3c38849122d 0x5dc1d245b38d06 0x1944180834b04ea)) (q (w 0x14bc07485b3107e 0x183c252817f05ca 0x12ec4538163009a 0x5fe254868316ee) (w 0x5fa1d2c4a91195 0x1a0c219844b1176 0x32a2032c45b00ca 0x177c111417f82ee))) (q (q (w 0x1296222894e8897 0x1a322d9c107059d 0x72c2f186c9051a 0x29ca2dac2230cb6) (w 0x1dfc2e5c04d0f4a 0x1d5c0bd85cf809a 0x12dc4ec45cf8b9e 0x19260268b1f105e)) (q (w 0x2f2421b8b350ec5 0xdcc34a839d098a 0x119c2328a9301d6 0x192e19388270fe6) (w 0x267444283770b69 0x14343f9864b0cba 0x1af621d84568cd7 0x9404483690cd6)))) (q (q (q (w 0x300a335c1df0ade 0x221432f83770bb6 0x197e1938325133a 0x14c42358c2308c9) (w 0x1a5406f8cb68dcb 0x23a43b181650e32 0x1fcc4c0874f03a6 0xd7c325472d986a)) (q (w 0x67c07085e10a3a 0x1cb426281f317e6 0xddc1b9856f0fe6 0xc9c32f86e50a6e) (w 0x14340ef8827064a 0x2f8c07087d08c97 0x221407783770b6a 0xc94286865d133a))) (q (q (w 0x234414a40ef864e 0x1e94168820b186a 0x1f45c8874e852b 0x209c077866b0c96) (w 0x1f7c25b81df0fe6 0x3be0268323052a 0x2fcc54980eb17b1 0x2a444ae88df0b4a)) (q (w 0x10a400c45b58cca 0x2a4c100464b883a 0x192c1ce837308d2 0x94286843b088a) (w 0x2241b4845706d2 0x16d2100c56f03be 0xeca1cac95d072a 0x59400e83a7078e))))) (q (q (q (q (w 0x23a402f8763015a 0x209c3f9837308ba 0xe0420e8b9e874f 0x1b2437183c717ca) (w 0xe9c4428b6d0b42 0x12ec26484c70302 0x10c03e81d3072a 0x80461a89810e9e)) (q (w 0x143441387f303be 0x2fd2077c0ef009a 0x8063d282950662 0x8043ef84b701dd) (w 0x3be02688230c92 0xe9421987990c51 0x3bc0f786830dd2 0x319a0f7c0650b9e))) (q (q (w 0x119c439843f17e6 0x29f41e882a08403 0x7cc0cf81110a3a 0x1a542f184c51792) (w 0xddc10080eb08c2 0x197c32c86e50a6e 0xc9c192850d151e 0x10cc5bd8b7883e7)) (q (w 0x2de438c81f28403 0x2ddc45384bb02c6 0x2a3c1ca41f38a1a 0x178c22f8116852b) (w 0x264430c829f0546 0x29ec18083030ca2 0xa7e2868349068a 0x141421681811549)))) (q (q (q (w 0x58c0b28b371872 0x12ec26484c7053e 0x7cc34184a9052a 0x12a434182010c66) (w 0xf1446883148303 0x21c45be84d305a2 0x10cc5bb80e911ba 0x12a4297856f074a)) (q (w 0x174a0f9c3230d06 0x19941a485a104d6 0x2ddc45384bb02c6 0x12a40ef818103e6) (w 0x7bc03280ef0d06 0x2df432741818b9e 0x1a0c25483a50866 0x173c03280ef0302))) (q (q (w 0x3b41bb846a81df 0x7be21f8aa08303 0x2fb425481ad1895 0x30d413441ad8d06) (w 0x15a41b585230a56 0x15a400683310b1e 0x1343d284b706ce 0x3603280ef035a)) (q (w 0x19619380ed1971 0x134412868316dd 0x8c43b1400d801a 0x51c536816f0326) (w 0x1f242e5877f0232 0x462026c04d001a 0x134519800d0b96 0x340bd8118809b))))))) (q (q (q (q (q (q (w 0x1360268415009a 0x2c72077c1db0b65 0x51e0ea82d10c16 0x3602686470019) (w 0x1954026ca3b03a1 0x5ee42783351032 0x6b6419819b1469 0x74626a860d11d5)) (q (w 0x2c3a0f9c10b10f5 0x14cc29a8373038a 0x42c30685790aee 0x6b2100c17b1032) (w 0x1f9433c89f10aca 0x6b616c82d50f9e 0x2062118c9090fc9 0x38436f404d809a))) (q (q (w 0x69c068868d0882 0xec410a857b126a 0xb9210ac7ff0af2 0x106427c84bb0dea) (w 0x1c5c0e581df042a 0x1bfc38287010d9e 0x14cc29a804f06f2 0x15dc1d48213075a)) (q (w 0x213c0d6804d0af2 0x1e14100817b1032 0x209a026c78502d2 0x11b40f9417b83a2) (w 0x5ec26a860d16e2 0x213c40c804d104e 0x13640c884f10fa 0x5ee2bc85770a69)))) (q (q (q (w 0x13432b8a230ea9 0x1614484404d9032 0x746342882c835b 0x7ce269849b0a01) (w 0x80626d84030a01 0x2a3210ac0ff059d 0x89a134cae307da 0x12745bb42958506)) (q (w 0x63c0c885f8853f 0xc5600687a08543 0x12921b5c06f0cc1 0x4141ab43958946) (w 0x9c08b43a7821a 0x9c455c40278236 0xc341828b5c8753 0x292c53786d4875b))) (q (q (w 0xd9c2b084988763 0x10dc14180cc8807 0x1106046875a882b 0xeca0cac30f0329) (w 0x241e5845d8926 0xca430d8a990986 0x5a436d86d10dd6 0x11c024853688bf)) (q (w 0x2962023ca930236 0x13c4513446184de 0x21f439b446d8922 0xc74399849111da) (w 0xbf4011449d8602 0x1d0424e88b4894b 0x14160b282fc893b 0x81c03c80850bb1))))) (q (q (q (q (w 0x1e63fa82d703aa 0xe0c0c681910a89 0x1f72042c7a10c12 0x1a142ac4207801a) (w 0x29f411781e88a57 0x6344e24197832e 0x110c150452f8322 0x159651087ba8543)) (q (w 0x180416d80f919ad 0x15e633c8b008ad3 0x1dcc2b4c5690f6d 0x16d616b88e08b67) (w 0x1142150c6250541 0xad43ca45cb8956 0x62c0c783010616 0xc8c07c871c8b9f))) (q (q (w 0x17661e987228ba7 0xc9c31f83d3145d 0x186c47689af064a 0x219c39889c713d6) (w 0x7c2aa80850b9e 0x1e6c0c5801b002e 0x63c2e946258f66 0x18943d645d3831a)) (q (w 0x2162aa80848c4b 0x168431287bb001a 0xe0c29746298f5a 0x2fe42c388868a5f) (w 0x219c39883430c7e 0x21842e784c9098e 0x18943d9879b0316 0x1eec30d87ad0ba6)))) (q (q (q (w 0x5c00f801b001a 0x14be3d6852f0f42 0x1cdc30185550a85 0x6343d686290a5e) (w 0x6c00b801f0322 0x174e2b787908a5f 0x1cac0cd8bff0f29 0xd7c286851d0ade)) (q (w 0x12445c784590e62 0x6c00b801f0c82 0x62c0c782b88c4b 0x1cc447885d28c53) (w 0x176c31487510f8a 0x14bc0c585cf0c4a 0x5c00f800d0f76 0x23c43a845d38036))) (q (q (w 0x1cac32085db0c52 0x315c22c80910922 0x23d439885cf08b6 0x14bc29681910316) (w 0x7c00d800d0f76 0xb5c4694625802e 0x1e52314c19b0f22 0xd7c28e86290572)) (q (w 0x23d4398850d0c4a 0x14bc0c8818b031e 0x174c00d8017003e 0x30ea15cc5b30ee6) (w 0x23c43d889df0062 0x1cac1a183731232 0x3fc2da832308ee 0x6340c7860d042a)))))) (q (q (q (q (q (w 0x173c22187b30f36 0x6c00f80170e82 0x66c2da879081ff 0x1d042e780ff0556) (w 0x159400d801f002e 0x7c00b87410a5e 0x181415040ff8036 0x3fc5ab87a8842b)) (q (w 0x6c00b801f0e82 0x1e5424e82b481ff 0x7c0c5818f01fe 0xf1207fc01b002e) (w 0x14a2150c4df09ca 0x12760c8818b0b1e 0x1dcc2d982b901fd 0x62c2b088f481ff))) (q (q (w 0x129c4d541918322 0x139610a87408573 0x14a629a8adf0a65 0x22d22b2c9e50f29) (w 0x131c65e458f8956 0x37c24b8695087a 0xf122d9c71f01c2 0x272a2dac4a70936)) (q (w 0xa4c53845d38216 0x18a62488a108c4b 0x191e08d87b50239 0xd02324c0df0d19) (w 0xd06286822314f6 0x26440f2822b10b9 0xd041a5834505de 0x3e2868003001e)))) (q (q (q (w 0x1b040d181e115c9 0x1b6c349861b0e96 0x68e1758003143e 0x786286822315b9) (w 0x287c0d186370a35 0x3c175898903c2 0x34c2f18859090a 0x143408d811701be)) (q (w 0x68e03b8930801f 0xbf2175c8f711e1 0x10bc51542ef82d6 0x93c19442fd8846) (w 0x187c31c834b068a 0x11542f48bc2885f 0x17a456a8454890b 0x156c42285710c2a))) (q (q (w 0x6c40c9883b05be 0x121216fc8550fda 0x215411e82ad0cce 0x156e5238844890b) (w 0x1fb416f848513e9 0xbf45cb42df90aa 0x4fc338813106e2 0x1dbc2558459028a)) (q (w 0x70217ec16302ca 0x2fea242c03f0a42 0x12dc42b85718616 0x116231bc4910326) (w 0xfc22c4485890a 0x12141b38b4c8c73 0x121631c81c108a6 0x49231bc29d0c6e))))) (q (q (q (q (w 0xdc095464f91c6 0x2b220bac1750c9e 0x260439b464f8206 0xb7c45686368ca3) (w 0x128c00c42df90aa 0x224c2ad4637896a 0xd7c41d84430326 0x20ea327c03f0c9e)) (q (w 0x2d5c327455b8ab6 0x195625b84508c9f 0xd2a327c64f1181 0x115211ac235045e) (w 0x126c58d4659888e 0x19ae22284548cbf 0x12ac592823d05f9 0x196439b468d905e))) (q (q (w 0x1b062b78ba500fa 0x9ee3df827b1505 0x13ec51584451219 0x175420084110852) (w 0x1a1c0b4827b0d22 0x183c2b786c1105e 0x1fb41688821001a 0x17a42d3891a84f7)) (q (w 0x1efc28e835f08ae 0x190424882d10bbe 0x215c3f68b270602 0x6bc410800d0bb6) (w 0x9da200c1930fda 0x1a5436e80ed1822 0xd1412786d90da2 0x11fc26645d58696)))) (q (q (q (w 0x444439846907e2 0x3842ea84cd82d2 0xa3414582ab17f6 0x213c3eb84010616) (w 0x3442b8193101e 0x1eaa200c5e11042 0xbb460046918616 0xd0c527836104a6)) (q (w 0xa3c34446c183d2 0xa3e1b086f30d26 0x301c17ec2fd105d 0x6fc52d811d047a) (w 0x94001806b0062 0x77c407884f051e 0x64c32788210096 0x213c360826d0bc2))) (q (q (w 0x1a442ef851d0a2a 0x3442b85e10096 0x64c16f864f1042 0x191c37c8a3e8a2b) (w 0x2ea323c33f128a 0x71c07581ef0dfa 0xd8414782910de6 0xc1432381e9149e)) (q (w 0x147402586910a2a 0x213c2c485870802 0x3442b8193101e 0x177c16f864f1042) (w 0xc0417e40bb8bc2 0xa3e1a18c3d0692 0xbb4148c2530d61 0x64c42781e9051e))))))))) (q (q (q (q (q (q (q (q (w 0x27451542fd83be 0x169c23e8ad10552 0x89c24b84390662 0x6dc0dd8163105e) (w 0xbb43f68345180e 0xb9c1458a6f060a 0x1cd439e86930e3e 0x215c42787bf0b16)) (q (w 0xb7c3278821001a 0x11a2176c0bb1076 0x158407581ef0932 0xcfc3698367086e) (w 0x29bc32086d50616 0x9b43b782ed07a6 0x215c42782fd04ea 0x176c3278821001a))) (q (q (w 0xb7c05d883b0bc2 0x184401882e85db 0x9c411a81f102d2 0x2ec41d819305da) (w 0x10062f084cc85db 0xd14266c24f0d61 0xf4c20082350696 0xc2c14582ab17f6)) (q (w 0xbb43eb81b10fda 0x64c42780bb1076 0x193c410800d10ae 0x3ac0fc40bb85be) (w 0x9b419f86d50da6 0x1fb459387d705fa 0x2424180830d060a 0x213c2ed80bb0c7e)))) (q (q (q (w 0x193c410800d10ae 0xa4414740bb85be 0x1f5c0c9884f03d2 0xc041868305164e) (w 0x64c05d8b670fda 0x193c410800d10ae 0x2e3c51841f985be 0x169c4de42918326)) (q (w 0xbb616881af1506 0x19142eb84910521 0x3442b81f90c7e 0x7e616f864f1042) (w 0xc8c61985a70ca1 0x6bc59383010686 0x5a4346429185a2 0x1dbc0b7841485fb))) (q (q (w 0x8fc0f8806100da 0x2c92200c1930fae 0xc1422f45158956 0x145411a834b105e) (w 0x94c407884f05fa 0x64c3eb828f03d2 0x100400688570522 0x1fb40fc88210522)) (q (w 0x215c0c980bb16ce 0xb7c3278821001a 0x13dc1f6841883f3 0x5f40a2428f89f6) (w 0x161c147882f0956 0x1dbc0db823f1076 0x13ec1e6828e8523 0x1c6c1488515105e))))) (q (q (q (q (w 0x2c9c3eb8275128a 0xc04182863b067e 0x2ec5b387ed109e 0x208400688570326) (w 0xa460fc82df0c9e 0x260451689cd0e6d 0x100608d80e902de 0x260451681f70195)) (q (w 0x25420fbc0e902de 0x10fc23484030ce2 0x7dc08b8a6303de 0x1004030806700d6) (w 0x77c13a876f086e 0x64c05d8b67101e 0x3442b81f904d6 0x100616f864f1042))) (q (q (w 0x51c2ad835f04f5 0x1f5c0d881a9035e 0xa4c1a283230802 0x64c05d8b670fda) (w 0x193c410800d10ae 0x51e148858505be 0xb440478bc11505 0xa4c3df82fd086a)) (q (w 0x1dbc0b4882f02c6 0x1efc17641b182ca 0x6c40a3427b8526 0x64c05d8b670fda) (w 0x193c410800d10ae 0x1dc0fb414785be 0x13dc27c873708da 0x10dc333882f145a)))) (q (q (q (w 0x272c25d81b10a2a 0x1fb413587bf1302 0x215c0c980bb16ce 0xb7c3278821001a) (w 0x1f5c13a876f02de 0x18a441d41f783f2 0xa460c981bb12ae 0x8fc41d86290289)) (q (w 0x169c0fb8193036e 0x2ec5b387ed0522 0x208400688570326 0x5bc0a382df0c9e) (w 0x7e43eb82750ede 0x1bac0d8842e83ef 0x1c5431f86450da2 0x1fb442781f70602))) (q (q (w 0x215c0c980bb16ce 0xb7c3278821001a 0x1f5c138826d028e 0x2d9c3f6827b03f2) (w 0x3442b81930176 0x2ee16f864f1042 0x1f5a0a3c175105d 0x2440bac061174e)) (q (w 0x2360c9808d0ede 0x48a0d8c16d0485 0x2340b681f791c6 0x9bc10f82aa83f3) (w 0xd2c145828d04e6 0x6bc3f6830b16ce 0x64c42781f9004a 0x3405d878d10ae)))))) (q (q (q (q (q (w 0x7e616f864f1042 0xa2c1a2822d0999 0xc2c5b3834b0bb6 0x6bc0d987ed1076) (w 0x3442b8193109e 0x87e16f864f1042 0x48647182d70241 0x7e43b78179043e)) (q (w 0x5e605d878d011a 0x89c1358c0f0edd 0xc0411e834b05de 0x1efc09e814505ea) (w 0x31c02e876e83f3 0x213c12580af0d7e 0xc2c175421f901e 0x6d40dc87ed1076))) (q (q (w 0xc4c5fd87ec8373 0x89c097813b0602 0x1304208821f0372 0x29bc27d8a2b097a) (w 0x12d425184f71496 0x64c3df81f90922 0x6e601d800d10ae 0x6e441784ab0c71)) (q (w 0x5e43eb816d03ee 0x208405d878d011a 0x1dba046c2df0c9e 0x20bc515816b1536) (w 0x18e425584b50946 0x7da01bc0370076 0xca0bcc03702c6 0x1a5407283d107ae)))) (q (q (q (w 0x12c1f486b30e0e 0x2bd451589450c3a 0x29bc5fd86450c82 0x213c24884b50946) (w 0x7c419f80bb101e 0x193c410800d10ae 0x114c046819305be 0x1cc39b80cf088e)) (q (w 0x5e403081750ede 0x2ec3c68193006e 0x482019c7d7011a 0x262c0a2403782c6) (w 0x6bc0d580cf827a 0x58c00680370076 0x1dbc01d8a9a806f 0x20bc515816b0242))) (q (q (w 0xdc25584b50946 0x5ac0a3403782c6 0xdc0ff808b0ede 0x208416f808d0066) (w 0xce05d878d0c9e 0x23a201bc4a308a5 0x29c479848d04b6 0x22e2b58bd48077)) (q (w 0x1d42046c67d150d 0xdf400c40bb80f6 0x129c5a140e59112 0x19fc5778b008243) (w 0x11da0bac7eb028f 0x2e0c47584e101ca 0x19fc58041798886 0x5e608581788373))))) (q (q (q (q (w 0x7de210842d1685 0x1d420fcc59114c9 0x183423d41ff8206 0x6cc241421f8216) (w 0x1e4c55987ec845b 0x1d6c0b584fa847b 0x2d0c20d841f0fbe 0x128c1ed84910822)) (q (w 0x2dc016811c847f 0x17fc5b8402d80d2 0x90e2c98a64816f 0x2d0a139c56f1765) (w 0x2e6213dc4e109ce 0x21c5884291886a 0x1fa45c1820685bf 0xf9a176c63302ea))) (q (q (w 0x2e0c07242f5813e 0x81c3ca82fd922a 0xc4e31981750fd2 0xf5e239889d03fd) (w 0x1fa4103844908a5 0x2d0c250863302ea 0x87c10342ed85da 0xc4c31981750fd2)) (q (w 0x5d43f4820709ce 0x81c22182ed0c66 0x87e31981750fd2 0x2b3a06ac0d50cc5) (w 0x5bc2e942ed8cea 0x141c11f85028627 0xe361c68b46847f 0x183414d81050595)))) (q (q (q (w 0x1f41c087248803 0x11cc5b2827a8833 0xe160848443070a 0x25a424384b501c9) (w 0x21c3a888b51742 0x3ec45e8795070a 0x108644287e0883f 0x9ea1c6c1090719)) (q (w 0x4240ff427b896a 0x9ee13d88b483ff 0x39423a848b18dd 0xda43a883d703fe) (w 0x9ec2218795070a 0x110c22a844308a6 0x88e111866083ff 0x7fe2218b6503fd))) (q (q (w 0x26bc12c862303f5 0x25320fdc61b0cc6 0x128c62f427b8946 0xd45688294870b) (w 0x8d435f4295812e 0x2b5a1ebca8903c2 0x126c090442d915e 0xda41d38b928243)) (q (w 0x10be0708648874f 0x1732134c3eb04d1 0x68a178c2f10472 0xac1b041a38856) (w 0x32a42698b7e8057 0xdbc04c83e68857 0x1126006880a8133 0x11b630583871069))))))) (q (q (q (q (q (q (w 0x1a6a226c44d11c9 0xafe14982b1057e 0x7640c48267059d 0x27a401044758c16) (w 0x18bc4378543080e 0x144414984470bf2 0xbec17b82bf0c16 0x144430584470bf2)) (q (w 0x91415a42bf8526 0x89c17dc1b70a4a 0x7c149851103b2 0x189c0104477857e) (w 0x1224229447b8b36 0x11d406d85f908f6 0x101c17d82270b72 0xafc23b886f0a86))) (q (q (w 0xa4c288860b003e 0x149c4b6835681b7 0x15040ed83590376 0x64406d85110a86) (w 0x16fc1cc41bb8c16 0x2dac1b383590a46 0x14440c881bb08da 0x3ba06dc54f01b6)) (q (w 0xdc429140ef8c16 0xafe44183e68377 0xb3c162829305c9 0xfdc23f88fc85f7) (w 0xd0c331866104a2 0x24241e986331472 0xdc618588ed0c36 0x5b409189811811)))) (q (q (q (w 0x1f2413c87d6880f 0xe1c2aa879d0a8e 0x1dd42038b930f8e 0x82414c823688eb) (w 0xb5c0488895058a 0x115203cc55d00f2 0xe642e187790be6 0x1ec45e42098aaa)) (q (w 0x90e1b38242846f 0x48c5af80870045 0x21c3a844779302 0x11ee18588bd1302) (w 0xd643a783571001 0x11dc091816b010e 0x192a244c1631302 0xda42aa83a30cd6))) (q (q (w 0x128607c89808917 0x128425280870915 0x2bdc11b847b0912 0x43c07f80f90c16) (w 0x2cc0b984768913 0x2ce07c82370912 0x48c04389811011 0x75403c4173846e)) (q (w 0x8de47687d680f3 0x1e423a81db080d 0x43c07f80f90166 0x93c1e686be80f3) (w 0x29bc1a583450c8a 0xf4c44340b39496 0x186c476863f186e 0xfdc30d864108fe))))) (q (q (q (q (w 0x16a203c9eb10c2 0x301a02dc5ed0c5a 0x3427244758b9e 0x11de00d8017003e) (w 0x12264ef8baf1109 0x137401184391719 0x1e940b181650cfa 0x1eec2e78475068a)) (q (w 0x5c00d80ff08ee 0x249a23bc323003e 0x236046866904ba 0xc341a1822f0c7d) (w 0x218412c89ae8917 0x1296097815e8943 0xaa2266c52f0ad1 0x129c54a417782ee))) (q (q (w 0x9ee222827a8553 0x272a272c5771281 0x37c63a450782de 0x2f6c10984608a2b) (w 0xec651e83b08427 0x2ca0fdca8f03f5 0xafc62a40b3947a 0x15d411842bf8b22)) (q (w 0x7e61b281f88463 0x118633e862b1225 0x147624f84d309fd 0x2cd2297c28512bd) (w 0xf84492454f861a 0x187423f864087c3 0x2842cc83e68ab7 0x1666115851a8ad3)))) (q (q (q (w 0x2ad20d1c09d0345 0x134c5c4459b8872 0x1a042588af30a06 0x140e40b800d1082) (w 0x13f414f841b1711 0x210434083d90a06 0x142214fc817001a 0x12c4340829f02e2)) (q (w 0x135c40b800d1082 0xf5214fc68318a6 0xfb44d743d587e2 0x2ea411343d987de) (w 0x216a258c5f50532 0xbc40af44fd862e 0x1f52281c12d0276 0x96429c4509801a))) (q (q (w 0x134c4d945a784a6 0x16fe04381228b73 0x180427781d11601 0x172c5998b4c8b87) (w 0x2cca2e5c3670956 0x127c24745cd8956 0x126c1fd448f8262 0x12ac1ee449b888a)) (q (w 0x21e043881a87bb 0x127e31584e30cd9 0x4940958b0515f1 0x18bc2228b2c8ba7) (w 0x2cec1138b7f0532 0x14443dd860b1486 0x21a0fcc1f90486 0xe6a043c12313f2)))))) (q (q (q (q (q (w 0x11a41b9861d8c96 0x21fc40f843b088a 0x47c57c80fb06d2 0x5b42e9808701d2) (w 0x3ee25b8aa8810f 0x47e08b87f10239 0x1743f0835f07ad 0x282403884030932)) (q (w 0x46c01380e7000e 0x1f042b787e5022e 0xfb425e841114de 0x5a427d87d909ee) (w 0x10821ebc6b50d4a 0x326c33984b10b42 0xcd43a881d31186 0x118c012860712fe))) (q (q (w 0x92c1eb80e9050e 0x1f043f287950db6 0x13dc25d8a6f1496 0x14ba1ebc1690fb2) (w 0x1745a1875b02de 0x17b411e4421878e 0x30f43f1832314d6 0x10841d9821307ae)) (q (w 0xfb425e8411072a 0x29bc27b84fb0976 0x15bc0b487d90fca 0x8f60ff87dd0f82) (w 0x7544ff868b0a8d 0x74c46143d78c0e 0x9c3a880e90962 0x267434c87e1004a)))) (q (q (q (w 0x25fc1eb87e30302 0x92c191825304b2 0x1e5410986bf187a 0x7bc0b487d90fca) (w 0x3b433d87e28427 0x1614267811b15ce 0x16a41a58715016a 0xb9c10883051826)) (q (w 0x13c452c854f0426 0x1f0436781690f2a 0x124c38387490cae 0x2d63f284950fb2) (w 0x1d6c14c82b70859 0x74c01688c31936 0xa1c05280250ea2 0x1e5435587d901da))) (q (q (w 0x1dda108c0e9066a 0x13cc25d82110d3a 0x1f9424984c10766 0x1fac4bf84950fb2) (w 0x84651d87dd043e 0x72c38a899d099d 0xce413786db0b52 0x1c42a780950172)) (q (w 0x9c0738007014a 0x195c108811b022e 0x1b2c35786a109e6 0xecc35386ab17ee) (w 0x124c26087070e92 0x1ddc3f284950fb2 0x28ec3ee87c10d3a 0x1f82003c21f0fd6))))) (q (q (q (q (w 0x23c21b816f0812 0x944126875b133a 0xc3418286bf04de 0x1c1a4834504d6) (w 0x124c2b787d90fca 0x1f7426084f3092a 0x87c3f587c11476 0x17b453540078a5a)) (q (w 0x1c19a87e30f26 0xeca003c7c10976 0x124c3ec87e5016a 0x1f7410f87eb092a) (w 0x1f8c13484111476 0xcd43bb83d709f2 0x28ec3ee87c10d3a 0xda43258272812b))) (q (q (w 0x24445e839501e6 0x3e445e40918f82 0x110423d82ee816b 0x1fac07c80b500f6) (w 0x10cc46d40b5843e 0x1f7c05a80908173 0x26240c240918172 0x130c25040b58b12)) (q (w 0x1d2424484ce8173 0x8ec04640f38e0e 0x16ac230866f03ee 0x2dda046c67d0f2a) (w 0xe1c55e42118cfa 0x8ee15c88708427 0x116212cc1ff0fb9 0x98c02c427386de)))) (q (q (q (w 0x8fe0b8823e80b3 0x8ea131c2830c99 0x1a1411f868502e2 0x1144242878e8477) (w 0x17cc6488b4c847f 0x1c1c2628860856f 0x1f9400484931532 0x1b5c261886b0fb2)) (q (w 0x8ec3ef81690c36 0x5d60ff87dd02ea 0x5d60ba8b610fd9 0x5a41b38aa7047d) (w 0x2b6c3f687dd0986 0x22b40ba87e10abe 0x5d611d87df03fe 0x1ddc11dc56b11f1))) (q (q (w 0x16844fb417582ea 0xb9e0748768847f 0x7ec1ebc2350309 0x13dc1e5845f0926) (w 0x243c05c8a9910c2 0x7ee261861b02d2 0x4643f587d90fca 0x1ae21f6c7ed021e)) (q (w 0x76c16486950536 0x2d417d82e5098a 0x1f643f283fb0fc2 0xc8c0ba810f0c16) (w 0x75443682ce8813 0x3a407684090aae 0x1684235843b0bba 0x26bc1ea85730646)))))))) (q (q (q (q (q (q (w 0x1fac30581ef10c2 0x484264810f0232 0x9ec5a1412187d2 0x12ec2628707078e) (w 0x26bc4ed86610452 0x256c2d085ad044e 0x17c42fa829910da 0x182c3ec87e50f2a)) (q (w 0x7542ab81210c36 0x9ee08781190fd6 0x1d4423483690d79 0xb3c07780e90202) (w 0xdcc2d086610646 0x155c30588770a86 0x7dc615440983aa 0x17b42f98171091e))) (q (q (w 0x24dc25d827b0812 0x14b409087e10dae 0x43c08c87eb0c36 0x7dc288840883ef) (w 0x43c08c87eb0c36 0x26c4bb41f784f6 0x23b42ec818484f7 0x12ec36b89368813)) (q (w 0x5c42e585010fc2 0x7dc2aa84330c36 0x43c08c87eb0a5a 0x1f7c25587df0242) (w 0x48612c87ed07da 0x1e610380790fd5 0x1ddc0ba87e9083e 0x40446141218242)))) (q (q (q (w 0x7de0ea81210536 0x157423685f51185 0x966083812103aa 0x1d440d58089182d) (w 0x1e5410e81f704b2 0x11ac3ee41f783aa 0x233425d846f06e6 0x2484074805b15ae)) (q (w 0xcb40ea855d196a 0x16ac090879503ee 0x9c531405b8242 0x7bc0b48b69022e) (w 0xb9c33e84bb0fbe 0x17b42fa89cf0ce6 0x1e542a38b5103b6 0xb942d586570fb2))) (q (q (w 0x5d43ee87770aaa 0x16c3e0860b0242 0x12ec04687de83ef 0x3b45b4846b02d2) (w 0x12d420a80ce811b 0x1d445a180970106 0x1d6c4bf839502de 0x81c3ec8a631916)) (q (w 0x16c3e081750fd2 0xa6c08a421d8242 0x1ac0ce875103da 0x2824046821d004a) (w 0x7dc1b9837f070e 0x182c3bb82e50aaa 0x5d43ee87c10242 0x1e43f4405b80b6))))) (q (q (q (q (w 0x19ca02dc05b02ea 0x1e62f7843b15fe 0x90c11389271239 0x241c0c4837300f2) (w 0x182c3ca85ab0a96 0x1f843ee85110242 0x48419a81ff00b6 0x1e606985e280b7)) (q (w 0x23626383ad12a9 0x1fac43084bb07b9 0x7fc0ba87e9040e 0x30ac5de8870822b) (w 0x22f42df80ba8243 0x1ddc05dc97f02da 0x1f743f287d903f6 0x1fa40ff82070fd6))) (q (q (w 0x10cc090418982ea 0x6243ef812182e2 0x4042e6875083db 0x8760f681f7820e) (w 0x1f7c0fd80f90eed 0x81c3f581ed043a 0x1f643f281ff0fba 0x2ea0f6c1750fd2)) (q (w 0x1f820ffc77701f2 0x16c42e0899d0376 0x223433685a10b7a 0x1da465581c50be2) (w 0x8f40ef82e505f6 0x1fac0878607072a 0x5d402d87e3043e 0x8763ef87ed066a)))) (q (q (q (w 0x17c43f08aad1119 0xbec3b481c507f6 0x43c30381df05ca 0x7fc19a81750fc6) (w 0x8f60f687ed00b6 0x87424884f1000e 0x1f7c0f687ed03fe 0x124411e8094800f)) (q (w 0x7fc0b4800709ee 0x1e0f687ed0fbe 0x1c1c0f08ad31339 0xafc13481c50fc2) (w 0x1f9404a81df05f6 0x1f7419a86070fb2 0x12441e587ed146e 0x13e420884f70926))) (q (q (w 0x16c3f1821f0fd6 0x138c5a1836302ea 0x43c00384bb09d6 0x1fb43ef81ff02d2) (w 0x3c3f0400783da 0x10fc504864b0806 0x45c01380e7072a 0x2cc27d400f8fc6)) (q (w 0x2ac0b789b0812b 0xf1c02e8b430eb6 0xe54356864b0dc2 0x1f643f284c1001e) (w 0x5a408d80611656 0x298a007c21f0fd6 0x1d4400781ef0302 0x41c0808027022e)))))) (q (q (q (w 0x28dc3ee800701d2 0x1fb402d87e30fb2 0x1f7c0ff816903da 0x9341288538800f) (w 0x842059c5a70692 0x48400340e78956 0x1e5416f888a800f 0x48607c8007088e)) (q (w 0x4c04482e5134d 0x14c17288d883db 0x1e540f6875100fa 0x1c223805b02ea) (w 0x2d0a0f6c1f70242 0x113c1b187ed0d6e 0x2684191839b022a 0x17a43ca82e50592))) (q (q (w 0x7dc0ba81210bee 0x111c3a88aa303da 0x1fb2090c007088a 0xb3c1918115066a) (w 0x1d44551812103a6 0x111422385f70bd2 0x4562e681f7000e 0x13ac1ce84291685)) (q (w 0x17bc447888d03fa 0x2241b484450bee 0x1c22381d30ea2 0x4543ef81890fda) (w 0x243 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(3,14094336052),(4,572010485164728345),(6,16979533911),(7,42373807765551647838341683394474352662),(8,3173137230899041058820),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,17593863946245),(21,178125984538633),(22,2951623180726640427013),(25,17047003262),(26,7674638256168252850309),(27,1794258),(28,7674732831760427630725),(29,42207532655818064186526375102639046791),(35,3800484196624749502471),(37,391858250309730311),(38,876630),(44,74357756485899307659444392),(45,15503622196),(46,563003284902903825),(50,172881056715519681059965228645176957919252),(55,67627347927078),(60,549493036112060435),(66,15503482966),(67,138550613057660),(69,16980582615),(70,21104029996758301994595529925618843694),(72,140199813390388),(74,309514329667076999896671682592),(76,8707854109071897665669),(81,391835709247488007),(82,1216014784571498502),(88,113260906021007),(89,56629546836000),(90,572025878931587117),(91,136904097587398),(92,572025878663061551),(93,98966315384884),(94,1062977069368344687),(103,9298149904035226058892),(106,13503588686185123004494),(109,15504023733),(114,981902929958592674),(115,17114603742),(119,127006345150599),(121,20937551978733644519432122254462828588),(125,16980304068),(127,1335320),(137,7674638260566366494760),(138,15100969012),(140,1139537711398584407),(143,123615875086324776118198292),(144,71938391988464477745102900),(147,53330475032593),(148,548888),(153,1126021967399051411),(161,572010484829118496),(163,2072825),(164,122610311987340),(165,549493036112404539),(167,29140078297108),(185,1116980678786990200),(186,16711581748),(187,1013423728363749521),(188,139104731455650),(189,7181492262),(191,123709823770769),(192,463922444504342535),(193,53330340872217),(194,69827377856572),(195,140204444541154),(196,810730404822392884),(200,1876131),(202,562979093835259945),(203,463926289976598566),(204,10268844167),(209,112710680453255),(210,10773348923201055662084),(211,436871705521192977),(214,130300517498933),(216,122060555886739),(220,16980582646),(221,8707908163813708087502),(222,71335183677961894102401192),(223,1026915284316102788),(224,1026919682362613892),(225,1026919682631049348),(228,463926292795170823),(229,1324083581899038726),(230,1324114368627269641),(232,1157563659410440288),(238,1035923583082487942),(240,56631627210784),(241,981902380337037398),(243,65894242622850079749456006),(245,752127528801697800),(247,51682885181459),(249,123709756670112),(252,1135034664950210684),(253,38388006936217796339056665),(256,8302025738899525206166),(257,8412544059460740653206),(259,1139528365549494324),(260,9482747977200806953057),(261,12148088965),(263,127005942497455),(264,140202833854684),(265,1044962121102794887),(266,140204712845475),(267,1806001728584532012),(273,4686022494356817854511),(274,1012666085185398941849200246788),(275,102266259734690),(278,125909249368197),(280,98964436107371),(282,7315234848),(283,9371702662907501707304),(285,2039961),(287,1076430138319315031),(288,76473745677187069708615848),(291,8191286718314249896081),(299,122105418761066291059302436),(305,102266460979345),(306,69521425837986203972141206),(308,56630687965263),(313,14765629573),(316,8560329672983143260247),(317,936843840987472014),(323,15089828501747556081668),(327,12396648917279309037584),(328,140754602958993),(330,62871005538427247334113413),(331,14429888659),(335,139103657795686),(336,1148540514956050595),(340,140752589668557),(343,140204712632482),(347,70126147096801536703266953),(348,140752589529248),(350,68726724976693),(354,104465954029718),(358,101167217877125),(366,9408875429213171417238),(367,950348592085876873),(368,833250051756556328),(369,631424986976139899957829845014),(373,4612140932571314167849),(374,17114833101),(375,53330340814865),(376,105016045478050),(378,8707854109071898083461),(380,1157563659545428159),(381,74962477469967573249622166),(382,139102650949794),(383,224307217989731),(392,9150521906049252991096),(393,999917326320287889),(394,139102583545977),(395,139100905914530),(405,12819202210),(406,140200551743650),(407,1148539963320828054),(416,463926290983280672),(419,120897083408414749952999442),(422,80273342496835),(427,887298196832829572),(428,896305396087570564),(429,950348591616016516),(430,124804368744580),(432,178125984538628),(437,572017632728301606),(440,4686036000755170132021),(444,1468220762757849094),(445,1468229558850871302),(450,14698152076),(454,127008023134343),(455,1035945575865442438),(458,2089179),(459,32040297616812779986280454),(464,981899629007347752),(466,16980385997),(467,127008023027874),(468,68722496970784),(472,1783494178089844768),(473,15053020595190753755202),(474,9408974512256620175567),(475,923326993851793540),(476,441403896880578610),(477,932334193106534532),(479,1107989974085869718),(480,986377388634980484),(481,21104030009139818081447655068085469228),(482,119860593524899),(484,17614096554156082120646062487361650708),(485,53332622811168),(490,69827377619015),(491,572025876179689504),(492,69827377635407),(494,15101313232),(496,77380550686333686760734917),(497,120960373596301),(505,53327991848968),(506,38387453479846891496267846),(508,968383332164452484),(509,15369732306),(512,118209849376915),(514,1108003719927685270),(515,38388006936220543708807228),(516,314474552821491685659997913148),(524,1031438677770051719),(533,76170628674978484178911356),(534,9408965499556988289186),(535,14499438108649850052614),(548,68177841807427),(549,56629077106735),(550,9076816019291618295955),(558,1010196854899879905402200621122),(566,127558852821127),(569,122060220711062),(570,734155465248194585),(571,140200551669881),(572,135802303979671),(577,125909249368228),(581,68727664525357),(582,42207532655818064223487422742362464392),(583,1126023616800710866),(589,15369773275),(590,139103590449315),(591,1153061708849963198),(592,69827377741871),(594,999903583431557262),(598,14905541226988136898592),(599,123709890871443),(601,51683154124822),(610,1819524075560099884),(614,10939998310),(615,269902968788186869195566759980),(626,4095636594410358423596),(630,88255311515560969450618884),(638,1139548160517324962),(641,67101913865685122807873676),(642,32988100501521),(643,999893686149103761),(644,756672915240050728),(645,563005484933161020),(647,136904097587350),(649,15436906723),(650,29139474259987),(651,37782953708079925550268453),(652,12396648918379894784076),(654,140752589643984),(660,12027772588649064611918),(661,16711999713),(669,9408911464060658778288),(670,1121523314164293729),(671,936832844864536709),(676,69825095983126),(679,68722496839697),(684,17181909223),(685,68725852823612),(690,12349366324),(691,16711983273),(692,990906280989720749),(696,68725651185700),(697,572025877991931983),(700,17114800374),(702,127005942448278),(703,140202833838225),(704,1843396),(705,140203706294494),(709,1639370194458083372),(710,1639378441399271468),(711,1843415),(716,486444291670286381),(717,8301823051074750234764),(718,16711999657),(719,1135037413527748780),(724,1648386740299874350),(729,67294743390343628106073905321132367893),(730,123709890871459),(732,140752589643936),(733,1148555360443424943),(735,87971199107205),(737,138555177050236),(738,5152286701149666038394332898271368),(739,17114833127),(740,68723436593188),(742,1843333),(743,10939768893),(744,69822142816288),(746,144294180267719673645361034118545182703620),(748,32947139726638968994381890),(777,16711950505),(779,17181909173),(782,981893583572369541),(786,1148555359101272245),(792,1144052860663316666),(794,563009333827764284),(795,14832746629),(796,14765301893),(798,563017029805285453),(801,4612235513113438953532),(805,14631444613),(809,15101296847),(810,16980263108),(812,1605779),(815,15101288644),(824,125355601207437),(839,1787965337157812228),(841,1751958533056086060),(842,1823994134176776196),(843,3318039),(844,1842008532686258180),(849,3318025),(852,3318031),(855,3252501),(856,4649056922773817245740),(858,3350805),(859,140202833838287),(861,9408947493957323702462),(863,262470492037476332793191841836),(865,3219749),(866,3252517),(869,3252519),(872,1769972931565568044),(873,1787960941393371154),(874,1783483730447679532),(875,68727664844845),(876,1819512527466643500),(877,1842030525603495980),(880,14352044320389790793794),(881,14499618272979467206722),(883,932341890627543180),(886,14430126215),(887,37480722140568683440119854),(888,15089733919008555704326),(891,3252549),(896,3252551),(897,3318087),(899,14942340130748496445506),(900,262470492332655769768214151186),(901,14610298737421724516418),(902,140204712886460),(903,1108003718182617254),(904,1071953480082833553),(905,1148557008100360354),(906,68726724984891),(908,3726683684792017559557),(909,3318097),(911,3318109),(912,101166815166614),(913,32040076413534073967444034),(915,80273342496875),(917,756685010740740136),(920,1026900988382969956),(921,1134987379439861884),(923,1143994578694602878),(928,963850593599782998),(931,1035908187637710950),(934,684627416702812184),(935,1008886589873487968),(936,810728206269186100),(948,6789212564924643917876),(952,116010826244260),(956,9187550532977523703905),(957,454888304127713285),(971,572024229798355023),(975,968375086901174407),(979,15053034108739421585474),(981,3726584609449915523078),(983,34087612129297),(988,990893085239427240),(990,68726255394893),(1000,55528894341140),(1011,127558449938628),(1020,16980582569),(1022,2150098844208105591415721020260358),(1024,127008694124740),(1026,8412544059460740776073),(1028,1116972980930379896),(1030,1117012568181407864),(1062,22542538678277),(1064,26391030702085),(1068,7181320242),(1069,139105000063164),(1071,1107989974287294614),(1072,69827377741886),(1073,95118830076058),(1076,140202162667727),(1077,563003286044123168),(1082,2056412),(1087,1720453),(1090,60480052568134),(1094,140204511707358),(1095,140200082030742),(1101,14765670605),(1102,14899929223),(1104,135802304004277),(1105,1802445),(1106,999883789940473998),(1108,136905774579798),(1109,16712007864),(1110,2039977),(1112,1116968032187777040),(1113,103366442524819),(1114,1802455),(1115,1148522370933604502),(1117,17181941941),(1119,2072786),(1120,1761476),(1121,140199679279254),(1122,101715093651496),(1123,2576128491365168170659189658861612),(1124,205),(1130,463926293466570784),(1131,69825498669118),(1139,15570935944),(1141,135254830145686),(1142,69827377725500),(1143,137997098647612),(1144,454896551270432809),(1148,16712007833),(1149,572010484829143110),(1150,274854729019115366590001463342),(1151,32989308690452),(1152,90712930852902),(1153,38085074311360362433593388),(1156,68727664902197),(1157,454892702644117542),(1158,14094467165),(1159,69827377455136),(1160,67627213692964),(1162,16980336855),(1164,463926291520200745),(1167,1044949475913769093),(1168,1148522370530853014),(1169,563003283896442905),(1171,1148555905367113890),(1172,68723033899040),(1173,32947139744644019507281964),(1174,10805075984),(1175,11878760480),(1176,7674566190327542120583),(1177,127005539819670),(1178,436871705521209361),(1179,4686022489958167199788),(1180,83015275585556),(1181,563017029805252677),(1182,103366442524836),(1183,1139531663682060433),(1185,16711590052),(1186,1819512527466668073),(1187,103915996954786),(1188,2072723),(1189,141303955308668),(1193,101167217918125),(1195,990895282853126277),(1196,136901815607460),(1200,140754200355045),(1203,1720413),(1204,14430027923),(1205,136905708339381),(1206,1044961022799282309),(1208,120958896832659),(1209,7674638263316085088398),(1210,572010485164728352),(1212,15369732229),(1213,9371909852130196578344),(1215,147),(1217,1148553160883421371),(1218,120960977436832),(1219,12349284502),(1222,76170444054393367708303500),(1224,2048766033420227578026672261546020),(1225,990847447385677865),(1226,936844940499099784),(1227,1121523316177813639),(1228,990895283725664401),(1229,32039854985043497856811012),(1230,60480052568102),(1231,1026917481862799460),(1233,314473646016437503046470615084),(1234,990880989202030742),(1239,69827377872990),(1243,105011884302430),(1244,14765072517),(1246,101166815191190),(1248,10847144908894574551076),(1249,135252682408099),(1251,127558852305022),(1252,69827377856604),(1254,936845490254913671),(1256,1031425481885761669),(1257,1107986675551035542),(1258,1040435979876712623),(1259,1040435979876737174),(1261,69826371084375),(1262,8301827554674377588872),(1263,56631627399206),(1264,1071978770998018193),(1265,127008693616775),(1267,16980386002),(1269,69827377872958),(1270,17114243225),(1273,16711950520),(1274,16711647413),(1275,572025879535558743),(1277,463893304023654407),(1278,120957151789188),(1280,16846127300),(1281,238713322386694149),(1282,1008875592206417944),(1284,47833453633555),(1285,15503483006),(1286,12148048025),(1289,1148517422460141730),(1291,91812442480676),(1292,1148517422661386385),(1293,1026940575633997924),(1294,124809201172684),(1296,2072791),(1298,37480611536681379444654146),(1299,990899676469977110),(1302,936845490254913669),(1307,2089175),(1309,1761373),(1312,69822209974304),(1314,68725651243067),(1315,56631627382820),(1316,69827176046639),(1317,68725651120160),(1318,12617949348),(1319,454889953395154949),(1320,37480722203628425615786028),(1324,32039854998555396720312336),(1325,32038858743756181790359570),(1326,15503966423),(1329,2435204416456364179460),(1331,77379960255384546129690686),(1332,116011228922022),(1333,1148555359436914878),(1335,8389361723),(1338,136354073288824),(1339,2804215865172004241414),(1342,59380540940324),(1343,463924644199129120),(1344,224305472905220),(1345,828761849185288354),(1348,59380540940356),(1349,55531578957860),(1351,8523702366),(1352,8523595835),(1355,1044943978355630216),(1356,572024229395554336),(1357,113809185407112),(1358,2435204417556077133828),(1359,108312969494662),(1361,123709689569415),(1362,981897982155816976),(1367,119688342092277903713206338),(1368,1108013067185807526),(1371,1761413),(1373,135254360342735),(1375,1108003719927185542),(1376,15503335559),(1378,127556637565063),(1379,16712007849),(1381,1859804),(1382,990904630581133457),(1384,936844940499099788),(1388,8412530502476195242009),(1389,17114800360),(1397,140202431144134),(1398,8412683654553561759844),(1400,1148553160413692102),(1405,756688860172288040),(1408,17181909238),(1409,1148522370932563991),(1410,6789217058628868055173),(1411,1107986675349528711),(1412,855785096015429767),(1413,828750302635237509),(1417,6198795142532256833576),(1418,101165808427143),(1419,8412544059460740776068),(1420,7674638263316085088392),(1424,1153058410315161784),(1425,92369111253032),(1427,12617949353),(1428,122610311684236),(1429,563003285842878496),(1431,53327991848980),(1433,1802373),(1434,32988368936977),(1436,720660063086321797),(1437,135255434215631),(1438,1148545463832297679),(1439,69825498636355),(1440,1116975730447720568),(1442,1153061707440578750),(1445,1876178),(1446,70126147096801536703266948),(1447,104465954029703),(1449,140754602811582),(1451,1876183),(1452,129757943210148),(1453,65894242622850078675615876),(1454,2576128491667288936085707345477676),(1456,2089209),(1457,123153825849411),(1458,1720525),(1459,68723033915428),(1460,391835709717291015),(1461,1044961022799421573),(1462,10847149439983603220486),(1465,136904097587335),(1466,136905708339425),(1472,10773132750418941878293),(1473,16980304077),(1474,127557241962632),(1477,14430101639),(1480,1802387),(1481,15503909014),(1482,1876115),(1485,981897982155882520),(1486,923334691372802184),(1493,968378385436033174),(1496,981897982156013608),(1499,139103322128580),(1500,882795696649994373),(1501,139104060448956),(1505,16712122552),(1506,4564091872698032134110991810183208),(1507,67623992074276),(1508,1819512527668027438),(1509,16711999669),(1510,121504558719036),(1511,945863682411175996),(1512,15235514564),(1513,53327991832584),(1515,1567320846287716433),(1520,2028404386586195586886435954900998),(1521,32038674249289998237229062),(1522,1008926177124515936),(1523,1153060608801571021),(1524,262470492037476332790507159556),(1525,9335047910078071111704),(1527,454892702778335252),(1531,119687567288493311217205314),(1534,8117450187029408170116),(1538,32040297760945562395926534),(1539,53330475188249),(1541,1148543264271990884),(1542,129757741859012),(1544,144128933447737351),(1549,95669055668379),(1551,10847149441632870662150),(1552,549493036447842323),(1556,1842030525804879918),(1557,123709957996704),(1558,1802323),(1559,139103322169540),(1560,127005741097110),(1561,104465954054279),(1562,123155436830816),(1566,53330475089945),(1567,8191138089631076319382),(1568,69827176136751),(1569,136349576364152),(1570,9150598490336890331256),(1571,1117016417612955768),(1572,1148554259388268664),(1576,8412404431376664789092),(1581,463924642386616327),(1582,138548599619708),(1584,262474421489161483201370275844),(1586,88255274419400942389723140),(1588,34088014839825),(1590,8560329676284295921814),(1595,15503843494),(1602,135252279730326),(1604,436900846203306001),(1605,22541666254865),(1607,9408843893572164190248),(1614,999919526551486614),(1615,22541666271249),(1618,77380403053827703516528760),(1619,16980582631),(1620,123709823770784),(1627,391830761445163027),(1628,262473816140686350512724017158),(1629,2576128493479902843706461279911942),(1632,14905541226988136923168),(1640,14905446626656480796713),(1643,135252279582870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2727957 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x119c17184c30fd9 0x17bc2f480e90586 0x1c22187dd0876 0x168409081150fbe) (w 0x1f844ef899d06e6 0x7140e98751045a 0x111c2f9805b0fc6 0x3c2334121800e)) (q (w 0x1ddc3a881fb0fda 0x1f9407480f9020e 0x111c21d805b0fb2 0x110c10387eb0fba) (w 0x1f7c0ba87e9000e 0x230c3f6400f822a 0x1c2fb800f0312 0x3e09081150fbe))) (q (q (w 0x2ec0c482e50ed1 0x10ec2fb846701d2 0x3c00384430fba 0x2ee0ba81150fbe) (w 0x223402c809105c9 0x12ec26187ed066a 0x17bc2f4805b0176 0x1c22187dd0bee)) (q (w 0x3c08a87df02ea 0x125431e84f4800f 0x16626e83dc801f 0x24ea02dcb0513f9) (w 0x13640f14091879e 0x213453140bb89a2 0xc6018899a822b 0x5bc0af813515a1)))) (q (q (q (w 0x16ac2c141218152 0x3de07b8c5082eb 0x1cc422282f301b9 0x2a40538a1b044e) (w 0x3763d481590156 0x6264bf81070e61 0x5bc04d809701ba 0x286a06ec09d026a)) (q (w 0x2bb20f1c4d309b6 0x138450d41ed8212 0xcac06e41f789ce 0x103a06ec09b0f52) (w 0x99c02f80c38186 0x740b0838904be 0x4fc39881310212 0x37404b816f12e2))) (q (q (w 0x42604e81f70152 0x42409b81ed02b5 0x25c04e816f03ee 0x6240ad41098152) (w 0x25c0c44137826e 0x15602a80c283db 0x15402f83fd0195 0x58412f826704ba)) (q (w 0x1cc4098801d03da 0x5bc09b8971027e 0x2a406e8097013a 0x9740c4803a80ab) (w 0x261201dc09702de 0x14c38840c38946 0xec06540c18182 0x302c08480a90182))))) (q (q (q (q (w 0x286c1ff840b03c6 0x2740b780dd0186 0x25fc398403b80aa 0xcaa01dc0970076) (w 0x6240ac40558f52 0xec113812f00aa 0x2ac04b809b0f52 0x5bc06e80c31436)) (q (w 0xe5450d403b813a 0x20e4476883b096a 0x4f418083170922 0x1ea405580a90276) (w 0x156096803b02de 0x3241ed83ff1435 0x4ec09e82f1090e 0x5bc02a815b0f52))) (q (q (w 0x12ba02ac12d0076 0xfcc41140c18846 0x31406480610182 0x5543c08503027a) (w 0x15407480f702a6 0x4b401d816f0f52 0x121c25a8a1a80ab 0x4b40ac80ab02ba)) (q (w 0x5bc080813d02de 0xee02a812d0076 0x123a02ac3a7073d 0x4cc1fc40c189a6) (w 0x291206ec62b09be 0x124417540f7860e 0x4ce25388a28213 0x1a09bc3810731)))) (q (q (q (w 0x18340bc41538416 0xecc5fb8c8882ab 0x574206815882f3 0x78e1468c208313) (w 0x14602980510589 0x1e2a0f6c2330555 0xf2c5124087810e 0x7ee006881683ef)) (q (w 0x20520fec00d1025 0xf4401541ff801a 0xf0a103ca7d148e 0x1114229420b892a) (w 0x17445e484ac843b 0x7e2116c695043f 0x8740dd41f98a9a 0x36c00385710922))) (q (q (w 0x16f428885250326 0x1de42d681f912c2 0x2f820ddc54d0a22 0x9020fcc2a701be) (w 0x153428885fd0ace 0x138c64e41bb8376 0x9062ed8908847b 0x6f2121c5c31059)) (q (w 0x36c0038511035a 0xe2c10e801c835b 0xdb45c8874f132e 0x164c2918525007e) (w 0x61c417861b035a 0x153465382430a22 0x20bc1858bcd0a56 0x61c65382430a56)))))) (q (q (q (q (q (w 0x6ec06d80070a22 0xc3436d41878ace 0x6ee12082a6835b 0x2752084c1091325) (w 0xc2c08441bd8666 0x90656c8006843b 0x1dfc0e881651251 0x9d447c8b010372)) (q (w 0x154c2fe84370ec6 0x1d3c1b4891e84b3 0x14143b142138426 0x744185897f0426) (w 0x23e458081b90efe 0x7462a985fd04b2 0x7460e8859d0f91 0x1e944fa820f128d))) (q (q (w 0x74400382d50526 0x83e4a3814483a3 0x154c2fe8b7503a1 0xde222803683a3) (w 0x2ccc2f98b3b0c6d 0x76c13c421390fe 0x97647c877c84b3 0xe0c04283a70411)) (q (w 0x99e2ac81d108b6 0xe1c56285050ec1 0xc2c4bf82130e82 0x19fc40f825d0f8e) (w 0xb645e580070ab2 0x99c2fe85530c2a 0x84c2a982588427 0x154c13c425983a2)))) (q (q (q (w 0xd5a109c1d10426 0x964104836912fe 0x84c29e8559031a 0x8743eb41d183a2) (w 0xb54003894b158e 0x20ec2a985fd0c2a 0x7442ac8679030e 0x2ce4039835a830f)) (q (w 0x12f425940738246 0x6431b827283a3 0x84e25a8b9a8413 0x57a12cc9111211) (w 0x284a12ec0a9066e 0x99e12e813b0136 0x109c20d8aa303cd 0x9ce00c8b5a83cf))) (q (q (w 0x1dc215fcb690d29 0x1a161c4530c72 0x7413942e3928e 0xb9e24a864284e7) (w 0xbc630885e913cd 0x79a179c30b11d9 0x126c1fd83a3088e 0x12dc599433386ce)) (q (w 0x13dc45a897a866f 0xbde17b863086db 0x6221bfc26b0225 0x1ec5d8872b025a) (w 0x62609188c90b7e 0x1a1c3c4eb191d 0x13ac12342b18562 0x11cc081872a848f))))) (q (q (q (q (w 0x26921c4cab7113a 0xe2e3c88b3315f6 0xe7e4ab89710e55 0x22121d3c3d70989) (w 0xdcc1c98391017a 0x1f24219853a817b 0xfbc2d083f709f2 0x1f3c3e180f3110a)) (q (w 0x78a079c5850cae 0xdd463086bf0c3e 0x9ac52381a101e6 0xd2c2c485870682) (w 0x1f0c3e6850d1512 0x3ce18587cb0f9e 0x2d921c8c3e906f1 0x139c5d843938886))) (q (q (w 0x11321e1c487075b 0x2dc39580e501b2 0x17fc3c8850f16e6 0x2d5c1b485130786) (w 0x23240c388c1116a 0xc2c2758236816f 0x14fc591812481b3 0x5a43ac877505c2)) (q (w 0x36427b816302d6 0x121c5d8840d07fe 0x232430787d50922 0x16c09540d98976) (w 0x5a43ba82e1162a 0x1c307879102c6 0x18542908b1680b7 0x17a422c82c30ee2)))) (q (q (q (w 0x1c16a84530bee 0xa1c070814e8257 0x124c24a86bf0766 0xdb44918325064e) (w 0x1f3c3e184eb0fae 0x1caa11bc16907d2 0xecc34c80431666 0x13dc06f80e1092a)) (q (w 0x5a411b8b2b022e 0xfa425d87cf0f86 0xb0e16d8b06846f 0xd2c127814f0791) (w 0xb6e3e787c3068a 0xb6c1b6c49309ed 0x12ec1e584bb0616 0x94161872a85b7))) (q (q (w 0xf2c1d986b501c6 0x119c1b682db01a2 0x17a425d87cf0f86 0x8dc3ba83e90bee) (w 0x1f1c229843b088e 0xe4591807281a3 0x3440b1816b0eb2 0x10341ff82370eea)) (q (w 0x114c22284471762 0x1e4406c812b08b2 0x2dc3e388c90faa 0x1f5c11f840e8073) (w 0x2b41c08b61083a 0xdc5c8872b1762 0x1f1c01c88c91666 0x1ce3ea8491016e))))))) (q (q (q (q (q (q (w 0x26e401e898d0189 0x11641cf829d0e56 0x6640b1805b0362 0x1d640b487750072) (w 0x2c4c062405b82d6 0x26c09c8239114a 0x1cac03f8a9a81a3 0x26c068813b025a)) (q (w 0xe4055805b0332 0x1d640b181690eea 0x23bc2dd405b82d6 0x16c19684a5044e) (w 0xc2c47687d70bf6 0xe405580730f22 0x5ac3ac81630faa 0x4945858afa8073))) (q (q (w 0x58c307803905c2 0x5a43ba816b0eb2 0xe401b8bb08073 0x25ec27b40399192) (w 0x2d4a02dcbb1072a 0x25d43eb83350cf2 0x2dc3e388c900b6 0x1caa01cc0730072)) (q (w 0x9144b98099014e 0x4b409783210472 0x1e4409e8145127e 0x16e04e8ad1013a) (w 0x212a039c5951775 0x8ac5e3407f801a 0xc2411a834b1212 0x2de18c80068133)))) (q (q (q (w 0x1a068c1b5000d 0xacc00340d98352 0x4b616680068257 0x1a097c85f000d) (w 0xad4003413985aa 0x6660d780068277 0x1a0d4c2d1000d 0xa4c00341af85a6)) (q (w 0x6d60db80068363 0x7020dbc29d05c9 0xa740e141c1853a 0x8ae15680068387) (w 0x1a11ac31d000d 0x24f400342378636 0x8fe4ac80068473 0x1a149cc85000d))) (q (q (w 0x11e400342ad9286 0xad64f680068567 0x1a161c953000d 0x274400342cd93a6) (w 0xa5e14b800685a3 0x1a169c805000d 0x2a0c00342d5949a 0xb863dc800685b7)) (q (w 0x2d32101c203000d 0x286400342e5853a 0xc6e59380068633 0x1a18ec8bb000d) (w 0xefc00343219142 0xefe4eb8006873f 0x1a1e1cc31000d 0x22cc00343c99426))))) (q (q (q (q (w 0xf5e5b58006879f 0x4621f6c617000d 0xa740674119853a 0xfbe3128006819f) (w 0x8c206dc0db000d 0xa7415b4231853a 0xfce5068006856f 0x1a1fcc96b000d)) (q (w 0x99c0034087810e 0x1e107800684cf 0x1d0202dc29d00b5 0x1afa107c1070202) (w 0x26641e4429d8f7a 0xc140d643fd85c6 0x99c12e82e2835b 0x99e221886884bb))) (q (q (w 0x17621ffc8ed010d 0x100e47681850ab6 0x186c430848b16b9 0x103611785988817) (w 0x303220ac5eb0255 0x162a1b2c3650b22 0x1904484841b87a6 0x2a6435f441f8616)) (q (w 0x158432583a28843 0xaf40cd841a8847 0xe8a20dc20d0b92 0x2e540c882df0ac2) (w 0x107413942df86ce 0xb7c5ca844507b6 0xb7e5a5836708b2 0x2d2a1d1c4a903f9)))) (q (q (q (w 0xade1b38089056e 0xd9403e8b850039 0x17cc22282e506b6 0x64422889791722) (w 0x10621b2c56106ce 0x9cc172835b083a 0x15841b38191088e 0x7420e813685cb)) (q (w 0x128c1728b4a826f 0x108a172c365096a 0xd9425182e5056e 0xeea15bc56106ce) (w 0x17cc139813707ae 0x6444648b4b006e 0xd9c15b86590ac2 0x111c2228272826f))) (q (q (w 0x260c057822684e7 0x2be2d884eb081e 0xade27585e70d75 0x6ea172c05d17ed) (w 0x2da437843658616 0x1ac08e43d7823e 0x6dc0fa8482881f 0x2f442fb88c30592)) (q (w 0x181c16f836707f6 0xdfc4944367866a 0x2ccc591437f8faa 0x15c0ba81dc87f7) (w 0xfec17d816104c2 0x12ac26e8607066a 0x2f121fdc10f02e2 0x5c41fd877501f2)))))) (q (q (q (q (q (w 0x1374255897f072a 0xb8c06882d487f7 0x1cac2f8888f036e 0x7640ed8a6b124e) (w 0xcd417d897f0f22 0x124c37144198c0e 0x1b440d68a6f05ce 0x1b5c2d487430e96)) (q (w 0x29fc2d086730c32 0x1f34286899d03c2 0x14243e187cf0832 0x1dd40b487d30f8e) (w 0xbec0e283fb0f92 0xb9e32b8607066a 0x106625a85ef1135 0x3cc20980311971))) (q (q (w 0xd9c12787590f96 0xc2c491892906fe 0x12d41e387c30f9e 0x104428484f70926) (w 0x344bf816909f2 0x12ec3e68181070e 0x1f243e984e90f8e 0x2840a4403187f6)) (q (w 0x1cac0eb82e30792 0x10ec2328c61004a 0xd8c5e8803107de 0xcd417d87910f9e) (w 0x7bc25a83c70c0e 0x5a425d84f70926 0x1f1c4bf84190a12 0x1f243ba838709d2)))) (q (q (q (w 0xc63e687d307f6 0xb8c12281b70af9 0x27c1b7814907ce 0xc40ec81db0e56) (w 0x25fc25a84f90822 0xbec3c884bb070e 0x1dd40b48607066a 0x22da018c3fb0f92)) (q (w 0xc2c04c81f90512 0x2863ba87c3036e 0x1c8a079c1370f95 0x1f3c4d1822f0306) (w 0x19040c283d30f86 0x5264d785a30c36 0x1f240ecc43307b9 0x7e643084bb0986))) (q (q (w 0x59401642458a12 0x68c1e38759082e 0x7cc100872b1762 0x2c8c0b884ab12fe) (w 0xb63e48433004a 0x294016820b0011 0x1314354871b0d2a 0x7bc09b87cb0dae)) (q (w 0x186c3e187cf0cba 0xc8c1bb83750a12 0x30aa016c245064a 0x12ec0ec40a58866) (w 0x14244fb87c9135e 0xc345f185368403 0x11942ee843d0292 0x80432e802d0302))))) (q (q (q (q (w 0x14243e78327064a 0xd12016c50903f2 0xae45d84149874e 0x80633e8b4483f3) (w 0x7e2122c4ab0ca5 0x4cc5d841f98b72 0x134c0524245848a 0x23f2122c171048a)) (q (w 0xf54004802d0926 0x2e44fb87c30f9e 0x9143e484c3001e 0x23f2144c5090c36) (w 0x1f3c0b4802d0286 0x3c05c89f70f86 0x10f4284861b0986 0x9143e4828911f6))) (q (q (w 0x1f2c01882e6805b 0xfac23580e9026e 0x116c30784c109f2 0xb40b487d7021e) (w 0xf22144c2450f92 0x6c4171813b036a 0xbec05087cb03ae 0x25fc01882e70e56)) (q (w 0xa1c0128607066a 0x1f0c3c880e901da 0x1a62012c10f08b6 0x11ac013811b0092) (w 0xf2c24983b3004a 0x1f0c3e781ef09ee 0x5a43eb85090c1e 0xa2412287c9005a)))) (q (q (q (w 0xdfc18c8112804b 0x18c3ac83a112fe 0x1f241ca81690f22 0xb43eb800d048a) (w 0x13ec20880ae8063 0x17bc22b890d0c6e 0x12ec0b48a9f085a 0x884009897f0c0e)) (q (w 0xb43eb87910792 0x4e12287c9004a 0x1864024c9670c81 0xc0421680a18bde) (w 0xf2411080130276 0x9425d85090f22 0x4e0d8802d0fae 0x2dc057c0d10275))) (q (q (w 0x3ca009c1b10026 0x4c59180f385ce 0x1f0c5318a0906e6 0x9c25d810f0c1e) (w 0x5a408d8031022e 0x116c01680250fae 0x1c52009c2450f92 0x1a6435883b10f4e)) (q (w 0x24a406f824f0d1e 0x4c491830b0132 0xa2428487c30f9e 0xc40138117004a) (w 0x1f2401681690236 0x3a40794013848a 0x1f5c01284bb0026 0x116c307810f005a)))))))) (q (q (q (q (q (q (q (w 0x1dd446289868027 0x4c3ba80f90026 0xc6404b86e6804b 0xc8c07c8188805b) (w 0x9143e4816b068a 0xe54009877502da 0xc628480250616 0x16e25a843100b5)) (q (w 0xcbc196826312e5 0x109429f8afb048e 0x16c5d883870156 0x943c880310eb2) (w 0xe54009877502da 0x23b4248838a8063 0x5b401887d70616 0x4c3ba80250a12))) (q (q (w 0x8bc48784208027 0x31041a584950926 0xc2c476890902d2 0x12fc1b640258c36) (w 0x16e27083ac8063 0x1f1a079c4b51599 0xe22089c0130726 0x1e44089805b01ca)) (q (w 0x22d202dc0130f8e 0x4c3e3805b0946 0x114c0f385008027 0xdc2558b9102e2) (w 0x6e401c405b8f22 0x4c3e9805b0f92 0x16e00987d30c02 0x39600981470fa5)))) (q (q (q (w 0x16c26d817103f1 0x1f4c07280390f92 0xe43e486850026 0x4e00987d301ca) (w 0x2f8a01cc60107f1 0xc0c47f404f809e 0x2924126806e80b7 0x3962d289ea80df)) (q (w 0x80a02fc0ad00bd 0x2a02056c1b1035e 0x280c11641138d32 0x1edc4de82da8313) (w 0x310a0dac1a90362 0x20220dac1b502a6 0x1d6009808100ea 0x1e7c08281530e99))) (q (q (w 0xce401581f083af 0x18ec545851f0816 0x79e0d686fb060a 0x161c20583391381) (w 0x4c36581e71392 0x4ec18d86d50326 0x1b5c0d88301060a 0x30b447d41e78c36)) (q (w 0x24dc1d583d5092e 0xc942628b5d0e3e 0x61420384910b0e 0x1e1409481e711da) (w 0x36c3c086d70a5a 0x7cc5cd40db8c36 0x58c05241e78266 0x29243bf84bb0692))))) (q (q (q (q (w 0x36c19380b90942 0xce420540db8c36 0x1bea0fcc30504da 0x7a401581c7035a) (w 0x291c04881f903e2 0x4ec18d81930026 0x6c43c281290602 0x32a40f3402b8c36)) (q (w 0x26bc105877f0866 0xd0c0b1832516ba 0x31043c281290696 0x1d320f3c4910c36) (w 0x25fc0b78a2d139a 0xcc461941f9886e 0x54c4bf82db0e9a 0x1d4c13a80130352))) (q (q (w 0x161c0f3826b03f2 0x2d401583ff030a 0x1dcc09b87810a1a 0xae3c1878b0362) (w 0xf642d184c907e9 0x1e2c06d802a83cf 0xf0a015c00d0f1a 0x36e0d881a903ae)) (q (w 0x1df44bf8a9f01f5 0x8d40d8813b0056 0x2d942028bea81f7 0x434221860d08a6) (w 0x3ee015877d01f6 0x183425d82bb11d5 0xac3be88610562 0x1904180830b0362)))) (q (q (q (w 0x43630d86570646 0x82c3be858f0efd 0x4a418583050056 0x13cc39141d78cae) (w 0x75c1a2818507a6 0x122c2d1810d08fe 0x1e14094886113d6 0x4a086c61b0646)) (q (w 0x95406d82d51202 0xac272877d1492 0xdc41808305061a 0x21844f5840707ee) (w 0x186c32b87850252 0x36e191810d0f06 0x1e32086c729092d 0xbc206dc0db066a))) (q (q (w 0x6220ebc56b0cfe 0xc03841f993f6 0x2924520400381e2 0x1c1c1d98149035a) (w 0x186c0b5805d0062 0xc6458c83c88293 0xf3c40441ad932a 0x8b60cd82588407)) (q (w 0x91627384e117c9 0xd2c19282710db5 0x9362e88c29068a 0x270c16381cf05c5) (w 0x31212ac1a90362 0x73c12cc25b05a6 0xb4404b83c90152 0x41c080874d025a)))))) (q (q (q (q (q (w 0x181c0d8888f058e 0x10c40644271866a 0x12d400380a904b6 0x91c5cd8007813a) (w 0x181c0d882cf047a 0x312064c33501fe 0x31605480970106 0xa2627586371651)) (q (w 0xdbc041822b1771 0x25c31b8b9b028a 0x1d341ca802d0457 0x9c406481070202) (w 0x58c0b582b50ea6 0x17343a640c981fe 0x3243bf8101020e 0xe7c13282ce84e3))) (q (q (w 0x6c426e833504e2 0x3243bf860702c6 0x6c416e40c9856a 0x9940d4888e84cb) (w 0x1c5f242658362 0xcd4461823d048e 0x6c413287a50ec6 0x3240b4816502c6)) (q (w 0x31618c80c4800f 0x3141e482e3015d 0x1d8c61a87a50362 0x8c255857e818b) (w 0xaa424f801884cb 0x99426e867d0402 0x31430381070202 0x3240b28169000e)))) (q (q (q (w 0x5d2003c33502c6 0x2f92062c00709ba 0x53401682950862 0xa24535825d0c5a) (w 0x1e9461a8097072a 0x58c0b281690ec6 0x32600380c5066a 0xc04016822b0561)) (q (w 0xa240438a6b0142 0x1d4c04b800d072a 0x1df43a68a0502d6 0x40406480ff0f12) (w 0x58c0d8833501de 0x42c00381870cae 0x6f416d402d818a 0x6c401681af099a))) (q (q (w 0xff2016c0070a5a 0x5ac3a982470426 0x2860b1823d0efe 0x1d8c12380f317c9) (w 0xb8c050816502d2 0x24cc461823d031a 0x58c0d880c5066a 0x1e15a8007005a)) (q (w 0x492016c6010525 0x2860d780f902c6 0xcc454f81071611 0xb6c4bf8457082a) (w 0x17a40d884ab0aca 0xae015877c818b 0xb82029c0531261 0xb6c158833104aa))))) (q (q (q (q (w 0x3140d884ab0aca 0x1d4c0b48762818b 0x5940b5877e8193 0x49616682da81df) (w 0x6c4306810b19ae 0x1e940d8812482d7 0x54c0548258824b 0x25c19582c705b6)) (q (w 0x30d40bac2d1025a 0x4963d281b1024a 0x1054180803f179d 0xfe2f48c350566) (w 0xb4c162825b0919 0xc840a9832b05c6 0x6be0d882d1025a 0xcc43a780510919))) (q (q (w 0x6c416d897f04fa 0x7f4416803f035e 0x5a43d2882f024a 0x3bc064816b0056) (w 0x58c00380c50142 0x316016882a807f 0x5a4092c02d0f11 0x316050803f018a)) (q (w 0x1d340b5c60102e9 0x5d60d880ff0f12 0x1e94415816b1869 0x41c080817502d2) (w 0x6c407780c9018a 0x31601f80a102c6 0xd605484350069 0x96c01a89f31885)))) (q (q (q (w 0x25c16980c682d7 0x310c62281b505a2 0x29a42f286010182 0xcc4054816b058e) (w 0x6c416d40c78362 0x5ac4f987b682d7 0x31401f8163018e 0xb1c13a8a16818f)) (q (w 0x54c19581930026 0x4043a682c3055a 0x1e243a98601020e 0xfc05081b101fe) (w 0x27cc3b54153818e 0xfc063815302ca 0xb43b540c7818a 0x494063803f02ca))) (q (q (w 0xb6063803f0142 0x2c840ee867100a5 0x8fc21c86850c26 0x335c16582cd05c6) (w 0x58c0d881870c02 0x14e01680c7018a 0x144623809d1261 0x29c13d832b0a0e)) (q (w 0x2032028c4390f6e 0x7740608ad1013a 0x5dc0da85e50bd2 0x10e409783bf058a) (w 0x4b4101412580a2 0x494198832b05c6 0xb402987b700a2 0x58c01f80c5018e))))))) (q (q (q (q (q (q (w 0x161c0488a88805b 0x16942d1808c807f 0x14e30d866110c2 0x1b5452781ef0d1d) (w 0xc9c19e832516ba 0x72436b803f00a6 0x2bc61f40538c36 0x15c130874d05c6)) (q (w 0x2eac14b84d702c2 0x102046c10b0362 0xf941ef8249017e 0x1d345cd814501a2) (w 0x2ac09880b70136 0x5840ae831300ae 0x42c0d88bab052e 0x139c1c98b9a8083))) (q (q (w 0x3bc064804109c2 0x3fc0b180db011a 0xb409c87890056 0x21a015c0070142) (w 0x1c3c4802b01f6 0xae01681390142 0x72020c6830639 0x2ff202bc10702ee)) (q (w 0x51404e805706ae 0x25c44ab813f0262 0x15c4cc832a80af 0xd6c16085f880af) (w 0x287417b81590042 0x134c09a809d003a 0x2a42cd803509b6 0xb8c195827d0242)))) (q (q (q (w 0xd621c81b1016e 0x2360af82bb02b5 0x10401a84ab00ad 0xd60038163005a) (w 0x2a92020c4db0149 0x4f404f803d0cbe 0x12ac083814d0046 0x17a41f1403d92fe)) (q (w 0x54455282cf027a 0xf405284d302ae 0xf625581b10162 0x4fc0ac833105c5) (w 0x4c40998aa480af 0x594255816300ae 0x173401140578056 0x10401e8057020e))) (q (q (w 0x5940b1803512fe 0x134c1e240358056 0x12ac0bf81331856 0x5c00d80230872) (w 0x5940b18035003e 0x22d440940358056 0x125c1d584e500a6 0x23b40c2849107a6)) (q (w 0x1314193833b0e3e 0x186c36b89af10c2 0x209c3f981a90026 0xb4003882f1522) (w 0xf60158169006a 0xf4416815503f9 0x1e9401681391056 0xf60158169006a))))) (q (q (q (q (w 0xd401e81371045 0x24fa01ec02b02d2 0xa0c3738be50972 0x245418982190136) (w 0x1e9409c882b03fa 0x10c40988be48083 0x16141248a6710c6 0x186c47689c90676)) (q (w 0xa0c04d86e7016e 0x10c413d405382c6 0x1d3c09880a7003a 0x14c24889570282) (w 0x2dc04d82830dce 0x1a1c3d282970626 0xf425d8041105a 0x58c05081650192))) (q (q (w 0x4e401a8007105e 0x14e0158169005a 0x9ec04689951835 0x7c421280ab00c2) (w 0x3cc061819317ca 0x100c180833f05aa 0x20b402988130992 0x58c01e84bb0082)) (q (w 0x59406481a90026 0x209c3d287f30142 0xb401a8007105e 0x20ba003c02b02d2) (w 0x163c3a7402b8b1e 0xd648c8240805b 0xd5a01ec4770401 0x32a41e240418322)))) (q (q (q (w 0x23b4248817103e6 0xd8c1ab85cf0866 0x80423b880880a7 0x15e1ab85b516c2) (w 0x84435b84d10789 0x15e1b1835700ae 0x1eec00681d70f6d 0x1d0402b873700a6)) (q (w 0x1a4a029c3570b1e 0x294439a84bf1522 0xf4c27d40578b1a 0x78453f8057079a) (w 0x14341a6872702d2 0x1d1c5448a470466 0x1d3c39b873106be 0x1eec3a0821500a6))) (q (q (w 0x15e1ab808506ae 0xdb2042c08506ad 0x1b74371808d8ab6 0x7842e7834b04ee) (w 0xa84238409182d2 0x52405e87bf0c0a 0x29fc1a5809104d6 0x161c1b181690b9e)) (q (w 0xd454482330b0a 0x2143a3850d148e 0xd7c1a6872700ae 0x1cc4029874f06ae) (w 0xd5c07f87410886 0x15e07f8356806b 0xc654c8031118d 0x2782042c61b0986)))))) (q (q (q (q (q (w 0xf1405e84eb0b62 0x1efc50583950e8e 0x93c2c38023010a 0xbbc1a2826b045e) (w 0x167c2e781830c6a 0xd34393800d0e66 0xd4398821b06be 0x14c3a7816906c6)) (q (w 0xfe2048c05706ae 0x15ac3a386011232 0xd7c04887b7030e 0x2482048c73106ae) (w 0x2760c6818f01d2 0x46c030856f0409 0x161c04287bf013a 0xc8c135822f049e))) (q (q (w 0x173c23a81830c6a 0x1c9c006873302d2 0x63454f835f069a 0x1d3c02b873106ae) (w 0x244009803500a6 0x14e4568012806b 0xd5c01a87b70122 0x183438740358082)) (q (w 0x1d3c120808b036e 0x6340c7845b185e 0x127400980ff021e 0x243a74041806a) (w 0x1cdc2288bb70922 0x15ac0dc8adb0bd2 0xd43a083150f6e 0x106399804101fe)))) (q (q (q (w 0x1eda02bc0351181 0x10402b83150ff2 0xd432a40418e66 0x106399804106b6) (w 0x2ea042c56f0025 0x42c107408b89aa 0x27e26b82448123 0x8c2050c0ef0191)) (q (w 0x5bc0d140a78af6 0x5600a803a815f 0x267a01dc5751255 0x15d42674015802a) (w 0x2de1a7899a8163 0x1ba05dc1910665 0x186c620406f84a2 0x2fe1ba81e6817b))) (q (q (w 0x4a023c50d008d 0x9fc00940c38ada 0x31e1408012818b 0x4a064c1ab0025) (w 0x158c00940d181b2 0x3be2a8801281b3 0x4a079c5570025 0xa1400940fb85b2)) (q (w 0x23e04780128217 0x4a040c0810025 0x664009407d80fa 0x49616b80128243) (w 0x4a096c1a90025 0x754009412f839e 0x4d60d980128263 0x4a044c0890025))))) (q (q (q (q (w 0x74c009413d83ea 0x4e1028012827f 0x6fa0a0c1df03b9 0x77c0e0414583be) (w 0x24e0ef8092829b 0x15120a8c1df036d 0x23c54b41538262 0x16941114155810a)) (q (w 0x56606c852682af 0x2024061813d1155 0x56e3018af0827b 0x56c3a381e10539) (w 0x130425e81370e62 0x29bc52584f709f6 0xd74393834d02d2 0x1041ad890d06b2))) (q (q (w 0x240a0aec74f006a 0x2d9c0c18c0704de 0x53411481550046 0x1c9c5cd81370386) (w 0xedc1ac8193006a 0x1d3c0c583bb0782 0x8e020830b0cae 0x3fc1ad803508a9)) (q (w 0x182c0a940ff821e 0x271c1ac8540821f 0x53639b835d0b56 0x1bdc0368717051d) (w 0x24644fd836114ee 0x13dc25d8a5d0e8e 0x8b40cd85870c76 0x280c09b87310212)))) (q (q (q (w 0x54e02080ff0e9a 0x2fa20aac0f30299 0x32e404a80df092a 0x14340238a7f0e32) (w 0x93c04681550e8e 0x564398834b180e 0x9439b86050046 0x13bc0b4830b02a6)) (q (w 0xd7401a8727069a 0xb407f874d0082 0x54e01a8580805b 0x57e0b2854f1981) (w 0xa943d585e10095 0x5865b481888097 0x1a3c4a2841b0761 0x1cfc3fe80df0d2a))) (q (q (w 0xc2c1eb8b691406 0x9dc24a817882c7 0x1a3c34c86dd0762 0x32e407080df085e) (w 0x93c0b4830b011a 0x180c0aa416b9246 0x1cc40b580470e8e 0x264127816302b2)) (q (w 0x24a439b80231246 0x1c9c1a68169004a 0x1d3c1ae80350082 0x1d0407f874d02a6) (w 0xb61f68023805a 0x88411f81410279 0xbe431882f7058e 0x15941ad83c10bf2))))))))) (q (q (q (q (q (q (q (q (w 0x180409c802d0cf2 0x104319835d0362 0xb60118809030e 0x11c0f0868f0761) (w 0x43c2b28358827b 0x3cc011835d025a 0x54e05b84ec821f 0x2e0401480070239)) (q (w 0xa607f874d0046 0x291c103800714ed 0x1bcc0a980010052 0xd3438386e10d8e) (w 0x143405a80230e4e 0x1d1c05f861b007e 0x15c3a08041021e 0x296a000c0ff0e9a))) (q (q (w 0x178c2d2886103de 0x421e89db098e 0x8c393861b016a 0x1d3408787470a1a) (w 0x15c3a0804101fe 0xd643f3815c8003 0x439b812d0aca 0x3fc3a68035010a)) (q (w 0x602b87410046 0xa61da838f0fcd 0x1ac421d861f0295 0xd2c04a840d121a) (w 0x23542e78475011a 0x784014874f02ba 0xd4393834d000e 0x3fc3a680230c66)))) (q (q (q (w 0x143402b87410082 0x1cdc303814d0e8e 0x2dc52340298e62 0xd2c04a81e5092a) (w 0x173c0e8811b004e 0x57446a8477013a 0x1d34393834d0e9e 0x15c3a0804101fe)) (q (w 0xe3a04ac001005a 0x15c0168359007a 0xe6c1488092807b 0x254219867d007a) (w 0xa42aa8747000e 0x3fc01180350e6e 0xd1a014c7310002 0x1c1c5ae843d03de))) (q (q (w 0x186c28680bf007e 0x116201ec2170db2 0xd440083590b6a 0x130c0a180d4807f) (w 0x182c59d803f0e9e 0x1b6c3a5803d0e8e 0x1c2e8890f0dae 0x8c1ae8727069a)) (q (w 0x15c3a080ff0e9a 0xa4020861b0002 0x2772000c1370e62 0x8e04b810b02fa) (w 0x1e2a014c99d1071 0xbc0d2403d801a 0xc1c14585c9054e 0x44a01fc6c30da2))))) (q (q (q (q (w 0x18dc5994041949e 0x2bac25180dc8127 0xfca04ac2670126 0x4d44b6409d8242) (w 0x15205bc0ef0a22 0x50202ac0f30706 0x41420082c904be 0x4bc11340dd8536)) (q (w 0x3f407a802c81df 0x208c10e80ac805b 0x7f441680f905be 0x2b622d823b1056) (w 0x3d607c8125130d 0x66c02540ad815a 0x78c071404b87a6 0x3f618388fe81c7))) (q (q (w 0x3fe23483f108cd 0x146a072c32701c9 0x4a082c589033e 0x4dc41c40c98192) (w 0x7400c8000821f 0x34411c40198042 0x204a00ec12d046e 0x1b1439c4021815a)) (q (w 0x12041dc40d1834a 0x346068841e8227 0xd92055c0ab0031 0x172209ac0fd0076) (w 0x384358861f01a2 0x1b7413b805d026a 0x60c1a2824f007e 0xfe18581690132)))) (q (q (q (w 0x3f4153844b0d61 0x11c1bc8b6c81a3 0x2c0c08b41358a1a 0x843bf414b854e) (w 0x26c06280cc8043 0x33441a2409b82de 0x94c0e640c58692 0x3360cd890b03e2)) (q (w 0x20a6c26d02c5 0x2640a6415380ee 0x20a6c1690306 0x5e00f80170036) (w 0x6e10680b10579 0xe0c1cc83db08a5 0x32a00fc3630886 0x2ae0b78b9d0156))) (q (q (w 0x109400c40b18216 0x5560858b9d0156 0x56630680dd0e6d 0x5760ca88f10075) (w 0xb14114829901dd 0x5bc0aa40ef8592 0x22c4058876a82ab 0x232440640b194ea)) (q (w 0x5c2218869012a 0xc8c07784c4812b 0xa6416440ef802e 0x58e00b832b044e) (w 0x5d625a84a30031 0x1872064c0890191 0x2241b483bd06fa 0x1bb455f40938126)))))) (q (q (q (q (q (w 0x110c306817792fe 0xbcc510885282f3 0x25604a88551476 0xb8a0bec017062d) (w 0x5c1dd417f802e 0x63600b82da8317 0xcaa0c7c0170631 0x5c1e44191802e)) (q (w 0x66600b8c6c832b 0xaba0cfc0170a0d 0x5c49f41a3802e 0x6a600b8262834b) (w 0x1c4a0d5c01709f9 0x5c0d641af802e 0x6ce00b82fc835b 0x6200bc01700a9))) (q (q (w 0x2e2c0c540558182 0x1bb443f81588183 0x17fc221817682b3 0x7644154095812a) (w 0x62e25d81778986 0x37c0dacc6108d5 0x10cc02c41b781c2 0x6f621b831080b3)) (q (w 0x1daa0b3c1671821 0x31240d741bd837a 0x4c413c41bf85da 0x68e0d1870c8383) (w 0x40462180750045 0x1d6269819e8047 0x12dc0c581af10a9 0x40625d881d10a6)))) (q (q (q (w 0x25425d81771039 0x1a434782e482ef 0xc4419781a88317 0x3ac0c5876b02de) (w 0x47408b80e901da 0x12ec423880712fe 0x4041ca8a7502d2 0x20740bb88550f12)) (q (w 0x1254285418b812a 0x46c143819f8766 0x5a41858847100e 0x20dc40e84c1097a) (w 0x38404a8101026e 0x67a0d7c7890316 0x2aa0cfc0630de2 0x1840cf876b125e))) (q (q (w 0x20dc53a818b035e 0x12f42608137072a 0x2074423880702d2 0x254080830b0f12) (w 0x20aa055c17710aa 0x5dc42a80ab01ce 0x1941a240ab8976 0x20dc4238807022e)) (q (w 0x20743c48169026e 0x42c1884065812a 0x4065e9878881cf 0x31a2085c0690d29) (w 0x1a3c34a86d5098a 0x10dc073417780d2 0x3b40bb876b01cf 0x5a465b8101022e))))) (q (q (q (q (w 0x25fc03283030612 0x25440e8807108e 0x66c0fc40658f12 0x211c40380650203) (w 0x32dc09b88371082 0x214c08c878902d2 0x2152032c095103a 0x214c25b80650346)) (q (w 0x1a0c1d28ca480cb 0x12dc032882b0866 0x32ec491406590a6 0x3b4423880710aa) (w 0x20741858169022e 0x19409b8837012a 0x3f42ea418b8f12 0xc2c0b4811701d6))) (q (q (w 0x211c5e987d100d2 0x62c1ca80b1100e 0x4dc41b8095103a 0xc420d7c78900ca) (w 0x223c3b582990352 0x29d40d781511916 0x3a44bf818b072a 0x62e3c48169022e)) (q (w 0x1a40d4c69502bd 0x26c03a41af8616 0x1d63b584330162 0x50436a82290af9) (w 0x1ac16280510d1e 0x1dac4ca807502a2 0x3b408e8061035e 0x201c08b8cb701d2)))) (q (q (q (w 0x25440e8433108e 0xc8c0c5882b02e2 0x1e241a28325064e 0x19642a80650616) (w 0x1dac458802300e9 0x17344bf80008047 0x1dac0b8805100eb 0x1940b2802302a2)) (q (w 0x8e0c5882b0f12 0x20ac011810700e9 0x16441540238316 0x8e011818b00a3) (w 0x203202fc38100bd 0x310c09f805f006e 0x25fc1b18369006a 0x46c0308a27006b))) (q (q (w 0x207425b81690156 0x131202fc789012a 0x6f2032c345166a 0x1a541a5806504d6) (w 0x211c403805f01da 0x25fc0b480df01c2 0x8c42a8095103a 0x18c0bb405f8f12)) (q (w 0xd422b84450162 0x12dc423880700c2 0x694137876a806b 0x1b54262824b187a) (w 0x46c076868f0d2a 0x17c1848303006a 0x37c0708847100e 0x207401184b702d2))))))) (q (q (q (q (q (q (w 0xd63c48855012a 0xd40b480df0201 0x211c40381191082 0x21540118137106e) (w 0xd63c48095103a 0x211c0da81c11081 0x21ac1b680df01c2 0x5a404a881d10aa)) (q (w 0x214c3c480230156 0x6a202fc085006a 0x39c3b5805f01da 0x37c0708847100e) (w 0xd4429830b12fe 0x8c04a881d10aa 0xafc262405f8f12 0x186c491805f0dae))) (q (q (w 0x201c0b4803510a6 0x20dc06f80e1108e 0x21543c48023026e 0x30aa01ac095103a) (w 0x10cc0998171188e 0x6fa01ac0351056 0x210202fc035096e 0xdcc1ba8bd102b6)) (q (w 0xfa4406846b06c6 0x1840cf811a80c3 0x211c40384f70922 0x20740b480ab06da) (w 0xc2c09b8837012a 0xe54058805f10a6 0x18601a87890046 0x20341f4886b0765)))) (q (q (q (w 0xeca031c847100e 0xa1c03183c71912 0x211c40380b100c2 0x5a4055836d01c2) (w 0x17c4298095103a 0xd43c48023072a 0x58c5a080ce8047 0x25fc188827d0506)) (q (w 0xe5453a816f0c0e 0x13dc2488151006a 0x5a402f80ab0046 0x14143b540618f12) (w 0x1e24185802300c2 0x150a011c05f10a6 0x181c2d581311596 0x8c028405f810a))) (q (q (w 0xcc42e24023806a 0x5b407c8172806b 0x51c40f40238046 0x1860fb84f680a3) (w 0x66c031c51503f1 0x22403e80008137 0x226083800080fb 0x1c1c1a2893901dd)) (q (w 0x1e5c18584950926 0xc2c476861b02d2 0x25c1c281548157 0x57c3b0816f0102) (w 0xecc37880430e82 0xc2c24a84930e0e 0x2ac30d879712fe 0x205c028860101f6))))) (q (q (q (q (w 0x1fbc40c8023030e 0x14418588ed012a 0x122040c023012a 0x204c34286110bd2) (w 0xc2c061861b0102 0x12604a802300a2 0x12441088a90af1 0x2052024c023012a)) (q (w 0x25e04a8081826e 0x5bc51681530195 0x12408480968157 0x25401180510616) (w 0x14602980228093 0x12541b681b7165d 0x20ea04ac4c312ea 0x10c0004097826e))) (q (q (w 0x12442628b330d2a 0x13dc1a286d712fe 0x5a426185151406 0x66c185861b104a) (w 0x2c0441888430d0a 0x1fec41e81370372 0x8c3008051030e 0x3b40c440b18092)) (q (w 0x2f43fe40c381d6 0x33e0a380228197 0x2560b480c30129 0x33c09b809b1071) (w 0x5a40588051012a 0x130c59f8a8f0092 0x1a1458040498092 0x14204ac1371046)))) (q (q (q (w 0x90c3008095043a 0x1260118049019e 0x25c0dc821d10ad 0x8c300804900a2) (w 0x12601186010af2 0x1e2a04ac1370f01 0x8ec0118049028e 0x42404a40978046)) (q (w 0x25c11d80490616 0x2011c0510046 0x7ec42140498412 0x14cc027853480a3) (w 0xf4c2d9873c809f 0x2d3a04bc2bd0836 0xa7c421409b83b6 0x211451b88168163))) (q (q (w 0x215c51b881e8187 0x116c0e08050819f 0x2c441240e78046 0x3be38485168163) (w 0x3563a28aaf01a9 0x3ee2bb89f7104d 0x66441180b71869 0x3cc09882290dae)) (q (w 0x942d98825098a 0x23b41e980a706e2 0x2de30d89090616 0x4064098a37105d) (w 0x3dc24980ef0035 0x6e14585c9057a 0x1be03783271879 0x3be3f78a37101d)))))) (q (q (q (q (q (w 0x6ea083c00d1059 0x243a09fc30f03da 0x124c46386bf09e6 0x4120a0c61b0f2e) (w 0x11408e41538a1a 0x474001815b822e 0x5e40284003822e 0x20ec51b881482c7)) (q (w 0x23e047815482cb 0x55652e8b83013d 0x13da0b1c1630045 0x5ce52e84bb1476) (w 0x6ac00085ed08d9 0x86406385970192 0xbd2063c13101e6 0x1114139864b0b2a))) (q (q (w 0x66404883690caa 0x3cc4bf84b7018e 0x4c43058ab10262 0x58c0798173103e) (w 0x163c41640c782d2 0x16bc0be40c982aa 0x1ce341807317ce 0x2ac4039851d0031)) (q (w 0x4c430584330d06 0x3cc064881f1026 0x5a039c0c70162 0x5e1c1896900fa) (w 0x62058c7fb0fde 0x2e0c04989490182 0x7c00c4093922a 0x7e52e84e709c2)))) (q (q (q (w 0x25fc03a807d13c5 0x3cc07381070183 0x31e011845b00a2 0x32659e85b7056d) (w 0x4c463b817500bd 0x39e02c810680bf 0x144063805f10ad 0x8c039845b001a)) (q (w 0x13e45eb84f680e7 0x30f42f186210cb6 0x35c5f781e505fe 0x1140c4828d0a2a) (w 0x1c7c1268117023a 0x122022c169043e 0xe3455d810309c2 0x18242218b9314ba))) (q (q (w 0x216a024ca211086 0x15f4500831f0b2e 0x46c00080e906d2 0x10c03384b712fe) (w 0x87c50180df0d2a 0x20640288169008a 0x9ca022c0230fde 0x279c09985f31676)) (q (w 0x54402288130c16 0x14408c80730c1e 0x2082022c0230092 0x14402281190b8e) (w 0x582022c0230092 0x19e261816903de 0x26c3b683230f5d 0x19c08380751582))))) (q (q (q (q (w 0x144039860f02a2 0x11440f884b1016 0x95a028c0230092 0x1b3406280cd0672) (w 0x20e40cd85150d2a 0x5a45b48a03026e 0x207c425880b00e6 0x215c0738049008a)) (q (w 0x124022881f00a2 0x1fc02640458046 0x143453f81348093 0x3c4034828d18ca) (w 0x1c0c36286cb0006 0x1b6436a86a30d2e 0x53c08b811d02b6 0x192001c16900b6))) (q (q (w 0x1a7c08d80711792 0x11c21780110d2a 0x38406f8137102a 0x1fbc0b4806f0006) (w 0x28840228023001a 0x2062001c0230092 0x12dc0d1401180fe 0x8c028c00d1042)) (q (w 0x7fa001ca210006 0x18c0cd8065826e 0x126011804902d2 0x288402484490fdd) (w 0x12600180450046 0x14b451b844302b1 0x544024802300a2 0x114011860f0006)))) (q (q (q (w 0x40c19b80568007 0x27c0d9889d08e6 0xc9c1b540499706 0xde2028c5a5038e) (w 0x1c0c0278b6d0b46 0x13e36886c90db2 0x1cba024c0030091 0xfc429484cb0e02)) (q (w 0x19942eb86210a66 0x15e2d283270cc2 0x2ea027c7d1009d 0x16c027406981b2) (w 0xe4460f404f8a1a 0x232436486ff04e6 0x2054027842f13ce 0x1f4000804300d2))) (q (q (w 0x4425489490b9a 0x42a008c02303fa 0x45c08e815b01d6 0x8c0068010809f) (w 0x4400680568023 0x11400180490046 0x1fcc2c787ee8023 0x2024c0230892)) (q (w 0x1834376887f01ba 0x8c032852d0886 0x1eac377804080af 0x27ec28a8a7d07a2) (w 0x12402b819b1232 0x183c008815100a2 0x8c02280030092 0xae51b802a8023)))))))) (q (q (q (q (q (q (w 0x10cc27f81330115 0x341d188210cee 0x44011802b03fa 0xf841ce40038006) (w 0x1f41b98085026e 0x276c4bf88fb0b42 0x13e40308411087a 0x183c0b486870286)) (q (w 0x13bc32b884b1016 0xc0bc881f0986 0x212c03340118046 0x5e440f80111016) (w 0x239c21540118006 0x25fc03e8085014a 0xae41684ab02e2 0xf1c031833f0081))) (q (q (w 0x66c48c899303de 0x29441c84bb0856 0x1d40b88043026e 0x163c40f802b0956) (w 0x20b4425880b008a 0x1b62008c0030022 0x20e43b681e1009e 0x16c0a78137011e)) (q (w 0x202c067839502d2 0xa2015c8571096 0x1b243a181cb0b52 0x11c0f08a7f085e) (w 0xac09b88390a1a 0xc008880b02d2 0x1644164029808a 0x4442b80290057)))) (q (q (q (w 0x2bc00040298006 0x91c0ba801912ae 0x1db4074830102de 0xe540d381170296) (w 0x23c4087404192fe 0x212c5e483290516 0x60c15181e88087 0x31402181c704da)) (q (w 0x37c21786950dd6 0x5445b48a030082 0x202c307833502d2 0x11401488571096) (w 0xc0118011019e 0xc00888570056 0x9459f80b08007 0x2082008c003014e))) (q (q (w 0x44061801700be 0x3b40b38766802f 0xe5401f816b011e 0x60c05387fb108a) (w 0xa60b480990616 0x4c44bf807d0025 0xe5400c401381e6 0x4c014402b8192)) (q (w 0x9ac35885c90326 0x29c0c18099049e 0x5c18581691246 0x2d62008c0030022) (w 0x5e43f7401381b2 0x6a00bc0a7004a 0x4c0b2850d14fe 0x37c24a81930b0a))))) (q (q (q (q (w 0x3f407b85c9057a 0x93c00b86b101de 0x248c05381830132 0x44001830b02d2) (w 0x2cfc07d80248027 0x125422e401b89de 0x130413484f8804b 0x177462d811a8053)) (q (w 0x31843788225050e 0x38424a8493004a 0x29c0b4802901be 0xd4c1aa85e2807f) (w 0x3f407b861f007e 0x26412786b10516 0x5a449180a70306 0x44009801b0616))) (q (q (w 0x9cc02a40118006 0x12ac0998ca910ea 0x15cc49b401382e2 0x4fc1538b5d0bc2) (w 0x1fcc1b88325016e 0xf4c05e861b014e 0x4c18588ed030a 0x10604780a0807f)) (q (w 0x4c412805f105d 0xfe0018011007e 0xebc26381810009 0x31840058b6c800b) (w 0x68436480050d7e 0x1b4401d85df051a 0x16c09f82a70556 0xf4c05f80e5014e)))) (q (q (q (w 0x1618588ed030a 0x11f40af808f0ec5 0x4c3f984090b66 0x61405f83d3000a) (w 0x16053830b11da 0x1bc408983d30219 0x4f4023828b057a 0xe5404780a10baa)) (q (w 0x1fcc18580e101be 0x208c2868105014e 0x14009882f026e 0x2e0018011007e) (w 0x3441a283950081 0x208c28681050016 0x14009882f026e 0xc2c00880a7007e))) (q (q (w 0x5e440940058006 0x1400880130017 0x163c10e8080800b 0x2a008c003000a) (w 0x460018011002e 0x28c09f830b0195 0x15242b98408802f 0x87c0ae81110bc2)) (q (w 0x2f404b83d30b66 0x186c18588ed1212 0x5e07d80168077 0x3ec00b801b0075) (w 0xc008801316c6 0x4240b24011800a 0x14001830b026e 0x16441d40178022)))))) (q (q (q (q (w 0xbaa00dc21d026e 0x6a01dc22d0096 0x4600180050022 0x53200dc30b0075) (w 0x4dc18588230fee 0x5c00280030036 0xe00180a70022 0x54c24a81570281)) (q (w 0x7c3c1850d11da 0x2143c28129012a 0x1dfc51b878d0c36 0x1df418580030b1e) (w 0x24c3c540058006 0x16001877d000a 0x70400180c10efd 0x1e32008c005010a))) (q (q (w 0x46001801100be 0x5e00180130efd 0x4a4185814111d9 0x2e400780030f0a) (w 0xf4286861b016a 0xc0088783012a 0x5c00284c30046 0x1abc01780e2803f)) (q (w 0x1ac438585c90c3e 0x2341a0805d01a2 0x1d4c0508029068a 0x13bc3c28395011e) (w 0x1e0c04a850d020a 0xf4094830b0022 0x5c001801f0f1a 0x1e02002c023000a)))) (q (w 0x460018005043a 0x1df40088a210f15 0xf2008c1370006 0x1400880030036) (w 0xe00180950046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9798992004),(1,1245237),(3,426017),(4,572010485164728345),(5,15033172054),(6,16979533911),(7,563017030140936269),(9,225),(10,125356137914468),(12,14631420108),(14,139099831173160),(16,123159664394264),(18,123315045764145496264917058),(19,17593863946245),(20,463924093772226592),(21,1148545463832117438),(22,84122774044792),(24,172884214057987323003660170750971936604192),(25,17047003262),(26,628941247698866280336014319752),(27,219),(28,16712007732),(30,684615321202122776),(38,876630),(41,2039848),(48,307041169856085833995996643360),(60,549493036112060435),(62,9799016488),(67,138546787024920),(68,10134634628),(72,10134519894),(78,84121565429800),(85,936845489315389582),(86,123155570753623),(89,56629546836000),(90,572025878931587117),(92,572025878663061551),(95,572025879065714767),(100,1148545463832142014),(106,8032148676692188641883245681147970),(109,860271100101074968),(122,1253416),(125,1008876143908839511),(127,47834259382294),(128,123153758814294),(131,1008874494372872279),(137,53882311630898),(138,19949194669693524028571654),(143,123615875086324776118198292),(144,90718635196456),(146,12416393256),(147,53330475032593),(148,548888),(149,101167016476724),(150,12415565864),(151,11745419304),(152,15503515688),(155,229),(156,16711622708),(157,103366039732276),(161,572010484829118496),(162,1026915284114505769),(163,2072825),(164,38388006936217795735076881),(186,1810638),(188,215),(189,7181492262),(190,16980091054),(191,12685000756),(198,101167016558644),(199,140199611998260),(200,1564844),(202,140199410892852),(203,463926289976598566),(211,436871705521192977),(214,9408776314285026508852),(216,1466420),(240,56631627210784),(245,752127528801697800),(247,51682885181459),(261,2576175538225075449395465035399212),(282,16980090932),(288,8412152194057900466201),(291,9408771827179080302737),(344,103366442500148),(346,17114013748),(354,104465954029718),(375,53330340814865),(411,2072709),(445,1468229558850871302),(459,32040297616812779986280454),(468,68722496970784),(485,53332622811168),(505,11007107124),(519,184665178586120197),(548,68177841807427),(610,1819524075560099884),(626,4095636594410358423596),(652,12396648918379894784076),(692,990906280989720749),(735,87971199107205),(744,69822142816288),(839,1787965337157812228),(842,1823994134176776196),(856,4649056922773817245740),(863,262470492037476332793191841836),(873,1787960941393371154),(874,1783483730447679532),(875,68727664844845),(876,1819512527466643500),(877,1842030525603495980),(897,3318087),(909,3318097),(912,101166815166614),(957,454888304127713285),(990,68726255394893),(1064,26391030702085),(1068,7181320242),(1069,139105000063164),(1072,69827377741886),(1082,2056412),(1119,2072786),(1121,140199679279254),(1124,205),(1131,69825498669118),(1152,90712930852902),(1159,69827377455136),(1174,10805075984),(1177,127005539819670),(1178,436871705521209361),(1215,147),(1224,2048766033420227578026672261546020),(1239,69827377872990),(1243,105011884302430),(1261,69826371084375),(1284,47833453633555),(1307,2089175),(1319,454889953395154949),(1324,32039854998555396720312336),(1325,32038858743756181790359570),(1329,2435204416456364179460),(1335,8389361723),(1352,8523595835),(1356,572024229395554336),(1358,2435204417556077133828),(1429,563003285842878496),(1456,2089209),(1457,123153825849411),(1460,391835709717291015),(1505,16712122552),(1538,32040297760945562395926534),(1562,123155436830816),(1569,136349576364152),(1582,138548599619708),(1605,22541666254865),(1615,22541666271249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2727957 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x16fc091807b0001 0x160b680f912fe 0x8d442d40038006 0x17dc09d40118006) (w 0x5e0018235117e 0x4625b88750021 0x6b200dc0030229 0x200fc00302de)) (q (w 0x4aa000c0770106 0xc09d40238006 0xee00181b0805f 0xad201fc00302fd) (w 0xc36940418006 0x1160018a5a8087 0x2a72023c00314c5 0xc12040498006))) (q (q (w 0x13e001818c8097 0x63a028c0030561 0xc0ca40558006 0x16600183f280af) (w 0x21a01cc0030071 0xc09c405b8006 0x17e001812080bb 0x4b2003c003000d)) (q (w 0xc00e40638006 0xe001809c803b 0x1963bf80ad0201 0x142011c05f0045) (w 0x644162812f02fa 0x76031803b003a 0x1d8403e816f0069 0x2a640a4897f009e)))) (q (q (q (w 0x24400e881f0c36 0x1df402580630046 0x195c0bc87ef000a 0x4dc003804d0076) (w 0x3402d40058016 0xc016801c8017 0x1402d800b0f12 0x82c38d85188017)) (q (w 0x168c05a800f098a 0x21844d783250aee 0xd630d84c30a1a 0x4a401a80f50f01) (w 0x36c1634035826e 0x4c4305803b00c6 0xd601a80f50f06 0x130c09789b70589))) (q (q (w 0xc016804f024a 0xd43c4803b024a 0x1c82001c0050016 0x13c005c063025e) (w 0x340118c5d005b 0x7201ac0630076 0x18c01d80231886 0x76002803510a6)) (q (w 0x13e40a4849314b1 0x2d8c07d8a990012 0x142618169001e 0x14c00e80030c36) (w 0x5c2cb81448007 0x4609b83370022 0x11200bc00300b6 0x44c2328531032e))))) (q (q (q (q (w 0x130c21e88d713b6 0x5a4030401d8a1a 0x13943bd868e806b 0x18844ed801d01aa) (w 0x50c00483cb006a 0x17445b481ef1522 0x130c41c884b1016 0x14008813702d2)) (q (w 0xc2004c003002e 0x186c00780b90752 0x3ec003800f8986 0x240018129000a) (w 0x2d8c07d800e8023 0xc0088169000a 0x15ac01c40038012 0x3e01e87888013))) (q (q (w 0x1408381471055 0xb2008c003105a 0xec0318023186a 0x10f44c840178006) (w 0x10c0ce8a4f0bc6 0x1e408b401d8d2a 0x2fc00e80eb087e 0x845b487f30a1a)) (q (w 0x174436a86d908b6 0x209c411861b0dae 0x140018007121e 0x3fc1bd401d826e) (w 0x2da4075843f1412 0x1a5400d840e805b 0x1c0c00e8397005a 0x5c2e88b690db2)))) (q (q (q (w 0x208c36b8007121e 0x209c3f9845b0042 0x1400180110c36 0x2240054003826e) (w 0xec011804f12fe 0xe0098002800b 0x1e32002c0630009 0x2e001877d146e)) (q (w 0xc3c6803300b1 0x2e020800a8023 0x240200bc0410021 0xc04358802f04a6) (w 0x9d409382ef05d2 0x7a00ec003000a 0x1d4c000c4370002 0x1c1d4897f003a))) (q (q (w 0x2c00b8785001e 0x14008803b00ca 0x1745e1400b8006 0x4c00886070016) (w 0x9f421b80aa8017 0x7401f876f0152 0x5a41d4897f005e 0x213c025800d10ae)) (q (w 0x4dc00280030076 0x3c0048854801f 0x2600180330016 0xc0048013105d) (w 0x9d442880488013 0x3e00281a7126a 0x20aa008cc9f0009 0x43b6401796c2)))))) (q (q (q (q (w 0x5a45b4897f001e 0x4dc002804b001a 0x118c05986d8801b 0x1ac27b8a6f0d2a) (w 0x6c08f811d004a 0xea45b4817b0052 0x1402580eb02d2 0x10a42b4401b826e)) (q (w 0xac02b817506c6 0xec2aa89330192 0x43b3401f866a 0x71400d801f001e) (w 0xec074897f1186 0x34025816916d2 0x4dc002800b0012 0x6e3de84fa801f))) (q (q (w 0x187c36d86bf004a 0xea428681e10bc6 0x6a00fc00510b2 0x216400f8c05092a) (w 0x1d9402a80148037 0x34c50480ff0036 0x24d40138047087e 0x340078b2b022e)) (q (w 0x12c0b48b690012 0x3600281370016 0xcd449682470eb9 0xea4074801d0032) (w 0x112423480371192 0x341a883530ffe 0x5a4025803b0012 0x3609b80050016)))) (q (q (w 0x9d40088a4f0091 0x25fc00087631916 0x208c5b487f30012 0x2c0068101000e) (w 0xe09b8003000a 0x124461819d03d5 0x2da449a81a701d2 0x1b440388370076)) (q (w 0x2d844bf80010ed6 0x1dac13a8137000a 0x12c0b4897f0002 0x140048b610016) (w 0xc00b8003026e 0x130012 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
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
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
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
  have u27 := (R u91 Z1341 91)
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
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727957 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4092,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1033,(R u101 Z1987 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨Z179,(R u120 Z1221 120),(R u37 Z2281 37),Z3302⟩,⟨(R u91 (R u79 Z550 79) 91),Z1500,(R Z2483 u108 108),Z3645⟩,⟨Z830,(R u100 Z1798 100),(R u101 (R u85 Z2745 85) 101),Z3932⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u120 Z2045 120),(R u57 Z3117 57)⟩,⟨(R u78 Z293 78),Z1296,(R u106 Z2361 106),Z3353⟩,⟨(R Z612 u74 74),(R Z1548 u96 96),Z2583,Z3703⟩,⟨Z903,(R (R u100 Z1869 100) u108 108),Z2806,Z3998⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4151,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1109 85),(R Z2086 u42 42),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z391,(R u91 Z1377 91),Z2387,Z3488⟩,⟨(R u78 Z721 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2641,Z3818⟩,⟨Z933,(R u101 Z1898 101),(R u120 Z2890 120),Z4017⟩⟩,⟨⟨Z141,(R u85 Z1167 85),Z2185,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z473,Z1436,(R u79 Z2421 79),Z3557⟩,⟨(R u79 Z775 79),(R (R Z1734 u36 36) u42 42),(R u120 (R u100 Z2685 100) 120),Z3908⟩,⟨Z992,(R u101 Z1937 101),(R u57 Z2928 57),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4098,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1040,(R u101 Z1997 101),(R u121 Z3039 121)⟩,⟨(R u100 Z183 100),Z1235,(R u101 Z2310 101),Z3317⟩,⟨(R u79 Z556 79),(R u32 Z1511 32),(R Z2487 u108 108),Z3663⟩,⟨(R u21 (R u1 Z849 1) 21),Z1809,Z2771,Z3937⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4136,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u120 (R u100 Z2049 100) 120),(R u121 Z3138 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3388⟩,⟨(R Z616 u108 108),(R (R Z1579 u15 15) u27 27),(R Z2592 u122 122),Z3749⟩,⟨Z920,(R u37 Z1876 37),(R Z2830 u56 56),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4157,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1128,(R u121 Z2102 121),Z3199⟩,⟨Z403,(R u91 Z1390 91),Z2399,Z3500⟩,⟨(R u79 Z754 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2646,Z3824⟩,⟨Z946,(R u37 Z1906 37),(R u120 Z2904 120),Z4025⟩⟩,⟨⟨Z152,Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3258⟩,⟨Z512,(R u21 Z1449 21),(R u79 Z2427 79),Z3602⟩,⟨(R u32 Z796 32),(R u106 (R u100 Z1753 100) 106),(R u100 Z2689 100),Z3913⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1958,(R u121 Z2937 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1050 21),Z2011,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u100 Z187 100),(R Z1256 u27 27),Z2329,Z3322⟩,⟨Z566,(R Z1525 u14 14),(R u121 Z2516 121),Z3670⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1845 100),(R u120 Z2791 120),Z3982⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4141,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1081 21),(R u120 Z2053 120),Z3155⟩,⟨(R Z349 u69 69),(R (R Z1337 u74 74) u122 122),(R u78 Z2371 78),Z3417⟩,⟨(R u79 (R u78 Z648 78) 79),(R u91 (R u79 Z1596 79) 91),Z2613,Z3756⟩,⟨Z924,(R u37 Z1885 37),(R u120 Z2840 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1133 21),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z3207 u122 122)⟩,⟨(R u1 Z408 1),(R u91 Z1422 91),Z2411,Z3517⟩,⟨(R u79 Z765 79),(R u37 (R u1 Z1672 1) 37),Z2677,Z3868⟩,⟨Z969,(R u37 Z1911 37),(R u120 Z2909 120),Z4029⟩⟩,⟨⟨(R Z164 u36 36),(R u32 Z1193 32),(R Z2217 u108 108),Z3262⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1475 85),Z2437,Z3613⟩,⟨(R u79 (R u78 Z807 78) 79),(R u106 Z1758 106),(R u100 Z2693 100),Z3920⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1969 37),(R u121 Z2941 121),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4127,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1060 85),(R (R Z2034 u36 36) u56 56),Z3105⟩,⟨Z286,(R u121 (R u91 Z1274 91) 121),(R (R Z2354 u14 14) u42 42),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u78 Z1543 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3692⟩,⟨Z897,(R (R u100 Z1865 100) u108 108),(R u120 Z2795 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4146,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1104 85),(R u120 Z2057 120),Z3168⟩,⟨(R Z377 u136 136),(R u91 Z1369 91),(R u78 Z2375 78),Z3424⟩,⟨(R u78 Z707 78),(R u32 Z1608 32),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3813⟩,⟨Z928,(R u101 Z1892 101),Z2850,Z4013⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1144 21),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3226⟩,⟨(R u65 Z446 65),(R u91 Z1429 91),Z2416,Z3524⟩,⟨(R u79 Z771 79),(R u101 (R u65 Z1698 65) 101),(R u100 Z2681 100),Z3900⟩,⟨(R u91 Z980 91),(R u101 Z1932 101),(R u57 Z2924 57),Z4036⟩⟩,⟨⟨Z175,Z1214,(R Z2221 u108 108),(R u120 Z3295 120)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u85 Z1488 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3639⟩,⟨(R u78 Z814 78),(R Z1787 u36 36),(R u37 (R u21 Z2719 21) 37),Z3926⟩,⟨Z1021,(R u37 Z1974 37),(R (R u121 Z2945 121) u122 122),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4093,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1037,(R u101 Z1988 101),(R u121 Z3036 121)⟩,⟨(R u100 Z180 100),(R u120 Z1224 120),(R u37 Z2284 37),(R u120 Z3304 120)⟩,⟨(R u79 Z551 79),(R u32 Z1501 32),(R Z2484 u108 108),Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1799 100),(R u101 (R u85 Z2746 85) 101),Z3933⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4133,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),Z2046,(R u57 Z3118 57)⟩,⟨(R Z296 u69 69),Z1305,(R u106 (R u78 Z2362 78) 106),Z3357⟩,⟨(R (R Z613 u74 74) u108 108),Z1553,(R Z2588 u122 122),Z3742⟩,⟨Z904,(R (R u100 Z1870 100) u108 108),Z2823,Z3999⟩⟩,⟨⟨⟨Z88,Z4152,Z88,Z88⟩,(R u85 Z1110 85),(R u121 (R u106 Z2093 106) 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z392,(R u91 Z1384 91),Z2388,Z3489⟩,⟨(R u78 (R Z722 u74 74) 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2642,Z3820⟩,⟨Z934,(R u101 Z1901 101),(R u120 Z2893 120),Z4020⟩⟩,⟨⟨Z146,(R u85 Z1168 85),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u14 14) u42 42),Z1440,(R u79 Z2424 79),Z3559⟩,⟨Z777,(R u106 (R u100 Z1749 100) 106),(R u120 Z2686 120),Z3909⟩,⟨Z995,(R u101 Z1938 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4099,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1045 21),(R u101 Z1998 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨Z184,(R u57 Z1242 57),(R u101 Z2311 101),Z3318⟩,⟨(R u91 (R u79 Z557 79) 91),(R u32 Z1513 32),Z2488,Z3665⟩,⟨(R u85 (R u65 Z862 65) 85),Z1810,(R Z2776 u56 56),Z3938⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4138,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1077 21),(R u100 Z2050 100),(R u121 Z3143 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u106 (R u78 Z2368 78) 106),Z3390⟩,⟨(R (R Z617 u74 74) u108 108),(R u91 (R u79 Z1591 79) 91),(R Z2593 u122 122),Z3750⟩,⟨Z921,(R u37 Z1879 37),(R u120 Z2837 120),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4158,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1129,(R u121 Z2106 121),Z3200⟩,⟨Z404,(R u91 Z1391 91),(R Z2404 u15 15),Z3501⟩,⟨(R u79 Z757 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2674 120),Z3825⟩,⟨(R Z957 u27 27),(R u37 Z1907 37),(R u120 Z2906 120),Z4026⟩⟩,⟨⟨Z155,Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3259⟩,⟨Z516,(R u21 Z1456 21),(R u79 Z2428 79),Z3608⟩,⟨(R u32 Z797 32),(R u100 Z1754 100),(R u120 (R u100 Z2690 100) 120),Z3915⟩,⟨(R (R Z1012 u52 52) u148 148),(R u37 Z1959 37),(R u121 Z2938 121),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1052 21),Z2020,(R Z3100 u122 122)⟩,⟨Z188,(R u121 (R u91 Z1265 91) 121),Z2332,Z3323⟩,⟨Z567,(R u78 Z1532 78),Z2537,Z3689⟩,⟨Z883,(R u100 Z1847 100),(R u120 Z2792 120),Z3983⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4142,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2054 100) 120),Z3158⟩,⟨Z353,(R (R Z1338 u74 74) u122 122),(R u106 Z2372 106),Z3418⟩,⟨(R u78 Z651 78),(R u91 Z1597 91),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3774⟩,⟨Z925,(R u37 (R Z1888 u5 5) 37),(R u120 Z2841 120),Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4165,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1140 21),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),(R Z3209 u122 122)⟩,⟨(R u1 Z414 1),(R u91 Z1423 91),(R u79 Z2412 79),Z3519⟩,⟨(R u79 Z767 79),(R u37 (R u1 Z1677 1) 37),(R u120 Z2678 120),Z3895⟩,⟨(R u91 Z970 91),(R u37 Z1913 37),(R u120 Z2910 120),Z4031⟩⟩,⟨⟨Z172,(R u32 Z1196 32),(R Z2218 u108 108),Z3263⟩,⟨(R u79 Z539 79),(R u85 Z1478 85),Z2439,Z3632⟩,⟨(R u79 Z808 79),Z1765,Z2700,Z3921⟩,⟨Z1016,(R u37 Z1970 37),(R u121 Z2942 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u100 Z2042 100),(R u57 Z3106 57)⟩,⟨(R u78 Z287 78),(R u121 (R u91 Z1277 91) 121),(R u106 Z2356 106),Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1544,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3694⟩,⟨Z898,(R (R u100 Z1866 100) u108 108),Z2796,Z3991⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4147,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1106 85),Z2064,Z3178⟩,⟨(R Z379 u136 136),(R u91 Z1373 91),Z2382,Z3425⟩,⟨(R u78 (R Z718 u74 74) 78),(R u32 Z1609 32),Z2627,Z3814⟩,⟨Z929,(R u101 Z1894 101),Z2852,Z4014⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1156 85),Z2170,Z3227⟩,⟨(R u65 Z447 65),(R u91 Z1430 91),(R u79 Z2417 79),Z3525⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1703 65) 101),Z2682,Z3901⟩,⟨(R u91 Z982 91),(R u101 Z1933 101),(R u57 Z2925 57),Z4037⟩⟩,⟨⟨(R u100 Z176 100),(R u120 Z1215 120),Z2222,Z3296⟩,⟨(R u79 Z545 79),(R u85 Z1490 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3641⟩,⟨(R u78 Z816 78),(R Z1788 u36 36),(R u37 (R u21 Z2720 21) 37),Z3927⟩,⟨Z1022,(R Z1983 u167 167),(R u121 Z3026 121),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1038,(R u101 Z1995 101),(R u121 Z3037 121)⟩,⟨Z181,(R u120 Z1227 120),(R u37 Z2290 37),(R u120 Z3307 120)⟩,⟨(R u91 Z554 91),(R u32 Z1504 32),Z2485,Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1800 100),Z2753,Z3934⟩⟩,⟨⟨⟨Z35,Z4134,Z35,Z35⟩,(R u85 Z1073 85),(R u120 Z2047 120),(R u121 Z3132 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3359⟩,⟨(R (R Z614 u74 74) u108 108),(R u32 Z1557 32),(R Z2589 u122 122),Z3746⟩,⟨Z906,(R u37 Z1873 37),Z2824,Z4000⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4153,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1111 85),(R u121 (R u106 Z2096 106) 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z400,(R u91 Z1388 91),Z2390,Z3491⟩,⟨(R u78 (R Z723 u74 74) 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2644,Z3821⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R u120 Z2896 120),Z4021⟩⟩,⟨⟨Z147,(R u85 Z1169 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z482 u14 14) u42 42),(R Z1446 u96 96),Z2425,Z3560⟩,⟨(R u32 Z794 32),(R u100 Z1750 100),(R u100 Z2687 100),Z3910⟩,⟨Z1001,(R u101 Z1939 101),(R u121 Z2935 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1046 21),(R u101 Z1999 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u100 Z185 100),(R u57 Z1245 57),(R u101 Z2317 101),Z3319⟩,⟨(R u91 Z558 91),(R u32 Z1515 32),(R u57 Z2490 57),Z3666⟩,⟨(R u85 (R u65 Z868 65) 85),Z1811,(R Z2777 u56 56),Z3939⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4139,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1078 21),(R u120 Z2051 120),(R u121 Z3144 121)⟩,⟨(R u79 Z344 79),Z1325,Z2369,Z3412⟩,⟨(R u79 (R u78 Z645 78) 79),(R u91 Z1592 91),Z2594,Z3752⟩,⟨Z922,(R u37 Z1880 37),(R u120 Z2838 120),Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4159,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R Z3205 u122 122)⟩,⟨Z405,(R u91 Z1392 91),(R Z2406 u15 15),Z3505⟩,⟨(R u79 Z761 79),Z1659,Z2675,Z3854⟩,⟨(R Z962 u27 27),(R u37 Z1908 37),(R u120 Z2907 120),Z4027⟩⟩,⟨⟨Z158,(R u32 Z1187 32),Z2211,Z3260⟩,⟨Z521,(R u21 Z1458 21),Z2429,Z3610⟩,⟨(R u79 (R u78 Z804 78) 79),(R u106 Z1755 106),(R u120 Z2691 120),Z3916⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R u121 Z2939 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4125,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1057 21),Z2026,(R (R Z3102 u108 108) u122 122)⟩,⟨(R (R Z272 u5 5) u14 14),(R u121 Z1268 121),Z2343,Z3325⟩,⟨Z570,Z1533,Z2541,Z3690⟩,⟨Z894,(R u100 Z1850 100),(R u120 Z2793 120),Z3984⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4143,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1085 21),(R u100 Z2055 100),Z3166⟩,⟨Z372,(R (R Z1339 u74 74) u122 122),(R u106 (R u78 Z2373 78) 106),Z3420⟩,⟨(R u78 Z705 78),(R u91 (R u79 Z1598 79) 91),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3810⟩,⟨Z926,(R u101 Z1889 101),(R u120 Z2842 120),Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4166,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1142 21),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),(R Z3210 u122 122)⟩,⟨(R u1 Z420 1),(R u91 Z1424 91),Z2414,Z3521⟩,⟨(R u79 Z769 79),(R u37 (R u1 Z1678 1) 37),(R u120 (R u100 Z2679 100) 120),Z3898⟩,⟨(R u91 Z971 91),(R u37 Z1914 37),(R u120 Z2911 120),Z4032⟩⟩,⟨⟨Z173,(R u32 Z1199 32),(R Z2219 u108 108),(R u120 Z3292 120)⟩,⟨(R u91 Z541 91),(R u85 Z1481 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u79 Z810 79),Z1782,(R u37 (R u21 Z2710 21) 37),Z3922⟩,⟨Z1017,(R u37 Z1971 37),(R u121 Z2943 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4130,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u120 (R u100 Z2043 100) 120),(R u57 Z3111 57)⟩,⟨(R u78 Z288 78),Z1288,Z2358,Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u78 Z1545 78),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3696⟩,⟨Z899,(R u100 Z1867 100),Z2797,Z3992⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4148,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z382,(R u91 Z1374 91),Z2383,Z3427⟩,⟨(R u78 (R Z719 u74 74) 78),(R u32 Z1614 32),Z2630,Z3816⟩,⟨Z930,(R u101 Z1895 101),(R u120 Z2887 120),Z4015⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1157 85),Z2181,Z3231⟩,⟨(R Z455 u74 74),Z1434,(R u79 Z2418 79),Z3546⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1704 65) 101),(R u100 Z2683 100),Z3904⟩,⟨Z985,(R u101 Z1934 101),(R u57 Z2926 57),Z4040⟩⟩,⟨⟨(R u100 Z177 100),(R u120 Z1218 120),Z2276,(R u120 Z3298 120)⟩,⟨(R u91 Z546 91),(R u85 Z1493 85),Z2470,Z3642⟩,⟨(R u78 Z818 78),(R u100 Z1796 100),(R u101 (R u85 Z2736 85) 101),Z3930⟩,⟨Z1024,(R u101 Z1985 101),(R u121 Z3027 121),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1039,(R u101 Z1996 101),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u100 Z182 100),(R Z1229 u96 96),(R u101 Z2304 101),(R Z3313 u96 96)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1507,(R Z2486 u108 108),Z3661⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1801 100),Z2770,Z3935⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4135,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2048 100),(R u121 Z3137 121)⟩,⟨(R u79 Z331 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3380⟩,⟨(R (R Z615 u74 74) u108 108),(R u32 Z1562 32),(R Z2591 u122 122),Z3747⟩,⟨Z908,(R u37 Z1875 37),(R Z2829 u56 56),Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1112 85),(R u121 (R u106 Z2100 106) 121),Z3198⟩,⟨Z401,(R u91 Z1389 91),Z2394,Z3495⟩,⟨(R u79 Z752 79),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2645,Z3823⟩,⟨Z943,Z1905,(R u120 Z2903 120),Z4024⟩⟩,⟨⟨Z149,(R u85 Z1170 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3241⟩,⟨(R (R Z484 u14 14) u42 42),Z1447,(R u79 Z2426 79),Z3598⟩,⟨Z795,(R u106 (R u100 Z1752 100) 106),Z2688,Z3911⟩,⟨(R (R Z1010 u28 28) u148 148),Z1957,(R u121 Z2936 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4101,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u21 Z1049 21),Z2009,Z3052⟩,⟨(R u100 Z186 100),(R u57 Z1254 57),Z2325,Z3321⟩,⟨Z565,Z1518,Z2511,Z3668⟩,⟨(R u85 (R u65 Z873 65) 85),Z1817,(R u120 Z2790 120),Z3981⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2052,(R u121 Z3150 121)⟩,⟨(R u79 Z346 79),(R Z1336 u122 122),(R u78 Z2370 78),Z3415⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1595 79),Z2606,Z3753⟩,⟨Z923,(R u37 Z1882 37),(R u120 Z2839 120),Z4005⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4160,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1131 21),(R u106 Z2148 106),(R Z3206 u122 122)⟩,⟨Z406,(R u91 Z1393 91),(R Z2408 u15 15),Z3506⟩,⟨(R u79 Z763 79),(R u37 (R u1 Z1666 1) 37),(R u100 Z2676 100),Z3866⟩,⟨(R u91 Z967 91),(R u37 Z1910 37),(R u120 Z2908 120),Z4028⟩⟩,⟨⟨(R Z163 u36 36),(R u32 Z1190 32),Z2214,Z3261⟩,⟨(R (R Z533 u15 15) u27 27),(R u21 Z1462 21),Z2435,Z3611⟩,⟨(R u79 (R u78 Z805 78) 79),(R u106 Z1756 106),(R u120 (R u100 Z2692 100) 120),Z3917⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1961 37),(R u121 Z2940 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4126,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z2032 u36 36) u56 56),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u78 Z284 78),(R u121 Z1271 121),(R (R Z2351 u14 14) u42 42),Z3326⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u78 Z1536 78),Z2548,Z3691⟩,⟨Z896,(R u100 Z1857 100),(R u120 Z2794 120),Z3989⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4145,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1103 85),(R u120 (R u100 Z2056 100) 120),Z3167⟩,⟨(R Z375 u136 136),(R (R Z1340 u74 74) u122 122),(R u106 (R u78 Z2374 78) 106),Z3422⟩,⟨(R u78 Z706 78),(R u79 Z1599 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3811⟩,⟨Z927,(R u101 Z1890 101),Z2849,Z4012⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4167,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1143 21),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3211⟩,⟨(R u1 Z421 1),(R u91 Z1428 91),(R u79 Z2415 79),Z3522⟩,⟨(R u79 Z770 79),(R u101 (R u65 Z1692 65) 101),(R u120 Z2680 120),Z3899⟩,⟨(R u91 Z979 91),(R u37 Z1915 37),(R u57 Z2923 57),Z4033⟩⟩,⟨⟨(R u100 Z174 100),(R Z1205 u56 56),(R Z2220 u108 108),Z3293⟩,⟨(R u79 Z543 79),(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R u79 Z812 79),Z1785,(R u37 (R u21 Z2716 21) 37),Z3923⟩,⟨Z1018,(R u37 Z1972 37),(R u121 Z2944 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4131,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u100 Z2044 100),(R u57 Z3112 57)⟩,⟨(R u78 Z291 78),Z1293,(R u78 Z2359 78),Z3352⟩,⟨Z599,(R u78 Z1546 78),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3699⟩,⟨Z901,(R (R u100 Z1868 100) u108 108),Z2804,Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z385,(R u91 Z1375 91),Z2385,Z3428⟩,⟨(R u78 (R Z720 u74 74) 78),(R u32 Z1620 32),Z2636,Z3817⟩,⟨Z932,(R u101 Z1896 101),(R u120 Z2888 120),Z4016⟩⟩,⟨⟨Z139,(R u85 Z1166 85),Z2183,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z462,Z1435,Z2420,Z3555⟩,⟨(R u79 Z774 79),Z1712,(R u120 Z2684 120),Z3905⟩,⟨Z989,(R u101 Z1936 101),(R u57 Z2927 57),Z4041⟩⟩,⟨⟨Z178,Z1220,(R u37 Z2278 37),(R u120 Z3301 120)⟩,⟨(R u91 Z548 91),Z1496,(R Z2482 u108 108),Z3644⟩,⟨Z821,(R u100 Z1797 100),(R u101 (R u85 Z2742 85) 101),Z3931⟩,⟨Z1029,(R u101 Z1986 101),(R u121 Z3028 121),Z4091⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
