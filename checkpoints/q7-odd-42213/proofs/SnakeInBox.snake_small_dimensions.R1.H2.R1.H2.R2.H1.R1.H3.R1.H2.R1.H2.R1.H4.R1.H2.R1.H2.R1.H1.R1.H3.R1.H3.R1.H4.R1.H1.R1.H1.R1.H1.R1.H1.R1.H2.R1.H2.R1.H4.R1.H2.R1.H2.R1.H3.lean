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
private def s2510315 : Store4 := (node (node (node (node (node (lf 155653) (lf 11658900734477227950124) (lf 15638257833) (lf 16912769148)) (node (lf 12282159239) (lf 127557309087880) (lf 1007699) (lf 125359358771296)) (node (lf 100616656707719) (lf 15101206673) (lf 141304358887647) (lf 100616656707719)) (node (lf 16040583343) (lf 15101321431) (lf 3342667) (lf 16040583343))) (node (node (lf 11208302727) (lf 17114325175) (lf 1941739) (lf 548916)) (node (lf 14966595735) (lf 1925339) (lf 1126035161941164210) (lf 139653412798566)) (node (lf 97318121824421) (lf 51682885648406) (lf 17249018081) (lf 97318121824421)) (node (lf 1466419) (lf 53332622934048) (lf 3285391) (lf 1466419))) (node (node (lf 92918464454791) (lf 811075) (lf 139104127590573) (lf 126456051843126)) (node (lf 319523) (lf 6376005711) (lf 136905708339384) (lf 319523)) (node (lf 10994736881380318609442) (lf 1567305453124927564) (lf 3293463) (lf 10994736881380318609442)) (node (lf 30239925518358) (lf 59380406698020) (lf 136349106503696) (lf 30239925518358))) (node (node (lf 7674566190327676371080) (lf 14430101703) (lf 16040960233) (lf 1597547)) (node (lf 94569275629730) (lf 8781650092566125265038) (lf 68726792364093) (lf 94569275629730)) (node (lf 12684992677) (lf 2072797) (lf 3309875) (lf 12684992677)) (node (lf 4094124083) (lf 128108608643271) (lf 16912449560) (lf 4094124083)))) (node (node (node (lf 1597575) (lf 4228341815) (lf 16712016101) (lf 11274838056)) (node (lf 18143619768329) (lf 647235) (lf 679987) (lf 136354475212896)) (node (lf 127005875298439) (lf 6107619411) (lf 9445881521099197104318) (lf 127005875298439)) (node (lf 3288719377) (lf 140202699612375) (lf 3293521) (lf 3288719377))) (node (node (lf 11208417415) (lf 4228358177) (lf 1941613) (lf 15301640244)) (node (lf 999903581619568790) (lf 6241787981) (lf 16712130743) (lf 16913358972)) (node (lf 97318121824393) (lf 999917328870719638) (lf 3195139) (lf 97318121824393)) (node (lf 3691405331) (lf 123710025113761) (lf 3187075) (lf 3691405331))) (node (node (lf 92368641532038) (lf 1859779) (lf 69826438291503) (lf 138550679928886)) (node (lf 1466531) (lf 5302181903) (lf 8389615707) (lf 1466531)) (node (lf 1925295) (lf 15101305051) (lf 3227943) (lf 1925295)) (node (lf 7010591510958326464662) (lf 1062977070778040484) (lf 11274616856) (lf 7010591510958326464662))) (node (node (lf 7674638256168252833928) (lf 14430036103) (lf 17248919761) (lf 16912449603)) (node (lf 30239724216359) (lf 1513254010252525584) (lf 68726725247036) (lf 30239724216359)) (node (lf 1433647) (lf 69825498701915) (lf 3309887) (lf 1433647)) (node (lf 12685107379) (lf 8781695141208057757862) (lf 1335348) (lf 12685107379)))) (node (node (node (lf 1105927) (lf 8523341871) (lf 16712016041) (lf 125355600674856)) (node (lf 2147688456) (lf 12175328519692063703106) (lf 2023635) (lf 15772450916)) (node (lf 1384489) (lf 14698602707) (lf 17249067261) (lf 1384489)) (node (lf 11215841098488869093392) (lf 14967038159) (lf 3244383) (lf 11215841098488869093392))) (node (node (lf 1122313) (lf 4161241120) (lf 13429788191944845393964) (lf 16643981364)) (node (lf 2214797329) (lf 7315628109) (lf 16577781975) (lf 139654620758136)) (node (lf 101716705222793) (lf 9076798001593970114710) (lf 3318163) (lf 101716705222793)) (node (lf 33538661834789) (lf 9445746397716005126304) (lf 92368640737296) (lf 33538661834789))) (node (node (lf 11745239183) (lf 15369609413) (lf 16040911055) (lf 15033172035)) (node (lf 55528357437477) (lf 14027448519) (lf 17114833147) (lf 55528357437477)) (node (lf 3288703013) (lf 15101305037) (lf 3195179) (lf 3288703013)) (node (lf 9076653869361651826838) (lf 1892455) (lf 1597464) (lf 9076653869361651826838))) (node (node (lf 47830433718291) (lf 8486466157489704943750) (lf 17248690353) (lf 123159664394326)) (node (lf 56628540203047) (lf 15101206735) (lf 1139548160517701820) (lf 56628540203047)) (node (lf 4228243495) (lf 69825364451415) (lf 3227975) (lf 4228243495)) (node (lf 1548349) (lf 15638257893) (lf 1597603) (lf 1548349)))) (node (node (node (lf 2617434119) (lf 140200551866551) (lf 893035) (lf 136350717116456)) (node (lf 1319067) (lf 1695939) (lf 2056371) (lf 15435915366)) (node (lf 26391030841380) (lf 1761367) (lf 17249067233) (lf 26391030841380)) (node (lf 11879686313) (lf 1843297) (lf 3309933) (lf 11879686313))) (node (node (lf 22541666164741) (lf 1597507) (lf 16980484301) (lf 13087719478)) (node (lf 1319057) (lf 15906513101) (lf 141303956299961) (lf 1319057)) (node (lf 8560118005452542083208) (lf 9224371956933029675162) (lf 3211529) (lf 8560118005452542083208)) (node (lf 4026966052) (lf 15504023779) (lf 117657408552976) (lf 4026966052))) (node (node (lf 1187857) (lf 56630687948871) (lf 16040714415) (lf 15435874371)) (node (lf 55528894341157) (lf 14966972615) (lf 17114816699) (lf 55528894341157)) (node (lf 7315234853) (lf 15101305037) (lf 3326251) (lf 7315234853)) (node (lf 16644513974) (lf 60480052543526) (lf 15435874328) (lf 16644513974))) (node (node (lf 47832446984211) (lf 127557309087940) (lf 1153052362329948336) (lf 15772336214)) (node (lf 88859811120685952352403462) (lf 14027432081) (lf 69827176546398) (lf 88859811120685952352403462)) (node (lf 12819243183) (lf 140202833862875) (lf 3195211) (lf 12819243183)) (node (lf 4094074925) (lf 1908967) (lf 15436374118) (lf 4094074925))))) (node (node (node (node (lf 548871) (lf 16980091067) (lf 16712016101) (lf 17046986878)) (node (lf 14429642887) (lf 127557309071496) (lf 1007667) (lf 126458870415456)) (node (lf 127005875314855) (lf 1712273) (lf 9445881521099734106334) (lf 127005875314855)) (node (lf 8781505959783715618958) (lf 140202833862863) (lf 3178833) (lf 8781505959783715618958))) (node (node (lf 13355786375) (lf 17114325167) (lf 1958123) (lf 1597492)) (node (lf 14966546583) (lf 1053962173398220994) (lf 17114800375) (lf 16643981419)) (node (lf 101716168335525) (lf 47834259308566) (lf 1157564759124410592) (lf 101716168335525)) (node (lf 3691421747) (lf 53332622835744) (lf 3309935) (lf 3691421747))) (node (node (lf 9731907719) (lf 1614019) (lf 9298226494919463764140) (lf 12214689846)) (node (lf 417827) (lf 7449747535) (lf 140754200363192) (lf 417827)) (node (lf 1433773) (lf 1567320846287716428) (lf 3227941) (lf 1433773)) (node (lf 34088551759894) (lf 55531914428452) (lf 138548129792016) (lf 34088551759894))) (node (node (lf 7674638247921714299016) (lf 15503843527) (lf 17248936173) (lf 1925315)) (node (lf 125355601207458) (lf 1712209) (lf 68727664902236) (lf 125355601207458)) (node (lf 11611185293) (lf 16980353229) (lf 3277117) (lf 11611185293)) (node (lf 8254890043) (lf 135805189808295) (lf 17046683672) (lf 8254890043)))) (node (node (node (lf 13020446854) (lf 8523341883) (lf 136904835899561) (lf 13087604776)) (node (lf 2147688470) (lf 745551) (lf 67076786634802) (lf 138553498501216)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 9445881518900173848766) (lf 6715398561535624495238)) (node (lf 3288703017) (lf 14967070935) (lf 3178845) (lf 3288703017))) (node (node (lf 13355901063) (lf 4228259873) (lf 68726792429645) (lf 15435874356)) (node (lf 999903581619536014) (lf 7315529805) (lf 17114783975) (lf 17046683755)) (node (lf 128104984289447) (lf 1108007568553951382) (lf 3227907) (lf 128104984289447)) (node (lf 92484965266054652776169490) (lf 1153045214564942032) (lf 3219847) (lf 92484965266054652776169490))) (node (node (lf 11611021453) (lf 1613893) (lf 13503516619794991923246) (lf 139650191573046)) (node (lf 1859747) (lf 7449862223) (lf 8389615675) (lf 1859747)) (node (lf 1925307) (lf 16980353243) (lf 3309863) (lf 1925307)) (node (lf 9076653869361651925158) (lf 1044961022799544484) (lf 426008) (lf 9076653869361651925158))) (node (node (lf 3422740499) (lf 15503777927) (lf 17248886993) (lf 16913031292)) (node (lf 56628003282983) (lf 15101206735) (lf 1153060609606910172) (lf 56628003282983)) (node (lf 3288719399) (lf 53332690001999) (lf 3350935) (lf 3288719399)) (node (lf 12819325083) (lf 9076843046387410583718) (lf 12215148598) (lf 12819325083)))) (node (node (node (lf 1543577607) (lf 69823216672815) (lf 1908905) (lf 126455112319016)) (node (lf 1532059) (lf 1695949) (lf 2023603) (lf 136354743648356)) (node (lf 26940786663461) (lf 14832787653) (lf 141304359002337) (lf 26940786663461)) (node (lf 11879702697) (lf 17114587351) (lf 3318163) (lf 11879702697))) (node (node (lf 13745036271623) (lf 34088887386144) (lf 16980484325) (lf 16912449588)) (node (lf 53328528744465) (lf 6241755149) (lf 16577781943) (lf 139654889193596)) (node (lf 128105521225897) (lf 6376104027) (lf 3326211) (lf 128105521225897)) (node (lf 32988906012708) (lf 1153045214564843680) (lf 9664102416) (lf 32988906012708))) (node (node (lf 13892722831) (lf 1876165) (lf 16040911023) (lf 15033983072)) (node (lf 29139809902597) (lf 14966989007) (lf 16980599003) (lf 29139809902597)) (node (lf 4094042157) (lf 16980386013) (lf 3244331) (lf 4094042157)) (node (lf 9076653868811560468630) (lf 61029808365639) (lf 14362001432) (lf 9076653868811560468630))) (node (node (lf 30238247673863) (lf 14027382981) (lf 1153052362330144976) (lf 125358687682646)) (node (lf 56628540137479) (lf 14027448465) (lf 1153060608667254972) (lf 56628540137479)) (node (lf 7449468967) (lf 69825364418639) (lf 3293511) (lf 7449468967)) (node (lf 4094124085) (lf 136904835916005) (lf 14362632278) (lf 4094124085)))) (node (node (node (lf 4764917767) (lf 17114325179) (lf 909419) (lf 138549740404776)) (node (lf 1548449) (lf 1794255) (lf 1859795) (lf 15772467302)) (node (lf 22542538801160) (lf 52232641470487) (lf 17249050873) (lf 22542538801160)) (node (lf 11879686289) (lf 53332690051153) (lf 3342701) (lf 11879686289))) (node (node (lf 22541666230281) (lf 565315) (lf 16980484269) (lf 117659958689846)) (node (lf 1843361) (lf 15906480325) (lf 140754200477928) (lf 1843361)) (node (lf 8560118009301034107016) (lf 1810525) (lf 3293449) (lf 8560118009301034107016)) (node (lf 1499191) (lf 8634112179769926238370) (lf 123154966773776) (lf 1499191))) (node (node (lf 44533509398537) (lf 56630687883271) (lf 140203773452495) (lf 15436636262)) (node (lf 55528894275589) (lf 16040714439) (lf 16846119099) (lf 55528894275589)) (node (lf 7315365933) (lf 16980386013) (lf 3178801) (lf 7315365933)) (node (lf 16644513960) (lf 56631426072614) (lf 876568) (lf 16644513960))) (node (node (lf 47832446984199) (lf 114362498449544) (lf 1153052362061512880) (lf 136353804124246)) (node (lf 100617059377319) (lf 15101206733) (lf 69827176546366) (lf 100617059377319)) (node (lf 16040468655) (lf 15101321435) (lf 3244363) (lf 16040468655)) (node (lf 8389107765) (lf 15638257833) (lf 1335403) (lf 8389107765))))) (node (node (node (node (lf 9518817198302440767492) (lf 16980091053) (lf 1908965) (lf 11274715176)) (node (lf 14429905047) (lf 647245) (lf 811091) (lf 15033262176)) (node (lf 127004935774343) (lf 15101206673) (lf 9445881521099734106302) (lf 127004935774343)) (node (lf 1450033) (lf 15101321423) (lf 3244369) (lf 1450033))) (node (node (lf 11208351879) (lf 1144019321196298414) (lf 1925347) (lf 14362001460)) (node (lf 12819062927) (lf 1679437) (lf 16712130791) (lf 16644923512)) (node (lf 92919941079177) (lf 51682885550102) (lf 3162371) (lf 92919941079177)) (node (lf 3959857203) (lf 53332488618016) (lf 3342703) (lf 3959857203))) (node (node (lf 11342520455) (lf 1630403) (lf 1957999) (lf 15772074038)) (node (lf 1351843) (lf 6375989319) (lf 2056315) (lf 1351843)) (node (lf 1417379) (lf 15101305051) (lf 3162407) (lf 1417379)) (node (lf 105015777091763) (lf 59380406452260) (lf 139647641436176) (lf 105015777091763))) (node (node (lf 7674638256168252850316) (lf 13893165191) (lf 17248936169) (lf 16643981379)) (node (lf 125355869642914) (lf 53331750412305) (lf 68727664902204) (lf 125355869642914)) (node (lf 15906218149) (lf 1826911) (lf 3211583) (lf 15906218149)) (node (lf 4228341811) (lf 9076870068535266394310) (lf 11275624488) (lf 4228341811)))) (node (node (node (lf 2483101701) (lf 4228309039) (lf 15638241449) (lf 117659019165736)) (node (lf 1677901832) (lf 876623) (lf 2056439) (lf 139653010145376)) (node (lf 8486285992611741450374) (lf 1761491) (lf 9408965512754617893054) (lf 8486285992611741450374)) (node (lf 3288702993) (lf 17114587355) (lf 3277149) (lf 3288702993))) (node (node (lf 13356032135) (lf 4094042145) (lf 68726792429613) (lf 876596)) (node (lf 999903581216882830) (lf 6241755205) (lf 17114783959) (lf 17047576702)) (node (lf 101716168335497) (lf 1108003719927611542) (lf 3252619) (lf 101716168335497)) (node (lf 12550856883) (lf 1013431976714698912) (lf 9663873040) (lf 12550856883))) (node (node (lf 13758505101) (lf 1459208065340948484) (lf 13503584176538449985582) (lf 14362001475)) (node (lf 1351717) (lf 7449731087) (lf 8523833435) (lf 1351717)) (node (lf 1053944579064430754) (lf 1810651) (lf 3326247) (lf 1053944579064430754)) (node (lf 9076653869361651925142) (lf 1062975421309026468) (lf 12214255640) (lf 9076653869361651925142))) (node (node (lf 1237015) (lf 127007486173319) (lf 17248886961) (lf 17046683715)) (node (lf 56628540153895) (lf 1712335) (lf 1153060609606910140) (lf 56628540153895)) (node (lf 4228259887) (lf 69825498701911) (lf 3227973) (lf 4228259887)) (node (lf 16845889723) (lf 9076870068535266164902) (lf 548899) (lf 16845889723)))) (node (node (node (lf 2617319431) (lf 11732696719070832541742) (lf 16712016041) (lf 11275165736)) (node (lf 1794203) (lf 1679555) (lf 2056419) (lf 138553766936676)) (node (lf 22542605918217) (lf 1728709) (lf 17249067257) (lf 22542605918217)) (node (lf 11879702673) (lf 17114587343) (lf 3178861) (lf 11879702673))) (node (node (lf 22541666164743) (lf 4161142816) (lf 15906676941) (lf 17046683700)) (node (lf 6509830169) (lf 14027432133) (lf 16577650871) (lf 6509830169)) (node (lf 8560118009301034123428) (lf 6241869907) (lf 3350935) (lf 8560118009301034123428)) (node (lf 4026966066) (lf 1153045214430625952) (lf 100065222246416) (lf 4026966066))) (node (node (lf 13892706439) (lf 15369609413) (lf 17114718415) (lf 15301640259)) (node (lf 55528894308389) (lf 16040730831) (lf 16980598971) (lf 55528894308389)) (node (lf 7315267629) (lf 1843421) (lf 3260715) (lf 7315267629)) (node (lf 136901614297257) (lf 61029808136231) (lf 15033171992) (lf 136901614297257))) (node (node (lf 47830433718279) (lf 15637995717) (lf 1153052362330144944) (lf 126458199326806)) (node (lf 88858040197222780681601030) (lf 15101206733) (lf 2089087) (lf 88858040197222780681601030)) (node (lf 7449600047) (lf 12913153249393756520526) (lf 3342663) (lf 7449600047)) (node (lf 8389107771) (lf 15638257893) (lf 15033720928) (lf 8389107771)))) (node (node (node (lf 4765048839) (lf 12819292335) (lf 876643) (lf 139649252048936)) (node (lf 1548429) (lf 1925327) (lf 1859763) (lf 136354877866086)) (node (lf 26391030841352) (lf 52232641372183) (lf 141304224751841) (lf 26391030841352)) (node (lf 11879653521) (lf 53332690051105) (lf 3211631) (lf 11879653521))) (node (node (lf 9739988966106397196292) (lf 581699) (lf 15906480301) (lf 123157516910646)) (node (lf 15100813457) (lf 8707854109071898083468) (lf 1153058410315186360) (lf 15100813457)) (node (lf 483375) (lf 68725987057755) (lf 3211543) (lf 483375)) (node (lf 34088551858214) (lf 1876069) (lf 125353990062096) (lf 34088551858214))) (node (node (lf 2951695242168969035784) (lf 12027664488512300269574) (lf 140203773452463) (lf 876611)) (node (lf 88255274378863047984037892) (lf 13893165199) (lf 2072701) (lf 88255274378863047984037892)) (node (lf 12685025453) (lf 16980353229) (lf 3211569) (lf 12685025453)) (node (lf 1531963) (lf 60480052314150) (lf 1925144) (lf 1531963))) (node (node (lf 10256632912558071889926) (lf 1044949476048404616) (lf 1153051262549885104) (lf 138552827412566)) (node (lf 96218610196615) (lf 14027432081) (lf 69827176415294) (lf 96218610196615)) (node (lf 11745419407) (lf 123710025162959) (lf 3260747) (lf 11745419407)) (node (lf 8389107757) (lf 16712016103) (lf 1925283) (lf 8389107757))))) (node (node (node (node (lf 1335431) (lf 1564735) (lf 15638241449) (lf 100066832859176)) (node (lf 118209782145159) (lf 745549) (lf 811059) (lf 15772418144)) (node (lf 127005875364007) (lf 1728595) (lf 9445881521099733975230) (lf 127005875364007)) (node (lf 3288719401) (lf 17114603743) (lf 3260753) (lf 3288719401))) (node (node (lf 13355835527) (lf 4228358193) (lf 2056427) (lf 15033172020)) (node (lf 999887088542466190) (lf 5436448837) (lf 16712130775) (lf 16912449643)) (node (lf 101716705222823) (lf 1108007568553951430) (lf 3187075) (lf 101716705222823)) (node (lf 3557187603) (lf 123710025212065) (lf 3252619) (lf 3557187603))) (node (node (lf 11342585993) (lf 1728707) (lf 69826438291535) (lf 136351656640566)) (node (lf 1368227) (lf 7449731143) (lf 8523849851) (lf 1368227)) (node (lf 1925293) (lf 139103322218715) (lf 3211559) (lf 1925293)) (node (lf 105015777091735) (lf 1062977070778040516) (lf 1335320) (lf 105015777091735))) (node (node (lf 7674638256168252850312) (lf 15503909063) (lf 17248936145) (lf 16644595832)) (node (lf 1368103) (lf 53331750395921) (lf 68727664771132) (lf 1368103)) (node (lf 15906349229) (lf 53332690034775) (lf 3277119) (lf 15906349229)) (node (lf 12819341499) (lf 9076870068535266394278) (lf 426019) (lf 12819341499)))) (node (node (node (lf 4630585349) (lf 8523341879) (lf 2040041) (lf 123156577386536)) (node (lf 17593863946248) (lf 745539) (lf 2023651) (lf 15301697636)) (node (lf 8486322024707295297670) (lf 1794259) (lf 141304359002361) (lf 8486322024707295297670)) (node (lf 3288670225) (lf 140202699579599) (lf 3342685) (lf 3288670225))) (node (node (lf 7305658333200028598407) (lf 4161241136) (lf 13429720636300764741676) (lf 1925172)) (node (lf 1318945) (lf 7315497029) (lf 17114783927) (lf 138555109113976)) (node (lf 101716168319113) (lf 1108007568553853078) (lf 3293443) (lf 101716168319113)) (node (lf 102266796662946) (lf 1153045214564941984) (lf 10939924496) (lf 102266796662946))) (node (node (lf 9731956871) (lf 1679557) (lf 17114718439) (lf 14362894422)) (node (lf 29140078370853) (lf 4058707078566841466894) (lf 8523833403) (lf 29140078370853)) (node (lf 1417261) (lf 16980353243) (lf 3162411) (lf 1417261)) (node (lf 9076626847213796245654) (lf 1062977070777794724) (lf 548888) (lf 9076626847213796245654))) (node (node (lf 30238247673875) (lf 127008023044231) (lf 15638077617) (lf 17047249022)) (node (lf 56627600613383) (lf 14027448465) (lf 1153060609606779068) (lf 56627600613383)) (node (lf 7449485359) (lf 69825498701903) (lf 3342661) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 9076870067985174806694) (lf 1335363) (lf 9224227824150620029082)))) (node (node (node (lf 4764803079) (lf 12819325111) (lf 1925227) (lf 15771959336)) (node (lf 14698373275) (lf 1794253) (lf 2056403) (lf 139653278580836)) (node (lf 26940786647049) (lf 14765670596) (lf 141304358969569) (lf 26940786647049)) (node (lf 97318390276241) (lf 9371954918371161194702) (lf 3244397) (lf 97318390276241))) (node (node (lf 13745036271621) (lf 4026925088) (lf 15906676909) (lf 12214362166)) (node (lf 6509830161) (lf 14832771277) (lf 2039929) (lf 6509830161)) (node (lf 8560081976655523119240) (lf 8255152219) (lf 3178761) (lf 8560081976655523119240)) (node (lf 3557179428) (lf 6913040483) (lf 13087408144) (lf 3557179428))) (node (node (lf 13892968591) (lf 1630279) (lf 17114718383) (lf 15302418532)) (node (lf 55528088969221) (lf 14027448463) (lf 17114816731) (lf 55528088969221)) (node (lf 4094009381) (lf 139103322218701) (lf 3309867) (lf 4094009381)) (node (lf 12416630952) (lf 60480052543558) (lf 15301640216) (lf 12416630952))) (node (node (lf 47832447000599) (lf 15638077639) (lf 1071986469257216176) (lf 14362173526)) (node (lf 88859811084653856798556166) (lf 1712333) (lf 69826438225983) (lf 88859811084653856798556166)) (node (lf 11879702695) (lf 123710025195735) (lf 3162443) (lf 11879702695)) (node (lf 68723570860085) (lf 16712016103) (lf 15302156388) (lf 68723570860085)))) (node (node (node (lf 10134560903) (lf 140200551833775) (lf 1007723) (lf 12214255668)) (node (lf 990895282853200012) (lf 1794243) (lf 1728691) (lf 138553901154406)) (node (lf 26391030824968) (lf 51682885648454) (lf 17249050849) (lf 26391030824968)) (node (lf 797232803100295312) (lf 53332622934096) (lf 3244399) (lf 797232803100295312))) (node (node (lf 9740061023700435124228) (lf 680003) (lf 139104127590605) (lf 125356540198966)) (node (lf 303139) (lf 5436465223) (lf 140754200477880) (lf 303139)) (node (lf 876591) (lf 68725987057741) (lf 3277079) (lf 876591)) (node (lf 34088551858198) (lf 59380406698052) (lf 15771762704) (lf 34088551858198))) (node (node (lf 6493974569610265067656) (lf 12027736546106338197510) (lf 9372022478413690945710) (lf 1925187)) (node (lf 125905692598437) (lf 16040845519) (lf 68727732019293) (lf 125905692598437)) (node (lf 15906250925) (lf 1810637) (lf 3227955) (lf 15906250925)) (node (lf 4228358203) (lf 495452590436827174) (lf 16643981336) (lf 4228358203))) (node (node (lf 10256777044238822162438) (lf 127556637982856) (lf 1007715) (lf 139652339056726)) (node (lf 127005338443943) (lf 1843409) (lf 69826371108926) (lf 127005338443943)) (node (lf 16040452263) (lf 140202833862871) (lf 3293515) (lf 16040452263)) (node (lf 68723570810925) (lf 136904835915945) (lf 16644333688) (lf 68723570810925))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x74235ac36109e1 0x13f20e4c1c90926 0x120427e41d1898e 0x12b41c783268d6f) (w 0x1aee19f83a08d73 0x124e249849d07cd 0x1af624884970a05 0xa8a35fc483037d)) (q (w 0xc82360c38506f6 0x68c0df46c38912 0x1b1e26884ea8d8b 0xca61948491065d) (w 0x1b1a197c4a30981 0x18c431986350a1e 0x18cc21986288d93 0x1b361db83d68d97))) (q (q (w 0x15e2367c40f0985 0x134427746d18b56 0x1b5628784ba8da7 0x1b5e25782210399) (w 0x94c36cc433078d 0x1b76133832c8db7 0x1b7e18f848109f1 0xca2370c24f062d)) (q (w 0x83c27e46e384d2 0x1b9e28986d28dcb 0x6da374c2ff0769 0x129c33f46eb8346) (w 0x12a426046ed8946 0x10cc27946ef882a 0x14c629885408de3 0xa442ab85930afd)))) (q (q (q (w 0x115c0a645418282 0xb3436f46f38846 0x9a400542c98592 0x1b7e10381cc859b) (w 0x15660a085350ab1 0xc7a37ac4af0399 0xad414046f78d6e 0x199c00546f984fe)) (q (w 0x9a419646678bfe 0x86610c814c8df7 0x13ca166c2450599 0x133427e46fd8852) (w 0x124424f81ce8dff 0x155e2ab81408e03 0x11ca381c3530dcd 0x66423e42bb8576))) (q (q (w 0x1adc19047058876 0x1c2606a81b88e0f 0xa0a385c1a30369 0xcaa386c2e30062) (w 0x131c273470f861a 0x1c4e10782348e23 0x6ca38ac20f0379 0x94c1e5471781aa)) (q (w 0x1c6e24184e68e33 0x31c38ec2450015 0xdb418f471f805a 0xa44368859c8e43) (w 0x1b46108859d8896 0x1c54391c4830dc9 0x1c9e05c80aa8e4b 0x140a394c1a30379))))) (q (q (q (q (w 0x169c295472b89a2 0x462396c0050aa6 0x7ec272472f81aa 0x1cce0d181b28e63) (w 0xce239ac47f0781 0xf1a39bc095069e 0x8140a6443f887e 0x3541e142038406)) (q (w 0x29c0f582248e73 0x14d429940a78156 0x14ce0d6814c83d7 0xa8a29ac20f0e51) (w 0x11ec23a82d1087a 0x57c23942d1848a 0x7ec118415f88f6 0x11cc0af8442887b))) (q (q (w 0x1cf605a843c8e77 0x49e0bb81270215 0x8da39fc4d90299 0x1d0e05a874183f6) (w 0x7023a2c0770649 0xdb43a247478346 0x14b429580048e8b 0x2a604980a88a57)) (q (w 0x1692296c03b011d 0x1b404547498ab2 0x41c29981cc8e97 0x7b42504533818e) (w 0x31c0a68533035a 0x3fc0a641ed820e 0x1d3610384fa81ff 0x502396c72d0281)))) (q (q (q (w 0x11fc1df45538aa6 0x1d4605780908e9f 0x1aca2bdc57b0521 0xce23a9c5150a36) (w 0x135c1c68755812a 0x1d6605a83a28eaf 0x13f23adc4410791 0x1494002475d8906)) (q (w 0x1dc19145258a4e 0x1d7e03683248a4f 0x141239fc4270e7d 0x31c093476189a2) (w 0x1d8e10381c2824f 0x1d223b2c4a50975 0x13f40ba844b0416 0x12240e0474989f2))) (q (q (w 0x14323b3c0770646 0x1c6c0da47698442 0x1d7e12b875e8e37 0x1923b5c36d0741) (w 0xdb430e476d8336 0x63c11b476f8c1a 0x6dc24383c08ee3 0x11ec15c84748ee7)) (q (w 0x1dde02880668eeb 0x141a3bcc30d0659 0xedc1ec477b870e 0xac01681ce8efb) (w 0x111c22485408eff 0x1e0e24283da8f03 0xed23c2c3fd0981 0x1e261ab878785ea)))))) (q (q (q (q (q (w 0x1b023c5c4c709f1 0xeca360c6230c5e 0xd241d7478d8702 0x1e4602881828f1f) (w 0xc8a3c9c1070395 0x24c0f747838f06 0x7be1a984f28127 0x14123cac02307d5)) (q (w 0x7ac0024797892a 0x1e6625583e683d7 0x19a3cdc0510155 0x113c086479d809e) (w 0x12bc28281cb08ae 0x86610f82188f3f 0xf6a10fc17f0395 0x14c17047a1876e))) (q (q (w 0xbfc1fc82808f47 0x1e9e26384fa8f4b 0xf323d2c26b0f49 0x141a3d4c4eb092a) (w 0x1eae39f814d0436 0x1426284848d0a15 0x117a0d7c0c9035d 0x914138445f8846)) (q (w 0x9c612483ba848b 0x43a085c0c70215 0x31c086410f818e 0xeee2108442821b) (w 0x38a070c0c501c1 0x31407240e3818a 0x110e25384ba81cb 0x1b3a285c4a70981)))) (q (q (q (w 0x106421847ad8a42 0x10be20c842e8863 0x3e207ac0c101e9 0x30407b40f98182) (w 0x3de06181aa8183 0x97a0d5c23d04b9 0x106c226425d847a 0x93611d824c84bf)) (q (w 0x372225c41b0895 0x12943c240dd817e 0x1bbe0ea86ee889b 0xb42299c4b30a65) (w 0xdcc16442d1828e 0x1e0620d87808593 0x120f6c4b303d9 0x14a4002452f8a5e))) (q (q (w 0x14a62a78140800b 0x5022a7c5510281 0x157c07b41418aaa 0x3de2b080f68aa3) (w 0xa422aac5770521 0x15f4148455f8af2 0x15de2bf82908ac3 0x1512148c5810521)) (q (w 0x16a429445458b52 0x15562d485548a53 0x153a002c5ab0009 0x16ac2af454f8b56) (w 0x150e2d385428abf 0x15b22a4c5a70a91 0x169c2b8456d8b4e 0x15462d385508ae3))))) (q (q (q (q (w 0x5022bcc5a10b0d 0x16842b041418b42 0x14ee2c9853a8ac3 0x16222b9c5930ae5) (w 0x164c297457d8b26 0x15de2c985768a5f 0x2a2a6c56b0a99 0xa64005456b8cc6)) (q (w 0x91e123800a8533 0x2a121c2430015 0x8e4005457f8cc2 0x926124800a8473) (w 0x2a14ac2950015 0x182c005429f853e 0x161e32b800a8b03 0x2a2c4c66b0015))) (q (q (w 0x193c00545938cde 0x169e31c800a8b43 0x2a2d4c65b0015 0x194c00545ab8ba2) (w 0x182e311800a8ba3 0xa8a005c5b70015 0x2415145b78be2 0xa8e2fe85b68013)) (q (w 0x9c22b5c5fd0ad5 0x17ec2bf42718196 0x8e62f782388aff 0x1602124c0cb0491) (w 0x17dc2c345818bca 0x162630085888b0f 0x16822c9c6030b25 0x17ac2d345a18be6)))) (q (q (q (w 0x16a62fc85a88b4f 0x17422d5c5c70b55 0x17a430545b78bea 0x2e2d7800a8ba3) (w 0x6da299c5330391 0x3543b945af890e 0x17c606a83c48bdf 0x17ee0d381a50e59)) (q (w 0x17f60dc81b501a6 0xbfc20282530505 0x1a9400486668c17 0x40c25983ea8c47) (w 0xde41c180088c73 0x194e0b384ee8c9f 0x195e17f84130501 0x10640aa82af0a81))) (q (q (w 0xeaa32dc3c10786 0x124a330c38305e2 0xf9a331c44f07f6 0x19be227866b8206) (w 0x13141f7844509f5 0x7c411b46a5892a 0x1dce25384be8e5b 0x14aa3c2c4d10a0d)) (q (w 0xda437f47af80de 0x1ec6076877c8dff 0x134c1c583110e6d 0x1bc0d481be8623) (w 0x1ece24481be8e6f 0x80610081410ac5 0x158e2aa858b0685 0x1ae23dac0ed07b5))))))) (q (q (q (q (q (q (w 0xd2c31146b984c2 0x1ee61ae86e08f6f 0x1eee1c8838b0c45 0x164a3dec4830379) (w 0x1e723dfc6ad0012 0x12c02f479d8086 0x1cc3d747c1809e 0x1f0e042870e8f5f)) (q (w 0x12d404283930e1d 0x1b8e04186e28e1f 0x139a37dc0830df5 0x1e7433347c58996) (w 0x1f2604186668f8f 0x1f2e0b6816f09f5 0x10642aa85950861 0x5ac3de87ca8f9b))) (q (q (w 0x14a42ad47bd82da 0xba42aa85828f9f 0x12c413383268fa3 0x1f560aa84308fa7) (w 0x1caa3c8c21d0f21 0x8843c247d78a22 0x1f0e25a87c28fb3 0x154a3edc41d0781)) (q (w 0xf6a0f2c1e50aa2 0x54c27447dd890e 0x1f160fa87c489d3 0x10ac153874f09c5) (w 0x1f862be82e88fbf 0xf6a3f1c0b50741 0x5ac3be47e58036 0xedc1e047e782de)))) (q (q (q (w 0xb1416583d68fd3 0x1fae2b7824c8597 0x9323f2c0190fc9 0x113c23d47ed854e) (w 0x1fc61db83be8fdf 0xa1e145828705d1 0x1fce15682b10789 0x10643ea85590b35)) (q (w 0x107c20d84f88fab 0x82c26784fc8feb 0x1fe613383e48fef 0x14323fdc3b70fc9) (w 0xc0c13e47fd8726 0xe8c16184f88fff 0x10643ed480186de 0x200e10582308fb7))) (q (q (w 0x161a3a7c74f09c9 0x55427448058012 0x201e227850c89d3 0x202606b8039023d) (w 0x13f208ac1150381 0x314121480b840e 0x203e1b784fc901b 0x1d32408c4cf09f5)) (q (w 0x1444369474d888a 0x15dc2cc842e8da7 0xc0c3ce85868b33 0x7d440148138172) (w 0x61c0c585569007 0x205e1088234902b 0x2066229810707cd 0x168240dc3610cf9))))) (q (q (q (q (w 0x1f1a40ec6790012 0x159c10a47c78172 0x9a4043832c8acf 0x93c13d481f896a) (w 0xe2400f862305ee 0x12b435c8327065a 0x150235cc269061a 0xd8c3db48218fee)) (q (w 0x1f243dd832886c7 0x1c8e39181be8f6f 0xf0a3ddc497062d 0x168c22547c9876e) (w 0x138e15584e29047 0xa023e9c30d0fa5 0x209e1fc882584ce 0x20a617682f70c45))) (q (q (w 0xe82415c20f03a1 0x12541f3482d8676 0xfdc28a844f0a06 0x140c24a83e4905f) (w 0xfdc417844f0e3e 0x111427f482f8a2a 0x114413183ec9063 0x20d628a84429067)) (q (w 0xe9241bc3930cd9 0x126c1f5483985ce 0xe44193483b8662 0x10c140483d84c2) (w 0x1c8e1078722907f 0xfac1f2817f0215 0x2106181828082ff 0x109413848438086)))) (q (q (q (w 0x2116041859284e3 0x1b1a423c4550e75 0x192424c43906ba 0x1412028c19500a2) (w 0x1e4a425c4570446 0x145425d4793843a 0x128c36a484d8946 0x213e3f382348dab)) (q (w 0xe8a428c105026d 0x740d542cb8596 0x1f3e3e7819090a7 0x6f242ac031026d) (w 0x702078c20d01e2 0x154c29787af01e6 0xafc1eb40f38aae 0xb2e16588578586))) (q (q (w 0x21661fd844f08ed 0x19ba42dc18d046d 0x1c7c1f3466f87f6 0x217e251885d87ca) (w 0xe14430c2eb0765 0x219616c824490c7 0x13aa433c4af0ec1 0x10cc27548698a3e)) (q (w 0x1e56010879490d7 0xcb2436c429077d 0xee41e4486f8e02 0x87e0c0821e90e3) (w 0x432439c0810b01 0xb2416748758052 0xb3e13382788593 0x1e1243bc30d062d)))))) (q (q (q (q (q (w 0x94c18b48798946 0x11f617f847c90f7 0x8da43ec0870ef1 0xeca274c1fd09d2) (w 0x8f4293487f85fe 0xee42504881847e 0x2216107866c9107 0x122a443c0b50115)) (q (w 0x2226120823f0346 0x115c284488b898e 0x14444428230911b 0x221627884eb03e2) (w 0x223e28f83050761 0x1964403c4ab100d 0xa2411e825f07be 0x15642d2866d0482))) (q (q (w 0xa2632e85ed031a 0x140a1efc26307c9 0x1c82281c4ab089e 0x1fe2448c23f047a) (w 0xe0c28447f98962 0xb5c055489388aa 0x2256258832c85af 0x225e120823b0e71)) (q (w 0x1b720b2c16501c1 0x8f43da46dd8962 0xe1c28448998482 0x11541ca85089137) (w 0x227e1dc8718913b 0x228619582d90659 0x2132451c4a70655 0x143c43c48a5881e)))) (q (q (q (w 0x229e448866c90f3 0x6ca454c3fd0ec9 0x226430448ab83f6 0x63c11a48998cb2) (w 0x99c1fe86f8915b 0x1d961f987648df3 0xcaa457c30d064d 0x1bea458c3270056)) (q (w 0x22c2459c30d094e 0x20da45ac4a7061a 0x12ea41bc3651056 0x22e625388b78a42) (w 0xeba45dc4330791 0x8f418f48bd8176 0xd941d548bf847e 0x230e1c283aa9183))) (q (q (w 0xf1a462c077037d 0x3b429a48c784a6 0x12ec25188a69193 0x232e0ce847a914f) (w 0x20aa466c077011d 0xc343dc48cf86da 0x234e176828291a3 0x194246ac3910dc5)) (q (w 0xd541d848d78a3e 0xfc4203889891b3 0x1b7618686dc9133 0x8ba46dc3850759) (w 0x235c1d748dd841e 0x173c293864d0702 0xd541cc823f047a 0x7ec0da48d78c6e))))) (q (q (q (q (w 0x18dc0d188d70cd2 0x13aa46bc0bb0c42 0xad415c8317092e 0x237e05d83ac8573) (w 0x83c0df435986b2 0x238e03b88e18346 0x1302445c88b0cd9 0xadc15c48e587fe)) (q (w 0x239e03687228573 0x146c33485151115 0x103c31b86210886 0x235c46786509117) (w 0x213433648e98c6e 0x222c326840f11d2 0x235c453865091d3 0x146c445864d081e))) (q (q (w 0x1a2445c8e90cd2 0x11ea17ec2fd009a 0x17b43e748a785da 0xd8444245ed8cba) (w 0x197626286370866 0x4d42f680e70511 0x8340c280cd02a2 0x8c411b81b3040e)) (q (w 0x7ec26384cb106e 0x2d444c865d0cd2 0x193444484c503b2 0x68c46b86511102) (w 0x44431b888b0c42 0x119407381348f9f 0x17b4283850d0512 0x61406680d9095a)))) (q (q (q (w 0x6cc3368207041a 0x132c41b8231046e 0x18dc0d181fb098e 0x2212144c111098a) (w 0xa24334836110da 0x90411d87cf0caa 0x222426281d9016a 0x235c32888810c9a)) (q (w 0x8ee31b888b0c42 0x19a4120c1fb0e15 0x182444b86550cba 0x2d431088890476) (w 0x8ee46b86510c6e 0xa26048870d0749 0x11d22f6c25304f1 0x8ec2e7463788b2))) (q (q (w 0x197613583e48477 0xf1a386c25310ed 0x59624d83cb02ca 0x74a3e7c2ff0505) (w 0x147c37848378442 0x220625a81d290db 0x1344219851109d5 0x12fe28784be910b)) (q (w 0xc5a444c51b0979 0x12740e7488b86a6 0x22661b283ac912f 0x382444c3f71111) (w 0x12bc3b448d782c6 0x20de257883691d3 0x211a475c3b90db5 0x211e28c829305e2)))))))) (q (q (q (q (q (q (q (w 0xa0c16d80230489 0x12ac1f242db84f2 0x113c25583ec91db 0x23c60b080e091df) (w 0xf5c1ed817301e9 0x1e8e17787a291e7 0x23d62ee80090b55 0xbd617582f50011)) (q (w 0x6fa433c21910cd 0x5320dfc0770d86 0x13bc275816703ce 0x17ee2fd81b491ef) (w 0x972370c3510dc1 0xdb438348f9857e 0x103c26048fb841e 0x23fe19d871091fb))) (q (q (w 0x1e4a480c085039d 0x15c42cf47938966 0x240e41684f08b3f 0x1f4a482c03b0121) (w 0x126c38c490786ca 0x113c25587609213 0x131c1b684f89217 0x243e1b686e4921b)) (q (w 0x217a453c455114d 0x754260485f889e 0x7c437e49118952 0x2fc06181b68dfb) (w 0x7c40dc40bf8bce 0x179e16983b48187 0x1f8a1a1c2a90685 0x120439047e386da)))) (q (q (q (w 0x24a489c801057e 0x2d411b4093835a 0x217e1fb885e922b 0x242a451c30d1145) (w 0x128c25f490b8a22 0x198628c8660897f 0x2172417c4ab105d 0x12ac337485d894a)) (q (w 0x21f625a887c8cdf 0x22b2423c29d108d 0x123435248ad8162 0xfa424783ec8d4b) (w 0xfb615487de87d3 0x1f7e30c80470b81 0x245e30c80450ccd 0x1ce248cc0d50dd5))) (q (q (w 0x36c0db4739876e 0x3bc01a811a9237 0x2476289872a81df 0x104425481d50979) (w 0x1f6625787d8923f 0x7860ef81e10379 0x2012490c0770119 0x1c419048058d22)) (q (w 0x1e40d481c09247 0xefc0ac843080f3 0x2400541a98786 0x179c1d749258b7e) (w 0x249e287872a8bcf 0xcc2494c35b09e1 0x216a198c4ad06fe 0xdc427c492b8162))))) (q (q (q (q (w 0x1afc27d492d899a 0x24be2ba825c8d7f 0x2fc1b883730a81 0x24ce28987d89263) (w 0xaa61d182a90741 0x129c49ac51b0975 0x1d2605f8748926f 0x17f23c0c0bf0f01)) (q (w 0x2fc32d45fd817e 0x149605f85248cb7 0x7aa002c0bf0009 0x2fc29541eb817e) (w 0x14be05f852e8a57 0x15622abc0bf0aad 0x2fc2a94559817e 0x14a605f85288aa7))) (q (q (w 0x5022a7c0bf0a9d 0x2fc4104141817e 0x150605f85409043 0x20520f2c0bf03c9) (w 0x2fc1004815817e 0x1f5605f87d48403 0x3ca3d7c0bf0f5d 0x2fc2fd40f3817e)) (q (w 0x102e2058910817f 0x3022fdc51b123d 0x163249cc52f0a96 0x19d22b0c3430ac2) (w 0x155a2c6c673113e 0x6342a0489f8a5e 0xabc218418d8fa2 0x3541db87390782)))) (q (q (q (w 0x149629285369277 0x14de2a9854901e9 0x1a82493c4a3124d 0x16da49ec4a3094a) (w 0x11ca49fc6870012 0xa424a0c43905ee 0x121c1ec494383d6 0x3540db49458382)) (q (w 0x252624c84ea928f 0xd0207fc0c701fd 0x159a4a5c5550b16 0x3640d941418282) (w 0xdac1b3857a8acf 0x25360b7844a8af7 0x23124a7c2190a19 0x40c1f748c58346))) (q (q (w 0x108421384ec87df 0x10841fa88c692a3 0x12cc3354953884a 0x1094211865c8cd7) (w 0x68c07681bc8cbb 0x255e06a880492ab 0x231a4a8c9510d51 0x472463c4250842)) (q (w 0x10141e3495981da 0x1dc076874692b7 0x2576076872e8e8f 0x21d60e588750399) (w 0x257e32280850391 0x24ba4b0c25707d1 0x1d7c0e9492f83d6 0x258e35a86a88ebf)))))) (q (q (q (q (q (w 0x25960e084890a4d 0x40c12b87670c89 0x19e41f383e501ce 0x1d9e21184250ff2) (w 0x13ae210842709d5 0x10840a380e10791 0x4841e44967884a 0x1094211885c8243)) (q (w 0x25ae1aa83ac92d3 0xd9418f84890369 0x7ec273833b075a 0x99c33c80bd0c5e) (w 0x1ab428f86a9098e 0x108418284730a32 0x5240a3819f0846 0x2bc053496d84ae))) (q (q (w 0xa4012823506ca 0x1914085820f1056 0x10941f283e90966 0x1ab428f86a9030a) (w 0x108418284730a32 0x5240a3819f0846 0xd943b440a792da 0x1c9a3b4c423084e)) (q (w 0x42c1cb8029004a 0x23b425984b1044a 0x52c21183e507d2 0x29c21282a1053a) (w 0x960a48147033e 0x8961b680770e45 0x240a012c2670049 0x1cb405a8421084e)))) (q (q (q (w 0xdb42ee80b5030a 0x19e418184730a46 0x108421186ad004a 0x67c4b480a70d0e) (w 0x18ba012c149028e 0x254c348811901aa 0x109425583e701ce 0x185c0c280250846)) (q (w 0x7c40fd8950804b 0x961fc8024814f 0x19aa396c0b50bb9 0x8d2335c4250846) (w 0x19ac322820f0e5a 0x1a1c0c283f90d5a 0x1d740de4903804a 0x254e394862e92a3))) (q (q (w 0x14341f3820701ce 0x19ac32289030956 0x1094211842707f2 0x1ecc2934903804a) (w 0x24a4354452780ee 0x109c11781f103f6 0x14323d9c1850842 0x81c10786ad0956)) (q (w 0x18ba494c423084e 0x1ece49489030f66 0x108421381fb12c5 0xfe4335490383e2) (w 0x1ece01287b30c8a 0x12ac356820f0ded 0x24a61fd80248def 0xfba392c7250d59))))) (q (q (q (q (w 0xfbe21284230966 0x24a6211892907d1 0x39c09588ed0e49 0x108c1f786451252) (w 0x1ecc1b28025084a 0xf8c3b385dc87df 0xf8e01283ef07f2 0x19141f186f707cd)) (q (w 0xfe4133866b0cf2 0x1ecc1b283ef04ae 0x962128423004a 0x14dc1f1c1f90acd) (w 0x159e0ce85be87df 0x6742df80b10bb9 0x2c42b3466b846a 0x1ff43564567846e))) (q (q (w 0x240c2b346f7841e 0x13ca2b3c1850bba 0x70a392c35b0a3e 0x81c37b47b3863a) (w 0xf0237bc423084e 0x18ba3fec15702b6 0x12b435645678ace 0x1a1a37bc6f7041e)) (q (w 0xdb43ac49038a42 0x1a444ae862e8eb3 0x185c012869b030a 0x1d0c354492992ce) (w 0x614290851b0d0e 0x12a42ee84bb0c5e 0x1d0e2b389290c8a 0x1c52494c0b50469)))) (q (q (q (w 0x18ba38ac0ed0fba 0x231c3eec6910e72 0x15ac02187cf0496 0x5240a3819f0d0e) (w 0x9434d85670c2e 0x20447d864492bb 0x10c027802f00da 0x5240a3819f0ad6)) (q (w 0x258e33c895d0ace 0x13c35b82070e4d 0x95c122802b0e42 0x19e41cb836d12c6) (w 0x51c0cf82a1053a 0x942b384f50292 0x722015c95d0732 0x1914042829d83b6))) (q (q (w 0x8d4150c207041e 0x61401585dd016a 0xae4ae87430ace 0x108c182851908e5) (w 0x1bdc4a947278842 0xf6292803c8def 0x8d40e180b500f6 0x96c03d87828a4b)) (q (w 0x2d40ab82368e87 0x1d0c295803d0aa6 0x1e42928209041a 0x197c20b86f70cf2) (w 0x9434d8059030a 0x7ec317403d801a 0x177405a823700b3 0x11cc28886a9030a))))))) (q (q (q (q (q (q (w 0x1a1c21184210606 0x67c01586ad0e4e 0xae0a481470ace 0x3b44ac803d0231) (w 0x614257803d8c8a 0x1a6c0a48147033e 0xf203cc111004a 0x67c03c85050442)) (q (w 0x108c21381470222 0x9434d81850292 0x1e6209802a807b 0xac236803d0c2e) (w 0x1496236802a807b 0x108c2b3c2071135 0x1c9e1aa86e88def 0x1bdc0c28235015e))) (q (q (w 0xf601e86870a4a 0x257a292c40f0055 0x1a1a37bc207041e 0x11bc236878d0e5a) (w 0x61411a80af0056 0xf435685250542 0x4cc37b866a8543 0x1ab401581850542)) (q (w 0x2042b54133807a 0x16fc0ce81db0392 0x8bc11b82070162 0x14943178185014e) (w 0xae015846d0bba 0x83c38a87b312a1 0x1e430b80a781da 0x9434d802b0c8a)))) (q (q (q (w 0x4cc33c803d0d5a 0x84094810c8057 0x10840958120807b 0x1f7203cc02b084a) (w 0xf413d824b04a6 0xb40a3819f0606 0x185c0158149021a 0x195a090c0250d36)) (q (w 0xf407387a104ae 0x9434d802b0292 0x4a609080790d22 0x97c099c5590b49) (w 0x8d40ef87fd02ea 0x105c2df80b7046e 0x1df416383b7030a 0x1a4409486870f42))) (q (q (w 0x9434d812100f2 0x4840ce802b01ce 0x1f340fa82328253 0xccc15884f70f02) (w 0xefc1d283a302b2 0xa0412582e30786 0x61432f80b704fe 0x111c1db8149007a)) (q (w 0x6742df87a104ae 0xac073812b0efa 0x1a6c09480790d22 0x1a1a094c121004a) (w 0x1e8412b81290cae 0x39c09080790d22 0x1a6c0a4802b007a 0x10841e44025804a))))) (q (q (q (q (w 0x9423a402b884a 0x139203cc4210846 0x146c03c4121898e 0x4ae3b483a28253) (w 0x191433c890f1205 0x131c26084a9094e 0x1aa403c832f0d5a 0x145403c41478252)) (q (w 0x7543998644833f 0x8ce317896703f6 0xb8c35687590bb9 0x108c012819f08ee) (w 0x52c0d7419f8842 0x6be19e87808297 0x52c0ea87170c2d 0x19e418684a10342))) (q (q (w 0x109c31781fb033e 0x109435481470972 0x8ca0a5c0790252 0x52c348802b019a) (w 0x240c0a381290d52 0x3340dc402b80f2 0xae207802a80f3 0x4a625081a10365)) (q (w 0x19e20a3c41308e9 0x1b41b2836d0652 0xec059808f0746 0x9dc18186170b7e) (w 0x11e417184750826 0x52e01284210846 0x13e20cfc04f0ad5 0x502119c36f088e)))) (q (q (q (w 0xe041d64277834a 0x14a42ca42a186aa 0x3440c5811e88db 0x18bc103843c88df) (w 0x108c21384ad0a1a 0xc7403b88f2884f 0x19e404583b70ff6 0xb2c2bb854b084e)) (q (w 0xd944638691076e 0xe941d1833d067e 0x10f605a865f082e 0x10f434d84ab0ecd) (w 0xb8c17f86870a46 0x108c088841308ee 0xac26e80250842 0x7d40758214887b))) (q (q (w 0x8dc08e823512b2 0x19a25cc18f0076 0x94018819f833e 0xc0c05c80910a4b) (w 0x15dc2b484b90b7e 0xd94213867906d6 0xe941d1833d067e 0x13d405a865f082e)) (q (w 0x12e605a8090884f 0x132419e805909cd 0xb2c25c803b0fa2 0x101434883b707da) (w 0x108c21382e308ee 0x9432f8421082e 0xb8c0954059816a 0x19741f384770216)))))) (q (q (q (q (q (w 0x16434d84ab07f2 0x108c1cc80b50a46 0x9421284210292 0x10f430b802b09ba) (w 0x16fc05e819e8057 0x9404880310076 0xa8202cc5dd0c2e 0xf5408e412b815e)) (q (w 0xcd4190831f0112 0x1c44272842b1296 0x13e41158229088e 0xd541d6836503a2) (w 0x2bc263865f082e 0x164343812b0cf2 0x177434d86870c2e 0x1ab420283f90d22))) (q (q (w 0x1a1c17f851908ee 0x1084211843d0056 0x16fa015c5dd004a 0x2d40588687060a) (w 0x109c0a586ac80b3 0xfe417f869b0d0e 0x108c23c82e308ea 0x185a044c0250842)) (q (w 0xac23a80890826 0x177401284210846 0x16fc05c85248057 0x185c05a80910076) (w 0xac354851f0d0e 0xacc2b140898bba 0xdbc0c7803b00ba 0xe941d185bf0666)))) (q (q (q (w 0x105c04482e30606 0x144435686170cbe 0x1aa428f8687016a 0x11e202ec5dd0056) (w 0x1084211805d05fe 0xcec2754089804a 0x1640448687074a 0x108c02e847905c6)) (q (w 0x1aa42ee80250842 0x105c2b140598056 0x1761b783330cbe 0xac446387f10d21) (w 0x1fe434d805d055a 0xe941d1836d0cf2 0x108c209847705c6 0x1ab401284250842))) (q (q (w 0x147c34380b50a22 0xac02c81470d52 0x177401284210846 0xae1058810804b) (w 0x7aa02cc1fd0a81 0x8c202ec07100ea 0x544b24089841e 0x1f0a08ec077002e)) (q (w 0x153c2a3412b86ca 0x82c2ab41478182 0x39c0e141498422 0x67e23f83d88297) (w 0xf62159c33f1071 0x6ca1b7c17102ea 0x68c11787290226 0xd403a808c8227))))) (q (q (q (q (w 0x105e1c3893287db 0xc7c210c2c70f15 0x13c122442386e6 0xb7613e806705ba) (w 0x1392212c0bd0769 0x5ac07c4427885a 0x139208dc11b023e 0xf540e1443d8996)) (q (w 0x1cba272c6bf0997 0x1b5c31a44eb87aa 0x18d22b4c61f0a4b 0x187c3198627082e) (w 0x3de29780f68ad7 0x16fe0fc80d90371 0x9e2213c1fd084d 0x20c41f445dd85fe))) (q (q (w 0x18be08483ea8c2f 0x1234262880b0399 0x107c20e848a8c8b 0x197e1fc88ee8cbb) (w 0x33e06781f90371 0x13f2335c04f005d 0x1a5a267c4cf03be 0x19e631f8681082e)) (q (w 0xf3a343c4af03a5 0x18ca348c433080a 0x1a6e31a8629110a 0x1f62354c1a51029) (w 0x1e43d446ad8a22 0x1bde21986f103e2 0x72a2cbc52b0b2d 0x189a0e5c0c9018e)))) (q (q (q (w 0x12541e347158a3e 0x1cb628f863c8e2f 0x1d0e255845d1239 0x3823acc3f1078d) (w 0xee43ac47678882 0x536012814c8eb3 0x7b2299c0250a65 0x9410141ed804a)) (q (w 0x1cee012873a8407 0x1eaa10cc0250431 0x940044769804a 0x193e012864e8013) (w 0x219a3c1c02511ed 0x9417a478d804a 0x1e86012894e85eb 0x722012c02501fd))) (q (q (w 0x8342ab40ff8102 0x1e4622987908f53 0x16a23d5c107032a 0x242e847b38012) (w 0x37c21b83c88f87 0x88c44647dd880e 0x1f963f288f28ff3 0x1622405c4830365)) (q (w 0x7e42ab48118012 0x202c273483183e6 0x219e209847c9073 0x23a446c1f90a81) (w 0x6640a640338066 0x85c0a6489b8326 0xe5449f4217843a 0x104c23d48c7871a))))))))) (q (q (q (q (q (q (q (q (w 0x66423a48ef85fe 0x160247bc3fb089e 0x242d349038012 0x253e04085b69267) (w 0x254e28f82f10761 0x256610b80a90299 0x1c5a117c7cb045d 0x1c5e43584070866)) (q (w 0x23924aec0810ccd 0x37c3ad48e58952 0x257e22983e68eb7 0x188a4b1c0770115) (w 0xe342844965870a 0x10602087c092cf 0xf223e0c51f10d5 0x5324b4c433080e))) (q (q (w 0x1484261496d8882 0x65c020496f8822 0x25c61ad88bc8083 0x247622d84ab1239) (w 0x25ce21a8251079d 0x257a4bac21b1135 0x1f0a4bbc14d004a 0x8ba1abc34706ae)) (q (w 0x11141f4422f8422 0x1dfe3bf871c92f3 0x2a2217c46d085d 0xe1c45e40a98436) (w 0x96c12c894288db 0x25e612b89789287 0x3724bdc05300cd 0x3760da81b703f2)))) (q (q (q (w 0x8d24bec52f0291 0x8243d4497f8312 0x117411187608f53 0xdc04849818956) (w 0x6b44af814c9307 0x12cc10b81d3093a 0xe341ca8932930b 0x262610184ee930f)) (q (w 0xf024b4c0c512d1 0xb7c3c2498b81aa 0x14b24c6c4d10a0a 0x2cc482452d8166) (w 0x263e1bd8932920b 0x1bf60dc86fd0bdd 0xf2a4c8c45107d1 0xfaa3b3c3c70ece))) (q (q (w 0x11741f349938052 0x2656219863e88bb 0x23da4c8c2631321 0x9422e48f78876) (w 0x10fa012c4ab029a 0x64c23b443f84a2 0x113c22887be88bb 0x266621d814c932f)) (q (w 0x125426a881909e6 0x41c101499b89de 0x10ec0ae8474933b 0x1dde0ca877688eb) (w 0x5321efc45107bd 0x115c3c640938126 0x13c24cfc203040a 0x25e21a7c4d3069e))))) (q (q (q (q (w 0x82c3c0497981ce 0x21c23c0c4fd09f2 0xbac46143f187e2 0x230e10b853290e3) (w 0x268601d80b10121 0x25b24d1c52f1061 0x231c3ec496d89aa 0x110410b8092918f)) (q (w 0xe34481409389e2 0x1dee103877a934b 0x1b0201ac035011d 0x218c1ab83af0f12) (w 0x13bc4c0820286af 0x13bc4b684f290c7 0x10a43f4496d8406 0xf60bb803c9303))) (q (q (w 0x26424b9c40512e5 0x2ec150499187f2 0x25a606589688543 0xf7a40cc4b31031) (w 0x5543ea43df87f2 0x1e8625787a08fab 0x24ba41dc4b11075 0x14444cf492f847a)) (q (w 0x231e20b88c6933f 0x191211ec23d1285 0x1fd43a446458932 0x250e28e86ce8e93) (w 0x24a020c0b90081 0x129444440938406 0x269e28e88a89113 0x1d0e3c287430f05)))) (q (q (q (w 0x263e438898f0755 0x26a61bd83470755 0x13bc27984d51331 0x1d6c0a649998406) (w 0x26ae049849509aa 0x74a239c2db08e5 0x25924d6c48d0932 0x25d4284496586f6)) (q (w 0x2662453c455114e 0x101436c49758ff2 0x85c3cd89588db3 0x167e2cf844a8f37) (w 0x256605d89650761 0x17424d7c51b1151 0x11d4276464f8c9e 0x242c22782190876))) (q (q (w 0x13fa23ac4d10a22 0xdb4390895112f2 0x25e64d4880489db 0x13b246dc2eb11b5) (w 0x12740e644ed841e 0x23c41f849b1891e 0x26ce135871c91e3 0x144448588f70431)) (q (w 0x226c168802491ef 0x86c476838d004b 0x1444485844f0a06 0x32c33742d189a2) (w 0x81c27f48f791ee 0xfa424e844503a6 0xc8412b806d07d6 0x26d61b684b30e42)))))) (q (q (q (q (q (w 0x32c301844f0f31 0x241244799818e 0x26e624a84ee936f 0x12ea4ddc373125d) (w 0x266a4dec6b10ea6 0x1a224dfc4b306c2 0x251c34949c1926a 0x26d24e1c6310c32)) (q (w 0x26f44df8203020e 0x11d626e84b308ea 0x118c24a820309e1 0x9ac1f483eb08a6) (w 0x12cc1b086670212 0x17fa4dec51b07f2 0x11d449ac3f9126a 0x270a23ac3f90966))) (q (q (w 0x12cc23a84890976 0x30c4cd447587f2 0x1864349835301aa 0x11d44e089a70c62) (w 0x11d61fc84b3126a 0x11d425989351379 0x24d60f987d488eb 0x1adc27c88010da1)) (q (w 0xd843d589988da3 0x35437e47ab8b76 0x191c0eb88888dfb 0x69c0db447588ea) (w 0x120c40087489113 0x26f60a48234934f 0x2fa4dfc0710115 0x27062df81b901b6)))) (q (q (q (w 0xcd418f49c38422 0x23e62b9857711f2 0x23e419a80750641 0x52411843358aee) (w 0x271e28e84ba938b 0x218a07cc01501f1 0x1d9a4e4c4d10a1e 0xfd436d476784a6)) (q (w 0xfd43b346db8772 0x23c443649cb8772 0x1b6c23a486d8866 0x1b6e021866a88eb) (w 0x23c6084826b0102 0x6e24dec8151379 0xa8a08bc237022e 0xfe44cd83df0872))) (q (q (w 0x134c27989b90966 0xdb432249cd89de 0x134432986c6939f 0x17442f785868ca7) (w 0x1ad4049842913a3 0x50c10284990212 0x72c29981cd0392 0x72e25b81db0966)) (q (w 0x14bc4e9c1f31029 0x1aac33682311252 0x81c24c89cf0a4a 0x10ec27849d58442) (w 0x73a4ebc8c30406 0x275a4ecc0c9018e 0xe41f681cb13aa 0x50c1b080710122))))) (q (q (q (q (w 0x76c25989d91186 0x11d425b808b00da 0x50c24c89d693ab 0x275a4edc5e51186) (w 0x276c36b861d139e 0xd842f288c30286 0x76c4ea808b00da 0xe8a4eac475096e)) (q (w 0x1cbc31f49db9226 0x205411a89cb02e2 0x181c08b81f31062 0x2776297861f0c86) (w 0x244045803900e2 0x275411d860707da 0x42413586da93ab 0x275605a89d48db7))) (q (q (w 0x6e41f880d50bad 0x10ec27881f102c2 0x61c161882082c3 0x81c11a86ff09fe) (w 0xaa419d81610a66 0xdb44e783a10746 0x33c2ed85cf0bc6 0xd94416865282c3)) (q (w 0x134448585030432 0x17240b085110b8e 0x16b436d85aa82c3 0x16aa0b0c161016e) (w 0x172c0ed81610102 0x11d44ea85cd096e 0xd4c180842482c3 0x7b21f8c68d0b8a)))) (q (q (q (w 0x125c24c81cf0876 0x26e427784f303db 0xd8408b81f10966 0x12dc048806d03b6) (w 0x14ce21d81ee884b 0x59c11889490dbd 0x230c1a9853303e2 0x1b44ec84250c1e)) (q (w 0x59e25b84b303b6 0x109628f85110d19 0x45c29781f31379 0x147c3428651019e) (w 0x1d40388039084a 0x183a067c1670122 0x5840b380cf0a3e 0x1c541ab40cf88ea))) (q (q (w 0x24401d85b3017a 0x58406786050c4e 0x181c01c89dc819f 0x4c03880cf0476) (w 0x1a02067c0910116 0xd840a186fd12da 0x45e25989d91186 0x7bc4dc81ed09dd)) (q (w 0x73a0b3c3530966 0x7c40da81a1133a 0x12cc4ec811702ce 0x1e5208bc4b703b6) (w 0x17c032849508d6 0x2944eb819b0b6e 0x12c1028143013e 0x16ec46183610396))))))) (q (q (q (q (q (q (w 0x12cc25b81db13b2 0x2bc058805f8a3e 0x1b40678161022e 0x1b6c2e8406588ea) (w 0x1b403280b10b66 0x272c4e84065819e 0xc8a052c1ef0852 0x12240d386c31376)) (q (w 0xfc405281f1036a 0x253c1e88081082e 0xec1f68161022e 0x11d4032808d0072) (w 0x12cc4ec88c2814b 0xec057805e822f 0x6dc026895680bf 0xdec05186c3013e))) (q (q (w 0x236c18083ad06ca 0xec1a989cb0016 0xc8c162892e813f 0x28e24481a70d86) (w 0x6d40f88081013d 0x29402f894f0146 0xfb406780af02c2 0xf44032808d0072)) (q (w 0xc1c3dc405f88ea 0xeb41b286c10642 0x189c2d983530602 0x194046803b00be) (w 0x17e06780af02c2 0x16c443986db0b01 0x17e067805f0162 0xd4c37e886d0c7d)))) (q (q (q (w 0x18f439686070c3e 0x2aa02fc16100be 0xfd438c406580a6 0x272c2eb408d8772) (w 0x11043c9814c813f 0x126426a85ef0bae 0x17240f784ef0852 0x27a051c3530b8e)) (q (w 0x17242e581b901aa 0x147c051409f80be 0x12dc0ed809f03e2 0x5842ea85cb0b9a) (w 0x239202fc47500be 0x5e40a6409f83aa 0x261417f87048147 0x1ee431140a58206))) (q (q (w 0x22f2067c49709a6 0x18e2050c6e90142 0x271a0b0c49d1366 0x22320b3c4a507fe) (w 0x1adc0da88010422 0xaa424484810612 0x6de1b689b50fee 0x21520e5c3611399)) (q (w 0x73e11b8091030a 0x2d405885f50f55 0x40c0dc80cd039e 0x1c143a5898483db) (w 0x2d41b683a305c6 0x7b42f486270c6a 0x72c0f888f70206 0x7be1c687c283db))))) (q (q (q (q (w 0xa940c487d50781 0x1044cb89290b8a 0x16bc2c983e7040e 0x1a5c0668495135a) (w 0x26ac09b84f1069e 0x26140a181990876 0x40c25984dd0c06 0x26d411f81b6840b)) (q (w 0x8120dbc36d0fea 0x22c03681f306c2 0x2d40db80910062 0x1e40e741b78206) (w 0x40c05a81b700f3 0x26b43a683e6836f 0x10ec2788495098a 0xd844a784b3130a))) (q (q (w 0x10940db85f50206 0x1e420dbc511036e 0x17d42dd8203033a 0x3340e780b50162) (w 0x40c0db81f10372 0x120418486d0836f 0x2d41b682a9136a 0x18b431086270c6a)) (q (w 0x40c1e88511036e 0x1d7a0dbc05f03da 0x81c22283e90926 0x26d424086b709f2) (w 0x72a0e7c4b306da 0x40c03c81f10a3e 0x1254065878280f3 0x147c1a986e88397)))) (q (q (q (w 0x1e4102c0af03db 0x147c2f480a480f3 0x1e41a9851f0142 0x270203cc1b700be) (w 0x8a44e040a59062 0x100403c41b78422 0xd744c3407980be 0xc8e1278932847f)) (q (w 0x21a21abc00f0785 0xf0e21c87b9092e 0xd4c28f82ff131e 0x144c1c3874287db) (w 0x24a21f8c4d10956 0x2940a4803f0312 0x16fc002852f0a72 0x144d3891a800b))) (q (q (w 0x18fa002c0b50b7e 0xf441b6800511d6 0x1c404886430476 0x1605a808b00ea) (w 0x212c281823f0395 0x12ac28882d11216 0x18f4002864b09a2 0x10042f5811107da)) (q (w 0x1602f80790c3e 0x8c410380a103a5 0xfec4cd81f102c2 0x40c25985c70a3e) (w 0x1410283530b9a 0x10040e7407980be 0x6940da40a18206 0x178c47b85cc82c3)))))) (q (q (q (q (q (w 0x1e42ea85cd0142 0x149a002c00500be 0x1dc35f844512c2 0x17e1fd80770296) (w 0x221c313835307e1 0x18d403cc5e900ee 0x17e107805e8143 0x39c01884010271)) (q (w 0x1bac06681c11242 0x17c05080770346 0x1425b81bb03b2 0xc2c32e854e80bf) (w 0x77c06089390a8e 0x5c4006811d02ae 0x23140e089210e16 0x6ec11d81a30dd6))) (q (q (w 0x1bac08a80a180ee 0x1c8a08ac0770346 0xd4c31a83011132 0x2bc44380790c4e) (w 0xec2d980770116 0x17c49081150c0a 0x1202fc00507a2 0xfc4358407991c6)) (q (w 0xd4c0b381158bfe 0x1a341b089c8823b 0x1dc44386890bea 0x6e40a882368297) (w 0x4740a5416783f2 0x52e1b08862823b 0x1402f80790239 0x476443862680f3)))) (q (q (q (w 0x18c425283ff138e 0x17c002807700f2 0xd4c470811480f3 0x221c344411580ee) (w 0x75c2268077022a 0x17c03c80050376 0x75c4a1811c822b 0x17c31880770376)) (q (w 0x17e0028079022a 0x5cc47a82a50a81 0x13ec136837106e6 0x131426986a50dca) (w 0x83c2ed81bb0476 0x147c277407981ce 0x178c29a85ab00f2 0x7e40f981f10e06))) (q (q (w 0x243c2f1407986c2 0x13b208ac4c509a2 0x83c1b686b707f6 0x70428885e28383) (w 0xd842ea811509de 0x2342eb411583e2 0x1e408a85c91232 0x1437580cd0e16)) (q (w 0x25ea002c05f0b96 0xd844c4405f808e 0x23624b887a80f3 0x4561a980bb0dd1) (w 0x95415180090485 0x41e08389988397 0x41a102c103039d 0x2d41184107818e))))) (q (q (q (q (w 0x95605d8952847f 0x1d5201ac0750069 0x9b61b084d3061e 0x8dc118820b1029) (w 0x52e268814a85a3 0x1f0a180c395124d 0xe341ca83ed86ba 0x242c281884b0f06)) (q (w 0x12ac26885e90a22 0xfb61a583ec87e3 0x105e1b883090641 0x73a220c0bb11b5) (w 0x3a43944107820e 0x13c03040e98426 0xad416a800880c3 0x10cc4c58680856b))) (q (q (w 0xc3c18b42d58852 0xfe43cc446b8696 0x1206242831e88eb 0x1282276c5a304bd) (w 0x32406582a3061e 0x10ec0ae84788a67 0x115418042d385a6 0x134411187828a73)) (q (w 0x17be20784ba8447 0x21ac38b84d30395 0x32c42f85f88c47 0x3b43b188788bf3) (w 0x19761a986fc8c73 0x1caa352c849118d 0x1154257878d05a6 0x18741bc826c85a7)))) (q (q (q (w 0x1a5c1bc88bc8d7f 0x1afe1a986bf0cba 0x240a368c3790a05 0x198236dc8050cba) (w 0x197430e46df86a6 0x1b6c36f87038d2e 0x1c0a35fc4390d7e 0x1afe35f83530d8e)) (q (w 0xd4c37480af0115 0x13bc0f881b48d8f 0x189c0d186df89a2 0x24fa352c6a50c7a) (w 0x5321aec34b06ba 0x13543ad889b0c6e 0x13562038433092a 0x18de1a9809b0dcd))) (q (q (w 0x952381c9a90f7d 0x188a12ac353070a 0xe0c48e470589aa 0x1c5e02a82e08e2b) (w 0xfba391c9190c39 0x8d2396c7fb0912 0xcec37e4743830e 0xd8436f474d8742)) (q (w 0x269236fc1a30e46 0x212411087d9113a 0x1bf2391c61d0c0e 0x1b7e36f872306c2) (w 0x1ec43e1844512cd 0xfc4111862b113a 0x181431a85e91092 0x7bc3ec422386c2)))))))) (q (q (q (q (q (q (q (w 0x13bc2f4861f05a6 0x18d41b0884909a2 0x9720f7c6df0446 0xf540b982c70b3e) (w 0x13fc3ae81bd0e42 0x23ec107807b0d6e 0x2604279407b86da 0x6c4e081f10362)) (q (w 0x133439083210916 0xedc16585610612 0xe8c3fa889109ba 0x88e1b682a90742) (w 0x184a083c3f9020d 0x26640b481070446 0x88e03d86070bca 0xd8411180b50b91))) (q (q (w 0xb1e11687088447 0x544a381b70eb9 0x1d34163872f023e 0x1fd4448822301aa) (w 0xe423741b786da 0x11ba111c1e501ee 0x79407b80d106ae 0x18ac1db848b00d6)) (q (w 0x84400d861f020e 0x133437f87210642 0xcec48985610612 0x13741d183a10552) (w 0xdb43fb87f51122 0x41e03d81b70c0a 0x41c163c0b50b95 0x18fa083c1ef036e)))) (q (q (q (w 0x13bc0f8899f0e16 0x134408385f706c2 0x7be05a85d6836f 0x6de08381b70c51) (w 0x204c11b818f0b79 0x724277817703e2 0x81c03681db0c8a 0x266418486ff0642)) (q (w 0x18fc19d89130ac2 0x1ec1d083a30552 0x17dc34784b709ba 0xdb40f786110caa) (w 0x41e08381b70d2e 0x1a0430786fd0c4d 0x8443a14107820e 0x41e1b0810682ef))) (q (q (w 0x11e20dbc2530ded 0xe8c11b82e3030a 0xfc6442863485a7 0x13e422282c705a5) (w 0x7c443584c50866 0x6dc1f8836d0de2 0x532163c10706c2 0x6dc0834195832a)) (q (w 0x41e1b082c70c4e 0x1f820dbc7bb09dd 0xe8c15481491226 0x8dc0c5818f0462) (w 0x260c143418b86da 0x2d4418857d0a5e 0xc8403886ff0422 0x182430282c78612))))) (q (q (q (q (w 0x6c05a83a30c2a 0x172418483210e42 0x185430489c085a7 0x1bfc10882d30c0a) (w 0xc2419087210036 0xaa41d189130ac2 0x18743f18615016a 0x14443b784dd0c12)) (q (w 0x184418c8399020e 0x1e742c042d38b92 0x1fcc2b143f18172 0x167e01c805c8afb) (w 0x1b322fbc0390121 0x2dc3e846df84b2 0x13742b183a1073e 0x4642a680f88def))) (q (q (w 0x112c068846f0b4a 0x3da237c6e50e92 0x122c08c806b01ae 0x1c2423783b707aa) (w 0xc7c00d822b0452 0x1ae10886e50642 0x20c411384eb11f1 0xe8c1d082110316)) (q (w 0x3de3fa86aa81af 0x34423f83b70e91 0xac43f982ad077e 0xe9429682e881a3) (w 0xa442b1858300ba 0x22fc37b41198aaa 0xe64083851101ee 0x13f43fb806a8457)))) (q (q (q (w 0x2d419b85e309f2 0xc2445f83a3073e 0x24b406b85ca877f 0x3dc45f85e30dfe) (w 0xc2418f83210036 0xb4c1cc81070a22 0x3c2cb446f8456 0x1a8439c893b0122)) (q (w 0x137438481f9000a 0xcd4411400f8c6a 0x35c111848b076e 0x1fdc37f892d02ee) (w 0x11bc03b8071001e 0x3dc45f83a1066e 0xc2418f83210036 0x41c288822b077e))) (q (q (w 0x24b206bc2d30732 0x1fdc26686ff00d6 0xc2406b80b50bc6 0x41c28882d30456) (w 0x3a035c8bf0732 0x178c192807500e2 0xb4c1d18913057e 0x22fc1cc81070a22)) (q (w 0x111c36f400f80d6 0x2d42f180050bb2 0x41c288806b001e 0xa9c2f8400f8732) (w 0x3441cf85cb0556 0xa1415480b50bc6 0x41c28882d3001e 0x17dc08c400f8732)))))) (q (q (q (q (q (w 0x34606a863480d7 0xe9415582a70789 0x2d403580d10afa 0xd9c2f1866d0d56) (w 0x1444007836d06d6 0xb4c1cc810709ba 0x1ae1b689da801f 0x1d405a82c70315)) (q (w 0x18a41b683090642 0x13741d083a30ac6 0x175c05a806b06da 0xe6408385110d2e) (w 0x3c169868f0caa 0x3440f782a881a3 0x41c288869706da 0x11da007c00f0732))) (q (q (w 0x69c03e40d1888a 0xbe4177890280fb 0x13c404e805081af 0x1461e384950126) (w 0x74a049c6a90365 0x123c24e83b9007a 0x10141e3847704fa 0x1114036825704a6)) (q (w 0x24b4190831f040e 0x158430383090dfe 0x10cc30e806b044a 0x137430a85c90a22) (w 0x22fc0078399020e 0xe408d403d85c6 0x1dc02e80cd0596 0x94c348848500ea)))) (q (q (q (w 0x15142f1831f064a 0x162c2c789db057e 0xe8c26e83430ac6 0x27607b88bf0552) (w 0x7c404881b90b95 0x33424a803109e2 0x101434883c704fa 0xc2418f825704a6)) (q (w 0xcec2888433013a 0xf41d182e30742 0xaa40078399020e 0x1a6a01ec3a30742) (w 0x125435a81f10372 0x101434883c7019a 0x1374219836104a6 0x3c01e836d077a))) (q (q (w 0xc0c02885cc807b 0x178c03d8253080a 0x171c05785110866 0x2d41b080b70b5a) (w 0xf40078399020e 0xf60048246801f 0x146355890b0d31 0x15e4418885b050d)) (q (w 0x14f429f85310a9e 0x1fe42f5807880f7 0x27626885110fb2 0xce404b86530299) (w 0x229c499834b061e 0x104c3ec87f90bd6 0x46626885111092 0xd8438581f10da5))))) (q (q (q (q (w 0x62e28889748237 0x172a0d9c077110d 0x176208dc1b30236 0x13fc18f83d50382) (w 0xdb410789510d6e 0x6cc08d800f0bc6 0x171c4cf86d28237 0x1034129827c8383)) (q (w 0x46c0e085cc83df 0x8ae1d0833b0447 0x6c03d807d0915 0xc8418f821107a6) (w 0xc2419b86ff125a 0xe841d185cf0ac2 0x178c3fb89db0552 0x137400285d90456))) (q (q (w 0x6e2e585db0236 0x46c2e683650d59 0x6e00d836d0bc6 0x6d203dc3610445) (w 0x11c420407d8452 0x1ada111c2570826 0xc7a03ec48900fa 0x1ec2f1807d0446)) (q (w 0x2dc2d6800f0b96 0x7042f1401b8036 0x17341b0801b06da 0x261c08c401b8236) (w 0x46c00785111092 0xe3401e84a080f7 0x115c299814d03d2 0x81c3c28505131a)))) (q (q (q (w 0x194c0f88271047e 0x144442486d3110a 0x12bc268801b000a 0xc241658560807b) (w 0xf403d407d890a 0x1df201ec3a10676 0x265423b407b81ea 0x111411b81851382)) (q (w 0x1bfc49682c70422 0x192c03584130ac2 0x1d417182a9117e 0x3dc1d183a10116) (w 0x36c1ab411989ba 0x1fb40d441c18122 0x7040f5856f0b36 0x16c04841a9876e))) (q (q (w 0x8dc0c288130b7a 0xe8c45f8697058e 0x123c44b41e981ee 0xf3c1e3812f024a) (w 0x7a4219825303de 0x46403682e30826 0x158412b80750352 0x3c08d808b00e2)) (q (w 0xe8c15480f7117e 0x137412c801b0742 0x22fc26e807d063e 0x3dc1d083a30552) (w 0x1ff4495828680fb 0x122c2a881e50b0a 0x1b2c22e89aa8233 0x4962f484dd0c52))))))) (q (q (q (q (q (q (w 0x49418483b70231 0x1bfc4968211088a 0xb8c2098561066e 0x187c1d0833b0746) (w 0x22c03887f700d6 0x18d445f82a909ba 0x3c01e80f700fa 0x112a03ec01b0236)) (q (w 0x158437f892d0422 0x1a8403583350b46 0xaa403e8699007a 0x137445f83a30742) (w 0x1f9201ec0050036 0xc7402e800d0b5e 0x1f62a6808b0122 0xf41b2811b0139))) (q (q (w 0x46603e8290813b 0x87422c80570305 0x1a5c4d580fb0326 0x9b43df84130fe2) (w 0xe9419d82ad0562 0x192c3018365001e 0xa9401e836d0236 0x1a5c12982dc80af)) (q (w 0x104c0ce80470172 0xaac15385c50fe2 0x46402b82e305ce 0xc6404e86ab0cda) (w 0x1408d800f0222 0xf41b3836b06da 0x1ab431a400f8036 0xd9408d800f0c3e)))) (q (q (q (w 0x1a82007c03d06da 0xdb400786410d5a 0x46c002803d06ca 0x74a007c01b016a) (w 0x127424789b10246 0x125406184f08037 0x1a0448c8626807b 0x175a02bc60f0c7a)) (q (w 0x27628f85c90cba 0x181c31f865d0c3d 0x1dc36340c38a3e 0x2742e541198a3e) (w 0x15c0618119013b 0x29c2124057801e 0x1a0c083860f0c7a 0x23443440a7801e))) (q (q (w 0x29c1a980570866 0x84422484fa80af 0x1ad42ca84c50a52 0x7c40f981f91276) (w 0x13741db82d50e12 0xf2046c00f0d0a 0x1a441e380cd06c2 0x1a042198253080a)) (q (w 0x10943078627011a 0x3c341800f020e 0x16cc32e85bc807b 0x1014239408d8a3e) (w 0x1afa053c43304a6 0x1b6a061c6050a3e 0x21c44d488690872 0x274363806d0c8a))))) (q (q (q (q (w 0x12dc30280c303b6 0x147c45e836505fe 0x197433c40c386a6 0x41e28f84dd0ad6) (w 0x8dc0c780bd0119 0x41c32284ef03e2 0x76c04e86c700da 0x6ec00784b70186)) (q (w 0x22f41b286e9015e 0xf0a046c3530a3e 0x26a447a409d86a6 0xbfc053808c8187) (w 0xc6402b803d0a3e 0x15e243836e807b 0x9e2046c30f0ead 0x74a053c2830046))) (q (q (w 0x3c2ea41078102 0xbfc43880c28233 0x46428f8353013a 0x1a341b086a48187) (w 0x149a08dc00f084a 0x48e03b820f09ca 0x13e412d848307dd 0x844105877d0d9a)) (q (w 0xc94396831e824b 0x26fc297412f87aa 0x19ac2dd80b10382 0x253c32885b70202) (w 0x95c31e8651014a 0x49409783db04b6 0x1a14091820b0422 0x14da0c1c3b70222)))) (q (q (q (w 0x1df4366825b0b7e 0x6a6108820b09ee 0x6a40c180450b6d 0x189c08886850246) (w 0x1c444f4183801e 0x1c1c22483e30ff6 0x246c27f87f70eba 0xa9414841a98eba)) (q (w 0x154058800900fa 0x95c335802f0b76 0x1c5a017c6850ca2 0xa9449f826505da) (w 0x23cc22285470abe 0xdc4136802f0d9a 0x4040d4836506e6 0x253c2db8011008a))) (q (q (w 0xedc34286510222 0x60c00781230c7a 0x3c340811b0c4e 0x1ba431b8702805f) (w 0x9541a9809d05fe 0xf4061802f0a3e 0xc2c1f1897c80fb 0x29208dc3210d86)) (q (w 0x96c08d80710a5e 0x1fd4092812f07b6 0x84410583b70246 0xbfc46088be814b) (w 0x22fc0e080a48237 0x22f43748365015e 0x1fd40d440a5876e 0x122c18d808a824b)))))) (q (q (q (q (q (w 0x13bc32d84c50362 0x8c43f381f103e6 0x2492097c3b7046a 0x254c1d882fb04da) (w 0x4bc05780b1111e 0x4941b2837306e2 0x46c052851f06a6 0x22f2052c3530a3e)) (q (w 0x46e1a9809d0d82 0xbc08880a50a3e 0x1f6061807d007a 0x27417f887112f1) (w 0xbc03e851f06a6 0xc92017c0c3007a 0x248a03ec07504b6 0x1c143e040a58616))) (q (q (w 0x30e28f896906a6 0x126c21f844111e9 0x94c206887b08d6 0xbc01e811906a6) (w 0xf3c4a7801a8233 0x1a3200dc40d078e 0x3c1b08123110a 0x874219801a8247)) (q (w 0x18f4129840d1356 0x3c2fa83610246 0x46401e802f0186 0x84403a89c08037) (w 0x1a0c28f8114805f 0x1400d800f007b 0x6e0848106801f 0x1a9c061c7310c59)))) (q (q (q (w 0x88420f841900a2 0x3543ed40518d56 0x14432141078d1e 0x99c20083ea80a3) (w 0x95c073886e822b 0x107420d83d707b2 0x19dc3218085096a 0x1024083411980a2)) (q (w 0x185431685150886 0x1064061412383aa 0x4440ed40c3883e 0x15d42a680f5024b) (w 0xf5c1ec801d0356 0x107420d813f051a 0x190c33b86ab0246 0x3da028c11900a2))) (q (q (w 0x19dc02884f50256 0x148434540518c86 0xdec1a283ac81eb 0xe1416b83ac81ef) (w 0x215c16084808233 0x4ae1a388bc8247 0x4be06480cb0941 0x9c20c1c00f0be5)) (q (w 0x67c27d41a987c2 0x7061be88608363 0x2320f2c3770255 0x21c121408d869a) (w 0xaa419e8290810f 0x131c400836d0fc6 0x15642a78565042a 0x5c1ed41e9816a))))) (q (q (q (q (w 0x563fd808f002a 0x1dc200bc1890fa1 0x32c1f541ef8162 0x12c41338215818e) (w 0x3c312421d8be6 0x8a629088a88447 0x4ba115c20f09f5 0x14542f7412f861a)) (q (w 0x4be268812e84ab 0x14ca136c355062d 0xfe410e427189ae 0x4be256812e843b) (w 0xa161c4838f0545 0x32c06284330799 0x3142028718850f 0xd443c3428d8196))) (q (q (w 0xab609785a0854f 0x9c614d829704e1 0xa6e1ec885307ad 0x17a2163c2250b4d) (w 0x105425d42d383f6 0x145c1aa846c85ab 0x456258811485af 0xb761a883450545)) (q (w 0x6e2173c4150da9 0x94476430b83f6 0xfec24a84d709b2 0x9628c8503089e) (w 0xc6e1db836f109d 0x1dc2021c04300c1 0x94c0714335816e 0x1acc0fd8838866f)))) (q (q (q (w 0xd0e19d80cd06c2 0x38a19bc337062d 0x94c0b243478812 0xcde0718337068e) (w 0x1cca1a1c6b10686 0x1bbc325434783f6 0x18d41a180cd0dd6 0x207c2c943438d62)) (q (w 0xc34375864b0697 0x5fa1abc0cd0c6a 0xd8418b417f9326 0x334185863486ef) (w 0x56c0aa823686fb 0x1d4019819082b7 0x155c2a7852f0aba 0xce11b823102da))) (q (q (w 0x19fc007837d0d65 0xec60fd870886fb 0xd0e1a1835706f9 0xe941d082c105d1) (w 0xd5e1c581ca85d3 0x1fba1bec40f126d 0x10242f643bd8a32 0xf0e1a887c2877f)) (q (w 0x128c0dd82d503ad 0x18cc25f86330a1e 0x143c2048442878b 0xb9c0eb43cd8c66) (w 0xb9e319850f0ee6 0x71c25081a90659 0x134425182e7038a 0x18cc28787730886)))))))))) (q (w 0x1f0a0d4c3cd061a 0x21e44c6838911a2 0x18cc28784a30352 0x12dc23086c88353) (w 0xfb436a876109ea 0x18cc28784a3131a 0x38b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,16980435031),(4,119860593524871),(5,9664774160),(7,16979533911),(10,3800484196624749502471),(11,262470492148165809932798926895),(13,9076838520244908998791),(18,9408879932815751585954),(21,8523726907),(23,21103644618593711066890286699850702871),(25,144294180267719673645361034118545182703620),(26,391835709717291015),(30,139103656788064),(32,95119098388615),(33,936836693155217543),(40,7181353014),(43,56629077106735),(44,2535563670948496279326199804018734),(46,15089828501747556081668),(47,7674777876554405118097),(48,7674566190327542120583),(50,8191286718314249896081),(53,572010484829118496),(60,1153060609606402210),(61,727941992360327176379422801926),(62,463922444504342535),(67,968382234062241943),(68,69823015346208),(70,2089179),(73,122105418761066291059302436),(78,16980385997),(79,136904701305001),(80,3763527634444456624153),(81,860289795288826018),(82,51682885181459),(83,127557309071495),(84,1148539963320828054),(95,262463237818372264577114095620),(96,10847144907794660253702),(97,1024107),(103,1139548711078707320),(104,1062977069368344687),(107,981899629007347752),(110,10773348928149529100292),(112,11544101029),(113,15302197413),(114,15302230181),(116,571987392802971689),(119,463893304023654407),(120,56628540227631),(121,144296838723706290810476723457673614475268),(122,1157563659410440288),(123,123709756670112),(124,10847144912193109417993),(127,855785096552431751),(131,125351506649129),(133,819750800968704134),(134,1035923583082487942),(135,1035927981531652230),(137,279256165937225769),(138,1040455773166313638),(139,1040432681274671254),(140,8302025738899525206166),(141,140754468741172),(142,123148792176662),(144,69827377856572),(145,463918595811434566),(146,16644513833),(147,833265998501306502),(148,75566940541927557052145700),(149,1153060607929073883),(151,140204712845475),(153,1652879341253935148),(160,38085074311363111413989420),(163,262474118076930293647676858374),(164,1819524075560099884),(165,1153061709319823522),(166,102266259734690),(173,7315234848),(175,1153052362061512877),(176,4027015221),(178,1044961021792911528),(179,3557138464),(187,69822142816288),(191,609136625549358428175966994583),(193,139102583545977),(197,1148557008100360354),(198,2150158271677774314969489413120046),(202,837766849014022289),(207,67627347927078),(212,1148554808606556212),(213,1468220762757849094),(215,21104030009139818081447655068085469228),(216,572017632728301606),(217,53332152868889),(219,1153060607593316540),(223,423386197889835033),(224,1153045214095073440),(226,1148554806928834612),(228,855785096552431766),(229,125908712800453),(231,70126220757660545743331415),(232,69827377741886),(240,33539064520742),(242,1153060607929049303),(244,170158797699022534937651541083285717614617),(245,1842008532686258180),(246,16980385952),(247,32988100501521),(256,37480611392548597437677612),(257,139100905914530),(258,70126220757662195010773079),(266,1108013067185733795),(267,105015642783906),(268,1148522920622260386),(270,15503482966),(271,9076874545743393079471),(273,139102583201844),(274,572010484828921881),(276,16711999713),(277,69827176546359),(279,69827176136751),(281,572024229798355023),(284,1097795),(285,1491011),(286,262474421489161483201370275844),(287,53330475188249),(288,8389058613),(289,13221773446),(290,1035945575865442438),(291,14161297542),(292,1859718),(294,178125984538628),(298,17114800374),(302,1468229558850871302),(303,1648386740299874350),(310,15101214916),(312,140204243116195),(315,311992928758668593755471593516),(322,1148540514956050595),(323,139103590449315),(324,8560172009060684791833),(326,1876131),(328,15053020595190753755202),(330,13758644358),(332,13892862086),(333,12027772588649064611918),(334,9150440845105727586454),(335,14698168454),(336,15101255888),(337,119860593524899),(339,140752589529248),(340,53332622811168),(342,1148557004140232790),(345,563003284902903825),(346,1076480171736342663),(348,140754468610253),(349,9445804950007913750725),(355,6715218395005843071001),(356,38387453479846891496267846),(357,463924644199129120),(358,14430036130),(359,1044962121573073092),(360,14905541226988136898592),(361,10939768893),(362,140754200477865),(363,17114800353),(365,8818588628804915822788),(366,123709890871459),(372,12396648917279309037584),(378,123709689569415),(382,923334691372802184),(384,1148557009912447183),(389,8389042212),(392,16980336855),(397,56631627210784),(401,981897981686366262),(404,122060220711062),(407,140204444549304),(408,9408852905719624155286),(410,53330340814865),(411,136903962984613),(417,17047003262),(419,68723168157732),(421,1144032516946452606),(423,139104060399804),(427,1031446924644434117),(428,123709957996749),(430,1139533865859792992),(433,1139547059999326328),(439,56631426015279),(443,16980263108),(446,16980582615),(472,68726255165481),(477,1135037413527748780),(478,9408884439714115485872),(479,136904567292102),(481,1013431426824650804),(482,1148554802499084340),(495,135255434215631),(497,55528894382125),(500,1071984270166769830),(502,139103053660212),(504,936845490791784488),(517,136904567087273),(523,69825095983126),(528,572025878461669447),(529,572025877991931983),(530,141304223744096),(531,68727664844845),(535,32947139744644019507281964),(536,1639378441399271468),(542,68726724984891),(544,15101296847),(545,140754200363223),(550,16711999672),(559,1144045712428351662),(570,15503483006),(574,1153051262550024368),(585,1071984270166614182),(604,6509764616),(613,4095641094161963606038),(615,69825297096763),(618,77380587638366978658607266),(625,563017029805285453),(628,68725651120160),(630,1819523526139953198),(641,1153061709118496990),(644,1153061708313116862),(645,136904768676024),(658,6789226075723526029364),(659,391851654649405465),(660,1751958533056086060),(661,1787965337157812228),(663,1823994134176776196),(664,3318039),(666,69822679785510),(667,262460819745340580137078677510),(668,140204713124047),(669,3318025),(672,262470492037476332793191841836),(673,3252517),(676,3252519),(678,3350823),(679,1769972931565568044),(681,1783483730447679532),(683,1819512527466643500),(684,1842030525603495980),(687,14499618272979467206722),(689,37480611536681379444654146),(691,1153061708313141311),(692,6789203542330615185460),(694,3252549),(696,3252551),(697,3318087),(699,14942340130748496445506),(701,119687567288493311217205314),(703,1097835),(704,11275386920),(707,15301918820),(708,16912531580),(710,8560253110688288637014),(713,17046749310),(716,269902968788186869195566759980),(718,274854729019115366590001463342),(719,123615875086324775648419849),(720,14362394710),(723,12214911030),(724,15436136550),(725,1097752),(731,15033483360),(735,6778429485),(744,1097780),(750,127558449938628),(755,1153045214430617760),(759,17181909238),(763,22542136057861),(764,140204443983974),(765,139104932520105),(766,262463237818372264577114382342),(773,15369773192),(779,70126220825214540153864254),(785,9445872502353862181033),(791,74357498236005667501957255),(796,631425893781112969947026628630),(807,1148541615004549172),(809,1153061709319733421),(811,123708347064456),(815,140203236311206),(816,140202833838287),(817,1148544910586355878),(819,16644096120),(823,1148544913740587177),(835,9408695262138332397718),(858,139105000063164),(860,1148554258850832504),(861,563003286044123168),(862,1153061708313116883),(864,123710025072692),(866,34088551882774),(870,60480052568134),(871,17181909176),(872,9445881521098727366875),(873,140204712886460),(875,1148519072331612310),(876,139103590695108),(878,15503909014),(880,15101214925),(881,14899929223),(883,1148557008301686972),(884,140752589652128),(885,3691421732),(886,136905774579798),(887,16711606441),(888,1153060608197492924),(889,1148549309102653602),(890,9408695262688423854230),(892,1121523315238346888),(893,135254360342663),(896,950360688727212182),(900,55529364168745),(901,4026982453),(902,15369732311),(903,17114521783),(904,69827377725500),(905,69822679744544),(906,1148557008704381135),(909,68725651243061),(910,13355991174),(911,1630375),(912,572010484829143110),(914,139104060448956),(915,17181712544),(916,34088551882790),(917,9445881522749001547998),(919,454892702644117542),(920,68727664902197),(921,32989040255012),(922,67627213692964),(923,34088551653395),(924,463926291520200745),(925,77380550686333686760734924),(926,563003283896442905),(927,1148555905367113890),(928,68723033899040),(930,4685909891719534927897),(931,3800421122591875735577),(932,4686022489958167199788),(933,10133700633),(935,563009333827764284),(936,10804731912),(937,141303955308668),(938,1126021967399051474),(940,129757876101316),(943,609126650398519927660924878935),(946,140754200355045),(947,1139538264443338920),(948,77380661402821424854696098),(949,572010485164728352),(950,7674624745369370738828),(954,1153052362061488304),(955,936844940499099784),(956,135254360244374),(957,9445881521099733999679),(958,60480052568102),(959,9076694401758298259618),(960,314473646016437503046470615084),(961,77380587633858430155210914),(964,1153060607928934560),(965,69827377872990),(967,1153045214564933792),(970,9076843046387410083975),(971,9445881518900173889726),(972,127558852305022),(973,67102135271651103980306577),(975,42540468498593689517227840538143899782),(976,77078245444448234050519202),(977,1071978770998018193),(978,127008693616775),(979,69827377872958),(980,1819512527802261548),(982,16711950520),(983,14647012062339038109700),(985,1035947774888738918),(986,463924642386993193),(987,1117010918779699320),(988,16980263117),(990,69822679752751),(991,1144034165945630846),(993,119860593524788),(994,8389361723),(995,1117007068609519736),(996,56631627382820),(997,69827176046639),(998,37480722203628425615786028),(999,127558449922184),(1000,32039854998555396720312336),(1001,15503966423),(1003,1148557009711120606),(1006,125909249401001),(1007,1116968032187777040),(1009,572010485164728345),(1012,59380540940324),(1013,224305472905220),(1016,59380540940356),(1018,8523702366),(1019,8523595835),(1022,55531914371117),(1023,1044943978355630216),(1024,572024229395554336),(1025,69827377455136),(1027,1148555359436914878),(1028,454889953395154949),(1029,67623992074276),(1030,13221798022),(1031,572024229395554366),(1032,1135026966690889852),(1035,69822209974304),(1036,1044962122311065775),(1037,121510397182038),(1038,981902380337037398),(1039,118211594346631),(1040,2576128491365168170659189658861612),(1042,1044962121573073032),(1043,127008023117960),(1044,136354073288824),(1045,69827377741879),(1046,121502545199136),(1047,140204444541150),(1048,1819512527668027438),(1049,1108013067185807526),(1050,140204444549335),(1051,1148518522240155798),(1053,70126220933327874010955926),(1054,135254360342735),(1055,1044949476047986823),(1057,127556637565063),(1058,139652406370430),(1059,9408974512256620175567),(1060,140754603188429),(1062,17114800360),(1064,70126220726137000102527111),(1068,9408902454111483855017),(1070,1121527164670107874),(1074,1035950524204638342),(1075,1153051262079860905),(1077,1153060609606852828),(1081,100616589467688),(1082,609136019573626447386241253544),(1083,14765711556),(1085,15369732306),(1086,118210789040263),(1087,140752589668512),(1088,7932955736241568268438),(1089,9224480049372071608498),(1091,6509764630),(1092,3557064723),(1093,139103322128580),(1096,69825498636355),(1097,1153061707440578750),(1098,1040449725517054102),(1101,102266461036706),(1104,1108003719927685270),(1105,136904097587350),(1106,2089209),(1108,17181909223),(1109,68723033915428),(1110,34087612129297),(1111,135254830145734),(1112,1108007568553951367),(1113,16711868551),(1114,136904097587335),(1115,136905708339425),(1116,136904768757975),(1117,1139538264443338916),(1118,140752589668572),(1122,391847256133115929),(1124,572013781216305193),(1125,9445804950007913455761),(1126,391843406298685448),(1127,572025878663061559),(1128,16980304077),(1129,127557241962632),(1130,14430101639),(1131,11275640973),(1132,1153045214564843680),(1133,123709823770784),(1134,69823015346224),(1135,123709958095056),(1136,69822679785494),(1137,572004985123282969),(1139,83021651492919),(1140,1148555359906676919),(1142,9408911461862038323398),(1143,1153052361591488681),(1144,127005875118215),(1145,88859848212345678522023942),(1146,119860593524760),(1150,16712122552),(1151,121504558719036),(1152,9076766459352336187558),(1153,981897982156013608),(1154,53329065615377),(1155,15503908959),(1156,127558718480548),(1157,140204712976574),(1158,572025879535558743),(1160,136904768413865),(1162,53330340872217),(1163,136348636741672),(1164,55529028624425),(1167,140754199961769),(1172,53330475089945),(1173,32988368936977),(1174,69826371084375),(1176,2576128491667288936085707345477676),(1177,981897982156128310),(1178,37480722140568683440119854),(1182,136905774579814),(1183,1008926177124515936),(1184,1153060608801571021),(1186,495452587550883862),(1189,32040076413534073967444034),(1190,1648378493358686257),(1194,463904850171043881),(1196,77380403053827703516528760),(1197,129757741859012),(1198,136351724003448),(1199,9076843046387410395302),(1201,47832447057945),(1202,1117016417612955768),(1204,139103590228131),(1205,123709957996704),(1207,136904298660009),(1208,140754468741342),(1209,15369609380),(1211,609136625549358421578226147490),(1215,34088014839825),(1217,17593863905285),(1218,70126220757663846895992982),(1224,15503843494),(1228,1153060607593136290),(1231,1148557005885464738),(1232,2751668241),(1233,262463237855265752722788368388),(1238,1130507972356915350),(1239,16980582631),(1240,1022421581367271574),(1243,124809201172684),(1244,1153060608063275196),(1247,47830903496723),(1248,32040260759361126771572742),(1249,314468810239245952600886386694),(1250,14905541226988136923168),(1251,1139547611433074913),(1257,14905446626656480796713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2510315,get4 s2510315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2510315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247c0e3c3c50c3d 0x172a173c6330a1e 0xcb6319863900ee 0xcb41e2c2210c3d) (w 0x116c31582e70c0a 0x7140d4862505be 0xfb4180863307da 0x8640e341a98c66)) (q (w 0x17a40e281a90ca6 0x46a0d4c6330a1e 0x17ba08dc6330a3a 0x71e25481c58a36) (w 0x18ca10cc63303ae 0x146c36742e786fa 0x86631982190603 0x6a431a82250b95))) (q (q (w 0xb9c31286ef0c3e 0x46e08d86270432 0x1f0a0d4c1f10111 0x21f210cc2f105f6) (w 0x1e5c42e42e784de 0x11143c542f18946 0xf3621a8758865b 0x18d21e7c35f062d)) (q (w 0xe92102c66f040a 0xbbc31385b3016e 0xcec17187c305d6 0xf1215bc34d056e) (w 0x129c45742ef80ee 0xf4e21b8758878b 0xf561c583910f85 0x46c31888d10445)))) (q (q (q (w 0x12b43eb43e189ba 0xc0c20988ca87db 0x102637185d087df 0x46c31882230716) (w 0xf861f087c309ba 0x46c31884090445 0x18c4111839109ba 0xf861f084dd0236)) (q (w 0xe3e22a838f07d9 0xeba1f6c5111091 0x225215bc3b3056e 0x93c1e7440984de) (w 0x9a419483d5079f 0x18a2134c083061a 0x9a42e843298d9a 0xf1445a871c84d3))) (q (q (w 0x20e0418408878b 0x1621b7c36f09f5 0x13f43c58175099e 0xd343aa4059898e) (w 0x1036107823e87ab 0x141c3c181810e55 0x1bcc3d0418189a2 0xf0e1a283c2882b)) (q (w 0x48a043c0870db9 0x5740514123857e 0x3437540a383ce 0xbe4021400d8122) (w 0x236c1bd88108087 0x79e007866882bb 0xafe259826b0c5d 0xf1a00dc4b30035))))) (q (q (q (q (w 0x235c15e41cb8396 0xd141a88902857b 0x9fc181804885f3 0xf4a024c3f904f2) (w 0xfe413f43c784a6 0xa0a1e9c71d0486 0x10de127841d85ee 0xa4e1498297072d)) (q (w 0xab221fc2d3047d 0x2362156c007001e 0x14641c3800b060a 0x8c42fa80af0162) (w 0xab430082d3087e 0xab610380070b8e 0xef428181790e7d 0x25343de813282f3))) (q (q (w 0x7440ba878a8267 0x5f60be810a877b 0xf521aec35306b9 0x25a426a43d5861e) (w 0x116605c879a8897 0x5e0c6813f002d 0x25ca02cc7f500b1 0xf3209fc435057a)) (q (w 0x135c368418d84a2 0xdec1d542bd8a32 0x67402f43ab8692 0xf360fe892a80bf) (w 0x8d215dc2bb0e75 0xccc273445b8162 0x13402143338992 0x117620188b88087)))) (q (q (q (w 0x179c1d7837b0f65 0x3c34e851d06b6 0xbac3d943af8cea 0xae41d783a90256) (w 0x19d4007869d0a3a 0x4ac05d83b48257 0x3c34e835b0a3a 0x147c4b883810cea)) (q (w 0xae616284208257 0xb0e16182c10f15 0x12740d687dd0299 0xd6e10186b485d7) (w 0x1e3a1d7c00f0c35 0x4b414043b586f6 0xeec0a1845e8843 0x4c439d886705be))) (q (q (w 0xbfc4548657077e 0x104425d84910dc2 0xefe30083c485bf 0xefa230c96f0c35) (w 0x238c31943bf8702 0x75432483bf0cfa 0xefe30d84610bc2 0xefe1df82d70d65)) (q (w 0x444230c1bb03ad 0x17ba1dfc7ad077e 0x1924254839901ea 0x59413643bf877e) (w 0x92c39c426d84a6 0x2541a4833888d7 0xc3c1a2887a812b 0x11b61aa88bc8693)))))) (q (q (q (q (q (w 0xbc2237c35511bd 0x220a178c515089e 0x20440d684db061e 0x12cc40c83df029a) (w 0x6341e383b90c02 0x8ec00689a2831b 0x16944a643c78376 0xac40780c10a9a)) (q (w 0xae10081e303c2 0x1e9c0fa880f0265 0xac0a9820f098e 0x221c03983c702a6) (w 0x83c39b87130f7a 0x242015c0b5081a 0xca2039c08b0b3e 0x26b428682eb088a))) (q (q (w 0x8842e88101106e 0x1dc18e861f095e 0x15640b4888700da 0x13a4302862d0bd2) (w 0x2d41d083650f8a 0x16cc05c805e8183 0x17e15282b30f86 0x187c40384950409)) (q (w 0x24a43d4862b040e 0xa4400b85770182 0xd9c171808d00be 0xe841d283650582) (w 0x188431684e90f8a 0x18943028413016a 0x1d7c32f405f84d2 0x30625781030cc6)))) (q (q (q (w 0x1b41758101106d 0x1df4314808b0ba2 0x83430f80c10c56 0x5a4103817102ea) (w 0x17a400b85411252 0x4ce05a86210c5a 0x216403a807b0c55 0x10a42cc8209011e)) (q (w 0x8dc21e823100b6 0x4f40fa889b04be 0x1f441e6813303ba 0x153405a85e90736) (w 0x15dc2d184f50c0a 0x18b419f8621067a 0x6b4020841480f7 0x260c41b89ad0b66))) (q (q (w 0x188402e85d10202 0x172c03682210bd2 0xdac148839d06ca 0xcfc310862d067a) (w 0x18941f086330c3e 0x172c1ce808b04d2 0x258c2e540418c0a 0x9a4312839d0082)) (q (w 0x18b403d82908083 0x18cc19f833d0c42 0xb8c134862507c2 0x3041d1862b0246) (w 0x187c30282210b96 0x48202ec2690c4a 0xef203dc42d0ffa 0x57c0bc40c186da))))) (q (q (q (q (w 0x113c15e85090432 0x22f2099c5190bd2 0x9ac41f413d8a32 0x57e1fe82ce82a7) (w 0x18920b4c2a70d81 0x87c43a417984d2 0x78605d82b683bb 0x5a20cac19b0329)) (q (w 0x14840f085210176 0x66e208884c82d3 0x78618b83371211 0x187c467819b0c69) (w 0x9a431281690c4e 0x7420cdc6ef0236 0xcf440085770292 0x1aec310862d0fc6))) (q (q (w 0x2d4263842706da 0x189408d81690c4e 0x229431a411b84d2 0x20b40f0411b8236) (w 0x18941b680b504a6 0x18a4201884d0c6a 0x189c134819b0236 0xcba08dc5cb02d2)) (q (w 0x1dc2b44169881e 0x56c090419b80da 0x7a419e805903c3 0x20040e883a10552) (w 0x131c05a88030182 0x1884316805986da 0x18d400286330376 0xa7408485d083c7)))) (q (q (q (w 0x74a0f4c2070236 0x7a41fd81030926 0x81c222832500da 0x12cc0e8878b0572) (w 0x7a61b980050c66 0x15dc15283d50f85 0x13ec0a783650292 0x11440a6878b125a)) (q (w 0x6b4249895f088a 0x18b42f48499093a 0x7a426384b30c42 0x14319810307f6) (w 0x81c00d85d08403 0x12cc1f3844509f6 0x25aa00dc10307f6 0x126c05d80950432))) (q (q (w 0xd94100801b092a 0x7a431484270e92 0x1431984c707a2 0x2541dc801a812b) (w 0x8040028633098e 0x256025876c8037 0x18a41b284270e91 0x131c05d826d075a)) (q (w 0xf4400d83f905fe 0x189c0f480050c66 0x18d40f1862706aa 0x20da00dc5cb02f2) (w 0x40c20082bf093a 0x5e62e880810036 0x1e7c0cd85190239 0x23b40848495093a))))))) (q (q (q (q (q (q (w 0x113c27a85e90cbe 0x18942e583f903b6 0x4760bc801b0236 0x9a408e826b0ba1) (w 0x11ba00dc01b0442 0x88c31981d106ca 0x476134811b0c62 0x5e64b586e10d81)) (q (w 0x18840dd80590b95 0x88c31986250c5a 0x16608d863104d2 0x189c05d82ff02f1) (w 0x2042e8417980b2 0x1df40e586288337 0x1114231845508ca 0x39c24c88e90a0e))) (q (q (w 0x76c14e85251362 0x12bc046805f0222 0x6c31583e10c66 0x189c31a82210236) (w 0x2d4310807280bf 0x18d42e5870f0c4a 0xa44020807382f2 0x1884316805f067e)) (q (w 0xd9c1b583e10c66 0x18d42e5870f0c4a 0xa42020c62702f2 0xcf402e80730246) (w 0x10415483a10746 0x2d40dd86210c5a 0x189431583e10c66 0x6c31385cb0e1e)))) (q (q (q (w 0x1df2020c1790c6a 0x18a42bb831b09da 0xa7409f812301ce 0x1884316805d0222) (w 0x1c3c31282210376 0xcf419d82a90c6a 0x18cc1d182e30742 0x46c00d862b07c2)) (q (w 0xe541c687c3049e 0x172c05a804106ca 0x1d2c0bc86350c4e 0x10631385cb016a) (w 0x18d402ec3550279 0x18d41c3804102f2 0x1c02020c04102f2 0x1744022802103b6))) (q (q (w 0x17e0cd80410236 0x93c31a86610f85 0x81c13d811d0626 0x17a40ed81cd0efe) (w 0x66c08d849f0922 0xc3c2e882f500be 0xd9402e405f8082 0x47431a82ef0642)) (q (w 0x17c08081d3040e 0x127c24885d105ea 0x18942e5830f060e 0x17e0cd8041061a) (w 0x18d2039c1010ba1 0x127c0cd8059106e 0x1cc02f86270082 0x1640ed852480e7))))) (q (q (q (q (w 0xc1c24f832100da 0x1cc020830d0c4a 0x16608d805f0c4e 0x88447481db03b9) (w 0x1641b2836d0c6a 0x127c24b84910036 0x46c020830d0c4a 0x6e039805f0c4e)) (q (w 0x10619f84e3073d 0x2d413489630c49 0x6c30f86270b96 0x16417f811c80b3) (w 0x17e00d861f041e 0xd941bf81bf0c49 0x1ce02c801b0c3e 0x16403983f90265))) (q (q (w 0x1ce02f86350b96 0x1cc08ec56700b1 0x17c31a8519089e 0x95c198407380b2) (w 0x1b403b87b50c4a 0x1af40de81c3090e 0x187c0768387023a 0x1dea091c0590036)) (q (w 0x6f42568331092e 0x1dc12b84870c4a 0x25141ee83d900da 0x172c02c8123088a) (w 0x18ac00d861f01da 0x17c31a851900e6 0x1da2039c0590c0a 0x1641bf85190bd2)))) (q (q (q (w 0x8408740ed895a 0x101c06f81350276 0x95c45740df8332 0x3b406f86290d9a) (w 0x1cc00d811b03b2 0x1641bf8457088a 0x193a06fc62b095a 0x104c16d88bd049e)) (q (w 0x115406f83c305fe 0x37e02c851900e6 0xfbc0c2845b0b65 0x47403985cb11de) (w 0x37e06f80590a32 0x1e9c076c4cb0a4d 0x189411180770c66 0x6c30f811b0c62))) (q (q (w 0x37c31a820f04d2 0x172c00d861f0c56 0x18d41c380248037 0x17a4039801b00be) (w 0x1f744bb401b80b2 0x11ba012c3b909b6 0x28c23c4059870e 0xea41d3843909e6)) (q (w 0x113c38a8503103a 0x13442f9890b057a 0xde41c1881c80bf 0x28e03780f280e7) (w 0x9e206fc08704fd 0x7c0e440f384ca 0x50c1dd410f8042 0x4760ac81b88237)))))) (q (q (q (q (q (w 0x19d2091c2a90ac5 0x3c3384133801e 0x4fe00786728277 0x4a20bcc33f035d) (w 0x72c0668025061e 0x217423184510792 0x6c28d864903f6 0x17ac1f983b9094a)) (q (w 0x243432540258eca 0x18f442e84450a2a 0x18ec3b283f30772 0x4a63b285210c92) (w 0x169c137817f0811 0xee41f98025061a 0x1d9428d8129094a 0x5dc41882d0804b))) (q (q (w 0xfcc0c641298a5e 0x334185801a82ef 0x1d9423183b90792 0xfcc1dc885d02ee) (w 0xee4205876682ef 0x96012817707e6 0x1a2a0bbc4830e61 0x444e0417f877e)) (q (w 0x66e0fe8558831b 0x18720bbc1770369 0x2c43a041af85ae 0x17bc0e285d501ea) (w 0x129418185bb031e 0x54e0a985b6831f 0x7ec0a981ef0b75 0x17bc0e285d501ea)))) (q (q (q (w 0x3d61fb84a5031e 0x3d4307809f0c79 0xfdc25288b70036 0xbb417b8932813f) (w 0x264409681d681eb 0x57c413824f1266 0x12941fb84c101ea 0x18ec3e9838b0c76)) (q (w 0xa04131832282a7 0x840be415f8506 0x11444c882e1025a 0x9e4260824f1266) (w 0xfdc07a815f094a 0x5f4011871c82fb 0x3d42f583f702be 0xa0423383e88047))) (q (q (w 0x9ac0eb8045020a 0xfdc26085eb053e 0x8c0bec4a50bde 0x42c08d84768047) (w 0x57c010812d024e 0xe5c07a84511322 0x17bc28a829302fa 0xfdc01284a50982)) (q (w 0xc6426e809f0732 0x1922010c02302a6 0x73a010c021135e 0x21c02440238212) (w 0xc6413382e7043a 0x12941fb84c103aa 0x7bc2dc40f58042 0x168413588430217))))) (q (q (q (q (w 0x19f42e9860d03f6 0x75400d88a90a36 0x8425283f70982 0x8c01040f581ea) (w 0x8e04f80f507ee 0x3d401083f7039d 0x90c024409f813e 0x1294260802303aa)) (q (w 0x27c38f80c70042 0xec430e402387ee 0xfdc00d87531222 0x145401286970042) (w 0x1b72010c0231152 0x1142c94023908a 0xf4c2388850804b 0x9ac1e940498502))) (q (q (w 0x22a41a186030092 0x13040eb802507fa 0xff401081bb094a 0x13042308020804b) (w 0x82024c4a507fa 0x226c3ba409f8366 0xe341ca821b11ea 0x1454227882f05e2)) (q (w 0x3d61ff83d10bf2 0x9fc1f482b50501 0x3d446780248237 0x20c2d540f58042) (w 0x3d607a85d3061a 0x3d607a89af0bc1 0x3d607a82290ba9 0x14d403680e71075)))) (q (q (q (w 0x7ec089412791c2 0x3d607a804882a7 0x1cc20a9c20f02a5 0x143c0c0415f8e6a) (w 0x63e17a824682fb 0x6f6135879504fd 0x16dc2d087450f31 0x46a0dfc2570e3a)) (q (w 0x6fa00fc01f0052 0xff4010826704d6 0x4b41e9402981ea 0xa410a83eb020a) (w 0x130401081bb03ae 0x20f2014c3fd094a 0xe2c4db411b894a 0x129413383270236))) (q (q (w 0xcb41f4411b8936 0x75a0e1c26b07fa 0x840dd81c3020a 0x4141f441c386ca) (w 0x70c012850103ae 0x130445480210376 0xf5413583fd094a 0x9601489b7092a)) (q (w 0x941a68243062d 0xa424d80cb136e 0x26441768420804b 0x840dd81d704c6) (w 0x941fe84a50982 0x5fc04f867c804b 0x3d4014811b004a 0xa61e78025935e)))))))) (q (q (q (q (q (q (q (w 0x27e08a812d0df1 0x8409681bf07d5 0x27c12781bd01ea 0x12941fe8025089a) (w 0x941fe824f083a 0x8424d80288043 0x222010c2290092 0xa605a802583f6)) (q (w 0x1ba2024c3810ce5 0x12341a984ef0136 0x22629084110976 0x5ec0a183bb08f9) (w 0xaec09887ce813f 0x117a065c2ff08f6 0x11430580cb013e 0x124443282d90dc2))) (q (q (w 0x22425d844305be 0x104416b80210f5a 0x148423640898a42 0x7ec38840898112) (w 0x21ec0c78282813f 0x192065c2530692 0x7840a44065872a 0x9cc06886cc81eb)) (q (w 0x6a068c25704ea 0x128c2f7411583f6 0x21dc19d871a8237 0x186c00d8115049e) (w 0x16c406b83f0825b 0x35e304852b006e 0x16c402680b900c1 0x15ec1d182e300b6)))) (q (q (q (w 0x1854304818501ae 0x1c40088297054a 0x7ec05a82370062 0x2d42c0808b0122) (w 0x186c00d860d0b92 0xe2c481405b825a 0xc3425388a31142 0x181c012801a81af)) (q (w 0x35e05a80d7010a 0x18742f283930789 0x186c02d85c901ae 0x2b404c80aa81af) (w 0x88446286068133 0x160402a8099040e 0x234481801b072a 0x5e448640558c1a))) (q (q (w 0x1cf43b5820b02ce 0x1b402a861d0036 0x184c304860d0116 0x172406b80b50042) (w 0x240a02ac05b0c36 0xcf41d0405b8722 0x2ae21c87248133 0x202a056c00f0d4d)) (q (w 0x56c11b873102a2 0x2042d040d783f2 0x4c60fa819a825b 0x256a0adc2ff0541) (w 0x174a0bdc251086a 0x63e452867f081a 0x15020cdc1fb1035 0x5d439441bd9002))))) (q (q (q (q (w 0xd4c09d417382e6 0x114469800882eb 0xc3c0b2824702f6 0x94c14683170936) (w 0xbb40794165880a 0x2cc14440f38012 0x16dc13c83030016 0xcec146871d0b56)) (q (w 0xd7c1a680f306aa 0x3ce129840502ca 0x5da0b2c2b30af5 0x258c323417b83f6) (w 0x6d40d086f4837f 0x252a0d0c1db03f6 0x18543c08155122a 0x139c09082b10c12))) (q (q (w 0x70e3c58447098e 0x1dc10780ed0455 0x72e17f846e81db 0x7441b2836d0c1e) (w 0x260a0e9c3af03a3 0x240c02185b10162 0xd5407b81190b02 0x183c17f88730176)) (q (w 0x4640bc87e28233 0x184421381490a5e 0x185427b80a501e6 0x131c07686070c12) (w 0x82c103825b075e 0xbfc4b5411983a6 0x1e2c1b281ca82f3 0x74e1d7890d0c1e)))) (q (q (q (w 0x70c0fe853707b5 0x1f418f84850612 0x82c0e984f70232 0x131c07686150422) (w 0x3b61d781d1075e 0x240a07ac0f50461 0x14644494119854e 0x7461aa84408387)) (q (w 0x6a08cc3b50231 0x18442c08115031a 0xd641b283bd01e6 0x182430a890305f6) (w 0x56c30683af03a2 0x74c1bd817883a7 0xe1c09e41d38176 0x74417c81d30c3a))) (q (q (w 0x3b419e859c83a3 0x182430a82b90fc6 0xdb402080c1121a 0xebc26381d10c1e) (w 0x3b4035859c83a7 0x24343048615016a 0x131c1b680410182 0x74c3908309075e)) (q (w 0x6a076c1d10c1e 0x1dc30382210342 0xebc25b808b00da 0x183c07680b50c3a) (w 0xcaa076c5c903a2 0x8243038393010a 0x22c42c041a1895a 0x74e076860d061a)))))) (q (q (q (q (q (w 0xaa400b82e50321 0x74c1b280990746 0x35c0d085290ab6 0x2d439e823702da) (w 0x187425681fb0b92 0x74430786090c2a 0x5e076860d061a 0xcf40aa88030379)) (q (w 0x2d41178237067e 0x131c0fd87110e62 0x6f61b480988343 0x74430781a1002d) (w 0x16a00bc6150c12 0x5c2e4405b8716 0x1b8c2c040178036 0x186c3dc805b03a3))) (q (q (w 0x3b4306830d002e 0x5c1be8618802f 0x183c1c081d080b7 0x5c30c805b00aa) (w 0x186429088bc80b7 0x45447f80ed802e 0x45600b8619035e 0x4541df835301d9)) (q (w 0x1b3a076c0170c32 0x5f208ac51b03ae 0x8942e4417d8946 0x187402d860d0c0e) (w 0x183c02a836102fa 0x179400b861901da 0x183c0e2805480b7 0x12a400b861901da)))) (q (q (q (w 0x16e00b861900b6 0x3b60e284a90229 0x46208ac0170c32 0x183c02d83850176) (w 0x5c30c811500aa 0x45402a860f0a42 0x14da00bc0170c32 0x7cc0b0401d803a)) (q (w 0x16e0a8873280ab 0x4563e5816b033d 0x1e9a08cc80d0791 0x6436241518892) (w 0x1e243df40198e52 0x51a0b5c1e50382 0x7ac3f541478032 0x4a62fb812882fb))) (q (q (w 0xb0c22383730591 0x19d44aa801a833f 0x271a0d7c20f0042 0x6be20781af0dda) (w 0x6be0d78089002d 0x6bc31d84a9138d 0x12a40eb41af881e 0x3b20e0c4bb0986)) (q (w 0x3bc09440ed8222 0x21ac225862283a3 0x13bc0f8818e83a7 0x6bc338851b091a) (w 0x5c1b085fb0c76 0x5c28d82d501da 0x401f418f81da 0x42c2e9400180fe))))) (q (q (q (q (w 0xd4c37881f1017a 0x1cc09e403f8a3e 0x4ca05ec35307da 0x92c40e87f107be) (w 0x6dc214848d09a6 0x6a439289b909de 0x19cc374809d015e 0x2f433f851f06a6)) (q (w 0xfc0f640bd8c76 0xd4c05e81d3002e 0x1f2c40b403f8a3e 0x15dc14880f50262) (w 0x131c05b82b3037a 0x3d606a815e817b 0x42e1c8838b127d 0x33e1b180cf09dd))) (q (q (w 0x4c62d680b50b75 0x2de05880b70ba9 0x43c4b2804d00c1 0x13c04a821708b2) (w 0x1a32026c3050bfe 0x3c31d404f82b6 0x25648c801a80c3 0x161a087c15b0b6d)) (q (w 0x1b6204ac017012a 0x25421984050232 0x1ce400d40958492 0x57e14682428233) (w 0x2ec07b88db0545 0xb4c17f87110676 0x199a0d4c24f0486 0xb7445281c3055a)))) (q (q (q (w 0xde415141af8486 0x90c0d7813d0cc2 0x2240e041af849e 0x3c2ff840f036f) (w 0x164c0d486010a3e 0x90c0ad85a1035e 0xda43fb85288353 0x6be21887cd0b2a)) (q (w 0x6bc15582b10749 0x15fc05a831b0596 0x1f240ac83b70472 0x161c12585a90fe2) (w 0x4bc0d485b70b26 0x87412186010b42 0x874121412f8486 0x157c1998098835f))) (q (q (w 0xb4c11b81910aba 0xc9a04cc0b50636 0x34430184ad050a 0x8dc04c8185017a) (w 0x93c05a82d30596 0x1fc40ac84290856 0x16a41db87c90232 0x8e42bf812f035e)) (q (w 0x6a42db82430496 0x171c2d0830d0b0e 0x171c12140998486 0x20040de8820817b) (w 0x1e8a097c4c706da 0xa8c068839508aa 0x180c23a808d0b52 0x5b4215800b025e))))))) (q (q (q (q (q (q (w 0xcd4118818502aa 0xeec16989150e9e 0x8e42bf800f0b12 0x2642c381450496) (w 0x6a42db80b5049e 0x16a2068c0bd0486 0x3442ff80210232 0x3462c382430496)) (q (w 0x1b403b86870bd5 0x4da08cc0c70192 0x46404780310826 0x5b4215812f0c06) (w 0x1d3c103818502aa 0x2d4169843f122a 0x8e42bf800f0b12 0x90c063880d0496))) (q (q (w 0x6a42db80bd0b0e 0x23e06880170132 0x169c11288a50c05 0x2034018813903aa) (w 0x2640d485b7018e 0x34400b8411017a 0x466121808f0bfe 0x145448f88cd0b4d)) (q (w 0x5c05e80990c06 0x90c04785ff01a2 0x1bbc16341198232 0x2f404c81a90b6e) (w 0x23c2ff80d1002e 0x2d408c408f8486 0x2f40d485b7011e 0x12d4480408f82be)))) (q (q (q (w 0x2541be85eb03b6 0x16da04ac0c70192 0xc5c445833b0fc6 0x71442684910b26) (w 0x16840c185ff081e 0x162404a85c7011e 0x22043d785a6812b 0x81c0ef80370aa6)) (q (w 0x8dc494800b0ffa 0xc409b8185033a 0x15fc045809100da 0x2d418d80b50472) (w 0x23441514099876e 0xbfc0f2827904c2 0x16a404c85b70a3e 0x314064821d0826))) (q (q (w 0x23c1438587018e 0x171c2c480950632 0x9c429c82a28133 0x16da05ec4a307da) (w 0x2f42c982250112 0x60c2ff85fb0b4e 0x171c04a80990b42 0x23c1bb40898b12)) (q (w 0x2262c48089048e 0x1ca04ac413002d 0x214096407386fe 0x2661c0810a810b) (w 0x10a05bc0b70261 0x106421740438172 0x17e289805e817b 0x452063c28d0195))))) (q (q (q (q (w 0x131c11740c982de 0x34612c819e8197 0x5a00ac3b70029 0x65c00b410b8822) (w 0x4660cc8016822b 0x5a096c407002d 0x75400b412f87f6 0x4e60ce80168263)) (q (w 0x5a0a2c193002d 0x11400b4047808e 0x3ee07d8016808b 0x5a07ec0fd002d) (w 0x40c00b4105820a 0x40608080168207 0x5a09ac135002d 0x4440864017826e))) (q (q (w 0x38608880e0821b 0x75a071c11101c5 0x11c3ff41118222 0xc40484137812a) (w 0x4dc00580b304fe 0x2542ee893f0b56 0xa7c14a871d011e 0x11241b740b38532)) (q (w 0x57e09683ca82ab 0x245411f818904ed 0x53c09b800b1156 0xd1c07980e501c6) (w 0x334047857f11ea 0xa6414f82950e3a 0x7ec27a85b7018a 0x1c741f2400b8112)))) (q (q (q (w 0x164c124844f0f32 0x20d404f8592818b 0x23c43b833b0112 0x161417440e3881e) (w 0x934048856d0076 0xd943e985a90e72 0x3d421584e10742 0x17dc07985870e12)) (q (w 0x31201dc0890b56 0x544e040c5825e 0x8fc0b680c50b52 0x2c0af8587046e) (w 0xec0d08593095a 0x8e41cc80b503f6 0x224124808f0afe 0x1c6a01dc10f0b56))) (q (q (w 0x1f43a440f583f6 0x108c49880bd1382 0x1ba428c85930196 0xac424481a50176) (w 0x6d40dc815909be 0x7ec1aa80f502f6 0x2242d5857f0472 0x2712087c03b0b42)) (q (w 0x17f209bc0b1079a 0x27020acc1fb006a 0x5be39e816d03f6 0x542d484ab0189) (w 0x5640af858702de 0x2c39e80d702da 0x2d40d087410b26 0x23c044857f0472)))))) (q (q (q (q (q (w 0x16ac08785b70492 0x2e00d803b0b42 0xce201dc2ff1049 0x532044c09709b6) (w 0x199a047c119028a 0x178204bc30d103e 0x20240be40c5801e 0x46608584c0821f)) (q (w 0x416135810507d1 0x37e097826701bd 0x39208cc1310231 0xb400b806302c6) (w 0xc0c4218139004e 0xb607d814c804f 0x542031c1f702c1 0x12a408c40fb8422))) (q (q (w 0x10b406c83c08233 0x6041c4893e81b3 0xe3c2fa83ed06ba 0x536345813b095a) (w 0x41604a844f0209 0xde4004c0090015 0x546153887f0706 0x5320afc1670145)) (q (w 0x220a6c68b0a22 0x2f40bd405380a6 0x15c0a0416180c6 0x23ca02bc063036a) (w 0x561db80150356 0x2e4025811500d1 0x8d44e982308097 0xbfc03983b280d3)))) (q (q (q (w 0x3e2039c5130f12 0x354397811f02e2 0x456110864881f3 0x245406b818702b1) (w 0x57c443411f816a 0x7cc05a81a301e2 0x56605a800d0e16 0xb34003c0070015)) (q (w 0xe4c18684ad064e 0x1b7400f829482bf 0x19a00fc00704ce 0x14e05c82fd00a6) (w 0xbcc00440678272 0x14e09c82fd00a6 0x107c20d822b00a1 0x84c0b984fe82c7))) (q (q (w 0x44c00c89a282df 0xb200cc0e9041e 0x7340e4814f035a 0x14e05c8052805b) (w 0x20a43ef80670b81 0xd3c23480ce80cf 0xa040f8882905da 0x245c16686470e16)) (q (w 0x33e0038095012e 0x2a074c10b0885 0x1eda067c0cf1166 0x199a089c8d1059a) (w 0x5ce35881718d72 0x191c0bdc81f0015 0xc340b985df0052 0x522067c0cf0d5e))))) (q (q (q (q (w 0xb60038207005a 0xc3425386fb01c5 0x1de2067c0cf01c7 0x1d4c32482cd11ce) (w 0xf14221811906ca 0x5ce003810b094e 0x191a0bec39106ad 0x3cc04b86931232)) (q (w 0x11ac18b4097819e 0x25e0718096819f 0x21ac24a80e11175 0x38e235887681c3) (w 0x38628d840301c1 0x384071815b0d01 0x1c28d89990286 0x8401e851b01d2))) (q (q (w 0x3860be8680807b 0xf604b833b0079 0xc64070845d0091 0x7ec1e288770e12) (w 0x20ac31e4049800e 0xd9445c81310d1a 0x42c1e2850b106a 0xf40bf8049000e)) (q (w 0x1a2201ec0970676 0xf604b803d02b6 0x5ea024c0070225 0x1243574097861a) (w 0x5c4358803d013e 0x27e00382028093 0x2612070c0070531 0x1c22c40e3800e)))) (q (q (q (w 0x44e003899e81d3 0x52a03cc00700f1 0x1c043414b800e 0x5c60038194810f) (w 0x62a0bdc00706b5 0x1c06f417d800e 0x23e003808e81bf 0x382003c0070165)) (q (w 0xd4400440b391aa 0x3d41be817281c3 0x130404b811082e7 0xf40b984a7081e) (w 0x54c34f403d8092 0x72c34440498c82 0x5ce1b2815386da 0x73a02cc2ff00b1))) (q (q (w 0x44c36941818206 0x3a61bd80e88307 0xd840b9817d0d61 0x5ce1b2867b0d5e) (w 0xf41b281530cf5 0xdc295816482a7 0x1f1c054817082cb 0x1c40b285c10172)) (q (w 0x244045806d00ea 0x2d41b286a30cca 0x177c0b9808d1052 0xf433d81530d62) (w 0x2a402e86888153 0x1761b281530d62 0x1994045802f0461 0x2d407986930d46))))))))) (q (q (q (q (q (q (q (w 0xbe01e867b0bbe 0x177a054c1390f8d 0xdc29741538972 0x154c0a4897e82cb) (w 0x52601b852b0a5e 0x5242e083030151 0x26fc0a9808b00ea 0xbc0f981f9016a)) (q (w 0xf433d86650d46 0x3540e8402f8bbe 0x1a743518665005e 0x2d44df80f30d26) (w 0x19ec35780050bbe 0x44c0df402f807a 0x2d401786b10da6 0x1abc1b0867b0bbe))) (q (q (w 0x2744ac402f807a 0xbc34482ff0a3e 0x1cf2017c6af06c2 0x1a8c33286b11386) (w 0x7ec05a808b00ea 0x3cc349803d0cf6 0xca04ec5df005e 0x2d4045807100c6)) (q (w 0x12e42df803703f6 0x23403386650d46 0x1a4c01e867b013a 0xce2ef802f01e6) (w 0x17040d681710f8d 0xcc09289a10dae 0x1b404e808d1052 0x2d44b1808b0c8e)))) (q (q (q (w 0xce2ef803d0cf6 0x7ec01b852f026d 0x19c02580e8813b 0x45a025c5c105fe) (w 0x14ac0868553029e 0x49401c81c9009a 0x2742e087770096 0x1b403a80910062)) (q (w 0x1a8c332808b137e 0x2ec01e867b05fe 0x1c2c32380330d12 0x8c41058211040e) (w 0x1ac401781fb0bbe 0x1f7c4ae804a8073 0x2ec026800a8097 0x191c02581250b82))) (q (q (w 0xe405886b11056 0x1a24017805d0bbe 0x20400540398066 0x17441586470072) (w 0x1a22017c02f0d62 0xbe017803300b2 0x18f2019c18f0cf9 0x48c1d0403991c6)) (q (w 0x13644481d08097 0x114005405d81aa 0x19e07b8008808b 0x15dc118874b0059) (w 0x8cc0fd833f067a 0x7ec38884c7016a 0xa431d84a90262 0xbc01086750066))))) (q (q (q (q (w 0xa601e864d0cee 0x12ec254870b0c75 0x42c01486710a42 0xf4017803303f6) (w 0x19fc37682548053 0xa6017803d0052 0x1c2401e80f30ce5 0xbc01981fb0052)) (q (w 0x4c425e4029807a 0x2ec393402d8952 0x238c01440338a42 0x1dc443868c8103) (w 0xbc08d802900ef 0x39400b40818102 0x2c0a1814501fa 0x12340798079008a))) (q (q (w 0xbc08580798bde 0x272054c0810c92 0x16d4048809d937e 0x1140058011004e) (w 0xa411d810b01e6 0x39601780b50c86 0x2a4072811b0c95 0x20601780810c7a)) (q (w 0x204017810b036d 0xb6017810b005a 0x12e2040c8e30c91 0x4401385b5013a) (w 0x18f407980450016 0x8ec08580250c86 0xb428d85210102 0xe2012c02f0052)))) (q (q (q (w 0xb42908025016a 0x192a012c02f0052 0x148428a802500ee 0x464014802f005a) (w 0xc040244025805e 0x18fa010c02f0042 0x89432180f300ba 0x84014823b016a)) (q (w 0x18f2013c0250222 0x9c01087ad1192 0x8601780250222 0x444010893d11f9) (w 0x1a5a013c025005e 0x5a4325402d81e6 0x44401080290e8e 0x860138025005e))) (q (q (w 0x9e03880750251 0xe601781c70041 0x9e05a8027110d 0x22443fa8029004a) (w 0x17ba014c02906da 0x12607986810a42 0x12a402483b10049 0xa401c817f0042)) (q (w 0xec43594029805e 0xa4012802d038a 0x95401780210952 0x8601780210952) (w 0x842e9836d0bc5 0x3cc2eb4025807a 0x42c28d80788053 0xb601085e1005e)))))) (q (q (q (q (q (w 0x178a01cc1190b99 0x9401680211056 0x2134010802f0072 0x1782012c02f0216) (w 0x94017802101da 0x7ec3848028805b 0x96012802d0042 0xbc01080330ba9)) (q (w 0x29c1224021804a 0x4cc34f402584f2 0x23840378018805b 0xf5c00e83d88033) (w 0xbe08480fe803b 0x19d2019c12b0d3d 0x52a01cc6a102be 0x57c325403d8a22))) (q (q (w 0x57c33e40498c76 0x604324405d8d66 0x8418c802d0142 0xce019868280df) (w 0x1de20d890d0d09 0x30c11d81a10c79 0x20602c86a080f3 0x27606482111251)) (q (w 0x28e0d180f10145 0x29e010814d0d19 0x2a633b815f0d55 0x1922064c00f0d15) (w 0x4740bb406180c2 0x55c37540e583fe 0x16c46e40e98e16 0xe74401405b83f2)))) (q (q (q (w 0x8cc19e88210a82 0xedc06c40ed898e 0x22c009809081e3 0x22c04880010027) (w 0x3de04b86408003 0x51c29a40fd805a 0x57c33940ff841e 0x11c02941098d2e)) (q (w 0x1f4c4688098808f 0x8401580fc80a7 0x42e3a586dc81fb 0x5ec0058495057d) (w 0x43609781430876 0x4bc086808501c5 0x42c33e863b0206 0xae05a802b01fa))) (q (q (w 0x170c2dd851f10fd 0x1bac06681350272 0xd9411a80af0162 0x7cc07f816f0f7a) (w 0x14d40ec81b501ce 0x12dc0dd81a3041e 0x56c34540858042 0x114c04f405380a6)) (q (w 0x27e28f80ab1282 0x20cc04f83ab0011 0x40c25982ff0a3e 0x14c33e863b0ce2) (w 0xac019812f010a 0xce05a810a8057 0x66c36940538072 0x242c103823f03e2))))) (q (q (q (q (w 0x14e01c80530cfe 0xec0b580310ea1 0x17421280a702be 0x19fc02f81508063) (w 0x14c05384250062 0xac01c805d025e 0x2a448384f88057 0x107c20d86990cee)) (q (w 0x11406f402b8056 0xc611d86590c9a 0xc4446880b30011 0xe2c00f80088077) (w 0x185a00fc7d30722 0x14d409380e706ca 0x1143d24053841e 0x1bc064805f8016))) (q (q (w 0x8418c802d025e 0x216082800a80df 0x1aca04fc0590191 0xb4037c06f010a) (w 0x840158319001e 0x29e07480f68057 0x29c055c12f003d 0x3342c640a78056)) (q (w 0xac0fc83e30e66 0x29c0168005025e 0x2a057c0210346 0x7e449585b911e2) (w 0xac05780050c76 0xae01080a7005a 0xb4015806f0cf9 0x62015c021014e)))) (q (q (q (w 0xe400cc6eb01a6 0x6ec11d83190d32 0x6ec11d801880df 0x641fa81068033) (w 0xac037826700a6 0x57c015806f0046 0xdda029c0f70047 0x56c019863d010e)) (q (w 0x8e0118053061a 0x1a7c18680830015 0x6401540238046 0x8c01680050cee) (w 0x23c42dc40198042 0x6431d800b1342 0x8c01680050056 0xf433f40198042))) (q (q (w 0x8c0168019000a 0x81c45640198042 0x2c478802f0b86 0x12dc471812500c2) (w 0x6433e802d0056 0x24a016c0210046 0x152c03480f9044e 0x1a5406a88890a5e)) (q (w 0xd42fb81b301e6 0x1a9c334802b016a 0x27c01180190cfa 0x6433e802d0d66) (w 0x14200cc0210046 0x7cc0514023815a 0x83c470805b0462 0xae0dd823b02c6))))))) (q (q (q (q (q (q (w 0x8ec01580a902b1 0xc6405a81bb001a 0xedc1658014805b 0x1fc01b81a701ba) (w 0x15cc2a185490002 0x155c2a9853b0a62 0x59c04580910026 0x604e80b500aa)) (q (w 0x18fa00ac02d0632 0xd84386800b103e 0x8c00a402f861a 0x560108019005a) (w 0x124186881f000d 0x6418c802d002a 0x894006802a802b 0x3c000800d816a))) (q (q (w 0x3401180190042 0x562000c0190042 0x19da006c1bb0476 0xd840c1402b815a) (w 0x34030800f0cfe 0x401080338056 0x33a000c019002a 0x2324186802f06c2)) (q (w 0x4fa00ac0010032 0x13406a802f81e6 0x844648023016a 0x8c0f3864c8047) (w 0x400c8021002a 0x124186834a8003 0xcc18c815f005a 0x600c80010042)))) (q (q (q (w 0x234404c86e3000d 0x3ac10881b0800f 0x111c0d540158892 0x155c2b9801d11e6) (w 0x1a00ec54f0a8e 0x15c42c840078002 0xf5c162829b06ea 0x13ec27f847f099a)) (q (w 0x72011c4490422 0x238c01f401d8b7e 0x31a016c0210376 0x15400e4033825a) (w 0x440198673076e 0xac1a980450016 0x76010813b005a 0x244009807102c9))) (q (q (w 0x3c00e40138116 0x3c011401d8042 0x40038021003a 0x56c32640078032) (w 0x7601081e70ca2 0x56c011c0970c79 0xae010802f1192 0xabc3848935021d)) (q (w 0x1ce407788890fd2 0x5400e802b01aa 0x1e00c8001000e 0x1ca00ac15f009d) (w 0x5d433f86e70136 0x8400a813b001e 0x1922000c001000e 0x64353800d012e))))) (q (q (q (q (w 0xaec13e40078002 0x11412b809501e6 0xc244968721088a 0x1ac1d1804b05c6) (w 0x19a425b80b50a46 0xdb41cc84f50d4e 0x8400080070cfa 0x19a43538026802b)) (q (w 0x4003867d002a 0x5e421b815c800f 0xd5405d8045012a 0x8b408740158d16) (w 0x1c2405282a5009a 0xd940ae80d50e72 0x4407981790d2a 0x541aa800b0176))) (q (q (w 0x19a400c815b0cfa 0x4003868b0d4e 0xc6c0098556800f 0x3cc02386950b86) (w 0x23405a805502ce 0x1acc353866900ba 0x4600c8001000e 0x44009c0590d15)) (q (w 0x4600080070d66 0x19400480430015 0x22c2e1806d0172 0x45405a808d120a) (w 0x6400887470d66 0x4c000800700ba 0x600080070d66 0x30c0d088910061)))) (q (q (q (w 0x21433f40078002 0x4600380390156 0x284009c0630281 0x30c48a80d702da) (w 0x440fd80b50e7a 0x1932003c001000e 0xe6403c81a1012e 0x340b680130186)) (q (w 0x1cf4061891501ae 0x1c00081fb016a 0x224403b81a08023 0x5b400940158732) (w 0x30c48a80d7001a 0x540fd80b50e7a 0x1e00080070022 0x22006c0590c95))) (q (q (w 0x460128379049e 0x105c18f807504b9 0xd0414583710612 0x3942ac85750b1e) (w 0xac406580c300aa 0x4e0fd87110242 0x11400587a50101 0x6602380b6802b)) (q (w 0x5434180850d19 0x4e00080070026 0xa3c1b8807d017d 0x8f400188f2802b) (w 0x36c2a380150a82 0x153c05e8487034e 0x15407281b50372 0x34447180fb0186)))))) (q (q (q (q (q (w 0x7ec38881210562 0x23c1b280888007 0x99400b831f0012 0xa04080831504ae) (w 0x11400584370f9e 0x334006809505fe 0x6d40dc833b0912 0x260fd824101ea)) (q (w 0x15c118808d0031 0xedc06c8241001b 0x2434680f30d02 0x1c06180130006) (w 0x19a001c00103f6 0x11404a82ff086e 0x261aa80bb11b6 0x8a009c34501c1))) (q (q (w 0x1c00486710482 0x4a001c0030002 0x254079813d108e 0xac40728160800f) (w 0x7ec38887310196 0x400184c70762 0x3cc38481088013 0x24001800103f6)) (q (w 0x3cc02c86968027 0x400180090762 0x1a0432a811e8013 0x41d880f303f6) (w 0x30c00480130006 0x55407640018002 0xedc38880f1067e 0x173c014801f0bb2)))) (q (q (q (w 0x178c26380950bb6 0x40ad85d502be 0xe00085d303f6 0x174c001803b0bc1) (w 0x17c2ea40038002 0x233c2e640098002 0x178404a80090302 0x160008003000a)) (q (w 0x400280850bc5 0x32c0c6800a800b 0x3142ed85cf03f6 0x401480210002) (w 0x1c42380108013 0x3c07980090bc6 0xc6401085d505fe 0x400280950006))) (q (q (w 0x7ec0768710800f 0x10400085db0b9e 0xedc263807b0182 0x142ec8029018a) (w 0xc1b680210002 0x176c0064009800e 0xa41db80d90732 0x3140fd80050bb2)) (q (w 0x1c00080090bc6 0x160dd80210006 0x142e682410189 0xe00080210006) (w 0x35404b86eb0b99 0x174c2eb80010006 0x312002c0f30002 0xc00280010762))))) (w 0x6c00080290042 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  intro h28 h32 h44 h52 h58 h59 h64 h74 h78 h79 h96 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u78 (R u74 Z492 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z498 74) 78) 106)
  have u66 := (R u106 (R u78 (R u74 Z503 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z504 74) 78) 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2510315 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1525 u14 14),(R u100 Z2683 100),Z4014⟩,⟨(R u79 Z555 79),(R (R u100 Z1869 100) u108 108),(R u57 Z2924 57),Z4133⟩,⟨Z970,(R u100 Z2055 100),Z3245,Z970⟩,⟨(R u85 Z1170 85),(R u79 Z2415 79),Z3670,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u79 Z1598 79),(R u101 (R u85 Z2736 85) 101),(R Z4036 u90 90)⟩,⟨(R u79 Z757 79),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4153⟩,⟨Z1016,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z3307 120),Z1016⟩,⟨Z1235,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3823,Z1235⟩⟩,⟨⟨Z173,(R u37 (R u1 Z1678 1) 37),Z2797,Z4058⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1960 37),(R (R Z3102 u108 108) u122 122),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2351 u14 14) u42 42),Z3428,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3915,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z401,(R u100 Z1796 100),(R u120 Z2886 120),Z4093⟩,⟨(R (R Z930 u66 66) u90 90),Z2009,Z3178,(R (R Z930 u66 66) u90 90)⟩,⟨(R u85 Z1107 85),(R u106 (R u78 Z2374 78) 106),Z3560,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),Z2623,(R Z3938 u76 76),(R u21 Z1452 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1554 32),(R u100 Z2687 100),Z4020⟩,⟨Z570,(R u37 Z1878 37),(R u57 Z2928 57),Z4138⟩,⟨Z982,(R u57 Z2076 57),Z3261,Z982⟩,⟨(R u32 Z1190 32),Z2420,Z3694,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1609 32),Z2753,(R Z4042 u90 90)⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),(R u121 Z3029 121),Z4159⟩,⟨Z1021,(R Z2218 u108 108),Z3319,Z1021⟩,⟨(R u57 Z1251 57),Z2470,Z3866,(R u57 Z1251 57)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u101 (R u65 Z1704 65) 101),Z2824,Z4063⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1971 37),(R u57 Z3111 57),(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1068 85),(R u78 Z2359 78),Z3501,(R u85 Z1068 85)⟩,⟨Z1388,(R Z2589 u122 122),(R Z3922 u76 76),Z1388⟩⟩,⟨⟨Z405,(R u100 Z1800 100),(R u120 Z2899 120),Z4099⟩,⟨Z941,(R (R Z2034 u36 36) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190),Z941⟩,⟨Z1129,Z2385,Z3611,Z1129⟩,⟨(R u85 Z1478 85),Z2643,(R Z3984 u90 90),(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1562 32),(R u120 Z2691 120),Z4026⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u37 (R Z1888 u5 5) 37),(R u121 Z2937 121),Z4143⟩,⟨Z989,(R u121 Z2102 121),(R u120 Z3292 120),Z989⟩,⟨(R Z1205 u56 56),(R u79 Z2426 79),Z3753,(R Z1205 u56 56)⟩⟩,⟨⟨Z141,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2777 u56 56),(R Z4047 u90 90)⟩,⟨(R u32 Z794 32),(R u37 Z1913 37),(R u121 Z3039 121),Z4166⟩,⟨Z1032,Z2222,Z3326,Z1032⟩,⟨Z1293,Z2485,Z3900,Z1293⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1750 100),(R u120 Z2838 120),Z4085⟩,⟨Z896,(R u101 Z1985 101),(R u121 Z3132 121),Z896⟩,⟨(R u21 Z1077 21),(R u106 Z2366 106),Z3519,(R u21 Z1077 21)⟩,⟨Z1392,Z2594,(R Z3927 u76 76),Z1392⟩⟩,⟨⟨Z516,Z1817,(R u120 Z2905 120),Z4124⟩,⟨Z954,(R u120 Z2045 120),(R Z3209 u122 122),Z954⟩,⟨(R u21 Z1140 21),Z2394,Z3645,(R u21 Z1140 21)⟩,⟨Z1500,(R u120 Z2674 120),Z3992,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1592,(R u37 (R u21 Z2710 21) 37),Z4031⟩,⟨(R u78 (R u74 Z698 74) 78),(R u101 Z1894 101),(R u121 Z2941 121),Z4148⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2170,(R u120 Z3298 120),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1221 120),Z2435,Z3816,(R u120 Z1221 120)⟩⟩,⟨⟨Z155,Z1659,(R u120 Z2793 120),Z4052⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1934 101),Z3085,(R u79 (R u78 Z805 78) 79)⟩,⟨Z1039,Z2325,Z3352,Z1039⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3908,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z353,Z1782,(R u120 Z2842 120),Z4089⟩,⟨Z901,(R u101 Z1995 101),(R u121 Z3144 121),Z901⟩,⟨(R u21 Z1083 21),(R u78 Z2370 78),Z3525,(R u21 Z1083 21)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z3933 u76 76),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩⟩,⟨⟨Z528,(R (R u100 Z1865 100) u108 108),(R u120 Z2909 120),Z4128⟩,⟨Z962,(R u100 Z2050 100),(R (R (R Z3232 u59 59) u64 64) u191 191),Z962⟩,⟨(R u85 Z1157 85),Z2411,Z3663,(R u85 Z1157 85)⟩,⟨(R u32 Z1511 32),(R u120 (R u100 Z2679 100) 120),Z4004,(R u32 Z1511 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u78 Z1536 78),(R u120 Z2684 120),Z4016⟩,⟨(R u79 Z556 79),(R (R u100 Z1870 100) u108 108),(R u57 Z2925 57),Z4134⟩,⟨Z971,(R u120 (R u100 Z2056 100) 120),Z3258,Z971⟩,⟨Z1180,Z2416,Z3689,Z1180⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1599 79),(R u101 (R u85 Z2742 85) 101),(R Z4037 u90 90)⟩,⟨(R u79 Z763 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121),Z4156⟩,⟨Z1017,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3313 u96 96),Z1017⟩,⟨(R u57 Z1239 57),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3824,(R u57 Z1239 57)⟩⟩,⟨⟨(R u100 Z174 100),(R u101 (R u65 Z1692 65) 101),Z2804,Z4059⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1961 37),(R (R Z3104 u108 108) u122 122),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1060 85),(R (R Z2354 u14 14) u42 42),Z3491,(R u85 Z1060 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3916,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z402,(R u100 Z1797 100),(R u120 Z2887 120),Z4094⟩,⟨(R (R Z933 u66 66) u90 90),Z2011,(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z933 u66 66) u90 90)⟩,⟨(R u85 Z1108 85),(R u78 Z2375 78),Z3602,(R u85 Z1108 85)⟩,⟨(R u21 Z1456 21),Z2640,(R Z3939 u76 76),(R u21 Z1456 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R u32 Z1557 32),Z2688,Z4021⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u37 Z1879 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4139⟩,⟨Z983,(R u57 Z2080 57),Z3262,Z983⟩,⟨(R u32 Z1193 32),(R u79 Z2421 79),Z3742,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1614 32),Z2770,(R Z4043 u90 90)⟩,⟨(R u79 Z775 79),(R u37 Z1908 37),(R u121 Z3036 121),Z4160⟩,⟨Z1022,(R Z2219 u108 108),Z3321,Z1022⟩,⟨Z1256,(R Z2482 u108 108),Z3868,Z1256⟩⟩,⟨⟨(R u78 Z287 78),Z1712,(R Z2829 u56 56),Z4064⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1972 37),(R u57 Z3112 57),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1073 85),(R u106 Z2361 106),Z3505,(R u85 Z1073 85)⟩,⟨Z1389,(R Z2591 u122 122),(R (R Z3923 u76 76) u90 90),Z1389⟩⟩,⟨⟨(R u1 Z420 1),(R u100 Z1801 100),(R u120 Z2902 120),Z4100⟩,⟨Z943,(R u100 Z2042 100),(R Z3205 u122 122),Z943⟩,⟨(R u21 Z1130 21),Z2387,Z3613,(R u21 Z1130 21)⟩,⟨(R u85 Z1487 85),Z2644,Z3986,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1571,(R u120 (R u100 Z2692 100) 120),Z4027⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1889 101),(R u121 Z2938 121),Z4145⟩,⟨Z990,(R u106 Z2148 106),Z3293,Z990⟩,⟨(R u120 Z1215 120),(R u79 Z2427 79),Z3756,(R u120 Z1215 120)⟩⟩,⟨⟨Z146,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u120 Z2790 120),(R Z4048 u90 90)⟩,⟨Z795,(R u37 Z1914 37),(R u121 Z3040 121),Z4167⟩,⟨Z1033,(R u37 Z2278 37),Z3327,Z1033⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2486 u108 108),(R Z3901 u90 90),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R u106 (R u100 Z1752 100) 106),(R u120 Z2839 120),Z4086⟩,⟨Z897,(R u101 Z1986 101),(R u121 Z3137 121),Z897⟩,⟨(R u21 Z1078 21),(R u106 Z2367 106),Z3521,(R u21 Z1078 21)⟩,⟨Z1393,Z2606,(R Z3930 u76 76),Z1393⟩⟩,⟨⟨Z520,(R u100 Z1845 100),(R u120 Z2906 120),Z4125⟩,⟨Z956,(R u120 Z2047 120),(R Z3210 u122 122),Z956⟩,⟨(R u21 Z1142 21),Z2399,Z3649,(R u21 Z1142 21)⟩,⟨(R u32 Z1501 32),Z2675,Z3998,(R u32 Z1501 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u79 Z1595 79),(R u37 (R u21 Z2716 21) 37),Z4032⟩,⟨(R u78 (R u74 Z709 74) 78),(R u101 Z1895 101),(R u121 Z2942 121),Z4149⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2183,(R u120 Z3301 120),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1224 120),Z2437,Z3817,(R u120 Z1224 120)⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1666 1) 37),(R u120 Z2794 120),Z4055⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1937 101),(R (R Z3099 u108 108) u122 122),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1041,Z2329,Z3357,Z1041⟩,⟨Z1341,Z2537,Z3909,Z1341⟩⟩,⟨⟨Z372,Z1785,Z2849,Z4090⟩,⟨Z903,(R u101 Z1996 101),(R u121 Z3150 121),Z903⟩,⟨(R u21 Z1085 21),(R u78 Z2371 78),Z3545,(R u21 Z1085 21)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z3934 u76 76),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩⟩,⟨⟨Z532,(R (R u100 Z1866 100) u108 108),(R u120 Z2910 120),Z4130⟩,⟨Z967,(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z967⟩,⟨(R u85 Z1159 85),(R u79 Z2412 79),Z3665,(R u85 Z1159 85)⟩,⟨(R u32 Z1513 32),(R u120 Z2680 120),Z4007,(R u32 Z1513 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u78 Z1546 78),(R u120 (R u100 Z2685 100) 120),(R Z4017 u90 90)⟩,⟨(R u79 Z557 79),(R u37 Z1873 37),(R u57 Z2926 57),Z4135⟩,⟨Z972,(R u120 Z2057 120),Z3259,Z972⟩,⟨Z1182,(R u79 Z2417 79),Z3691,Z1182⟩⟩,⟨⟨(R u65 Z126 65),(R Z1601 u96 96),(R u101 (R u85 Z2745 85) 101),(R Z4040 u90 90)⟩,⟨(R u79 Z764 79),Z1905,(R u121 Z3027 121),Z4157⟩,⟨Z1018,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3317,Z1018⟩,⟨(R u57 Z1242 57),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3825,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z177 100),(R u101 (R u65 Z1698 65) 101),Z2806,Z4060⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1969 37),Z3105,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1061 85),(R u106 Z2356 106),Z3498,(R u85 Z1061 85)⟩,⟨Z1368,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3917,Z1368⟩⟩,⟨⟨Z403,(R u100 Z1798 100),(R u120 Z2890 120),Z4097⟩,⟨(R (R Z934 u66 66) u90 90),Z2020,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z934 u66 66) u90 90)⟩,⟨(R u85 Z1109 85),Z2382,Z3608,(R u85 Z1109 85)⟩,⟨(R u21 Z1458 21),Z2641,Z3982,(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1558 32),(R u100 Z2689 100),Z4024⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),(R u37 Z1880 37),(R u121 Z2935 121),Z4140⟩,⟨Z985,(R u121 (R u106 Z2093 106) 121),Z3263,Z985⟩,⟨(R u32 Z1196 32),(R u79 Z2424 79),Z3746,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1620 32),Z2771,(R Z4044 u90 90)⟩,⟨(R u79 Z776 79),(R u37 Z1910 37),(R u121 Z3037 121),Z4161⟩,⟨Z1023,(R Z2220 u108 108),Z3322,Z1023⟩,⟨(R u121 Z1274 121),(R Z2483 u108 108),(R Z3895 u76 76),(R u121 Z1274 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1734 u36 36) u42 42),(R Z2830 u56 56),Z4083⟩,⟨Z883,(R u37 Z1974 37),(R u57 Z3117 57),Z883⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u106 (R u78 Z2362 78) 106),Z3506,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1390,(R Z2592 u122 122),(R Z3924 u76 76),Z1390⟩⟩,⟨⟨Z512,Z1810,(R u120 Z2903 120),Z4101⟩,⟨Z945,(R u120 (R u100 Z2043 100) 120),(R Z3206 u122 122),Z945⟩,⟨(R u21 Z1131 21),Z2388,Z3635,(R u21 Z1131 21)⟩,⟨(R u85 Z1488 85),Z2645,Z3989,(R u85 Z1488 85)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z1579 u15 15),(R u100 Z2693 100),Z4028⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1890 101),(R u121 Z2939 121),Z4146⟩,⟨Z992,(R u106 (R u74 Z2152 74) 106),(R u120 Z3295 120),Z992⟩,⟨(R u120 Z1218 120),(R u79 Z2428 79),Z3810,(R u120 Z1218 120)⟩⟩,⟨⟨Z149,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2791 120),(R Z4049 u90 90)⟩,⟨(R u32 Z796 32),(R u101 Z1932 101),(R u121 Z3041 121),(R u32 Z796 32)⟩,⟨Z1037,(R u37 Z2281 37),Z3328,Z1037⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2487 u108 108),Z3902,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z344 79),(R u106 Z1755 106),(R u120 Z2840 120),Z4087⟩,⟨Z898,(R u101 Z1987 101),(R u121 Z3138 121),Z898⟩,⟨(R u21 Z1080 21),(R u106 (R u78 Z2368 78) 106),Z3522,(R u21 Z1080 21)⟩,⟨Z1429,Z2613,(R Z3931 u76 76),Z1429⟩⟩,⟨⟨Z521,(R u100 Z1847 100),(R u120 Z2907 120),Z4126⟩,⟨Z957,(R u100 Z2048 100),Z3211,Z957⟩,⟨(R u21 Z1144 21),(R Z2404 u15 15),Z3651,(R u21 Z1144 21)⟩,⟨(R u32 Z1504 32),(R u100 Z2676 100),Z4000,(R u32 Z1504 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u79 Z1596 79),(R u37 (R u21 Z2719 21) 37),Z4033⟩,⟨(R u78 (R u74 Z714 74) 78),(R u101 Z1896 101),(R u121 Z2943 121),Z4151⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2188,Z3302,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨(R u120 Z1227 120),Z2439,Z3820,(R u120 Z1227 120)⟩⟩,⟨⟨(R Z163 u36 36),(R u37 (R u1 Z1672 1) 37),(R u120 Z2795 120),Z4056⟩,⟨(R u79 Z812 79),Z1957,(R Z3100 u122 122),(R u79 Z812 79)⟩,⟨(R u21 Z1050 21),Z2332,Z3424,(R u21 Z1050 21)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2541,Z3910,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z379 u136 136),(R Z1787 u36 36),Z2850,Z4091⟩,⟨Z906,(R u101 Z1997 101),Z3158,Z906⟩,⟨(R u85 Z1104 85),(R u106 Z2372 106),Z3546,(R u85 Z1104 85)⟩,⟨Z1447,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z3935 u76 76),Z1447⟩⟩,⟨⟨(R Z533 u15 15),(R u100 Z1867 100),(R u120 Z2911 120),Z4131⟩,⟨Z968,(R u120 Z2053 120),(R (R (R Z3234 u59 59) u64 64) u191 191),Z968⟩,⟨(R u85 Z1167 85),Z2413,Z3666,(R u85 Z1167 85)⟩,⟨(R u32 Z1515 32),(R u100 Z2681 100),Z4008,(R u32 Z1515 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1553,(R u120 Z2686 120),Z4018⟩,⟨Z558,(R u37 Z1875 37),(R u57 Z2927 57),Z4136⟩,⟨Z980,Z2064,Z3260,Z980⟩,⟨(R u32 Z1187 32),(R u79 Z2418 79),Z3692,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1608 32),(R u101 (R u85 Z2746 85) 101),(R Z4041 u90 90)⟩,⟨(R u79 Z772 79),(R u37 Z1906 37),(R u121 Z3028 121),Z4158⟩,⟨Z1020,(R Z2217 u108 108),Z3318,Z1020⟩,⟨(R u57 Z1245 57),Z2465,Z3854,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u101 (R u65 Z1703 65) 101),Z2823,Z4062⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1970 37),(R u57 Z3106 57),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1064 85),Z2358,Z3500,(R u85 Z1064 85)⟩,⟨Z1373,(R Z2588 u122 122),(R Z3921 u76 76),Z1373⟩⟩,⟨⟨Z404,(R u100 Z1799 100),(R u120 Z2893 120),Z4098⟩,⟨Z936,Z2026,(R (R (R Z3181 u58 58) u64 64) u190 190),Z936⟩,⟨(R u85 Z1111 85),Z2383,Z3610,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),Z2642,(R Z3983 u90 90),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1560 32),(R u120 (R u100 Z2690 100) 120),Z4025⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1882 37),(R u121 Z2936 121),Z4142⟩,⟨Z988,(R u121 (R u106 Z2096 106) 121),Z3291,Z988⟩,⟨(R u32 Z1199 32),Z2425,Z3749,(R u32 Z1199 32)⟩⟩,⟨⟨Z139,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2776 u56 56),(R Z4045 u90 90)⟩,⟨Z777,(R u37 Z1911 37),(R u121 Z3038 121),Z4165⟩,⟨Z1029,(R Z2221 u108 108),Z3325,Z1029⟩,⟨(R (R Z1282 u73 73) u90 90),(R Z2484 u108 108),Z3899,(R (R Z1282 u73 73) u90 90)⟩⟩,⟨⟨(R u79 Z331 79),(R u106 (R u100 Z1749 100) 106),(R u120 Z2837 120),Z4084⟩,⟨Z894,(R Z1983 u167 167),(R u57 Z3118 57),Z894⟩,⟨Z1076,(R u78 Z2365 78),Z3517,Z1076⟩,⟨Z1391,(R Z2593 u122 122),(R Z3926 u76 76),Z1391⟩⟩,⟨⟨Z515,Z1811,(R u120 Z2904 120),Z4102⟩,⟨Z946,(R u100 Z2044 100),(R Z3207 u122 122),Z946⟩,⟨(R u21 Z1133 21),Z2390,Z3641,(R u21 Z1133 21)⟩,⟨Z1496,Z2646,Z3991,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u79 Z1591 79),Z2700,Z4029⟩,⟨(R u79 Z660 79),(R u101 Z1891 101),(R u121 Z2940 121),Z4147⟩,⟨Z1001,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3296,Z1001⟩,⟨Z1220,Z2429,Z3813,Z1220⟩⟩,⟨⟨Z152,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2792 120),Z4051⟩,⟨(R u32 Z797 32),(R u101 Z1933 101),Z3052,(R u32 Z797 32)⟩,⟨Z1038,(R u37 Z2284 37),Z3351,Z1038⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u57 Z2490 57),Z3905,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),Z1765,(R u120 Z2841 120),Z4088⟩,⟨Z899,(R u101 Z1988 101),(R u121 Z3143 121),Z899⟩,⟨(R u21 Z1081 21),Z2369,Z3524,(R u21 Z1081 21)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z3932 u76 76),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩⟩,⟨⟨Z522,(R u100 Z1850 100),(R u120 Z2908 120),Z4127⟩,⟨Z959,(R u120 (R u100 Z2049 100) 120),Z3231,Z959⟩,⟨(R u85 Z1156 85),Z2409,Z3661,(R u85 Z1156 85)⟩,⟨Z1507,(R u120 Z2678 120),Z4002,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1597,(R u37 (R u21 Z2720 21) 37),(R Z4034 u90 90)⟩,⟨(R u78 Z721 78),(R u101 Z1898 101),(R u121 Z2944 121),Z4152⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3304 120),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨(R Z1229 u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3821,(R Z1229 u96 96)⟩⟩,⟨⟨(R Z164 u36 36),(R u37 (R u1 Z1677 1) 37),Z2796,Z4057⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1959 37),(R (R Z3101 u108 108) u122 122),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1052 21),Z2343,Z3427,(R u21 Z1052 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3913,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,(R Z1788 u36 36),Z2858,Z4092⟩,⟨Z922,(R u101 Z1998 101),Z3166,Z922⟩,⟨(R u85 Z1106 85),(R u106 (R u78 Z2373 78) 106),Z3557,(R u85 Z1106 85)⟩,⟨(R u21 Z1449 21),(R (R Z2620 u59 59) u179 179),(R Z3937 u76 76),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z538 u15 15),(R (R u100 Z1868 100) u108 108),(R u57 Z2923 57),Z4132⟩,⟨Z969,(R u120 (R u100 Z2054 100) 120),(R (R (R Z3236 u59 59) u64 64) u191 191),Z969⟩,⟨(R u85 Z1168 85),Z2414,Z3668,(R u85 Z1168 85)⟩,⟨Z1518,Z2682,Z4012,Z1518⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
