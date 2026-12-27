import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126453501706256) (lf 57349) (lf 57349)) (lf 368675) (lf 123709085556881) (lf 202317522370640)) (node (node (lf 11342585993) (lf 116560312827956) (lf 11342585993) (lf 11342585993)) (lf 1532083) (lf 14967087323) (lf 1153061709118423230)) (node (node (lf 954862087519248530) (lf 2031723) (lf 954862087519248530) (lf 954862087519248530)) (lf 17114325179) (lf 140202833862875) (lf 3522857)) (node (lf 1368227) (lf 1044953874766020744) (lf 131407277777095) (lf 3375457))) (node (node (node (lf 1597587) (lf 10469859356) (lf 1597587) (lf 1597587)) (lf 368677) (lf 1744981) (lf 1859763)) (node (node (lf 13892722831) (lf 15301640259) (lf 13892722831) (lf 13892722831)) (lf 12819308723) (lf 53332555767885) (lf 3252619)) (node (lf 153933104447496) (lf 55531042086981) (lf 1843297) (lf 3326269)) (node (lf 125905692598437) (lf 1679437) (lf 16712016101) (lf 3506535))) (node (node (node (lf 13221798021) (lf 14362632278) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 990909030104334484) (lf 114248139091603012690067514)) (node (node (lf 5570224147) (lf 126458065109076) (lf 5570224147) (lf 5570224147)) (lf 16711622825) (lf 139103322218715) (lf 3178765)) (node (lf 6241361933) (lf 56630687883271) (lf 9445746396616225063072) (lf 3211591)) (node (lf 10846892702916925472774) (lf 8707854109071898083468) (lf 7315693645) (lf 3424627))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (lf 3288670225) (lf 136903762043093) (lf 140754468831452)) (node (node (lf 5704491029) (lf 15033262176) (lf 5704491029) (lf 5704491029)) (lf 3959857181) (lf 8265136760400524181660) (lf 3522841)) (node (lf 999887088542466190) (lf 13356277897) (lf 130307766132933) (lf 3473749)) (node (lf 1333088032240467976) (lf 13893165199) (lf 7449927727) (lf 3539325)))) (node (node (node (node (lf 286727) (lf 139647641436176) (lf 286727) (lf 286727)) (lf 1417379) (lf 5839167571) (lf 202317387923504)) (node (node (lf 95118293082253) (lf 126455917625396) (lf 95118293082253) (lf 95118293082253)) (lf 3557187605) (lf 14967070931) (lf 141304359002337)) (node (node (lf 5838659603) (lf 17046683755) (lf 5838659603) (lf 5838659603)) (lf 17114325167) (lf 15101321431) (lf 3260715)) (node (lf 29140078370853) (lf 745549) (lf 131407143297191) (lf 3490145))) (node (node (node (lf 2483101701) (lf 139648446742556) (lf 2483101701) (lf 2483101701)) (lf 11611185293) (lf 12544200348022960848916) (lf 141303956185273)) (node (node (lf 927837190414786694) (lf 1925187) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819308695) (lf 53332555702301) (lf 3326211)) (node (lf 18790645768) (lf 14295867589) (lf 1585320401457348688) (lf 3350935)) (node (lf 99517413499013) (lf 6241755205) (lf 1117020816129425576) (lf 3342701))) (node (node (node (lf 2617319431) (lf 15302156388) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 1540282755446358086) (lf 17114816731)) (node (node (lf 12013707411) (lf 138552693194836) (lf 12013707411) (lf 12013707411)) (lf 516155) (lf 139103053766813) (lf 3391763)) (node (lf 720662262378037388) (lf 15503843527) (lf 8634112179769926238370) (lf 3162443)) (node (lf 127005338443943) (lf 7449747535) (lf 68726792429645) (lf 3449251))) (node (node (node (lf 1122313) (lf 116559507521576) (lf 1122313) (lf 1122313)) (lf 97318524493969) (lf 15101272277) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 368669) (lf 9298167940976408625308) (lf 3178789)) (node (lf 999903581216882830) (lf 14564253833) (lf 1062977070778040516) (lf 3408215)) (node (lf 92919941079177) (lf 1712209) (lf 69826438291535) (lf 3441023)))) (node (node (node (node (lf 1106053) (lf 98966515908636) (lf 1106053) (lf 1106053)) (lf 1532079) (lf 5839151123) (lf 811091)) (node (node (lf 112711552966797) (lf 138550545711156) (lf 112711552966797) (lf 112711552966797)) (lf 101716973740197) (lf 16846119067) (lf 141304291885280)) (node (node (lf 14429642899) (lf 139654889193596) (lf 14429642899) (lf 14429642899)) (lf 581699) (lf 140202699612375) (lf 3309875)) (node (lf 55528088969221) (lf 1695949) (lf 1071984270166769830) (lf 3391845))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 119311307530389) (lf 140754200232120)) (node (node (lf 6493974569610265067656) (lf 2031811) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819161239) (lf 68725718556701) (lf 3482023)) (node (lf 12550643867) (lf 14295801989) (lf 141302345490641) (lf 3473729)) (node (lf 6641602578041397330052) (lf 14027432133) (lf 876643) (lf 3408241))) (node (node (node (lf 4765048839) (lf 1925155) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 122609976631447) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 4228341811) (lf 139103322218701) (lf 3211543)) (node (lf 990878240020267148) (lf 15503777927) (lf 1603340847750594628) (lf 3293515)) (node (lf 11745419399) (lf 6375989263) (lf 130307497500845) (lf 3309947))) (node (node (node (lf 2751537157) (lf 126455112319016) (lf 2751537157) (lf 2751537157)) (lf 97318323159184) (lf 1117015867454570708) (lf 1720444884026638398)) (node (node (lf 117108525670547) (lf 16644866148) (lf 117108525670547) (lf 117108525670547)) (lf 8389042205) (lf 53332690001999) (lf 3227943)) (node (lf 123705863938193) (lf 15638143185) (lf 1062977070777794724) (lf 3539287)) (node (lf 101716168319113) (lf 6510223437) (lf 140203773452463) (lf 10939924496)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 14698602707) (lf 2056419)) (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 101167217918100) (lf 68725987057755) (lf 3187075)) (node (lf 1761431) (lf 1630403) (lf 14967038159) (lf 3506485)) (node (lf 88255274378863047984037892) (lf 1794255) (lf 128108608659625) (lf 3359079))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 4228243495) (lf 121510330671253) (lf 8523849851)) (node (node (lf 7674638256168252850312) (lf 17047249022) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 104465954029718) (lf 105181121531399715726917660) (lf 3408135)) (node (lf 981886983818403986) (lf 125908377182341) (lf 8302034753247350751392) (lf 3178821)) (node (lf 1368103) (lf 15906480325) (lf 1925347) (lf 3506545))) (node (node (node (lf 11208302727) (lf 2031779) (lf 11208302727) (lf 11208302727)) (lf 401455) (lf 999917878962077846) (lf 1153060609606910172)) (node (node (lf 3556941843) (lf 138552827412566) (lf 3556941843) (lf 3556941843)) (lf 1126004372998078618) (lf 121510330736797) (lf 3408153)) (node (lf 12819112087) (lf 8486466157489704943750) (lf 1603340847750348836) (lf 3293521)) (node (lf 1384489) (lf 16040730831) (lf 1135037413930401964) (lf 3416479))) (node (node (node (lf 11342520455) (lf 138549740404776) (lf 11342520455) (lf 11342520455)) (lf 11289668610479358230546) (lf 8255152219) (lf 141304358887615)) (node (node (lf 117110136348821) (lf 15772467302) (lf 117110136348821) (lf 117110136348821)) (lf 8523341871) (lf 69825364418639) (lf 3408169)) (node (lf 319523) (lf 1044953874766020804) (lf 1612349146651181126) (lf 3293533)) (node (lf 8560118005452542083208) (lf 14027448465) (lf 1076488969238724782) (lf 116557896908816))))) (node (node (node (node (node (lf 155653) (lf 9664552976) (lf 155653) (lf 155653)) (lf 876603) (lf 15101206673) (lf 202317522370608)) (node (node (lf 756683911430455428) (lf 117659824472116) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466515) (lf 14832853203) (lf 1153061708313116862)) (node (node (lf 954862087049461892) (lf 2031851) (lf 954862087049461892) (lf 954862087049461892)) (lf 1564847) (lf 15101321435) (lf 3162411)) (node (lf 1466531) (lf 1044953874766004360) (lf 131407277777063) (lf 3408225))) (node (node (node (lf 873787397950718084) (lf 15771861020) (lf 873787397950718084) (lf 873787397950718084)) (lf 892973) (lf 1531274456545771588) (lf 1728691)) (node (node (lf 113811198713999) (lf 15302418532) (lf 113811198713999) (lf 113811198713999)) (lf 12416606375) (lf 68725987057749) (lf 3260675)) (node (lf 18790662164) (lf 55531042021381) (lf 53332690051153) (lf 3211583)) (node (lf 99517145063557) (lf 5436448837) (lf 136904835899561) (lf 3539303))) (node (node (node (lf 7231862348606289805445) (lf 15033172003) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 990910679573102740) (lf 17114833147)) (node (node (lf 82814444134824463330082835) (lf 14227955796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 136901614280873) (lf 123709890977949) (lf 3293453)) (node (lf 88521223397525) (lf 12027664488512300269574) (lf 1859683) (lf 3227975)) (node (lf 10847144907794593103878) (lf 1695823) (lf 7315693613) (lf 3506547))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 401449) (lf 15101272279) (lf 2089087)) (node (node (lf 3556941829) (lf 15772418144) (lf 3556941829) (lf 3556941829)) (lf 434221) (lf 9298167940976811344028) (lf 3162395)) (node (lf 999903581619568790) (lf 14564335815) (lf 130307766132901) (lf 3490133)) (node (lf 1333091880732508168) (lf 16040845519) (lf 8523735119) (lf 3359103)))) (node (node (node (node (lf 548871) (lf 10469269532) (lf 548871) (lf 548871)) (lf 1532077) (lf 6107603027) (lf 1007715)) (node (node (lf 112710479126669) (lf 12080472116) (lf 112710479126669) (lf 112710479126669)) (lf 29140480991253) (lf 16846151899) (lf 141304358969569)) (node (node (lf 5838659591) (lf 17047576702) (lf 5838659591) (lf 5838659591)) (lf 516145) (lf 140202833862863) (lf 3309867)) (node (lf 55528357437477) (lf 745551) (lf 1071984270166999238) (lf 3514795))) (node (node (node (lf 4630585349) (lf 11274616867) (lf 4630585349) (lf 4630585349)) (lf 15906218149) (lf 1531274456545656852) (lf 141303956054201)) (node (node (lf 10035389073414974177288) (lf 1597547) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 12416508055) (lf 68725987057693) (lf 3350935)) (node (lf 1270046982634954770) (lf 15369609413) (lf 193520556818512) (lf 3375425)) (node (lf 125906229502117) (lf 7315497029) (lf 1925227) (lf 3285391))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 1540282755446358038) (lf 17114816699)) (node (node (lf 14161191059) (lf 139652204838996) (lf 14161191059) (lf 14161191059)) (lf 483379) (lf 123709890928845) (lf 3522835)) (node (lf 8117288054694580748428) (lf 13893165191) (lf 1876069) (lf 3195211)) (node (lf 11342766215) (lf 6375989319) (lf 110016824868412175078228012) (lf 3162491))) (node (node (node (lf 1140924423) (lf 117659019165736) (lf 1140924423) (lf 1140924423)) (lf 97318390276241) (lf 136904298930389) (lf 1720444884832075870)) (node (node (lf 46732801122309) (lf 126459138850916) (lf 46732801122309) (lf 46732801122309)) (lf 1024045) (lf 1826911) (lf 3227941)) (node (lf 10805813393) (lf 15637995657) (lf 1062977070778040484) (lf 3424599)) (node (lf 128104447402149) (lf 6510223439) (lf 69826438291503) (lf 3473791)))) (node (node (node (node (lf 1204357) (lf 10469531676) (lf 1204357) (lf 1204357)) (lf 1925295) (lf 14430150867) (lf 811059)) (node (node (lf 918820095555379332) (lf 139650057355316) (lf 918820095555379332) (lf 918820095555379332)) (lf 101716973740181) (lf 9224371956933029675162) (lf 141304291852512)) (node (lf 14429642899) (lf 680003) (lf 14967070935) (lf 3375413)) (node (lf 55528894341157) (lf 1679555) (lf 1071983720075411622) (lf 3424613))) (node (node (node (lf 4630814725) (lf 548899) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 117112149942421) (lf 136904768684216)) (node (node (lf 7674566190327676371080) (lf 16912449603) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 104465954128038) (lf 105181121531399715726983244) (lf 3547567)) (node (lf 14698127515) (lf 15369543813) (lf 141302345441441) (lf 3506497)) (node (lf 8412526040113757855906) (lf 14832771277) (lf 1007723) (lf 3441009))) (node (node (node (lf 79187223900077411688054791) (lf 1335403) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 3288719401) (lf 999917878962176198) (lf 141304224768237)) (node (node (lf 7748434236364146507923) (lf 14362173526) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845889723) (lf 123709890863261) (lf 3277079)) (node (lf 990879889489035404) (lf 127008023109831) (lf 1603340847750594596) (lf 3342667)) (node (lf 15503581351) (lf 100949364644900102929432590) (lf 139104127393965) (lf 3342715))) (node (node (node (lf 2751602697) (lf 11275165736) (lf 2751602697) (lf 2751602697)) (lf 1466419) (lf 1794139) (lf 141304358985967)) (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 11658900732827557789724) (lf 69825498701911) (lf 3309863)) (node (lf 123156108116112) (lf 14564335753) (lf 1892455) (lf 3391835)) (node (lf 128105521160357) (lf 6510223377) (lf 131407143362735) (lf 92368640737296)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 14430134419) (lf 2056403)) (node (node (lf 9731956871) (lf 14362894422) (lf 9731956871) (lf 9731956871)) (lf 828761849185206420) (lf 53332555816989) (lf 3195139)) (node (lf 14429642887) (lf 1728707) (lf 17114587351) (lf 3522869)) (node (lf 88255274414894044026257412) (lf 1794243) (lf 16712016103) (lf 3408231))) (node (node (node (lf 11074117765) (lf 14227767331) (lf 11074117765) (lf 11074117765)) (lf 7449468967) (lf 990910679573217476) (lf 8389615707)) (node (node (lf 7674638256168252833928) (lf 117661971955796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465551376534) (lf 105181121517887267174711324) (lf 3178761)) (node (lf 1286173) (lf 8412670172895966150788) (lf 9445746397716005191840) (lf 3227973)) (node (lf 25841275035655) (lf 15906611405) (lf 2056427) (lf 3539313))) (node (node (node (lf 13355786375) (lf 16912449571) (lf 13355786375) (lf 13355786375)) (lf 3288703017) (lf 999917328870719638) (lf 140754468946156)) (node (node (lf 5704425491) (lf 139652339056726) (lf 5704425491) (lf 5704425491)) (lf 483381) (lf 139103053717661) (lf 3424537)) (node (lf 12819062935) (lf 14027382981) (lf 128108474425509) (lf 3375445)) (node (lf 26940786663461) (lf 14027448463) (lf 1957999) (lf 3441021))) (node (node (node (lf 92918464454789) (lf 139649252048936) (lf 92918464454789) (lf 92918464454789)) (lf 1482931) (lf 6376087635) (lf 140204578824383)) (node (node (lf 117110136283269) (lf 16644882534) (lf 117110136283269) (lf 117110136283269)) (lf 1432213954964701230) (lf 12913153249393756520526) (lf 3424553)) (node (lf 417827) (lf 972891882010476680) (lf 1612349146651181094) (lf 3342685)) (node (lf 8560118009301034123400) (lf 123709085573265) (lf 1144045712696787118) (lf 117657408552976))))) (node (node (node (node (node (lf 286725) (lf 16644177936) (lf 286725) (lf 286725)) (lf 10994736881380318609442) (lf 1008921229322190992) (lf 1657385143260282928)) (node (node (lf 9887797121271134789636) (lf 123157382692916) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1482805) (lf 16846135515) (lf 1148555359906676926)) (node (node (lf 954862087519248516) (lf 16912449643) (lf 954862087519248516) (lf 954862087519248516)) (lf 17114325167) (lf 123710025162959) (lf 3195179)) (node (lf 1859747) (lf 647245) (lf 128108608413863) (lf 3440993))) (node (node (node (lf 1089541) (lf 16644276252) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1531274456545771540) (lf 137454121795762)) (node (node (lf 11745222791) (lf 15435874371) (lf 11745222791) (lf 11745222791)) (lf 12416606359) (lf 53332555767837) (lf 3293443)) (node (lf 153933104447496) (lf 11953868503918561476612) (lf 1585320401457348688) (lf 3277119)) (node (lf 125906229469349) (lf 6241787981) (lf 15638241449) (lf 3178861))) (node (node (node (lf 1105927) (lf 15033720928) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 1761367) (lf 16980599003)) (node (node (lf 10134659219) (lf 15772319828) (lf 10134659219) (lf 10134659219)) (lf 136351858458792) (lf 139103053766869) (lf 3457297)) (node (lf 121506840682651) (lf 12027736546106338197510) (lf 6913040483) (lf 3293511)) (node (lf 11745435815) (lf 5436465223) (lf 8389501005) (lf 3539315))) (node (node (node (lf 13356032135) (lf 11274838056) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 136904298930391) (lf 69827243663423)) (node (node (lf 5704425477) (lf 16644833376) (lf 5704425477) (lf 5704425477)) (lf 434205) (lf 9298167940976811278492) (lf 3293467)) (node (lf 999903581619568782) (lf 15638077639) (lf 128108474179749) (lf 3539285)) (node (lf 1333091880732491784) (lf 16040714383) (lf 8523735087) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 10940022812) (lf 548883) (lf 548883)) (lf 1925293) (lf 5704933395) (lf 1007699)) (node (node (lf 95118293049477) (lf 15772057652) (lf 95118293049477) (lf 95118293049477)) (lf 3557072917) (lf 14967070875) (lf 141304224751841)) (node (node (lf 1252047976952643590) (lf 16913465468) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 21475344432) (lf 15101321423) (lf 3326251)) (node (lf 29139809902597) (lf 745539) (lf 1071984270166999206) (lf 3539297))) (node (node (node (lf 1409392645) (lf 11275624488) (lf 1409392645) (lf 1409392645)) (lf 15906218125) (lf 121510599237843) (lf 140754200363224)) (node (node (lf 10035389090457605750796) (lf 1925315) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12819259543) (lf 68725718556749) (lf 3416479)) (node (lf 1270064576834273307) (lf 13758931077) (lf 193520556802128) (lf 3408193)) (node (lf 125905692565637) (lf 7315628109) (lf 893035) (lf 3342703))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 16040583343) (lf 1540278906820018198) (lf 9372081034554964132026)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 483355) (lf 139103322218709) (lf 3277077)) (node (lf 990879889489084564) (lf 15503909063) (lf 55531981545509) (lf 3244363)) (node (lf 15503532199) (lf 7449731143) (lf 139104127590605) (lf 3187075))) (node (node (node (lf 2751537159) (lf 123156577386536) (lf 2751537159) (lf 2751537159)) (lf 97318457409704) (lf 16711885013) (lf 1720444884832075838)) (node (node (lf 83418980840616371454885892) (lf 15301697636) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1024029) (lf 53332690034775) (lf 3309861)) (node (lf 15100813469) (lf 15638143173) (lf 1044961022799544484) (lf 3473751)) (node (lf 101716168335497) (lf 53331750412305) (lf 110621361574202983892762670) (lf 3506559)))) (node (node (node (node (lf 1335429) (lf 13087506460) (lf 1335429) (lf 1335429)) (lf 1532067) (lf 14698586323) (lf 679987)) (node (node (lf 918828891648401540) (lf 14227767363) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716973625493) (lf 1810525) (lf 141304157634784)) (node (lf 1237127) (lf 811075) (lf 17114587355) (lf 3391797)) (node (lf 55528894275589) (lf 1794253) (lf 136904835916005) (lf 3457381))) (node (node (node (lf 10000343173) (lf 1597475) (lf 10000343173) (lf 10000343173)) (lf 4228259887) (lf 121510599237781) (lf 1153058409375531192)) (node (node (lf 7674638247921714299016) (lf 16913031292) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 104465954128022) (lf 105180088500219139439820828) (lf 3358983)) (node (lf 120407060603027) (lf 125908377247941) (lf 141302345375905) (lf 3522881)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 1941739) (lf 3457393))) (node (node (node (lf 9597689991) (lf 1925283) (lf 9597689991) (lf 9597689991)) (lf 3288719401) (lf 999917878962176150) (lf 141304224768221)) (node (node (lf 1220629) (lf 15772336214) (lf 1220629) (lf 1220629)) (lf 12550824091) (lf 139103322218653) (lf 3293463)) (node (lf 10805797015) (lf 118211393151111) (lf 13134568224772871192612) (lf 3359055)) (node (lf 15503515783) (lf 14027448519) (lf 1135037413930598572) (lf 3375485))) (node (node (node (lf 9740061023700435124228) (lf 15771959336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959857203) (lf 6376104027) (lf 141304358985919)) (node (node (lf 99516339626117) (lf 139653278580836) (lf 99516339626117) (lf 99516339626117)) (lf 1564735) (lf 69825498701903) (lf 3326247)) (node (lf 1335331) (lf 15638077577) (lf 61029808365639) (lf 3178845)) (node (lf 8560118009301034123428) (lf 12396644407632502292496) (lf 140203773255855) (lf 98965710602256)))) (node (node (node (node (lf 1597575) (lf 125354795368476) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 14698569875) (lf 2056371)) (node (node (lf 113809185431687) (lf 15033172035) (lf 113809185431687) (lf 113809185431687)) (lf 99517749035156) (lf 68725718605909) (lf 3219847)) (node (lf 1543675913) (lf 1859779) (lf 17114587343) (lf 3178813)) (node (lf 99517413531813) (lf 1925339) (lf 136904835915945) (lf 3424615))) (node (node (node (lf 11074183301) (lf 14228414548) (lf 11074183301) (lf 11074183301)) (lf 4228243471) (lf 990910679573217428) (lf 8523833435)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (lf 12416622761) (lf 105181121531399715324264476) (lf 3293449)) (node (lf 1946329101) (lf 1630279) (lf 9445746397716005126304) (lf 3293509)) (node (lf 56628003282983) (lf 14832738445) (lf 1941613) (lf 3359091))) (node (node (node (lf 10134610055) (lf 16912769148) (lf 10134610055) (lf 10134610055)) (lf 3288703017) (lf 123709622509781) (lf 140754468946140)) (node (node (lf 1946329093) (lf 125359358771296) (lf 1946329093) (lf 1946329093)) (lf 483357) (lf 139103053652125) (lf 3473689)) (node (lf 14966546575) (lf 14564253893) (lf 130307497681093) (lf 3391829)) (node (lf 10920688686960707141640) (lf 14966972615) (lf 8523735143) (lf 3473789))) (node (node (node (lf 9731907717) (lf 12080144436) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 8255168603) (lf 1153061709118554334)) (node (node (lf 810733704834072708) (lf 138553901154406) (lf 810733704834072708) (lf 810733704834072708)) (lf 1564859) (lf 12913288357382577635406) (lf 3457321)) (node (lf 811043) (lf 1044949476048404616) (lf 1612345298024710182) (lf 3211615)) (node (lf 8560118009301034107016) (lf 15101206733) (lf 7449976913) (lf 123154966773776))))) (node (node (node (node (node (lf 548869) (lf 138548129792016) (lf 548869) (lf 548869)) (lf 1433773) (lf 1728595) (lf 202317522141232)) (node (node (lf 86321394720901) (lf 125356405981236) (lf 86321394720901) (lf 86321394720901)) (lf 3557187621) (lf 14832853147) (lf 141304359002361)) (node (node (lf 1237015) (lf 16913358972) (lf 1237015) (lf 1237015)) (lf 2089151) (lf 140202833862871) (lf 3244331)) (node (lf 1351717) (lf 630851) (lf 127008828350631) (lf 3473761))) (node (node (node (lf 1409359877) (lf 138548935098396) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 1531270608053633044) (lf 141303956185305)) (node (node (lf 13892968591) (lf 15436636262) (lf 13892968591) (lf 13892968591)) (lf 12819308711) (lf 68725987057741) (lf 3318163)) (node (lf 18790662152) (lf 11953940561512599404548) (lf 193520556818524) (lf 3326271)) (node (lf 125905424130181) (lf 7315529805) (lf 16712016041) (lf 3309933))) (node (node (node (lf 1543577607) (lf 15301640227) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 52232641372183) (lf 16980598971)) (node (node (lf 10403094675) (lf 16644735060) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 121510733455517) (lf 3522833)) (node (lf 121506840682645) (lf 14430101703) (lf 15504023779) (lf 3342663)) (node (lf 96218610196615) (lf 6376005711) (lf 8389500973) (lf 3252619))) (node (node (node (lf 7305658333200028598407) (lf 13087604776) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401425) (lf 16711885015) (lf 69827243532351)) (node (node (lf 5704687637) (lf 138553498501216) (lf 5704687637) (lf 5704687637)) (lf 1024053) (lf 9298154428528259072156) (lf 3326235)) (node (lf 999903581619536014) (lf 15638143175) (lf 130307497435301) (lf 3359063)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 7449731119) (lf 3408255)))) (node (node (node (node (lf 9518817198302440767492) (lf 92369446043676) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1433763) (lf 6107619411) (lf 1007667)) (node (node (lf 112710479093893) (lf 16644472884) (lf 112710479093893) (lf 112710479093893)) (lf 1387137825643986964) (lf 14698569883) (lf 141304291885304)) (node (node (lf 1237139) (lf 17047683198) (lf 1237139) (lf 1237139)) (lf 565315) (lf 17114603743) (lf 3227955)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 1044962122311188646) (lf 3375461))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 1062946280693858444) (lf 119311307530437) (lf 140754200363192)) (node (node (lf 10035389090457605734408) (lf 2031683) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12013854871) (lf 51132995575837) (lf 3449251)) (node (lf 10537361555) (lf 15369674949) (lf 141302345490653) (lf 3440961)) (node (lf 125906229436549) (lf 6241755149) (lf 909419) (lf 3375473))) (node (node (node (lf 4764917767) (lf 876579) (lf 4764917767) (lf 4764917767)) (lf 16040452239) (lf 1540282755446259734) (lf 2072701)) (node (node (lf 14161207443) (lf 125358687682646) (lf 14161207443) (lf 14161207443)) (lf 1007675) (lf 123709890928797) (lf 3293461)) (node (lf 990879889489084556) (lf 14430036103) (lf 59930162274341) (lf 3260747)) (node (lf 127004935774343) (lf 7449862223) (lf 139104127590573) (lf 3219847))) (node (node (node (lf 1140924421) (lf 125355600674856) (lf 1140924421) (lf 1140924421)) (lf 97318457376912) (lf 16711950553) (lf 1720444884831944766)) (node (node (lf 99516339626131) (lf 15772450916) (lf 99516339626131) (lf 99516339626131)) (lf 3557138461) (lf 69825498701915) (lf 3211559)) (node (lf 15100813457) (lf 14564237449) (lf 1062975421309026468) (lf 3490135)) (node (lf 128105521160359) (lf 5436465169) (lf 140203773452495) (lf 3539327)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 1925307) (lf 14295916691) (lf 1666398938913718322)) (node (node (lf 918828892453707908) (lf 14228676692) (lf 918828892453707908) (lf 918828892453707908)) (lf 101167217918116) (lf 53332555817045) (lf 3162371)) (node (lf 14429642887) (lf 1614019) (lf 140202699579599) (lf 3473717)) (node (lf 88253503491431971867082756) (lf 1695939) (lf 15638257893) (lf 3539301))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 119311307415701) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 17046683715) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167016493206) (lf 105181121531399715726983196) (lf 3383707)) (node (lf 12550627475) (lf 125907840311429) (lf 9445746397716005191888) (lf 3547567)) (node (lf 8412526037914533249156) (lf 14832738501) (lf 1958123) (lf 3482023))) (node (node (node (lf 10134560903) (lf 2031651) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 972895731106496662) (lf 141304224653533)) (node (node (lf 1946329107) (lf 16644751446) (lf 1946329107) (lf 1946329107)) (lf 16845856923) (lf 139103053717709) (lf 3375385)) (node (lf 14966595739) (lf 127008023044231) (lf 1603336999258325028) (lf 3211601)) (node (lf 8486285992611741450374) (lf 14966989007) (lf 1067481769849749676) (lf 3391869))) (node (node (node (lf 9731907719) (lf 16644374568) (lf 9731907719) (lf 9731907719)) (lf 3557187603) (lf 6241869907) (lf 141304358887647)) (node (node (lf 117108525670533) (lf 15435915366) (lf 117108525670533) (lf 117108525670533)) (lf 8523341883) (lf 69825364451415) (lf 3375401)) (node (lf 303139) (lf 15638143113) (lf 61029808136231) (lf 3277149)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 1144045712696983758) (lf 13087408144)))) (node (node (node (node (lf 1335443) (lf 126454307012636) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 11745239183) (lf 15033983072) (lf 11745239183) (lf 11745239183)) (lf 101167217803412) (lf 51133398294557) (lf 3227907)) (node (lf 153933104447496) (lf 1613893) (lf 9371954918371161194702) (lf 3277117)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 15638257833) (lf 3457383))) (node (node (node (lf 13221666949) (lf 14362001443) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 972894631594852500) (lf 8523833403)) (node (node (lf 1543675923) (lf 125358553464916) (lf 1543675923) (lf 1543675923)) (lf 16711622837) (lf 123709890978005) (lf 3326217)) (node (lf 6241361941) (lf 56630687948871) (lf 9445746397715736690848) (lf 3342661)) (node (lf 56627600613383) (lf 15906480269) (lf 8389501029) (lf 3391859))) (node (node (node (lf 11208351879) (lf 17046683683) (lf 11208351879) (lf 11208351879)) (lf 401453) (lf 14564384981) (lf 139105000063196)) (node (node (lf 3557007381) (lf 126458870415456) (lf 3557007381) (lf 3557007381)) (lf 1024059) (lf 9298167940976811344076) (lf 3490073)) (node (lf 855771900466610318) (lf 15637995717) (lf 130307497681061) (lf 3424597)) (node (lf 1333091880732508196) (lf 16040714439) (lf 7449927759) (lf 3506557))) (node (node (node (lf 11342520453) (lf 13087703092) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 104576584825608357357961242) (lf 1153061709118554302)) (node (node (lf 954848892909928580) (lf 139653412798566) (lf 954848892909928580) (lf 954848892909928580)) (lf 17114325179) (lf 123710025195735) (lf 3506473)) (node (lf 1351843) (lf 1044953874094915720) (lf 1612349146650951718) (lf 3318163)) (node (lf 385069) (lf 14027432081) (lf 7315529777) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1122320c5b30c81 0x2092489c33f09e2 0x2456172865f09b6 0x1b6c48bc7c90f09) (w 0x128c09185271233 0x9ec15a491b81ce 0x247e31c866e923b 0x108a490c4090895)) (q (w 0x19ba491c6510c1a 0x167c1be49258c1a 0x24a63ec8790924f 0x1d9c227492b8f62) (w 0x49c496c6d70d6e 0x24c628b8452925f 0x1f5a499c7e50ecd 0x19443c189358fb2))) (q (q (w 0x172425389378a4e 0x1b4038800e9273 0x24f612780a89277 0x19b249fc6210b19) (w 0x27405a49418bba 0x19f24a1c39f012e 0x24cc36b49458c36 0x1434281839e928f)) (q (w 0xfc07880229293 0x10f24a5c43b087a 0x190c32c494d8c36 0x25462048424929f) (w 0x1f544a9c7e50fc5 0xa740f8829892ab 0x4bc077814892af 0x14141a3845892b3)))) (q (q (q (w 0x2576198843e92b7 0x24d43d8495f81f6 0x258e300865112c3 0x4e614182810271) (w 0x15e24a7c687129d 0x11b444049658a8a 0x169c31a4967911e 0x1d9c3f2875a92d3)) (q (w 0x1d2a4b6c44912d7 0x190c32e496f8f9e 0x25ce3f2878092e3 0x25de29589758fc6) (w 0x1ef635b87bd0c2d 0x166c4bcc6870c59 0x237c47488e711ca 0x25f63e7870492f7))) (q (q (w 0x25fe3cf87b70ed9 0xad24c0c3070571 0x1f643ae4983860e 0x1d9a4c3c783130b) (w 0x1adc389497392e6 0x262e0e6858e9313 0x1e224c6c34d0b1d 0x263e39987898f16)) (q (w 0x1c5414749918a56 0xd3422b49938d5a 0x265e3e4875e932b 0x19aa4ccc50908a9) (w 0xca421d499b8c1a 0x267e321865a933b 0x146c4d0c34f08b1 0x69447782189347))))) (q (q (q (q (w 0x1caa4d2c17f033a 0x1a244b849a78fca 0x26ae19484429353 0x12544d6c5bd0cbd) (w 0x9d433582fa935f 0x1f943d749b18c1e 0x18ca4dac7991367 0x1a9c36a49b78b4e)) (q (w 0x26e619788868dab 0x14aa4ddc7d90f61 0x1dfc3a849bd8f02 0x26fe102838f0e16) (w 0xa624e0c1cb056d 0x271607989c384fe 0x19724e3c34f0045 0x1aac38649c9892a))) (q (q (w 0x2494224470d840a 0x273632382189397 0x10f24e7c2f50619 0x13641cf49d189b6) (w 0xec41c049d3898e 0x1f6438a49d586fe 0x2164458802293af 0x1d8c3c587189163)) (q (w 0x109c4edc28f13b3 0x1e543db876093bb 0x27862ab842713bf 0x115a4f1c9870a59) (w 0xa0c01149e5869e 0x27a60e282b893cf 0x1f8a4f5c2ff0431 0x27b618689a7934e)))) (q (q (q (w 0x1d8a4f1c9e30855 0x1a1c31747638f16 0x271e18c89c693df 0x7e24f8c62308ad) (w 0x19824f9c17f0302 0x142422c49f58b7a 0x27e63f2879893ef 0xada4fdc63d0cdd)) (q (w 0x13241cf49fd8c46 0x280630a842693ff 0x26a2501c70b0409 0x26cc3f14a05899a) (w 0x7ea503c66d1367 0x1972504c59f039e 0x4d42494a0b89aa 0x269c4a04a0d883a))) (q (q (w 0x2846492844a941f 0x284e0c08183056d 0x252a50ac27b0531 0xb94441494b93a6) (w 0x285e242862493a7 0x286631982bf13a5 0x136419480f70885 0x105420b839f0046)) (q (w 0x286440c894b9296 0x286e26c89aa9433 0x28761f480690705 0x1be250fc6550c49) (w 0x1f243974a218fb2 0x123428f4a238df6 0x59c0af83dd091b 0x289e197856c944b)))))) (q (q (q (q (q (w 0x18ca514c415073d 0x28b62368a2b857e 0x1fa4517c7c90ed5 0x19f2519c4491463) (w 0x1f1c34f4a358c86 0x28e60078707146f 0x15a42b6822b0bb1 0x89c11581fc9477)) (q (w 0x1f2437d4a3d8bb2 0x77c520c7b3147f 0x3c51b874c9487 0x5ac09c4a37871e) (w 0x291615a816702d2 0xad2523c7890a55 0x19d614186250cea 0x1d32524c3391475))) (q (q (w 0x9ec14d4a4b8f8e 0x293e2798448949b 0x294609984c90925 0x15aa529c5cd0ad1) (w 0x22c0594a558b9a 0x27fe26e89fe94af 0x8c2e9803f0781 0x4c4063839f0432)) (q (w 0x27fc0a9814f0266 0x8c3228a0c94b3 0x29640458087073e 0x155a506c16b13fe) (w 0x25d43374a5b831e 0x1aa635586a894bb 0x1542355c27f01a5 0x1d743c884230c22)))) (q (q (q (w 0x3bc01147918d5a 0x2986140862494bf 0x1dba531c7830a4d 0x3bc4e1476f8f16) (w 0x299631b866e9387 0x862533c18f03bd 0x3d450a4a698502 0x29b63c0852694d7)) (q (w 0x1124537c7670d6e 0x29ce251840914e3 0x122453ac6450c49 0x3a421244898a3e) (w 0x174c10c4a77894a 0x19743228647073e 0x149a4ffc9ff0cc2 0x1ab45314a79930e))) (q (q (w 0x15a4173888694c7 0x29ee32885bd0b7e 0x128c53d8a630fad 0x13ac31b862d06ba) (w 0xa9c15f86830cfe 0x29f6183867e94c7 0x16242c28a630c5d 0x11843164a638b0e)) (q (w 0x2a06236862c94ff 0x18bc15f82e712cd 0x298c541c5850c5a 0x192e325821894c7) (w 0x1b82542c46d1175 0x144c22a46e18d66 0x2a261f9852a950f 0x2042545c5bf0ca1))))) (q (q (q (q (w 0x265c3ed4a8d81c2 0x1a8434f800e951f 0x2a4e4b58a4e9523 0x1d7254ac409084a) (w 0x18542124a219442 0x1c543ae828f152f 0x2a6e09881629533 0x220c54ec4f314e5)) (q (w 0x18bc15f833d069a 0x2a0e2c28a8305ce 0x2a0c54fc2bf1125 0x161453182e70c5e) (w 0x2a0e039812694c7 0x1942550c1070245 0x29a415a4aa38756 0xa5a552c18103a6))) (q (q (w 0x245c37d4aa784f6 0xa041698624922f 0x74c0c08219154a 0x1c0635987009553) (w 0x1c6a0e4c1c90431 0x28e410246b38d66 0x2aae0d58aa69473 0x2a62556c2bf1499)) (q (w 0xc7c2b64aaf81ce 0x1d74557842b030e 0xb9c4314aaf81ce 0x2ace38382049563) (w 0x2ad63288a8f0849 0x1f54212860d0ca1 0x185455a4ab78eb6 0x182c2a84ab98c1e)))) (q (q (q (w 0x2af63a6838e9577 0x1e1c3dac7b70f69 0x2b062968609157f 0x2b0e17a84eb0d09) (w 0x2b16479868711e9 0x1454563c1330925 0x98c5334ac98c92 0x2806500828e9597)) (q (w 0xa62566c7150eba 0x39c1474acf807a 0x2a360738a8c95a3 0x2a9a569c089045d) (w 0x1cbc1864ad5857e 0x2b6609882d895af 0x15aa56dc2bf1239 0xc7c2134add8b9e))) (q (q (w 0x19ba570c56d15bf 0x261436c4ae38c1e 0x3a573c42715cb 0x58a574c6990d2e) (w 0x1d742124aeb825e 0x61c56a4aed8d5a 0x2bc6252842495df 0x297a579c0d50531)) (q (w 0xafc56a8299007a 0x2a544884a5f84f6 0x8c06580c50cea 0xcf456a8299007a) (w 0xafc317827b0b0e 0x297c41384a50b0a 0x2bd618c818100ca 0x1ab413186f903bd))))))) (q (q (q (q (q (q (w 0x2bde20484250eba 0xafc13d8af315e9 0x1bf257ac34d11b2 0x2bee36e8af98f6e) (w 0x1a7c49d812903ba 0x2bf61c7874d0d42 0x98c1a4839f0742 0x13b448886850c92)) (q (w 0x293c08484eb09e2 0xcf418c844d0892 0x241c48285890372 0xc9a57fc8b310b6) (w 0x1a5c34c87391596 0xac0368109001e 0x4a409184a11603 0x1b5c37b8a99159a))) (q (q (w 0x1d9c3b486b70d5a 0xa9c43c8aff159b 0x22cc42d81b9039a 0x58a581c0e70812) (w 0x4d40b586250916 0xe7c0118827083a 0x201c1a4833305ca 0x1ab436c812900e6)) (q (w 0xc7c1dc84270eba 0x63c479856d0ad6 0xaac15382a310f2 0x1940c08319039a) (w 0x102448385870b0a 0x2244581818701ce 0x4d61a688d915ea 0x4a40918b01084d)))) (q (q (q (w 0x102436b86f70eb6 0x23ca580c4a101ce 0x2c0e0c3818f0ada 0x293c488830715fd) (w 0x39c0e688790812 0x21e45818acd067a 0x4d4319835d039a 0x6e457a889101ce)) (q (w 0xd3446c85870b0a 0x149a09ac8b310b6 0x41c2274acd894a 0x2bfe183868495eb) (w 0x19d2581c6b315a1 0xf401180cb018a 0x9ec15f8ad50532 0x41c17a8ada8ceb))) (q (q (w 0x9ec15f8982960b 0x192e2dd864a960f 0x29ea584c1810ce9 0x1d743eb8423063e) (w 0x16fc19588869617 0x14a53dc65114f6 0x394007893b0216 0x1abc3af842501b6)) (q (w 0xc3411e8a7b0fb6 0x2c2c35686b90e5a 0x1a9c34f870b040a 0xe3c3a687510d42) (w 0x18dc324839f0742 0x13ac27884ed0d0a 0xd2417582df14e6 0x22344318263060e))))) (q (q (q (q (w 0x2c2443e888b105e 0x1940dc8319039a 0x10242c385890b0a 0x20a2353c33d0946) (w 0x1a9c4498a5f05da 0x1a9e03281810632 0x109435ccae50245 0xcf454e86a68e17)) (q (w 0x5dc0bd8ad08d4f 0x1a9e17386a68ebf 0x297c539c2ed1031 0x220c03281810632) (w 0x4d453186a705ce 0x60452f4135869a 0x297e18f84228d4f 0x233a531c6a71031))) (q (q (w 0x39c5578a99031e 0x1fec506881894f7 0x1cc17284eb07d2 0x1e0c09485270a5a) (w 0xd2453d86ad0db2 0xc640e681d310d6 0x161c2c280650302 0xcf454a88d501ce)) (q (w 0x28344144a7b81ce 0x13ac1f483491012 0x149c296807305ca 0x21ec36c87830252) (w 0x1d740e681d30d5a 0x236c4858409084a 0x1940c0831914f6 0xf4a53dc0e70d0e)))) (q (q (q (w 0xe3c11f84f107d6 0x1c8c3a6809905f6 0x5ac34e86a1144a 0x24ec404869b0d3e) (w 0x42403982db05ea 0x48c094830d020e 0x148419e86d90e5a 0x98c45b885f1212)) (q (w 0x63c2b68ac48133 0x2bf21e9c64f030e 0x2b4413b844909e2 0x1d74213831f07a6) (w 0x1d9c04c86ad0e2a 0x98c58086b70eaa 0x22dc41481cd10f6 0x16140dc890910be))) (q (q (w 0x128425286870b0e 0x39c2048a7b092e 0x1d7c5804099867a 0x1d6c213830f0e26) (w 0x1d21e9c40901ce 0x1a6435d83d307e6 0xac187800f0d2e 0x109c29581090216)) (q (w 0x1e0409181290ebe 0x1adc36b87130eb6 0x2642798a4f0ece 0x39c0dc833d0812) (w 0x4cc1cf409994f6 0x29640a783ff07a7 0x1f2436d471582d6 0x48c52cc72f0eab)))))) (q (q (q (q (q (w 0x21c38a4a95861a 0x2a6646a80bd0046 0x1abc36d810d0245 0x13d41f5852b0f0a) (w 0x1a84368874d071e 0x24ec34d869f0d3a 0x1b403987fb1532 0x20fc46980e70632)) (q (w 0xa0416c469b9132 0x194c1cf82190266 0x233c2b58a5515ba 0x77456582f5030e) (w 0x1ac439786fd061a 0x4a436d86dd0d5e 0x21ac13183490d36 0x236c40c81cd03a6))) (q (q (w 0x128424b809911aa 0x39c53d8495094a 0x1940dc81810632 0x26634385870b0a) (w 0x283404389e70911 0xd2440887f50e2a 0x125425283e907e6 0x1adc3c085270a56)) (q (w 0x13cc527876703a6 0x220c449888d0812 0x604290833d0632 0x8a34dc58700ca) (w 0x48a34ec9c314d6 0x2b6c14c810701aa 0x1b5c395830d05ea 0x98c52787670d6e)))) (q (q (q (w 0xafc34e880f1052 0xcf418c81cd04f6 0x26434d80650302 0x10241a681350d0e) (w 0x13cc5378a4e93cf 0x48c582830c94ab 0x2bda53dc6d70e56 0x73443d8ad5030e)) (q (w 0x279c25280e114aa 0x1a6c0dc833d0812 0xd3409a86870132 0xc34576872c93cf) (w 0x2b6c43582f504c6 0x1a1c04c869b039a 0x129409a834d13ce 0xf041cf4a9981c2))) (q (q (w 0x8a41b1835d0692 0x18cc32286530caa 0xafc5548625052e 0xc6454c840704f6) (w 0x26434d85870b0a 0xd344f3868711aa 0x61c0ee4a99826a 0x21ac14b82631276)) (q (w 0x10340e6827b057e 0x109441f88990372 0xe3c3a686a10d3e 0x14b427a84ef07e2) (w 0x1d743c286fd0a4e 0x1b7435686af0d62 0x41c09186d90db6 0x226404c869b1532))))) (q (q (q (q (w 0x279c34388db11a6 0x3842528135069a 0x26434d89e714c6 0x4d403283190d0e) (w 0x190c33f4099869a 0x129453c8a768d5b 0x1b6e2048a4e8d63 0x23544ff82e51031)) (q (w 0x279e17288288dfb 0x1bf436d890b13fe 0x60419e83190d36 0x74c15f82a70d5a) (w 0x2641a4862f0b12 0x1d9c1a68585026a 0x1bf653b88288d37 0x242c449840913fe))) (q (q (w 0xafc15386ad11b6 0x298e317818103a6 0x1964204849514a9 0x29e62da85bb11aa) (w 0xf24568860f0cd5 0x1d34193838f031e 0x1a6435087e90e72 0x125c34b869f0d5e)) (q (w 0x109c3b5852b0942 0x295408480711276 0x203c20486db09e6 0x204440588131042) (w 0x274a34bca8d1032 0x1a5c252852709e6 0x27fc54681230252 0x7340e982bf14f2)))) (q (q (q (w 0x60419e831914c6 0x2641a4862f0b12 0x1b5c1a68585026a 0x1adc3c0875b0e26) (w 0xd3454240998d36 0x1a5e1728816826b 0xd2423688c513fe 0xafc316831912ce)) (q (w 0x2642c2862f0302 0x194c2b4469983a6 0x2b2c20388bf0c4a 0x1abc3b386fb149e) (w 0x14ac3c087850d6e 0x13cc19e83e906b6 0x15a234dc6871196 0x1914329839f0656))) (q (q (w 0x2b2c20388bf0c4a 0x1abc3b386fb149e 0xc643c087850d6e 0x1a1c46588c5067a) (w 0xc6450686968d3f 0x14ac1f987f9118a 0x1224279869b0d3e 0x21a41a683491176)) (q (w 0x22040e681d30546 0x1940dc81810a42 0x1a1c46585870b0a 0x122615f80990d32) (w 0x293c2278b051249 0x1a6e27987670fc6 0x1e0453d813f0a4d 0x4d4279869b0d6e)))))))) (q (q (q (q (q (q (q (w 0x1a74434881704c6 0x60419e8319039a 0x1a6434388cb00ca 0x161424486330132) (w 0x6c401d87148d37 0x15b440b87f90b9e 0xb941f984950ad2 0x2b2c2958527117e)) (q (w 0x220446286f70f02 0x94548469d90d2 0xa0c10280230e0e 0xbe455482b50436) (w 0x41c08582f505ee 0x113c49284070822 0x1adc3b387e3149e 0xd7409a84f30d3a))) (q (q (w 0xc640e681d30692 0x1940dc8181067a 0x230c44a883b0b0e 0x18cc34388cb118a) (w 0x1a6434d85850912 0xd2450c41358132 0x1940c0831911aa 0x11b41a684898b0a)) (q (w 0x11b409a469b89e6 0x19544ce839e8d3b 0xe0a34fc6250c8a 0x1e0401a852b07d2) (w 0x125419486b70886 0x29541cf80230ece 0x101c20a8417149e 0xcf418c88750d3e)))) (q (q (q (w 0x4a450e852a8d43 0x1b5c26b844301aa 0x28a434f46af8f02 0x15a456588ee8df7) (w 0x1abc37d85b5111a 0x2b2c44646af8dee 0xca419786fb11de 0x1a7a357c6f70d5e)) (q (w 0x293c20386250b76 0x1a8435786b70ece 0xa8c1a683490912 0xc640e6869d0c66) (w 0x1940dc8181067a 0x4d434d85870b0a 0x252c4f344898d32 0x224c485834908da))) (q (q (w 0x1940c083190912 0x122609a86990d0e 0x122434cc5851459 0x11b43194135826a) (w 0x1a6e19c856c8913 0x26434c82ed1191 0x1a9c40b469d826a 0x1a6403283190d3a)) (q (w 0xb9c46446998132 0x1a6444081350d3b 0x38c09440998132 0xc64236894a8d3f) (w 0x2ea350c0650302 0x1a9e0b5808904d6 0x14aa357c7cd0dc5 0x209a35bc44f12e6))))) (q (q (q (q (w 0x2641a486a105ca 0x21ea371c135120e 0x189237dc86b09e6 0x34a383c4170506) (w 0x1d360788715825e 0x20423b3c4170506 0x2234350876b85da 0xb9c04c83490d32)) (q (w 0x26437188908133 0x14b204cc1350d32 0x1f9437b4135931e 0x1a8606a84248d33) (w 0x1942371c41308a9 0xb543124785892a 0x25bc3be42d585ae 0x13f627e82d7871e))) (q (q (w 0x107a054c2490151 0x26cc301477d819e 0x179412a893b8cd6 0x25be17388e69297) (w 0x1ab4316846f110a 0x16242c282a7057e 0x263e2c2862f0132 0x23a44e9c46f0c59)) (q (w 0x263e2c28099131e 0xf4a4ffc2bf0c5d 0x25240b3816307c2 0x142429c43d38632) (w 0x28661738910941b 0x26450ec8e90d1a 0xc7c2214a29931e 0x29e62de860294c7)))) (q (q (q (w 0x16145148a2b1125 0x161604c88e908de 0x78a514ca8f0845 0x1c040ef4a7b9482) (w 0x2a3e01b8382950b 0x2a66345868712dd 0x2aa604c898f0b0a 0x60455486751109)) (q (w 0x1a2c2c380650632 0x161604c898f0b0a 0x5a22c3c7e50f1d 0x4de17e810f026e) (w 0x19d614786130aa5 0x1cdc3e4871b0f26 0x180a38dc7e10fb6 0x1df4312498f940e))) (q (q (w 0x16ec1ce85b9115a 0x281e30885788efb 0x27c05c4aa9889a 0x2b962ee866a955f) (w 0x1f8a576c4030169 0x26cc30345878b0e 0x1fa257ec66b15ef 0x25f43774b018f92)) (q (w 0x18c24bec1c3040a 0x151c2c74b0588d6 0x2240a94b098b2a 0x2c362f882189617) (w 0x2b3e13d8acf15a9 0x2c3e20c84ff08a5 0x44c588c41b08ad 0x24844b584249627)))))) (q (q (q (q (q (w 0x2c5e2878680962b 0x18ca090c6e10241 0x2c6e2378b198b42 0x2c762bf897f0899) (w 0x82c13e81b5052d 0x2c863ec879a963f 0xada591c0f51161 0x17ea592c06300ca)) (q (w 0x17ac4df4b2787be 0x26d42bc4b298bd2 0x151c2c64b2b8c06 0x2cbe2cd8632965b) (w 0x1f243d94b3188de 0x75a599c79d0c06 0x188c4fe82b5048e 0x2cce599857a966b))) (q (q (w 0x15e259bc92b0c05 0xff42a04b398c16 0x1f243c94b3b89a2 0x277e4ef85508f27) (w 0x1e723f1c9890fc5 0x18e457e49899602 0x21fc446894895fb 0x1e7e3db879e9293)) (q (w 0x15f4580cb210eb9 0x2cf6284853e9643 0x14ea59fc4d30a81 0x1e625a0c4ff0986) (w 0xcf42c946998d32 0x1edc3ca47998bb6 0x2d0e2ca86328f2b 0x11325a2c1d30565)))) (q (q (q (w 0x11743714b47880e 0x2d2632d89068dc7 0x23425a5c5dd1181 0x163a5a6c8c10812) (w 0x25843044b4f80b6 0x188414b49618ca2 0x25e1df809696a3 0x2582354c6a9001d)) (q (w 0x141c22c4b538c72 0x2d5e04f816696ab 0x27aa5acc09b0171 0x176c33f49eb860a) (w 0x2d7612582b296b7 0x2d7e32183050cfe 0x9ec48e8247056d 0x2d864d38670848f))) (q (q (w 0x2d8e32382470431 0x1d725b2c5450af5 0x11523aec6031376 0xbd415c4b678a0e) (w 0x2dae3388b698372 0x180a5b6c5dd0c05 0x1a123ebc7d71376 0x1cdc39a49bb8bb6)) (q (w 0x2dbe17a82b28e6b 0x197a5b8c9eb1239 0x8941364b738c6e 0x2dde05083e696eb) (w 0x2de602c805f0161 0xaca5bdc0cb0c49 0x26243384b7d80c2 0x1e763e4879c96ff))))) (q (q (q (q (w 0x2c525c0c4cd0879 0x18e43364b158812 0x23f4176881e9707 0xe3c525873a970b) (w 0x18642b74a4b864e 0x273432e4b878cb2 0xec11481b49713 0x24f61f2893c9717)) (q (w 0x2e2a054c05f0151 0x16ec3264b8b82fe 0x17de2db85f68c9b 0x17e21acc31906b1) (w 0xc742a445f98b6e 0x107e18d841e8a93 0x256a19dc3170675 0x6040eb495b88c6))) (q (q (w 0x17ee2db85fa83af 0x17622ebc5b50bad 0x16d42ea45d98b6a 0x6d60bf81b48bab) (w 0x6da0d8c17f0361 0x5fc0d941b782fe 0x2c9e2db8b268367 0x7022e5c5ad0b95)) (q (w 0x5e40e141c182f2 0x9e60bd82788387 0xd0a193c30f064d 0xc441a243438622) (w 0x65e0bb8196868b 0x17b2192c30f0649 0x5dc0cc45ed8b5e 0x66e0bb819a8333)))) (q (q (q (w 0x28224d1c1171345 0xafc5674a0980f2 0x2e3616089b6959f 0xf4a51ec5b51479) (w 0x85458f43d382da 0x2c7e2d78b28842b 0x3a4a1c01d1285 0x1a8c00746a58d4a)) (q (w 0x14e35a8052801f 0x30a351c6c90185 0x1c0c10240c38d96 0x1b2638282048d6b) (w 0x9e2102c7090409 0x1c4413c46cb8e1e 0x1c0e3a4838e84f3 0xe3a382c74b071d))) (q (q (w 0x1d441c747098e9e 0xe3e3a9838e8e1f 0x185a23fc77308fd 0x1f0430b47118f7e) (w 0x1d2e3e286168e93 0x190230bc7c30c2d 0x1f44320474f8fa6 0x19063e586408ea3)) (q (w 0x1a8a029c7e500a5 0x1f6423f46a38fb2 0x1c463ec871088ff 0x1d22362c7b70d89) (w 0x1e2c36f47498f92 0x1b1e39b86c68dbf 0x1ad2061c7370185 0x1f3438146b58f9a))))))) (q (q (q (q (q (q (w 0x19063e686408e07 0x1c12364c7cf0d91 0x1f1c37547058f9e 0x1bc63e386f08dd7) (w 0x1d0a39bc7c70e75 0x1f1c365473b8f8e 0x3e3d5800e8d97 0x1c22102c7ab0409)) (q (w 0x1dfc35e47098f56 0x1b0e3bf86c28d7b 0x1b92367c77f0d9d 0x1dfc39e46e58efe) (w 0x1d0e3bf87448e7b 0x1de23a2c77f0eb1 0x1dfc35247538efe 0x1c3e3bf870e8d4b))) (q (q (w 0x1b9a393c7290e4d 0x1ca437a46e78e52 0x1afe39486be8deb 0x8a390c7290e41) (w 0xe5c0114729915a 0xc6e18d8022872f 0x8a18bc3170045 0x22ac0114759906a)) (q (w 0xc6618c80228ee7 0x8a18ec31d0045 0xe6c01143938726 0x1de643380228737) (w 0x8a3bfc8a30045 0x22d4011478b912e 0x1ede45c80228f57 0x8a3dfc89b0045)))) (q (q (q (w 0x227c01147c1914e 0x1f1643f80228f87 0x8a3e3c7f70045 0x841cf4023902a) (w 0x1f2641c839e8043 0xe7a00bc017073d 0x21543e4401d803a 0x1ca642a8728873f)) (q (w 0x1d622a4c1850a91 0x214c3b9475982ea 0xc760c2831c8ee7 0x1dfa3bcc82d0ef1) (w 0x20f43c5477f9092 0x1eae42e87aa8f17 0x1efa3dbc8610f6d 0x21343e047bf9082))) (q (q (w 0x1f0e42287c28f83 0x1f1a3e2c8310f89 0x203401147c78fe2 0x1f2655282b88047) (w 0x19d23e5c0111285 0xcc418d4675831e 0x133421e8443082e 0xb9417388268f9b)) (q (w 0x7401088b08f9f 0x154a3e8c903002e 0x2dac5b247d39252 0x186c32e47d98bba) (w 0x13343f8c43d0fcb 0x205630e82988fef 0x10fa41ac9eb0569 0x17744444839863e))))) (q (q (q (q (w 0x21560d1829a909b 0x18223b5c2e70ed5 0xfcc0f288679482 0x154a43fc26500e6) (w 0x226e38b88978f2a 0xa5a44fc4950a4d 0x85413e88a3807a 0x229e39c8324842b)) (q (w 0xbe4024854512f9 0xc340ef81e50aa6 0x1f6c39a87010f26 0x2e2c0a948ab8fc2) (w 0x18e44558650915b 0x176c3eb86509157 0x1f5e34086830c6e 0x24d42a9860b0ca1))) (q (q (w 0x146c3eb48b59252 0x22d4396830d05ea 0x16fc42b88ab121e 0x240416f82eb04c6) (w 0x10342058a368faf 0x180c11f870c9157 0x1cd43da838f061a 0x22e63b287610c76)) (q (w 0x17044a1c3f11581 0x8e416489be92fb 0x78c186840b0316 0x2be4397842503ca) (w 0x1b6436e8755130a 0x8ac2eb4aa58252 0x2dae03688aa9653 0x22ac21288b90f79)))) (q (q (q (w 0x2ae4552807100da 0x22e62df8263156e 0x198432e82271399 0x6f40df8a38939b) (w 0x2ae63218680956f 0xa625c7c5db0c05 0x116a10ac27d042a 0x13bc4fd4b91869a)) (q (w 0xfac1f8838e93f7 0x2e562e0838e9727 0x18025cbc0ef0f15 0x186c22b4b998b82) (w 0x2e7606e81289737 0x1b4e00786d30219 0x26be29689af0c11 0xb24364872305f5))) (q (q (w 0xaec2288624973f 0x176c0dc85430d0a 0x62c30181df0aa6 0x9f456c44518b86) (w 0x181c334852a9743 0x16b42d786029747 0x5e40bb81de974b 0x9fc32282d8974f)) (q (w 0x22c43e88219025e 0x22404d80a1013e 0x2ec05c80870116 0x29425d4c90310b2) (w 0x294632285130832 0x34a5d5c6e10f75 0x4bc13f841b0222 0x1dc4584bad81de)))))) (q (q (q (q (q (w 0x2eb41f48ba900fa 0x2ebe3dd86029753 0x2e8e3c687bb1745 0x39406d804d0da5) (w 0x1b84094812703c6 0x2daa5d8c701174e 0x4a45d9c42500e2 0x172a5dac4a501c2)) (q (w 0xe3a3d3c70f0f4e 0x14b429584a109ea 0x25d42934bb79726 0x125c27789fb1773) (w 0x2ef624b84229777 0x125c5dfc4ef0a4d 0x2f0e0e181de9783 0x27d25e2c51b1571))) (q (q (w 0x14b43048bc7892a 0x254c49284249793 0x149c3c18781130a 0x2f362ed86069797) (w 0x2f3e06a81870539 0x273414e84950d41 0x170c30146a196ea 0x74c24a8b88939b)) (q (w 0x177433488fb0a4e 0x170c5d7890310b2 0x2f045db870d0436 0x22bc48088570f1a) (w 0x2ebe5e08bb69713 0x304179898515e1 0x1a9438e87830246 0x1c3435a8baf01aa)))) (q (q (q (w 0x61c0c5829d1406 0x2ec40ef807100da 0x6e45c486e10e02 0xbdc17c81190576) (w 0x215c327828505ea 0x9ec46b88af1202 0x1a840148b6a8e3b 0x6e412081df03c6)) (q (w 0x4640b582bb1752 0x240442b885903b2 0xfac13d88af1206 0x1a861f9880507e2) (w 0x227e44f8a650cb9 0x89c3e880a1016d 0x5ac32e865b09ba 0xd3447d4a658112))) (q (q (w 0x186c31b845b1282 0xbf4181821914ca 0x13ac08c8a510d42 0x20145da8825113e) (w 0xfa41f983eb07e2 0x28fc3da87891792 0x1ccc4a989850eaa 0x1cac396872f0e62)) (q (w 0x1a4c487871d061a 0x240442b88590a42 0x1a8646b88af1206 0x2dd404d8b230539) (w 0x5ac5d68ba902ce 0x2a9238ec3f3100a 0x227e25280e11766 0x1a1415d824b0e39))))) (q (q (q (q (w 0x190c13d851b0232 0xbcc102871e8e3b 0x227c38e882494cb 0x215c0ec83eb07e2) (w 0x1a8446b88af1202 0x26c0b34aa585ea 0x3d4077816b1162 0x2014252829d104a)) (q (w 0x77c039852d030e 0x1ee43808bb10f12 0x176c0dc86070f76 0x146c08c86850576) (w 0x2bc613d88d7115e 0x2bc2591c4a112f9 0x1a8432182f5154a 0x4a45e781e4954b))) (q (q (w 0x1c72578ca3f0eaa 0xfac44f8825060e 0x1ccc3da8789135e 0x764552830d0e62) (w 0x235c457890110ae 0x227e59186a10c86 0x17e41a6858306f9 0x17e22c1c391076e)) (q (w 0x13841cc84191722 0x180c2de865f0b06 0x8c411f86850576 0x146c08c871d00d2) (w 0xfa42288bb1173e 0x1e0c18689af05ea 0x1cd438087950f6a 0x227c3b28761130a)))) (q (q (q (w 0x9ec35086630c86 0x240445788f111ae 0x76429088c710ae 0x160e00786cc88a3) (w 0x10f2350c49b177d 0x1152366c0f908be 0x146c22f871d8232 0xd2c1bd489f8826)) (q (w 0x2dae07c843c954b 0xeec32e4b7589b6 0x2e461a389309713 0x10f25cfc4d71339) (w 0x144c3e84ba981f6 0x46422a8baf8a32 0x235c209845f173e 0x35c352445188a2))) (q (q (w 0x2ed62ee85789767 0xfac2964bb78a8a 0x5c00e87b6977f 0x1f405d4bc99216) (w 0x1dc5ac4bcf810e 0x5c1fc80ba96b3 0x14b25e8c08700fa 0x154c4234bd387e2)) (q (w 0x207a5eac17702fa 0x45c4d04bd7869a 0x114613184509343 0x228445985bf0aa1) (w 0x14b25ecc30f062a 0x1c345c94bdb8946 0x1944296863b059e 0x16fc25188b497bb))))))))) (q (q (q (q (q (q (q (q (w 0xc3411f8bdc916b 0x22d42df818b0c06 0x2f762518ba5126a 0x27925efc5b30ca1) (w 0x146422c49e5822e 0x2f3c5ac88b097c3 0x3cc41c855096b3 0xd3c47d88b10a8a)) (q (w 0x20e6209895f069a 0x1e343dd873117b9 0x78c5d886f915f2 0x36c354806d0376) (w 0xbac45c81910e1a 0xb3c5c986950fae 0x1484328860b0c76 0x2c8c457890110ae))) (q (q (w 0x16fc46b8ac107d6 0x1a0c48741bb921a 0x1a5418682f50cd2 0x180c29385db09d6) (w 0x1f7c39a87b50f12 0x14840dd87e10fba 0x1f420ddc90d0b7e 0x10f45c884c709b2)) (q (w 0x1f5e07c841308be 0x1f5c5d8c2ed1049 0x235c3288639121e 0x22c23ebc8c70b7e) (w 0x115c5eec111022e 0x1f5c3ed87931072 0x231c209845f12be 0x23c42df88d70376)))) (q (q (q (w 0x6ee1318451121a 0x231c41284130d99 0x6ec24a84a30956 0x6ee22888d7121a) (w 0x1146189830f0845 0xa72366c0d50251 0xd3422947d784f6 0xc94354873e9073)) (q (w 0x11525f1c30f0062 0x2ae25f2c41308be 0x16c42a94be7860e 0xb443658ab297d3) (w 0x1b2e2d68bde85a3 0x2f7e2e483210f21 0x17241d18abb0ca1 0x160e2c180ec8b93))) (q (q (w 0x2d9255dc04f0af9 0x4a211bc2370466 0x22aa5f5c07101ca 0x1144212842b0642) (w 0x14e02986d688a3 0xf2c5f6c3cf0af1 0x2fc639f832497df 0xc92026c04d1575)) (q (w 0x146c4884abb8746 0x2fd62a2855097e7 0x15661d483ad0ab1 0x1ddc06d80d70975) (w 0x2fde55e87091522 0x2fe614e861d0cb9 0x2fee2d985af0cd5 0x2ff617b863f0cdd))))) (q (q (q (q (w 0x162a5ffc3ad0aa1 0xf243354c01869a 0x2fa2601c4f50a56 0x10418b4be98b5a) (w 0x36c0608424980b 0x8400e877e8183 0x1c40f24c07802e 0x117c4ca4c098322)) (q (w 0x1b7c0914c0b8826 0x1b7457c81e2981b 0x304657d81e4981f 0x22b43eb4c138252) (w 0x305617a866e915b 0xaea602c17f1809 0x13ac22c4c178232 0x18fc3364c19867a))) (q (q (w 0x307601083189837 0x248e1d183a71245 0x28e260fc73b1579 0x191c56c4a3985d6) (w 0x94c12d8a029843 0x5c00e87be9847 0x19ba612c8d50042 0x2d62613c72b12a6)) (q (w 0x1c9417d4b5982d6 0x1d22614c30d0e4b 0x2ff44df4c2b8a9a 0x30be17e8218985b) (w 0x19c2618ca590251 0x2d841864c3392a6 0x48c20686d296c3 0x26143c686e1084a)))) (q (q (q (w 0x1f4261ac5270f06 0x2faa61bc4dd0992 0x191c32f4c398dc2 0x2f745d784589877) (w 0x117c209883897bb 0x30f62ed866a9073 0x247a61fc33d08b1 0x2b3c0da4bb99772)) (q (w 0xc32620c2bf154e 0x746024c319862 0x13d4277870e9887 0x13d42778abc988b) (w 0x2ef62058bbc988f 0x2f2648580211791 0x232a619cc330f01 0x118421e4c498a36))) (q (q (w 0x4644c14c4b8826 0x267e343899e989b 0x49a627c27b1899 0x31460f18afb95f6) (w 0xacc48e81b9020e 0x35450a4c5384f6 0x315e2df860898ab 0xada62cc3df0d09)) (q (w 0x128c2934c5b83ae 0x317e255852698bb 0x31860c1817f052d 0x21fa631c9190a55) (w 0x16fc3c84c65830e 0x3ec0114c678946 0xd3c60e4c6981f2 0x2e2c0a44c1d868e)))))) (q (q (q (q (q (w 0x3cc18c4c6b853a 0x31be55f852898db 0x104c4af4c718c12 0xffc196838292bf) (w 0x31d631d865098e7 0x31de1a3851908a5 0x27564ea833b06fd 0xe7a634c0f318d1)) (q (w 0x8e0118319098e 0x31ca63cc75515ad 0x16e42a44c7380fa 0xe0401c83788a93) (w 0x31f619d837898f7 0x6ea63fc72b0619 0x271418c4c81857e 0x279408c84571426))) (q (q (w 0x119c4af84131902 0x3cc21f495f8376 0x320e6408c4e9427 0x149c4c3c9870849) (w 0x3fc26e865e990b 0x83414c822b003a 0x106428c8aa7036a 0x444f284590c36)) (q (w 0xadc0eb80650032 0x320c3488119048e 0x166c0ec852104f6 0x6ec2338c810c66) (w 0x228c14c495f92be 0x3206115865e9147 0x28d4641c24d0bf1 0x2e244cf4c879572)))) (q (q (q (w 0x322615f86309713 0x257e0dd895f08ce 0x1f419683ff06f5 0x18e4507830c9917) (w 0x2d940ed8602941f 0x19aa646c7b50aa6 0xdea4bac52712ea 0x18e43354c8f8676)) (q (w 0x2d161818b449923 0x2ad2649c0f90531 0xfac45c88ab0c16 0xbac4be82df01aa) (w 0x98c2df82991582 0x20fc24488bb0946 0xafc13d88d31132 0x22e24bec06d00e2))) (q (q (w 0x128c5918ac107d6 0xa6406a80f91176 0x151440c82df05d6 0x234413185bf05da) (w 0x226441f897d0b36 0x22e615f827b11a6 0x314c17a8af115ad 0x9ec45c897d84c6)) (q (w 0x6ec46788d9057e 0x26c05848b992be 0x2b5e4e1816b0f7e 0x2f461a8a91188d) (w 0x2b5c40c80ff094a 0x2c8c1128b8b01aa 0x31045678ad50532 0x1a1c45d88db04c6))))) (q (q (q (q (w 0x20fc0ec89ff0912 0x9ec46788d31132 0x1a445c81bb057e 0x1cc3fd806d00e2) (w 0x8ac56a4ad792be 0x1a1c3218c410cb6 0x2d943ce872e95e3 0xadc17a81b9061a)) (q (w 0x2c8e15f827b15b6 0x4540878acf0f7d 0x234413185dd1646 0x2bc446d88cf0b36) (w 0x2c8e4af81d90376 0x22e45918ad712f9 0x6ee0dd82bf04f6 0xc3245cc3d90bf5))) (q (q (w 0x1bac0cb4237846e 0x2b5e5f7852a92fb 0x15e2591c0510685 0x2b5c5f7c3c9078a) (w 0xc8c072842a95af 0x162c2c2858c986b 0xe5427145858cc6 0xcbc0da44e389d2)) (q (w 0x314e1fb853e89d3 0x18e449d4c958a1a 0x1a343184c978bba 0x326e34586309933) (w 0x263a64ec3dd06b1 0x2c4a4c7c5bf0c72 0x13342214c9f869a 0x2d3e02c8b4e9943)))) (q (q (q (w 0x112a651c4db101d 0x75a652c52712e6 0x329e032824b0b12 0x17e2654c05b0ef1) (w 0x18222c0c3df0b02 0xfcc5604cab87e6 0x17743384cad84ce 0x32c655f852c995f)) (q (w 0x13ac4d04cb38c0e 0x13a619884e8996b 0xc9a65bc3e906f9 0x197a65ccae90e72) (w 0x18fc4df4cbb8b9e 0x19c433783cd0bca 0x32f649989530892 0x2662c580990b19))) (q (q (w 0x32fe2ca85470ad1 0x1de25aec24d16b9 0x115a660c10f022a 0x3bc3bc4cc38826) (w 0x11b42748442998b 0x331e0ea8b0889d3 0x2df613d8b7d15b5 0x149a664c06103ad)) (q (w 0x151c04c4a5d94ba 0x178c3354ccb8b2a 0x25fe4bf8578999b 0xd341bc4ccf889e) (w 0x104c21d4cd188ce 0x33562d0848899a7 0x168466bc4670c65 0x2cbe2338b2e99b3))))))) (q (q (q (q (q (q (w 0x336e234832f0875 0x2aa649989f91551 0x109a66ec4cd0cc1 0x45415b49df93be) (w 0x119408d89f699bf 0x154a4fbc27b164a 0x3d46624ce18a8a 0x338e2078ca4998b)) (q (w 0x11ee23a847b0849 0x1c62672c5470c49 0xfc21e4c0d981a 0x1b840914ce78876) (w 0x33ae2ed8cca99d3 0x110a566c4f31599 0x33be07b8ced8662 0x14e2678c16f0a71))) (q (q (w 0xd242c54cf38806 0xcbc21f4cf58bde 0xc541878a5a99ef 0x33ee11581b099f3) (w 0xdfa67ec5670881 0x136c32f4cff869a 0x31f663d8c7c9a03 0x1e5a676c4db19d9)) (q (w 0x1acc3cb4a85950a 0x34161a384569a07 0x2662683c46108a9 0x1a1c55c499988ca) (w 0x342e2cd862c9a13 0x343621e83b7087d 0xc32687c5171a0d 0x1a2c3164d1184c2)))) (q (q (q (w 0x34562d0862c9a27 0x18b268bc7350f2d 0x132c2214d198b2a 0x3476359828e9a37) (w 0x115268fc16f0a7d 0x2792690c45300c6 0x175a691c4610826 0x119c3164d258772)) (q (w 0x104c2308d209a4f 0x34ae03084569a53 0x34b62a8892b0c01 0x109a697c16d0a75) (w 0x34c6187831301ce 0x14da699c4eb0a6d 0x320c3404d358a1a 0x34de64a8c838cfa))) (q (q (w 0x34e6209845f173d 0x7ce14c81f30539 0x2682690c61b1a41 0x14e269dc50908c6) (w 0xcbc2214d3d87fa 0x350620b843c9a7f 0x33da6a1c22d0bb1 0x151c2b64d45882e)) (q (w 0x352667487709a8f 0x124a6a5c50d0a71 0x19626a6c5010c92 0xec41da843b0c36) (w 0x353e0b685388763 0x143c68f4d5189a6 0x354e23386309a3f 0x18126aac2630c0d))))) (q (q (q (q (w 0x25dc3384d578f6a 0x356e19783789ab3 0xdea6aec3490701 0x73c0fc4d5f87ae) (w 0x358e1a8858a9ac3 0x2a1a669c32f19a5 0x106422a4a878832 0x15b467d85689acb)) (q (w 0x7e26b3c61f19f7 0xc1c15d4d69839a 0x18c634386309ad7 0x10ea6b6c3070565) (w 0x73415b4d6f899a 0x35ce27585389ae3 0x2ed618a83111769 0x6c26bac6f10385))) (q (q (w 0x6945264d778452 0xaf450a4a4d857a 0x10de21b856c9af3 0x167c6bdc07f03f1) (w 0x35fe03e837a9afb 0x7400b80210f15 0xc045d04d81918a 0x2e8612285fa8603)) (q (w 0x9f60d2827d052d 0x360e1d68475071d 0x24da6c2c46b0c59 0x6c26c3c4a30c72) (w 0x8ec0e04d898082 0x25a26c5c5790afa 0x151c4c549698582 0x2dde1fc8b769b1b)))) (q (q (q (w 0x9ec15f80f90535 0x364631c89749b1f 0x30ec10c4d938946 0x105c07986aa9b2b) (w 0xfdc1fe801c9b2f 0x366e30d865e9b33 0x1ec0cf826b03ed 0x36362cc8d8c80f7)) (q (w 0x17e24cec4cb1339 0xd126cec24f07ca 0x13cc5084d9f878a 0x1d4638787509423) (w 0x10246d0c4a31949 0x1b8462a81229b47 0x369627989210ee2 0x26dc4154da7857e))) (q (q (w 0x257e41f895f08ce 0x1d263a487e90cdd 0x2a9c115865f0c6e 0x2f2c24a84a310b6) (w 0xbf450a821901aa 0x41c56d824705ea 0x5ec41d84091b4e 0xafc0be885102ea)) (q (w 0x98c5d34da789e6 0x2d943d187011b53 0x169c425882b0bba 0x257c6d384890b36) (w 0x257e15f884702f2 0x91c17e8aab0431 0x21440ba810715b6 0x11b421e4da7857e)))))) (q (q (q (q (q (w 0xafc66a895e9b57 0x20ec6d38da49b5b 0x257e15f895f1b5a 0x1d626d2c33d089d) (w 0x2df45678299018a 0x369e15f827b15b6 0x1d624afc95f0375 0x9ec14c80c5022a)) (q (w 0x2bc26d6cacf057e 0x214414b89eb033a 0x36be15f827b02ea 0x15245bdc2d316f5) (w 0x72c0e682190eb2 0x9ec4288175033a 0x36ce2378c989b63 0x20ac15f895f1086))) (q (q (w 0x217c6d682b71b62 0xa5c56782991b5e 0x257e15f827b0606 0x257c617c1ab185d) (w 0x21440ba8303052e 0x257e6d382bf04f6 0x36c26d3c46f1935 0x9846184daf834a)) (q (w 0x5d46174c3180e6 0x91c13d829710a2 0x5d66d68adb057e 0x16fc1868d1717a9) (w 0x216c0ba884704c6 0x36bc41582f512be 0xa645678297056e 0x2b6c15f824704f6)))) (q (q (q (w 0x3ec42a41759b5a 0x215608d89c0852f 0xae20bac17510ad 0x2cb24afc1c50606) (w 0x266c22549c183a6 0x2cb603981289337 0x1d625eac6230535 0x1d6600b801d0042)) (q (w 0x33da617c1ab15b9 0x289a68bc41308be 0x151c6004dad8c3e 0x2dfe5bf857a9803) (w 0x36be342861b08b5 0x1d626d8c4651935 0x1d6642885130a32 0x18ba428c4eb15c9))) (q (q (w 0x1f4c37c4db58d16 0x18e42798ae48fa7 0x2b94675884a9b6f 0x13cc335484b8cd6) (w 0x128c4a84db98c72 0x5d4173882e92a3 0x36f619784409b77 0x15a26dfc3b50705)) (q (w 0xb043194dc1876a 0xefc11685d69b87 0x371e2508bd29b8b 0x372616085a70c5d) (w 0x1d8c31b89c90849 0x1d7c38987190f7a 0x10240be817b01ce 0x5d44178dbb10b6))))) (q (q (q (q (w 0x5d43af882e9b97 0x1c5c57c8ba68ebf 0x2e4a6e6c2630ebe 0x2a2429580750d7e) (w 0x1b7c3c4863d0252 0xa3c38987190f7a 0x24002817b01ce 0x213c419817d02ee)) (q (w 0x13cc0ba882f0812 0x1a344218dcd10be 0x372c6dd885b0d0e 0x1a346c2400590ae) (w 0x216c002883b0013 0x2a0441d46bf9b76 0x186c2204d85800a 0x35440584db1a02))) (q (q (w 0xa3c18f85bd05ca 0x5dc0bd85570aa6 0x1acc0ba882f02fa 0x202e3c189290f1a) (w 0x20ea6e5c33d149d 0x7726e6c00508da 0x112c415811d04c6 0x212c3068dc3051e)) (q (w 0x1c04359893312a6 0x5ec0bc878d0f02 0x13cc0ba882f02ee 0x216c6c2868710be) (w 0x373435f88431b76 0x37466e1882a9b9f 0xa3c2ab80d514c5 0x2b2c37c89d71252)))) (q (q (q (w 0x5e44058527092a 0x20bc0be817702f6 0x1e9c301417d82ea 0xfac1d2863d0cca) (w 0x14ac293884b061a 0x373c4a987310f76 0x211c37b8af90e02 0x20ac131817d174e)) (q (w 0x20cc1008dcd1b86 0x13cc002883b109e 0x216c6c2868710be 0x80635f88431b76) (w 0x802332c9930df1 0x11b40be46bf8b42 0x20ec35f884709e6 0x202e6dd885b000a))) (q (q (w 0x13ac419c3071a11 0x202c42f846d02fa 0x1441d8dbb10b6 0x19920bec6bf108e) (w 0x5e43fb8acb01aa 0x20bc423817702f6 0x210c346846b02ea 0x36ec42d86bf02fa)) (q (w 0x802002c0051076 0x1441541758b4e 0x143c29d400582ea 0x5de1348aae82eb) (w 0x12ea0bcc3d70a81 0x1834527417b874a 0x2b620becc03078a 0xfa429542018502)))))))) (q (q (q (q (q (q (q (w 0x1600288568ccb 0x1afe22787991335 0x2f923ccc9d90849 0x20fc69c81190eb2) (w 0x1d666dd885b000a 0x202e38b8af91b51 0x1441f84671ba2 0x16405882b0b4e)) (q (w 0x143ac875f1075 0x1d663238a60800b 0x215a3afc98915c9 0xefc6a14005800a) (w 0x20ae15f8b7c9017 0x334a417c4131a0d 0x104c687483b88be 0xec61d983b0907f))) (q (q (w 0x1f32421c5ad1b05 0x190c5c447cd88d2 0x1e9e2d687a6908f 0x9be137820704e1) (w 0x40608080130209 0x1722082c687108d 0x12b44914271874a 0x211e15f89f68b93)) (q (w 0x212e43b80811009 0x213e43b80791161 0xe3a42bc0c51621 0x296a42dc4970942) (w 0x3745d9485f8a8a 0x186c67e4923800a 0x136c32e866117f2 0x84621499381f2)))) (q (q (q (w 0x8ac692844093b3 0x19745fc86610c36 0x54a4fbc4db01f2 0x2abe3308a5b9b8a) (w 0x782588c195051d 0x32e25bec1bf00da 0x1a2451a4b89800a 0x2ece160862e974f)) (q (w 0x1914621c4c90cb9 0x334e2a486249973 0x155a67ec3b90cc1 0x2482681c28f1a06) (w 0x341e0918947928e 0x19ac35285e51405 0xa3c307827704ea 0x343e00285c30a9e))) (q (q (w 0x1892603c8ef180d 0x2fc5f14d438c86 0x360e0028129024e 0x28da6c2c1090895) (w 0x24842248109067e 0x17042a84a37800a 0x31b607d8c6c9b53 0x31b4220835d0879)) (q (w 0x36ee20c845a86bb 0x2e241c7849d0845 0x108a6e6c0050d52 0x24d44c284ad1546) (w 0x108c0188a389547 0x28e60028985084a 0x1a126e7c6730c49 0x16dc5864dd18be2))))) (q (q (q (q (w 0x5e429d4b0d8b26 0x28d63438a3482f3 0x128c29289731241 0x375626a865e9ba7) (w 0x35ba666c60d1999 0x24a433a445d88ba 0x1e9a6ecc6b31baf 0x87e3008607043e)) (q (w 0x11626edc97715c9 0x19c26eec06100ca 0xd345874af795ee 0x35fe1988d7e9bbf) (w 0x323e0088077191d 0x378631e84f70cd5 0x26fa6f1c7470689 0x379600284f709f2))) (q (q (w 0x379e20083fb002d 0x11026f4c68917cd 0xe942934deb8c3e 0x1458f4ded8a56) (w 0x2ade0028ab6963f 0x3a574c00515d1 0x14455400f800a 0x1aa600286a89157)) (q (w 0x1a92548c0051521 0x1450146a5800a 0x1c36002870c9407 0x1ad2559c0051565) (w 0x1436446b5800a 0x81600282048d93 0x1b4a228c00508a1 0x1461646d3800a)))) (q (q (q (w 0x26fe00289be985b 0x308a168c00505a1 0x145324c23800a 0x2fde0028bf694cb) (w 0x2f8a2c1c0050b05 0x1465e4be3800a 0x32f62d18dc2800b 0x5ec6f7c7090eed)) (q (w 0x37c62cb8c0082f7 0x16326f9c6a51405 0x37d62a381cd0b32 0x302c1a682ab0b21) (w 0x233c0c7886a9817 0x166c6058b2e9bef 0x15142ee8b7e9817 0x1d457486ba9bf3))) (q (q (w 0xa3c588818f0d77 0x66435286ec9bf7 0x2acc37881c09bfb 0x380627c86709bff) (w 0x380e2d384671b85 0x2f2a702c4651931 0x11e43a84bcb89e6 0x1d464c2871108a2)) (q (w 0x381e27684971909 0x1f0a704c4f30ce1 0x238c0108017003a 0x3836354838e9c17) (w 0xc8405f804f078a 0x112449085250062 0x28bc3c484250846 0x1f9c3f487ed130a)))))) (q (q (q (q (q (w 0x1152707c4f30812 0x54a708c41b0226 0x33f20abc15102ae 0x63c1474cfd876e) (w 0x7ec01b81f49c27 0x39c06f88169c2b 0x18842cf858c9c2f 0x386e11681529c33)) (q (w 0x1c920e4c1810391 0xaf45534725840a 0x13c42768abc9c3b 0x29a60e28a689c3f) (w 0x388616082b9056a 0x20d615c8a691069 0x14e2534c9eb0d09 0xdea711c3bb076a))) (q (q (w 0xcc42218e25806a 0xa5e15e82969c4f 0x38a62da85bb0cb5 0x1ca2715c18f03c9) (w 0x228c14c86250196 0xd12394c5b90b76 0x2502716cabd0e76 0x9ec3124e2f8c72)) (q (w 0x38ce2ee898e9c63 0x26fa61fcc3f0afd 0x75c1594e358b8e 0x32de19e8cb69c6f) (w 0x33261598cc90569 0x38da542ca850aa5 0x325a71bc82b04f6 0x1cc0f14e3989e6)))) (q (q (q (w 0x210e35488429c77 0x378a71ec1bb1119 0xcf457a4de38d52 0x38fe2c98af58576) (w 0x39064838d011045 0x36262b58d890ad1 0x390e2dc85b5041a 0xc62722c4110e21)) (q (w 0x15aa723c03f018e 0x85c10988ef134a 0x18ca10bc5b90b6a 0x104c22e49a588de) (w 0x39264fe845488bb 0x272e49989531395 0x16ec17282e71c81 0x1df415b4e418b6a))) (q (q (w 0x46415c4e4b84f6 0xb6c171870c9c9b 0x2ada728c85b1c9f 0x1162729c27504ee) (w 0xbac4df4e558232 0x39660c681e49caf 0x194272dc1d904d9 0x2aec72ec63b093a)) (q (w 0x2c5e1838b169cbf 0x2d22726c2f51c99 0x2d262da85bb05ce 0x34aa730cab703bd) (w 0x1c343d64d2b80ca 0x39962f089be9cc7 0x399e2dc85b50ad5 0x299c734c69916c9))))) (q (q (q (q (w 0x27fc5a4888c9cd7 0x39b623788e29693 0x85a737c239137d 0x6417a81d71bf2) (w 0x1df40dc841f15b6 0x16ec13d8e4b0c4a 0x1a1c485839d0426 0x1a34471809911f2)) (q (w 0x1df62dc85b71692 0x1e240948a891bf5 0x1e8c3d086e10d66 0x1f6657287d90c1e) (w 0x12842138323146d 0x1fa47078985145e 0x22a42d587d90fce 0x42c08384091c0e))) (q (q (w 0x13cc0738d070212 0x2b443078ae48fb3 0x1d943ad86b312a6 0x399c18f8187084e) (w 0x39c3ec88ef0ad2 0x2314204877d111a 0x16d422284f30912 0x16e42db809911f2)) (q (w 0x1a3447186871216 0x335c46a477d9692 0x3904446477d8efa 0x2c0a6fdc77d057e) (w 0x149c4ba878d0c1e 0x2e4c2e08ac09c1f 0x125470784ef188a 0x6f432f8a030e1a)))) (q (q (q (w 0x39ac0c782db05c6 0x21d4721826311de 0x231415f82c1111a 0x23e42ee877d1bf6) (w 0x1a1c471890b0132 0x16ac2db85bb0d1a 0x2d2445485b90b6a 0x2d2429086910b57)) (q (w 0x3bc42a841e8efb 0x189414c87290912 0x8342a5827b1882 0x208c2dc839d0b76) (w 0xe762d5890705da 0x1e0c1868ac318b9 0x108c3b289850e6a 0x128c23388d50812))) (q (q (w 0xc7c1318489118a 0x23bc10b856910ea 0x241c2da85bb073a 0x18cc2dc85b70b56) (w 0x85e5a4868b11c6 0x85c1cec2e71119 0x39b43be85ab120e 0x241c1ce82bf0c66)) (q (w 0x98c71942178b56 0x27e43c98c8c873b 0x15143ea87db0fba 0x180c18589408b57) (w 0x27e43cf87af0fd6 0x16d631c85dd0b7e 0x16e610b85a710e9 0x16de2dd85b714f9))))))) (q (q (q (q (q (q (w 0x16fc2db8e391215 0x16e41318e29120e 0x1684477859b11f2 0x31c22dbc8d5042e) (w 0x310444645bb89d6 0x16e40ec820d05ce 0x16842db8687120e 0x3904462420d842e)) (q (w 0xbd471b888d0fb2 0x98c0ec821316c2 0x17742d088ef0b72 0x13cc10b859b11f2) (w 0x83646a820d1216 0x1a1c48382e71c79 0x111410b85a10b72 0x2d822dbc20d1aa6))) (q (q (w 0x4647268e4909d6 0x6ec4468e6b0372 0x2232394c44511de 0x1774394477d9c6e) (w 0x83423385b71216 0x23e42d085b904c6 0x26fa106c2170b36 0x238a2dbc5c30b82)) (q (w 0x238a394c20d1936 0x1df23ecc20d1932 0x241c71982e705ea 0x76410988f90fb2) (w 0x1ca448585b904c6 0x11bc47782170b36 0x85c2d0820d11c6 0x84e5198ae4841b)))) (q (q (q (w 0x16e617382bf1119 0x85c10686291c51 0x241c2dc820c842f 0x1cd45d1420d842e) (w 0x13d42f4866a842f 0x17a613b86d28b73 0x792394cab70af9 0x1d3212dc18b04b6)) (q (w 0x1d3620b8283021e 0x1df60c883230aad 0x28323ecc2f71835 0x3334224482388c6) (w 0x3043694855878a 0x2236203862490eb 0x1a92454c07307e9 0x1822462c12900e2))) (q (q (w 0x11d432848d584c6 0x12645c948e38c76 0x1aa2477c5270a56 0x2a4247cc1090216) (w 0x834481490780e2 0x240e1f589be841b 0x14aa485c63915c9 0x11a429c4a0d9726)) (q (w 0x29f61d286089467 0x280a371c1190dc5 0x2502561c2f905ee 0x10245514b499672) (w 0xdac1b085709837 0x15fe0dc857e98e3 0x2b94646c60b0af5 0xfac42d4c998bba))))) (q (q (q (q (w 0x8e411f857a9937 0x38a61f4837a9bf7 0x38de036810b0249 0xd14025805103c5) (w 0xf3c1e386069c73 0x37a62878de89c7b 0x1132720c6891571 0x390e47c86a90682)) (q (w 0x392e2e485c50c11 0x108a165c2cb04f1 0x1ef25ffc32117fe 0xcfc5f64e4d88f2) (w 0x1ef42d9838f146e 0x102472186a50596 0x3242165c9f91266 0x2fb627c8449079a))) (q (q (w 0x1c2638487770971 0x2e41f0809b06b1 0xe2c25c477786fa 0x39b616f8ab29ccf) (w 0x792456c4d51159 0x23e442d4e7180e6 0x113402881e09ce7 0x163a73ac10b00da)) (q (w 0x18dc3354e778372 0x2e2273dc65f1cf3 0x39fe0848e7d861e 0x2e22740c3a91711) (w 0x42c0948e838056 0xac0944e858212 0xf2c0158a4a9d0f 0x248423d844d024a)))) (q (q (q (w 0x102421284270752 0x3a264c1889288f7 0x224a745cab71595 0x9e2746c8851bd2) (w 0xf1429542798d4a 0x3a4603681269d1f 0x2d92749c2e710f1 0x367434241db83b6)) (q (w 0x3a5e1838e9582ce 0x37841a285750f79 0xd164a9838b08f2 0x32ba1c5cd751565) (w 0x216a5b4cc9916d2 0x8345b14d758d52 0x3a660ea858e96c7 0x3a6e31b8c150569))) (q (q (w 0xbe013802f03c9 0x3a762d985b10f79 0x3a7e1e283cd0c01 0x19bc1e6863d071d) (w 0x17943384ea18ce2 0x3a9604d80669d47 0x2aca753cde911e9 0x172a12ec25d04aa)) (q (w 0xb6c7304ea9875a 0xe147334eab85c6 0x109474084269ccf 0x11e4167874e9d03) (w 0x1d3e3078650859f 0x3ab60b383e50d09 0x29f2757c3ab0c11 0x35da53ec709075a)))))) (q (q (q (q (q (w 0x3ac62b78d778076 0x29f671e847514f9 0x3abe5c98eaf071d 0xaca759c2870f79) (w 0x1bb275ac1830302 0x15a275bc3270e7a 0x173c0d84eb98c32 0x86610682189d77)) (q (w 0x29223e5c20d0f95 0x8343e44a49841a 0x28ee1068a3a8f93 0x27aa1e9c20d07a5) (w 0x8345b849eb841a 0x5e106801696e3 0x8200ec20d0039 0x8345e84021841a))) (q (q (w 0x30761068c1c97a3 0x36526ccc20d1b31 0x8346f34d95841a 0x276610689d89bcf) (w 0x29a2710c20d1c41 0x8340e44a69841a 0x83610688348393 0x182241ac2211785)) (q (w 0x2f0e30085ed04aa 0xae275ec0170f89 0x6f40ef4ebf822a 0xe2e11c838a9d83) (w 0x175a761cb5d14d1 0x54c32f83bf1c36 0x843d543bf8c86 0xfdc6cc80171c37)))) (q (q (q (w 0xfdc5e44ec587fa 0x743e04ec787fa 0x65a764c0170042 0x11320cbc8b50442) (w 0x371c5254ecb867a 0x7475e4ecd861e 0xc1c1064ebd8042 0x3b3e3da8602841b)) (q (w 0x3b4600b80210ef1 0x362a769c3b50cb1 0x21c021404d809a 0x3b5e025844c9dab) (w 0x351a76cc08106f9 0x7470d4d478b32 0xb8c5014e1b802e 0x224276ec2db1db7))) (q (q (w 0xbb44074edf81ce 0x3b8e07388849dc3 0x155a772c1cd0bf1 0x173c32d4ee78a8a) (w 0x3b0e3218ec29dd3 0x175a775c16d0a79 0x54c32f80890116 0x37461848dd09ddb)) (q (w 0x3bbe34484d512e1 0x2f32778c2e3137d 0x38542c883e904a2 0x249e0e6859f124e) (w 0x2a325e6c1071305 0x21c0a94ef382da 0x9dc16d87509deb 0x109c19185451522))))) (q (q (q (q (w 0x4c410c4751930a 0x54c0a680891def 0x3bee0d28e1c9df3 0x3bf618182fd0431) (w 0x4a429580691c51 0x3bfe1398d6a9c53 0x1aa42a682cf0f79 0xb3e213828f1622)) (q (w 0x2960e380a500cd 0x11fa0e3c3b506f9 0x1474705447f8c76 0x1dbc2244f018a2a) (w 0xb3c0198e809e07 0xb3e2138425051e 0x37f2768c01d1da1 0x38326fec03305c6))) (q (q (w 0x3a1c51b4f058646 0x3c262f086069e0f 0x262a785c27b1ae1 0x167c786cd710c42) (w 0x23e41e2838e9e1f 0x3942958bc11bda 0xaca788c31109e6 0x1740b14f13839a)) (q (w 0x3c560e58ebe80bb 0x86278bc2d90431 0x4543e14f198c8e 0x3943544f1b821e) (w 0x17943364f1d81b6 0x38740ce8efc9e3f 0x26142a28bfe9e43 0x18f45724bff9252)))) (q (q (q (w 0x36345938df49e47 0x3bf454d82189e4b 0x3c9e2f286029537 0x6620e0c2390381) (w 0x2e220ccc28f0442 0xa3c1d480330a9a 0x2ab442c454d884e 0x22c2556c17f1062)) (q (w 0x522794c115021e 0xacc77e815b011a 0x56e08a810f0f8a 0x221c42685b516c9) (w 0x6e40e688891636 0x223c0b68aad02b6 0x26962d389a49e57 0x223a796cb270b19))) (q (q (w 0x354797ca15134a 0x3cce07088249e63 0x3547988a151109 0xc7c1be4f3589e6) (w 0x107c1cc85f89e6f 0x297a79cc6250d0a 0x2343ed8043132e 0x18dc3258a8b033e)) (q (w 0x10842a585491e72 0x10a52fc409088a 0xccc0d385711016 0x169c03f8a5f110e) (w 0x43c0e281cd0f8a 0x3c545568e890566 0xc1c68488910946 0x3cbc442888f1126)))))))))) (q (q (q (q (q (w 0x914112821894bf 0x169c03f8e1503f2 0xa0c3e28281055e 0x3cf655f86069e77) (w 0x1fd413383f31965 0x17e46ce8399148a 0x3cec4c089e9039a 0x297c30e86850bb6)) (q (w 0x342478a88910946 0x223c4498885060e 0x13ac5568f2f142a 0x291462a8a8c948b) (w 0x28e252fc0d51e6a 0x17ac3c180bf05be 0x10246c98c5d194a 0x2fe54e83410946))) (q (q (w 0x3292556c10b0d49 0x2fc4444f2f820e 0x167478640bf90fa 0x2a7419e8f2f017e) (w 0x1f1205fc4090946 0x114087816b1dea 0x12541f587f517ee 0x37b42958a891782)) (q (w 0x24cc3c080e5194a 0x35420481071242 0x9345934f0d90fa 0x35c470c82b91e5f) (w 0x112270cc1cd1e1e 0x1dbc3c489211e22 0x1e845b44f0f8812 0x38644448f0f0fda)))) (q (q (q (w 0x3cc444280bf1e1a 0x3154447866314be 0x2e2205fcc55151a 0x1ba412c81971c96) (w 0x2a4457482eb1566 0x108c16f8da30216 0x1e1c4c289350f6a 0x22442518c5d0f06)) (q (w 0x3942d38bb30d0e 0x1024798888501b6 0x223c449887d03b2 0x2fe52f80bf18aa) (w 0xae20cbc3a90e11 0x22c40e58f291e42 0x216450a80ef01ea 0x2b3425289868dd3))) (q (q (w 0x228c79449878812 0x27a478b4a5f84f6 0x6740638efd16c6 0x297c4518e1d01fe) (w 0x243442c827b0842 0x1ba450a882505da 0x26ee27589ba8dd3 0x374a4f4c4a31795)) (q (w 0xdf478d83e909e6 0xacc0f581e9134a 0x45477e8c050632 0x7a60ce827b020e) (w 0xacc31281c51e31 0x3bf418e87ab0636 0x31840ce81e9022a 0x285407780f515aa))))) (q (q (w 0x3c820f4c6e904f6 0x7a456d82b70302 0x192a0f4c6e904f6 0xc6c1598625038a) (w 0x45477e87b7063a 0x3bc13d8ad5033a 0xc1c75a41eb81ea 0x2dc20f5c1eb10c2)) (q (w 0x72c3db8ad5033a 0x3d40f582b70302 0x9ec0f48a1501de 0x269447341e98dd2) (w 0x3fa0f5c827130e 0x108450a80c5159e 0x52fc1e90dd2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,562167573797991605099480959979389916266540),(4,1139547610493493461),(7,1805979735667294212),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,4482939947130961613721524744781852),(23,1333091880732368901),(38,108209708004949294739423255),(41,84929621543246900267909127),(46,8191210140627507470471),(61,8560068465856640852101),(75,1067447680156934276),(76,9187550532977523703905),(82,7305698876042572267655),(84,113260906021007),(95,55616823179199250826690581),(96,1531274456545288211),(97,130869245464505973024653331),(128,116560313417877),(130,140204713124045),(144,238045743972360),(154,176478126571600),(155,122058341245070),(156,119858781192347),(171,1004423673719980172),(173,30575895177538552762039000010589372468),(186,9445881507354093748384),(187,7674633757517434462344),(188,9445746396616225054880),(189,20605184100368234344513846969725632540),(190,945892588104301574292467490895),(203,2515281263158786803703399991230492),(204,762659319474213650280250245124),(205,10773348927599370608644),(216,810742502202318980),(217,1026919682631073957),(218,1026915284316102788),(219,1026919682362613892),(221,1026920227353051177),(224,1324092927747874822),(225,1324114368627269638),(227,8744801638765108428936),(228,1040433780048076967),(235,1035923583082487942),(237,108202919603131817482592293),(244,6789217063576938405973),(245,41875732642829176591260320835526369300),(249,1049438230926401684),(256,137451705688221),(258,1806001728584532012),(262,9408668234492650209430),(265,38387896242240905932324934),(266,1026923531727184040),(267,11843381705805891362864),(268,102266259734690),(271,7464233776522707283905759834374210),(283,13209309965288424849455),(291,101167217893526),(301,1333121018059104264),(302,1783483730447704105),(311,11879645328),(312,14021128846212858519629),(316,19949416080169151068422148),(318,1031427131354554537),(331,959366238378991749),(357,4605244096116613686030880140575284350716788740),(359,37728802559536495684825740673371315235551763906566),(360,32038858743756181790359570),(362,124258908332187),(363,12950091770787864870978),(384,1148555356483788957),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,1459212463857246212),(403,1459221259950268420),(413,1026937276964839556),(417,1468220762757849094),(418,68628007662391953244709155911043006470),(428,1035945575865442438),(430,66498779337645340180627590),(453,32040297639337375192899590),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,4686036001307274756137),(463,119860593524899),(472,9445872495206566863053),(479,77078356079875578978869396),(489,8301953676907440742550),(527,981902380739747986),(539,70126147164367078200475797),(552,6896281739058667973788143892611076),(558,1139534415213011140),(573,56831393532348857358355310152226357268),(575,126035128804232467466305562),(580,136904768659640),(582,9371954918370892693659),(625,1135030266232471708),(628,75263749797764388233715860),(638,311992929939422362203222278210),(676,15436906723),(678,3791545928077335452654124609426299489769111558),(684,1603336998922854436),(703,1612380483202375750),(704,131407277514926),(705,207993875794555023565875363844),(706,9408961004756541432034),(707,3137893),(725,14056914439506230026281),(730,1616862093603823717),(731,269902968825080357342314709038),(732,14093884496543895789647),(733,8227734298966704652336),(740,14021056788617746849869),(741,13429788191944442740780),(746,138554371768492),(747,130307430383788),(748,138554371571884),(756,25994340330651076257693700),(758,13503584176538181550126),(763,139654017630414),(764,131407076245678),(765,139654017433774),(779,1927607717301207090),(792,1148557009912266936),(800,14352134411077055889466),(805,1148555905367113890),(806,1144052860663316666),(818,193528073035870),(826,107605761626495690282967060),(843,116558702215221),(844,2941225),(845,8560320698775009263749),(846,138552692867125),(847,153935184723973),(848,1585336894333083677),(849,126033542186047456325828627),(850,1823994134176776196),(851,7674624750317978394760),(852,1842008532686258180),(853,7748447747163028619411),(854,1153061709319880894),(855,3186971),(856,3579091735399373381661),(857,3547445),(858,1751958533056086060),(859,3579091736498750930966),(860,22884302868),(861,19948751844240868136501252),(862,3318025),(863,7748727289405614060789395989651478),(865,3318029),(866,3481873),(867,3547409),(868,1769972931565568044),(869,208915598762076),(870,18791702536),(871,3318037),(873,3173137230899041058820),(874,3318039),(877,12618144956902162473030),(879,3514649),(880,3547417),(881,123709958054101),(882,3318043),(883,3350811),(884,1116993874805727317),(885,3252517),(888,3252519),(890,3350823),(893,9371909852130196578344),(894,841875999259555773766445973557),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,137454121820307),(900,2515281263158786803703400460992540),(901,414377900465373204),(902,1842030525603495980),(903,14942340130748496445506),(904,1878068121400131634),(906,7748434238013413949587),(909,14056905428455328612372),(910,122060287959250),(912,3350845),(914,4649056922773817245740),(915,3350847),(916,487301963791058876397327476192998517260292),(922,3547457),(923,3252549),(925,3252551),(926,3318085),(929,3318087),(930,3318097),(932,38387896219722907459764274),(933,1945622115810689074),(934,14295474323),(935,1711436585126035507),(936,2556499644343821228872497408226830094690431195110457901062),(937,3318109),(938,3449113),(940,139103389237435),(942,187474115395632),(943,1616862093402497118),(945,3514709),(947,117108525678739),(949,12080873597),(951,3514711),(953,80273342496875),(955,4706088545150464891001834642219144),(956,756685010740740136),(958,13134536697925339521029),(959,1026900988382969956),(962,1711489362825265260),(964,3514721),(965,954843394345042004),(968,15385071001765033975876),(969,3449189),(970,3481957),(972,1391662868097286164),(974,3449191),(975,3481959),(979,307042076661112988414421516332),(981,1134987379439861884),(986,3481969),(987,1143994578694602878),(990,1860053722890649650),(991,963850593599782998),(992,1035908187637710950),(993,1008886589873487968),(994,810728206269186100),(995,657604719426961424),(996,1040435979876663446),(997,4422080338314117699579800034803847),(998,9335065928322052685958),(999,16912711733),(1000,136354073264332),(1001,1337628469735735332),(1003,12148048020),(1004,210015244632123),(1009,3137845),(1010,140754468700371),(1016,9445872497405791477908),(1019,9445872500154570547348),(1029,16913375373),(1034,138001058799764),(1041,1013430876867526816),(1045,136901949825159),(1047,1121518367436087446),(1049,140204713124062),(1050,732949363068038787095272431622),(1052,127008492937429),(1053,125908847091925),(1055,9408960992110882447510),(1057,269899643983874462136911577092),(1059,1121520016703266951),(1061,136348636086288),(1062,1035926878865449012),(1063,1116972981131706408),(1064,1720497661725851751),(1066,115465033918152339079438415),(1067,972895730300788883),(1069,123314344747336099095494722),(1071,13134545706772720951337),(1075,163284725137456),(1082,841827035181132546334219354116),(1087,486442088821719057),(1094,137454121533523),(1099,1914089222039158820),(1101,1391671665264181284),(1103,17114521813),(1105,101167217918085),(1107,1747442840008957956),(1108,101553310987325458780332041),(1109,262468981064678267941168398340),(1110,626466576951970530033482834068),(1112,136349240836228),(1114,15385147562959034818596),(1116,139654017458350),(1122,122414069709922598025052166),(1130,202317387923497),(1137,1711436585126060123),(1143,123323420671528301392281666),(1148,1842020080779714564),(1153,2150175605558518084890695901233196),(1155,14647012054641986838534),(1157,1720444885033345118),(1161,12618036870511105556559),(1162,9335178537559157022773),(1163,2892073),(1164,2892057),(1165,4612122919273994035222),(1166,104465954152598),(1167,1720444885033271358),(1168,1540282755446382614),(1169,1823994134915096582),(1170,1720444882952806462),(1171,911193691685916087042954035333),(1172,3416421),(1173,3023205),(1174,1265563178176659478),(1175,423386198426435592),(1176,9408812373322977894598),(1177,3383639),(1178,3416445),(1179,4612235516962065334364),(1180,4612235513113774637133),(1181,4686022494357153366064),(1182,131401304367238),(1183,1071984270166614182),(1184,1720444884832018494),(1185,486442092244607024),(1186,1153061708313116883),(1187,1265563178176782358),(1188,1013432525396541492),(1189,4686022493256701829161),(1190,1130524467246309524),(1191,1148557009912430812),(1192,12544348973408069525524),(1193,3383679),(1194,3137917),(1195,815249400431542409),(1196,815239504021577868),(1197,123709488226454),(1198,972894631594459269),(1199,101166815191190),(1200,4612235516961729675312),(1201,4612235518062315143248),(1202,1612349146651205702),(1203,119309091897396),(1204,140754200232105),(1205,2810197),(1206,1535779155818987590),(1207,138553498271797),(1208,140754603188444),(1209,2892119),(1210,4686022494356415168604),(1211,210562987049040),(1212,1148557009912398040),(1213,8265114191818946035808),(1214,14646949005897947717636),(1215,1544795152240623686),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1219,4685909891720541347860),(1220,3137895),(1221,1044962122311188649),(1222,1044962122311327910),(1223,4686036005155565453360),(1224,176478126587984),(1225,9445872502353392214173),(1226,1040450275608510614),(1227,3449173),(1228,1121520016703504534),(1229,115465033918161135642271766),(1230,1013428677710069965),(1231,140204713124076),(1232,122060287959175),(1233,140202229817479),(1234,136904298660009),(1235,3137857),(1236,140204712927452),(1237,990910679573176468),(1238,139104999932013),(1239,111234163051921926785728560),(1240,945882303675396962261567692846),(1241,3137905),(1242,3023207),(1243,136903694680233),(1244,959375034605666356),(1245,1148555356684542047),(1246,226505905651792),(1247,262470492037476332793191841836),(1248,1071984270167023791),(1249,101167217746067),(1250,117110337872019),(1251,968383332164452484),(1252,140754468946013),(1253,15237582613719651237950),(1254,1657385142790258733),(1255,21476401200),(1256,9335025395928627650708),(1257,140754200363233),(1258,70126110225840184721735812),(1259,3416373),(1260,981897982156251301),(1261,1535756613347213332),(1262,25692699239112873404039188),(1263,32644723813297375276466196),(1264,30528992889958886600376340),(1265,3579082728199984545812),(1266,118761685926023),(1267,139648446742581),(1268,38388006895679902000332820),(1269,140200551743650),(1270,25703202864),(1271,1148557009912398008),(1272,972895730301034646),(1273,1044936279962443912),(1274,140754468700269),(1275,9445872501803636400285),(1276,3383655),(1277,1720444883154198590),(1278,116010826121366),(1279,140754200363189),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,140204712927445),(1283,1612349146651058246),(1284,1040432680804884615),(1285,1153060609606819997),(1286,123323420585954960468557890),(1287,572025879065509936),(1288,115465033918153988346724374),(1289,7969952822025031950483),(1290,12349513876),(1291,1017935026519163058),(1292,139654889193525),(1293,972894631258988692),(1294,9482770505089715798069),(1295,9482765988852080984242),(1296,2793769),(1297,2629929),(1298,628941247698974383220416757902),(1299,1044961022799683748),(1300,1715922041267961924),(1301,136904768684213),(1302,136904768659637),(1303,3449175),(1304,3137879),(1305,8302034753247149424800),(1306,1148557009912447198),(1307,3813571725788028250200155760373684982306095108),(1308,567611759361722721014427772198918992052230),(1309,9298203974172413624516),(1310,76171071437359852419358856),(1311,3449129),(1312,3023145),(1313,1661854653530554404),(1314,3732381838260985040165008965279796),(1315,235851754487888),(1316,76170886956420413016080517),(1317,262473514794756239832709087236),(1318,125906229469332),(1319,12618144956902162448454),(1320,139102919516317),(1321,9335097462319832735940),(1322,4685909894469455069254),(1323,62871706505693199774892168),(1324,2629913),(1325,8744783632610385698964),(1326,4686022487209388245054),(1327,6789217063576535752789),(1328,137454121795771),(1329,990910679572709445),(1330,37480611379034499618013212),(1331,10920927384338698674214),(1332,9408965508355497230498),(1333,101167217746053),(1334,226505905651804),(1335,188572754493532),(1336,3579091739247999860806),(1337,117658214178902),(1338,1139534965237235890),(1339,12544222866021097578525),(1340,202326045212720),(1341,1661854653530554376),(1342,7464233775313633912863685140152348),(1343,1153058409375523029),(1344,140754200363221),(1345,153934379532305),(1346,32644723813277031559643172),(1347,120411020517526),(1348,193520556818449),(1349,1711436586065633372),(1350,98966516178965),(1351,8560262142083107954821),(1352,1787965337157812228),(1353,12581251468754743345222),(1354,34088081866772),(1355,1531274456545517588),(1356,1157565308677652533),(1357,67101803230257777208434838),(1358,4686035998007800537158),(1359,1144051206965936180),(1360,18791718932),(1361,15385147574503101579341),(1362,7969930302377627287687),(1363,12349513892),(1364,15237506057473788264470),(1365,125906430894253),(1366,14942254549157745410052),(1367,77380587534779236272545940),(1368,98967321813032),(1369,1783483730447679532),(1370,37783433354950489835978772),(1371,2150190453584585897409895756611588),(1372,1153061709319749822),(1373,1459212464192790532),(1374,14610298737421724516418),(1375,3023201),(1376,486442092244631600),(1377,1819524075560099884),(1378,9482747975546707083364),(1379,9224371956933029675165),(1380,1148538865957093533),(1381,1333121018595975206),(1382,12987079838376353505309),(1383,16711590021),(1384,1387155418031472676),(1385,8707655931444088512657),(1386,16711590052),(1387,13209454080476299665487),(1388,1126004372998078621),(1389,136901949825174),(1390,9335097462319832473764),(1391,1531332180906229780),(1392,841869352861222924863956205588),(1393,1720444882952634419),(1394,1720444884832018526),(1395,1265558230038773780),(1396,1751936540138848260),(1397,8191210140627708854419),(1398,8301827546427839053960),(1399,16711589925),(1400,9408979025202096021672),(1401,101167217917973),(1402,103370500236973927715029079),(1403,4685968442363652587568),(1404,3481897),(1405,19931512840),(1406,4686036005155095838768),(1407,140204511707358),(1408,2941269),(1409,1950105371452784676),(1410,1153058408905744568),(1411,140204444131478),(1412,1121523316177813670),(1413,8117346603139205333137),(1414,631419243840446821342454792354),(1415,1013430327178879174),(1416,11363649242107861958661),(1417,118761685827731),(1418,3468402264857574031380),(1419,140754603163873),(1420,136904567357624),(1421,136904567431352),(1422,33249260460539738727956502),(1423,314470321470415540720478142508),(1424,1535784104359411750),(1425,1468220762757849127),(1426,109413756452999),(1427,139654017376430),(1428,130307430383781),(1429,4058770141607283441712),(1430,153934379515921),(1431,136904701567160),(1432,136904701649080),(1433,4058770141607283261478),(1434,69521019982594984262156422),(1435,196270208417840),(1436,1612356293946564678),(1437,9445872500154570481824),(1438,9445746394417134698656),(1439,77379554463061318959366301),(1440,77379554476576516559077533),(1441,1121523316177961144),(1442,127005942497455),(1443,1540347076876484630),(1444,115465624213971494951764030),(1445,1035944471051493460),(1446,1035945576267300947),(1447,1044962122310688903),(1448,124806919266468),(1449,4686036004055449993264),(1450,9408852906269715513494),(1451,8191210148874247389329),(1452,9150521906049991196817),(1453,1153061709118161007),(1454,131403989008559),(1455,9445881522744840306863),(1456,572017632124321840),(1457,76473819184912146277613718),(1458,1612349146651205670),(1459,9408852906269715611798),(1460,115465624470698665555320926),(1461,8117540287063797440669),(1462,1657394489109307440),(1463,101167016493119),(1465,139104060407931),(1466,9335025395928627847325),(1467,1071978770998018193),(1468,6494006103054195196039),(1469,8338788611661828890771),(1470,1333122117302255623),(1471,38387453520385336395939878),(1472,9335065929974743187604),(1473,1720444885033402430),(1474,138553901416550),(1475,77380587570812985120686244),(1477,125355601207437),(1478,16711876777),(1479,202326179414064),(1480,1148536666665402575),(1481,15053020599039849799746),(1482,123314455468337336381194306),(1483,64079746868077093224218708),(1484,1657385142790520909),(1485,1130522268155822230),(1486,153933574111237),(1487,1139529467276443853),(1488,139654017433777),(1489,15938558890169411821616),(1490,24696938544),(1491,1148557009174143198),(1492,8117540287063797440645),(1493,3023129),(1494,118209647976595),(1495,136354408882380),(1496,16644276349),(1497,140754200363177),(1498,196821105041475),(1499,1612358492500041798),(1500,4686035998008270356542),(1501,572010485097603134),(1502,1531277205727518788),(1503,193520556802127),(1504,1585336894333083733),(1505,911234490275600572310266429481),(1506,1153061709319692478),(1507,140754467790941),(1508,1144034165945630846),(1510,140200082030615),(1511,7674638256169058181253),(1512,65893984233300869403254917),(1513,193520556802125),(1514,950360688592978068),(1515,968383331761438748),(1516,195729983045699),(1517,1585335794821406800),(1518,9150557956290641444996),(1519,15385147562958699274317),(1520,972895730905170070),(1521,3099395315889445421062),(1522,122060220833942),(1523,140754603188446),(1524,195720251220004),(1525,153937332477957),(1526,115465033918169381509677135),(1527,1612345298024800335),(1528,1837514832556367876),(1529,1135029716073300092),(1530,1603340847884836932),(1531,20605184100368234123130393486312914948),(1532,9445872497403442266260),(1533,210015244607582),(1534,210015244501051),(1535,15385048483766427336781),(1536,1071984270167023831),(1537,14094897809210108289103),(1538,108312969494662),(1539,1026940575633997924),(1540,1333121018260430853),(1541,1121527164602867925),(1542,20736819220),(1543,1265537886321950728),(1544,1265537886321934344),(1545,216195324518236168),(1546,1720480069539807326),(1547,118210252128422),(1548,972895727079120967),(1549,15385147574503235821645),(1550,8043748802220791185540),(1551,12064648055249806393410),(1552,1139515171880190109),(1553,1819512527466668073),(1554,981902380337037398),(1555,1445725307562344510),(1556,14758836480121525108782),(1557,127243943974902352740499493),(1558,63473212927221098099327446318045315116),(1559,9335097462319832539309),(1560,34087612088337),(1561,1589840494832894014),(1562,1531279404817883141),(1563,1139547059999326365),(1564,238049972002821),(1565,139104060407995),(1566,1720506457818873950),(1567,886432171481282684980134993958),(1568,1121521663688933544),(1569,1153060609606770845),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,1004420928631717972),(1573,1121517267924459668),(1574,140202162454706),(1575,140202162454709),(1576,216195324652470280),(1577,9445746397715736682656),(1579,1657393389127729200),(1580,9408965499558397796542),(1581,69520023831396705119682694),(1582,1585335794821480533),(1583,1585335794821480477),(1584,12349513891),(1585,154487894032464),(1586,743153318653927441),(1587,15385147562959034818628),(1588,959366236432547868),(1589,564555368375268550273622294676),(1590,7859209291242790887558),(1591,1661881595122647120),(1592,1062975419496824969),(1593,1044953874564259973),(1594,1711436585126035547),(1595,118761685926095),(1596,18858098736),(1597,1044953874766020741),(1598,70126110225840185393381574),(1599,27649359920),(1600,1139548159443574949),(1601,9445881521098660233422),(1602,3579091739247865643028),(1603,9445881522747927675086),(1604,140754200232117),(1605,972890232742617221),(1606,1612356293946564646),(1607,564565947730748943468252504199),(1608,1720444885033402462),(1609,959367887847833757),(1610,1153045214162182304),(1611,4686036004056188305456),(1612,14094924830806597419046),(1613,123314344747336099095519298),(1614,1035950524204638342),(1615,127008090284179),(1616,9335065929974743072916),(1617,9335047913923944972316),(1618,3579091739247999860758),(1619,131404995559591),(1620,7342560826347343609896),(1621,1657384043010195473),(1622,59380138213393),(1623,1720444883556876350),(1624,202866405638224),(1625,495449291499372592),(1626,118761685311583),(1627,1044942874816946247),(1628,140754468692125),(1629,1139548160047939757),(1630,136904567357609),(1631,1121526065091354820),(1632,92369111253032),(1633,972895731307823254),(1634,6678478045741919027240),(1635,1121523316177813639),(1636,8486358059002610696360),(1637,1121527164602982497),(1638,1720444882952806479),(1639,33249260510085932839911446),(1640,9187523510828929777860),(1641,1126026365982359730),(1642,136904567333048),(1643,136904768676024),(1644,136904567349432),(1645,1031448024491663570),(1646,1153060608667295957),(1647,101167016493191),(1648,1603340847884836900),(1649,3579091739248268337174),(1650,1126026915805282482),(1651,990910679573217413),(1652,29058318356),(1653,1121523316177100897),(1654,9335025395925070807173),(1655,990910679572783237),(1656,8302034753247350751377),(1657,8302034753247350358161),(1658,1148545463832297679),(1659,1031443076219551892),(1660,1603336997177827369),(1661,70126147164355531113824388),(1662,140754468577477),(1663,8560329700476840345736),(1664,1139548160517644445),(1665,30528992813381748808515604),(1666,972895731106570390),(1667,423386199433068564),(1668,1148557009912316094),(1669,140754200355032),(1670,972894631594926228),(1671,34896786078917436165541591087193280535101471506436),(1672,175926021529617),(1673,1148554809748234456),(1674,140754200338648),(1675,125908511531156),(1676,1153058409308528856),(1677,8302007727800557535380),(1678,1950087779065298964),(1679,9445881507353825247377),(1680,1130525566757953671),(1681,136903627808903),(1682,130307430326444),(1683,140754200363223),(1684,1121518367436087431),(1685,972895731106242695),(1686,4058770140507771895876),(1687,9445746397716005191837),(1688,186922681524277),(1689,9445746396616225063007),(1690,9445746396616225063119),(1691,633902378359523121837268205728),(1692,139102651064525),(1693,15101255815),(1694,8302034753247350726816),(1695,1031445275444158612),(1696,990910679572709523),(1697,1148557008368713906),(1698,1031443076219043987),(1699,1040457421158686884),(1700,23018520596),(1701,8302025743848535875744),(1702,9408852908469007302810),(1703,8302034753247350751389),(1704,8302034751047790600349),(1705,140754200223928),(1706,202317522141225),(1707,1914090322020401200),(1708,4685968444013859700798),(1709,8560320693277451485382),(1710,8560329700476370673800),(1711,8228220748206714683528),(1712,70126220762165797121491079),(1713,1071984270166999175),(1714,999919528296767638),(1715,70126147096801536703266948),(1716,8560329682881567031432),(1717,140199679279254),(1718,140200082030758),(1719,9335065929974743187652),(1720,1040432680939102358),(1721,8302025743848535490655),(1722,2150175606465360032561454028734468),(1723,98967322140813),(1724,12148088980),(1725,8560118005452542083205),(1726,8523224517305122979973),(1727,7969952820925654245509),(1728,981901280825409620),(1729,10330555025432120459270),(1730,1540282755446358035),(1731,4686036004055785652309),(1732,71335183677961894102401192),(1733,108209708004949294739423238),(1734,127008962560169),(1735,1121513417351659677),(1736,4686036005155297280092),(1737,4686036005155297280085),(1738,9335115471767049961634),(1739,959366236768223379),(1740,123709689569415),(1741,139104060408019),(1742,16040902799),(1743,1468229559052197894),(1744,37782510954693660796141590),(1746,1540340480276619286),(1747,140204444491960),(1748,1603336999258398788),(1749,1121517267790217364),(1750,1044961021927252132),(1751,77077802650529023699435670),(1752,1148554809278390456),(1753,139104932864184),(1754,1148554809748234424),(1755,14093884498193163231319),(1756,14093884498193632993367),(1757,999919528229519510),(1758,1031445275242807444),(1759,8744801644812892143752),(1760,8560320698774741164228),(1761,136904768684201),(1762,15906668685),(1763,193520556744781),(1764,17181909161),(1765,12618469232568678670418),(1766,3791296842547965798877896812522907600360095748),(1767,9482775003198496850098),(1768,1148555359436914863),(1770,1139548160517742749),(1771,126041880375618785197236244),(1772,130881605044285370578313236),(1773,4686022490508124471376),(1774,999917878961823879),(1775,1040455223679320279),(1776,1720444884026613847),(1777,30830486412040401280090116),(1778,2576128491667288936085707345477676),(1779,1013429776952729733),(1780,17114833121),(1781,1022438075987951764),(1782,193520556818509),(1783,12876304794493026664514),(1784,130857387729111),(1785,262463237744553761983627837444),(1786,130857387729065),(1787,8412679160296561352741),(1788,4685936921015491215398),(1789,1612345298024652847),(1790,247608864262673337835715706886),(1791,32038674249289998237229062),(1792,14093884489945752133694),(1793,16711868585),(1794,1139547610023649464),(1795,3579078225700204462100),(1796,14093884489946423287870),(1797,1008926177124515936),(1798,262470492037476332790507159556),(1799,314470019017617731374547378212),(1800,122060287959187),(1801,11363649242107862130708),(1802,8560118009301034123397),(1803,116558701961237),(1804,1144041311294529686),(1805,1135026966690889852),(1807,119687567288493311217205314),(1808,9187334327205899813014),(1809,8744770122914773704864),(1810,7969930297429825069189),(1811,8117540287063663362181),(1812,871594420434165997898608394260),(1813,10920927384338698674184),(1814,262474119257666047147430658054),(1815,1720444885033345086),(1816,137454121795765),(1817,4686036001307274756144),(1818,2535571103424878000936832075251758),(1819,1261055727171174407),(1820,98538375230493961503506473),(1821,1333091880732508177),(1822,202316515500080),(1823,6937173413731375992848760355668055),(1824,1148557008301703358),(1825,1012738319093439253098075930628),(1826,15385134050510213890067),(1827,7342691439533838475398),(1828,8191327264456402321558),(1830,15237452008780970213426),(1831,224857241853998),(1832,262472608211103519599787155502),(1833,2150190453584401461496005454520324),(1834,122060287959238),(1835,309517049676330112222436474926),(1836,10920711208807335788549),(1837,97318457409577),(1838,1711436585126027349),(1839,940932357460450251106844975108),(1840,402911936794586905668454704529741002719236),(1841,1652879341253935148),(1842,2251609940426824538008949281472556),(1843,12839492374438441771036),(1844,1337629569381605414),(1845,33249260523574189116170278),(1846,1783494179029368876),(1847,2150158270771006118244577152696359),(1848,1333091880732491793),(1849,2150175606465433851069546549665796),(1850,103374078441400680801665031),(1851,1044962122311188519),(1852,1720513054888542302),(1853,115461750888668850079776862),(1854,3689691126247949647876),(1855,30226355566146061204504580),(1856,6896266878942124250284575321800708),(1857,30225949706249592599814150),(1858,693276648355379100007599890452),(1859,153936258564101),(1860,6789212564924643917876),(1861,402911936794673563889425295793762731180036),(1862,1139509670227738676),(1863,1585320401457242183),(1864,153934379532295),(1865,138549739823144),(1866,77078245408419437501218966),(1867,9408965503957450621078),(1868,1044962122311188615),(1869,115461676867482286417764446),(1870,227056332455986),(1871,202317387915335),(1872,8276168942867201469388755357417534),(1873,1720444882952634415),(1874,7305658333200229924999),(1875,1139536065150828644),(1876,13429788191944442880044),(1877,49183586034495471698888844787342000132),(1878,77078245372382394145046678),(1879,8276134274198908866357629110730800),(1880,71335072983970160288530573),(1881,15237560097920201957413),(1882,12752191651),(1883,1319609671501783044),(1884,1130533264413204676),(1885,76473302878739515617616004),(1886,981897982156111924),(1887,104465954029703),(1888,10920936388789107236900),(1889,631425892784817694420610941090),(1890,1135030815786934396),(1891,1144038015041675390),(1892,1035947774888738918),(1893,1540340479806816278),(1894,7139670654000441053934441030262788),(1895,233653603762224),(1896,981897982156013608),(1897,9445872513898734297293),(1898,59243416400319521383055493),(1899,12617964804666367746055),(1900,8560226107788530884753),(1901,1819512527466700846),(1902,222108462784558),(1903,1135006070466060309),(1904,92369446740008),(1905,1008905279020638229),(1906,1076473572317536423),(1907,1603338098971279396),(1908,1153060609606852781),(1909,9445746397716005126301),(1910,626473226154834510923420565649),(1911,140204712927389),(1912,262470492037476332793191899182),(1913,1013408883010084885),(1914,8117288054694178070661),(1915,783720904035377307),(1916,66497340275413366634348689),(1917,15369412777),(1918,12819202210),(1919,140198873841715),(1920,1148541065248735328),(1921,1932095923027591238),(1922,17614319690375003757757909580850020358),(1923,255940360163923422867755629345214227504507950091894790),(1924,1657381293090275375),(1925,1040432681140428950),(1927,1062190941012775684812911058965),(1929,1040435979876712617),(1930,104465954054279),(1933,123155436830816),(1934,1842018981268070406),(1935,1720444884831682607),(1937,1720444883556876379),(1938,1144041314314469545),(1939,1657394489108856879),(1940,16644235396),(1941,306284706124022156576309042421490705735732),(1942,76775349875234925918404774),(1943,139654017376447),(1945,136349911523349),(1947,1044949476047913029),(1948,347129557299739336194590682886212974657682),(1950,194071184932912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbb44f489a51035 0x2d8c31241eb83d6 0x3fc0ce85490196 0x7ac5678ad51df6) (w 0xadc17a8181142a 0x108452f8f0b15b6 0x7a4374827b017e 0x8645bd87b683d3)) (q (w 0x3bec0ce8549041a 0x72c14c8acf15aa 0x2b6c12382b70302 0x1ba40f48a5f1e16) (w 0x128c58a41e984f6 0x56a0f5c88509e6 0xab4158883102b2 0x25cc544415b83d2))) (q (q (w 0x9a427987f51242 0x169c4d28e15110a 0x3cac0f542ad911e 0x1ba64d2888483d7) (w 0x35ea4b9cd9d02c9 0x8640cf8a5f8b4e 0xa0408a87c5055a 0x20c40ad82b30506)) (q (w 0x56e08381e9111e 0x2244156c68712e1 0x12544d288850946 0x2dc65228893162a) (w 0x7a444780bf02b6 0x41c0f5415b820e 0x1e7c3f68c9883d7 0x24845bdc76d0ede)))) (q (q (q (w 0x1a345c4c88509e6 0x169c0f588911766 0x22245b8888f020e 0x56c0dc81cd055e) (w 0x41c0f4888f017e 0x40c01e8a5e82b7 0x223c0ad8421018a 0x26945c441eb83d2)) (q (w 0x14b252fc88f1112 0x24cc3c1844d196e 0x128c212875b130a 0x36d434388851122) (w 0x169c52f88931766 0x7343e28035007e 0x3140f581b90396 0x2fc204810702b6))) (q (q (w 0x262a0adc1e9111e 0xae42ce893f1e5e 0x1ba20f5c2b70c42 0xae417a80bf13d2) (w 0x297e0f4888f02b6 0x2a241f48ed90fe9 0x112418f833d0a56 0x26145178789084e)) (q (w 0x1f9c3f487ed0b4e 0x2dc620484f3195e 0x2dc4442868d1415 0x297c4484a0b85ea) (w 0x198c0f588891416 0x223c15b861d017e 0x282e0ad82b903d2 0x7a450589811125))))) (q (q (q (q (w 0x13cc6d04a0b82b6 0x223c20489a5110a 0xbdc51c878294bf 0x27a42518c5d05f2) (w 0x2214084810b09e6 0x2fc2048a5f134a 0x27a60f4888f10fa 0x1284710821b137d)) (q (w 0x381c17a82f905ee 0x22142798b71194a 0x2c745d9833f0d1a 0x20c443e84090b4e) (w 0x27a4448884d1112 0x223c05f815b0372 0x27a60f48a0b039a 0x1f1456180250d49))) (q (q (w 0xad471082830436 0x4240858b7105ea 0x2fc4f489a5110a 0x56c447883110fa) (w 0x282c0e688890396 0x367405949e983d2 0x1a14046807f02d6 0x187414181030fea)) (q (w 0x29141f483f3060e 0x149c2968e8909d6 0x128c21289850f06 0x2ecc44286871122) (w 0x224c10685a7134a 0x56c50581cd13d2 0x20c405f84090842 0x1ba20adc1e9111e)))) (q (q (q (w 0x1dac44846e9930e 0x224c2d38bb30d0e 0x56c44788110dd2 0x23c205fc0bf03d2) (w 0x33ac444415b9df6 0x2b720f4cae50cd6 0xaf444746e98342 0x2fe05f82bd8582)) (q (w 0x2d924f4c4c30fa1 0x192c1804a0b9312 0x14343e843018432 0x291619087089473) (w 0x2e252fcf330e15 0x1f4258ec21904d6 0x99c4024b718a2a 0x2f2e2ee8b389713))) (q (q (w 0x297a62ac5cf0431 0x86252fc825094a 0x167c6b04cb795ba 0x9f45a88cb699d7) (w 0x7e60fc81fd0482 0x15b42b583b90bb1 0x32de5488e1e84fb 0xe441ea833b0705)) (q (w 0x1cd43dd433b93aa 0x4142eb899e93ab 0x6944f981f89ac3 0x486090877083f3) (w 0x33aa6bdc21d0c05 0xbe448f4ceb80f2 0xfac19f86b69b43 0x128c3854da389e2)))))) (q (q (q (q (q (w 0xc841d689de9b6b 0x1bd419e8d8a9ba7 0xc7c1f4885b06fa 0x1e04213852b15ae) (w 0x1db449989850f3e 0x171471a4d8b8ed2 0x130c26980209c3b 0x392e09987d09c6b)) (q (w 0x49a046c08d0085 0x9641864c7998f2 0x14742fa86849d13 0x3b663118ac90fa2) (w 0x34ba785c16d0a7d 0x32c20f4f0d89aa 0x3c5e2f787d09e23 0x1f424f4c4d313d1))) (q (q (w 0x2dc278cc5010a16 0xd2c00e4b718a3a 0x13042688ebc9e43 0x109c14585569e57) (w 0xa2e4c289290e22 0x2fa797c2731799 0x3cd64868f3185ce 0x112279dc2591e4d)) (q (w 0x2d147964f3f867a 0xd627a0c1cd1316 0x3d0e1bf838307aa 0x269479a4f45863e) (w 0x3d260e681ea9e8f 0x109c4f08eb30eb5 0x3d2e47c838e9d67 0x3d1e79a82c11e8d)))) (q (q (q (w 0x1f427a6c2c11349 0x1d8c23d4f4f87fa 0x1c4c38c89330dbe 0x1d2e359874a9ea3) (w 0x37fa7a9cefd1c41 0x3d1c34a4f5585f2 0x2c860dc8b209eaf 0x24fa7accf470d21)) (q (w 0x7346b882b90cf2 0x3d7659283189eb7 0x3d6a074c0e9130d 0xd043a84f5b8b3a) (w 0x1eac03f892711fa 0x43c08a831f067a 0x24cc3da8427089a 0x13cc2788abd130a))) (q (q (w 0x128436c86d70dba 0x41c38581231a0e 0x39c70388f31166 0x3cc447380bf0812) (w 0x249e7ab82c11e8e 0x2d9447c8ce90f45 0x1a143d585db004a 0x3c540dc861d0506)) (q (w 0x216c18389811306 0x39c45984eb09e2 0x362c51b4ce9817e 0xa0c3d5802500fe) (w 0x42c18389831e2a 0x7642508ce91a0e 0x10240738e071166 0x15f203fc545017e))))) (q (q (q (q (w 0x260429381b9088e 0x1d6c4c289f90f06 0x169c03f870b084a 0x3d647ad88fd0a8a) (w 0x3d5c20482c1124e 0x239c05f80e711e6 0x109a03fcf471e62 0x150c18f82b71642)) (q (w 0x249e2b585710c42 0x2c8608781150f55 0x10244898a4b004a 0x3b2c6c64ce99166) (w 0x24cc2138ce911fa 0x128436c86d7130a 0x1024083870b0246 0x1eaa674c0e70a96))) (q (q (w 0x1884141856d0666 0x68418389831e2a 0x33a4348885d041a 0x102416080e71c0e) (w 0x3d5c03f85a3017e 0x1fe7a38f3111ce 0x26fa106c5991ad1 0x12744df4ce98bc6)) (q (w 0x17f455a4d8b895a 0x128c20486391b72 0x26144a987830a4a 0x128c20484250eb6) (w 0xfcc296452589e6 0x36e618182ba8bfb 0x34ba765c1cd1e4a 0x143c69b4d2f8a1e)))) (q (q (q (w 0x372269bc46f02da 0x387a03fcf3500fe 0xda40fd46f18de2 0x383278ac1cd1316) (w 0x262a706c341067e 0x26246574f31964e 0x3c9412682b89313 0x181a79ac1cd1bea)) (q (w 0xcc2134f4787e6 0x26141478e811eaf 0x1d4470f4f5993ae 0x193c05f840917fe) (w 0xc323a8c4f100fe 0x12845254bff84ce 0x3d6421384250006 0x29142124f5f930a))) (q (q (w 0x29164c282e5084e 0x862782c3211e09 0x2ffa7b0c26b04d2 0x2c724c8c3f31322) (w 0x381c5064b1d82ee 0x3d8e20482e30e1a 0x39c52286d90245 0x184c3078eb29ecb)) (q (w 0x3d9e13b8f051d67 0xe3c55985c11e75 0x1acc58886a91522 0x109c3b282e305b6) (w 0x1ec40848f059e0a 0x10247b38a451eca 0x2fc073807f0c9e 0x1da476b81249ecb))))))) (q (q (q (q (q (q (w 0x291476bc10b0db2 0x22bc32784091eca 0x13dc27c80bf01ce 0x1fc4728689121e) (w 0x109c0cb84249ed3 0xb9435cc6b91ed7 0x39c457864f0812 0x243c27b84f9017e)) (q (w 0x3db603f88e50d12 0x2a6c2e7826b15a5 0x2014425840302ee 0x5de0b6885903b2) (w 0x1bc425c6a51585 0x5dc1338129061a 0x1acc4128ad1030e 0x109c3b282e505c6))) (q (q (w 0x2b420bbc0e7115e 0x3a1c7404ad39bfa 0x5dc56987190ec6 0x10247ac872d0db2) (w 0x13ac07388af03b2 0x2394344890f017e 0x41c7b488f100fe 0x65a0bbcf6d0212)) (q (w 0x2614213842505ca 0x17742bc879b032f 0x9cc3098ecb11f6 0x3db4083844702ee) (w 0x39c457864f0812 0x243c27b84f9017e 0x23c403f88e50d12 0x65c76b41779ed2)))) (q (q (q (w 0x243c27c84f702ee 0x193c20488e50d12 0x2fc03f80e7115e 0x1a8c16d812c82ef) (w 0x109c19186a904ee 0x1b6442d89850dce 0x297c091870b0276 0x32da351c0e7115e)) (q (w 0x1e0c58886e79b8e 0x297e3b289850d66 0x109c21283231ce5 0x73447d4dfd8812) (w 0x27e413989651ad6 0x176c6fe875b14be 0x42422383070d0a 0x22bc20486a3020e))) (q (q (w 0x13c405f84eb01ce 0x13cc487864309da 0x182252fc07f02ee 0x153c4df8e8784b2) (w 0x3da61718ad105b6 0x9d44df8259135d 0x1e3417184271ed2 0x148c4eb89850f6a)) (q (w 0x1b6436e86e10942 0x297c08581230e16 0x2fc07388af0812 0x243c32184ed09e2) (w 0x297e03f817709e6 0x87c7b6c5db15fd 0x1b7425085230f6a 0x193c20481230e16))))) (q (q (q (q (w 0x2fc27580e7115e 0x243c32184ed09e2 0x297c03f817709e6 0xa458187649edf) (w 0x387c2918a91084a 0x1ec40948dc7043e 0x10247af86d90f06 0x2fc073807f0c9e)) (q (w 0xe02581c4ed09e2 0x7342fc83d907be 0x260c6b581ed038a 0x176c2d28b0304e6) (w 0x41c084810b15fe 0x190c52f88f11ede 0x14842798471121e 0x111421084eb02ee))) (q (q (w 0x341a0bbc8af00fe 0x2c0e05f8a5f81ce 0x3d9c52287b11e09 0x1dec17284b8948b) (w 0x109c212832311f2 0x181a782c0e70812 0x1ed442a8e010616 0x1d6c3b0893312a6)) (q (w 0x29142f183851e0a 0x39c58181090216 0x102405f807f0c9e 0x15345618748870b) (w 0xc8c352842505c6 0xd14224454d884e 0x1d1c2a687131266 0x109c212832311f2)))) (q (q (q (w 0x42c08480e70812 0x212c33743458c7a 0x1acc4a982e31622 0x39c1a287650eb6) (w 0xd1631e810b0212 0x9642a6c5e516c1 0xb8c3a4ca031586 0x9d475983230d4a)) (q (w 0x4240858385068a 0x2fc07384091606 0x32bc7aa8c98870b 0x112419e8d8d11f6) (w 0x1d6c49989f912a6 0x2b4c21382e305b6 0x2fc07381d90812 0x1a24487838511e2))) (q (q (w 0x22bc0bb807f11ca 0x292a42ac10b0212 0x23ea569c3a90d3e 0x36347418ad3067e) (w 0x109c212833d0752 0x24cc36f87630892 0x22bc20487130e32 0x1f9a569c8f101ce)) (q (w 0x84c572833f032e 0x9cc3078ecb11f6 0x4240858ad310aa 0x193c2048a5f020e) (w 0xe1447880bf01ce 0x1fc4728689121e 0x23ea0cbc8af02ee 0x378457285db1bea)))))) (q (q (q (q (q (w 0x3a1423d48558c7a 0x1b844c28a2f084e 0x21543f787e70fd2 0xe1447881970712) (w 0x10244728689121e 0x2fc07388af00fe 0x39cc293419782ee 0x261435987831622)) (q (w 0x11ee0738dfd0eca 0x1b6a12bc25716c1 0x3a1c5014ad39d1e 0x109c35282db0a9e) (w 0x1ed41718b1115a2 0x1e0c3c386b3130a 0x11ec1f5852b0f1a 0x42c08480e70812))) (q (q (w 0x6542e08a3688f7 0xa2c4f089df0ed2 0x23ec7a280e70812 0x7bc0f681cb039a) (w 0x183c30989830576 0x42c183847b04e6 0x381c3498d07020e 0x2fc07388af0812)) (q (w 0x65c290847102ee 0xe020f6c421088a 0x1a41f485a51e7e 0x24cc3c181290a56) (w 0x1d943ad89850dc2 0x1084222852108e2 0x3a0a0f7c0e70812 0xde2145c10b0212)))) (q (q (q (w 0x14ac19e83e90b4a 0x1b84499878d0892 0x102414581290dae 0x11142908471115e) (w 0xea418f88f10842 0x39c0f78427084a 0x7be52f88f10812 0x2fc0bb819703da)) (q (w 0x130426887d082ef 0x7b66f488e4832f 0x244a2a7c2671955 0x216c70685df12fe) (w 0x25fe20484a1092e 0x48c3858bab14f9 0x20147b282670216 0x13e427b853d0806))) (q (q (w 0x22bc327840909d6 0x4ec05f80e702ee 0x23940b6807f09aa 0x1fc6f4890f070a) (w 0x20924efc8e5115e 0x32ae05f8b0385ca 0x25dc33549df93be 0x183c7b385e307d6)) (q (w 0x42c2048e0708f6 0x25de07384f31a0e 0x38064ef80bf115e 0x9cc6b581c51dc9) (w 0x1474683810708f6 0x2f9c183867f09d6 0x1fc700890f0c86 0x2fc0738177115e))))) (q (q (q (q (w 0x191432e49df93be 0xfdc1fe87d11c03 0x14f60b684d50a7a 0x140c3e885cd0cc1) (w 0x23c40bb853d0a1a 0x239403f84d513be 0x3ae432c453d9956 0x243a32cc5cd0656)) (q (w 0x32ae27584f317ce 0x1fc4ef853d03de 0x1c2a0bbc0bf02ee 0x173c49341ef894a) (w 0x23742d1853d8342 0x3d247a98a4511be 0x41c084810b088e 0x13e444e88450812))) (q (q (w 0xa1477182c109ee 0x5dc346868711d2 0x249e05f807f0c9e 0x13e444e84090d71) (w 0x23a41428ee309ee 0x193c0bb868d0d0e 0xb9449380bf00fe 0x6e45bf4927817e)) (q (w 0x150c15a82b705ea 0x6842ee8add0c42 0x41c7a48f5311be 0xe1446e85a314be) (w 0x227442280bf0582 0x1fc346868711d2 0x26ba1c2c92702ee 0x23fc12c8f410c32)))) (q (q (q (w 0x9dc13a8e43137e 0x3da419182e304e6 0x148c25082c109da 0x13c445b870b10b6) (w 0x1e3436e87b513ae 0x1b5c49985a70dc2 0x48c36c8985084e 0x1a1c05f80e70812)) (q (w 0x5dc1c284f300fe 0x178413a8eda924f 0xc00088ff059e 0x2b1410f83271b1a) (w 0x113439b833d124e 0x1ed470f870f084e 0x148c4eb89851266 0x1b6436b86dd0942))) (q (q (w 0x13c420481230e16 0x39c34388b709da 0x193c0bb84f3017e 0x1bc2000c38500fe) (w 0x1e0c3cd804d1b8e 0x22dc0ec87510a8a 0x111c05f810b01ce 0x40838f4911fe)) (q (w 0x1a1c1c284f30582 0x2b12026c17700fe 0x23fc2d3804d0a7a 0x41c2238f491ea6) (w 0x218432784090002 0x39c27986870582 0x2fc03f8177070a 0x1361608f488003)))))))) (q (q (q (q (q (q (q (w 0xfcc1338f3d1511 0x32640e08cae843f 0x2e4c1f586f51c5a 0x1e0c36d852b1bda) (w 0x261449989f912a6 0xbe47b141c18eb6 0x254c3c682db15c6 0x1b6436b86e11eb2)) (q (w 0x109c740802b0252 0x381c0ec89770382 0x341c084810b0812 0x2fc1c2800101ce) (w 0xc444b68d308383 0x405f84090382 0x20243538f528383 0x41c03483e907e6))) (q (q (w 0x1e0c09181290a56 0x21843b289850dc2 0x9ac0408776859f 0xfa41f9880902d6) (w 0x1b844998f068a7b 0x14f4295878d0f02 0x41c02688ff1ea6 0x218420484451a0e)) (q (w 0x13618f85a7116e 0x1284026810b1a0d 0x20a41678427084a 0x1fc3438e070382) (w 0x435880e702ee 0x620480bf070a 0x1366988b011769 0x1fe0008dc902ed)))) (q (q (q (w 0xd0455486d70245 0x17bc51a41c18216 0x180455f852a859f 0x14f661e8098870b) (w 0x2c22353c9db0849 0x2da2378c24f144a 0x27e44a9844b020e 0xf8c55c46f59266)) (q (w 0x19723a8c6430cfe 0x1dbc24a87ed1cf2 0x383a3bbc921162a 0x37643f34927831e) (w 0x18dc2de866b0fde 0x249c24a865d0cc2 0x2cb2493c0e709e6 0x28da4b6ca891232))) (q (q (w 0x2fac2508e8112d6 0x39c2048e07190a 0x75c06282b692d7 0x277e30989e093b7) (w 0x274a090c1211241 0x30440924ab98b36 0x1acc3ca8674957f 0xae2608c7650ec2)) (q (w 0x120475e4dd98496 0x109c68786749c1f 0x1acc4c289290fda 0x1da43b7807100da) (w 0x102422581210ee2 0x1abc0964e7381ce 0x9dc0618739059a 0x26142138e81064e))))) (q (q (q (q (w 0x1dc43b4807100da 0x112c09084a1092e 0x39c2798409162a 0x2d9413a8ab68187) (w 0x30444fc87bd0b86 0x19d2096c5450eb6 0x16844e942cd93ea 0x1b41f58bf68d5f)) (q (w 0x32942958dc71782 0x1b840728409024e 0x248449987810ee2 0x2b6410c492189e6) (w 0x2c561f18a9a93a7 0x17ea378c1d30de1 0x3bf43788b15962a 0x54c0aa81508de3))) (q (q (w 0x3ac3cc8b1097ef 0x39e61278a248f33 0x1e62742ce9f1c59 0x3ae075832313be) (w 0x1e662b48ebb0ad9 0x3a1e19981af0ad9 0x351a747c5f10b19 0x1e626a3c333034e)) (q (w 0x254c64c4e9f8c32 0x2f1c33a4c9993f2 0x275c4c28929084a 0x2f1e12289c08ceb) (w 0x2ca75ccf2d0b1d 0x74c4e94ebb8142 0x39e42c749d38576 0xa04151893f0432)))) (q (q (q (w 0x3b2e01e81b69cf3 0x3b6e3e883f916b1 0x278419186a912fd 0x25fe2048545031e) (w 0x72610c81c91d1d 0x274a529c32b14a5 0x2443e84e8f9dfa 0x2460a681530266)) (q (w 0x862772cae3051d 0x11bc47442018402 0x3c1e0738c849e0b 0x2b5a6f9c2751be5) (w 0x2af43c0876d0f3e 0x102454882cb146e 0x64419189e08597 0x42c08484a10596))) (q (q (w 0x10246838e07190a 0x132432f42cb8a8a 0x9d4394476d8c8a 0xbdc58f472984ee) (w 0x23d258fc66f0cd6 0x30446034f2d9822 0x3cfe7968a350bde 0x2b2c2cd83491ced)) (q (w 0x196c47a8bc90c32 0x1c0479f85bd133e 0x4245224f3f8eca 0x2b2c0c781e50092) (w 0x237444e88e104c6 0x3cfc27984f909ee 0x1024224844d09d6 0x24cc3b287010c9e)))))) (q (q (q (q (q (w 0x3c1c4744f418eb6 0x3d2660884249e8b 0x16f47a48f0711b9 0x3cfc2758f45133e) (w 0x3d2279fc409084a 0x13cc6424f458812 0x166c73b4f498812 0x16f432d86191596)) (q (w 0x10943b287011e8a 0x3c1a73bc33d0812 0x39dc7afc8dd09e6 0x10242128f411e7e) (w 0x24247454e7781ce 0x154a79fc8ff116e 0x184c79f899f0b7a 0x1c040c786a705b6))) (q (q (w 0x1d9417187610f2a 0x14745f34f3f884a 0x3cfc60388f51e83 0x1b840918beb0212) (w 0x3d9620484250eca 0x1a9c13b80eb1e7d 0x3d247b24f3f831e 0x183c13b812c9ecb)) (q (w 0x3cfc07586a70bba 0x227447088df031e 0x10242128f6511ba 0x299c34c857c825b) (w 0x39dc073812c8d33 0x4b624a84c909ba 0x3cb27b2c3f90165 0x3da633081050b7a)))) (q (q (q (w 0x19747b486451ced 0x3d7a73bc409084a 0x27d47a24f5f8812 0x2e3a73bce771ebe) (w 0x166c33a80990f62 0x186432188e904c6 0x2e3e330865d0b7a 0x25c447a4f698812)) (q (w 0x37f27b4cf691edf 0x30442d785e31a62 0x13cc2de8d07124e 0x176c17a8e3e924f) (w 0x180c53e866f0372 0x1da43d887e71596 0x238413186750df2 0x187431b8927113a))) (q (q (w 0x198432e85bd0c32 0x3a02493c64f0812 0x1f9c370898517d6 0x18dc29e4f718fde) (w 0x3dc432e853d8c32 0x13cc061810b0212 0x249c45088dd0b36 0x4ec2048e771ed2)) (q (w 0x9dc4bf40c3825a 0x2a143c781bf0f7a 0x2424131854519c2 0x190c47488ff116e) (w 0x198432e85bd0c6e 0x102479f818f0812 0x3a1273bcf6f0f7b 0x39d45278ba515ca))))) (q (q (q (q (w 0x1da43d887e71a62 0x98c33a8c110df2 0x102427984a1092e 0x1ec43014e75831e) (w 0x98c2ee86751d0b 0x18dc7a28e7511be 0x1024330865d0b7a 0x16f431b893a9ceb)) (q (w 0x177449dc6610cba 0x2374475826309e6 0x4b40618e771cea 0xa9c2c840c381ce) (w 0x267c2de8c10825b 0x207273bc2e51052 0x3dbe73b8f6985ca 0x3dbc2128495171d))) (q (q (w 0x29dc40e4b8f8812 0x3dbc5c78a7791ba 0xb9440d4b8f8812 0x249a7bacf491ee7) (w 0x249e7ba849505ca 0x237440e84a51ebd 0x30c5c789271ebf 0x29dc24a87bc924f)) (q (w 0x1ef62048f6f084a 0x1ef47ba84951ce9 0x30c49387bd1ebe 0x5b42a040c381ce) (w 0x19743228ec70f7b 0x25c42908f0509aa 0x1d141fa492789aa 0xe9403985e30de6)))) (q (q (q (w 0x79430181c3084a 0x304479388d51596 0x16f437c87b11dae 0x98c20486610cea) (w 0x16f47424a77831e 0x17745c7c6610cea 0x29dc73ac2630812 0x249e49384d50a42)) (q (w 0x325459d8503180d 0x249c237816d1e1a 0x17e435649278186 0x301e172881e94ef) (w 0x3b1c24f8d33146d 0x242478287691dae 0x26a433a86451052 0x125429084090cba))) (q (q (w 0xc841918d31180e 0x2ae479f8e77084e 0x207a24fcea70812 0x2b2c67c82e5156e) (w 0x1c043ca85ad0b86 0x1d84608827704ea 0x109435380eb0eca 0x39d46034675831e)) (q (w 0x3da42048675092a 0x30c493849f1572 0x127e59b8ce08187 0xb3a061c0e70185) (w 0x13746428ed109d6 0x190c32e84950992 0x37f41f5852a859f 0x1f9c3f689850f12))))))) (q (q (q (q (q (q (w 0x341c24a865d0a7a 0xb3c43d86fb190a 0x21cc20484450b36 0x92c77f42cf90ca) (w 0x341c2fc810708f6 0xc1c275851d0d5a 0x21ec432887317ce 0x21cc4bb886f059e)) (q (w 0x2f9a167c86f10ca 0x321443d867589d6 0xb3c40784a5130e 0x140c76842cf8812) (w 0x5b47868b3b02f2 0x2cca0bcc46f09aa 0xfdc69a49278372 0x34ce172880e966f))) (q (q (w 0x39c167886d02f2 0x23e45ca40c38186 0x3c1c3858f2d09e2 0x381c48488b7084a) (w 0x98c60980710812 0x2845e44179831e 0x89c0a780b10266 0xb3e0b585d70112)) (q (w 0x2ec059824304d9 0xffc04585d30487 0x3aea167c16b059e 0x22e410c85fb0112) (w 0xffc5e44b9582d6 0x93c12285f30172 0x18643238099172a 0x5ac167876d0cbe)))) (q (q (q (w 0x2b4269ac59b10c2 0x15144bf82770e96 0x34d432f88ff0c6e 0x20240bc8495059e) (w 0x304c034806d00e6 0x98c48488b70812 0x193c56288e9031e 0x1f220bcc6870d1a)) (q (w 0x188473c42cf9dfa 0x36523a5c2cf1dfa 0x3a3c15d865303a6 0x161c5f447c98e96) (w 0xc544f0458797f6 0x63c2c38977061e 0x40a18ac4f30812 0x53c063813317a2))) (q (q (w 0x5ac2e98227045a 0x31c3a58e8e818f 0x25fe0b58eed0cbe 0x22847b887ff0a7a) (w 0x166c4b683151092 0x1a1c34684450842 0x41c2048f07092a 0x13cc68381090216)) (q (w 0x1b643078f589093 0x23ac7b8896b15ca 0x102418a88ed1142 0x13cc68381090216) (w 0x254c68748499092 0x1d943ad8eb30d66 0x10947a286a701d6 0x2b2a075c18f0812))))) (q (q (q (q (w 0xadc3f781b90e02 0x304a562c61d1d36 0x1a943a44bd180e6 0x109a3a4c1090216) (w 0x28861918c091442 0xd1413a82e30e91 0x3ac3bd8e67148a 0x39cc085810911f2)) (q (w 0x2884470889d0c9e 0x3d9a075c40904c6 0x109435389851dae 0xd1627b84f90812) (w 0x1c243d889290ab1 0x13e427b834514fa 0x227407583458c9e 0x3ae0c7826311c2))) (q (q (w 0x2372353c6a51db9 0x4ec0bc884901d6 0x1bf447440eb8d1a 0xc5440e41799ede) (w 0x3ac0bc8f7301d2 0x30c343868d0812 0x3ae2f28ce881d3 0x2b0a074c0e701d1)) (q (w 0x21cc4bb417985c6 0x21ec436886f10ca 0x30c346868701d2 0x3a62e6865a8187) (w 0x8641e18231137d 0x191c2e78bc9062b 0xb6c32e86610c8a 0x218445b890905c6)))) (q (q (q (w 0x12842d0865912e2 0x10247038f07092a 0x1e0c5f586e68dfb 0x261408581090dc2) (w 0x1024212870b0eca 0x1c263238c548dcf 0x3b7432e86610462 0x1b9c24a84a10e1e)) (q (w 0x381c43088b71212 0x13ac41984f10812 0x1abc47446fd8dfa 0x1abc7808be68e93) (w 0x1bf43a4864301d2 0x1b6459640e98186 0x5ac13988091eb2 0x111466586f113a6))) (q (q (w 0x22dc474854b0812 0x42c08388611dfa 0xa2c0f246fd8212 0x3d6457c8427050e) (w 0x25ac36c86dd130a 0x42c08486fd11fe 0x242445b854b1a0e 0x102447486b11052)) (q (w 0x1254131865f0b9e 0x23a42048f070942 0x2fac47c81228d63 0xf0c3b2885b0dc2) (w 0xc7c19589d9084e 0x191432985690ad6 0x102478386b10c32 0x23a42d08909116e)))))) (q (q (q (q (q (w 0x802358c68d0d0e 0x80632f85cf1dfa 0x1bf6186823f0c09 0x1d943b087350f6a) (w 0x194c2b4831f084e 0x1e9c11882010c32 0x125425085230e1a 0x13c4373882910b6)) (q (w 0xb8c16d86b105ca 0x23a42a584091c0e 0x242445b88610d1a 0x1a1c2d0864f04c6) (w 0x3a607380c301d2 0x2722358c5151da1 0x3c1a3a4c6870c86 0x1abc43687490cea))) (q (q (w 0x1024074887b0d0e 0x1c3c56140e98186 0x19ac33785e30e93 0x1dee31b8f7117f6) (w 0x10241888a931a61 0xb8c3bd865c9067 0x1254250810b0212 0x10247838d071c0e)) (q (w 0x1dee2a5883309e6 0x191c2e783151da1 0xb6c32e86610c8a 0x1964416887305c6) (w 0x3c1c70384950942 0x1dec41984f30812 0x2fac42543158b42 0x1b8439a8263061a)))) (q (q (q (w 0x238444e87650cb3 0x9474f865c8ef7 0x109c7408495063e 0x152c204877b084a) (w 0x1b40904849913a 0x1abc42441218216 0x297a424c1210b42 0xb8c424884b8212)) (q (w 0x25ae171877a9093 0x3b5c4b581090d71 0x10241728f6b130a 0x13e4470889d0c9e) (w 0x1abc424896b89ee 0x2dec2244849862a 0x3a24bbc1bf0682 0x21b2424c0c31092))) (q (q (w 0x30c18a88490d5e 0x304a18ac0e701d2 0x109c740828b031a 0x3dc45fd86590eca) (w 0x341c250810905c6 0x13cc2048f070242 0x355a424c2631066 0x2e4c4e9c7871d52)) (q (w 0x3d8c7038c850f4a 0x102417c86b50e1a 0xb8c41984f30c9e 0x17745b047a585b6) (w 0x29162a5884893b3 0x1d6c094828b084d 0xa2e68384090dae 0x1e92002c2e30009))))) (q (q (q (q (w 0x20cc171830b19d2 0x28323d2c2f905ee 0x1e940024a0d8e1a 0x3c1c70384a10516) (w 0x21cc41984f30812 0x1e62002c54b148a 0x109c740831f004a 0x22742a584090ef6)) (q (w 0xaea145c86d0242 0x16f42ee87a5924e 0x197c46f8f1b0606 0x151c24a80250402) (w 0x3a0430c86210a86 0x206c3bd828b084a 0x211420482e505c6 0x212c436812104c6))) (q (q (w 0xa2e2d0854b113a 0x355430183a70f4d 0x21b44b5828a8ef7 0xc54073868d000a) (w 0x326a002c0c301d2 0x2fac293852b11f2 0x1ccc3aa87890246 0x383c32e40c38e5e)) (q (w 0xbd46848751020a 0x30a074c643061a 0x21f444580e90cea 0x14431889304c6) (w 0x112a145c0051d1a 0x14ac24b8b9311f2 0x1ccc49987890a4e 0x102407480e50e56)))) (q (q (q (w 0x19d4131887d1116 0xa2c002889310c6 0x190c69b8a8c81d3 0xa2c07488851572) (w 0x216a074c0051126 0x125447c893b0bc6 0x341c2048c851442 0x1bc2145c26309e6)) (q (w 0x198440885cf02d6 0x332c6428495094a 0x198c4188409088a 0x24ea18ac4f30a42) (w 0xc544268c85092a 0x1fd4083828b110e 0x222c204896d1a0e 0xc56279826310fa))) (q (q (w 0x1a94561822103c9 0x1bfc085811d061a 0x36c07289210e66 0x13cc131864f1e1e) (w 0x21f444583150ceb 0x1d941748658862b 0x125426a84251022 0x10243bb893b0212)) (q (w 0x1bc6131887d1116 0x1dde29d8b3b1291 0x2ae444489770de1 0x15e2378c40910c6) (w 0x42422386590f46 0x1ed42de8f269067 0x374c36e86611bca 0x20cc3858123092a))))))))) (q (q (q (q (q (q (q (q (w 0x98c20482e905ba 0x1abc44385450382 0x2ae4444887d1116 0x11bc786881110c6) (w 0x1bc644286f109d6 0x1dde64a8f2b0eed 0x98c54684d51275 0x3c34546483390c6)) (q (w 0x2134378883309d6 0xc54442846f1572 0x3a6002886301d2 0x29940b5821b0f91) (w 0x193c24a84a51022 0x3214442888b1062 0x13cc20484450b36 0x1a1c449868d110a))) (q (q (w 0x1c44998a36862b 0x8843018c130f5e 0x128424b8a650446 0x21344448c85094a) (w 0xbd417b82f9062a 0x30c3fa8107061a 0x10244b681211a0e 0x98c43e888b0c9e)) (q (w 0x224c346888509e6 0x21f444586750d0e 0x1a1c449868d110a 0x16002886301d2) (w 0x3a632e87090cc1 0x2ada18ac75114ed 0xb8c3bd46f18212 0x1c2613187610f6a)))) (q (q (q (w 0x36e23bdc2f51861 0x1c247b547c983a6 0x3daa384c4f909ee 0x26cc5d248339bc2) (w 0x86c6c4492197f6 0x25ae12c8edc924f 0x27024bbc4d501d1 0x1b9c78349b38be2)) (q (w 0x3cbc23d4a378812 0x11ee48088af1a0e 0x13c442d88f90d45 0x381c609806d08f6) (w 0x102451b8a21058a 0x63c13188af1202 0x2bfa23dc877111e 0x13743e88b710bde))) (q (q (w 0x3992351c6430992 0x3b647614a458bbe 0x197c10385cd16e2 0xb1424a8201060e) (w 0x21644578901146e 0x223c43b82e5104a 0x14321847b11e2 0xffc04583c088f7)) (q (w 0x28de2e6832b09ba 0x14487847b03d9 0x30dc2e6865e88f7 0x297e321851d16e2) (w 0x11ea53bc28d1d55 0x11ee002888f01ce 0xb8c16d80eb171d 0x3d2424a84a1092e))))) (q (q (q (q (w 0x240442482630812 0x198c2908693115e 0x54c0638dd49093 0x41c1678ac50112) (w 0x4ec26a83451ce6 0x5bc0c782630842 0xb145e888051606 0x63c42488e510b2)) (q (w 0x21dc48088af04c6 0x31e002888f08f6 0x19744e0861d16b9 0x40a546c4d512ee) (w 0x8a40a9814f025e 0x2b42081cadd035a 0x27045ae818704e6 0x3d4419982010ada))) (q (q (w 0x36240838f290ca6 0xb145468103059e 0x216445789010842 0x31c47885970a8e) (w 0xb94412816d09aa 0x21dc23d884911ca 0x1a9a063c005111e 0x6fc73981038212)) (q (w 0x98c2ee8e6b037a 0x10242a289e10646 0xb941a242cf831e 0x63c48088af059e) (w 0x1443b888f04c6 0x23ec43b888f1092 0xb3e23d8005018e 0xd1632784090e11)))) (q (q (q (w 0x1d6c74080711cb1 0x212c09086f50dee 0x102416282e5068a 0x212413188af1202) (w 0x23ec2ee8877111e 0xb3c23d8005018e 0xc0c2de87a4818f 0x18842a182011baa)) (q (w 0x31a167c4d50c32 0x31e002888f01ce 0x346068848f083d 0xb661408a6105b2) (w 0x36ea1a2c4631bbd 0x9ec14b447b8a22 0x123e18988aa852f 0x3a0a329c3111bc5))) (q (q (w 0xb047ad47098622 0x21261878a4a8f4b 0x3c52425c3111c59 0x16b470e48ab8b3e) (w 0x16de2d685b69497 0x2912546c3111c19 0x103c7034a458b5e 0x2cee30e8e9a9527)) (q (w 0x3b625bdc3111d41 0xc3c7574b8f8c3a 0x29f65d28a7c98ab 0x3732017c02f14ed) (w 0x8ac6924a77891e 0x197c31184410ace 0xa7c26d82990c3a 0x1a34582456781f2)))))) (q (q (q (q (q (w 0x264e4c989f6960b 0x2692384c04b0e11 0x2fec5bd49a58586 0x2dee1848b8e93ef) (w 0x3bd25c7cba518a9 0x166c4f74c5582d6 0x337e0ea8cde9937 0x29ac13d8af10f6e)) (q (w 0x331a674c2bf1386 0x16544f787b7164a 0xafc53589c319d2 0x1b9c6424b2584f6) (w 0x2cc447484a519d3 0x2bc445b89091052 0x343e15f8b250812 0x3fc10c80cb0eb1))) (q (q (w 0x27bc7828ccb16ba 0x16542a381ab1686 0x228c5538c611a1e 0x9ec15f84210532) (w 0x326c43d4759964a 0x1d6600282bf0eb2 0x273a592c68d1571 0x1edc36f882b0e66)) (q (w 0x23e453589c30246 0x1b9c252885b1052 0xa1447482cb09e2 0x288448488b7057e) (w 0x21ec47a840904c6 0x20aa373c2bf1b66 0x2aac4e187b71dfa 0x2d7643082bf14d6)))) (q (q (q (w 0xad264dc40919d1 0x6ac07f8efd018a 0xafc5538acf0532 0x1b9c5ae8ce984f6) (w 0x1b9e21088ff10c2 0x1a1c5af83071991 0x1b9c5aec27b057e 0x77a373c759000a)) (q (w 0x166c4ff4759947e 0x14ac1e2865296bf 0x28bc3c48beb0db6 0x1fbc3f487ed0dc2) (w 0x32046204cc989e6 0x176c6428ccb092a 0x2a9c66486711676 0x41c084891d05ea))) (q (q (w 0xafc20481211a0e 0xc32640c4f30ae6 0x6e40ef8af90e62 0x3c6c48e82b705ea) (w 0x98c5538acf030e 0xafc13d8b5f0d1a 0x320600286e71902 0x2a341f480b51005)) (q (w 0x2fac36d8ded0a56 0x33243708a2f0f12 0x2cec3f787e90fda 0x8ac3b6841f0c4a) (w 0x15246208b8b044a 0x17c02c84f3088a 0x2a9c56d82f51776 0x2854210801901fe))))) (q (q (q (q (w 0x9ec15b81d70022 0x3bf23b6c2bf048e 0x30c4553876d0356 0xadc56d818105ea) (w 0x48468381070212 0x1db6279827b057e 0x77a618cdb311bd 0xadc0c381b91cd2)) (q (w 0x9ec5358f1b154e 0x81c00c8c5a9993 0xa6462080ff1e36 0x332413d82bf159e) (w 0x36cc46e82630bba 0x644ed4c5b857e 0xa6462080ff040e 0x276e13d82bf159e))) (q (q (w 0x1db4618842118b5 0x3bf456d4c31857e 0xafc5358aab1e36 0x36cc4228ce9108a) (w 0x1db415f84211862 0x1db637380051902 0x21c440781d51989 0x6ac4378df9130e)) (q (w 0x6e417a8efd154e 0x41c50a82b715b6 0x36cc43684f31a0e 0x1db441682bf04f6) (w 0x2373c6e7000a 0x1b9c6e486871212 0x109c0408f368003 0xfcc19e89851006)))) (q (q (q (w 0x376c10987e707d2 0x10242d988f717f6 0x41c70c807f09e6 0x198c2d384f31a0e) (w 0x191c37482188edb 0x1fa374c2010c32 0x2eca3b6c76d11c2 0x222c05f48038d1a)) (q (w 0xb04401876c930f 0x600086e70b4e 0x1f42373c34b06f9 0x197c10085cd0bea) (w 0x59c0b481450266 0x190c57f830710b2 0x448081768edb 0xaea535c0c71007))) (q (q (w 0x140c51c4c318c3a 0x58c0538e4a9473 0x37542e68a3902ce 0x1ba40e283031862) (w 0xb9441284d502da 0xf6c2fd4c5b90b2 0x19c05283810b22 0x1e32033c351039e)) (q (w 0x29656682e90cb2 0x90461889c91909 0x4bc0988b590432 0x1f441fc80a102be) (w 0x32e40b58859146e 0x2944128a650436 0x23c417a82c905f2 0x30c145830d100a))))))) (q (q (q (q (q (q (w 0x424349826312da 0x193c0908d07020e 0xa1445789010812 0x243c47284f314d6) (w 0x5dc43b40a58002 0x2960008901014a 0x1c0432c81ff1069 0x177424f41cf84c6)) (q (w 0x73c2e182210517 0x194a0e7c2630cb2 0x27341edc5e30bba 0x112419089f71586) (w 0x1dc43dd87ef084e 0x1a9437981cf0eca 0x2884683810911f2 0x2404090840904c6))) (q (q (w 0x44878877115e 0x73c3b28426906b 0x1a941c786f30642 0x2884084810b11f2) (w 0xc320e7c40904c6 0x1ccc38789c99586 0x1c2c36f84af05d2 0x10240e786b90246)) (q (w 0x20d427c84f704c6 0x22bc480864f10ee 0x40528521121e 0x296000890102ee) (w 0x3bf410c864705b1 0x9ec2a387c9185e 0x88c3ae8e8082ef 0x98c370865917d6)))) (q (q (q (w 0xac60941cf8bba 0x1d942138e810066 0x5da0e7c263039e 0x88c30141778b2e) (w 0x5dc0e788fa895f 0x111468381070212 0x22bc48084090842 0x48448788f110b2)) (q (w 0x29ac052815b10ee 0x2d5c54d41218002 0xdb42b746599dfa 0x19640d585cf185e) (w 0x5dc47d85dd059e 0x28dc51c853910b2 0x73a167c4d50806 0x17740e084090212))) (q (q (w 0xe9c11187488383 0x1ccc6aa8603061a 0x48c36e86df0f6a 0x13e413185dd0382) (w 0x3a1c79441c189ee 0x23ec2a3859702ee 0x56c43b81210382 0x22bc4808421088a)) (q (w 0x23c44878a6b10b2 0xbca052c001014a 0x209438f83010436 0x23ec252800f0f92) (w 0x10241658c851442 0xa1442c88af1202 0x92c57f400f84f6 0x1294412820114be))))) (q (q (q (q (w 0x23943218859092a 0x3c4788c9b1bd2 0x193c061830d0592 0x35ac13188af1202) (w 0x37a44728a6b04f6 0x35d2007c001014a 0x30e2048c9b1442 0xdec79c855d0cbd)) (q (w 0x1db400c805909c2 0x75c1c8839907b2 0x23c40bb85f91b3a 0x2bfc1258ca70186) (w 0x42c00784eb09e2 0x35ac23888e50212 0x108422283071bd2 0x190c42c88af1202))) (q (q (w 0x9ec083887704c6 0x3e052800114d6 0x30e28e85ef16ed 0x1c8417d81ff05e5) (w 0x129424b8b930e4e 0x48616485270a56 0xbec0ff81ef05e5 0x13b41c787270e42)) (q (w 0x371c164812109e2 0x1b84399878d061a 0x37a447281230dbe 0x22bc48084090c9e) (w 0x2943318a6b050a 0x443b800104c6 0x35242254001801e 0x64018000801f)))) (q (q (q (w 0x58a052ce630bd9 0x275c77241218266 0x56e395872d12a6 0x28520bbc50b18a5) (w 0x406a81c1857e 0x1cc63c4005800a 0xccc2d0837e839f 0x6e461181dc83df)) (q (w 0x47408582bb0d4a 0x19d400042cb820e 0x243c43b8901115e 0x2d7217dc00511ca) (w 0xbec063868716be 0x5541158e8e86db 0x1a8c1df81510cbe 0x2e2c13d88590c86))) (q (q (w 0x406a8f330fae 0xe9e17d80c706da 0x640b580830675 0x132461b841f0026) (w 0x18940688c6b02a2 0x190c1d385490b52 0x2e2c210844508e2 0x406a8f330fae)) (q (w 0xbec063827b06da 0x1a14127876c8027 0x190c52f83011e52 0x6ac0d7885913d6) (w 0x35479987d70026 0xdb417d80c70002 0xfcc09a8bfe8027 0x4d60508f648107)))))) (q (q (q (q (q (w 0x151c2ca85ef0b09 0xbee070880e82a3 0x22b219dc5bd1509 0x4c00080d502da) (w 0x40028f33018e 0x29c794816686db 0x1f440b68efd1472 0x2fe433081af0b9a)) (q (w 0x25dc44782071972 0x35479980e709aa 0x1442c80130002 0x17346ea43a786da) (w 0x7441678c31012a 0x5b442c8f291dfa 0x4bc09888b10432 0x11140b6814d02a6))) (q (q (w 0x6bc26a826310b2 0x108479987d70356 0x243c1b6800101aa 0x4c1d388770d12) (w 0x2502002c0c7000a 0xd240614013991a 0x140738986812b 0xa047b040c38002)) (q (w 0x35e2063c2b303f6 0x14061800101aa 0x97c12c870c8003 0x30e1fb8d4a800b) (w 0x48a167c6210569 0xf0c329436d81ce 0xaec17a8670874f 0x163c2c886210bb6)))) (q (q (q (w 0x293c225833d020e 0x11c6279893312a6 0x1972270c1150f6d 0xa040e4450b8c32) (w 0x7344f582b30c42 0x17b61268f248abb 0x1e3433ac18f1a39 0x149c45f888110d2)) (q (w 0x2012351c49509b6 0x24a416646b980e6 0x4b43a842cd93ae 0x13246c085ef0692) (w 0x18bc32181050cba 0x360413b83a6825b 0x132426e86a314aa 0x13cc0008881092a))) (q (q (w 0x19743f3853c874f 0x18541d3471f859a 0x232c279871f0d46 0x1b40388817025a) (w 0x63c1318c1305ca 0x22fc463888110d2 0x2b12096c0010ae6 0x190c091890f020e)) (q (w 0x136c166865d0db2 0x32ac44782e5104a 0x2a04162887711e2 0x1f245ca412d825a) (w 0x186430e86470132 0x3a166c52112fe 0x11141d382cd020e 0x446584f30ae6))))) (q (q (q (q (w 0xe9e5c98a46859b 0x104414786a90e32 0x205c1668615081e 0x1a403680710ff2) (w 0x304c5e882e509e6 0x63c34382631196 0x230c463888110d2 0x4b400088bf112a)) (q (w 0x20a426d8d34859b 0x2f4417280691012 0x23d4131818f1826 0x56e0ad830c8d47) (w 0x9dc0848c0d051d 0x308c561815a8e3f 0x1c9e0c782db05c6 0xe3453882e50975))) (q (q (w 0x1a941888313070e 0x1c9c03680710ea6 0x1c7c13185871826 0x13cc000864f031e) (w 0x56c3528178870f 0x1c403684f30e3e 0x2b0c2a68a0282f3 0x1044084800e871b)) (q (w 0x1a9416d838c801f 0x1b403881790312 0x5e6279800f04c6 0x3dc23881d50efd) (w 0xe3c52d847701e2 0x197c40e870d02d6 0xb9417c849507d6 0x149c6f6852b05b6)))) (q (q (q (w 0x1e34171853d061a 0x1b7c37089530e66 0x23b445084f30dae 0xb8c1c6454d84c6) (w 0x5e4094458785b6 0x23b44b687ff0a9a 0x1a8c27983871142 0x3c420b87148a9b)) (q (w 0x330415d81d50ef2 0x81c593858e8d47 0x18843a582a30132 0xbd40b58cc10d46) (w 0xa4037815b0fe6 0x1bec43d8521004a 0x1c56496812282b7 0x1a92025c10b0096))) (q (q (w 0x21cc432858702b6 0xb9440786fb10f6 0x2e546e5859082b7 0x1fa417e82a7145e) (w 0x9cc57187c90d46 0xbf622286fb10f6 0x1e245278ded13ed 0x1c4c38c893312a6)) (q (w 0x111437d82fd1622 0x2c4217ec02510f6 0x1c9e30a89250fc6 0x943938cc105f9) (w 0x3b7438687f30d4a 0x56c12c82670616 0xb6c17182e5101e 0x21ec007887310ca)))))))) (q (q (q (q (q (w 0x111437d804b00d2 0x367c23b84488097 0x161a0adc7430e1e 0x42c22542fd92d6) (w 0x56e387815b08ee 0x37b429583eb05fa 0x1b84499878d0a4e 0x1bec02581290dae)) (q (w 0x2194439886f10f6 0x111434384890a9a 0x275c6eb404b8ae6 0xc3411c8a668b0f) (w 0x3b742c3872d0df2 0x1b403885bd0d4a 0x190c38f8c13122a 0x1a4c0c782630e4f))) (q (q (w 0x2404457887711e2 0x272a025c5210096 0xc345b0872b07b6 0xaac58a43db89e6) (w 0x150c238809903a6 0x2aec2aa47498c22 0x5ac4948ba30e92 0x204437c86f70e02)) (q (w 0x170c174818b03be 0xbe456181c30436 0x2ba4379873907b6 0x15cc03680710d4a) (w 0x224c131887d1116 0xe341f5815a8aab 0x2ff44d785271bda 0x254c3da878d0a7a)))) (q (q (q (w 0x1b74370818b1266 0x15540948c130dae 0x21f444585730002 0x25b43fa800f04c6) (w 0x1a1c244889309e6 0x12c4478863110e 0x1532025c12d059a 0x20b4418878b0d0e)) (q (w 0x7c00a801b10b2 0x12e000812d0096 0xe3c39685c10b0d 0x2b0c27b84f9061a) (w 0x23a435286a905fa 0xb8c13188e1113a 0x5c46b982fc825b 0x1a9426684690806))) (q (q (w 0x231c4878805104a 0x4b45928901115e 0x304c172806d00e2 0x40c7871f17a2) (w 0x2c9446e412d84c6 0x161c74242cd91e2 0x153659288bc8a7b 0x1a1c5404555918e)) (q (w 0xb9477788248de7 0x155437981ec8e93 0xb3600082cd025a 0x23c445f800911b9) (w 0x21a4004886c8de7 0x24442474b90ee 0x1d2c166888f1102 0x243a025c0010096))))) (q (q (q (w 0xe1c0c782630e4e 0x240445788c711e2 0x21da166c0010b36 0xb3616683878b36) (w 0xb34393c59b111d 0x23943a4812c859b 0xe1c166859b11e2 0x70a025c04b0e4e)) (q (w 0x8e436486ef0092 0x98c18682db05c6 0x195c01e84e88093 0x2a042b487990456) (w 0x2f9a096c32f144e 0x5443438d810a2a 0x151c2ca8a530002 0xb8c6f08a0c8387))) (q (q (w 0x1b5c37089530f1a 0x2d8409482f705f2 0x232c0bcc4f302f2 0x225446182630386) (w 0x16542a38001025a 0x5e20e1cccb0bb6 0x4b42aa417984c6 0x70c166c5950a8e)) (q (w 0x1f420e1c04b0002 0x191c1c3ca61082a 0x27042c582190692 0x289c1158a5310b2) (w 0x165c2a3832f0ad2 0x9d3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(2,224857241894961),(4,1139547610493493461),(7,51682885140499),(9,115465624213971494951698470),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,4482939947130961613721524744781852),(23,6003855717101498010118267185831954),(36,96717976738310262203146249),(37,76473081513307031474987028),(38,572013783229685813),(41,84929621543246900267909127),(46,8191210140627507470471),(51,628943666177879460633012928647),(61,8560068465856640852101),(63,92915846799445),(65,53332488470545),(70,59243748473242993550229637),(72,74961518311336082767323284),(74,140203236384913),(75,1067447680156934276),(76,9187550532977523703905),(82,311994441502579288907440308268),(84,113260906021007),(95,761166616981053492),(96,1531274456545288211),(97,1013430876934627488),(99,574461608994011161171470721160),(104,117661972979867),(116,9445872502353861918882),(117,314470321581096005162735452204),(128,116560313417877),(129,262469584900286170263386636292),(130,140204713124045),(144,8191340761509778399382),(150,626472924070994128540091711656),(154,932333093527847048),(155,122058341245070),(156,119858781192347),(168,1148554809681158351),(171,1004423673719980172),(173,551314261058928102132513031504978164416578),(186,9445881507354093748384),(187,9445881507353825239200),(188,2576138398512518207489206525435924),(189,20605184100368234344513846969725632540),(190,945892588104301574292467490895),(203,1139547060267884750),(204,762659319474213650280250245124),(205,10773348927599370608644),(216,810742502202318980),(217,1026919682631073957),(218,1026915284316102788),(219,1026919682362613892),(221,1026920227353051177),(224,16711590036),(225,5132066193685544403899494328246292),(227,8744801638765108428936),(228,631419546256495266526410383522),(231,279249567927681041),(235,1035923583082487942),(237,108202919603131817482592293),(244,7748497031952146794153034841309236),(245,76775977064510340285644950),(246,140204713115744),(247,9187509991782569017477),(249,1049438230926401684),(252,76473118411300978417803400),(256,76473782494107422701142173),(258,1806001728584532012),(262,8523427187534893187208),(265,38387896242240905932324934),(266,1026923531727184040),(267,11843381705805891362864),(268,102266259734690),(271,60479649857553),(283,13209309965288424849455),(289,62870489056614781230874760),(291,101167217893526),(299,4685968442362444505105),(301,1333121018059104264),(302,1783483730447704105),(311,11879645328),(312,14021128846212858519629),(316,19949416080169151068422148),(318,9298203974172413362340),(325,4685959440113609343012),(331,117110136447109),(342,140204713124060),(350,12416524340),(357,27039899103714223679352012553544010041042642550788),(358,626472924034100615100884582484),(359,124807321944214),(360,32038858743756181790359570),(362,124258908332187),(363,12950091770787864870978),(364,9224389968032534347963),(381,756690505009790997),(382,1819524075560353845),(384,9408654724793481052317),(394,9445881522747927412910),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,1459212463857246212),(403,1459221259950268420),(413,71632581495848822443917348),(417,1468220762757849094),(418,127008694296791),(428,1035945575865442438),(430,66498779337645340180627590),(438,153937332576278),(450,495455339148984400),(451,75567014328905510956925115),(453,32040297639337375192899590),(454,122106193731505510311919660),(455,15053020595190753755202),(457,923326993851793540),(459,932334193106534532),(461,986377388634980484),(462,4686036001307274756137),(463,119860593524899),(467,129672347174268019105546306),(472,9445872495206566863053),(479,77078356079875578978869396),(489,8301953676907440742550),(493,314466089639624962973710204932),(527,981902380739747986),(539,70126147164367078200475797),(552,6896281739058667973788143892611076),(558,1139534415213011140),(568,1022608598670405184976264552530),(573,1148538315932745878),(575,126035128804232467466305562),(580,136904768659640),(582,9371954918370892693659),(583,32039670540121858879045636),(591,4058770141607484588068),(599,202317521879085),(624,1143997328278978686),(625,1135030266232471708),(628,9335169524862008729813),(638,311992929939422362203222278210),(645,140754468757724),(658,4686035998007800537108),(670,33249444991014926211686420),(676,15436906723),(678,9335174024612069245012),(679,202317388062737),(684,1603336998922854436),(686,77077581330115491655917730),(691,1139527816062607517),(703,1612380483202375750),(704,131407277514926),(705,207993875794555023565875363844),(706,9408961004756541432034),(707,15385071001762416369684),(725,14056914439506230026281),(730,1616862093603823717),(731,32946955232168386186657838),(732,14093884496543895789647),(733,8227734298966704652336),(740,14021056788617746849869),(741,13429788191944442740780),(746,138554371768492),(747,130307430383788),(748,138554371571884),(756,25994340330651076257693700),(758,9372022476764356272297),(763,139654017630414),(764,131407076245678),(765,139654017433774),(766,193520556802065),(779,1927607717301207090),(792,1148557009912266936),(800,14352134411077055889466),(805,1148555905367113890),(806,1144052860663316666),(809,3763487110841554223108),(812,67101729398244386383511697),(818,193528073035870),(826,15975335260535250034708),(843,116558702215221),(844,255046177085610725577148669990),(845,8560320698775009263749),(846,138552692867125),(847,153935184723973),(848,1585336894333083677),(849,571992680460304647119763963944),(850,1823994134176776196),(851,32038969428721473016610820),(852,1842008532686258180),(853,7748447747163028619411),(854,1153061709319880894),(855,140754200338657),(856,9408843893572164190248),(857,3547445),(858,1751958533056086060),(859,3579091736498750930966),(860,136349105856521),(861,19948751844240868136501252),(862,3318025),(863,7748727289405614060789395989651478),(865,3318029),(866,3481873),(867,3547409),(868,1769972931565568044),(869,208915598762076),(870,18791702536),(871,3318037),(873,3173137230899041058820),(874,3318039),(877,12618144956902162473030),(879,3514649),(880,3547417),(881,123709958054101),(882,3318043),(883,8560226112736332939399),(884,626467786025539740936940306589),(885,3252517),(888,17614360247760827689729412805945384964),(889,9335097461761620312148),(890,124828379849043371237236818),(893,9371909852130196578344),(894,13578244849509985550383),(896,3547433),(897,14352044320389790793794),(898,14499618272979467206722),(899,137454121820307),(900,3689691127350883926025),(901,414377900465373204),(902,1842030525603495980),(903,14942340130748496445506),(904,1878068121400131634),(906,423386198426435604),(909,14056905428455328612372),(910,122060287959250),(911,391842307055452179),(912,3350845),(914,4649056922773817245740),(916,487301963791058876397327453678848872620036),(922,3547457),(923,3252549),(925,3252551),(926,3318085),(929,3318087),(930,3318097),(934,14295474323),(935,1711436585126035507),(936,1153061709319626942),(937,3318109),(938,3449113),(940,1896041834153820196),(943,1616862093402497118),(945,3514709),(947,117108525678739),(949,12080873597),(951,3514711),(953,80273342496875),(955,77380587521266239709380660),(956,756685010740740136),(957,105006112079889),(958,13134536697925339521029),(959,1026900988382969956),(962,1711489362825265260),(964,3514721),(965,954843394345042004),(968,15385071001765033975876),(969,3449189),(970,3481957),(972,626467786025566774630070681732),(974,3449191),(975,3481959),(978,9482775008696390197398),(979,307042076661112988414421516332),(981,1134987379439861884),(986,3481969),(987,1143994578694602878),(990,9445746396616225063069),(991,963850593599782998),(992,1035908187637710950),(993,1008886589873487968),(994,810728206269186100),(995,657604719426961424),(996,127005539819670),(997,4422080338314117699579800034803847),(998,9335065928322052685958),(999,16912711733),(1000,136354073264332),(1001,1337628469735735332),(1003,12148048020),(1004,210015244632123),(1010,140754468700371),(1016,9445872497405791477908),(1019,9445872500154570547348),(1029,16913375373),(1034,138001058799764),(1041,1013430876867526816),(1045,136901949825159),(1047,1121518367436087446),(1049,285877394561786716480683792761437808426757749838413844),(1052,127008492937429),(1053,125908847091925),(1055,9408960992110882447510),(1057,269899643983874462136911577092),(1059,1121520016703266951),(1060,32040223973969267557703684),(1061,32040297760945562395926534),(1062,1035926878865449012),(1063,1116972981131706408),(1064,1720497661725851751),(1066,945861151864216600953060286551),(1067,972895730300788883),(1069,123314344747336099095494722),(1071,13134545706772720951337),(1075,163284725137456),(1082,841827035181132546334219354116),(1087,486442088821719057),(1094,137454121533523),(1099,1914089222039158820),(1101,1391671665264181284),(1103,17114521813),(1105,101167217918085),(1107,1747442840008957956),(1108,101553310987325458780332041),(1109,8523413694878959665321),(1112,136349240836228),(1114,15385147562959034818596),(1116,139654017458350),(1122,122414069709922598025052166),(1130,202317387923497),(1137,1711436585126060123),(1143,123323420671528301392281666),(1148,1842020080779714564),(1153,2150175605558518084890695901233196),(1155,14647012054641986838534),(1157,1720444885033345118),(1161,12618036870511105556559),(1162,9335178537559157022773),(1163,2892073),(1164,2892057),(1165,4612122919273994035222),(1166,104465954152598),(1167,1720444885033271358),(1168,69826169782320),(1169,1823994134915096582),(1170,1720444882952806462),(1171,71335183677961894102368301),(1172,3416421),(1173,3023205),(1175,423386198426435592),(1176,9408812373322977894598),(1177,3383639),(1178,3416445),(1179,4612235516962065334364),(1180,4612235513113774637133),(1181,77380587498699308606930992),(1182,131401304367238),(1183,1071984270166614182),(1184,1720444884832018494),(1185,486442092244607024),(1186,1153061708313116883),(1187,1265563178176782358),(1188,1013432525396541492),(1189,4686022493256701829161),(1190,1130524467246309524),(1191,1148557009912430812),(1192,12544348973408069525524),(1193,3383679),(1194,3137917),(1195,815249400431542409),(1196,815239504021577868),(1197,123709488226454),(1198,972894631594459269),(1199,101166815191190),(1200,4612235516961729675312),(1201,4612235518062315143248),(1202,1612349146651205702),(1203,119309091897396),(1204,140754200232105),(1205,222108462784561),(1206,436900843653070865),(1207,138553498271797),(1208,140754603188444),(1209,8818579617206003564698),(1210,4686022494356415168604),(1212,1148557009912398040),(1213,8265114191818946035808),(1214,14646949005897947717636),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1220,1616862092127354942),(1221,1044962122311188649),(1222,1044962122311327910),(1223,4686036005155565453360),(1224,53332622688273),(1225,1153060607123431581),(1226,1040450275608510614),(1227,3449173),(1228,1121520016703504534),(1229,115465033918161135642271766),(1230,1013428677710069965),(1231,140204713124076),(1232,122060287959175),(1233,140202229817479),(1234,136904298635433),(1235,3137857),(1236,140204712927452),(1237,990910679573176468),(1238,139104999932013),(1239,111234163051921926785728560),(1240,945882303675396962261567692846),(1241,1148545463832322223),(1242,3023207),(1243,136903694680233),(1244,959375034605666356),(1245,1148555356684542047),(1246,226505905651792),(1247,262470492037476332793191841836),(1248,1071984270167023791),(1249,101167217746067),(1250,117110337872019),(1251,968383332164452484),(1252,14906410433264178561068),(1255,21476401200),(1256,9335025395928627650708),(1257,7383671118877702654951694163902508),(1258,3023169),(1259,3416373),(1260,572013783833624624),(1261,75264118800221847940300956),(1262,25692699239112873404039188),(1263,30528513261094473547677716),(1264,30528992889958886600376340),(1265,3579082728199984545812),(1266,118761685926023),(1267,139648446742581),(1268,1117016417478754461),(1269,140200551743650),(1270,25703202864),(1271,1148557009912398008),(1272,972895730301034646),(1273,1044936279962443912),(1274,140754468700269),(1276,3383655),(1277,1720444883154198590),(1278,116010826121366),(1279,140754200363189),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,140204712927445),(1283,1612349146651058246),(1284,1040432680804884615),(1285,1724939137335468070),(1287,572025879065509936),(1288,115465033918153988346724374),(1289,7969952822025031950483),(1290,12349513876),(1291,1017935026519163058),(1292,139654889193525),(1293,972894631258988692),(1294,9482770505089715798069),(1295,9482765988852080984242),(1297,2629929),(1298,628941247698974383220416757902),(1299,1044961022799683748),(1300,1715922041267961924),(1301,136904768684213),(1302,136904768659637),(1303,3449175),(1304,3137879),(1305,8302034753247149424800),(1306,1148557009912447198),(1307,1139536613564719249),(1308,136354543165644),(1309,9298203974172413624516),(1310,76171071437359852419358856),(1311,3449129),(1312,3023145),(1313,1661854653530554404),(1314,33551491928950896100589612),(1316,76170886956420413016080517),(1317,37782953658532082238308398),(1318,125906229469332),(1319,12618144956902162448454),(1320,139102919516317),(1321,1139538264443338957),(1323,62871706505693199774892168),(1324,2629913),(1325,8744783632610385698964),(1326,4686022487209388245054),(1328,137454121795771),(1329,990910679572709445),(1330,37480611379034499618013212),(1331,10920927384338698674214),(1332,9408965508355497230498),(1334,226505905651804),(1335,188572754493532),(1336,3579091739247999860806),(1337,117658214178902),(1338,1139534965237235890),(1339,462804790350093481308189430282135533568004),(1340,202326045212720),(1341,1661854653530554376),(1342,911161349156650691078725697564),(1343,1153058409375523029),(1344,140754200363221),(1345,153934379532305),(1347,120411020517526),(1348,193520556818449),(1349,1711436586065633372),(1350,262474421489161483201370275844),(1351,8560262142083107954821),(1352,1787965337157812228),(1353,436899197473169428),(1354,34088081866772),(1355,1531274456545517588),(1356,1157565308677652533),(1358,4686035998007800537158),(1359,1144051206965936180),(1360,18791718932),(1361,15385147574503101579341),(1362,7969930302377627287687),(1363,12349513892),(1364,15237506057473788264470),(1365,125906430894253),(1366,14942254549157745410052),(1367,77380587534779236272545940),(1368,98967321813032),(1369,1783483730447679532),(1370,37783433354950489835978772),(1371,2150190453584585897409895756611588),(1372,140754200355041),(1373,1459212464192790532),(1374,14610298737421724516418),(1375,1771072098453525004296),(1376,486442092244631600),(1377,1819524075560099884),(1379,9224371956933029675165),(1380,1148538865957093533),(1381,1333121018595975206),(1383,16711590021),(1384,1387155418031472676),(1385,871613155500394659892387553359),(1386,16711590052),(1387,13209454080476299665487),(1388,1126004372998078621),(1389,136901949825174),(1390,9335097462319832473764),(1391,1531332180906229780),(1392,841869352861222924863956205588),(1394,1720444884832018526),(1395,1265558230038773780),(1397,8191210140627708854419),(1398,8301827546427839053960),(1399,16711589925),(1400,9408979025202096021672),(1401,101167217917973),(1402,103370500236973927715029079),(1403,4685968442363652587568),(1404,3481897),(1405,19931512840),(1406,4686036005155095838768),(1407,140204511707358),(1408,2941269),(1409,16644276277),(1410,1139547610023633080),(1411,140204444131478),(1412,1121523316177813670),(1413,8117346603139205333137),(1414,631419243840446821342454792354),(1415,1013430327178879174),(1417,118761685827731),(1419,140754603163873),(1420,136904567357624),(1421,136904567431352),(1422,515039277629059442638784151688),(1423,7748194942240954539450896461873196),(1424,138548599619708),(1425,1468220762757849127),(1426,139104932913377),(1427,139654017376430),(1428,130307430383781),(1429,4058770141607283441712),(1430,153934379515921),(1431,136904701567160),(1432,136904701649080),(1433,4058770141607283261478),(1434,69521019982594984262156422),(1435,1153045214430691535),(1436,1612356293946564678),(1437,14094442976985704554590),(1438,9445746394417134698656),(1439,77379554463061318959366301),(1440,77379554476576516559077533),(1441,1121523316177961144),(1442,127005942497455),(1443,1540347076876484630),(1444,115465624213971494951764030),(1445,1035944471051493460),(1446,1035945576267300947),(1447,1044962122310688903),(1448,124806919266468),(1449,4686036004055449993264),(1450,9408852906269715513494),(1452,9150521906049991196817),(1453,1153061709118161007),(1456,572017632124321840),(1457,76473819184912146277613718),(1458,1612349146651205670),(1459,9408852906269715611798),(1460,115465624470698665555320926),(1461,8117540287063797440669),(1462,1657394489109307440),(1463,101167016493119),(1464,140204377366732),(1465,139104060407931),(1466,9335025395928627847325),(1467,1071978770998018193),(1468,6494006103054195196039),(1469,77078171576397250046582941),(1470,1333122117302255623),(1471,38387453520385336395939878),(1472,9335065929974743187604),(1473,1720444885033402430),(1474,138553901416550),(1475,77380587570812985120686244),(1476,16644177969),(1478,16711876777),(1479,123324010841229073163264048),(1480,1148536666665402575),(1481,15053020599039849799746),(1483,64079746868077093224218708),(1484,1657385142790520909),(1485,1130522268155822230),(1486,153933574111237),(1487,1139529467276443853),(1488,139654017433777),(1490,24696938544),(1491,1148557009174143198),(1492,8117540287063797440645),(1493,3023129),(1494,118209647976595),(1495,136354408882380),(1496,16644276349),(1497,140754200363177),(1498,196821105041475),(1499,1612358492500041798),(1500,4686035998008270356542),(1501,572010485097603134),(1502,1531277205727518788),(1503,193520556802127),(1504,1585336894333083733),(1505,911234490275600572310266429481),(1506,1153061709319692478),(1507,1044962122512343215),(1508,1144034165945630846),(1509,1612358493842235462),(1510,140200082030615),(1511,7674638256169058181253),(1512,216195324518236177),(1513,193520556802125),(1514,950360688592978068),(1515,968383331761438748),(1516,195729983045699),(1517,1585335794821406800),(1518,9150557956290641444996),(1519,15385147562958699274317),(1520,972895730905170070),(1521,3099395315889445421062),(1522,122060220833942),(1524,195720251220004),(1525,153937332477957),(1526,115465033918169381509677135),(1527,1612345298024800335),(1528,1837514832556367876),(1529,1135029716073300092),(1530,1603340847884836932),(1531,990878239818940556),(1533,210015244607582),(1535,21475344401),(1536,1071984270167023831),(1537,14094897809210108289103),(1538,108312969494662),(1539,126454307012661),(1540,1333121018260430853),(1541,1121527164602867925),(1543,1265537886321950728),(1544,12581165902558564524052),(1545,216195324518236168),(1546,1720480069539807326),(1547,118210252128422),(1548,972895727079120967),(1549,15385147574503235821645),(1550,8043748802220791185540),(1551,12064648055249806393410),(1552,1139515171880190109),(1553,1819512527466668073),(1554,981902380337037398),(1555,1445725307562344510),(1556,14758836480121525108782),(1557,127243943974902352740499493),(1558,63473212927221098099327446318045315116),(1559,9335097462319832539309),(1560,138001461330070),(1561,1589840494832894014),(1562,1531279404817883141),(1564,238049972002821),(1565,139104060407995),(1566,1720506457818873950),(1567,886432171481282684980134993958),(1568,1121521663688933544),(1569,1153060609606770845),(1570,122408425186410819356295234),(1571,119688342092277903713206338),(1572,1004420928631717972),(1573,1121517267924459668),(1574,140202162454706),(1575,140202162454709),(1576,216195324652470280),(1577,9445746397715736682656),(1578,990878239617589381),(1579,1657393389127729200),(1580,9408965499558397796542),(1581,626472621839539224330089185333),(1582,1585335794821480533),(1583,1585335794821480477),(1584,12349513891),(1585,154487894032464),(1586,743153318653927441),(1587,15385147562959034818628),(1588,959366236432547868),(1590,7859209291242790887558),(1591,1661881595122647120),(1592,1062975419496824969),(1593,1044953874564259973),(1594,1711436585126035547),(1595,118761685926095),(1597,1044953874766020741),(1598,70126110225840185393381574),(1599,27649359920),(1601,9445881521098660233422),(1602,3579091739247865643028),(1603,9445881522747927675086),(1604,140754200232117),(1605,972890232742617221),(1607,564565947730748943468252504199),(1608,1720444885033402462),(1609,959367887847833757),(1610,1153045214162182304),(1611,4686036004056188305456),(1612,1860056472005361702),(1614,1035950524204638342),(1615,127008090284179),(1616,9335065929974743072916),(1617,9335047913923944972316),(1618,3579091739247999860758),(1620,7342560826347343609896),(1621,9445872512790967345239),(1622,59380138213393),(1623,1720444883556876350),(1624,202866405638224),(1625,495449291499372592),(1626,118761685311583),(1627,2150175607069896720337864199553028),(1629,1139548160047939757),(1630,136904567357609),(1631,1121526065091354820),(1632,92369111253032),(1633,972895731307823254),(1634,6678478045741919027240),(1635,1121523316177813639),(1637,1121527164602982497),(1638,1720444882952806479),(1639,33249260510085932839911446),(1640,9187523510828929777860),(1641,1126026365982359730),(1642,136904567333048),(1643,136904768676024),(1644,136904567349432),(1645,1031448024491663570),(1646,1153060608667295957),(1647,127005942497415),(1648,1603340847884836900),(1649,3579091739248268337174),(1650,1126026915805282482),(1651,990910679573217413),(1653,1040432680335081607),(1654,9335025395925070807173),(1655,990910679572783237),(1656,8302034753247350751377),(1657,8302034753247350358161),(1658,1148545463832297679),(1659,1031443076219551892),(1660,1603336997177827369),(1661,70126147164355531113824388),(1662,140754468577477),(1663,8560329700476840345736),(1664,1139548160517644445),(1665,30528992813381748808515604),(1666,972895731106570390),(1667,423386199433068564),(1668,1148557009912316094),(1669,140754200355032),(1670,972894631594926228),(1672,175926021529617),(1673,1148554809748234456),(1674,140754200338648),(1675,125908511531156),(1676,1153058409308528856),(1677,8302007727800557535380),(1679,9445881507353825247377),(1680,1130525566757953671),(1681,136903627808903),(1682,130307430326444),(1683,140754200363223),(1684,1121518367436087431),(1685,972895731106242695),(1686,4058770140507771895876),(1687,9445881507354093748381),(1689,92369446150184),(1692,139102651064525),(1693,15101255815),(1694,8302034753247350726816),(1695,1031445275444158612),(1696,990910679572709523),(1697,1148557008368713906),(1698,1031443076219043987),(1699,127008962322565),(1702,9408852908469007302810),(1703,8302034753247350751389),(1704,8302034751047790600349),(1705,140754200223928),(1706,202317522141225),(1707,1914090322020401200),(1708,4685968444013859700798),(1709,8560320693277451485382),(1710,8560329700476370673800),(1711,8228220748206714683528),(1712,1148557009912365228),(1713,1071984270166999175),(1714,999919528296767638),(1715,70126147096801536703266948),(1716,8560329682881567031432),(1717,140199679279254),(1718,140200082030758),(1719,9335065929974743187652),(1720,1040432680939102358),(1723,98967322140813),(1725,1657385143259996197),(1726,8523224517305122979973),(1727,7969952820925654245509),(1728,981901280825409620),(1729,10330555025432120459270),(1730,1540282755446358035),(1731,4686036004055785652309),(1732,71335183677961894102401192),(1733,2535563671855448907461402672087084),(1734,127008962560169),(1735,1121513417351659677),(1736,4686036005155297280092),(1737,4686036005155297280085),(1739,959366236768223379),(1740,123709689569415),(1741,139104060408019),(1742,16040902799),(1744,1720444885033271343),(1745,463924093772226582),(1746,1540340480276619286),(1747,140204444491960),(1748,1603336999258398788),(1749,1121517267790217364),(1750,1044961021927252132),(1751,77077802650529023699435670),(1752,1148554809278390456),(1753,139104932864184),(1754,4612122914325990129684),(1755,14093884498193163231319),(1756,97868280283286),(1758,1031445275242807444),(1759,8744801644812892143752),(1760,8560320698774741164228),(1761,136904768684201),(1762,15906668685),(1763,193520556744781),(1764,17181909161),(1767,9482775003198496850098),(1768,1148555359436914863),(1772,1076464776895651990),(1773,4686022490508124471376),(1774,999917878961823879),(1776,1720444884026613847),(1778,2576128491667288936085707345477676),(1779,1013429776952729733),(1780,17114833121),(1781,1022438075987951764),(1782,193520556818509),(1783,12876304794493026664514),(1784,130857387729111),(1785,2150098842092411620113823582699524),(1786,130857387729065),(1787,8412679160296561352741),(1788,4685936921015491215398),(1789,1612345298024652847),(1791,32038674249289998237229062),(1792,140754468700379),(1793,16711868585),(1794,1139547610023649464),(1796,14093884489946423287870),(1797,1008926177124515936),(1800,122060287959187),(1801,11363649242107862130708),(1802,8560118009301034123397),(1803,116558701961237),(1804,1144041311294529686),(1805,1135026966690889852),(1807,119687567288493311217205314),(1808,9187334327205899813014),(1809,8744770122914773704864),(1810,7969930297429825069189),(1811,8117540287063663362181),(1812,871594420434165997898608394260),(1813,10920927384338698674184),(1815,1720444885033345086),(1816,137454121795765),(1817,4686036001307274756144),(1818,1013431426018943123),(1819,1261055727171174407),(1820,98538375230493961503506473),(1821,1333091880732508177),(1822,202316515500080),(1823,6937173413731375992848760355668055),(1824,1148557008301703358),(1825,1012738319093439253098075930628),(1826,15385134050510213890067),(1827,7342691439533838475398),(1828,8191327264456402321558),(1830,15237452008780970213426),(1831,224857241853998),(1832,262472608211103519599787155502),(1833,2150190453584401461496005454520324),(1834,122060287959238),(1835,309517049676330112222436474926),(1837,97318457409577),(1838,1711436585126027349),(1839,940932357460450251106844975108),(1840,402911936794586905668454704529741002719236),(1845,33249260523574189116170278),(1846,1783494179029368876),(1847,2150158270771006118244577152696359),(1848,1333091880732491793),(1853,115461750888668850079776862),(1854,3689691126247949647876),(1855,30226355566146061204504580),(1859,1044961022799421573),(1860,21475344431),(1861,402911936794673563889425295793762731180036),(1864,153934379532295),(1865,138549739823144),(1866,77078245408419437501218966),(1867,9408965503957450621078),(1868,1044962122311188615),(1870,227056332455986),(1873,1720444882952634415),(1874,7305658333200229924999),(1876,13429788191944442880044),(1878,77078245372382394145046678),(1880,71335072983970160288530573),(1882,12752191651),(1883,1319609671501783044),(1884,9371990951566763212966),(1886,981897982156111924),(1887,104465954029703),(1888,10920936388789107236900),(1890,1135030815786934396),(1892,1035947774888738918),(1893,1026919682362613909),(1894,7139670654000441053934441030262788),(1895,233653603762224),(1896,981897982156013608),(1897,9445872513898734297293),(1898,59243416400319521383055493),(1901,74961444515354237740400785),(1902,222108462784558),(1903,1135006070466060309),(1904,92369446740008),(1905,1008905279020638229),(1907,1603338098971279396),(1908,1153060609606852781),(1909,9445746397716005126301),(1912,262470492037476332793191899182),(1913,1013408883010084885),(1915,783720904035377307),(1916,66497340275413366634348689),(1917,15369412777),(1918,12819202210),(1921,1932095923027591238),(1924,1657381293090275375),(1925,9445746397715736690845),(1927,1062190941012775684812911058965),(1928,981902380739747989),(1929,1040435979876712617),(1931,9408956501706602660044),(1932,1148554259522642124),(1933,123155436830816),(1934,1842018981268070406),(1935,1720444884831682607),(1936,119860459266183),(1937,1720444883556876379),(1939,1657394489108856879),(1940,16644235396),(1941,9335065932723052249140),(1944,76775608134158308070506665),(1945,136349911523349),(1946,9371986446864805601430),(1949,202318663221295),(1950,194071184932912),(1952,140754603188431),(1953,70126184012817578937352326),(1955,1657385142521823249),(1957,262470492369526738817313333252),(1958,16711950505),(1959,1117016417277452494),(1961,1121490876557967510),(1962,314468808837257363755238744070),(1963,12544168821173281521669),(1966,7342632901535245418628),(1974,140204511576175),(1977,123155772080181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26cc67a83870431 0x176c0bc890f0c86 0x289c2b4822b09d2 0x151c2cb8a53065e) (w 0x231c42c88af1202 0xf465043878002 0xcbc51384690f32 0xe1c47285470b2e)) (q (w 0x12c0e18001118e 0xe1e2ca812c8387 0x40e1887710d2 0x22020e1c04b0a8e) (w 0x40e1888f070e 0x14aa025c04b0a8e 0x105c4e841c39e7a 0x1dc752438781e2))) (q (q (w 0x7541a8811509d3 0x1bbe48c81228aab 0x1a6c393c03d0885 0x16f45c347498672) (w 0x1d763548b928e97 0x224a3b6c5ef0d09 0x1a4a3f1c30705ca 0xd4427447ff860e)) (q (w 0xf3432944e983aa 0x2b0c4b5830c9007 0x21c07b8152906b 0x22b607b87cc9143) (w 0x289a496c0a102cd 0x2e24b5c5470b2e 0x25de050816707ae 0x25fe2e683350add)))) (q (q (q (w 0x1c1c67380fd0879 0x3b724c3c645082a 0x37b429585e502b6 0x1e344cd8ccd0a4e) (w 0x1b84499895308e2 0x13cc08381230dae 0xb044f788cb1c32 0x230c46388bd0b3a)) (q (w 0x7340008573112a 0x27362ce8bb29397 0x1e940f549f79606 0x24540f5c1cd0582) (w 0x41c4fb86550cae 0x273465549f789b6 0x16741608488941b 0x243c3f1876c9443))) (q (q (w 0x288441287d10edb 0x13ac2798a0d0caa 0x48c370878d0a4e 0x136c26284d713ee) (w 0x56c29547e3892a 0xf0c17e85271bda 0x1fb43e88a2f0f12 0x3bf433785d30fd2)) (q (w 0x24044578859121e 0x30c46b882f50582 0x18740e68573020e 0x19be32186450c6e) (w 0x1b5c49989530d7d 0x19bc4e6890f0246 0x198432e8a0d0c86 0x3c5a337c1cd0a16))))) (q (q (q (q (w 0x1a4c5b886851592 0x2dec34946bf8ba6 0x1a940ca88f112fe 0x1afc10c82311dba) (w 0xa3c0c382e5104a 0x188431182810cbe 0x240415d8c3104e6 0x42c3ff8859115e)) (q (w 0x19bc0e681070212 0x2c342758da48fff 0x1afc10c86931ba2 0x188c3108c3110b2) (w 0xb9441282bb0502 0x19bc0e68c310cbe 0x1afe09186d71266 0xbd41838a11121d))) (q (q (w 0x48c36b89531266 0xfcc62a880492ff 0x18140b58b8893ef 0x1a1410085db14b6) (w 0x27dc29584eb1ba2 0x16f4321885901ee 0x1b743da8b031e52 0x197c09186e10f1a)) (q (w 0x25fc35f86930c86 0x1f8c3378a210ffe 0x1f4235fc04b1396 0x19ba3f1c4c509ae) (w 0x19be5068527092a 0x1db23ffcaa103d5 0x149c41284eb09e6 0x125426d86550fc6)))) (q (q (q (w 0x72403d88b08cab 0xfcc402859f09d2 0x35ac31082810506 0x21640e6852b0d26) (w 0x89c2cf81f680f7 0x86432f81cd0456 0x190c6b58dd10502 0x1ec27584f3121e)) (q (w 0x48c03481070caa 0x19bc3ff88590252 0x1afc38c86df0f12 0x1ee02589cb039a) (w 0x272c03d8a2111c9 0x259c6e1407b8096 0x403d888f0b3a 0x1a344e6407b8096))) (q (q (w 0x19145cf87d08393 0x2cdc32e84e98c36 0x231c26681c908d2 0x19a32ac0010392) (w 0x296c07b88b1109e 0x1d9c06184e9122a 0xb9462d882502da 0x11a426681c903b2)) (q (w 0x4544568f2889d3 0x216417284e9104a 0x40e488c70392 0x167c0e48689111e) (w 0x12e025807b0caa 0x1ee115822703ed 0x176c2c8893f15e9 0x1834492866b05ea)))))) (q (q (q (q (q (w 0x254c49984f308e2 0x133426a881688e3 0x83c798858c89d3 0x37d232ac1cd030a) (w 0x57405945ed8bda 0xb741748a0282bb 0xb841778a028cdf 0x1afe015855685c3)) (q (w 0x7fe41a81ff1db9 0x1e4033476d8d4a 0x26a2033c59f022a 0x3c43e244e989d2) (w 0x20d607888b08fff 0x1222456c3291471 0x24fe45e89258b36 0x166c540497f8002))) (q (q (w 0x273626d865c9397 0x1fda4fbc6871395 0x11a469f4a0d88d2 0x12c06a8a0c9423) (w 0x136c3f289d0948f 0x18dc61e8e3e8fcb 0x254c60a86190c3a 0x29564e686371266)) (q (w 0xe7c00e8021062d 0x1db252fc339066a 0x29ae06c80e300da 0x792523ca4711c9) (w 0x291c463428d851a 0x73452a4a478002 0x5ac5574a5589e6 0x56c3b787ed10aa)))) (q (q (q (w 0x7fc40283eb0e1e 0x149c5448ded0a56 0x136c52a872b0f02 0x15cc48088af104a) (w 0x734238415b89e6 0x37c06a815a90ab 0xc5a0adca470096 0xcc47944a558662)) (q (w 0x273430d8b3b0882 0x2a1626d84f312a6 0x29ac0ff8aad024d 0x364071872b0dae) (w 0x22bc43b8a851537 0x37c06a88251202 0x291c025815b058a 0x1f320adc001118e))) (q (q (w 0x1db2033c46900ce 0x1db606c80e30216 0x3542cf865500cd 0x2d1c22040678cc6) (w 0xd4430f898a8cab 0x11a42cf87cd13a2 0x198c0338692948f 0x27f2033c04b02b6)) (q (w 0x1f345c081d5022a 0xb1442c8a8588d2 0x198c34980d500ce 0x4463804b02b6) (w 0x2bc363878c80cf 0x266c036880282b7 0x223a401c127089e 0x42c748406780ce))))) (q (q (q (q (w 0x191420a8ac69543 0x101c6d54aad89b6 0x7ac5d94aaf8896 0x288403341eb8b3a) (w 0x31c12889ce9443 0x2a2403487f903f6 0x1cac36b8781024e 0x22f4238810709e6)) (q (w 0xb040e481cd03d6 0x16740008a21107a 0x11ac3fb41c980ce 0x2be414647f78d1a) (w 0x194a4e7c1270dba 0xcc422687c3008a 0x27441c38443080e 0x136c2b984f908da))) (q (q (w 0x3643fb80df1036 0x136c55780d501c6 0x3543fb80df1036 0x63c46e46539266) (w 0x1bca3e1c59503ca 0xb363e182cd1c56 0x4743b6872f147e 0x2274033804b0002)) (q (w 0x1bce436826311c2 0x1cac37b8a6b0599 0x21b413186f30ca6 0x43fb889d11c2) (w 0x724033804b01aa 0x29ac13189ce859b 0x38c40186df0e66 0xc444a98bfb01b2)))) (q (q (q (w 0x194e49984f3089e 0x101c23689d1101e 0x37c06a85730896 0x1a8a379c93309e6) (w 0x293a351c80f19da 0xb2a3e1c3110626 0xbdc5618a3f0312 0x98c3b683db0e5e)) (q (w 0x36408580e30d4a 0xa8c15386a30f86 0x166c236848908e2 0x24cc4a98bfb0de6) (w 0xb2e27980df01aa 0x105c20a839f0631 0xd241a883310652 0x11b41c08383087a))) (q (q (w 0x60418d46a38b36 0x187c20b858f169e 0x10f4221803906c2 0xe62cd846d0d46) (w 0x149c295849507d2 0x354165878106c3 0x724033804b09e6 0x42a642cb859a)) (q (w 0x28fc0c481dc859b 0x1a941ed872f1586 0x194c085811d0eda 0x2a6c2cd84710372) (w 0x38c2b98263059a 0x21a4461889501b2 0x12c03382cb0002 0x310c6c041898392))))))) (q (q (q (q (q (q (w 0x2641ec8ebc8393 0xe430f84150652 0x259c4e884430b36 0x220426d87f7110a) (w 0x77606a80011022 0x98c17482dd0719 0xd6c74c831a8597 0xe4198861f082e)) (q (w 0xb362cd8443087a 0xe34401810b1245 0xb74370893312a6 0x149c3c6878105d2) (w 0x218c13182cd092a 0x35c06e8967171a 0x21f4445857303ba 0x1fdc44284f31062))) (q (q (w 0x19c06a80011102 0x2a12033c1890096 0x28320c4c68910c2 0x776414881b0d12) (w 0x291c16281891419 0x19c02580d510c2 0x1a2423487e48313 0x62602580d50312)) (q (w 0x27321edc23f14f1 0x62447244718c86 0x35403380df03ba 0x13a445e41898096) (w 0x19c00081891196 0x243a0c4c04b01be 0x8e435341dd80ce 0x153606f882489d3)))) (q (q (q (w 0x188c0ea8a550881 0x136c3b382b50572 0x175a329c3071d6a 0x36f41948d0100f6) (w 0x167c26d86430882 0x136c22089d106de 0x23c5fb82ba80f7 0xd4418c87d10cf2)) (q (w 0x10544c58cf50b1a 0x1ec311861f082e 0x11c426d81cd0b3e 0x21fc402407b90b2) (w 0x296c0c7816b06df 0x80468088f10b7a 0xcc42208623168a 0x136c32186531e52))) (q (q (w 0xb1403d887710b2 0x12c2a680d500f6 0x86203dc18903ba 0x231a0c4cad90ba6) (w 0xb3203dc00100f6 0x1c0414641dd88da 0x20a426d81dc851b 0x35403d886101be)) (q (w 0x28d20eec0670096 0x772166c5ef0a3a 0x7220eec07b13ee 0x1a1c32182cd020a) (w 0x40ee88cb102e 0x1ec02580df00ce 0x3af203dc88f0097 0x224a0e4c4c509ae))))) (q (q (q (q (w 0x12c440807b13ee 0x112a03dc00100ce 0xb3627b81dd881e 0x1a92238c16b1df1) (w 0x12a44df454d84ee 0x98c13387f28ca7 0x1bce04d80b28d47 0x13143b6c4150875)) (q (w 0x200e31182b28fcb 0x25dc0af848d02cd 0x1054312448d813e 0x21660c18185073e) (w 0x14da4bbc61b0875 0x3f24fbc46907ee 0xff429b4a21818a 0x186c6b74a4788d2))) (q (q (w 0x337432e8561149f 0xe7c18d4561899a 0x11ac2b0800894ab 0x296e254852c8ac3) (w 0x2312129c2530619 0x94a462c923001e 0x3784387425385f2 0xb2c350870e9247)) (q (w 0x183437a42cb9bda 0x25dc32e46f595ca 0x29ae630883092ef 0xdfa53cc23f0e49) (w 0xfc452d4a858696 0x136c07c83be94b7 0x12ee6f784ba877f 0x2e7254dc07111f1)))) (q (q (q (w 0x1c434f4aaf80e2 0x177c19f8964958b 0x24cc0be852a958f 0x1044226417d92a6) (w 0x212a566c8f90d52 0x13e224844b009e 0x2b8e1ff83f91da1 0x2ba61ff83f91791)) (q (w 0x164257ac61f0add 0x126c5c94b0d83aa 0x3782588c52b0a4e 0xfe46ae4b158bba) (w 0x2d1e30f8a529677 0x2d3e07180d90d51 0x2d5e2d2832f06f9 0x1bd20fcc5a503f1))) (q (q (w 0x65435f46f592a6 0x1a7c35241958d3e 0x1afe3878edc8d3f 0x13825aec5a5144d) (w 0x5c18d44e1821e 0x2b2620a8ac896bf 0x2e1e1c1805b06f1 0x7925c4c1150575)) (q (w 0x113a024cacb0092 0x36125c5c10b0682 0x5c46794b958822 0x42c1a08aa8973b) (w 0x2e8e1328e709553 0x2f2632f8b290539 0x24ba5c4c1d51711 0x24be085806d0682)))))) (q (q (q (q (q (w 0x188c68083b91791 0x2f265ba84430c36 0x136c07c85670c56 0x175e67e85d697cf) (w 0x16245fcc3df0bf1 0x186c618845b0496 0x2eca2c4c6810d06 0x24123d2c59d0f4a)) (q (w 0x2ff63438bb385ce 0x5c00e80210045 0x10f4686851108ae 0x20bc41f841308c2) (w 0x35407380df1186 0x104c230895c8047 0x46c3b980e71186 0x222c01180d50226))) (q (q (w 0x242446980d50382 0x1ec41318602907f 0x161e2d785ad0b0e 0x161c4768bfd1a31) (w 0x24243d2887308ce 0x30362328d128f4b 0x2cba3d2c1190f49 0x20fc3d2888b057e)) (q (w 0x1e9647b890111a6 0x20e460586771395 0xafc66c81ba9073 0x302e08c8b66907f) (w 0x2eca60ace0310e5 0x30de48484670c62 0x267c08285631651 0x222a594c9ff15aa)))) (q (q (q (w 0x234c4808c37189e 0x843b94c379212 0x23b261ec01d002e 0x119c4bc85a10b0e) (w 0x161e07382e7120a 0xa943cb80230ce9 0x63c6a18be904e6 0xb0443988ed0a92)) (q (w 0x16845d982bf1116 0x161c461841314fe 0xafc439888b17fa 0xb9c44540238582) (w 0x15cc0118900854b 0x30dc3d288d31212 0x98c2d388728047 0x13ac3384587974a))) (q (q (w 0x19d615c8e4905ea 0x1e96469811912b5 0x2e964828acf0549 0x377472482bf0549) (w 0x38445d287730236 0x234c480890508ca 0x13042688c3c854b 0x10647698c3c974b)) (q (w 0xd942294bb38c36 0x1a3429b862d1766 0xa945d2890108ca 0x234c28488d30f4a) (w 0x234c41f8c14854b 0x1ba23d2c8e11202 0xb044af85a38b46 0x2edc4da85868dd3))))) (q (q (q (q (w 0x119c66c88ed0c66 0x161e1a688f7067a 0x21cc41fc2631655 0x16bc2d685870582) (w 0xd3447b833d0b62 0x24d43c28ce68b0f 0x2fec48d87e71186 0x114c3b9810709d6)) (q (w 0x16cc2d689e508ae 0x16c623385871626 0x230c07384a31569 0x16b42d884070826) (w 0x13ac72a45b18b66 0x39c56f8e288b67 0x1b8420384131186 0x1e243f389850fde))) (q (q (w 0xf5c71247858fda 0xcc43f28017087e 0x41c1b688c31a72 0x279422b84530ee6) (w 0x2fec3f786e10f0a 0x16cc58985b1120a 0x222c48084670b0e 0x8c15288e10f4a)) (q (w 0x166c2c5402391a6 0x161e2df8d86854b 0x11222d8cb930a51 0xf1e5f783c70c22) (w 0x321a2d9c5bf0c05 0x130470047858d12 0x246e03282ba8f4b 0x257e44080011105)))) (q (q (q (w 0x2fd256fc34708a5 0x226c7094ba59252 0x14142318ade9137 0x2ece63d831a95bf) (w 0xd1c56f89a11c22 0x2fa6282846307ee 0x2fee231850518a5 0x2ff642080011079)) (q (w 0x305661280011b01 0x30de229861f0b25 0x15b461ec61f08a5 0xe7c18b845c9887) (w 0x379c6c0801d0042 0x178c338439f8802 0xac215440189ea 0x1e3437080e50252))) (q (q (w 0x2b2222ec783130a 0xd4c2c54ac9898e 0x44c18b43538bde 0x9c0914c538236) (w 0xb7c6f24027824e 0xbac7364c5585d6 0x31862838e4098b7 0x48c094804708a1)) (q (w 0x190c3494c35986a 0x162a635c6610cbe 0x154a63cc5470b2a 0x1fa4494879d03b6) (w 0x242c2ee8c970fce 0x123a0edc5bf0a8a 0x10ac21280470056 0x114a215c1230252)))))))) (q (q (q (q (q (q (q (w 0x172a247c3190636 0x2e62640c70d0f52 0x16542b64b9987e2 0x326e3458b16991b) (w 0x35a2653cac316c1 0x163a655c2c10b3a 0xd3465cc181030a 0x144475e4cc99082)) (q (w 0x38145fe4ccd8a2e 0x1a1c18a4bfd960a 0xb5e16b84fa862b 0x34f227dc507174d) (w 0xf946d74ba789a6 0x29aa674c16707c2 0x60c60b4a6b85ce 0x20c2676c2f50302))) (q (q (w 0x60c06a80e7053a 0x307c1a14cf382fe 0x15e260fc853106e 0x31d2591c57b1646) (w 0x544584c758932 0x225a67ec01b003e 0x349c3df48978c16 0x343e513883d0002)) (q (w 0x540008a2d0f15 0x28b667e801b003e 0x1c468ec2631825 0x166c03d8cc89a4f) (w 0x5400f8d0e9a63 0x16840c2817f0036 0xb9c56a88309a1f 0x33f469ac85d02fe)))) (q (q (q (w 0x7dc04087c69a6f 0x5400f825104ce 0x169c0c0817f0036 0x5fe67e8263105a) (w 0x166c6988a2d1991 0xc1c18a4a2d99fa 0x33265168cfd041e 0x15ec1f88051183d)) (q (w 0x182c70486070af2 0x27ec20089410bba 0x28b43e08cc910c2 0x1cac4a989f91a6e) (w 0x5fc18687310f6a 0x100600d8015003e 0x22c050861b10b1 0x5ac05d80b913a2))) (q (q (w 0x1f1c1f4880d00d2 0x35406f89cf08da 0x5e43c5821f0386 0x1774420800109e6) (w 0x1f143bc826d19da 0xafc160810710c2 0xbd475a82bb062a 0x5fc51687c10802)) (q (w 0x60c00f82091a6e 0x83c0c0801b002a 0x5e667e8853106e 0x2c9a0bfc4cf01f9) (w 0x1654584858d1a26 0x32e43148a6a8307 0x1a2c3468b2710ba 0x2ae40bc8845041e))))) (q (q (q (q (w 0x1632107c179108a 0x6140c0820f0b36 0x33742eb89768303 0x8242358d0f099a) (w 0x5e44228d350d1a 0x198426a880c830b 0x177429e85bd05ca 0x8241318d6110c2)) (q (w 0x211434681810f82 0x61441e8cf302f2 0x7c3bf87c51a6a 0x20b20c0c01b002a) (w 0x21145fe81810582 0x1a346878d3502f2 0x322469a8179108a 0x20f400087bf08ca))) (q (q (w 0x7c69a868d030a 0x5e4422801b002a 0x6c00f80151162 0x6e08c8d6a802b) (w 0x114a0bcc1190cb1 0x1714328418188ca 0x82613d8d42830b 0x115a107c6871789)) (q (w 0xc6c18c811908ce 0x1a92136c8b1002a 0x194218ac0db01ca 0x92c2fd44019496) (w 0x241a2ebc58f0b16 0x9dc13a825d00da 0x63c7098a6703c2 0x2af439d8b2283c3)))) (q (q (q (w 0x1f1e283818084bb 0x28ea406c0890291 0x133c21d48378b42 0x35bc23587d0907b) (w 0xc5c17387ab182a 0xe4c1cb826d0636 0x3042429c0150736 0x128c3bf84250b7e)) (q (w 0x102407387ab106e 0xc74236878b182a 0x382c1368c25062e 0xe6c1c9839710a6) (w 0x225c3b04853802a 0x1eaa3b0c425156a 0x9b442ccc1505ce 0x541cd8393072e))) (q (q (w 0x1d3c305889a912f 0x16fc0c7871b1516 0xc7432788370efe 0x125421f80d50726) (w 0x5418b831b0876 0x3f238dc853112e 0x10ec38d87ab09b6 0xc5c4298897087e)) (q (w 0x22c400a82850636 0x1d3e23688b08e37 0x5418d83170876 0xdfc040840490a7) (w 0x169c458489786f2 0xe5c18c8317112e 0x1c6c3bc80150726 0xc6c18b843f02fe)))))) (q (q (q (q (q (w 0x1d3c00a8853050a 0xe4c1cd826d10b2 0x225a0bfc015072e 0x169c18c8317134a) (w 0x1f1400a8393072e 0x2fc3c5471b82fe 0x30943b9871b08da 0xe4c1cb839b04da)) (q (w 0x1c6e458817f002a 0xa942cd8dcf0c5d 0x1f045778ce08e9f 0x1e4c10a864d0e9e) (w 0x189431b8a8b0fb6 0x1dfc2df82bf04f6 0xc5c18e87d1106e 0xe5c1cd831b0632))) (q (q (w 0x5fc3e280150726 0x10ea3a7c64f0e36 0x369c326477388da 0x1a2c6974215842a) (w 0x1f1415f82148eff 0xc74327883702fe 0xe4c1cd871b062e 0x128c7058e31002a)) (q (w 0xc5c18e87730f16 0xe4c1cb839b0636 0x12540bf87c5002a 0x322210ac8b10e9e) (w 0x11b43b9827b143e 0x8543d58c150fa2 0x9b418d8317063a 0x541c983970736)))) (q (q (q (w 0x28ea0bfc17f0f8a 0x8da10ac3791b82 0x5fa11bc5451bf6 0x36640108393802e) (w 0x1a2c0ba439b87fa 0x1dc379417588de 0x166c1a48c7c8e37 0x3640c7871e8e9f)) (q (w 0x11b407388ca8f83 0x138415b48539126 0xb0e16189b690b3 0x225e43084e11ea5) (w 0x224c465846d0585 0x2bec0f242c3921e 0x2696253852c920f 0x216439781b90eb1))) (q (q (w 0x9ec43d8263061a 0x20ac17a890f159e 0x27140c38acf0f6e 0x243c44982c3153e) (w 0x15940db42c39196 0x359c66d45658082 0xcbc0db4759865e 0x279c26d8a1890b3)) (q (w 0x10ec6738858936f 0x1684765844290b3 0x10439345658aca 0x15941978d668083) (w 0x6de02081b710b2 0x11b44878285136e 0x169c5404565921e 0xc9242cca1d0e4f))))) (q (q (q (q (w 0x17fc2958e1f0e6e 0x33840ca85570b82 0x242403d88ff0a8a 0x1c5c3ca8285116e) (w 0x17fe38c87890dbe 0x1041c389e50f6d 0x1cde26d84610826 0xc342a28dfb0e49)) (q (w 0x236c03d85ff11fe 0xb6c17188290e6e 0x61c484869105ca 0x21642908727050a) (w 0x23d4465890f0aca 0x1cb438989f90586 0x1d9c3db45ff93ae 0xb9415b88290396))) (q (q (w 0x2e34429828f04e6 0x138414281870582 0x20a426d8bf689c3 0x388417382e51222) (w 0xec0cf803d1dfa 0x159443085ff09c2 0xee465890f0586 0xec0d381a1112d)) (q (w 0x243c46582c30aca 0xb0e6af84588077 0x13862c583e308a5 0x15961ef83e308b1) (w 0x17fe26c84c7002d 0x284a39bc5451a05 0x38f471c4767882e 0x1cda226c44b089a)))) (q (q (q (w 0x13fc6b24737831e 0x1ede2a38c8c8f2b 0xe02429c51314bd 0x131c21e485980ca) (w 0x12341208ea490c3 0x28ca120c09b144a 0x3cc21e448d899e 0x186c6054897882e)) (q (w 0x26de3458b1708ca 0x2acc186823f0b65 0x1e1c17587350f6a 0x387c73e8c5d0f1a) (w 0x222c18a8c230846 0x109406d8a9105be 0x21f44c284a30812 0x1ed437e8ab2939f))) (q (q (w 0x1e343c382eb0e6a 0x273c2e483ab0a5a 0xc5406d8c231522 0x102455084250846) (w 0x2fac445887d1106 0x128c49a82df130a 0x223c3c686e108ce 0x94c6228a028b93)) (q (w 0x17262e48782939f 0x13961c8839909c9 0x5a4f3c5a11ab5 0x2eca509cc1d068e) (w 0x13841ec8061019e 0x151c58485d70aca 0x1861a684671996 0x175c1c883d90e9d))))))) (q (q (q (q (q (q (w 0x2e3443142a5854a 0xf5c1d98ebc89c3 0x98c0e14a198902 0xcd619a8d1a943b) (w 0x362a50fc59b1111 0x16d45db4a2d8bc6 0x297e65687f49467 0x1a1c3a881c912e1)) (q (w 0x83a4b8c3071122 0x56429f420f860e 0xc1c5e24a6b8aca 0x2244343897112be) (w 0x250419e8b3892e3 0x13ac4fc895308b2 0x2a7e1868b610e56 0x1cec3828c471e45))) (q (q (w 0x1684493473b8e82 0x150c2a288871902 0xfac2de873b1646 0x1ed46aa860307e2) (w 0x1cac39889f912a6 0x764000888b10fa 0x25c4449889104c6 0x35945298a12924f)) (q (w 0x221c27585a108b2 0x182c2a1854515ca 0x119c4b888931062 0x27c415d4ab99122) (w 0x15ec2bc81b9067a 0x26fc4e78f2293e3 0x180c1f883eb0446 0x27c44fc87af1aaa)))) (q (q (q (w 0xbd4445887d1572 0x119c54f82f905ee 0x257c13189711126 0x88c64049cf9122) (w 0x3554301854507e2 0x1fac3ce87b513e2 0xbe449389cf0fd2 0x213454f82f505ee)) (q (w 0x119c449888b1112 0x257c4b8811904c6 0xa92493c8910842 0xd344ca80610c3e) (w 0x20c408c89270b36 0x10844af897108ce 0x2b5c12e40619122 0x380c431425d9b8e))) (q (q (w 0x2244210895f00c2 0x3cac1b2853680c3 0x142408c895b08b2 0x184442868d0c5a) (w 0x2244210895f08ce 0x3af4194897680c3 0x1ddc59b816d130e 0x2204448868d099a)) (q (w 0xd962a4806112ce 0x23123bbc2631275 0x1e0433786e11552 0x220c29388c58f1a) (w 0x136c0e488110a32 0x2d8417c8777092a 0x98c445887d09d6 0x149c4628810924f))))) (q (q (q (q (w 0x1ddc17c849509b6 0x20bc44184f316c2 0x2244445887d124e 0x25c444980611102) (w 0x35fc3fa477784c6 0x287410f833d07d2 0x220c0bf84f3199e 0x41c08c8115021e)) (q (w 0xcc403e8f42918b 0x6e450549278022 0x24ee31b8c3115ca 0x72475e816b130d) (w 0xe0c1a58a250652 0x1f1403b809b0702 0x87c1f487f5124e 0x2214449884d143a))) (q (q (w 0x144c50984568393 0x249e2098d3917ca 0xbd449d87070391 0x249c44184f316c2) (w 0x221446287770c52 0x221c2a4854506ca 0x259c44088911062 0x25c4449884d00c2)) (q (w 0x726444886304c6 0x3f403480191e85 0x15c40c3803d1826 0x35432b84db124e) (w 0x221467b8773118a 0x18b4004861f0a86 0x7242d0832f025a 0x2244418884d04c6)))) (q (q (q (w 0x259c44089711126 0x26444886300c2 0x220c01ec119124d 0x224c418800900ce) (w 0x2244030888112ce 0xfac491400992e2 0x170c30387eb1586 0x2ccc3d7879f0b82)) (q (w 0x13cc64c8df916ca 0xae2033c5450bba 0x27642ee82f5118a 0x221c2a280670372) (w 0x21f413186330b42 0x222443189671116 0x25c444984f3124a 0x22440048b05110a))) (q (q (w 0xf2004c0611102 0x224400488831062 0x2e3403089671102 0x3f2004c06112ce) (w 0x142429d40618022 0x6440728c128393 0x267456f8ebc86cb 0x175a3bbc46f0826)) (q (w 0xd342cd854717d2 0x14c463d87c4918b 0x2654229811b0226 0x2314152861f0c5a) (w 0x166c1a2834d0eee 0x15aa462c46f1062 0x123c59a81ad0c52 0x3af430f83551dfa)))))) (q (q (q (q (q (w 0x123e22a845907a6 0x4646a8853f0f2a 0x3844176881102da 0x2bf444385bd07d2) (w 0x2441881db192e 0x98c444884d08ca 0x11cc247492390c6 0x384408c8d510a7e)) (q (w 0x17141f4888705ae 0x181c2d98e3d0b7a 0x20c43f587b50c06 0x24290888b10fa) (w 0x98c4268465088a 0xb5e0b6892310c6 0x46422c8ba707a5 0x38ba247c16d05ea))) (q (q (w 0x1194004848f05ae 0xb5e004876b1112 0x254c54581e9110d 0x18e43c18781126a) (w 0x16fc5fa41e98012 0x2a0c1f98c62891f 0x249e35788869247 0x1f4e0c887d31811)) (q (w 0x186c316858108a5 0xfac27e45818d02 0x25c61328e3a9277 0x254c39dc73b1645) (w 0x4cc0b2497793f2 0x26760998ebc930f 0x32422a848b0c49 0x1bbc29640c9818a)))) (q (q (q (w 0x69e0d38b5c8ddf 0x3af24e7c4c30ed5 0x25cc34249d987ee 0x24c64a2893092e7) (w 0x224a2c3f91d79 0x1dac00449cf939e 0x22144e7888e9417 0x273e44283b313b2)) (q (w 0x24c61ec83d51261 0x223a4ecc34d1905 0x12141cc8c831a16 0x131c3b54a259432) (w 0x17246e48862953f 0x14b454f80091102 0x273c51283e9092a 0x223a512c88f0012))) (q (q (w 0x4646b24a9f88ce 0x2a7e50c8a9f1553 0x1bc055802d0251 0x13cc0f48528805b) (w 0x12541f48a9f1106 0x223c5128893139e 0x7a61d989450157 0x2516230841308a5)) (q (w 0x168444385bf0a9d 0x1ed431681e90fea 0xfa424a852d0f0e 0x259c4478009139e) (w 0xecc05584df0842 0x244e785210c9e 0x8942ae40ab911e 0x35a444981fb03d3))))) (q (q (q (q (w 0x21564188855039a 0x10146ce816b02c9 0x18e44498aff060e 0x244c721838f1836) (w 0xc406d88551112 0x121c211842510c6 0x17241cc8473090a 0x259c26f84e30812)) (q (w 0x18ac313846d06e6 0xecc50c888b10fa 0x261405585210c9e 0x14b43c089330f06) (w 0x244e783e9092a 0x16fc46a4485911e 0xfa42d08487910e 0x1c922e4c88f0012))) (q (q (w 0xbac16f86278bc2 0x98c6aa8663061a 0x1484327888b0d22 0x2e3443187870f6a) (w 0x14b43c68735090a 0x273c00483e9092a 0x373a42ac0ab111e 0xd6c241858f0546)) (q (w 0x151c0a888371d7a 0x1a441d98b431996 0x2432789cf0a42 0x222424380ab111e) (w 0x2e3443185c910aa 0x125429687870f6a 0x223c00489cf07d2 0x187c41b40ab890a)))) (q (q (q (w 0x120e2368cf7065e 0xe641ea894509bd 0x119c55444858766 0x2ac44184851d7a) (w 0x2432789cf0a42 0x2ae1d98a19111e 0x17744fc89531691 0x144c28c8ebc890b)) (q (w 0x137e0188848890f 0x34e41978a1306f1 0x4440bf45c988be 0x108c26f84248223) (w 0x273e6a3817e90ab 0x286631182af08b5 0x15e2512ca1308b1 0x101c3088453067a))) (q (q (w 0x165c125858e953f 0x17dc2fd834d0a8e 0x2ae62018d1e8bef 0x193c56bc009111d) (w 0x1e16283878495bf 0x4d2577c51b1125 0x2f0412e4afb810e 0x2c5e2b28b7684bb)) (q (w 0x2ce6196808f0781 0x115a0bcc16b02f1 0x44c15b4b4986ae 0x13b442a4bb38506) (w 0x3c422048558812 0x3f2220c32f082e 0xca4686843b09b2 0x4400c8459090e))))))))) (q (q (q (q (q (q (q (q (w 0x45c209845f069e 0x2e965d287b0822f 0x2592300c9b50c01 0x213444389b58b6a) (w 0x244e585a11112 0x2f164a2833d14fe 0x1c9c44381db10c5 0x13ac50f80090b42)) (q (w 0x1a42393ca7f178a 0x243278727118a 0x32f44434a1f8cc6 0x60416b833d136a) (w 0x193c39386910826 0x222442686630012 0x13fc3bb49b5943e 0x193c3318691136a))) (q (q (w 0x1ffa393c7270012 0x31418c477781ee 0x1ffe4a28d29105e 0x1824dac727111d) (w 0x391c24940618032 0x2844ce4a1f8876 0x26d253fc16702c6 0x26c05b49b588be)) (q (w 0x2f963248c82978b 0x312a577c9b515dd 0x104c2308ce70ffe 0x20c424a888f0fff) (w 0x9342fd4aef95de 0x2e965d2860297ef 0xf141e34bfd8bba 0x5f6279817c878f)))) (q (q (q (w 0xf02605c3ff0e35 0x37c40c4c159d62 0x15fc60b4c1d9106 0x115422c8623067a) (w 0xac192457f8232 0x30c2818e1a983f 0x10941d48e7c988f 0x18446814c63884e)) (q (w 0x12da646c4270c2a 0x3a6225bc4bd0712 0x107450b44bd86a2 0x6ac56a890c942f) (w 0x27ac5fb858c9993 0x9ec16c8299054e 0xa6415586aa9997 0x93415d46ab84f6))) (q (q (w 0x332a4e0c1d31382 0x7c2a3858f07be 0x106c20b861b0416 0xa9c14c4ccb8196) (w 0x151c16c4ccf84f6 0x33b620d84170c36 0x33b46678ccb0b19 0x3ae2665c5470196)) (q (w 0x9ec66586250c96 0x82c108801f0a8e 0x247414a827c8423 0xb4c10886ab018a) (w 0x332c31282d50c8e 0x84613d85470416 0x332213ec2ed102d 0xa7456a80ef1762))))) (q (q (q (q (w 0x74c10c81ab185e 0x84400f827b0a8e 0x189433d8bf685a7 0x9ec06280cb0576) (w 0xb4c2c6858f07be 0x6ac14e42d38a8e 0x86408789c085ab 0x7c10882d305aa)) (q (w 0x151c25e421184f6 0x1e2c00087be85a7 0x151c743821105a6 0x1e2e74383188d57) (w 0x28ec2b584bd1809 0x189420f83950bb2 0x84413d85470c96 0x12f418b441f8d56))) (q (q (w 0x6ac16a856d007e 0x1aae108827b0a8e 0xb4c18c83970bad 0x1aac20f82110a8e) (w 0x1e2a20fc5471d0e 0x74c4e0858f00c6 0x84413d8547083e 0x1a6c18b441f802a)) (q (w 0xc640d7869b8ada 0x151c2c6858b03aa 0x1aae20f80150422 0x1a6e34d81af02fd) (w 0x6ac16a84330ad9 0x2c9c33d89eb0c4a 0x163c03189c10576 0x9ec2a3869b03aa)))) (q (q (q (w 0x1aac20f80150422 0xd5e1ab8e98883f 0xc5c01f8c050539 0x15b40d7826c807f) (w 0x84413d8cb9007e 0xd342a3841f06ae 0x106453a403f883e 0x6bc19b856e8423)) (q (w 0xfe2cb803e862f 0xcde32683990bf5 0x5fa20fc11910d5 0x21aa219c0ef01ea) (w 0x235a326c8690002 0x18233dc8c70002 0x105421f843b098e 0x1e2e3458c888d57))) (q (q (w 0x11fe205849d08fd 0xaec15c827b0589 0xe441ca851e9383 0x2abc5508a908a3f) (w 0x316c12c8f0894eb 0x12fc26587d097ef 0x4c60988164985f 0x1dda371c5090dc5)) (q (w 0x132c523477781f2 0x15863468560948f 0x279a41ec46b1079 0x145c49849e788da) (w 0x2ca63438b289263 0xe7a62dc51d19d1 0x16b4640439f87f6 0x6de23681b687f7)))))) (q (q (q (q (q (w 0x60a2d6c16b0cb1 0xe443a741838a8e 0x31e4f980c68cb3 0x73a3a7c26117a1) (w 0x36438f41cf84c2 0x5ee1d2817a84c3 0x168a374c0150dd1 0x1c41b245a3802a)) (q (w 0xc6406682b286cb 0x3cd40e685ed097a 0x33600a85471b1a 0x137a38fc283139d) (w 0x137e21184250d96 0x3baa365cc470a71 0x27aa4e7c4c30a06 0x306c26f49f3802a))) (q (q (w 0x9e474e838e89bf 0xb9c085810911f2 0x80e47c838f0406 0x9e6099812f0725) (w 0x5bc63986291679 0x22fa59ec3fd08ce 0x25d25e8c8cf0002 0xde2623c4f30bba)) (q (w 0x2641a485f31172 0x18e454545f38b36 0x165c199856c9903 0x151c2cb898c9973) (w 0x302e0458c0a931b 0x3326267846b0efd 0xe7a665c0f11a81 0x5c426a85411682)))) (q (q (q (w 0x333e1fb8ec8873f 0x11ac34683b10f4a 0x234400088c111f6 0x11ac26a868d0f7a) (w 0x234400088c111f6 0x13540b681c88763 0xec20e4c4650d1a 0x333c29c4ce98a12)) (q (w 0xec426a816d14a2 0x141427f8ec8999f 0x2e9a282c3b1199e 0x14162828ce902da) (w 0xec628284630761 0x3532282c3a90309 0x386c6b2841902aa 0x119428385371262))) (q (q (w 0x56434041558d16 0x119422c87c70c36 0x27620acc5070d16 0xe440ac85070d16) (w 0x10c10381b28f8f 0x4043d586830b02 0xef46448e110552 0xd7c1b5853709a6)) (q (w 0x1a2c3578a471d8a 0x186c5b38db1072a 0x1f1c6908c0d0b4e 0x5660ac84650a0e) (w 0x130c70d89311e15 0x6ce283868b08ca 0x1194417879509cd 0x1924509818086bf))))) (q (q (q (q (w 0x36c415486810c36 0x6cc1af85070d16 0x14ea0c0c85d0a0e 0x1a2c232818102aa) (w 0xecc29f41558a0e 0x141c0aa81590a76 0x1fa0aac4650d16 0x3d3443c407f920a)) (q (w 0x606629845682b3 0x3b120a6c2790299 0x11ac01c843d082a 0xde41db8c7c8073) (w 0xd7e0398c508367 0x1b640c3898515c1 0x1ca21cac1291826 0x24a44fc8e130efa))) (q (q (w 0x79437c86f713ae 0xcf41a688fd0a8a 0x27721dec8b3120a 0x29f422444e793be) (w 0x261449987bb084a 0x79437c86f70e02 0xde4034833d05ca 0x1024273831f0706)) (q (w 0x2ae229fc263031e 0x1cb40ff89110d16 0x39aa2c0c46f120a 0xb8c76e8e530bc2) (w 0xc8c48282770d4a 0x166c47e840909ce 0x1d3c40384030a7e 0x1b4459852108de)))) (q (q (q (w 0x5640c782631826 0x2b444eb85808a7f 0x1b429f87c10d4a 0x98c3a788071826) (w 0x102427383231166 0x14fe46c8159031e 0x22843658c0b0f55 0xb9441384cf0e9a)) (q (w 0x201c0b7840308de 0x23240ac818f0e9e 0x33bc6b3453f8a7e 0xcbc3e784cf107a) (w 0x1684142815903b2 0x1edc1ac458188de 0xff41c18379006e 0x442d0846f0722))) (q (q (w 0x16f476786dc8d03 0xdc4038571165a 0x23f47a185dd00fa 0x4434088370a8e) (w 0x344c488815904c6 0x14fc479846f0b42 0x26144a988328d03 0x20fc3d887af067e)) (q (w 0x98c45989050c06 0xd62394c5dd0812 0xe0c1bc83e100ee 0x201c2018171016e) (w 0x35dc0d882250e9e 0x1ca42de8571030e 0x7642a1854711fa 0x2444290828502b2))))))) (q (q (q (q (q (q (w 0x236423785a11a26 0x14fc47985811192 0x1a0467d86810276 0x1684142815903b2) (w 0x1eaa0b8c53f11e6 0x2240b0871b025e 0x14bc70d85ad0142 0x2c8420186cb0986)) (q (w 0x1b84596880702de 0xccc19584270eca 0x1abc42e8171063e 0x2364204846f02b2) (w 0x14fc47985811192 0x2bb440341618f9e 0xadc02f874f00b2 0x1eac0c38229044a))) (q (q (w 0x2b3c5538c411642 0x9ec0ec89db138a 0x2415f8b1b1662 0x201a0b8c16102b2) (w 0x89415b8b790e9e 0x2c843d581870452 0x2b3c5538c411386 0x9ec58d817102da)) (q (w 0x7640b08009057e 0x2cd44cc416182b2 0xafc59888470232 0x5c60ac81d910ba) (w 0xcf42a185bd107d 0xde42b685710453 0x5647628e1b0656 0x2aa229fc5a108de)))) (q (q (q (w 0x23f42ee853f09fe 0x16845f485f71be2 0x21740c3818f11e6 0x22440aa891108de) (w 0x2a3a2c0c15902e2 0x386c29f87ab0656 0x14243ca8e111d8a 0x1774237834f0232)) (q (w 0x16845f481551222 0xcac1bc453f90ba 0x14fc5878ec51c36 0x11bc42e85a117d2) (w 0x2cf403988068a7f 0x392470d87ab077a 0x1e544ad8e1108b2 0x34ec08c85091192))) (q (q (w 0x39ac2e181b90dc6 0x177429f88f3093e 0x22440aa891108de 0x16040ac826302e2) (w 0x6041bc417182c2 0x175c762861f18f6 0x166c1a6834517d2 0x5560aa846f10ba)) (q (w 0x5840aa817111f9 0x5862678cee82ab 0x217c3cb8701005d 0x110c13188f3063e) (w 0x232441384cf1422 0x224476f80d901be 0x35423788b3120a 0x3540e0815902aa))))) (q (q (q (q (w 0xafc598402f82aa 0x209c267803882b3 0x224476f80df1192 0xe60aa80d502b2) (w 0xbe01c802f11f9 0xe609984c30925 0x55620a84bf19b5 0x1b5c370878d02f9)) (q (w 0x1dc43c68ad282e3 0x384c448418189e6 0x243463186bb15b6 0x183c17a84270056) (w 0x1dbc3f68c031c12 0xf241f6875b0db6 0x22cc295817d078a 0x60435984f30812))) (q (q (w 0x22447098878877b 0x1c244868adb03d6 0x19ac17a860f084e 0xf141e688fd1ab2) (w 0x24cc4a986db1226 0xef43c18781130a 0x13cc20481810d66 0xef6017890c8303)) (q (w 0xdb45508beb1cfd 0x1cbc4c28755084e 0x371a1e2c4090e5a 0x1b6a1f6c9850f06) (w 0x1b643b48beb151a 0x26fc0b88bea8927 0x26141718c6305b6 0x42c1e282530926)))) (q (q (q (w 0x2a4c683800f0942 0x3b7c2798409190a 0x239c45989051122 0x30e43b243c5877a) (w 0x604094449391f2 0x42c083800f02e2 0xef447384f31a0e 0x23e461c87708303)) (q (w 0x12840c0838f009e 0x24146428a931a0e 0x239c27984091166 0x4cc4b9404f877a) (w 0x39c27341818c92 0x2e3a25fc18f0812 0x1afa29fc6a91526 0x1c643b18425092e))) (q (q (w 0x39c29f8277051e 0x1ec45338913037a 0x63c20486f90ed2 0x98c25f83230642) (w 0x125c5228e6a8a7f 0x384c21282751ca6 0x33842e1898513ae 0x14fc073818f1252)) (q (w 0x12fc19183210812 0xd0434c44bf84c6 0x23f42a284bf037e 0x22cc48288f30b36) (w 0x98c1de88e7121a 0x243429fc5a110f2 0x260c5678b208b03 0x9ec15f85f79222)))))) (q (q (q (q (q (w 0x160648685810012 0x329a340c59b1219 0xfc41f58bc10e1e 0x180c47985c30386) (w 0x1bd43c087af0b42 0xafc34088fd0bba 0x243445989050012 0x239c279887904c6)) (q (w 0x243429f83bd0b02 0x21e42a583c48a7f 0x2434331869113fe 0x19a1e2c3bd0a7e) (w 0xf1447984bf037e 0x98c47388b3120a 0x1a444ff889110f2 0x14fc48683bd0cc6))) (q (q (w 0x27fc76f804e80cf 0x24341de86630d22 0x17dc03388790a7e 0x243400482bf04f6) (w 0x12fc0368c12809f 0x3142033c263031e 0xf160df810b00da 0x1e3421389131d99)) (q (w 0x1b5c37089851266 0x3474094818d0db2 0x3d2a25fca930812 0xdb448985819b8e) (w 0x261437089330f06 0x17de20487650eb6 0x12840848da31091 0x17dc213842518c6)))) (q (q (q (w 0x19c1e284bf00e2 0x241447e8edf1526 0xef447384091166 0x21e4027828504c6) (w 0x179c081871480cf 0x13c41f58a1d079a 0xef447388b3120a 0x1c4036804f01ce)) (q (w 0x1f04354410390f2 0x250a1e2c849071e 0x2a4c1e284a10756 0x16041b643c581ce) (w 0x1d944c286e10f06 0x1c408183c5084e 0x1024459890500da 0x39c549887904c6))) (q (q (w 0x40e02783bd11ce 0x63c47985470729 0x102407381031a3a 0x21e4027853f04c6) (w 0x15a2027c07f00ce 0x2c42033c32b038e 0x2a44354807f9c3e 0x9ec15b41038b06)) (q (w 0x1a4c2348bc8838f 0x3e44c984db17ce 0xef61a58380872b 0x45c1e2c7770ed5) (w 0x20bc2308ccd1a1a 0x104c4da8893111e 0x2a8208bc1071102 0x3c7447c806d00a6))))) (q (q (q (q (w 0x124c6da405381ca 0x8e411e8053084a 0x1c3c4df8c23061a 0x13b42788409071e) (w 0x280c61186fc80a7 0x1b843da8aa1062a 0x1e1c17582df0e6a 0xeac1d18bdb0f1a)) (q (w 0x222c1f684250846 0x257c027840910fa 0xc9a11ec8811106 0x8fc3c387b50b66) (w 0x308c70f830d0a4e 0xc54548873f1406 0x1b841758aa11e3a 0x8f443e888b0e6a))) (q (q (w 0x109407280db0846 0x220402782df0812 0x21521e6c88312be 0xc344df823f0b66) (w 0x2a8436f873305d6 0x387c3878a911846 0x1eec62e84f109da 0x222c16f83cd0f1a)) (q (w 0x39406d823d10fa 0x10244af804f084a 0x48a1e6c8811106 0x13b4223838f1e3a) (w 0x317416f805309e2 0x1b843c182eb1542 0xf343b289850e6a 0x22044af804f047a)))) (q (q (q (w 0x14e441887d1116 0x8f60918a9b0251 0x13b41c78b931349 0x284a1e6c8ef09e2) (w 0x3544a284731a1a 0x14b409184eb1726 0x1e2439787550a4e 0x223c4b384130e66)) (q (w 0xf344418aef1062 0x222c43e87330f12 0xf3444181171102 0x222c43e87330f12) (w 0x2ef45458326822f 0x2f6c6e38b9308fa 0x45c2518beb18ba 0x261439f887d1116))) (q (q (w 0x1cbc3aa872d126a 0x224208bc7330f12 0x1d62193cadf05da 0xfb623484cf19de) (w 0x176c42683511619 0xe844ce816288fb 0x378464884b509d6 0x24d44a987531902)) (q (w 0x1ec43d782f51586 0xbac23e85b3131e 0x30c08a83ed110e 0x1d340b68cef0f8a) (w 0x14844458811099e 0x2e3443182630842 0x1c9c4418adf1122 0x11a44478d131126)))))))) (q (q (q (q (q (q (w 0x37946484163864e 0xbdc551895305d6 0x263c3d887af05f2 0xc9e20486390b66) (w 0x58a1f6c703114d 0x223c44088890b36 0x193c34889ca88fb 0x223c444847d0927)) (q (w 0x154223ecad71102 0x176c18f85b31256 0x187c2a185910ee6 0x1f141a884bd03aa) (w 0x11b4677859b1996 0x204424a88810b7e 0x12d61318ad70956 0x272a25fccc91021))) (q (q (w 0x11f425a88850d16 0x11f6440888f1112 0x2b5c44782ed097d 0x1a940768e36896b) (w 0x14e436784eb172a 0x3024793816d1406 0x1b8438089330f6a 0xfa43f087d50fba)) (q (w 0x26d45a98c811106 0x12d444982eb05be 0x11ac1768811099e 0x2b5c2df887d1116) (w 0x3b6440888f04c6 0x1d343bb895d02fd 0x1dda25ac8810aaa 0x33d475e8a1b1816)))) (q (q (q (w 0x12d4564816b0c3e 0x11b452f859b1102 0x2214249876b1102 0x16fc440847d01da) (w 0x3b6444888f15ae 0x220c4a58a2d064d 0x14e444988c509d6 0x16fc43e888b02ea)) (q (w 0x11bc24a826315ae 0x22142138ef308fb 0x182c30882df05d6 0xfa42a88c670f22) (w 0x24a456b85bf130a 0x12d62cd8cd08927 0x12fe21084a300a5 0x73c16f82eb1cdd))) (q (q (w 0xfbc1c788f918a2 0x11f464041cf84c6 0x224c31c82eb05be 0x1f43e28e3502ea) (w 0x1a40b681cf0fea 0x19641bc838306a2 0x220c25f888508de 0x124c18f8323096a)) (q (w 0x10842a5887d1116 0x16fc72e83e90b36 0x24a456b893504e2 0xbac4e48892839f) (w 0x2214387816d02ea 0x1254251849d095a 0xf24396887d1116 0x20440e787b10b66))))) (q (q (q (q (w 0x222444780ed05da 0xc521f7c26315ae 0x1d1c212844d0216 0x1c345018409132e) (w 0x320479d88830fb6 0x224c46282eb05be 0x2b5c2df887d1116 0x222444780ed04c6)) (q (w 0x223c2cd846f1a26 0x13ac61e444d9112 0x317404c8467069a 0xfbc226888500a6) (w 0x1e0c3d885b30bb6 0x20440e786f90ed2 0x10841318ad705da 0x222444780ed0b36))) (q (q (w 0x224c31b8c9a80a7 0x2f6c4428b5312c2 0x98c30487b90f12 0x2fb20e7cad70b7e) (w 0x94c4418d8b0812 0xbac3bf8893118a 0x125443e888b05be 0x2f6c442846f039e)) (q (w 0x254c3c482ed1022 0x1ebc3dc87351266 0x3b402986090f76 0x2b5c2df8263111e) (w 0xe8c2dd40539112 0x3b62ed8a450cfa 0x1cd40e7c7250619 0x16cc2bd87bb037a)))) (q (q (q (w 0x1514545863701da 0x31d417582df04c6 0x80c09140ed8b7e 0x101c06a86e1158e) (w 0x1eec3d781911106 0x127c577843b0886 0x128c52288810b66 0x98c02984950752)) (q (w 0x31d443e82eb05be 0x3b40c8cad70b7e 0x222c43e889300a6 0x317455d40ed95ae) (w 0x1a0c50184eb0e7a 0x16cc17a823f0bb6 0x1e241868c0911aa 0x1f7c39a87010f6a))) (q (q (w 0xbac07687e10fba 0x2b5c2df888b05be 0x1c92076c89304c6 0x397a101c30d05be) (w 0xe8c50189bf0e7a 0x1cb449a83ef85be 0x6f42bd444d8406 0x1cd4101447d8bc2)) (q (w 0x113430487bb0407 0x2b5c2df887d1116 0x220c23e8ac704c6 0x26dc17580530a8a) (w 0x1f4c44980ed110a 0x16fc029854504c6 0x141438740ed95ae 0x16ac56188e30796)))))) (q (q (q (w 0x2edc4268e3303b6 0x21f4445863905d6 0x2b5c02985730b7e 0x3b607681db84c6) (w 0x62c2ef85e107dd 0x1ebc67088d50b66 0x1e6c4fc8929126a 0x3b40c5c2630b7e)) (q (w 0x16fc2a282630fa6 0x222c43e8ad700a6 0x81408b8c2881db 0x76c08bc5e10e1a) (w 0x151413187d30316 0xbac16f80530b7e 0x81656b888b10fa 0x2c8c1e5c3cb0a51))) (q (q (w 0x1c343a183cd1726 0x31d423e89651406 0x1ee449a87890322 0xbac10285b30f62) (w 0x3b4345888505be 0x222c0c581db1126 0x151413187d310fa 0x3b656b85bf00a6)) (q (w 0x8162df8c751725 0xbac131888b039d 0x1e5c2f0873505be 0x3b45fa8ba517fa) (w 0x98c56b80530b7e 0x1db 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979255381),(2,224857241894961),(4,136901278269492),(7,51682885140499),(9,115465624213971494951698470),(10,163),(11,119860593524869),(13,140202162405542),(14,119860593524871),(16,119860593524883),(17,876630),(19,18790662149),(22,10331401704357599756293),(23,138555177050236),(28,9224385468831423414429),(29,139649050722388),(30,1139529467410686114),(31,15504023733),(32,990910679572848773),(36,6491103965712089291257273215426596),(37,1139537711398051893),(38,572013783229685813),(39,138546787311701),(41,810704014798127145),(46,8191210140627507470471),(48,98966516703367),(51,8560320698774472671368),(61,139103724535895),(63,8276203673190378826876190141726749),(65,53332488470545),(70,59243748473242993550229637),(72,74961518311336082767323284),(74,140203236384913),(75,1067447680156934276),(76,9187550532977523703905),(82,311994441502579288907440308268),(84,113260906021007),(85,121510062096436),(95,761166616981053492),(96,1531274456545288211),(97,1013430876934627488),(99,70124708129151753072550024),(100,68312389455026564260602003),(102,76775349875236574179172484),(104,117661972979867),(116,9445872502353861918882),(117,314470321581096005162735452204),(118,75263602147254998441295913),(128,116560313417877),(129,3925075450783618377343316166826187305271738372),(130,140204713124045),(136,118207634522244),(139,2007238590952123279803537782164824256917372969),(144,8191340761509778399382),(150,626472924070994128540091711656),(152,8191210155471317213326),(154,932333093527847048),(155,122058341245070),(156,119858781192347),(166,66498521056185268395212934),(168,1148554809681158351),(170,125909182669013),(171,1004423673719980172),(172,136904701649077),(173,13023761630398553096200),(174,67405289009711401925705864),(176,1013428677709635717),(177,1044958822903742516),(184,1265581320789745743),(186,1148554809278431392),(187,9445881507353825239200),(188,8191322737215798485137),(189,2515281262251981731508037960089628),(190,15238595941778422685775),(191,9798992004),(192,77077507502626042832748701),(193,75264155698220744161214630),(194,1711436586065559629),(196,5132068671379934140414901068513437),(197,7281694564761105731234145235181572),(200,517288685054123640739191091164099929079849),(202,13135342843908778795013),(203,1139547060267884750),(204,762659319474213650280250245124),(205,10773348927599370608644),(211,1031448573777354885),(216,810742502202318980),(217,70126110248360382821957830),(218,1026915284316102788),(219,9187469457735447543973),(221,1026920227353051177),(224,16711590036),(225,495449291633590320),(227,101167217819798),(228,1139547610023649437),(235,1035923583082487942),(237,108205502255388529218977833),(238,1540282755714834454),(240,6247715050468232195055771353137172),(244,631419546256306110394057138338),(245,136904701190294),(246,140204713115744),(247,9187509991782569017477),(249,1049438230926401684),(252,9335083926778918805640),(255,1819630179841818677),(256,76473782494107422701142173),(257,130870869115798413728137260),(258,1010273924621897149609019056194),(260,1148557008368713909),(262,8523427187534893187208),(263,140204713124055),(264,1139534965237276850),(265,38387896242240905932324934),(266,76170886956420413217358020),(267,11843381705805891362864),(268,102266259734690),(271,60479649857553),(276,8744779117462530351145),(283,1612464595372122159),(286,15090697708023262289940),(288,42207532655818064186526375102639046791),(289,62870489056614781230874760),(291,101167217893526),(297,175930383654953),(299,4685968442362444505105),(301,1333121018059104264),(302,487342838038736814490699823327676000280642),(304,47832312872979),(310,118207298977924),(311,11879645328),(312,14021128846212858519629),(316,927853683961716870),(318,116558702551124),(325,4685959440113609343012),(326,15975119085003753037832),(331,117110136447109),(338,5152348603593309367415021887979718),(342,140204713124060),(350,12416524340),(353,65289927291495658212737160),(357,7139722649295479787338479968788509),(358,1540300897656692758),(359,124807321944214),(360,32038858743756181790359570),(361,127558852845703),(362,1031423832416952468),(363,5050889511737605886553824491986996),(364,9224389968032534347963),(368,1819512527131099165),(381,756690505009790997),(382,1819524075560353845),(384,9408654724793481052317),(394,1824004582758588422),(395,8707894651364148945029),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,1459212463857246212),(403,2576175537922954692967351248764976),(410,8449622214436684669076),(411,9372081034555299414190),(413,71632581495848822443917348),(417,1468220762757849094),(418,127008694296791),(425,9408884439714182652111),(427,1044962122311327879),(428,1035945575865442438),(430,66498779337645340180627590),(431,216195324652470289),(432,106394659645084696574697566),(434,454910294830161925),(438,153937332576278),(439,9150233638286416748580),(450,495455339148984400),(451,1139529467276009619),(453,32040297639337375192899590),(454,122106193731505510311919660),(455,15053020595190753755202),(457,981897982155833478),(458,9372085525508798193821),(459,932334193106534532),(461,123709689569486),(462,4686036001307274756137),(463,633901772974213054940499288148),(467,129672347174268019105546306),(472,1139537164662710374),(478,8560262142083845914759),(479,77078356079871732097482909),(482,7859123705255805558836),(483,13209409044479287631951),(485,12986944727638283509831),(486,123323420671528301392224322),(489,8301953676907440742550),(493,1657454959228485679),(502,262470492258846274375257702404),(509,37480722248663321169739820),(512,7707625171273088210691284502265902),(527,92369110876200),(533,841883855432555732500256227348),(537,99516339626118),(539,70126147164367078200475797),(544,1031445275242373267),(552,6896281739058667973788143892611076),(558,194069977014277),(568,8117351107838344331409),(573,1148538315932745878),(574,1612345298024521769),(575,15385147559110341468186),(577,9298280535365206507668),(578,1860056472005165118),(579,1004420928095289396),(580,136904768659640),(582,8302034749398522790045),(583,1603350193733673028),(591,4058770141607484588068),(599,202317521879085),(602,1121523315238371524),(603,12839492374438441811996),(605,2515281262251981731506388558430236),(606,127558852821127),(607,64684172740252481725300777),(623,4650222659586080175621638772194707298239266894),(624,1121515066551074856),(625,1135030266232471708),(626,1135030266232430748),(627,30528513261094473681895444),(628,262463237929052725169335877636),(637,1148557009174143191),(638,311992929939422362203222278210),(645,140754468757724),(655,1144037465621446861),(658,4686035998007800537108),(670,33249444991014926211686420),(676,15436906723),(678,14942159966420623998980),(679,202317388062737),(682,15503335559),(684,1603336998922854436),(686,77077581330115491655917730),(688,1139547610292166869),(690,1076479072627450006),(691,1139527816062607517),(703,108207052182773767940718695),(706,9408961004756541432034),(707,4686036000207494955093),(708,9445881505704490549398),(721,76473745600619275282096285),(726,8191129076933927813265),(728,1010265461440143036158560649282),(729,1657393389731881008),(730,1616862093603823717),(731,32946955232168386186657838),(732,14093884496543895789647),(740,626467786025530756280627101858),(741,13429788191944442740780),(746,138554371768492),(747,9371990951566763475142),(748,138554371571884),(756,25994340330651076257693700),(758,1144041314314608809),(761,628948804112657884645628084321),(764,131407076245678),(765,139654017433774),(766,193520556802065),(767,995412629462950021),(768,197369720045648),(779,1927607717301207090),(787,38085258972483372102139948),(792,1148557009912266936),(800,14352134411077055889466),(805,1148555905367113890),(806,1139528367697362984),(809,17614238568165740544017971682778382365),(810,846817485650474674932542914582),(818,193528073035870),(823,222108462727197),(826,945851479941218425294440882286),(829,139104865665236),(843,116558702215221),(845,574473397570477072627467960454),(846,138552692867125),(847,122414069709929194960519174),(848,1585336894333083677),(849,11275468849),(850,1823994134176776196),(851,32038969428721473016610820),(852,1842008532686258180),(853,8080646798915438805127),(854,1153061709319880894),(855,140754200338657),(856,9408843893572164190248),(857,3547445),(858,1751958533056086060),(859,3579091736498750930966),(860,136349105856521),(861,19948751844240868136501252),(862,3318025),(865,3318029),(866,3481873),(867,3547409),(868,1769972931565568044),(870,18791702536),(873,3173137230899041058820),(874,3318039),(879,3514649),(880,3547417),(881,15101255893),(882,3318043),(883,8560226112736332939399),(884,76473745600619274946453654),(885,3252517),(887,436899746758705172),(888,17614360247760827689729412805945384964),(889,7674566190327542120583),(890,15237839337041427152983),(893,9371909852130196578344),(896,3547433),(898,14499618272979467206722),(899,137454121820307),(901,414377900465373204),(902,1842030525603495980),(903,14942340130748496445506),(904,1878068121400131634),(906,423386198426435604),(909,936836693155217543),(910,122060287959250),(911,1040457420017836166),(912,3350845),(914,4649056922773817245740),(922,3547457),(923,31133566403653505653219348),(925,4259929638372505564529364692962680494338179138),(929,3318087),(930,3318097),(932,70126147164368727669645445),(933,77380587539282838315892845),(934,14295474323),(935,22542404452369),(936,1153061709319626942),(937,3318109),(938,3449113),(942,262472608100405034158728986628),(943,1616862093402497118),(944,309517654545131344502293037076),(947,972894630655205523),(950,990912329042010308),(951,3514711),(953,1121517267790217412),(956,756685010740740136),(957,105006112079889),(962,9408979014756534509774),(964,3514721),(965,1148554809278398645),(969,3449189),(970,1013430327178879126),(972,626467786025566774630070681732),(974,3449191),(975,3481959),(978,140754468741339),(979,307042076661112988414421516332),(986,3481969),(987,1121523316177797284),(990,9445746396616225063069),(991,963850593599782998),(993,1540300898059345987),(994,810728206269186100),(996,127005539819670),(997,4422080338314117699579800034803847),(998,9335065928322052685958),(999,16912711733),(1000,136354073264332),(1001,3984951637362918891525),(1003,12148048020),(1004,210015244632123),(1009,1139547059999383758),(1010,1139531116745236676),(1016,9445872497405791477908),(1019,1139547610023633044),(1023,9187478468785342161058),(1025,116011228922022),(1029,16913375373),(1030,6383294111765882896529),(1034,138001058799764),(1041,1013430876867526816),(1045,136901949825159),(1047,1121518367436087446),(1050,9150544413602230616196),(1052,1148554809681043669),(1053,125908847091925),(1057,269899643983874462136911577092),(1060,32040223973969267557703684),(1061,32040297760945562395926534),(1062,1035926878865449012),(1063,1116972981131706408),(1064,1720497661725851751),(1065,8449613206687674122437),(1067,972895730300788883),(1068,8560262142081161560199),(1069,123314344747336099095494722),(1071,13134545706772720951337),(1072,8080646798916378140820),(1075,163284725137456),(1082,841827035181132546334219354116),(1087,486442088821719057),(1094,137454121533523),(1099,990910679572979859),(1101,267425577478387965482737369108),(1103,17114521813),(1105,101167217918085),(1108,101553310987325458780332041),(1109,8523413694878959665321),(1110,1117016417613029573),(1112,136349240836228),(1114,15385147562959034818596),(1116,139654017458350),(1122,76775977064532883361136692),(1130,202317387923497),(1148,1842020080779714564),(1153,2150175605558518084890695901233196),(1155,216195324518252552),(1157,1720444885033345118),(1162,9335178537559157022773),(1163,2892073),(1164,2892057),(1165,896320791397974151),(1166,104465954152598),(1167,1720444885033271358),(1168,69826169782320),(1169,436900843653087249),(1170,136904701550776),(1171,9445854485753644220468),(1172,3416421),(1173,3023205),(1174,8191286718314249896081),(1175,463922444504473607),(1176,9445881502405955821775),(1177,3383639),(1178,3416445),(1179,4612235516962065334364),(1180,4612235513113774637133),(1181,2555846082668395386435645477584962),(1182,131401304367238),(1183,9187519003378930417748),(1184,1720444884832018494),(1186,1121518367436087494),(1187,1265563178176782358),(1188,1013432525396541492),(1189,4686022493256701829161),(1190,1130524467246309524),(1191,1148557009912430812),(1192,12544348973408069525524),(1193,3383679),(1194,3137917),(1195,815249400431542409),(1196,815239504021577868),(1197,123709488226454),(1201,4612235518062315143248),(1202,1612349146651205702),(1203,119309091897396),(1204,140754200232105),(1205,127008962683044),(1206,436900843653070865),(1207,138553498271797),(1208,162730472685585),(1210,4686022494356415168604),(1211,562167573879150958004445300478435702440002),(1212,1148557009912398040),(1213,8265114191818946035808),(1214,14646949005897947717636),(1215,76473745609628674230583383),(1216,140200081932438),(1217,140200082030742),(1218,3416405),(1219,8191340761509778399374),(1220,1616862092127354942),(1221,1044962122311188649),(1222,127008962699430),(1224,53332622688273),(1225,1153060607123431581),(1226,1040450275608510614),(1229,115465033918161135642271766),(1231,140204713124076),(1232,122060287959175),(1233,140202229817479),(1235,3137857),(1236,140204712927452),(1237,990910679573176468),(1238,139104999932013),(1239,111234163051921926785728560),(1240,945882303675396962261567692846),(1241,1148545463832322223),(1242,968391029953650740),(1244,959375034605666356),(1245,1148555356684542047),(1246,226505905651792),(1247,262470492037476332793191841836),(1248,1116997172468170902),(1249,101167217746067),(1250,117110337872019),(1251,968383332164452484),(1253,140754200355029),(1254,1153060609606721693),(1255,1153045214363517085),(1256,9335025395928627650708),(1257,7383671118877702654951694163902508),(1258,3023169),(1259,3416373),(1264,30528992889958886600376340),(1265,3579082728199984545812),(1266,118761685926023),(1267,1121522215592526022),(1268,1117016417478754461),(1269,140200551743650),(1270,25703202864),(1271,1148557009912398008),(1272,886430358055547184898269569122),(1273,17114325164),(1274,140754468700269),(1275,9445746397716005167311),(1276,3383655),(1277,1720444883154198590),(1278,116010826121366),(1279,140754200363189),(1280,102770058244436240212721684),(1281,1819512527466643500),(1282,140204712927445),(1283,1612349146651058246),(1284,1040432680804884615),(1285,136901278531636),(1286,1153060607929000084),(1287,572025879065509936),(1288,1031448024491663508),(1289,981902929958592674),(1290,12349513876),(1291,1017935026518900883),(1292,999917328065257639),(1293,972894631258988692),(1295,340319257460493890709275695937201821098118),(1296,810733704968315012),(1297,2629929),(1298,67103426741923787264245910),(1299,1044961022799683748),(1300,1715922041267961924),(1301,136904768684213),(1302,21104030009140724628202379155176013868),(1303,3449175),(1304,3137879),(1305,572025879065829446),(1306,1148557009912447198),(1307,1139536613564719249),(1308,136354543165644),(1309,9298203974172413624516),(1310,76171071437359852419358856),(1311,3449129),(1312,3023145),(1313,1661854653530554404),(1314,33551491928950896100589612),(1315,1153045214564884685),(1316,76170886956420413016080517),(1317,37782953658532082238308398),(1318,125906229469332),(1319,9335183028513058496708),(1320,139102919516317),(1321,1139538264443338957),(1322,65894242622850078675615876),(1323,62871706505693199774892168),(1324,2629913),(1325,193520556679197),(1326,4686022487209388245054),(1328,137454121795771),(1329,990910679572709445),(1330,37480611379034499618013212),(1332,9408965508355497230498),(1333,5192888661883874720889247201091775),(1334,226505905651804),(1335,188572754493532),(1336,3579091739247999860806),(1337,117658214178902),(1338,119996218165282677155143698),(1339,462804790350093481308189430282135533568004),(1340,4649079464411789738028),(1341,1661854653530554376),(1343,4503200068977317249492131974881332),(1344,140754200363221),(1345,153934379532305),(1346,8560262141533351903367),(1347,120411020517526),(1348,193520556818449),(1349,1711436586065633372),(1350,262474421489161483201370275844),(1352,1787965337157812228),(1354,34088081866772),(1355,1531274456545517588),(1356,1157565308677652533),(1358,4686035998007800537158),(1359,108207052182773762571952211),(1360,153937466695687),(1362,7969930302377627287687),(1363,12349513892),(1364,122060489294039),(1365,125906430894253),(1366,1139532766214004893),(1367,153934379589637),(1368,98967321813032),(1369,1783483730447679532),(1370,37783433354950489835978772),(1371,2150190453584585897409895756611588),(1374,14610298737421724516418),(1375,1771072098453525004296),(1376,486442092244631600),(1377,1819524075560099884),(1378,153935184994309),(1379,1612345298226176079),(1381,1333121018595975206),(1382,123625283020393905364451332),(1383,16711590021),(1384,1387155418031472676),(1386,16711590052),(1387,12080611380),(1388,1126004372998078621),(1389,136901949825174),(1390,9335097462319832473764),(1393,981899629007347752),(1394,1720444884832018526),(1395,1265558230038773780),(1396,1144034166146474110),(1397,8191210140627708854419),(1399,968391029953372212),(1400,9408979025202096021672),(1401,101167217917973),(1402,1062975420302393508),(1403,4685968442363652587568),(1404,3481897),(1405,7637672708777528328325),(1406,4686036005155095838768),(1407,140204511707358),(1408,2941269),(1409,16644276277),(1410,1139547610023633080),(1411,140204444131478),(1412,1121523316177813670),(1413,8117346603139205333137),(1416,123323420585954960468361245),(1417,118761685827731),(1418,1720444883556851799),(1419,67103352950439494349406353),(1420,136904567357624),(1421,136904567431352),(1422,515039277629059442638784151688),(1423,7748194942240954539450896461873196),(1425,108210888628097960200814670),(1426,139104932913377),(1427,139654017376430),(1428,140204713124021),(1429,4058770141607283441712),(1430,153934379515921),(1431,136904701567160),(1433,4058770141607283261478),(1435,1153045214430691535),(1436,8707854109071897763973),(1437,8560329700476303057032),(1439,77379554463061318959366301),(1440,77379554476576516559077533),(1441,1121523316177961144),(1442,127005942497455),(1443,1139538264443216077),(1444,8523368657784918950023),(1445,1035944471051493460),(1446,1035945576267300947),(1447,1842008535035191302),(1448,124806919266468),(1450,9408852906269715513494),(1451,8449568166842102784136),(1452,9150521906049991196817),(1453,1153061709118161007),(1454,1031448573777354916),(1455,65894242622850079749456006),(1456,572017632124321840),(1457,76473819184912146277613718),(1458,1612349146651205670),(1459,9408852906269715611798),(1460,115465624470698665555320926),(1461,8117540287063797440669),(1462,1657394489109307440),(1463,101167016493119),(1464,140204377366732),(1465,139104060407931),(1466,9335025395928627847325),(1467,1071978770998018193),(1469,77078171576397250046582941),(1470,1333122117302255623),(1471,38387453520385336395939878),(1472,9335065929974743187604),(1473,1720444885033402430),(1474,138553901416550),(1475,1044953874766004359),(1476,127006345150599),(1477,1540287703718486023),(1478,16711876777),(1479,123324010841229073163264048),(1480,1148536666665402575),(1481,15053020599039849799746),(1482,188022797295635),(1483,64079746868077093224218708),(1484,1657385142790660173),(1485,1130522268155822230),(1486,8302034753247350333585),(1487,1139529467276443853),(1488,139654017433777),(1489,162730472669201),(1490,4058770141607484751920),(1491,8302034751047588905117),(1492,8117540287063797440645),(1493,3023129),(1494,118209647976595),(1495,136354408882380),(1496,16644276349),(1497,118209849376915),(1498,196821105041475),(1499,1612358492500041798),(1500,4686035998008270356542),(1501,572010485097603134),(1503,193520556802127),(1504,1585336894333083733),(1505,911234490275600572310266429481),(1506,7674638256168252833927),(1507,1044962122512343215),(1509,1612358493842235462),(1510,140200082030615),(1511,7674638256169058181253),(1512,1139536064413335652),(1513,193520556802125),(1514,950360688592978068),(1515,968383331761438748),(1516,195729983045699),(1517,1585335794821406800),(1518,9150557956290641444996),(1519,15385147562958699274317),(1520,972895730905170070),(1521,3099395315889445421062),(1522,9445881510103007060174),(1523,77682819084262887344480413),(1525,153937332477957),(1527,1612345298024800335),(1528,1837514832556367876),(1529,1135029716073300092),(1530,1603340847884836932),(1531,14611478699767428341840),(1532,131407076188334),(1533,1153045214095073440),(1534,4685959440113609506864),(1535,21475344401),(1536,1071984270167023831),(1538,108312969494662),(1539,126454307012661),(1540,1333121018260430853),(1541,923325895078453383),(1543,1265537886321950728),(1544,12581165902558564524052),(1545,216195324518236168),(1546,4787215711312213236697871265726632),(1547,118210252128422),(1548,972895727079120967),(1549,15385147574503235821645),(1550,963869286773473301),(1551,1459212463857246217),(1552,1139515171880190109),(1554,981902380337037398),(1555,1445725307562344510),(1557,127243943974902352740499493),(1558,63473212927221098099327446318045315116),(1559,1117016417478811854),(1560,138001461330070),(1561,1589840494832894014),(1562,841883855432596268745663037460),(1563,71939609662750368669941926),(1565,139104060407995),(1567,886432171481282684980134993958),(1568,1121521663688933544),(1569,574473397422916649530787659940),(1570,122408425186410819356295234),(1571,4686022490508124454999),(1572,1004420928631717972),(1573,1121517267924459668),(1574,140202162454706),(1575,140202162454709),(1577,968382232652865668),(1578,314474552821487180410968883246),(1579,1657393389127729200),(1580,9408965499558397796542),(1581,9408807865323961450646),(1582,1585335794821480533),(1583,1585335794821480477),(1584,1148557008301646014),(1585,841829452995864751357164568580),(1586,743153318653927441),(1588,959366236432547868),(1589,1139547061006106844),(1590,7859209291242790887558),(1591,1661881595122647120),(1592,1062975419496824969),(1593,1044953874564259973),(1595,118761685926095),(1596,1121527164602982598),(1597,1044953874766020741),(1599,27649359920),(1600,1711437685778587740),(1601,9445881521098660233422),(1602,3579091739247865643028),(1603,9445881522747927675086),(1604,140754200232117),(1605,972890232742617221),(1606,102762421292389724458352660),(1607,564565947730748943468252504199),(1608,1720444885033402462),(1609,959367887847833757),(1610,1153045214162182304),(1611,4686036004056188305456),(1612,1860056472005361702),(1613,140204511797473),(1614,1035950524204638342),(1615,127008090284179),(1616,9335065929974743072916),(1617,9335047913923944972316),(1618,3579091739247999860758),(1620,7342560826347343609896),(1621,1121523312151003272),(1622,59380138213393),(1623,1720444883556876350),(1624,202866405638224),(1625,495449291499372592),(1626,118761685311583),(1627,2150175607069896720337864199553028),(1628,1040457423171911813),(1629,1139548160047939757),(1630,136904567357609),(1631,1121526065091354820),(1632,92369111253032),(1633,972895731307823254),(1634,6678478045741919027240),(1635,1121523316177813639),(1637,990910679572783251),(1641,1126026365982359730),(1642,136904567333048),(1643,136904768676024),(1644,136904567349432),(1645,1031448024491663570),(1646,1153060608667295957),(1647,127005942497415),(1648,1603340847884836900),(1649,3579091739248268337174),(1650,1126026915805282482),(1651,990910679573217413),(1653,1040432680335081607),(1655,990910679572783237),(1656,8302034753247350751377),(1659,1031443076219551892),(1660,1603336997177827369),(1663,8560329700476840345736),(1664,1139548160517644445),(1666,972895731106570390),(1667,423386199433068564),(1668,1148557009912316094),(1669,140754200355032),(1670,972894631594926228),(1672,175926021529617),(1673,1148554809748234456),(1674,140754200338648),(1675,125908511531156),(1676,1153058409308528856),(1678,22542404452360),(1681,136903627808903),(1682,130307430326444),(1683,22542404452357),(1685,972895731106242695),(1686,4058770140507771895876),(1689,92369446150184),(1692,139102651064525),(1693,15101255815),(1698,1031443076219043987),(1699,127008962322565),(1703,8302034753247350751389),(1705,140754200223928),(1706,202317522141225),(1707,1914090322020401200),(1708,4685968444013859700798),(1713,1071984270166999175),(1715,70126147096801536703266948),(1717,140199679279254),(1718,140200082030758),(1719,9335065929974743187652),(1723,98967322140813),(1725,1657385143259996197),(1726,8523224517305122979973),(1727,7969952820925654245509),(1728,981901280825409620),(1729,10330555025432120459270),(1731,4686036004055785652309),(1732,71335183677961894102401192),(1733,2535563671855448907461402672087084),(1734,127008962560169),(1735,1121513417351659677),(1736,4686036005155297280092),(1737,4686036005155297280085),(1739,959366236768223379),(1740,123709689569415),(1741,139104060408019),(1742,16040902799),(1744,1720444885033271343),(1745,463924093772226582),(1747,140204444491960),(1748,1603336999258398788),(1750,1044961021927252132),(1753,139104932864184),(1755,14093884498193163231319),(1756,97868280283286),(1758,1031445275242807444),(1759,8744801644812892143752),(1761,136904768684201),(1762,15906668685),(1763,193520556744781),(1764,17181909161),(1772,1076464776895651990),(1773,4686022490508124471376),(1776,1720444884026613847),(1778,2576128491667288936085707345477676),(1780,17114833121),(1781,1022438075987951764),(1782,193520556818509),(1783,12876304794493026664514),(1785,2150098842092411620113823582699524),(1787,8412679160296561352741),(1788,4685936921015491215398),(1791,32038674249289998237229062),(1792,140754468700379),(1794,1139547610023649464),(1797,1008926177124515936),(1800,122060287959187),(1801,11363649242107862130708),(1802,8560118009301034123397),(1803,116558701961237),(1805,1135026966690889852),(1808,9187334327205899813014),(1809,8744770122914773704864),(1811,8117540287063663362181),(1815,1720444885033345086),(1816,137454121795765),(1817,4686036001307274756144),(1818,1013431426018943123),(1822,202316515500080),(1826,15385134050510213890067),(1827,7342691439533838475398),(1830,15237452008780970213426),(1831,224857241853998),(1832,262472608211103519599787155502),(1833,2150190453584401461496005454520324),(1834,122060287959238),(1835,309517049676330112222436474926),(1837,97318457409577),(1838,1711436585126027349),(1840,402911936794586905668454704529741002719236),(1845,33249260523574189116170278),(1853,115461750888668850079776862),(1859,1044961022799421573),(1860,21475344431),(1861,402911936794673563889425295793762731180036),(1865,138549739823144),(1866,77078245408419437501218966),(1867,9408965503957450621078),(1873,1720444882952634415),(1876,13429788191944442880044),(1878,77078245372382394145046678),(1883,1319609671501783044),(1884,9371990951566763212966),(1887,104465954029703),(1888,10920936388789107236900),(1896,981897982156013608),(1898,59243416400319521383055493),(1901,74961444515354237740400785),(1902,222108462784558),(1904,92369446740008),(1905,1008905279020638229),(1907,1603338098971279396),(1908,1153060609606852781),(1912,262470492037476332793191899182),(1915,783720904035377307),(1917,15369412777),(1918,12819202210),(1921,1932095923027591238),(1924,1657381293090275375),(1927,1062190941012775684812911058965),(1928,981902380739747989),(1929,1040435979876712617),(1932,1148554259522642124),(1933,123155436830816),(1934,1842018981268070406),(1935,1720444884831682607),(1936,119860459266183),(1940,16644235396),(1945,136349911523349),(1949,202318663221295),(1952,140754603188431),(1953,70126184012817578937352326),(1955,1657385142521823249),(1958,16711950505),(1959,1117016417277452494),(1962,314468808837257363755238744070),(1963,12544168821173281521669),(1966,7342632901535245418628),(1974,140204511576175),(1977,123155772080181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753263 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc4b384bf1109 0xbac39241cf88ce 0x178439a82df061a 0x2fd45d28bfd0f2e) (w 0x98c0e780ed063e 0x14c56b85bf1116 0x76a076c1d9058a 0x2b5c2df8bfd0b6a)) (q (w 0x223a0edc26300a6 0x76c44980ed1b4e 0x6441e5834281db 0x1c343a18205079a) (w 0x2ccc23e81bf1406 0x73c17582df12ca 0x1ec449a831f111e 0x2e940c587b90f12))) (q (q (w 0x21f42df85450fa6 0x98c2d980531116 0x62e076888515ae 0x6462518aef1101) (w 0xb7c17581170315 0x98c44580ed110a 0x14e56b81db00a6 0x45e2d080ed910e)) (q (w 0x58a0c5c1d10431 0x283c44388890b2a 0x2e34431805304c6 0x249a0edc46b0012) (w 0x25a4102c86300a6 0x76c44983cb8d16 0x283c44441db88d6 0xf2c449800904c6)))) (q (q (q (w 0x13ac71143ef88de 0x81c2248d890bb2 0x151c5848183067a 0xcac4a48a7e889b) (w 0x1cc0c387f50f6e 0xaac15381e303be 0x28bc51f844d0372 0x11bc0ec80090c9e)) (q (w 0x11f60b68b1b0b42 0x31542f18d8b0309 0x3c7c336891f05be 0x18e43ed87e905d6) (w 0x221c23e83ee830b 0x6142048a0b00a6 0x98c23783cb1126 0x21f400481db1102))) (q (q (w 0x24f463c41859116 0x2e9c0b38a7f07a6 0x175a0edc16d08de 0x13ac2868449067a) (w 0x3d3443143cb83b6 0x73c0044185830a 0x31520e7cf4d10c6 0x292c30187b11836)) (q (w 0xfbe31c84f909ee 0x362c4c283150849 0x1f9c1a0833f1586 0x325c57282130b8e) (w 0x58c440840907de 0xbe417b884d0b42 0x2443e888b0c72 0x14c4438263030a))))) (q (q (q (q (w 0xfbe7a688631112 0x224c23ec68b0d5d 0x218c029888707de 0xcac60a43ef9e9a) (w 0xf4c2de85310a5e 0x362c155865103b6 0x176c2f18c790b1a 0x151c25e887d1116)) (q (w 0x218c02988870b2a 0x76e004863905d6 0x324427c8d8b0801 0x1fa417581db1bc2) (w 0x346443e888b0fb6 0x282c17b82f90c72 0x344c44981631102 0xbd400481cf1686))) (q (q (w 0x14c44383ef0b2a 0x76e0c28f4d10c6 0x28bc22682ab0795 0x1024505816d03b6) (w 0x193c0b184bd1102 0x2d0c2a3800905ea 0x221c1f785951a26 0x73c7a6886300a6)) (q (w 0x5b459f4163830a 0x220c2328968830b 0x142416b41cf82c6 0x73e0e7820483b7) (w 0x224c0b181db1105 0x2e320edc1cf0d16 0x220c46281db08ca 0x58e0e7868b02c6)))) (q (q (q (w 0x73e229861f0429 0x220edcd191111 0x6460b188850322 0x22240ab80ab0969) (w 0x11fc3e28b1f011e 0xc5418f812b008a 0x321421180d501b6 0x121c22b83a1080e)) (q (w 0x94c50186e50232 0x1e0439a898512a6 0x88c16f878d0f06 0xbb44088d870a4e) (w 0x58c442887d1116 0x13ac5c688630322 0x26d444086391626 0x23e28d80091126))) (q (q (w 0x221c572869103b5 0x224c31c81630c9e 0x36c55b412b8012 0x15142dc857d186a) (w 0xb7c095834d1112 0x1b844c289f912a6 0x1e0c3c0845d0446 0x222c62e8d870f1a)) (q (w 0x6440b1888510fa 0xcf42758b8d10c6 0x26d44408639011e 0x23e004851b1126) (w 0x221c1998e110f89 0x2e34431834f00a6 0xccc076412b811e 0x20c4095845918a6)))))) (q (q (q (q (q (w 0x3b60478b8d10c6 0x73c4188aa91425 0x2e344318053110e 0x24327808f01da) (w 0x55e48b8ba28257 0x15c4440818717b6 0x2405583b51076 0x22141f98053110e)) (q (w 0x16f465641db82c6 0x76c1c1803718e2 0x1f140958c730fea 0x221c0e7834f1c22) (w 0x2214004864f00a6 0x23c431819102c6 0x218c08b80ed171a 0x6dc6d6408f971a))) (q (q (w 0xdc51340ed8ee6 0x10fa095c61f1ace 0xe0c02d812b078a 0x221c07680ab13ce) (w 0x12fc44081d900a6 0x58c4428009011e 0x26e4440405b822e 0x2425f805300b6)) (q (w 0x13840478163110a 0x16e4d3825280a7 0x1cac399878902f9 0x13b42078a70811f) (w 0x12fc05f88628157 0x259c0b188850012 0x222c02984671106 0x14e0cf8d7c8013)))) (q (q (q (w 0x7d4106822718e1 0x36342cc855d0342 0x30c434240bf839a 0x8643258a60822f) (w 0x58e32186948257 0x15f42ed81b9022d 0x2444741178af2 0x5f645481e28013)) (q (w 0x2f9204bc22d012d 0xf5461241918732 0xdfa0dbc3b5033f 0x10dc14f406580ca) (w 0x129446441cf96a2 0x7d617388f283b7 0x302a102c2e70011 0x2fc2f6420d82d6))) (q (q (w 0x5fa05fc1cd0566 0x2f2c572422d9692 0xe6640a800885af 0xf1646c804f1191) (w 0xf2e07b80f102fd 0x26aa01cc5030071 0x2efc61a43d38996 0xfbe13b8e4487ab)) (q (w 0xae2088c11b0221 0xf4a200c05900ae 0x12ac40b43d388d2 0x37b425d44378946) (w 0x11fe1298edc889b 0x327a243c4670789 0x5ac40c449388ce 0xb4e2ca82d28957))))) (q (q (q (q (w 0x292419c83bb197d 0xce62ca85470e92 0x5fa25ac03f0409 0xce62a387070672) (w 0x9b41a683330429 0xb4c19c83c51c22 0x2643398677096a 0x346434885950a8e)) (q (w 0x107467242158a42 0x33c710426d8c92 0x17444f5812b0362 0x841958cbf0f6e) (w 0x151c0a889b304da 0x33e141803f0b2a 0xf12095c5d91b11 0x854236846705ce))) (q (q (w 0x33fa0a8c03f0012 0xb94255421588ce 0x2f1c12780b104db 0xdfc59385f3080a) (w 0xfc00489790706 0x54452980990a42 0x2c62ca82150a8e 0xfcc5968bab0c09)) (q (w 0x9b43fd424f84c6 0xd8c12180e7049e 0x22ec073824f0ff6 0xbfc16c42d38bb6) (w 0xfe410c85fb0c8e 0xb4c2c7837d03a6 0x39c058824f0ff6 0x16f410a864d1176)))) (q (q (q (w 0x32fc6bb81ad006e 0x2642ed83331972 0x5442ca807b002a 0x2c601f80090a8e) (w 0x1e9a05bc26d016d 0x93c27789e3075a 0x2dc3fd896d07e6 0x86c56e8d77044a)) (q (w 0xf8c1f281370432 0x1f242fd88b90786 0x226446d80e7021e 0x151c2a5864d1176) (w 0x1ec00a864f0bb6 0x124c141803f0012 0x1e640bf831f019e 0x5404c803f0162))) (q (q (w 0x151c2ca84bd02a2 0x351c4f780cc8133 0x5442ca80990582 0x11b465e812c8133) (w 0x16542a3803f0132 0x106c672409982a2 0x151c1ab8c050506 0x145409040b18b2a)) (q (w 0x33634687a4816f 0x8ac0d880370429 0x165401f8cbf0f6e 0x4b6103812a8243) (w 0x2c9a09bc5951801 0x2c41038b9b0ce6 0x16542a3856b1b12 0x382a058cd19007e))))))) (q (q (q (q (q (q (w 0x81c5934151950e 0x1a34689812b0bae 0x159405883b902a2 0x46409b84671a32) (w 0xfc2ca85470242 0x3440b440b18132 0xf8c1f283390c4a 0xcdc66382a3054e)) (q (w 0x82c59381830bf6 0x1a3409580d1840e 0xfc2ca8b430a8e 0x1ec34841219a32) (w 0xee4090412b919a 0x4840688d888243 0x34642a3812b0d1a 0x34601f85951686))) (q (q (w 0x3444bc868b12dd 0x346401f80090b2a 0x2c9c346812c81a3 0xccc18c80cf0256) (w 0xaac58480630656 0x5401f854701a2 0x33e5a18d190b2a 0x16542a38dbf1475)) (q (w 0x32fc11581b1006e 0x2332068c7b7007e 0x402090c07b0d1a 0x122c069853902da) (w 0x107450b8ce50922 0xd241ad83190042 0x151c197832b0666 0xaac151812b002a)))) (q (q (q (w 0x16342c5858503aa 0x2d0c09080d1019e 0xfc2ca85471a32 0x34601788e6819f) (w 0x2332069c099096a 0x4466410188de 0x34c03d81008243 0x26401f80b1019e)) (q (w 0x2fc25e871e8133 0x165404c82c1002a 0x7a465540998a8e 0x22ac1ef83691742) (w 0x167400a898b0b1a 0xc72058c1cd0582 0x89467580bf821e 0x5477e81cd00a6))) (q (q (w 0x2fa029c6211e26 0x7340298e151412 0x16746e180b103d6 0x29bc22740538582) (w 0x2fe62281fe8163 0x33e13288671745 0x34e6778ccb02fd 0x1982080cb9514e9)) (q (w 0x13b449b412b89aa 0x179472b412d8c76 0x98c19382df0bc6 0x4027849d095a) (w 0x546175870c826f 0x56617381590011 0x60e40b80011031 0x5660ac8b25005d))))) (q (q (q (q (w 0x2b3c4e18cdf02fd 0x8b20d6c27b057e 0x136c1c38ce70222 0x7a630f84bc83a7) (w 0x3a4a0f5c74d02fd 0x14c105c86b0096 0x241a116c2bf0012 0x93e47c86a900da)) (q (w 0x17042ac892b1785 0x13c45c9838f0a5a 0x1eb42b9836109da 0x2a842748aca84db) (w 0x1cd43708701061a 0x198c127826d0f1a 0x24141e289cb0d22 0x38c06a82630096))) (q (q (w 0x24173818f01b2 0x34c0f4843c849f 0x307445d84db08da 0x166c173824f11b2) (w 0xafc00480e701aa 0x233c02581f483d3 0x7a615f800903d2 0x2264173804b1165)) (q (w 0x2cec70d424f8012 0x155406984c709b2 0x34743e7880700d2 0xf140c7846d0e9e) (w 0x24025859b11e6 0x8f41e6426d857e 0x24173826c8547 0x17a4709426d857e)))) (q (q (q (w 0x2b2a153c72d13ae 0xa3c38b8af90716 0xa9c18686d304ee 0xb6c01182630246) (w 0x3474036807105c6 0xc3413b84e8854f 0x2be43998e1303c2 0x1b6436e86df13ae)) (q (w 0xa9c036807104c6 0x14f20f0c0231a3a 0x78446742a78b7a 0x93c0f4826d1bee) (w 0x56402980990ae6 0x7a611682bf0012 0x63c39686f90091 0x136c625404984c6))) (q (q (w 0x119c1a682a4845b 0x4644ca424f8b36 0x93c136c61f08ce 0xb4e2338d0a849f) (w 0x26412781e90d0e 0x5401e424f83d2 0xf60f4824f08c2 0x74e209846103a5)) (q (w 0x852127c83903d1 0x26140348c8d063e 0x23cc0c780491826 0x98c34e82e701ce) (w 0x15cc749824f0b36 0xafc00480530132 0xf40f484450046 0x1a4416981e8842b)))))) (q (q (q (q (q (w 0xf601e8159042a 0x6ec00441e9965e 0x93e17388d8842b 0x249445f800103e9) (w 0x1ec1e241f5919e 0x7a4492828505ce 0x39c0f042d3807a 0x2640fa818f0ae6)) (q (w 0xf449288bb1132 0xa1410582d303d2 0x21e20f0c1e900a6 0x249432688690b0e) (w 0x7d643786fb10f6 0x128c5798bcd0e15 0x21a2105c27b0812 0x2bc443c820b124a))) (q (q (w 0x309a0fac86b03ea 0x2b0c1c6830d0c7e 0x304c038806d0d4a 0x310456a821b030e) (w 0x13cc50a80d5001e 0x230c44a88cb04c6 0x166c4ff86910002 0x240fa89250376)) (q (w 0xd4433c859085a7 0xa6421981d51056 0x9ec2cd89ff04fa 0x82e105804e83ab) (w 0x2bc4105892503a9 0x75449283c483ab 0x7d416981bb15e2 0xf40f481e10012)))) (q (q (q (w 0xf60ac80530132 0x14e17681ad1035 0x2334029897f11cd 0x2332029c205165e) (w 0x14c4738001165e 0x14e01e8159127e 0xa920d6c46712f5 0xd34233866304da)) (q (w 0x206c0e981ad0b36 0x239c03d88cd05ca 0x14c15f800905ce 0x2642b98159007a) (w 0x134c2618016807b 0x132426e8d8080a7 0x11fc2a68e1280f7 0x85204cc7330e32))) (q (q (w 0x3d45cb415985ce 0xb9c02741ad902e 0x98c2d941bb8002 0x44a8804e83a7) (w 0x9fc079829c83ab 0x77627681dc83c3 0x7a620984610875 0x8b41c380f702fd)) (q (w 0x3ae17180ea83eb 0x2182090c1211179 0x136c40c420b882a 0x27c1848164845b) (w 0x594406830082cb 0x9b6077812f02cb 0x2ad2152c01d0725 0x2d7a070c4b101c2))))) (q (q (q (q (w 0xb4e1fe83f71b32 0x21e200bc01714a9 0xbb441042d99dc2 0x1045ea42ff920a) (w 0xa92020cba901f6 0xc662698e350986 0x2a2a010c0210549 0xa9625683211452)) (q (w 0x338a00bc01d002d 0x21aa18ec4ed0936 0x119c45d432788ce 0x30cc293433788da) (w 0xd2623684868673 0xd5e26484dd0041 0xd6e26284d70041 0x17f21b0c5131c15))) (q (q (w 0xc621b1cb2d1232 0x11bc345817502ee 0x13ec4988a6a82eb 0x37fa0bbc5070f0a) (w 0x2912119c0510466 0xda63018609074a 0x180c3a1821d1585 0x1ed45918e2f19c2)) (q (w 0x1f745f789530f26 0x32044b187d50fb6 0x16fc2ee85b50a8a 0x1a34316421d8c72) (w 0x291c4fb8020870f 0xe2e34684cd019a 0xe4e0108d990779 0x258c3ea83f112ed)))) (q (q (q (w 0x15142ee85bf1516 0x180439d43b98c72 0x16e41dc84a70a46 0x16fc31c85451216) (w 0x18e42518c468773 0xee62ee83b8877b 0x97c2e18193093d 0x284c28c8b168327)) (q (w 0x344c43d43cd8042 0xc0c0eb43e390da 0x1de414182b5056e 0x136c67743e59982) (w 0xff427f8ed0880b 0x2fec23185410a76 0x131450f843c883b 0x14040c8444f8c8a))) (q (q (w 0x34544374487807a 0xee44aa8c808917 0x27e43c6825c8773 0x12462ee86d70dc2) (w 0x25d2249c4c51c01 0x1474358449d8c1a 0x12b645180088957 0x24b225ac51d1d59)) (q (w 0x186c21f44bd8a3a 0x170c6bd8552897f 0xfe01f80088993 0xde41c187491951) (w 0xcbc21d84170c3e 0x135e23788768997 0xb9c07cc0f90011 0x21c2270c64f05b2)))))))) (q (q (q (q (q (q (q (w 0x21ec34785dd007a 0x2fdc4be88b489d3 0x21cc15f8cd910de 0x2ac4173803d10e2) (w 0x1ed43c1845d05d6 0x21a4251852d0f0e 0x6a412144ff90f2 0x1de4196807d0086)) (q (w 0x2eb4662816b0116 0xfcc3f982d91346 0x119c43d84ff07d2 0x122a121c8791562) (w 0x90c33186910772 0xf4438887310ca 0x21a425184450a42 0x22121c87908ce))) (q (q (w 0x138468642998532 0x21e412184610826 0x41c58386fa8487 0x2427081c08917) (w 0x13fe43c82e710f2 0x140643c81c11561 0x2ac4091848b18b9 0x26143c187650dc2)) (q (w 0x3540eac86b03aa 0x90c27f88690a02 0x331416c424390f2 0x3b4428c845906aa) (w 0xb9c0048119150e 0x221aac24310f2 0x50c0b3448b95b6 0x138443444ff82d2)))) (q (q (q (w 0xd520eac0d503aa 0x21e40ea8445064e 0x3b445098be083ab 0xd5608c882d150e) (w 0x3b42121c24308ce 0x9fc00445058a32 0x7560ea850084ff 0x8120e0c1c10011)) (q (w 0x140650782f51056 0xb9c286cacf0011 0x21c428083e50a53 0xf9415f820487cb) (w 0x7dc14a81fa840b 0x6a60d4800883ef 0x220cec19d0011 0x2474004429b8536))) (q (q (w 0xafe15f800887cb 0x2214ec29d0011 0x2564004429f853e 0x3f614280fc8a03) (w 0x2207ac0f50011 0x3cc00440ef81de 0x3ee07d800881e7 0x2214ac2950011)) (q (w 0x255c00441a38346 0x9ee13d80088a77 0x22148c2910011 0x69400442938526) (w 0x6ae0d58008834b 0xb120d7c1af0011 0xa140d842c5850a 0x14fe55380088363))))) (q (q (q (q (w 0x222a6cad50011 0x27fc0044551942a 0x91e12380088ab3 0x222aecb510011) (w 0x2eb4004457d96ea 0x160e3eb80088b03 0x222c2cc930011 0x20ac004458798d2)) (q (w 0x163657880088b17 0x222cacc4f0011 0x365c00445999556 0x167652680088b37) (w 0x222d5cd8f0011 0x264c004435d86ba 0x16ee63680088b73 0x2214bc2970011))) (q (q (w 0xa1477145c796c6 0xc0618080088ba3 0x222ebc9c30011 0x159c00445e79df6) (w 0x17a674380088acf 0x22025c2850095 0x7e400441f383e6 0xefe1df800883f3)) (q (w 0x222f6cb290011 0xa1451045f39912 0x17ee5f380088bef 0x22300c8970011) (w 0x1d9c004463b9c62 0x19ce4e280088cb3 0x2233bc2851aed 0x1e2c00442098412)))) (q (q (q (w 0xc5e18b80088cfb 0x3052340c69b0011 0xb540044699850a 0x1a6e14286aa85ab) (w 0x182219c4330011 0x71c0044061850a 0x3b614280ec838f 0x22142c3950011)) (q (w 0x73c00443959456 0x7860f08008839f 0x220d6c1ad0011 0x594004426d84da) (w 0x106020800882cb 0x2234ecb6b0011 0xa4500400983ee 0xf446041f78056))) (q (q (w 0x177459146ab918e 0x43c3df46b18a8a 0x136401046bf822a 0x1cd405f44c7898e) (w 0x1a140b186828d97 0x1e14154895a82c7 0x190c64d46cf98c2 0x1aac00088d08db7)) (q (w 0x1bf636d802e8dcb 0x13ec2f781971351 0x1a242318176832f 0x65c0bb44fb98c2) (w 0x1a2433d8c6108c6 0x1bf44868689141a 0x1dc6bf88b082ef 0x120c2678bb0832f)))))) (q (q (q (q (q (w 0xf4c0bb864f1422 0x1c0e5d881768dfb 0x176c2f7849f11f5 0x164c0f985a88e13) (w 0xf9c02a805f0726 0xa741a581870e12 0x188c30f82d3003a 0x180421e80d30416)) (q (w 0x2e74402826705ce 0x11a400a8703099e 0x23c42df83d31e32 0x17ca00ec1770dfa) (w 0x7ce345805585ce 0x760bb8469003a 0x1521c9c3f70735 0x5dc1cdc68b08de))) (q (q (w 0xb7c1758a7887ef 0x1cb43d8830d03a6 0x21dc13189010cc6 0x164e0bb83f711e2) (w 0x8fc1e48271137d 0x18062df81d311aa 0x39746c58bdf137d 0x160a37ec5bf126a)) (q (w 0x98c11c81df030e 0x1eec380872510ee 0x22bc48086630c02 0xb7c494887705ce) (w 0x231c2c989351cba 0xbac47885bf003a 0x5f2300c17707ee 0x1bf4382823b0eae)))) (q (q (q (w 0x74c46a83c904e2 0x1cbc3988a3f0f6a 0x14841758601061a 0x21dc13188af1202) (w 0x24d472e82df1252 0x16fc00e88c70b26 0x5de0bb83f711e2 0x16b20becb0b0601)) (q (w 0x3d3c2a0423b9e52 0x2fec23189e91682 0xde41a8868084e3 0xf2632c85470b2e) (w 0x10c21f880b15e9 0x196445881af01f6 0x10fe2798c988087 0x1a120a8c2df02a1))) (q (q (w 0x11642f78c370562 0xac61a684530c36 0x120624083b30fa1 0x2e422c9ccef1069) (w 0x402300c41308be 0x1cac39789330eaa 0x1a846f68c2c8203 0x1b840b889530f1a)) (q (w 0x5c612982e90dae 0x23ea350c0d7001d 0xf6c3864703807e 0x2c4418682dd0cbe) (w 0xba4293849504c6 0x243c62f890d0c86 0x1b840b887b50f1a 0x24040808a750dba))))) (q (q (q (q (w 0x2092080c6a1115e 0x284a0b0c8b102c2 0x13a0b8c4c109a2 0x8b446c404f8002) (w 0x22ec116c2e705ca 0xcbc11680ec87b7 0x120a260c8bb0b42 0x18b42b486570776)) (q (w 0x168467b84430c3e 0x134619b88bb065e 0x2362382ccd51175 0x18b421d865714e6) (w 0xa5451385710c3e 0xcdc26880f90e0a 0x134645d832f0b42 0x289c30f83db0875))) (q (q (w 0x168445d832f066e 0x1a6c1d9819e87b7 0x7c47a1838306fe 0xcbc2608633007a) (w 0x15a20cfc3db1176 0x187c1c1837f036e 0x3b43b6877303e2 0xcbc31983db033e)) (q (w 0x93a0cfc4d11176 0x366c3b941b78d1a 0x1afc618865e83e3 0xbd411681f10662) (w 0x17045018c4516c2 0x127c0dc81bd0b7a 0xb6c2ee8e6b0326 0x98c127897911b6)))) (q (q (q (w 0x37dc45d889911a6 0x6dc466803d11a2 0x67c467839510d6 0x6942b8419f8c5a) (w 0x4ac46c41b78b4a 0x4ae17282e71032 0x3c220f8c4a30771 0x126c329424f84aa)) (q (w 0x13cc63786068767 0xfe455243b98bba 0x1346178890c87b7 0x1b84596462d86b6) (w 0x105c20a80168ca7 0xe5c03c86e6802f 0x16402b82ba872f 0x18c48d465786fa))) (q (q (w 0x3bf432bc65700c7 0xa5c07988b08d37 0x27ac33f42978b3a 0x3c60788d448b3b) (w 0x266a33fc07707b5 0xada373c93312a6 0x15c03c8059058a 0x1c26173890c8e0b)) (q (w 0x1c14458470b89b6 0x1c2c2208deb01ee 0x1c1238bc621065e 0x1c2c21d80d30c46) (w 0x136c51d443b865e 0x764427844109b2 0x15a401b822b0362 0x1c5c21d8377144e))))))) (q (q (q (q (q (q (w 0x157c2c1443b865e 0x41c097859a8e0b 0x1c142b88187120e 0x28ec29d887704c6) (w 0x110413f84d909b6 0x10ec07c8069065e 0x1a6c458427f86ee 0x1c142b881ab006e)) (q (w 0x136426d8a3b0c42 0x10ec07c832f002a 0xdce13f837306ee 0x61c2de836f109d) (w 0x289c2b485e900ee 0x9fc1b98deb0d02 0x54234837711ca 0x9fe21d80f9065e))) (q (q (w 0x32cc17a8b5b121d 0x20141f980830772 0x21dc47d819704c6 0x14ec2cb837506d6) (w 0x187c4728a3b0d2a 0x125426784db0c46 0x110c67b84bf1436 0x345c46b827f01e2)) (q (w 0x20e197843b01f2 0x2c0a078c25505c1 0x1e414b427f8106 0x56c2fe407990ee) (w 0x4f61f9813f027a 0x1b740a086c5015d 0xfcc09e812906c6 0x296c081413d84c6)))) (q (q (q (w 0x37437f810b0f12 0x61c68e81e5120e 0x2404457842103c2 0x22c409fc0bd04c6) (w 0x4f4402807d00ee 0x20c412806900f2 0x36dc487407984fe 0x314682862c827b)) (q (w 0x20c412832f0cb2 0x345c22f84131076 0x5fa062c07911ae 0x117c01a80c513ca) (w 0x1e446b8d170826 0x316176890c80f3 0x23940418825099a 0xc1c487414180f2))) (q (q (w 0x16f439887b516da 0xa5417a856f1a22 0x336c30f89fd0576 0x2014132827b0282) (w 0x1dc02b805911f6 0x3f4427817f0792 0x20c1978015006a 0x23940aa839308d2)) (q (w 0xbd4507414180f2 0x15e02b80590576 0x5fa0adc2f10539 0x9940ad803700ae) (w 0x23ec43b8197100a 0x28ec2cb85a506d6 0x243448786230c3e 0xcd4650801d19ee))))) (q (q (q (q (w 0x20c412832f0282 0x23940aa839308d2 0x35bc268405780f2 0x19640418825082e) (w 0x2394234832f00ae 0x35c081405780f2 0x30bc1a5804280f3 0x5541c9837b099a)) (q (w 0x10e2348057065e 0x336c02086231eb9 0xe4c021865906f6 0xcbc00a846902aa) (w 0x9ec7ae404180ae 0x20e00a80190022 0x37ac20b83670d01 0x20c2dd835d0886))) (q (q (w 0xa62041c32f002a 0x3120a0c6230862 0x56e29f856318d6 0x56a0cbca5b00fd) (w 0x36f407c88250082 0x77c16e86f084ff 0x1b8438082e90246 0x347430480710f76)) (q (w 0x73c63581870b7a 0x22bc13182ed121a 0x3e441280d51202 0x7e41da8a3c839f) (w 0x1c0a14bc32f036e 0xfa414b8877039e 0x5046de827f06fa 0x235c0208057065e)))) (q (q (q (w 0x20920a0c0831076 0x110c1bf80f902b6 0x15c19780830282 0xd6c06240838082) (w 0x2094458880507b6 0x3ec079843506c6 0xcbc2a880d501f2 0x125402088e500ae)) (q (w 0xeec51e40418106 0x21dc2d281b703f2 0x15c19780830082 0x10d403288b08083) (w 0xa740f0800901f6 0x261dd85d9044e 0x3ec21a8a851161 0x1963f1829d03c2))) (q (q (w 0x6dc5ae86210012 0x15c19785a5034a 0xa7407c8bb08013 0x15c1978065121a) (w 0xfe4067880480cb 0x20e1a5837d07d2 0xfe44028073027d 0x10c472800910ee)) (q (w 0x1b4038875c819f 0x2d4128813f1582 0xf84055887f100a 0x2f4067837d067a) (w 0x209404b80830d02 0x345c3f184db11ae 0x6ac14a855f0bb2 0x540328187035e)))))) (q (q (q (q (q (w 0x15c48088af065e 0x10c47284950082 0xeec2de800910ee 0x18841488a2680cb) (w 0xf7c53486928107 0x55c402409787ba 0xdf41f483f90a5a 0x12543f1865b012e)) (q (w 0x320c09e40ab91ca 0x20141fc84810d2a 0x1e0438089531746 0x12541f4852d0f1a) (w 0x2d648688e511f6 0x7aa05ec4c71761 0xdf405e84e50696 0x235c055890d016a))) (q (q (w 0x6bc0d582951a2e 0x15c430c8547030e 0x5404180650ad2 0x10c0208057065e) (w 0x3642032c00910ee 0x22c2041c4f30bba 0x2ae20b842d07b6 0x1c045d188050c76)) (q (w 0x33e24a85270f1a 0x29c341809707cd 0x13ac4f583010bea 0xf9a04bc8e5019e) (w 0xf9a053c4eb014e 0x2e8c40280a30a3a 0x29c293878d0e02 0x12fc32583670bea)))) (q (q (q (w 0x2394041890f012e 0x12fc05a4083892a 0x235c2cb832f06e2 0x20c27240979a2e) (w 0x243404b80bd121a 0x21dc02b832f002a 0x6bc0c388fb0012 0x235c021855b0356)) (q (w 0x165c02082951a2e 0x2ac0b9408380ca 0x3ca43218209096a 0x2394279890f13d6) (w 0x2aca04bc4db0fc6 0xb7417487011d82 0x25c29381010f1a 0x20c26d882504c6))) (q (q (w 0x156c14a8d1711ae 0x540c381af0356 0x10402b8901065e 0x21dc02188e5092a) (w 0x1942cb88fb0012 0x20e5d8890c80cb 0x20e04180f90b05 0x201204bc0650b05)) (q (w 0x10d41b188b107b6 0x25c06a80fb01e6 0x15c19780830fc6 0x1940048877092a) (w 0x189a004c04311ca 0x31ac2de860316da 0xc34174890d05ba 0x1b7c3da873305da))))) (q (q (q (q (w 0x98c29089010dba 0x66c16e8e608087 0x19613186ff05d2 0x1bb40328789032d) (w 0x8f40848a750d4a 0x21dc0218aaf0246 0x25ac02288fb057a 0x3cc14a88251162)) (q (w 0x152c06a80f901f6 0x235c0208901115e 0x1fa032c0091076 0x2abc08488f914ea) (w 0x1e4091408394b6 0x2abc5508a5b0106 0x22c41f4865680f3 0x16f40d7856311aa))) (q (q (w 0x243417a8c6b053a 0x1cd43da82ed061a 0x1484197878d0f0e 0x1946de84170c46) (w 0x1e2041c2630012 0x22bc21080830086 0x2441d88d71202 0x2702021c87711f6)) (q (w 0x77c03cc1b91e52 0xbd414e8187035e 0x2be443b8263061a 0x20e36f87330dba) (w 0x1e204bc4eb0475 0x1c0418681df05ea 0x25c22587710e6a 0x20c1318a83100a)))) (q (q (q (w 0x235c0218407104a 0x61c43b80151076 0x188c14e81af0356 0x1e600480651b7a) (w 0x3bf415d8ad90315 0x6ac4588079020e 0x105c30d829d035e 0x36f40218623104a)) (q (w 0x10e00a800900ca 0xdf403383d9002d 0x165c34083511ac6 0x19e20b832f002a) (w 0x19c02181a516b9 0xcbc0328dbd1bd6 0x312021c00900ae 0x20942b780170b9a))) (q (q (w 0x3e414a85bb0696 0x336c508837b0c3e 0x239423481550726 0x5402080090086) (w 0x1c22004c057065e 0x582020c6990b9a 0x10400b834b05ca 0x2466d861f082e)) (q (w 0x11a41c185a506f6 0x15c47281550726 0x13444124041865e 0x239402084cf099a) (w 0x2a845a740418012 0x1c240044043847a 0x27e4503844880cb 0x13c42ef833f1266))))))))) (q (q (q (q (q (q (q (q (w 0xc0c618865c80cf 0x148400a869301d2 0x72c03284db0082 0x18845298b7a80f3) (w 0x1e43218d6b0402 0x136c00a81070396 0x2d5a03cc5a500ca 0x1b8419e878d0cca)) (q (w 0x15c03c80270e2a 0x22c4020800901c6 0x9403284db0882 0x1c40c68d1c80f3) (w 0x38c03c88770107 0xb9400440798012 0x2403c8b02812f 0x35ac3118dbc80f3))) (q (q (w 0x36740e884ff0147 0x3ca457f83070402 0x11044588643002a 0x2094053c06509b6) (w 0x13ac279890f012e 0x194020804b00f2 0xb0a03cc009004a 0x1f8c26d83470bee)) (q (w 0x235c68b883b08be 0x15c197802500f2 0x47a03cc0650012 0x99408386071756) (w 0x201422c85dd00e6 0xfe41eb88fb10ee 0xdec2cb85a507d2 0x18041a3890f06fe)))) (q (q (q (w 0x20ec22f80d50fc6 0x19402b832f1a2e 0x243c3218afe812f 0xcf41ef80b109e6) (w 0x176c07886028157 0x296c38787a716ee 0x1b843da878d05de 0xd8c09188050dba)) (q (w 0x22bc2a58b5710ee 0x37c32780571202 0x136c412831d0156 0x23ec6d184950fc6) (w 0x19404b88d70096 0x266a055c0090082 0x1bba05ac4f30bba 0x209406f80ab07d2))) (q (q (w 0x24020849509b6 0x69c16240ab80ca 0x92c6de8deb1006 0x8041838aff01ee) (w 0x2419780151e52 0x19432181070156 0xb944878825017b 0x24cc4a980b50012)) (q (w 0x23ec02081230dae 0x2404b88d70096 0x12ea05ac10700ca 0x1dbc6f687ed1bc2) (w 0x1b9c2258ca50f02 0x3166d184f30bba 0x542d281a7072d 0xb8c2e540cf865e))))) (q (q (q (q (w 0x10c13187a90c06 0x28dc01080cf10ee 0x2a24295880507d2 0x193c457854b1bda) (w 0x2404b88d70082 0x1ebc3c086d700ca 0x31405e890e819f 0x2ac06a8dbd080e)) (q (w 0x235c02588fb020e 0x2404020864f012e 0x37c4128421115e 0x2d60328009016a) (w 0x3b6a05ec3f90041 0x245412888050b9a 0x1104004830d17fe 0x1812078c06509b6))) (q (q (w 0x99c03585fd1086 0x5ac067880507e6 0x37ac3428e950bb6 0x48c09380d501b2) (w 0x1e4457832f1b46 0x235c02588fb0082 0x1e0436b80b5012e 0x136c22080090f5e)) (q (w 0x2ab432180f105ea 0x3b72067c72b00ca 0x42435282010462 0x5432180cf0216) (w 0x235c03c8901115e 0x19426d8009012e 0x81c2d68804819f 0x1a4c27980e91512)))) (q (q (q (w 0x148400a80cf121e 0x2d404b88d70082 0x2c0c03284db0f02 0x177437340cf8012) (w 0x92c05140e989e6 0x2bfc053820101ee 0x190c05580b5002a 0xb9441280e9121e)) (q (w 0x19402588fb019e 0x24020809711ae 0x29e0a18b028147 0xad416281e716b9) (w 0x36f46f586231ad6 0xad2055c307065e 0xf7c09c8b57058a 0x1f8c26284db07b2))) (q (q (w 0x3a540b480a70156 0x190c57f83071b3a 0x194004804b00ae 0x29e04b88d7016a) (w 0x7fc6f083a70e65 0x243c27980ab8bba 0x42447c86a5014e 0x33c4a980a30216)) (q (w 0x10403c8901115e 0x25c46b804b11f6 0x2452051c0650012 0x243218b710b9a) (w 0x243c053c0a300ca 0x1aa44a989010156 0x22bc03c8b950d4a 0x12c47d89331716)))))) (q (q (q (q (q (w 0x28c27580650012 0x1e6020809711ae 0x28dc25d84730041 0x2ae32784210276) (w 0x2ac00b80fd1b79 0x32741ee80190022 0x1a4c3a54019892a 0x2cc128867716da)) (q (w 0x2ac0b58b590142 0x10c58888250882 0x147c00c8b5710ee 0xfa41f580a7121e) (w 0x2a242958495100a 0x1e043d785271bda 0x28c27580790dae 0x25c46b804b11f6))) (q (q (w 0x24020852100ca 0xcbc457890100ae 0x6603e817e8013 0x41c020c2e50915) (w 0xce43c082f501d2 0x12aa021c5dd0a4e 0xc1c43b8d09020a 0x1961c9853880af)) (q (w 0x141203cc1a90539 0x113c22940978a26 0x31dc4f280970042 0x1184209882d173e) (w 0x1b8c436409790ee 0x25e43b80970486 0x1a72051c50910d9 0xb4c29c40a7899e)))) (q (q (q (w 0x133c665816d0d3a 0x138416c82e70416 0x193c43b846b105a 0x14dc0c883928157) (w 0xe4c29b40b3807a 0x2ac1c5802e816b 0x15c0ea40ab90ee 0x33e055886d10ee)) (q (w 0xb7433782590719 0x14ac1f5870f05d2 0xbd402040f18f02 0x254c3738671020e) (w 0x10c254849b01e2 0x21c443288730bba 0x21dc04b886b007a 0x21b404b86fb0083))) (q (q (w 0x10e067887b0156 0x2b8c2d680890de5 0x87c3f9807702d6 0x177437d8aad1982) (w 0x21c423680d3080a 0xab443d8097007a 0x754021880f09b6 0x21dc41680ab10da)) (q (w 0x3b40208ca28087 0x13ac1c3839510da 0x25e443d832f0086 0x2ae43b846d0b42) (w 0x13ac020805710f5 0x1a9202bc80f0086 0x1b5c3c781ff032a 0x1f647aa40cf8e56))))) (q (q (q (q (w 0x33c4a9843f0ce2 0x33e2a285dd0326 0x3b632186871399 0x11400780cf10f6) (w 0x35402b84db01a6 0x25c435886510e6 0x10c275803d10e2 0x21dc055886f08da)) (q (w 0x1fc426d8056819f 0x11c4181824081e3 0x1fcc660807702d6 0x87c26d840501a6) (w 0x10c275882d00ae 0x21ec2ee80970a42 0x11b406780f10d0e 0x15e43b803d10e2))) (q (q (w 0x159c43d8041101d 0x13ac02b82bf0b1a 0x10643b80ab0086 0x327420b8e270635) (w 0x5b47688061173e 0x25c01e882d166e 0x11b434685410086 0x124c1c984cd10ee)) (q (w 0x2c1434687f7057e 0x10643b804110da 0x21b4235805510f1 0x15643b804103aa) (w 0x14c423585a10995 0x75443680550a5e 0x15e02188770082 0x11ac24784e114c5)))) (q (q (q (w 0x32443f389290a5e 0x154345887b09d2 0x10c27581d510da 0xf4438804110f2) (w 0x15c437404190ee 0x16841ca40418082 0x21b4173846f0087 0x156327887703aa)) (q (w 0x21dc4fc832713e1 0x46417a8ae50c16 0x15e43585dd0ce2 0xc2c2148ea90c05) (w 0xb8c0cc828f0066 0x2acc3d486eb01ce 0x1d6c3d782e30e1a 0x46424580570e26))) (q (q (w 0x183c30682f505f2 0x21cc57286710fb2 0x13c43588770bba 0x34aa030c04110d2) (w 0x30c415a81d70c56 0x197c330861b0c3a 0x25e1188f3b0b7a 0x39c5688f570331)) (q (w 0x18443098ab30dd6 0x152c43989f10157 0x104434804f10d6 0xc9c43b40cf8916) (w 0x3c416d80ce81e3 0x17742b9848b012e 0x1fbc359886b10ee 0x1fa43ce87e7130a))))))) (q (q (q (q (q (q (w 0x21e403087eb0f6a 0x1540208869009e 0x13c20f40978a96 0x37fa067c04110d2) (w 0x2dfc2bc805180a2 0x2ac15f8cd881e3 0x1fbc359886b10ee 0x1e7407887e7130a)) (q (w 0x17742a580610fd2 0x104434804f10e6 0x8640d5854c8157 0xb1c16d82bf048e) (w 0x2aa078c877105a 0x25c17a80f11d12 0x1843f78735019e 0x12ba04bc54b00aa))) (q (q (w 0x177404b80ab84be 0x15403087eb0f6a 0x1a3435740558a96 0x21dc15681d480c3) (w 0x21da04bc05510f6 0x21ec04b886d08fa 0x106401c405580aa 0xbe475140978c92)) (q (w 0x3c6284886a819f 0x3de438803d10ed 0xbd42bf405580aa 0x18dc346865c820b) (w 0x1774717866d10f2 0x27e408287af12a6 0x41623285dd0f5e 0x311208fc2590c0d)))) (q (q (q (w 0x187c38e413987e2 0x1114193805509d6 0x13ac38e413d90ee 0x21dc222832700aa) (w 0x7bc01b8c42827f 0x36fa0a0c3330b42 0x5042b68a13006e 0x32d418d83330ad2)) (q (w 0x4f409f841b0832 0x20b443b83270b42 0x4f6222805509d6 0x21dc0ea847d10d9) (w 0x4fe020813d0c9a 0x2e743f982670409 0x13ac0a0c03d08de 0x21b4434804f0287))) (q (q (w 0x104326887703aa 0x4f4435813f10f6 0x4f432682d900aa 0x44c22d40558082) (w 0xb941ca413d8836 0x440785a1064e 0x148402a84e310d2 0x212209fc8770082)) (q (w 0x108c21283a301ca 0x1374193835482ab 0x21dc0ea80010c9a 0x1540208869027e) (w 0x109406a81c0827f 0x2b943f3898505ce 0x21c42048055092a 0x16841f18639007a))))) (q (q (q (q (w 0x4fc436887709ae 0x55e0208869009e 0x10244c2893509bd 0x39c1ca415b809e) (w 0x1f6417c8a4b156a 0x21940ad87e71282 0x102402a84950a96 0x21c42ee804f0c72)) (q (w 0x55c27c84f7007a 0x21dc26b85a107c6 0x4fc436804110d2 0x56e15f887682af) (w 0x21ac0ad8cd910ed 0x1354749415782ae 0x55c09f886d00aa 0x5da02ac1571a66))) (q (q (w 0x6cc2d48175028e 0x130c18c8a130562 0x154020882d09a6 0x118c6a7850708c6) (w 0x1a2c43b413f8a0e 0x4fc1c983450322 0xaa42b2413f8a0e 0x146c6848a35190e)) (q (w 0x75419386871aa6 0x4fc4368445007a 0x1e2412e413f90ee 0x1f64179415793f2) (w 0x1ebc3f587210992 0x27e43cf80e71726 0x2f0412e83d50a5a 0x26142a284910bba)))) (q (q (q (w 0x13244df415b9252 0x1f6427784f51732 0x254c02b87b5046e 0x1e043c3873513f2) (w 0x151443288730f1a 0x15e2ee805510de 0x13d4291811f137d 0x33c481852a823f)) (q (w 0x1fac26487d9023e 0x56c4fc879f0f5e 0x15c5e08dc704ba 0x21a443288731252) (w 0x15443785450082 0x1e6c12e40cf8bba 0x15142ee80cf0f06 0xf40ea88710c9e))) (q (q (w 0x21bc432887310ee 0x21ec222813b00aa 0x33e0208869027e 0xf4438810506d1) (w 0x2e74351887710ca 0xbac72e82df0146 0x118c02088691902 0x21bc2df80cf10da)) (q (w 0x28e09f887b00aa 0xf443881431215 0x28c3ea895310ee 0x21ec43c80cf10da) (w 0x87407b40a3827e 0x21cc43c80a3092a 0x21ec222805510de 0x5b420e40a3827e)))))) (q (q (q (q (q (w 0x21b405184d50d1a 0xe4c41140a3819e 0x28e0518876819f 0x15e3c1892900ad) (w 0x5d434581470165 0x12540a040b387ee 0xd041c78f1d156a 0x28cc27b84f9054a)) (q (w 0x13ac059887b0c72 0x21c4204886510e6 0x16fc26b8877007a 0x21ac027805510de) (w 0x2ce02088690146 0x97c07bc2df0df9 0x325c56387e704b2 0x16fc2da85dd1922))) (q (q (w 0x7cc43d4105809e 0x219443980b3020a 0x21c4027805510de 0x1044348877007a) (w 0x2ce051886b09ae 0x2cc43681d510ed 0x28e02080a30c9a 0x104434800105b1)) (q (w 0xe6c43d40b38146 0x21bc43984b1043a 0x203c020886900aa 0xf443880b30146) (w 0x3c605980f0820b 0x3c429b81711ca9 0x21e434680cd0726 0x21ac233882d020a)))) (q (q (q (w 0x261461a40f18166 0x149c248879b09ea 0x177402b82fb04ba 0x2194439820f10f6) (w 0x21c42a280b310d6 0x75402a886f007a 0x21b40208869094a 0x21dc051880f01e2)) (q (w 0x17043548bf08083 0xae2ab85530056 0x11fa02ac75f176d 0x36e202bcac50d4a) (w 0x4a051c11b03a2 0x4e2ee89f912a6 0x2ce2bd82330af1 0x209a078c5e70081))) (q (q (w 0x236a082c43703b6 0xad2000c8cb0002 0x14340d586bf1dfa 0xafc420827b0a7e) (w 0x4fe7a68040823f 0x1b843808b7d00ad 0xdb419240578e6a 0x36404c87370dbe)) (q (w 0x1afc1398025156e 0xbd415c82b3020e 0x280c39c8c4516c2 0x6f40df85c10d6a) (w 0x64c735849f0372 0x226446985dd05b6 0x3044228402584c6 0x12541ab85bd0786))))) (q (q (q (q (w 0x1b4156865b1032 0xd940738c1305ca 0x18c4343846d1176 0x37dc01288db0c86) (w 0x234446988cf042a 0x960208263007a 0x50601285a113dd 0x35540e186cb0f75)) (q (w 0x1c3c17e414384c6 0x125c0a183eb0a46 0x32120a3c5dd0942 0x1d54215415b893a) (w 0x2fc396872f130a 0xfc41f5816182b6 0x39c0a381759966 0x177458c8337023e))) (q (q (w 0x234c012814111b6 0x98c01e88d11132 0x39c0b040258082 0x127c11689f4823f) (w 0x67c4678df70c52 0x47c45d83370982 0x234c65983f107d6 0x177402082631132)) (q (w 0x15208fc03d11a2 0x26fc3a084790686 0x39ac0c981bf0d92 0xfc41f584c1119e) (w 0x2d840e182f705f2 0x1040a385dd04c6 0x234c44c803d11a2 0x217c26088ce8283)))) (q (q (q (w 0x50c3d883a91252 0x51c0a085231aaa 0x10444c88d3023e 0x47e01e88d10bba) (w 0x236c45d822d0559 0x9415f811f0283 0xab43a8835682c3 0xc3417282f51032)) (q (w 0x10413187bb0e6a 0x223464241778d0e 0x13ac1508549092a 0x28d435685cf0cba) (w 0x16f430185db0b3a 0x5840738177133e 0x47c46d86430d0e 0xf44208025057e))) (q (q (w 0x2332012c04104c6 0x233a08fc0250db6 0x23442ee853d0d5e 0x236c09585bd007a) (w 0x10413180e7023e 0x47e01288cd0d1a 0x58601285611199 0x233c29e85dd0281)) (q (w 0x98c01e88d102c2 0x22ec3fb80d50082 0x47e01288cd023e 0x1a3408f85bd0255) (w 0x17ca08fc025119a 0x94466868d08de 0x3c443124025823e 0x1a1c6e48024823f)))))))) (q (q (q (q (q (q (w 0x506087817e8257 0x3bf40b0c58b0916 0x21042a6850d033a 0x1ebc5cc4177804a) (w 0x37fc6fc8013188a 0x62e16d85dd1dba 0x177439581570e65 0x3a240c541578a8a)) (q (w 0x170405f821e8317 0x37fc0018b3300ea 0x62c17c830b021a 0x11c2a285dd05b6) (w 0x55c0ff86d50d7a 0x64c248836d0252 0x55e07385dd0a8a 0x28427581311639))) (q (q (w 0x12541ab815b07f2 0x169c06381c50b46 0x31e0b580810582 0x4c60d0826b03f9) (w 0x2040988efd018d 0x14aa063c5a70582 0x355a098c15b13a6 0x371c4f187870756)) (q (w 0x4c427a80bf10b6 0x2ffc17c8e4f0f52 0x31c3fd83f304ce 0x193c17282e31032) (w 0x233c07385dd1082 0x23345c6833702ae 0x4ac46d81771e9a 0xf4468802503b2)))) (q (q (q (w 0x302063c8d31132 0x7dc37486d3092a 0x4a440c8107008e 0x26143aa82e506da) (w 0x31c396872f13ae 0xcdc0738157119e 0x234c7a688cd171a 0x76401e88d11132)) (q (w 0x5dc09588db004a 0x31e28c8360804b 0x104c69c844f1425 0x94c727412b869e) (w 0x55e01e88d08263 0x5de28885170041 0x6b203dc4db00f5 0x1a2c243418b8b0e))) (q (q (w 0x65e08c86be8323 0x13a063c509018d 0x1494027419b953a 0x69662e804e833f) (w 0x7d20d3c5fb0b71 0x16bc05241a988c2 0x6ae176804e814b 0x1722064c0cb0191)) (q (w 0xc3c1f640cb802a 0x7e00f826c835b 0x3c3a0b1c03d02c5 0x14540c041b389e6) (w 0x4b624c812c8303 0x5f20b2c16b02c9 0x3940fb417d82d6 0x6de135804081cb))))) (q (q (q (q (w 0x1020cec19d0081 0x167c02041c18b4e 0x7561608040839f 0x1020edc2690081) (w 0x68c02040818102 0x78615e80408347 0x1020e2c1c50081 0x68402041cd839a)) (q (w 0x72e0e580408343 0x75a020c1fb0081 0x7640da41d783b2 0x6c60ec81b0836b) (w 0x16a20f3c1d904dd 0x76416241eb83b2 0x31602780c483b3 0x15a42b6822b0361))) (q (q (w 0x494014828e8363 0x72c0bf402981c6 0x187407a8078824b 0xc242f8816280f3) (w 0x240401e88f683df 0x14ac27a885a83e7 0x184444d41f78a5a 0x63c60884250c2a)) (q (w 0x1fb43d082d683f3 0x27444f2859283f7 0x7f620984db08be 0xa3a04dc09b03ad) (w 0x33ba102c0d904ee 0x345c45e420b8bfe 0x34210ec0d501ce 0x75431940ed81da)))) (q (q (q (w 0x6e461f42278382 0x254c5b4867509d6 0x1212116c5dd13f2 0x8ce4a98caf1832) (w 0xcf42758989176d 0x31fa11dccc3105e 0x464245822d05ea 0x27b4336422d857e)) (q (w 0x31c5438a24847b 0x90619583330222 0x39ea119c2330e55 0x6c2121c6f712a6) (w 0x8a462141b18c3e 0x8a62d0856d0ae2 0x260c4c082830249 0x5fc4f5858a824b))) (q (q (w 0x1222123c1a3033a 0x94622281210382 0x942113c46d044d 0x6c43b9425183aa) (w 0x284a12ec5a1065e 0x312c0bf88570192 0x211420989e51a72 0x97e01e854908da)) (q (w 0x26a134c4f31715 0x6dc117409b813e 0x15aa135c1a10112 0x14fa0d0c5cf0342) (w 0x146c74b426d833a 0x72c08d81c684df 0x784136411b83c2 0xc1c08c8588838f)))))) (q (q (q (q (w 0x141c7426d8a36 0x316c05b8020800b 0x9ce23b8e4c816f 0x8213fc6230539) (w 0x2f1405c808b013a 0xa3e1338f46813b 0x662148c69504d9 0x109c25080331d6e)) (q (w 0x173c1354199884a 0xa5e1998ed484d7 0x622150c3211b51 0x1884285865f0cf2) (w 0x626321858f0b22 0x5ac04481b70175 0x6de0e68d6c8177 0x29a2148c64f0521))) (q (q (w 0xac610383051bb2 0xad43428bf91431 0xe0a158c2b10572 0x187415842bd83d6) (w 0xb0e04f81d68583 0x59c618809b0151 0xc1c08c826f18b6 0xaec12581d68153)) (q (w 0x188c031c0630d0a 0x165c529426f8c36 0x36c53b42c58a8e 0x2d5430d8062858f) (w 0x5ac05442d396ce 0xa5a16cc51b05af 0x2f4a14bc1af00fa 0xb0c0af42e1894e)))) (q (q (w 0x5fc141812f1ad6 0x8410683591916 0x322a097c181097a 0x21c09a802106b2) (w 0x454087817f00fa 0x592043c181025e 0x2b32097c5150266 0xfac1f88b931096)) (w 0x5dc095845282bf 0x117c00a84131a72 0x2cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1144053407936053374),(2,32039854985043497655418929),(4,16644874453),(7,51682885140499),(9,1860056472005099558),(10,163),(11,117112150016204),(12,80274080735366),(13,140202162405542),(14,140202833780884),(15,77077212075463598836686900),(16,14631420108),(17,876630),(18,139104932773974),(19,18790662149),(20,11364455386441161293829),(21,7220787912409712248560916889673734),(22,10331401704357599756293),(23,138555177050236),(28,1126023616599310493),(29,139649050722388),(30,2040039),(31,15504023604),(32,8560118009300832550952),(33,136904567357492),(36,15348168506968719663145),(37,139103723774005),(38,572013783229685813),(39,8322211925),(40,32039153918680209994088487),(41,1013431426018943109),(42,4686022490508392906822),(43,8782597827191486326492556698091538),(45,210564999929897),(46,8191210140627507470471),(48,139104932896993),(49,5172633488472244526774694624542761),(50,8302034753247485034656),(51,1860043277463117903),(60,1130498624762978356),(61,1139532215585316948),(63,8276203673190378826876190141726749),(64,9731907624),(65,29139809763333),(67,5172583966639137554458426465198121),(70,59243748473242993550229637),(71,1445725305884565583),(72,74961518311336082767323284),(74,140203236384913),(75,1148541614736203933),(76,71116273902986479103152337742429470724),(77,1035919733248090153),(78,539804727765020336780639010951),(81,118209446797447),(82,38085258954455229361668140),(83,8302007727800892760116),(84,9408875427566386937897),(85,24696963117),(88,3579091739247999762454),(89,7261375016956275485885103673278504),(90,9445746397716005208280),(91,77076954019223093321638038),(93,7674624743720103247912),(94,119860794851473),(95,792320012448562785433919438901),(96,1531274456545288211),(97,1013430876934627488),(98,21104009714350814036896410072613355542),(99,122609976574048),(100,8338914728396796895379),(101,76473118411319672397537488),(102,139104932864219),(103,1013430877068910752),(104,138555176222816),(105,990910679572783238),(112,4612235516961259929629),(114,12545173125540526235653),(116,15237582618668124790806),(117,314470321581096005162735452213),(118,9408960991007612043360),(119,86321663205428),(120,15368355880),(121,117107988783156),(122,86321663090740),(123,8458074321772828756794144736002092),(124,117108525670452),(125,117107988668468),(126,702643465285042229),(128,119995037618713352267440157),(129,3925075450783618377343316166826187305271738372),(130,1135023664799686749),(136,14429642884),(139,886442145340542844564186873926),(141,118206560108584),(143,75566202636138020875944085),(144,1139533865390080096),(146,1148519070116642856),(149,76472749417889753648914594),(150,563009333559517271),(151,77077101404006355901227060),(152,15090877874001274118185),(154,932333093527847048),(155,314468810239367562986642751529),(156,122408425186410819356336194),(158,122060220711059),(159,16711950376),(160,10134536324),(161,2576138398512518175969507564494889),(163,2576128494085509586768079448612905),(166,66498521056185268395212934),(168,224858517356590),(170,6896281738756436541406337187848270),(171,136903559790678),(172,1026889441027473449),(173,38387453493361539474432020),(174,67405289009711401925705864),(175,56826647007792228429851712042479697924),(176,136901949423668),(177,9408911461311812714686),(178,140204712845525),(184,9335065932723656384674),(186,21103725760614549340304596134017761300),(187,140202699579596),(188,8191322737215798485137),(189,2515281262251981731508037960089628),(190,631415917375819351915316256820),(191,9798992004),(193,1139528367697264668),(194,9445746394416664912029),(196,347130055800814953540944202204671032705181),(197,671110017394835484),(200,140204444491995),(201,495452590638014509),(202,13135342843908778795013),(203,10134519894),(204,462835196318795175996783840404310174507028),(205,572010484829167686),(206,95118829191208),(207,572010484829167636),(208,9335097462319832473640),(209,90718635196456),(210,1585320401457307733),(211,9335174022962869411892),(212,9335174015816043831430),(213,5839167517),(214,32039855012066195602448388),(215,125905155432500),(216,70126147096801533481099305),(217,129661980104098593867735061),(218,1026915284114505769),(219,1148544910921973800),(221,5839167541),(224,16712015912),(225,495449291633590320),(226,11745419304),(227,11610259496),(228,1139547610023649437),(229,11208286248),(230,15503515688),(231,15638257704),(233,1657393389731881001),(234,16711622696),(235,1035923583015108649),(236,136351857418281),(237,97318524297256),(238,1540284404982276118),(240,12415565864),(243,11879448617),(244,1121517267924459716),(245,1117020816129425449),(246,140204713115744),(247,1148544913606688943),(248,2576175536713918192893777442152514),(249,876646),(250,76473745542069733964357766),(251,1010265462214946821299805749314),(252,32644723786275775565864980),(253,1927610466415919174),(254,1139547059596730525),(255,1819630179841818677),(256,76473782494107422701142173),(257,130870869115798413728137260),(258,169328347742227),(260,1148557008368713780),(261,972894631326097541),(262,112710479126663),(263,140204713124055),(264,1139534965237276850),(265,38387896242240905932324934),(266,1026874047126208553),(267,11843381705805891362864),(268,102266259734690),(270,8449617710279448502293),(271,60479649857553),(275,16711852072),(276,41376866590315410146608858091823620137),(278,75263602232794254437417008),(281,97024266985870225576878142),(283,1612464595372122159),(285,5050854846393859012713110408306750),(286,572024230267830320),(288,8449581681489208426592),(289,89772077221857980117270622),(291,77078208222164326000525352),(295,1657381293090267177),(296,9335174020755993845800),(297,175930383654953),(299,4685968442362444505105),(301,1333121018059104264),(302,75264081870705449968771113),(303,5132066192780473586924568993366112),(304,47832312872979),(308,12618144960201368461319),(309,9335083920729994043432),(310,17181958359),(311,631418941461476519038673928233),(312,9445849982156366151837),(313,1860040528415645746),(316,927853683961716870),(317,1466420),(318,116558702551124),(319,116009483796532),(322,9372085525508797997108),(325,4685959440113609343012),(326,15975119085003753037832),(327,202317522280465),(328,1148554259455467645),(329,101716839276596),(330,101715899752500),(331,8449315932274064138292),(332,101167016345652),(333,828760198978109492),(334,97867541938228),(335,101166076821556),(336,1603336999258464333),(337,7140101464690230811781161137020948),(338,4612235513112969232461),(339,71632913550755697346813972),(342,140204713124060),(344,5172633488472244598832289065222294),(350,614087781132864647020942524457),(351,16711622708),(352,5172583968452563177381713262428310),(354,139103724937421),(355,462804790350093481308189430282135734894596),(357,7139722649295479787338479968788509),(358,1540300897656692758),(359,124807321944214),(360,32038858743756181790359570),(361,42373807876993154364377911765996060713),(362,1031422182813761588),(363,77077507502623841594777641),(364,9408875423714203803689),(368,193522435891277),(382,1819524075560353845),(383,16912711787),(384,9408623198495906701364),(394,1824004582758588422),(395,8707894651364148551732),(396,123709890871453),(411,136903760986196),(413,71632581495848822443917348),(420,138555176984700),(425,9408884439714182652111),(427,139103053660317),(428,1035945575865442438),(429,139103053717710),(431,216195324652470289),(433,436899744141443089),(434,454910294830161925),(438,153937332576278),(450,495455339148984400),(451,1139547610493493464),(455,15053020595190753755202),(457,15101280465),(460,138001058529332),(462,4686036001307274756137),(463,633901772974213054940499288148),(472,1139537164662710374),(473,2150175606465101724096830399414301),(478,4686036001307006525525),(479,77078356079871730688172084),(482,138552828133500),(483,13209409044479287631951),(485,117108525670534),(486,65894427130823213491339409),(489,123709353992340),(498,104465953898548),(503,15385134050510213914643),(507,140204444491924),(509,37480722248663321169739820),(512,104465953792135),(514,1139529467276009605),(533,841883855432555732500256227348),(537,86321663098932),(550,479138177808791629520348145696749822427164),(558,194069977014277),(573,1148538315932745878),(577,9298280535365206507668),(581,136901949571124),(582,8302034749398522790045),(583,1603350193733673028),(585,140754468692181),(591,4058770141607484588068),(598,101167016222772),(603,12839492374438441811996),(605,2515281262251981731506388558430236),(606,9408771827179080302737),(627,30528513261094473681895444),(637,1148557008637272279),(638,311992929939422362203222278210),(639,8191210138977971642510),(640,720662261908209716),(646,16711196724),(660,16711196797),(670,33249444991014926211686420),(671,12349374516),(676,15436906723),(678,16711450676),(679,202317388062737),(680,12349243444),(682,15503335559),(684,140754200363060),(686,124806919127092),(702,9335025395928627650612),(703,108207052182773767940718695),(704,118208037281844),(706,959367887646335028),(709,136901949448244),(714,140202162454580),(716,125906430828596),(725,1121513416210751540),(726,8191129076933927813265),(728,1010265461440143036158560649282),(729,1657393389731881008),(730,1616862093603823717),(731,32946955232168386186657838),(732,1153060607123234868),(739,76473819184907197804101684),(744,1008859098793811989),(746,138554371768492),(747,101165607051316),(758,140204713123892),(761,140754200231988),(763,702644564997996597),(764,131407076245678),(766,193520556802065),(779,1927607717301207090),(792,1148557009912266936),(800,14352134411077055889466),(809,238047019040785),(810,846817485650474674932542914582),(811,8560226106688616677511),(823,222108462727197),(825,117110337593396),(829,139104865665236),(830,1148554809278398516),(831,972891332120027271),(843,116558702215221),(847,122414069709929194960519174),(848,51682885214227),(850,1823994134176776196),(851,32038969428721473016610820),(852,1842008532686258180),(853,14227914836),(856,108210888704659154067439694),(857,3547445),(858,1751958533056086060),(859,3579091736498750930966),(860,136349105856521),(861,19948751844240868136501252),(862,3318025),(865,3318029),(867,3547409),(868,1769972931565568044),(870,18791702536),(871,9408979014756534509753),(873,3173137230899041058820),(874,3318039),(879,3514649),(880,3547417),(881,15101255893),(882,1139537163924963430),(887,436899746758705172),(889,7674566190327542120583),(890,15237839337041427152983),(894,69288544843963013175657633678134460460),(896,3547433),(899,137454121820307),(900,16913465397),(902,1842030525603495980),(903,14942340130748496445506),(904,1878068121400131634),(909,936836693155217543),(914,4649056922773817245740),(922,3547457),(923,31133566403653505653219348),(930,3318097),(934,14295474323),(935,22542404452369),(936,1153061709319626942),(937,3318109),(938,3449113),(944,309517654545131344502293037076),(951,3514711),(957,105006112079889),(964,3514721),(970,1013430327178879126),(974,3449191),(986,3481969),(990,9445746396616225063069),(993,1540300898059345987),(997,4422080338314117699579800034803847),(998,9335065928322052685958),(999,16912711733),(1000,136354073264332),(1010,1139531116745236676),(1016,9445872497405791477908),(1023,9187478468785342161058),(1053,125908847091925),(1064,1720497661725851751),(1065,8449613206687674122437),(1068,8560262142081161560199),(1071,13134545706772720951337),(1082,841827035181132546334219354116),(1087,486442088821719057),(1103,17114521813),(1110,1117016417613029573),(1148,1842020080779714564),(1155,216195324518252552),(1157,1720444885033345118),(1162,9335178537559157022773),(1163,2892073),(1168,69826169782320),(1169,436900843653087249),(1172,3416421),(1175,463922444504473607),(1177,3383639),(1178,3416445),(1180,4612235513113774637133),(1181,2555846082668395386435645477584962),(1186,1121518367436087494),(1187,1265563178176782358),(1189,4686022493256701829161),(1190,1130524467246309524),(1191,1148557009912430812),(1193,3383679),(1197,123709488226454),(1202,1612349146651205702),(1206,436900843653070865),(1208,162730472685585),(1217,140200082030742),(1218,3416405),(1219,8191340761509778399374),(1222,127008962699430),(1224,53332622688273),(1231,140204713124076),(1232,122060287959175),(1238,139104999932013),(1239,111234163051921926785728560),(1240,945882303675396962261567692846),(1245,1148555356684542047),(1246,226505905651792),(1247,262470492037476332793191841836),(1251,968383332164452484),(1255,1153045214363517085),(1258,3023169),(1259,3416373),(1264,30528992889958886600376340),(1266,118761685926023),(1269,140200551743650),(1271,1148557009912398008),(1272,886430358055547184898269569122),(1273,17114325164),(1274,140754468700269),(1276,3383655),(1277,1720444883154198590),(1281,1819512527466643500),(1282,140204712927445),(1287,572025879065509936),(1289,981902929958592674),(1297,2629929),(1302,21104030009140724628202379155176013868),(1303,3449175),(1304,3137879),(1307,1139536613564719249),(1308,136354543165644),(1311,3449129),(1312,3023145),(1313,1661854653530554404),(1314,33551491928950896100589612),(1317,37782953658532082238308398),(1319,9335183028513058496708),(1320,139102919516317),(1323,62871706505693199774892168),(1324,2629913),(1325,193520556679197),(1326,4686022487209388245054),(1330,37480611379034499618013212),(1332,9408965508355497230498),(1334,226505905651804),(1337,117658214178902),(1338,119996218165282677155143698),(1341,1661854653530554376),(1344,140754200363221),(1348,193520556818449),(1350,262474421489161483201370275844),(1352,1787965337157812228),(1354,34088081866772),(1355,1531274456545517588),(1356,1157565308677652533),(1359,108207052182773762571952211),(1360,153937466695687),(1366,1139532766214004893),(1369,1783483730447679532),(1370,37783433354950489835978772),(1371,2150190453584585897409895756611588),(1374,14610298737421724516418),(1375,1771072098453525004296),(1376,486442092244631600),(1377,1819524075560099884),(1379,1612345298226176079),(1381,1333121018595975206),(1395,1265558230038773780),(1396,1144034166146474110),(1397,8191210140627708854419),(1403,4685968442363652587568),(1405,7637672708777528328325),(1406,4686036005155095838768),(1407,140204511707358),(1408,2941269),(1409,16644276277),(1410,1139547610023633080),(1418,1720444883556851799),(1423,7748194942240954539450896461873196),(1429,4058770141607283441712),(1430,153934379515921),(1433,4058770141607283261478),(1435,1153045214430691535),(1436,8707854109071897763973),(1442,127005942497455),(1443,1139538264443216077),(1445,1035944471051493460),(1446,1035945576267300947),(1447,1842008535035191302),(1452,9150521906049991196817),(1456,572017632124321840),(1458,1612349146651205670),(1462,1657394489109307440),(1463,101167016493119),(1464,140204377366732),(1465,139104060407931),(1467,1071978770998018193),(1472,9335065929974743187604),(1473,1720444885033402430),(1474,138553901416550),(1475,1044953874766004359),(1476,127006345150599),(1479,123324010841229073163264048),(1481,15053020599039849799746),(1482,188022797295635),(1484,1657385142790660173),(1485,1130522268155822230),(1487,1139529467276443853),(1489,162730472669201),(1491,8302034751047588905117),(1495,136354408882380),(1496,16644276349),(1497,118209849376915),(1498,196821105041475),(1500,4686035998008270356542),(1501,572010485097603134),(1511,7674638256169058181253),(1512,1139536064413335652),(1515,968383331761438748),(1516,195729983045699),(1517,1585335794821406800),(1518,9150557956290641444996),(1521,3099395315889445421062),(1525,153937332477957),(1527,1612345298024800335),(1529,1135029716073300092),(1535,21475344401),(1539,126454307012661),(1540,1333121018260430853),(1543,1265537886321950728),(1545,216195324518236168),(1547,118210252128422),(1551,1459212463857246217),(1552,1139515171880190109),(1557,127243943974902352740499493),(1560,138001461330070),(1565,139104060407995),(1570,122408425186410819356295234),(1572,1004420928631717972),(1573,1121517267924459668),(1574,140202162454706),(1578,314474552821487180410968883246),(1579,1657393389127729200),(1580,9408965499558397796542),(1584,1148557008301646014),(1585,841829452995864751357164568580),(1586,743153318653927441),(1589,1139547061006106844),(1591,1661881595122647120),(1595,118761685926095),(1597,1044953874766020741),(1600,1711437685778587740),(1607,564565947730748943468252504199),(1610,1153045214162182304),(1612,1860056472005361702),(1614,1035950524204638342),(1618,3579091739247999860758),(1622,59380138213393),(1624,202866405638224),(1625,495449291499372592),(1627,2150175607069896720337864199553028),(1629,1139548160047939757),(1641,1126026365982359730),(1643,136904768676024),(1644,136904567349432),(1646,1153060608667295957),(1648,1603340847884836900),(1651,990910679573217413),(1655,990910679572783237),(1656,8302034753247350751377),(1659,1031443076219551892),(1660,1603336997177827369),(1664,1139548160517644445),(1666,972895731106570390),(1667,423386199433068564),(1674,140754200338648),(1678,22542404452360),(1681,136903627808903),(1682,130307430326444),(1683,22542404452357),(1686,4058770140507771895876),(1692,139102651064525),(1693,15101255815),(1705,140754200223928),(1706,202317522141225),(1708,4685968444013859700798),(1717,140199679279254),(1729,10330555025432120459270),(1731,4686036004055785652309),(1733,2535563671855448907461402672087084),(1737,4686036005155297280085),(1742,16040902799),(1744,1720444885033271343),(1745,463924093772226582),(1747,140204444491960),(1753,139104932864184),(1762,15906668685),(1763,193520556744781),(1773,4686022490508124471376),(1778,2576128491667288936085707345477676),(1780,17114833121),(1782,193520556818509),(1783,12876304794493026664514),(1785,2150098842092411620113823582699524),(1791,32038674249289998237229062),(1792,140754468700379),(1794,1139547610023649464),(1800,122060287959187),(1801,11363649242107862130708),(1803,116558701961237),(1815,1720444885033345086),(1817,4686036001307274756144),(1822,202316515500080),(1827,7342691439533838475398),(1832,262472608211103519599787155502),(1833,2150190453584401461496005454520324),(1837,97318457409577),(1838,1711436585126027349),(1845,33249260523574189116170278),(1861,402911936794673563889425295793762731180036),(1866,77078245408419437501218966),(1884,9371990951566763212966),(1887,104465954029703),(1902,222108462784558),(1907,1603338098971279396),(1908,1153060609606852781),(1912,262470492037476332793191899182),(1915,783720904035377307),(1918,12819202210),(1921,1932095923027591238),(1933,123155436830816),(1936,119860459266183),(1940,16644235396),(1945,136349911523349),(1952,140754603188431),(1962,314468808837257363755238744070),(1966,7342632901535245418628),(1974,140204511576175),(1977,123155772080181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753263 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60600a82c10569 0x602141c3c30041 0xc1c5f981818232 0xe12160c1d51222) (w 0x75466b42c38bc6 0x7340c442ef8382 0x2dc10381cf069a 0x190c0b585ad1d2a)) (q (w 0x5418381190a36 0x2ffc4ea828e816f 0x176c05b88050313 0x243c321851b15fe) (w 0x30ac21342f185de 0x9dc10286410332 0x21436986c1081a 0xb8c056802d00d6))) (q (q (w 0x2614094836d05b6 0xf4437086b30d8e 0x1eec3d887b309fa 0x99c1f9828f0386) (w 0x2dc34288050bb6 0x8c09d864f0a36 0x243c32188af088a 0xbc417a80e705de)) (q (w 0xb624a84a1092e 0x35645b083eb0009 0x1822056c2db01d6 0x1439887b513ea) (w 0x2b427a8523017e 0xb6c17788af0d26 0x128424b8521092a 0xb433184450046)))) (q (q (q (w 0x1c3c2de82c2816f 0x1e3439a81ff0cc2 0x3bc2075c8af0a56 0x22bc222802307d6) (w 0x2fc00282168333 0x1a4c0cc80eb09ea 0xbdc17c82ef115e 0x125c2908495016e)) (q (w 0x198c22280230942 0x27d4302402d805a 0x1439885e50f6a 0x13d429180bf1ca2) (w 0x125c24a80ad05b6 0x17bc0b140058942 0xb40fe88c6816f 0x2fe15688ca805b))) (q (q (w 0x7d2016c2ef0059 0x2f720b1c4611a46 0x34e46738baf0256 0x231c00a841308be) (w 0xb424a8825094a 0x1524064402d85de 0x34e441d80c98042 0x104c2fb80fd1a0a)) (q (w 0x104c2308c4b19ce 0x7d601687088257 0x2a0419481770d21 0x12543ff81e90382) (w 0x6020bbc0150a42 0x312401e81d5060e 0x5de0bb84a31196 0x198c34881d50c69))))) (q (q (q (q (w 0x70423381770303 0x5de01681f50a42 0x119c0c0803d0581 0xb429081770382) (w 0xa0415a402d83ea 0x5de00a8efd0432 0x6063f4879d13e1 0x24320fac51910a5)) (q (w 0x20940fec2e703fa 0xbe40cc421785ca 0x1a4c05680eb05ee 0x24042908495121e) (w 0x125c173890d115e 0x3ae10b88c70942 0x8420ccc4eb0a36 0xd4c010847b055e))) (q (q (w 0x151c2cb82c5131a 0x174c77b4211869a 0x2546e287d1029e 0x31ac52881ef02d6) (w 0x23c40c7874f100a 0x23ec07385210422 0x129441280eb002a 0xb9c4868217118e)) (q (w 0x3ae0cc802d092a 0x23c41e782a718d5 0x1114331821109fa 0x50a0ccc8af1202) (w 0x243c34980050cd2 0x128445789010a42 0x1b841b640058a46 0x120a1c7bb020e)))) (q (q (q (w 0x125c29080eb0332 0x85c46380e70942 0x23ec24a82e7121a 0x180a002c02d04c6) (w 0x16f42ed82b10286 0x32ec6358a6913d6 0x3ae00a86430a42 0x63c3a782d71009)) (q (w 0x50e28d857301ce 0x146c0a180eb11e1 0x129441281d9092a 0x98c173890d0ae6) (w 0x144638147121e 0x2404457802d042e 0xb6c3808e8a800b 0x3ae42f879705c6))) (q (q (w 0xb8c16d8a450385 0x2914153414387e6 0x98c17182db0cbe 0xf40b18c068333) (w 0x2e4c3c481f683b3 0x1b410286a90132 0x1241b28d1d13ae 0xa0a04cc263031e)) (q (w 0xbe44008e51146e 0x207c25080ad12da 0x125c04c88eb094a 0x284a056c8f7114a) (w 0x13ac22c8455168e 0x26447585a1015a 0x119c45288f70232 0x129440f8a51092e)))))) (q (q (q (q (q (w 0xab447f8015007a 0x12540ec86ab01ce 0xf417388fd005a 0x2adc7354099800a) (w 0x177413182db0326 0x294451b83cc815b 0xa343dd41ef802a 0x7bc3fc8073051e)) (q (w 0x38c06c80ad117e 0x119c05f85dd0232 0x312c13188951186 0x312c4648e1701aa) (w 0xb9c016849501aa 0xf2a0fbc099000a 0x104c2308c4b13ca 0x2fa13bc8c90423))) (q (q (w 0x125410840bf8422 0x311419e80548423 0x197c76e86371736 0x39ac2de83ad037a) (w 0xa0613184950a7a 0x1b0c0c683af0109 0xb8c0ff8ba3015e 0x1eec39a87010d8e)) (q (w 0x1fe403983f3051e 0xcdc14088bf03de 0x22545a582630232 0x9dc05f82111186) (w 0xf424a84450276 0x4aa057c7cf010b 0x2bc34b8495007a 0xb9c01681f7010a)))) (q (q (q (w 0x23d2042c099000a 0x2fcc16b40af855a 0x24440c7874f100e 0x53a05fc0e7007a) (w 0x22c0a983c11c8e 0x279457485bd1426 0x14f408c816b08ae 0x2914233861b0c8a)) (q (w 0xab445b88090332 0x98c3a782e305b6 0x125405f8015031e 0x2fe07384a1092e) (w 0x46422c826f08a9 0xf41a48bf3060e 0x1ed471e412b9222 0x2cb40a186dd09fa))) (q (q (w 0xab408c81ef1012 0x8c1318467015e 0xab445b40af888a 0x125405f812b015e) (w 0x2be07384a1092e 0x1acc4a989b11c25 0x2bdc6aa87bb0f5e 0x2fe1318c451726)) (q (w 0x2fc189830f13c1 0x280c38686c90e46 0xb6c0c98e6b037a 0x98c2ee818f0a8a) (w 0x11140118146817f 0x2c04631412b815e 0x1c005800d176a 0x8c05f812b0626))))) (q (q (q (q (w 0x39c2508497088a 0x119c0f74007815e 0xab40a388288017 0x1c08288131042) (w 0x12540428421094a 0x26400282e7005a 0x1cdc30a84e6800b 0xec446f4007831e)) (q (w 0x1b8c41d825e801b 0xb6230841319ce 0xb445e8061117d 0x232c51181fe80c3) (w 0xe7c3fc86cf1746 0x22f42328e050d1a 0x1840c7802d1186 0x1b8c46e402d807a))) (q (q (w 0x2b0c088823a80c3 0x23a447085dd0326 0xab40fa86e300c2 0x1ffc0f4846119ce) (w 0x5401e800d0826 0x11940e0838680c3 0x1d4c0168061117a 0x1424a864f096e)) (q (w 0xb9c068402d8276 0xb6002802d00c3 0x5e422a861b1975 0x1d3a042c0150232) (w 0x17343fe8571030e 0x46406382410016 0x1ff204cc0150b42 0x8a40c3874f010a)))) (q (q (q (w 0x38444d0817f0666 0x342ee84950132 0x174423388dd007a 0x1c4c13984b8810b) (w 0x394c35a8e130eea 0x39ac1d48323037a 0x151400382db0326 0x193c09d85dd010a)) (q (w 0x2274470803d001a 0x23a2003c2630ba2 0xbbc24a8007055a 0x1e0e48005005a) (w 0x182006c51b0151 0x322003c005000e 0x3f4682883b0652 0x11846258ce70bee))) (q (q (w 0xb601e841303d2 0xae40d081c502ed 0x142405a4085859e 0x2a6066868d08ca) (w 0xb9c7b9849501a2 0x192003c007000a 0x196284816d14a2 0x1c24a800511ca)) (q (w 0x1c00288e508c6 0x1a3c0b68270815f 0x2bc331800511ca 0x5b406740af800e) (w 0x2bc4878495012e 0x2c0c002800711ca 0x1440fd4005800e 0x70431a40079932))))))) (q (q (q (q (q (q (w 0x8d4003405188ce 0x1e043c4863f0b86 0x376c1c281c31ab2 0x28b2003c5dd0a56) (w 0x150c59540978bca 0xdc2b8856d0b7a 0xccc63d8383067a 0x2d61f889be815f)) (q (w 0x7fc6e38c450a4d 0x1b7c37087330f1a 0x26143c185fc817f 0x43400180c100ea) (w 0xe02386bd0daa 0x275c4c280e510e9 0x11c00181ff0e5a 0x39c05f812906da))) (q (q (w 0x14b4205893a8007 0x1e342128dc70a4e 0x1d636c86e1130a 0x1e0c22e898510e9) (w 0xfa405d85ac8183 0x3042fe852d100a 0xdb4094804700d2 0x111408c851b00ea)) (q (w 0x39c4578901000a 0x231c0018015121e 0x1114172882503fa 0x23944578901000a) (w 0x261454b8e128007 0x93472d404793ae 0x4d40b380b90112 0x284c05083f907ce)))) (q (q (q (w 0x540b587d1175e 0x2e62de81f88143 0x137451b866111e2 0x28652880a08177) (w 0x4a408380690176 0x243c34980bf06da 0xb9c48688af1202 0x20940738363100a)) (q (w 0x2ee00288e505ca 0x28dc47889ad03f1 0x41c03480a109ba 0x111403a836d0252) (w 0xd8c40288af1202 0x14172882501ce 0xc05d86430cc6 0x85c46382e7121a))) (q (q (w 0x82c0bf400391ca 0x104c3a689e518ee 0x1e54010406988be 0x86203ac46312b6) (w 0x543e640a1802a 0x30600a8a128177 0x3bf2063c0150b8d 0x5418040c9802a)) (q (w 0x33e00a8200819b 0x5c2072c0151eb9 0x540be40fd802a 0x4a600a89c68223) (w 0x4ba095c015048d 0xe40104015802a 0x118c26a80648073 0xe3848b030006))))) (q (q (q (q (w 0x29ea032c85f07f5 0x4be1278255037a 0x50e073826302e9 0x25120a3c2330619) (w 0xd6c06580c107ae 0x2e7c197883b0fca 0xb2060c4670826 0x279463b81a906b6)) (q (w 0xa016c41308ce 0x75402840cb85de 0xdb4083800a80a3 0xb9405f8801103e) (w 0x229446080e706c6 0x21442bf40bf807a 0x53e2ee89f912a6 0x355430183f107f5))) (q (q (w 0xbe40a787af05c6 0x98c11e82f505ee 0x4c42d841538bba 0x1e8c3d087350f12) (w 0xbd4098c66713e2 0x54c305863d028e 0x98c2ee88950232 0x1774026814282a7)) (q (w 0x193c2338153009b 0x182c31e81308287 0x98c0a382f50bba 0x3040a180be8263) (w 0x152c68a85a10d22 0x1484222802308ce 0x23040738046817f 0xb9c02488fd03b2)))) (q (q (q (w 0x1114011803d11d6 0x22fc01688f28093 0xb403488268287 0xbd40c0866a805b) (w 0x311408c8b610262 0x6f4501802d112a 0x127c0c98e6b0b82 0x63c172854505b6)) (q (w 0x119c173804d0286 0x2fc02482630bba 0x32c00284450046 0x464005402d8006) (w 0xd8c17288091052 0x1a4406088cb01ce 0x14842338d150b42 0x2b2c0de87248017))) (q (q (w 0xb6c39686f9061a 0x232c073804705c6 0xb94488882902c6 0x98c00588f505ce) (w 0xf4002802d11fe 0x111400180cb0046 0x27e454f84248017 0x35543d887af130a)) (q (w 0x38440bf80af07d2 0xb9440d80991342 0x237c10e88bd0bba 0x98c01e868d0182) (w 0x1842d084671a2a 0x237c1d88c06805b 0xb940e4881c808f 0x3552024c00311ba)))))) (q (q (q (q (q (w 0x1e6c3d886b117de 0x2afa026c5450bba 0x2b40188071021a 0x24a41028cf910be) (w 0x1b443a0804d13ae 0x39ac0de81bf0d92 0x1240c782db0326 0x8c01e80470bba)) (q (w 0x2c0168263088a 0x18400280030196 0x1162016c00b0006 0x1424054811901fa) (w 0x23a417380d108ce 0x2e001800b005a 0xd8c41382d9100d 0xb646480e705ca))) (q (q (w 0x3454343889f05ce 0x1162018c467007a 0xd1c28b87510552 0x83c0ac802c808f) (w 0xf42228031113e 0x119c54c8d14805b 0x2e44a74031805a 0x3dcc45e835701ce)) (q (w 0x18c4367804711ba 0x119c01e81650d0e 0xb40308031005a 0xc00280cb0016) (w 0xaac04d81668007 0xeb41d48d2c800b 0x84a005c4bb02f6 0x34b2016c33f09f2)))) (q (q (q (w 0x152018c3a9074a 0x11e31c833f09f2 0xc2024cdef0965 0x13cc0244031875a) (w 0x2a024c04f08ea 0x8dc6ff400b85ca 0x1c443ce827516ca 0x1f9c3f483410e6a)) (q (w 0x11dc58a80550fde 0x13c024800b0c7a 0x17742a280310326 0x7ec3068f028063) (w 0xcfc27c804980aa 0xfbc01581e4809b 0x1f9c0df87011252 0x18f458a8e6b0fde))) (q (q (w 0xc40058263031e 0x244788545009a 0x12c33d88fb0bba 0x2404457890d009e) (w 0xb9c487800311ae 0xfc46378b9880ab 0x1234556839280c3 0x13ac27988e502da)) (q (w 0xb9441282fd00d3 0x13448088af0e1e 0x243c33d800911e2 0x33c204cc00311ae) (w 0x26e40284031472 0x2ccc5b0818f1ea9 0x64c2a28267093e 0x34c022809b0bba))))) (q (q (q (q (w 0x1a403088e508d2 0xb6c172882509b6 0x240404c83a10b82 0x177433d800911e2) (w 0x235c02588fb121e 0x15648680550006 0x31ac48a8469149d 0x3b9c26d85bd063e)) (q (w 0xb94143882519c2 0x2447885450e22 0x103c58a87e71252 0x19ec47d80550c7a) (w 0x235c487890d0096 0xcc0d640558006 0x15617380548067 0x235c47d804b0e11))) (q (q (w 0x8dc76e404b8006 0x1b5c36f89f90e66 0x1dbc32a40618246 0x25940bf87a10662) (w 0x2094546804509b6 0x38c06f80d9169e 0xe3c387806101aa 0xc46b8901115e)) (q (w 0x2e62030c00911e2 0x2c03083f11962 0x13ac2768aff0bb6 0x23c42a28901115e) (w 0x108448686430e0e 0x368c2b980090a92 0x48a005c00311ae 0x1da437087110512)))) (q (q (q (w 0x11e423b81dd0ee2 0xb946d185450976 0x1b84359802880c3 0x103c208878d151a) (w 0x2c465285270c2a 0x153c35d402980c2 0x2b2c0938027172a 0x1b8438089330f6a)) (q (w 0x1e043c385770682 0x37b41c286b70f1a 0x2c01485c107e2 0xc46b8901115e) (w 0x2e00488f10842 0x1ebc0ca8b99196d 0x1e6c4fc86e11252 0x2bfc08b85db0f46))) (q (q (w 0x41c2a284eb088e 0x9e18381090216 0x26f2014c2e50975 0x37ca030c06707d6) (w 0x1c444fc8237032a 0x1cd437082e31252 0x15143c687830f02 0x52c03e815c80cf)) (q (w 0x83404583cb02fe 0x5ac25e8e950fa2 0x14ac54483e9100a 0x11dc24d882500ce) (w 0x1254014847308f2 0x23c42108901115e 0x41c48686430012 0x15cc03081090216)))))))) (q (q (q (q (q (q (q (w 0x1a9a014c00311ae 0x24a44fc8237032a 0x1e0c3c087350dc2 0x22bc01485270f1a) (w 0x2447885451202 0xc46b81090216 0x2dc47b683848053 0xa41d085c107e2)) (q (w 0x1c1c0058307004e 0x2404457890d0c86 0x1524478800311ae 0x2e17385730012) (w 0x12c00581bb118d 0x7b402a800311ae 0xb32005c70900aa 0x17ac12b40279462))) (q (q (w 0x2a443528ab31586 0x217a014c06b00de 0x1e5c1348ded17c6 0x63c02b87710f1a) (w 0x242025c0d901ce 0xc453640558632 0x1b5a018c0610dea 0x1fa02bc12301d2)) (q (w 0x42c08488f91522 0x27bc464406794b6 0x1a60e081d5044e 0x42c17e80830d49) (w 0x3e2798057001e 0xcbc67b80af0361 0x354025881d0b42 0x17740e183e9001e)))) (q (q (q (w 0x11b4410881309e6 0x13c40b822704c6 0xcea025c03d103e 0xb6c038899f156e) (w 0x15141318d1d05c6 0x3d041ad406b831e 0x98403580d50fe2 0x1a1c68a881d031e)) (q (w 0x89c236804b1052 0x204c0278827102e 0xb9c01e881f1042 0xb9400188190016) (w 0x13e4525404b9ee6 0x1a340e08a8080d7 0x1be29080d10306 0x63c41485bd0515))) (q (q (w 0x345440e8a0519ba 0x1a34235806f04c6 0xc29080d10306 0x12c005803d103e) (w 0x89c005404b85ca 0x12e173804a80df 0x8203ec02511b1 0xc203fc7e50cfe)) (q (w 0xa434f403189e6 0xb8c16d82fd0dc2 0x2e1a014ca890f1a 0x3541e586ef07d2) (w 0x20e236832f0906 0xbf435280e31a4d 0x98415688ff09e6 0x97402288eb031e))))) (q (q (q (q (w 0x23dc236840501a6 0x22e26d803d114a 0x2db45f182e300c9 0xfc417c82f71542) (w 0x1b5c3c787af01b2 0x3a402b81c316c2 0x98c02785dd09e6 0x307c1d0807e80af)) (q (w 0x1aa4075873f063e 0x241c03980711012 0x242447a818f04c2 0xab40228263116e) (w 0x11b420280d304ba 0x22c26d804f00ae 0x2e4c3f78b1480cb 0x3c08e8b4f051a))) (q (q (w 0x13cc2ee81c30216 0x1dbc0fd400f84c6 0x248400783110f86 0x3aa007c26309e6) (w 0x38c5a787bb171e 0x63c1318c13051a 0x24a43d88b8e8123 0x1c401588f901d6)) (q (w 0x98c27684f10122 0x63c2a2810b0212 0x3ac36f8d828133 0x24407186ff0712) (w 0x63c1318c1303ca 0x83418f807e8123 0x1cc038880901d6 0x23d404c80610122)))) (q (q (q (w 0x42c08488b71212 0x34c12e82ad001e 0x22c032846d080a 0x1f4027804b09b6) (w 0x196037800b0006 0x24cc3d881dd171d 0x1aa4075878f1252 0x98448380710056)) (q (w 0x9744798545031e 0x13c0698cef008a 0xd2448288b304c6 0xae01e88fd1b46) (w 0x21a022c5a10105 0xf4001830702d6 0x201c038c04b0016 0x23cc0c7890700e6))) (q (q (w 0xac24a84d9008a 0x98c02580571222 0x1f401e88fd0692 0x242015c00b0006) (w 0x42c084809900c2 0x1fe677825c808b 0x13641b180d50905 0x114479807f092a)) (q (w 0x2444038880700e6 0x24141a4802b001e 0xf403288b311fa 0x2c03e804f0096) (w 0x2c52015c06f0006 0x127c0de85b7004e 0x63c16d804d1cd6 0x1fc47488dd0bba)))))) (q (q (q (q (q (w 0x2274131846d01da 0xc01e88df00fa 0x9e00580d109b6 0x16f42e08de50485) (w 0x2b424f81bd1812 0x63c16d81931cd6 0x1fc47488dd0bba 0x9c084846d01da)) (q (w 0x227447080d109b6 0x12c01e802b11be 0x98c005800300fa 0x1134293402780de) (w 0x3143c0840f0057 0x1a400084f301d2 0x230c025813b1b46 0x232401e86e5112a))) (q (q (w 0xc005807d009e 0x21413580c8808b 0xc40148bd10ff2 0x704034800109e6) (w 0x41c084810b03aa 0xf4372804b008a 0x22f444a88c31192 0x2c03e804f004e)) (q (w 0x3d0403d40298006 0xc60008687055a 0x22f4014804b00ae 0x9c464803d0dca) (w 0xc005807d009e 0x1140078030808b 0xf4372804b0052 0x13c01388bd1192)))) (q (q (q (w 0xe001800b00fa 0x11bc70083930f79 0xbc346804b09aa 0x492001c0030016) (w 0xb9c001400b8282 0x49408a800a8007 0x2c540358b6c8017 0x1f744a987b51216)) (q (w 0x89c465400f8faa 0xa664a8020804f 0xc61bc8b8706b1 0x1d2022c3ff0179) (w 0x1dc04e404b8232 0x14aa026cbcf02fe 0xe202bc4f1078e 0xf4c061894d002e))) (q (q (w 0xe60b684cf08d2 0x19608c8ba700e9 0x132034caeb02fd 0x15c4df404d808a) (w 0xba416e83b280af 0xc078406b9582 0x197c21c829c80df 0x9fc2be40718006)) (q (w 0x10a03ac00301f2 0x9941af404388da 0x1fe00180a680f7 0x260c087858b02fd) (w 0xc15f827b060e 0xc02180088107 0xbd40cb848a8013 0xf446888db141e))))) (q (q (q (q (w 0x6e45b740438006 0x21e61d80a0810b 0x15d417c82d10c2d 0x364c06d81b305d6) (w 0x13cc0cf819b1772 0x22e00184090c72 0x2462fe891712e1 0x1f204cc003052d)) (q (w 0x1dc00c409b809e 0x2ddc12280cc8033 0x1bcc01080890696 0x5ac00f8019041a) (w 0x2640bf40778006 0x7c02680770866 0x80a026c00302d6 0x2f6c659878d0bc2))) (q (q (w 0x27625182eb04c6 0x1d9406a86e10545 0x13b40268155002a 0x128c2a581a509d6) (w 0xc20483eb07d2 0x2a84163842a809b 0x1e0c22e86e1130a 0xa6a026c04d0f1a)) (q (w 0xc1f240a78006 0x2b600182988153 0xa7a057c0030539 0xc28040b18006) (w 0x2f600180f88173 0x3ea05fc00301e5 0xc14a40c18006 0x32e001827a818b)))) (q (q (q (w 0x6ba069c0030525 0xc29f40d98006 0x37e001854c81b7 0x1542071c0030915) (w 0xc28640e78006 0x3ae001855881d3 0x1602076c0030ab9 0xc1cc40f18006)) (q (w 0x3e60018a6481e7 0x161207dc0030429 0xc2c540fd8006 0x45e00184ac821b) (w 0x166208ec0030b29 0xc2d541238006 0x4c600185b8824b 0x332063c003018d))) (q (q (w 0xc2eb40cd8006 0x50e00183be8283 0x17ca0a3c0030bd9 0xc0d3414b8006) (w 0x566001867282a7 0x19f20aec0030411 0xc18b41638006 0x5d600182d482e3)) (q (w 0x40a01fc003007d 0xc14241038006 0x5e6001818a82ef 0xafa077c00301dd) (w 0xc00f417b8006 0x5f60018432803f 0x44207ac00301e9 0xc0b041118006))))))) (q (q (q (q (q (q (w 0x60600181a282c3 0x6720c1c00303c1 0xc0e3418b8006 0x4ae001812a831b) (w 0x46a0c7c0030459 0xc03c411b8006 0xe001801480f3 0x560b689cf0051)) (q (w 0x19ea014c0d11219 0x235a068c3c50136 0x61400a415782ae 0x1fbc18a8652802b) (w 0x292c6f28b15125e 0x2b0c6c586510b8a 0xbe417b800f05d6 0x18e40168263141e))) (q (q (w 0x98c50741858812 0x37941fa8afc8327 0x362c3a286510b8a 0xbdc00782eb1586) (w 0xb40c2819305f2 0x160b78004801f 0x3362016c009118d 0x64e016818582f6)) (q (w 0x6560398c0f1659 0x5fc0518c210141 0x4a2051c0cb01e2 0x38442e6861f02e2) (w 0x118c025845508b2 0x552078c5090232 0x1ed43c489af0a46 0x18dc30684f5130a)))) (q (q (q (w 0x2eec39687310e66 0x152c186823d16c2 0x98c0c984450046 0x1bc01f88fb0bba) (w 0x264402412991ca 0x884051887f01ea 0x8c07c821b0446 0x4ec037890d088a)) (q (w 0x32cc09c815a8133 0x3ccc41284a50cde 0x64c22280230132 0x1bc13188e5115e) (w 0xbd401f88fb0bba 0x243409482f705f2 0x33a04cc90d01e2 0x396c3e540a3828a))) (q (q (w 0x28c07f817302ea 0x4402c839107b2 0x4f40b481d70bf2 0x18c6ce824b08f6) (w 0x6c28d800d15fe 0x32c0048119060e 0x243c321806f007e 0x27ca004c90d0132)) (q (w 0x243448c611dd2 0x264486890f0c86 0x166231814e8013 0x16037803f0009) (w 0xbac27a84ef0169 0x23942518d931966 0x16437b4063915e 0x1424002880512e2))))) (q (q (q (q (w 0x305c15a81b900c6 0xbd417c82f70232 0x18e413185dd141e 0x1114011806f0196) (w 0xfc47d80090326 0x17c27f81748047 0xfc06581d7019a 0xa44487405980de)) (q (w 0x2012004c0090046 0x6c0dc800512e2 0x1cbc51f811d060e 0x1bc13180cb061a) (w 0x8c48780090a0e 0x36407a80ae800b 0x3429982d28037 0x1417a811904da))) (q (q (w 0x8c48780090a0e 0x614037803f0196 0x2609180c8800b 0x2b2006c18701bd) (w 0x24071402381aa 0x128c045400982f6 0x6e065801a80bf 0x13a002c00511ad)) (q (w 0x177431c800f077a 0x22bc027840904c6 0x1401688fb1202 0x2092007c06f007e) (w 0xfc41768805009a 0x27425183eb07e6 0x23ec457804f0a96 0x3c4878901007e)))) (q (q (q (w 0xfe002802d00de 0xaec0b3824900b1 0x3ca2026c3070196 0x143c0b6804d0036) (w 0x3c487803f11ca 0x14016804f1762 0x43c074817e800b 0x140048115001f)) (q (w 0x56408b817e800b 0x2fc060817e8013 0x3040c080a68037 0xae40e58008805b) (w 0x60c065818d0192 0x1360168197007f 0x46415a818d0191 0x32c47280fb0306))) (q (q (w 0x2c202cc8d7000a 0x5640bf80c10302 0x1be06a80e680c7 0xbd4086817d0159) (w 0x22e065863914ba 0x7c445d80cb0099 0x1f40ab88cf11a6 0x140ea80511132)) (q (w 0x13602c86630d22 0x13446686911aa5 0x13602c81d50cc6 0x16402682ef0049) (w 0x13600280fb004b 0x1461318467031d 0xf402688df004a 0x3ec466404d80b2)))))) (q (q (q (q (q (w 0x960028025009a 0x1360c181cb1d7d 0x18e0c181cb00c5 0x18c0c680c90565) (w 0x23ac02f88be80c7 0x67a02fc00511da 0x29d455e406f80de 0xae6f6804f0056)) (q (w 0x26617c82f71565 0x1d543c489fb0055 0x1cbc399808f12a6 0xb7455982530e56) (w 0xae17484f30d42 0x13cc08082e90132 0x3682047c901115e 0x5ec073405b80b6))) (q (q (w 0x11b4348814a8133 0x15a04ec64f0cc6 0x28bc3ce878905be 0x126458f87e90fda) (w 0x225435588170116 0x16c0bd806f1186 0xbb402f893905d6 0x18e401e802509e6)) (q (w 0x16e00288f080af 0x17e065818300c5 0x2434098808f1049 0x94331869300be) (w 0x17e012804f118e 0x60c031c0fd1049 0x1be02f82ed0196 0x26fc2f183eb15f9)))) (q (q (q (w 0x24e409682eb05be 0x252c457890104c6 0x13cc037805b0b7e 0x1be02f8639004a) (w 0x16c2df8d87118d 0x94279805f00de 0x1a441a4814a80b7 0x1be113805a80bf)) (q (w 0x2d8406082f502c1 0x13cc2ee82630132 0xc3452c8a748117 0x3040b082f50056) (w 0x207c13180990d42 0x13cc04588f7114a 0x1bc0028153007a 0x16c012866300be))) (q (q (w 0x102015c05b013a 0x349404381c503b6 0x204293837d092a 0xfa419e87f90f02) (w 0x1c024821f0dea 0x13cc0ea81c1031a 0xf45a588c3078a 0x16c04d86ab117e)) (q (w 0x140158025088a 0xb2c05580f8800f 0x1e043d782f905ee 0x5ec03086f516c2) (w 0x1aac5a5800704c6 0x111404d88c3112a 0x16c01e802509e6 0x70431740078056))))) (q (q (q (q (w 0x193c348805b03aa 0x1c02b8663000e 0x1caa003c05b0056 0xadc18681b90026) (w 0x3040b08f1b05ea 0x944131817b0196 0x2394473803d11be 0x239404c8007004a)) (q (w 0xbb440d4013800e 0x2d940428e2e8057 0x177400989f912a6 0x32c46e803d11be) (w 0x1400388e502f6 0x1e3c0068ce08083 0x239401e88df0082 0x1c46e80130b7e))) (q (q (w 0xbd41ce4013800a 0x5ec07582b30382 0x16d45b281b90196 0x111409086630d22) (w 0xf446f85dd009e 0x9400988bd11ca 0x1e002800711ba 0x3f2009c0bd0071)) (q (w 0x73466940258196 0x106c0898bb3018e 0x46c0c6811702fe 0xe600280cb0306) (w 0x192020c01b0175 0x1260b6850908c6 0xfe0168f29007d 0x3ca202bc2ed00c5)))) (q (q (q (w 0x5f405880a90302 0x251c093404d809a 0xc8c5738bea80b7 0x42c08483150d4a) (w 0x1b418a405f8812 0x2202dc05b1a0e 0x260bd80cb021a 0xbac64082df012d)) (q (w 0x1cb44a989351706 0xcb415e40618e56 0x11641fe817f069a 0x118c0258d3b1c22) (w 0x1408c80070a12 0xdc01a80ae8097 0x34ec0258e1102fe 0x1c28480cb08c6))) (q (q (w 0x1c29080290072 0xbb40248824806b 0xd601a8007006f 0x1194017868d0295) (w 0x1441774039800e 0x2f5c22c404b806a 0x142408c804905da 0xd423280390096)) (q (w 0x1f446b4035800e 0xbac0594039806a 0xacc17a8e3305be 0x15142da8b650372) (w 0x60c01c81570bba 0x32c01a88d3119e 0x14a4021404b800a 0x12c131803911ae))))))))) (q (q (q (q (q (q (q (w 0x207201ac663006a 0x188c056403985da 0x1c23580bd00fe 0x12e00988248087) (w 0x4cc281805d130d 0x32c0c1803e80a3 0xfe01a804f118e 0xe4c01083290061)) (q (w 0xd42228493166e 0xc60038469099a 0x1eec5c086e10d99 0xfa41fe8d55002e) (w 0x1762ee800708d2 0x10429c88ad170d 0x133401f81eb08d2 0x231c00385210052))) (q (q (w 0x18e0028035009e 0x18c20186b900b9 0xfc47d84690186 0x1c2908029099a) (w 0x17601a804f118e 0x191c61881d10141 0x32c0628071045e 0x1944a6865e80cb)) (q (w 0x1c2348041099a 0x1eec06a865280cb 0x34941158b6d015e 0x1413180cb0b7a) (w 0xbd45b9823c80db 0xca4049806d00ca 0x14d40f38805170e 0x5dc131805d02de)))) (q (q (q (w 0x177400884690cc6 0x23ec0188041022a 0x231c01f81eb099a 0x14840148035009e) (w 0x1eea018c005000e 0x100c6aa88050ca6 0x35447d85dd07d2 0x1c0658031015a)) (q (w 0x100442c405d807e 0x5bc402877b0572 0x2b406a805d00c6 0x32c0f581150062) (w 0x231c0208469007e 0x14840148035009e 0x2ba018c005000e 0x1d545d181870d9a))) (q (q (w 0xc34039872f147e 0x2e242aa82f5100a 0xa406580410062 0xd402788c70a42) (w 0xc601f800704c6 0xfe0c180cb00ae 0x86c3f3825901ed 0xbd40648e2f1c66)) (q (w 0x11c0708825009a 0x16fc31c88af1202 0x10240c188f10062 0x1401a803f118e) (w 0x3ae40c080ec807f 0x73c15b8b451e52 0x198c01f88fb039a 0xc201fc1830196))))) (q (q (q (q (w 0x106003804b05da 0x22bc48080610619 0x104463803111e2 0x11e002803f04c6) (w 0x17c02d82a518a9 0xbac02382f91586 0xc431c88af1202 0x231c204803f11e2)) (q (w 0xc600280350082 0x1c2908db30051 0x1a01fc03102f6 0x3a003c031027e) (w 0x283c17a80e3021a 0xfc00382630062 0x5ec0218b84801f 0xc401e800f0c9e))) (q (q (w 0x8c55a4041807e 0x1044608b4d026e 0x7cc45288eb0b7e 0x32c01a8445001e) (w 0x18e4018817b007a 0x1e0028007007e 0x3e2218329002d 0x5e52d80d70205)) (q (w 0x8e002816b0285 0x6c0bf80f30e0d 0x27cc0c580da8063 0xb401881cb0566) (w 0x2c2016c1830196 0x47446b403182fa 0xd6003890f0306 0x1c48781830015)))) (q (q (q (w 0xc40d588248017 0x60c00580110302 0x1524487802d118e 0x1400380350ae6) (w 0x243c02a80cc8017 0x23ea008c00702da 0x32c0c1890f036e 0x9c005c0070016)) (q (w 0x5040954027800e 0xc600581d501be 0x51c01688c904fa 0x2c01e8549004e) (w 0x1a440754027800a 0x2c17781c10002 0x29cc04d4001800e 0x1084000803105de))) (q (q (w 0xb600580270a42 0xd600280390135 0x2b406a800d0ec1 0x362df84090196) (w 0xbbc04d802d006a 0x51c018810503aa 0x108400585210002 0x4fc0054001804e)) (q (w 0x9e003800111d2 0xc40ea8da70055 0x2c01381470052 0xcc67040018002) (w 0x2e2df848f158e 0x243a013c07b0001 0xb6003803b01be 0x3ec466816511cd)))))) (q (q (q (q (q (w 0x22018c001000a 0xce016890d060e 0xcc41948f2102fd 0x6402283810706) (w 0x7ac0ae8707082a 0x40a386430a92 0x8ac0da4035800a 0x403a84051a02)) (q (w 0x3c21e4039800a 0x26ec4c8400f86b6 0xb24392403f8312 0xba4097803f0083) (w 0xd4402807307e6 0x209448088e50ae6 0x51c18386430072 0x2da01ac0070002))) (q (q (w 0x2e2400d800f0a3a 0x32c183803511f6 0x5c54a400f828e 0x3024550882500ce) (w 0x28fc3aa87890046 0xfc3978733100a 0x24043218263061a 0x1400088af11e2)) (q (w 0x20142de8c64802f 0x2f40118d01015e 0x102011c0010c86 0x1cc1f982e9025e) (w 0x209448088e5100a 0xd6201ac0070002 0x195c1be8c9d18b2 0x10bc01a8019008a)))) (q (q (q (w 0x7ac0ae8707082a 0x190c22285730a92 0x51c4728023060e 0xd600280010196) (w 0x1bfc06e87890205 0x2440f181950952 0x4240858d6b0372 0x1cc0658263020e)) (q (w 0x16dc03540398002 0x13b427882390592 0xfcc01c8923004e 0x180a013c00104c6) (w 0x8fc11c81df1482 0x31ac39281870b7a 0x98c16482e9015e 0x2541ad80070002))) (q (q (w 0x2e2400d8027100a 0x8c412803511f6 0x22bc0078307002e 0x51c472890111e2) (w 0xb401880330196 0x8e4599400f800a 0x57a00bc725047e 0x2a8462b82e10016)) (q (w 0x1d543da87891812 0x24cc4fc8929147e 0x1cb439787310e66 0x16fc07d812d0e56) (w 0x16ca005c0050002 0x61c11f82391486 0xb2417580af0e4a 0x209405e800b061a))))) (q (q (q (q (w 0x240447888af05da 0x4065800f04c6 0xa8a00dc005000e 0x24a43aa878917b2) (w 0x354396872f0e66 0x2417a80ad061a 0x6c0bd802505fe 0x3c327826301f6)) (q (w 0x2600280010196 0x23940bd80250055 0xa2004c00f0012 0x1c290890f140a) (w 0x5ec582400f8012 0x3e004800f005e 0x6e00e80bd1761 0x1c17680131051))) (q (q (w 0x4e00780090036 0xec17681251051 0x24234801302c6 0x231a004c007001e) (w 0x1c00488cb028e 0x4340bc80ac801f 0xc3417a80cb02f6 0x3c46482ed0016)) (q (w 0x22fc4618263117a 0x400488c7112a 0x190c08f400b800a 0x3e002854909f6) (w 0x23241768015102d 0x369c0698393001e 0x11bc34583f70322 0x231c465803d0016)))) (q (q (q (w 0x1084004c0070012 0x3e003890e8017 0x4d404683b704f1 0x5fc0a48111044a) (w 0x2e40be8b590032 0x8c406680890e36 0x2e4c5d8816b02a2 0x4b4560880507d2)) (q (w 0x240413185bf195a 0x13c25188f1115e 0x400788e500b2 0x74a009c0050012) (w 0xb7c72e825b148a 0x24d451f87b50542 0x1cb439787311252 0x2400085450b7e))) (q (q (w 0x37a401b8028802b 0x6e00780130a42 0x74a00ec0530299 0xf0c05286fd0f62) (w 0x2400082eb003a 0x1e43424023800e 0x7411885ef019a 0x7616f850f0046)) (q (w 0xc04f8a570041 0x5a001c16d0022 0x151400a830d05d6 0x1c03985bf04c6) (w 0x3ca403440158002 0x2e240be801d002f 0x240416f801511f6 0x143c47880cb115e))))))) (q (q (q (q (w 0x76002816d060e 0x175200ac2df0029 0x5c0088b39040e 0x5447d8b8902fa) (w 0x741c883fd09a6 0x32c45788f11202 0x140b683070a1e 0x5c57d80028023)) (q (w 0x64201830702fa 0xe0b6850f003e 0x2d64001805100ed 0xc1c2878403003e) (w 0x44402400382da 0x2c33d80d10006 0x6c0688bb10012 0x2c0048013001e))) (q (q (w 0x111407d88e88007 0x3e00380050002 0xbc17680491051 0xc007817b1c0a) (w 0x5ec626400f800e 0x3e00780030196 0xc47a80e90105 0x3ea008c007000a)) (q (w 0x32000c001000a 0x26c251800102f6 0x60048003001e 0x26440d80f50105) (w 0x4400088e905da 0x1c001800f0136 0x58c47a40018012 0x1400380010006)))) (q (q (w 0x3c176809a801b 0x323a008c0090006 0x544048403041a 0x3bc07a817d01ca) (w 0x5ec04c80111052 0x26c48488b70196 0x4237800d001e 0x1c002800b0006)) (q (w 0xc23781630012 0x5ec6d340058002 0xc01e800511fe 0x70002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3911,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1045 21),Z2052,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u100 Z186 100),Z4039,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u121 (R u91 Z1274 91) 121),(R u101 Z2304 101),(R Z3260 u123 123)⟩,⟨⟨(R Z508 u76 76),(R Z4156 u60 60),(R Z508 u76 76),(R Z508 u76 76)⟩,(R u79 Z1595 79),Z2411,Z3515⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1869 100),Z2626,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u79 Z335 79),Z4087,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u91 Z1368 91),Z2340,Z3322⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1729,Z2435,Z3604⟩,⟨Z922,Z1905,(R u100 Z2687 100),Z3791⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3998,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R Z2168 u122 122),Z3129⟩,⟨⟨(R u1 Z421 1),Z4117,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u91 Z1429 91),Z2358,Z3372⟩,⟨(R u30 Z691 30),Z1785,Z2487,Z3644⟩,⟨(R Z957 u27 27),Z1957,(R u56 Z2765 56),Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u32 Z1199 32),Z2252,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨(R u12 Z472 12),Z4135,(R u12 Z472 12),(R u12 Z472 12)⟩,(R u30 Z1506 30),Z2377,Z3439⟩,⟨(R u79 Z772 79),(R u100 Z1848 100),Z2579,Z3712⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1997 101),(R u56 Z2813 56),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3917,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1061 85),(R u57 Z2067 57),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z287,Z4043,Z287,Z287⟩,(R u30 Z1294 30),(R u101 Z2313 101),Z3293⟩,⟨⟨(R u12 Z516 12),Z4160,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u79 Z1599 79),(R u79 Z2415 79),Z3522⟩,⟨Z894,(R u37 Z1875 37),Z2639,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3960,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1108 85),(R Z2142 u58 58),Z3096⟩,⟨⟨(R Z349 u69 69),Z4092,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1373 91),Z2344,Z3327⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u100 Z1749 100),(R (R Z2459 u16 16) u64 64),Z3613⟩,⟨Z926,(R u37 Z1910 37),(R Z2695 u120 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R (R Z2191 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z440 65),Z4122,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u30 (R u21 Z1449 21) 30),Z2365,Z3403⟩,⟨(R Z718 u94 94),(R u100 Z1797 100),Z2537,Z3661⟩,⟨Z969,(R u37 Z1961 37),Z2770,Z3861⟩⟩,⟨⟨⟨Z141,Z4023,Z141,Z141⟩,Z1214,(R u100 Z2260 100),Z3231⟩,⟨⟨Z478,Z4140,Z478,Z478⟩,(R u32 (R u30 Z1514 30) 32),Z2381,Z3488⟩,⟨(R u79 Z776 79),(R u100 Z1853 100),(R Z2588 u122 122),Z3718⟩,⟨Z1018,Z2011,Z2823,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3944,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1066 85),(R u57 Z2080 57),(R u57 Z2926 57)⟩,⟨⟨Z293,Z4048,Z293,Z293⟩,Z1316,(R u101 Z2322 101),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u79 Z551 79),Z4167,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u37 (R u1 Z1672 1) 37),Z2420,Z3560⟩,⟨Z899,(R u101 Z1889 101),(R Z2645 u123 123),Z3776⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2147,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z400,(R Z4098 u60 60),Z400,Z400⟩,(R u91 Z1384 91),Z2348,Z3335⟩,⟨(R u79 Z647 79),(R u100 Z1753 100),Z2469,Z3617⟩,⟨Z930,(R u101 Z1932 101),(R u37 (R u21 Z2719 21) 37),Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2209,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1458 21),Z2369,Z3424⟩,⟨(R Z722 u94 94),(R u100 Z1801 100),(R (R Z2562 u52 52) u58 58),Z3668⟩,⟨(R u91 Z979 91),(R u37 Z1973 37),Z2798,Z3871⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4027,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1234 u96 96) u120 120),(R Z2272 u76 76),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z492,(R Z4145 u60 60),Z492,Z492⟩,(R u30 Z1519 30),Z2387,Z3501⟩,⟨Z818,(R u100 Z1861 100),(R Z2593 u122 122),Z3724⟩,⟨Z1029,(R u56 Z2025 56),Z2850,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3951,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z300,Z4083,Z300,Z300⟩,(R (R Z1337 u94 94) u122 122),Z2332,Z3318⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 (R u65 Z1698 65) 101),(R u79 Z2426 79),Z3569⟩,⟨Z906,(R u101 Z1895 101),Z2677,Z3784⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1140 21),Z2161,(R u57 Z3106 57)⟩,⟨⟨Z404,Z4102,Z404,Z404⟩,(R (R u91 Z1392 91) u123 123),Z2353,Z3342⟩,⟨(R Z669 u69 69),Z1758,Z2483,Z3632⟩,⟨Z936,(R u101 Z1937 101),(R u101 (R u85 Z2745 85) 101),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4012 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 (R u32 Z1191 32) 56),(R Z2221 u123 123),(R Z3205 u122 122)⟩,⟨⟨(R u12 Z462 12),Z4131,(R u12 Z462 12),(R u12 Z462 12)⟩,(R Z1496 u94 94),Z2373,Z3433⟩,⟨(R u79 Z756 79),Z1817,(R (R Z2567 u52 52) u58 58),Z3694⟩,⟨Z989,(R u101 Z1987 101),(R Z2803 u120 120),Z3875⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4032,(R u100 Z177 100),(R u100 Z177 100)⟩,(R Z1256 u27 27),(R u37 Z2284 37),Z3246⟩,⟨⟨Z504,Z4149,Z504,Z504⟩,(R u32 Z1562 32),Z2399,Z3509⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1865 100),(R (R Z2615 u52 52) u59 59),Z3747⟩,⟨Z1039,(R u100 Z2044 100),(R Z2855 u120 120),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3912,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1057 21),(R u100 Z2055 100),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R Z188 u76 76),Z4040,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 (R u91 Z1277 91) 121),(R u101 Z2307 101),(R Z3262 u123 123)⟩,⟨⟨(R Z509 u76 76),(R Z4157 u60 60),(R Z509 u76 76),(R Z509 u76 76)⟩,(R u91 (R u79 Z1596 79) 91),(R u79 Z2412 79),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1870 100),Z2627,Z3759⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3956,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u30 (R u21 Z1085 21) 30),(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨Z336,Z4088,Z336,Z336⟩,(R u91 Z1369 91),Z2341,Z3323⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1732,Z2437,Z3608⟩,⟨Z923,(R u37 Z1906 37),Z2688,Z3792⟩⟩,⟨⟨⟨Z87,Z3999,Z87,Z87⟩,(R u85 Z1158 85),(R Z2169 u122 122),(R u121 Z3132 121)⟩,⟨⟨Z429,Z4118,Z429,Z429⟩,Z1435,Z2359,Z3378⟩,⟨Z698,(R Z1787 u36 36),Z2488,Z3645⟩,⟨(R Z962 u27 27),Z1958,(R u56 Z2766 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 (R u32 Z1200 32) 56),(R u100 Z2254 100),Z3211⟩,⟨⟨(R u12 Z473 12),Z4136,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u32 (R u30 Z1511 30) 32),Z2378,Z3441⟩,⟨(R u79 Z773 79),(R u100 Z1849 100),Z2580,Z3713⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1998 101),(R u56 Z2814 56),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3941,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1062 85),(R u57 Z2070 57),(R u57 Z2923 57)⟩,⟨⟨Z288,Z4044,Z288,Z288⟩,Z1296,(R u101 Z2316 101),Z3296⟩,⟨⟨(R u12 Z521 12),Z4161,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u32 (R u30 Z1608 30) 32),Z2416,Z3524⟩,⟨Z896,(R u37 Z1879 37),(R Z2641 u123 123),Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1109 85),(R (R Z2143 u44 44) u58 58),Z3097⟩,⟨⟨(R Z375 u16 16),Z4093,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u91 Z1375 91),Z2345,Z3328⟩,⟨(R (R Z639 u5 5) u15 15),(R u100 Z1750 100),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3614⟩,⟨Z927,(R u37 Z1911 37),Z2700,Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z441 65),Z4123,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u30 (R u21 Z1452 21) 30),Z2366,Z3410⟩,⟨Z719,(R u100 Z1798 100),Z2541,Z3663⟩,⟨(R u91 Z970 91),(R u37 Z1969 37),Z2778,Z3865⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4024,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1220,Z2261,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z479,Z4141,Z479,Z479⟩,(R u32 (R u30 Z1515 30) 32),Z2382,Z3491⟩,⟨(R u79 Z805 79),(R u100 Z1854 100),(R Z2589 u122 122),Z3719⟩,⟨Z1019,(R u56 Z2019 56),Z2824,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1068 85),(R u121 Z2093 121),(R u57 Z2927 57)⟩,⟨⟨(R Z295 u69 69),Z4049,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1317,Z2325,(R (R Z3315 u96 96) u120 120)⟩,⟨(R u91 Z554 91),(R u37 (R u1 Z1677 1) 37),(R u79 Z2421 79),Z3563⟩,⟨Z901,(R u101 Z1890 101),(R Z2646 u123 123),Z3778⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3989,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2152,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z401,Z4099,Z401,Z401⟩,(R (R u91 Z1389 91) u123 123),Z2350,Z3339⟩,⟨(R u79 Z648 79),(R u100 Z1754 100),Z2480,Z3618⟩,⟨Z931,(R u101 Z1933 101),(R u37 (R u21 Z2720 21) 37),Z3828⟩⟩,⟨⟨⟨Z113,Z4007,Z113,Z113⟩,(R u32 Z1187 32),(R Z2217 u123 123),Z3186⟩,⟨⟨Z455,Z4127,Z455,Z455⟩,(R u85 Z1488 85),Z2370,Z3427⟩,⟨(R Z723 u94 94),Z1808,(R (R Z2563 u52 52) u58 58),Z3670⟩,⟨(R u91 Z980 91),Z1983,Z2799,Z3872⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4028,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1235,Z2276,Z3239⟩,⟨⟨Z495,Z4146,Z495,Z495⟩,(R u30 Z1525 30),Z2388,Z3505⟩,⟨(R (R Z829 u76 76) u96 96),(R u100 Z1862 100),Z2594,Z3735⟩,⟨Z1030,(R u56 Z2031 56),Z2851,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3952,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z331 79),Z4084,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1338 u122 122),Z2333,Z3319⟩,⟨(R u91 Z558 91),(R u101 (R u65 Z1703 65) 101),(R u79 Z2427 79),Z3570⟩,⟨Z908,(R u101 Z1898 101),(R u100 Z2681 100),Z3786⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3995,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1142 21),(R Z2164 u122 122),(R u57 Z3111 57)⟩,⟨⟨Z405,Z4114,Z405,Z405⟩,(R (R u91 Z1393 91) u123 123),Z2354,Z3351⟩,⟨Z671,Z1763,Z2484,Z3635⟩,⟨Z942,(R u101 Z1939 101),(R u101 (R u85 Z2746 85) 101),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4013,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1193 32),(R Z2222 u123 123),(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u12 Z463 12),Z4132,(R u12 Z463 12),(R u12 Z463 12)⟩,(R u32 (R u30 Z1501 30) 32),Z2374,Z3434⟩,⟨(R u79 Z762 79),(R u100 Z1845 100),Z2571,Z3707⟩,⟨Z990,(R u101 Z1988 101),Z2806,Z3876⟩⟩,⟨⟨⟨Z179,Z4033,Z179,Z179⟩,(R u121 (R u91 Z1265 91) 121),(R u37 Z2287 37),Z3252⟩,⟨⟨Z505,(R Z4151 u60 60),Z505,Z505⟩,(R (R Z1579 u15 15) u27 27),(R Z2404 u15 15),Z3510⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1866 100),(R (R Z2616 u52 52) u59 59),Z3749⟩,⟨Z1040,Z2046,(R Z2856 u120 120),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3915 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R Z1059 u5 5) 21),(R Z2061 u120 120),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z272 u5 5),Z4041,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1288,(R u101 Z2310 101),(R Z3263 u123 123)⟩,⟨⟨(R Z511 u76 76),Z4158,(R Z511 u76 76),(R Z511 u76 76)⟩,(R u91 Z1597 91),Z2413,Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1873 37),Z2630,Z3760⟩⟩,⟨⟨⟨Z35,(R Z3958 u60 60),Z35,Z35⟩,(R u85 Z1103 85),(R (R Z2140 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u79 Z343 79),Z4089,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u91 Z1370 91),Z2342,Z3325⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R Z1734 u36 36),(R (R Z2456 u44 44) u64 64),Z3610⟩,⟨Z924,(R u37 Z1907 37),(R u100 Z2689 100),Z3810⟩⟩,⟨⟨⟨Z88,Z4000,Z88,Z88⟩,(R u85 Z1159 85),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u65 Z434 65),Z4119,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1446 u76 76) u96 96),Z2361,Z3395⟩,⟨Z701,(R Z1788 u36 36),(R u57 Z2490 57),Z3649⟩,⟨(R u91 Z967 91),(R u37 Z1959 37),(R u56 Z2767 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4020,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1201 56),Z2255,Z3226⟩,⟨⟨(R u12 Z474 12),(R Z4138 u60 60),(R u12 Z474 12),(R u12 Z474 12)⟩,(R u32 (R u30 Z1512 30) 32),Z2379,Z3447⟩,⟨(R u79 Z774 79),(R u100 Z1850 100),Z2583,Z3715⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z2000 101),(R u56 Z2815 56),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3942,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1064 85),(R u57 Z2074 57),(R u57 Z2924 57)⟩,⟨⟨Z290,Z4045,Z290,Z290⟩,(R u30 Z1305 30),(R u101 Z2317 101),Z3302⟩,⟨⟨(R (R Z538 u15 15) u27 27),(R Z4165 u60 60),(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u79 Z2417 79),Z3525⟩,⟨Z897,(R u37 Z1882 37),(R Z2642 u123 123),Z3764⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3982,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1112 85),Z2144,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z377 u16 16),Z4094,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u91 Z1379 91),Z2346,Z3331⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1751 100),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3615⟩,⟨Z928,(R u37 Z1913 37),(R u37 (R u21 Z2710 21) 37),Z3825⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1170 85),(R (R Z2194 u44 44) u59 59),Z3155⟩,⟨⟨(R u65 Z446 65),Z4124,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u30 (R u21 Z1455 21) 30),Z2367,Z3417⟩,⟨(R Z720 u94 94),(R u100 Z1799 100),Z2551,Z3665⟩,⟨(R u91 Z971 91),(R u37 Z1970 37),Z2796,Z3866⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4025,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1230 u96 96) u120 120),(R u100 Z2263 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z484,Z4142,Z484,Z484⟩,(R u32 (R u30 Z1516 30) 32),Z2383,Z3495⟩,⟨(R u79 Z807 79),(R u100 Z1858 100),(R Z2591 u122 122),Z3721⟩,⟨Z1023,Z2020,Z2832,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3948,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1069 85),(R u121 Z2096 121),(R u57 Z2928 57)⟩,⟨⟨(R Z296 u69 69),Z4081,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1328,Z2329,(R (R Z3316 u96 96) u120 120)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 (R u1 Z1678 1) 37),(R u79 Z2424 79),Z3564⟩,⟨Z903,(R u101 Z1891 101),Z2675,Z3780⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1131 21),Z2156,(R Z3104 u122 122)⟩,⟨⟨Z402,Z4100,Z402,Z402⟩,(R (R u91 Z1390 91) u123 123),Z2351,Z3340⟩,⟨Z651,Z1755,Z2481,Z3619⟩,⟨Z932,(R u101 Z1934 101),(R u101 (R u85 Z2736 85) 101),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4008,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 Z1189 56),(R Z2219 u123 123),Z3187⟩,⟨⟨Z459,Z4128,Z459,Z459⟩,(R u85 Z1490 85),Z2371,Z3428⟩,⟨(R u79 Z751 79),Z1809,(R Z2564 u52 52),Z3680⟩,⟨(R u91 Z982 91),(R u101 Z1985 101),(R Z2801 u120 120),Z3873⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4029,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3241⟩,⟨⟨Z502,Z4147,Z502,Z502⟩,Z1553,Z2390,Z3506⟩,⟨Z830,(R u100 Z1863 100),Z2606,Z3742⟩,⟨Z1037,(R Z2033 u36 36),Z2852,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3953,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z333,Z4085,Z333,Z333⟩,(R (R Z1339 u94 94) u122 122),Z2335,Z3320⟩,⟨(R u12 Z567 12),(R u101 (R u65 Z1704 65) 101),(R u79 Z2428 79),Z3598⟩,⟨Z920,(R u101 Z1901 101),Z2682,Z3787⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1143 21),(R Z2166 u122 122),(R u57 Z3117 57)⟩,⟨⟨Z406,Z4115,Z406,Z406⟩,(R u91 Z1422 91),Z2355,Z3357⟩,⟨(R u30 Z688 30),Z1765,Z2485,Z3639⟩,⟨Z943,(R u101 Z1940 101),Z2753,Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4014,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1195 56),Z2250,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u12 Z470 12),Z4133,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u32 (R u30 Z1503 30) 32),Z2375,Z3436⟩,⟨(R u79 Z765 79),(R u100 Z1846 100),Z2573,Z3708⟩,⟨(R Z1010 u28 28),(R u101 Z1995 101),(R u56 Z2811 56),Z3877⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4036,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 Z1268 121),(R u37 Z2290 37),(R Z3258 u123 123)⟩,⟨⟨(R Z506 u76 76),Z4152,(R Z506 u76 76),(R Z506 u76 76)⟩,(R u91 (R u79 Z1591 79) 91),(R Z2408 u15 15),Z3512⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1867 100),(R (R Z2618 u52 52) u59 59),Z3752⟩,⟨Z1041,(R u100 Z2048 100),(R u56 Z2862 56),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3916,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),Z2064,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z284,Z4042,Z284,Z284⟩,(R u30 Z1293 30),(R u101 Z2311 101),Z3291⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,(R u91 (R u79 Z1598 79) 91),Z2414,Z3521⟩,⟨Z883,(R u37 Z1874 37),Z2636,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3959,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R (R Z2141 u44 44) u58 58),Z3095⟩,⟨⟨(R u79 Z346 79),Z4090,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u91 Z1372 91),Z2343,Z3326⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R Z1735 u36 36),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3612⟩,⟨Z925,(R u37 Z1908 37),(R u100 Z2693 100),Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4001,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),Z2188,(R u121 Z3138 121)⟩,⟨⟨(R u65 Z437 65),(R Z4121 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,Z2362,Z3399⟩,⟨Z710,(R u100 Z1796 100),(R u121 Z2516 121),Z3651⟩,⟨Z968,(R u37 Z1960 37),(R u56 Z2768 56),Z3854⟩⟩,⟨⟨⟨Z139,Z4021,Z139,Z139⟩,(R u56 (R u32 Z1202 32) 56),(R u100 Z2257 100),Z3227⟩,⟨⟨(R u12 Z475 12),Z4139,(R u12 Z475 12),(R u12 Z475 12)⟩,(R u32 (R u30 Z1513 30) 32),Z2380,Z3449⟩,⟨(R u79 Z775 79),(R u100 Z1852 100),Z2586,Z3716⟩,⟨Z1017,Z2009,(R u56 Z2816 56),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1065 85),(R u57 Z2076 57),(R u57 Z2925 57)⟩,⟨⟨Z291,(R Z4047 u60 60),Z291,Z291⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2320 101),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4166 u60 60),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,(R u37 (R u1 Z1666 1) 37),(R u79 Z2418 79),Z3557⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R Z2644 u123 123),Z3775⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1128 u94 94),Z2145,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R Z379 u16 16),(R Z4097 u60 60),(R Z379 u16 16),(R Z379 u16 16)⟩,(R u91 Z1381 91),Z2347,Z3333⟩,⟨(R u79 Z645 79),(R u100 Z1752 100),Z2464,Z3616⟩,⟨Z929,(R u37 Z1914 37),(R u37 (R u21 Z2716 21) 37),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4005,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1171 85),(R (R Z2195 u44 44) u59 59),Z3158⟩,⟨⟨(R u65 Z447 65),Z4125,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u30 (R u21 Z1456 21) 30),Z2368,Z3418⟩,⟨(R Z721 u94 94),(R u100 Z1800 100),Z2560,Z3666⟩,⟨Z972,(R u37 Z1972 37),Z2797,Z3868⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4026,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1233 u96 96) u120 120),(R u100 Z2266 100),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z491,Z4143,Z491,Z491⟩,(R u30 Z1517 30),Z2385,Z3500⟩,⟨(R u79 Z812 79),(R u100 Z1859 100),(R Z2592 u122 122),Z3722⟩,⟨Z1024,(R u56 Z2021 56),Z2849,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3950,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1073 85),(R u121 Z2100 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z298 u69 69),Z4082,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R Z1336 u94 94) u122 122),Z2330,Z3317⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1692 65) 101),Z2425,Z3568⟩,⟨Z904,(R u101 Z1894 101),(R u100 Z2676 100),Z3783⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1133 21),Z2158,Z3105⟩,⟨⟨Z403,Z4101,Z403,Z403⟩,(R (R u91 Z1391 91) u123 123),Z2352,Z3341⟩,⟨(R u79 Z656 79),Z1757,Z2482,Z3620⟩,⟨Z933,(R u101 Z1936 101),(R u101 (R u85 Z2742 85) 101),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4011 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1190 32),(R Z2220 u123 123),Z3198⟩,⟨⟨(R u12 Z460 12),(R Z4130 u60 60),(R u12 Z460 12),(R u12 Z460 12)⟩,(R u85 Z1493 85),Z2372,Z3432⟩,⟨(R u79 Z754 79),Z1811,(R (R Z2565 u52 52) u58 58),Z3690⟩,⟨Z985,(R u101 Z1986 101),(R Z2802 u120 120),Z3874⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4031 u60 60),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u57 Z1245 57),(R u37 Z2281 37),Z3245⟩,⟨⟨Z503,Z4148,Z503,Z503⟩,(R u32 Z1557 32),Z2394,Z3508⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1864 100),Z2613,Z3746⟩,⟨Z1038,(R u100 Z2042 100),(R Z2853 u120 120),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3954,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),Z2112,(R u121 Z2942 121)⟩,⟨⟨(R u79 Z334 79),Z4086,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1340 u94 94) u122 122),Z2336,Z3321⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1712,Z2429,Z3602⟩,⟨Z921,(R u101 (R Z1904 u69 69) 101),(R u100 Z2683 100),Z3789⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R Z2167 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u1 Z408 1),Z4116,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1424 91),Z2356,Z3359⟩,⟨(R u30 Z690 30),Z1782,Z2486,Z3641⟩,⟨Z946,(R u101 Z1941 101),(R u56 Z2764 56),Z3835⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4015,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u100 Z2251 100),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u12 Z471 12),Z4134,(R u12 Z471 12),(R u12 Z471 12)⟩,(R u32 (R u30 Z1504 30) 32),Z2376,Z3437⟩,⟨(R u79 Z771 79),(R u100 Z1847 100),Z2574,Z3710⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1996 101),(R u56 Z2812 56),Z3878⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4037,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1271 121),Z2299,(R Z3259 u123 123)⟩,⟨⟨(R Z507 u76 76),Z4153,(R Z507 u76 76),(R Z507 u76 76)⟩,(R u91 Z1592 91),Z2409,Z3514⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1868 100),(R (R Z2619 u52 52) u59 59),Z3756⟩,⟨(R u21 Z1044 21),(R u100 Z2050 100),(R u56 Z2875 56),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
