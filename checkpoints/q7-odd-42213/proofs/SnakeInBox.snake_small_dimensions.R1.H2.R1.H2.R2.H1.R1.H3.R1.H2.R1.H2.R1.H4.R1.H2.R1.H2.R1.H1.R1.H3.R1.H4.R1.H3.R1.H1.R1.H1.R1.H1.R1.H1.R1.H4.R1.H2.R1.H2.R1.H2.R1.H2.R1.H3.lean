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
private def s2735175 : Store4 := (node (node (node (node (node (lf 155653) (lf 401425) (lf 139103322218701) (lf 3440961)) (node (lf 11745239183) (lf 17114325167) (lf 6913024071) (lf 3187075)) (node (lf 153933104447496) (lf 1053962173398220994) (lf 679987) (lf 16643981347)) (node (lf 10847144907794593103878) (lf 990910679573217476) (lf 141304157634784) (lf 15772336214))) (node (node (lf 2483101701) (lf 99517816152213) (lf 69825364451415) (lf 3260747)) (node (lf 1204243) (lf 55531042021381) (lf 8121016361) (lf 9664225296)) (node (lf 88521223397525) (lf 1695823) (lf 140754200232120) (lf 136350717116456)) (node (lf 101716168319113) (lf 123709622509781) (lf 3547567) (lf 139653278580836))) (node (node (lf 4764917767) (lf 104465551376534) (lf 17114587343) (lf 3277149)) (node (lf 1946329093) (lf 15503843527) (lf 8389501005) (lf 116558702215196)) (node (lf 15100813469) (lf 16040714383) (lf 141304224768237) (lf 14228676692)) (node (lf 1053944579064430754) (lf 14967087323) (lf 3424537) (lf 1053944579064430754))) (node (node (lf 9740061023700435124228) (lf 1024059) (lf 9445746397716005126304) (lf 3285391)) (node (lf 954848892909928580) (lf 14564335753) (lf 140203773452495) (lf 1335363)) (node (lf 55528894275589) (lf 6107619411) (lf 141304358887647) (lf 16913031292)) (node (lf 11879702671) (lf 68725987057749) (lf 3326251) (lf 11879702671)))) (node (node (node (lf 1106053) (lf 97318457409680) (lf 121510330736797) (lf 3547567)) (node (lf 927837190414786694) (lf 21475344432) (lf 127008828350631) (lf 3391869)) (node (lf 18790645768) (lf 7315529805) (lf 2056371) (lf 17046683683)) (node (lf 11342766215) (lf 990910679573102740) (lf 3219847) (lf 125359358771296))) (node (node (lf 4630814725) (lf 828761849185206420) (lf 15101321435) (lf 3375445)) (node (lf 10134659219) (lf 13758931077) (lf 991273) (lf 125353990062096)) (node (lf 990879889489084556) (lf 6375989319) (lf 8389615675) (lf 13087703092)) (node (lf 828759099802173576) (lf 136904298930391) (lf 3178761) (lf 138553901154406))) (node (node (lf 13355786375) (lf 136901614280873) (lf 1585320401457348688) (lf 3375457)) (node (lf 5704425477) (lf 15503777927) (lf 139104127590605) (lf 126454307012636)) (node (lf 1335331) (lf 6510223437) (lf 140754468946156) (lf 15033983072)) (node (lf 11879686309) (lf 14967070931) (lf 3162395) (lf 11879686309))) (node (node (lf 9731907717) (lf 368669) (lf 8634112179769926238370) (lf 3539313)) (node (lf 1237015) (lf 118760544960648) (lf 1144045712696983758) (lf 14362001443)) (node (lf 125905692598437) (lf 14295916691) (lf 1153061709118554334) (lf 123159530176596)) (node (lf 16040452263) (lf 68725718556749) (lf 3375413) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 1482931) (lf 9298167940976811344028) (lf 3293509)) (node (lf 88520417992845) (lf 680003) (lf 127008761233574) (lf 3383707)) (node (lf 14698127515) (lf 14027432133) (lf 137454121795762) (lf 13087604776)) (node (lf 15503581351) (lf 1540282755446358038) (lf 3293443) (lf 136354475212896))) (node (node (lf 11074117765) (lf 12416606359) (lf 15101321423) (lf 3490133)) (node (lf 14161207443) (lf 125908377247941) (lf 876643) (lf 138548129792016)) (node (lf 14966841499) (lf 14027448519) (lf 17114833147) (lf 125356405981236)) (node (lf 1433773) (lf 16711885013) (lf 3457297) (lf 16912449643))) (node (node (lf 13356032135) (lf 1007675) (lf 141302345490653) (lf 3490145)) (node (lf 99516339626131) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 138548935098396)) (node (lf 811043) (lf 15101206733) (lf 2089087) (lf 15436636262)) (node (lf 15906218125) (lf 16846119067) (lf 3424553) (lf 15906218125))) (node (node (lf 86321394720901) (lf 1564735) (lf 130307497681061) (lf 3252619)) (node (lf 1237139) (lf 12175328519692063703106) (lf 909421) (lf 15301640227)) (node (lf 125906229502117) (lf 8043744303020015894674) (lf 1148555359906676926) (lf 15772319828)) (node (lf 1450033) (lf 139103322218715) (lf 3522869) (lf 1450033)))) (node (node (node (lf 1597587) (lf 1466515) (lf 69825498701915) (lf 3342663)) (node (lf 7674638247921714299016) (lf 1728707) (lf 8121016421) (lf 3539327)) (node (lf 12550627475) (lf 15906480325) (lf 17181909208) (lf 125355600674856)) (node (lf 1384489) (lf 999917878962176150) (lf 3416479) (lf 15301697636))) (node (node (lf 13221798021) (lf 104465954128038) (lf 17114587355) (lf 3424599)) (node (lf 1946329107) (lf 56630687948871) (lf 1925347) (lf 92369446043676)) (node (lf 999903581619568782) (lf 14966972615) (lf 17114816699) (lf 136351522422836)) (node (lf 1433763) (lf 6376104027) (lf 3277079) (lf 138555109113976))) (node (node (lf 2751537159) (lf 16845856923) (lf 141302345441441) (lf 3228009)) (node (lf 117108525670533) (lf 14564335815) (lf 7449927727) (lf 12080021539)) (node (lf 1859747) (lf 1728595) (lf 1720444884831944766) (lf 1925315)) (node (lf 4228243471) (lf 68725987057755) (lf 3162411) (lf 4228243471))) (node (node (lf 112710479093893) (lf 1564859) (lf 125909249589412) (lf 3449251)) (node (lf 14429642887) (lf 1695939) (lf 663601) (lf 876579)) (node (lf 8412490009117514285188) (lf 1531270608053633044) (lf 141304224751841) (lf 123159664394326)) (node (lf 3288703017) (lf 139103053766813) (lf 3326271) (lf 3288703017))))) (node (node (node (node (lf 286725) (lf 97318524493969) (lf 123709890863261) (lf 3473729)) (node (lf 13892722831) (lf 2089151) (lf 7449927751) (lf 3219847)) (node (lf 18790662164) (lf 1679437) (lf 1666398938913718322) (lf 16644333688)) (node (lf 11745435815) (lf 990910679573217428) (lf 3162371) (lf 136353804124246))) (node (node (lf 4630585349) (lf 101716973625493) (lf 69825364418639) (lf 3293515)) (node (lf 1543675923) (lf 11953940561512599404548) (lf 991333) (lf 116557896908816)) (node (lf 121506840682651) (lf 5436465223) (lf 2056315) (lf 138549740404776)) (node (lf 828759099802173604) (lf 14564384981) (lf 3358983) (lf 15435915366))) (node (node (lf 79187223900077411688054791) (lf 12416622761) (lf 9371954918371161194702) (lf 3342685)) (node (lf 3557007381) (lf 13893165191) (lf 8389500973) (lf 117658213859356)) (node (lf 15100813457) (lf 8781650092566125265038) (lf 141304224768221) (lf 14362001475)) (node (lf 1417261) (lf 14832853203) (lf 3473689) (lf 1417261))) (node (node (lf 9731907719) (lf 434221) (lf 9445746397715736690848) (lf 3375473)) (node (lf 954862087519248530) (lf 118761216065732) (lf 140203773452463) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 141304358887615) (lf 17046683715)) (node (lf 16040468655) (lf 53332555767837) (lf 3227955) (lf 16040468655)))) (node (node (node (lf 1204357) (lf 1466419) (lf 139103053717661) (lf 3178821)) (node (lf 10035389073414974177288) (lf 1597507) (lf 131407143297191) (lf 3416479)) (node (lf 1270064576834273307) (lf 6241755205) (lf 1859795) (lf 17046986878)) (node (lf 15503532199) (lf 1761367) (lf 3227907) (lf 126458870415456))) (node (node (lf 10000343173) (lf 99517749035156) (lf 123710025162959) (lf 3391829)) (node (lf 10403094675) (lf 15369674949) (lf 1621361843396968488) (lf 126453501706256)) (node (lf 990878240020267148) (lf 7449731143) (lf 8523833435) (lf 116560312827956)) (node (lf 828759099802157192) (lf 16711885015) (lf 3293449) (lf 139653412798566))) (node (node (lf 11208351879) (lf 136351858458792) (lf 193520556818524) (lf 3408225)) (node (lf 5704687637) (lf 127008023109831) (lf 139104127590573) (lf 10469859356)) (node (lf 303139) (lf 6510223377) (lf 140754468946140) (lf 15301640259)) (node (lf 15906250925) (lf 16846151899) (lf 3178789) (lf 15906250925))) (node (node (lf 11342520453) (lf 1024045) (lf 1876069) (lf 3359091)) (node (lf 5838659603) (lf 118761216065672) (lf 1144045712696983726) (lf 14362632278)) (node (lf 99517145063557) (lf 14698602707) (lf 1153061709118554302) (lf 125358553464916)) (node (lf 16040583343) (lf 105181121531399715726917660) (lf 3391797) (lf 16040583343)))) (node (node (node (lf 1335431) (lf 12550840499) (lf 9298167940976408625308) (lf 3342661)) (node (lf 97317584773263) (lf 811075) (lf 130857387475110) (lf 3408255)) (node (lf 102814874558611) (lf 14832771277) (lf 2039929) (lf 116559507521576)) (node (lf 127005338427527) (lf 1540278906820018198) (lf 3318163) (lf 138553498501216))) (node (node (lf 13221601413) (lf 12819308711) (lf 17114603743) (lf 3539285)) (node (lf 14161240211) (lf 125908377182341) (lf 1007723) (lf 139647641436176)) (node (lf 855771900466610318) (lf 14966989007) (lf 16980599003) (lf 126455917625396)) (node (lf 1417379) (lf 16711950553) (lf 3522833) (lf 16913358972))) (node (node (lf 7305658333200028598407) (lf 4228341811) (lf 141302345490649) (lf 3514795)) (node (lf 117108525670547) (lf 14027382981) (lf 1135037413930401964) (lf 139648446742556)) (node (lf 1351843) (lf 14027432081) (lf 69827243532351) (lf 876611)) (node (lf 1062946280693858444) (lf 9224371956933029675162) (lf 3457321) (lf 1062946280693858444))) (node (node (lf 95118293082253) (lf 8523341883) (lf 130307497435301) (lf 3375481)) (node (lf 14429642899) (lf 1695949) (lf 7449976913) (lf 15302156388)) (node (lf 125905692565637) (lf 1744981) (lf 141304359002361) (lf 136353669906516)) (node (lf 3288719401) (lf 123709890977949) (lf 3277117) (lf 3288719401)))) (node (node (node (lf 873787397950718084) (lf 12550824083) (lf 53332690001999) (lf 3162443)) (node (lf 7674638256168252850316) (lf 1859779) (lf 6913040425) (lf 9663963152)) (node (lf 981886983818403986) (lf 15906611405) (lf 17181909176) (lf 126455112319016)) (node (lf 26940786647049) (lf 972895731106496662) (lf 3449251) (lf 15772450916))) (node (node (lf 7231862348606289805445) (lf 104465954128022) (lf 140202699579599) (lf 3490135)) (node (lf 3556941843) (lf 56630687883271) (lf 2056427) (lf 98966515908636)) (node (lf 999903581619536014) (lf 16040714439) (lf 9372081034554964132026) (lf 138550545711156)) (node (lf 1532079) (lf 6241869907) (lf 3293463) (lf 139654620758136))) (node (node (lf 1140924421) (lf 1126004372998078618) (lf 9445746397716005191888) (lf 3178861)) (node (lf 117110136348821) (lf 14564253833) (lf 8523735119) (lf 12080930868)) (node (lf 1351717) (lf 5839167571) (lf 1720444884026638398) (lf 16643981379)) (node (lf 7449600047) (lf 53332555816989) (lf 3244331) (lf 7449600047))) (node (node (lf 1171471) (lf 17114325179) (lf 1062975421309026468) (lf 3473785)) (node (lf 1761431) (lf 1794255) (lf 1657385143260282928) (lf 1925155)) (node (lf 8412526037914533249156) (lf 1531274456545656852) (lf 141304291885304) (lf 125358687682646)) (node (lf 401453) (lf 123709890928845) (lf 3350935) (lf 401453))))) (node (node (node (node (lf 286727) (lf 97318390276241) (lf 139103322218653) (lf 3506497)) (node (lf 11745222791) (lf 17114325167) (lf 61029808365639) (lf 3277179)) (node (lf 153933104447496) (lf 5436448837) (lf 2056419) (lf 16912449571)) (node (lf 96218610196615) (lf 972894631594852500) (lf 3187075) (lf 138552827412566))) (node (node (lf 1409392645) (lf 101167217918116) (lf 12913288357382577635406) (lf 3342667)) (node (lf 5570224147) (lf 14295867589) (lf 827433) (lf 117657408552976)) (node (lf 720662262378037388) (lf 6376005711) (lf 8523849851) (lf 139649252048936)) (node (lf 792726454291169416) (lf 136903762043093) (lf 3383707) (lf 15772467302))) (node (node (lf 10134560903) (lf 16711622837) (lf 1843297) (lf 3211615)) (node (lf 5704491029) (lf 15503909063) (lf 68726792429645) (lf 123155772080156)) (node (lf 123705863938193) (lf 1712209) (lf 141304224653533) (lf 14362894422)) (node (lf 368677) (lf 16846135515) (lf 3490073) (lf 368677))) (node (node (lf 11342520455) (lf 434205) (lf 9445746396616225063072) (lf 3457393)) (node (lf 954862087049461892) (lf 972891882010476680) (lf 131407143362735) (lf 14227767331)) (node (lf 99517413531813) (lf 14430150867) (lf 140204578824383) (lf 17047249022)) (node (lf 12819226791) (lf 53332555702301) (lf 3277107) (lf 12819226791)))) (node (node (node (lf 1335429) (lf 3557187603) (lf 139103053652125) (lf 3227973)) (node (lf 10035389090457605750796) (lf 565315) (lf 130857387704518) (lf 3441021)) (node (lf 10537361555) (lf 7315497029) (lf 1859763) (lf 98967321215016)) (node (lf 127004935774343) (lf 52232641372183) (lf 3252619) (lf 15033262176))) (node (node (lf 11074084997) (lf 101167217803412) (lf 140202833862871) (lf 3424597)) (node (lf 14161191059) (lf 14295801989) (lf 893035) (lf 9664552976)) (node (lf 990879889489035404) (lf 6375989263) (lf 8523833403) (lf 117659824472116)) (node (lf 385069) (lf 15101272277) (lf 3326217) (lf 16643981419))) (node (node (lf 11208417415) (lf 516155) (lf 193520556818512) (lf 3440993)) (node (lf 46732801187861) (lf 127007486173319) (lf 130307497500845) (lf 15771861020)) (node (lf 319523) (lf 15101206735) (lf 139105000063196) (lf 15302418532)) (node (lf 11611185293) (lf 14967070875) (lf 3309861) (lf 11611185293))) (node (node (lf 11342585993) (lf 1024029) (lf 55531981545509) (lf 3391859)) (node (lf 5838659591) (lf 118761216049288) (lf 1076488969238724782) (lf 15033172003)) (node (lf 125906229469349) (lf 14430134419) (lf 1153061709118423230) (lf 126458065109076)) (node (lf 16040452239) (lf 105181121517887267174711324) (lf 3473717) (lf 16040452239)))) (node (node (node (lf 1597575) (lf 12148170899) (lf 1826911) (lf 3227975)) (node (lf 6493974569610265067656) (lf 1614019) (lf 1071983720075411622) (lf 3441023)) (node (lf 120407060603027) (lf 15906513101) (lf 3080313) (lf 117659019165736)) (node (lf 15503515783) (lf 1540282755446259734) (lf 3326211) (lf 139653010145376))) (node (node (lf 11074183301) (lf 12416508055) (lf 140202699612375) (lf 3359063)) (node (lf 7748434236364146507923) (lf 8412670172895966150788) (lf 1941739) (lf 10469269532)) (node (lf 999887088542466190) (lf 16040730831) (lf 16980598971) (lf 12080472116)) (node (lf 1532077) (lf 1117015867454570708) (lf 3522835) (lf 17046683755))) (node (node (lf 1122313) (lf 16845889723) (lf 141302345490641) (lf 3539297)) (node (lf 117110136283283) (lf 14564253893) (lf 1957999) (lf 11274616867)) (node (lf 1368227) (lf 15101206673) (lf 1720444884832075870) (lf 1925187)) (node (lf 1433647) (lf 1810525) (lf 3506473) (lf 1433647))) (node (node (lf 112710479126669) (lf 8523341871) (lf 129757741859012) (lf 3408249)) (node (lf 14429642899) (lf 1679555) (lf 909393) (lf 15435874339)) (node (lf 125906229436549) (lf 1531274456545771588) (lf 141304359002337) (lf 138552693194836)) (node (lf 3288719377) (lf 139103053766869) (lf 3326269) (lf 3288719377)))) (node (node (node (lf 1089541) (lf 1482805) (lf 69825498701911) (lf 3195211)) (node (lf 7674638256168252850312) (lf 1613893) (lf 991335) (lf 92368640737296)) (node (lf 1286173) (lf 15906480269) (lf 140754200232120) (lf 11275165736)) (node (lf 10920688686960707141640) (lf 999917878962077846) (lf 3482023) (lf 136354743648356))) (node (node (lf 1543577607) (lf 101167016493206) (lf 14967038159) (lf 3539287)) (node (lf 5704425491) (lf 12027736546106338197510) (lf 1941613) (lf 10469531676)) (node (lf 999903581216882830) (lf 13893165199) (lf 2072701) (lf 139650057355316)) (node (lf 1925295) (lf 8255152219) (lf 3375385) (lf 139654889193596))) (node (node (lf 2751537157) (lf 483381) (lf 8302034753247350751392) (lf 3309933)) (node (lf 117110136283269) (lf 14027366537) (lf 8523735087) (lf 548899)) (node (lf 29140078370853) (lf 6107603027) (lf 141304358985967) (lf 16644595832)) (node (lf 11879702695) (lf 68725718605909) (lf 3260715) (lf 11879702695))) (node (node (lf 1216014783430647814) (lf 17114325179) (lf 129757741613220) (lf 3506553)) (node (lf 14429642887) (lf 1794243) (lf 1007699) (lf 1335403)) (node (lf 8412526040113556504708) (lf 117112149942421) (lf 141304291885280) (lf 126458199326806)) (node (lf 3288670225) (lf 139103322218709) (lf 3375425) (lf 3288670225))))) (node (node (node (node (lf 9518817198302440767492) (lf 97318457409704) (lf 139103053717709) (lf 3522881)) (node (lf 13892968591) (lf 516145) (lf 13208364209366475784230) (lf 3342715)) (node (lf 18790662152) (lf 6241787981) (lf 2056403) (lf 16912769148)) (node (lf 127005338443943) (lf 990909030104334484) (lf 3195139) (lf 139652339056726))) (node (node (lf 4630683653) (lf 101167217918100) (lf 123710025195735) (lf 3359055)) (node (lf 82814444134824463330082835) (lf 15369609413) (lf 8120999977) (lf 123154966773776)) (node (lf 990879889489084564) (lf 7449747535) (lf 8389615707) (lf 12080144436)) (node (lf 828755251310133384) (lf 15101272279) (lf 3408135) (lf 136354877866086))) (node (node (lf 11208302727) (lf 16711622825) (lf 53332690051153) (lf 3318163)) (node (lf 3556941829) (lf 14430036103) (lf 110016824868412175078228012) (lf 125354795368476)) (node (lf 123156108116112) (lf 6510223439) (lf 1153060609606910172) (lf 15033172035)) (node (lf 7315234829) (lf 14832853147) (lf 3522841) (lf 7315234829))) (node (node (lf 92918464454789) (lf 1024053) (lf 15504023779) (lf 3482023)) (node (lf 954862087519248516) (lf 114362498449544) (lf 140203773255855) (lf 14228414548)) (node (lf 95119098552453) (lf 14698586323) (lf 140203773386943) (lf 117661971955796)) (node (lf 11745419407) (lf 68725987057693) (lf 3309875) (lf 11745419407)))) (node (node (node (lf 1597573) (lf 11289668610479358230546) (lf 9298167940976811344076) (lf 3260741)) (node (lf 10035389090457605750792) (lf 581699) (lf 130857387704486) (lf 3359103)) (node (lf 12550643867) (lf 7315628109) (lf 1728691) (lf 11274838056)) (node (lf 11745419399) (lf 1540282755446358086) (lf 3260675) (lf 15772418144))) (node (node (lf 13221568645) (lf 12416606375) (lf 15101321431) (lf 3473749)) (node (lf 12013723795) (lf 15369543813) (lf 909419) (lf 136349106503696)) (node (lf 10805797015) (lf 100949364644900102929432590) (lf 114248139091603012690067514) (lf 123157382692916)) (node (lf 10994736881380318609442) (lf 136904298930389) (lf 3211535) (lf 16644923512))) (node (node (lf 13355901063) (lf 483355) (lf 193520556802128) (lf 3473761)) (node (lf 46732801122309) (lf 127008023044231) (lf 139104127393965) (lf 136349911810076)) (node (lf 417827) (lf 14027448465) (lf 140754468831452) (lf 15435874371)) (node (lf 15906218149) (lf 14698569883) (lf 3309863) (lf 15906218149))) (node (node (lf 756683911430455428) (lf 11658900732827557789724) (lf 6778560549) (lf 3506547)) (node (lf 1252047976952643590) (lf 745539) (lf 1144045712696787118) (lf 15033720928)) (node (lf 125905424130181) (lf 14698569875) (lf 1153061708313116862) (lf 14227955796)) (node (lf 8781505959783715618958) (lf 123709890978005) (lf 3506485) (lf 8781505959783715618958)))) (node (node (node (lf 1335443) (lf 1532083) (lf 53332690034775) (lf 3293511)) (node (lf 7674566190327676371080) (lf 1630403) (lf 843877) (lf 3506559)) (node (lf 120409073885339) (lf 14832738501) (lf 141303956054201) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 999917878962176198) (lf 3350935) (lf 126459138850916))) (node (node (lf 13221666949) (lf 12013854871) (lf 14967070935) (lf 3408215)) (node (lf 1220629) (lf 1630279) (lf 1958123) (lf 10940022812)) (node (lf 999903581619568790) (lf 14027448463) (lf 17114816731) (lf 15772057652)) (node (lf 1925293) (lf 1794139) (lf 3211543) (lf 17047576702))) (node (node (lf 1140924423) (lf 12550824091) (lf 141302345490593) (lf 3359079)) (node (lf 99516339626117) (lf 13356277897) (lf 8523735143) (lf 11275624488)) (node (lf 1466531) (lf 1008921229322190992) (lf 1720444884832075838) (lf 1597547)) (node (lf 4228243495) (lf 53332555817045) (lf 3522857) (lf 4228243495))) (node (node (lf 95118293049477) (lf 1432213954964701230) (lf 129757741858980) (lf 3424633)) (node (lf 1237127) (lf 1794253) (lf 909361) (lf 15436374118)) (node (lf 6641602578041397330052) (lf 1531274456545771540) (lf 141304358969569) (lf 139652204838996)) (node (lf 401455) (lf 121510733455517) (lf 3211583) (lf 401455)))) (node (node (node (lf 1409359877) (lf 1387137825643986964) (lf 69825498701903) (lf 3244363)) (node (lf 7674638256168252833928) (lf 55531042086981) (lf 843817) (lf 98965710602256)) (node (lf 6241361941) (lf 8707854109071898083468) (lf 16711876792) (lf 15771959336)) (node (lf 101716168335525) (lf 999917328870719638) (lf 3514795) (lf 138553766936676))) (node (node (lf 4764803079) (lf 104465954029718) (lf 17114587351) (lf 3178845)) (node (lf 46732801122323) (lf 14430101703) (lf 8389501029) (lf 13087506460)) (node (lf 10805813393) (lf 16040845519) (lf 1711436586065690716) (lf 14227767363)) (node (lf 1925307) (lf 6376087635) (lf 3408153) (lf 1925307))) (node (node (lf 2751602697) (lf 483357) (lf 9445746397716005191840) (lf 3342701)) (node (lf 810733704834072708) (lf 14564237449) (lf 69826438291503) (lf 1597475)) (node (lf 55528894308389) (lf 5704933395) (lf 141304358985919) (lf 16912449603)) (node (lf 12819243183) (lf 53332555767885) (lf 3309867) (lf 12819243183))) (node (node (lf 9731956871) (lf 1564847) (lf 1892455) (lf 3539321)) (node (lf 1543675913) (lf 1925339) (lf 1007667) (lf 1925283)) (node (lf 1368103) (lf 121510599237781) (lf 141304291852512) (lf 14362173526)) (node (lf 401449) (lf 123709890928797) (lf 3408193) (lf 401449))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3a297c4b30a5d 0x1b3a3dfc2b90836 0x1f06132854d0816 0x1f0e2e086790c99) (w 0x32c1f081030896 0x1f1e108823a8f8b 0x1f2606b816b0459 0xe423e5c5250ab1)) (q (w 0x13f41ba47cd86b6 0x13f42ac47cf8a7e 0x169431a83948fa3 0x10ec1cb47d38b7a) (w 0x1f5e34886348fab 0x192c3ecc68b0d11 0x1a3edc44b0a7e 0x2223eec05900ba))) (q (q (w 0x143424747df83da 0x1f8e26b85568fc3 0xc023f2c7d70b79 0xe423f3c4310852) (w 0x34c00d47e98a02 0x1fae1c08383006e 0xdda3f6c5070705 0x1a4434747ef86b6)) (q (w 0x8ac0d082268fe3 0x10ac15f839c8343 0x37415683848fe7 0x86410b811a8feb) (w 0x1ce41d8872a8fef 0x1a3c34886728ff3 0x1a4431447fb8a2a 0x18723ffc6350ffb)))) (q (q (q (w 0x14c42a5461d8d06 0x200e34886489003 0x201e22688058d1e 0xd6c1c787ff06f1) (w 0x169433585029013 0x202e2b985188cd7 0x20363ca87930f22 0x8ea407c283047d)) (q (w 0x1a2c31548118506 0x18d240ac64b1027 0x16942f448039006 0x20660c58490902f) (w 0xb14248481b858a 0x207e3298650903b 0xe6a410c44d0c0a 0x19e43164823858a))) (q (q (w 0x209e27e8554904b 0x1522414c2a50701 0xb1c1ce482b8a62 0x5b43cd81c0905b) (w 0x17f2417c15302ca 0x15d440048318d22 0x20d615283889067 0x1f60ec832d00f9)) (q (w 0x1cc22ddc5930b75 0x167c33e48378556 0x188a2cfc6510a2a 0x6bc17885df0c8e) (w 0x20e60c4823c8ca3 0x35441dc215044d 0x20fe1ea854a907b 0x17860d785970bc1))))) (q (q (q (q (w 0x21062f5868b0ce9 0x1f441c748438a2a 0x211e1388288908b 0xc02424c40b0705) (w 0xbaa425c3f70812 0x702426c2e90622 0x1a2c2f5484f8392 0x1c0c3ae801a90a3)) (q (w 0x214e40a844e8ebb 0x6a42ac2c70735 0x62c24948578432 0x216e13d81c090b3) (w 0xdea418c8310d1d 0x194c318485390a6 0x21762b9851a8c63 0x69a42fc2490a35))) (q (q (w 0x153a430c15302aa 0x19e433b4863897a 0x19d2432c6010cef 0x14541bc88679026) (w 0x195a435c35b10d3 0x14ac2ac46578d22 0x21be287823c90db 0xc02438c53307a5)) (q (w 0x14041bc487387f2 0x21de2ef81ae90eb 0xf4a43cc18d0351 0x1f8a43dc36f022a) (w 0x1f441c8487d9062 0x2206108822690ff 0x1cb23f5c84b0fd5 0xf14288484b84ca)))) (q (q (q (w 0x147c122884a9107 0xa9406c8388910b 0xda4180801b0812 0x1b0c3f5c7eb06ce) (w 0x102441a4885910a 0xd1402a82ec910f 0x222e18c84d29113 0x4cc19c83cd0885)) (q (w 0xaac23c43cd8276 0x223e1b38300911b 0xec4448c2450a3d 0x225633c86389127) (w 0x15a244bc38f0d2a 0x19c42c548998a62 0x11e40e784d29137 0x73c0d5489d88ea))) (q (q (w 0x174244fc4d30396 0x226c30f45d18cf2 0x1fda44dc2f1000e 0x8ec09d813d027e) (w 0x228e40f844c9143 0x864288855f0475 0x2296159889c8abf 0x8a2453c6710c3d)) (q (w 0x10741c748a98422 0x4441fc83d29157 0x22be2648474915b 0x1442458c4c908ed) (w 0x21ca10dc21b0a6a 0xdc18f4873881a 0x70400d84cf1167 0x44408780ab0602)))))) (q (q (q (q (q (w 0x22d6439812d0252 0xc0400d853310f5 0x21cc45a807500e2 0x165c2ca487b827e) (w 0x165e10a80b48b2b 0x6ac23c81cb1115 0x222e124816d08ee 0x144245bc0d10035)) (q (w 0x192c22548b9842e 0x18ee329863a9177 0x70241dc0d11075 0x35c44048bd842e) (w 0x1694324844a917f 0x230e1c788c18c6a 0x14fa462c3e106b6 0x14cc28848c78a4a))) (q (q (w 0xf2622183c91193 0x232e1f180cd06ed 0x14d418084cf0381 0x21cc2a7854b0a66) (w 0x233640a844a90e7 0x1cc245dc5991175 0x12f425f847504ce 0x22ec34448cf8a7e)) (q (w 0x146416a83e1119e 0x15bc2b584150a46 0x122c28d8233048a 0xec428c48bb8912) (w 0x91413387f891a3 0x234e28985190a36 0x14e40e048bb9176 0x235e1d8876691ab)))) (q (q (q (w 0xe622e3c5a10b8d 0xd2c22648d9886e 0x237625f853e91b7 0x113a46fc0c50d75) (w 0x209434648e1868a 0x16342c58006904b 0x23963ff88aa91c7 0xdda473c35b06ee)) (q (w 0x17ac315821f0a02 0x23ae087813691d3 0x1cb4476c41d1189 0x146c12282b7058a) (w 0x1cf2469c8d304ce 0x99c28d88d3048a 0x3a408148bb9176 0x23be186853e91a7))) (q (q (w 0x8ea478c1f10511 0x23ce0aa8191117a 0x144247ac2110449 0x23cc10b88f784aa) (w 0x23e60c881550382 0x7022ebc5a10bad 0x16842f848fb830e 0x17c60b888f48b43)) (q (w 0x11e247ec0cb11d1 0x23f41bd815b053a 0x1c3247ec0cb0c56 0x176c0d748ff84ce) (w 0x14fc41283769203 0x241630f82f09207 0x15c2332c6670cc9 0x1e82483c271082a))))) (q (q (q (q (w 0xf4a484c79f0ae6 0x14dc21c890b8222 0x86e1b6821a921b 0x18ac43ac875043d) (w 0xd4113490f8bd6 0x244e065821e9223 0x23d246fc0cb11bd 0x43c12d4915848a)) (q (w 0x246612287c6922f 0xde248dc4cb08ed 0x13fc2ac491d853a 0x248640985be923f) (w 0x2496084892386f2 0x249e2c28583000d 0x24a62cc862b06ed 0x89a495c4a50f3d))) (q (q (w 0xd445b492d816e 0x8441228915044e 0x157c47387bc916f 0xd400d80ad0152) (w 0x122415b8915044e 0xf8c122851b0422 0x55402888b70da2 0x914108892d052e)) (q (w 0x174a497c2c50f0a 0x6742e189318cce 0x16342c587dd0212 0xc0c499c2f10c3e) (w 0x14dc0ff82c10602 0x106c20b87bd0ae2 0xe3c45580eb082a 0x5fc15b82970726)))) (q (q (q (w 0x1c143d987b10916 0x129415149358ebe 0x1c2c185850c16 0x24de011805901d6) (w 0x243c084810307be 0x16942cc85bd11d2 0x24d4487c6350c6e 0x1c140c582330e46)) (q (w 0x24e6065835b0ebe 0x4fc28883cb026d 0x6c368836f022a 0xb0415782650602) (w 0x16fc084805f0d62 0xc641bc862b0b32 0x1e7c23c8477053a 0x8cc117872302be))) (q (q (w 0x55414b818b046a 0xd6c3d9848900a2 0x1cec49c815b0196 0x4561628785125e) (w 0x424081893706f1 0x32c1ad85bd0c52 0x11e43cf493787be 0x24d249cc15b02be)) (q (w 0xd6c45587bd0506 0xadc065818b0e46 0x62c3918939121e 0x32c08a851f05aa) (w 0x1e14244892f0e76 0x4563af8705058a 0xe52487c3e30895 0xa0c2b8492f81d2))))))) (q (q (q (q (q (q (w 0x2b4054855e926b 0x245411380350036 0x24622afc211048a 0x204249cc0e904e2) (w 0x235249dc211048a 0x5542af48d58976 0xdd414e88ce927b 0x1cc2344c62b0d12)) (q (w 0x14fc46784bf054e 0x1f740768042919f 0xddc05e80c9000e 0x233c346859b0c5a) (w 0x169c2ff828903b2 0x177c0d786890b32 0x188c2c685930b16 0xc0418182f10c3e))) (q (q (w 0x105c2b885230a6e 0x98446284150836 0x7fc14182c104d6 0x1cd436c87370e1a) (w 0xa5c0c5893d0e4e 0x1224245805102fe 0xc0e15b83e106b6 0x1cf445b826d0da5)) (q (w 0x1440aa82970606 0x164e49081028607 0x23b418145a786ee 0x53c4894303856e) (w 0x99c18145df8296 0x22dc13686c28607 0x1cb40288155052e 0x45445d830304ce)))) (q (q (q (w 0x55445b4115858a 0x1dea316c6c30607 0x32c47e88e902be 0x1a9443d86c28d13) (w 0x17c1328415068a 0x192c084844b089e 0xb0434485990b7e 0xa5c0c581910e2a)) (q (w 0x32c244805102aa 0x32c15b88e70f02 0x1acc43d86d28d13 0x99420a83450582) (w 0x424225844f00be 0x166439285bf0c96 0xddc315818b0322 0x1a243c387b706b6))) (q (q (w 0x15cc0288155052e 0xd1c19746898196 0x9dc17881db0836 0xf342fb861f00f6) (w 0x162c09f85890b1a 0x9c43ee86b30b0e 0x3a4075805f04ba 0x17fc08181090512)) (q (w 0x1ed422282b70b7e 0x1ee0ff87630e12 0x56c0af84791211 0x106c499432f8a7a) (w 0xcbc489820d071e 0x17ac3158379053a 0x189c31a807b0b32 0x1c940ff89370b4a))))) (q (q (q (q (w 0x1c243b186d30316 0x15cc244817f0f6a 0x1a241eb83df07c6 0x1ee15b80cb06b6) (w 0xa342f485df126d 0xd6c065862906f2 0xcbc1a58060865f 0x1c2c185850b52)) (q (w 0x3ac0768023051a 0x4242ef8379089a 0x17a431486490206 0x22ac31a85a50b7a) (w 0xadc1ad807b083a 0xc0203dc6890196 0x4a41a9832f8222 0x17022f5c13f116a))) (q (q (w 0x189e30085f78cf2 0x17aa33cc2890206 0x1e04050801b00e2 0x170407781028143) (w 0xd1c226864d0b36 0x16dc30f82f1083e 0x161c2c585890b1a 0x17c35280a10fba)) (q (w 0x1dfc065829700b2 0x96a050c7430dd2 0x7042c4c111042e 0x22c448d85410602) (w 0x9c40ad877b08ee 0x174c144819d094a 0x170c2cd859d0c02 0xb0405081090b82)))) (q (q (q (w 0x62c0c8871503fe 0x1ec3c087870d86 0xf541f183df07ae 0x55414b80cb0d12) (w 0x15cc244805102fe 0x1c442b83c880f7 0x1aec34f85eb10f6 0xf8c1a2834b0582)) (q (w 0x1924225844d07aa 0x22ac31a81910b4a 0x1cf439b835b083a 0x111415b82970e5a) (w 0x286244805102aa 0x16de41d88bf0035 0x89c07480b70205 0x17f414482711232))) (q (q (w 0x22ac31a85a50b7a 0x16dc35c86d303fe 0xa5c0c58211048a 0x2840288155056e) (w 0xb1408a857300f6 0x2304455468986b6 0x24e41444857883a 0x22c62de85fd0206)) (q (w 0x1e8245ac35b0b4d 0x24540b888b7894a 0x3a448c82790382 0x62c0c88725116a) (w 0xf8c06288570f6e 0x55415b835b0d12 0x4542b9807b0142 0x24a42ff4689858a)))))) (q (q (q (q (q (w 0x1c5413881ff0512 0x1ec050818b1232 0x45416286890ae6 0xc0245ac0c507c6) (w 0xb6416a82c1063e 0x14cc2a08543039a 0x23e428882250a3e 0x22d41ac8211048a)) (q (w 0x1ec0508489052e 0xb1434485730f02 0x56c0ce48b5822a 0x1c5411281ff0fba) (w 0xd7c0c58211048a 0xddc374874302fe 0xbc430f858d0b16 0x113c20f84190692))) (q (q (w 0x18ac32685d30896 0x170c2cc859b0b3a 0x3a408185bf0b82 0x1d0c03d80a1116a) (w 0x1a242b987870efe 0x3141f18115058a 0x1ec05086890c5a 0x45402882970ae6)) (q (w 0x14c42b5407b858a 0xf8c46688ca8b33 0x17061ad88aa8b3b 0x1e0443982650d85) (w 0x18ae13286d28ba7 0x174c2e087b710e6 0x55415b82970142 0x64412282330b32)))) (q (q (q (w 0x1ec160851b0916 0x28631a82c5022a 0xd6c43988cb0da5 0x16643c387b70e7a) (w 0x5540c882450466 0xf5442b45d38a36 0x12ec3c0854706b6 0x13fc2aa462d896a)) (q (w 0xbc40af83271226 0x1a54305861f0546 0x162c2cd85850b1a 0x11341ef83d70b06) (w 0x1743ee83790c72 0x170420e885701d6 0x1af436586b906b6 0x237c36186bb0d6a))) (q (q (w 0x112c20e884a8b07 0x40c084858307c6 0x914316887311be 0xa5c2e9818b0322) (w 0x146c2458155056e 0xb1408a807b0582 0x192431485e90b7a 0x235a03dc0a10b4a)) (q (w 0x99436040a1858a 0xec43b88873022b 0xa5c28987f90582 0x146c0aa82450a32) (w 0x11d22c1c19100f6 0xd643b585110a82 0x169431a88ab094a 0xd14169844d0c92))))) (q (q (q (q (w 0x15cc3bb841d056e 0xc0415384748b0b 0x1dac28885330a82 0x18d445584a506b2) (w 0xadc14b86490b4a 0x162e2b987770ee2 0x1dc414b887b0229 0x162c226834b0d46)) (q (w 0x1d9c1e4841d0b0a 0x8bc38982c50582 0x1114395818b0322 0x1ddc244805102aa) (w 0x91403d85830ae6 0xe5449c87d0822b 0x107431a868f1156 0x22c408f844a8793))) (q (q (w 0x10741e485a50c92 0x1c4c36081ff0142 0xadc14b818b0b6e 0x15cc3bb805102aa) (w 0x45428f807b0b06 0x5dc01885ea8793 0x11e436086a30996 0x9941a583d508ea)) (q (w 0x1294226844b0ed6 0x1c4c39587710c92 0x176c00e88e28b0b 0x70c10c81af0036) (w 0x9cc13a88f90476 0xd8c07480ed04e2 0x22ac1ca87d106b2 0x16142d286350d1e)))) (q (q (q (w 0xb0416a80a1083a 0xadc14b818b0322 0x1b94244805102aa 0x1ddc3b8876f0e7e) (w 0xf2408a851f0ae6 0x2212050c07b0b06 0x55414b87810582 0xec4162811580a2)) (q (w 0xec405043c9883a 0x150c41483008b0b 0xbb22c5c5110a66 0x1924015844d068a) (w 0xf5415285a50712 0x215c180801b0c6a 0xd641b383691156 0xadc14b871f0b16))) (q (q (w 0x424444844c8b1b 0x16f42038389016e 0x223c2c5459b8c92 0x174e252879a8b6f) (w 0x166c2db84b508ea 0xaac2e985b68b37 0x162a2cdc59b054a 0x22ac1ac85110976)) (q (w 0x16342cd85a50c6a 0x8bc16282c1022a 0xa5c0c585850a3e 0x12240288155056e) (w 0x4562c180a10792 0xb041d887eb0c55 0xa5c08a873d0f6e 0x160c2b9805102aa)))))))) (q (q (q (q (q (q (q (w 0x28605088930142 0x11e208ac3b10a3d 0x9b43ba43c98566 0x160e050807b1126) (w 0xa5c2c183030d81 0xc0e03d889300a2 0x1cac05082670ee9 0x42203dc07b0606)) (q (w 0xec43f54583818e 0x16160288155052e 0x11322c5c6810b91 0x1b422c6c3951006) (w 0x1ec160858504ca 0x11322cdc0a10f66 0x107439245a58c96 0x86428845b78e2a))) (q (q (w 0x43405a45c986d2 0xda410c80d30ba7 0x17ae13686ba8bb7 0xb0418187370b0a) (w 0x1cea03dc26700f6 0x284181807b0b36 0x2861b2839880f7 0x1442181c3d50a7d)) (q (w 0x191212bc25904ae 0x96621282f10c3a 0xe4a044c1e70111 0x2c41b841e781d2) (w 0x16161338792884b 0x166428c83b30e5e 0x1ec2458233048a 0xecc28c448b8a36)))) (q (q (q (w 0x122c2cdc7950b33 0x91428d448b80f6 0x4dc19e832e8c3b 0xcbe14b87e70276) (w 0x1ef230fc42f08b9 0x1ec3ca857904ce 0xc6423b462b8916 0x224439e462d88f2)) (q (w 0x1ec3ca83b30c56 0x18d641283748c57 0x18e62bb85730b09 0x191603d848b0c56) (w 0x554322855f0e5d 0x15dc2448051052e 0x122603d848b0c56 0x4f2245c3650709))) (q (q (w 0x157e13c80f10232 0x12e43ac84250a21 0x272212c4bb05fe 0x135c2aa462b8102) (w 0x1a2623384908c8b 0x2452365c4e30381 0xe5a3eec2111222 0xe6a3f5c36b084e)) (q (w 0x212e07a882586da 0x21ce3e687ff06ed 0x147a080c5c70201 0x14411e487b8766) (w 0xcec2774885809e 0x223e233848e9113 0x22c6200835108c9 0x1a3a40bc8170d1d))))) (q (q (q (q (w 0x1cdc3f3468f8ffa 0xfcc22f47e78e52 0xadc24a47fd884e 0x64411c48b589aa) (w 0x23163eb86729177 0x49a050c3a10141 0x15243d943a1821e 0x213e0ef884e919b)) (q (w 0x892467c0490921 0x143411448d78a1a 0x16562ca800691cf 0x4ea474c42d0739) (w 0x1fc04e48f98102 0x216e140885a91fb 0x8e2488c1750451 0xa042b5892183d2))) (q (q (w 0x79411e49298a62 0x156a0f2c2110f8e 0xb2417548319062 0x181e30486069267) (w 0xd0a49bc2710471 0x2b428849398106 0x24fe0268238927b 0x21ca4a0c3fd0705)) (q (w 0x14942ab487386b6 0x145443282889287 0x1ea413686c890cb 0xbc4453860c928b) (w 0x7340bc460d8546 0xd043ef48a78062 0x22602580888fbf 0x14ea453c153114d)))) (q (q (q (w 0x12dc274453b8976 0xb4614b82d089d3 0x13aa276c4b709d9 0xa6c23444eb896e) (w 0xdc614c837088d3 0x1fca15ac2950569 0x5540cb47f3874e 0x13be25b84ee832f)) (q (w 0x134a268c4b509a1 0x54c0bc44d3896a 0x5de0a9817682f3 0x5f20bdc15302f5) (w 0x54c427417d82a6 0x222625b8888909f 0x602263c4ad098d 0x53c1074181829a))) (q (q (w 0xa8e14682a2841f 0x58a15ec28f0579 0x19443c41638296 0x1f7612287dc90f3) (w 0x227a4a3c2470a3d 0x504197489f896a 0x16462c88006865f 0x1a2c3c587000d)) (q (w 0x168c02140078b1e 0x29e2da80a68087 0x6ba2c7c5d9035d 0x178c10741af8bba) (w 0x16d62f2820e8b47 0xbc2107c5e7041d 0x188417845d98c36 0x178e31182f08bbb)))))) (q (q (q (q (q (w 0x140a178c62505e1 0x19bc28145e58cda 0x179e342852e8a07 0x10a297c6870a5d) (w 0x1a2c2f240438d22 0x16c633385b08bcb 0x16ca2e2c6530b89 0x182405345b38c12)) (q (w 0x163e340858e814f 0x161a2ecc6810bb1 0x19c430a45878d06 0x185633886588c13) (w 0x183a2d1c6710b45 0x1984003460f8cc2 0x6be33081ae800f 0x16aa2eec6610bb9))) (q (q (w 0x191c30845ab8c8e 0x185e32386168c23 0x178a2c8c6470b21 0x17ec2fc45e38c8e) (w 0x16b62fd85ac8bf3 0x6a2fac5fb0be9 0xbe400d45fb8eb2 0xa6614c801a85f3)) (q (w 0x6a14ac2950035 0x1d5c00d461b8dbe 0xa2e145801a8c43 0x6a14bc2970035) (w 0xbd400d429b8536 0xbf617e801a85eb 0x6a311c7110035 0x1d0400d46258e9a)))) (q (q (q (w 0x194e3b0801a8c8f 0x6a32cc7650035 0x1d4400d46618e8a 0x19b63a4801a8ccf) (w 0x6a337c7290035 0x64180401b8d7e 0x19c637183008033 0xc02007c00f0601)) (q (w 0x1bfc3384015802a 0x17ee37f85fa8603 0x186a234c15908d1 0x1bf4310461b8292) (w 0xa2e370828a8c43 0x188a14dc1590535 0x1bcc31246238dae 0x191e37386468c4b))) (q (q (w 0x1962329c7070ca5 0x1bac33046598e16 0x199e37b86668cc3 0x19ba336c6ef0cd9) (w 0x1adc00d466f8db6 0x19c6479823e8037 0xe241b482ad0531 0x1b42340c3fd0706)) (q (w 0x1d72341c26504ce 0x1ebc00780150032 0x1a1e283854a8d0b 0x822345c3fd0706) (w 0x1424113469183be 0x5b410a82288d7f 0x1b8e42d823a8dbf 0x1cc237ec16b0451))))) (q (q (q (q (w 0x128c3d046ff8946 0x1ca6251879e8e23 0x17aa3a0c4a30ed5 0xd411245eb84ce) (w 0x1d26453812c8e8b 0x1d361af835d1135 0x15b23a8c1cf09a1 0x106443647578a62)) (q (w 0xd1c1a482f08eb3 0x1d96283839a8ec3 0x3ba436c0c10211 0x245a2dcc0070b72) (w 0xdac45648f38426 0x19a2456c533086e 0x197426346698b8e 0x2014225465d8bc6))) (q (q (w 0xf5c20c87591293 0x12a4252879c9297 0xf5c20c844a929b 0x254621f8756929f) (w 0x17ca4a9c5350a95 0xe0a2f9c26f035e 0x255e06d89558746 0xe624acc43f072d)) (q (w 0x10fc1d1895b81f6 0xb0c172495d86ca 0x258606d838292bf 0xc6c2a549638816) (w 0x1f5615f87d492cb 0xe0a4b3c4071051 0x10dc342496981ba 0x2e42c8496b887a)))) (q (q (q (w 0x25be1a3844e92db 0x1edc00780150cb1 0x1c4034809e92e3 0x23f603188fc92e7) (w 0x1a4007834f013d 0xd24227406980e2 0x20b607c882c92eb 0x14fa4bbc3e1089d)) (q (w 0x3e442a49798966 0x25ee21e839c90ab 0x23f64b988fd0eb9 0x1d724b9c26d0d9d) (w 0x255a07cc0f301f2 0xa341ba495786ca 0x844115497d8522 0x2606162839692ff))) (q (q (w 0x260e1b283a30731 0x24024c2c2830ead 0x25e2129c2530b46 0x32408445a3895a) (w 0xa7c3a6497980ba 0x261e4be837706f6 0x1ef2021c0430b79 0x2e41f64989887e)) (q (w 0x17744718641017a 0x14242a5498b920a 0x12bc2aa498d8456 0x14b42ac498f8966) (w 0xb14246499184e6 0x113419385549327 0xe414a4327883e 0x2f40528376932b))))))) (q (q (q (q (q (q (w 0x6400a8624932f 0xe8c4114999801e 0x1714081499b86ca 0x1d263a4897e933b) (w 0x26524cfc2710ab1 0x14b42ab499582a6 0x268e00c82969343 0xc2618283090f9d)) (q (w 0x7e60f981f910ed 0x6400780150cc1 0x4fc47e49a58f02 0x269e13c81c091fb) (w 0x156a4d4c6270211 0x20c414449ab8fe2 0x10341fc86849063 0x26be2e38978935b))) (q (q (w 0xe724d8c5350a99 0x260207cc0f912d6 0x15524c0c3a306ca 0x25243e549b389aa) (w 0x23d43ee81789293 0x26a414449b5848a 0x26de00a89949353 0x26e620f84190bc5)) (q (w 0x25c63db801912e1 0x1dda4d5c9ab0c91 0xe941c149bb887e 0x3ec40849bd86ca) (w 0x27062b9882a937f 0x26fa4e1c211137d 0xf8422549bf848a 0x55c0a98224938b)))) (q (q (q (w 0x27263e1844c938f 0x272e1cf850b0921 0x268e15f82c71345 0x49611588a70249) (w 0x1fd24e6c0d5052d 0xaa417647f586ca 0xafc21e83968553 0x213415a82e8939f)) (q (w 0x11a625c8468909b 0x2746175802f05c5 0x25324e9c2b505c5 0x3541c249d5848a) (w 0x205640a837693af 0x275428f49d98896 0x89a4eac94d0756 0x73c2a647458e8a))) (q (q (w 0x27760f584ec93b7 0x27024efc7571132 0x91428e496592ca 0x149443e82889383) (w 0x112c402855490fb 0x27862928554900b 0x89a45dc27f1175 0x12943bd49e381b6)) (q (w 0x73c48a49d593aa 0x15cc29889b50a92 0x279e19a84ee93cb 0x112a4f4c2430e31) (w 0x167c22749eb8b3e 0x25f439f49ed868a 0x131414f87ce93df 0x1452262c7d91026))))) (q (q (q (q (w 0xdea3e7c8130cea 0x123a4f8c2a10192 0x12262a8848d0912 0x10424f9c0b106e1) (w 0x5e2208c41305ee 0xd3423141798556 0x1472231c4310827 0x15dc28e49f58af2)) (q (w 0x27e619c82d093ef 0xe224fdc2c51095 0x11c46749fd87fa 0x27fe20586b8919f) (w 0x280622588030721 0x188a501c4a30e31 0x135c2ad4a058092 0x282620a882c940f))) (q (q (w 0x11e20bcc2ad02f1 0x182c15148e791ce 0x14b43284a0b924e 0x156c2ac832b09ba) (w 0x28363eb87f1071e 0x1ee246807b091d 0x2482507c46708e9 0x3dc311492183d6)) (q (w 0xd941cd4a1181e2 0x285606886229427 0xec40bcc1790711 0x37406a8622942f) (w 0x286e0ca86889433 0x24fe108893f1231 0x1ea50ec04d032d 0x136c2aa4a1f88ce)))) (q (q (q (w 0x288e1b283809443 0xe02512c3ab0a3d 0x5e2513c3ad0556 0x35c4884179875a) (w 0x28a607b823c9223 0x155a50ac0d71429 0xdda3fdc5250ff6 0x14521dfc3b9077e)) (q (w 0x128c3a548c5918a 0xa4406588689457 0x119c2884869851a 0x26764ce85ee945b) (w 0x28be1c080370705 0x25f2518c5c70205 0xf8c1bd497d87c2 0x135450f4a33818a))) (q (q (w 0x28de20e890e946b 0x25f251cc1ed0275 0x19cc28a497d8f9e 0x28f615683889477) (w 0x6bc2f34a3f81b2 0x179e1aa845c835f 0x1232520c8c50725 0x22aa521c4e10582)) (q (w 0xa4414788c5918a 0x291e1558384948b 0xe1a524c1cf02ed 0xb141744a4b88e6) (w 0x293e205854c949b 0x28f24e9c9d113a5 0xe941cc4a3d8816 0x294e2b9875694a3)))))) (q (q (q (q (q (w 0xc5e1c183170709 0xe6252ac5770a31 0x215252bc397009e 0x134252cc3a506ca) (w 0xe9452b4a5b8632 0x50422f4a5786ca 0xa44065837894bb 0x10c422d4a5f851a)) (q (w 0x15a44ee856c94c3 0x15b615584748ad3 0x27761b283a312cd 0xb24233818d0921) (w 0x10bc1d3882c94c7 0x299e1a8845c94cb 0x27be1ea83ff13dd 0x2492534c0b710d5))) (q (q (w 0x1af435080c500be 0xa3414881410286 0x29ae33e8514924b 0xe0a536c2ab0711) (w 0x7442694a6f86d2 0x29ce233847894e3 0x1172518ca310c79 0x141c2a34a758862)) (q (w 0x29de18883150702 0x13ea53cc3ab0a39 0x201c2ad4a7b8cca 0x29fe15582e294fb) (w 0x69a540c33305c9 0xb242464a83831a 0x288e1558a22950b 0xe6246cc36b11b1)))) (q (q (q (w 0x292423a4a8786d6 0x2a262858a4988f2 0x902545c18b034d 0x216c3384a8d8506) (w 0x1472547c7550dc2 0xa0c11c451d8ae6 0x2a4e1fe83809523 0x5da54ac18b0479)) (q (w 0x8641454a97839a 0x20640b782410592 0x73c547824b033e 0x2a3e233847908ea) (w 0x99c13181d5035d 0x85c2f281c104a2 0xa443aa86e10416 0xbbc14987530dba))) (q (q (w 0x9040cf824a835f 0x11d40e781af0476 0x121a0d7c21d08f2 0x15c412084d502fe) (w 0xa4c14785050a1a 0xa0c547874f035e 0x87445587630556 0xe4c1c7841501d2)) (q (w 0x6be3a1828f0522 0x6bc149c3ad0e8d 0x19d4434873f0a26 0x145433987d70cae) (w 0xa4c39f41af9456 0x2dc3b18379083a 0x90c0b688a91022 0x128424c870f0e96))))) (q (q (q (q (w 0x1f5c1c9838f01d2 0x145433a86731026 0x1d0c1468291051e 0xa4e0d787270422) (w 0x7f409680730d41 0x1af4432881313de 0x145405b80c50cea 0xeb439f886b124a)) (q (w 0x1c3c52281c10e8e 0x90c138827f04f2 0x1d54370823d0482 0x1c9c1088743051a) (w 0x702177c0e9035e 0x434087828b00ee 0x204c4f78127025a 0x2dc06286750d7a))) (q (q (w 0xed443589250a2a 0xa343aa86e10e7e 0x1d1a03bc7430a26 0x1c3c03b83ad118a) (w 0xbbc0c58191032a 0x1d3c3a18291051e 0x46412d42ef8526 0x5d40e088d50516)) (q (w 0x1b84233888d02e2 0x46614182110eaa 0x1dc08c84a70e95 0x90c0c881950e1e) (w 0x1d8c141823b151a 0x1c9c10880e905de 0x2904149874f035e 0x1de3a18291051e)))) (q (q (q (w 0x5b445441198746 0x128438741af8486 0x2dc4348727035e 0x145433a881306f2) (w 0xa4408c873f051a 0xa4c24c874a8527 0xbbe12188808527 0x21a439384a70e1e)) (q (w 0x19d44098379016e 0x1cfc148828d0a2a 0x44c12d44a78232 0x5d40e0828b0a6a) (w 0x22044bf823302e2 0x25f40c881950ebe 0xe9c16287470922 0x1d3c253874b08ce))) (q (q (w 0x2dc06286bd0526 0x19d4108881306f2 0x1cfc43485150e4e 0x1d5437080770232) (w 0x69a03bc28d0522 0x64323411380d6 0x4663b88015001e 0x13ba13ec27d11e5)) (q (w 0x84c112429383c6 0xd6c52044a782da 0xc3c1dc82f08d43 0x1b861d785188773) (w 0x1d561f085250fb5 0x20623edc03902ed 0xd3c49c48a988ce 0xf842928804918b))))))))) (q (q (q (q (q (q (q (q (w 0x24964d881c091e7 0x2fe05f80cf0b29 0x33e1a683510029 0x19c0b382050349) (w 0x20a61fd882880cf 0x24e60f6834109d9 0x21fa4bec3230579 0xadc1ca487f883a)) (q (w 0x2a407b861a9363 0x1f741228211044e 0x11a412a893c93df 0x6240c581c10c36) (w 0x84437d814902ca 0x27d61d989f4927b 0x27da4d3c171134d 0xeac37449f78766))) (q (q (w 0x24f60b6893c9457 0x7f602f81fd1351 0x89437d8149134d 0x246412281e50422) (w 0x129437849a793de 0x8f449e86d5134e 0x84411387dd044a 0x27bc48c824503ca)) (q (w 0x1bf606e86fc927b 0x1fd241cc0fd1071 0x11a447b47f58746 0x5240b2816d0382) (w 0x79405682250df6 0x84411e818b0f8e 0x1d1430d48f78486 0x84411e818911ee)))) (q (q (q (w 0x171453548f78486 0x26a607489a78206 0x2dc49e870111ee 0x60c13f823e91ef) (w 0x23de47b82ee93df 0x1c02447c191111d 0x23dc36a893d0952 0x24f607d839e91ef)) (q (w 0x209c1c84a41882a 0x291602f8108904f 0x8a2535c00f0c35 0x6430d4a8f8a1e) (w 0x246a54cc00f002a 0xe8c5234a9b82e2 0x142c4464a9d86ca 0x2a862338992953f))) (q (q (w 0x2a8e2b88507073d 0x1bec21b843d1531 0x191451a86f49533 0x10742aa4aa58aaa) (w 0xf843f74aa78a4a 0x2aa61d383988fdf 0x2aae47b82670db1 0x79a556c2ab070d)) (q (w 0x2abe1ac81e7856e 0x11d2558c31505d9 0x210c2ef4ab3862a 0x1b6255bc701156b) (w 0x87a55ac8f7156a 0x1342420c5151082 0x25d255cc31d03a2 0x53c420497587be))))) (q (q (q (q (w 0x210647b86d90296 0x146a55acab50e01 0x20fc1bb4abb848e 0x17bc33586310a46) (w 0x53c06585df0bd2 0x2aac382835b02a2 0x1b6255ec8f70db2 0xb9a2efc8f70bbe)) (q (w 0x6444f380cb123a 0x15437a8a1f0d12 0x67415b849f0de2 0x24c431885c1094a) (w 0x17a42f685ef0fae 0x52c0a681ff0bbe 0x1c2447b86d906b6 0x1842d68760957f))) (q (q (w 0x14ac08488db089a 0x17bc33585c5103e 0x53c065821f0bd2 0x5440a580050006) (w 0x1b641ad86f90dba 0x2afc384841d11ee 0x1c142b985790dda 0xe55a8abd1556)) (q (w 0x1b94002c5790dc1 0x16b655587050006 0x1b8600188d10dc9 0x22aa55ac507070d) (w 0xec43724abd856e 0x7fc0ce4abf8006 0x87c1c886d501fe 0x1fc455284fd128e)))) (q (q (q (w 0x19242eb85a10fae 0x52c0a7814d0caa 0x1c2420e88f70db2 0x2aac38286e10ae6) (w 0x175e55f85ad0dda 0xbb44a3802b1511 0xf5415583890702 0x175c226844b068a)) (q (w 0x107400186e511ee 0x1c1437085730e12 0x2afc2d686ed1556 0x175e4a386d48b5b) (w 0x2afc2d686f1094a 0x1b861418a528b5b 0x1192315c2030c55 0x128c3784aa58666))) (q (q (w 0x2b0620e844a957f 0x53c1b0852b0bc9 0xc1c1f64ac382a2 0xd641d68940958b) (w 0x1c1400186e5158f 0x127437a4ac99556 0x134425486d51152 0xadc527831d03a2)) (q (w 0x2b242f2838f0a46 0x19cc3eb867502a2 0x1b942058141025a 0x2dc55587050006) (w 0x30c35a814f0a2a 0x1c0447b86d91082 0x3dc09d4ac98b5a 0x1a6c03880810c36)))))) (q (q (q (q (q (w 0x7440e0820104fe 0x148c2a98a4f10ca 0x43409686fb0292 0x102c0a08127021e) (w 0x52620a8841016e 0x5440a48ac70cd5 0x1c1400186e50ce6 0x53c28a80b71556)) (q (w 0x1b6442080c30d6a 0x2b242d6870111ee 0x207c56081498dda 0x16b438085150cfa) (w 0xc8c27e88aa82a3 0x18fc2ec8553864e 0x207c2268ac5060e 0x19f456187d70fe2))) (q (q (w 0x145406186750ce6 0x1be436e841d1082 0x23dc36c80031556 0x5240a885ad0e02) (w 0x16b442187008293 0xb241608a6a82a3 0x2ab4454836706d2 0x176637d849d0dea)) (q (w 0x113231fc217122d 0x13242ec469b868a 0x102c25486d5157e 0x2dc06186b5149e) (w 0x1c242988151043e 0x1b940a5814f0292 0x1c0455587050006 0xe47b86d90b5a)))) (q (q (q (w 0x5261ca88b5104d 0x260a0a7c0031455 0x1ba44ee80fb1532 0x54655587050006) (w 0x212c17482af0c35 0x15437a82c51436 0x53c0ce86f1093e 0x52c0a681ff094a)) (q (w 0x17b449880030dd2 0xc37483ab0bae 0x5442ef86e48007 0x119c40d40038006) (w 0x53629a88b88297 0x2ada0a7c36512a9 0xe47b86d90006 0xe00181510dc9))) (q (q (w 0x24fa0a8c31d14e1 0xd9452845ad848a 0x17661d18a228baf 0xee22efc31314ed) (w 0xeb434043b9895a 0x13161f484c48bdb 0x197230dc53112c9 0x2c073465d895a)) (q (w 0x15cc30d40e381c6 0xc261f4830881cf 0x186e390806d0d5d 0x1a0639080650eb9) (w 0xbc235ac0a91049 0x25b236ac3d707be 0x292a36cc0030182 0x152c2a7898d0a0e))))) (q (q (q (q (w 0x1b9606d840b0dbb 0xe1a374c019136d 0x153c28381cf14b6 0x102c06d854b131a) (w 0x1bc655c812c8ddb 0x58410f46f58a9e 0x1bee0018a0a8df3 0x1f32380c3f90a95)) (q (w 0x1c2608187058fca 0x14423f2c79b1331 0x3ac1c8481b8a62 0x3ac15c889a904b) (w 0x210600187cd071e 0xe0a421c0dd1399 0x226e421838705aa 0xdd245ac36b073d))) (q (q (w 0x1f6440983e911de 0x23de2ae851091df 0x1b2a498c4e30ae1 0x117a365c495096e) (w 0x15cc44c493f954a 0x2556202854c9133 0x19124b2c4fd1441 0x1441ce4807900e)) (q (w 0xb143f5496d809a 0x14ac21085548fd7 0x266630c82bc931b 0xc21084230ca1) (w 0x27362ba8984936f 0x112a505c50b070d 0x249a183c44d060e 0xc00349278006)))) (q (q (q (w 0x161e0018586800f 0x16523a6c0030e99 0xc47145958006 0x1646001859091c7) (w 0x178243bc00310ed 0xc48045e18006 0x163e001858e9203 0x16e24c3c003130d)) (q (w 0xc32845b98006 0x94e00182528ca3 0x17ca0fcc00303f1 0xc4c545f38006) (w 0x28360018a0c9317 0x1902001c003017d 0x62c24740bf8bba 0x60c0e04a2188ce))) (q (q (w 0x288e2848535047a 0x16a603089270b51 0x57e10f86f902be 0x840b185910b99) (w 0x32c489815f0336 0x105c1eb89d882bf 0x3c00a866c8337 0xbc2493c78f0032)) (q (w 0x3d41cc4a2b8b2a 0xc4c1724a4b86da 0xa9418b8a2f0056 0x6a401681a294a3) (w 0x29c60e8812c94d7 0x23d247dc15511f5 0xb3c2484a778486 0x105c4824a99831a))))))) (q (q (q (q (q (q (w 0x60c45e4aa58836 0x91c11f823b117b 0x8fc45e86e29557 0x22f642d85708dc7) (w 0x2ade18d831508b9 0x1bf255cc02b05c9 0x12d42b646fd8486 0x2b42fd456d8972)) (q (w 0x12ec3a282270a22 0x182415e45fb8972 0x130c32842bd920a 0x8e450e823a8987) (w 0x2876065886a8c13 0x266255fc5950771 0xadc49749998b2a 0x2b0e24a892f8482))) (q (q (w 0x1f6e23b87db08e9 0x2b1601b80ab052d 0x6f43cd882f08ed 0x6fe25c84b5037e) (w 0x2112417c86f0731 0x2aa2422c7d70fe2 0x84411c4aa98a1e 0x2b262b98aba958f)) (q (w 0x109610884250479 0x2b2e12e82630bc1 0x3ec1ce4acd8daa 0x2b461358650959f) (w 0x2192569c199040d 0x99c4664ad583e2 0x1e02466c4b50976 0x12d423b4a1d943a)))) (q (q (q (w 0x233439b4ad78972 0xecc3c748cd8c3a 0x65c24b81be95b3 0x109428883710022) (w 0xbfc0de84bb0422 0x15e43c7807b0f4a 0x6f625c84b7119a 0x1fc448984ff0c89)) (q (w 0xde431986290b42 0x11d456b829d02b6 0x1cdc06584970f36 0x4543b8835b037a) (w 0x1e9425a838b083a 0x1edc25c84b700f6 0x23342bc878f0ae6 0x6f45128780837b))) (q (q (w 0x91c24f871e837b 0x1e3c03d87a5037a 0x233425c84b70af2 0x2334222857d037b) (w 0x34441c8370884b 0x144411385fb022a 0x6dc2358211136a 0x1b3425c82ff0976)) (q (w 0x6de0de87b304da 0x192c14489071389 0xdd431988130c0e 0xf841d5878106b6) (w 0xa740ff81150ee2 0x1e6c0df84750e3e 0x1ecc25a84bb036e 0x147c25c84b7037a))))) (q (q (q (q (w 0x6de46685770f1e 0x6dc17fc2670e6d 0x2b6421281bd0f66 0x1ecc17f82450a3e) (w 0x225c32241b7837a 0xbfe13989a0837b 0x16e2212c3a70c3d 0x3b42ca44bb932e)) (q (w 0x12a438f45fb81d6 0x1e9230fc1b70f5e 0x12e425b849d1326 0x113225bc1b70f5e) (w 0xa7443546cd8ec2 0x1e060fb88768e3f 0x12dc3b8829d1439 0x6fc2b684750e6e))) (q (q (w 0x2820dfc4a30f36 0x9cc43b40a181f6 0x12d40df44b784ea 0x6dc3d7861f0972) (w 0x6fe1ad88ee836f 0x1b5225ac2d708f9 0x8642e944b9868e 0x187e1a282e48adb)) (q (w 0x1cde06b80d10c49 0xe4a219c4331399 0x1dc62fd85950576 0xfaa3c7ca8d0da5) (w 0xe3a2eec5dd0c82 0x10143a4479b92fa 0x1e9601f81068e93 0x1bea3d7c5fb0da9)))) (q (q (q (w 0x1ede07587b3851a 0x1bea41cc30b0df5 0x8c08448978046 0xca4011860c919b) (w 0x1f341df8393020a 0xd6c1bb83790616 0x241e408873c91df 0x264e39784330e79)) (q (w 0x164410749a18e76 0x2736191844c841f 0x1c8a50ec059020d 0x24e42b84ad784ce) (w 0x2b6e1418ad98276 0x8ea56ec1950921 0x19aa56fc523133e 0xbc2570c4b30962))) (q (q (w 0x156c2ac832b0a56 0x2b9603f805295c7 0xfac320860f0545 0xc3c263460f8616) (w 0xddc41c83788c83 0xef4128852e9073 0xc60188a9684a3 0x55411c43bd88f6)) (q (w 0x18442e6452f82ae 0x141423a45cd8546 0x2a5e26581768c23 0x22920e0c1b70381) (w 0x6dc33848a5836e 0x222e0db888a8ce3 0xcba44ec1b71139 0x6dc427432f836e)))))) (q (q (q (q (q (w 0x216e0db885a909f 0x52007c1b7001d 0x6dc00c4015836e 0x1a60db80688033) (w 0x33a4d1c1b71345 0x6dc49240cf836e 0x1ba60db86e8924b 0x22f2555c1b71555)) (q (w 0x6dc47d48bd836e 0x1b8e0db86e291f7 0x113a0dbc1b71445 0x3c3374a23860a) (w 0x2ba607b823e95cf 0x153418e8a7109a1 0x194a18ec531025a 0x33c0078aeb8032))) (q (q (w 0x199a576c351069a 0x2bbe0078019002a 0x2b9a578c2b70725 0x8a2573c019002a) (w 0x1b8a579c15702a6 0x6431146e38506 0xfc1c94af5801e 0x239e0b688e695ef)) (q (w 0x2bae007801515d5 0x2be612e826310ed 0x1ae257dc0cb0e75 0x32c3974afd84da) (w 0x2c06065873095ff 0x1534039807509a1 0xa144984b03825a 0x2c1613186509263)))) (q (q (q (w 0x1a82583c16d14e5 0x3a44084b0981d2 0x2c36038812c9617 0x49c039810f0381) (w 0x5b453b4127825a 0x9fc13c81c0961f 0x187a589c5f11623 0x187e084844d00aa)) (q (w 0x232a58ac20b1519 0x944335486790ce 0x87c37c859508da 0x214029425186f2) (w 0x29c42a64085830a 0x6400a801a830b 0x1d4096446d801e 0x29c618a82e69197))) (q (q (w 0x249a58bc2190cdd 0x20e258cc4390882 0xddc10f82510052 0x1434120425186f2) (w 0x2bd600a8af49637 0x70258ec2111529 0x143440c43a18742 0xc8c1784b1f952a)) (q (w 0x11344a783070bf6 0x2c86147841d0192 0x8e2591c8190ccd 0x6245744b258316) (w 0x2c9e12d81c095d3 0x2ca607880f70cd9 0x2cae05e80c90b29 0x1b22591c29b1645))))) (q (q (q (q (w 0x13742ab4b2d9032 0x29dc0b28b10965f 0x23362e388cc9663 0x2cce45488891441) (w 0x23ae58888eb0381 0x143412081851621 0x9fc51c41858a0a 0x28e640c848f1112)) (q (w 0x58e10f81c502c5 0x2cd607b80f10eb9 0x1b3a59bc889091d 0xa741734b39818a) (w 0x2cf607685909677 0x1f8411f81eb1111 0x62c58fcb1f152a 0x1f34590838e967f))) (q (q (w 0x2c861ad863b103e 0x20525a0c30b0bb9 0x20561ad8a3707c6 0x200e3e6880311b5) (w 0x187251bc5731001 0x1e725a1cb0f1212 0x28d43994b45961e 0x246a51ac6450aaa)) (q (w 0xfcc3424b4782d2 0x2d2e3eb8af09693 0x9f60e088d504f9 0x17725a6c4310d09) (w 0x81404e45dd853e 0x10e43424b4f8382 0x2d4e10086ae96a3 0x7025aac4cb0381)))) (q (q (q (w 0x77425388d71236 0x134a0eec1a70356 0x129e23c84770632 0xbb25abc8e31549) (w 0x21341798331056a 0x1b2440a878a909b 0x5b443081dc96b3 0x406080863c83bb)) (q (w 0xb9a541c0651505 0xa4c4f382f3056a 0x21e4164849303c6 0x217a15ac065031a) (w 0x5940e0485f8ae6 0x84e113822d0426 0x106c1a382b90b19 0x2d6e1f085a68b1b))) (q (q (w 0x1a12261c4c10985 0x7dc1444b5d8222 0x1104273857096bf 0x2d86287890d0d0a) (w 0x29725afcb5f0ca1 0x13843424a5d880a 0x2d262018b4896c7 0x2b9a5a8c44116a1)) (q (w 0xe3a5b2c3f10802 0x22ec59b4b67856e 0x21ea5b4c18b1032 0xabc23e4b6b848e) (w 0xd443424b6d82de 0x171431888ee96df 0x18c62f485ef0fae 0x1f825b8cb111555)))))))) (q (q (q (q (q (q (q (w 0x62c54a823f0ac6 0x2dd6442829696e7 0x194a066c0cd1029 0x194a5bbc0f101ee) (w 0x143410c8479055e 0x5a4141881115d2 0x19425bcc7070dc6 0xf743284b7b89b6)) (q (w 0x13cc48143dd87d2 0xf841ad8525154e 0x204c3f8864b0892 0xf841ad83770c52) (w 0xd2c22744f3883a 0x11263cd8448954f 0x2ccc3cdc27f0481 0x9ec4274b7d8316))) (q (q (w 0x54c0aa81a296ff 0x206416d81a89703 0xae45154b838316 0x222440c4a2b8576) (w 0x2ccc0f5823e970b 0xde25c3c18b1442 0x204c10f88390052 0x8041444b8990a2)) (q (w 0xde42ee83769717 0x7022eec81304ca 0x2e2a5c6c2050406 0x2d3a410c34b1042) (w 0x66c3664b4f8c56 0x2e3e1ad82630bc2 0x32c2ee85bf0205 0x18dc57b81048bbb)))) (q (q (q (w 0x183a57bc0ed0b7e 0x2e241bc83770002 0xd6c08185bf1026 0x2d041bb460f8196) (w 0x2e462c98b4186f2 0x2d5a5c9c591096d 0x192c37c8b9592ea 0x2e5e31988130b42)) (q (w 0xde41bb82a10f5d 0x32c38447af86b6 0x2e6e26e88309733 0x191426a8a210f4d) (w 0x20c2295c52b131a 0x2d9c17541f583ea 0x4242268055068a 0x204c2e387d70c96))) (q (q (w 0x11141da86330c52 0x32c1ad83730716 0x3b4075889696cf 0xadc1a282e2973b) (w 0x1f5c32a838f089a 0x2e7408485bd0b8e 0x11141da875b06b6 0xc2c14e83730716)) (q (w 0x32c5b3837906ee 0x1a125b3cb9906b6 0x10cc3c84b9f899e 0x232e20688ca9743) (w 0x152a5d1c2650d9d 0x18442a34ba58a66 0x1eea5d3c4c9054e 0x2ea620a841d130a))))) (q (q (q (q (w 0x2cfa5d5c3e30b4d 0x9d45c74bad848e 0x2ec62708898975f 0x1ea5d9c85d0da5) (w 0xb042484bb59366 0x7b41e68688976f 0x15ac19f87569773 0x1f0c522456b8a62)) (q (w 0x1ffc420475791b6 0x27644bc83df1072 0x1ffe065835b0336 0x8fa080c1010f99) (w 0xf04573484183d2 0x93c2c5810a9777 0xa8c10680a70c16 0x16440983791072))) (q (q (w 0xf5c31e863700ba 0x21cc1c8810107be 0x29e065841d06b6 0x253c02c83471315) (w 0x41c500844d12ea 0x18f42e380c906b6 0x10743e687d70c92 0x93e48b81c08217)) (q (w 0x2ee22c5c33f11d5 0x162c277460b8322 0xde22c5cb110c16 0x4bc095460b88de) (w 0x1a3c2ad4873825a 0xf360f683cc8d1f 0x262e23a8a9708f1 0x11e254bc15b14e5)))) (q (q (q (w 0x1d725dcc2af02ea 0xc30c42b5856a 0xe1ad83770892 0x1ae2224c4a91405) (w 0x12a439246198952 0x2ef625486d69407 0x123a5dfc4a30f11 0x12a43864bc189c6)) (q (w 0x2f16254871a9787 0x2f1e157816f14e5 0x223a5e4c5051315 0x2cdc2484bcb83c6) (w 0x2f360418096966f 0x4ec09984290fed 0x9040c8824e8267 0x7041e68490979f))) (q (q (w 0xf3610b822f0fc2 0x23f6342834f11f9 0x2f4652f820d1071 0x2026147828d1011) (w 0x21ac33f88cd0df5 0x12743cb46fb8a2a 0x70447d8bc0919b 0x22be15388ae9783)) (q (w 0x6de2828b47036d 0x87a5e9cb11179d 0x18fc0e04bd5923e 0x2f5e1d987948c7f) (w 0x15325ecc0cb13b1 0x1f925edc53307f2 0x22dc44c84e1094a 0x2f7e252878897bb)))))) (q (q (q (q (q (w 0x10542528bd90f11 0x27625eec35b17ba 0x2f625f0c35b083a 0x2f742528789083a) (w 0x11044c24bdd86b6 0x2f8425287e50f42 0x2f8e24f878a97c3 0x10345ee80cb17c2)) (q (w 0x25a5eec3d507f2 0x20043d04be1869e 0x25e441c4be5894a 0x1a6434985c71026) (w 0x14142918bb497cf 0x3ac5f3854b176b 0x1e2420e80a701da 0xd6c5f284a50e96))) (q (q (w 0x1eaa053cbdd023a 0x127c3cb4bdd893e 0x29e06580a7094a 0x2f9625282650d8d) (w 0x2f925f4c2650d89 0x50423240a7814e 0x22c421487e497d7 0xecc0a08a5d08c6)) (q (w 0x1b22053c0a7094a 0x29c5f24bed84ca 0x2bd420a8bb0814f 0xf541fc840d13b2) (w 0x11325d8c5310a96 0x207c3d78bef868e 0x2ed434986971026 0x276438483d50a96)))) (q (q (q (w 0xe2c5d887250b6e 0x2ec6387871d06b6 0x2ec45f8c4970e35 0x10544c24bb18e32) (w 0x27645fac72517e7 0x2ec435c83e3102a 0x10a457a4bb186b6 0x50452e88b1127e)) (q (w 0x298249fc3b3080a 0x99435c4a61869a 0x2ec438b893f17ef 0x81a053c0a70196) (w 0x78604f809703c2 0x70427780731799 0x2422103c13f13ce 0x19c2484c53d094a))) (q (q (w 0x14341e6493f9622 0x24921e6c93f1622 0x2f4c12085410322 0x1a40724bb1879a) (w 0x74409480ab0222 0x1a609f84cf0396 0x153403483cd17a5 0x2ed4581c13f1606)) (q (w 0x1bcc3a58be70d52 0xe2c1b98757094a 0x2f641ea85730af2 0x3ac07680e906b6) (w 0x2e225e6c41d0e12 0x1ffc32285bf09fe 0x1e643a5879717ce 0x3ac076835b094a))))) (q (q (q (q (w 0x2f7c5e6841d0e12 0x1b1a3ffc5791212 0x1ffc5f24909894a 0x13745bd47ff814e) (w 0x1ffe06587fe979b 0x20c45f2c263096d 0x17ec2c886d509b6 0x3ac076835b17b2)) (q (w 0x9cc5d74bf98e12 0x204c303864b0512 0x2fe415083790c66 0x1fc45da4baf86b6) (w 0x113434e86491606 0x1c6c5d784f90402 0x1c2424b83d501d2 0x1c741ad837317b2))) (q (q (w 0x16dc38c870f0dae 0x1c5c06686b90716 0x15cc3ff80cb0e4a 0x1522053c0a70af2) (w 0x75432840cd8992 0x25c42a4c1c10642 0x153c29985350996 0x1ed4131825d0a96)) (q (w 0x2e9c400870b0ec6 0x66c5ec83d507be 0x25e45ca47ff86b6 0x3b407585c70c96) (w 0xddc2d386331026 0x14d45aa4b0386b6 0x152c2a781d516ab 0xf541ef85e315f2)))) (q (q (q (w 0x1c2c3b187b51606 0x1b8420d835b0336 0x2612370c7ff082a 0x14c406685991632) (w 0x33605386e10b36 0x1acc5c485bf1489 0x162c5e7813f0416 0x11ac1ad838b143e)) (q (w 0x1c2c58887630f2a 0x2f7407580ed01d2 0x1e542ce86d30e12 0xf542a684cb06b6) (w 0x166e3ca835b17b2 0x171c4bc85fb0205 0xde419086330daa 0x11dc14e82a70dd2))) (q (q (w 0x1414299854108ea 0x1d8c1ad8bd90b36 0x15e42b987950f6a 0x132c588863e8b37) (w 0x76c27d463f8a9a 0x19943ffc2890dc3 0xde4319862f0c0e 0x14142a08475053a)) (q (w 0x178432e81d50c7e 0x1b541ea83df088e 0x99420d8b030da6 0x66c131825d0b36) (w 0x15e43ca846b06b6 0x7fc3da87630e16 0x29c06685730a7a 0x13242068546819b))))))) (q (q (q (q (q (q (w 0x33606580cc8a8f 0x20fa2cdc43915e9 0x2f62317c5730a62 0x166438b862f17e6) (w 0xd6c06687250ae6 0x136c2f184b6819b 0x2f9c4c785550ab2 0x239452f462f8a46)) (q (w 0x152a472c35b051e 0x3b407582630c5e 0x1c240cd83d507be 0x239420e835b17b2) (w 0x152457a462f88d6 0x153c29985350996 0x1c74131825d0a96 0xf541ef8ba70dae))) (q (q (w 0x10741ad8bd90336 0x2e4a2a4c62f11ca 0x181c0ff828912f2 0x1d1c319862f8b8e) (w 0x2f242a54b198f1a 0x20e41ea829d003a 0xd6c58c837706f2 0x4025c9c74708d6)) (q (w 0x2e4a080c0ed00b2 0x2e625c9c1010b32 0x98c5c98b9581d6 0x2f261318b189727) (w 0x2bdc5e480eb1721 0xd6c1328b411026 0x108c3c687470a7a 0x16645c98b918842)))) (q (q (q (w 0x2e4e05380cd0a92 0x15245c985990e2d 0x152606580cd014e 0x11341a3849f0579) (w 0x18bc31e86551156 0x3ac1318be7131e 0x4040cd870907be 0x239420e835b17b2)) (q (w 0x193c3208a7a8c5f 0x276432d87610c83 0x163c2f08b8f0336 0x107429e835b04ea) (w 0x196e12e826311ca 0xde25c7c46b0c5d 0x16f43148109173a 0x2832314c70906b6))) (q (q (w 0x2dec32d4a0d84c6 0x9cc4728263050e 0x1784366465b84ea 0x18a432d8a0c8d9b) (w 0xd6c5ec819b07be 0x1c74314c8e5083a 0x262a32dc46b171e 0xde441c829d003a)) (q (w 0x1d1c235835b1632 0x2f8a41cc7170202 0x1c5c131883908ce 0x196c38b8b91172a) (w 0x3342a480cb0af2 0x17ec25c40a7814e 0x40c4bc844b089a 0x180430285f7103e))))) (q (q (q (q (w 0x39c5dd854a819b 0xa241388a530ad6 0x2fcc06644b98a62 0x7fc39387350972) (w 0x264c053870d0e7a 0x17ec1c84549814e 0x112c22683d70ec2 0x17f430287d7103e)) (q (w 0x1cd41ad84b90192 0x1c345f981ff0e4e 0x12e62a480a70e7a 0x12e42a4c5990e5d) (w 0x4fc2c544b9814e 0xf8c2a786bb0996 0xe2c50f89d907aa 0x11142a886db06b6))) (q (q (w 0x127c399458b883a 0x1294398858b0cb7 0x1d5c384869f01d2 0x127c0c0458b883a) (w 0x173c25b81c5033a 0x3fc144859104ea 0x42c30285d501da 0x14f459080bd0192)) (q (w 0x162c085c41d03fe 0x1f9a0c0c7270e6a 0x118c5b2845f1162 0x12e40c08548838b) (w 0x2ec20c0c0a70e1a 0x1aec2f9813f0386 0x1b6c29e83d507c6 0xe2c4ec872f0e6a)))) (q (q (q (w 0x15e4397841d06b6 0x9d432d85730e7a 0x3a4144827104e6 0x1d5c38480cd0d3e) (w 0x10740ff87270e6a 0x15cc39e85790e5e 0x1cbc39387350216 0x6042b9873d0af2)) (q (w 0x153a053c0a70e1a 0x1e6a066c54b16aa 0x132c2a741818322 0x118e0fb8af888bf) (w 0x223a25cc4050199 0x2c0c5ec454989c6 0x1624342458b86b6 0x132c26481c110b6))) (q (q (w 0x15242c583d50a9a 0x1d6c3d682650d9e 0x119c52185310e06 0x1c8424f87a7129a) (w 0x24d22c4c0a70e72 0x1a145a8858b89c2 0x173e29883f9081a 0x10341a98075063d)) (q (w 0x2e822eac4c9054e 0x162605387bb0b12 0x2d444d684c90a99 0x16222f9c5310882) (w 0x162605387390196 0x1c82317c4a50c5d 0x20e6053879b894a 0x152c44785091241)))))) (q (q (q (q (q (w 0x392458c4050972 0x4b40948993821a 0x283648d8173039a 0x24840ad820b1225) (w 0xabc31f8479111e 0x3a459a85410c62 0x22c4506893f0fb6 0x1d6c3d683730496)) (q (w 0x20e43ce84670e06 0x9943678141080a 0x1c842c4862f0f22 0x1c822c4c0a70e72) (w 0x1e9c053862f893e 0x1e9a2c4c0a70b12 0x32c2c446318c5e 0xdc22c4c0a70e72))) (q (q (w 0x96c059c0b3079e 0x1faa12dc2171172 0x10d445a43cf874e 0x1bf610886fc8fd7) (w 0x1d3241cc2431639 0xa3c4cc474d8522 0x225e14788969163 0x84a45ac24716e5)) (q (w 0xa34306421395e6 0xaf614782bc8c1b 0x28aa261c4ad0985 0xd840cd4999851e) (w 0x28ae2848ade8337 0x2d8256fc28f15c5 0x73c52d4ae38a12 0x1534287838708e6)))) (q (q (q (w 0x8b420582270a12 0x1b94376447381b6 0x1bb601f88968dcb 0x2b7a44bc24910f5) (w 0xa145714a5b931e 0x6160ac818495bf 0x28a2571c13f1619 0x279432c8a29832a)) (q (w 0x91441d88bf0422 0x19644428a1a95e7 0x22fc41d8af310ba 0x2762442c211048a) (w 0x1e541f18af39606 0x1d8c3da86d310f6 0x914442835b13ca 0x704056814c9607))) (q (q (w 0x2f5c50f892101c2 0x119c0b8851f10ba 0x1d1447a89c71606 0x8441228373044e) (w 0x2174392414d910a 0x5360538245029a 0x1e82442c5790b31 0x16b2490c7250936)) (q (w 0x17c441d86591622 0x2c0e3858245117e 0x8ea579c35b15e5 0x5c40708b110152) (w 0x91447a87dd044e 0x1c2c4908b030422 0x1822490c3730f56 0x9142b989290506))))) (q (q (q (q (w 0x53405389210422 0x18261ad89d8829b 0x170422683231161 0x171c44a881f12f2) (w 0x107434c86950d2e 0xf544ed89b49243 0x28ac26a89d9143e 0x9c447a89210ab6)) (q (w 0x1c2407480eb0f8e 0x11fc122835b0202 0x15e45ef4929883a 0x2ca449f49db8c3a) (w 0x2a6c2bc86ef1772 0x9144ed84670c3a 0x24a6053814d1252 0x26641a280990d59))) (q (q (w 0x25e42e08307089a 0x24842e38895103e 0x28ac34c86950d2e 0x73c5ed83710a22) (w 0x11a44da88a70392 0x12c023841d0716 0x23d448c82711296 0x22041b9801101c2)) (q (w 0x84411e81970012 0x2c42025c24503ca 0x7f447a804b02e2 0x8f448c815504e2) (w 0x40438480e901d6 0x12e20e8211048a 0x127c04cc9f50f15 0x29c49482450096)))) (q (q (q (w 0xd54175404b829a 0x1ae40ca8a1481c3 0x1c6424b88150e36 0x246458888f502e2) (w 0x1c240748881047a 0x8444fa8717083a 0x29c02586d7048a 0x9c45af404b829a)) (q (w 0x82c3f482390836 0x98c237891304ba 0x21442d383df0336 0x171430285bd0fae) (w 0x40c2df881306f2 0x78c5c1410186b6 0x1e8451084671666 0x2eb40c580e90202))) (q (q (w 0x1d8c3da873d0f2a 0x406123885d0a3e 0x2dc40db81b10c7d 0x167407483d50da6) (w 0x1c2c1ad870917b2 0x23141a586b2829b 0xa7416a897110a6 0x11f45ed83d5081a)) (w 0x5a426584eb0c7e 0x1c2c5b881b70362 0x1e3928e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3925396717713596383555582153961607545359867910),(2,139104932864213),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,98967322140813),(33,84929621543246900267909127),(37,9335173989969064271892),(51,779215655408902277),(52,5132036479801236196543865438773393),(59,14563614787),(61,1121527164602957921),(62,1216024130420334598),(66,7305698876042572267655),(68,113260906021007),(76,9335174024060434432096),(80,123709958054101),(83,9335173996571569872981),(89,117661972979867),(95,12876304794493026664514),(102,9445872502353861918882),(103,123709689569415),(112,1013428676702904456),(113,116560313417877),(115,140204713124045),(124,74961370777932934717407352),(128,42041886258685278383851611531650965524),(133,5131764098533964383846352990576661),(137,828755251310133381),(138,16711852216),(140,981901280825409620),(146,564555368375268550273622294676),(147,66497340275413366634348689),(153,68009087922303205406589070),(164,7748727289405614060789395989651478),(165,127008962699433),(166,23204159875854988287326782704043689570438329311252),(167,120960709206164),(168,16913375373),(175,419242000432821672316582341865980309872646),(177,762659319474213650280250245124),(187,810742502202318980),(188,68010194880076613185478804),(189,1026919682362613892),(190,1026919682631049348),(192,127005539819670),(194,626466274535980627246435188884),(203,1035923583082487942),(205,436899197473169428),(208,815249400431542409),(215,125906229469332),(219,76473819387575778575401110),(222,38387896242240905932324934),(223,15385147574503235821645),(224,102266259734690),(226,77380587521266239709380660),(238,9335083926778918805640),(240,62870489056614781230874760),(241,190088477703005432657231275287332628506522259498377236),(243,1540340484101824594),(250,4685968442362444505105),(252,1819512527466668073),(259,628945780137667664568038596744),(263,19949416080169151068422148),(265,828761848916811924),(269,1139534964968611987),(295,75564874290398735776366749),(296,37728802559536495684825740673371315235551763906566),(297,32038858743756181790359570),(299,124258908332187),(300,311992929939422362203222278210),(301,9224389968032534347963),(318,9408654724793481052317),(325,80273342496835),(329,139654017433777),(330,887298196832829572),(331,896305396087570564),(332,950348591616016516),(333,124804368744580),(337,1459221259950268420),(340,972891882479747205),(346,42208019475749999322772976451391094904),(350,32040297760945562395926534),(360,1035945575865442438),(375,12148088980),(376,15053020595190753755202),(378,923326993851793540),(380,932334193106534532),(382,986377388634980484),(383,210015244632123),(384,119860593524899),(385,1711489362825265260),(387,193520556818509),(388,14021056788617746849869),(395,972894631594926228),(398,77078356079875578978869396),(403,14094897809210108289103),(407,8301953676907440742550),(440,981902380739747986),(464,66497340320450462621081748),(476,15053034108739421585474),(478,71335072983970160288530573),(479,1531276106215890964),(484,1031448573777313925),(486,5152304035333416044491288865931414),(487,127008694296791),(494,2535563671855448907461402672087084),(520,1135030266232471708),(521,9445746397715736682656),(530,1013430876867526816),(537,17114833121),(548,15302197369),(559,1153060608197492909),(561,222108462784561),(564,15436906723),(566,981897982155915292),(569,1139527816062607517),(580,1148554810150936802),(581,972895731307806868),(595,1135033015346757796),(602,1062975419496824969),(603,1819524075560099884),(604,77380587539285585618550941),(605,841827035181132546334219354116),(609,37782953658532082238308398),(610,1878069770868924493),(611,13429788191944442740780),(616,130307430383788),(617,138554371571884),(628,139654017630414),(630,131407076245678),(631,139654017433774),(633,4686035998007800537108),(641,1927607717301207090),(654,1148557009912266936),(661,7748494556071662395021763719946327),(663,12752191651),(669,1144052860663316666),(675,9445872513899338244253),(676,140203236565167),(681,945892588104301574292467490895),(687,122058341245070),(692,9445881521098660233422),(693,1153061709319626942),(694,945842243478126739),(705,153935184723973),(706,138553498271797),(707,1769950938648330244),(708,9334863241596990316629),(709,1148555359436914895),(710,463924093772226582),(711,1751958533056086060),(712,1823994134176776196),(713,22884302868),(714,1842008532686258180),(715,7748447747163028619411),(716,17181909217),(717,9408843893572164190248),(719,2891897),(720,3547445),(721,208915598762076),(722,228704928907344),(723,414377900465373204),(724,19948751844240868136501252),(725,3318025),(726,136901949825159),(728,3481873),(729,3547409),(730,1801471740275482642),(731,9371909852130196578344),(732,3173137230899041058820),(733,3318039),(736,12618144956902162473030),(738,3514649),(739,3547417),(740,137454121820307),(742,1319609671501783044),(743,77078356169953622933872760),(744,3449129),(745,7748434238013413949587),(746,1139536613564719249),(747,1121518367436087446),(748,125908847091925),(749,117108525678739),(750,168797668312490709673478543720900641333270),(751,9445872495206566863053),(752,1842030525603495980),(753,14942340130748496445506),(754,1878068121400131634),(755,8302034753247350358161),(757,12080873597),(758,9335065928322052685958),(760,125906430894253),(761,77078356169952523556462712),(762,3350845),(763,3449113),(764,3350847),(765,1842020080779714564),(771,3547457),(772,3579091739247999885332),(773,12544240880419606929428),(774,32040223973969267557703684),(775,1382782331208228591871177952462925798626738182),(776,138004548853956),(778,3252585),(779,3318087),(780,92369446707228),(781,1116968032187777040),(782,17181909173),(783,871594420434165997898608394260),(784,80273342496875),(785,756685010740740136),(786,1026900988382969956),(787,2629913),(788,5131764098534075109347892308385812),(789,7674633757517434462344),(790,125909249663140),(791,136350717116519),(792,136354878259320),(794,1715922041267961924),(796,1157565308677652533),(797,3514711),(799,76473782494107422701142173),(800,7383671118877702654951694163902508),(802,1720444884832018526),(803,954843394345042004),(808,262470492037476332793191841836),(809,1134987379439861884),(811,3383655),(812,1143994578694602878),(813,126455917215785),(814,307042076661112988414421516332),(816,963850593599782998),(818,3481969),(819,1035908187637710950),(820,3023129),(821,1860053722890649650),(822,1008886589873487968),(823,810728206269186100),(824,1040435979876663446),(827,3449209),(828,34088081866772),(832,9150242661430939549736),(833,16912711733),(834,1117012568181407864),(835,140754468700371),(836,127008962560166),(837,9445872500154570547348),(839,1535797299304448062),(840,105015240130704),(845,193528073035870),(848,544983389372465174),(858,972895730300788883),(863,138001058799764),(869,631419243840446821342454792354),(870,7139670653093636008748580189093932),(874,123314344747336099095494722),(876,1823994134915096582),(878,77380587539282839456882836),(879,8449437547607555735699),(880,13577290070994679365679),(881,9408668234492650209430),(882,1153060607123431581),(884,981897982156251301),(886,3689691127350883926025),(888,8744783632610385698964),(890,77380587534779236272545940),(892,11363649242107861958661),(893,2454419176346982062773169310285830),(894,117110136447109),(895,125356406153268),(896,1153060609606770845),(898,1265563178176782358),(900,423386199433068564),(904,139653278580857),(911,887275652884635668),(916,138553766936697),(923,8412530535465772695652),(928,125358553636948),(930,101167217918085),(932,626466576951970530033482834068),(934,32039670540121858879045636),(936,130307430383781),(938,4686036004055785652309),(939,436900843653070865),(940,1720444883154198590),(942,1116972980930379896),(944,15053020599039849799746),(946,1130522268155822230),(952,1012738319093439253098075930628),(960,1819512527466668076),(967,6567788573550718205980),(973,136350717116517),(978,153936392798215),(983,56494340006370119272365526436832010260),(985,3689691126247949647876),(987,30226355566146061204504580),(991,12618036870511105556559),(992,76473782579684614331105333),(993,2892057),(994,4612122919273994035222),(995,104465954152598),(996,828761848581169285),(997,1720444885033271358),(998,1540282755446382614),(999,2793593),(1000,1720444882952806462),(1001,1265563178176659478),(1002,1148536666665402575),(1003,3383639),(1004,3416445),(1005,8707894651362471149736),(1006,16711590021),(1007,131401304367238),(1008,130857387319462),(1009,1720444884832018494),(1010,1026940575633997924),(1011,1013432525396541492),(1013,1148538315932745878),(1014,1130524467246309524),(1015,12544348973408069525524),(1016,3383679),(1017,123709488226454),(1018,118211795656837),(1019,119858781192347),(1020,977380083239649332),(1021,572025880273862718),(1022,77379554476576516559077533),(1023,13578244849509985550383),(1024,140754603188444),(1025,3579091736499086082065),(1026,4686022494356415168604),(1027,4686022490508124471376),(1028,423386199433437204),(1029,140204713124056),(1030,8265114191818946183264),(1031,140200081932438),(1032,140200082030742),(1033,3416405),(1035,3137845),(1036,127008761233577),(1037,1148557008368713906),(1038,127008761372838),(1039,3514721),(1040,53332622688273),(1041,1040450275608510614),(1042,1540282755446358035),(1043,115465033918161135642271766),(1044,1013428677710069965),(1045,140754603188460),(1046,122060287959175),(1047,8191327264456402321558),(1048,572017632124321840),(1049,140204712927452),(1050,990910679573176468),(1051,959375034605666356),(1052,127005741097110),(1053,101167217746067),(1054,117110337872019),(1055,140754468946013),(1056,1076464776895651990),(1057,7859209291242790887558),(1058,15237582613719651237950),(1059,21476401200),(1060,9335025395928627650708),(1061,118761685827731),(1062,8412688191693192757380),(1063,105015844151461),(1064,3416373),(1065,3579082728199984545812),(1066,118761685926023),(1067,4685909894469455069254),(1068,130857387475113),(1069,140200551743650),(1070,140204713124024),(1071,1148557009911980201),(1072,101166412488840),(1073,140754468700269),(1074,8120680496),(1075,13909281927475604398109),(1076,66526158282805),(1077,544983389372448788),(1078,153933574111237),(1079,116010826121366),(1080,9335052421375286984858),(1081,990878239818940556),(1082,102770058244436240212721684),(1083,1819512527466643500),(1084,1040432680804884615),(1085,16711950520),(1086,572025879065509936),(1087,115465033918153988346724374),(1088,12349513876),(1089,1017935026519163058),(1090,16980582625),(1091,972894631258988692),(1092,139654017376430),(1093,76171514145718916993065096),(1094,125909249728676),(1095,130857387729071),(1096,16711876789),(1097,16711852213),(1098,3449175),(1099,136904298635433),(1100,1148557009912447198),(1101,66498779337645340180627590),(1102,1135033015347019972),(1103,9298226478423836270728),(1104,67103426624813150898364558),(1105,235851754487888),(1106,9298190461723391656069),(1107,125355601207437),(1108,127008962560169),(1109,12618144956902162448454),(1110,139102919516317),(1111,139103590695117),(1112,3763487110841554223108),(1113,71334740861516985945653381),(1114,9482775008696390197398),(1115,139653278580777),(1116,137454121795771),(1117,127005942497455),(1118,9408965508355497230498),(1119,101167217746053),(1120,188572754493532),(1121,3579091739247999860806),(1122,1071978770998018193),(1123,1711437685778645084),(1124,1139534965237235890),(1125,9334975827192111595665),(1126,126459139006564),(1127,127008760733831),(1128,17181909205),(1129,18791718932),(1130,1148555905367113890),(1131,124806919266468),(1132,120411020517526),(1133,193520556818449),(1134,1711436586065633372),(1135,98966516178965),(1136,193528073035868),(1137,1787965337157812228),(1138,4685909891720541659189),(1139,8449491592453157101716),(1140,9408852906269715513494),(1141,67101803230257777208434838),(1142,4686035998007800537158),(1143,56831393532348857358355310152226357268),(1144,21476286526),(1145,4686036005155297280085),(1146,12349513892),(1147,9482775003198496850098),(1148,8191210148874247389329),(1149,1040433780048076967),(1150,614084153469781915569363230840),(1151,98967321813032),(1152,1783483730447679532),(1153,37783433354950489835978772),(1154,14610298737421724516418),(1155,6789212564924643917876),(1156,125354794885148),(1157,9224371956933029675165),(1158,1148538865957093533),(1159,1585320401457291293),(1160,8449437547608159789189),(1161,1387155418031472676),(1162,16711590052),(1163,1126004372998078621),(1164,136901949825174),(1165,1139536614974136484),(1166,1531332180906229780),(1167,1720444882952634419),(1169,1265558230038773780),(1170,9335115471767049961634),(1171,1008926177124515936),(1173,138553766936617),(1174,101167217917973),(1175,103370500236973927715029079),(1176,1148555359436914863),(1177,1040450275138142343),(1178,140204511707358),(1179,101167016493119),(1180,16040902799),(1181,140204444131478),(1182,122060220809414),(1183,1040432680536391830),(1184,9335065929974743187604),(1185,1720444885033402430),(1186,138553901416550),(1187,16711876777),(1188,4686035998008270356542),(1190,16644866089),(1191,1585336894333083733),(1192,1153061709319692478),(1193,140754468700347),(1194,1139548160517742749),(1195,990910129817165981),(1196,1148536666665402566),(1197,122060287959250),(1198,17114521813),(1199,7969930302377627287687),(1200,8117540287063797440669),(1201,9335025395928627847325),(1202,1720444882952806479),(1203,1139529467276443853),(1204,8117540287063797440645),(1205,1117015317564457080),(1206,999917878961823879),(1207,193520556802127),(1209,136349911851128),(1210,193520556744781),(1211,1585335794821406800),(1212,153937332477957),(1213,972895730905170070),(1214,1468229559052197894),(1215,12148048020),(1216,127008492937429),(1217,122060220833942),(1218,140754603188446),(1219,6896281739058667973788143892611076),(1220,1135029716073300092),(1221,76473007717332334281031812),(1222,1720444884026613847),(1223,210015244607582),(1224,210015244501051),(1225,7822230221507842449540),(1226,108312969494662),(1227,1531274456545288211),(1228,262474421489161483201370275844),(1229,127008023158934),(1230,20736819220),(1231,1720480069539807326),(1232,810717210481524788),(1233,8043748802220791185540),(1234,981902380337037398),(1235,8120352788),(1236,10134429716),(1237,1589840494832894014),(1238,9335169515514481582200),(1239,238049972002821),(1240,1540340480276619286),(1241,1720506457818873950),(1243,2576128491667288936085707345477676),(1244,122408425186410819356295234),(1245,1004420928631717972),(1246,1121517267924459668),(1247,1148554808607023282),(1248,140754200232117),(1249,140202162454709),(1250,1585335794821480533),(1251,12349513891),(1252,154487894032464),(1253,8523395679381877997718),(1254,1585320401457242183),(1255,118761685926095),(1256,118761216065669),(1257,8412688191693260423366),(1258,125356472975401),(1259,7969952822025031950483),(1260,3579091739247865643028),(1262,139102651064525),(1263,9445881522747927675086),(1264,1720444885033402462),(1265,959367887847833757),(1266,9408979025202096021672),(1267,139654017458350),(1268,1026922432013565992),(1269,66526963810396),(1270,114907086069852),(1271,101166815191190),(1272,1531279404817883141),(1273,981902380739747991),(1274,139104932864184),(1275,140204444491960),(1276,1035950524204638342),(1277,127008090284179),(1278,9335065929974743072916),(1279,9335047913923944972316),(1280,3579091739247999860758),(1281,139649252049017),(1282,7342560826347343609896),(1283,1720444883556876350),(1284,118761685311583),(1285,1022438075987951764),(1286,5132016674574291651905627608055965),(1287,129757876101316),(1288,92369111253032),(1289,972895731307823254),(1291,75263749797764388233715860),(1292,7859128219301800099880),(1293,127008962560135),(1294,153934379532295),(1295,1121527164602982497),(1296,130857387729065),(1297,1585320401323008069),(1298,16711868600),(1299,1031448024491663570),(1300,127005942497415),(1301,14094442976985704554590),(1302,1126026915805282482),(1303,990910679573217413),(1304,23018520596),(1305,1531277205324726301),(1306,7748497031952146794153034841309236),(1307,140204713124060),(1308,628943363761984137837461897366),(1309,3375225),(1310,9335025395925070807173),(1311,990910679572783237),(1312,118211594469471),(1313,140203236540623),(1314,153934379515921),(1315,1031443076219551892),(1316,8449626707038980866180),(1317,122060287959187),(1318,1040450275608395912),(1319,1139548160517644445),(1320,7969952822025636069509),(1321,1148557009912316094),(1322,140204444491992),(1323,1121518367436087431),(1324,136903627808903),(1325,123324527485173324740878398),(1326,9445872500154973225117),(1327,186922681524277),(1328,1153045214430691535),(1329,127008962322567),(1330,15101255815),(1331,8302034753247350726816),(1332,671102870770851908),(1333,828759099802173573),(1334,1031445275444158612),(1335,990910679572709523),(1336,1067465824917815432),(1337,127008962543780),(1338,8302025743848535875744),(1339,12148088996),(1340,140754200223928),(1341,1914090322020401200),(1342,4685968444013859700798),(1343,1031443076219535558),(1344,8228220748206714683528),(1345,1040432680335081607),(1346,130857387704455),(1347,999919528296767638),(1348,8449559153044570308740),(1349,1040432680335081608),(1350,140199679279254),(1351,950360688592978068),(1352,140200082030758),(1353,9335065929974743187652),(1354,1040432680939102358),(1355,127008962543653),(1356,1040455773166313607),(1357,1139536614974202029),(1358,125908511531156),(1359,125908377297060),(1360,130857387729111),(1361,77077802650529023699435670),(1362,119687567288493311217205314),(1363,193520556802065),(1364,1013431976378917014),(1365,9187334327205899813014),(1366,1031445275242807444),(1367,1540347084393341015),(1368,1067471872701530248),(1369,1031448573509214404),(1370,1130524467044843668),(1371,8744770122914773704864),(1372,7969930297429825069189),(1373,17181909161),(1374,12618469232568678670418),(1375,269899643983874462136911577092),(1376,1585336894333091927),(1377,6937173413731375992848760355668055),(1378,7342691439533838475398),(1379,104465954152614),(1380,140204713124009),(1381,224857241853998),(1382,262472608211103519599787155502),(1383,122060287959238),(1384,309517049676330112222436474926),(1385,97318457409577),(1386,11879260222),(1387,138549739823144),(1388,77078245408419437501218966),(1389,9408965503957450621078),(1390,127008761233543),(1391,631424381553846272381607452792),(1392,227056332455986),(1393,990878239617589381),(1394,7305658333200229924999),(1395,981897982156111924),(1396,104465954054279),(1397,1135026966690889852),(1398,1135030815786934396),(1399,1035947774888738918),(1400,1540340479806816278),(1401,262472608174219042499913392148),(1402,981897982156013608),(1403,1873545279245025287),(1404,222108462784558),(1405,1135006070466060309),(1406,92369446740008),(1407,1008905279020638229),(1408,1026919677798555669),(1410,262470492037476332793191899182),(1411,1040457421158785193),(1412,680110070025592902),(1413,140200082030615),(1415,15369412777),(1416,12819202210),(1417,1031429330377810082),(1418,140198873841715),(1419,810746348211044404),(1421,124807321796758),(1423,9371986422124787318934),(1424,1062190941012775684812911058965),(1425,7305671841799350550630),(1426,1040435979876712617),(1427,75564874290398735776366746),(1428,123155436830816),(1429,1842018981268070406),(1430,8338820126962139054108),(1431,1720444884831682607),(1432,105015508541602),(1433,1144041314314469545),(1434,136349576364152),(1435,1144041314113142950),(1436,1116978477548609557),(1437,114362497957957),(1438,14942254549157745410052),(1439,1144041311294529686),(1440,462804624196584106184806590227570263031828),(1441,9187293793157100044388),(1442,1116992224732577892),(1443,1139536614974136489),(1444,9150598491985956544632),(1445,1860096053350121494),(1446,9150598493086273863800),(1447,515039277629059442638784151688),(1448,1148554259388268664),(1449,136349106503729),(1451,2150175607069896720337864199553028),(1452,569520123673129509918369030164),(1453,4612122914325990129684),(1454,9150512914243899318392),(1457,77078171661980488991080568),(1459,614054530949922770813857734709),(1460,9371986445215538233513),(1461,16711950505),(1462,129757741392005),(1463,9150598490336890830968),(1464,1121490876557967510),(1466,7342632901535245418628),(1467,138548599619708),(1468,77078319190871240581759100),(1470,9371986446864402948246),(1471,140200551784613),(1472,101166882300067),(1473,8523413694878959665321),(1474,9372022476764154806441),(1475,9371986446864805601430),(1476,69288037731723697135179020372218626054),(1477,21475344401),(1478,837766848812695697),(1483,31149435722600585619794905340349754472307462651910),(1484,423386199433322518),(1485,572008833883701295),(1487,76473708743158827517845624),(1488,1148557009844371552),(1489,136349911810101),(1490,140754468700379),(1491,1153060608197492941),(1492,77380587624796249010200663),(1493,3579051201349902581780),(1495,172881056715544448324117229865756610920468),(1497,9335173998769788141596),(1498,115461677160245397711233118),(1499,127008761307302),(1500,125909249466501),(1502,11275624569),(1503,125359358943328),(1504,77077544414110445611589794),(1505,98967321780276),(1506,126455112474726),(1507,127008962322565),(1509,127008962388143),(1510,314470321581096005162735452204),(1512,6896266878942124191754822730432516),(1513,75566386923411679776841878),(1514,945879281988037223644999745556),(1517,139104060399773),(1520,7637672702180257267848),(1522,1819524075560099893),(1524,123155772080181),(1525,9445746396616225063069),(1526,126454307012661),(1527,193520556818511),(1528,126455112310824),(1530,9445872468812448391208),(1531,92369446150184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735175,get4 s2735175 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735175 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x74409860d06f1 0x19640f2c5bf07be 0x3c407b81030b4e 0x2eca0fec7b501d2) (w 0x106c0fe81e304ca 0x66c3d0814d082a 0x1cf43ca87ab092e 0x4041ad8abb0ae6)) (q (w 0x15e455d4101848e 0x4060258101029b 0x4242aa84ff02bd 0x19242e385a10fe2) (w 0x13e427b844d0caa 0x18a45d7820103f6 0x107438480ed01d6 0xde40368b3a82bf))) (q (q (w 0xd2c15b88130d5a 0x201c0de8693068a 0xd6c25987a3131e 0x3a459f815f083a) (w 0x154420e88e50e12 0x7042728292837b 0x2c4411c82170fc2 0x2ca40898a6b02ce)) (q (w 0x78e377818b167e 0x8ec1bb82710d1d 0x2d1c31f850d07aa 0x3a45b881b70362) (w 0x6aa0dbc35b1732 0x8ec16f827111e2 0x2d1c0b4850d08fa 0x15145b68b2916e2)))) (q (q (q (w 0x183a0fec9470dde 0x2dc411c80e90416 0x13ae0d8827f0306 0x141429a8b470381) (w 0x7f427584f78c7e 0x18cc409860715ee 0x6dc21084231682 0x1d1c1ad853d023a)) (q (w 0x125c3c484d70dde 0x1e342a881e30f16 0x6de0de8abb17d2 0x7042ad8217126d) (w 0x1134102820309ea 0x1b432486970352 0x1f3434f87d70c76 0x62c59f80e91006))) (q (q (w 0x6f620e86db0aa2 0x3c4337816f0225 0x9fc0c18b7115d2 0x7f636d84f70362) (w 0x1cc41ea83e30d76 0x6f4399849713b2 0xd6c0db872f083a 0x4040258247029a)) (q (w 0x2e24305821e8203 0x18f431b85a11026 0x13ae5988238836f 0x84424b87ab0316) (w 0x217c29e870b1686 0xbdc4f944f98492 0x14d4492851109a2 0x276442781df07aa))))) (q (q (q (q (w 0x6242d681a9047a 0x13d42ad41df80ca 0x18ec3248697089a 0x3a413887cd0fae) (w 0x8440c58b3f0472 0x13fe124885f083a 0xe2c1b981df0ccd 0x20ec45f821106b6)) (q (w 0x29dc0b28249138e 0x2dc20efcb0f08d2 0x77c24b873701ee 0x29dc4e38b0f02ca) (w 0x77e20e82491102 0x125c4ec83e30d8d 0x2c3c20e835b16b2 0x2620efc4ff03be))) (q (q (w 0x2c3c3c4849703c6 0x53442f84f903be 0x12e02581010492 0x2e5a04cc2c305cd) (w 0x3b43d78a8d0416 0x40620d80e901d6 0x199432881f709f5 0x169c2e183df088e)) (q (w 0x24d426a81010206 0x66c1ad84150836 0x2f02080c25d04c6 0x85c521890d173e) (w 0x173c381850d0a1e 0x1e74080870883bf 0x2a340748b35178e 0x173c2a684bd03be)))) (q (q (q (w 0x1d6c0af87bb0a62 0x99436787ad0316 0x139c34241018096 0x4442a6863f0992) (w 0x1c0c09d813d0246 0x77e29889350506 0x2cd408181e50b4d 0x24d449c81df01d2)) (q (w 0x1e745b384150836 0x40436787a7092e 0x14c40cd835b04ca 0x1eb43ad815f0f76) (w 0x40602587910096 0x264a0afc18b1471 0x7440d2812900d6 0x25545e981cb039e))) (q (q (w 0x57c282850d030a 0x6160a084050316 0xe3c0c0820b036d 0x206424782b709de) (w 0x2f4a0dbc18b06b6 0x14142868955099e 0x10a42188685036e 0x3a407580ed030a)) (q (w 0x1c0c3ad83730e12 0x99436785890202 0x17720dbc04b0e72 0x1084211818501d2) (w 0x99436781b7082a 0x1c0c3ad835b06e6 0x162408084450f5a 0x12c39c87bb0a7a)))))) (q (q (q (q (q (w 0x60410c8296830b 0x2f1c59982c9166a 0x1c0c0c2879d1152 0x11145d0804b0b12) (w 0x12c39c85890202 0x6de2848240830b 0x2d720e8c4291699 0x74409d8137010e)) (q (w 0x9fc0db89550992 0x10140a084f70306 0x21e38182650d9e 0x125c3ce8b9901d2) (w 0x3a42c941d18096 0xd6c13280871682 0x1e7422287ad0eb6 0x1084211804b0a7a))) (q (q (w 0x12c24b87bb03a2 0x11140c287a71742 0x12c39c85890202 0x124c19b84ee8203) (w 0x634029808505d6 0x18442a640538592 0x6161ea829d010b 0x63626d84d71161)) (q (w 0x235a0e8c04b0f35 0x20e45b48b3502d6 0x74412184970f4e 0x74602581010422) (w 0x2c440e0853504b5 0x119c0c08a9b03c7 0x127c3d341e58422 0x23aa27cc1e5066f)))) (q (q (q (w 0x13e227fcb1111f2 0x2ee459a44f98e06 0x127c3d3846703ca 0xdcc1c58b450e42) (w 0x7443ce81010e06 0xd3400741d18096 0x20ec15a459386a2 0x7a449a42b58f92)) (q (w 0xf8c367863f0be6 0x1e44298870307aa 0x12943ce8af30866 0x844546875b0f5a) (w 0x74421987910202 0x12c07487210096 0x9dc0d6826e8b3b 0xf5c3b085f90bea))) (q (q (w 0x934225844d07c6 0x6b45d5826e8bbb 0xbc42fc85f504ee 0x9342ee841b082e) (w 0x181432a828912ea 0x1e4408185c50b8e 0x1eb41ad853d0866 0x1544080821d0eb6)) (q (w 0x1c8402581ff03a2 0xe42126c59d0096 0x59447a426f9462 0x1e9c0c5823910b6) (w 0x8441218b45092e 0x12c08081d10e06 0x44409b404b849a 0x1fc44288bd48203))))) (q (q (q (q (w 0x22020e8c5fd0bfe 0x12c05b824d848a 0xabc17440a7814e 0x5fc0fc819c84ef) (w 0x3fc07682410b22 0x42c025459d81d2 0x1eec39087ad0eb6 0x1872085c0a70f22)) (q (w 0x42c2c485dd8ae6 0x4bc0e78bd28beb 0x173c18e812b0a9a 0x229c10887030a62) (w 0x12c05b8b3912fe 0x4be08585890bea 0x4409f806f1099 0xfe44d683710016))) (q (q (w 0x144405981250256 0xed4298812f08d2 0x25fc45383730716 0x17d402580b71672) (w 0x2e08585890422 0x119c12d85490381 0x7b40ef406f90b6 0x17cc13e8b350ae2)) (q (w 0x5d4381885b0a62 0x2ce44bf800b02e2 0x42c2c4804b016e 0x20c5f0400b8bea) (w 0x119c27084888217 0x4ae06286b8824b 0x12c05b81410e91 0x29c59c85890016)))) (q (q (q (w 0x2cd427c400b8096 0xdcc4bf81750716 0x1c84005804b016e 0x1cca005c589014e) (w 0x2aec00540a78196 0x15cc065873c825f 0x1cca0efc04b025e 0x91c06581bd092e)) (q (w 0x2bfc0ef804b0016 0x24020efc04b1602 0x9d45b888e30386 0x14b450380e901da) (w 0xf5451a87331402 0x91c0fe8697037a 0x15cc39e841d1642 0x1c9c39a86db025e))) (q (q (w 0xd6c06480cb017a 0x4be005804b11be 0x8e40d482171719 0x2bfc09781de837b) (w 0x5040e2412f8096 0x12c06588df0766 0xbba097c12f0af2 0x2c097804b016e)) (q (w 0xabc0328294825f 0x71647386df03ba 0x4bc02580cb0e71 0x7ec0fb85e083bf) (w 0x7f6121800a83f7 0x61c27187e1044d 0x1c0c0e28213056a 0x1e7424b87a71672))))))) (q (q (q (q (q (q (w 0xdcc0ef81fd038a 0x2c381804b016e 0x3a441c400b825e 0x21ac0c283768097) (w 0x145433a881306b6 0x12a438b412f8016 0x71607586fa830b 0x3c407b82970921)) (q (w 0x119c5dc81e5046a 0x92c224849d178a 0x2ef428983730716 0x207c4e641df8016) (w 0x1f5c20e88ab0cfa 0x7961ad85150ce6 0xc1ef83d70579 0x7941ad83910082))) (q (q (w 0x204c1ad841d1156 0x207c33987d70cea 0x1ba2001c5150cfa 0x132c48d847517b6) (w 0x106298846700de 0x1be1ad88670a29 0x12a457a83f11065 0x10430c806f030a)) (q (w 0x2ef41b9838b1486 0x2f142248467115e 0x1be0058bc3093a 0x1fc420e898f0005) (w 0x1c72001c5150ce6 0xd3453a41e58952 0x84e286823a83fb 0x19c2001c8690005)))) (q (q (q (w 0x12440f582b71612 0x9f62338191111e 0x77c5de84b908be 0x280c0018185080a) (w 0x2f1403782650c32 0x2c2248bc3093a 0x150413e863e856b 0x10140ef8bbd0996)) (q (w 0x99430c8003030a 0x1bc50182b51786 0x2c24e8bc50892 0xad450687da856b) (w 0x61420283730282 0x99430c8a030006 0x12745e2846700de 0xe00584491786))) (q (q (w 0x78a037c2c9052d 0x2ef41b9838b04fa 0x119c0018a9b03be 0x2c224849d178a) (w 0x78e06581028007 0x9f63d084990f55 0x135412082710ab5 0x3a424884930a1a)) (q (w 0x1fc44558391056e 0x4ba15ac41d0fae 0xc8c3d7412f8196 0x22ac4c7844d0dda) (w 0x1f5c3f8881f0212 0x3ac1ef85c71026 0x19fc33a86730cfa 0x1454435870913b2))))) (q (q (q (q (w 0xaf620e880906b6 0x94218ec9530381 0x3a407680eb162a 0x1bfc1ad8a5f0206) (w 0x40c074818b1072 0x171c33982bd0e22 0x19d4409867f0b42 0xbbc37f42518a2a)) (q (w 0x94415ec0b70196 0x94600580030a7a 0x1c42177c4a31199 0xbbc1288bbf0866) (w 0x14142a543238016 0x117e210891e876b 0x71647780ed0389 0xddc185828d0f32))) (q (q (w 0x19fc2e3835b06f2 0x126628a86730fae 0x190c138845f07d5 0x82c07485fb0482) (w 0xfc21188b087d7 0xfac08283910d42 0xa84489820d04ca 0x1f5c3f8849908de)) (q (w 0x19fc33985c70b42 0x11fc29e83230a2a 0xc177818b04a2 0xde41bb830b051a) (w 0xc8e005835b0f9e 0x7ac4f3805505cd 0xadc2e38493020a 0x10cc28a86a10cfe)))) (q (q (q (w 0x84441c823901d2 0xa7419186ff0486 0xd6c0c587cf06f2 0xbbc1288bbf0006) (w 0x2c00182bd0016 0x143410b8bc084a3 0x62c42d8239057b 0xfae25186f28647)) (q (w 0x10422fc1eb1665 0xcec0c5878f0482 0x1cf2020c8a91442 0x82c10b821f1782) (w 0x56c26483e30082 0x29cc23a837702a6 0x3a42d08813056a 0x19fc33a8673053a))) (q (q (w 0xe2c28a886b0d42 0x2d1c0c5835b06e6 0x22a415b800b08ce 0x712020c2510006) (w 0x1f5c33f85c70f46 0xddc185828d0ce6 0xd6c28a86751026 0x10424cc49d10d6)) (q (w 0x106005825108d6 0x62c1058b110481 0x1e2c26580e91712 0x4bc47780ed01d6) (w 0x1cbc377878d093a 0xd6c435828d0082 0x171c128846b0006 0x1f5c33a88130cfe)))))) (q (q (q (q (q (w 0x10600585150ce6 0x2d5a097c54909ed 0x3244ba87350e4e 0xe3c05180ed0196) (w 0xd6c45482b70d42 0x19cc3eb82510006 0x2c28a867d103e 0x10457f849d014e)) (q (w 0x127439940418016 0x29e1388ad48147 0x82c419845f0481 0xf54539815b043e) (w 0xd6c4358377053a 0x1a84074818b1442 0x94400188a9056e 0x19d4409867f0b42))) (q (q (w 0x104065800b0a2a 0x154458b8b7c851b 0xa344d08bc70592 0x22a415b86a101d2) (w 0x944001800b0a7a 0x712020c041088a 0x171c434825108d6 0xc2c33987d70cfe)) (q (w 0x145433a881306ee 0x12743d1886b06b6 0x2c02080a30016 0x2c02080a30196) (w 0x2c38f8b068083 0x126400182510082 0x2e128846b0016 0x2c0e2c0b7035d)))) (q (q (q (w 0xe00182510082 0xc3b584a50e25 0x1064a687208017 0x228a128c00b11a2) (w 0x744144428d8ec2 0x3ac4ce821e83a3 0x16445f24499841a 0x16420e849903a2)) (q (w 0x2e6c43b449980ba 0x3ac13744b9896e 0x97425c426f86c6 0x17424c815d0b22) (w 0x107413781ff00b2 0xad40ca86248933 0x1bc41dd80d301b2 0x1b1c2f0813f05e2))) (q (q (w 0x9d41ea83470a9a 0xc1c226825d04ca 0x98c5da82890896 0x171c3f886050caa) (w 0x1d2c20e85bd0b8a 0x12e227cc1ff0f32 0x422296c25d04c6 0x1d5c35484f90932)) (q (w 0x1074252874b0f32 0xda42e944f9916e 0x9040ca862301a6 0x222424845419422) (w 0xf34117807b0362 0x4fc50885410a1a 0x16c0e8869d04e2 0x1c94222801d0042))))) (q (q (q (q (w 0x1f4c08141d18b6e 0x1626076803f079b 0x1c3c29681d10b21 0x1ae42db87250e3a) (w 0x2af424941d184ca 0x9e41198895040e 0x247c0c085410d2a 0xe2c2db87250416)) (q (w 0x22ac1838a5a840f 0x17bc3eb87f1103e 0x16dc10386f90bd2 0x81e00e87250716) (w 0x14043e888170df1 0x9e4508820684f3 0x178434e8591003a 0x7dc100828715f2))) (q (q (w 0x98c13286b903a2 0x9bc38e870f04ba 0x16dc2c480550e4a 0xeec1c741d18716) (w 0x81e30b85e312fa 0xe4213cc4630a59 0x178c10383bb01da 0x11341a38279040f)) (q (w 0x1f5c32a844b060e 0x74408485bd0b8e 0x1c7438c87250b6e 0x15cc08a84f90e1e) (w 0x106020847f0716 0x20c42fe818d1089 0x81a0c6c41d0512 0x129439841d1868e)))) (q (q (q (w 0x2c020870d050f 0x15cc27c400b84a2 0x1c0c36b86db0c8e 0x2c00b800d0026) (w 0x1e22005c00304a2 0x1da2020c79d110a 0xeee3b98251910a 0x10227cc57311a1)) (q (w 0x143c44041894a 0x1c5a296c79d0ed6 0x1043908713000a 0x285a002c0030016) (w 0x262c0e78545006a 0xaac44688d108ea 0x46421c89848017 0x22bc00181250ae6))) (q (q (w 0x2634366404188ce 0x171c3f8865504c6 0x42413982750b7a 0x126620e84991062) (w 0x1dbc0ff80410eee 0x119c001800b0e7e 0x1262020ca1f09aa 0x2c1dd449983fe)) (q (w 0xc02083bb88ce 0xd9c3424041800a 0xb0429a85899172 0x1c0c447848d0382) (w 0x11d444681cf115e 0x7022e7c4670556 0x14c42a48a430b12 0x173c26a84990f76)))))))) (q (q (q (q (q (q (q (w 0xaac4468475039e 0x1d6c3d68467115e 0x162600187730e06 0xeb44c5803513f9) (w 0x173e23382ab111a 0xc3b985890f22 0x2bd2020c0050082 0x1c4a2c4c3f5080e)) (q (w 0xc02087210016 0x1caa020c00508ce 0xc02087390016 0x2122002c00508ce) (w 0x2b92020c0d306d2 0x1f0c08145d380c6 0x17ce01a83888bd3 0x28aa2fac2b30792))) (q (q (w 0x2fd422545f9883a 0x17e42a5460f9582 0x183c1ea88010e4a 0x1fc440f810301d2) (w 0x19fc339867d0b8e 0x144c12584a90a2a 0x13842b845f9800a 0x1b4c20a858a8c1f)) (q (w 0x19f440f8ac10896 0x4da2c5c46d0a2a 0x3a420a823b0fee 0x171c40f81030896) (w 0x5ea308c67f0cfa 0x74c00786e91316 0x228404880930106 0x11143088213028e)))) (q (q (q (w 0x19fc2e3810301d2 0x19f440f844b082a 0xa0c132873c8123 0x142431f84488127) (w 0xa0c2bf41478362 0x185e25480048c23 0x2b0435c80930121 0x1514203840b07ea)) (q (w 0x207c001871307aa 0x40c074893f0cfa 0x92c28a867f0b8e 0x24fa048c6d70a26) (w 0x15fa0a3c6d7028e 0x111428981471022 0x40c074809117ee 0x1c3428a867f0b8e))) (q (q (w 0x144c2fc824b0c2e 0xb242e94091800a 0xcac4584147832a 0x12dc23182888657) (w 0x173e2e7844888c7 0xc25487130e2e 0x4b2002c0050122 0x102c038c07101b2)) (q (w 0x24635386c51652 0x20c07288b30231 0x25c088810d00d2 0x1a60398129025a) (w 0x19b2072c0d90bd9 0x2232038c5db00e2 0xac423d45d388ce 0x37c1c142b18992))))) (q (q (q (q (w 0x14cc1b385c9145e 0x13741038af88bf3 0x25942258307089a 0x1fc415a8655104e) (w 0x40c2de85c70fae 0x1ddc59f841d01d2 0x1dcc3b4824710ba 0xc23f873f0ede)) (q (w 0x2aec5d146178316 0x91c45a8b1e8c53 0x15143e0863d8316 0x102c07486290a86) (w 0x190e55d8ba88c53 0x183a336c2470229 0x1a14049c7bb0126 0x190c2a1866d0d9e))) (q (q (w 0x19542258415083a 0x101c31481030b8e 0x183e1ea840b07ea 0x112c18382070899) (w 0x225440f832104f2 0x133c34a86970d0a 0x1c0c3dd8b110ab2 0x9c412387ad0eb6)) (q (w 0x11fc07481b7152a 0x14cc29185090316 0x1fc40a446298a62 0x1eec08185bd0fae) (w 0x190c29886291576 0x62c1da854f0a96 0x15c44868b628293 0x18a6267857f16a2)))) (q (q (q (w 0x1e741588adf0afd 0x75457c859102c2 0x99436786290382 0x85c2a6821f02b6) (w 0x6dc105850d0a1e 0x1c0c3ad87ad0482 0x3a407580ed0c22 0x26c20b0c1490316)) (q (w 0x15fc49886cb082a 0x6dc38186290382 0x90410b850f0a1a 0x6dc2a682650d9e) (w 0x16f43eb81490316 0x21fc3dd42b18206 0x1fc43eb82710506 0x1aba308c1030b7a))) (q (q (w 0x2d4a314c34b15c6 0x135437884fb027e 0x105449885710c7e 0x1c0c06c8629089a) (w 0x2e8c59a84bd0a62 0x171c32a85c30cca 0x15fc298854d0206 0x19b40b086110562)) (q (w 0x1430b860f0292 0xfd4203868482c3 0x183e14981a48563 0x190c22583d50291) (w 0x1846469863c8293 0x1b3c20a841d0125 0x102c2a182b10896 0x19c3ae409387aa)))))) (q (q (q (q (q (w 0xd2c35781471782 0x2a3428682170432 0x1c0c0c5844d0afe 0x73c0e581a48a87) (w 0x7042a6818b0c53 0x14c45468931042e 0x150c20a841d0f76 0x40c02a80e90126)) (q (w 0x52430887030212 0x5842f785c5103e 0x24e00286170316 0x185c049866d0f21) (w 0x1fe44a34093800a 0x1400180930e72 0x14cc4b386848127 0x29842a581498a0e))) (q (q (w 0x5861fe814d075a 0x123c40c81811111 0x62c2a583b50a12 0x5340b087728a87) (w 0x1a0402941618006 0x1f0437880d90eba 0x5042ed81fd0292 0x66413280870d9e)) (q (w 0x21e1d683fd029a 0x86440c8a2f00dd 0x2cd2037c50d0a1e 0x21c36780f701ca) (w 0x1dcc0a6870304ca 0x15d439c8003029a 0x2c440db4087829a 0x15340198ab481cb)))) (q (q (q (w 0x50406c86f1025a 0x21c0b0403387fa 0x2c12043c0050126 0xd843e8832704ea) (w 0xad44c8830709fa 0x207c33987f1083a 0x112a049c5150cfa 0x14c44c28415107e)) (q (w 0x19f440f80930eee 0x1dbc39587690a2a 0x11b2049c0030e7e 0x1b4a096c3f5080e) (w 0xf5420586c51582 0x5861ea89ea8293 0x22240f588d3036d 0x152c1da848f1032))) (q (q (w 0x19fc2e3818b0292 0x1b120a4c67d103e 0xf5420583f50b16 0x14c4415854b0636) (w 0x62c04982650292 0xadc1e640938a2a 0xed42a1881901d2 0x10742cf8ac107aa)) (q (w 0x10e457341498e7a 0x26142a5831b0882 0x1cbc0a485311056 0x2d1c3a040938126) (w 0x55c28682171782 0x4b20a4c18b151a 0x6940e5854d149e 0x87c5e084e102b6))))) (q (q (q (q (w 0x55c28682170fc2 0x2a34298818b0416 0x3a402a81490316 0x168413281030212) (w 0xc28a867f0b8e 0x2f045a386fe825b 0x52636d850d042e 0x119c2c5c16f0791)) (q (w 0x26a40a48a8c8bdf 0x62c289857f025a 0x24e00280870126 0x135424987e1125d) (w 0x13f43e8855504e2 0x1fc43eb841d056a 0xff420286c0825b 0x90400b8b108293))) (q (q (w 0x51c10580690c8e 0x16c10f86a306aa 0x118c2c8801d0042 0x1dbc36087770282) (w 0xad602a81490e7e 0x1534098850502bd 0x5f40e681cf0252 0xcc14481f1034a)) (q (w 0x62c1208b7d04e2 0xcec30740338282 0x1f8410f881902b6 0x4a60c5820b0a1a) (w 0x2df401984a30d8d 0x4a40a4818b056a 0x3ac076826300aa 0xc081810901d2)))) (q (q (q (w 0x168430385c704ca 0x123a019c5150cfe 0xa5c40c4129970a 0x6e409441318536) (w 0x22c2094c18b02b2 0x117c510417d807e 0xce2198032839b 0xad621983fd0a85)) (q (w 0x117e2198b7d0dfd 0x114c3f383191525 0x1434287854d02be 0x10cc1fe845f0a12) (w 0x17e408d415f8282 0x4cc22b8459027a 0x2064444827f03da 0x143410b82190fc2))) (q (q (w 0x117c21983fd0316 0x1cac4d482b502be 0x1404380030066 0x9a443b40058126) (w 0x6b457c403384be 0x24e2c8808788c6 0x14e07b806500a5 0x19ba08dc1491065)) (q (w 0x34c3ae413381a6 0x6b608a876882bf 0x102c2a542b58006 0x115e1d6868a88a7) (w 0x115a22cc3ad14d9 0x212222fc005016e 0xe1a231c40b0d0e 0x141c2a1c81905aa))))))) (q (q (q (q (q (q (w 0x102c231854b0a0a 0x2dc22f86c50aab 0x2b0a2fcc0050186 0x141428485231366) (w 0x148c3eb87f1133e 0x24a308c4530c1f 0x185e05d80c700b2 0x17e422f81850f21)) (q (w 0xb6445486f48bf3 0x11860a08a5d08c2 0x183c08c85470de9 0x118420a84310852) (w 0x11860c580030282 0x118438984a90ee5 0x1b0428a81490ce6 0xc2fc87730ed2))) (q (q (w 0x118600280c3016e 0xc1c0e8c1d1010d 0x181c35e8ac1089a 0x19f440f87d70cfe) (w 0x145433987f1131e 0x62c3084547883a 0x19cc2a385f9883a 0x1bd2307c47f0a2a)) (q (w 0x18ec34b852b027e 0x1abc1a385e3040e 0x236c183844d010e 0x17e42fe86490896) (w 0x1eb43ad86cf0816 0x81e20e847f0c1e 0x81a295c18b0259 0x118400280c3016e)))) (q (q (q (w 0x151e2a386ce840f 0x1f5c33f860703a1 0xc1c33987f1131e 0x74633e881f083a) (w 0x742307c41d0c21 0x2dc23f846300ee 0x207c20e844d1582 0xa52308c5150cfa)) (q (w 0xe1c0788643855a 0x65422985071456 0x1fc4205841d0c1e 0x30c30885468c1f) (w 0x744226461188fe 0x107433e881f1582 0xe1c1568b3483a3 0x1fc422985071456))) (q (q (w 0x41a338c40b083a 0x16f430b8087167a 0x185e05d80c70bfa 0x1eb43ad87210ce2) (w 0x2dc23f85470c22 0x14103824b0186 0x74428a420788c2 0x1184103873f0ee6)) (q (w 0x17b20e8c47f0006 0x24a029c3ad00a6 0x24e05d80c701da 0x154405b812900a5) (w 0xb24285881880a7 0xeb42f688490253 0x1544029857e840f 0x15fa230c00503a2))))) (q (q (q (q (w 0x151e0e885510b9e 0x25040ca80f710dd 0x1c0c2e7c3ad0bda 0x2dc230824b0a8e) (w 0x140e885510afe 0x1a431583a088c3 0x164402b86a306aa 0x31c05b8055010e)) (q (w 0x1dbc39f81490176 0x30c36081410dce 0x181c04985c7020e 0x1cfc3b985150cfe) (w 0x1a600280030ede 0x1a40a4c4a90e25 0xc2bf84610ee6 0x1c2034c1d10aa2))) (q (q (w 0x1a9c09f8091028e 0x1caa038c6c50816 0x1caa029c00300a6 0x246034800308be) (w 0xe5441380590655 0x47c5604147820e 0x1ce400286bb0b3e 0x47e03480910e5e)) (q (w 0xc39585f91475 0x19ca0e8c0690e72 0x74412585150c1e 0xc3958005016e) (w 0x24439787390db6 0x2872048c11f00d2 0x12dc36c811f81da 0x181c2e3828904d2)))) (q (q (q (w 0x1c3428a81ff0cfe 0x14e393873500a6 0x1cac36d80b7040d 0x14e02986bb0006) (w 0x15fc029824b0b9d 0x1cac2a88005016e 0x1a439c86db0006 0xd9c48540538122)) (q (w 0x2aea034c40b0a66 0x19b402940918c7a 0x6f40f8884683a3 0x236c02a86a30352) (w 0x17f42de8649020e 0x1da409680e9083a 0x91c0a6818b0122 0x14c00181d10dce))) (q (q (w 0x15e41d7868a829b 0xeec252852c83a3 0x2dc00181d10e2e 0x5340298513000a) (w 0x212448486b88657 0xd6426a8a1f0762 0x30c05b8391104e 0xe863f887d7083a)) (q (w 0xeee35c8a3d0a81 0xa3e14782911155 0x12dc2e8815d0b39 0x24c0c6860104e6) (w 0x3b4063859103fe 0x8cc1dd828f0176 0xec408a812d045e 0x1f5c3f8898f0742)))))) (q (q (q (q (q (w 0xa3e20e80c3016e 0xda41b38301052d 0xb0416482ad054a 0xec417582ed0706) (w 0x233c0aa82988523 0xb5c28583690922 0xa441c18389005e 0xf541a282918762)) (q (w 0xa3c324844b089a 0x14c002841d016e 0x942147c32b029a 0x13d44e442518006) (w 0x2ec0638147104e 0xb5e3f887d7083a 0x12dc2e8815d0339 0x24c2c8818d0c02))) (q (q (w 0x5fc16b80ed01fe 0x7fc1288617025a 0x1cfc05d80c708fe 0xa3c00187130ede) (w 0x24e0a6800500a6 0x2b9a096c7010231 0xd9c152807b066a 0x21241c482910a16)) (q (w 0x74439785130ff2 0xc35d872b0816 0x2b7414c414d816e 0xab4285836905a6) (w 0x5761c483830522 0x12e40a380ed0db1 0x97c2e387d70fe2 0x112c32a864904d2)))) (q (q (q (w 0x1c340ff815d07aa 0x2e406087f9128e 0x1cd4289847f029a 0x1cbc20e86db0e4e) (w 0x2dc001872b03a2 0x14e049800500a6 0x24e2ba870b0b9d 0x1b4c362857508ad)) (q (w 0x92c04984568183 0x1405b870b040e 0xeb4231409380a6 0x1405b80930aea) (w 0x102c0978bbe8127 0x17c038412f8dde 0x1e54083812f0e2e 0x1e4428a867f0b8e))) (q (q (w 0x14c06180c10126 0x114a02fc005016e 0x150c03740718a62 0x62c546850d0a1e) (w 0x17c074818500df 0x24c3c886ef0f2a 0x14c06180c10816 0x1da202fc005016e)) (q (w 0xc02f87770236 0x17e00280c300a6 0x24e222857f0aa9 0x2dc0498a030f75) (w 0x14c00280c30da6 0x2bc4596409380be 0xab41c38a0b06b2 0x3a407880f70036))))) (q (q (q (q (w 0x6e35b847f00de 0x2dc00d80c30c31 0x1b3c28a86730fae 0x110449a401b8186) (w 0x101c23680c189c2 0x14c4061801b07ea 0x20414281ee8037 0x49c27181870406)) (q (w 0x79c40c411b827e 0xab41c38a0b06b2 0x1bc07880f70262 0x2abc40d41278816) (w 0x4c0ac8a8d1646 0x49c00b8157001a 0x49e05b847f0316 0x102c05b8aad0891))) (q (q (w 0xe4c20d817c825f 0x41c09783590722 0x1f5c09380bb08fe 0x145433f85c70ce6) (w 0x190c1c3412f818e 0x8ec11f850f032a 0xa0c297840b0bb6 0x51c074812e828f)) (q (w 0x1f5c05b81270496 0x17c00d85150ce6 0x1342093c093000a 0x2ab41528a4f0c52) (w 0xb7c2058531070e 0x4be20583871092 0x2e2c047807d0899 0x90203ec2010696)))) (q (q (q (w 0x1a142b1807910e6 0x290c24782c9052e 0x142c1b483671032 0x102c0c5812f0a1e) (w 0x2532038c70300e2 0xe1c28788bb0c7e 0x14c40a38b35055a 0x1c439087030816)) (q (w 0x49c05b80710496 0x6e04980050036 0x1c648b84cf0381 0x2be420d83b90dc1) (w 0x15c22685910b2a 0x8041a58aa71716 0x19f440f867f0c0e 0x1e628a867b0cca))) (q (q (w 0x20c160834f0685 0xe5408c841509c2 0x46c01f88cb07f2 0x1e435185a9027e) (w 0x1b9c3b7873f020e 0x19cc3eb867f0b8e 0xfe0cc80030a2a 0xb2414b80670d45)) (q (w 0x16bc40c8bc100fa 0x161c28682170432 0x3a407680ff151a 0x31c05b818b007e) (w 0x1b04373873f0176 0x19fc2d986070186 0xc28a867d103e 0x1dcc00187770292))))))))) (q (q (q (q (q (q (q (q (w 0x1402980030036 0xec40ae401b80be 0x1c2c06186d30816 0x14c00280b70036) (w 0x13842208898807f 0x6c27c803e80bf 0x17c073812c807f 0x1ddc36085730a62)) (q (w 0x30c0298003007e 0x19ca00dc01b000a 0x14541ac88191696 0x19bc15683871416) (w 0x1bc07480f101ee 0x1405b8bc30db6 0x14c39e80030e56 0x2b9a01fc01b0e72))) (q (q (w 0xfc1fa84070182 0x1cf429880030e56 0x2b9a01fc0530036 0x1cf202fc3f5080e) (w 0x6c395803f09f2 0x25a01fc00300a6 0xcd400a406780fe 0xd9c1c0406f8622)) (q (w 0x143c11c407987ea 0xc041b3851080fb 0x1252047c15702b2 0x24e2728193059a) (w 0x25e1d6834d08b5 0x116a060c0a901bd 0xa6207fc3ad06a2 0x7cc144411b8602)))) (q (q (q (w 0x2dc556412784ea 0x2dc002871a825b 0x141c2918aad0c8a 0x207c22583d50a96) (w 0x1454339867d0fe2 0x1622002c41d043a 0x2f142a584671486 0x12a4501849d0a62)) (q (w 0x24c57a412f8892 0x1b7418e85331432 0x58423386d70a96 0x22bc20e80050e1a) (w 0x119c23a85d3039e 0x12a424e8bc50556 0x160c28449025e 0xfb2049c2c305d1))) (q (q (w 0x17443640bf817e 0x1f5c2a9844c80bb 0x263c3da412f8fe2 0x526285847a828f) (w 0x53628882211559 0xda41b380150531 0x290c5dc8545029a 0x174c01f88af08ea)) (q (w 0x2f14155853108ce 0x14289849d0afe 0x165de8449088a 0xb9a0a6c50b115d) (w 0x160c2c841578556 0x58624e86c882bb 0x15320bec00f0531 0x56444641878a0a))))) (q (q (q (q (w 0x364505418d82a6 0x223413281610816 0xaac58780a302de 0x87a0c9c00505de) (w 0x4b6105850f025a 0x9040cec0f70531 0x14c442d85c90a22 0x634072854a83a3)) (q (w 0x2ab41b4819c81cb 0x6760748103016e 0x4b40e8857f01ca 0x144c446815b033e) (w 0x19fc2d085c7088a 0x102c0c9818d0a2a 0x2c3c051826502c2 0x4b617784cb000a))) (q (q (w 0x62412080a70349 0x42414d80e900aa 0x282c05b80d30206 0x19fc2e3850d08e2) (w 0x60c07240a78a2a 0x144c371857f019a 0x4b4265818d088a 0x9940b0840b014e)) (q (w 0xaac58780a30326 0x171c0ce800505de 0x64c0c685150cfe 0x28c13281610816) (w 0x21400282ef161e 0x28c13281610816 0x1417782ab161e 0x90c10884ea810b)))) (q (q (q (w 0x2140c583eb007e 0x5b401f40a7800a 0x21405380e58ba6 0xd9c4864005800a) (w 0x29e24e8bc4810b 0x4b607682bb0729 0x179a0adc3631049 0x2a7c5134145828a)) (q (w 0x19406782ec831b 0x1e41b4816f0cce 0xeb41558a27031a 0x12743c583fd05de) (w 0xfc0c6c005014e 0x6760028bbe8327 0x7462a687510455 0x79e0c58243158d))) (q (q (w 0x17b40aa8bb7011d 0x141c2858129054a 0x23e1d6894113fa 0x1940b280e10d21) (w 0x4c454188790592 0x3741f5824303ce 0x64c224808f01aa 0x23e0c6819d075a)) (q (w 0x63407280050309 0xb241714005811e 0x1e406a8299019e 0xff41d68179144e) (w 0x132c0c98175000a 0xaac0a9847501ca 0x63404784670ba6 0x293c18c81d0800b)))))) (q (q (q (q (q (w 0x258c1c485070a1e 0x102c06d84730a2e 0x38619d84ec811f 0x39621683a7072d) (w 0x794251814b0f31 0x272c2b384928253 0x5e613387b08263 0x6361d585190ae6)) (q (w 0xea452a41938f6a 0x7461228a24833b 0x64e3bf81930e6a 0x1e8c0c981290f59) (w 0x64e24e81298efe 0x1ed41d5851d02f1 0x5e44e1873482f3 0x1ed43bf81930f5a))) (q (q (w 0x64e1d5880a82f3 0x636122818d0e69 0x1eb20f7c2670e69 0x1dfc3da818d093a) (w 0x7ba094c1790252 0x7ba0bcc7b10fba 0x3f44b6882f048a 0xea452581790c42)) (q (w 0xb143d141798f62 0x9040bf8487031b 0xe741cc82b70a1e 0x19cc138865701f6) (w 0x12c425785150ff6 0xe9c3d881790f5a 0x2aa20bcc77f0252 0x1e8a0bfc77f01f6)))) (q (q (q (w 0x9040f7c18b093a 0x9c4254871d02fe 0x145433987f10aae 0x4a425784b301f6) (w 0x15e428c417f8efe 0x5fc3d683a903e7 0x1dfc217877f02f2 0x9c407d823a82f3)) (q (w 0x5fe25784b30aae 0x1fc40bf824303c9 0x8443bf85150ce6 0x7460e8877e83cb) (w 0x7460e881e50f59 0x143c1cf84a10319 0x51c07d841502fe 0x144c38e824b0aa2))) (q (q (w 0x5fe28a86730fe2 0x1794010835f0b71 0x7bc120820b043e 0x12c40818109007a) (w 0x19fc2d085c70ea6 0x12cc2ab82710cea 0x260c3b780cb095e 0x1fc40a380fb082a)) (q (w 0x1cd42a885150ce6 0x1dfc09481d102fe 0x91c4f784f6828f 0x91c24f871c82ff) (w 0x63616287a3144a 0x1dbc3ec8303145d 0x10544c787c50d26 0xe6c1cb862101d2))))) (q (q (q (q (w 0x212c25984ad10aa 0x240a0f2c3ab031a 0xd943b780cb07c2 0x12cc25681e506b2) (w 0x7be20a8ace83cb 0x1dbc065891d0c3d 0x1a642e3835906ca 0x1a5c40f86931026)) (q (w 0xe141998ab88407 0x27741568079001e 0x188407481e30ede 0x80c42a839b072e) (w 0x1ec44c786990b8e 0x6340f7884b03ca 0x1cd40a387ad0756 0x4a40bc878d03a2))) (q (q (w 0x12fc3aa41298efe 0x5e62ba89de828f 0x9020c6c3f11749 0xc39641d180a2) (w 0xc32341e58e56 0xafc1cb41ef800a 0xa62101c42b074e 0x20b4525820793a2)) (q (w 0xe9c1a682bf0406 0x10ac20942218856 0xc08c4251874e 0x142c1cb4119934a) (w 0x8c1bd428f88f2 0x19542e380c90212 0x212166c64b1026 0xb2c246408587ee)))) (q (q (q (w 0x3d414a42cb89c2 0x7c08142d781fa 0x9844db401f820e 0xf44c342df84d6) (w 0xc064f881030212 0x153c2a685310afd 0xc46233848c8607 0xddc01e80230e99)) (q (w 0xcae081810906f6 0xe5a1b1c50f072d 0x131a1d0c2970532 0x2a2a1dcc5e10cbe) (w 0xbc44f43bb848e 0x5540ac8490805f 0xfb637582c507d7 0x104e396800503c9))) (q (q (w 0x2a8a229c40314cd 0xcf609d833d0682 0x134c0ac81530c59 0x5640a981b308ee) (w 0x1bdc0f783ec82b3 0x4c0068017093a 0x4c00b800d0eba 0x117e251875c88af)) (q (w 0x19ba22bc45702b1 0x115c379446184ce 0x5c006875d0946 0x1b410444578026) (w 0x191a0d3c1a71702 0x5c00680031126 0x69a104c4570026 0x6e40aa81530366))))))) (q (q (q (q (q (q (w 0x69e01f83ec82a7 0xfb20a9c24702a5 0x115a0d3c1a70412 0x69c0ac415382a6) (w 0x127c25286f70de6 0x3400b81530c46 0xffc06f400d8026 0x123c52a88888027)) (q (w 0x129431241538d12 0x69e07d8a8c82b3 0xe7a0d9c0fb09fd 0x127459141b9887e) (w 0xfb600682970413 0x188c1f68ac90d09 0xbd417c828903fe 0x14721f6c00d05fa))) (q (q (w 0x14441d5839b0462 0x3414c82970536 0x14543ae42318a62 0xfb430086770462) (w 0xa5c1d1839a8463 0x1f921f6c00d0532 0xa6c22bc4a3113a 0xbf417a82f9052a)) (q (w 0x8c61188463801a 0xa6414b83ab12b1 0xbf417c82310d0a 0x14fa118c00d05ea) (w 0x14f4231446d8982 0x84440d44638eba 0x8444df846288e7 0xa6c14c84730ca6)))) (q (q (q (w 0x11862308463801a 0xe8600683a30741 0x244c3338a970fc9 0x16fc428849d0946) (w 0x82c1d0864703c6 0xa6414a829b0a22 0x3417e82f505f2 0x1d74231866f0a62)) (q (w 0x9c4230865314a6 0x6e4074843f0462 0x6e60068299052e 0xa5c07d83ab0735) (w 0x188a118c00d0532 0xa5c43281ff0412 0xa5c5204209801a 0x199a1d0c00d0532))) (q (q (w 0x84418e849d0302 0x178c0e180870cde 0x194c1a383d50ca2 0x25d4226844b129e) (w 0x19f4303881f138a 0xfb432385150cfe 0xe7c21789270afe 0x82413a827301f6)) (q (w 0xbf414586210742 0xa6417a82f9052e 0x1d740dc8659001a 0x3242c841b98462) (w 0x130c29f4209817a 0x12340f484ee8463 0xffc1c0428b8922 0x56644e8158863b))))) (q (q (q (q (w 0xa5414d83b10232 0xbf417a82f90372 0x99c32943a1801a 0x6e4230c11907db) (w 0x3417e82f505f2 0xa6c29e815888c7 0x566006829505ea 0x564329840b01bd)) (q (w 0xe8423183850702 0x3410e8299052a 0x26940f783ec82b3 0xbf417a82f90372) (w 0x5660ac875d001a 0x22741d881ef0eb9 0x117a1d0c29b0702 0x18941c083ed8762))) (q (q (w 0x269414c82950742 0xbd417c82fd0372 0x1b41ab43a1801a 0xa5422fc2e305d2) (w 0x3417a82f9052e 0xe1400981590c46 0xe8410e8299052a 0x7bc44e4013801a)) (q (w 0xec41f6875d0fca 0x269414a829b0026 0xbd417c82fd0372 0xbf40dc8461001a) (w 0x4e00682f905ea 0xa5c14a889708bd 0x19bc00682f505f2 0x125c59141598026)))) (q (q (q (w 0xec408c889d0c4a 0xa5c14a829b02b2 0xbd417c82fd0372 0x7bc22b4119801a) (w 0xa5414d81190eba 0xbe417e81b9134a 0xe0208cc00d05ea 0x11cc14541598762)) (q (w 0x127c3f28667113a 0x19bc08c8623094a 0xa5417e829b0026 0xa6417a82f9052e) (w 0x2acc44e4013801a 0x3c009411985c6 0xd44067801903df 0x18e031806685fb))) (q (q (w 0x5ea033c2c113a5 0xe861c484590072 0x5ec1558a89144d 0xd61d783a1006a) (w 0xe0451782ab02f5 0xe601c85f28743 0x5ec1d082ab1511 0x2a041ce417b8072)) (q (w 0x123419f83968743 0xcec19f839c87db 0xfec1f7800e88af 0xda44eb44598072) (w 0x11862138a8688bf 0x1eca231c3f70705 0xddc05e8375094a 0x11ce40983e106b6)))))) (q (q (q (q (q (w 0x181c33287ff1201 0x113c32a864f04d6 0x238c2398309061a 0xdd410480bd03f2) (w 0x1cb41ad811f06ee 0x204c4bc87350e4e 0xc261f087d904c2 0x193433b85150e71)) (q (w 0x171c1d5830888e7 0xc2632584730caa 0x11ce4d182bf001d 0x2074337821b11f5) (w 0x119c5e38a99168e 0x86e37f8bc30146 0xcd402680b1040d 0x1a24145845707da))) (q (q (w 0xb141d58a1f08ce 0xbcc19a8066840f 0x1c32033c48d0516 0x1cc425283ed928e) (w 0x1ce41d586db040e 0x11ee24f83ec840f 0x15e439782070e66 0x1ce41d585191016)) (q (w 0x1cca103c1e50436 0x129424f87310ba6 0xccc1898ae6890f 0x136c1ee44958782) (w 0x15ac02f88008943 0x17e141873b0ae6 0x17c0f2828312a1 0x81a02fc73b0ae6)))) (q (q (q (w 0xe6a103c73b06e6 0x27744c1843708e6 0x127c38644af86ca 0x3ec25744b18e66) (w 0x12c4029872d095f 0x144c3fc873d0db6 0x17c39d82070e56 0x144c10387f9128e)) (q (w 0x20a41018ae680a7 0xa2a02fc3b306ca 0x80e16284670442 0x3d422a89d10cdd) (w 0x1464411839701fa 0x17c10180670a16 0xecc36d83cf058a 0x11e418c802e80bf))) (q (q (w 0x1822017c16f08ee 0xd1c12c420387c2 0x9660888ae6840f 0xe22259c5e9089d) (w 0x86c20942dd85ba 0x1cbc1ea89ec8437 0x131e1f985ea8827 0x104c189834d15ce)) (q (w 0x2b9a209c21b0e76 0x131c02944cf869a 0x13462f58052898f 0x1cbc20984c70e71) (w 0x131e3978313099e 0x133e20985190e71 0x1c32270c3f70bd5 0x14c39583091576))))) (q (q (q (q (w 0xd141ea844f09c2 0x1ce402984c7099e 0x3ec54344e18826 0x22c012810889d7) (w 0xd941cb402580b6 0x1fe4267408b874a 0xc4c270840f06e6 0x14c26384450a7a)) (q (w 0xc8a267c4130e72 0x1cf40d484e18392 0x1b6c295818b1516 0x24e409f813889db) (w 0x1cf449a828306ae 0x1dc417881bf0a4a 0x2f427687330f7e 0xdd41bb870d004e))) (q (q (w 0xbec1db83c5078e 0x103c208835b0612 0x145c1d882e10ff2 0xc4c24a87350e4e) (w 0x204c26784450a7a 0x113c32487d70c96 0x14c263834507aa 0x11ec184c4130e72)) (q (w 0x23da1e3c4130e72 0xb4c1e18491045e 0x119c092889d15ce 0x15f4189851f143e) (w 0x14c29e84c7088a 0xa1c26784130e72 0x251c38683c70e66 0xc2618484130e72)))) (q (q (q (w 0x103a1e1c50b1139 0xc4c17d83310116 0x2b9c1d584ea8663 0x1114184872d0662) (w 0x1ce4029853d098e 0xc2618984950826 0x14f4029821b0e71 0x9e013860c8437)) (q (w 0x2774155847305c5 0x3cc00943318746 0xdd40138376878f 0x104e5e38012881f) (w 0x11ee2878237073d 0xb1423381e90921 0x5e224ac4e909de 0x115c4624179885a))) (q (q (w 0x6ce09f81b2885b 0x103a263c2cf0735 0xe1a207c35b082e 0xe1e155836901a6) (w 0xa5a099c0d90265 0x22c52b85d70152 0x76c4c88ad0899f 0x76e292855913c2)) (q (w 0x13a61c08ac507a5 0x4ec09b808304b1 0x96629b8568826f 0xe9451784cf1379) (w 0x7ac27744cf86ca 0xab416b899a89d7 0x4be20e812e89db 0x2baa18fc3bd063d)))))))) (q (q (q (q (q (w 0x1eca1dec1fd0852 0x13d61bc83770616 0x220a27cc2c915b9 0x12a43dc451786de) (w 0x5c458789150e46 0x216c275848e8a3b 0x84412d82270466 0x89c11a85968a47)) (q (w 0x7ac120452d8422 0x148a297c191111e 0x5c23384910676 0xdb41b48507036a) (w 0x8cc1134523815a 0x119c12d45418422 0x150e1b683690a0e 0x150c2a08523091d))) (q (q (w 0x2cda291c467015a 0x844291851111aa 0x6d40dd801708ce 0x1f1c11184a68a83) (w 0x9542a0852d0152 0x148c28882570a6a 0x9561088467036a 0x95e17d8a430a75)) (q (w 0x231a253c26d0d81 0x61433a83e70fb2 0x25cc28a8a030c32 0xa2c16a82d308b6) (w 0xf141e585370af6 0x147428882570032 0x8ac48a80d1015a 0x11e423b8319097a)))) (q (q (q (w 0x6440e081711536 0x5c10884670316 0x1594275418584aa 0x2a405682410a22) (w 0x123c248833b0422 0x8aa054c467030a 0x3c429740ad82e2 0x95405480ad0382)) (q (w 0xbe200bc211002e 0x2dd4248828b032a 0x5c10884671772 0x61623384f88153) (w 0x61432381df0cc1 0x2a45dc8243002e 0x2ee414b40a988ce 0x12340aa819503bf))) (q (q (w 0x55600b8467091e 0x138c42d80b3164d 0x2a6c054881b0a62 0x2a60aa821108ce) (w 0x227423b84f91329 0x14441b882f709a6 0x5c108846711aa 0x13e414a40a98152)) (q (w 0x5c40568479006e 0x55600b821108ce 0x61414b82f90515 0x554054801708ce) (w 0x77a054c4671772 0x6442978491009e 0x5c10884670152 0xf2414a40a9801a))))) (q (q (q (q (w 0xa5c0ba815588f2 0x119c247848d032a 0x77e054800d002e 0x5560aa81750025) (w 0x5c4056837d08f1 0x22242b2885b0a22 0x1244027852f0482 0x8442338155032a)) (q (w 0x77c054800d002e 0x77e1678adc8153 0xa5401b89950455 0x11e40ba81b8806f) (w 0x5c10883eb006e 0xb1423380a903be 0xdac46440178152 0x14ec17d84ee806f))) (q (q (w 0x34406b80128153 0x1c4c001871481a3 0x1dcc001878281af 0x22240dd853a84ab) (w 0xbcc17b84428377 0x17408f88e284af 0x141429c8bc080bb 0xfbc1fd8684859f)) (q (w 0x43e087813885ab 0x4ca050c42f0141 0xfec07f413381b6 0x4e61d6882881ff) (w 0x29fa18ec3af0639 0x110419e43718762 0xdf625683b8867b 0x13fa0bdc3b102f5)))) (q (q (q (w 0x119c0a943b9827e 0x6f643081bc82a7 0x13da0bfc00d02fd 0x263c0ed43c5801a) (w 0xf9e254872283b7 0x1a821f5c49d0f51 0x19fc2e381050dda 0x19d440983770616)) (q (w 0x416435835b0a2a 0x1f3400083290c19 0x19cc3eb86a1020a 0x2bc11c41058a2a) (w 0x62c0e684f9052e 0x3423388a9170e 0x99c00b8bc2815f 0x1124053800307ce))) (w 0x1ca400b83ea87cf 0x4438006 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,139102516093015),(3,1805979735667294212),(5,76473745600622576434315432),(6,163),(7,119860593524869),(9,9798992004),(10,119860593524871),(11,15504023733),(12,119860593524883),(13,1139537711398051893),(15,18790662149),(18,10331401704357599756293),(19,32040223973969267557703701),(23,9298190461721445212293),(24,98967322140813),(25,222108462727197),(26,75263934296752863514525861),(27,1139534965237276850),(28,990910679572848773),(31,139103724535895),(32,1139529467276009619),(33,84929621543246900267909127),(37,127005741096983),(41,136901278269492),(46,119996218165282677155143698),(47,76775977064532883361136692),(49,936836693155217543),(51,76775312968235980758352070),(52,1139532766214004893),(55,1076480171736342663),(56,5132068671379934140414901068513437),(59,14563614787),(60,1139531116745236676),(61,1121527164602957921),(62,116011228922022),(66,140202431127709),(67,1819630179841818677),(68,113260906021007),(69,1121518367436087494),(71,77682819084262887344480413),(72,136904701190294),(73,972891332119953543),(75,9445746397716005167311),(76,936862535100989575),(80,15101255893),(81,126455917781044),(83,15436415097),(84,9372081034555299414190),(86,1031423832416952468),(87,9371986446864805601412),(89,117661972979867),(95,2515281262251981731506388558430236),(96,810733704968315012),(102,9445872502353861918882),(103,123709689569415),(104,99516339626118),(107,1139528367697362984),(112,131407076188334),(113,116560313417877),(114,1148541614467727558),(115,140204713124045),(124,74961370777932934717407352),(127,1153045214564884685),(128,8191340761509778399382),(130,20106723619280051552868720911493283860),(133,932333093527847048),(135,8191210155471317213326),(137,828755251310133381),(138,16711852216),(140,9298190461723592933572),(141,65894242622850078675615876),(143,153937466695687),(146,1148554809681158351),(147,175930383654953),(148,876630),(149,756690505009790997),(150,1540287703718486023),(151,15238595941778422685775),(152,77077544364577448055324822),(153,959353042293014580),(155,4503200068977317249492131974881332),(156,123709354033357),(162,8302034753247350333585),(163,4686036000207494955093),(164,1062975420302393508),(165,127008962699433),(166,139103590572237),(167,120960709206164),(168,16913375373),(169,75264155698220744161214630),(170,69219342060625074274320518),(171,1031441426616467592),(172,1121517267790217412),(173,188022797295635),(174,122414069709929194960519174),(175,74961259836229473207877752),(176,126454307168284),(177,762659319474213650280250245124),(187,810742502202318980),(188,9408979014756534509774),(189,9187469457735447543973),(190,65894242622850079749456006),(191,76473745600619274946453654),(192,127005539819670),(194,15504023687),(195,139104060465372),(198,140754468741339),(201,140204713124055),(203,1035923583082487942),(205,436899197473169428),(206,140204444491991),(208,815249400431542409),(211,140202162405542),(214,1121519464866381908),(215,125906229469332),(217,8191322737215798485137),(219,138001461330070),(220,118207298977924),(221,9372081034555299676359),(222,7010591503260939591816),(223,15385147574503235821645),(224,102266259734690),(226,125906229469205),(230,1144041314314608809),(232,896320791397974151),(237,945824578020912700774846922818),(238,9335083926778918805640),(239,127008761372807),(240,62870489056614781230874760),(241,153937332576278),(242,1139528367697461300),(243,127006345175209),(247,981897982155833478),(249,139104932864216),(250,4685968442362444505105),(252,1819512527466668073),(253,224857241894961),(254,1013430876934627488),(257,4612122919274128515092),(259,2555846082668395386435645477584962),(260,1824004582758588422),(263,19949416080169151068422148),(265,124807321944214),(269,16980017204),(272,123709488226466),(280,7707625171273088210691284502265902),(294,16711590036),(295,75564874290398735776366749),(296,1153045214095073440),(297,32038858743756181790359570),(298,1139547059529613432),(299,1144037465621446861),(300,9445881510103007060174),(301,9224389968032534347963),(311,51682885140499),(315,1031443075212312709),(316,1819524075560353845),(318,1144040764491153529),(323,125356405588009),(325,1144041314113405126),(326,129672347174268019105546306),(327,69219194500201977594020004),(328,9187519001181854236820),(329,139654017433777),(330,887298196832829572),(331,896305396087570564),(332,950348591616016516),(333,124804368744580),(337,1459221259950268420),(340,972891882479747205),(344,9335169515514951745656),(346,9335174020761899499607),(350,9408879907523628703906),(357,1148544913740849359),(358,194069977014277),(359,9408970008103478436002),(360,1035945575865442438),(362,9150598491986426708088),(363,968382232652865668),(366,8117540287063730061449),(367,314474552821487180410968883246),(375,15436906617),(376,15053020595190753755202),(378,923326993851793540),(380,932334193106534532),(382,123709689569486),(383,210015244632123),(384,841883855432596268745663037460),(385,1139547061006106844),(387,193520556818509),(388,121510062096436),(392,130857387729094),(395,972894631594926228),(398,9187491975735597891741),(399,4787215711312213236697871265726632),(401,9408879910272407773346),(403,14094897809210108289103),(405,841883855432555732500256227348),(407,8301953676907440742550),(408,76473007681313984837451938),(411,136354877866025),(414,9408807865323961450646),(433,999917878962077875),(440,1121522215592526022),(446,37480722248663321169739820),(451,1031445275242373267),(464,65289927291495658212737160),(474,140754468757724),(476,8191129076933927813265),(477,1121523312151003272),(478,623989790105423748993664680060),(479,1531276106215890964),(481,1135033014340387012),(482,9335083946569658343581),(483,118207634522244),(484,1031448573777313925),(486,423386198426435604),(487,127008694296791),(494,2535563671855448907461402672087084),(499,92367097618517),(501,138553901154425),(502,1121515066551074856),(519,56494340003894239488974201212856025164),(520,1135030266232471708),(521,1040457419346559110),(530,1013430876867526816),(534,67103352950439494349406353),(537,17114833121),(545,815219710395867221),(548,15302197369),(553,8302034751047588905117),(555,1076479072627450006),(556,8302007727800624390277),(559,972894630655205523),(560,1013430327178879126),(561,8080646798916378140820),(564,15436906723),(566,1711436586065559629),(569,981902929958592674),(573,999917328065257639),(579,959365687682695209),(580,1148554810150936802),(581,972895731307806868),(586,1144045712361316558),(588,2576138398512518207489206525435924),(592,21104030009140724628202379155176013868),(595,116558702551124),(599,1139529467410686114),(600,126455918166068),(601,436899746758705172),(602,1062975419496824969),(603,1819524075560099884),(604,122106193731505510311919660),(605,841827035181132546334219354116),(609,37782953658532082238308398),(610,1878069770868924493),(611,8523368657784918950023),(615,9187478468785342161058),(616,136901278531636),(617,138554371571884),(624,77077544224954313258344610),(628,340319257460493890709275695937201821098118),(630,1040449725718372514),(631,139654017433774),(633,4686035998007800537108),(634,841829452995864751357164568580),(636,15503999111),(641,1927607717301207090),(651,1017935026518900883),(661,15238051029315268386903),(676,140203236565167),(687,122058341245070),(692,9445881521098660233422),(694,945842243478126739),(706,138553498271797),(708,9335047913926496157736),(709,1031448573777354885),(710,463924093772226582),(711,1751958533056086060),(712,1823994134176776196),(713,123709689569413),(714,1842008532686258180),(716,17181909217),(717,9408843893572164190248),(719,2891897),(720,3547445),(721,208915598762076),(722,228704928907344),(723,414377900465373204),(725,3318025),(726,136901949825159),(728,3481873),(730,1801471740275482642),(731,9371909852130196578344),(732,3173137230899041058820),(733,3318039),(736,12618144956902162473030),(738,3514649),(739,3547417),(740,137454121820307),(742,1319609671501783044),(745,127008962683044),(746,1139536613564719249),(748,125908847091925),(750,140204713124021),(751,9445872495206566863053),(753,14942340130748496445506),(757,12080873597),(759,1040457422299537541),(760,125906430894253),(762,8449626720235536687237),(763,3449113),(765,1842020080779714564),(771,3547457),(773,12544240880419606929428),(774,32040223973969267557703684),(778,3252585),(781,1116968032187777040),(782,17181909173),(785,756685010740740136),(787,2629913),(791,136350717116519),(792,136354878259320),(794,1715922041267961924),(796,1157565308677652533),(797,3514711),(799,76473782494107422701142173),(800,7383671118877702654951694163902508),(802,1720444884832018526),(808,262470492037476332793191841836),(809,1134987379439861884),(813,126455917215785),(814,307042076661112988414421516332),(816,963850593599782998),(818,3481969),(820,3023129),(821,1860053722890649650),(823,810728206269186100),(828,34088081866772),(832,9150242661430939549736),(833,16912711733),(834,1117012568181407864),(836,127008962560166),(845,193528073035870),(848,544983389372465174),(858,972895730300788883),(863,138001058799764),(874,123314344747336099095494722),(882,1153060607123431581),(894,117110136447109),(895,125356406153268),(898,1265563178176782358),(900,423386199433068564),(904,139653278580857),(916,138553766936697),(928,125358553636948),(930,101167217918085),(938,4686036004055785652309),(939,436900843653070865),(940,1720444883154198590),(942,1116972980930379896),(944,15053020599039849799746),(946,1130522268155822230),(960,1819512527466668076),(978,153936392798215),(987,30226355566146061204504580),(992,76473782579684614331105333),(993,2892057),(995,104465954152598),(997,1720444885033271358),(998,1540282755446382614),(1002,1148536666665402575),(1003,3383639),(1004,3416445),(1005,8707894651362471149736),(1006,16711590021),(1007,131401304367238),(1009,1720444884832018494),(1013,1148538315932745878),(1014,1130524467246309524),(1015,12544348973408069525524),(1016,3383679),(1017,123709488226454),(1018,118211795656837),(1020,977380083239649332),(1022,77379554476576516559077533),(1023,13578244849509985550383),(1026,4686022494356415168604),(1029,140204713124056),(1030,8265114191818946183264),(1031,140200081932438),(1032,140200082030742),(1033,3416405),(1036,127008761233577),(1038,127008761372838),(1039,3514721),(1040,53332622688273),(1041,1040450275608510614),(1043,115465033918161135642271766),(1046,122060287959175),(1048,572017632124321840),(1050,990910679573176468),(1051,959375034605666356),(1053,101167217746067),(1054,117110337872019),(1056,1076464776895651990),(1057,7859209291242790887558),(1060,9335025395928627650708),(1061,118761685827731),(1064,3416373),(1065,3579082728199984545812),(1066,118761685926023),(1067,4685909894469455069254),(1068,130857387475113),(1069,140200551743650),(1070,140204713124024),(1073,140754468700269),(1076,66526158282805),(1077,544983389372448788),(1080,9335052421375286984858),(1082,102770058244436240212721684),(1083,1819512527466643500),(1084,1040432680804884615),(1085,16711950520),(1086,572025879065509936),(1088,12349513876),(1090,16980582625),(1091,972894631258988692),(1092,139654017376430),(1093,76171514145718916993065096),(1094,125909249728676),(1096,16711876789),(1098,3449175),(1101,66498779337645340180627590),(1102,1135033015347019972),(1103,9298226478423836270728),(1106,9298190461723391656069),(1108,127008962560169),(1110,139102919516317),(1111,139103590695117),(1112,3763487110841554223108),(1115,139653278580777),(1116,137454121795771),(1117,127005942497455),(1118,9408965508355497230498),(1119,101167217746053),(1120,188572754493532),(1121,3579091739247999860806),(1127,127008760733831),(1128,17181909205),(1130,1148555905367113890),(1131,124806919266468),(1132,120411020517526),(1133,193520556818449),(1134,1711436586065633372),(1136,193528073035868),(1137,1787965337157812228),(1140,9408852906269715513494),(1142,4686035998007800537158),(1144,21476286526),(1145,4686036005155297280085),(1146,12349513892),(1150,614084153469781915569363230840),(1151,98967321813032),(1152,1783483730447679532),(1153,37783433354950489835978772),(1154,14610298737421724516418),(1155,6789212564924643917876),(1158,1148538865957093533),(1159,1585320401457291293),(1160,8449437547608159789189),(1161,1387155418031472676),(1162,16711590052),(1164,136901949825174),(1165,1139536614974136484),(1169,1265558230038773780),(1171,1008926177124515936),(1173,138553766936617),(1174,101167217917973),(1177,1040450275138142343),(1178,140204511707358),(1180,16040902799),(1181,140204444131478),(1182,122060220809414),(1185,1720444885033402430),(1186,138553901416550),(1187,16711876777),(1188,4686035998008270356542),(1190,16644866089),(1191,1585336894333083733),(1195,990910129817165981),(1197,122060287959250),(1198,17114521813),(1199,7969930302377627287687),(1200,8117540287063797440669),(1203,1139529467276443853),(1204,8117540287063797440645),(1205,1117015317564457080),(1207,193520556802127),(1210,193520556744781),(1211,1585335794821406800),(1212,153937332477957),(1213,972895730905170070),(1215,12148048020),(1216,127008492937429),(1217,122060220833942),(1220,1135029716073300092),(1221,76473007717332334281031812),(1222,1720444884026613847),(1226,108312969494662),(1227,1531274456545288211),(1228,262474421489161483201370275844),(1229,127008023158934),(1235,8120352788),(1237,1589840494832894014),(1239,238049972002821),(1244,122408425186410819356295234),(1245,1004420928631717972),(1246,1121517267924459668),(1248,140754200232117),(1249,140202162454709),(1250,1585335794821480533),(1253,8523395679381877997718),(1255,118761685926095),(1256,118761216065669),(1258,125356472975401),(1260,3579091739247865643028),(1262,139102651064525),(1264,1720444885033402462),(1265,959367887847833757),(1266,9408979025202096021672),(1267,139654017458350),(1268,1026922432013565992),(1269,66526963810396),(1274,139104932864184),(1275,140204444491960),(1276,1035950524204638342),(1277,127008090284179),(1279,9335047913923944972316),(1280,3579091739247999860758),(1282,7342560826347343609896),(1284,118761685311583),(1285,1022438075987951764),(1287,129757876101316),(1288,92369111253032),(1289,972895731307823254),(1293,127008962560135),(1295,1121527164602982497),(1296,130857387729065),(1297,1585320401323008069),(1298,16711868600),(1299,1031448024491663570),(1300,127005942497415),(1302,1126026915805282482),(1303,990910679573217413),(1305,1531277205324726301),(1307,140204713124060),(1311,990910679572783237),(1313,140203236540623),(1314,153934379515921),(1315,1031443076219551892),(1316,8449626707038980866180),(1317,122060287959187),(1318,1040450275608395912),(1320,7969952822025636069509),(1321,1148557009912316094),(1322,140204444491992),(1324,136903627808903),(1329,127008962322567),(1330,15101255815),(1332,671102870770851908),(1333,828759099802173573),(1335,990910679572709523),(1336,1067465824917815432),(1337,127008962543780),(1340,140754200223928),(1341,1914090322020401200),(1342,4685968444013859700798),(1344,8228220748206714683528),(1345,1040432680335081607),(1346,130857387704455),(1348,8449559153044570308740),(1349,1040432680335081608),(1350,140199679279254),(1351,950360688592978068),(1352,140200082030758),(1358,125908511531156),(1359,125908377297060),(1360,130857387729111),(1362,119687567288493311217205314),(1363,193520556802065),(1365,9187334327205899813014),(1366,1031445275242807444),(1368,1067471872701530248),(1371,8744770122914773704864),(1373,17181909161),(1375,269899643983874462136911577092),(1376,1585336894333091927),(1381,224857241853998),(1382,262472608211103519599787155502),(1385,97318457409577),(1387,138549739823144),(1388,77078245408419437501218966),(1389,9408965503957450621078),(1391,631424381553846272381607452792),(1392,227056332455986),(1396,104465954054279),(1397,1135026966690889852),(1398,1135030815786934396),(1399,1035947774888738918),(1402,981897982156013608),(1404,222108462784558),(1405,1135006070466060309),(1406,92369446740008),(1413,140200082030615),(1415,15369412777),(1416,12819202210),(1417,1031429330377810082),(1421,124807321796758),(1424,1062190941012775684812911058965),(1426,1040435979876712617),(1429,1842018981268070406),(1431,1720444884831682607),(1434,136349576364152),(1435,1144041314113142950),(1444,9150598491985956544632),(1447,515039277629059442638784151688),(1448,1148554259388268664),(1453,4612122914325990129684),(1461,16711950505),(1462,129757741392005),(1463,9150598490336890830968),(1466,7342632901535245418628),(1467,138548599619708),(1468,77078319190871240581759100),(1470,9371986446864402948246),(1471,140200551784613),(1473,8523413694878959665321),(1476,69288037731723697135179020372218626054),(1477,21475344401),(1489,136349911810101),(1490,140754468700379),(1491,1153060608197492941),(1500,125909249466501),(1503,125359358943328),(1505,98967321780276),(1507,127008962322565),(1509,127008962388143),(1510,314470321581096005162735452204),(1512,6896266878942124191754822730432516),(1524,123155772080181),(1525,9445746396616225063069),(1526,126454307012661),(1527,193520556818511),(1528,126455112310824),(1531,92369446150184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735175 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82c256ca8d16f9 0x3a407680eb1712 0x22a40c582b70726 0x11ac221873b15f6) (w 0xd6c3af872907d6 0x145433987d70cea 0x110e1f382670006 0x269c025c04b05dd)) (q (w 0x13ae1f384430dfe 0x32405e87a51161 0x1a843e6832909d6 0xbbc37f847f0096) (w 0x19cc3eb867f0b8e 0x12e22183e70a2a 0xf9c35082b71151 0xc2c08243298096))) (q (q (w 0x7144358377077e 0xd6c3e683290146 0x19cc3eb86751026 0x11ac22183e70a2a) (w 0x2c3c05141058096 0xc2e0c584ac838b 0xc2c194c2190825 0x3a40e2846709f2)) (q (w 0x12c22183e7020a 0x8ac14e8a68820b 0x5b410587a314e6 0x41439a8ae1093a) (w 0x19cc1f384430096 0x9a025c35b0a2a 0x9e1ba83770b46 0x216a082c3bd08b9)))) (q (q (q (w 0x6fc01341c5801a 0x83c57082f0804f 0x6fe07680eb0bf6 0x1daa107c0170e19) (w 0xef63bd830b8006 0xb0427289e705c5 0x149446e43bf80f6 0x104e157847887cf)) (q (w 0x29ba221c4671039 0x143b644ad81a6 0xd3457744e58006 0x15e42ef818d09d7) (w 0x1db427287a7075e 0x15e45f5877d0006 0x13943d383af080a 0x13de3be80030eda))) (q (q (w 0x13ac22e44ff885e 0x13dc2028141115a 0x10ac2138aee89d7 0x114a213c4f709d6) (w 0x109e21384ff0282 0x109e21383a709ed 0x13ae39180050e25 0xe6a27bcb6b0e45)) (q (w 0xd9c576439b85ae 0xa461d782910706 0x1c1c0748b130f8d 0x2dc1268afa89ff) (w 0x147625284f68a0b 0xffc18e8a3f1511 0x13dc0cc82ab0d06 0xb4218ec3b3043a))))) (q (q (q (q (w 0xbb4171802d14e6 0x241d982f306a2 0x148e24f87a885a3 0xb4444e852d88ce) (w 0xb4628e879f09ee 0x14743cf852d09ed 0x13dc0cc82d11492 0xb4628e879f043a)) (q (w 0x4d4031810d0ca5 0x2bac1dc808300e6 0xd5408283f308a2 0x2914358814316ee) (w 0xa9c1bc86330b8e 0x1c1c168829d055e 0xd6c1d984f70b32 0x1e7c18e87750f0a))) (q (q (w 0x14a031c6830a3a 0x18e1d980631122 0x13da082c24510f5 0xb8a086c7a9093e) (w 0x2bb428589d10736 0xb141e782210516 0x4340ce83b30e0e 0xffc148406380c6)) (q (w 0x2bec06187750da2 0x18c05b81050e76 0xfcc1e94063821a 0xfbc513410d8222) (w 0x1954097411186ce 0x1ee209ac5bd0b8e 0x67603181438096 0x78c08f89790f6d)))) (q (q (q (w 0x180440985f706f2 0x1692148c35b0bfe 0x17ec27a87611026 0x78c08f897901d6) (w 0x2272168c19b06b6 0xde414e8a0f099a 0x70416885bf1026 0xd6c1b9838b04b6)) (q (w 0x13ea168c46708d6 0xddc4ba865d088e 0x204c332865504c6 0x7fc2df85c30b8e) (w 0x204c3258974863b 0x17ec27a82f106ab 0x78c08f897901d6 0x66c168841b063a))) (q (q (w 0x5c141873b15f6 0xd6c383875f0f62 0x138c26a846b0e46 0x6743c98143143e) (w 0x13341538a0e85a3 0x1c1c46a853715d6 0x287c27182d1024a 0x24ac0a1819d0f26)) (q (w 0xb4639185230e46 0x18dc4bc89990b81 0x4d44bc431d8b7e 0x98c27a825d0ca2) (w 0xa44093831d1026 0x1c2413783df01da 0x10741ad89d90336 0x1d7c3d8873b15f6)))))) (q (q (q (q (q (w 0x1c2209ac19d0f26 0x4d412284ff0a0a 0x1074391849b0f3e 0x6743c982d10f7a) (w 0x26bc31941358286 0x2bec24c42918bf6 0x287c00b84d50e76 0x50c3af87b10f3e)) (q (w 0x1ef409a87a90e46 0x12940ce879305a2 0x136427d41358e46 0x194432e84ab03ee) (w 0x2a94131861504ba 0x170c1ef84470cca 0x1d7c3d881e30b4e 0x6640a1851306b6))) (q (q (w 0x106c065819b026a 0x194a0cdc19d0f26 0x8ec1098219005e 0xa0c574819b01d2) (w 0x1e7c55d857d048e 0x66e0ce81350286 0x66c38480e916f1 0x67455d82470afa)) (q (w 0x50c3cf80cb026a 0x82c1418b248337 0xde43de846f1226 0x16f442888130a56) (w 0x24407481e30b7e 0x66c24b87a9048e 0x50c0ce879306b6 0x6a20cdc0cb026a)))) (q (q (q (w 0x50c02982490316 0x2a2a105c1350336 0x15f410581e716fe 0x4d402982490a36) (w 0x82e0ce81430336 0xb6c0f3856310b1 0x146c2be851f0416 0x4d40cd80530492)) (q (w 0x222a0cec19d0286 0x1e7c0b6824911ae 0x14c0ce87a9092e 0x79e09a819b0286) (w 0x19400982150449 0x1e7c0b681e700d6 0x9240ce87a9092e 0x50c09a819b00a6))) (q (q (w 0xdac21b893c826b 0xa9c53884748287 0x676108823c8337 0x47a099c1330bd5) (w 0x2cac2fd80590086 0xa445ad40438192 0x75c0ec804306ee 0x178c32881f90512)) (q (w 0x105c20d835b05e2 0x21dc0fc87fe8087 0x171c332811f0412 0x193c13582610c0e) (w 0xc3418289770caa 0x1cd41aa837706ea 0x79409a835b0e4e 0xa8a0ebc72b0e5a))))) (q (q (q (q (w 0x47c5958613094a 0xdd40eb87270b8e 0x1cac1ad83770192 0x129420741d98e5a) (w 0x76432a89c50836 0x79409a81d70e6a 0x40a0ecc72b0e5a 0x105c1c682f11656)) (q (w 0x271413080430836 0x171c325826b023e 0x76431988130c0e 0x1cac0f2813503ae) (w 0x10e39687270e6a 0x47e10d826d0e75 0x1aec1ff8035090d 0xeb439c89470e1a))) (q (q (w 0xf840214035823e 0x6fc1c8404386e6 0x1f5c27e85270a52 0x1fe4021872e823f) (w 0x6fe28983ab0766 0x166201ac5130069 0x105455b41d78aee 0x6c41c787db09a6)) (q (w 0x119c3448153056e 0x136c1ee846c83b3 0x155c3e5826105be 0x1a3434a826b165e) (w 0x1f7c18841e58a4a 0x114c09d8137065e 0xa2a09bc1410766 0x1054218838f056e)))) (q (q (q (w 0x8d411981e7826e 0x1ccc23381d909f2 0x5040f28895093e 0x21ec0eb873d09a2) (w 0x66425287310766 0x14c29e87270e6a 0x79601a872b06b6 0x7960f28b6b0e19)) (q (w 0x2dac38681bf00a5 0x7e65b584b0837f 0x115422882a7063d 0x14fc09b832f097a) (w 0xc4424783dd046a 0x1c9c39a84d509b6 0x1294398846709f2 0x14c292826b0e1a))) (q (q (w 0x108c1ee8230826f 0x9ac09b898d13c2 0x1c9c39a868d0d2a 0x9cc13a85250a32) (w 0x1cf401a872b09a2 0x14c0df851f14aa 0x7945b581f904e2 0x76411a81e6826f)) (q (w 0x13440a08137112a 0xd427c872b06b6 0x119c02982710a7a 0x1cc40fc8a550a3e) (w 0x6fc5b5870d094a 0xea44a3403583ca 0xd4396805f0962 0x46201ac5990aee))))))) (q (q (q (q (q (q (w 0x146202fc3970a16 0xd429e81378afa 0x19ba0dfc43f00a6 0x129439882af1496) (w 0x6fc4a3870d058e 0xb5c157828683b3 0x1c3436d81d9073a 0x196a0ecc1bf128e)) (q (w 0x1294398805f058a 0x6fc38680530a7a 0x2a7a02fc1d9128e 0x22320bdc15902f6) (w 0x6fe2858a89005a 0x1240df81330709 0x5ec184837105da 0x1cac0cc84a50e62))) (q (q (w 0x1cbc029805f0086 0x20dc3954049806a 0x14c02184a50092 0xfb402f80350e5e) (w 0x181440f812e8093 0x120c479405f8bfa 0x1cc2097c41d11da 0x19bc08f802f098a)) (q (w 0x9842da82190cd6 0x91c4838ae90426 0x2f40748283000e 0x280432586490192) (w 0x14f439389c50406 0x4bc39e835b07c2 0x1c3424082b90576 0xd439780530086)))) (q (q (q (w 0xeac39685130ff2 0x8243c040078092 0x204c332837709f6 0x25d4325864f04d6) (w 0x47e1f083490982 0x47c1788b2b16b5 0xe34130841706b6 0xaec15c8483000e)) (q (w 0xeac39687350e4e 0xd439780490ff2 0x103a003c0530a26 0x1f5c409864912ea) (w 0x19ba08fc41b0c6e 0x84c5748219005e 0x3a41418247120e 0x125c398811f0726))) (q (q (w 0x4bc39e80071186 0x1c341ad83e10a7a 0xd439780530086 0xeac39685130ff2) (w 0x44a003c7350092 0x3c4337802f82ce 0x62c048832315d2 0x1c3436d82470506)) (q (w 0x1cf400387330086 0x1fe41f0835b10ae 0x14c02483ab0e5a 0x44e28980350e5e) (w 0x158c39e841d11e5 0x143426a8abb0472 0x91c0c5881910b2 0x1c3998113056e))))) (q (q (q (q (w 0x1fe439680430e1a 0xd439780490756 0x76a003c51300a6 0xc9c225830707b2) (w 0x19cc33e87f1103e 0x1c9c20e85250a2a 0x1c39c803f0e76 0x116454440358e7a)) (q (w 0xaac44e82f30272 0x129439884670ba6 0x19ba021c3ad0e1a 0x44427c81bb0b92) (w 0x119c51085ef1152 0x12c39580430dfe 0x1ce401f80350e5e 0x52c37f4035800e))) (q (q (w 0xd400387390e5a 0x1c5e18738806b 0x163a01ac0350087 0x72c25a404984ea) (w 0xc8c0b481a31516 0x4c2029c18b1152 0x3c45464113858a 0x47e0c580350432)) (q (w 0x62c27c850d1519 0x1bfa097c0f7006a 0x1ac0d281cb16da 0x47c097866f02ce) (w 0x47e00387390316 0xadc39686a10e55 0x1ce4454814b0bde 0xaf412080e9000e)))) (q (q (q (w 0x1b6c08f885b0316 0x2c4516412f806a 0xb3c531812f0cde 0x216c0c582bd0482) (w 0x1bfc01a86db023e 0x22e201ac0070e72 0x10a08fc1c111aa 0x14c42c04035806a)) (q (w 0x1ce401a80a28087 0xbec12c4007800e 0x28e251877a806b 0xc2a028c05105d1) (w 0x99c3cf412f800a 0x4ce13380068263 0x73203bc0770eb5 0x14e0c5823900a6))) (q (q (w 0x4a09cc4ed05d1 0x1afc003414b898e 0x1e1409a877482cf 0xd621a80348347) (w 0x20d2086c4290219 0xc9422741bf87f6 0x7664b78300839b 0x11ca0edc0fd078d)) (q (w 0xe9c07a884b08c2 0x6fe1d681be81eb 0x2fa0f2c473073d 0x13943be41e7860e) (w 0x4be097877a83f3 0x27ea101c3ab0345 0x4fc361420b8756 0xacc18d8a0e8437)))))) (q (q (q (q (q (w 0x8c623385f5114a 0x4a124c0170265 0x8c623385c90462 0x6e416282af0231) (w 0x61411881a31496 0x1ec2ae85610492 0x111428c857d08ce 0x14dc1b78a2c8233)) (q (w 0x5dc0588aaa830b 0x29cc266885b023e 0x61400c82a7141e 0x5c23381250a92) (w 0x134c3ed40b18432 0x47e2a4811e824b 0xeac0c2c2670345 0x5c00381190762))) (q (q (w 0x6e61d58a4c8233 0x25410dc2650435 0xefc1ab8bcb03da 0x202c17682e91112) (w 0x1ec2228017000e 0x6e42338119115e 0x291433484fa812b 0x1a920f6c1ff0696)) (q (w 0x78406581ed0436 0x32c0f686a505b2 0x96a0f0c4d50ece 0x704277853504f6) (w 0x12441738191069e 0x2540f686a503c2 0x6e406b87670196 0xc40b9802d097a)))) (q (q (q (w 0x13541578413141e 0x46401f800d00f6 0x25600b800708ce 0x197204dc21b0135) (w 0x7b420c8853061e 0x26c35287570696 0x70c48d80310392 0xcfc1a0855f0382)) (q (w 0x60427789e70642 0x1d0c3c380cb01e2 0x119c23580d70ece 0xfc006853d09aa) (w 0x82c10c8017000e 0x262c009829d0162 0x3403d8017012a 0xc623384f90232))) (q (q (w 0x91c5e3885d015d 0x2a018c1190062 0x5c01883b1128e 0x28b2005c11908ce) (w 0x77c4ca821906da 0x10e4080403188ce 0x2562bc818c80f7 0x73c0bb802d0371)) (q (w 0x26e00b8a0f14e6 0x2222057c1b10249 0xc40d887650aba 0x5c23384770fb6) (w 0x236449340318a32 0xa2c0d888888203 0x4042bc8a55024a 0x146422b80310632))))) (q (q (q (q (w 0x26c07d8aa10756 0xc6005801708ce 0x8c428880b30279 0x8bc119833f0682) (w 0x54c27780a91436 0x26e0d881b51112 0x147c2338579024a 0x15f2054c519002e)) (q (w 0x2a2059c779007e 0x26c3ed40a98632 0x119c05985790152 0x26e00b851f0a32) (w 0x26c40585770b09 0x26e28c8017000e 0x2cc4448579015d 0xa9c15782970162))) (q (q (w 0x26c11a8689009e 0x1464006801708ce 0x2ac444e409b8a3e 0x73c0bb802d08ce) (w 0x2a65398017141e 0x2be01f85790ef1 0x2d422e814101c5 0x145c51683d10796)) (q (w 0xb4c14b801906de 0xaac15382af0582 0x8bc059800d08ce 0x12342448195046a) (w 0x2bc054809b091e 0x5c23385190a3e 0x2a603187928137 0x1de2057c00b0492)))) (q (q (q (w 0x26c057803f0766 0x2e00580170062 0x3402984f90651 0x2e233800b048e) (w 0xb6c14984e10775 0x20642478b830676 0xc60c58247001a 0x2a0c029c0f10535)) (q (w 0x2c440c5802f0392 0xbe2868b25001a 0xbc535887900a5 0x251c01880910316) (w 0x23041ca402f848e 0x14e4dc80868063 0x2461338105000d 0x26e048888500c5))) (q (q (w 0x1f7441d8a290025 0x52a057c211048a 0x102c0208a2f03b6 0x1c5400d8ad68163) (w 0x914003802f0167 0x1dec00d8130816b 0x2c1228007094a 0x102c4de40b5816a)) (q (w 0xeac162806681c7 0xeac07d88228203 0x40608081058a16 0x2c08081930169) (w 0x342574101816a 0x2d605a8101074a 0x2c61b283a50161 0x2c56b82671255)))))))) (q (q (q (q (q (q (q (w 0x2d41228007005e 0x1a080ca25016b 0xc098411993aa 0x12943bd81150ed6) (w 0x2cc08080b50016 0x2ce080802f043a 0x35c38981470e45 0x1c642db8725022a)) (q (w 0x24b458585a6824b 0x4c6108835b07c2 0x1c8c09881150e25 0x49638a812513ca) (w 0x15f400184a50ed5 0x49408a89d50c3a 0x158c2494147800e 0x3440ca85ad0592))) (q (q (w 0x84430e84a7044e 0x4c609881348297 0x279409881150295 0x4c408a81a28263) (w 0x4940a389d513ca 0x2d408080b3000e 0xbe04d802f0016 0x2be13680af0d89)) (q (w 0x1de405782b50f25 0x1de2057c133144a 0x2bc3c98003144a 0x2be017809b035a) (w 0x2ce28983ab1019 0xeac2a8810500cd 0x1b1405880b3058a 0x1e4c01f877904ca)))) (q (q (q (w 0x2bc122800704ce 0x2e005809b005e 0xbe00187ef0269 0xfe10a80d50455) (w 0x19e1b283a50701 0xba4249806f05d5 0x10406c801280df 0x98c5e6404181c6)) (q (w 0x2be1b384628137 0x7ba058c8cf1265 0x164c4e840b3802a 0xd34067817c816b) (w 0x3c08d40cf86a2 0x38e57e8722801f 0x136022804d00dd 0x25a406e8039151d))) (q (q (w 0x6600c80b28073 0xfa414f863511b9 0x3e00a800e80df 0x1d9a00ac3ab0e29) (w 0x112a059c3b10756 0xec410141019356 0x4561f181d8820b 0x46e1fc840d0031)) (q (w 0x4961fa84070031 0x28bc1e980ab0529 0x1f0c55340ab8702 0xffc2564131948a) (w 0xbb41b480ce828f 0x52e1558111144e 0x25407f80970031 0x10b204bc57907fa))))) (q (q (q (q (w 0x3fe00c8473087a 0x54e38b8a550e49 0x8ec11e827f032d 0x5ce50886230432) (w 0xe0a0bec40b147d 0x60629983f509d2 0x166a0c6c4fd1009 0x1d1400341918882)) (q (w 0x65628383848327 0xcaa0d6c04b0e25 0x4ac51983e31446 0x188a0dac71d0d72) (w 0x1fd4416839d01e6 0x20b431141b98746 0x10dc41680aa8387 0x27740a78af50a66))) (q (q (w 0x162438a83650746 0x1c4c36b872309d6 0x53e065832a8157 0x11240e4c267041d) (w 0x1a0ecc00b0e42 0x17d45024017802e 0xda428582e305da 0x1c820edc2ab0702)) (q (w 0x6b61d983ad035a 0xc5c52886b50c45 0x2a0457a41df86ca 0x215431181df0056) (w 0xd941cb848b0d6a 0xab416b41df8746 0xe5c36b83c103be 0x77e1d18a1306ca)))) (q (q (q (w 0x77c1c08a2f05ad 0xd941d186d71426 0x36e06d800683bf 0x78629e80e304ce) (w 0x1c8c1d5889111fd 0x7be113800683db 0x80e074893b0b6d 0x1c8c00381e10499)) (q (w 0x23fa105c72304ce 0x2712107c723049a 0x171c47f81030406 0xbc409864b0c66) (w 0x1c4c10780b70e2a 0xbe39181ed0416 0x4ea0f6c919000d 0x25ea101c13d0242))) (q (q (w 0x1b5c46c8af508e6 0x2bd2107c0fb0417 0x854003421b887a 0x89e1268006842b) (w 0x21f413885ad0265 0x8c63ee8006845f 0x1c6c117817304ce 0x5cc122813282e7)) (q (w 0x69411181a88267 0x5960b2800682e7 0x1a0d2c225000d 0x91400341a98452) (w 0x8a61158006844b 0x37a115c22d000d 0x35400340df843a 0x37606e800681ab)))))) (q (q (q (q (q (w 0x1a111c223000d 0x684003416b82d6 0x8b612180068343 0x1a108c211000d) (w 0x5c4003416d82da 0x5d60ba800682e3 0x5da117c21d0495 0x23d40034177843a)) (q (w 0x8d648a80068467 0x1a121c881000d 0x18740034245917e 0x92e46b80068493) (w 0x1a126c97f000d 0x16b4003425993c6 0x9ce4f4800684b7 0x1a13dc9c3000d))) (q (q (w 0x17c4003428792ae 0xa4648880068517 0x1a149c21d1511 0x226c00341af835e) (w 0xa5e3728006852b 0x1a14dc843000d 0x20ec003429d8dfa 0xa8e5878006853f)) (q (w 0x6a156cbb9000d 0x774003401b843a 0xace2ee800683bb 0x30215ac9c1000d) (w 0x23c00340c1843a 0xae622f8006811f 0x1a15dc83d000d 0x2b4003415582aa)))) (q (q (q (w 0x3460688006815b 0x5ea0cec19d000d 0x2244003417b843a 0xfe01f8006843b) (w 0x1a01cc039000d 0x6e400342bd92c2 0x1e0b980068373 0x86011802110e9)) (q (w 0x8e3b9800b0ed9 0x5ce07b80f10cc1 0x10e2b880430add 0xb0601180030ef9) (w 0xbf2167c2670569 0x2dbc23242d1869a 0x9441d38b490ffa 0xe140a8814884a3))) (q (q (w 0x1d740ba80dd0076 0x28fc0af403b8572 0xd941d187d48293 0x2e605c826e82a3) (w 0x57e24f80170f4d 0x34e51f80d305e9 0x11f209ac0030269 0xd3c4af426f82da)) (q (w 0xda41b3800e85a7 0xbe40328098801f 0x11c02282408133 0x13c0e842d785ce) (w 0x1d72027cb1105ae 0x6be0d7829d01aa 0x7463eb87f1104d 0x194023822f0479))))) (q (q (q (q (w 0x99c3dc4045808a 0x1d7216bc40b053b 0xe1c50580d9008a 0x11628682ab05ae) (w 0xe1c204840b1139 0x73c0bb81990d02 0x1144468475005a 0x11c412640458556)) (q (w 0x1e9c0d0862e85af 0x1024205889d08ce 0x36c1558387042a 0x13c3ae41a1808a) (w 0xb5c23e8171005a 0x1024205889d0a1a 0x11406d82ab001a 0xcda027c1a105c2))) (q (q (w 0xab402386810922 0x6840278a0b02aa 0x36c155800d05b6 0x102c1e14047808a) (w 0x11c1c48a47110e 0x116155804501b6 0x2e8a023c9390279 0x1940d74045808a)) (q (w 0x116022815f0e42 0xea027c26d0f71 0xb941fe82d50586 0x114155811105a2) (w 0x143c5ba403b875a 0xae41728a270072 0xeb408882d10076 0xe602282ab001a)))) (q (q (q (w 0x44004821116e9 0xda40aa403b801a 0xec14d82951416 0x227a01dc2ab001a) (w 0xaac13781dd062a 0x57e0af872082e3 0x11415582e702e2 0x494027403b8076)) (q (w 0x1b3c3ae86af05a6 0x37406a837f0262 0xaac12180b701b6 0xf5401c8791008a) (w 0xc6c44f40398076 0xe4390826f03ba 0xe602282ab0076 0x3741bf80510eb9))) (q (q (w 0x72c114803f000e 0x1d72003c31b09a6 0xfc06e837f0126 0x143400382b10452) (w 0xaac0b6826f111a 0x18ba003c15f008a 0x88c2e987a7045a 0xcd400740398072)) (q (w 0xb2454282e70336 0xda4155800d02aa 0x18c40b6888c8077 0xe45568a0b0076) (w 0x1e00380450556 0x44416883ad05d9 0xe615580450f22 0x152a01dc29d000d))))))) (q (q (q (q (q (q (w 0x15fc066827f036e 0x102c01c8445001a 0x2b7a01fc1890076 0x2a3431f850d115e) (w 0x3a40c4803f0a62 0xfe01d840b001a 0xadc32a869b02ad 0xfc00f83cd0b8e)) (q (w 0xe400380c7008a 0xec20583870eba 0x6c3d3862f003a 0x1a00fc03b000e) (w 0x7c5d1403f84ca 0x143c556401f800e 0x63c101804f951a 0x24d4141863f1272))) (q (q (w 0x1d74298800d166a 0x14601d840b070e 0x10743dd803f0d9e 0xe400d801f082a) (w 0x7e003801d0076 0x102c15f80c10741 0x2a742ec83a30562 0xaac00e801f0f06)) (q (w 0x7601d8007008a 0xe8c15882bf05d1 0xec02282ab0bb2 0x1eec2988934803f) (w 0xadc19d8031083a 0xc402281568063 0x7c3c183d50562 0x209a018c0390076)))) (q (q (q (w 0x12ca01fc41d09ae 0x1b3c0618031068a 0x1c01c83d50816 0x162c11740318076) (w 0x7a45568a0b00fa 0x18fc141893501b2 0x1c155800d166a 0xec29880e90062)) (q (w 0x9943dd86cf00fb 0x1f5c3f8803f000e 0x1e9c01c81030b7a 0x1c00f87830036) (w 0x2fa01fc0e90076 0x18ec1838697131a 0x7441c88a010c92 0x24e2c6841d09ae))) (q (q (w 0xaac006858b0131 0xd142ea80190c5e 0xe446d844d0d5e 0x7c3c1801b0f4e) (w 0x266324803b000e 0xd64049807d0f75 0x3a401880b7155a 0x7c3c1801b0f4e)) (q (w 0x1d6c3d680390a7a 0xfc06186cf06e6 0x23f201fc03b000e 0x1f040f886af0992) (w 0xe1c00382891716 0x13ea03ec03b0816 0x80402b8aa7157e 0x4fc04c86af0696))))) (q (q (q (q (w 0x282c2b88ad909aa 0x40c08380b70176 0x743ad82ab0b1a 0x1e0c00d87a70072) (w 0x19242de803f003e 0x102c1c380070cc6 0x1a4298807d04e2 0x2be2034c5fd0076)) (q (w 0x3ac2c8863f03aa 0x34298806901da 0x1e0c00e87ad0eb6 0xec2058007003e) (w 0x6c41dc86ae80d3 0x15fc20e80cd11b6 0x111400680690f76 0xfc00f87830072))) (q (q (w 0x2e8c01d840b0c92 0x135c0e84069800e 0x7a4027407d883a 0x24d4028863f01b2) (w 0x14c4018803f001a 0x994367807d0f76 0xec00d87a700d2 0x1c01c801f0f06)) (q (w 0x13e0908ba28063 0x8ec117819f1119 0x2ab4505850f151a 0x55a028c2830556) (w 0x14415883350676 0x24e456c813d009e 0x11429889350506 0xfc01d80070036)))) (q (q (q (w 0x181201fc01f0f06 0x135c043898d051a 0xfc3dd841d009f 0x3b407585fb0b22) (w 0x1d6c03487f10062 0x1e9c01c801d0f5a 0x1c00f87830036 0x13243e040318076)) (q (w 0xec003853116a2 0x13c3dd803f8062 0x16442ca87f10f5a 0x4b43ad801d02b6) (w 0x1c00d87a70fae 0x1e0c01884150076 0x6200ec039003e 0x4742ea80bf076e))) (q (q (w 0x2ab2027c53d06e6 0x24027800f01be 0xf544fc83390022 0xd1c01f825702ae) (w 0x236c22686af068a 0x74324844b060e 0x1e0c00d8031082a 0xe4222803b003e)) (q (w 0x1d6c3d68045000e 0x4613281ec800f 0x1924138807d01d2 0x7626b844b0202) (w 0x1c8452980e70321 0xa0c29e800309d6 0x4d4275401f8e2a 0xe623f80a68063)))))) (q (q (q (q (q (w 0x1c6a01dc2d108b9 0xc6018803903b2 0xa1a01cc4370435 0xfe01887150812) (w 0xfc01c84730371 0x99c01887150dae 0xfc1fb8286807f 0x38c13380310e2a)) (q (w 0xafc0ef403f8a7a 0x1c5401f87230b12 0x212c31140458062 0xe4055882d057e) (w 0xe8c4b38045145e 0x1c541b2803f0e46 0xe5a018c3730062 0x215401c80190302))) (q (q (w 0xd9436b8967139e 0xe60188721074a 0xe401780a10e2d 0x117201cc0310e42) (w 0x12b40a082bd019e 0x38c13380af07fe 0x1c841d786d703c2 0x116a01fc53d0062)) (q (w 0x25c031404585a2 0xfe0188721007e 0xc4390801f005d 0x7e01f87170072) (w 0x97c01981f70971 0x11341a385e304d2 0x9c400840338c92 0x1fc40e8855b01d2)))) (q (q (q (w 0x741f283db0066 0x1c6c387871d09ae 0x1c8401c87150016 0xe42db80118062) (w 0x7c392803f0e2e 0x1c6c24b8718803b 0xc4390801f8016 0x87414981588067)) (q (w 0xec40be80330556 0xbc00e86b90816 0xc4390803f0e2e 0x5ec00889fe803b) (w 0x10540f9821d0e2e 0x202c39282ab003a 0x4601887210762 0x7a019c00b17e1))) (q (q (w 0x4601887210022 0x1c5c1d782cf0e45 0xc43908011005e 0x11541d781da803f) (w 0xbc38b801f08a2 0x7401887210022 0x7601987208023 0x4438c401f8062)) (q (w 0x24438b4011803e 0x14f424e8721005e 0x22bc2648186803f 0x1c841d580fb0416) (w 0x4d438a8723093a 0x7e0088713003e 0x432018c1750499 0x1c82019c53706d6))))) (q (q (q (q (w 0x1c4c1f0800b13d6 0x12c38a40398022 0x1c4c0058721007f 0x45c438404f8022) (w 0x132c57a81c106d6 0x15fc1818a430ac2 0x33423388af0016 0x110c55081e90dae)) (q (w 0x1ae400f871b009e 0x443898717121e 0x188c15380f480a3 0xb4405a80b105c6) (w 0x119c36b83cf074e 0x167c0284069858a 0x2c39080390e46 0x1c6c02780690e2e))) (q (q (w 0xb140a1401f803e 0x1b5c2bf80cc8073 0x119c4578af50596 0x110c55081e90016) (w 0x1c8a01cc03900d2 0xe605380390392 0x7c20a850b12b5 0xe4390838b002a)) (q (w 0x7c20a895a809f 0xe4390838b002a 0x9dc016828e80a3 0xb45584091855e) (w 0x11d4048847908e6 0xdac5048299055e 0x54027805106da 0x105436b80390e42)))) (q (q (q (w 0x73201cc38b003e 0x1c4c35c81b507c6 0x5c38d404f8022 0xfa028c267093a) (w 0xfe00887130072 0x1c8401781d70e2d 0x4401c80d7007e 0x1a7410081328123)) (q (w 0x105400583b3028a 0xbc38b8713026a 0x4406b803f0e42 0xe438a80910e4a) (w 0xe406b80e3003e 0xc4311401f8022 0x54132821c8063 0x104438980030d72))) (q (q (w 0xe60088445003e 0x204c40f804f121d 0x19fc33a867d0b8e 0x1ae401c87210a2a) (w 0x183201cc0110e26 0xdd41bb83050192 0x32c2b68030807f 0xc60088713016e)) (q (w 0x13e1bd83050655 0x3ec49e82c70061 0x107c01f8359009e 0x253c2258715082a) (w 0x204c40f8ac1089e 0x19fc33a867d0b8e 0xf54235871d0a2a 0xe40088713003e))))))))) (q (q (q (q (q (q (q (q (w 0x103400a820e8063 0x1c84017800301ae 0x4438980390062 0x204c1954031803e) (w 0x19fc33a89750b8e 0x243c192812b0a2a 0x7c38983d50e3a 0x167c22786b90022)) (q (w 0x1c9201cc01f07aa 0x53a01fc031087e 0x112c192871d12ea 0x19d4409867f0b8e) (w 0xf542cf844f0a2a 0x2460088713003e 0x1a7405b80ad0365 0x1b5c38e834b009e))) (q (q (w 0xf54225844f064a 0x8440088713003e 0x19d42e388130122 0xfc2cf85150cfe) (w 0x14409a40398072 0x4438980390e2a 0xc00a85188073 0xe4390802f0ae6)) (q (w 0x4438980310e4a 0xddc05b8226802b 0x1914349881304ce 0x1c6c1ad801f07aa) (w 0x6b40a985250016 0x5438b804b0e42 0xbe0088713026a 0xd6c40987d9004d)))) (q (q (q (w 0x32c10e4027826a 0xbfc13a84c31206 0x1c3c01386930fc6 0xd6c00f83d508d6) (w 0x1c6c26b81350a4a 0xbc21184210016 0x12c39081ad02a6 0x5438b80110e26)) (q (w 0x1c5403480a6804f 0xbe00a8717004e 0xbe01782250e41 0x7c20183f315e9) (w 0x2bd2018c0150e2e 0x3a420083f10fe6 0x4ac57e81030e46 0x145433f85c7003e))) (q (q (w 0x9c38a80110e26 0x70a008c0150e2e 0x9c38a83a701e6 0xd8c14880150e2e) (w 0xc423987f30856 0x1c84008840307e6 0x7c36b802f144a 0x1c5c0138715074e)) (q (w 0x101456b4011802a 0x4400a8717003e 0x1124008c01117ee 0x460088719003a) (w 0x6200ac2d10849 0xa8c008401d8992 0x1ddc0018786803f 0x9e16280e48007))))) (q (q (q (q (w 0x2762017cb6b0021 0x127c3be4031831a 0x2aec01cc0110016 0x3c4009403f8ae6) (w 0x14612d81ed009f 0x8d411881651622 0x2d3a034c0390dd6 0xd3c0418415021e)) (q (w 0xf141ea811b0062 0x1b412381bd0306 0x8140d54091827e 0x2c44048409782d2) (w 0x1b6123806d012e 0xc601886410899 0x214c327830d14f5 0x107c02986d512ea))) (q (q (w 0x9d4565865f0062 0x1a941a582011716 0x99413186c300da 0x32c26b86eb0a7a) (w 0x251c05984970ef6 0x1e1c0348b6b0ef2 0x2c3be8039007e 0x265a018c77f0e86)) (q (w 0x840bf85b907aa 0x42436180e9007a 0x204c2fb826503c6 0xc42ff860110a2) (w 0x2cc06584970ef6 0x2c3be8743128e 0x1e72018c0690072 0x6042394007800e)))) (q (q (q (w 0xe6163836513ba 0x51a01fc00b0ef9 0x10ec00c4069875a 0x3ec0b9406d886a) (w 0x25e0fc82c08123 0x4d204cc8ed0269 0x23c14b40a789e6 0x2ae1368134811f)) (q (w 0x52a056c00d0661 0x2c02140af801a 0x2ce20e8b208087 0x42010c0c90041) (w 0x59400840bf840a 0x31e12380108187 0x42032c0650021 0x8b400840c982d6))) (q (q (w 0x35e0c18010819f 0x4206cc18b0021 0x5bc00840df82d2 0x1ae035801081c7) (w 0x65a008c1890021 0x6640bb40e58332 0x316062811481cf 0x39a049c1350125)) (q (w 0x39e23a8479039e 0x1a22079c0d90921 0x1ca425480d90592 0x14045e840f587d6) (w 0xda408f81ba8203 0x227400982f70b92 0x174c15580e301be 0x119c221848f0346)))))) (q (q (q (q (q (w 0x1c1c1f584a90d12 0x44009410f8e52 0x3d607a810e8223 0x10e14284e30085) (w 0xe8c42488550291 0x392087c3650816 0x1404b407f80fe 0x4a002c38b0036)) (q (w 0x125419a80b113a2 0x2c61628aa108ce 0x2ee05d820d043d 0xf22072c0c70a3d) (w 0x4e2071c46701c6 0x142c0734115858a 0x203c10c811081cf 0x36434441119022))) (q (q (w 0x4c42d825a822f 0x39208fc0c90186 0x39c0ac40e58762 0x20403f40e78556) (w 0x1cc05f81d280ff 0x37c23b408181be 0x30c11940df8996 0x4ae21f8ada8243)) (q (w 0x33c00880fd0339 0x486067812081fb 0x62096c1fb05e1 0x58a03dc33d00f6) (w 0xde41ef80290b9a 0x139c00e402986ee 0x22b4091863f0606 0x76298843f126a)))) (q (q (q (w 0x4f400e826502c1 0x3ec09589351272 0xfac298843f0506 0x3428982ef04ce) (w 0x5e413383ea8247 0x48e091800d0442 0x127404b82670f51 0x10cc0d141238246)) (q (w 0x132c040413384ce 0x48c00f82ee8103 0x15342b180708247 0x1244249850d076a) (w 0x182c01440718a62 0x3cc28681a68053 0x4e609182c501b2 0x10c42d850f049d))) (q (q (w 0x46c00c890d0872 0x1b0c29880df115e 0x99c52181350346 0x994091800d08ce) (w 0x4d405140438272 0x10e09c804304ce 0x2d41b6804d0531 0xf3c162802711d2)) (q (w 0x340918133074e 0x1ac00940278086 0x2fc04f404380ca 0x2a42032c13f00e6) (w 0x84406780b581b2 0x9e01380bf8246 0x1208dca430031 0x4e43b3812308fe))))) (q (q (q (q (w 0x2fc09c8185004e 0xa0442088bc804f 0x38423d40bf8362 0x2fc11f823b0ae2) (w 0x1fc04440bf8a12 0x4ac19e813b036e 0x9a03fc28301f6 0x119c45740278952)) (q (w 0x10fc09f807e8113 0x7600e804680ff 0x27740368039072d 0x11e1d1800d06ca) (w 0x654070c0b7134d 0xe8c4c1856901d2 0x54401a8019054a 0x11c2c0843f004e))) (q (q (w 0x8ea01ac0270a26 0xd2023c00d017e 0x9c4c080270142 0x2fe1908018806b) (w 0xd2023c0fb008d 0x34c0604035887e 0x134035831305ba 0xb144cd82e905c6)) (q (w 0x13600682a50746 0x1ef41418989008d 0x31c512406b818e 0xb1406c80708183) (w 0xee456c807b0362 0x3ec21f8531027e 0x4b2038c00d0506 0x26c53e8831068e)))) (q (q (q (w 0x23c404f407b84ba 0x4fc1a980750c0e 0x113430d86af0caa 0x182c1be40759042) (w 0x16e40e3835f0176 0x9404684fb00ae 0x17dc2d886650212 0x180430188511026)) (q (w 0x2e2c19686790bfe 0x1abc26a80750402 0x22b403889350d0a 0x9741908347087e) (w 0xf541c580cb159a 0x1d6c3d683df0a7a 0x7409540258a62 0x24d43d384970f3a))) (q (q (w 0x3407d843f0a62 0xb1406c89ca803b 0x9c421f80fb003a 0x962228025003b) (w 0x1c6006863f0f39 0x36407981131635 0x1c424b87a7058a 0x32c298867901d2)) (q (w 0x940ea81f7003a 0x13ea00ec44507aa 0x180c26e866510c6 0x111c0298acd025a) (w 0xf5403d825d083e 0x902012c3df07ae 0x35c4b581e50a1e 0x3ec45680cd174e))))))) (q (q (q (q (q (q (w 0x2c6c0794071801a 0x125c3d382c501b2 0x9c407d80710f3a 0x743dd857f004a) (w 0x1d6c3d6844507aa 0x43c3b9401d8182 0x10200ec0c1003a 0x3e2012c3a514b2)) (q (w 0x2774517896b0072 0x1dcc00683650746 0x1e9c24b80068073 0x1b3c1f18038800f) (w 0x76060801d07aa 0x1b42be4039853a 0x133c03388d1054a 0x106006844507aa))) (q (q (w 0x2c0638283008d 0x1041f087771376 0x15f406385208083 0xeac02080478aa2) (w 0x10600e8039088a 0xeac023800b00d5 0xe400e84450082 0x70410b823a803b)) (q (w 0x1ee201cc00d1622 0x1b3c020c267021e 0x8dc01b404784ca 0x110c16580190fd6) (w 0x15fc16284670112 0x2a8422181e9019a 0x1ee43d38445129a 0x341ea801d04ce)))) (q (q (q (w 0x2fb201bc01d093e 0x2fa012c00b004a 0x9d43558acd0baa 0x1b241ef807b0eae) (w 0xf5c252879707c6 0x11ca033c7a30e9e 0x10541ce8399029a 0x3ec252879700ce)) (q (w 0xf8c36488ad0756 0x28dc3d5800d0016 0xf5401280230196 0x2c13387a9003a) (w 0x175407f4025806e 0x7201bc00d115a 0xda00ec025093e 0x109c3c540258756))) (q (q (w 0x19e13380a8806f 0x304005849f006d 0x1ae00e8067003a 0x8fc06f80d70071) (w 0x10bc02240398426 0x2a404a85790752 0x741338be907aa 0x22b401d404580d6)) (q (w 0x1e4401dc42f0282 0xe9c02283d5003a 0x1ae022801d0f22 0x1e442bd814104a1) (w 0x1140358551003a 0xcc0a0801480d7 0x1e4403587bb07aa 0x1145d1801d008a))))) (q (q (q (q (w 0x7626e84a0802b 0x21c4ba89b90895 0x17142e386050caa 0x204c3258aa68067) (w 0x3bc000899700c2 0x601e85ab0b76 0x214440980210975 0xf400080870bfe)) (q (w 0x32c019810903c6 0x113c1ae82068003 0x19541bb89750896 0x1162df85c71026) (w 0x192c16688130975 0xd1403283b880d7 0x1ac553844f0d5e 0x78c084803d00aa))) (q (q (w 0xe2c07d843f008a 0x32c3ad87ad002a 0x1dcc000800d0f76 0xe2c13286cf0082) (w 0x1e443ad87ad002a 0x1cc0f58ad28003 0xd0c085813b013a 0x25ac2398083069e)) (q (w 0x106006813f0d0a 0x102032c5d51299 0x3a402a8065115a 0xcc020c1e30212) (w 0x1ee43ad87ad0f76 0x32c09886af04ce 0x543c882650d9e 0xe2c022804080ab)))) (q (q (q (w 0x4c4357875b0f5a 0x5413286cf0196 0x1ee400080550aa2 0x1e44023877304ce) (w 0x1fcc23080188003 0x342394041874e 0x11e0068b10808b 0x45202ac00d023d)) (q (w 0x43400c400d801a 0xe9c202803a80cb 0x614e8ba30002 0x2b402283330115) (w 0xaac2ec8079024a 0xee1d5836512ce 0x29e2022c0c10001 0x3a4012406b818e))) (q (q (w 0xcc35586c903c6 0x1db4065813104ca 0xec24f800b0e9e 0x4a41d585190afa) (w 0x1e5a019c4450716 0x127c005806d894a 0x11400a803300e3 0x3ec01240338002)) (q (w 0x4c413286b30da6 0x15f401d87770196 0x22dc22283ab0a32 0x402280150066) (w 0x1e2c2138bec804b 0x114012800b093e 0x9400080670002 0x1b4403f86b0804b)))))) (q (q (q (q (q (w 0x1dd406582650262 0x14642b9895d04ce 0x1462019c3ab0016 0x9401983ab0c72) (w 0x60008015008a 0x1ee400d800704a9 0x1e13380010f06 0x240425b84df03e9)) (q (w 0x15c02d88e30b22 0x6e008823e802b 0x31c072885d0ee9 0x1b0424f80e4804b) (w 0x99c00586c9026a 0x99400086c3000e 0xee07280068067 0x572022c0310f09))) (q (q (w 0x97413c85c7002a 0x5646d865504c6 0xec40be80e700d9 0xcc24f840b0016) (w 0x148a02bc03b000e 0xec02b80070016 0x15e0f3844a8077 0x1f4049864906c2)) (q (w 0x16340128003083a 0x1cfc3b78033023a 0x4d43ba800b012e 0x16e0008007008a) (w 0x1a8c01c8081008d 0x107424b8015077a 0x3b406380250006 0xcc02d80e901d6)))) (q (q (q (w 0x1dbc3ba800b012e 0x4d401d87690e7e 0x127c0008007008a 0xec3ba800b012e) (w 0x40038045026a 0x2e941688bea8003 0x15e401984050766 0x6000800700c6)) (q (w 0x2003c04f0221 0x3dc003400184ce 0x3943bb40078222 0x960fc87a8802b) (w 0xce3d580350ef9 0xde3d480370d91 0xe63d080350ef5 0xee07183870025))) (q (q (w 0x21a4021800d0e7d 0x1dc3a182c51096 0x3600085130e9e 0xf541fa88e10159) (w 0x14c5f7404f8bb2 0x14e4a789750bc6 0x21c177804f0eda 0x19f440f867f0c0e)) (q (w 0xa2027c0010a2a 0x16e410680bb014a 0xda014c03d0042 0x343d48265009e) (w 0x10dc0268018806f 0x1daa00cc981087a 0x21c029804d822e 0x207c33f86070946))))) (q (q (q (q (w 0x13e00085150cfa 0x32c0f180290211 0xb1400c804e8053 0x2c200cc037001a) (w 0x2841d18bbf1096 0xa22027c2c5006a 0x58c10085cb0092 0xf401080610202)) (q (w 0x21c08181090b56 0x19d440985c70c0e 0x19fc2d0825d0196 0x134010c0010a2a) (w 0x416284a3009e 0x6609480370032 0xd416281170e21 0x6600080190066))) (q (q (w 0x28c23384f90075 0xa436187670816 0x171c2d0881304ca 0x3428a867f0cea) (w 0x400c87850efa 0x10c05780a2801b 0xa620283ad00d2 0x28c3bf846b0041)) (q (w 0x99436180290ece 0x1e1400687790002 0x22408d400d8032 0x214251803908ce) (w 0x1e1c01382650d86 0x1df43c2800d0002 0x36407a400d8032 0xe2c00280250002)))) (q (q (q (w 0x161318001001a 0x1600284a90001 0x2006c0fb0081 0x1dda000c005093a) (w 0x99c0004005804e 0x1fb400780648003 0xffc1d681bf03fa 0x400f400f8282)) (q (w 0x140a00fc4a90033 0x9ac242827504a6 0x252447980bd0166 0x149420e80a70132) (w 0x112010c00106b6 0x40d24025826a 0xce00081a88053 0x8a201ac00103dd))) (q (q (w 0x411540378002 0xee00080da8073 0x37201ec00101a9 0x410840418002) (w 0x11600082328087 0x7b2024c0010469 0x4121404d8002 0x14e0008244809f)) (q (w 0x92202dc0010461 0x412540618002 0x196000816680c7 0x962033c0010231) (w 0x412d40698002 0x1d6000827280e7 0x9ea03bc0010325 0x414540798002)))))))) (q (q (q (q (q (q (w 0x1f6000829e80f7 0xad203fc0010565 0x404740818002 0x21600082ba8107) (w 0x89200bc001002d 0x406840878002 0x14600080508113 0x33a045c0010191)) (q (w 0x4061408d8002 0x24e0008120811f 0x3f202ac00100a9 0x2a43dc40018002) (w 0xfe01f8782812b 0x1e1a002c0050ee5 0xcda04bc783004e 0x5e00f8019002e))) (q (q (w 0x21c026807b008d 0x7e1f080208033 0x86078805b0025 0x5e00b801901ee) (w 0x6604280770025 0xf601e80410025 0x19c0468001009e 0x22c0194001802e)) (q (w 0x4400c40338082 0x10c0498047047e 0x1d043b94019811a 0x62000c0170002) (w 0x19c04680330122 0x5c02180010ece 0x8ec04980468003 0x10c033808d01f6)))) (q (q (q (w 0x14c009405b802e 0x24400d407780fa 0x24c0298077008e 0x19c06286c3011a) (w 0x19f42e38813103e 0x1de428a867f0cea 0x16c3c1877b0efe 0xe2000c0170002)) (q (w 0x21400980410116 0x14e05b804e8037 0x1ac01f84970ef5 0x15442be80170a26) (w 0x304018405b8002 0x5c033800100b6 0x234008801a8003 0x24c02382388037))) (q (q (w 0x7c3b5401b8036 0x7e00b87990f2e 0x2412018c053014d 0xc1c09a805700ba) (w 0x1fc42fb881f0eb2 0x17f4300860500be 0x2e412f8901024e 0x13a023c269083a)) (q (w 0xec409b404f810e 0x8a029c53d0aa2 0x7c04380310936 0x7e289800b0002) (w 0x5c3ce812f0f3d 0x10c046801a8063 0x6c00b894c8037 0x6c25187728037))))) (q (q (q (q (w 0x41c581350062 0x10c03486c68037 0x5c02bc07504da 0x23403486ce80b7) (w 0x16c251826d0086 0x16e00b894d0036 0x1d5202fc7550ee5 0x10743b588f309e2)) (q (w 0x128c02f4067802e 0x6c02d8067097e 0x20200dc001083a 0x6a02dc57d020a) (w 0x9c4028405f81ca 0x7fc02788310082 0x172033c41d09ae 0x9c402382890c4e))) (q (q (w 0x13c05c804100a2 0x1e8c3a786c903fe 0x20c005841d00ce 0x154402d805f002e) (w 0x6c029801b0002 0x1dac24b80228083 0x144c000838b004a 0x600b80410036)) (q (w 0x15f400d80c70a35 0x7c2a880010a7a 0x600d80410002 0x6e00584970f15) (w 0x2efa00fc26d0d89 0x1e22011c0170002 0x401187910036 0xec0074001802e)))) (q (q (q (w 0xcc59a8018801f 0x6e38281068033 0x1644150892312f1 0xd6c07680eb0412) (w 0x1c2402c82088047 0x98400e401b8036 0x1f644a1826b07ce 0x762fe85ff0fe2)) (q (w 0x292c1a882a90025 0x10bc1d3800d14ca 0xac01b400d8002 0x345258013005a) (w 0x10bc02183a714ca 0x5c051800d8002 0xac24b803e8057 0x3600b800d0ef6))) (q (q (w 0xe2c28984a30061 0x9b4363402b801a 0x12c02b876a805b 0x128c00b802b001a) (w 0x3c367402b8952 0x10c0468018801f 0x3401581350ee6 0x1e7200cc017129a)) (q (w 0xc600b802b092e 0x2cd459b808b00c5 0x1e9c06c823d1176 0x10c01585510062) (w 0x9b400c4031811a 0x3e000802b001e 0x1d6c3d6801d0511 0x3c3b980190f3a)))))) (q (q (q (q (w 0x5c01881ff0056 0x6c03782de803b 0x7413a84b70046 0x14943ad87ad04d6) (w 0xd6c018879d0032 0xac006800f0ee6 0x27d404a400d802e 0x21c0158001088a)) (q (w 0xbc000400f801a 0x1cc0104001801a 0x3443e8271009a 0x1b4007800103fe) (w 0x5c000800d0016 0x4c03285c88003 0x38401a400d807a 0x34008823d01d2))) (q (q (w 0x10c23f84690066 0x9f2007c017011a 0x423f800f004e 0x23c022400f802e) (w 0x340088239038a 0x3604680430066 0x25a008c0890071 0x1eec006808d00f2)) (q (w 0x4007847f08d2 0x2340034013802e 0x1e000800f0f76 0x22c00880ab0d9d) (w 0x1404680070012 0x11a400787bb001a 0x5c000801308fe 0x1eac0068026800b)))) (q (q (q (w 0x1e00b800108d2 0x2600b80010e21 0x240e2808f0051 0x1400380d90472) (w 0x1e9a003c08d0086 0x23400387bb016a 0x1600080050086 0x152003c001002a)) (q (w 0x14063804900fa 0x343ba84a70013 0x2c234800700fe 0x182003c017000a) (w 0x1406080030afa 0xb401240038002 0x125c4a2400d802e 0x2400580c1001a))) (q (w 0x14222800300fe 0x12001c00706e6 0x40018795005e 0x31c4fb801e8003) (w 0x403f80950012 0x600180050a26 0x5c00080711299 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  intro h12 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h120 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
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
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2735175 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u56 (R u32 Z1202 32) 56),Z2369,Z3616⟩,⟨(R u79 Z334 79),(R u91 Z1597 91),(R u52 Z2597 52),Z3866⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u101 (R Z1904 u69 69) 101),(R u57 Z2928 57),Z4011⟩,⟨(R Z962 u27 27),(R Z2164 u122 122),(R (R Z3316 u96 96) u120 120),Z4128⟩⟩,⟨⟨(R u1 Z38 1),Z1322,Z2394,Z3666⟩,⟨Z406,Z1732,(R u52 Z2656 52),Z3904⟩,⟨Z698,Z1958,(R (R Z3104 u116 116) u122 122),Z4031⟩,⟨Z1029,Z2250,Z3339,Z4147⟩⟩,⟨⟨(R u1 Z103 1),(R (R u91 Z1393 91) u123 123),(R u79 Z2428 79),Z3746⟩,⟨(R u12 Z470 12),(R u100 Z1797 100),(R u56 Z2767 56),Z3950⟩,⟨(R u79 Z807 79),(R u101 Z2000 101),Z3186,Z4082⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z2304 101),Z3434,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R Z164 u36 36),(R u32 (R u30 Z1504 30) 32),Z2485,Z3823⟩,⟨(R Z507 u76 76),(R u100 Z1862 100),Z2849,Z3991⟩,⟨Z903,(R u57 Z2076 57),Z3245,Z4100⟩,⟨(R u85 Z1158 85),Z2341,Z3525,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R Z1232 u96 96) u120 120),Z2373,Z3620⟩,⟨(R Z349 u69 69),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2636,Z3874⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u37 Z1908 37),(R u121 Z2941 121),Z4015⟩,⟨(R u91 Z970 91),(R Z2169 u122 122),Z3320,Z4133⟩⟩,⟨⟨(R u1 Z45 1),(R Z1338 u122 122),(R u79 Z2412 79),Z3707⟩,⟨(R u65 Z434 65),(R u100 Z1751 100),(R u56 (R u52 Z2665 52) 56),Z3910⟩,⟨(R Z721 u94 94),(R u37 Z1969 37),(R u57 Z3112 57),Z4037⟩,⟨(R Z1040 u116 116),Z2255,Z3351,Z4152⟩⟩,⟨⟨(R u65 Z118 65),Z1435,(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R u12 Z474 12),(R u100 Z1801 100),Z2796,Z3954⟩,⟨Z830,(R u56 Z2025 56),(R (R Z3206 u94 94) u122 122),Z4086⟩,⟨(R u85 Z1103 85),(R u101 Z2313 101),Z3441,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u32 (R u30 Z1514 30) 32),Z2537,Z3832⟩,⟨Z512,(R (R u100 Z1868 100) u116 116),(R Z2853 u120 120),Z3997⟩,⟨Z922,(R u121 Z2100 121),(R Z3258 u123 123),Z4115⟩,⟨(R u85 Z1168 85),Z2346,Z3563,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 (R u91 Z1265 91) 121),Z2378,Z3639⟩,⟨Z381,(R u37 (R u1 Z1677 1) 37),(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨(R u79 Z648 79),(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4021⟩,⟨(R u91 Z980 91),(R (R Z2193 u44 44) u59 59),Z3325,Z4138⟩⟩,⟨⟨(R u65 Z67 65),(R u91 Z1370 91),(R u79 Z2417 79),Z3713⟩,⟨(R u65 Z447 65),Z1755,(R u37 (R u21 Z2719 21) 37),Z3916⟩,⟨(R u79 Z766 79),(R u101 Z1985 101),(R u121 Z3132 121),Z4042⟩,⟨(R u85 Z1060 85),(R u100 Z2263 100),Z3395,Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R u30 (R u21 Z1456 21) 30),Z2464,Z3762⟩,⟨Z491,Z1817,(R Z2802 u120 120),Z3959⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z2048 100),Z3211,Z4090⟩,⟨(R u85 Z1112 85),(R u101 Z2322 101),Z3510,(R u85 Z1112 85)⟩⟩,⟨⟨Z284,Z1553,Z2574,Z3854⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 (R Z1888 u5 5) 37),(R u56 (R u52 Z2860 52) 56),Z4001⟩,⟨Z927,Z2112,(R Z3263 u123 123),Z4119⟩,⟨Z1182,Z2358,Z3570,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u91 Z1277 91) 121),Z2385,Z3651⟩,⟨Z402,(R u101 (R u65 Z1703 65) 101),(R u52 Z2649 52),Z3886⟩,⟨(R u79 Z656 79),(R u101 Z1937 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4026⟩,⟨Z989,(R Z2219 u123 123),Z3331,Z4142⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1389 91) u123 123),(R u79 Z2424 79),Z3719⟩,⟨(R u12 Z460 12),Z1782,(R u101 (R u85 Z2745 85) 101),Z3943⟩,⟨(R u79 Z774 79),(R u101 Z1995 101),(R u121 Z3144 121),Z4047⟩,⟨(R u85 Z1065 85),(R u37 Z2278 37),Z3427,Z4165⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1493 85),Z2480,Z3795⟩,⟨Z503,(R u100 Z1849 100),(R u56 Z2813 56),Z3983⟩,⟨(R u85 (R u65 Z875 65) 85),Z2064,(R (R Z3234 u59 59) u64 64),Z4094⟩,⟨(R u21 Z1143 21),Z2332,Z3517,(R u21 Z1143 21)⟩⟩,⟨⟨Z291,(R u91 (R u79 Z1591 79) 91),(R (R Z2591 u116 116) u122 122),Z3861⟩,⟨(R u79 Z556 79),(R u101 Z1894 101),(R u56 (R u52 Z2878 52) 56),Z4005⟩,⟨Z932,(R (R Z2141 u44 44) u58 58),Z3302,Z4124⟩,⟨(R u32 Z1193 32),Z2365,Z3612,(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1214,Z2370,Z3617⟩,⟨(R u79 Z335 79),(R u91 (R u79 Z1598 79) 91),(R u52 Z2600 52),Z3868⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1905,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4012⟩,⟨(R u91 Z967 91),(R Z2166 u122 122),Z3317,Z4130⟩⟩,⟨⟨(R u1 Z39 1),Z1328,Z2399,Z3668⟩,⟨(R u1 Z408 1),(R Z1735 u36 36),(R u56 (R u52 Z2658 52) 56),Z3907⟩,⟨Z701,(R u37 Z1959 37),Z3105,Z4032⟩,⟨(R Z1037 u116 116),(R u100 Z2251 100),Z3340,Z4148⟩⟩,⟨⟨Z113,(R u91 Z1422 91),Z2429,Z3749⟩,⟨(R u12 Z471 12),(R u100 Z1798 100),(R u56 Z2768 56),Z3951⟩,⟨(R u79 Z812 79),Z2009,Z3187,Z4083⟩,⟨Z1076,(R u101 Z2307 101),Z3436,Z1076⟩⟩,⟨⟨(R u100 Z174 100),(R u32 (R u30 Z1511 30) 32),Z2486,Z3826⟩,⟨(R Z508 u76 76),(R (R u100 Z1865 100) u116 116),Z2850,Z3992⟩,⟨Z906,(R u57 Z2080 57),Z3246,Z4101⟩,⟨(R u85 Z1159 85),Z2342,Z3557,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1235,Z2374,Z3632⟩,⟨(R Z375 u16 16),Z1659,Z2639,Z3875⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1910 37),(R u121 Z2942 121),Z4016⟩,⟨(R u91 Z971 91),Z2170,Z3321,Z4134⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1339 u94 94) u122 122),Z2413,Z3708⟩,⟨(R u65 Z437 65),(R u100 Z1752 100),(R u52 (R Z2671 u36 36) 52),Z3911⟩,⟨(R Z722 u94 94),(R u37 Z1970 37),(R u57 Z3117 57),Z4039⟩,⟨(R Z1041 u116 116),(R u100 Z2257 100),Z3357,Z4153⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1446 u76 76) u96 96),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R u12 Z475 12),Z1808,Z2797,Z3955⟩,⟨(R u21 (R u1 Z836 1) 21),(R u56 Z2031 56),(R (R Z3207 u94 94) u122 122),Z4087⟩,⟨(R u85 Z1106 85),(R u101 Z2316 101),Z3488,(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u32 (R u30 Z1515 30) 32),Z2541,Z3833⟩,⟨(R u12 Z516 12),(R (R u100 Z1869 100) u116 116),(R Z2854 u120 120),Z3998⟩,⟨Z923,(R u121 Z2102 121),(R Z3259 u123 123),Z4116⟩,⟨(R u85 Z1170 85),Z2353,Z3564,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z1268 121),Z2381,Z3641⟩,⟨Z387,(R u37 (R u1 Z1678 1) 37),(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨Z650,(R u101 Z1933 101),Z3052,Z4023⟩,⟨Z981,(R (R Z2194 u44 44) u59 59),Z3326,Z4139⟩⟩,⟨⟨(R u65 Z68 65),(R u91 Z1372 91),(R u79 Z2418 79),Z3715⟩,⟨(R u65 Z450 65),Z1758,(R u37 (R u21 Z2720 21) 37),Z3917⟩,⟨(R u79 Z771 79),(R u101 Z1986 101),(R u121 Z3137 121),Z4043⟩,⟨(R u85 Z1061 85),(R u100 Z2266 100),Z3399,Z4159⟩⟩,⟨⟨Z139,(R u21 Z1458 21),Z2467,Z3763⟩,⟨Z492,(R u100 Z1845 100),(R Z2803 u120 120),Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z2050 100),Z3227,Z4091⟩,⟨(R Z1128 u94 94),Z2325,Z3512,(R Z1128 u94 94)⟩⟩,⟨⟨Z287,(R u32 Z1557 32),Z2586,Z3858⟩,⟨(R u79 Z551 79),(R u101 Z1889 101),(R u56 Z2862 56),Z4002⟩,⟨Z928,Z2117,Z3291,Z4121⟩,⟨(R u32 Z1187 32),Z2359,Z3602,(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u121 Z1280 121),Z2387,Z3661⟩,⟨Z403,(R u101 (R u65 Z1704 65) 101),(R u52 Z2651 52),Z3898⟩,⟨(R Z669 u69 69),(R u101 Z1939 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4027⟩,⟨Z1001,(R Z2220 u123 123),Z3333,Z4143⟩⟩,⟨⟨Z87,(R (R u91 Z1390 91) u123 123),Z2425,Z3722⟩,⟨(R u12 Z462 12),Z1785,(R u101 (R u85 Z2746 85) 101),Z3944⟩,⟨(R u79 Z775 79),(R u101 Z1996 101),Z3155,Z4048⟩,⟨(R u85 Z1066 85),(R u37 Z2281 37),Z3428,Z4166⟩⟩,⟨⟨(R u12 Z152 12),(R Z1496 u94 94),Z2482,Z3810⟩,⟨Z504,(R u100 Z1853 100),(R u56 Z2814 56),Z3984⟩,⟨Z883,(R u57 Z2067 57),(R (R Z3236 u59 59) u64 64),Z4097⟩,⟨(R u21 Z1144 21),Z2333,Z3521,(R u21 Z1144 21)⟩⟩,⟨⟨Z300,(R u91 Z1592 91),(R Z2592 u122 122),Z3862⟩,⟨(R u91 (R u79 Z557 79) 91),(R u101 Z1895 101),(R (R u56 Z2883 56) u64 64),Z4006⟩,⟨Z933,(R (R Z2143 u44 44) u58 58),(R (R Z3312 u96 96) u120 120),Z4125⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2366,Z3613,(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1220,Z2371,Z3618⟩,⟨(R u79 Z343 79),(R u79 Z1599 79),Z2606,Z3870⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u37 Z1906 37),(R u121 Z2939 121),Z4013⟩,⟨Z968,(R Z2167 u122 122),Z3318,Z4131⟩⟩,⟨⟨(R u1 Z40 1),(R (R Z1336 u94 94) u122 122),(R Z2408 u15 15),Z3670⟩,⟨(R u1 Z421 1),(R u100 Z1749 100),(R u56 (R u52 Z2660 52) 56),Z3908⟩,⟨(R Z718 u94 94),(R u37 Z1960 37),(R u57 Z3106 57),Z4033⟩,⟨(R Z1038 u116 116),Z2252,Z3341,Z4149⟩⟩,⟨⟨(R u65 Z116 65),(R u91 Z1424 91),Z2435,Z3752⟩,⟨(R u12 Z472 12),(R u100 Z1799 100),Z2770,Z3952⟩,⟨Z818,Z2011,Z3198,Z4084⟩,⟨(R u30 (R u21 Z1081 21) 30),(R u101 Z2310 101),Z3437,(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨(R u100 Z177 100),(R u32 (R u30 Z1512 30) 32),Z2487,Z3829⟩,⟨(R Z509 u76 76),(R u100 Z1866 100),Z2851,Z3995⟩,⟨Z920,(R u121 Z2093 121),Z3252,Z4102⟩,⟨(R u85 Z1166 85),Z2344,Z3559,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1245 57),Z2375,Z3635⟩,⟨(R Z377 u16 16),(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u116 116) u123 123),Z3876⟩,⟨(R u79 Z645 79),(R u37 Z1911 37),(R u121 Z2943 121),Z4017⟩,⟨Z972,Z2188,Z3322,Z4135⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1340 u94 94) u122 122),Z2414,Z3710⟩,⟨(R u65 Z441 65),(R u100 Z1753 100),(R u37 (R u21 Z2710 21) 37),Z3912⟩,⟨(R Z723 u94 94),(R u37 Z1973 37),(R u57 Z3118 57),Z4040⟩,⟨(R u21 Z1044 21),(R u100 Z2260 100),Z3359,Z4156⟩⟩,⟨⟨(R u65 Z128 65),(R u30 (R u21 Z1449 21) 30),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760⟩,⟨Z478,Z1810,Z2798,Z3956⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z2042 100),(R (R Z3209 u94 94) u122 122),Z4088⟩,⟨(R u85 Z1108 85),(R u101 Z2317 101),Z3495,(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u32 (R u30 Z1516 30) 32),Z2551,Z3835⟩,⟨(R u12 Z521 12),(R (R u100 Z1870 100) u116 116),(R Z2855 u120 120),Z3999⟩,⟨Z924,(R u121 Z2106 121),(R Z3260 u123 123),Z4117⟩,⟨(R u85 Z1171 85),Z2354,Z3568,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u121 Z1271 121),Z2382,Z3645⟩,⟨Z400,(R u101 (R u65 Z1692 65) 101),(R Z2646 u123 123),Z3883⟩,⟨Z651,(R u101 Z1934 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4024⟩,⟨(R u91 Z982 91),(R (R Z2195 u44 44) u59 59),Z3327,Z4140⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1375 91),Z2420,Z3716⟩,⟨Z455,Z1763,(R u101 (R u85 Z2736 85) 101),Z3941⟩,⟨(R u79 Z772 79),(R u101 Z1987 101),(R u121 Z3138 121),Z4044⟩,⟨(R u85 Z1062 85),(R Z2272 u76 76),Z3410,Z4160⟩⟩,⟨⟨Z141,(R u85 Z1488 85),Z2469,Z3764⟩,⟨Z495,(R u100 Z1846 100),Z2806,Z3981⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z2055 100),(R (R Z3232 u59 59) u64 64),Z4092⟩,⟨Z1129,Z2329,Z3514,Z1129⟩⟩,⟨⟨Z288,(R u32 Z1562 32),(R (R Z2588 u116 116) u122 122),Z3859⟩,⟨(R u91 Z554 91),(R u101 Z1890 101),(R u56 (R u52 Z2865 52) 56),Z4003⟩,⟨Z929,(R (R Z2138 u44 44) u58 58),Z3293,Z4122⟩,⟨(R u32 Z1190 32),Z2361,Z3604,(R u32 Z1190 32)⟩⟩⟩,⟨⟨⟨Z35,Z1288,Z2388,Z3663⟩,⟨Z404,Z1712,(R u56 (R u52 Z2652 52) 56),Z3900⟩,⟨Z671,(R u101 Z1941 101),(R (R Z3101 u122 122) u123 123),Z4028⟩,⟨(R Z1010 u28 28),(R Z2221 u123 123),Z3335,Z4145⟩⟩,⟨⟨(R u1 Z90 1),(R (R u91 Z1391 91) u123 123),(R u79 Z2426 79),Z3724⟩,⟨(R u12 Z463 12),(R Z1788 u36 36),Z2753,Z3947⟩,⟨(R u79 Z776 79),(R u101 Z1997 101),Z3158,Z4049⟩,⟨(R u85 Z1068 85),(R u37 Z2284 37),Z3432,Z4167⟩⟩,⟨⟨(R u12 Z155 12),(R u32 (R u30 Z1501 30) 32),Z2483,Z3816⟩,⟨Z505,(R u100 Z1857 100),(R u56 Z2815 56),Z3989⟩,⟨Z894,(R u57 Z2070 57),Z3239,Z4098⟩,⟨(R u85 Z1156 85),Z2335,Z3522,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1595 79),(R (R Z2593 u116 116) u122 122),Z3863⟩,⟨(R u91 Z558 91),(R u101 Z1898 101),(R u57 Z2924 57),Z4007⟩,⟨Z934,Z2152,(R (R Z3314 u96 96) u120 120),Z4126⟩,⟨(R u32 Z1199 32),Z2367,Z3614,(R u32 Z1199 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1230 u96 96) u120 120),Z2372,Z3619⟩,⟨(R u79 Z346 79),(R u32 (R u30 Z1608 30) 32),(R Z2620 u59 59),Z3872⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R u37 Z1907 37),(R u121 Z2940 121),Z4014⟩,⟨Z969,(R Z2168 u122 122),Z3319,Z4132⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1337 u94 94) u122 122),Z2409,Z3680⟩,⟨Z429,(R u100 Z1750 100),(R u52 Z2662 52),Z3909⟩,⟨(R Z720 u94 94),(R u37 Z1961 37),(R u57 Z3111 57),Z4036⟩,⟨(R Z1039 u116 116),(R u100 Z2254 100),Z3342,Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R u91 Z1429 91),Z2437,Z3756⟩,⟨(R u12 Z473 12),(R u100 Z1800 100),Z2778,Z3953⟩,⟨(R (R Z829 u76 76) u96 96),(R u56 Z2019 56),(R Z3205 u122 122),Z4085⟩,⟨(R u21 Z1086 21),(R u101 Z2311 101),Z3439,(R u21 Z1086 21)⟩⟩,⟨⟨Z179,(R u32 (R u30 Z1513 30) 32),(R u121 Z2516 121),Z3830⟩,⟨(R Z511 u76 76),(R (R u100 Z1867 100) u116 116),Z2852,Z3996⟩,⟨Z921,(R u121 Z2096 121),Z3257,Z4114⟩,⟨(R u85 Z1167 85),Z2345,Z3560,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1256 u27 27),Z2376,Z3637⟩,⟨(R Z378 u16 16),(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u116 116) u123 123),Z3880⟩,⟨(R u79 Z647 79),(R u37 Z1913 37),(R u121 Z2944 121),Z4020⟩,⟨(R u91 Z979 91),(R (R Z2191 u44 44) u59 59),Z3323,Z4136⟩⟩,⟨⟨(R u65 Z65 65),(R u91 Z1369 91),(R u79 Z2415 79),Z3712⟩,⟨(R u65 Z446 65),(R u100 Z1754 100),(R u37 (R u21 Z2716 21) 37),Z3915⟩,⟨(R u79 Z751 79),Z1983,Z3129,Z4041⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2261,Z3384,Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R u30 (R u21 Z1455 21) 30),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3761⟩,⟨Z479,Z1811,Z2799,Z3958⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z2044 100),(R (R Z3210 u94 94) u122 122),Z4089⟩,⟨(R u85 Z1109 85),(R u101 Z2320 101),Z3505,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z188 u76 76),(R u30 Z1525 30),(R u52 Z2557 52),Z3840⟩,⟨(R (R Z538 u15 15) u27 27),(R u37 Z1882 37),(R Z2856 u120 120),Z4000⟩,⟨Z925,(R u121 Z2109 121),(R Z3262 u123 123),Z4118⟩,⟨Z1180,Z2356,Z3569,Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 (R u91 Z1274 91) 121),Z2383,Z3649⟩,⟨Z401,(R u101 (R u65 Z1698 65) 101),(R u56 (R u52 Z2648 52) 56),Z3885⟩,⟨Z654,(R u101 Z1936 101),Z3097,Z4025⟩,⟨Z985,(R Z2217 u123 123),Z3328,Z4141⟩⟩,⟨⟨(R u65 Z70 65),(R u91 Z1381 91),(R u79 Z2421 79),Z3718⟩,⟨Z459,Z1765,(R u101 (R u85 Z2742 85) 101),Z3942⟩,⟨(R u79 Z773 79),(R u101 Z1988 101),(R u121 Z3143 121),Z4045⟩,⟨(R u85 Z1064 85),Z2276,Z3424,Z4161⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1490 85),Z2471,Z3784⟩,⟨Z502,(R u100 Z1848 100),(R u56 Z2811 56),Z3982⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z2061 u120 120),(R (R Z3233 u59 59) u64 64),Z4093⟩,⟨(R u21 Z1140 21),Z2330,Z3515,(R u21 Z1140 21)⟩⟩,⟨⟨Z290,(R (R Z1579 u15 15) u27 27),(R (R Z2589 u116 116) u122 122),Z3860⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1891 101),(R u56 (R u52 Z2866 52) 56),Z4004⟩,⟨Z930,(R (R Z2140 u44 44) u58 58),Z3296,Z4123⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2362,Z3608,(R u56 (R u32 Z1191 32) 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1312 u28 28) u58 58),Z2390,Z3665⟩,⟨Z405,Z1729,(R u56 (R u52 Z2654 52) 56),Z3901⟩,⟨(R u30 Z690 30),Z1957,(R (R (R Z3102 u116 116) u122 122) u123 123),Z4029⟩,⟨Z1017,(R Z2222 u123 123),Z3337,Z4146⟩⟩,⟨⟨(R u1 Z92 1),(R (R u91 Z1392 91) u123 123),(R u79 Z2427 79),Z3742⟩,⟨Z469,(R u100 Z1796 100),(R u56 Z2764 56),Z3948⟩,⟨(R u79 Z805 79),(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64),Z4081⟩,⟨(R u85 Z1073 85),(R u37 Z2287 37),Z3433,(R u85 Z1073 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u32 (R u30 Z1503 30) 32),Z2484,Z3817⟩,⟨(R Z506 u76 76),(R u100 Z1859 100),Z2824,Z3990⟩,⟨Z898,(R u57 Z2074 57),Z3241,Z4099⟩,⟨(R u85 Z1157 85),Z2340,Z3524,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u91 (R u79 Z1596 79) 91),Z2594,Z3864⟩,⟨(R u12 Z567 12),(R u101 Z1901 101),(R u57 Z2925 57),Z4008⟩,⟨Z936,Z2156,(R (R Z3315 u96 96) u120 120),Z4127⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2368,Z3615,(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
