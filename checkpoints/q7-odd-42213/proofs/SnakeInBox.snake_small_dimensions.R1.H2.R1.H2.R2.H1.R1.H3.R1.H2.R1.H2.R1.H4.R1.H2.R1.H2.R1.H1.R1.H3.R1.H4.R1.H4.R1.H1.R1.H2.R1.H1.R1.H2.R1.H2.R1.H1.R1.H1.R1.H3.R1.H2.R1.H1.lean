import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2703233 : Store4 := (node (node (node (node (node (lf 155653) (lf 32988906012708) (lf 140202699612375) (lf 117659958689846)) (node (lf 10134659219) (lf 103916399665309) (lf 7315693613) (lf 10134659219)) (node (lf 10773348923201055662084) (lf 14430036103) (lf 1126034062429536434) (lf 10773348923201055662084)) (node (lf 15906250925) (lf 132506252353741) (lf 3293455) (lf 15906250925))) (node (node (lf 11074084997) (lf 531458844581576742) (lf 9445746397716005191840) (lf 139652339056726)) (node (lf 98966516703364) (lf 4228341815) (lf 13503521126143398363182) (lf 98966516703364)) (node (lf 56628540153895) (lf 647245) (lf 1007675) (lf 56628540153895)) (node (lf 11879702695) (lf 531476438915366934) (lf 3309867) (lf 11879702695))) (node (node (lf 13355901063) (lf 106115288703145) (lf 9003056068993060733092) (lf 13355901063)) (node (lf 100065692762246) (lf 4362584124) (lf 62129856716849) (lf 100065692762246)) (node (lf 1035927981531652230) (lf 15906480325) (lf 572024230804963390) (lf 1035927981531652230)) (node (lf 35737416572945) (lf 16846151899) (lf 3162443) (lf 35737416572945))) (node (node (lf 112710479126669) (lf 1548349) (lf 132506789404901) (lf 112710479126669)) (node (lf 51681207435278) (lf 9445602264933327044768) (lf 1007715) (lf 51681207435278)) (node (lf 385069) (lf 16040730831) (lf 3162371) (lf 385069)) (node (lf 132504104607913) (lf 6510338139) (lf 3219847) (lf 132504104607913)))) (node (node (node (lf 1204357) (lf 103916265447589) (lf 1843297) (lf 117660629778496)) (node (lf 14161240211) (lf 103915996946589) (lf 132507057823917) (lf 14161240211)) (node (lf 99517145063557) (lf 1035945575865442438) (lf 974951) (lf 99517145063557)) (node (lf 15906218125) (lf 15101206673) (lf 3293461) (lf 15906218125))) (node (node (lf 7231862348606289805445) (lf 101717107957911) (lf 1859683) (lf 126459138850916)) (node (lf 5838659603) (lf 8523341871) (lf 132507192058063) (lf 5838659603)) (node (lf 10846928735012546469894) (lf 1794255) (lf 17114816699) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 999917878962176198) (lf 3244337) (lf 11745419407))) (node (node (lf 2751537159) (lf 105565532881064) (lf 56631493189671) (lf 2751537159)) (node (lf 180232) (lf 106115691421873) (lf 62129655382064) (lf 180232)) (node (lf 26940786663433) (lf 15906480269) (lf 1153061709118554334) (lf 26940786663433)) (node (lf 91882494582086001678942224) (lf 6241869853) (lf 3342667) (lf 91882494582086001678942224))) (node (node (lf 95667176464518) (lf 4094124061) (lf 132506789404841) (lf 95667176464518)) (node (lf 123708011454609) (lf 13758931077) (lf 811059) (lf 123708011454609)) (node (lf 1433773) (lf 1712209) (lf 3252619) (lf 1433773)) (node (lf 1466419) (lf 6510338127) (lf 139647641436176) (lf 1466419)))) (node (node (node (lf 1409359877) (lf 9002857885867424759956) (lf 6510329936) (lf 1835104)) (node (lf 3556941843) (lf 4362592315) (lf 1957999) (lf 3556941843)) (node (lf 125906229502117) (lf 14564335815) (lf 8523800663) (lf 125906229502117)) (node (lf 3288719375) (lf 5839151123) (lf 3309861) (lf 3288719375))) (node (node (lf 2617434119) (lf 855785096552530086) (lf 1876069) (lf 2617434119)) (node (lf 3691175943) (lf 106115691372719) (lf 140203773452495) (lf 3691175943)) (node (lf 96218610196615) (lf 6241787981) (lf 7315628093) (lf 96218610196615)) (node (lf 1450033) (lf 999917328870719638) (lf 3244351) (lf 1450033))) (node (node (lf 9740061023700435124228) (lf 8254906427) (lf 531481387455791142) (lf 9740061023700435124228)) (node (lf 51131384569877) (lf 106115557171377) (lf 9445818464107210014896) (lf 51131384569877)) (node (lf 26391030841352) (lf 6376005711) (lf 1148555359906676926) (lf 26391030841352)) (node (lf 106114751783057) (lf 6241755165) (lf 3178861) (lf 106114751783057))) (node (node (lf 7674638256168252850316) (lf 4362575917) (lf 15638241449) (lf 7674638256168252850316)) (node (lf 29140078370853) (lf 1630279) (lf 2007267) (lf 29140078370853)) (node (lf 1417261) (lf 62128917192721) (lf 3326211) (lf 1417261)) (node (lf 3959873587) (lf 6376054863) (lf 126454307012636) (lf 3959873587)))) (node (node (node (lf 4630683653) (lf 1499191) (lf 123710025179297) (lf 2080894)) (node (lf 10182836931262867980292) (lf 69823350956087) (lf 69826572574799) (lf 10182836931262867980292)) (node (lf 1026919682631049348) (lf 1044949476048404616) (lf 7986667575) (lf 1026919682631049348)) (node (lf 7449468967) (lf 119861130453138) (lf 3309863) (lf 7449468967))) (node (node (lf 11208302727) (lf 855784546461073558) (lf 59380406452260) (lf 11208302727)) (node (lf 5838921751) (lf 140200551833775) (lf 1144046262788145326) (lf 5838921751)) (node (lf 127005875364007) (lf 7315628109) (lf 7248511036) (lf 127005875364007)) (node (lf 62126769446959) (lf 8255152219) (lf 3227973) (lf 62126769446959))) (node (node (lf 11342520453) (lf 16845889723) (lf 1071984270166999206) (lf 11342520453)) (node (lf 34086605471758) (lf 7121298999747529801888) (lf 9445818463007429755056) (lf 34086605471758)) (node (lf 8560081976655523119240) (lf 7449731143) (lf 141303419248833) (lf 8560081976655523119240)) (node (lf 106114751766673) (lf 121510666272924) (lf 3285391) (lf 106114751766673))) (node (node (lf 1543675923) (lf 4094009373) (lf 7584194661) (lf 1543675923)) (node (lf 55528088969221) (lf 1468229558850871302) (lf 2056403) (lf 55528088969221)) (node (lf 4094009381) (lf 132506252353743) (lf 3260685) (lf 4094009381)) (node (lf 12550856883) (lf 140202833862875) (lf 126455112319016) (lf 12550856883))))) (node (node (node (node (lf 155655) (lf 32988906012692) (lf 140202699579599) (lf 123157516910646)) (node (lf 14161191059) (lf 106115557138605) (lf 7315497005) (lf 14161191059)) (node (lf 10773348927599370608644) (lf 15503777927) (lf 16443547829) (lf 10773348927599370608644)) (node (lf 11611185293) (lf 123709085556881) (lf 3178773) (lf 11611185293))) (node (node (lf 13221568645) (lf 531458844581576726) (lf 9445746397716005126304) (lf 126458870415456)) (node (lf 1237015) (lf 8523341883) (lf 13503584177088541343790) (lf 1237015)) (node (lf 56627600613383) (lf 181425459019852) (lf 8523833435) (lf 56627600613383)) (node (lf 12819243183) (lf 531472590289027094) (lf 3326251) (lf 12819243183))) (node (node (lf 13356032135) (lf 105565532897460) (lf 9003074083391570215076) (lf 13356032135)) (node (lf 117657878806662) (lf 35738289143856) (lf 62129789829200) (lf 117657878806662)) (node (lf 1384489) (lf 13758931085) (lf 572024230268092478) (lf 1384489)) (node (lf 62126769446953) (lf 14698569883) (lf 3195211) (lf 62126769446953))) (node (node (lf 112710479093893) (lf 35738222026781) (lf 15638257893) (lf 112710479093893)) (node (lf 106113677893777) (lf 9445602263833815416992) (lf 1007699) (lf 106113677893777)) (node (lf 483373) (lf 16040714439) (lf 3187075) (lf 483373)) (node (lf 132503030800529) (lf 53332690001999) (lf 1179664) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 101716973625493) (lf 53332690051153) (lf 123158187999296)) (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 132507057627309) (lf 7748434236364146507923)) (node (lf 125906229469349) (lf 14027382981) (lf 974935) (lf 125906229469349)) (node (lf 1433647) (lf 16174948497) (lf 3277083) (lf 1433647))) (node (node (lf 2617319431) (lf 105015777091751) (lf 6913040483) (lf 139653278580836)) (node (lf 188423) (lf 96114251527134608856891438) (lf 132507192058031) (lf 188423)) (node (lf 10847144907794660253702) (lf 14631420108) (lf 16846119099) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 999917878962176150) (lf 3260721) (lf 16040452263))) (node (node (lf 1140924421) (lf 4228358203) (lf 61029808136231) (lf 1140924421)) (node (lf 163848) (lf 106115691389105) (lf 132507192107241) (lf 163848)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 1153061709118554302) (lf 26940786647049)) (node (lf 91882494649641645491191824) (lf 6510321741) (lf 3211601) (lf 91882494649641645491191824))) (node (node (lf 113261375774854) (lf 35738221977645) (lf 15638257833) (lf 113261375774854)) (node (lf 105563922071696) (lf 15369543813) (lf 679987) (lf 105563922071696)) (node (lf 1532077) (lf 62128917192783) (lf 3260675) (lf 1532077)) (node (lf 3691421747) (lf 8523620447) (lf 92369446043676) (lf 3691421747)))) (node (node (node (lf 2483101701) (lf 9002839869819446395028) (lf 6510313552) (lf 1867876)) (node (lf 1946329093) (lf 69823350956091) (lf 69826572574823) (lf 1946329093)) (node (lf 125906229436549) (lf 15637995657) (lf 8523800631) (lf 125906229436549)) (node (lf 7449485359) (lf 14698602707) (lf 3326245) (lf 7449485359))) (node (node (lf 4764917767) (lf 855785096552530070) (lf 59380406698052) (lf 4764917767)) (node (lf 5838659591) (lf 140200686117047) (lf 140203773452463) (lf 5838659591)) (node (lf 100616656707719) (lf 7315529805) (lf 8188166236) (lf 100616656707719)) (node (lf 35737416622121) (lf 15101272279) (lf 3277119) (lf 35737416622121))) (node (node (lf 11342520455) (lf 12819341499) (lf 531485236082032678) (lf 11342520455)) (node (lf 8117288054694580748428) (lf 106115557105825) (lf 8892402629997261095088) (lf 8117288054694580748428)) (node (lf 26391030824968) (lf 7449747535) (lf 141304358904033) (lf 26391030824968)) (node (lf 132504104607919) (lf 12839366271999406604316) (lf 3309933) (lf 132504104607919))) (node (node (lf 7674638256168252850312) (lf 4362575901) (lf 16175145129) (lf 7674638256168252850312)) (node (lf 55528357437477) (lf 56630687948871) (lf 2007251) (lf 55528357437477)) (node (lf 3288703013) (lf 12396716465226540220432) (lf 3350935) (lf 3288703013)) (node (lf 3691405331) (lf 8523604055) (lf 139648446742556) (lf 3691405331)))) (node (node (node (lf 4630814725) (lf 34638307680279) (lf 141302345441441) (lf 123159664394326)) (node (lf 99516339626131) (lf 4362592303) (lf 69826572574767) (lf 99516339626131)) (node (lf 1368103) (lf 1044953874094915720) (lf 2056315) (lf 1368103)) (node (lf 4228243471) (lf 1761367) (lf 3162411) (lf 4228243471))) (node (node (lf 13355786375) (lf 106115288719541) (lf 9003074085041039229124) (lf 13355786375)) (node (lf 47832446984199) (lf 1581121) (lf 1144045712428351662) (lf 47832446984199)) (node (lf 127005875298439) (lf 14027432133) (lf 2089087) (lf 127005875298439)) (node (lf 35737416605737) (lf 8255168603) (lf 3342661) (lf 35737416605737))) (node (node (lf 11342585993) (lf 12550824091) (lf 1044962122311188646) (lf 11342585993)) (node (lf 51678791516174) (lf 9445602264933595545776) (lf 1007735) (lf 51678791516174)) (node (lf 8560118005452542083208) (lf 7449862223) (lf 141304291786976) (lf 8560118005452542083208)) (node (lf 132504104607917) (lf 1826911) (lf 3342703) (lf 132504104607917))) (node (node (lf 1812111379) (lf 95507501207548606221221916) (lf 7584194637) (lf 1812111379)) (node (lf 55528894341157) (lf 14430101703) (lf 2056371) (lf 55528894341157)) (node (lf 7315234853) (lf 123709085573265) (lf 3162383) (lf 7315234853)) (node (lf 12282388627) (lf 123710025162959) (lf 139649252048936) (lf 12282388627))))) (node (node (node (node (lf 141838207991812) (lf 29140413874196) (lf 1008928926708973774) (lf 125356540198966)) (node (lf 10403111059) (lf 106115557138589) (lf 13429734148748914294828) (lf 10403111059)) (node (lf 99517413531813) (lf 127008023109831) (lf 16443539636) (lf 99517413531813)) (node (lf 15906218149) (lf 132505178579089) (lf 3227925) (lf 15906218149))) (node (node (lf 11074117765) (lf 531454995955236886) (lf 9445746397715736690848) (lf 131956428636256)) (node (lf 188435) (lf 4228309039) (lf 13503584176538181550126) (lf 188435)) (node (lf 56628540203047) (lf 1695949) (lf 8523833403) (lf 56628540203047)) (node (lf 16040468655) (lf 531476438915268630) (lf 3178801) (lf 16040468655))) (node (node (lf 1122313) (lf 101717040857256) (lf 9003074085041038983332) (lf 1122313)) (node (lf 180244) (lf 4362584112) (lf 62129789829168) (lf 180244)) (node (lf 26940786663461) (lf 15906611405) (lf 572022031244836926) (lf 26940786663461)) (node (lf 62125695639569) (lf 1810525) (lf 3244363) (lf 62125695639569))) (node (node (lf 5301739535) (lf 4362575931) (lf 128108608659625) (lf 5301739535)) (node (lf 123705863938193) (lf 178125984538628) (lf 1007667) (lf 123705863938193)) (node (lf 483375) (lf 16040714383) (lf 3195139) (lf 483375)) (node (lf 132504104607889) (lf 6510338135) (lf 117657408552976) (lf 132504104607889)))) (node (node (node (lf 9798992004) (lf 6936804533563976614036) (lf 53332622934096) (lf 139650862661696)) (node (lf 1220629) (lf 1564735) (lf 131957301805228) (lf 1220629)) (node (lf 125905424130181) (lf 14564253893) (lf 974903) (lf 125905424130181)) (node (lf 3288719399) (lf 132506252353681) (lf 3178789) (lf 3288719399))) (node (node (lf 4764803079) (lf 105015777091735) (lf 15504023779) (lf 139653412798566)) (node (lf 450583) (lf 106115691405495) (lf 140203907735759) (lf 450583)) (node (lf 10847144912193109417990) (lf 1679437) (lf 139654822838458) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 972895731106496662) (lf 3178813) (lf 16040583343))) (node (node (lf 2751537157) (lf 4094124059) (lf 531485236082262086) (lf 2751537157)) (node (lf 10404369013426366930962) (lf 106115691389089) (lf 132507192107217) (lf 10404369013426366930962)) (node (lf 26391030841380) (lf 1695823) (lf 1153061709118423230) (lf 26391030841380)) (node (lf 106114751783081) (lf 53332555702301) (lf 3178845) (lf 106114751783081))) (node (node (lf 360297316978098184) (lf 4362575925) (lf 16175145189) (lf 360297316978098184)) (node (lf 123156108116112) (lf 125907840311429) (lf 549504032302579762) (lf 123156108116112)) (node (lf 1532079) (lf 53331750412305) (lf 3285391) (lf 1532079)) (node (lf 3959857203) (lf 6376087639) (lf 1277980) (lf 3959857203)))) (node (node (node (lf 1409392645) (lf 9002857884217955877012) (lf 123710025212121) (lf 1884262)) (node (lf 3557007381) (lf 35738356211759) (lf 62129856897103) (lf 3557007381)) (node (lf 810742502202318980) (lf 1044953874766020804) (lf 7986798679) (lf 810742502202318980)) (node (lf 4228243495) (lf 14430134419) (lf 3211559) (lf 4228243495))) (node (node (lf 4765048839) (lf 828762948696850582) (lf 59380406698020) (lf 4765048839)) (node (lf 5838921751) (lf 140200686117039) (lf 1144046262788341966) (lf 5838921751)) (node (lf 127005875314855) (lf 6241755205) (lf 8188166204) (lf 127005875314855)) (node (lf 26941189333009) (lf 6376104027) (lf 3350935) (lf 26941189333009))) (node (node (lf 92918464454789) (lf 12685107379) (lf 131407143297191) (lf 92918464454789)) (node (lf 8117414157133615890572) (lf 106115288670369) (lf 9445818464107209818288) (lf 8117414157133615890572)) (node (lf 6789194545579406164104) (lf 5436465167) (lf 141304358904001) (lf 6789194545579406164104)) (node (lf 106114751766697) (lf 123709890977949) (lf 3162479) (lf 106114751766697))) (node (node (lf 7674638256168252833928) (lf 4094074925) (lf 1080992019110461608) (lf 7674638256168252833928)) (node (lf 29139809902597) (lf 56630687883271) (lf 2007219) (lf 29139809902597)) (node (lf 4094042157) (lf 15101206735) (lf 3178761) (lf 4094042157)) (node (lf 12282405043) (lf 8523604047) (lf 1376296) (lf 12282405043)))) (node (node (node (lf 9463472261) (lf 34638307581975) (lf 9445746397716005191888) (lf 125358687682646)) (node (lf 99516339626117) (lf 69823350956079) (lf 69826438291535) (lf 99516339626117)) (node (lf 30239724216359) (lf 1044953874766020744) (lf 1040507) (lf 30239724216359)) (node (lf 7449600047) (lf 531476438915366982) (lf 3195179) (lf 7449600047))) (node (node (lf 10134610055) (lf 101717107974313) (lf 9003074085041039229092) (lf 10134610055)) (node (lf 118209782145171) (lf 35738356260913) (lf 1974385) (lf 118209782145171)) (node (lf 819750800968704134) (lf 15906513101) (lf 572024230805094494) (lf 819750800968704134)) (node (lf 62125695672361) (lf 4501428942933745877018) (lf 3227975) (lf 62125695672361))) (node (node (lf 9887797121271134789636) (lf 16845856923) (lf 1071984270166769830) (lf 9887797121271134789636)) (node (lf 51681207468054) (lf 9445602264933595545760) (lf 974931) (lf 51681207468054)) (node (lf 8560118009301034123400) (lf 14027448519) (lf 141304291786944) (lf 8560118009301034123400)) (node (lf 132503030833297) (lf 53332690034775) (lf 3252619) (lf 132503030833297))) (node (node (lf 3422724115) (lf 106115557187765) (lf 7584194605) (lf 3422724115)) (node (lf 55528894275589) (lf 15503843527) (lf 1859763) (lf 55528894275589)) (node (lf 7315365933) (lf 15101206733) (lf 3244303) (lf 7315365933)) (node (lf 1482805) (lf 140202833862871) (lf 1474612) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 32988905898004) (lf 1144036915530088654) (lf 1572928)) (node (lf 14161207443) (lf 106115557073053) (lf 132507057823949) (lf 14161207443)) (node (lf 95119098552453) (lf 127008023044231) (lf 1040503) (lf 95119098552453)) (node (lf 15906349229) (lf 16175079633) (lf 3277077) (lf 15906349229))) (node (node (lf 11074183301) (lf 531458844581478422) (lf 9445746396616225063072) (lf 139653010145376)) (node (lf 3691175955) (lf 8523341879) (lf 140203907735783) (lf 3691175955)) (node (lf 56628540137479) (lf 1794253) (lf 17114816731) (lf 56628540137479)) (node (lf 12819226791) (lf 122609976533143) (lf 3211569) (lf 12819226791))) (node (node (lf 1140924423) (lf 105565532897448) (lf 1892455) (lf 1140924423)) (node (lf 1476558856) (lf 4362567728) (lf 62129789599792) (lf 1476558856)) (node (lf 22542605918217) (lf 14832738445) (lf 140204578824383) (lf 22542605918217)) (node (lf 62126769446929) (lf 6510321755) (lf 3293515) (lf 62126769446929))) (node (node (lf 9961593105863934074886) (lf 4094124085) (lf 16175145191) (lf 9961593105863934074886)) (node (lf 123708011454621) (lf 15369609413) (lf 811091) (lf 123708011454621)) (node (lf 163831125229612) (lf 8781650092566125265038) (lf 3227907) (lf 163831125229612)) (node (lf 8855234388183685070992) (lf 69825498701903) (lf 126453501706256) (lf 8855234388183685070992)))) (node (node (node (lf 1089541) (lf 9002857885867424759972) (lf 6510329948) (lf 1753174)) (node (lf 1946329107) (lf 35738356244535) (lf 130307430383788) (lf 1946329107)) (node (lf 99517413499013) (lf 15637995717) (lf 8523800679) (lf 99517413499013)) (node (lf 4228259887) (lf 6107619411) (lf 3227941) (lf 4228259887))) (node (node (lf 1543626759) (lf 101717107859607) (lf 15436906723) (lf 139654083887216)) (node (lf 712727) (lf 140200686117051) (lf 140203907735727) (lf 712727)) (node (lf 100617059377319) (lf 5436448837) (lf 8255283261) (lf 100617059377319)) (node (lf 16040452239) (lf 999917878962077846) (lf 3326269) (lf 16040452239))) (node (node (lf 2751602697) (lf 8254890043) (lf 531485236082262054) (lf 2751602697)) (node (lf 1286173) (lf 106115691323553) (lf 9445818464107210014928) (lf 1286173)) (node (lf 22542538801160) (lf 5436465223) (lf 1153061708313116862) (lf 22542538801160)) (node (lf 132503030849705) (lf 6510321693) (lf 3318163) (lf 132503030849705))) (node (node (lf 7674638247921714299016) (lf 35738221912093) (lf 132506789388457) (lf 7674638247921714299016)) (node (lf 1351717) (lf 125358017388676) (lf 2056437) (lf 1351717)) (node (lf 12483674284) (lf 62128917192781) (lf 3293443) (lf 12483674284)) (node (lf 3557187603) (lf 8523604059) (lf 125354795368476) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 9002857885867424645268) (lf 123710025212065) (lf 1966192)) (node (lf 3556941829) (lf 4362592311) (lf 62129856897071) (lf 3556941829)) (node (lf 1026919682631073957) (lf 972891882010476680) (lf 7986798647) (lf 1026919682631073957)) (node (lf 3154436111) (lf 14698569875) (lf 3227943) (lf 3154436111))) (node (node (lf 10134560903) (lf 855785096552431766) (lf 55531914428452) (lf 10134560903)) (node (lf 47832446984211) (lf 140200551866551) (lf 1080995317645164718) (lf 47832446984211)) (node (lf 100617059360903) (lf 7315497029) (lf 8188035132) (lf 100617059360903)) (node (lf 62125695688745) (lf 6241869907) (lf 3178821) (lf 62125695688745))) (node (node (lf 9731907717) (lf 16845873339) (lf 1071984270166999238) (lf 9731907717)) (node (lf 6375858199) (lf 141300197695649) (lf 9445818464106941382832) (lf 6375858199)) (node (lf 8560118009301034123428) (lf 6375989319) (lf 141304358772929) (lf 8560118009301034123428)) (node (lf 132503030833321) (lf 123709890863261) (lf 3211631) (lf 132503030833321))) (node (node (lf 1204243) (lf 4094074909) (lf 1941613) (lf 1204243)) (node (lf 55528894308389) (lf 1468220762757849094) (lf 2056419) (lf 55528894308389)) (node (lf 7315267629) (lf 16174948559) (lf 3227913) (lf 7315267629)) (node (lf 12148170899) (lf 123710025195735) (lf 117659019165736) (lf 12148170899)))) (node (node (node (lf 10000343173) (lf 279253416822489110) (lf 8302034753247350751392) (lf 126458199326806)) (node (lf 98966516703378) (lf 8523358271) (lf 69826438291503) (lf 98966516703378)) (node (lf 30239321546759) (lf 1044953874766004360) (lf 1007707) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 423386199232135190) (lf 3244331) (lf 4058562945784431820814))) (node (node (lf 11208417415) (lf 106115288719529) (lf 8707908163813707907236) (lf 11208417415)) (node (lf 118209782145159) (lf 35738289143856) (lf 62129856946225) (lf 118209782145159)) (node (lf 1035923583082487942) (lf 14832738501) (lf 572024230805094462) (lf 1035923583082487942)) (node (lf 62126769446957) (lf 16846135515) (lf 3342663) (lf 62126769446957))) (node (node (lf 86321394720901) (lf 9224227824150620029082) (lf 1071983720075411622) (lf 86321394720901)) (node (lf 51681207468046) (lf 9445602264933595480224) (lf 974899) (lf 51681207468046)) (node (lf 8560118009301034107016) (lf 14966989007) (lf 141303352131776) (lf 8560118009301034107016)) (node (lf 106114751733905) (lf 69825498701915) (lf 3187075) (lf 106114751733905))) (node (node (lf 5570207763) (lf 106115557187741) (lf 7315693645) (lf 5570207763)) (node (lf 10773132750418941878276) (lf 15503909063) (lf 1728691) (lf 10773132750418941878276)) (node (lf 12685025453) (lf 16174948557) (lf 3260687) (lf 12685025453)) (node (lf 33538661720085) (lf 140202833862863) (lf 1490998) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x85a318c2970581 0xa24106c20d09ea 0x8ca087c09d021e 0x424106421783ea) (w 0x14742a044f5813a 0x18d628982a70c67 0xabe15782b502dd 0xe7e1d284dd073d)) (q (w 0x100c1d443a587ca 0x1144274822489bb 0x18e61f586348c6f 0x111231dc3cb081d) (w 0x31221fc43f09e2 0x13e42a44445816a 0x18fe27282228c7b 0x190626f84eb0741))) (q (q (w 0x2e4321c1eb0445 0x191e28e85368c8b 0x192628c80b90745 0x192e1fd82fb075d) (w 0xe92326c0950405 0x10ac22643a5815e 0x19462f085c28c9f 0x116a329c13508b5)) (q (w 0xbfc1d6465585fe 0x196628e853c8caf 0x14f232dc1eb0409 0xc041d7465d89c6) (w 0x15b62b6857e8cbf 0x14fa2bfc3fd0cbd 0x7540b7465f8a0e 0x4c008865a8cc3)))) (q (q (q (w 0x66c0cb82208cc7 0x66e14682c4832f 0xc8c2d085cf0b8d 0x4cc11a466582ce) (w 0x19a6180800c8ccf 0x168e0b385730b45 0x1042335c4e9086d 0x7ec006466d87b6)) (q (w 0x19c609782368cdf 0x10da339c2b702dd 0x148c2a046758856 0x19e627f82348cef) (w 0x15122d0c5a102cd 0x156426b467b8926 0xc0c33782348cfb 0x784170467f826a))) (q (q (w 0x11cc0f0815c8d03 0x1a1607b82068d07 0x1a1e1e784790a71 0xb1a344c3c50a6d) (w 0x19442eb468b838e 0x1a3625086518646 0x159a347c29f0589 0x142cf86918bba)) (q (w 0x11040c2848c8d27 0x1a442e246958876 0x1712348c323000a 0x138421a46978bba) (w 0x1a6e0f582208d33 0x104234ec0f7086d 0x15cc2b8469f87d6 0x22e0fb808a8ae3))))) (q (q (q (q (w 0x5322b9c1f90a01 0x7e40b746a181ee 0x1a9628e85328d47 0xcaa353c2ad05b9) (w 0x135c268835d0916 0x135c0c084ce86bb 0x191628c86448d53 0x1aae26786a9091d)) (q (w 0xb1a356c52902dd 0x2bc06446af84da 0x1ace05180c88d63 0x1235ac4770a65) (w 0xb6a2b3c5690ace 0x123a2b4c1a70342 0x1ade26884d7067a 0x14ca35cc04f0191))) (q (q (w 0x7d410746bb866e 0x1a4e34981668d7b 0x8822cfc59f02cd 0x138421946bf89d2) (w 0x17162e283228d83 0x5ba361c27d02dd 0x89a140c2890502 0x12362c513015a)) (q (w 0x1b122b0c5630ac2 0x2c40644563854e 0x1b1e04680c48d8b 0x87e11384df043d) (w 0x892113c0450191 0x14ca26fc3a309d6 0x25c06546c988f2 0x1b3627285368d97)))) (q (q (q (w 0x96c28046cf8406 0x9d429a425b84ba 0x704163425d88fa 0xe76271839c8da3) (w 0xb1a361c2830d85 0xa7c2a046d384e6 0x13a421a46d587e6 0xcf426846d7840a)) (q (w 0x139c226433d89ae 0x74436144d18746 0xaba36cc2e105ba 0x1b6e16e82e303b2) (w 0x11d236ec4930a79 0xecc18b831b070e 0x6940bf81e688eb 0xea236fc2e105ba))) (q (q (w 0xeb2370c39307ee 0x1b9605e86e3872a 0x1b9e15983fd0a99 0x1ba613f828702dd) (w 0x832375c42b089d 0xf6420e46ed81de 0x1bc61b184b88ddf 0x127e24e849f0cc9)) (q (w 0x1162379c4e708a1 0xfcc31a46f5885a 0x1be60e982e08def 0xb8417182b10dd1) (w 0x5bc37486a68df7 0x1a9e37d81db03a6 0x1bf61bc83fb0849 0x10861fb83d50841)))))) (q (q (q (q (q (w 0x10e237fc4790a69 0x684170470188f2 0xac40ed816e8e07 0x1c1616e82e3055a) (w 0x1132383c1390461 0x1bcc1d147098922 0x1c2e156816e8de7 0xfcc386c5070c65)) (q (w 0x1c4615982308e1f 0x8600f80210419 0x19ea373c5570dcd 0x234106467b8a0e) (w 0x1c5601d845a8e27 0x152a38bc4930cb1 0x135a38cc45f09ee 0x1238dc46d070e))) (q (q (w 0xff41d745718ae2 0x1c7e0e986c28e3b 0x1c0e15887030461 0xb8c17082b10d85) (w 0xae615c86728e43 0x19ce28181130425 0xc72391c1ab0461 0xff41d547258606)) (q (w 0x46c14682368e4f 0x1cae24984c48e53 0x1b52376c2610dd9 0x85a36ac5110a3a) (w 0x1ab42a5472d8566 0x178c0e286168e5f 0x121c173843a838b 0x5a40b6828a8e63)))) (q (q (q (w 0x1cd627d854a8e67 0x1ab239bc42d08ad 0x1ce62a7854d095e 0x16e619186970b71) (w 0x1a5e390871f0e09 0x1c7e14181db05c5 0x1cb2325c3b30c95 0xecc2bf47218476)) (q (w 0x15be2b780048aff 0x122b2c5650009 0x166c0b340058ad6 0x59e2ce81668ad7) (w 0xc8a2cdc5c10645 0x171c191459d8b86 0xc8e2e483228b83 0x17522bdc5df0af5))) (q (q (w 0x177c2b545c38bbe 0x166e2ef859a8ad7 0x59a2b2c5e10ac9 0x17842ce41678bc2) (w 0x15de2ee85768b3b 0x163a2c2c5dd0b09 0x17742cb458f8bba 0x16f62ee85bc8b2f)) (q (w 0x16aa2bcc5d90af1 0x176400245ab8bb2 0x16062e78580800b 0x15ba2c4c5cf0b11) (w 0x173c2e0456f8b9e 0x164e2da85928b83 0x1b5a2d7c5b50b5d 0xa5c32245b581ee))))) (q (q (q (q (w 0x3dc33582008b8f 0x7bc0f686928b93 0xe1c175831e8b9f 0x2e411145d588da) (w 0xe0426745d9852e 0x7ac10145dd890e 0x178615c82328bbf 0x1992335c29f0581)) (q (w 0x10d421b8177066e 0xfc41f685c08daf 0x1cee07b82008e5b 0xb740e881d90e15) (w 0x9c107470b85c6 0x1cf62db82e4804f 0x1cfe21a84e10a65 0x19923a0c36f0825))) (q (q (w 0x7440b747438496 0x29c2b3474583b2 0x1d261f5840e8e8f 0x3123a5c0ad0445) (w 0xbfc22f474d815a 0x19de1ef86768e9f 0x1d461b5836f0645 0x1d441ef85230a79)) (q (w 0x14942d145238982 0x19dc26087510a7e 0x1d5604980ca8ea7 0x1d3a3abc3e1081d) (w 0x46c0a284350852 0x3e40f886928e9f 0x1d3a3acc14f0442 0x48430a8491097e)))) (q (q (q (w 0x52c21a474f8c26 0x2c405384e90eb2 0x12fc3a7821f0442 0x6f40db850d0c26) (w 0x1d3e0e1868e897f 0x88a3acc1c3058d 0x1af23adc0a703e6 0x13ac111475d8476)) (q (w 0x1d8600285868ebf 0x10cc21a80f905c9 0x1d9614b82c48ec7 0x15ba3b3c12108a1) (w 0x47c1124769811e 0x17c02b80748ed7 0x1dbe11d82328edb 0xfac2a0c2a30a81))) (q (q (w 0x2ac06447718a4a 0x2c43a347738092 0x31a3bac2250e8f 0x1dd410d81f30132) (w 0x86e2c2814f01f2 0x1d4c29e82510b45 0xfac20884c10a46 0xbfc2f844c18a0e)) (q (w 0x161623c84328a47 0x13060de81b70981 0x9ea3a9c51d0dfd 0x168c3a845ad8b5a) (w 0x14cc209851f049e 0xacc2ad47758a72 0x1cfa2adc2e305b2 0x3242f6814b079e))))))) (q (q (q (q (q (q (w 0x1c842ad80a301c6 0x17fc30c84790476 0x12f42048613038a 0x17b2260c4c10362) (w 0x98414286130d0e 0xfa420844c18982 0x167c10d82208ab7 0x148421a814b028a)) (q (w 0x1d0a10dc4e509c2 0x104426184bf06b6 0x159a25fc1bd036e 0x47c21c80cb0032) (w 0x1d6c11081450292 0x17142d181f10496 0x1bfc25f836b0ea2 0xf2c1e383cf0436))) (q (q (w 0x143430984790eea 0x6f40db81fd0982 0x104210dc1c30c0e 0x1d4419184c706b6) (w 0x147c2dc8762897f 0x1c3425244c189c2 0x3cc13d81650496 0xbfc22f811b029a)) (q (w 0x1d8c214842b0c2a 0x16742d785b70bae 0xf3c20587510b36 0x130437f8533078e) (w 0x13141b5836f0922 0xaec30984790992 0x4b2079c21b03fa 0xf1c25f427b8856)))) (q (q (q (w 0xdbc0ce85a30eea 0x1324262826504e2 0x181c23c82c7058a 0x3ce10d80f30c26) (w 0x54c21c804d05c9 0x117e29085368437 0x3cc30744bf84d2 0x63c0c9853e81e7)) (q (w 0x63c0c985448983 0x16be0558690898f 0x53a2dcc59d0b95 0x172e02480c90062) (w 0x14f21b9c5b906e5 0x6421c45b98942 0x1d0e17f83a88d0f 0x16ea3b1c3e106e5))) (q (q (w 0x642ddc2e50ae2 0x7d411d82108eeb 0x3240a482248eef 0x1dee00c80ca8ef3) (w 0x1ce23bec4a10a7d 0x8ec15982db0506 0x13a4228477f8aaa 0x1e0e1f085ae8f03)) (q (w 0x1e160c7818d043d 0x117a3c3c1750a71 0xd443b1478984ca 0x1b04299478b8826) (w 0x1e2c197c47f065e 0x1d8404c478b8826 0x53c13d84368ec3 0x17042d7859901f2))))) (q (q (q (q (w 0xf8405680ab0eea 0x6d406580c900f2 0xd44197878b009e 0x9ee20780f30826) (w 0x1baa019c03308a1 0x10d21f0c193031a 0xd6c22645af8856 0x1343bd478b86ae)) (q (w 0xce01880328ef7 0x10ca3c6c4a709ad 0x33406f44338856 0x1a1e07c8686819b) (w 0xaac070835500cd 0x15f42d481cb02c6 0x58c15540e18b62 0x15b42d285b30396))) (q (q (w 0x36c1aa80670af6 0x3842b3807b01ba 0x1dcc06480c5009a 0xcd419c843881c3) (w 0xa4c2eb877c82c7 0x16bc27086650b3a 0xaae2838163086a 0x10da2b6c0ab0ec1)) (q (w 0x31427481f30eea 0x15ee0b185cb0ef2 0xbfc22b457d815a 0x16ce25384670b63) (w 0x1de6284842b0065 0xa44160824d01bd 0x37e3b985670b3e 0xdb42dc424d814a)))) (q (q (q (w 0x1740e5806d0816 0x161c2e185790b56 0x26401787790b06 0x32406580790ec2) (w 0xf2c0b9814b01f2 0x141c28e84c1079e 0xf9c151870c805f 0x4b42ca859d02ce)) (q (w 0x1a1c21b81770856 0x32c03c87610ef6 0x1474260814f0192 0x10e202ec5cb0a0e) (w 0x16dc0e582e50902 0xd4c29e440b8b4a 0x14d22bcc3e70822 0x1df22c3c48102ea))) (q (q (w 0x32402e8121043a 0x175c0e5804f029e 0x15e42cd859d0b4a 0xf1c1e581fd005e) (w 0x161c28384c1079e 0x166c2c1402f8a3a 0x32406580790132 0xb0202ec14b01f2)) (q (w 0x199429882938526 0xbc2bc805d0556 0xf3c1e383cb03fa 0x14742c385070982) (w 0x1760fa876e805f 0x32406580790ad9 0x3e40a583cf03fa 0x15b603c87608557)))))) (q (q (q (q (q (w 0xfa406f83550821 0xf2c05285710646 0x59a06fc5cb078e 0x4b416085950522) (w 0x10dc21c842b0a62 0x37c026877b029e 0xa4416040df8b96 0xd5406d458784ca)) (q (w 0x161c33283e90822 0x1343b0807b01b7 0x7f406f80c9018a 0x172c1e783c70796) (w 0x13a4147822081bf 0x32c21b85a10292 0x6cc2b685bb0ade 0xb020a4c0a70376))) (q (q (w 0x53c21c821d0a62 0x15ec0a4804d0ef6 0x6ec2e580df0a1a 0xf3c1e581fd0366) (w 0x33206fc27b0556 0xfa40b2818f0322 0x15842c583230816 0x1605280050ae2)) (q (w 0x4b40e585970b51 0x10e40c6842b02ee 0x1343bd814f086e 0x1940364005800a) (w 0x4b42ca859d06da 0x543bd84370856 0x53c06580790ec2 0x7f4002804f036a)))) (q (q (q (w 0xfa40708410800b 0x13c026840b0b36 0x64406c40158192 0x1d8403d8015031e) (w 0x1406480c5009a 0x15f2002c1fd0b96 0xaac06f80050a1a 0xf2c1e383cf005e)) (q (w 0x1630980f304f6 0x53a00ac0490d89 0x5dc3c3402f802e 0x86c07c824c80cb) (w 0x16dc06b841106aa 0xb1412586650ad6 0x129c2af406d858e 0x1b2066c54d0aa2))) (q (q (w 0x36a036c2c50536 0x1243b0807b0536 0x1b406480c5009a 0xb1c13882c503fa) (w 0xf2c1e383cf0a62 0x1340a9406d858e 0x142437540d781f2 0x1b6002806c81b7)) (q (w 0x32406580310ad9 0xa142f6403182a2 0x53404680ef041a 0x8c4051811b018a) (w 0x37e11d81f500ba 0xacc30c83eb0e19 0x181c2ff80df051a 0x37e0368005079e))))) (q (q (q (q (w 0xbba070c4a708b9 0x3543b683190686 0xe2c0f2846705fe 0x185c2f1861501c6) (w 0x1d840f982250242 0x540fe80c5011a 0x1142f680ad050a 0x35c0188607009e)) (q (w 0xf3c1e281fd0a1a 0x1b400280f301be 0x17a40f2862e8063 0x3cc027876280db) (w 0x104c197840f06a2 0x1e43c140df8062 0xd4406b80c90196 0x37c209832f081e))) (q (q (w 0x892002c031000a 0x143094031815a 0x17042e98484800b 0x176c25040d78666) (w 0x3ce132829281bf 0x3e60d981bb0b41 0x11620a4c29d0589 0x183a0b2c4ab0272)) (q (w 0x76c39c4005800a 0x6362aa82b30efe 0xeb20c8c4f70aa1 0x150a0dac301017e) (w 0x1ce20e5c54509b6 0x1cba10dc555055e 0x15540ed81d3055e 0x119c253833c843b)))) (q (q (q (w 0x9362aa84a7043a 0xc7213dc5bf05ed 0xa76233829385fe 0x1312155c5170ecd) (w 0x74c0b74343894a 0x13ec109435583b6 0x10de17d832a8817 0x14ca18fc2e9063d)) (q (w 0x9c416345438a3e 0xc7401183148a8b 0x157e17783148047 0x12da013c0270421) (w 0x28c10f456d835a 0xefc296457b875e 0xc0405f83ae877f 0x15f61ca800c8603))) (q (q (w 0xb122c5c4ad0d55 0x16a614b85a58f0a 0x88a2d5c3e10589 0x10422dcc0ad052e) (w 0x49c11245bb8f16 0x167c2b787470b83 0xd3c22645c38b42 0x16aa226c5bb06a6)) (q (w 0x7403845ab8536 0xa5c10f407180e6 0x145c2e145bb815a 0x172e13685348b87) (w 0xb022e9c3e5081d 0x143c38b45e98532 0x1a1e23c84c48c5f 0x1c5210ec4a70439)))))))) (q (q (q (q (q (q (q (w 0x121c26c46ab8072 0x1c561b884128d8b 0x1c7c38bc2af05b9 0x1d8e28583a08e5f) (w 0x1c8a3b3c42d0879 0xfc09f4723835a 0x1b7628786dc8edb 0x153c2a687230d59)) (q (w 0x68409f476f8572 0x1dee1c384d88ee7 0x1df61e383dd081d 0x1961388065058d) (w 0x107a32fc51d0cbd 0xfec1ba841d05ae 0xecc1c3842485af 0x7ac28682228eff))) (q (q (w 0x1e1604a80c48f07 0x1e1e1c383b30839 0x115a3c5c38d0845 0x129c2a442fd85fa) (w 0x1e461ff854e8f1f 0x8c2af4793895a 0x25413b82028abf 0x1e5e0f5874a8f2b)) (q (w 0xb823ccc1c10589 0xa9c3cb479b851a 0x1041d5479d8a26 0x15b42a6479f8752) (w 0x143431f456d8a92 0x1e8627c879e8c7f 0xb020e3c1c70ec9 0xdf420f47a384e6)))) (q (q (q (w 0x1e9e249865e8f4b 0x14342ec47a9854e 0x1eae02780ca8bb3 0x153a3d6c3fd0839) (w 0x11721afc35f06c2 0x9b410047af85fe 0x1ece03080748f63 0x19321bbc37709ad)) (q (w 0xe4c1d5464d83d6 0x1ede09a82348f6b 0x84e0fa85030425 0xb020c1c1830229) (w 0xd0417747b984da 0x162a3ddc3150046 0x162e2a9832506f2 0x15f23dec6410449))) (q (q (w 0x15f61d783ab060e 0x34e1eb806101a5 0xc8a330c1cd0cc1 0x88a3dfc339076a) (w 0x1f0605a85190c82 0xe822e7c5cf0405 0x1dac08047c3815e 0x167c2b7858f0176)) (q (w 0x5ec29c47c58b42 0x1c0a3e3c2750402 0x2fc333470389f6 0x1f26027814e8ccf) (w 0x1dda37ac1390de9 0x19741d047778d8e 0x1f2e21685b28cbb 0x153a2d8c42d0b61))))) (q (q (q (q (w 0x1be23e6c49107b6 0x1cbc38f86c3055e 0x1a0615986808df3 0x57a1bbc4ad06ed) (w 0x7e4118471f820e 0x1f3e28682248e5f 0x34a3e8c51b0a99 0xecc16b40d381ca)) (q (w 0x1a5e11d869685af 0x134237cc5550df1 0x14643de44d18a2a 0x1976288865c8f7b) (w 0x2604f80090141 0x1b8a04fc331065d 0x10ac34e40a18102 0x1a760498768865f))) (q (q (w 0x48e0918049029d 0x892371c5530f15 0x2a41d147698242 0x1afc227478b8722) (w 0x1f4e05a80c68d7f 0x1dd2094c02b0251 0x1f5606580c900f2 0xec23ebc0a90741)) (q (w 0x7cc11247d98726 0x2d43de47db816e 0xfac1f286208f7b 0x1f7e23c85ae8fbb) (w 0x1f8623c86990dfd 0x108a3f1c3fd0761 0xeba3f2c38107ae 0x1b8201dc0370076)))) (q (q (q (w 0xfcc32e47e785fe 0xfb41d0465d815e 0x16fc17c43ed815e 0xe0c1bd832a85f3) (w 0x15bc2cc812a86f7 0x16c623185b08b7f 0x1e603c807b01b9 0x37602885610ae9)) (q (w 0x1586080856f0b21 0x113a2bac0e305bd 0xeaa2c8c22509d2 0x18b21d5c395017a) (w 0x17b23f4c5070a12 0x17341e947eb812a 0x5c2b047ed8b36 0xb7a2b0c2010406))) (q (q (w 0x130a3f7c1870302 0x126624c853d06a2 0x159a3f8c0af0189 0x8f435e47f38156) (w 0xf8c1ee85c48feb 0x64e0c984a08fef 0x8dc2f0812f0d45 0x1fe615c85508943)) (q (w 0x1f0e28883f30f85 0x87a3fdc46108b1 0x19923fec121015a 0x4843de47ff88fa) (w 0x200e04887749003 0x1db6118876d0465 0x1912402c04f02a1 0x15c417c48078542)))))) (q (q (q (q (q (w 0x20261ed863485f3 0x192205bc0b70741 0x10d23afc0b50ebe 0x66a405c17902fa) (w 0x2ec379419b8362 0x163c2cf46f385ea 0x18ca407c0ff101b 0x176a408c3db053e)) (q (w 0x205625188138b46 0x19921d7c6b3075d 0x147429a46b3892e 0x1ff614687fc902f) (w 0x80240cc0910b85 0x127429e481b83da 0x25c17243e787ce 0x127602686ca85cb))) (q (q (w 0x15ba29ec3c7081d 0x9b4335481d8ef2 0x20862b585d0903f 0x1f563bc87d5065d) (w 0x208e06d81450b5d 0x159a412c389083d 0x14ca08fc59f023e 0x1d42413c51f076a)) (q (w 0x20a62078411078e 0x2a605480b30ae1 0x20ae29082670a69 0x5d4332482d8cca) (w 0xcc419c84c2905f 0xb401584de9063 0xe242114833816a 0x16560b38594906b)))) (q (q (q (w 0x11ec29983310985 0x16562ca812a8663 0x113a41bc38d09a9 0x20e624986dd09c2) (w 0x176241dc3530cc9 0x17661f280b90c82 0x51615f81450d35 0x113a379c1270de5)) (q (w 0xe8a41ec195033a 0x2a6054857105ea 0x1ac21dcc3b909d9 0x21062b3883f8092) (w 0x53a421c4810a69 0x2cc02483a3006a 0x14862908534829f 0x211613580fb040d))) (q (q (w 0xc52421c2711085 0x1482423c467070e 0x10b422d452184ca 0x20e4394867a9093) (w 0x1ca609d845a8cf7 0x20e615682b102dd 0x44017484b8466 0x4400b8152805f)) (q (w 0xd3c1ac84c2909b 0x14962928540909f 0x150623084a70e6d 0x21460de81b70b3d) (w 0x167a40dc2671035 0x67a429c2910536 0x940c14197832e 0x10b425387fa804b))))) (q (q (q (q (w 0x67e159854c8307 0x10ea229c12108a5 0x70c264443b88c2 0x10ee216843a8993) (w 0x16823fdc5590d2d 0x1bb429c4855852a 0x16b2376c4790e7e 0x155431245ad8ad6)) (q (w 0xa0c15746258aae 0xb8c0ea82ae90af 0xae439c485985ba 0xabc33082e090b7) (w 0xb74156866090bb 0x17c014485f85c6 0x2186272820080bf 0x12442a748638a6e))) (q (q (w 0x219e239877a90cb 0x2172434c2650581 0x155c42c827f050e 0x216602380c884ff) (w 0x40242ec0af0f09 0x42c3fa486b8b1a 0xae425047f58a06 0xb0e1f082c28943)) (q (w 0x135a436c4fd0879 0x194a437c38708e6 0x194e23587b709fa 0x8c2095c1950255) (w 0x126c29f47b7826a 0x21ce0bd820090e3 0x64e29f8193057d 0x131215fc5590d4d)))) (q (q (q (w 0x19fc329449b8936 0x1bec0e686e88ca7 0x1bc422c467f90be 0xdf417483168d4f) (w 0x21d6184831890bf 0xb6243bc4ab08b1 0x1b04364487981c6 0x126e260849a8d83)) (q (w 0x113a29fc4e50a7d 0x1ffa092c497024a 0xf5c195447b88f6 0x16fa43dc3d50fff) (w 0x39c33f487d8056 0x121c173843e8cff 0x21fe0d08140887f 0x1212440c11b0449))) (q (q (w 0x159c42948219042 0x22161bf84d89107 0x9fa33fc23f0cfd 0xbcc348427f81ce) (w 0x49c34942f585ea 0x20364068100910f 0x19ea42ac28f10a9 0x19ee28883a10146)) (q (w 0x1db2444c74505bd 0xc62445c2310ad2 0x44c22042ef85de 0x19840ae488d85d6) (w 0x6960d284b68cc3 0xbf2353c6a708b5 0x11843b342fd8952 0xdb61b684108ecf))))))) (q (q (q (q (q (q (w 0x1bd2038c37b00e1 0x1254359488f8966 0x224607882008d67 0x97c04483c30731) (w 0x1f9a044c1f90ae6 0x10043ec425f8766 0xf0e236843e8733 0x196221fc5190fb5)) (q (w 0x140c44645738a0e 0xbf623382fc8fb3 0x114a1c7c38f07d9 0x143c1f343ed8a2e) (w 0xafe07382be87cf 0x492229c5550d01 0x14643af41258a2e 0x1a0628c86f28a1f))) (q (q (w 0x2a2379c5191065 0x14643e240a98a2a 0x114e11f84528ebf 0xcaa3e2c4fb0471) (w 0x12923edc37d06ea 0x1bcc06444a59026 0x204e14f81ca8fcf 0x211410380fd0b9d)) (q (w 0x4b6015812c9067 0x522422c5b50bdd 0x68c0b741498366 0x98c13785a08347) (w 0x9be0fc823884c7 0x16520f6c1ed0405 0x65437981790496 0x191411287d30bbe)))) (q (q (q (w 0x2d428c81eb0cb6 0x89401a839e8b2b 0x1d7a446c5190176 0x3c60f580f701e2) (w 0x22023afc1950b7d 0xc9c202488183d6 0xe4405b4405864a 0xcec1b0832a816f)) (q (w 0x2ee05d876a8677 0x1dd206fc5a301bd 0xc23b5c20703de 0x7ac3b447758242) (w 0x78412082da8ed3 0x22561fc878e9127 0x219244bc6f30add 0x2d428784d1051a))) (q (q (w 0x22661ba841c89a3 0x13521bec37d0839 0xf6c1cf489b8976 0x134605a84d1113b) (w 0x104a3e6c28d0f99 0x10ac22643cd879a 0x54c096814c913f 0x1cac2498822825b)) (q (w 0x1b74271867a82a7 0x1cae00981028cf7 0xb1c16081bf10a9 0x7a405182329047) (w 0xdbe1b783cc9143 0x3dc39d876b0b91 0x17260268754879b 0x1cee24a82f30c9d))))) (q (q (q (q (w 0x208a0e5c2a90395 0x2442b8475584c6 0xab4397476b812e 0x1a7413146618cc2) (w 0x1f5e1c887d684c7 0x1d56062869d0ea9 0x12da411c0e51049 0xec40d5845506c6)) (q (w 0x15342a784f90f8a 0xff41d983a88763 0x115c1ae816e88ab 0x13dc293852902ca) (w 0x1554253821d0a96 0x13e422a41658566 0x12a439b435d8dce 0x47e08e811e8953))) (q (q (w 0x4f239bc4770b95 0x1f1622c84570086 0xc8c05280ab0ae1 0x19c611f8670904b) (w 0xea2451c3f9033d 0xfec44c48a585f6 0xfec1d988a49133 0x229e011800c914b)) (q (w 0xdd417d83010756 0x21c21bac3fb0766 0x7ac3e748718552 0x12c418284568f9f) (w 0x22ae05e800c9153 0x9dc32648ad817e 0x32400880c48c9b 0x1943c4859e915f)))) (q (q (q (w 0x22ce07480729163 0x15062a080430305 0xc8a448c2751121 0xb422848b5878e) (w 0x1de63bc80c90056 0x3240f8802b0d25 0x1694111821f115e 0xd52015c50d0eb6)) (q (w 0x1db417085a583f2 0x130e35984c2916f 0x1ace07386e905b9 0x1fb245cc0810185) (w 0x70c34348bb8672 0x1e961eb87a4917b 0xaa2a1c3c70a85 0x12e245fc1bf015a))) (q (q (w 0x230622d84570356 0x1b3a364c51d0d91 0x1992367c277012a 0xf2413482790936) (w 0xfec3cf426987a2 0x1e7e1fb879e9187 0x168c23d82790a69 0x1c8401f8710918b)) (q (w 0x1bfa463c1f50476 0x1474352849904d2 0x2442b2426988f2 0x10ac41e82c29193) (w 0x52c0b9880e8587 0xb1c16082510dae 0x94621580010586 0x51c26484a30dd5)))))) (q (q (q (q (q (w 0x176c2c6809f01fe 0x15ac332852f0a3a 0x612780010b46 0x16ac000852f0869) (w 0x13b41dd82511016 0x324062809100fa 0xf2c20940018856 0x51e18284a880fb)) (q (w 0x1bfa0e8c1d10dd1 0x7ac3d8424f89ca 0xb0e351884a84a3 0x190c11281950b85) (w 0xeee2868880860b 0x114432781991029 0x5dc16344a98856 0x9dc10344ed82fa))) (q (q (w 0x1efc29a452f812a 0xe8c054835710c6 0x13ac0f78641012e 0x142c100820709ca) (w 0x7be3f385be8153 0x9e613c847d0a71 0x211a272c3f70f69 0x154c3c645bf85fe)) (q (w 0x190e24588848bb7 0x1a8e243846f09b1 0x152a035c1af00d5 0x6b40b741af8dbe) (w 0xe061c0832a8daf 0x1b5a36fc2f10c9d 0x94c26c84d7030e 0x133c0e984ba8daf)))) (q (q (q (w 0x152c0d282da899f 0x1bae37482de834b 0x10923dfc1f1023d 0x169416d435f86be) (w 0x133e26784d88b4b 0x1ba414384ab0d6d 0x1bec0e8870a8957 0x1b161bf86c483a3)) (q (w 0x1aa137c2ad04dd 0x15543c7406b86ca 0x137631e84dc86cb 0x170237dc42b0b09) (w 0xfac40940338066 0x118c0d5845a8b83 0x12d425c82ff085a 0xba4031834a896b))) (q (q (w 0x15d60f285748e17 0xeb20a3c461028d 0x2f411a4307860e 0x156441b47e783f6) (w 0x5e421c481383ca 0x17a40ba82c482f3 0x15b214cc2990056 0x5d401544398a4e)) (q (w 0xa5c05682c1058a 0x12e60d684b88057 0x10ac1f087790d25 0x25c46443e18a12) (w 0x7c01b800c8bd3 0x5fc0d146938102 0xe5406041a384a6 0x20de18983ac902b))))) (q (q (q (q (w 0x220a331c6630d95 0x1fca365c0a50156 0xa442b540a5814a 0xc0c39447f38536) (w 0xae425c84588607 0x7d404482110456 0x844117808a8e53 0x6b411c408b83ea)) (q (w 0x1ca20d6c1390dea 0xd8c129832b0e62 0x7d4216845b0472 0xe5427c816b0a06) (w 0x8be1cb80870106 0x7d4129822b0421 0x123417e832a8457 0x94e220843d0682))) (q (q (w 0x10b404482170412 0xe5427c816b0a06 0x1162044c397010e 0x20c044822b045e) (w 0xcaa044c503085a 0x11641b186f10e62 0x1404356852b08b6 0x140c21681f50112)) (q (w 0x94a104c16b02da 0x22c04082170416 0x95c29582590412 0x5ac044850104b6) (w 0x22628181f5085a 0x22e30382730bd9 0x20c280851b0a6a 0x61c10a875d0136)))) (q (q (q (w 0x5bc088843d08ee 0x140c0fa842d0272 0x122425c41398112 0x5bc1058547087a) (w 0x6b411c82350a02 0x140c0fa80810106 0x116422d83630112 0x852104c42d0272)) (q (w 0x140c088843d030e 0x15cc1cf86208417 0x1b5430d42178fba 0x107410b86270c16) (w 0xf0434a830b061a 0x157429683bf064e 0x28c05e80870a02 0x21dc39181ad0476))) (q (q (w 0x824105816f111e 0x116c22c82f10922 0x7d421680890272 0x10b418140878a06) (w 0x10b43ec8087001a 0xbb4221408788c6 0x1d72044c5030226 0x140c41c86c30222)) (q (w 0x26c04e800c8273 0x96012834a8137 0x14e40c783330cc9 0x1943c482c70582) (w 0x2762e4884080cb 0x14d40c983390ca1 0xed428e85070c8e 0x1c341ad851d0a6e))))))))) (q (q (q (q (q (q (q (q (w 0x39437141938cbe 0x88c0958224835b 0x138438485508257 0xac433842098a36) (w 0x2de28c80b68417 0x226210bc5271145 0xe4c3cf422b8766 0x94e23686c4845f)) (q (w 0x4e212bc3b30b7d 0x146405d41398562 0x96628a873a8177 0x137212dc1a30dad) (w 0x145c2c842ed8806 0xce28b803285fb 0xc3641c823f0f6d 0x9624380250785))) (q (q (w 0x134c22c81a10f89 0x154c293889486c7 0xf0615c872e872f 0x197220ec21d0bb5) (w 0x110e0f0886f0922 0x13dc35681a108b1 0x23141e986a48343 0x1734191851d08f6)) (q (w 0xb9c19543d38b36 0x95e12b814704be 0xed628f83b50a6d 0x8c225cc1730869) (w 0x195226ec23b1072 0xd8a28ac42d08c6 0x10b422b810b0616 0x140c230843b0ece)))) (q (q (q (w 0xd4c1a885728617 0x10ee05f823886c7 0x157a259c4b30d59 0x18da18ac315067e) (w 0x10da28cc5090242 0x16438f452b8f4a 0x1546086815e8a8f 0x79a2aec7330ad1)) (q (w 0xb740bf81af0e06 0x1e320bfc2b305c2 0x13bc20541af8aaa 0xb760fa823483cf) (w 0x1d2a14cc0ad0531 0x4d4330440b854e 0x6ee0dd85448abf 0xc8c03ec75100f9))) (q (q (w 0xf7641483e307ba 0x6260c48349091d 0xd26240880b102d 0x153a1f1c59b0e79) (w 0x2bc1cf45458ffa 0x1646391876c8ad3 0x1d8218fc059063d 0x155c10b459b8f16)) (q (w 0x19603284128b7f 0xe7c17ac8af05e9 0x103419985328b9b 0x1f5c17a43338796) (w 0xbd61f283a5015e 0x14242e983cb078e 0x154602c8550881b 0x155c13f81d102fd))))) (q (q (q (q (w 0x74614a856a82ff 0x16ea13fc11b0a29 0xca421c45d38242 0x14ae1d9852a8873) (w 0x18ec20881751075 0x170426386770a4a 0x5d614f82c50cd6 0x17f2263c2a11031)) (q (w 0x119c20e45c18d86 0xcd435d441d870e 0x1886286874a866b 0x18de11788c30655) (w 0xbf200cc01907c5 0x76416f46518242 0x149c2a641d98506 0x1986152887c8cab))) (q (q (w 0x1efa183c3070019 0x100421c467183e6 0xb4616884aa8cef 0xc1222fc26708bd) (w 0x1ed2182c1eb0a1a 0xf3c36644ab8802 0xbe234ac79504ee 0x18ec1a7802d05ea)) (q (w 0xe7c3eb82f58822 0x2bc3be80c9115e 0xe9217cc50b07ca 0x142c1f2877d05ea) (w 0xdb217ac8af0192 0x17f21b6c3230fee 0xe418b43a58476 0x11ac2af40438086)))) (q (q (q (w 0x151c2474317847e 0x11cc3bd8551063e 0xe1c2ac823f03c2 0x151e1fe885a863f) (w 0x17411b855d0585 0x9543b645519072 0x222a12ac7330516 0x89c42f428b8b4a)) (q (w 0xfdc1d3832b044f 0x154405183b307f6 0x123a2aec559057e 0x7d412a455f868a) (w 0x1dec26a84670b22 0x16961c3855905a6 0x1aee23382ff0045 0xe1c1ba84bb09ad))) (q (q (w 0xca41ec822a8d8b 0xca625d822b864a 0xbee17d83fb06cd 0xc3c18986c70051) (w 0xcac27286e10146 0x122c0c4818505f6 0x1a4362832909aa 0xb3c41c82b30562)) (q (w 0x1c382828b01d2 0xe1c35d82bf0ab2 0x1352167c3b3063e 0xac416481870652) (w 0xb261c385591072 0xc3e0e982d3116d 0x13542d281690651 0xd9e2ac82e1070e)))))) (q (q (q (q (q (w 0x61c2af855d0f0d 0xc3c1b3455d8ab2 0xc3e15f85590592 0x1b9c2a784fb0b21) (w 0x84a1b3c2b307fa 0x95408985d5003e 0xa2c18781870aba 0xe1c35d8367057e)) (q (w 0x7e2ac83b3063e 0xd54362846d059d 0x7c15682b10592 0xc7c2ac82bf06ce) (w 0x7e1c383b30d76 0x12ec195834509a9 0xb3432584e5084e 0x156411682b10596))) (q (q (w 0x61e1c383b30d76 0x8a412ac5050a01 0xbec195839309ca 0x1fbc1df80e900d2) (w 0x1c2af834502d6 0x205a034c23b0766 0xe9c113416b84ee 0x122c0b7826f0146)) (q (w 0x1e1c16b83f70656 0x61c2ac84cb00d2 0xc7c003813f003e 0xecc35d846d085e) (w 0x39c37e4069870e 0x1a426a83290976 0xecc35d85590d8a 0x1ffc2134069870e)))) (q (q (q (w 0x156407384210dfa 0x11418983ae844f 0x45c004877b0052 0x94c1748345068e) (w 0x1e142f640098766 0x1394014c0a30bfa 0x156420b80090656 0xe1c1d98227063e)) (q (w 0x5ac42285ea8013 0x18b436f862a822f 0x124400e857308ea 0xf6c3f484d50696) (w 0x1aec12982e90f0e 0x16d200ec3870766 0x17cc2fd862b012a 0x17bc0ff85ae812b))) (q (q (w 0x5ac40b81170be2 0x94c00e8477012a 0xcac1c383b30d76 0xc7c004878707ee) (w 0x1ccc16f81690bfa 0x1a41c383b3044e 0x7c0c385590476 0x191c13b85ec8013)) (q (w 0xb5421383c50c32 0x7c11d85fd0012 0xe1c1d982270456 0x1fac2fe40098ab2) (w 0x13e40148726803b 0x8ec11380090dce 0x261c383b3003e 0x190a00fc52f0bd9))))) (q (q (q (q (w 0x3bc00f402983b6 0x184c13b8684803f 0x7f400e85ed0bea 0x1a400f83c280d3) (w 0x35423382d0803f 0x16d42d7808d0c2a 0x15642fa861301ee 0x9423b809581ce)) (q (w 0x7c1eb80630e16 0x7f41748387047e 0x16418b8874804b 0xba4192800708e6) (w 0x9415f801e80c7 0x7e004838700c6 0x2bc2fa86b90bc5 0x356074860f004b))) (q (q (w 0x18c00f85fd0ff6 0xcaa00fc009070e 0x18e15982170f26 0x1c6c0c441178ab2) (w 0x1d4039806b1026 0x156407481e500ae 0x92039c007070e 0x1d630785590886)) (q (w 0x7c08b861900e6 0x183a004c6170012 0x1d200ec01d0fe2 0x186400e87fb01d2) (w 0x7e236877a803b 0x204c38d8287091d 0x1974146849105be 0x183c01281e50e1e)))) (q (q (q (w 0x186400e80e70cfe 0x185c2ac80630ab2 0x1b94272843680c7 0xcaa039c3b3017a) (w 0xecc05f822f0c96 0x1d4039800c80eb 0x1352031c00900c6 0xcfc1a0842705aa)) (q (w 0x8cc09b80430976 0xc941c385590472 0x6d427f80bf0afe 0x122c44d40438766) (w 0xab441c82b106aa 0x2fc2bf804300e7 0x10e19283870ab2 0x952039c32500e5))) (q (q (w 0x5b4129852d085e 0x8e4193813f0ee6 0xecc393807300ba 0x2f42ac8387072a) (w 0x111c021800d03f6 0x1c9c0398233047e 0x340fd80bd072a 0xe1c2ac84470086)) (q (w 0x22b42a840758766 0x8fc239867f0052 0xd9c25d41178ab2 0x190c245846709aa) (w 0xafc2a8816903b6 0x5a619283870ab2 0x6a445987c90bcd 0x8e408d813f0ee6))))))) (q (q (q (q (q (q (w 0xe54393883700e6 0x17e407b800d03f6 0x11b423386290086 0x17f41d983870ab2) (w 0x1ce08b81690476 0x5ac21380e70a45 0x3423b83450dca 0xe1c021862d099e)) (q (w 0x151c2fe83b3064a 0x8ec2ac80730052 0x8e2021c11702d2 0x1b9427f800d0072) (w 0x10c17f8657053a 0x156403980291072 0x1d445683b3070e 0x3543f2801c8073))) (q (q (w 0xa4203830d0087 0x7ec30a8467083a 0x1ce19383250ab2 0x101c19f80d50845) (w 0x119c20e83170632 0xc9c19283870ab2 0x3402080370c2a 0x1ae42f2404180e6)) (q (w 0x22ca012c0250bee 0x8fc341407383ca 0xf401b8073004a 0xf60518387007e) (w 0x156433f84530039 0x94c03485fc803b 0x3a40f280d30d2e 0x1862039c559004a)))) (q (q (q (w 0xb6c10d8261102e 0x11dc3dd88390832 0x1a8c00e88670052 0x1cc11f81e108e6) (w 0x3418480850102 0x15640208447007a 0x760518325070e 0x21bc01484a10975)) (q (w 0x78423986530416 0xf61928559047e 0x135423b81890129 0xafc16f86e9095e) (w 0x17f403480e707ae 0x94c1c382b30e42 0x101c02140418ab2 0x10e19383250ab2))) (q (q (w 0x17dc30e811b0d41 0x7e405783c30472 0x76c1aa8025022a 0xacc02081b103ca) (w 0xf402187210bfa 0x240318039003a 0x5ec10340098c2e 0x1dda00ec275102e)) (q (w 0x1fc3b140258a06 0xe605782f5018a 0xf615182a90cc9 0x17201cc3eb0071) (w 0x3405e870d051a 0x142fa84f50cce 0x183c14281f50476 0x94051805c8083))))) (q (q (q (q (w 0xfac01c80410272 0x1d241e785ed050a 0xf3c2f640258bfa 0x2401286108073) (w 0x224c10e8772804b 0x15c455404185b6 0x624247806f080a 0xe2c26b84d508da)) (q (w 0x12bc0d4804381da 0xa1414186c305a6 0x1c8446387110082 0xacc31286f9031a) (w 0x18e0fa823b0c4e 0x1be40c680430e41 0xa0c142823b0aaa 0x6a409b827d06aa))) (q (q (w 0x59a021c6c30356 0x128c2eb859d0906 0x147c227845106b2 0x14e429b84bf09c2) (w 0x17cc31687e9079e 0x20e40c587070086 0x7d411d811b0d86 0xa0c142826100c6)) (q (w 0x10e0fa828309ba 0x155446380410e21 0x9402186190566 0x7d411d80090c2e) (w 0xe2c07640258bfa 0x10e19b88028083 0x18e00d844d07c5 0x1a610180910ac1)))) (q (q (q (w 0x109a037c3f90ca9 0x9c42d140738706 0x216073817e80eb 0x19e204ac8ad060d) (w 0x25604a800d0276 0x17b2002c0050bf9 0x11e436040d38136 0x117419d831c81ab)) (q (w 0x97441640ed8636 0x88c338821e822f 0x4ee2588790826f 0x59e36d88570db1) (w 0x172a0b4c6ab0e49 0x1f6c011416d8d32 0xdc01f80ec8047 0x1ce072807281db))) (q (q (w 0x177a0bdc2f10e31 0x46c070417f84da 0x9d44398534830f 0xc941b086ee8313) (w 0x62e21c856d0a92 0x1ca0c6c28f03a1 0xa142fe407387ae 0x444141820e8353)) (q (w 0x135428d86b4836b 0x7943d941d18a92 0x9c2fe40e381c6 0x79638985fc804f) (w 0x8a0ffc4670f5d 0xfac0ba420b84be 0x7dc2fe41758a0e 0x172c0b9886083ef)))))) (q (q (q (q (q (w 0x5ce13584ed058e 0x20e04180810e4d 0x17f2107c2890bf9 0x43c2fe4105820a) (w 0x84610885fc821f 0x17f210bc2830bf9 0x8342fe4215842a 0x87628185fc841b)) (q (w 0x17f2113c2410bf9 0x8f42fe41098212 0x7d60fa85fc8453 0x17f2085c10b0bf9) (w 0x44c2fe41118222 0x8ce0fe82488227 0x90a11dc1fd0489 0x7f408a423d83fa))) (q (q (w 0x4660fe8118822b 0x17f20fec6bd0bf9 0x1c842fe42418502 0x8601085fc8487) (w 0x17f2122c6730bf9 0x1be42fe405d80ba 0x84e10985fc8493 0x17f212ac6ed0bf9)) (q (w 0x1f642fe426b8fea 0x9de46385fc84df 0x17f209cc1390bf9 0x26c2fe40898112) (w 0x21e04385fc8137 0x17f213ec4dd0bf9 0xb742fe42818616 0x79e0f385fc8507)))) (q (q (q (w 0x17f20ecc1d90bf9 0x59c2fe40d381a6 0x6d60da85fc82cf 0xa160a180090475) (w 0x48417e84910a89 0x28c14283a50bfe 0x18541fe8553097a 0xa2604582c0850b)) (q (w 0x153414682cd0c0e 0x192c39384f910f6 0xff41d987870efe 0xbc422a428b8aa6) (w 0x122c04486130c9e 0x13e429384910656 0x1e4c2a6854f09ee 0x2fc2a3822d001a))) (q (q (w 0xa141198247017a 0x154c1fe81430516 0xf2044c6150a12 0xd2a01ec3f507de) (w 0x155c1af422d85ce 0x20ba123c3ff0566 0x1314413824b0982 0x196432f88170932)) (q (w 0x92e28e85070662 0x6741a9809f0cc9 0x27e23c88bd0992 0xa4a142c723096d) (w 0x97c21c428b8766 0xff4212877f0fb6 0x1d613280748527 0x30214ec4790495))))) (q (q (q (q (w 0x10dc1d640818102 0xecc31b80c109ca 0xafe452832a855b 0x183a144c2bb0511) (w 0x13a415542c98dee 0x5dc25c42218442 0x12fc00d880e82ef 0x35623c873f01aa)) (q (w 0xe42f1837f01c5 0x3242078045009e 0x100c308832b015a 0x86c1ed83fd0802) (w 0x1522071c6190c2e 0xab2155c5270802 0x1712156c4ff03ee 0xb2e04b85670c76))) (q (q (w 0x16c2167c0870009 0x112c2bd42d1896a 0x141c43842d385e2 0x48428b822085ab) (w 0xa3443283ec8443 0xce424242d78442 0xb7613685370b96 0x74e2aa81d305b5)) (q (w 0x1a6a173c18d10d5 0xba62868199033a 0x10d432d80430ce9 0xe9411b40438856) (w 0x22b402e42f58272 0xc1e2a9879285f7 0x852088c1110429 0x12b417643098226)))) (q (q (q (w 0x5f40bc42ed886e 0x5f6283826882f3 0x208a134c5130815 0x9ac2fa430b8766) (w 0x7461e281d084d7 0x1862186c2ff08a9 0x1a42187c5ff0c6a 0x57c2fa4127824e)) (q (w 0x13c427e821082bf 0x42e08585f48627 0x84627784fb0421 0x184c30b803904a9) (w 0xf9430843178c22 0xc6e1f883a08633 0xd920adc15b0be9 0xc7e20188a909ee))) (q (q (w 0x1164178811b09bd 0x61a192c0b508ae 0xa34287821f05e2 0x129c05a83250322) (w 0x152c0cd833c830f 0x5b607b816c8337 0x32c05380b101b9 0xd6c06f40a7818a)) (q (w 0x11fc19a84328163 0x28c08d8238864b 0xca62a987ac864f 0x17d219bc3b50a79) (w 0x8740da433b88e6 0xa4e1d98292836b 0x9f20e9c2b503a5 0x154c2a3427d83ea)))))))) (q (q (q (q (q (q (q (w 0x82626d8208856b 0x3c204ac8ad0129 0x10ac3bc40f181ea 0xcfe0fa85e081eb) (w 0x17d20eac1d50be9 0x41c2fa41d783ae 0x41608285f4820f 0x17d20e6c1cd0be9)) (q (w 0x7842fa41df83be 0xd1623785f483c3 0x17d21a3c4650be9 0x11a42fa434b88e2) (w 0xd7e23585f486a7 0x17d211fc23f0be9 0x78c2fa4227844e 0x73e0e785f483c7))) (q (q (w 0x17d202dc05b0be9 0x14c2fa405580aa 0x42608485f480a7 0x17d2114c2290be9) (w 0x4c42fa412f825e 0x4d609a85f48263 0x17d2086c10d0be9 0x4cc2fa405980b2)) (q (w 0x55e0ab85f48267 0x17d20aac1550be9 0x5642fa415d82ba 0x4f60a1813c82b3) (w 0x45209fc143027d 0x50c11941158286 0x50e0a1823a8467 0x116a11dc3c70ead)))) (q (q (q (w 0x1cd41184365826a 0x4f60d3813c86cf 0x1ba20d3c1eb0ee9 0x13ac0a7437f825e) (w 0xdb20a7c201079a 0x169c45881c90796 0x2442f485670ae2 0x9b419b8833012e)) (q (w 0x1920e4c7b9031e 0x103c2098351076a 0xdb63e6821e86a3 0x25c06380130409) (w 0x8c40838838818f 0xb6a083c23f02b6 0x73c0b74205844e 0x8fc38841cf83ae))) (q (q (w 0x12cc2a64383826a 0x106c16d438b8a9e 0x11243e742d985b2 0xe4e27380b50c92) (w 0x1e0a1d3c0170201 0x5a445343ad8146 0x118c21684b506c2 0x57a0b4c2ff0b62)) (q (w 0xacc17d41e383c6 0xa9c29f874a85f7 0x5ae23c816a86c3 0x4640b781f9020d) (w 0x5740ad81d5039a 0x56a083c35f026a 0x57a08cc15f10fe 0x82429b416f83ae))))) (q (q (q (q (w 0x826085821283f3 0x6dc34381990d41 0x177c13380f08427 0x99c0f640f18cb6) (w 0x8063c0820083db 0x212219cc3391041 0x14d21a3c135068e 0x68c0ab43af89c2)) (q (w 0x1540f143bf8462 0xc04885ce80ab 0x120407d84348007 0x7960f2874c83c7) (w 0x175c45780150ac9 0xd640ce81f30946 0x14643288225043e 0x2b40908509097a))) (q (q (w 0xb0c01f813e86b3 0x7841aa81db0782 0xfe15982db03a6 0x85c2e0812f04f9) (w 0xfe11f803e827f 0x9f630a86510bfd 0xb0e25583110731 0xbba188c105055d)) (q (w 0xe6410d80370912 0x1c334832b0802 0x1e26684cb0016 0xd9a005c10502ad) (w 0x1afa01bc4af025e 0x88416982ef8242 0x75c26c4221854e 0x17720ebc3450912)))) (q (q (q (w 0x1aa40d042a788c2 0x6d20d0c4a70bb6 0x3a40b342d3844e 0x76607481d882cf) (w 0x1be09d806f0655 0xc1c2a685270655 0x18f43f1413b87fa 0x87c17884910146)) (q (w 0xff409082d705de 0xc1e07386ea85df 0x6bc19e83790655 0x129c1cb835303c2) (w 0x16fc123832a86ab 0xbfc27d8284848f 0xd7411f86e70a9e 0x55a142c3fd0566))) (q (q (w 0x1c09d8141059a 0xff410d8029030a 0x12bc1bb877b083a 0xcec1c381e109ae) (w 0x6040c2815e800f 0x4cc05f82828277 0xa5c45f41338452 0xedc1dc41818eca)) (q (w 0xe40458350830b 0xa5e01585fe8507 0xc12166c4e10065 0xa3c42a82e7103a) (w 0x94413681730582 0x8a404d820885cf 0x1f8430943518266 0xd9e069820c86bb)))))) (q (q (q (q (q (w 0x6a417181d50e2d 0xb8e113855701ce 0x85c29b82af0fa1 0x14c4261437984c2) (w 0xea21ccc3c70796 0x1a542f643a989f2 0x156a1dcc6e9076f 0x71c2f1436b86d6)) (q (w 0x4c0558050838f 0x1460658207018a 0x404094802d0401 0x15bc05283e10192) (w 0x165c0288091012e 0x214c2d085770b1e 0x1460c785090522 0x292080c26d0c0d))) (q (q (w 0x81c062859f0026 0x159a009c0cb03da 0x144365812990b2 0x4c048809710a6) (w 0x1ee43578173031e 0x244173401384da 0x7ac33181010406 0x4e30a86070026)) (q (w 0x181a028c2eb00bd 0x1034308405f8506 0x63e30786150203 0x28c19f810502dd) (w 0x8a406580c5008a 0xc741ea852a82df 0xe2402d882301ca 0x12dc0c840e58766)))) (q (q (q (w 0xff41a5826f06ea 0x7d41148231025e 0x8040d1815e8403 0x164114834b04d6) (w 0x1c8c12041a38212 0x43c0f3820d0ff2 0x3408481f50136 0x79e09982290756)) (q (w 0xf5c1ea82ed0655 0xff42a987870766 0x41402a800c8403 0xad411483ab01d6) (w 0x90202ac3fd0266 0x42c13583bf025e 0x3ae11481f50696 0x32c0d8804502bd))) (q (q (w 0x824130808d058e 0x81e114810b04d6 0x8bc25580810429 0x1ce415683d904b6) (w 0x42c10e81d70786 0x1e1c10083870766 0x185a040c3fd0aa6 0x181c0c0c5ff0302)) (q (w 0xf2c03185ae845f 0x11e42158585078e 0xd44069861304aa 0x33c11781330452) (w 0x185430b85090026 0x18e308805f0c22 0x185c1a580e5038d 0x9c40f9888681cb))))) (q (q (q (q (w 0x6c31885b90b76 0x1bec09284350a42 0x394309842b08f2 0xecc1fe81e70bfe) (w 0xd72072c6170a12 0x3400781a301fe 0x17fc2c681330756 0xb040df86310fe6)) (q (w 0x3942f6808b0da6 0x185c03183fd0766 0x3e30a86070026 0x18e03a827b0951) (w 0x1994032c3cb00c9 0x1d6163833702ee 0x113403a827100c5 0x161c21585ab01ea))) (q (q (w 0xac2ff80eb0c26 0x185428486070a76 0x4c00784bd0736 0x7e2031c61100be) (w 0xc5417882c1051a 0x22c1e280550102 0x154c10083290526 0x18c1fe83b3070e)) (q (w 0x181c009800f0676 0x3ac2ff400f8c2a 0x11dc436821480ab 0x6c416384c504c2) (w 0x1e2c08d844b02b2 0x2343b08045087e 0x142422288af0192 0x1a0405a821d0216)))) (q (q (q (w 0x33c30b834b00aa 0xe4400087d680ab 0x2bc3f888af0ec2 0x964000c50901ea) (w 0x4c06780550c26 0x185c007860f0c0e 0xf441f140558c2a 0x14e400d82590a3e)) (q (w 0x10ac2c287e10dfe 0x1d52031c61308f2 0x20605a86810b52 0x22c031834b040d) (w 0x1542f680810bfe 0x185430380130c2e 0x183a02ac00f0c1e 0xa5c30340818bb2))) (q (q (w 0x3ae19d820681cb 0x445782f30b35 0x142407a80cf015e 0x214a07fc6130c1e) (w 0x159c16382c102ee 0x17b4047809304c6 0x5bc07a85ab01fe 0x39407586130856)) (q (w 0x142400780550676 0x3e00986070c2a 0x572009c1df10f1 0x77c02d801306fe) (w 0x16c0af4013847e 0x792049c1df00ab 0x842075c2270352 0xf14060808306f2))))))) (q (q (q (q (q (q (w 0x4fc13540838e4e 0xc41b581268183 0xdc433180a681eb 0x177c0f682750732) (w 0x2440f580f4814f 0xf1c1e580a7012e 0x29e30a86170a12 0x1a207ac74d0bfd)) (q (w 0x7ac3e38537059a 0x99c056830480d3 0x3d404b809100d2 0x184421880a70f8e) (w 0x29e30a85ff03d6 0x3d610188a10189 0xdac2e280a50251 0x29207fc0970122))) (q (q (w 0x3fc06280cb0096 0xf1c1e5836b0b8a 0x4c2f183710826 0x184400786170566) (w 0xd2c30880a7076e 0xb840e686b28027 0x9d4406404b81ce 0x29e2ef865b03da)) (q (w 0x3fe0c288310fd9 0x1a43e382670b85 0x112c053809101fe 0x894063819505e6) (w 0x2d432284d10726 0x17b407382930c1e 0x185428481eb0f2a 0x155c20484310c2e)))) (q (q (q (w 0xa12034c00f0026 0x1fac3f8860f06ea 0x1a42ff823f010a 0x3c1a580130aae) (w 0x1884263874c8027 0x10c07d80fd03d6 0x10ac0f581250066 0x185430b80130c26)) (q (w 0x10e1e587408067 0x150c00d836b07c6 0x10ac23c85850b5e 0x184c30886150c2e) (w 0xa1430740698026 0x3f41f1834d04b2 0x10cc3ef83d10792 0x8fc04285ed0d9e))) (q (q (w 0x155c23c80330bfe 0x1854009861300d2 0x184a009c00f0c2e 0x185c077810b0fbe) (w 0x352019c0130c2a 0x46c30980db092e 0x16c04981550696 0x1c5413c85e303be)) (q (w 0xcc07585ed0072 0x18540098611044e 0x183a019c00f0c2e 0x20c1be405b8202) (w 0x62c19584f90f42 0xff41d9822b0cee 0x4c42e040698aae 0x42c08c820d02b6))))) (q (q (q (q (w 0x952041c2270696 0x20c309806301a2 0x1114064808d008a 0x17b4034860f016a) (w 0x18542ff803305c6 0x3c00982270c2e 0xf8c1b780d28067 0x150c077801b041a)) (q (w 0x125423c85850b5e 0x1c4408d827701b6 0x6e309842b03ea 0x1ab43b783ff0349) (w 0x18442ab82db03aa 0x304388812f0036 0xcc15981f5027e 0x185c30a8013044e))) (q (q (w 0xeb41614013801e 0x86c2a681d7051a 0x94c19584010a4e 0x155419d81e106ee) (w 0x55c02981408037 0xcec0e9803382be 0x1c149406383c2 0x10ac0f185c2800f)) (q (w 0x89430981950542 0x44048801b0f2e 0x4c05680c9018a 0x7ac30a8509001e) (w 0x4630a805b0bfe 0x193414683070bd9 0x135c30784af0c8a 0x17fc0088387000e)))) (q (q (q (w 0x4c2aa81e10676 0xee43084007801e 0x8fc004803f006e 0x155425e80070566) (w 0x18a003c00f0026 0x15540f082050622 0x4625e8025044e 0x1adc26b871b0081)) (q (w 0x155412485c1095e 0x89c00882170352 0x4c003833b03c2 0x3b40064007801e) (w 0xc3438e8023072a 0x3e1d9825f05fe 0x13dc0d088a90701 0xe5c2a983fd0f1e))) (q (q (w 0xaac18f832a8023 0x3a009c4a70aaa 0xefc0fe400f86be 0x116400684f10212) (w 0x8a409a87e70266 0x164006401b83ea 0x14c45c402380a6 0x4141df815b041a)) (q (w 0x4d411a82310572 0xde1af81f50452 0x4a01fc1f50705 0x15542538353067a) (w 0x7dc011401383c2 0xd0424682d30276 0x42c10e843d0882 0x1061af8227085a)))))) (q (q (q (q (q (w 0xa4414d836b00e9 0xd9430984290582 0x4d41af82ff0a2a 0x178a029c617000e) (w 0xb1c34581b100aa 0x944077835f047a 0x1c13680530bfe 0x14e30386170c22)) (q (w 0x206c0f68479074d 0x6e42c985a30a42 0x9b416383dd02e6 0x184430380530c1e) (w 0x145408340538c2e 0x4d411f80c9008a 0xc0c06140558146 0x13f40fd805506be))) (q (q (w 0x8fc09a8383046e 0x198202ac0070566 0xc445780c90122 0x111c3a68797015a) (w 0x17fc0f5850d000e 0x7fa029c05300aa 0x1c02984a7026a 0x55c3a383ba80ab)) (q (w 0xa5414781b10b3e 0x8f43dc82c702e6 0x9440bf80ef002e 0x181c02a85ff04da) (w 0x1c02983530026 0x644059889c802f 0xb040b9828d0392 0x184c17886af04da)))) (q (q (q (w 0x181c0c180e108b2 0x12f43088165026a 0x1c0298353094e 0x1d7a02ac0170c1e) (w 0x25c04887cf111a 0x165405a864507b6 0x1542ff81eb030e 0x111c00b860f0a16)) (q (w 0x5e003805306a6 0x1ec2029c007001e 0x5641d180ef09d6 0x3740d8835f005a) (w 0x22bc04882c7008a 0x1a2c05787f10d62 0x4d430b850b04da 0x116029860f000e))) (q (q (w 0x12c0f487950bd9 0x155c159823f0e22 0x1c09a80450c0e 0x6540f74045802e) (w 0x2d404b80910f9e 0x14c30786450b2a 0x1c22380450bfe 0x13dc0cd832a808b)) (q (w 0x4d40c184590b16 0xe5c25385c70bfe 0x181c1a980110c1e 0x5c022855306aa) (w 0x43c02f4011800e 0x8c411a82b9115a 0x1c0fa8229026a 0x184415d81810022))))) (q (q (q (q (w 0x3bc00c8700802f 0x95407585430796 0x104309831708f2 0x2b41b580c5011a) (w 0xfc2ff82270c2e 0x1c00880170c0e 0xbe430740178c22 0x5e30880170033)) (q (w 0xa34456810f0511 0x8a409a81f50462 0x8d430382b9006e 0x8a409a803f0462) (w 0xde008800703ea 0x3c003403f852e 0x344127400f802e 0x184c2cc82550256))) (q (q (w 0x1bcc04680410d3a 0x183c05a80c9018a 0x89c17185ed001e 0x17fc286803f0c0e) (w 0x111c30b8017006e 0x392007c011000e 0x129c1a980130036 0x4e0038011001e)) (q (w 0xadc15c81cf0015 0x7d411481350462 0x19b40c3400b86a6 0x6bc1aa83690c22) (w 0xfc30381e10aaa 0x4c307850b06a6 0x44007800b0bfe 0x70c3574007800e)))) (q (q (q (w 0x3a43a280708017 0x6dc1528196801f 0x7ac286811d05d2 0xb1413888528023) (w 0x87410781108027 0x6e157838a802f 0xde089805700a1 0x532009c013058d)) (q (w 0x159a01fc1510e56 0x34c18440418092 0x8740fa80bf115a 0x8e408d803e808b) (w 0x142c68431008a 0x7d4162828d0fe6 0x33c130826d04e2 0xaec1cd805f0eb2))) (q (q (w 0x17fc00386170386 0x1f42e2403f8c22 0x12404885670ae2 0xdac24e80c9018a) (w 0xdac11d88250476 0x1844024c043093a 0x912025c0070c2e 0xbec00280a30d8e)) (q (w 0x12c0fa8243074a 0x181c308839b000e 0x185a01fc5ff007e 0x208a005c0070016) (w 0xecc32585e310f6 0x8e408d8151009e 0xf141de405187fa 0x178c03d807f0616)))))))))) (q (q (q (w 0x1fcc2c186b90132 0x27c28f88270bda 0x22bc062861308f2 0xa3402880a3008a) (w 0xb14130827104ca 0x17b400581f50eb2 0xfc1fe81c30da6 0x2e00386170bfe)) (q (w 0x1ac35c800f0bc5 0x14a405180bf115a 0x16fc15983b10a9e 0x2c30385570dce) (w 0xfc1fe80070bfe 0xc413f86148017 0x159c17b81f30a32 0x541b585c50b7a))) (w 0x2b445780430476 0x12c002850d0736 0xe6c30b80070c22 0xf8016)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,31133566489235643475329052),(1,2213848004917117214724),(2,1026874047126208553),(3,2089000),(4,123708011634800),(5,140203840430134),(7,140203840504023),(8,508936998019784745),(9,26575642672),(11,8449410521610939695156),(12,1753185),(13,9445881510652762661036),(14,69822545502228),(15,9445818463007228567728),(16,846777894210412596),(17,9799016488),(18,106115153920052),(19,9002857885867223064628),(20,9445818460806594437293),(21,532535),(23,22542538678277),(25,574473698252265859756737200168),(27,8449315932274064138292),(28,10469777501),(29,999917878961578119),(30,572009384579162156),(32,1787951593262489604),(33,7584096333),(36,62128916963369),(44,9195003944),(45,15034138727),(46,869299193969295412),(47,12886179937),(50,3579073717152237756476),(54,9371815281487770419216),(55,9445881510652964077758),(57,9445746394416463192209),(60,51681207427091),(64,117654254264375),(67,127008962437172),(68,77077913367027761674657833),(69,12886179901),(74,69823436044559764602110084),(77,86321663098932),(78,1787976883573596178),(79,279804977576147913395870728233),(80,972895730300788883),(82,26642407428),(84,3800421125340654764054),(88,33854018585813373099032620),(91,51682885427219),(93,391843407506776071),(99,29140413759493),(102,77078245412924138787963070),(105,81922609283100),(107,33853944789827131770781740),(111,33854018585804027250196524),(113,64986884022187182684299305),(120,26296165957182364370239506),(121,8523358267),(122,7010591510950406692884),(124,1819489987478298665),(130,95118829191208),(131,571997214042835696264117919784),(132,90718635196456),(133,125905154768936),(134,125905155432488),(137,125905155432500),(138,774709854475821097),(139,302091525724938987123352444974),(143,17531453724441157293981700),(145,56627600588807),(150,88859811120687052333850660),(151,100617059360808),(153,968374534258720808),(154,127005875298344),(155,35665599322618872151064580),(156,1031430430359216180),(158,860287595594170409),(161,101717039816745),(162,292173496603584993958035791909),(163,1085494519158989007),(164,69823350825001),(167,292184377858370789648902725668),(169,4685981960860659916841),(170,6789194543930004275240),(171,8560118009300832780328),(175,8560118009300698333224),(177,55531578957860),(179,77380661308229890432180276),(180,76775645023141755679858834),(181,572019281861451805),(182,486444289455726633),(185,4362510381),(186,8523620417),(188,55529901105197),(189,77380661366797576711749703),(190,69826572492829),(193,1148550411634647206),(196,67073766473773),(198,1751935993403334700),(199,15436873942),(200,1148548762098712766),(201,4685977453959947206716),(207,9445881521098123124919),(211,531481384569970729),(212,106115556941876),(214,77077913344508114605678737),(218,8449478081654073696308),(221,4362444841),(226,131951059410985),(229,69826371108911),(230,106114751782952),(232,633902378027517755658180624560),(236,77379554359468629777588276),(240,132504104607784),(250,12282388532),(256,1148550411231879325),(260,8449437548705657290792),(261,70126220946839223789994117),(262,846777896022474804),(265,508962286787223593),(266,9002857882567748780084),(267,106115557072948),(270,16443547700),(271,34088551759894),(272,549710667369640005756527239209),(275,106115287646248),(276,101717106917416),(278,8707894648065815584908),(281,105565531840553),(285,794715),(287,106115288719400),(290,8449437545956878884916),(291,77077323008155461837316256),(293,69826572566636),(294,1148550411634450625),(296,35737819324452),(297,1153054011127603376),(299,1085494519159070935),(302,67077793030189),(303,127008694296791),(308,8523276338),(309,1031427681042202664),(318,1035927977235652630),(320,72846562344937014544482356),(325,8560329705424642769032),(329,1153061707440644256),(332,8523358263),(334,69826572566629),(339,77380144857963515462033613),(341,1153061708313092311),(346,9408924968811555643564),(348,140200551833772),(351,1013429777355915468),(356,14362337335),(357,240188780698889960293157453830),(359,8523219974117707382825),(360,9372026980363983839438),(362,69827176570927),(363,77380661294669605875671081),(364,68010084109550075327742128),(366,110016751094943378238251052),(370,1459208065340842005),(375,5192928275964873157226666106740777),(378,8449478081103512387636),(380,794711),(382,495452587550883862),(384,999917878961954951),(385,1044962122311065735),(391,17047142494),(393,1022420481855356980),(396,15033163863),(397,531472590289100822),(401,224306412503116),(402,67077122334797),(403,855784546460033047),(407,463926291520200745),(408,67077793497165),(409,67076719624269),(410,8187912261),(411,6510305340),(412,33853944789828779494457388),(417,906210194089666827543604756526),(418,132506789388328),(419,1040457421293019176),(420,69825767161901),(421,15638241320),(428,1085436786341503017),(431,15638257704),(432,69826908110903),(433,8523489359),(435,6936804524215174070300),(437,7584096335),(438,77380660794765648184262678),(441,4132476041012858945552),(445,123709689569425),(455,7919591511),(459,1148550411634614491),(462,554007631661555782),(463,51682885550102),(466,106115288719412),(468,1130525566757953734),(469,999917878961954963),(471,7248568380),(474,6376087612),(481,132506520756388),(489,314470925675070932103314489390),(497,405366852517666820),(499,572024229798355023),(526,1148550411634614465),(541,7932955736241568268423),(543,47832447107091),(550,531481387456012367),(559,6174498869),(573,4169455102501000265774),(588,4686022498755535536207),(589,4686022498755535536175),(590,3557105669),(591,38387490413869084560539692),(594,38085258954455229361668140),(608,572024230804594735),(647,47833453936695),(650,127008962699430),(658,69826907979835),(672,1148550411634647175),(689,8523276326),(690,216055242866692),(691,218254266122244),(692,6308945990),(693,213858904293420),(695,222652312633348),(697,8523726942),(698,77380144655278989489971345),(700,572024230804987983),(702,8523395679932774531204),(704,3318031),(707,532539),(708,3318037),(711,3252517),(715,3252519),(719,217707194990636),(720,222105241501740),(721,224854020571180),(725,531481387657076783),(726,19345063877848428137775132),(729,1148550411634622679),(730,486444288650321940),(735,1148541614736023735),(736,106115557081140),(739,47833118335029),(740,2751700997),(742,31133308248334358963994642),(745,56629211357225),(748,53332152950839),(791,69826572509278),(793,69826907979838),(794,8523595831),(796,8523620407),(797,6510329933),(799,67624126308374),(800,51682885394454),(802,47832917008437),(803,8523579452),(815,8523726910),(818,3320765255823988736044),(821,8523358268),(823,100617327526020),(829,55617339782623201728381015),(830,72846562326919316090921136),(836,14832058428),(838,33854018585810625662386222),(839,8523358256),(841,10134659209),(842,6509994013),(846,222653050953734),(847,8523620432),(850,8523710556),(851,76775645027646455489609894),(855,4362510384),(856,712712),(860,2751643665),(867,1220630),(868,69826572492892),(869,292768613348335620),(872,35738154770449),(874,8523538497),(878,572024230469492830),(882,972895730301067411),(896,62129185521700),(899,8523251547150365376687),(901,8707854109071897763973),(902,8523595838),(903,8523538494),(904,9408708773487305965734),(909,9445818464106740195504),(918,222657480679500),(923,130300315705397),(929,1040453574210543826),(932,8523620444),(935,69826572197929),(937,69826572492860),(940,62126769537065),(941,64875347238931),(944,1918587496001439842308),(948,4353895502397200211990),(949,224853684822022),(952,69826908004411),(965,64877025083411),(967,9445881521099398504670),(972,35738288988177),(973,9445602261634255159359),(974,8523276341),(977,4362584093),(979,69826572509246),(980,69826572509239),(981,2751627281),(988,4362584117),(990,51682885427238),(992,51682885484599),(993,8523538514),(997,1148550411634647255),(1001,47832446959624),(1002,31133566439682302068056072),(1003,64877494984723),(1005,15101280465),(1011,968375087236694163),(1012,17047535735),(1014,3542193746400837730332),(1016,712724),(1017,213859374194732),(1024,463922444504588329),(1026,26391030841361),(1027,47832715681845),(1028,14966317111),(1032,122604070289473),(1034,968389930576437382),(1035,8523710524),(1039,8523358261),(1040,33853944789819433645621292),(1045,7248240693),(1050,9445746397716004733073),(1055,5838807047),(1057,67076987822125),(1061,7121271975400583823510),(1062,26391030702085),(1063,62129655373895),(1064,1783487578738401321),(1065,217707664891948),(1069,9445881516150320717996),(1070,5838905373),(1071,8302007723402040770693),(1076,4362584123),(1092,77378373754336014845083793),(1096,29140413947945),(1099,14942254543110095839236),(1103,531481387657338959),(1106,123709488251087),(1111,180229),(1114,1837521980522872908),(1117,4021822604766240948252),(1120,76775645027646455489872070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703233,get4 s2703233 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703233 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x178c2ab80e90525 0x2b401586b90c0e 0x2e003800b001e 0x84c23c884f022d) (w 0x5617c8610801f 0x3c2018c00b0c1e 0x1cb405b856f109a 0x1da430a806f065a)) (q (w 0x201c05c828d0b42 0x155c05d86450022 0x7ac44885c70c0e 0x185c005860f0a16) (w 0x91a008c031000e 0xfe073855700e6 0x67c41a851b0d11 0x2222022c0310aae))) (q (q (w 0x67c022852904c2 0x11615980310aae 0x12e42787ed0a65 0x3c23b822d0c25) (w 0x138c19680610096 0x10541d0839f0656 0xfc02283db07fe 0x17b42f180e706f6)) (q (w 0x2bc1c7885d0d72 0x2c307850b0812 0xc42df80070c2e 0x17fc357800f8c0e) (w 0x70c00740118022 0x3e00386170022 0x17fc0a1879b0c89 0x181c0748557001e)))) (q (q (q (w 0x440d881c3038a 0x185c005860f0062 0x11ec262400f800e 0x53409683f10896) (w 0x159c08187d70f16 0x22bc04f858f0b2e 0x2bc1c780130536 0x9c40e182c5107e)) (q (w 0x183c285875904ca 0x3c00386170016 0x178c0e288048023 0xe9438881670236) (w 0x7d400886070aae 0x3c00380310bfe 0x13442687d28023 0x10fc44b81508027))) (q (q (w 0x2dc1ed801a807f 0x155c090811f0c2a 0x183c008802b0c0e 0xfc01880070016) (w 0xa842d085e303b2 0x2d400782a50d72 0x4c01586070aae 0x2c30780310022)) (q (w 0x5ea00dc28d000e 0x1ef41cf86150236 0x12442a783db1002 0xa3400d847d098a) (w 0xac3038557016a 0x185c005860f0022 0xd0a00dc031000e 0x58423e81210bae))))) (q (q (q (q (w 0x87c1ab80350aca 0x143c3e0875b026e 0x142c29d80130036 0x4405a80070c2e) (w 0x272009c00b0c1e 0xa843f88851011e 0xa3416f81a90bda 0x3a40d88557001e)) (q (w 0xac3038013038a 0x185c005860f0022 0x1cb2007c031000e 0x48425285a10662) (w 0x18fc10f835703e2 0x3c28787c10446 0x2d400981b7037a 0x183c285853b0022))) (q (q (w 0x2e00386170016 0x3e0c185410279 0x332008c1eb1121 0x121c19585270802) (w 0x129c0a3800f0502 0x4e0468016801f 0x5e005853b06b1 0x32200dc489003d)) (q (w 0x7e36588530082 0x1ee40b980f50122 0xaec136849d0466 0x21343654031800e) (w 0x31402686ca806b 0x46c21d403f8196 0x44c03b814d001a 0x213410a80990206)))) (q (q (q (w 0x7d410e82c704c2 0x1132020c08d0862 0x1163328821075e 0xaf4022832100c9) (w 0x160c2c6803f0082 0x1421885090fe6 0xa6c11d82910736 0xaec02f80cf097a)) (q (w 0x1c00585ff0376 0x31402680a48083 0xfa403340458196 0x29403c807b01b2) (w 0xc9c457404b8132 0x3bc091804b005e 0x874022808d042a 0x16240fa839b000a))) (q (q (w 0x3e4130859f0b02 0x1e6416088690366 0x33c0188041058a 0x17fc0dd82bb00be) (w 0x4c022402f800e 0x6cc00281f50b3e 0xae416287b910d2 0x17c0dd802f051a)) (q (w 0xe6c30a86110576 0x1a009c0070bfe 0x63c30a80130ba6 0xa340c885b28027) (w 0x4c13684a70582 0x4c30782cf0016 0x53a017c0070c22 0x54017403181ee)))))) (q (q (q (q (q (w 0x134c23b816c802b 0x6c43e584670c26 0x100419582c7070a 0x2c00984a70806) (w 0x1c13686d10bc6 0xd3c1ce82dc805f 0x1fcc33280310ba2 0xcdc31d84110b0e)) (q (w 0xb0416381b304da 0xf6c00584bd02e6 0x183c285800704da 0x17fc00a8611005e) (w 0xbe41678006802b 0x17fc00980150c22 0x174428d82dc802b 0x514146818d019a))) (q (q (w 0x944136801101ee 0xaec00584bd005e 0x1c00a850d0026 0x4600a86110102) (w 0xaec307800f0009 0x86400580130c22 0x17640088007002a 0x7a007c0150c22)) (q (w 0xb0424e81b30006 0x5c413680070d5e 0xe005800f056a 0x1ac4054814b0d5d) (w 0x183c003826d015e 0x1ae2001c6150006 0x7043cc87ab006a 0x7c047803e8023)))) (q (q (q (w 0x8042f687a30b92 0x2c00780070376 0x4600880068027 0x1a741c8831b0001) (w 0x16ac2cf85a10ace 0x20fc457801b0c26 0x178c0ee80af0fe2 0x3c2a985870022)) (q (w 0x185428481bb0016 0x216c009860f000e 0x2c00780030aa6 0xe3c3eb85cc8003) (w 0x183c195832d015e 0xf6c1ff83fd07f2 0x3c30a85090002 0x146c39b84d48003))) (q (q (w 0x129c42d878f03ba 0x142c01886128007 0xcac307832d054e 0xe3400183ff07fa) (w 0x154c13686d10bc6 0x41cb84a7000e 0xe005800f0bfe 0x6c41c681d10359)) (q (w 0xb0416285e30116 0xaec2a7828d0f32 0x425380070aa6 0x62ff800b001e) (w 0x22bc00f87a30ec1 0x2bc3f8883f0fae 0xff4307850b0376 0x3c001800107b6))))) (q (q (q (q (w 0x1532000c02b000e 0xb5c14682f10752 0x154c00383fd05de 0x184a001c50d0016) (w 0x94c35c804f0faa 0x15d419585e3065a 0x76c14384ad0a4e 0x155442d854f0a9a)) (q (w 0x181c15980070016 0x1c2c08a400f8002 0x11b41e184870052 0xcbc44f83e28023) (w 0xf141b480110c26 0x18ec20784110656 0x3c1ed84030802 0x1a542f6823b093a))) (q (q (w 0x1424308800b0aaa 0x9400380010c0e 0x181c30a800b097a 0x3e30a805b0002) (w 0x3c2ff8017000d 0x934195400f8c2a 0x155425382ab0806 0x1e3c27b85b28023)) (q (w 0x181c00780110aaa 0x184400c800b0002 0xa340ed82d8801f 0xbbc0718089042e) (w 0x12f429d8003034e 0x4303800b0aaa 0xe00386150a12 0x2d43de836d04f9)))) (q (q (q (w 0x17fc09080030c1e 0x181c30a800b0aaa 0x24000800f000e 0x3c303800b097a) (w 0x3c005841d0002 0x57a000c0010c0e 0xe02c834b021a 0x32404880ab0595)) (q (w 0x72c33240078196 0xbfc105400b893e 0xbfc09a845c801f 0x1c1c001866e8023) (w 0xc0c35382b1039a 0xe09a835f085a 0x4e11f8023020d 0x1a3200ac0010c59))) (q (q (w 0x18cc1e38363033a 0x1d2434f83330ae6 0x5e28e850707d6 0x6641588bb08bd) (w 0x6200dc0010c19 0x99c29283b507ea 0x2f40fd884a8033 0x4e3f38012803f)) (q (w 0xd7c12f87db0515 0x184c1a385fe8053 0xc63728168805f 0x199201ac0010c31) (w 0xb5412e80430476 0x141c00b877106d6 0x145400940178a3a 0xd2009c23f026a))))))) (q (q (q (q (q (q (w 0x18e401a4017802e 0x74023876a807f 0x2c003832306e6 0x1dc411d83cb0c5e) (w 0xf9c3a483eb0d3e 0xd400b851d0a12 0x5e1e588b48017 0xa00ec641018d)) (q (w 0xe300861d047e 0x10630380090bfd 0x182c30d80130c05 0xc30f40138c46) (w 0x185417f802e8007 0xbc0018608805f 0x17fc1af80108007 0x92c24886150c1e))) (q (q (w 0x12f429d800308f2 0x78433e40038f3a 0x1e7402080128023 0x1b72001c00b0006) (w 0x1e9c198825d007a 0x102009c51d0926 0xc00986110f3a 0x322001c0350016)) (q (w 0x6242d0856f005a 0xa8c1548569003a 0x1c3c1f984eb0722 0x2e057851d0f86) (w 0xd440f8003006a 0x7617f80308007 0x5ac00986130c2a 0x1e7402085ff097a)))) (q (q (q (w 0x207c29d860f0766 0x58c17285b4805b 0x11e436485b70e02 0xb54309856b01ee) (w 0x185400e825d0032 0x1042ff84bd0026 0x102428e85070a76 0x207c30783b3005a)) (q (w 0x1a009c0030f3a 0xf1c1f58373009e 0x1a7c1b187490796 0x4c00186110092) (w 0x2292001c0350016 0xecc1688169072a 0x191c19c8816800f 0xf3c0d483668017))) (q (q (w 0x35a009c0030072 0x15e4207841307be 0x7601f85fe8033 0xe92016c003006d) (w 0xc106402f8006 0xde00181f48063 0x8201cc0030b81 0xc12240218006)) (q (w 0xfe001805c807b 0x9a002c0030009 0xc2d640278006 0x11600181388087) (w 0x92023c003010d 0xc06940258006 0x12e00181b48093 0xbd2026c0030135))))) (q (q (q (q (w 0xc085404f8006 0x14e001822680a3 0x42202ac0030625 0xc11440578006) (w 0x16e001810480b3 0x82202ec00304d5 0xc099405f8006 0x145c40482208007)) (q (w 0x99413880b080c3 0x18e0c9870d0cbe 0x55a00ec01d0c21 0x78400880330356) (w 0x95c1c3860700a6 0x74015834500a2 0x18541d980608023 0x1b438d403384ae))) (q (q (w 0x2b417e86b90922 0x6c00a85590242 0xac00e82570066 0x1862008c0010022) (w 0x185c00880010592 0x18543d480118bfe 0x12f400e853b000e 0x17fc01a82c90022)) (q (w 0x9843358034800f 0x13a008c00700ba 0x73409781550d26 0x17402886070072) (w 0x44003805900be 0x5c00c86a48023 0x18441f381bb0b46 0x3cc0a4851d0862)))) (q (q (q (w 0x11c30a80010fd2 0x178a00ac011000e 0x1e64024800d005a 0xecc18083ab053e) (w 0x6ec005808b04e6 0xaec21880151022 0x43f480f30292 0x440038035008e)) (q (w 0x600880350e9e 0xd400086d50c1d 0x34363803c8003 0x7c01f80a3017e) (w 0x183c022802f0096 0x400380370c0e 0xbc33d80248017 0x11c30a86070632))) (q (q (w 0x460058001000e 0x18541f9867b0011 0x181c003802f008e 0xd4000800b0022) (w 0x181c0ba86108003 0x3402b8030800f 0x7c0064009809a 0xc029805b00ae)) (q (w 0x2c00987488017 0x14c31c85ff0006 0x40028611000e 0x184417c860f0c22) (w 0x1e0008612800b 0x18c005c3250cc9 0x1c34260835b07de 0x3cc14f868f0cbe)))))) (q (q (q (q (w 0x1c28e85071086 0xd2400580de801b 0xfbc0cc84e903e2 0x18d42b1826907ea) (w 0x1474283800706c2 0x3402080048017 0xec40a400b8016 0x17fa006c7430afa)) (q (w 0x242f640118532 0x1e8c1ed82610756 0xc02c870d0cd6 0x4400283b3053e) (w 0xe307800b0e9e 0x84279885f057d 0xbfc3728095004e 0xdc00283b304be))) (q (q (w 0x124c1b086048013 0xa7400085070016 0x181a008c00b0926 0x202400640138006) (w 0xecc1af8029001e 0x18a40008605000a 0x2302000c0010022 0x3405083fb00aa)) (q (w 0xbfc014800f0046 0x2c25e853b06be 0x14c30a80050766 0x423c881704c2) (w 0x600580110026 0x1f6c20f83db061d 0x18542f6825f01ce 0x54c00283b30a76)))) (q (q (w 0x4c36483c508f2 0x2c000800702fa 0xbc00486148003 0x98412584930c0e) (w 0x2c0038479102e 0x630780030002 0xcd40bc40038daa 0x10240be83d30086)) (q (w 0x147424d8499000a 0x2c000851108f2 0x1d4c1f9838f0a4a 0xc288800b000e) (w 0x350002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h100 h106 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703233 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2420,Z4055⟩,⟨(R u65 Z434 65),Z1532,(R u62 Z2771 62),(R u65 Z434 65)⟩,⟨(R Z906 u17 17),(R u100 Z1800 100),(R (R u121 Z2945 121) u123 123),(R Z906 u17 17)⟩,⟨(R u85 Z1106 85),Z2051,Z3388,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1363 u28 28) u155 155),Z2484,Z4132⟩,⟨(R (R Z511 u76 76) u106 106),(R u15 Z1565 15),(R Z2829 u53 53),(R (R Z511 u76 76) u106 106)⟩,⟨Z945,(R u37 Z1873 37),(R u62 (R u57 Z3112 57) 62),Z945⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u171 171),Z3524,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1431,Z2591,(R u65 Z129 65)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),Z2869,(R (R Z559 u76 76) u79 79)⟩,⟨(R Z988 u81 81),(R u101 Z1937 101),(R (R Z3234 u64 64) u191 191),(R Z988 u81 81)⟩,⟨Z1199,(R u101 Z2316 101),Z3661,Z1199⟩⟩,⟨⟨Z288,Z1500,Z2674,Z288⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1657,(R u57 Z2923 57),(R (R (R u15 Z749 15) u16 16) u143 143)⟩,⟨(R u21 Z1044 21),(R u101 Z1987 101),Z3317,(R u21 Z1044 21)⟩,⟨Z1226,(R u15 Z2386 15),Z3868,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1325,Z2435,Z4069⟩,⟨(R u65 Z450 65),Z1543,Z2792,(R u65 Z450 65)⟩,⟨Z923,(R Z1817 u97 97),(R u60 (R u57 Z3001 57) 60),Z923⟩,⟨(R u85 Z1112 85),(R u100 Z2055 100),Z3418,(R u85 Z1112 85)⟩⟩,⟨⟨Z87,Z1370,Z2488,Z4141⟩,⟨(R u12 Z516 12),(R u15 Z1573 15),Z2838,(R u12 Z516 12)⟩,⟨(R Z957 u17 17),(R u101 Z1895 101),(R u121 Z3144 121),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),(R Z2217 u123 123),Z3547,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1446 u76 76) u124 124),Z2610,(R u12 Z149 12)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1634,(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z995,(R u101 Z1941 101),(R Z3258 u123 123),Z995⟩,⟨Z1205,(R u62 Z2339 62),Z3670,Z1205⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u62 Z1510 62),Z2680,(R (R Z347 u69 69) u79 79)⟩,⟨Z823,(R u100 Z1751 100),(R u57 Z2927 57),Z823⟩,⟨(R u85 Z1060 85),Z2011,Z3322,(R u85 Z1060 85)⟩,⟨Z1235,(R u15 Z2391 15),Z3917,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1337,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R (R Z4115 u42 42) u106 106)⟩,⟨(R u12 Z462 12),(R u15 Z1556 15),Z2806,(R u12 Z462 12)⟩,⟨Z927,(R u100 Z1849 100),(R u57 Z3011 57),Z927⟩,⟨(R u21 Z1132 21),(R u57 Z2080 57),Z3495,(R u21 Z1132 21)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1389 u123 123),Z2541,(R u1 Z102 1)⟩,⟨(R u12 Z520 12),Z1584,Z2849,(R u12 Z520 12)⟩,⟨Z968,(R u37 Z1907 37),(R u62 Z3178 62),Z968⟩,⟨Z1182,(R Z2222 u123 123),Z3609,Z1182⟩⟩,⟨⟨(R Z164 u36 36),(R u21 Z1462 21),(R (R Z2618 u52 52) u179 179),(R Z164 u36 36)⟩,⟨Z690,Z1643,Z2907,Z690⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1960 37),(R Z3263 u123 123),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R u62 Z2349 62),Z3810,Z1216⟩⟩,⟨⟨Z403,(R u62 Z1515 62),(R u100 Z2689 100),Z403⟩,⟨Z894,Z1765,(R u121 Z2932 121),Z894⟩,⟨Z1076,Z2031,Z3327,Z1076⟩,⟨(R u57 Z1248 57),(R u15 Z2400 15),Z3954,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1341,Z2468,(R (R Z4123 u42 42) u106 106)⟩,⟨(R Z484 u42 42),Z1560,Z2814,(R Z484 u42 42)⟩,⟨(R Z934 u81 81),(R u100 Z1867 100),(R u57 Z3015 57),(R Z934 u81 81)⟩,⟨(R u21 Z1142 21),(R (R Z2112 u97 97) u106 106),Z3505,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1393 u123 123),(R (R (R Z2567 u52 52) u58 58) u178 178),(R u65 Z117 65)⟩,⟨(R u15 Z531 15),Z1597,(R Z2856 u117 117),(R u15 Z531 15)⟩,⟨Z980,(R u37 Z1913 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z980⟩,⟨Z1191,(R u37 Z2284 37),Z3635,Z1191⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1488 85),(R Z2642 u123 123),(R u100 Z183 100)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1653,Z2911,(R (R (R u15 Z745 15) u16 16) u143 143)⟩,⟨Z1038,(R u37 Z1970 37),Z3310,Z1038⟩,⟨Z1222,(R (R Z2380 u106 106) u126 126),Z3823,Z1222⟩⟩,⟨⟨(R u1 Z408 1),(R u62 Z1520 62),(R u62 Z2764 62),(R u1 Z408 1)⟩,⟨Z899,(R (R Z1788 u33 33) u36 36),(R u121 Z2940 121),Z899⟩,⟨(R u21 Z1081 21),Z2045,Z3376,(R u21 Z1081 21)⟩,⟨(R u121 Z1274 121),Z2411,Z4027,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2425,Z4056⟩,⟨(R u65 Z441 65),Z1537,(R u62 Z2773 62),(R u65 Z441 65)⟩,⟨(R Z908 u17 17),(R u100 Z1801 100),(R u121 Z2981 121),(R Z908 u17 17)⟩,⟨(R u85 Z1108 85),Z2052,Z3412,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1364 u28 28) u155 155),Z2485,Z4134⟩,⟨Z512,(R u15 Z1569 15),(R Z2830 u53 53),Z512⟩,⟨Z946,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3117 57),Z946⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u171 171),Z3525,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1443 u76 76) u124 124),Z2592,(R u65 Z130 65)⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1630 u16 16) u64 64) u160 160),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z560 u76 76) u79 79)⟩,⟨Z989,(R u101 Z1938 101),(R (R Z3235 u64 64) u191 191),Z989⟩,⟨Z1200,(R u101 Z2320 101),Z3663,Z1200⟩⟩,⟨⟨Z291,Z1503,(R u100 Z2676 100),Z291⟩,⟨Z817,Z1658,(R u57 Z2924 57),Z817⟩,⟨(R u21 Z1046 21),(R u101 Z1996 101),Z3318,(R u21 Z1046 21)⟩,⟨Z1227,Z2387,(R (R Z3907 u42 42) u106 106),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1328,Z2437,Z4070⟩,⟨Z455,(R Z1551 u126 126),Z2795,Z455⟩,⟨Z924,(R u100 Z1845 100),(R u60 (R u57 Z3002 57) 60),Z924⟩,⟨Z1129,(R u100 Z2056 100),Z3446,Z1129⟩⟩,⟨⟨(R u1 Z91 1),Z1372,(R u57 Z2490 57),Z4147⟩,⟨(R u15 (R u12 Z517 12) 15),Z1575,Z2839,(R u15 (R u12 Z517 12) 15)⟩,⟨(R Z959 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3150 121),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R Z2219 u123 123),Z3548,(R u85 Z1168 85)⟩⟩,⟨⟨(R u12 Z152 12),(R u21 Z1449 21),Z2613,(R u12 Z152 12)⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1637,Z2886,(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1001,Z1957,(R Z3259 u123 123),Z1001⟩,⟨Z1206,(R u62 Z2343 62),Z3690,Z1206⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1511,(R u100 Z2683 100),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z824 u76 76) u79 79),(R u100 Z1754 100),(R u57 Z2928 57),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1062 85),Z2019,Z3323,(R u85 Z1062 85)⟩,⟨(R u57 Z1239 57),(R u15 Z2392 15),Z3943,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1338,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R Z4116 u42 42) u106 106)⟩,⟨(R u12 Z470 12),Z1557,Z2811,(R u12 Z470 12)⟩,⟨Z929,(R u100 Z1854 100),(R u57 Z3012 57),Z929⟩,⟨(R u21 Z1133 21),(R u121 Z2102 121),Z3496,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1390 u123 123),(R (R (R Z2562 u52 52) u58 58) u178 178),(R u1 Z103 1)⟩,⟨(R u12 Z521 12),Z1586,Z2850,(R u12 Z521 12)⟩,⟨Z970,(R u37 Z1908 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z970⟩,⟨Z1187,(R u100 Z2254 100),Z3610,Z1187⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1475 85),(R (R Z2619 u52 52) u179 179),(R u100 Z177 100)⟩,⟨Z719,Z1646,Z2908,Z719⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z3298,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1217,(R Z2351 u42 42),Z3816,Z1217⟩⟩,⟨⟨Z404,(R u62 Z1516 62),(R u100 Z2692 100),Z404⟩,⟨Z896,Z1782,(R u121 Z2933 121),Z896⟩,⟨(R u21 Z1077 21),(R Z2034 u36 36),Z3328,(R u21 Z1077 21)⟩,⟨(R u57 Z1251 57),(R u15 Z2401 15),Z3960,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1353,Z2480,Z4124⟩,⟨Z491,(R u15 Z1561 15),Z2815,Z491⟩,⟨Z936,(R u100 Z1868 100),Z3105,Z936⟩,⟨(R u21 Z1143 21),Z2170,Z3517,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1421,Z2588,(R u65 Z118 65)⟩,⟨Z532,Z1606,(R Z2858 u117 117),Z532⟩,⟨Z982,(R u101 Z1932 101),Z3211,Z982⟩,⟨Z1193,(R u37 Z2290 37),Z3641,Z1193⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1490 85),(R Z2644 u123 123),(R u100 Z186 100)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1654,(R u57 Z2919 57),(R (R (R u15 Z746 15) u16 16) u143 143)⟩,⟨Z1039,(R u37 Z1972 37),(R (R Z3311 u124 124) u126 126),Z1039⟩,⟨Z1223,Z2382,Z3825,Z1223⟩⟩,⟨⟨(R u1 Z411 1),Z1521,(R u62 Z2767 62),(R u1 Z411 1)⟩,⟨Z901,(R u100 Z1796 100),(R u121 Z2941 121),Z901⟩,⟨(R u21 Z1083 21),Z2046,Z3382,(R u21 Z1083 21)⟩,⟨(R u121 Z1277 121),Z2413,Z4033,(R u121 Z1277 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2430 u79 79),Z4057⟩,⟨(R u65 Z443 65),Z1538,(R Z2776 u53 53),(R u65 Z443 65)⟩,⟨Z920,Z1808,(R (R (R Z2998 u106 106) u124 124) u126 126),Z920⟩,⟨(R u85 Z1109 85),Z2053,Z3415,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1365 u28 28) u155 155),Z2486,Z4137⟩,⟨(R u15 (R u12 Z513 12) 15),(R u15 Z1570 15),(R Z2832 u53 53),(R u15 (R u12 Z513 12) 15)⟩,⟨Z954,(R u101 Z1889 101),(R u57 Z3118 57),Z954⟩,⟨(R u85 Z1159 85),(R (R Z2195 u44 44) u171 171),Z3545,(R u85 Z1159 85)⟩⟩,⟨⟨Z141,(R (R Z1444 u76 76) u124 124),Z2593,Z141⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140)⟩,⟨Z990,(R u101 Z1939 101),(R (R Z3236 u64 64) u191 191),Z990⟩,⟨Z1201,Z2329,Z3665,Z1201⟩⟩,⟨⟨(R u15 Z309 15),(R u62 Z1504 62),Z2677,(R u15 Z309 15)⟩,⟨Z818,(R (R (R Z1734 u33 33) u36 36) u42 42),(R u57 Z2925 57),Z818⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),Z3319,(R u21 Z1050 21)⟩,⟨Z1228,(R u15 Z2389 15),Z3908,Z1228⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1335,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4078⟩,⟨Z459,Z1553,(R (R Z2803 u117 117) u126 126),Z459⟩,⟨Z925,(R u100 Z1846 100),(R u60 (R u57 Z3003 57) 60),Z925⟩,⟨(R u21 Z1130 21),Z2057,Z3488,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1373,(R u121 Z2516 121),Z4153⟩,⟨(R u15 (R u12 Z518 12) 15),Z1580,Z2840,(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z962 u17 17),Z1905,(R (R Z3155 u117 117) u126 126),(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),(R Z2220 u123 123),Z3598,(R u85 Z1170 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u21 Z1455 21),(R (R Z2615 u52 52) u179 179),(R u12 Z155 12)⟩,⟨(R Z643 u5 5),Z1638,Z2888,(R Z643 u5 5)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1958,(R Z3260 u123 123),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1213,Z2344,Z3742,Z1213⟩⟩,⟨⟨(R (R Z375 u16 16) u136 136),(R u62 Z1513 62),(R u100 Z2685 100),(R (R Z375 u16 16) u136 136)⟩,⟨(R (R Z825 u76 76) u79 79),Z1757,(R (R (R u57 Z2929 57) u58 58) u185 185),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1066 85),Z2020,Z3324,(R u85 Z1066 85)⟩,⟨(R u57 Z1242 57),(R u15 Z2395 15),(R (R Z3950 u42 42) u106 106),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1339,Z2462,(R (R Z4117 u42 42) u106 106)⟩,⟨(R u12 Z471 12),Z1558,Z2812,(R u12 Z471 12)⟩,⟨(R Z930 u81 81),(R u100 Z1865 100),(R u57 Z3013 57),(R Z930 u81 81)⟩,⟨(R u21 Z1140 21),(R u121 Z2106 121),Z3500,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1391 u123 123),(R (R (R Z2563 u52 52) u58 58) u178 178),(R u1 Z104 1)⟩,⟨(R u12 Z522 12),Z1588,(R Z2853 u117 117),(R u12 Z522 12)⟩,⟨Z971,(R u37 Z1910 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z971⟩,⟨Z1188,(R u37 Z2278 37),Z3613,Z1188⟩⟩,⟨⟨Z179,(R u85 Z1478 85),Z2639,Z179⟩,⟨Z723,Z1649,Z2909,Z723⟩,⟨Z1036,(R u37 Z1962 37),Z3299,Z1036⟩,⟨Z1219,Z2359,Z3818,Z1219⟩⟩,⟨⟨Z405,(R u62 Z1518 62),(R Z2695 u124 124),Z405⟩,⟨Z897,Z1785,(R u121 Z2934 121),Z897⟩,⟨(R u21 Z1078 21),(R u100 Z2042 100),Z3351,(R u21 Z1078 21)⟩,⟨(R u121 Z1265 121),(R u15 Z2402 15),(R (R Z4023 u42 42) u106 106),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1358,Z2482,Z4125⟩,⟨Z502,Z1562,Z2823,Z502⟩,⟨Z941,(R u100 Z1869 100),(R u62 (R u57 Z3106 57) 62),Z941⟩,⟨(R u21 Z1144 21),(R (R Z2191 u44 44) u171 171),Z3519,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1422,Z2589,(R u65 Z125 65)⟩,⟨Z554,Z1608,Z2859,Z554⟩,⟨(R Z983 u81 81),(R u101 Z1934 101),(R (R Z3232 u64 64) u191 191),(R Z983 u81 81)⟩,⟨Z1195,(R Z2299 u173 173),Z3645,Z1195⟩⟩,⟨⟨(R Z272 u5 5),(R u85 Z1493 85),(R Z2645 u123 123),(R Z272 u5 5)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1655,(R u57 Z2921 57),(R (R (R u15 Z747 15) u16 16) u143 143)⟩,⟨Z1040,(R u101 Z1985 101),(R (R Z3312 u124 124) u126 126),Z1040⟩,⟨Z1224,Z2383,Z3854,Z1224⟩⟩,⟨⟨(R u1 Z414 1),Z1527,(R u62 Z2768 62),(R u1 Z414 1)⟩,⟨Z903,(R u100 Z1797 100),(R u121 Z2943 121),Z903⟩,⟨(R u21 Z1085 21),(R u100 Z2048 100),Z3385,(R u21 Z1085 21)⟩,⟨Z1288,Z2414,(R (R Z4039 u42 42) u106 106),Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2434 u79 79),(R (R Z4068 u42 42) u106 106)⟩,⟨(R u65 Z447 65),Z1540,Z2791,(R u65 Z447 65)⟩,⟨Z921,Z1811,(R u60 (R u57 Z3000 57) 60),Z921⟩,⟨(R u85 Z1111 85),(R u100 Z2054 100),Z3417,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1366 u28 28) u155 155),Z2487,Z4140⟩,⟨(R u12 Z515 12),(R u15 Z1572 15),Z2837,(R u12 Z515 12)⟩,⟨Z956,(R u101 Z1891 101),(R u121 Z3143 121),Z956⟩,⟨(R u85 Z1166 85),Z2214,Z3546,(R u85 Z1166 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1445 u76 76) u124 124),Z2594,(R u12 Z146 12)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140)⟩,⟨Z992,(R u101 Z1940 101),Z3252,Z992⟩,⟨Z1202,(R u62 Z2332 62),Z3668,Z1202⟩⟩,⟨⟨(R Z323 u5 5),(R u62 Z1507 62),(R u100 Z2679 100),(R Z323 u5 5)⟩,⟨Z819,(R u100 Z1750 100),(R u57 Z2926 57),Z819⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2009,Z3321,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1231,Z2390,Z3911,Z1231⟩⟩⟩,⟨⟨⟨Z35,Z1336,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),(R (R Z4114 u42 42) u106 106)⟩,⟨(R u12 Z460 12),Z1554,(R (R Z2804 u117 117) u126 126),(R u12 Z460 12)⟩,⟨Z926,(R u100 Z1847 100),(R u57 Z3010 57),Z926⟩,⟨(R u21 Z1131 21),(R u57 Z2076 57),Z3491,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z99 1),Z1375,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4164⟩,⟨(R u15 (R u12 Z519 12) 15),Z1583,Z2841,(R u15 (R u12 Z519 12) 15)⟩,⟨Z967,(R u37 Z1906 37),(R u62 Z3167 62),Z967⟩,⟨(R u85 Z1171 85),(R Z2221 u123 123),Z3604,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z158 12),(R u21 Z1456 21),(R (R Z2616 u52 52) u179 179),(R u12 Z158 12)⟩,⟨Z671,Z1640,Z2906,Z671⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1959 37),(R Z3262 u123 123),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1215,(R u62 Z2345 62),Z3756,Z1215⟩⟩,⟨⟨Z402,Z1514,Z2686,Z402⟩,⟨Z883,(R (R Z1763 u97 97) u106 106),(R u121 Z2931 121),Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2025,Z3325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u57 Z1245 57),(R u15 Z2398 15),Z3953,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1340,Z2465,(R (R Z4120 u42 42) u106 106)⟩,⟨(R u12 Z473 12),(R u15 Z1559 15),Z2813,(R u12 Z473 12)⟩,⟨(R Z931 u81 81),(R u100 Z1866 100),(R u57 Z3014 57),(R Z931 u81 81)⟩,⟨(R u21 Z1141 21),(R u121 Z2109 121),Z3501,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1392 u123 123),(R (R (R Z2565 u52 52) u58 58) u178 178),(R u65 Z116 65)⟩,⟨Z528,Z1592,(R Z2855 u117 117),Z528⟩,⟨Z979,(R u37 Z1911 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z979⟩,⟨Z1189,(R u37 Z2281 37),Z3632,Z1189⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1482 85),(R Z2641 u123 123),(R u100 Z180 100)⟩,⟨(R u15 Z743 15),Z1651,Z2910,(R u15 Z743 15)⟩,⟨Z1037,(R u37 Z1969 37),Z3300,Z1037⟩,⟨Z1221,Z2370,Z3820,Z1221⟩⟩,⟨⟨Z406,(R u62 Z1519 62),Z2753,Z406⟩,⟨Z898,(R (R Z1787 u33 33) u36 36),(R u121 Z2939 121),Z898⟩,⟨(R u21 Z1080 21),(R u100 Z2043 100),Z3353,(R u21 Z1080 21)⟩,⟨(R u121 Z1271 121),Z2409,Z4024,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1362 u28 28) u155 155),Z2483,Z4126⟩,⟨(R (R Z508 u76 76) u106 106),(R u15 Z1563 15),Z2824,(R (R Z508 u76 76) u106 106)⟩,⟨Z944,(R u100 Z1870 100),(R u62 (R u57 Z3111 57) 62),Z944⟩,⟨(R Z1154 u151 151),(R (R Z2192 u44 44) u171 171),Z3521,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z128 65),Z1425,Z2590,(R u65 Z128 65)⟩,⟨Z558,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2863,Z558⟩,⟨(R Z985 u81 81),(R u101 Z1936 101),(R (R Z3233 u64 64) u191 191),(R Z985 u81 81)⟩,⟨Z1197,(R u101 Z2310 101),Z3651,Z1197⟩⟩,⟨⟨Z284,Z1496,(R Z2646 u123 123),Z284⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1656,(R u57 Z2922 57),(R (R (R u15 Z748 15) u16 16) u143 143)⟩,⟨Z1041,(R u101 Z1986 101),(R (R Z3316 u124 124) u126 126),Z1041⟩,⟨Z1225,Z2385,Z3866,Z1225⟩⟩,⟨⟨(R u1 Z415 1),Z1529,(R u62 Z2770 62),(R u1 Z415 1)⟩,⟨(R Z904 u17 17),(R u100 Z1799 100),(R u121 Z2944 121),(R Z904 u17 17)⟩,⟨(R u85 Z1104 85),(R u100 Z2049 100),Z3386,(R u85 Z1104 85)⟩,⟨Z1305,Z2416,(R (R Z4054 u42 42) u106 106),Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
