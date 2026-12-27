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
private def s2742109 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 14966972615) (lf 3178761)) (node (lf 86321394720901) (lf 32988905898004) (lf 53332555816989) (lf 3178861)) (node (lf 1476558856) (lf 35738356211759) (lf 1062977070777794724) (lf 1925283)) (node (lf 8412526040113556504708) (lf 15503843527) (lf 62129655382064) (lf 126458199326806))) (node (node (lf 1409359877) (lf 7449600047) (lf 16174948559) (lf 3326245)) (node (lf 360314359609671688) (lf 12819292311) (lf 53332690034775) (lf 98965710602256)) (node (lf 88521223348365) (lf 106115691372719) (lf 15638257833) (lf 139649252048936)) (node (lf 127005875314855) (lf 972891882010476680) (lf 811059) (lf 16108052592))) (node (node (lf 1543577607) (lf 62125695672337) (lf 121510330671253) (lf 3277107)) (node (lf 1946329107) (lf 12685107355) (lf 123710025195735) (lf 100066027552796)) (node (lf 123156108116112) (lf 106115557171377) (lf 13429734148748914294828) (lf 123157516910646)) (node (lf 101716168319113) (lf 1925339) (lf 8255152189) (lf 101716168319113))) (node (node (lf 2751537159) (lf 132503030833297) (lf 14564384981) (lf 3293511)) (node (lf 3691175955) (lf 4094074909) (lf 9445746397716005191840) (lf 12215148598)) (node (lf 88253503491431971867082756) (lf 178125984538628) (lf 13503584176538181550126) (lf 14362894422)) (node (lf 1925293) (lf 15906480269) (lf 141304358904001) (lf 1925293)))) (node (node (node (lf 1161947396767268868) (lf 11611185293) (lf 16040714383) (lf 3260685)) (node (lf 918828891648401540) (lf 103366442524820) (lf 6510321693) (lf 3211631)) (node (lf 6107144219) (lf 69823350956079) (lf 61029808365607) (lf 17046986878)) (node (lf 30239321546759) (lf 15503777927) (lf 141303419314353) (lf 125359358771296))) (node (node (lf 2483200005) (lf 16040452239) (lf 16174948557) (lf 3162411)) (node (lf 7674638256168252850312) (lf 101717107974313) (lf 69825498701911) (lf 14228258832)) (node (lf 6375858203) (lf 35738289143856) (lf 16175145129) (lf 14228553780)) (node (lf 8486322024707295297670) (lf 1044953874766004360) (lf 2089175) (lf 8486322024707295297670))) (node (node (lf 2617434119) (lf 62126769446929) (lf 120960574849172) (lf 3326269)) (node (lf 3556941829) (lf 4362575931) (lf 140202833862863) (lf 117658213859356)) (node (lf 417827) (lf 106115288670369) (lf 1080994218401956012) (lf 131953610063926)) (node (lf 8560118005452542083208) (lf 6241787981) (lf 8188035132) (lf 8560118005452542083208))) (node (node (lf 9740061023700435124228) (lf 3691421747) (lf 6376104027) (lf 3244363)) (node (lf 712727) (lf 106115557187741) (lf 6913040483) (lf 1597603)) (node (lf 95119098552453) (lf 13758931077) (lf 140203907735759) (lf 1925315)) (node (lf 1532067) (lf 6376005711) (lf 141304291786944) (lf 1532067)))) (node (node (node (lf 1597573) (lf 15906218125) (lf 53331750412305) (lf 3178773)) (node (lf 9961593105863934074886) (lf 34638307680295) (lf 123709890977949) (lf 3342703)) (node (lf 119859250946194) (lf 8523341883) (lf 60480052543526) (lf 13087604776)) (node (lf 56628540137479) (lf 14027382921) (lf 8892402629997261095088) (lf 139653010145376))) (node (node (lf 11074084997) (lf 26941189333009) (lf 15101206673) (lf 3309867)) (node (lf 1812111379) (lf 101717040857256) (lf 8523620447) (lf 126453501706256)) (node (lf 51681207468054) (lf 4362567728) (lf 1941613) (lf 126455917625396)) (node (lf 26940786663433) (lf 1695949) (lf 1761463) (lf 26940786663433))) (node (node (lf 11208302727) (lf 106114751783081) (lf 52232641372183) (lf 3178821)) (node (lf 117110136283283) (lf 35738221977645) (lf 53332622934096) (lf 15771861020)) (node (lf 1351717) (lf 9445602264933595545760) (lf 62129856897103) (lf 117660629778496)) (node (lf 368675) (lf 7315628109) (lf 69827243532351) (lf 368675))) (node (node (lf 11342520453) (lf 3691405331) (lf 6376087579) (lf 3211601)) (node (lf 47832446984211) (lf 106115557073053) (lf 59380406698052) (lf 14362632278)) (node (lf 125905424130181) (lf 125908377182341) (lf 9372022478413690945710) (lf 15034122336)) (node (lf 3288703013) (lf 7449731143) (lf 3195139) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 3288719375) (lf 62128917192721) (lf 3178789)) (node (lf 113261375774854) (lf 34088551858198) (lf 123709890863261) (lf 85771570872336)) (node (lf 414347110381682700) (lf 8523341871) (lf 132506789404901) (lf 125355600674856)) (node (lf 100617059377319) (lf 15638143185) (lf 1007715) (lf 139653278580836))) (node (node (lf 13221666949) (lf 35737416605737) (lf 6107619411) (lf 3244337)) (node (lf 10403094675) (lf 4094124059) (lf 69825364418639) (lf 10469269532)) (node (lf 123705863938193) (lf 106115691389089) (lf 7584194637) (lf 105565330604086)) (node (lf 26391030841352) (lf 1695939) (lf 8523833435) (lf 26391030841352))) (node (node (lf 13355901063) (lf 106114751766697) (lf 51682885550102) (lf 3342661)) (node (lf 117110136283269) (lf 4362575917) (lf 123710025212065) (lf 11275624488)) (node (lf 55528894308389) (lf 1614019) (lf 69826438291535) (lf 15772155968)) (node (lf 1342104577880981538) (lf 14832738501) (lf 69827176415294) (lf 1342104577880981538))) (node (node (lf 42333143965709) (lf 33538661720085) (lf 14967070875) (lf 3277139)) (node (lf 117657878806662) (lf 1564735) (lf 59380406452260) (lf 15302156388)) (node (lf 6641602578041397330052) (lf 56630687883271) (lf 62129722499121) (lf 16107864176)) (node (lf 4094009381) (lf 4058707078566841466894) (lf 3285391) (lf 4094009381))))) (node (node (node (node (lf 155653) (lf 11879686285) (lf 16040714439) (lf 3227913)) (node (lf 95118293082253) (lf 101716973625493) (lf 6241869853) (lf 3309933)) (node (lf 180232) (lf 4362592311) (lf 127558718357668) (lf 16107044899)) (node (lf 1368103) (lf 13893165191) (lf 132507192107241) (lf 15772336214))) (node (node (lf 2483101701) (lf 11879702695) (lf 132506252353743) (lf 3211559)) (node (lf 6493974569610265067656) (lf 12282290327) (lf 69825498701915) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 140200686117047) (lf 16175145189) (lf 100067638165556)) (node (lf 127004935774343) (lf 1044949476048404616) (lf 679987) (lf 17047576702))) (node (node (lf 2617319431) (lf 35737416572945) (lf 120960776315076) (lf 3309875)) (node (lf 3556941843) (lf 1548349) (lf 140202833862875) (lf 105563585773596)) (node (lf 1335331) (lf 106115557171361) (lf 132507057823949) (lf 125356540198966)) (node (lf 6789194545579406164104) (lf 1053962173398220994) (lf 7315628093) (lf 6789194545579406164104))) (node (node (lf 1140924421) (lf 106114751733905) (lf 15101272279) (lf 3342663)) (node (lf 5838659603) (lf 4094009373) (lf 9445746397716005126304) (lf 12885426211)) (node (lf 88255274378863047984037892) (lf 178127595151364) (lf 140203907735783) (lf 15033983072)) (node (lf 1433763) (lf 8707854109071898083468) (lf 141304358772929) (lf 1433763)))) (node (node (node (lf 1106053) (lf 15906218149) (lf 8781650092566125265038) (lf 3162383)) (node (lf 918828892453707908) (lf 101167217803412) (lf 6241755165) (lf 3244399)) (node (lf 10404369013426366930962) (lf 8523358271) (lf 56631493189671) (lf 98967321215016)) (node (lf 56628540153895) (lf 118211393151111) (lf 132506789224625) (lf 126458870415456))) (node (node (lf 4630683653) (lf 8781505959783715618958) (lf 132506252353741) (lf 3195179)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 6510338135) (lf 117657408552976)) (node (lf 6375858199) (lf 4362584124) (lf 1080992019110461608) (lf 117659824472116)) (node (lf 1384489) (lf 745549) (lf 2089143) (lf 1384489))) (node (node (lf 4764917767) (lf 91882494649641645491191848) (lf 990910679573102740) (lf 3244351)) (node (lf 10182836931262867980292) (lf 33539064504349) (lf 1144036915530088654) (lf 123155772080156)) (node (lf 811043) (lf 141300197695665) (lf 1067481769849749676) (lf 139650191573046)) (node (lf 8560118009301034123400) (lf 7315529805) (lf 67077457805372) (lf 8560118009301034123400))) (node (node (lf 9731907719) (lf 3959857203) (lf 6241869907) (lf 3260747)) (node (lf 3691175943) (lf 103916399665309) (lf 1876069) (lf 1736739)) (node (lf 125905692598437) (lf 15369674949) (lf 140203907735727) (lf 16107724912)) (node (lf 1925307) (lf 7449747535) (lf 141304291655872) (lf 1925307)))) (node (node (node (lf 1204359) (lf 1433647) (lf 62128917192781) (lf 3227925)) (node (lf 113811198713999) (lf 34638307680279) (lf 121510733455517) (lf 3252619)) (node (lf 1286173) (lf 4228309039) (lf 56631426072614) (lf 14228455464)) (node (lf 88858040197222780681601030) (lf 15637995657) (lf 9445818464107209818288) (lf 126459138850916))) (node (node (lf 11074117765) (lf 62125695688745) (lf 16174948497) (lf 3326251)) (node (lf 3422724115) (lf 105565532897448) (lf 69825364451415) (lf 15771762704)) (node (lf 51681207468046) (lf 106115691421873) (lf 7584194661) (lf 15772057652)) (node (lf 26940786647049) (lf 1679555) (lf 1040507) (lf 26940786647049))) (node (node (lf 13355786375) (lf 132503030849705) (lf 51682885648454) (lf 3195205)) (node (lf 99516339626117) (lf 35738221977629) (lf 6510329948) (lf 131951865233436)) (node (lf 29140078370853) (lf 9445602264933595480224) (lf 62129856897071) (lf 123158187999296)) (node (lf 483373) (lf 3984911095072614285324) (lf 69826438225983) (lf 483373))) (node (node (lf 11342585993) (lf 3959840787) (lf 4501428942933745877018) (lf 3244369)) (node (lf 5838921751) (lf 103915996946589) (lf 59380406698020) (lf 15033172003)) (node (lf 99517413499013) (lf 8412670172895966150788) (lf 1974385) (lf 15302557796)) (node (lf 4094042157) (lf 5302181903) (lf 3227907) (lf 4094042157)))) (node (node (node (lf 1597587) (lf 7449485359) (lf 12396644407632502292496) (lf 3195173)) (node (lf 1187857) (lf 30239925518358) (lf 121510330736797) (lf 9663963152)) (node (lf 414364153013288972) (lf 96114251527134608856891438) (lf 15638257893) (lf 126455112319016)) (node (lf 96218610196615) (lf 14564335753) (lf 1007699) (lf 15772467302))) (node (node (lf 13221798021) (lf 26941055115281) (lf 5839151123) (lf 3260721)) (node (lf 10403111059) (lf 8254890043) (lf 6376054863) (lf 10940022812)) (node (lf 123708011454621) (lf 106115691323553) (lf 7584194605) (lf 13087719478)) (node (lf 26391030824968) (lf 1794255) (lf 8523833403) (lf 26391030824968))) (node (node (lf 13356032135) (lf 132503030833321) (lf 14967038103) (lf 3162439)) (node (lf 810733704834072708) (lf 4362575901) (lf 123709890896033) (lf 12080021539)) (node (lf 55528088969221) (lf 1630403) (lf 69826438291503) (lf 131954281152576)) (node (lf 1433773) (lf 15906480325) (lf 69826371108926) (lf 1433773))) (node (node (lf 42333143932933) (lf 32988906012708) (lf 122060556427418) (lf 3178845)) (node (lf 1476558856) (lf 35738356244535) (lf 130307497435301) (lf 15435874339)) (node (lf 8412526040113757855906) (lf 1468220762757849094) (lf 62129789829200) (lf 17047388286)) (node (lf 7315234853) (lf 14966989007) (lf 3293443) (lf 7315234853))))) (node (node (node (node (lf 286725) (lf 15906250925) (lf 16040845519) (lf 3293449)) (node (lf 112710479126669) (lf 846777897163456660) (lf 6510321741) (lf 3342701)) (node (lf 163848) (lf 69823350956087) (lf 129757741613220) (lf 16107462768)) (node (lf 30239724216359) (lf 15503909063) (lf 141303419363561) (lf 131955757547606))) (node (node (lf 4630585349) (lf 12819226791) (lf 123709085573265) (lf 3227943)) (node (lf 7674566190327676371080) (lf 855785096552431766) (lf 6510338139) (lf 105562780467216)) (node (lf 8117288054694580748428) (lf 140200686117039) (lf 132506789388457) (lf 105565196386356)) (node (lf 100617059360903) (lf 1044953874094915720) (lf 67076786634802) (lf 139654083887216))) (node (node (lf 4764803079) (lf 62126769446953) (lf 120960776315028) (lf 3178813)) (node (lf 1946329093) (lf 35738222026805) (lf 123710025162959) (lf 13087506460)) (node (lf 303139) (lf 106115557105825) (lf 132507057823917) (lf 126456051843126)) (node (lf 8560118009301034123428) (lf 1679437) (lf 8188166236) (lf 8560118009301034123428))) (node (node (lf 2751537157) (lf 132504104607913) (lf 15101272277) (lf 3162443)) (node (lf 188423) (lf 95507501207548606221221916) (lf 9445746397715736690848) (lf 12886237248)) (node (lf 88255274414894044026257412) (lf 14295867589) (lf 132507192058063) (lf 15302418532)) (node (lf 1532079) (lf 1695823) (lf 141303419248833) (lf 1532079)))) (node (node (node (lf 1204357) (lf 12684992653) (lf 1712209) (lf 3244303)) (node (lf 1171471) (lf 103366241058964) (lf 12839366271999406604316) (lf 3285391)) (node (lf 102265051635858) (lf 4228341815) (lf 61029808136231) (lf 100066832859176)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 9445818464107210014928) (lf 15772418144))) (node (node (lf 4630814725) (lf 1450033) (lf 123709085556881) (lf 3244331)) (node (lf 1204243) (lf 106115288703145) (lf 69825498701903) (lf 123154966773776)) (node (lf 34086605471758) (lf 35738289143856) (lf 1941739) (lf 123157382692916)) (node (lf 26940786663461) (lf 745551) (lf 1892567) (lf 26940786663461))) (node (node (lf 4765048839) (lf 91882494582086001678942224) (lf 1761367) (lf 3277119)) (node (lf 99516339626131) (lf 4094124085) (lf 1843297) (lf 125354795368476)) (node (lf 1351843) (lf 7121298999747529801888) (lf 1957999) (lf 13087801408)) (node (lf 8560118009301034107016) (lf 6241755205) (lf 7248511036) (lf 8560118009301034107016))) (node (node (lf 11342520455) (lf 3557187603) (lf 8255152219) (lf 3293515)) (node (lf 5838659591) (lf 106115557138605) (lf 59930162520101) (lf 1736867)) (node (lf 99517145063557) (lf 14295801989) (lf 132507191861423) (lf 17047249022)) (node (lf 1053944579064430754) (lf 5436465167) (lf 3162371) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 3288719399) (lf 53331750395921) (lf 3277077)) (node (lf 113811198697607) (lf 34638307581975) (lf 123709890928845) (lf 3187075)) (node (lf 51129237020685) (lf 69823216672815) (lf 60480052314150) (lf 117659019165736)) (node (lf 88859811084653856798556166) (lf 14027366537) (lf 9445818464106941382832) (lf 15772450916))) (node (node (lf 13221601413) (lf 62126769446959) (lf 132506252353681) (lf 3178801)) (node (lf 5570207763) (lf 4228358203) (lf 6376087639) (lf 131951059927056)) (node (lf 51681207435278) (lf 106115691421857) (lf 62129722662989) (lf 131953475846196)) (node (lf 26391030841380) (lf 1794253) (lf 1007707) (lf 26391030841380))) (node (node (lf 10134610055) (lf 106114751783057) (lf 51682885648406) (lf 3227973)) (node (lf 117108525670533) (lf 4362575925) (lf 6510329936) (lf 139648446742556)) (node (lf 55528357437477) (lf 9445602264933327044768) (lf 69826572574799) (lf 125357211287616)) (node (lf 385059) (lf 14832771277) (lf 69827176546398) (lf 385059))) (node (node (lf 756683911430455428) (lf 92484965266054652776169490) (lf 14967087323) (lf 3293521)) (node (lf 47832446984199) (lf 864795044787617948) (lf 55531914428452) (lf 15033720928)) (node (lf 125906229502117) (lf 1630279) (lf 62129856946225) (lf 15436775526)) (node (lf 3288702989) (lf 7449862223) (lf 3252619) (lf 3288702989)))) (node (node (node (lf 873787397950718084) (lf 4228243495) (lf 12396716465226540220432) (lf 3227941)) (node (lf 44531361898505) (lf 34088551759894) (lf 1008927827197264028) (lf 10939924496)) (node (lf 88521223397525) (lf 106115691405495) (lf 16175145191) (lf 15771959336)) (node (lf 127005338443943) (lf 15638143113) (lf 1007667) (lf 131956831289446))) (node (node (lf 7231862348606289805445) (lf 62125695672361) (lf 1522266157846519826) (lf 3309873)) (node (lf 84672462880915) (lf 4228341811) (lf 8523604055) (lf 92369446043676)) (node (lf 123708011454609) (lf 141300197744817) (lf 7315693645) (lf 14228570166)) (node (lf 97318121808009) (lf 1925327) (lf 8255283293) (lf 97318121808009))) (node (node (lf 1122313) (lf 106114751766673) (lf 999917878962077846) (lf 3211591)) (node (lf 1237015) (lf 33538661785629) (lf 9445746397716005191888) (lf 12080930868)) (node (lf 55528894341157) (lf 1613893) (lf 13503521126143398363182) (lf 139650862661696)) (node (lf 1417379) (lf 13758931085) (lf 1153061708313116862) (lf 1417379))) (node (node (lf 9887797121270329483268) (lf 32988906012692) (lf 1810525) (lf 3277149)) (node (lf 1476558856) (lf 4362592315) (lf 129757943210180) (lf 15436374118)) (node (lf 8412490009117514285188) (lf 1468229558850871302) (lf 62129789829168) (lf 123159664394326)) (node (lf 7315365933) (lf 16040730831) (lf 3326211) (lf 7315365933))))) (node (node (node (node (lf 286727) (lf 12684992677) (lf 14966972559) (lf 3195149)) (node (lf 112710479093893) (lf 103366442524836) (lf 53332555702301) (lf 3162479)) (node (lf 3959660571) (lf 4362592303) (lf 1892455) (lf 17046683683)) (node (lf 56628003282983) (lf 14430036103) (lf 132507057660081) (lf 139652339056726))) (node (node (lf 1409392645) (lf 16040452263) (lf 15101206733) (lf 3309863)) (node (lf 7674638247921714299016) (lf 106115288719541) (lf 53332690001999) (lf 13087408144)) (node (lf 8117414157133615890572) (lf 1581121) (lf 15638241449) (lf 13087703092)) (node (lf 8486285992611741450374) (lf 1044953874766020744) (lf 2089191) (lf 8486285992611741450374))) (node (node (lf 1543626759) (lf 62125695639569) (lf 118761551593620) (lf 3195197)) (node (lf 3557007381) (lf 35738222026781) (lf 140202833862871) (lf 14228357148)) (node (lf 319523) (lf 141300197728433) (lf 132507057627309) (lf 15772074038)) (node (lf 8560081976655523119240) (lf 5436448837) (lf 8188166204) (lf 8560081976655523119240))) (node (node (lf 2751602697) (lf 132504104607889) (lf 1794139) (lf 3195211)) (node (lf 450583) (lf 106115557187765) (lf 9445746396616225063072) (lf 1597475)) (node (lf 99517413531813) (lf 15369609413) (lf 132507192058031) (lf 15436636262)) (node (lf 1925295) (lf 5436465223) (lf 141304291786976) (lf 1925295)))) (node (node (node (lf 1335429) (lf 15906349229) (lf 62128917192783) (lf 3260687)) (node (lf 5301739535) (lf 1499191) (lf 123709890978005) (lf 3309935)) (node (lf 119859250954395) (lf 69823216705591) (lf 60480052543558) (lf 105564391079976)) (node (lf 56628540203047) (lf 15638077639) (lf 9445818464107210014896) (lf 131956428636256))) (node (node (lf 10000343173) (lf 35737416622121) (lf 16175079633) (lf 3260715)) (node (lf 1543675923) (lf 105565532897460) (lf 6510338127) (lf 125353990062096)) (node (lf 51678791516174) (lf 4362584112) (lf 1958123) (lf 125356405981236)) (node (lf 22542605918217) (lf 181425459019852) (lf 1892535) (lf 22542605918217))) (node (node (lf 10134560903) (lf 91882494649641645491191824) (lf 52232641470535) (lf 3350935)) (node (lf 117108525670547) (lf 4094124061) (lf 53332690051153) (lf 126454307012636)) (node (lf 1368227) (lf 9445602264933595545776) (lf 69826572574823) (lf 14228652096)) (node (lf 385069) (lf 7315497029) (lf 2089087) (lf 385069))) (node (node (lf 9731907717) (lf 3959873587) (lf 8255168603) (lf 3342667)) (node (lf 5838921751) (lf 106115557138589) (lf 59930162274341) (lf 14362001443)) (node (lf 125906229469349) (lf 15369543813) (lf 140203773255855) (lf 14363033686)) (node (lf 1417261) (lf 6375989319) (lf 3187075) (lf 1417261)))) (node (node (node (lf 1597575) (lf 4228259887) (lf 62127843418129) (lf 3277083)) (node (lf 95667176464518) (lf 34088551858214) (lf 123709890928797) (lf 3219847)) (node (lf 51131384569877) (lf 8523341879) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 88859811120685952352403462) (lf 14564237449) (lf 9445818463007429755056) (lf 131956697071716))) (node (node (lf 11074183301) (lf 62125695688721) (lf 8855446076609906966672) (lf 3211569)) (node (lf 10134659219) (lf 4094124083) (lf 8523604059) (lf 139647641436176)) (node (lf 106113677893777) (lf 106115691389105) (lf 62129722662957) (lf 139650057355316)) (node (lf 22542538801160) (lf 1925325) (lf 1007675) (lf 22542538801160))) (node (node (lf 11208417415) (lf 132504104607919) (lf 47834259308566) (lf 3293509)) (node (lf 117110136348821) (lf 35738221912093) (lf 6510313552) (lf 11274616867)) (node (lf 29139809902597) (lf 9445602263833815416992) (lf 69826572574767) (lf 126456722931776)) (node (lf 483375) (lf 15906513101) (lf 69827176546366) (lf 483375))) (node (node (lf 1155085) (lf 1482805) (lf 14832853147) (lf 3342673)) (node (lf 100065692762246) (lf 851282596235411612) (lf 486444291670442020) (lf 15301640227)) (node (lf 125906229436549) (lf 56630687948871) (lf 62129856716849) (lf 1925332)) (node (lf 7315267629) (lf 7449731087) (lf 3260675) (lf 7315267629)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 15101206735) (lf 3309861)) (node (lf 360297316978098184) (lf 105015642742935) (lf 1826911) (lf 92368640737296)) (node (lf 103914654638235) (lf 140200686117051) (lf 132506789404841) (lf 131952670539816)) (node (lf 100616656707719) (lf 1044953874766020804) (lf 811091) (lf 139653412798566))) (node (node (lf 1105927) (lf 62126769446957) (lf 121510599237781) (lf 3227955)) (node (lf 1220629) (lf 8254906427) (lf 8523604047) (lf 98966515908636)) (node (lf 105563922071696) (lf 141300197744801) (lf 7315693613) (lf 117659958689846)) (node (lf 128104984289445) (lf 1794243) (lf 8255283261) (lf 128104984289445))) (node (node (lf 1140924423) (lf 132504104607917) (lf 123709622509781) (lf 3227975)) (node (lf 188435) (lf 4094074925) (lf 8302034753247350751392) (lf 12214255651)) (node (lf 55528894275589) (lf 55530505150469) (lf 13503584177088541343790) (lf 1736899)) (node (lf 1532077) (lf 15906611405) (lf 141304358904033) (lf 1532077))) (node (node (lf 9887797121271134789636) (lf 29140413874196) (lf 6510321755) (lf 3318163)) (node (lf 180244) (lf 69823350956091) (lf 129757943210148) (lf 1925155)) (node (lf 8412526037914533249156) (lf 14430101703) (lf 62129789599792) (lf 125358687682646)) (node (lf 3984766962290204639244) (lf 14027448463) (lf 3350935) (lf 3984766962290204639244))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17623d3c3030655 0x1eae18b87a98b66 0x1eb610382090245 0xc7e18f832503d9) (w 0xe8a3d7c59b0bb1 0x178c27347b18a42 0x2261ee80888f67 0xa6a3dac4ab08b1)) (q (w 0x1eaa3dbc5130b42 0x121426947b98962 0x1ef607780fe8f77 0x1efe08e80b90219) (w 0x11523e0c59d0531 0x9a414c47c38b46 0x17223e3c0f30f8b 0x70414447c98b66))) (q (q (w 0x3cc22b41c1851a 0x13141bf845c8f97 0x3641b684468f9b 0x1f46063827c8f9f) (w 0x143a3dac0e90f69 0x1a5c33347d389d2 0x1f5e2d985d48fab 0x17523ecc26904fd)) (q (w 0x1f7622987db8b36 0x175a3efc3650885 0x1e540f647e18b66 0x1f8e0a6816702de) (w 0x7b22fcc5f90c1d 0x843ec460f84b2 0xd9422547e58046 0x18c433f866c8fcf)))) (q (q (q (w 0xa223f4c1d9075e 0xfdc3ee47eb81a2 0x17fc31943f787e6 0x168427a463383b2) (w 0x1fb60cc82a48fbb 0x17623f7c4e909e9 0x18c40ec47f18b72 0x1fce2a785da8c63)) (q (w 0x15c23fac47709c1 0x17942ca47f78806 0x1fee1ed858c8ff3 0x1ff6274854f0a1d) (w 0x72a3d7c7af08a9 0x17223ffc52904ca 0x564140480185c2 0x103402e83a89007))) (q (q (w 0x201e1248330900b 0x1a22404c36b0a05 0x15743eac3af0faa 0x2036185832e9017) (w 0x18b4407c6930be5 0x82c2a448118012 0x1122409c4fd0a06 0x203c334481588fa)) (q (w 0x9ea407c3af0012 0x1a4c334481784d2 0x206e2cc84f29033 0xa5a40ec4a908a5) (w 0x56427a481f84d2 0x208e25884d49043 0x6d22fec5ff0bf9 0x16cc2e245ff82b2))))) (q (q (q (q (w 0x209e18e8350904b 0x20a63a185330e91 0x152c2ca82050b19 0xb54198482b8b1a) (w 0x20be29d85c6905b 0x1352418c0e90205 0x103426b48338832 0x17d42f98008906b)) (q (w 0x16541eb854a8be7 0xb0c2e445f58b1e 0x20e60338102906f 0x3fa41dc2d50b91) (w 0xf3c2e2483d81ba 0x2106116832e907f 0x9f2408c81103b1 0x20ee41d82d50b3a))) (q (q (w 0xa5a316c62d03b1 0x166427848438b42 0x19a633483ae908b 0x7b2423c2e703d9) (w 0x412175c2f305d6 0x81c14442f380ba 0x212e073829c9093 0x22426c59d0bb1)) (q (w 0x212a2f6c5ef0bda 0x19c35545ef862e 0x21460758102909f 0xa72429c0bf01fd) (w 0x168c14d48558606 0xdc4281485788ae 0x216629985c486e3 0x172242dc0c90209)))) (q (q (q (w 0x217e13e885d8b3a 0x218613e80bf0891 0x218e38a84a90e41 0x219629d82df0b8d) (w 0x211a433c2430661 0x155c2ea484785da 0x140c1ed84fe90d3 0x21ae1ae844a87b7)) (q (w 0x1762436c2db0661 0x13ca437c4bd0616 0x21ce13f88718b42 0x21d622b859f0a1d) (w 0xd541a88255108d 0xd5c12e831e84ab 0x153c2ea425d86a2 0x41c08487e890ef))) (q (q (w 0x3400580f8820f 0xba417881ec90f3 0x21ee274851085d3 0xa1a329c6970ca5) (w 0xa1243ec1df02fa 0x156c3f4487f82a2 0x167c28948818ab2 0x22162a7887a9107)) (q (w 0x1eaa443c54f0a21 0x95c1aa4889897a 0xd5c19082e89117 0xba4413488d86aa) (w 0x223412f825703da 0x223e21384e6904f 0x172e171853f0b95 0x224621184c509c9)))))) (q (q (q (q (q (w 0x13e2449c5330b8d 0x97c0f648958a66 0xd441ab831d0642 0x220e4418456912f) (w 0x1ea244cc47d0f91 0xc4142489b897a 0x2fc142489d805e 0x228624f87a8913f)) (q (w 0x1652451c54f0fad 0x22452c523085e 0x130422e45fd8bfa 0x22a612b8846914f) (w 0xd5c1aa8321108d 0x22b60f282f49157 0xa2a457c1770515 0xbe415248499092))) (q (q (w 0x153c2be48b18306 0x21fe161887e9167 0x144a45ac033024d 0x16cc43748b789d2) (w 0x111c1b5817c90df 0x91c3bc48b98516 0x79417b48bb8d52 0xdd41d041e583b6)) (q (w 0x22f616d86c085ef 0x195245fc2db0d9d 0x225a40cc3af1032 0xd5a44bc8ab1152) (w 0x5f2454c2ed04be 0x222455c0330412 0x5344554089806a 0x15c629785709157)))) (q (q (q (w 0xdca1c6c35b0719 0x118c3e6437386b2 0x6a60a781a88f9b 0x15220d3c14f034d) (w 0x14b42a545498a5a 0x5f60a6817c8a97 0x5fa0bcc14d02f1 0x5340c0417f829a)) (q (w 0x5ee0a6817a8303 0x64a3fbc52f0fed 0x51c0cb4193828e 0x6560a38194832f) (w 0x58213ac14904e9 0x5140b14161828a 0x5960a2816482c7 0x21f2460c0f310a9))) (q (q (w 0x12e41fb487d83d2 0x230e24484d287ef 0x222fdc5fb0011 0x17dc00445f18be2) (w 0x17de31481d88013 0x762314c62b03b1 0x18fc13a41d98c5e 0x18be32082748c57)) (q (w 0xeba13ac64304e9 0x199c1d7463f8cca 0x190e33583ae8c83 0xeba332c66d075d) (w 0x19e421e43af8cde 0x182e34a860a887b 0x1a1a32dc6950cb5 0x1a542fb46678d2a))))) (q (q (q (q (w 0x18fe34a863e8bef 0x186a303c6970c0d 0x1a5c323461b8d2e 0x17c634b85f08c8f) (w 0x1902314c6970c51 0x1a4c30146418d2e 0x184e34986128c07 0x189230ec6930c39)) (q (w 0x1a4c32a46258d26 0x197e349865e8cab 0x1822315c6930c55 0x1a3431d46098d1a) (w 0x2634680088c77 0x190a0ecc68d03b1 0x19fc30246438d1a 0x195e33f86568c0b))) (q (q (w 0x19d2330c67f0cc1 0x19fc2fd466b8cfe 0x199633f86648bf7 0x1922310c64f0c41) (w 0x1da400e46498c9e 0xee61dc801c8c9f 0x721acc3590039 0xd6c00e466d8dce)) (q (w 0xece1d9801c86b7 0x721dfc3bf0039 0x1d9400e466f8e22 0x19e63af801c8ceb) (w 0x7233fc74d0039 0x1dac00e46878eda 0x1a4e3b0801c8d1b 0x7234ac73b0039)))) (q (q (q (w 0x1d8c00e46978ece 0x1c46393801c8dcf 0x72353c6a70039 0x6c1e1401d8d8a) (w 0x1b1637483c28037 0xf0a008c0110785 0x1c043624017802e 0x193e380864e8787)) (q (w 0x19ba336c1430cd9 0x1be433a466f8db2 0x19e637686788ceb 0x1a1a33fc6e50cfd) (w 0x1c1434646878e12 0x1a4e37886928d1b 0x1a5a34ac6e10d29 0x1bd437346978dfa))) (q (q (w 0x1b9e36e87108d8b 0x7234ec69d0d4d 0x168413f401d8d76 0x1ba60ac88728d4f) (w 0x9ea380c15909f1 0x2042388c1590fba 0x9f40ab826d04d6 0xdac1d441578502)) (q (w 0xa62393c42f0a46 0x5a39dc30301e6 0x9f23a6c4c30992 0xc2c195475f84d2) (w 0x10bc29483a68ec3 0x7dc1e787e88ec7 0x19923b2c4f309ea 0x1cc23b3c4bb096a))))))) (q (q (q (q (q (q (w 0xa2a3b4c7350a9e 0xb6c35f476b82da 0x108c26e476d85aa 0xb6c3d347dd8992) (w 0x91c03381ba90e7 0x231e0ac827a918b 0x231a464c35d0891 0xcc2465c8930b3a)) (q (w 0xdc14348cd8586 0xd8243ec87d119f 0x18fc0ad88d18ca2 0x13cc2cc85c491a7) (w 0x235e20984d691ab 0x204246cc2b50fd1 0xa2246dc187031a 0x174055487d90fa))) (q (q (w 0x237e07085f291bb 0xd32470c4b109a5 0x39c14c48e385f2 0x239e07380fe91cb) (w 0xeba3f8c4a30fe1 0x11ca474c40f0826 0x33433c48eb8b72 0x23b62dc85d4819b)) (q (w 0x23be08081b10539 0x15dc47484a311d9 0x175c2dd863291db 0x23c63f8857711d2) (w 0x21ea479c0c50209 0x129426948f58316 0x40c14a81b891ef 0x23ee137881091f3)))) (q (q (q (w 0x23f60db829702b6 0x62c47fc5ad0ee9 0x23f40d984f29203 0xa5c07580e10b42) (w 0x1dcc2ba8901053a 0x23f611e82330dd6 0x203246ec8dd0205 0x9141984901848a)) (q (w 0x51c0a281b49207 0x241e07585fc920b 0x384484c2710531 0x243606f80fe9217) (w 0xa1a487c3f5075d 0x168c14c4911854e 0x245600486149227 0x242c01480cb01d6))) (q (q (w 0x23e408281030376 0x245e100817c91f3 0x40a48cc3dd0115 0x56c1b0491b81ce) (w 0x46248ec4f109e6 0xc0c19741198182 0x38406080fe923f 0x248e0c585129243)) (q (w 0x17ea492c0d70889 0x62414d49278182 0x4400b86869253 0x1bc055492b8f46) (w 0xc442ec492d8102 0x40a497c5bb0962 0x1e62498c06101ca 0x13cc37b493389e6))))) (q (q (q (q (w 0x237a49ac1450296 0x24de14d88df81d6 0xa4c13880cb0201 0x184c0db815b126e) (w 0x175415f86328527 0x13542bb88ed11e2 0x2fc40a45778962 0x40c06289068c27)) (q (w 0x13c240ac1051242 0x24d42bb48ed8a66 0x8f411988230af2 0x23c62d988928aef) (w 0x23a2483c64505c9 0x135c2da82bb0c66 0x1dea49bc5cd0b8a 0x15de2bb873d0b56))) (q (q (w 0xa5a49cc4af09a9 0x6cc0d6862d0526 0x16742cc85b709e6 0x23f41fa88d88527) (w 0x8f411984d50af6 0xac2f948d98dd6 0x6c40c484f9020a 0xad44858297035a)) (q (w 0x23a4334863304de 0xa4c44988d9081e 0x24dc242847f0912 0x15dc3b986eb0a66) (w 0x6b611e823304ee 0xebc2bf83f509a9 0x206448e429391d2 0x23fa2bbc5990b6a)))) (q (q (q (w 0x18fc328891d09d2 0x104c2bb85c508fe 0x1dcc2998581081e 0x13a40cb41ad835a) (w 0x2fc07388ee9033 0x118422248d9888a 0x1b0247ec0d711df 0x1b0a49dc8fd0b62)) (q (w 0x122449d493d91fa 0x14cc49a893708fa 0x1b3a49dc233047a 0x247427488fd0b5a) (w 0x15ec1fa863f0ca2 0x122423f848509aa 0x14cc49a893708fa 0x236249fc233047a))) (q (q (w 0x18cc44982b508c2 0x8f411988e90aee 0x24ec49f840f0a66 0x24dc23e848508fe) (w 0x8f41198533126a 0x24dc2bc84d691b3 0x111406b86cc8af3 0x15e449dc47d0912)) (q (w 0x8f446c86f708c2 0xd8246cc1ad0466 0x6ec27c893f80ca 0x250e15a87a89283) (w 0xb924a2c5610c66 0x25140eb8221065e 0x2474274894102aa 0x190432486510d12)))))) (q (q (q (q (q (w 0x122426782930c7e 0x15dc44985c508fe 0x16042be840f0826 0x242a2bbc9050a66) (w 0x18431985fd061a 0x129447c829300ca 0x241413b85b10e86 0x192626b841309a6)) (q (w 0xa4e31984a50525 0x39c0c283130539 0xcba47cc5b10e86 0x23e4324491d860e) (w 0x23e62db85c88c93 0x24141494945859e 0x135c29d841309a6 0x17ec30f4293928a))) (q (q (w 0x6e4032806102ca 0x24144908185036a 0x24dc1498648928f 0xa4e13b8577120a) (w 0x17142d985a90f31 0x251c14949378a76 0x16c43a189370c92 0x24ec13b88d90aee)) (q (w 0x6b446c857708c2 0x22ac14641ad84ee 0x35c1778137024e 0x11f4244876f0d92) (w 0x8f435587510af2 0x6ac12382450466 0x6b43bf85770dde 0x61c28841ad84ee)))) (q (q (q (w 0x86c2eb42938aa6 0x86c2ed4577842e 0x15342c94579842e 0x203e072880e8c93) (w 0x19c246cc0bf0209 0x1240db49378c82 0x107249dc0610206 0x15742ea4947926e)) (q (w 0x93c2fb86349293 0x253601584f89297 0x19624a7c4a5128d 0xac4a8c3610bfa) (w 0x2556153828892a7 0x255e08181b10535 0x255a4acc02b0209 0x18ac316495b81ce))) (q (q (w 0x15742eb495d857a 0x25862d0851292bf 0xa724b1c4a5101d 0x6da4b2c217042a) (w 0x17324b3c147028a 0x25ae29f896983e6 0xb924b6c2c911f1 0x191c2f8807d0232)) (q (w 0x18420e86710c0e 0xfa44a7407d80ca 0x21142e2411989ae 0x464303c53d078e) (w 0x2454065411989ae 0x6dc40c84f48c8f 0x1994407862702b6 0x39c072895312ce))))) (q (q (q (q (w 0x40c4b380af094a 0x4640338231020a 0x6b426b83e90c0e 0x12c289411989a6) (w 0x86c10a887a8097 0x245627484f29033 0x259e1f783f50a1d 0x25624b7c65906c1)) (q (w 0x124025495980ca 0x56c01584f48097 0xf1e1e3836092e3 0x13c24b9c5630b29) (w 0x42c099497589d2 0x25360ad894c8217 0x2424bbc637049d 0x74c18d813507da))) (q (q (w 0x192c3068639049e 0x93c0e9831a8c1b 0x182c2fc86350c9a 0x4c409783ed0122) (w 0x19430685f30162 0x246498810301fe 0x4c61d683ab0839 0xc6e1e683d109f1)) (q (w 0x190417f868912bd 0x13cc48a85990fd2 0x16ec2ec43ab8636 0x39432343ad85fe) (w 0x17e649e874e8b77 0x1684138895309e9 0xc6c49d895701fe 0x12a306c0e70c17)))) (q (q (q (w 0xae4099464b89d2 0x17cc31682fd0656 0x10cc1d141339262 0x193606f81328573) (w 0x27c26784111291 0x182431d807f049e 0x192c30886150cce 0x2bc32380cb008e)) (q (w 0x6cc0ad8103020a 0x15dc244848503e2 0xc443d440478b66 0x190431484ad00ff) (w 0x7dc27481970c46 0x191c4ac894d09ea 0x6dc0818105015e 0x133e49d85b30aee))) (q (q (w 0x93c1b0853f09f1 0x1752304c6350ca2 0x185625684d507d6 0x18ee29f81f30b8d) (w 0x133c0c5829512bd 0x93c03381b70206 0x18fc32086350d12 0x121413b80470c2a)) (q (w 0x18ec2bb848908fe 0x18fc30840478b66 0x40c08280af0196 0xcaa065c1b302b6) (w 0x1fa42e184cf85fe 0x11c30a80cb0756 0x122423f848504ee 0x11e2d9863b0aee)))))))) (q (q (q (q (q (q (q (w 0x1ae427a80d71191 0x32e0a2814b0dd6 0xeae2de84ed0b49 0x16ea276c8450b8d) (w 0x9dc0818105015e 0x6cc23e84890196 0x2bc32345bb82b6 0x4cc1f684d48b7b)) (q (w 0x4ce2fe83af095e 0x4ca308c03b06b1 0x32c23f848501be 0x4ce49d847d0912) (w 0xcac31182fd0c51 0x13e427485c3032e 0x1944ac81b709ea 0x11f424480cb0266))) (q (q (w 0x23bc39e41339276 0xb2417e832a8c6b 0x13541f6812e8ccf 0x4be33387e9095e) (w 0x3fc03286470162 0x121413b81330206 0x11f424480cb08fe 0xbec14b41339276)) (q (w 0x13d431881b10b42 0x16f44a885fb020a 0x23260708239045e 0x13e414a85c30655) (w 0x23240328959036e 0x8e449d81330c16 0x32c2428277045e 0x4642dd847d0912)))) (q (q (q (w 0x85c10c810a8267 0xebc30484af03ae 0x242fe85ed0c2e 0x18e2004c0cb01be) (w 0x7dc0cb824f0c4a 0x13d427c821509d2 0x240328959036e 0x1044047809e8013)) (q (w 0x13a40cb86230c82 0x191c013895909ea 0x8c40db8105015e 0x32c13b800900ce) (w 0x12bc04884d48013 0x19c03286090c7e 0x86409640278206 0x191c0588027042e))) (q (q (w 0x2408180ff00ca 0x2606582771276 0x11f424480cb0c19 0x14fc40d863a804f) (w 0x4cc0138008811f 0x122406580470b76 0x46423e848508fe 0x23f43664009835a)) (q (w 0x242448773004f 0x184428404788fa 0x27e23087ce8123 0x62c065c029036d) (w 0x16b40328793020a 0x24437b80e10bf6 0x9c403285fa8217 0x18c408589570206))))) (q (q (q (q (w 0x256a085c0910dee 0x16c43a1810b04de 0x1e62085c239045e 0x1d0c26985ab0962) (w 0x7cc094811a8233 0x191c4a5829d03ea 0x9c403280670362 0x255c08180ff04de)) (q (w 0x24426980e712ca 0x42c08c86f704ee 0x6c00b86748217 0x11c08541198022) (w 0x25a2004c009035a 0x56c326404783ee 0x4ac26a83ed1282 0x24143f485f70ca2))) (q (q (w 0xc1c198832f056a 0xc1c097410b865e 0x19403086470162 0x9dc085810301fe) (w 0xcc416c832f120a 0x121423f84890b86 0x1940dd40b18662 0x24058410b82b6)) (q (w 0x41402485bc8163 0x12648281b90206 0x1b0439e80d70c69 0x46e23e84890b62) (w 0x24b41d183dd06e5 0x99c28e8385024e 0x1aa43ba81370866 0xa6c0c588ef0ef2)))) (q (q (q (w 0x3fc05f864704e2 0x39c177809104ee 0x111405f88e68253 0x241409486c708c2) (w 0x1242fc806700ba 0x4a623e82770216 0x4a2097c5e106a5 0x240d6811b0912)) (q (w 0x35c22440b18162 0x4a60a686108237 0x1172095c12b01fd 0x19a2099c0dd093e) (w 0x24449085f3094a 0x56e26b84d307d2 0x20e1a98083063d 0x75e35b82670f49))) (q (q (w 0xfa40d68067129d 0x2c426b860709a6 0x414057896283eb 0xfa408589050206) (w 0x7d426b860709a6 0x251a004c0b10012 0x39c14d40b180ce 0x86600d835a83eb)) (q (w 0x9c127c48911c1 0x19943418540804f 0x128c0fe83cb052b 0x135c26987c90b8a) (w 0x18543b9802708fa 0x9e2d487990b66 0x23821eec6910ab9 0x2401343ed88fa)))))) (q (q (q (q (q (w 0x10341d34009835a 0x8bc110832e804f 0xdec32f868b0abe 0x62c47a88b707e2) (w 0x16ac3c0873f0122 0x16ee3a885cf0b4e 0x18c2267c2c9099d 0x1fa22fcc22f0472)) (q (w 0xcc419782d90612 0x185433284cf0bf2 0x1bbc2d9848508fe 0xc2419746098ea2) (w 0x1e1c30488e08c1b 0x243bf81ad0b76 0x40c0d9860a8b77 0x49a304c6ef01ce))) (q (q (w 0x1aac13381370106 0x1824085804900ce 0xbbc06b89550e7e 0x11f43b784890d92) (w 0x1784378878304ee 0x39c05881028093 0x35c4aa873f094a 0x181c26983e905de)) (q (w 0x1dbc3c2804909ae 0x11c403e85c88107 0xc9c03380b10b6a 0x4c203ec60707d2) (w 0x17cc33b862d0462 0x203c39f8091102a 0x41405780c50b56 0x1b244a2807d0206)))) (q (q (q (w 0xfa437782770106 0x25ac26b860709a6 0x1f63bf87850092 0x1bbc0ad80830d91) (w 0x1cfc08584d70c0e 0x1f43c280490b56 0x5c34940498efe 0x1f63c1801b0022)) (q (w 0x35c4aa87b90e7d 0x12243b786c905de 0x1e1c47080490f0e 0x240d685bb0092) (w 0x34442488b88013 0xeb43f440498f9e 0xbbc06b89548107 0x4c629e85c48163))) (q (q (w 0x56e2408487128d 0x19920d6c0170251 0x19a2118c4ad0946 0x24aa1d6c4ad0946) (w 0x15f2238c7a30036 0x105426b44a58ac2 0x97c12b81ec882b 0x18260a682868b77)) (q (w 0x72305c2ef0d75 0x862308c0d701b2 0x1a3210cc37f070e 0x18563d0801b002e) (w 0xea230bc0d106b5 0x16d42e2463586d2 0x18ee16c83308c73 0xe9a308c0d10c21))))) (q (q (q (q (w 0x111a326c06b0866 0x233c144468381a2 0x20560c581b4901f 0x37414e485182a2) (w 0x15a441548b988ba 0x35c17582889193 0x233e4b2832e85d7 0x52414d48ef8606)) (q (w 0x24ae0738921828e 0x1352496c819065d 0x1341bd493192ce 0xc040c782969277) (w 0x25260c8829a927b 0x18c431685fb11be 0xfac1f3850e91bf 0x24b2498c9311297))) (q (q (w 0x7ec0b0492d860e 0x21560738854929b 0x134a4a7c2d50b8d 0x1a042a049518956) (w 0x256e1b5817c92af 0xa924afc3050655 0x107c272496381ba 0x25a6200838c92cf)) (q (w 0x13b24b5c5330af9 0x14c428049798a66 0x25f62a1859692f7 0x135a4bfc4190b01) (w 0xc7c1a849818832 0xdb44ad49839152 0x261620683a292b7 0x261e145884902f9)))) (q (q (q (w 0x112a4c4c4ab09a9 0x15542ea498b92b6 0xfde1fb83f8931b 0x110a07cc05501f1) (w 0x263e23283f986d6 0x11124c5c4651315 0x88c0d3499188be 0x10bc2cb41a7854a)) (q (w 0x11fc25084d29327 0xb640238330932b 0x242c0c788fa808f 0x139247dc29d0532) (w 0x1f824cbc463085e 0x11124ccc54d05f2 0x3fa4cdc4430072 0x15ac2ee499d818e))) (q (q (w 0x26862448950933f 0x268e06a836d0895 0x15a44d2c4c90bb9 0x26a61b58446934f) (w 0x99415685290389 0x39c17c82989357 0x31c170827c935b 0x26c61b58500935f)) (q (w 0x40a4d9c26911c9 0xc5c4d949b5813a 0xe2e1c5845c936f 0x40a4dcc36b09f9) (w 0x60c14e49bb81de 0x26fe23b8444937b 0xcaa4e0c249123d 0x11e43fa49c385b6))))))) (q (q (q (q (q (q (w 0x1fd62a787e088f3 0x19c08249c5862e 0x27261b5844a938f 0x11ea4e5c2110a91) (w 0xff42ee49cd8986 0xb6441743fb87f6 0x9a41828298905f 0x274616a827a939f)) (q (w 0x1f424e9c4210b29 0x201426b47d184d2 0xdac1cf4805820a 0x27561bf84210a46) (w 0xea24ebc2f90655 0x87c2af49d9885e 0x2776312819693b7 0xa224efc20902f1))) (q (q (w 0x5bc14549e18552 0xb5419549e38552 0x279e03783a093cb 0x177c1d884231191) (w 0x27a63e1829a9193 0x21624c80850249 0x183a092c16f050d 0x94c0e5460f84a2)) (q (w 0x14c1c6419d833a 0x27ae1cf83a90806 0xdce01c844106e5 0x27b61e88469075d) (w 0x27be18783150fd1 0x64a4f8c03b02f1 0x27ce2878513043e 0x5a4fac0d10179)))) (q (q (q (w 0xa624fbc41f084e 0x18524fcc0ef0f86 0x172230ac7a10022 0x3a422a49fb85be) (w 0x1f7e24a87de93fb 0xb7c13d81fb0b99 0xa6c026845693ff 0x5244e84a0181ea)) (q (w 0x1eba501c6db028a 0x29a3d7c4bd0616 0x24d2090c0a90242 0x1bea502c6f70a66) (w 0x148c28d8703110e 0x1122503c14b028e 0x221c38148999132 0x18fc21c837a910f))) (q (q (w 0x1bec28885130ab2 0x1c0c328851d0cb6 0x13d429e853306c2 0x281c2d286f7126a) (w 0x1c0028149028e 0x281e2d9814b028a 0x1c1a3b5c0d90ed5 0x282e5038a098b56)) (q (w 0x22506c5b10ddd 0xbc0e44a0f889a 0x9944434a1182da 0x13c0e587af0dc6) (w 0x2dc1518a110cda 0x282c0a5814701ba 0x1bec2d587070552 0x1ebe2d886ef0b5e))))) (q (q (q (q (w 0x10bc37984a909a9 0x1c0c1328591081a 0x1444298854d0a9e 0x221e0a58147126a) (w 0x16ac3838a0b02de 0x16bc37d85b10dde 0x211c19087ec9423 0x1bfc0a18a11050e)) (q (w 0x1b8a3d7c7af0552 0x1bbc3d78a1190de 0x1ebe2d585b10e0e 0x2826506886f1411) (w 0x1bbc37d88870e0d 0x1b8c2d885af0b56 0x282c3d789e31412 0x11f44ad84488f5f))) (q (q (w 0xa2c3d786eb0f92 0xa2416185ab0e0e 0x3e4115488783b6 0x2414288822d0a9a) (w 0x52c0a382a1016e 0x1b5c2d786fb110e 0x284207cc5b10f5e 0x1c1c07c82a50642)) (q (w 0x3e62d886ef0b56 0x1bac06c80d10cd9 0x3e644380f9034a 0x1baa443c5af0df5) (w 0x14c448a86f706d6 0x1a6c21985910746 0x1741ba854d0e06 0x144411682450486)))) (q (q (q (w 0x51c48281b70a26 0x282c504c14b028a 0xa9c37187af0dae 0x115207cc88701f2) (w 0x13d437b47db8fb6 0x11941d4835d06d6 0x28460a581450dd6 0x16442b185eb0b2d)) (q (w 0x6dc033869b0866 0x1c0c1168145028e 0x282437d8905048a 0x282c3d786d70dc6) (w 0x91438184331422 0x1744828a0b0dc6 0x51c0db80670d36 0x284e3d786d7028a))) (q (q (w 0x56a508c4311421 0x135426986b910ee 0x16bc09b86fb1262 0x52c2ec82f9069a) (w 0x19c34d8905045a 0x1b5c0a28147036e 0x1bfc42382a70f5e 0x16ac383814301f2)) (q (w 0x1bcc25485b302b7 0x284c2d587071422 0x19c34d805d1416 0x1b5c0a28147036e) (w 0x261426a4a138f5e 0x2074488837509f6 0x12a40ad859b126a 0x16ac3838a110de6)))))) (q (q (q (q (q (w 0x282c37f8143108e 0x19c34d805d01f2 0x1b5c0a28147036e 0x3e650985310f5e) (w 0x3e43718a09110d 0x28343d786d71416 0x50e079829a81f3 0x4400b801b0cd9)) (q (w 0x3e449586de82b7 0x13ee077892081f3 0x10f2336c4611351 0x127c2ee443d8c86) (w 0xb9c09247af8a9a 0xc7c4454125855a 0x221e4c188a9108e 0x13d4279853d06c1))) (q (q (w 0x160a58145000a 0x1712445c0f91405 0x11f448285110aea 0x146c22486d70df6) (w 0x51c502836b0a4e 0x52413f80bf0296 0x22a60a280f90db6 0x1b5c1a7822d1209)) (q (w 0x22a438185290bc2 0x1bac50387070646 0x9ec161888b0dc6 0x5240a280f90db6) (w 0x171429884fc9243 0x24ae1b5844908fa 0x1bac32980050dee 0x5140a4827f017e)))) (q (q (q (w 0x56a329c0f90db6 0x56e37f849b0926 0x119437984a709a5 0x18fc1f2815b0896) (w 0x142e1835d0ca2 0x1bdc49a84f50a7a 0x52c2d284391256 0x31c35c827b017e)) (q (w 0x1b6c0a2814904fe 0x52e375892101f2 0x25da0adc36b0891 0x7444958a050ca6) (w 0x6dc033890503aa 0x3e436d827f017e 0x5140a386eb0292 0x1b8c0a582ab0dae))) (q (q (w 0xc8c09741d19116 0x281c45487070e06 0x19c34d813703a2 0x1ae448281b7045a) (w 0x9ec36b80c70586 0x51c0a582ab04fe 0x3e436d86eb028a 0x4be44586e30292)) (q (w 0x51c09781430dbd 0x11f44a8412f8292 0x52e2b489d28287 0x1c1c27d85ab0dbd) (w 0x732097c12f0b66 0xf5c27e416982d2 0x5140a4827e83a3 0x21aa07cc0f90db6))))) (q (q (q (q (w 0x12a42694145817e 0x10bc23284e68293 0xf5e20684d483ab 0xff42b844fb893e) (w 0x13921fec58f0b2e 0x14c42c64653886a 0x1bbc23086ea8d37 0x196c32846b9825e)) (q (w 0x22dc00283f106f6 0x4bc003814710f6 0x142d686fa800b 0x1bac35c89a90dee) (w 0x3e405f812f0dde 0x1e1f089ca800b 0xfe207cc3d906e5 0x1194393412f88c2))) (q (q (w 0xdce2ef87dc828f 0x2120cec51f0339 0x11844ea40858272 0x12600c804887b3) (w 0x225a35cc3bd1191 0xf2409846d7854e 0x1b6e2f088868263 0x181a047c1f1011d)) (q (w 0x13a441046078792 0x1406289268dbf 0x6b600d81ac8dc7 0xad4057804b1021) (w 0x6d413f827b042e 0x62c134881f0536 0x7cc13d46eb800a 0x62c13486eb036a)))) (q (q (q (w 0x1bac010827e8dd7 0x9fa377c1b704d2 0x1840db46f382be 0x62c14d46f7831a) (w 0x1bfe21884e68df7 0x1c0e21d80e308ad 0xa640c782b511bd 0x1442383c0050536)) (q (w 0x3bc08047279086 0x4663ca81188fbb 0x2046217846509b9 0x254a40fc0430325) (w 0x140828103015e 0x210e07184549043 0x119424b813b09cd 0x185a435c5e5085e))) (q (q (w 0x9c414d461781b2 0x3bc4f4488781e2 0x12c425587869117 0x22a62998914912f) (w 0x134a464c4890d31 0x206c4494905912e 0x230c364481b8a66 0x4400d869c9243)) (q (w 0x138a493c6b3002e 0x15fa495c42b0932 0x263210ac215043e 0x14c22e49358b36) (w 0x3cc14e4977809e 0xdb44f34983862e 0x16e425985d4930b 0x3a425e87da8b73))))))))) (q (q (q (q (q (q (q (q (w 0x3a425a8454931b 0x274e3e085d69397 0x1fa24eac66306f9 0x279e00284b30972) (w 0x2202083c005020d 0x140ab4881800a 0x236e00288da82af 0x17b23b2c0050ec9)) (q (w 0x142f845ed800a 0x17f600285fc8be3 0x17ea2f9c0050be5 0x1431845fb800a) (w 0x18ce00286328c63 0x17da316c0050c59 0x1431445f7800a 0x76600281d88c53))) (q (q (w 0x1fa2041c0050105 0x144ae47e9800a 0x17e600285f892bb 0x191a4a9c00512a5) (w 0x142de4647800a 0x237e00288de8b7b 0x27ba47dc00511f5 0x189c0ca4005800a)) (q (w 0x17ec31849ef8bf6 0x1a2e2f9868a9407 0x281610582010b21 0x281e03485ed0c01) (w 0x28260b185fb0c3d 0x64e31686250325 0x6c00880170d89 0x17f41d74a0b8f1a)))) (q (q (q (w 0xcc417d85f8941b 0x4dc1a94a118656 0xa6c2d085109427 0x285e0ac827e942b) (w 0x28660e580310389 0x123250dc0c70d8d 0x282250ec63f0cf6 0x287e13d827d0052)) (q (w 0x16742d9827d0e6d 0xfa42bd4a218b92 0x13e2511c5550baa 0x3a407f4a2584f2) (w 0x28a607285f2944f 0x28ae25384a10cd1 0xe82516c21b0ab9 0x28be1b6844b005e))) (q (q (w 0x1122518c2a90ed5 0x12f44fe4a3381b2 0x14b428d89b893fb 0x1e8c44b87a8946b) (w 0x28de22682f90646 0x28dc51cc7c70e8d 0x99c3d04a3785f2 0x16b403e4a3b8d66)) (q (w 0xc8c44d87a2947b 0x113451c878305f2 0xef41db8a3d05f2 0x17dc3284a398782) (w 0x941e3821f147b 0x6ec27c85810afa 0x232c16f82cd0bfe 0x1dda1e3c1590a66))))) (q (q (q (q (w 0x282a51fc78d08ca 0x1e0a51bc783146e 0xa2405f85ad0f7a 0x28e439983370666) (w 0x28e42d787469473 0x19a432f837c9473 0x290e0c581b89483 0xedc2308465146d)) (q (w 0x28de3bb83c1077a 0x1f43c689970f41 0x226c24f84b10a9e 0xbe44cbc7a90fc2) (w 0xef41e0833d0676 0x291651c879b076e 0x1d1c425c18b1095 0xbe452287a30646))) (q (q (w 0x28ea522ca390f36 0x291438e4a4780ce 0xc8c4738746948b 0xa1405f87f50f46) (w 0x291413281bf0f42 0xcdc17c8a370e66 0x28de51c879b0666 0x1c740df88530509)) (q (w 0xbe44d9884b0e66 0x28e43cd8333066e 0x6fe191874701ce 0x162c27284b11415) (w 0x1fd43d487a1093e 0xf0419e833b05f2 0x28e43cd83b7077a 0x6fe0df87a3146e)))) (q (q (q (w 0x5443f1853b09e5 0x17403181c911f6 0x99449387a10206 0x1c740c1819104c6) (w 0x212c14e87330b42 0x1d1c07389b311ca 0xbe40f581e70646 0xedc1de83c1066e)) (q (w 0x6fe0df8a390f36 0xbe40df89970f45 0xef41e0833d0676 0x6fe51c879b076e) (w 0x2202199c52d1371 0xccc3bb4337896e 0x20543a3433d8a46 0x14141b587768b17))) (q (q (w 0x1c7429681b502a2 0x23ee2a7898c902b 0x16ac2d887a30f06 0x265e38e818b0e8e) (w 0x1e8249bc9370835 0xcf41168815132e 0xdac282433d8f2a 0x13924cbc52d102b)) (q (w 0x14ec3f44a3788ca 0x29160c5888a9473 0x16ac24f87830e8e 0x6fc38e85dd0b52) (w 0xa1c3994a498a5e 0x62c0da815102b2 0xd1c11685ab0e8e 0x29241a5833d0e3a)))))) (q (q (q (q (q (w 0x292618b829c8697 0x1d1a525c0c312a5 0x42c3758a4d8b62 0x8b4004873302b2) (w 0x1f438e84e909d6 0xcf41db83bd0782 0xe9c1ba87fc8dd7 0x99c21887a10a56)) (q (w 0x141c02e80670d66 0x1e8c19e84eb0e3a 0x290c3a347fd8696 0x118c3fe4a4f8b62) (w 0x8b4375878d149e 0xef41e0807d0e3a 0x19c0dc46eb876e 0x291a527c18b0ffb))) (q (q (w 0x8b448a81bb0a66 0x28fa523c71d067a 0xbbc3e486d10912 0x28fe0a882870586) (w 0x291a528c80f02f9 0x28fe1a587a3147e 0x1dda4c1c18b1305 0xb0c3e4847d1336)) (q (w 0x7543bb480f901e 0x11f424487a10f1a 0x16cc3e486d11126 0xb0c1a3834505de) (w 0x28fc407817d050e 0x1e8c19e84eb03c2 0x10ec4a943478696 0x12f43e1845504fe)))) (q (q (q (w 0x60c0c682a501ba 0x1b7c48a83cf036a 0xd2c3d181bf045a 0x1c7419e81590dd6) (w 0x5642c583470e66 0xcf411683470e66 0x56452343478e3a 0x28ea2c5c33d0e3a)) (q (w 0x1d1c527818b110a 0xd1c2c58733054e 0x1c7419e834b0f46 0x14342be433d845a) (w 0x1f1a1a3c9e908b2 0x25fc505434b861a 0x98c493822d0bc6 0x14cc1db83c1077a))) (q (q (w 0xede19e82650f42 0x1e0c3a380ef068d 0x17742d485ab093e 0x1e841168533076e) (w 0x14bc0df833d04ca 0x1ddc2938332837f 0xcf41dbc795068f 0x14cc1db41bf837e)) (q (w 0x6fc3d187a11166 0x6fe116833d04ca 0x1d1a19ec13d09cd 0x1e8c2d687831112) (w 0x16bc0df879b0b4e 0x145a0dfc1bf0f36 0x2439943b786ea 0xf062fe89d4877b))))) (q (q (q (q (w 0x215a2c5c47d1049 0x127c3d546eb81de 0x22160788454901f 0xe601c80b906b5) (w 0x6fc3ac822d1019 0x138e24b84e29167 0x244e07789130f95 0x1e8c2d583030e8d)) (q (w 0xcbc0df87591166 0x6fe0df8759045a 0x13ca459c02902c1 0x1fa2493c1f903fa) (w 0x3d444149d585b2 0x1874316488386f2 0x258a51fc1611477 0x21bc3c1496385f2))) (q (q (w 0x293e2d587a2948f 0x9ea529c6330d21 0x154c3f44a5582a2 0x29662d985c694af) (w 0x1fa252dc4890da1 0x163a29bc5370a6a 0x14b429785e10a3a 0x14a42c74a5d837e)) (q (w 0x17840df852d0a5e 0x56407783bc94bf 0x1acc03381b70206 0x298629184330f2a) (w 0x164a531c2f91095 0x14bc0df858f14c2 0x297c38e818b0a5a 0x1e6c2f085ab0e8e)))) (q (q (q (w 0x10bc3c64a5d94ba 0x14bc2f0859314ba 0x237a52ec1bf0a5a 0x29860648a5f8186) (w 0x127c254845d0f05 0x19c08184d501ba 0xe64219871d0d66 0x10342c78529071e)) (q (w 0x6fc296852f0b26 0x1034411878c871f 0x14bc2c98a5d0f46 0x1e843ac81bf0a5a) (w 0x299601b81788b1f 0x14bc2c9842f0b1d 0x163e3d081bf0a5a 0x1644533c40d1045))) (q (q (w 0x1e8c296852f037e 0x1d642f2878d14ba 0x25342784a698f42 0x296c3e44a6b89ea) (w 0x9ea52dc2c305de 0x15642ea4a6d84d6 0x3241b044ad895a 0x19442d4a6f84fe)) (q (w 0x29bc13685f314e3 0x134a537c1590caa 0xeb43348a7388fe 0x245437b853d14de) (w 0x16cc25681590dbe 0x1e843ac8a5d0f46 0xa9c5288286875b 0x242548a450e8e))))))) (q (q (q (q (q (q (w 0x1e6c1d6873314b6 0x14a428e87950e3a 0x17943c68a690a46 0x1d6452e87a30b1e) (w 0x16f20f0c7a103c2 0x20c400443ad8056 0xb543b0458f8e66 0x156c0478a028b7b)) (q (w 0xc143f0832f1216 0x17dc3404a51899e 0x55411c81ba94b7 0x114407789f294bb) (w 0x2532534c4e90c96 0x17f427a84f10186 0x3fc010805f06c2 0x16a43c18a690206))) (q (q (w 0x19a430f86270caa 0x13a44988665075e 0x12143bb83330f2a 0xcce26b84d508fe) (w 0xccc4a6c5a70f35 0x10cc3c685eb0d66 0x14a42c8840d085e 0x6fc296852f0356)) (q (w 0x26243c14333864e 0x208436f4a698b52 0x1e542c781030c96 0x128416a83bc8b1f) (w 0x16d423f84d30b92 0x24c42c78067128e 0x148c3ca84e90c0e 0x14bc534840d0b22)))) (q (q (q (w 0xef63d081bf0a5a 0x1e0c2c7c40d1311 0x1e6c28e85a90b22 0x14bc26685eb077a) (w 0x1c7419381bf0a5a 0x6e21dec7a10666 0x25c42fd88db0bf2 0x41452e864b015e)) (q (w 0x293246dc4e90206 0x236c030806514a2 0x291c3cd871d099e 0x6341bc88b691b7) (w 0x147446d8794831b 0x177c2c887a30a46 0xccc1de878d085e 0x1e840df852d0a5e))) (q (q (w 0xe3c3d141e183c2 0x1034217878d14d2 0x6fc296852f0b26 0x1c720f0c7a103c2) (w 0x1c72199c1e11202 0x1fa21c7c1e1078e 0x16b43c143bd8622 0x19c20d43c78972)) (q (w 0xfa42aa857e8a5b 0x236e51a87948f43 0xb924b8c1e10a66 0x17dc2418645071e) (w 0x1194225438f8fd2 0x1b441ae80d7146b 0xb7c17184f90e66 0x236c38e838f02aa))))) (q (q (q (q (w 0x16042c582b50792 0x15544b885c50b8e 0x21dc2ea879b0aae 0x1ddc0f085b30f52) (w 0x25c64b8879a871f 0x592523c1e10a9e 0x4140dd8029018e 0x287431086710a5a)) (q (w 0x14b623489ed0c82 0x265a338c4b70fd1 0x19c410e81b502a2 0x15fc29687c9056a) (w 0x14e43ca8a470fc2 0x1e843bb85330a76 0x1c743c68333071e 0xb8c3f4452d83c2))) (q (q (w 0x155c1e48a1d059e 0x171c2be858108d2 0xe3c3d0852d0b8a 0x7843c683330b66) (w 0x1f2423483bc871f 0x1f8429c823d0466 0x16cc1c785750baa 0x19c21dec1e10e3a)) (q (w 0x8f411983bd056a 0x1f842d985d50a72 0x1c740f0838f0aea 0x26a40d888d8877b) (w 0x1e0c3cd845f0a2a 0xef425c83ef078e 0x14cc2ba87950baa 0x1ddc0f0878d0b66)))) (q (q (q (w 0x1e0a1dec71d071e 0x9dc15889cb0b62 0x1714235848305ca 0x171c15a85f70c8a) (w 0x1c0446d43c78b66 0x199424583cd05ca 0x18c42fb8645078e 0xbe415a879b069a)) (q (w 0x8cc0df87a910ee 0x91c359813d047a 0x171c16185c51446 0x1c740f087590b66) (w 0x119421884de85cb 0xef42c582e5093e 0x91c359813d0eee 0x1c741998759071e))) (q (q (w 0x17ca172c78d03c2 0x25c20c4c62d0312 0x12c42d981e110ee 0x4dc35943338eee) (w 0x7e43ac88c506a6 0xbe415a87e905b2 0x179c0df87a910d2 0x288c2b984cd0b9e)) (q (w 0x171c161848508fe 0xccc2e284890da2 0xb9425885b303c2 0x29143cd42e58e3a) (w 0xcce2d585a70e8e 0xccc1c7c5a90f05 0xcce17287a30e3a 0x3bc4f4818b1299)))))) (q (q (q (q (q (w 0x1e6c4288996877b 0x1c742d585a70e8e 0x1e8c29987950eee 0x1e6a1e3c1e105ca) (w 0x169c296c29d0316 0xef424f85dd05f2 0x16ac3c1874701de 0x9143ac85e30b52)) (q (w 0x1e8c38e852f078e 0x18b21dec1e105ca 0xa6c2f9859d105e 0x62c0328061110e) (w 0x1e6c17d8a4301de 0x169c3ac87830e8e 0x17742f185a90b56 0x1e8c29782f90442))) (q (q (w 0x15f4199849f05ca 0x7843c683bd0e3a 0x16d423485c4877b 0x169c077852c878f) (w 0x16ac3c187470a5b 0xb943d183bd0b52 0xbe429643bd8e3a 0x16ac2ee87830e8e)) (q (w 0x9143ac85e30b52 0x1e34199849f077a 0x1e8c38e81e10a5e 0x11fc47443bd85ca) (w 0x17f2296c4d309aa 0xe3a322c0e301da 0xb342e346718956 0x19c419946b38b6e)))) (q (q (q (w 0xb9617287a3077a 0x191a199c1f30fd1 0x228c52743bd8042 0x19c60f085af0f36) (w 0x21dc3cd85210a2d 0x60c17281e10a5e 0xb4383471d8b36 0x23b4279857d03e6)) (q (w 0x14343ca85331126 0x1e8c2d3879b068e 0x166c2cf843b0e3a 0x116422a87c306ea) (w 0x19c43a380ef13d2 0x1d1a1a3c1e105ca 0x16a43d186710f56 0x1e8a1a3c3470f06))) (q (q (w 0x16b43cd46718b52 0xf241e8857a8e0f 0x1e6e25e87a28e3b 0x1e86022804310ad) (w 0x12ac1a3482f81de 0x1e540a8881a90a3 0x27844f1828b0586 0x1e560f082e50552)) (q (w 0xa9242bc6290c45 0x37416d819f13ae 0x34407f86d10c9e 0x1e5451880bf01ae) (w 0x191a327c2e50552 0xc0c195890b05b6 0x3fc0818021105e 0x1ddc327874701de))))) (q (q (q (q (w 0x2fc513464f8e66 0xd1a3bbc7950da3 0x224c3f14795897a 0xa2414587c10586) (w 0x1e8c2f185dd05f2 0x3bc07f80bf0f2a 0x1d6415687770e8e 0x79c29787330c9e)) (q (w 0xd1c24f82e503d6 0x79e0f087830f1a 0x15ea0f5c5ab0f35 0xf2629c85c50792) (w 0x174c1e488650009 0xd1c2d984b90966 0xd1a002c7c703c2 0x70a0f5c78303d6))) (q (q (w 0x1d6415782d514aa 0x60c02e85dd0bc6 0xa6c08182f90f46 0x9a407787c7000a) (w 0x79c13b81eb0e8e 0xb940df852f0f06 0x163c68347093e 0x1d1c18b87f50e0d)) (q (w 0x19c400281e10b62 0x215c0ca4005800a 0x142588346837f 0xe3c428800483c3) (w 0x18c2002c1e10f46 0x1fa20f0c30905fe 0x10d42c941e78a7e 0x21dc2cc851083d7)))) (q (q (q (w 0xfac3f442e58a9e 0x3cc3e1873a85ff 0x10521a3c4ab0613 0x644441438f890a) (w 0x8741108510882b 0x193e20683a08a5f 0x19c60ac84e90ddd 0x402377c1510fb1)) (q (w 0x6e2383c06101da 0x1cce1be8045009a 0x19142fe837908ad 0x18be31785a48e77) (w 0x1d1e45b83f10abd 0x16923acc2bd0655 0xfc43eb446d88da 0x1e0e25c84530eef))) (q (q (w 0x1e3622b83ef0e65 0x17cc3cac0611061 0x1e8e29f85c68f37 0x3fa3f1c3ef0781) (w 0x1340db485181c6 0x215e076806108ae 0xa722dbc5b70b8d 0x16ac3cf48698a1a)) (q (w 0x17ec13a48838b5e 0x1e8e16c87a284eb 0x147446dc42f073d 0x25c60b281b4929b) (w 0x18b24cbc5070a55 0x169c3ce49dd93ba 0xb9445887f29463 0x32e01080ca85cb)))))))) (q (q (q (q (q (q (q (w 0x1fce01080290375 0x22c61f383f10af5 0x291e11e82330c59 0x18b2526c2cd14d9) (w 0x18b2527c2fd060e 0xafc2d24a518602 0x29762ce85c494ab 0x277a534c8970f21)) (q (w 0xb7414049df8066 0x7ec0dd4a6d82a6 0x29d628c84fc94df 0x1602078c0f11211) (w 0x62c1be4909848a 0xc7e002831e94ef 0x17d20f6c00503d9 0x1440945f5800a))) (q (q (w 0x211e00288469027 0x20aa174c00505d1 0x14446482b800a 0x1b5e00286d6911b) (w 0x4212ac00504a9 0x1412e4011800a 0x5e002801684bb 0x1d3200dc0050035)) (q (w 0x14175474d800a 0x16ee00285ba85d7 0x209a36dc0050db5 0x1410c4827800a) (w 0x183e002860e8433 0x6b24fbc00513ed 0xa442d24005800a 0x1b2c1778954835b)))) (q (q (q (w 0x179436b42918e82 0x29ee00886e694f3 0x173253ec3010c61 0x21fe29988d510fe) (w 0x171a483c5f7120d 0x6c34a4a7f8b3a 0x107c2384a818022 0x5c34b4a83884e)) (q (w 0x1e3a542c0110036 0x194a543c5e30bc2 0xbb418f4653827a 0x5bc29285029513) (w 0x6c00b8a7a9517 0x2a3e03c83d2951b 0x2a46008801b0cdd 0xd5c1a8831d0c1d))) (q (q (w 0x2a5616a85cc9527 0x1af254bc59d04f5 0x2a5c2e44a9985b6 0x2a760a6828a9537) (w 0x264a54fc54d0bb9 0xb241954aa18a52 0x2a960a887ee9547 0x2672553c05f0205)) (q (w 0x1743274aa981d2 0x2aae08284d50c9f 0x4400d80170039 0x1cb44f18788955b) (w 0xcb640c832c93c7 0x1652239c5b508e5 0x2a42557c42f0a52 0x5c5404a91802e))))) (q (q (q (q (w 0xc7618e81ec9503 0x652558c5530afd 0x183c0e64195843a 0x2ace0b781250a4e) (w 0xcc218ec3210639 0x155c2eb4ab583e2 0x278e4f18740956f 0xca255cc1fb04f5)) (q (w 0x209a516c5d7145a 0x155c2be48278bca 0x2af60598a269577 0x2a4c446825105d1) (w 0x2afe18e87ec9527 0xd32560c38d0745 0x211442c4ac3826e 0x2b161ae83a8908b))) (q (q (w 0x116255dc5771575 0x63c2884ac786ee 0x14e451c4ac98aa6 0x124424c801a9473) (w 0x16041f5857c9597 0x2b3e02189ee959b 0x1402568c13b1525 0x20c2569c54306ce)) (q (w 0x153428b4ad580ba 0x2b1e25c8ac695af 0x15fa111c2230351 0xb0c4714ad9845a) (w 0x296e52d854091c7 0x165a56dc5f3149d 0xaac5684add8852 0x1741ba83a295a3)))) (q (q (q (w 0x5340a781c495bf 0xde41bb8a0c95c3 0x2b5e1ba8ad695c7 0x25fa51dca3b02c5) (w 0xbec53e497f8492 0x2b96011828094fb 0xb9622a80dd05c9 0x145a573c5f3148d)) (q (w 0x15942ca4ae98aca 0xdbc0bb850295d7 0x2ba61c08ae886df 0x11c2575c42115d5) (w 0x2b5a2b2c5630aca 0x146427f4ad78306 0x295e2a88a568a33 0x24620a9c15304f5))) (q (q (w 0x148c5694035806a 0x2b4e28e8ae89233 0x272a574c3cd12a5 0xab455949cb8872) (w 0x209e09d88269567 0x1652549c2ab1525 0xe8a576c4210ada 0x294c2b04aef8706)) (q (w 0x40c02e83a295e3 0x2bd6417810295e7 0x130c3a6801b14f5 0x49a53dc4c90e9b) (w 0xc2c2ed40898112 0x2be6261861495ef 0x65a57dc3e7128d 0x4dc44641978086)))))) (q (q (q (q (q (w 0x2bf601b844a911b 0x183257fc2c50bf1 0x119437f4b01845e 0x20406a81268dff) (w 0x2c0e28d88088103 0x2c160fd81f10b01 0x71450c820b0301 0xb1c16b86309433)) (q (w 0x12cc21c88ea858f 0xb2c16e863085af 0xb7601284f48597 0x244a475c26b04f9) (w 0x3bc4e9854d076e 0x6fa1dbc0ef137a 0x87441781f9056a 0x1f1c14d87dd0ebe))) (q (q (w 0x6fe07782690fb2 0xa024decad70fb5 0x272255ac2d1156a 0x21bc3a949c988ca) (w 0x2c1e3ca86e295af 0x115257dc7bb15f5 0x2212584c4b30872 0x92434f48858876)) (q (w 0x3d44944b0b848a 0x1c440a2828081eb 0x18cc1ee414582b2 0xa04136895287bb) (w 0x2c3606387bc9253 0x237a587caa90da5 0x62c0fa4b1182ba 0x9a437d4b1384d2)))) (q (q (q (w 0x50403981ca8df7 0xab41a74b158332 0x3bc41c4b1784ca 0x20762d1881c9633) (w 0x1c0258dc0c70209 0x2994224470186ba 0xc944d24a658a0a 0x2c7641785fa934b)) (q (w 0x2692375c18b0dd5 0xbe454f456f8ade 0x2696077891310ea 0x36a54fc41f09b9) (w 0x109c26e4b1f816e 0x127c22c4b2188ca 0x19c24d2c0ef134a 0xd7453546718316))) (q (q (w 0x2c9617c87ae9647 0x135a508c2c71421 0x8bc1974487890e 0x28ca508ca110602) (w 0x14745754a3386da 0x6ec0cb81b495d7 0x2c9e3b4898c832f 0xb9643b859b05c9)) (q (w 0x121a594c6090db9 0x24a438844878826 0x1912388c159118e 0x194479492980ca) (w 0x15441bb87d291e7 0x1754110855c9657 0x18439d83c08abb 0x115c07f81030182))))) (q (q (q (q (w 0x2bca2eac8f30c8a 0x23a2228c37508a2 0x120626a84d30902 0x17f22edc3190bb5) (w 0x1a32579c0c90186 0xb72596c06d00e2 0x202216ec85b02be 0xb42784b2f8a4e)) (q (w 0x8c01284f89663 0x9b40768a089667 0x9f407f8ab50502 0x412504c2d3018e) (w 0xb4c0638a0915ca 0xea4029839e85a7 0x274c2e881ac9413 0x10842148010835b))) (q (q (w 0x3b41bc84588ba3 0x210e21d884295cb 0x116259ac6d10511 0x3bc48988750ba6) (w 0x2be62648af8966f 0x3fc50880910dc5 0xcbc10e82c69673 0xb1e07f86e30662)) (q (w 0x622457c0d9115d 0x14c44a74185830a 0xfa42cf84528313 0x47c08644539296) (w 0x43208fc0bb0582 0x239c39f410d83d2 0x37c07285fc8583 0xaac3f64b3b875e)))) (q (q (q (w 0x43600c810c967b 0x3ea59fc0c7138d 0x131454f4b4180ce 0x2d0e18c8ab6953f) (w 0x2a141ac82191299 0x5c00d80110c2a 0x9a414d4a8588c6 0x1f4617087d0968b)) (q (w 0x2d1e081802101fd 0x2d26023896d0c59 0x2d2e1b5852308a1 0x98621982610155) (w 0x54a5a6c13d0151 0x14c42e6415385be 0x2bec4c44b4f8586 0x262625589cb0f6a))) (q (q (w 0x40c02180450a25 0x35c4c8464b8c96 0x9bc0218a029323 0xa6414e8b470206) (w 0x7257dc90b119e 0x11f424486790236 0x2d4652b857a8237 0x5442ce81890a01)) (q (w 0x62616a828104fa 0x2d4e15688470511 0x2b825aac5ad0de1 0x197c3164b5784ca) (w 0x7dc0da4b5986f6 0x274a5adc155122a 0x9144b549d3860a 0x2d7e23e85cc96bb))))))) (q (q (q (q (q (q (w 0x2d861ae84ef0896 0x2d8e0a685231011 0x123c24a841f0785 0x223a5b2c4e109ca) (w 0x130c1e1888f892a 0x2d962f18b650992 0x153c3fa896310e9 0x15240a683da92c7)) (q (w 0x8c40f043db89fe 0x54308828a8463 0x7741ed44ff829a 0x184414643db829a) (w 0x1fa43598b678dba 0x17141618489090a 0x2da60a680150b8e 0x24ee288893b0a1d))) (q (q (w 0x1734244860b0519 0x25ba305c0bf029a 0x17342db84850c66 0x13b410b823f0056) (w 0x182c33f832b0662 0x14cc00a8019001e 0x182c161828c8c17 0x182e05f814d0dba)) (q (w 0x19144b7ca2b08a9 0x118432c86550de2 0xd742cf844b06c2 0x13e4279847d090a) (w 0x64007867911aa 0x3b44b74645802a 0x11841b086f10caa 0x2d842cd848515d2)))) (q (q (q (w 0x9e427688930b9a 0x32406186790c8a 0x6400785330c16 0x18e2305c0bf002a) (w 0xf7c0ad463988fe 0x19161b585050a92 0x3c00c81dd0cf2 0x19124b7c14d002a)) (q (w 0x1be2322c14d03ba 0x15cc05f860b12de 0x23a42ea86f08c17 0x166c2da812f081e) (w 0x12242e283df09ae 0x141430885310a92 0x19bc33c836b0c8a 0x7742b983db0a4e))) (q (q (w 0x5400c800f029a 0x16742e0827c87b7 0x103c1198b688bab 0x219452b857b0afa) (w 0x1bc44a8847f0baa 0xf141ef812f0d66 0x19bc28285310a92 0x2c0c597836b0d2e)) (q (w 0x182c0a681dd0ae6 0x6400783db0dce 0xf6e37c86ed002a 0x1ba436e8a270011) (w 0xf6c29984eb0cde 0x5400c800f0c16 0x19162d886948bab 0x281c07180e10d26))))) (q (q (q (q (w 0x4140208b3312fe 0x182c1ed853301fe 0x6ac00a8019001e 0x2b24318496f8baa) (w 0x1d7c274815d059a 0x1b9c34a86970fb2 0x71c15682ab0a42 0x1a413186050386)) (q (w 0x182c0a7814d0d3a 0x5400c800f07b6 0x25bc37285d50356 0x182c48645d580ba) (w 0x15ec23f890e8c0b 0x10641c7898109aa 0x3fc02085fd0baa 0x182c1ed85330c0a))) (q (q (w 0x412020c60b020a 0xf6c29980411666 0x21c437940418c16 0x125c22543db82be) (w 0x181624b80da8bab 0x2ca414580d705e9 0x1b740f4814d03ba 0xb5416d8b668c17)) (q (w 0x1bce0a680150586 0x11f4449812f0df1 0x16a438485b30b92 0x1bf2438c6ed0586) (w 0x1c240c5890d8b4e 0x243e2ce85b30536 0x171c37c85311029 0x3bc48786f99126)))) (q (q (q (w 0xab4153866f0d2a 0x21c437882c3029a 0x3c0ee81e905ea 0xa2a0f4c0150032) (w 0x1bc40a681e90da2 0x1b4414641e990e2 0x3c0a6867903d2 0xa320f4c0150032)) (q (w 0x1a5217ac14d017e 0xbd430482a711ce 0x3c0f4869310e2 0x25e217ac0150032) (w 0x257c34a460986ba 0x642d485b10e12 0x19fc16d8015001e 0x740f4869305ea))) (q (q (w 0x7a60078019002a 0x1a5217ac4971321 0xbbc33f88158f4e 0x19e406b828d0586) (w 0x540078019029a 0x240c337487183d2 0xbbc33f88710552 0xa34161811309fe)) (q (w 0x640a6867901ae 0x7a60f48015001e 0x6400a82d51029 0x1b9c33f85ab001e) (w 0x5400c800f03d2 0x13fc437870889ff 0x5400c800f0cfe 0x16cc0a686f889ff)))))) (q (q (q (q (q (w 0x6400786790e12 0x222434a46f9802a 0x6400a87090b5e 0x137a40ac6fd001e) (w 0x15fc206887188ca 0xf2424f89e70aee 0x125c40a854f1146 0xb8416686bb0276)) (q (w 0x16cc33c86f905be 0x1b9c02086f50e12 0x5400c800f03d2 0x11945b246f989fe) (w 0x1bd427f86f90276 0x123c1e140418082 0x2aa400e44ff892a 0x3c0f486e70082))) (q (q (w 0x10637680150032 0x3c02085a90d25 0x1c2237cc0150032 0x7a437386f9136e) (w 0x7a600a8019001e 0x191237cc48f131d 0x54020869303d2 0x1a5a020c00f0032)) (q (w 0x112a0f4c7f50b5a 0x39c57d464590a6 0xc5c34a4815847e 0x16cc42c490f8b62) (w 0x7a648781e892df 0x7a4487c5a90d0d 0x119406d89a883d3 0x25fe33c898f092e)))) (q (q (q (w 0x19e405f84650ba9 0x2ab429983590dd2 0x25fc33a88cb05c2 0xee41df83b304ee) (w 0x14cc37445d58082 0x19e41ac844292ff 0x7a403e81430082 0xecc1dc85d51416)) (q (w 0x1a5a4c8c041077e 0x17cc28d862d0526 0x32406188571026 0x9fc2cc859b0232) (w 0x29742e288d513fe 0x1acc1ac857308fa 0xecc1dc81e900fa 0x254a52bc041077e))) (q (q (w 0xf34061859f10ae 0x22544bf88d509e6 0x19e452b815b0cea 0xee41df81e900fa) (w 0x56a52bc0410766 0x5640a1c1190286 0x1f433c85d51416 0xefc1d983b903d2)) (q (w 0x14cc0a14aad8082 0x17545058aad14ae 0xefc0f4807d0cf2 0x50e02083b30772) (w 0x804090c0990241 0x1756532850503b6 0x152410281db0241 0x204c1cc839d0baa))))) (q (q (q (q (w 0x271c4bf869d0232 0x50c05f843f01b6 0x15cc0d586791322 0xecc1dc83bf06b2) (w 0x204a090c2770082 0xbcc1d141438a4e 0xe8a179c437040b 0x15cc17980730b1e)) (q (w 0x282c337835b06b2 0xecc1dc81e900fa 0x281a179c041077e 0x41407f864b01c6) (w 0xf6c04d839989d2 0x19bc17985210d2e 0x7a403e85330242 0x1041df83b30772))) (q (q (w 0xbce25387e88137 0x135423f82370482 0x10644c0838f0b02 0x121423f82f2846f) (w 0x160426b84d50436 0x30c1cc421b8af6 0x192c16e8821140e 0x1ec434b84e912ea)) (q (w 0xd6c1ac840d0826 0x1acc11b869d00e6 0xefc0f4807d0a66 0x19bc02083b30772) (w 0x23c10d42418242 0x14cc35982410b02 0xecc1dc81e900fa 0x11945058041077e)))) (q (q (q (w 0x1041d983b9077e 0x8dc04d869c8437 0x1f429986b31416 0xefc1d983b903d2) (w 0x289c03e409b8082 0xefc1d983b903d2 0x86c22580bf0082 0xd642b981430cea)) (q (w 0x48433780410766 0xe940398436846f 0x26c33a4241873e 0xd642b982410a4e) (w 0x1041d983b906b6 0x181405f81210cde 0x8dc13b8359088e 0x50c08c409b8082))) (w 0xd642b9809b0436 0x1041d983b9077e 0x26e33c81210cde 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,981897982156251301),(3,16108069005),(4,1026920227353051177),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,1044953874094424145),(26,108313439338637),(28,7342691439533838475398),(32,1335409),(35,6174548013),(36,7969952807730374049939),(37,56631425687559),(62,981902380337037398),(63,8523595835),(64,66498779238544706290983045),(65,314465183056012789434441646124),(66,8301958157414907936913),(68,544753163818933820264635596944),(71,6778396717),(72,3691323399),(77,657599221734449205),(79,118211795656837),(88,959372835784401053),(101,22542538678277),(102,7822234725107067043972),(120,47832917008403),(122,391843407506776071),(124,125359158239381),(131,2878034374362090676251),(133,55528558764037),(134,10940022939),(140,1026940575633997924),(141,59244043540070734152605789),(143,103914654621847),(146,1031430430090764457),(148,108312969494662),(149,6375858196),(151,125908847091925),(152,67076987953229),(153,972895730300346391),(162,66498890031566697129222185),(163,1085493419378909320),(164,69825498677335),(165,9445881516150992003248),(169,29140413947945),(171,18135842856281025699545094),(173,125908847075476),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(180,70124486732196270763475077),(188,810742502202318980),(189,1026919682631073957),(190,1026915284316102788),(191,1026919682362613892),(192,1026919682631049348),(194,17531453724441157293981700),(196,8560320682272401825812),(198,463926292795170823),(201,17531416839961858464342022),(202,10847144917140509089798),(203,88859811120687052333850660),(206,8892371076208741654664),(211,569509848836932696514374058118),(212,1035927981531652230),(214,314470019054515717622022332438),(223,3763527634444456624148),(224,846776247090577545),(232,1044961021658767556),(234,9445818456959310536864),(235,9371815281487770419216),(236,220455974060076),(240,1819524072808636460),(242,103915929854108),(243,32946955232168386857746478),(244,968354193227153521),(245,77380144857966263972266129),(246,102266259734690),(250,3691397158),(258,1044949476048404500),(266,62127776063527),(268,8043748802220791185540),(273,1035927981732978822),(280,38386973868998526354579500),(295,8523620381),(298,633883637795502616463772221585),(302,633902376256405123706014400657),(304,8892109854234201129096),(314,17531416866987303042596868),(328,67706967156864588527878172),(329,508963389318750249),(330,33853944789827131569438764),(348,8892375587506359509128),(352,117659958689812),(355,2398292923806778572806),(357,1819487788119474205),(361,3689740663647176556573),(363,572007736318550042),(370,55617339782623201728381015),(372,869298643609600157),(373,7859141737249185743005),(378,1013428127954018461),(379,972891881875767367),(383,33551012273072582468943916),(388,51682885509175),(397,55531578957860),(398,869299743725289634),(399,1148524020670759074),(406,3800484178484821196847),(409,27203708975711765798461486),(411,38387490413871833339609132),(414,77379554481080115716956305),(419,53332152950839),(421,47832715681845),(428,887298196832829572),(429,896305396087570564),(439,127558718234757),(440,1044961021926867077),(441,9408924968811891458255),(453,8191327264457945694343),(454,1035945575865442438),(455,6510190609),(469,4021845122763840700453),(470,2545884884747247853574),(471,224306412503116),(473,923326993851793540),(475,8560329651539981877303),(476,932334193106534532),(478,1918587496001439866886),(479,986377388634980484),(480,3763487110841554223108),(481,119860593524899),(483,7248535643),(484,67077793497165),(491,14026547294),(492,1085493418707820751),(494,33854018585804027250196524),(502,14832099425),(507,38387453479846891496267846),(508,125908847100117),(509,1153061706366836926),(510,633902075796053850299794063534),(522,56630687752199),(542,3320801288470640820242),(552,8560226106682240589895),(553,463918595811434566),(566,441403896880578610),(568,1144034165945630846),(569,423388948615282714),(572,9445746396066468855963),(576,1837530776884461597),(579,62128917159965),(594,906210194089666827543604756526),(598,572024229798355023),(615,8523358267),(625,77379554490085665703985309),(630,59380406452284),(637,14966988897),(639,1013431426489106595),(652,1085497268072390820),(662,224307956162654),(663,56631426015279),(667,34156176249234388490338350),(677,130307430383788),(686,906210496653181138927253831743),(690,8892407130847169839230),(695,9445881507353221144751),(696,1144045712428351662),(699,69827176046639),(700,69825296998447),(709,14832099436),(731,7248248891),(732,69826371084375),(733,1085473625552068770),(734,8523358261),(741,549494686050787357),(744,132505782591621),(749,69826371108911),(758,213856219611140),(759,8523276326),(760,216055242866692),(761,218254266122244),(762,77380144857964065150337196),(763,213858904293420),(764,1819489987478298665),(765,222652312633348),(766,224851335888900),(767,454892702644117542),(769,3252489),(771,6778658893),(772,108309479465020),(773,959372286095548468),(774,69823350833199),(775,869296994543542434),(776,959366236432547868),(777,117111142457365),(778,1080983771162443888),(779,7859209291242790887558),(781,3219749),(782,3252517),(784,3350821),(786,3252519),(788,216057927548972),(789,14646976032994075500562),(790,217707194990636),(791,990388907281733631615105925138),(792,222105241501740),(793,224854020571180),(794,8560262142083711697029),(796,7248552027),(797,4362469421),(799,213861052039244),(800,216060075294796),(801,220458121805900),(802,990910679573102614),(803,1918587496001439842308),(804,9445818463005818880111),(805,56631627628551),(806,8892375597402098376839),(807,972886384317177865),(809,77380144799411771631214737),(810,3252549),(811,3318085),(813,3187015),(815,3252551),(816,3318087),(818,222657145061452),(819,532539),(820,217709342736460),(821,3318097),(822,125908511531156),(824,463926290647785513),(826,1026900988382969956),(828,116558031536260),(831,864771401797632064),(833,972894630655205523),(835,1143994578694602878),(837,201761591705604),(838,1080944183911415920),(841,963850593599782998),(842,819735405523927094),(843,1035908187637710950),(845,9445818464106941382765),(846,657604719426961424),(851,54429382639636),(857,7248240693),(860,9408924972660719100111),(866,1008886589873487968),(872,1220695),(875,77380144655275140729553056),(877,77077913200372033191690400),(879,463926291520200745),(881,222653050953734),(883,810728206269186100),(884,486444288650321940),(885,463918595073040425),(887,90713400713236),(889,117108927635517),(891,56627600588807),(892,125909182669013),(893,463901001746030614),(895,9445746396616023343249),(896,887268506998317097),(897,5839044627),(899,47831507435527),(904,3726584609449915523078),(910,62129789706317),(915,495452588020785190),(921,12027736546106338050089),(925,15089900570890291265540),(931,906210194052786850746367066150),(934,77077323039681759478710324),(940,35738154917939),(943,32989040254996),(944,8523358268),(945,8892344072204706979976),(946,250093509938992619872183500836),(947,222657480679500),(948,8855473082259450224692),(949,959367887847760005),(950,98966516015165),(955,69825297244231),(961,69824827506767),(966,807167736727741344533778341910),(970,5838807047),(973,1787976883573506052),(976,391843405627465735),(977,67076987822125),(979,4362567735),(980,8523595838),(981,8523595831),(982,6383316631413488566420),(983,1153061705090981983),(985,77077323026176458423279776),(986,6510272582),(987,463909248217432086),(988,8523620407),(989,6510329933),(990,5838921748),(991,102265387180181),(992,67624126308374),(993,51682885394454),(994,34088551882774),(995,47832917008437),(996,8523579452),(997,47834259308599),(998,123709488226454),(999,118761551470725),(1000,3691421725),(1001,60480052568134),(1002,201766424133708),(1003,8523726942),(1004,30240126828564),(1005,572017632124526614),(1006,47832446959624),(1007,123709555384525),(1008,8523726910),(1009,3763563672035219521540),(1010,30240126607365),(1011,990910679573176468),(1012,3320765255823988736044),(1013,959370087072440467),(1014,7010591510958125162646),(1015,56631627382820),(1016,69825498669118),(1017,26391030702085),(1018,69826572509246),(1019,1144045712428294318),(1020,72846562326919316090921136),(1021,77380144857964063808397509),(1022,26391030841361),(1023,8892199939422498898056),(1024,67076383744029),(1025,454896551270359060),(1026,8560262135479393812500),(1027,62126769537041),(1028,127558718496932),(1029,33854018585810625662386222),(1030,8523358256),(1031,14966317111),(1032,9445818456959444811989),(1033,1080991469287342276),(1034,508942496181968945),(1035,32989040255012),(1036,56631627227183),(1037,62129185456164),(1038,572010484829044787),(1039,10846928735012546469897),(1040,41786072432646),(1041,8523620432),(1042,8523710556),(1043,72846082535910472508784797),(1044,1080989267109191734),(1045,77380144857964065150599372),(1046,4362510384),(1047,47832446869511),(1048,712712),(1049,62128917299217),(1050,14026547292),(1051,12684574812),(1052,2751643665),(1053,50581897388052),(1054,1237012),(1055,67076383940677),(1056,11878801470),(1057,6308945939),(1058,508966138299514948),(1059,869298644079460514),(1060,101167217877140),(1061,56629010030633),(1062,69825297104947),(1063,963849490866184201),(1064,5838635027),(1065,1220630),(1066,4362526758),(1067,391858250309730311),(1068,67077793423452),(1069,3556835333),(1070,6174507059),(1071,50581561843732),(1072,8117526766908999114802),(1073,9371909852130196578344),(1074,67077793030189),(1075,35738154770449),(1076,4095641094161963606038),(1077,1085491219550183581),(1078,4362469405),(1079,8523538497),(1080,8302034753247149424800),(1081,4362526749),(1082,495452589698629654),(1083,572024230469492830),(1084,14362534021),(1085,60480052568102),(1086,8412562077158187901096),(1087,6789217052029113639004),(1088,38387490413869084560539692),(1089,12281954406),(1090,51682885427219),(1091,47832447107091),(1092,8523538487),(1093,51682885427238),(1094,633883637574137181230851137681),(1095,9445746394417000456352),(1096,77380144799408473029337248),(1097,67077793423420),(1098,62129185521700),(1099,139652338819167),(1100,959374482702590012),(1101,8523538494),(1102,846777897163235461),(1103,846777897163456533),(1104,14966317118),(1105,69826572509278),(1106,9445818464106740195504),(1107,8302021240249378193558),(1108,62129320009764),(1109,125355601207437),(1110,864795044049420444),(1111,1031441425005715589),(1112,62129655373895),(1113,10773132750418941878293),(1114,66497856797758229383905413),(1115,56631627399206),(1116,67103352950434537419497510),(1117,1080980468465541161),(1118,819740898450972726),(1119,1035913683047817277),(1120,47833118335014),(1121,6510329885),(1122,62125158727697),(1123,454896551270432809),(1124,702640713217318928),(1125,508962287257034793),(1126,12684107824),(1127,292768064330915862),(1128,213310356627460),(1129,30528697710525211388223525),(1130,59380406648868),(1131,62128917282893),(1132,1220616),(1133,8892375602351109095620),(1134,7674638256168252833814),(1135,255033179546539802133392408580),(1136,8523620444),(1137,7121271971551084273725),(1138,4161200178),(1139,450580),(1140,1837530776884428881),(1141,32989308690452),(1142,62129185767492),(1143,35737819275286),(1144,69826572492860),(1145,2751700997),(1146,495452590638030889),(1147,6510313563),(1148,6174507067),(1149,69826572509271),(1150,990910129817165981),(1151,14430142566),(1152,69826572197929),(1153,62126769537065),(1154,139652338819164),(1155,19345063877848428137775132),(1156,508966136890007593),(1157,4161200147),(1158,17114095718),(1159,968354193227153534),(1160,869298094457921700),(1161,47833453936695),(1162,59380540940324),(1163,1026918033095172228),(1164,132506520756388),(1165,450568),(1166,4362469423),(1167,4362526768),(1168,963856088674582614),(1169,463924642386993193),(1170,990910679572979869),(1171,55531914371117),(1172,1842020079101992969),(1173,77380144799411770892746909),(1174,56631627358255),(1175,8523620411),(1176,56631426293839),(1177,9371972879435973804068),(1178,572019281391935567),(1179,3542180230654153293840),(1180,6510215247),(1181,12027772588649064611918),(1182,463906499438460975),(1183,1459208065340743689),(1184,97926976340410231442186276),(1185,69825297096763),(1186,6174498845),(1187,4132476041012858945552),(1188,463901001544548359),(1189,56631426162767),(1190,8892371098751481725124),(1191,67077457584181),(1192,6510313559),(1193,342311506240749574),(1194,869298094457921684),(1195,14315177864286972772396),(1196,4630847493),(1197,959375034069352613),(1198,19042574141505591390339090),(1199,69823350931511),(1200,56629546868774),(1201,455617248938158362201187606598),(1202,30239858483222),(1203,9445746397715736682656),(1204,1035950524204638342),(1205,62129789771824),(1206,6174548027),(1207,69826572492892),(1208,722987208006830026910370938884),(1209,77380661380308928101482672),(1210,59380540940356),(1211,999917878961578119),(1212,62129185521724),(1213,1044961020786016365),(1214,77380144830940816776732848),(1215,508962286787174420),(1216,62128917282833),(1217,572013783363805225),(1218,7969952820925654245509),(1219,8412544059460069523588),(1220,61579161427984),(1221,68010194880076613185478804),(1222,8523726935),(1223,125909182677205),(1225,9445818463007429894320),(1226,6510305367),(1227,1080992018975752295),(1228,16040583295),(1229,120960776315013),(1230,3557007382),(1231,9445881516150320775343),(1232,6510272541),(1233,990910679572783237),(1234,9445881440274957778999),(1235,9445881516150522241214),(1236,125908578640020),(1237,8892199937773231456420),(1238,12818243634),(1239,3557179421),(1240,1062977070777933988),(1241,4161200181),(1242,44531697459215),(1243,8523276341),(1244,129757943210197),(1245,5838921736),(1246,574473998380395573308752715798),(1247,986407079945396372),(1248,62126769496081),(1249,4362584093),(1250,69826572509239),(1251,2751627281),(1252,1031448024491663508),(1253,745559),(1254,1148541614803345562),(1255,571992890495377430),(1256,35737685082148),(1257,572017630178107414),(1258,27203708975713965023117358),(1259,12818325564),(1260,8892375602351109079176),(1261,13503584177088541343783),(1262,30829748465705265861550086),(1263,98967322140813),(1264,846777347407683732),(1265,67706081564503874487107636),(1266,4362584117),(1267,38386900045993434027507756),(1268,423386197419933718),(1269,72241878047170970334658756),(1270,1837528577726980174),(1271,30829305680793252013326340),(1272,887308094182588581),(1273,88859848212345678522023942),(1274,959366236768223379),(1275,123709689569415),(1276,51682885484599),(1277,67076383744045),(1278,8523538514),(1279,50581092057133),(1280,391858251249369095),(1281,2140029502323630850052),(1282,8892402627796626940069),(1283,1475820599486753849348),(1284,1044953874766004359),(1285,1008926177124515936),(1286,3320765255821304053764),(1287,1026938924687958057),(1288,1819489987276906525),(1289,77378373754336014173970577),(1290,495452587550883862),(1291,454892702778335252),(1292,586853704731351957705168593062),(1293,116558701961237),(1294,3542193746400837730332),(1295,247606143699950350403966746630),(1296,1144013267573112852),(1297,572024230469533775),(1298,3984951620871116988437),(1299,712724),(1300,218254601764868),(1301,1783478785128718412),(1302,7423676388582859890083266424193084),(1303,8117540287063663362181),(1304,140203839586406),(1305,120960574726277),(1306,1013430876733210772),(1307,9445746397715535364256),(1308,4169455102501000265774),(1309,30225285519868054475153412),(1310,178674532204588),(1311,17531343052985563626119172),(1312,3763541157889266212870),(1313,463901001410486280),(1314,463922444504588329),(1315,1783487578738401321),(1316,69822679662614),(1317,342311508388257798),(1318,3959857188),(1319,217707664891948),(1320,14610114074992253001772),(1321,201764276387884),(1322,441397847687389234),(1324,8523710524),(1325,33853944789819433645621292),(1326,7248511027),(1327,2089231806845364757556692634476548),(1328,255033179546553315131432206357),(1329,105010273116201),(1331,14026793057),(1332,1144037465016746079),(1333,88255311515560969450618884),(1334,238715522013962260),(1335,490918750682685448),(1336,3557105669),(1337,6510329947),(1338,1085497268072390852),(1339,98530332310453589293457414),(1340,72846082535909922618753184),(1341,9408852910117267865652),(1342,1819489987813892140),(1343,7248248883),(1344,981897982156128310),(1345,1144038015041675390),(1346,557138912068617926374031491174),(1347,1157565304919687264),(1348,9408708777335999340706),(1349,1085493417432490153),(1350,981897982156111924),(1351,32644391690834856225513489),(1352,981897982156013608),(1353,77378373722800370482413725),(1354,59379802447925),(1355,67623992074276),(1356,756690503667785768),(1357,50581561843748),(1358,101167217795220),(1359,9445746396616225120463),(1360,9445818463006959730857),(1361,4362584123),(1362,90716622331972),(1363,1476534279),(1364,5838905373),(1365,7969885260327395508244),(1367,9445818464106471358633),(1368,508963388110798895),(1369,8449478080004202184840),(1370,35737685041172),(1371,572024230469156911),(1372,490925348289396781),(1373,572024230469533743),(1374,5838888979),(1375,477900472504155614534926876822),(1376,574473699359187614263772512390),(1377,58337681405931764137042065),(1378,1044953874765512773),(1379,572013783364001814),(1380,508963389318815791),(1381,1013431426018943123),(1382,62129655373872),(1383,30829305680793252013350916),(1384,77379554359464781218594973),(1385,132506654990502),(1386,1122391),(1387,1008911878170869847),(1388,97314363261008),(1389,2398360480549229871108),(1390,9445818463007429730480),(1391,1044949475913162761),(1392,1044936280432255139),(1393,31133160660864922755940356),(1394,56631157776391),(1395,34154294447124747430969348),(1396,418872699906048006),(1397,1153054011261837488),(1398,9445818460806728515759),(1399,8560226112736332939399),(1400,38085258954455229361668140),(1401,224853684822022),(1402,47832446976007),(1403,69826371108929),(1404,9408920465212465315952),(1405,292768064330891286),(1406,8117540287062857785477),(1407,14905261979071758606377),(1408,69823350825001),(1409,127008962683044),(1410,62127776047141),(1411,1824005680592560149),(1412,69825095983126),(1413,756683909819277361),(1414,47832447229981),(1415,1080949679992791093),(1416,17115859112718429925053224698771554308),(1417,56628540252201),(1418,4706073680802127392052589865738396),(1419,77380144655278989490167977),(1420,47832447131665),(1421,3557007368),(1422,14942254543110095839236),(1423,810733704968315012),(1424,9445746397716005167309),(1425,88258853303950413241057284),(1426,1153061699789250623),(1427,8855473082259450028084),(1429,508963389520404559),(1430,1080956829100482672),(1432,486444291670188037),(1434,103366442524759),(1435,572013783363928119),(1436,292764215100547094),(1437,405366852517289988),(1438,7121298996998146695318),(1439,29139809837073),(1440,22541464928273),(1441,69827176570927),(1442,30240126844950),(1443,180229),(1444,217709476847662),(1445,72846230199948242965946439),(1446,68009752068149049088393352),(1447,15906349148),(1448,279807093676060184251115978796),(1449,7121258459653295325332),(1450,15503482966),(1451,8892375584756775329955),(1452,25994783133577488414113798),(1453,463926289976598566),(1454,508967237810921513),(1455,14831943740),(1456,65289853238753650522161189),(1457,132506520821923)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742109,get4 s2742109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f424486110891 0xd6436884468243 0x254450541438cf2 0xefc0f4807d08ca) (w 0x50c02083b30772 0xee40f4807d0cf2 0x50e02083bf0766 0x110c09084651415)) (q (w 0xd640a1847d0cf2 0x1041d983b9077e 0x217a04dc09b0dce 0x1fa20a1c2e1018e) (w 0x120c16782e31576 0x166c22b41e98916 0x40c1d681048437 0x7460e88812846f))) (q (q (w 0x18cc51c82e30b8d 0x179421a833c8483 0x8ec53785c685bb 0x7a4449423b85c6) (w 0x14cc2d988251446 0xbce06185f083d3 0xcb6274852f0659 0x3c607887c70c8d)) (q (w 0x1d940d981f1147d 0xcb4198832b057e 0x21ea0d9c4e90006 0x5840d789090abe) (w 0x16cc34886190c0e 0x18cc2fb87e90b7e 0x13ca001c2bb0006 0x249c49680030b7e)))) (q (q (q (w 0x2cc2d2846f0366 0x13a408180ff0186 0x2ce42e88c68007 0x135a0d9c8971185) (w 0x108450242bb890a 0xff2002c0050aca 0xafe0ed82010416 0x28a19ec03b15f9)) (q (w 0x28e09b80ab07fe 0x27ba1ccc65506c1 0x9a44e8439d8186 0x1e9440d8798875b) (w 0x16c402780f687b7 0x2a0c3e683a1016e 0x1f7c247821908e2 0x3fa1fec4610e12))) (q (q (w 0x1d2a099caab0266 0xffe05f87d90b62 0x34434383870265 0xff43c883ff0e6e) (w 0x4bc1b5846102a2 0x1dec3368037017e 0xa6c10e88de8267 0xd743f743fd8f8a)) (q (w 0x1e640a88853088e 0x117c2d6879f01ba 0x104e01b844687ff 0x28c35b403b8076) (w 0x126c24984711072 0xb8416a86d50eba 0x80423e80dd1536 0x1c840a8873702f6))))) (q (q (q (q (w 0xcf2051c0311156 0x1c8450780a308c2 0x5fa051c3ff0f22 0x1e44051817b8012) (w 0x28e390844d07fe 0x5ea1ffc7ef0f3d 0x5ee0998721089a 0x1dec0bd84610075)) (q (w 0x5ee22f84128077 0x11c434384c50715 0x111c24a848f01a2 0x117c0bd817f0886) (w 0x5442d683fe82f7 0x5ec0bfc35d0f32 0x4cc051803b0f22 0x2f4343403b8ef6))) (q (q (w 0x11d423b845d070e 0x5ee099817e8147 0x112a0bfc3ff0f31 0x41406e80bf0146) (w 0x108421484710206 0x1fdc50240a3873e 0x1a0c0c0438b83b6 0x28c1c283910716)) (q (w 0x174018806d0d0e 0x2ba426b40a38a52 0xaac3a587d90322 0x80415f81cb0bd6) (w 0x2b434187370302 0x1e443cf81510d0e 0xb2c36a41818306 0x11f424986571536)))) (q (q (q (w 0x5b419e83610e6e 0xf3c10f8181003e 0x13d427985130fa6 0x10a43cf847109d2) (w 0xdfc1c28387081a 0xe941d489d906ea 0x1e640a885290146 0x1dec099803b02f6)) (q (w 0x28e45487a48077 0x54401d85ad0f3e 0x1dec23081330f32 0x7f40fb83308077) (w 0x1fac0cf86868267 0x40c02e87fe82f7 0x16bc3cf82a30146 0x3740a8816f0f32))) (q (q (w 0x2fc4c34181854e 0xa9c43c82bf944e 0x60601d87870302 0x119423e89050f21) (w 0x289c05f89a902b6 0x1dec01d87870302 0xb2e4a887908303 0x56c19ec46508fa)) (q (w 0x2ec09143859352 0xb841404123816e 0x224224438b818e 0x98c13285e7092e) (w 0xaac18e8a93069a 0xe3c57187b48113 0x4ec09b87910d6e 0x5e42d7879f0112)))))) (q (q (q (q (q (w 0x5441c586d50e12 0x19a21c8c7371396 0x1ed42f984d507ce 0x1adc02f8897071e) (w 0x4ec09b81030f22 0x4421ffc7871396 0x1eb4091812708ee 0xe440ef820907fe)) (q (w 0x1e1c1c586d501ba 0x32406180bf02a2 0x44643c8737107a 0xfbc54d89ed0b8d) (w 0x1f0c06484570e76 0xa042ce85a304da 0xb0c2d7879f04f6 0x3740c087370222))) (q (q (w 0x1dec01d878702a2 0x13544da81348223 0x225c17c86b701d2 0x9943c3834f111a) (w 0xaac38488270f22 0x2d1c571879e8247 0x1ed442187bb0342 0x225c15280e91396)) (q (w 0x6061558787067e 0x4d41f3809d128d 0x1ed408184d50f76 0xbe407489cb0956) (w 0x1e440918181069a 0x1c242b98265104e 0x1ada04ec2ab0f0e 0x2a4c09b88971066)))) (q (q (q (w 0x1e9438484cd0bce 0x49c10480888247 0x5ac05187988113 0x67c1528883063a) (w 0x22401b80cf0d0e 0x48c3c884970276 0xe2c36a8709013a 0x22615581510e6e)) (q (w 0x2241038abf05d1 0xe2c36a87090556 0x184a044c1510e6e 0x81c54d828113e2) (w 0x2760a887370586 0x1adc051c0e91071 0x125c1654123826e 0xdc09ac12708fa))) (q (q (w 0x4d20c0c9df02f2 0x5441c586d50246 0x81e4e38720826b 0x1743c884310155) (w 0x3a43e18101112e 0x2fc13f82070d6e 0x48c0c08201026a 0x22439089df013a)) (q (w 0x54439b838b0daa 0xcf422440898f0e 0x2fc424895b088e 0x1e1c15380e901fe) (w 0x211c0bd409d8112 0x5b418e87ed054a 0x224153809d02ce 0xec3bd87090222))))) (q (q (q (q (w 0x27642982888113 0x272088ca691085 0x1d2c01d878701de 0x254a04ec2ad0112) (w 0x1e7c0bf8915079e 0x30402e882f033a 0x3bc0a880ff0206 0xf6c01d87870f32)) (q (w 0xbbc36a82c3055a 0x5bc04e8709108e 0x2760a880890e96 0xb3446f8af513dd) (w 0x87406180c905be 0x1f1c14d87d9102e 0x6ac04e873704d2 0xec3c380ef02a2))) (q (q (w 0x61204ec0890e96 0x54c06180c9059a 0x9a414d87d9102e 0x3bc0a887370247) (w 0x1ac1d141358e42 0x3441c2406b8712 0x1a2c2af417b8f0e 0x6dc50a896500ca)) (q (w 0x62c1bb8887036a 0x1aa0c0c0ef0dd6 0x20e435b42018866 0x6043cf82018402) (w 0xdac0bd8687007e 0x3bc0a881770a46 0x8020bdc5730f0e 0xfbc52042018a3a)))) (q (q (q (w 0xb2e22a8457040f 0x142cf853d08ce 0xd741b284f509f2 0x2c01f817d0402) (w 0x141c3cc872102a2 0x3d416542018a3a 0x16842cf853d08ce 0xd9427a84f9000a)) (q (w 0x141c0a8835d12b6 0xcf434140058a3a 0x5cc34380d10892 0x1194534845881eb) (w 0x10cc1d183a906ea 0xc441c87870d6e 0x80400280f502fa 0x5ec3cc80ef0a3a))) (q (q (w 0x3d63908787026a 0x3d43cf818d0301 0x1c840a8817b0f32 0x3d62b98787026a) (w 0x5ce171853b0b99 0x15fc29c8a2b0835 0x1a3c33985610afa 0xfbc39986610cbe)) (q (w 0x87422b818b0362 0x3c4421843b110e 0x19403080ef0c8e 0xd7427a879882f7) (w 0x6362cf84471352 0xe9c1e0836b132d 0x115c1ba83ef0742 0x1194218818d08aa))))))) (q (q (q (q (q (q (w 0x6c44d087908363 0x3fc05f817b0182 0x26ec02e806100ca 0x3d43d288c50d6e) (w 0x274390813504ee 0x544044874b01de 0x22601d87870ef6 0x1e1c04483470eb9)) (q (w 0x143cc409d8076 0x6043cf894d06d6 0x6ac07781510ae6 0xb1c0bd400588ca) (w 0x231412281bb036a 0x215c1ba80050f4a 0x1e44232818d08ae 0x1d7409180bf013a))) (q (q (w 0x1e1c0a880ef0112 0x3bc07f877b0076 0x2d7a002c03b0f0e 0x24ca07ac15b0586) (w 0x171c39b859902de 0x65209ac151102e 0xa6c314862315ea 0x3bc14c830105f6)) (q (w 0x1fa453e88ce82f7 0xf1c1e682d90cca 0x1e6452e85c709ee 0x5441d6873702de) (w 0x16842ce80050e42 0x168c22b83ef04de 0xec3c380ef0f86 0x16420c0c0890eba)))) (q (q (q (w 0xd744ec89eb037a 0x14a4217850702fe 0x14cc29f87a502f6 0x1cdc0b787990a62) (w 0x1e1c044875d075a 0x1439081510076 0x1dec04e879108ca 0x245416c817a831b)) (q (w 0x5bc3cc818d026a 0x2243ae83ad0e6e 0x1c840a8803b0f0e 0x14a446d4135800a) (w 0x14cc1ae83750f4a 0x168c0c084f508ae 0x1e4423281350b42 0x1cdc0b78799013a))) (q (q (w 0x3bc0028721075a 0xec3c3877b02a2 0x111a002c0890eba 0x27641cf806d0c2e) (w 0x14a43848465085e 0xbac16d86d4813b 0x1c2411682530662 0x103444b84d4826b)) (q (w 0x1e442f581350b2e 0xaa43ae8529013a 0x13d404ec35d0e6e 0x93209ac1510b42) (w 0x17ec31b80ed154e 0xcac10b86310c52 0xa04064817b8662 0x4d416a826d04d6))))) (q (q (q (q (w 0x1d743c381510e42 0xb5438841358f4a 0x87415e8a3c8303 0x6d4194810b06c2) (w 0x17dc13985ec831b 0x25640d8c3610ca2 0x54401d878710ae 0x13d40c6822f0b46)) (q (w 0x544044875d0b42 0x8dc32b893e831b 0x196c3c641bd8bf2 0x19440c380e31086) (w 0x42c1b081b104ea 0xb2416d81bd036a 0x13d442b8181031a 0x14cc29f853d026a))) (q (q (w 0xec3c3877b02a2 0x143a580890eba 0x4d629885a30b42 0x8743188abd0bf5) (w 0x6d4032832f057a 0x168c0a888570376 0x17dc16487588303 0x2243ae85410d02)) (q (w 0x114422b4187826a 0x10cc29180e31086 0x18b416a862b06d6 0x61c1e8896d0b92) (w 0x91411786b70f4a 0xec3c381810486 0x167400280890eba 0x1dec09a87990b46)))) (q (q (q (w 0x61e044875d0266 0x17ec07687670f85 0xcc419582170c62 0x2a6c06483d10266) (w 0xb54136826b0502 0x61c390816f0e6e 0x1e1c0a881350f32 0x3b6044875d0076)) (q (w 0x8bc3168abd0c55 0x35c4f087210302 0xb2416d87370daa 0x171c4a782c305b2) (w 0x1e1c3bd859d01da 0x1d2c044875d0076 0x35c0ad40ed800a 0x274439b82db0daa))) (q (q (w 0x8742fb413582a2 0x13e41b0832f0ca2 0x1e64085831b036a 0xb642e2847d026a) (w 0x35c4f087210592 0x1d2c16182db0daa 0x3b44e88737000a 0x1dec044875d02a2)) (q (w 0x60624b89c8826b 0x170449989510f22 0x1b5406b81350b32 0x3b44e8873705b6) (w 0x1e1c044875d02a2 0x1d74198877b0076 0x23344f041358112 0x4e408841878da2)))))) (q (q (q (q (q (w 0x1adc31882610bf6 0x1740308067043a 0x42c0dd81b50f4a 0x5d410487990a66) (w 0x4460a887210f0e 0x25420c6c4971315 0x63419887910b86 0x4420d8c74b030e)) (q (w 0x6c409983310592 0x1b543a58187065e 0x1b5406b878710da 0x1cdc002813510da) (w 0x1dec0a880ed13a2 0x44601d80890eba 0x135c26983e90839 0x125c09c8126826b))) (q (q (w 0x1e6429e81350f22 0x1adc06b81750412 0x135c1e58134830f 0x35c0c3818d0f22) (w 0x90c12285f90cd6 0xb242e189e10e42 0x35c002874b0586 0x54407689d10e6e)) (q (w 0x4443bd80890eba 0x14f44e58a40830f 0x2d2c1f787990006 0x191c421843b08ae) (w 0x18403280e901fe 0x1adc3d284331062 0x3b44e88243048a 0x1e1c3bd811102a2)))) (q (q (q (w 0x44c044875d0076 0xf6c04e817e8007 0xc390816f0b5e 0x54407689d10e6e) (w 0xec044875d0ef6 0x61c29880050e96 0x125c09c88708007 0x210c2198791093e)) (q (w 0x18403286471312 0x1adc3d28831144e 0x27443908243048a 0x1d743bd815101da) (w 0x44401d87870112 0x1740ce409d8226 0x24541ed88310f3e 0x27843cc82eb0586))) (q (q (w 0xc04e816f0552 0x274439b870901ae 0x1d743bd815101da 0x1d2c01d87870112) (w 0x23c0bd4003800a 0x5bc3cc83db0ae6 0x17e2002c1510356 0x1439080610dc6)) (q (w 0x199c5138b470182 0x1b5416d80e91062 0x274439b81110006 0x544044875d01da) (w 0xd2001c03b0f0e 0xb6c43340058412 0xab413281c4806b 0x22624984448077))))) (q (q (q (q (w 0x2b7204ec0d10889 0x14942cb40ed8a8e 0x1b4422541118a86 0x61e02e88d882ff) (w 0x6361d883bb0939 0x67610c837f0021 0x6c621684251519 0x36a04cc2290131)) (q (w 0x28c35041bd8016 0x11943944201827a 0x6c412386a08433 0x1384206848f0afe) (w 0x228c24f821909ca 0x1cc439487350ed2 0x1f5c24f8a368363 0x8662c6854d0e52))) (q (q (w 0x14c4412847d03a9 0x8040d8842f0432 0x6b20d8c70b0e52 0x1f6c50a844f0a16) (w 0xaac39180ef166e 0x22241728722835b 0x1cc439a8769035a 0x15343eb41ad897a)) (q (w 0x6b41328aaf0433 0x2c9a0d6c1b1097a 0x17120d6c1ad0bca 0xc441208a39091a) (w 0xebc321867d0632 0x17ba114c5b30363 0x95c2b842378316 0x16c439142438b1a)))) (q (q (q (w 0x1cc40338a4304a7 0xd4a130c22d0e16 0x9bc0c2426d85d2 0x12542648a8c84e7) (w 0x91c3fe427588ea 0x90e1218596857b 0xba417885670be9 0xb2e214897c858f)) (q (w 0x20d204cc4090131 0x1db43d342eb88fa 0xc5c3b487e08603 0xcf618b87e08653) (w 0x107c546848f0e51 0xbae1ea82eb0e5a 0x29d219fc3050bad 0x13a447643478a8a))) (q (q (w 0x12e0258948869b 0x1c8a1c2c4b115ed 0x238439643918f72 0xc0c39143ad88fa) (w 0xda404383e287ab 0xffe1338a1287b7 0x22a204c55d0bb1 0x2224391420d841a)) (q (w 0x139417584e08827 0x165c2f08570883b 0x33c224442d8b22 0x17940f5443586d6) (w 0x125454641eb84ce 0x113e0fc84f8886f 0x175a228c3ad0889 0x14f444087e90a5e)))))))) (q (q (q (q (q (q (q (w 0x16cc336872f09d2 0x164c132826088af 0x1da40f585e50d42 0x115c25b87d70a9a) (w 0xb8c39288250a62 0x1afc3e4876d059e 0x2a342d6873107ca 0x11f41758497091e)) (q (w 0x1f9c130c44508a2 0x114424a83ac88a3 0x4c0de426184c2 0x110c01c847a837b) (w 0x3fc07382528073 0xcba129c261017e 0xc1457d895f03e6 0xeb6230825284c3))) (q (q (w 0xeb4228c5a90e6d 0xef61de810288af 0xcac19781f315f5 0x275222fc30301ce) (w 0x199c1978331060e 0x11d609c84de88df 0x280a21bc48f086d 0x11de27488190c96)) (q (w 0x114a179c0c905e5 0x1f9442d445387ce 0x13e606386c889ef 0x88452945138e56) (w 0x16e43d484091286 0xd82204c5b30966 0x39456d4025804a 0x37c514452f81be)))) (q (q (q (w 0xc1c17e85f68a8f 0x4e424b86fe8a93 0x1045b187048273 0x140c1b883588abb) (w 0x158604d868c86e3 0x1c120bbc37102ee 0x5d448843718082 0xf8a0bac31d108e)) (q (w 0x125454843e393be 0xdac1a34565891e 0xd9421483a8868f 0x85c1e587e88acf) (w 0x25b4198832b0b9a 0x23cc3cd457f808e 0x28b41e887d48b1f 0x11a42d987c90b8e))) (q (q (w 0x1ea41fa85b30b92 0x26ac36c45bf8fc2 0x5343e2884b0dba 0x39c0208705029e) (w 0xc7c37082f9121a 0x275c37240418646 0x170637686e50de6 0x175645b89db0fa5)) (q (w 0xa745a3804d01e1 0x3c607789130f7a 0x1f5a2f3c86f0e55 0x15ba302c7a90442) (w 0x2d5c1b8456f8bc6 0x18ae1908b3c8c2f 0x1f7a321c4951641 0x118c54f465788ca))))) (q (q (q (q (w 0xb2e29182ca8cb7 0x2a120bac32102e9 0xaac0e2466b8786 0xf8c48c466f84ca) (w 0x1fec41543e38a86 0x1a062a6898c8cfb 0x102a345c265155e 0x442b044238846)) (q (w 0x29640fd88168d1b 0x1234412468f85be 0xebc2d98a390482 0x22b2120c63f0cf6) (w 0x1b7c3cc448d83b6 0x172233dc79f0e42 0x13ca234c5b508d2 0xad414c469183e2))) (q (q (w 0x33c22242b7856e 0x1f2c10384548dc3 0xfbc3bb420781de 0xfac1f487d68dcf) (w 0x1bfe442864687d3 0x40c3d08b4701fe 0x268a382c4890956 0x62c3db4733892e)) (q (w 0x2d452a890a8e77 0x18642fb85ed04de 0x25d401481fb14d6 0x71205ac4e90fde) (w 0xab40b781250c1e 0x1c40b445f78a4a 0x183e0b881cc82d3 0x56a3acc5e112e5)))) (q (q (q (w 0x28ac24047658926 0x120632385f30bfa 0xe9a130c0e704c1 0x694115476d8706) (w 0x1e3618b88e48eef 0x1e6e07f89290209 0xaea31dc2390c75 0x12841d782bb91d2)) (q (w 0x1ca2296c52d094e 0xf842a547a188ae 0x94c39442118422 0xb5a129c46308a2) (w 0x172c29e8881020e 0x16cc41287d70c0a 0x25141f284c90e6e 0x1afc23e8437093e))) (q (q (w 0x119443581d5083a 0x94c39587290402 0x1cc4294870b0bca 0x249c52c42538a3a) (w 0x12a430242d78a7e 0x1eb62ef881088a3 0x2342124c24910d9 0x3a422c47b18c7e)) (q (w 0x18d603886348f6f 0x204a3e2c13314b1 0x1f6e1b5851b0cae 0x1cac3efc3ad0e51) (w 0x1fb624484d68fcb 0x1ca42f3c3ad0bcd 0x210c46183bc8fef 0x12ac0748a2706f2)))))) (q (q (q (q (q (w 0x1e8439543798f6a 0xde63988379077b 0x122416d857f09ad 0xde62d783788aff) (w 0x1e863fb85ab0e6d 0x2b8a3fbcad50741 0xf2c2e247fb968e 0x1fea1e5c48509a2)) (q (w 0x12ac3da80e91086 0x2544242847f0ffb 0x183e038860e9067 0x16ac39b85230359) (w 0x1cac3d087250b5e 0x20d61bc872d0b62 0x16ac39b82530359 0x1cac3d087250b5e))) (q (q (w 0x1cbc1bc872d0b62 0x148c39741ad906a 0x2634395425384a6 0x16ac39b83ad0ed2) (w 0x6b639485af035a 0x1ebc50a43798722 0x1cc21c8c88b14c6 0x1c8c2558a450b4e)) (q (w 0x1ca422b872b035a 0xde439b870b0e5a 0x1c1426843798e5a 0x129c077845907ce) (w 0xeb639681ad0e46 0x199431387fd0329 0x1342cd84390796 0x27a44fc845908aa)))) (q (q (q (w 0x3bc1d683790356 0x12ac0d687230e5a 0x1d620cac3bd0e5a 0x1c921bcc2650a3e) (w 0x1caa1d6c7290bce 0x1c8c24f84c713f2 0x1cda1dec195035a 0xeb61d684578b4e)) (q (w 0x21521eac1ad07a9 0x1cc40d687230316 0xeb6392870b075a 0x7140e680510351) (w 0x5ae12d852502d6 0x27ac40883650e99 0x10dc217852908ca 0xeb42b485a90e52))) (q (q (w 0x2aba268c1950bbe 0x177c1ea83ad1082 0xf5639284d1032a 0x13461ea87df0e6d) (w 0x3bc3f088691225 0x179e0d687230e56 0x179a396c54d0fc1 0xf5439b830509a2)) (q (w 0x6b439287230e62 0xc141db87e487ab 0x147c0d687250e46 0xf5422b83ad07aa) (w 0x195c1b9874c875b 0xf560ca84650f5a 0x97c5578a630e15 0x15a426485dd063e))))) (q (q (q (q (w 0x169c39883d5086e 0x6541d685e50dba 0x1ca439b81ad0e46 0x1794408872887ab) (w 0x1c8c4078195075a 0x44222bc3d5035a 0x1a6c41241118856 0xc5c12987e10a9a)) (q (w 0x1c8c0ca83ad0bca 0xbac23e83d5035a 0x29ec0ca425388ae 0x1ca41758444875b) (w 0x1c8c39587bd017e 0x125c23a42eb835a 0x6b4391830107ab 0xc0617581950e52))) (q (q (w 0x1c8c180849f0611 0x1eca180c72b035a 0x178c09e841d04ea 0xc043924275832a) (w 0x9d639482eb04ea 0x1cd40d689c10e45 0x9d613a86a104a6 0xc4c4178ae313dd)) (q (w 0x27a422c89cb110a 0xf141de8103168e 0x80424f83ad01e6 0xbac39587b309ba) (w 0x1c942f181ad0e46 0x1712100c19504ea 0xebc18985390f82 0x20bc2fd85fd0c62)))) (q (q (q (w 0x40c5a389cb0182 0x25140b980ef01fe 0x10dc24b83e50d7e 0x6b4391820108fa) (w 0x1cd40ca872b0e52 0x654394846504a6 0x65639b85a90e6e 0x1cac0ca81ad0825)) (q (w 0x6b439183290b5a 0xbfa0cac19504a6 0x1fc3dd84d503e6 0x1d841c285790fe2) (w 0x297a0d6c30b065e 0xb843af41f3861a 0x94e42587808403 0x8b4133884f1485))) (q (q (w 0xbae423819484eb 0x1cfc38a85a704a5 0x496092819484a7 0x1d7a17fc3cd107d) (w 0x211c17481950a26 0x1f2180c2c30de2 0x237a184c4c30992 0x32c323432981c2)) (q (w 0xae01587b08197 0xa521c2c18b1429 0x2b3a1d6c7e9046a 0x9c413943bd8626) (w 0x2744cd867e84e7 0x2be44b38614878b 0xb1e1a082c68827 0x2be21a0c9b70f49))))))) (q (q (q (q (q (q (w 0x125c27384e1084e 0x11943e886d30276 0x10763c78a870ef2 0x166c21c83cb0ff9) (w 0x23e221bc0ef08aa 0x12ac21b4457859a 0xd042d48785083a 0x564091441d8f3a)) (q (w 0x10742838a308247 0x4ec24b84e0883b 0xd0620e8340886f 0x112a20ec47d0165) (w 0x11d623e85c30e02 0x1e921fec26907f9 0x223c20944d19112 0x1f9a209c78f150e))) (q (q (w 0x1f3c3bc4513892a 0x167c50082068af3 0x1fbc27a84090b42 0xa3441281510a7a) (w 0x16cc2e482c305c6 0x185436987a507ca 0x125c1ae87970826 0x26a423e848f092a)) (q (w 0x1584068809d0d06 0x13340ca87790af2 0x251419b42078682 0x14f418b85d70bb2) (w 0x1e742d989750a7e 0x1e5c20985ad0f4a 0x1b4c23e848f06ba 0x34404e86831352)))) (q (q (q (w 0xcde3bc84cd05ea 0xcdc2b0809f0ef1 0xd040ca82070f0a 0xcde17a8778840f) (w 0x29240c7818b0169 0x19b4223879706ba 0x10263ce80e7017e 0x14f4098807b07a5)) (q (w 0x22042fd848b05fe 0x2acc3cb82d70c62 0x9bc38f805d096e 0x1eac2eb818f0a12) (w 0x242c14c884b01f6 0xc5c07383710bde 0x1e74204807b8b66 0x1e942d6803f032a))) (q (q (w 0xcdc36987790b52 0x123c4e64337832a 0x1334543841308f2 0x1e143bc84d10827) (w 0x81e1a08207066e 0xcde24a83650c89 0xdc45a988390e3d 0x13461c1839e88f3)) (q (w 0x16a43c286d108f1 0x1ad424786150ade 0x1e1223cc657027a 0x111405f85a9144e) (w 0x644524447988f2 0x39c2d6879d0812 0x3ea204c8890f0a 0x1ec3ce40fb80be))))) (q (q (q (q (w 0x3ec09d86d30b5a 0x11e43d288890f0a 0x102409e86b501ce 0x39c0ca84790f4a) (w 0x1ee1a082070ef2 0x1ee03d84650ef1 0xd04077870512a1 0x3ee03d878f0f0a)) (q (w 0xe1c082864f09ad 0x16a43dc87a4840f 0x1ee07d807b0f1e 0x2c5207dc5a90f49) (w 0xa9c1778847068a 0xb84244885c8813 0x16c43a44479935e 0x1ff41e044f580f6))) (q (q (w 0x13543dd83e7008a 0x2d1c22c88430783 0xf9e07489950206 0x13d43c285098956) (w 0xf043da44f58f1e 0x2d1c08184ab132a 0x15be2d887848783 0x255a2bcc76b0ef1)) (q (w 0x29640ac85ed07a2 0xe2c3838a2114da 0x166e0ca80c705c2 0xa9c45785af0a55) (w 0xdd43d287030b36 0x1bc4c283a90826 0x7c0d58431027a 0x119439986d306da)))) (q (q (q (w 0xa9c0ca401f8ef2 0x7c05186b48a57 0x28e5548194803f 0x2b9436f835f0be5) (w 0xf7431688810f2e 0x18143738153131e 0x1fc42184590f86 0x3a425e89cb131a)) (q (w 0x4ec24b84130f4a 0x11940ca80a30da6 0x13ac15f41538ef2 0xe8215fc2a70356) (w 0xe821afc05b00a2 0xd7c152804f00b2 0x5d437c836b13ee 0x1242b082bf0f2e))) (q (q (w 0x11940d58371054e 0x1d2400f81530ef2 0x1e9200fc7490ade 0x54e17c83231136) (w 0x33c15fc99d0da5 0x104e4fa80bd032a 0x2d4c24b82bf0329 0x3a420980b9088a)) (q (w 0x18ac152819f0ac2 0x1de423282ab06e2 0x54e2d8878502a6 0x2c8a15fc4970dc1) (w 0x2d1c37186830c3e 0x2aa451381950c96 0x1e5c27482bf0da6 0x2dc2d789a90f3a)))))) (q (q (q (q (q (w 0x16c43c2877908ca 0x104e38f815301ba 0x1b8c274861f14d5 0x2aa4513879d018a) (w 0xd744fb83a70a42 0x11142238797091e 0x1de4232871f1352 0x125c369456f807e)) (q (w 0x1de423284450ade 0x158459680590da2 0x54c2d887850826 0x1ccc58740598e3e) (w 0x15e43bc819508ca 0xaac02c85b10f0a 0x13d43a4801f0e3e 0x5a42a5401f80f6))) (q (q (w 0x14a44c9860f0c6a 0x10bc2f282ab04ca 0xdfc262840a80b3 0x54e1708a5880f7) (w 0x1b1a0b4ca1b0329 0x97c076440b8716 0x102e0a8840a81db 0x1c4c3b982e11005)) (q (w 0x104e13b81690d8e 0x102e209840b1231 0x1dd4093851d058d 0x5643748915017e) (w 0x4ec2f287130ee6 0x21c1ed83e30a62 0x10bc155840b0932 0x21e13b8369001e)))) (q (q (q (w 0x14a403885af1581 0xda61b483b10016 0x3c04388270815 0x21e2d8842f06d2) (w 0x3a438988390d51 0x102e09e876f07b7 0x3c043819514f2 0x21e2d8842f06d2)) (q (w 0x28bc26585a70719 0x21c2328643092a 0x10bc2f283b1076a 0x2762043c5b10016) (w 0x112c1c6802f0a3a 0x10bc008848f145e 0xda61b684650016 0x69a27ac3811299))) (q (q (w 0x1e1a0d3c33b0692 0xf405f8a27104a 0x14c4108854b0416 0x16542c988a50726) (w 0x204423e8879034e 0x17944b4840309ca 0x1642d5800b085e 0x11941b6836909ea)) (q (w 0x654153889c807b 0x1e1c3e482c305c2 0xe8423e8ad50d92 0x1ccc1b6803d145e) (w 0xf62d5842f08ca 0x2640f588a50421 0x99c03780ab0152 0x2c21785e5027a))))) (q (q (q (q (w 0x179434583da80b3 0x1dec02c806f8ede 0x16c404385ab007a 0x289c3b7403d803e) (w 0x4f4037405982d2 0x1dec376805914f2 0x2294178854a80b3 0xbe42a6835303d6)) (q (w 0xf6c133889b131a 0x16409d8ad10ede 0x16ac37685e50ef6 0xd641ad87f680df) (w 0x10bc1e180170036 0x10bc3fb408788ca 0x1b7c366409988ca 0xad417083dd0d7a))) (q (q (w 0x1f5c3e4860513f6 0x5a633d85b30f52 0x6541538a9d14f1 0x1104294851d02d2) (w 0x2641ae836b0cfa 0x11f424f84050802 0x10bc2f281d509ca 0x2661f2886b08ca)) (q (w 0x1af20b4c2a7130d 0x69e34c80e91072 0x2fc0b48195018e 0x8462948523144e) (w 0xbc6028804f0549 0x5a41dc831d028e 0xa9c0248a9d1092 0x69c36880a308ca)))) (q (q (q (w 0x2f2051c86b027a 0x2864087834f053e 0x2d4c0ef820f0772 0xe9c07c854b00da) (w 0x27ac201881106d6 0x2a845768aeb080a 0xaac1328617155e 0x10bc2f282110146)) (q (w 0x4f4043846510d6 0x1bc04385ab0132 0x15c40d0866e810f 0x2a842a581db0416) (w 0x17941328529155e 0x90c0ed854a8133 0x179441585af0ae2 0x1be41dd85ab085e))) (q (q (w 0x14f40988a8e8147 0x2f6440848b05fe 0x123c16e82110145 0x1bc4358465010e) (w 0x147405e8780810f 0x8ec3eb854d1056 0x1c5403387a90622 0x2642d9849f0d56)) (q (w 0x1e1c40882dd0efe 0x119c2d5848f0df2 0x119421785e50776 0x234a04cc86b0d92) (w 0x24544ba848b0906 0x26642c940a3904a 0x6ec027822d054a 0xe0c1af80670742))))))))) (q (q (q (q (q (q (q (q (w 0x12409e86930d56 0xe2c0ca82a714f2 0x10bc2f2835d09de 0x21ac36486f108ca) (w 0x1dda05ec5310e2a 0x211c1a2856d012a 0x1241438693066a 0x6540a882a714f2)) (q (w 0x1bc423286df0fde 0x20040ca40958e2a 0x17940ea86d708fa 0x16cc43586c90de2) (w 0x51c41540f98f0e 0x10bc1c1840300ea 0x2b4c04a8780821f 0xdac03a80510efe))) (q (q (w 0x43c1cf83a706ba 0x146232842f0bca 0x1014298858b1021 0x1441328aaf1542) (w 0x3e409e87870bca 0x25405e80a280a3 0x147438a877f0f02 0x1e1c02885290a46)) (q (w 0x1461f2886b0d92 0x1f40288323134d 0x179403780870132 0x1462d8803d003e) (w 0x162037c4650a25 0x132a02cc40b1256 0x179403ac6430b56 0x1aaa043c3b50762)))) (q (q (q (w 0x2561ed87151072 0x1ffa04cc2671699 0x26404a80a38556 0x10bc02b8055009e) (w 0x104c0ca405781ba 0x99c04286d70596 0x2162f28095027a 0x16ac1618a590ef5)) (q (w 0x3b4298831d069e 0xaac13285291542 0xecc05d80b7010a 0x21c06e85e500ae) (w 0x15c202bc0870dda 0x16bc3158aaf0b56 0x2161d885e504ca 0xec42f284cb00b1))) (q (q (w 0x15c04285ab076a 0xec41da85b100ea 0x7c2f2803d00a2 0x120c16b87e8807b) (w 0x14656383110916 0x65202bc53102a5 0x7ec14040598162 0x21616f8a5900eb)) (q (w 0x21e18883190fd1 0x1dba04ac4b107cd 0x25405880998b62 0x256c0cc87fe812b) (w 0x211c2228121072e 0x184442482890516 0x2c623e8489054e 0x13c0ad87ff02f9))))) (q (q (q (q (w 0xc7442381a5054a 0xa9c42482890516 0x21441e040bb8016 0x2c405d80bf01d2) (w 0x1aec36385b10d92 0x238423e8489012a 0x1f2204ac195003e 0x1b1a058c7a911c6)) (q (w 0xa9c59a40bb8912 0x8aa05ec5b10efa 0x56a076c0550432 0x261c3e480f988fa) (w 0x2c402887a8821f 0x14a44f1840909d2 0x3b436280b7021e 0x374153828f097a))) (q (q (w 0x84c17385bb0f16 0x1b2c3b886f5108e 0x146161819505de 0x1441b680d91131) (w 0x1df405e82c30ee2 0x16c42d782a10546 0x3443624051832a 0x1dc423e8a33021e)) (q (w 0x18ac15281a50b92 0xb0c1768847063a 0x2f42d986f5054e 0xf400f809500a2) (w 0x16ac3c84051832a 0x16c44a88786812b 0xbbc2d586d50912 0xc48840b1812a)))) (q (q (q (w 0x1442d5803d0162 0x10cc0a04051832a 0x2f601783b88163 0x1b22076c3cf1495) (w 0x92087c6ab167e 0x9648a87ef079e 0x4c613e80c3143d 0x11d20a0c59d129d)) (q (w 0x56446a86e9017e 0x268c370809a82a7 0x68616c863282d3 0x5120d2c14104f9) (w 0x1e6c2964145883a 0x6ee0048194834f 0x3320eac3f107b9 0x152a066c6c701a6))) (q (q (w 0x34414641df841e 0x8462998844841f 0xeb210cc2fb1545 0x17344b685330a72) (w 0x9cc14e422b847e 0x2a2412a423b8532 0x2d8440d424384ba 0x1c5212ac53309da)) (q (w 0x2a6438740098012 0x1d4416d86c884bb 0x294101808a84cf 0x5c346408b8152) (w 0x9ce004877c8407 0x126456584910405 0x80e00d8202853f 0x266c23d80b906b1)))))) (q (q (q (q (q (w 0x109c10142a18886 0xa963f184548547 0x171a153c2e10b8d 0x1d52173c2df1572) (w 0x1d6c36182a70a66 0x80c4fb876c854f 0x1d0c4148974863b 0x2a421a4c745068b)) (q (w 0xbbc0ca43698982 0xe0e2d4872085df 0x6521c9c2f91365 0x22141e041218242) (w 0xe0c38a84ab01e6 0xeb62d88714872f 0x1c321dac70d0a12 0xe5c1da43bb8b62))) (q (q (w 0xed62138a90872f 0xa7c3d984650e25 0x138c389429f8992 0x1c5c09d87210bc6) (w 0x15cc390829f072e 0xa7e1cb87170276 0x1c8426184c90769 0x10da1e0c3970e2e)) (q (w 0x1c5c39085e308ca 0x1c4c14f83c1072e 0x159423287b2853f 0x1c5c38987210992) (w 0x1c842f18a37072e 0xf061cb87170e26 0x139427384c90ac9 0xe5c2328716879f)))) (q (q (q (w 0x1b8c31843db8e26 0x9bc10a80430803 0x23944738103053a 0xc8c0f7870d01ce) (w 0x10e36c82f9063e 0x159427084c30769 0x1c5c2f1804307f6 0x103414f86bd072e)) (q (w 0x1c8438983db0782 0x8562d387208087 0x95401282e302c1 0x196430f89a90e32) (w 0x30402f85fd0bf6 0x289c4188b47017e 0x1c4c34f80e91552 0xed42d48714876b))) (q (q (w 0xa7c35e82150e36 0xe5c38b8043027a 0x1c5c38984650e42 0x11941e74043872e) (w 0x10b210ac42f0e26 0x227c0ca429f8a8a 0x1f1c473820b076b 0xcec19a83390b26)) (q (w 0x269c2b482f9063e 0x2a4218fc42f0bc6 0x159440884c3066e 0x11942d48715063e) (w 0x1c3410a80e70e26 0x178c021871f007a 0x1b6439083970e2e 0x10c44487148087))))) (q (q (q (q (w 0x8562b9803d0e1a 0x10c18b88a10c85 0x15cc01e870d0e26 0xda4408431f8bca) (w 0x17943898565063e 0x234096431f842a 0x14f429f807b020e 0x1f84412854d0ab6)) (q (w 0xf642d687190e36 0x10c21783170e26 0xf942b9803d0e1a 0x1f3406e865b08fa) (w 0xc7c448813b0d7a 0x23610a84630bca 0xeea083c7b90e19 0x10c04687170f72))) (q (q (w 0x4b41f38714825b 0x10c04687170962 0x41e0838042811b 0x16c438a886307cd) (w 0x41e08380430b9e 0x11f4476898f0e31 0x9042cf882505fe 0x155403f84551472)) (q (w 0x12f407489cb0aae 0x16cc046871f131a 0x41e02181070e2e 0x1fd438d412d875a) (w 0xc5c2d6871f0086 0x4b4386808d0086 0x2340838714811b 0x20624d8080811b)))) (q (q (q (w 0x782083c4b10359 0x8fc38f412d8f8a 0x1c3c12e87a6835b 0x85617a819483c3) (w 0xb5406bc0d70329 0x41211fc70f04ba 0x7c454b42f58046 0xb440998331129e)) (q (w 0x71c14181ca8267 0x59e0b381948507 0x652143c2870329 0xa240ca428b8516) (w 0xbb617681948513 0x652146c28d0329 0x9dc06d4285850a 0x34e069819481b7))) (q (q (w 0x652068c0d10329 0xab40ca40d981b2 0x5b60b68194855b 0x6520e0c1c10329) (w 0x5bc0ca42a98552 0xac613b82b082df 0x5e2157c277055d 0x9dc0f2417984ee)) (q (w 0xc7e43e819483cb 0x65219ac9110329 0x1240ca433792aa 0xce630881948093) (w 0x65219dc6db0329 0x27c0ca436991fa 0xe5e43f8194813f 0x6521d6cab30329))))))) (q (q (q (q (q (q (w 0xa440ca43bb9516 0xdbe1b781948523 0x6521e0cb170329 0x2d4c0ca411b8236) (w 0xf6e13b8b1e879f 0x65204ec09d0329 0xec0ca43fb930e 0x100e34181948077)) (q (w 0x652204c7eb0329 0x9dc1f1417582ea 0x5de0bb819487c7 0x6520dec2770379) (w 0xf140ca4277915e 0x83e1078194878b 0x652066c0cd0329 0x90c0ca440b8bee))) (q (q (w 0x2600481948487 0x652139c2730329 0xa0c0ca4413924a 0x13a42a7893a832b) (w 0x12fc25b80868507 0x1076073873e810f 0x9d62d382750f01 0x2abc3ff8227079d)) (q (w 0x3fc4ce805d017e 0x9942f286f10206 0x1e1409d86c901ce 0x1dfa1e7c03d0e7e) (w 0x12dc13783d103ce 0x23942e4840b097e 0x16cc4db8a590f56 0x84c19282250f0e)))) (q (q (q (w 0xd5c17c82c30602 0x179437883cf06aa 0x1e14132803d0e7e 0x79c1c982ac83cf) (w 0xab2112c03d0e7e 0xf439f81e71366 0x2c443c043938e2a 0x4441bc877f061a)) (q (w 0x17944cf83090856 0x446109826904ca 0x1e0428f8519058d 0x2964187853111be) (w 0xe4c08887870d1e 0x13e406183010426 0x205c3af81510052 0x1bc411283530586))) (q (q (w 0x9a43c282650bca 0x1cfc38a81e7055a 0x13e41604111807a 0x79c15681110276) (w 0xcca088c03d0e2a 0x15f41e382b50aee 0x1f5c3f08a591446 0x8a20f3c5b30792)) (q (w 0x84e1e484b7097e 0x1fa2112c41f0545 0x8841f582298c0e 0xa8e2998b5d1212) (w 0xe7c1d4805302ed 0xb240d042b58806 0x63c0118a3a8343 0xb1e134829b04fe))))) (q (q (q (q (w 0x80a199c53303cd 0x14da1bcc66b0ae6 0x213455b84f1097e 0xa642ce85a104de) (w 0xe4e18b87930f3a 0x47c15980db063d 0x137c2f2811d0f7e 0xe4c21787631022)) (q (w 0x25dc1c3845d01ba 0x1e7c1ae82a10172 0x266c221844508f6 0x13043a286fd0b52) (w 0x4bc23184670b5a 0xc5c39640b98b62 0x47e34b805500f6 0x28bc3a28445016e))) (q (q (w 0x107c2d6837f0f3e 0x16c423185a90f9a 0xa8405c83788543 0xe400d40b98cae) (w 0x36c3e6845d0032 0x195c231899b07b6 0xce443983c48073 0x83400282868543)) (q (w 0x1541598589014e 0x25dc22e87630c9a 0x17942178463070e 0x141508694800b) (w 0x204426f85e5027e 0x127c32b85b1085e 0x118c04e8443013e 0x190432e8282814f)))) (q (q (q (w 0x12dc106c9750a6a 0x27143cc4283897e 0x274a143c01f069a 0x1e643aa87970a9e) (w 0x1d6c4e186d28543 0x12fc25b8317041a 0xc7e1a687a4841b 0x113414382a1041a)) (q (w 0x15841c3845d01ba 0x1d22106c49f08c6 0x8343a587430506 0x2741ae80a70b52) (w 0x118c226809f0886 0x29e05c85b1025e 0x127c05381bd0071 0xf0c260847a814f))) (q (q (w 0x3dc1ac87cd021a 0x1f344538016821b 0x4fa106c38708c6 0x204426f85e5000a) (w 0x266c32b85b1085e 0x4fa002c4630886 0x17a426e84e10862 0xd343d58798827f)) (q (w 0xd7400f85070692 0x83422d8005027e 0x266c22180db021a 0x16c409784630b52) (w 0x1605386570172 0x1f3400d84c10071 0x118c009809d016e 0x1e62002c0050cae)))))) (q (q (q (q (q (w 0xd144db8039863e 0x8542d4844306ba 0x4bc2d880b9000a 0x108c00b40a788c6) (w 0xe9c08e858508f6 0x29c217881109be 0x83422d804f00aa 0x1432b8463070e)) (q (w 0x8b42948ae0814f 0x19fc50b880d0db2 0x1a1c4358269055e 0x19d42b0869506b2) (w 0x4bc2d48443014e 0x118c4d180bf0b62 0x111400280cf042a 0xb341fe400588c6))) (q (q (w 0x9fc0ae815f0ebe 0x26dc36a40a784d2 0x1e62053c0a7018e 0x1b02053c0a7136e) (w 0x2a82053c0a70286 0x1d7205cc5e504ca 0x1ec2a6833d0f4e 0x77c05c848d012e)) (q (w 0x1d8c03981c10586 0x107c06e80a70026 0x125c056819d0b52 0x2dc336846308fa) (w 0x16c4247801b0f9a 0x4e00284950032 0xd0c1078a490005 0x2342f2818b09ca)))) (q (q (q (w 0x29c00980490566 0x16a420f84c501ba 0x11f424b80ad0b62 0x1f3405b866d08c6) (w 0x1424a848f0036 0xd74552820e8027 0xd0c05c83fa8093 0x12204bc5e509ca)) (q (w 0x1d2c3a185b3106e 0x125c23e80a70026 0x3742d485b1015a 0x2dc23184470cda) (w 0x1254247801b0f9a 0x25c3ab4013800a 0x29e16181df12be 0x1922086c8bf0f91))) (q (q (w 0x5f448b87e10416 0x4343ab85e5055a 0x26cc0538289041e 0x4c3cf8745062e) (w 0x16c4006849708fa 0x19b42d6841f0b52 0x1f3405b8463098a 0x1424a848f0036)) (q (w 0x1e4c4b7879c801b 0xd0415340138f3e 0xd740248211139e 0x1262d985c90586) (w 0xe402489c50f2d 0x4c1ae834506ba 0x2dc3368447001a 0x16a43e685ad01ba))))) (q (q (q (q (w 0x11f423185b10036 0x1424b8495091e 0xe844bb80bc801b 0x29e1b589a90093) (w 0x1d6a024c4410091 0xcf401c40b7803e 0xdc405385a9068a 0x1534009844706ba)) (q (w 0xdb42b0805500f6 0x16c40538049088e 0x16a43e684c50b5a 0xdc41018225033a) (w 0x1254247847d08c6 0x47a009c00d000a 0x1bf4024844706da 0x34002879f0e8a))) (q (q (w 0x1f342d48013085e 0x118c1bf84c50b5a 0x2d6428740398b62 0x1f842e583110632) (w 0x1d0c36084e90b66 0x25c15940a7867a 0x1c8437d83fb051a 0x29c217874b0006)) (q (w 0x1d8c1d3807b0b06 0xfc02780550092 0x113407b80150016 0x34002849708fa) (w 0xf642d483e5085e 0x13143e680dd0026 0xe42d8846306fe 0x108c02a80f68017)))) (q (q (q (w 0x1f34006800b0a9a 0x16c4009837f098a 0x16c411b8a808017 0xe7c23885290aca) (w 0x441ad83590b52 0x2c1bc801709fe 0x12540068013085e 0x162318005091e)) (q (w 0x2e4f489bd08b1 0x2a006c8890edd 0x2e07783b70ba6 0x4e14b85a11245) (w 0x28fa01cc1f70d21 0x23541088945005a 0x1eec334403f8a66 0x1d3a024c0c90be6))) (q (q (w 0x143445c404f800a 0x62c009405586ea 0x150c29184fc8027 0xf442a0407b86ce) (w 0x149c0b78500812f 0x178412b834e814f 0x148c2e883a8817b 0xec4212808a81bb)) (q (w 0x1acc0ac80968117 0x10204bc1d3149a 0xbac01d834f02ce 0x3de13285e1055a) (w 0x13cc3ec80ed0fdd 0xfcc05040ed89d2 0x198c125893b1296 0x2b42fd85fd0c7a)))))))) (q (q (q (q (q (q (w 0x1cc03686ab0d26 0x57c0e3805d00e2 0x3dc076815102ba 0x60c0c781910a52) (w 0x1bc4274887b0fa6 0x1d4413281ab0e7e 0x158c3c0856b0a9a 0x1d9403e40a18f0a)) (q (w 0x3fc3b782cb017e 0x17844d786c901ce 0x1f639f82690f0a 0xab4092816b03d9) (w 0x15ac050877f00fa 0x99437885690ac6 0x248203ec7850ea2 0x17741e0849f05de))) (q (q (w 0xb02050c5e10082 0x59c1768285017e 0x6ac088877d0142 0x1652050c785055a) (w 0x177424f852907ae 0x1df40508269135a 0x6ac132807d0222 0x1cfc3c287510bc2)) (q (w 0x4dc0f2830080fb 0x1cfc1588355069e 0x133429182728143 0x30c23f8048815b) (w 0x28435589c70822 0x135426980ad0e2a 0x2442f085dd093e 0x22050c73f0e2a)))) (q (q (q (w 0x1044d6854504d2 0x165439f85930142 0x4f446e40098bc2 0x39c1f088390d56) (w 0x164c38a85dd0612 0x243be85e10e7e 0x1dfc59884f28013 0x15142d080e70476)) (q (w 0xbe402089ad03de 0x14c438a873f0012 0xc22004c5e10b26 0x177427d877d0856) (w 0x28417c82528143 0x9d439f40a18bc2 0x28400440ad8e2a 0x39c50a4009815a))) (q (q (w 0x15342b187810316 0x1cfc03e87150012 0x1b22004c7850ea2 0x16ac004407d88f2) (w 0x2863dc877c8013 0x2ac2056ca7f04f9 0x122442f40f78466 0x2c6c365410d85c2)) (q (w 0x174206842f09ae 0x148c1b583a5073e 0x434360411188fa 0x26a405f85af0fb2) (w 0x6341c68b0302a2 0x4362668111089a 0x11f4291836b1009 0x201208ec66d017e))))) (q (q (q (q (w 0xdac086811d09f2 0xe2a086c47d0a46 0x6341c68b0302a2 0x44608681110d96) (w 0x51c08ec1871351 0xbc4d441118222 0x1e4402b84fc805f 0x148c002836b0b52)) (q (w 0x43408880050d96 0x15c0de89a880af 0x134202bc36b0886 0x1b12086c0170842) (w 0x26a405f80cf100a 0x124c086849708fa 0x148c02b83f90936 0xbc06e411186d6))) (q (q (w 0x15c1fc84930222 0x35c4d4402f86d6 0x10bc24e4057805e 0xd6c1d9839f0886) (w 0xbc20185230aba 0x282202bc05706d6 0xdac02b810d0852 0x15e291802f06de)) (q (w 0x135c35689c70e2d 0x26a405f86f9081a 0xefc504843308fa 0x100c2ae852306de) (w 0x15c1b5802f0886 0x436074841c81bb 0x37405385870329 0xefc504805300b6)))) (q (q (q (w 0x26a4201855d06de 0xdac291802f00ae 0xbc08e83a4805f 0x1d92017c36b0a46) (w 0x289c004405381ae 0x1aac25486b680af 0x135402b8863138e 0xdac0ad80bf0312)) (q (w 0x135c23e85230ae6 0xbc230840d0866 0x12244e386bc80af 0x112405f80d71192) (w 0xdac26b847d00ae 0x2202bc433081a 0x3e206ec5730a12 0x62407cca9b017e))) (q (q (w 0x148c06e811185aa 0x544017846106d6 0x299c001805702de 0x3761b5811080af) (w 0x140a07cc0f90501 0x15e1b5852300ae 0x1b143ec819f0e81 0x1ffc0e6860f02a2)) (q (w 0x148c0c4875304ca 0x56c24986ca8223 0xb1a08ec0bf018e 0x1f643ee81f9059a) (w 0x1d0407781bf0ebe 0x62408887530556 0x148c1b584eb023a 0x1df40d58a0b0736)))))) (q (q (q (q (w 0x1184214842100ae 0x1d0208fc02f08ca 0x71c15481831182 0x29c3a98587039a) (w 0x157408f816f075a 0x1df41cd852306d6 0xbc232805708c2 0x4960288740823f)) (q (w 0xd4081875301de 0x14c365403580ce 0x282c3be8573006a 0x1c5c23084330d5a) (w 0x1194214842100ae 0x4740824035805e 0x282c38b8067006a 0x108402b84330d5a))) (q (q (w 0xd601784650852 0x732029c4930869 0x2c340a887410556 0x6243a982650716) (w 0x1df4291836b023a 0x4fe017846508c2 0x344107853101e9 0xdac09f816f014e)) (q (w 0x47c02986cb0736 0x108402b8a0b006a 0xd601784650852 0xaac0e386ef0e81) (w 0x1b41d1811100b6 0x14c0ad80d50d8a 0x1d4c13280350926 0xdac291811d0312)))) (w 0x29c02f08ca 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17047003262),(2,15101255893),(3,16108069005),(4,1148535560240545856),(5,8560329651541592694839),(6,117661972291639),(8,119860593524869),(9,463909248687333417),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(15,16107708528),(18,1459222910895161353),(19,1044953874094424145),(21,405366852517666837),(23,132506520846549),(26,132506520821969),(28,55531914272813),(29,72846340790319256964464692),(30,123708011634800),(31,279804977649876333548764725277),(32,140200686117036),(33,106114147401768),(35,6174548013),(36,240188780698889960293157453830),(37,463924641380319239),(39,123709488103488),(40,106115153920052),(41,596756318019359493946312753205),(42,549710667369567939914004676663),(44,959372835784204340),(53,8560329696077518348423),(55,123709353992340),(58,490925348289355796),(61,16175112397),(62,963856088674517045),(63,8523595835),(64,64382863906313925882421381),(65,314465183056012789434441646124),(66,69822545502228),(67,572009384579162156),(68,986407079945412756),(69,557135585493246925617446846596),(70,117110941745192),(71,6778396717),(72,3691323399),(74,123157584265312),(75,13429734139950069620777),(76,14228578390),(77,80273342496881),(78,990910679572701236),(79,118211795263540),(80,1008923972798693431),(81,8892199938872743084168),(86,59377654865940),(88,1085490669525672092),(89,454914143926263849),(90,2089338273617826009991372601466886),(91,16107044928),(92,1085497267669442729),(93,116558702321757),(94,77077913200375332196516015),(101,15717548459156403866714118),(102,954845043611828252),(104,117107988783156),(105,86321663090740),(107,117108525670452),(108,117107988668468),(109,702643465285042229),(110,8560320691618250661924),(118,3800484172986658881542),(120,47832917008412),(123,508963388110790697),(124,1031441416683167780),(125,131955824771184),(131,8523620417),(133,55528558764037),(134,14362787863),(135,7895909104260166885417),(140,1026940575633997924),(141,59242752213941277095075892),(144,7859195754601022988340),(145,454893802491289622),(146,8265010601329055678516),(148,108312969494662),(149,6375858196),(150,1819524072808636476),(151,125908847091925),(152,30225359338372845508296710),(153,4362510381),(154,12396716474023572766736),(156,1153045213960446097),(160,59377990410291),(161,6174449693),(162,7969952762092520382505),(164,69825498677335),(165,9445881516150992003248),(169,65289853058609664890413097),(171,18135842856281025699545094),(173,125908847075476),(176,10773132750418941878276),(177,10773348923201055662084),(178,10773348927599370608644),(179,95119098552372),(180,8117540287060240285809),(182,92919806599220),(183,125905424130100),(185,62128581353501),(186,8449478085502699847732),(187,594281345004088321993557983284),(188,774711505958502453),(189,2271845296823081182909464154619908),(190,1026915284316102788),(191,990910679573102679),(192,1031448024021442708),(194,17531453724441157293981700),(201,17531416839961858464342022),(203,88859811120687052333850660),(208,224854490456110),(210,486424497910882324),(211,508960090045620244),(212,1035927981531652230),(214,8855193795855399624744),(216,314473646385381391720050688063),(217,139652338819101),(221,1026874047126208553),(223,3763527634444456624148),(232,1080991469287383236),(234,33854018585800178959499308),(235,9371815281487770419216),(236,220455974060076),(240,864783497901301800),(243,69826572566636),(244,69826572492829),(245,8892402629996791210129),(249,2089244186245757611359441625718788),(250,3691397158),(256,30240126771220),(258,1044949476048404500),(259,65289927241921421051133972),(264,62129185718340),(265,38387896287285698903138367),(266,1013428127953821748),(268,4362559543),(269,67625804152854),(273,1035927981732978822),(274,131956496613585),(276,30528697724037109043806252),(277,34155549010389688522342449),(280,38386973868998526354579500),(285,2287643987311497232388),(287,7859177758897700577320),(288,314470925675070932103314489390),(289,633902376256387097212742672436),(292,62126769283089),(295,8523620381),(298,7969952787934600798268),(302,864783497901350952),(304,8523358263),(307,963875883843239997),(310,633883637795466583818462560413),(315,1031441425005322292),(322,846777896022474804),(324,103366442254388),(325,101166076821556),(326,103365100077108),(328,67706967008217210703740956),(329,508963389318750249),(330,33853944789827131569438764),(335,40047699461570274607986789728189268141),(337,279804977576147913395870728233),(338,252566065176379990021716885508),(340,101717107875892),(342,106115288604724),(346,4868352778273602443953339274379316),(347,33539064520726),(348,8892375587506359509128),(349,1837530776884428877),(350,62125158744081),(351,1013428677709635731),(361,3689740663647176556573),(363,69825767161901),(366,8892344074404938391697),(370,55617339782623201728381015),(371,67073766473773),(372,869298643609600157),(373,869298643609600052),(374,106115557072948),(375,106115556941876),(376,855785096552194183),(377,216057591799814),(378,2483191813),(379,972891881875767367),(383,8187912261),(388,9408852910117939150934),(397,55531578957860),(398,594281344856536917092724703367),(404,255033179546539802133392449540),(406,463926291318931503),(409,69826572566629),(410,869298094457782324),(411,869298094457651252),(412,959348643239198748),(413,77077913200372031916605492),(414,8523726903),(415,572024230267854903),(419,1085494519158972589),(421,47832715681845),(422,62129320009796),(428,887298196832829572),(429,896305396087570564),(431,972891881876021383),(436,990910129816969268),(440,1966243),(441,9408924968811891458255),(449,118208775307304),(450,495452587550908438),(453,3557064733),(454,1035945575865442438),(455,6510190609),(456,633902372935536255949309526038),(459,6789068413999151546420),(460,218258158952452),(462,252555787978608090124245843972),(469,4021845122763840700453),(471,224306412503116),(474,846777896021688341),(475,8560329651539981877303),(476,932334193106534532),(477,1085493417432391732),(478,252558810625198520023753236484),(481,119860593524899),(484,67077793497165),(485,67076719624269),(490,68010268680586249578455185),(494,33854018585804027250196524),(497,596756318056230483889422139445),(499,6510329943),(500,8523489359),(502,14832099425),(507,38387453479846891496267846),(510,255033179546553311831286497284),(511,77380144655278989489971345),(512,2140029502324369170438),(513,972894630654926900),(516,959370087072161844),(521,990910679572783156),(522,56630687752199),(534,4888645092304779248445423617441966),(542,3320801288470640820242),(551,486444289657118765),(552,69825498636335),(553,56630687965263),(555,6174498869),(559,532535),(564,6376087612),(566,441403896880578610),(567,405366852517634096),(569,423388948615282714),(571,31133566358615309953417220),(572,6509994013),(576,2292152471877200837595484930490372),(579,62128917159965),(594,906210194089666827543604756526),(598,572024229798355023),(615,8523358267),(635,3691421701),(636,963856087936049173),(639,1013431426489106595),(644,794711),(661,106115288719412),(662,224307956162647),(663,292768613348335620),(675,26642407428),(676,213859374194732),(677,130307430383788),(686,15369674915),(688,131951194325124),(690,8302030245798761267240),(691,8892375597403105501320),(699,69827176046639),(703,436898647113211933),(711,1787976883573596178),(731,7248248891),(732,69826371084375),(734,8523358261),(735,4685977453959947206716),(736,12886466723),(746,110621361578704934185582662),(749,69826371108911),(758,213856219611140),(759,8523276326),(760,216055242866692),(761,218254266122244),(762,77380144857964065150337196),(764,1819489987478298665),(765,222652312633348),(766,224851335888900),(767,454892702644117542),(769,3252489),(770,8523595823),(771,6778658893),(772,108309479465020),(773,959372286095548468),(774,69823350833199),(777,117111142457365),(781,3219749),(782,3252517),(784,3350821),(786,3252519),(788,216057927548972),(790,217707194990636),(791,990388907281733631615105925138),(792,222105241501740),(793,224854020571180),(796,7248552027),(797,4362444841),(799,213861052039244),(800,216060075294796),(805,56631627628551),(809,77380144799411771631214737),(810,3252549),(815,3252551),(816,3318087),(818,222657145061452),(819,532539),(820,217709342736460),(822,125908511531156),(823,72846340790326953747202212),(824,463926290647785513),(826,1026900988382969956),(828,116558031536260),(831,864771401797632064),(832,16040058967),(835,1143994578694602878),(841,963850593599782998),(842,819735405523927094),(843,1035908187637710950),(846,657604719426961424),(851,54429382639636),(857,7248240693),(860,9408924972660719100111),(866,1008886589873487968),(872,1220695),(879,463926291520200745),(883,8523472967),(885,463918595073040425),(889,117108927635517),(891,56627600588807),(892,125909182669013),(893,463901001746030614),(895,232759023551604160548831281156),(897,5839044627),(904,3726584609449915523078),(910,62129789706317),(915,495452588020785190),(921,1013428677709635717),(925,463909248217456662),(931,906210194052786850746367066150),(943,32989040254996),(947,222657480679500),(961,69824827506767),(966,8523276338),(970,5838807047),(973,224855966687252),(977,67076987822125),(980,8523595838),(981,8523595831),(982,9408924968812025708757),(984,405366852517666820),(987,6308945990),(988,8523620407),(989,6510329933),(990,5838921748),(992,67624126308374),(993,51682885394454),(995,47832917008437),(997,47834259308599),(1000,3691421725),(1002,201766424133708),(1003,8523726942),(1004,30240126828564),(1005,1080990919531700437),(1006,47832446959624),(1008,8523726910),(1012,3320765255823988736044),(1014,6510215197),(1015,56631627382820),(1017,26391030702085),(1018,69826572509246),(1020,72846562326919316090921136),(1021,31133160660864922755973138),(1023,8892199939422498898056),(1027,62126769537041),(1028,127558718496932),(1029,33854018585810625662386222),(1030,8523358256),(1031,14966317111),(1033,1080991469287342276),(1034,508942496181968945),(1035,32989040255012),(1036,56631627227183),(1037,62129185456164),(1038,572010484829044787),(1039,10846928735012546469897),(1040,41786072432646),(1041,8523620432),(1042,8523710556),(1046,4362510384),(1047,47832446869511),(1048,712712),(1049,6913007703),(1052,2751643665),(1053,50581897388052),(1057,6308945939),(1061,56629010030633),(1062,69825297104947),(1065,1220630),(1067,391858250309730311),(1068,67077793423452),(1072,8117526766908999114802),(1074,67077793030189),(1077,1085491219550183581),(1078,4362469405),(1079,8523538497),(1081,4362526749),(1082,495452589698629654),(1083,572024230469492830),(1085,60480052568102),(1088,38387490413869084560539692),(1089,12281954406),(1091,47832447107091),(1092,8523538487),(1093,51682885427238),(1095,9445746394417000456352),(1097,67077793423420),(1098,62129185521700),(1099,139652338819167),(1101,8523538494),(1105,69826572509278),(1106,9445818464106740195504),(1108,62129320009764),(1112,62129655373895),(1113,10773132750418941878293),(1114,66497856797758229383905413),(1117,1080980468465541161),(1118,819740898450972726),(1122,62125158727697),(1125,508962287257034793),(1130,59380406648868),(1131,62128917282893),(1132,1220616),(1133,8892375602351109095620),(1135,255033179546539802133392408580),(1136,8523620444),(1138,4161200178),(1139,450580),(1140,1837530776884428881),(1141,32989308690452),(1142,62129185767492),(1143,35737819275286),(1144,69826572492860),(1145,2751700997),(1146,495452590638030889),(1147,6510313563),(1149,69826572509271),(1151,14430142566),(1152,69826572197929),(1153,62126769537065),(1154,139652338819164),(1155,19345063877848428137775132),(1157,4161200147),(1159,968354193227153534),(1161,47833453936695),(1162,59380540940324),(1164,132506520756388),(1165,450568),(1166,4362469423),(1167,4362526768),(1174,56631627358255),(1175,8523620411),(1176,56631426293839),(1178,572019281391935567),(1179,3542180230654153293840),(1180,6510215247),(1182,463906499438460975),(1184,97926976340410231442186276),(1186,6174498845),(1187,4132476041012858945552),(1189,56631426162767),(1191,67077457584181),(1192,6510313559),(1198,19042574141505591390339090),(1200,56629546868774),(1201,455617248938158362201187606598),(1205,62129789771824),(1206,6174548027),(1207,69826572492892),(1208,722987208006830026910370938884),(1210,59380540940356),(1212,62129185521724),(1213,1044961020786016365),(1215,508962286787174420),(1216,62128917282833),(1217,572013783363805225),(1222,8523726935),(1223,125909182677205),(1229,120960776315013),(1234,9445881440274957778999),(1235,9445881516150522241214),(1236,125908578640020),(1239,3557179421),(1240,1062977070777933988),(1241,4161200181),(1243,8523276341),(1244,129757943210197),(1245,5838921736),(1247,986407079945396372),(1249,4362584093),(1250,69826572509239),(1252,1031448024491663508),(1253,745559),(1254,1148541614803345562),(1256,35737685082148),(1262,30829748465705265861550086),(1266,4362584117),(1267,38386900045993434027507756),(1271,30829305680793252013326340),(1273,88859848212345678522023942),(1276,51682885484599),(1278,8523538514),(1279,50581092057133),(1283,1475820599486753849348),(1284,1044953874766004359),(1285,1008926177124515936),(1286,3320765255821304053764),(1288,1819489987276906525),(1290,495452587550883862),(1294,3542193746400837730332),(1297,572024230469533775),(1298,3984951620871116988437),(1299,712724),(1306,1013430876733210772),(1308,4169455102501000265774),(1309,30225285519868054475153412),(1314,463922444504588329),(1315,1783487578738401321),(1318,3959857188),(1319,217707664891948),(1320,14610114074992253001772),(1324,8523710524),(1325,33853944789819433645621292),(1326,7248511027),(1328,255033179546553315131432206357),(1333,88255311515560969450618884),(1336,3557105669),(1337,6510329947),(1338,1085497268072390852),(1339,98530332310453589293457414),(1347,1157565304919687264),(1354,59379802447925),(1357,50581561843748),(1363,1476534279),(1364,5838905373),(1370,35737685041172),(1373,572024230469533743),(1377,58337681405931764137042065),(1378,1044953874765512773),(1380,508963389318815791),(1382,62129655373872),(1387,1008911878170869847),(1388,97314363261008),(1391,1044949475913162761),(1393,31133160660864922755940356),(1395,34154294447124747430969348),(1396,418872699906048006),(1399,8560226112736332939399),(1400,38085258954455229361668140),(1401,224853684822022),(1402,47832446976007),(1407,14905261979071758606377),(1408,69823350825001),(1409,127008962683044),(1410,62127776047141),(1411,1824005680592560149),(1412,69825095983126),(1413,756683909819277361),(1417,56628540252201),(1420,47832447131665),(1422,14942254543110095839236),(1426,1153061699789250623),(1429,508963389520404559),(1436,292764215100547094),(1437,405366852517289988),(1440,22541464928273),(1441,69827176570927),(1442,30240126844950),(1443,180229),(1444,217709476847662),(1447,15906349148),(1448,279807093676060184251115978796),(1450,15503482966),(1453,463926289976598566),(1454,508967237810921513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16740a8897b0b8d 0x1b2c17089af0716 0x1194291836b00a6 0x5bc4044053805e) (w 0xeea029c52300a6 0x1b4577405786d6 0x29e52c879080b7 0x99405385e10295)) (q (w 0x1b2c17082d30ea6 0x11843be852309d6 0x29e0d5802f08ca 0x29c06a80cf0771) (w 0x148c01a805b0aba 0x17842ca40a786d6 0x2a5407ac75304ca 0x11f441287910ad2))) (q (q (w 0x282c29880a702b6 0x148c1b589190a02 0x119402b8053006a 0x37407a40a7805e) (w 0x15c01a85230ad2 0x29c0a8802f08ca 0x14c4340859081eb 0x33c0ad847d104a)) (q (w 0xe2c3a986cb04ca 0x11843be879101ba 0x544017846500ae 0x148c01a805b0772) (w 0x29c0b8855d06d6 0xb5407c405781ea 0x15c03d8a0a80b7 0x14e017846500a6)))) (q (q (q (w 0x2c4c02bc5ab0e81 0xe04412878b0f22 0xc40ad83a308fa 0x14c42a28179006e) (w 0x1c5c01a852306d6 0xc6017846500a6 0xc403dc5231371 0x126c1c586ca8063)) (q (w 0x14c01a836b07c6 0xa7a053c02f08ca 0x3540bc81db04be 0xe2c365849302b6) (w 0x16c3a980350a46 0x5440538a0b00a6 0xc6018802f08ca 0x11f441285a70f21))) (q (q (w 0x14c40bc803702b6 0xdac0188a75068e 0x140c017846500a6 0x6da018c52306d6) (w 0x3bc0c5873b15be 0x169c0a887410f16 0x1df401a85030b56 0x1194029871708c2)) (q (w 0x14e1b58523005e 0xb6c3a987bd0249 0x56c05f80d70d96 0x14c441285c708fa) (w 0x148c2b9836b09fa 0x1e442d980310efa 0xbc232846100a6 0xc2029c7b90063))))) (q (q (q (q (w 0x117c00440a78a12 0x11842b980a70f0e 0x2412029c053005e 0x29e018802f08c2) (w 0x15cc05389510011 0x11f4018802f08c2 0x16c39c40a7864e 0x16ac412800280b7)) (q (w 0x29c23e805300b6 0x20240a8807b0a62 0x142439f405b8a46 0x1cfc0a4874a80f7) (w 0x11f4029803108c2 0x225c3eb40a7805e 0x2094298858d0a9a 0x2d3c14640d588fa))) (q (q (w 0x11f406a80030a02 0x15cc05380510bd6 0xc401a846508c2 0x148c02d802f087e) (w 0x1ea02dc5ab06d6 0x14c02d807b88c2 0xba02dc02f0062 0x14e018805300f6)) (q (w 0x207413f407b8b56 0x81403e8375014f 0x118405f8035019e 0x1ec0018151005e) (w 0x148c404836b0062 0x1f41ad820480fb 0xdac05f80350aba 0x1f62918809006e)))) (q (q (q (w 0x29c06e80a30ea1 0x67c03683a306ea 0xc2a2817900fa 0x202427e8151006e) (w 0xc401a852306d6 0x118403d80bf00a6 0xd602d815b005e 0x20a01bc05b02b5)) (q (w 0x114425484ad05b2 0x121413386cf0d86 0x209452c847f0912 0x13f400185310b66) (w 0x16bc1b585230b56 0xc401b80d708c2 0x14c2b9803500a2 0x148c1b58503005e))) (q (q (w 0x27c0688560805f 0x2bca018c02f0cda 0xcaa01ac79b0f2a 0x84c4514037825a) (w 0x17242da822a80a7 0x1af4387825d10da 0x14368871480f7 0x222402181e080fb)) (q (w 0x21bc046870e8087 0x10941ea84c90e42 0x1c3a041c0050e2a 0x8b4145886d0a56) (w 0x294054808b0066 0x5ea019c6bd084a 0x1c3c12e807b008e 0xcda03dc6bd128a)))))) (q (q (q (q (q (w 0x137c23e807b05d6 0x1b6401984070126 0x6b2019c42507ca 0x1c8410b87e906e6) (w 0x270c333847d0916 0x1c3c03d886f10da 0x1743868033027a 0x20c402180c50182)) (q (w 0xf9451389cb1552 0x1c5403e80830d7a 0x177c4d34033800a 0xbe443787210087) (w 0x1c3c12489c30e3e 0x1a7c0028715011a 0x1c3a03dc0330d7a 0xdac38c407d90de))) (q (q (w 0x112c0a8835d112a 0x20b4161823f051a 0x1c7c585870f100e 0x1c3c03e872106e6) (w 0x1a7c03d8497011a 0xce00287150066 0xcc36885650889 0xce23280050e2a)) (q (w 0xcc38b84a707cd 0x40c02285fc80f7 0xebc0748459168e 0x210c26987bb08fe) (w 0x12ac03d80330e2e 0x29ca03dc0330e2e 0x41c1c1407d8946 0xcc38b807b0e2a)))) (q (q (q (w 0x64a019c08d0e1e 0xcc389407b809a 0x20e0fe844e8067 0xfa42ac84b907ed) (w 0x236099817a8117 0xdc0d085770c19 0xe3c03e8665075e 0x64450640378b66)) (q (w 0x27e0e680328127 0xca051c2ef0509 0x12ac3b840a582de 0x2a625d8454814f) (w 0xca067c1c90065 0x3ac50340d58ffe 0x37607f810501c2 0xcfc07ac3f507b9))) (q (q (w 0x1cca07cc59d109a 0x119415f411188ca 0x14f417f8974823b 0xb7420284fe823f) (w 0x4962f281eb0ca6 0x1a7409282b30c15 0x152c09189bb00ce 0x15741b284650cea)) (q (w 0x77401985610dda 0x1a4c077828f06b2 0x4b60028678824b 0x1a52021c5c10085) (w 0x152c05c803d024a 0x77404d856106d6 0x2e61b2812d06b2 0x1b94096886f0d25))))) (q (q (q (q (w 0x13fa092c3590172 0x2e41ac85610086 0xdcc26183c28087 0xd642b080430f5a) (w 0x1a1a021c46506ca 0x10e33c8043024a 0xd6205cc6df0375 0x11a4539412596aa)) (q (w 0xcc412686370c82 0x17f209fc92d0de6 0x4141d780e10052 0x1a1c03ec07d0206) (w 0x165c21685e107ca 0x9a402e83950096 0x19bc1328695038e 0x78c0a781290076))) (q (q (w 0x14a402186c50d2e 0x1c2201dc3590ac2 0x24c409f80370b52 0x14c429e803b0dca) (w 0x2e44ba81fb0066 0x49434b84e90fde 0x1b141ac835d0136 0x19e434986750086)) (q (w 0xde02186c50a12 0xd6401b855d0cf1 0xee2948032806f 0x332021c42f0449) (w 0x131c18440b98672 0x386232888e819b 0x46a05ec3250179 0xdc40bb411b806e)))) (q (q (q (w 0x4a616a81a4824b 0x192a045c3770115 0x54c0a2413f89d2 0x52612c8032828f) (w 0xca0a5c25b0065 0x944019415382ce 0x5ae131803282cf 0xca0b7c2650065)) (q (w 0x149c01941718a4a 0x5ee290803282ef 0xca0c3c2ab0065 0x1cc0194189855a) (w 0x1b6036803280e7 0xca0b6c16d0065 0x664019418d8552 0x64e0cd80328323))) (q (q (w 0xca0cac1a30065 0x67c019407180e2 0x66e0e280328333 0xca0cec1c30065) (w 0x71c019419f8396 0x5f60d5817c8067 0x23da0bcc1ab02f1 0x82c0bc41a388fe)) (q (w 0x19e20bcc50309fa 0x236422341a5805e 0xae20d5c0370cf2 0x6aa0d6c03b00e6) (w 0x19e423083a500ba 0xd6c2b080370076 0x5060a089d08357 0x169c34b892d0451))))))) (q (q (q (q (q (q (w 0x2e4224805b0cea 0x135c25384a10afe 0x15844b6804709a6 0x11e36280370242) (w 0xa0202dc5090d25 0x218205cca9b0c26 0x17342e3847d0b3a 0x2e40a885050a62)) (q (w 0x19c33981348173 0x1bdc1b088210caa 0x170c2d686970dbe 0x5140a381590a7a) (w 0x29c401784610cea 0x48633c85610136 0x1a2403e837b0ba9 0xe3c49880ed0cba))) (q (q (w 0x40c34e80eb05e6 0x1cc2748695020a 0xcc34b818700ba 0x53c5aa86750336) (w 0x6ac017803b029a 0x5bc33c844d0136 0xba2019c5610242 0xcc33f407d8322)) (q (w 0xcc2de890e8067 0xcc00286c48067 0x21ac2b040338cf2 0xcc51386928243) (w 0x486090801d018e 0x112c063847d1075 0x19fc01b80db003a 0x125c0bf401d8242)))) (q (q (q (w 0xcc3498037003a 0x168c42b401d88ca 0x16a06dc27b0e22 0x7600e86c50066) (w 0x17cc2fc80971691 0x1a140ab80c30bf6 0xb5401a879514e2 0x7600e86788067)) (q (w 0xa74137821f01f1 0x16ac34340358532 0x2384487405b8d2a 0x7409686c50236) (w 0x3e62d38686812f 0x46e04b88890d25 0x3e408d85af0d29 0x46e3d88a6a81f3))) (q (q (w 0x48600e88b305e9 0x4843f780251041 0x187c328811b0002 0xb5c00e86650c7e) (w 0x22c2d9811f09d2 0x25c34980f90d2e 0x210c077895c8003 0x16942ad84550f52)) (q (w 0x421c85b90966 0x13a400e85b305ae 0x25c34980f90d2e 0x46e23288da8003) (w 0x48604b89cb0d25 0x9c43e5811f0ff5 0x1a5c090859d0b46 0x25c34980ef01f2))))) (q (q (q (q (w 0xe3c01580b4825b 0x46c34e86c50f7a 0xdc1ba8377035a 0x158401d8679003a) (w 0xa6c0c784150242 0x3e434b80ef025a 0x175205ac0970d26 0x11641fa811f0faa)) (q (w 0x3bc05a88750436 0x1a5c00081210136 0x2d604b869301f2 0x182c1ad811b008d) (w 0x1a54028818d0cfe 0xec0008687016a 0x7401b85610136 0x633c80970d26))) (q (q (w 0x279c21c88430c5d 0x13a4045811f0cca 0xde0ec86310b66 0x1e8c01b85af0d2d) (w 0x14433f8b01099e 0x25c349801d0136 0x16c2d986950002 0x2c9414e40378cea)) (q (w 0x3bc0c588f5148a 0x16c2d3869680b7 0x16e04b86930002 0x177c2f080470cfd) (w 0x1a4c00e856100b6 0xd2023c679012e 0x16cc182833f0f46 0x158428e83b6806b)))) (q (q (q (w 0x11c34389830d2e 0x16e00080970d26 0x1a4c2b0851d0015 0x241a005c697012e) (w 0x209452c848b0106 0x2d62d9853d05fe 0x23c0aa86511281 0x2d44f3863f0a7e)) (q (w 0x2c2dc87d70972 0xd402d8315061e 0x3bc02386871306 0x7404d8001006e) (w 0x69433a80970d26 0x8c13f40018ac2 0xd3a005c0c90202 0x35c05140358312))) (q (q (w 0x1f2c2858b44806f 0x58a023c59f01de 0x9ac526827d0052 0xa630d8629059a) (w 0x1fd202dc533028d 0x14e2d9854f00a6 0x25e3c489790f1d 0x145a04dc2d50289)) (q (w 0x240a051c389032a 0x88c06740b585b6 0x52c04f40f9813e 0x25ac10f85fe8203) (w 0xb34475411b8466 0x4b64b0827a8243 0x4d629f815d09e5 0x17c20a5c3b511cd)))))) (q (q (q (q (q (w 0x157c3448b470122 0xa741f8822104e2 0x15cc39d83850536 0x1020a6c0e70316) (w 0xc8c1ff414f82a6 0x1540c5872682af 0x90a009c3170026 0x4ec1364055827a)) (q (w 0x5c008800082ff 0x5400e40118036 0x67200bc019001e 0x123c021401b85e2) (w 0x7623284e509c2 0x7426484c30021 0xc0c40a401d81c2 0x2ad419440e1923e))) (q (q (w 0x696235846c8323 0x12a0d5c45f0e79 0x117c3a041ad8b32 0x5240208350836f) (w 0x6f609b86ac8293 0x4ec177814906ad 0x2d420a4c1890bc6 0x70623f84850b86)) (q (w 0x24e20e1c4790d8d 0x39403441c5881e 0x41414080ff0046 0x207c022812c838f) (w 0x151c23b810302c6 0x71c06180c90bf6 0x18c4301861d0c4a 0x201c10b82fd149e)))) (q (q (q (w 0x71e55385f2825b 0x7260908a5b0251 0x296c30e81630281 0x3240998667149e) (w 0x18dc126838f0392 0xcc419582170052 0x1dc2014c2d50266 0xdec4f941419066)) (q (w 0x4020b1c4e9027e 0x16ac39e410182a6 0x16d424587b082a7 0x224c2e6802d1656) (w 0x14cc27488ed1036 0x6ac3a741c98ee6 0x5ac56141ab8b56 0x72c03e819e8397))) (q (q (w 0x1f60c3816b00e6 0x61e0b58073013d 0x52e0c482ef0295 0x24e0fa81c50125) (w 0x70420c84f701b9 0x3763af812105be 0x32406182690125 0x7c23f848501ba)) (q (w 0x1cf2049c7750356 0x6b409840dd91ce 0x4c613489ff0b92 0x4c416680e707f9) (w 0x27fc06e80c90186 0x9a43b884eb0126 0x71a049c7750e7a 0x30c0e286690a8e))))) (q (q (q (q (w 0x18c2a340dd8192 0x19a406e80ff020a 0x135c23f8485038a 0xc8c03e86a90832) (w 0x1dc40d5801f06e2 0x5dc3b880930386 0x48416f8a3a8127 0x28720d6c75f0fb2)) (q (w 0x237a0d2c1a50e3a 0x69409889ff059a 0xddc28681ad0186 0x11c14d800b043a) (w 0x1dbc07787c7134a 0x1dd413489af0b52 0x178c26684eb003e 0x24e0a981ab0126))) (q (q (w 0x9a447281f311cd 0x12c076815d02be 0x1dcc27482691592 0x1dd40d5801f0126) (w 0x3b624288d68127 0x1dca049c09302a5 0x7c0a880a51152 0x4c60d580930eea)) (q (w 0x1dcc43d8553007d 0x61c0ce81770306 0x5cc354816b00e6 0x52c36380bb1302) (w 0x24c3b881890262 0x1ce0d5801f0eea 0xbaa05dc1410edd 0x3e414280cf0326)))) (q (q (q (w 0x33e0c48177014a 0x1dcc0e48117072d 0x40c05f805d019e 0x16a43b780ef0f7a) (w 0x1cf403981490d8e 0x62400f877506e2 0x7e2d581ab0126 0x27c0cd806d0351)) (q (w 0x5bc01d80bd00e7 0x1dd42d480ba8127 0xbe40bf86c6813f 0x1dbc2b587c70fa2) (w 0x27c21785a90b2a 0x17840b7803b0e7a 0x16ac00b81ab003e 0xd40a78092802f))) (q (q (w 0x1440c485e102de 0x229405840938ae6 0xbac2b585f50b2a 0xbb417785e10676) (w 0x5bc0c48093013f 0x6ac00f80170076 0x30c1de40178dda 0x39c0fa8b470206)) (q (w 0x7e13488e71366 0xcaa00bc5a7002d 0x20b2049c32f15fe 0x293c04940b1848a) (w 0x1942f985fb156a 0x3fc08280df01ca 0x34c45a828c8127 0xc34189862c8177)))))))) (q (q (q (q (q (q (q (w 0xb6452740bd8476 0x1d6a067c331065e 0x1842f940d388be 0x17f415d866881bf) (w 0x3fc03080c30be6 0x68c0e28a710206 0x29c40e281a31676 0x16c439e40f981da)) (q (w 0x8745ae89708263 0x18840d087f30442 0xcc429681a705b2 0x1dc20a0c245065e) (w 0x5262d4876f0a12 0x1bec0a5c5a70ee9 0x5c2d4876f01e6 0x28e42be40f382a6))) (q (q (w 0x6d40cb84bb0a1a 0x17cc0b288430e06 0x2d1c151861d0c4a 0x3a44e580cf060e) (w 0xb64122832f0f2a 0x1f72067c9030592 0x6e20a7c0650fe6 0x52a0afc887163a)) (q (w 0x57c00b81530316 0x53c189830d0c62 0x5c2d4876f02a6 0x127c522814a82bf) (w 0x14ec2be854d0bba 0x1d3c2f182f902be 0x16a43b7815308be 0x52e0a480170ef2)))) (q (q (q (w 0x14ec0c586890949 0xfbc02685f1039e 0x27e4485823b053a 0x173c0a7814b1226) (w 0x54c07780170ef2 0x163a026c5a90ede 0xc345138a470182 0xbe41a982ef0d8e)) (q (w 0x4f411685e301e6 0x117c3a7804d1176 0x1de42d4876f02a6 0x1d9a079c149002e) (w 0x62c57886310792 0x1f0414e83ef04de 0x3cc48989f90532 0x3bc0268233047a))) (q (q (w 0x16a43b785cf02a6 0x240a026c0170ef2 0x2bc14d40f385b2 0x173c0a640af84e2) (w 0x37c081404d809a 0x29c4061852f149e 0x18ec117803281bf 0x56406d40338662)) (q (w 0x1cf4026801681b7 0x5e2d387750b56 0x9a449e819101fd 0x13627b875f058a) (w 0x6400780150001 0x5628681a4801f 0x67200cc1b70ea5 0x1aca0a4c22d00ba))))) (q (q (q (q (w 0x37a0a5c1d3052a 0xcc419580930472 0x714237409385aa 0x37e0d1824501da) (w 0x40c06180e50091 0x176c3f44049820a 0xb7c316414d9102 0x3c175414f859a)) (q (w 0x57e007817482a7 0x1f20b2c00f0569 0x3c04f407d801e 0x3e0078054813f) (w 0xdea02ac4950021 0xb43d840eb81d6 0xae242802a82d7 0x11ca0bac5e30039))) (q (q (w 0x2084c4b50212 0x1732038c07100da 0xe320bfc8d504f2 0x14420c3c39f1412) (w 0x1e1a03dc50f00f6 0x16a43a540098012 0x16a43c041918e7e 0x88440541938f3e)) (q (w 0x1f5c3d4847f07d2 0x12c447088230796 0x10f41d541978b66 0x1d742d48750833b) (w 0x1df42d487908343 0x169c284878a834b 0x6a61348a60834f 0x115c23f819d0295)))) (q (q (q (w 0x52e1358a4d0d66 0x1d616f80750159 0x1dfa056c0e501fd 0x1e12072c7990b52) (w 0x143bc40fb81f6 0x6ae2d7873c833b 0x6b6274893102c5 0x24f416882c50351)) (q (w 0xbec0d441b584d2 0xcc4195881703e2 0x9a449e804d036a 0x6d600b877a809b) (w 0x16a43c880050ef5 0x3b40d187e88373 0x24bc0e28b4310ca 0x1b220cbc5b3032e))) (q (q (w 0x1e1a0e0c6d50b52 0x16bc0c841c38b56 0x65c0c9801f038f 0x12c2fe401f8a12) (w 0xb9c582859911d2 0x5dc4d8404b84d2 0x72601780b6832f 0x205c0ae804b01ca)) (q (w 0x63c0d480c305be 0xc340d184f701fe 0x9a407381f511ca 0x12e3dc81b50f72) (w 0x251c042805f15e5 0x228c0a68049075e 0x208c49781a3090a 0x16cc25688e10962)))))) (q (q (q (q (q (w 0x1a9c4f9405f803e 0x2b42a3837b0046 0x1f2011c0ff020a 0x19b43c386ab0646) (w 0x5dc01180bf01ba 0x189c32e816301ca 0x3b433286410cd2 0x64423c81c1038a)) (q (w 0x22011c1b50346 0x6840c880230b62 0x8e00f804b00be 0x13a429989310295) (w 0x544298819701ca 0x293435980c3090a 0x12e0da812108ae 0x188c09681ad0051))) (q (q (w 0x12c31886290cc2 0x4cc02682170b7a 0x8c16a89e50662 0x1f0c005401f803e) (w 0x7e284801e8047 0x1e42014c5af0e7d 0xf439e404b80ae 0x16bc3a0404d8e9e)) (q (w 0xa43c040578f16 0x140d587748053 0x7c4db80570052 0x15e0b787f88053) (w 0x1cf2027c04f0ea1 0xf402fc73f000a 0x21c43b404f809e 0x153c3fa83c910ca)))) (q (q (q (w 0x16c43be407d8b66 0x21e4db8741010b 0x1f404389b7009d 0x802014c01f0052) (w 0x5d409d86c909f2 0x6940dc81b50f0e 0x6e40e140ad803e 0x6840568191003e)) (q (w 0x11408140298052 0x8c17386310bf6 0x10ec18883190f6e 0x27f444d84bd0b46) (w 0x5d2011c0e90b66 0x1d2c36080ad8276 0x9541ae8a2481bb 0x48629980bf0896))) (q (q (w 0x1b5424b89c90f32 0x3fc2d580bf08ca 0x1d52096c1b501ba 0x119405f81211392) (w 0x4b4361849701fe 0x12c0da80e91552 0x3a457a41218046 0x52e1ce81be825b)) (q (w 0x27fc10d88b10029 0x30c1fe88650a76 0x4b40a580470f7a 0xd2c0fa800b0626) (w 0x3a409082690f8e 0xf406e40159552 0x1d742d5873881bb 0x12e025804d01ba))))) (q (q (q (q (w 0x1b34026c1350351 0x21ac02687548243 0x6d4023802f0242 0xbc09a8788809b) (w 0x11c0da804d0352 0xc4c096814b0f7a 0x1f1c1a581f50016 0x5405b804b04d2)) (q (w 0xa40748aa90046 0x28e44a7400b803e 0x11422c821b0976 0x8d42a4860100d2) (w 0x8441681330656 0x199c51380e91396 0x5616a88071062 0x32416a86670119))) (q (q (w 0x289c00580150186 0x862de800a802b 0x2724225860901c9 0x7040da849708ca) (w 0x5400582d50042 0x1eb2014c0c7017e 0x125c3c3806f019a 0x7040dc81b501f6)) (q (w 0x2c00f80290b7a 0xa606380bf002a 0x7c01485bd0349 0x152014c0150016) (w 0xbc3d686b9091e 0xd9406640458076 0x1ae402285a7030e 0x1401d842f005e)))) (q (q (q (w 0x168403d404788ca 0xb543af81c68097 0x9f42ba804a809b 0x1d411a82fd0252) (w 0x1340c983310656 0x1e1c3af80470f0a 0x6940da82d5000a 0x2c00a80290042)) (q (w 0x11f44c7400b803e 0x13c02d81430efe 0x16f40028465136e 0x146c0bc40158016) (w 0x1f43bf878106d6 0x21ac08880b700b6 0x16f43a880150d92 0x56005800508ca))) (q (q (w 0x26dc027807d11fd 0x5600a85bd0ede 0x1e2a00fc5b10e81 0x19c02440218b5a) (w 0x121423f84b1128e 0x3e441183e911c2 0x5600a800b010e 0xa625c89350f05)) (q (w 0x39200ac0230029 0xb54232802f028a 0x3ec0dc81b50012 0x8e26680150016) (w 0x11e122886d0d91 0x5d409d813d021d 0x6840da80050f0e 0x5400580230162))))))) (q (q (q (q (q (q (w 0x251c2a388388047 0x134c26b84af0cd2 0x5140a385c30a7a 0x68c049800908c2) (w 0x3ec01780e514e2 0xf341cc4049836a 0x22540a7817f0192 0x56408d853312fe)) (q (w 0x3e4024404b9196 0x540058023034a 0x1262ef81388047 0x374352875d0d86) (w 0x2dc07481231072 0x11940ac809b0716 0x124357404d836a 0x1263cc87970d9a))) (q (q (w 0x289c24b80bf1391 0x20e4024802f0da6 0x1340da80e91552 0x12600a80230016) (w 0x1e643aa80ad0d99 0x15609e8174809b 0x1a636186d50d32 0x1a424b88531391)) (q (w 0x2c45548839009a 0x6d4232805b01d2 0x12400a80230016 0x2c16a80328093) (w 0xc6c06d40338046 0x55a026c1590166 0x19c402687410586 0x2a1c01781a70f12)))) (q (q (q (w 0x1e4435686cb0ea6 0x540198509016e 0x3a441c8aa90092 0x540da800b0046) (w 0x136049800a8067 0x106a02dc36b0171 0x154c2cc84530792 0x1e2203ac29301ee)) (q (w 0x16e284804b00b6 0x146c409808102f1 0x1d40a7407b86d6 0x1bdc2fe85f30cee) (w 0x289c06480c304f2 0x16c161807b0f16 0x1d4c3c486ad026e 0x2aa428488390d96))) (q (q (w 0x6d4025804d01d2 0x15cc00a80230092 0x26a2005c00b0066 0x5607480ff017e) (w 0x2941b581770a05 0x10c0b240238016 0xdac0bb86f908ca 0x120c08440338016)) (q (w 0x34414540498872 0x2c0c480368097 0x3044178480806f 0x121c3de80c50206) (w 0x1e12026c00b01de 0xbc019405b833a 0x1d618180f08067 0x2fc145407b90e6))))) (q (q (q (q (w 0x1f6005818911ce 0x7fa025c00b0095 0x2a453b4081822a 0x17cc21d88870e06) (w 0x1e2a043c0ef0cbe 0x7243dc8053000a 0xa6c32e80ea811b 0x14ec37385a10c52)) (q (w 0xc540f385150a22 0x62c3fa854f061e 0x2360e4808d0f02 0x118405f847d040d) (w 0x6e4336812f0062 0x2832018c00b06d6 0x68c0e28b47015e 0x24407680e701fe))) (q (q (w 0x1540d240938316 0xc43c386ab0126 0x6840c9818b057a 0x16b4046c1c9011a) (w 0x15cc3ed80a08127 0x8c22f808d0392 0x24e011845f0126 0x1ac09280d102b5)) (q (w 0x23142d483df0d56 0xc40984fd03a2 0xdac581851b02a2 0x7242b9808d0126) (w 0x1ae005802308be 0x23629c848b1049 0xe42049c88900d5 0x117c0e4409b8316)))) (q (q (q (w 0x2445a386fe815f 0x2c07784ab01fe 0x1c1ef81268163 0xdac28d84fd1026) (w 0x8a003c00b01ae 0x2bc035804d0162 0x2e600580ca8167 0x222c443829d0256)) (q (w 0x3bc061c18b082a 0x1b3c056878a818f 0x6f2056c79f0eae 0xbbc0a88007118a) (w 0x15cc3a986cb1606 0x31c05687db0016 0x122c52e40078ae6 0x272c4798a3915c6))) (q (q (w 0xa6c2a9826f06ee 0x62c3758385110e 0x15435840c981de 0x1563cf87570f16) (w 0x8f429d82e30101 0x2c0c05e815102e6 0x244479808700aa 0x324077883911ce)) (q (w 0x1ac22f80b3000e 0x1e01180af0126 0x3e00585e3001d 0x1ae00580d70301) (w 0x1cfc0c883ed025d 0x1d0428480070e82 0xce0198081800e 0x24e040800700bd)))))) (q (q (q (q (q (w 0x1d22057c06b0101 0xbc3ed874511f6 0x4f441c86a28167 0x2d439c817501d2) (w 0xbc3a480b30e96 0x20400380af0d82 0x412019c0930066 0x2c0c6886d0292)) (q (w 0x24e33687848103 0x228c07980ed0461 0x1df43c087510fea 0x1642d7806b0cda) (w 0x1df2057c00b01ae 0x684035866d01be 0x8c0178093015e 0xcc00580d700b2))) (q (q (w 0x1402987808127 0x1b22029c05b0b5e 0xc40e1405b8b62 0x70a018c05b049e) (w 0xc42d8877d00a6 0xc60198093005e 0x1ac3c740538a12 0x8c029802f019e)) (q (w 0x14e0058031000e 0x14c03585090ea5 0x2c018803300b2 0x289c333840080a7) (w 0x1ae436822f00b7 0xbc31d87950da6 0x8e0058023019e 0xbc436a82f712c5)))) (q (q (q (w 0x9dc00085ab06be 0x57c29584030086 0x1b0c1b584650df2 0x2c2d786cf0d96) (w 0x226c02481b08087 0x10c046c08d0b66 0xbc05b80290a12 0x1c01980530046)) (q (w 0xa404640078062 0x25423280148047 0xc40198509000e 0x2c24b8412800f) (w 0x5c3dc877a802b 0x1940824029800e 0xa4003873c805f 0xc6005828a8053))) (q (q (w 0x14aa019c00b0511 0x2c14240438016 0x19600580d680a7 0x362046c00b01a1) (w 0x2c0b040938016 0x2ce0058152815f 0x6ea05ac00b0669 0x2c1b440c98016)) (q (w 0x33600583968197 0x241a068c00b0521 0x2c10a40d78016 0x276005809c81b3) (w 0x14206dc00b0811 0x2c02c40518016 0x37600582ee80b3 0x29201fc00b007d))))) (q (q (q (q (w 0x2c0c440a58016 0x3ae005816c81bf 0xd2076c00b0319 0x2c04f40358016) (w 0x3ce0058100813f 0x2ea07bc00b0519 0x2c06740bb8016 0x2e0058140819f)) (q (w 0x3d2009c80f0025 0x1ea43f082c905b2 0x1c3b840f58b7e 0x89c0cd40298052) (w 0x37c0b7805700e6 0x15c003874e80af 0x5c405285ad085e 0x4a02bc02908be))) (q (q (w 0x16b4003877508c6 0x15340eb88a48027 0x62c0738a151072 0x4c0d081930bca) (w 0x113422f80290b5a 0x4e003801700ae 0x1c00b800d0ef5 0xc9c06980138026)) (q (w 0x1c39e8013016e 0x5e06e80328027 0x1c3ba89c50025 0x1c00640138b5a) (w 0x3600381b50026 0x1cf2009c0070369 0x16c4006c007001a 0xa4437876e8053)))) (q (q (q (w 0x262009c013000e 0x142014c00d000e 0x1d3c053804305ca 0x342d780070eea) (w 0xf202bc0290026 0x16bc3ba84bd05ca 0x1d3c003800d0086 0x4c003802900ae)) (q (w 0x1ce2003c007036a 0x3600c81070f72 0x4e04680930001 0x6604980eb0061) (w 0xa600681070109 0x3401485b10ea1 0xa606f80d4801b 0x404980eb00a5))) (q (q (w 0x1b041f680ca80af 0x1ce12785b10f72 0x1ce03987b90261 0xa200bc065002d) (w 0x7a448d878f00ba 0x17bc0c180170d96 0xa6003878901be 0x1d0202bc0db00ad)) (q (w 0x1cc3b885b10052 0x1c0648029801a 0xc5c425802080e7 0x1cc00f802900e6) (w 0x153456c819e803f 0x1b40bd80a3032a 0xa600f80a08043 0x16436485cf0365))))))))) (q (q (q (q (q (q (q (w 0x1df4014873f0ede 0x2224006c01f001a 0xa6284800c803f 0xdf2006c00d15ae) (w 0x38c21d87030152 0x2e401740738f2a 0x2445a38086805f 0x1443a0408581de)) (q (w 0x21e0068029003e 0x19400f80d10019 0x1e2404381e90d96 0xa43b880070052) (w 0x1dfc3b98005001b 0xa6437801f800e 0x1d0a00fc889003d 0xa43aa801f007a))) (q (q (w 0x1fa200fc007001a 0x12dc07a8029823e 0x1f843d4857707ea 0x1e8c267830b101a) (w 0xf72043c01f0b66 0x168413782d70052 0x1e3425f84b7043e 0x7c19e87ab0bde)) (q (w 0x13c00640298b66 0x532014c029010e 0xa425e89cb00fe 0x13a408f808b05ae) (w 0x13e014801f0b66 0x1edc03f860503a9 0x21e01484bd131a 0x27f4043859f05ad)))) (q (q (q (w 0x7e00f8029009e 0x198c039802f0be5 0x1e54319862d13ba 0x3dc104817c8053) (w 0x1c03281270176 0xce0328032805f 0x7a436080d90e79 0x1c00f800d0e86)) (q (w 0x1cfa027c5b104c2 0x1dba039c04f08be 0x296416182670066 0x14cc03980ed064e) (w 0x1c027877f003e 0x1d0a019c01f1202 0x1c00f854f067a 0x13e00f854f0666))) (q (q (w 0x16b400680050ee9 0x28a027c5b1009e 0x1ce06f805702f6 0x1e04364813b005e) (w 0xb0c2a6854f03d2 0x209452c81e708fa 0xcc3a8800d0ede 0x7c027877f0a66)) (q (w 0x13e4378033800e 0x1c01988890e85 0x35c17f8082810f 0x3426681e90482) (w 0x14cc2d98abb1446 0x2c2415b8083803e 0x14cc52c804f01de 0x1d12045c033003e))))) (q (q (q (q (w 0x22c39c873d00e6 0xb0c0f3854d0a9e 0x7c043853314b2 0x22c0434073809e) (w 0xbe09d802e8117 0x1ce439e81e90d82 0x25bc161847d0116 0x34039808711e2)) (q (w 0x1b32039c04f003e 0x1d543b980590046 0xcc006801f099a 0x360038073009e) (w 0x12f44e5807f0105 0x13c00f800d11e2 0x125c017400d8066 0x117c3a1401f81ba))) (q (q (w 0x1d1c43d4023800e 0x117c0c8402f801a 0x117c3a54033801a 0x2241b98010809f) (w 0x1d2c3a4846500de 0x1ce006849700ca 0x1cc476835d1469 0x1d042748065092e)) (q (w 0x16a039c07b1066 0x21b4196813f0072 0x1ec03986c1117a 0xcc01184e9036a) (w 0x6640404023801a 0x2fc03280130daa 0x3407680030062 0x340da80230b56)))) (q (q (q (w 0x8e006804e8027 0x1bc038831d02d1 0x19408e84970112 0xa943e5403188ca) (w 0x20bc4f7829b0b46 0x40c4778b470182 0xe6077807501fe 0x1d12027c5090e81)) (q (w 0xcc00980390b4e 0x4c44140238046 0x1f2009c00d0046 0x4c3ae874b0006) (w 0x5ac48a4023801a 0xce299834d1656 0x6640b383210035 0x2d402580010166))) (q (q (w 0x37c0da80030032 0x3401180130eba 0x1b407980408007 0xec04f8057006a) (w 0x660b785e101be 0xc2d485090011 0x1d4200dc00d0026 0xc2d480130a12)) (q (w 0x71401588948047 0x1940a880cd11ce 0x14cc31c80df006e 0xae003800d01ca) (w 0x84446a840f02d5 0x70424384890fda 0x64429986390056 0x8c00d81b501ca)))))) (q (q (q (q (q (w 0x5a00dc007001a 0x142400d401781be 0x27403885668037 0x132426184d90022) (w 0x1194022803b003a 0x6400987530bbe 0x4c001801b016e 0x1d5a008c00d036a)) (q (w 0x112c0bd835d12ea 0x15cc03284970062 0x1c23280130eaa 0x8e0b9803e8033) (w 0x45c30c80af11a9 0x20bc12a85ed05c6 0x40c5a380bf0182 0x1d5407785330f7a))) (q (q (w 0xae003801308ca 0x2454161815100a5 0x952018c53304aa 0xd605f80cd022e) (w 0x14cc00c802b0d85 0x1d4c3a887390eaa 0x4400d81b50026 0x3400380030b52)) (q (w 0x2ba408b80968027 0x20bc05f80c1019a 0x3bc2b9810301fe 0x3400381a50f12) (w 0x5c06f87410d96 0x6d400d80110026 0x15442bd4019801a 0x120c24587b11296)))) (q (q (q (w 0x2454564802d0046 0x6e29984e912ea 0x1c41c480270041 0x5ec4cd809d0002) (w 0x6c2d387808003 0x16a407281910382 0xf4a00dc007001a 0x14e42458079082e)) (q (w 0x123c4df89cc8043 0x841d783e50232 0x1bc2fe865906c6 0x20bc05f80c10092) (w 0x119408180ff00c6 0x1d0c36686af01de 0x11f42214021800e 0x16d442c402786ba))) (q (q (w 0xc42d386ce8057 0x3bc23280ff017e 0x119401a80fe805b 0x6c01080ef005a) (w 0x1602016c0df001e 0x9c20b80231032 0x124299834d0066 0x136c56282108047)) (q (w 0x1d140bd800108fa 0xd407e805d0046 0x1a8c0ba846501d2 0x6c010802d0d82) (w 0x37c00b8019001e 0xc00881b50026 0xb3c2db4001801a 0x4e241802a8023))))) (q (q (q (q (w 0x600185ab0001 0x322001c4650029 0x5600380010a12 0x7fa00bcb390001) (w 0x554171808f00ee 0x2f409e80ab0a7e 0x21435b81d700ba 0x1d7441c891b11e6)) (q (w 0x1e6400186d5002e 0x1d2c07787a5085e 0x3400080050f0e 0x3400a8791000e) (w 0x21b410b805a802f 0x1e5400186d51386 0x1e1c01e875d0c76 0x5c000800d000a))) (q (q (w 0x5e00680150f22 0x6dc2d380c30159 0x16a43be80ef0226 0x6600680010e82) (w 0x3bc5088b0701fd 0x2a1c04d401b8002 0x6c2d387530f16 0x1df407780190d96)) (q (w 0x5c2d480150e82 0x24b401740198002 0x6c0d780248037 0x18cc34486590002) (w 0x247200dc92d0c52 0x199c00d8029045e 0x44c000863b1062 0x1443a98789051e)))) (q (q (q (w 0x3400a81a50032 0x1ac365401b800e 0x1d4c31d87950036 0x640288015034a) (w 0x1b2200ac001001a 0x66002805f10e6 0x3c410c808514a1 0x18ec03580010d82)) (q (w 0x400180190f2a 0x4542e64019802a 0x554171808f03fe 0x43aa80bd0a7e) (w 0x2d6c05e401b800e 0x4f402a86af0316 0x74266801b0b4e 0x3400380010bbe))) (q (q (w 0x1a8c09e87388037 0x1a4060858f0036 0x3fc0818b4700ce 0x177c00e8003021a) (w 0x240068001000a 0x1400b8019016e 0x5c2d5800d002a 0x642004c00d036a)) (q (w 0x407087410016 0x3240d2400b801a 0x560068001000e 0x400a828f019d) (w 0x17a005c0090016 0x40048245123e 0x5c22f80ce802f 0x5e00580010012))))))) (q (q (q (q (w 0x40028003008d 0x140678000800b 0x5c14780090016 0x392002c00d036a) (w 0x1e42005c00d000e 0x5e00680150a12 0x1c00a85090f11 0x6e05880008033)) (q (w 0x24da00ecb190001 0x14cc56685810c0e 0x31c2d3878a8047 0x400b80150036) (w 0x6e41c8000802f 0x4c0428a470045 0x3bc00d85330022 0x5c02680258002))) (q (q (w 0x13c00a80090032 0x16ac36a4017802a 0x25200cc00d00b2 0x3400a80170a12) (w 0x5540608184802b 0x23145a082bd0216 0x39c09e86ab048e 0x240dc878702ea)) (q (w 0x7c0e0800b099a 0x540da80050342 0x704008800d0002 0x2c0c8801f0a66) (w 0x6d400280090342 0x2e0068001002a 0x7c0ba813d0041 0x1400487550f32)))) (q (q (q (w 0x40058015036a 0x1b0a00bc00d000e 0x7403440218006 0x14010801f0d82) (w 0x340058015036a 0x9439c401d8002 0x2400a84cd000a 0x7e00e80170016)) (q (w 0x5426680250e95 0x2400b800b003a 0x943514021801a 0x5d409e80e90036) (w 0x7400f8021099a 0x2400a81b5002e 0x70c005c00d0016 0x3400a84cd0372))) (q (q (w 0x3040308ae6802f 0x20e44188023018a 0x440748013144e 0x1b0c000c0010a66) (w 0x133400487550006 0x5c00281b5002a 0x1aba001c00d000e 0x1e6400780e90036)) (q (w 0x400680070086 0x5c00180090032 0x5400581b5099a 0x1a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h16 h28 h33 h36 h42 h44 h52 h53 h60 h62 h64 h76 h100 h123 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u58 := (R u62 (R u60 (R u57 Z2947 57) 60) 62)
  have u59 := (R u123 Z2999 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742109 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),(R u101 Z1995 101),Z3351⟩,⟨Z284,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2333,Z3810⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1558,(R Z2590 u113 113),Z4008⟩,⟨Z934,(R u100 Z1797 100),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4126⟩⟩,⟨⟨(R u1 Z37 1),(R u21 Z1144 21),(R u100 Z2043 100),Z3496⟩,⟨(R (R Z378 u16 16) u136 136),(R u123 Z1386 123),Z2383,Z3901⟩,⟨Z708,Z1584,(R u100 Z2683 100),Z4033⟩,⟨Z971,(R u100 Z1866 100),(R u57 Z2927 57),Z4155⟩⟩,⟨⟨(R u1 Z90 1),Z1198,Z2161,Z3559⟩,⟨(R u12 Z460 12),(R u85 Z1481 85),Z2409,Z3945⟩,⟨(R (R Z825 u76 76) u79 79),Z1643,(R Z2776 u53 53),Z4056⟩,⟨Z1029,(R u101 Z1901 101),(R u62 Z3168 62),Z1029⟩⟩,⟨⟨(R u12 Z149 12),Z1224,(R u100 Z2251 100),Z3649⟩,⟨(R u12 Z515 12),(R u62 Z1519 62),Z2484,Z3986⟩,⟨Z904,(R (R (R Z1734 u33 33) u36 36) u42 42),(R Z2832 u53 53),Z4084⟩,⟨(R u85 Z1064 85),(R u101 Z1941 101),Z3299,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1108 85),(R u101 Z2000 101),Z3376⟩,⟨(R Z296 u69 69),(R (R Z1337 u89 89) u122 122),(R u62 Z2345 62),Z3820⟩,⟨(R u15 Z622 15),Z1562,Z2607,Z4016⟩,⟨Z944,(R u100 Z1801 100),Z2903,Z4133⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1171 85),(R u100 Z2049 100),Z3517⟩,⟨Z404,Z1422,Z2388,(R Z3907 u42 42)⟩,⟨(R u15 Z740 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u100 Z2692 100),(R Z4039 u42 42)⟩,⟨Z988,(R u100 Z1870 100),(R u123 (R u121 Z3037 121) 123),Z988⟩⟩,⟨⟨(R u1 Z102 1),Z1202,(R (R Z2168 u105 105) u122 122),Z3604⟩,⟨(R u12 Z473 12),(R u62 Z1504 62),Z2416,Z3951⟩,⟨(R u21 (R u1 Z847 1) 21),Z1649,(R Z2803 u126 126),Z4061⟩,⟨Z1039,(R u37 Z1907 37),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),Z1039⟩⟩,⟨⟨(R Z164 u36 36),(R u57 Z1239 57),(R u37 Z2278 37),Z3665⟩,⟨(R u15 (R u12 Z519 12) 15),Z1529,(R u57 Z2490 57),Z3992⟩,⟨Z921,(R u100 Z1751 100),Z2840,Z4094⟩,⟨(R u85 Z1069 85),(R u37 Z1960 37),(R (R Z3312 u124 124) u126 126),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1112 85),Z2020,Z3412⟩,⟨(R Z323 u5 5),Z1352,Z2359,Z3825⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1569 15),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4021⟩,⟨Z956,(R u100 Z1851 100),Z2908,Z4140⟩⟩,⟨⟨(R u65 Z64 65),Z1188,(R u100 Z2055 100),Z3524⟩,⟨(R u1 Z411 1),(R (R Z1444 u76 76) u124 124),(R u15 Z2392 15),Z3911⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2753,Z4043⟩,⟨Z995,(R u101 Z1889 101),(R u123 (R u121 Z3041 121) 123),Z995⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2188,Z3632⟩,⟨Z495,Z1511,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3956⟩,⟨Z883,Z1655,Z2812,Z4069⟩,⟨(R u21 Z1045 21),(R u37 Z1913 37),Z3227,(R u21 Z1045 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u57 Z1251 57),(R u37 Z2291 37),Z3690⟩,⟨Z528,Z1540,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3998⟩,⟨Z925,Z1758,Z2858,(R Z4115 u42 42)⟩,⟨(R u21 Z1077 21),(R u37 Z1970 37),Z3319,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1132 21),Z2031,Z3488⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2370,Z3896⟩,⟨(R (R Z693 u16 16) u142 142),(R u15 Z1573 15),Z2674,Z4026⟩,⟨Z967,(R u100 Z1861 100),(R u57 Z2923 57),Z4147⟩⟩,⟨⟨(R u65 Z70 65),Z1193,(R u57 Z2076 57),Z3547⟩,⟨(R u65 Z437 65),(R u21 Z1455 21),Z2399,Z3941⟩,⟨Z818,Z1638,(R u62 Z2767 62),Z4050⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u57 Z3117 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3641⟩,⟨Z505,(R u62 Z1515 62),Z2465,Z3982⟩,⟨Z898,(R u101 (R u65 Z1692 65) 101),Z2823,Z4074⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u101 Z1936 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨Z262,Z1305,(R u101 Z2317 101),Z3703⟩,⟨(R (R Z560 u76 76) u79 79),Z1553,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4002⟩,⟨Z930,Z1785,Z2875,(R Z4120 u42 42)⟩,⟨(R u21 Z1081 21),(R Z1983 u167 167),Z3324,(R u21 Z1081 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1105 85),(R u101 Z1996 101),Z3353⟩,⟨Z287,Z1328,(R u62 Z2339 62),Z3816⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1559 15),(R (R Z2591 u113 113) u122 122),Z4009⟩,⟨Z936,(R u100 Z1798 100),Z2886,Z4128⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1156 85),Z2045,Z3500⟩,⟨Z400,(R u123 Z1387 123),Z2385,Z3902⟩,⟨Z718,Z1586,(R u100 Z2685 100),Z4034⟩,⟨Z972,(R u100 Z1867 100),(R u57 Z2928 57),Z4161⟩⟩,⟨⟨(R u1 Z91 1),Z1199,(R (R Z2164 u105 105) u122 122),Z3560⟩,⟨(R u12 Z462 12),Z1500,Z2411,Z3946⟩,⟨Z830,Z1644,Z2791,Z4057⟩,⟨Z1036,(R u101 (R Z1904 u69 69) 101),(R u62 Z3178 62),Z1036⟩⟩,⟨⟨(R u12 Z152 12),Z1225,(R u100 Z2254 100),Z3651⟩,⟨(R u12 Z516 12),(R u62 Z1520 62),Z2485,Z3987⟩,⟨Z906,(R (R (R Z1736 u33 33) u36 36) u42 42),Z2837,Z4086⟩,⟨(R u85 Z1065 85),Z1957,Z3300,(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1109 85),Z2009,Z3382⟩,⟨(R Z298 u69 69),(R (R Z1338 u89 89) u122 122),(R u62 Z2349 62),Z3821⟩,⟨(R Z643 u5 5),(R u15 Z1563 15),Z2610,Z4017⟩,⟨Z945,Z1809,Z2904,Z4134⟩⟩,⟨⟨(R u1 Z44 1),Z1180,Z2051,Z3519⟩,⟨Z405,Z1425,(R u15 Z2389 15),Z3908⟩,⟨(R u15 Z743 15),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2695 u124 124),Z4040⟩,⟨Z989,(R u37 Z1875 37),(R u123 (R u121 Z3038 121) 123),Z989⟩⟩,⟨⟨(R u1 Z103 1),Z1204,(R Z2169 u122 122),Z3609⟩,⟨(R Z484 u42 42),Z1506,(R Z2434 u79 79),Z3952⟩,⟨(R u21 (R u1 Z849 1) 21),Z1650,(R Z2804 u126 126),Z4064⟩,⟨Z1040,(R u37 Z1908 37),(R (R u62 (R Z3183 u58 58) 62) u190 190),Z1040⟩⟩,⟨⟨(R u100 Z174 100),(R u57 Z1242 57),(R u37 Z2281 37),Z3666⟩,⟨(R u12 Z520 12),Z1532,Z2541,(R Z3995 u42 42)⟩,⟨Z922,(R u100 Z1752 100),Z2841,Z4096⟩,⟨(R u85 Z1073 85),(R u37 Z1961 37),(R (R Z3313 u124 124) u126 126),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1129,Z2025,Z3415⟩,⟨Z336,Z1353,Z2362,Z3854⟩,⟨Z671,(R u15 Z1570 15),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4023 u42 42)⟩,⟨Z957,(R u100 Z1854 100),Z2909,Z4141⟩⟩,⟨⟨(R u65 Z67 65),Z1189,(R u100 Z2056 100),Z3525⟩,⟨(R u1 Z414 1),(R (R Z1445 u76 76) u124 124),Z2394,Z3913⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1634,(R u62 Z2764 62),Z4045⟩,⟨Z1001,(R u101 Z1890 101),(R u62 (R u57 Z3106 57) 62),Z1001⟩⟩,⟨⟨(R u65 Z118 65),Z1215,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3633⟩,⟨Z502,Z1512,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3957⟩,⟨Z894,Z1656,Z2813,Z4070⟩,⟨(R u21 Z1046 21),(R Z1931 u166 166),Z3231,(R u21 Z1046 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u57 Z1254 57),(R Z2299 u173 173),Z3691⟩,⟨(R u15 Z531 15),Z1543,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3999⟩,⟨Z926,Z1763,Z2859,(R Z4116 u42 42)⟩,⟨(R u21 Z1078 21),(R u37 Z1971 37),Z3321,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1133 21),(R Z2033 u36 36),Z3489⟩,⟨Z353,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2373,Z3898⟩,⟨(R (R Z695 u16 16) u142 142),Z1575,(R u100 Z2676 100),Z4027⟩,⟨Z968,(R u100 Z1862 100),(R u57 Z2924 57),Z4149⟩⟩,⟨⟨(R u65 Z71 65),Z1194,(R u57 Z2080 57),Z3548⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u15 Z2400 15),Z3942⟩,⟨Z819,Z1640,(R u62 Z2768 62),Z4052⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u57 Z3118 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z130 65),Z1221,(R u123 Z2215 123),Z3642⟩,⟨(R Z506 u76 76),(R u62 Z1516 62),Z2476,Z3983⟩,⟨Z899,(R u101 (R u65 Z1698 65) 101),Z2824,Z4075⟩,⟨(R u85 Z1060 85),(R u101 Z1937 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1060 85)⟩⟩,⟨⟨Z265,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3742⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),Z1554,Z2586,Z4003⟩,⟨Z931,(R (R Z1787 u33 33) u36 36),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4123 u42 42)⟩,⟨(R u21 Z1083 21),(R u101 Z1986 101),Z3325,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1106 85),(R u101 Z1998 101),Z3357⟩,⟨Z288,(R Z1335 u89 89),(R u62 Z2343 62),Z3817⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1560,(R (R Z2592 u113 113) u122 122),Z4010⟩,⟨Z941,(R u100 Z1799 100),Z2890,Z4129⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1166 85),Z2046,Z3501⟩,⟨Z401,(R Z1388 u89 89),(R u15 Z2386 15),Z3903⟩,⟨Z719,Z1588,Z2686,Z4035⟩,⟨Z979,(R u100 Z1868 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4164⟩⟩,⟨⟨(R u1 Z92 1),Z1200,(R (R Z2166 u105 105) u122 122),Z3598⟩,⟨(R u12 Z470 12),Z1501,Z2413,Z3948⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,Z2792,Z4058⟩,⟨Z1037,Z1905,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1037⟩⟩,⟨⟨(R u12 Z155 12),Z1226,(R u100 Z2260 100),Z3661⟩,⟨(R u15 (R u12 Z517 12) 15),Z1521,Z2486,Z3988⟩,⟨Z908,(R u100 Z1749 100),Z2838,Z4088⟩,⟨(R u85 Z1066 85),Z1958,Z3310,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1110 85),Z2011,Z3385⟩,⟨Z300,(R (R Z1339 u89 89) u122 122),(R Z2351 u42 42),Z3823⟩,⟨(R (R Z665 u69 69) u79 79),(R u15 Z1565 15),Z2613,Z4018⟩,⟨Z946,Z1817,Z2906,Z4136⟩⟩,⟨⟨(R u1 Z45 1),Z1182,Z2052,Z3521⟩,⟨Z406,Z1431,Z2390,Z3909⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R (R (R Z1630 u16 16) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4041⟩,⟨Z990,(R u37 Z1879 37),(R u123 (R u121 Z3039 121) 123),Z990⟩⟩,⟨⟨(R u1 Z104 1),Z1205,Z2170,Z3610⟩,⟨Z491,(R u62 Z1507 62),Z2435,Z3953⟩,⟨(R u85 (R u65 Z862 65) 85),Z1653,Z2806,Z4066⟩,⟨Z1041,(R u37 Z1910 37),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),Z1041⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1245 57),(R u37 Z2284 37),Z3668⟩,⟨(R u12 Z521 12),Z1537,Z2548,(R Z3996 u42 42)⟩,⟨Z923,(R u100 Z1753 100),Z2842,Z4102⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1962 37),Z3317,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1130 21),Z2026,Z3417⟩,⟨Z345,Z1358,Z2366,Z3866⟩,⟨Z689,Z1571,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4024⟩,⟨Z959,(R u100 Z1857 100),Z2910,Z4143⟩⟩,⟨⟨(R u65 Z68 65),Z1191,Z2057,Z3545⟩,⟨(R u1 Z415 1),(R u21 Z1449 21),(R u15 Z2395 15),Z3914⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1635,Z2765,Z4046⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u62 (R u57 Z3111 57) 62),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z125 65),Z1216,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3635⟩,⟨Z503,(R u62 Z1513 62),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3960⟩,⟨Z896,Z1657,Z2814,Z4071⟩,⟨(R u21 Z1049 21),(R u101 Z1933 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1049 21)⟩⟩,⟨⟨(R Z188 u76 76),Z1256,(R u101 Z2304 101),Z3694⟩,⟨Z532,(R Z1550 u126 126),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4000⟩,⟨Z927,Z1765,Z2863,(R Z4117 u42 42)⟩,⟨(R u21 Z1079 21),(R u37 Z1972 37),Z3322,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1140 21),(R Z2034 u36 36),Z3491⟩,⟨Z360,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2379 u126 126),Z3899⟩,⟨Z698,Z1580,(R u100 Z2679 100),Z4029⟩,⟨Z969,(R u100 Z1864 100),(R u57 Z2925 57),Z4150⟩⟩,⟨⟨Z87,Z1195,(R (R Z2086 u33 33) u42 42),Z3550⟩,⟨(R (R Z455 u89 89) u105 105),(R u21 Z1458 21),(R u15 Z2401 15),Z3943⟩,⟨Z823,Z1641,(R u62 Z2770 62),(R Z4054 u42 42)⟩,⟨Z1027,(R u101 Z1896 101),(R u62 Z3166 62),Z1027⟩⟩,⟨⟨Z141,Z1222,(R Z2218 u105 105),Z3644⟩,⟨Z512,Z1517,Z2482,Z3984⟩,⟨Z901,Z1712,(R Z2829 u53 53),Z4078⟩,⟨(R u85 Z1061 85),(R u101 Z1938 101),(R Z3261 u125 125),(R u85 Z1061 85)⟩⟩,⟨⟨(R Z270 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3746⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u15 Z1556 15),(R (R Z2588 u113 113) u122 122),Z4004⟩,⟨Z932,(R (R Z1788 u33 33) u36 36),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4124⟩,⟨(R u21 Z1085 21),(R u101 Z1987 101),Z3327,(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1107 85),(R u101 Z1999 101),Z3373⟩,⟨Z291,(R (R Z1336 u89 89) u122 122),Z2344,Z3818⟩,⟨(R u15 Z621 15),(R u15 Z1561 15),Z2594,Z4015⟩,⟨Z943,(R u100 Z1800 100),Z2901,Z4132⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1168 85),(R u100 Z2048 100),Z3505⟩,⟨Z402,Z1421,Z2387,Z3905⟩,⟨Z723,Z1606,(R u100 Z2689 100),Z4037⟩,⟨Z985,(R u100 Z1869 100),(R u123 (R u121 Z3036 121) 123),Z985⟩⟩,⟨⟨(R u1 Z99 1),Z1201,(R (R Z2167 u105 105) u122 122),Z3599⟩,⟨(R u12 Z471 12),Z1503,Z2414,(R Z3950 u42 42)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1647,Z2795,Z4060⟩,⟨Z1038,(R u37 Z1906 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1038⟩⟩,⟨⟨(R u12 Z158 12),Z1228,Z2276,Z3663⟩,⟨(R u15 (R u12 Z518 12) 15),Z1527,Z2487,Z3990⟩,⟨Z920,(R u100 Z1750 100),Z2839,Z4090⟩,⟨(R u85 Z1068 85),(R u37 Z1959 37),(R (R Z3311 u124 124) u126 126),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1111 85),Z2019,Z3386⟩,⟨(R u15 Z309 15),Z1341,Z2356,Z3824⟩,⟨(R (R Z668 u69 69) u79 79),Z1566,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4019⟩,⟨Z954,(R u100 Z1850 100),Z2907,Z4137⟩⟩,⟨⟨(R u65 Z63 65),Z1187,(R u100 Z2054 100),Z3522⟩,⟨(R u1 Z408 1),(R (R Z1443 u76 76) u124 124),(R u15 Z2391 15),Z3910⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4042⟩,⟨Z992,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u123 (R u121 Z3040 121) 123),Z992⟩⟩,⟨⟨(R u65 Z116 65),Z1206,Z2181,Z3613⟩,⟨Z492,(R u62 Z1510 62),Z2437,Z3954⟩,⟨(R u85 (R u65 Z868 65) 85),Z1654,Z2811,(R Z4068 u42 42)⟩,⟨(R u21 Z1044 21),(R u37 Z1911 37),Z3211,(R u21 Z1044 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1248 57),(R u37 Z2290 37),Z3670⟩,⟨(R u12 Z522 12),Z1538,Z2560,Z3997⟩,⟨Z924,(R u100 Z1754 100),Z2852,(R Z4114 u42 42)⟩,⟨Z1076,(R u37 Z1969 37),Z3318,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1131 21),Z2027,Z3446⟩,⟨(R (R Z347 u69 69) u79 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2368,Z3868⟩,⟨Z690,(R u15 Z1572 15),(R Z2643 u113 113),Z4025⟩,⟨Z962,(R u100 Z1859 100),Z2911,Z4144⟩⟩,⟨⟨(R u65 Z69 65),Z1192,Z2061,Z3546⟩,⟨(R u65 Z434 65),(R u21 Z1452 21),(R u15 Z2398 15),Z3917⟩,⟨Z817,Z1637,Z2766,Z4049⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R u62 (R u57 Z3112 57) 62),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),Z1217,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3639⟩,⟨Z504,Z1514,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3981⟩,⟨Z897,Z1658,Z2815,Z4072⟩,⟨(R u21 Z1050 21),(R u101 Z1934 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1050 21)⟩⟩,⟨⟨Z247,Z1288,(R u101 Z2311 101),Z3696⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1551 u126 126),(R (R Z2566 u58 58) u178 178),Z4001⟩,⟨Z929,Z1782,Z2869,(R Z4119 u42 42)⟩,⟨(R u21 Z1080 21),(R u37 Z1974 37),Z3323,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),(R u100 Z2042 100),Z3495⟩,⟨(R (R Z375 u16 16) u136 136),Z1384,Z2382,Z3900⟩,⟨Z700,Z1583,Z2680,Z4030⟩,⟨Z970,(R u100 Z1865 100),(R u57 Z2926 57),Z4153⟩⟩,⟨⟨Z88,Z1197,Z2156,Z3557⟩,⟨Z459,(R u21 Z1462 21),(R u15 Z2402 15),Z3944⟩,⟨(R (R Z824 u76 76) u79 79),Z1642,(R u62 Z2771 62),Z4055⟩,⟨Z1028,(R u101 Z1898 101),(R u62 Z3167 62),Z1028⟩⟩,⟨⟨(R u12 Z146 12),Z1223,Z2250,Z3645⟩,⟨(R u15 (R u12 Z513 12) 15),(R u62 Z1518 62),Z2483,Z3985⟩,⟨Z903,Z1731,(R Z2830 u53 53),(R Z4082 u42 42)⟩,⟨(R u85 Z1062 85),(R u101 Z1939 101),Z3298,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u62 Z2332 62),Z3756⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1557,(R (R Z2589 u113 113) u122 122),Z4006⟩,⟨Z933,(R u100 Z1796 100),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4125⟩,⟨(R Z1102 u150 150),(R u101 Z1988 101),Z3328,(R Z1102 u150 150)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
