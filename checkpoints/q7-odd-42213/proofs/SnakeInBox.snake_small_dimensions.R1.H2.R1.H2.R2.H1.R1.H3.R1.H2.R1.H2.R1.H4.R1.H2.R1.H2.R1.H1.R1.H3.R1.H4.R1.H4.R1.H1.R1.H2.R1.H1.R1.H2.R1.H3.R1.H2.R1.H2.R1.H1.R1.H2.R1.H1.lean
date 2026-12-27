import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2518309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087703092) (lf 57349) (lf 57349)) (lf 1433647) (lf 14966972615) (lf 131407344681134)) (node (node (lf 1187857) (lf 138552827412566) (lf 1187857) (lf 1187857)) (lf 1098977826827436180) (lf 51682885648406) (lf 8255135803)) (node (lf 10067542152) (lf 17248542909) (lf 6376087639) (lf 3309861)) (node (lf 88859811120685952352403462) (lf 40136939708425) (lf 9076843046387410583718) (lf 3187075))) (node (node (node (lf 4630683653) (lf 123157516910646) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 101553310987325458780586000) (lf 1007667)) (node (node (lf 1543675923) (lf 15436071014) (lf 1543675923) (lf 1543675923)) (lf 1107986125593821334) (lf 8255135771) (lf 141304224768221)) (node (lf 2214780943) (lf 1728707) (lf 53332622934048) (lf 3309875)) (node (lf 468396903785332744) (lf 647245) (lf 7047258153) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 15302418532) (lf 11208351879) (lf 11208351879)) (lf 11879686289) (lf 102157552558725185994768402) (lf 2056371)) (node (lf 46732801122309) (lf 1548349) (lf 68725718556749) (lf 69827176546398)) (node (lf 1351843) (lf 125908377247941) (lf 59930162520101) (lf 3293511)) (node (lf 368675) (lf 1679437) (lf 876643) (lf 14362001443))) (node (node (node (lf 11342585993) (lf 15772221512) (lf 11342585993) (lf 11342585993)) (lf 12550824083) (lf 121510330785941) (lf 16980549861)) (node (lf 3691175943) (lf 139100905971885) (lf 139103053717709) (lf 3326217)) (node (lf 125906229469349) (lf 118211393167559) (lf 9003074083391570215076) (lf 3162467)) (node (lf 1417261) (lf 14832738445) (lf 139104127590605) (lf 98967321215016)))) (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (lf 7449485359) (lf 8781650092566125265038) (lf 7315529777)) (node (node (lf 26940249612297) (lf 15033262176) (lf 26940249612297) (lf 26940249612297)) (lf 34638307680279) (lf 999917328870719638) (lf 2072701)) (node (lf 12550627475) (lf 140750240579760) (lf 8523604055) (lf 3227943)) (node (lf 127004935774343) (lf 468414498119122952) (lf 7047274597) (lf 3342715))) (node (node (node (lf 1543577607) (lf 15772074038) (lf 1543577607) (lf 1543577607)) (lf 26941189333009) (lf 123709085556937) (lf 549502932790951986)) (node (node (lf 3422740499) (lf 1925246) (lf 3422740499) (lf 3422740499)) (lf 4094124083) (lf 16846135515) (lf 139104664395965)) (node (lf 6375858203) (lf 55530505183301) (lf 1153045214564942032) (lf 3244349)) (node (lf 97318121824393) (lf 876635) (lf 7047028777) (lf 12080021539))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 14698602707) (lf 9224480056518695862450)) (node (lf 12147925139) (lf 1423205656064114732) (lf 123709890978005) (lf 17249050849)) (node (lf 1351717) (lf 1630279) (lf 4280131071041755430948) (lf 3244363)) (node (lf 876603) (lf 6241755205) (lf 1925347) (lf 15301640227))) (node (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 29140480991253) (lf 1098999269653364932) (lf 16443547829)) (node (lf 12282159251) (lf 4228341815) (lf 9298167940976811344076) (lf 3178773)) (node (lf 1026919682631049378) (lf 118210990497927) (lf 61029808365607) (lf 3342691)) (node (lf 4094009381) (lf 6376005711) (lf 1135037413930401964) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 15772057652) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 6510223439) (lf 60480119504944)) (node (node (lf 2951695242168969052172) (lf 126459138850916) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 34088551858198) (lf 9076798001593970114710) (lf 68727329366077)) (node (lf 12684796045) (lf 17181409456) (lf 123160269373646) (lf 3195179)) (node (lf 6715398561535624495238) (lf 128107132035271) (lf 7047274569) (lf 100065222246416))) (node (node (node (lf 2617434119) (lf 13423370312) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 1008921229322191048) (lf 2007251)) (node (lf 12013707411) (lf 4228341787) (lf 9224371956933029675162) (lf 9445872513900345000124)) (node (lf 423372451980951566) (lf 55531042086981) (lf 140752589668560) (lf 3350935)) (node (lf 128104984289445) (lf 1794253) (lf 128108608430249) (lf 548899))) (node (node (node (lf 40134925950981) (lf 1032259) (lf 40134925950981) (lf 40134925950981)) (lf 3691405331) (lf 51132995625029) (lf 958549)) (node (lf 1482901) (lf 139100906021045) (lf 14832853205) (lf 3195139)) (node (lf 55528894308389) (lf 56630687899719) (lf 130307766132933) (lf 3178833)) (node (lf 1532077) (lf 6241755149) (lf 7315693645) (lf 876579))) (node (node (node (lf 112711552868493) (lf 15772319828) (lf 112711552868493) (lf 112711552868493)) (lf 522450545680990228) (lf 9003002017000365523092) (lf 16577781943)) (node (lf 14429905047) (lf 69823216672815) (lf 6510338139) (lf 3244315)) (node (lf 56628003282983) (lf 127007486173319) (lf 495453140528414758) (lf 3342701)) (node (lf 11879686309) (lf 5302181903) (lf 7449927727) (lf 125355600674856)))) (node (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 12819243183) (lf 6510223433) (lf 958547)) (node (node (lf 936845489248256140) (lf 15301853284) (lf 936845489248256140) (lf 936845489248256140)) (lf 105015642742935) (lf 8255152219) (lf 563017031415988284)) (node (lf 120958896734348) (lf 680003) (lf 53332690051105) (lf 3326251)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 860261) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 14362894422) (lf 10134560903) (lf 10134560903)) (lf 11879702697) (lf 6107603027) (lf 2023635)) (node (lf 14161207443) (lf 12819341499) (lf 68725718605909) (lf 69827243663455)) (node (lf 303139) (lf 97926681115943859833552900) (lf 106993846205060452603936802) (lf 3293509)) (node (lf 1044928033423917192) (lf 1925327) (lf 128108407095464) (lf 13422362659))) (node (node (node (lf 92918464454791) (lf 123158724870216) (lf 92918464454791) (lf 92918464454791)) (lf 12550840499) (lf 522468140014780484) (lf 8389566517)) (node (lf 1237015) (lf 1548461) (lf 15101305045) (lf 3293443)) (node (lf 88255274378863047984037892) (lf 56630687883271) (lf 9003074085041039229124) (lf 3178845)) (node (lf 1925295) (lf 14832738501) (lf 7315497005) (lf 16912449571))) (node (node (node (lf 9961593105863934074886) (lf 125358687682646) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103915996881045) (lf 52232641470487) (lf 8389615707)) (node (lf 10134659209) (lf 12819325111) (lf 69825498701903) (lf 3178789)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 128108608413863) (lf 3309935)) (node (lf 15906218149) (lf 14027448519) (lf 69826438291503) (lf 138549740404776))))) (node (node (node (node (node (lf 155653) (lf 109963242962996) (lf 155653) (lf 155653)) (lf 3288719399) (lf 16040714439) (lf 7449976913)) (node (node (lf 26939175854089) (lf 14362329174) (lf 26939175854089) (lf 26939175854089)) (lf 9002857884217955877012) (lf 47834259308566) (lf 114248139091603012690067514)) (node (lf 1228936) (lf 17248542897) (lf 8523604059) (lf 3326245)) (node (lf 127005338443943) (lf 44535120453641) (lf 9076870068535266164902) (lf 3219847))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 123709085573321) (lf 811091)) (node (node (lf 1812111379) (lf 16912449643) (lf 1812111379) (lf 1812111379)) (lf 1107989974220062870) (lf 4501428942933745877018) (lf 141304224768189)) (node (lf 4228128791) (lf 1859779) (lf 53332622835744) (lf 3326259)) (node (lf 468400752277372936) (lf 745549) (lf 57731139051561) (lf 9664708624))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 11879653521) (lf 14430150867) (lf 1859795)) (node (lf 1243022085866012676) (lf 68723570860085) (lf 12839366271999406669900) (lf 69827176546366)) (node (lf 1368227) (lf 954875284611965122) (lf 55531981545509) (lf 3342663)) (node (lf 483373) (lf 5436448837) (lf 1007723) (lf 14362632278))) (node (node (node (lf 13490069641) (lf 138551887888456) (lf 13490069641) (lf 13490069641)) (lf 1482805) (lf 134705007206597) (lf 16980549845)) (node (lf 5838659591) (lf 16980091061) (lf 14832804045) (lf 3244301)) (node (lf 125906229502117) (lf 127007486189767) (lf 9003074085041038983332) (lf 3195235)) (node (lf 3288703013) (lf 15906480269) (lf 139104127590573) (lf 100066832859176)))) (node (node (node (node (lf 9518817198302440767492) (lf 125356405981236) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4228243495) (lf 1712209) (lf 60480388137040)) (node (node (lf 44532435656713) (lf 15772418144) (lf 44532435656713) (lf 44532435656713)) (lf 30239992635415) (lf 1108007568553951382) (lf 68727732019293)) (node (lf 14698111123) (lf 17181425852) (lf 8523604047) (lf 3309863)) (node (lf 127005875364007) (lf 468418346611163144) (lf 7047274597) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (lf 3288719401) (lf 114912724066449) (lf 2023669)) (node (node (lf 3025491222364862709779) (lf 16912466044) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094124059) (lf 14967070931) (lf 139104127525053)) (node (lf 6375858199) (lf 55531042054213) (lf 123709958095056) (lf 3277117)) (node (lf 128104984289447) (lf 12175328519692063703106) (lf 7047028777) (lf 12080930868))) (node (node (node (lf 40133315338247) (lf 1925315) (lf 40133315338247) (lf 40133315338247)) (lf 3959857203) (lf 14430134419) (lf 2007157)) (node (lf 14295408787) (lf 12685107381) (lf 139103322218715) (lf 17249042656)) (node (lf 29140078370853) (lf 47834058006599) (lf 4280113054993776934948) (lf 3260747)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 2056427) (lf 15302156388))) (node (node (node (lf 1207006484530044932) (lf 125358553464916) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 33538661720085) (lf 990909030104334484) (lf 16443416757)) (node (lf 14429642899) (lf 69823216705591) (lf 1826911) (lf 3227925)) (node (lf 1368103) (lf 127007083520135) (lf 56631493189671) (lf 3178861)) (node (lf 7315234853) (lf 7449747535) (lf 1957999) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 138550545711156) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 53331750395977) (lf 59380607877168)) (node (node (lf 97316510998665) (lf 15301697636) (lf 97316510998665) (lf 97316510998665)) (lf 30239925518358) (lf 1794139) (lf 68726792364093)) (node (lf 103364428988556) (lf 1597507) (lf 122610177982670) (lf 3244331)) (node (lf 8486285992611741450374) (lf 128106595147913) (lf 7047274537) (lf 13087408144))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 3288702993) (lf 941365585509941392) (lf 2007219)) (node (lf 14161191059) (lf 8254906427) (lf 1810525) (lf 9445872513899808129212)) (node (lf 6509830161) (lf 55531042021381) (lf 140752589652176) (lf 3178821)) (node (lf 128104984289417) (lf 1925325) (lf 128108474212521) (lf 1597475))) (node (node (node (lf 40134926016521) (lf 1597566) (lf 40134926016521) (lf 40134926016521)) (lf 3959840787) (lf 51132995624981) (lf 958517)) (node (lf 1745045) (lf 16980091067) (lf 16980353243) (lf 3227907)) (node (lf 55528088969221) (lf 47833655336967) (lf 130307766132901) (lf 3211601)) (node (lf 1925293) (lf 14027432133) (lf 7315693613) (lf 1925155))) (node (node (node (lf 112161729937549) (lf 138552693194836) (lf 112161729937549) (lf 112161729937549)) (lf 522446697188851732) (lf 1098999269653250196) (lf 16577650871)) (node (lf 118209782145171) (lf 8523341879) (lf 53332690001999) (lf 3326235)) (node (lf 30239321546759) (lf 127008023044231) (lf 468430992672604198) (lf 3211631)) (node (lf 15906250925) (lf 7449862223) (lf 8523735119) (lf 126455112319016)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 53331750363153) (lf 958515)) (node (node (lf 936845489248256136) (lf 15435915366) (lf 936845489248256136) (lf 936845489248256136)) (lf 855784546461073558) (lf 6241869851) (lf 563017030879117372)) (node (lf 2214813719) (lf 811075) (lf 53332689952801) (lf 3178801)) (node (lf 26940786663433) (lf 1044945627757707400) (lf 7047258185) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 5704933395) (lf 2023603)) (node (lf 7748434236364146507923) (lf 16845873339) (lf 53332555767885) (lf 69827243663423)) (node (lf 319523) (lf 117111747322053) (lf 15504023779) (lf 3342661)) (node (lf 1044931881915957384) (lf 1794243) (lf 1925227) (lf 13423108168))) (node (node (node (lf 11342520455) (lf 125357748158536) (lf 11342520455) (lf 11342520455)) (lf 12148170899) (lf 522468140014780436) (lf 7852564565)) (node (lf 3691175955) (lf 16980091053) (lf 139103322218701) (lf 3326211)) (node (lf 88255274414894044026257412) (lf 98530627489893313900199942) (lf 9003074085041039229092) (lf 3277149)) (node (lf 1532067) (lf 15906480325) (lf 68726792429645) (lf 16912769148))) (node (node (node (lf 113809185431687) (lf 126458199326806) (lf 113809185431687) (lf 113809185431687)) (lf 846776247694688404) (lf 47834326425623) (lf 8389615675)) (node (lf 10067542152) (lf 12819292335) (lf 6510338127) (lf 3195173)) (node (lf 56628540137479) (lf 8486466157489704943750) (lf 9076870068535266394310) (lf 3342703)) (node (lf 15906349229) (lf 14966989007) (lf 110621361574202983892762670) (lf 11275321384))))) (node (node (node (node (node (lf 286725) (lf 116560312827956) (lf 286725) (lf 286725)) (lf 4228259887) (lf 16040845519) (lf 7449976881)) (node (node (lf 44531361898505) (lf 125359358771296) (lf 44531361898505) (lf 44531361898505)) (lf 1098981675319459988) (lf 51682885550102) (lf 16980599003)) (node (lf 1212552) (lf 17248526513) (lf 69825364418639) (lf 3162407)) (node (lf 100616656707719) (lf 44535120437257) (lf 9076870067985174806694) (lf 3277179))) (node (node (node (lf 2508919334607006007301) (lf 126456051843126) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 16040583343) (lf 114912858284177) (lf 811059)) (node (node (lf 3422724115) (lf 16913358972) (lf 3422724115) (lf 3422724115)) (lf 9076653868811560468630) (lf 14967087323) (lf 141304224653533)) (node (lf 6375612439) (lf 1613893) (lf 53332488618016) (lf 3178813)) (node (lf 468400752277356552) (lf 745551) (lf 860233) (lf 11274616867))) (node (node (node (lf 13355901063) (lf 15436636262) (lf 13355901063) (lf 13355901063)) (lf 797232803100295312) (lf 14698586323) (lf 1859763)) (node (lf 1243039678052057092) (lf 68723570810925) (lf 12839492374438441861196) (lf 69827176415294)) (node (lf 1466531) (lf 1026932878649893058) (lf 59930162274341) (lf 3162443)) (node (lf 483375) (lf 6241787981) (lf 1941739) (lf 15033172003))) (node (node (node (lf 13490266249) (lf 13422805064) (lf 13490266249) (lf 13490266249)) (lf 33538661834789) (lf 121510330671253) (lf 16980549813)) (node (lf 5838921751) (lf 16980091053) (lf 16980353237) (lf 3244303)) (node (lf 810742502202319010) (lf 113812943986823) (lf 1892455) (lf 3228003)) (node (lf 4094042157) (lf 1695823) (lf 130307497500845) (lf 11274838056)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 3154436111) (lf 53331750412361) (lf 60480388137008)) (node (node (lf 44533509529617) (lf 138553498501216) (lf 44533509529617) (lf 44533509529617)) (lf 34638307581975) (lf 1108003719927611542) (lf 68727732019261)) (node (lf 14698373275) (lf 140750240579760) (lf 123710025195735) (lf 3326247)) (node (lf 127005338427527) (lf 468418346611146760) (lf 57731273498665) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 12214845494) (lf 4764803079) (lf 4764803079)) (lf 3288719377) (lf 123709085556881) (lf 2056437)) (node (lf 10134659219) (lf 8254890043) (lf 16846151899) (lf 9445872513900345131228)) (node (lf 279240770828025870) (lf 46734143692805) (lf 140752589668572) (lf 3326269)) (node (lf 128104447402121) (lf 1695949) (lf 128108608659657) (lf 12214255651))) (node (node (node (lf 40134925950983) (lf 16912449603) (lf 40134925950983) (lf 40134925950983)) (lf 3557187603) (lf 14698569875) (lf 1024117)) (node (lf 12147925139) (lf 1548475) (lf 15101305051) (lf 3162371)) (node (lf 55528357437477) (lf 56630151028807) (lf 4280131071041755185188) (lf 3293515)) (node (lf 1433773) (lf 5167947789) (lf 1941613) (lf 15435874339))) (node (node (node (lf 11611021453) (lf 126458065109076) (lf 11611021453) (lf 11611021453)) (lf 270245118056103956) (lf 1098999269653364884) (lf 1135041811574325428)) (node (lf 12282159239) (lf 8523341883) (lf 53332690034775) (lf 3277077)) (node (lf 30239724216359) (lf 127008023109831) (lf 61029808136231) (lf 3195245)) (node (lf 7315365933) (lf 6375989319) (lf 8523735143) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 12080627764) (lf 1597587) (lf 1597587)) (lf 4058562945784431820814) (lf 5436448841) (lf 1007733)) (node (node (lf 114910844559497) (lf 15772450916) (lf 114910844559497) (lf 114910844559497)) (lf 34088551759894) (lf 6376104027) (lf 563017031416119388)) (node (lf 120958896783508) (lf 565315) (lf 1843297) (lf 3260715)) (node (lf 1384489) (lf 1044949476249747652) (lf 7047274569) (lf 109960827043856))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 1728595) (lf 2056439)) (node (lf 10403111059) (lf 8254873627) (lf 53332555817045) (lf 9335178535360133824700)) (node (lf 158336117121040) (lf 97926090784102505085681668) (lf 1859683) (lf 3227973)) (node (lf 792726454291169416) (lf 1695939) (lf 128108541542568) (lf 1335363))) (node (node (node (lf 9740205138888510980100) (lf 116561655005256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 92484965266054652776169490) (lf 46734814781461) (lf 8389566565)) (node (lf 14295670933) (lf 1548469) (lf 123709890928845) (lf 3252619)) (node (lf 55528894341157) (lf 56629748359175) (lf 128108474179749) (lf 3342673)) (node (lf 1433763) (lf 14832771277) (lf 8389501005) (lf 1335403))) (node (node (node (lf 1171471) (lf 14228111444) (lf 1171471) (lf 1171471)) (lf 4279914870218672078868) (lf 1761367) (lf 2056315)) (node (lf 118209782145159) (lf 8523341871) (lf 69825498701911) (lf 3244321)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 495453140528185382) (lf 3244399)) (node (lf 12684992677) (lf 7449731087) (lf 8523735087) (lf 11275165736)))) (node (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 5436416017) (lf 1007715)) (node (node (lf 936845489248239752) (lf 15772467302) (lf 936845489248239752) (lf 936845489248239752)) (lf 1107989974220161190) (lf 6376087635) (lf 4612235521360850026556)) (node (lf 4228128795) (lf 1614019) (lf 53332555735073) (lf 3211569)) (node (lf 26940786647049) (lf 1044949476249747592) (lf 7047258153) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 15033983072) (lf 13355786375) (lf 13355786375)) (lf 11879686313) (lf 6107619411) (lf 2056419)) (node (lf 1220629) (lf 12819325083) (lf 68725987057749) (lf 69827243532351)) (node (lf 417827) (lf 125907840344261) (lf 1876069) (lf 3211591)) (node (lf 1044931881915941000) (lf 1925339) (lf 893035) (lf 14227767331))) (node (node (node (lf 13490004103) (lf 126457259802696) (lf 13490004103) (lf 13490004103)) (lf 12550856883) (lf 522464291522641940) (lf 7852564533)) (node (lf 5838659603) (lf 2072765) (lf 15101305037) (lf 3350935)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 8707908163813707907236) (lf 3342685)) (node (lf 1925307) (lf 13758931085) (lf 68726792429613) (lf 1032227))) (node (node (node (lf 113811198713999) (lf 14362173526) (lf 113811198713999) (lf 113811198713999)) (lf 1098981675319574692) (lf 52232641372183) (lf 8523833435)) (node (lf 10067542152) (lf 105015844192430) (lf 8523620447) (lf 3227941)) (node (lf 88858040197222780681601030) (lf 1646665) (lf 9076870068535266394278) (lf 3252619)) (node (lf 15906218125) (lf 16040730831) (lf 131407143362735) (lf 100067638165556))))) (node (node (node (node (node (lf 155655) (lf 117659824472116) (lf 155655) (lf 155655)) (lf 3288719375) (lf 16040714383) (lf 7449747505)) (node (node (lf 44533509398543) (lf 126458870415456) (lf 44533509398543) (lf 44533509398543)) (lf 1499191) (lf 1108007568553951430) (lf 16980598971)) (node (lf 1270064576834265106) (lf 12752224432) (lf 6376054863) (lf 3211559)) (node (lf 127005875314855) (lf 468418346611163204) (lf 1908841) (lf 3309947))) (node (node (node (lf 1105927) (lf 12214689846) (lf 1105927) (lf 1105927)) (lf 1450033) (lf 123709085573265) (lf 679987)) (node (node (lf 1812127763) (lf 1032299) (lf 1812127763) (lf 1812127763)) (lf 4228358203) (lf 14832853203) (lf 141304224653501)) (node (lf 6375858209) (lf 46734412161093) (lf 141302345474257) (lf 3195197)) (node (lf 97318121824421) (lf 876623) (lf 860201) (lf 11275624488))) (node (node (node (lf 13356032135) (lf 1925187) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 14295916691) (lf 1728691)) (node (lf 1220755) (lf 1423171021246464044) (lf 12839492372788973043788) (lf 69826371108926)) (node (lf 1859747) (lf 1026937276964839618) (lf 4280131071041755430980) (lf 3195211)) (node (lf 483363) (lf 7315529805) (lf 1958123) (lf 15033720928))) (node (node (node (lf 900812294115631238) (lf 117661971955796) (lf 900812294115631238) (lf 900812294115631238)) (lf 33538661834773) (lf 134705007206549) (lf 16443547861)) (node (lf 47832446984199) (lf 1564735) (lf 16980353229) (lf 3326223)) (node (lf 1026915284316102818) (lf 127008023060679) (lf 61029808365639) (lf 3309923)) (node (lf 7315267629) (lf 5436465223) (lf 1067481769849749676) (lf 13087604776)))) (node (node (node (node (lf 1335431) (lf 12080472116) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 5436465225) (lf 495455339618631728)) (node (node (lf 2951695233922430500872) (lf 15033417824) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 34088551858214) (lf 1108007568553853078) (lf 68727731888189)) (node (lf 119859250946194) (lf 17181425840) (lf 123710025162959) (lf 3162411)) (node (lf 127005875298439) (lf 114912455614661) (lf 860263) (lf 98965710602256))) (node (node (node (lf 4764852231) (lf 13422362691) (lf 4764852231) (lf 4764852231)) (lf 26941055115281) (lf 123709085524113) (lf 2007267)) (node (lf 10403094675) (lf 4228341811) (lf 14967070875) (lf 9445872513900345131196)) (node (lf 423372451980984334) (lf 55530236715013) (lf 1153045214564942032) (lf 3244351)) (node (lf 97318121808009) (lf 1679555) (lf 128108608659625) (lf 12215148598))) (node (node (node (lf 40133315338245) (lf 16913031292) (lf 40133315338245) (lf 40133315338245)) (lf 3959873587) (lf 1744981) (lf 958565)) (node (lf 117110136283283) (lf 16980091067) (lf 139103053766869) (lf 3187075)) (node (lf 29139809902597) (lf 43435608825863) (lf 130307497681061) (lf 3342667)) (node (lf 1417379) (lf 7315628109) (lf 8389501029) (lf 15436374118))) (node (node (node (lf 13758505101) (lf 14227955796) (lf 13758505101) (lf 13758505101)) (lf 522450545680990244) (lf 1098995421161226388) (lf 16577781975)) (node (lf 14429642887) (lf 4228309039) (lf 69825498701915) (lf 3293461)) (node (lf 25841275035655) (lf 118211393151111) (lf 495453140528414790) (lf 3309933)) (node (lf 3984766962290204639244) (lf 7449731143) (lf 7449927759) (lf 123156577386536)))) (node (node (node (node (lf 106663500726406) (lf 12214362166) (lf 106663500726406) (lf 106663500726406)) (lf 11879702695) (lf 6510223437) (lf 958563)) (node (node (lf 792713258540826760) (lf 138553766936676) (lf 792713258540826760) (lf 792713258540826760)) (lf 279253416822489110) (lf 6241869907) (lf 563017031416119356)) (node (lf 120958896783500) (lf 581699) (lf 53332690051153) (lf 3309867)) (node (lf 26940786663461) (lf 936859236700815496) (lf 7047274537) (lf 116557896908816))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 11215841098488869093392) (lf 5839167571) (lf 2023651)) (node (lf 12013723795) (lf 4501284810151336230938) (lf 68725987057755) (lf 9445872510601273245884)) (node (lf 1335331) (lf 97926681079912863791333380) (lf 6913040483) (lf 3260741)) (node (lf 1044931881915957412) (lf 1794255) (lf 128108541313192) (lf 1597603))) (node (node (node (lf 9731907719) (lf 117661166649416) (lf 9731907719) (lf 9731907719)) (lf 12282405043) (lf 51132995510293) (lf 8389566549)) (node (lf 14295670933) (lf 16980091061) (lf 139103322218709) (lf 3260675)) (node (lf 55528894275589) (lf 56630687948871) (lf 130307497435301) (lf 3277139)) (node (lf 1532079) (lf 15906513101) (lf 8389500973) (lf 1925283))) (node (node (node (lf 3154255887) (lf 123159664394326) (lf 3154255887) (lf 3154255887)) (lf 522450545680875540) (lf 52232641470535) (lf 8523849851)) (node (lf 963870385950048390) (lf 11732696719070832541742) (lf 6510338135) (lf 3326241)) (node (lf 56627600613383) (lf 8486430125394151096454) (lf 135805324288167) (lf 3285391)) (node (lf 11611185293) (lf 4058707078566841466894) (lf 69826438291535) (lf 15771959336)))) (node (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 11745419407) (lf 6510223377) (lf 1007699)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 1107989974220161174) (lf 8255168603) (lf 563013732344234044)) (node (lf 6375612443) (lf 1630403) (lf 53332622934096) (lf 3277107)) (node (lf 468400752277372964) (lf 1044949476249731208) (lf 7047258185) (lf 15771762704))) (node (node (node (lf 10134610055) (lf 15301640259) (lf 10134610055) (lf 10134610055)) (lf 97318390276241) (lf 5839151123) (lf 2056403)) (node (lf 46732801122323) (lf 16845889723) (lf 68725987057741) (lf 69826438225983)) (node (lf 811043) (lf 125908377215173) (lf 59930162520133) (lf 3227975)) (node (lf 385069) (lf 1053962173398220994) (lf 909419) (lf 14228414548))) (node (node (node (lf 110512261111943) (lf 13422649416) (lf 110512261111943) (lf 110512261111943)) (lf 12282388627) (lf 522468140014665748) (lf 7852433461)) (node (lf 47832446984211) (lf 12685058221) (lf 16980386013) (lf 3178761)) (node (lf 125905692598437) (lf 98531217821735768159698950) (lf 9003056068993060733092) (lf 3318163)) (node (lf 1053944579064430754) (lf 15906611405) (lf 110016824868412175078228012) (lf 1335422))) (node (node (node (lf 113261375774854) (lf 15772336214) (lf 113261375774854) (lf 113261375774854)) (lf 1098981675319574676) (lf 51682885648454) (lf 8523833403)) (node (lf 1228948) (lf 12819341489) (lf 69825364451415) (lf 3260709)) (node (lf 88859811084653856798556166) (lf 44535120453701) (lf 8781695141208057757862) (lf 3162491)) (node (lf 8707709976289488437388) (lf 14027448463) (lf 131407344877774) (lf 12080144436))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11fa341c5c30d05 0x13cc23f48ad86a2 0x18ec15148af86ae 0x18cc142429b8536) (w 0x95c14f427b84f6 0x22c633b86c48547 0x10dc24048b385e6 0x1a5430f8458916b)) (q (w 0x22e630f86c4916f 0x1aca45dc5b10731 0x1212359c6b70c5a 0xb5413f46b789ee) (w 0x15cc3128292917b 0x23061a88484917f 0x158a461c4fd1165 0xa3a2aec55d0c5e))) (q (q (w 0x5640e582f102da 0x1b3c36a86f90e26 0x158e00586cd0da6 0x231631d86450af9) (w 0x1b14463c6210521 0x232e31384809193 0x11ae239863108d5 0x198c356863f08d9)) (q (w 0x2336124829088e7 0x10dc22d48cf81ca 0x234e33b869891a3 0x123a46ac0e50905) (w 0xd84244c4890c72 0x354236448f8a1e 0x23662c7861091af 0x160246dc6230a95)))) (q (q (q (w 0x23761b3866f030e 0x123246fc3670b01 0x19dc36048e186ce 0x2396124827291c7) (w 0x11fc473c61f0d81 0x23ae27a852291d3 0x11a222fc65108bd 0x194422e48ed8676)) (q (w 0x23c633b86c291df 0x122246bc66b11ad 0x162c44248f386d2 0x23de31d827e91eb) (w 0x239247cc23d03bd 0x6c00c88e58ca6 0x844106828e91f7 0x23f619d846a8423))) (q (q (w 0x9b613b861b04d9 0x9de40a80d510e9 0x1d3230dc6750d89 0x72c1d587170ebe) (w 0x240612d827e91ff 0xfd61f883f511d1 0x1ac2474c369002d 0x2416332890385ae)) (q (w 0x1c660e586dd0e31 0xa6a483c44308d9 0x10dc22e4909830a 0x243606380fa9217) (w 0x152a487c25f053d 0x1a1c0ef49118c4a 0x34406988049227 0xe6c1e9839c922b))))) (q (q (q (q (w 0x24660f881de922f 0x23a248dc2e304fd 0x191c24648e9863e 0x247e29b854a923b) (w 0x24860a081430371 0x242a491c5cd0d65 0x1434479490b8ca2 0x249633e86c491e7)) (q (w 0x249e31c86470541 0x72a494c62708b9 0x17b436347178e2e 0x16c40c481ba9257) (w 0x113408584b0925b 0x24be2f6856e889b 0x5740de49318a6e 0x22e42404933847a))) (q (q (w 0x24de0688104926b 0x5143d786730541 0x199448d49398286 0x3a400b491b84ae) (w 0x24ee429882d01da 0x23f249ec2dd0621 0x18c07e493f89c6 0x250e02481049283)) (q (w 0x157a350c6a10c91 0xc941c34945867e 0x25263be86d2928f 0x17a24a5c00b0e26) (w 0x25362ac855f03f2 0xb4616882e103bd 0xeac00589490e91 0x253e124826e9293)))) (q (q (q (w 0x15224a8c77d0e91 0x13d423f49538c3a 0x255e2f0855892ab 0x19224acc5e10ab5) (w 0x9fa4adc2610d0e 0x924147495d8582 0xb4c17281de92bf 0xb9627e852285a7)) (q (w 0x151a36dc6dd0db5 0x258622c86dd8c46 0x186a066c0cd1201 0x5440cf461b85ce) (w 0x77a4b1c59d1203 0x19dc34a496584ba 0x25a6342864892cf 0x25ae0a885a30a95))) (q (q (w 0x148a4b6c5cf1045 0xcac22c496f883e 0x1b54369800a92e3 0x87410b83088da7) (w 0x9cc313845a8dab 0x25d62e7885a92e7 0x25de401832b1015 0x25e6411832b1035)) (q (w 0xa7a4bdc3cb0d29 0x25960a1818b12ca 0x77a4bec25704f9 0xb9c361497f8306) (w 0x10642d4838a9303 0x2616121809c9307 0x25f24a5c94b0395 0x10641c3498782c6)))))) (q (q (q (q (q (w 0x1c4e38981ca9313 0x262e22d861f0d29 0xeaa4c6c61d0a8d 0xb2c0ef47498e92) (w 0x187c34c42df85be 0xe1a4c8c459131f 0x265619589938b36 0x9ca4adc44b12b5)) (q (w 0x9fa4cbc65f1252 0x107c3ca499983ea 0x178c2ad499b8832 0x267e31086c4933b) (w 0x2a4d0c4bb08b1 0xa4a366c6cf0d9a 0x189c14946cf8492 0x173c34a49a38906))) (q (q (w 0x13ac24549a58caa 0x26a60368098934f 0x1fea4d5c6210d31 0x19224d6c7ed09ea) (w 0x10c24d7c44704be 0x26c604b809b00de 0x122a4d9c4e508d9 0xb1434b49b58886)) (q (w 0x12407d49b78bae 0x26ee03281049373 0x1b024dec0d90905 0xf6c2ad49bf8bea) (w 0xc9423549c18abe 0x27161fc852a9387 0x11ba4e3c5cd0ab5 0x18942a449c98886)))) (q (q (q (w 0x87c03f49cb84e6 0x87e311856e80ff 0x154c13e49cd8906 0x7c413e49cf8d5e) (w 0x27460f986af0c82 0x121a4e9c5ed0d81 0x17b430849d58a1e 0x1124286848693af)) (q (w 0x3cc225848c93b3 0x229416f49db8ce6 0xb640ef49dd85ae 0xc942b042cd859a) (w 0x278632d845c93bf 0x9f24f1c5370ae1 0x27960e8825902ce 0x279e02280470541))) (q (q (w 0x18024f4c14904f5 0x7dc08c49eb8806 0x17dc2fc88fe93db 0x27c6311857293df) (w 0x64a4f9c53b0af9 0xec08149f5843a 0xa7c4f389f493ef 0x27d6078848d0542)) (q (w 0x22ca4fcc5ed0ae1 0xbec16649fb8a12 0x15ba4fec30f0622 0x10a429949ff8c3a) (w 0x3c449c4a0189b6 0x1a5a4fac9f51273 0xd242c24a038b9e 0x14ca503c5eb140b))))) (q (q (q (q (w 0xb9c4584a098816 0x28362e7854c9417 0x283e44085091155 0x3c424685790541) (w 0x284e259846a9423 0xe3250ac0d104f5 0x28660298a17883a 0xa7250dc217061d)) (q (w 0xd442b94a1d8316 0x234e32688d2943f 0x77a510c9f10905 0x14244584a2385f2) (w 0x289e05e89e8944b 0x28a62d5859710b9 0x120a515c5ed10d9 0x86448c4a2d86a2))) (q (q (w 0x28be01e85809233 0x9fc14282591231 0x35423742858622 0x28ce27588b09463) (w 0x16da51ac5ed11c5 0xbf41834a378b0a 0x28ee28488b49473 0x28f631786450501)) (q (w 0xc3a51fc66f0b09 0x110c5184a418436 0xf5c2994a438cd6 0x1b6e36d800a948b) (w 0xe32523c50d0911 0x10743094a4980a6 0x3c451d887e9497 0xb9c5124a4d81b2)))) (q (q (q (w 0x29460c782a0949f 0xa72529c2350f45 0x8741504a558442 0x275a52bc2570546) (w 0x19c450e49d7883a 0x296633882a2943b 0xe7252dc34908fd 0x26641404a5d86d6)) (q (w 0x5ac173829a9333 0x1832530c6c714bf 0xb044f44a638bda 0x85e10b829a93d3) (w 0x9f2532c5370ae5 0x19d435a4a6782c6 0x8d43cb4a698b9a 0xec020809694d7))) (q (q (w 0x29be11a879494db 0x24e2538c5ed0ae9 0x135c2364939850e 0xbec10b830e94e7) (w 0x29d62f58584842f 0x1cd22a8c5510d59 0x254619b83ab12a2 0x158253bc5cf0baa)) (q (w 0x17143574a798c7a 0xc2c13f82850c82 0xcac44b428585ae 0x96c07b4a7b90c6) (w 0x7dc0b34a7d84ae 0x106020807e94ff 0x17fa03fc14114fd 0xc7c1bd45ff8b8e))))))) (q (q (q (q (q (q (w 0xdde18f837686f7 0xd1a1bac31f06e9 0xc741a14347863a 0xd1618e83448687) (w 0x64a0c8c1430321 0xc7c1bc41938286 0x18062e3860086f3 0x17a22f3c5c50bcd)) (q (w 0x5040b345e98b8a 0x5960a0816482cf 0x24620b4c14102d1 0x171c4f549198282) (w 0x22f606888bc93d7 0x5f22efc5bd0bbd 0x4ec0c0417d8276 0x5fe09d817e8303))) (q (q (w 0x110212ac13d04a9 0xc5419c44418632 0xcde18a83368673 0xd7a1adc31706b5) (w 0xc5c1ae435f862e 0xcd618a833486bb 0x14e22fdc5bf0bf5 0x4e40ac45398b82)) (q (w 0x56e09c815a82b3 0x24ea496c05f1259 0x19844ac493b8fbe 0x2516333894492b3) (w 0x28c24cec6611339 0x19744b54a318cd6 0xb8617089d092d7 0x27924b2c67112c9)))) (q (q (q (w 0x14141fa49d183b6 0x27963378a1087eb 0x27ba508c5bd14ed 0x16444eb49ef8b7e) (w 0x27d614389f493af 0x2a2b1c1390ac5 0x1b4400546d98db2 0x2e36b800a8da3)) (q (w 0x72a36bc70f0395 0x1c540e5470f8e22 0x1c4638f82548397 0x95238ac72104a9) (w 0x1d141d542558e46 0x1c863a383aa8e3f 0xeaa391c74b0755 0x1d3c1d547458e9a))) (q (q (w 0x11063ab84408757 0x14e23a3c7650a71 0x1d8c29c474b8ed2 0x1d3e3b385388e9b) (w 0x1a0a29cc7610a71 0x1e2434147578f0a 0x1d8e3c386828ec3 0x1c12341c77f0d05)) (q (w 0x1e0436b47058f02 0x1c7e3c0871e8daf 0x1a0a29cc7810a71 0x1e0c37d46838f02) (w 0x1c9e3c187268df7 0x1b423b2c7830ed9 0x1e0c38746d18f06 0x1c863c187208e1f))))) (q (q (q (q (w 0x1baa3a6c7830e99 0x1df437e46eb8efa 0x1c263be87088dfb 0x1cfa39ac77d0e69) (w 0x1df43a3473f8efa 0x1bfe3bb86fe8e8f 0x2a39bc7770e6d 0x1ddc0e5400b8eee)) (q (w 0x1c8e3bb87228397 0x1ce2377c75f0ddd 0x1d7c3a047398ebe 0x1b663af86d88e83) (w 0x1b9a3a2c75f0e89 0x1cc438146e78e62 0x1bce39886f28e07 0x1b82386c7310e19))) (q (q (w 0x1cc439646e18e62 0x1bde39886f68e5b 0x5a12ac73104a9 0xed400b47319096) (w 0xc861908016876b 0x5a18ec31d002d 0x212400b475f8f66 0xc4e18980168ecf)) (q (w 0x5a18fc31f002d 0xebc00b43238646 0xeee1dd8016875f 0x5a3b4c7e7002d) (w 0x20c400b476d9082 0x1df641a80168eef 0x5a3bfc84f002d 0x20e400b478190a6)))) (q (q (q (w 0x1e1640c80168f07 0x5a3c3c845002d 0x200400b4789907a 0x5e3c980168f67) (w 0xefa00ac015077d 0x441df47938f6e 0xefe3eb87928023 0x1d7a398c7d70e61)) (q (w 0x1f543b3475f826e 0xc4e3da83128ecf 0x1d2a191c1470645 0x4fc3a7474b827e) (w 0x14e609f85388e9f 0x1d1a3a6c13f0e99 0x1e9c3b44747827e 0x1db63e5876c8ed3))) (q (q (w 0x1df23bbc7bb0eed 0x1f6c3bf477d8f7e 0x1e063ef87808eff 0x1e123c1c7c30f05) (w 0x1f3c3c347858f5e 0x1e263e387888f0f 0x5a3c9c7ab0f65 0x199417040178f16)) (q (w 0x1e2e4b2829a85c3 0x28423d9c5a91431 0x19cc4fa47b7862a 0x200631282728fcf) (w 0x158240cc1511395 0x1532418c69f0b9a 0x2444137483582a2 0x111c190483982a2)))))) (q (q (q (q (q (w 0x20f633184d708da 0x2106126824b1295 0x21161368271029e 0xa04424c99902cd) (w 0x20e632e88389097 0x213e07680e90639 0xa42429c6591405 0x1954501496581ca)) (q (w 0x280e338858093eb 0x29844f14a11830e 0x7ec3584a198bda 0xf6c31f8a618bce) (w 0x11cc331846d08d6 0x7c40b4447389ae 0x6242d8892d0372 0x29fe17988ce94ef))) (q (q (w 0xa02540c24904e1 0x32c3b44a8384b6 0x200c1a8880c950b 0x10fc1a986d2950f) (w 0x1d12544c481090a 0x2032545c5070a02 0xcac4324a8d8bda 0x16644054a8f9132)) (q (w 0x2a4e2cc88989523 0x216a54ac5991045 0x225a54bc5990b4a 0x16644354a998b32) (w 0x298653086ac9537 0x202a54ec4470639 0x1da254fc64f0ca6 0x22d2550c0ed01d2)))) (q (q (q (w 0x3a43c94aa381ca 0x16945254aa581da 0x54432e826e9497 0x8ec1208a22954f) (w 0xc3a554c3110616 0xb4c11d8aab85f6 0xc942384aad9552 0x214c3108aa6955f)) (q (w 0x8644e881de90a7 0x2746188830b05c2 0x462558c7330669 0x1a52559c27b00fe) (w 0x2ad632a85490c3a 0x252621d84391291 0x152a55bc4190719 0x2f4311827b0292))) (q (q (w 0x2ae632d845f08b2 0x244a55dc92904e1 0x244e35986b103e6 0x2af60b881771295) (w 0x274616b866513a1 0x190413e81f902cd 0x77a55fc6b30d62 0xc1a560c2410476)) (q (w 0xbcc1484ac385ce 0x2b1e2778924958b 0x2b2620884170755 0x278a565c5d10c15) (w 0x13c42904acd82ea 0x2b4625a83aa959f 0x177a569c3670b09 0x116a3b7c7450ede))))) (q (q (q (q (w 0x9441484ad58872 0x2b6605e845c95af 0x1162567c4b5159d 0x13bc2904adb896a) (w 0x6040cf4add896a 0x248a570c54315bf 0x1240d249238966 0x2b9634386b095c7)) (q (w 0x15ca573c1f102cd 0x13f43634ae982ea 0x3644644aeb85e6 0x2bb6243848d09d6) (w 0x1b02577c4e111d9 0x2bc63058a6994d2 0xa4a579c621051d 0x443c04af582e6))) (q (q (w 0x12cc22d4af79152 0x1b1257dc6b515f3 0x19fc27e8afd85da 0x16f42df860a95ff) (w 0x4fc2a487c89603 0x11543144b038272 0x2c1e2f6860a960b 0x45a584c4fd0d81)) (q (w 0x173c2a34117821e 0xc6c41f884d1617 0x12f42924b0d862a 0x170c34b88a2961f) (w 0x19dc4fa4b118b7a 0x2c5639282c69627 0xc4258bc2ad0dae 0x12f455a4b198d96)))) (q (q (q (w 0x13ec2914b1b8b9e 0x2c7e38f8b14963b 0x1a7c34a85c3162d 0x2c861ee8344962f) (w 0x18a2591c5c30d29 0x8243614b25849e 0xc5422c4b27840a 0x8243634b298632)) (q (w 0x2bcc5934b2b840a 0x1532579c2050406 0xd9c2434b2d8042 0x1b6c39d4b2f8cde) (w 0x2cc618a8021066a 0x1522599c25704fd 0xaa43144b358b82 0x2ce6102828e966f))) (q (q (w 0x18a2591c5bd1645 0x4e40d04b3b8a6e 0x79434f4b3d8276 0x176c1988960967f) (w 0x2d0e4c686949683 0x15ca5a2c5db0786 0x80c4f14b478066 0x14dc2a44b498412)) (q (w 0x15ba5a6c64f1697 0x2d1a5a7c3ed07e6 0x14dc2a34b478062 0x2d4e083812e96a3) (w 0x25f2596c1531659 0x15325aac66505ae 0x1ac25abc3c9079e 0x1b025acc2830c82)))))))) (q (q (q (q (q (q (q (w 0x1b125adc5c30b7e 0xf3c2a34b5d8cfe 0x2d663328b5896bf 0x11c25b0c3670af5) (w 0x17742a64b638886 0x148c1f586c096cb 0x16f459a4b6789f2 0x2da60f28696966b)) (q (w 0x263434b4b6b8bba 0x2db6206838a931b 0x2daa5a9c20716a5 0x6825b5c5dd12a6) (w 0x443b64b6f803e 0x79c59f4b71802a 0x2dce22188e0967f 0xa8a5bac4fd1161))) (q (q (w 0x1f6c4ee4b778ce6 0x13f436249dd85ae 0x2dee06b847096f3 0x1b125bec0bd0229) (w 0x50418e4b7f85ce 0x2e0e27e88749703 0xc7a5c2c67f0d85 0x1cfc3a44b87802a)) (q (w 0x19e434c4b8986be 0x5400887829717 0x1a4c15b4b8d90fe 0xda407a848c971f) (w 0xcec1cb4b918ce6 0x2e560b581a09727 0x2cca5cbc43908b1 0x2e6633582d501ae)))) (q (q (q (w 0xe72597c443165d 0xf641a24b9b86ce 0x33c5cec46d08de 0x2e8627e88aa973f) (w 0x2e025d1c3250711 0x13bc3a24b818022 0x13bc3a44ba589f2 0x10e456d4ba789f2)) (q (w 0x22a400a8af695b7 0x2ea6259852095ef 0x9f25d5c3f90861 0x18a25d6c1450282) (w 0xb044c84baf8512 0x173c4b049919572 0x9ea55cc65b097a 0xda45c34bb185aa))) (q (q (w 0x33c18f4b8786c2 0x245c1a3839a9767 0x5144b483be922f 0x6425dac323063e) (w 0x2ede2c0857b0442 0x1ad25dcc175033d 0xe41cb4bbb83f2 0x2efe2258320977b)) (q (w 0x17ea5e0c06f0231 0xff43004bc382ea 0xca42ed8546978b 0x2ca44194bc78caa) (w 0x2c762068b1c9793 0xd6a5a7cb4f0a45 0xcc445b4bcb806a 0x15ba5e6c6550bb6))))) (q (q (q (q (w 0x2d3c5e7c3eb07ce 0x2f461a48386969f 0x43a4c8c6551321 0x187c456410f816a) (w 0x2f5606c829a97a7 0x14c25ebc0d104fd 0x1743b44bd98846 0x2f6e07f81030192)) (q (w 0x1b24142c6650509 0x2f7e26b846a97bb 0xc4435981f30489 0x2646195899097c3) (w 0x2632528c67114a1 0x2f8e2e7898d8caa 0x3c407f4be58656 0x143c01e837697cf))) (q (q (w 0x28ba5f4c48b091a 0x29d43634a2f8076 0xa8401d810097d7 0x2fbe078848a97db) (w 0x1fc25f8c4f70901 0x3642404bf38b32 0x2fde20c852297eb 0x2fe607889270919)) (q (w 0xc825fdc41f0c25 0x96c3b44bfd80ba 0x3006200837697ff 0x300e2f7834d0add) (w 0x22d2602c8b10ff1 0x16543f94c0789ee 0xe40824c098fd2 0x1ccc19b4c0b81fe)))) (q (q (q (w 0x1b404e4c0d8d9a 0x30465fa80fa981f 0x298a609c5e30d69 0x19fc47f4c158b1e) (w 0x1b1c36283ef0bea 0x9041834c1788fe 0x306e27e8bf69833 0x9fa60ec4f70a3d)) (q (w 0x27c44564c1f8cd6 0xb9c06c829b02d6 0xd442ca88b11182 0x308620c851e93e3) (w 0x25c2611c0c70ed1 0x167c4c849718cb6 0x29561128a549323 0x64a612c4430919))) (q (q (w 0x17cc3604c278086 0x30ae0f983089853 0x17cc1a583f507ed 0x2c2e32a8b0a87eb) (w 0x152a616c44308d1 0xcfc2344c2f8656 0x30ce07a8c249863 0x152261ac6dd08b9)) (q (w 0x116a61bc5370b12 0xa3a61cc495093a 0x2c3261dc13b027a 0x2462586c83f0b32) (w 0x30f6188830b057a 0x1b2442886771099 0x195c5944c3f8a5a 0x2bc1894c41897a)))))) (q (q (q (q (q (w 0x311612486289887 0x25ba623c31b0632 0xc6422e4c498266 0x1a245864c4b862a) (w 0x30fc3144b0d8c9a 0x11b261fc31b0632 0x2622626c48b0c56 0x262618a83170b4a)) (q (w 0xc5432785990a8d 0xc5c46a4c4f8636 0x173c62748d58632 0x314e46a883698a3) (w 0x315618c83171379 0x9ea62bc5a10a95 0xc5c4aa4c5982c2 0x235440b4c5b8632))) (q (q (w 0x317e1568b2498bb 0x14aa4e2c50f1389 0x2d82630c50f0846 0x69c2be4c638cde) (w 0x319e00a831298cb 0x20ca594c4b31651 0x3fa594cb2909b2 0x310e6218313016a)) (q (w 0xc5418b85ab0711 0x31ae337848c98d3 0xc6c18a815118ad 0x7e40b24c578ca6) (w 0x31be16e86b298db 0x402638c9430711 0x120c41b4c7380ca 0x238633788e098eb)))) (q (q (q (w 0x31de18d831715d1 0x11c261ecc3d04f5 0xcfc2374c798aae 0x31f622e883298f7) (w 0x31fe42188e1105d 0x320633184e50d69 0x18a2641c66314e5 0x321618d83190cea)) (q (w 0x1232643c4270a61 0x120a644c48b0802 0x3ea645c319062e 0xf642374c8d80c2) (w 0x135423543d988da 0x121c022848a991f 0x324e1ed85e69923 0x151a1b7c36f0911))) (q (q (w 0xcfc2ac468d8d1a 0x92432c8270992b 0x326605e8270992f 0x2bba63dc66718f5) (w 0x326e2218aef8cc6 0x26ce33180d31365 0x2b6407e4c9d8886 0x194418a8319193f)) (q (w 0x328e4c4882e9943 0x1aca652c0d30201 0x1b242964a45948a 0x32a60698832994f) (w 0x3640778c8b106d 0x3f46508ca89917 0x16c63487e49957 0x32ae6458cab0092))))) (q (q (q (q (w 0x20bc02e8c8b0205 0x10a42954c8b9956 0x10a419e8396995b 0x32c62f688f0995f) (w 0x11aa621cc8b1885 0x32ce06a8c8b867e 0x31de4218c770fc9 0x32412d844b0175)) (q (w 0x23cc0084cb581d6 0x4463348f3891e 0x6dc10e830e98cf 0x319e4238c66996f) (w 0x23ca1b7c0ef06dd 0x1740778369195e 0x16b42d98c7691e7 0x2f407e4c778b0e))) (q (q (w 0x211c4798c52995f 0xc4c65a8c529973 0x32e640b8cb91886 0x157a65dc44718f5) (w 0x110c6294cbd8a76 0x29cc628884c997f 0x354335883f197e 0x312a539ccb9102e)) (q (w 0x20cc65c883f0c9e 0xc4a539c0bd14e6 0x524082805d1506 0x193c18d83150a96) (w 0x314442686650b32 0x29ce5398cb9107e 0x169418a831718e1 0x240a539ca73105e)))) (q (q (q (w 0xc5c1c449038d92 0x23bc4194a83862a 0xc6453980bd01aa 0xc6456c48ef862a) (w 0x20cc3ff8653062a 0x311c33b885094e7 0x45416e884d1897 0x29cc3ff86531886)) (q (w 0x194c594881711de 0x2132539c8ef0ffe 0x20dc4288677193a 0x30fc2758c4708fe) (w 0x194c1248319062e 0x1ffc40b8a7309b2 0x18fc35648ef91de 0x198c1e983d708d2))) (q (q (w 0x2ca6065831294e7 0x238261fc1f11339 0x1944254c478896 0x314637587289097) (w 0x210c33782f315d9 0x205c18b85991262 0x2624417885106c2 0xe6a576c8ef1076)) (q (w 0x32c1da805d18ee 0x2bb441f833f18f6 0x1ed44c4882f06c2 0x110c477883b102e) (w 0x2bb627084cf18ce 0x2bb65768c5d106d 0x122402e83fb072d 0x1741da4c7181de))))))) (q (q (q (q (q (q (w 0x205c3268c4a98ef 0xc4a576caed109a 0x35463d882f1956 0x312e6218cb50886) (w 0x4141a2805d0625 0x17407e4c4b9896 0x310c65a8c4a9957 0x19ac22183d91486)) (q (w 0x1ffc40b8c5301aa 0x16c1894a4395da 0x20cc328845895db 0xc5418c84b31486) (w 0x312e06881149487 0x32a2629c1890371 0x23bc41d884d1882 0x11ac19f8b0c9953))) (q (q (w 0x31044198ca91486 0x328c477883b109a 0x313a651c8ef1076 0xb746514c4f8b9a) (w 0x20cc5be845c9953 0xc6465486b50cc6 0x32145218c43062a 0x313c40b8ca30492)) (q (w 0x35448348178c9e 0x310c1718c4a920f 0x205c3ff8ca31486 0xcfc6164817907e) (w 0x20cc48387fe96fb 0x20dc52186510ca6 0x328c40b866118ba 0x2f416e8114920f)))) (q (q (q (w 0x310c18a831908ba 0x26244178b7d1066 0x1984477883b120e 0x317441b88171946) (w 0x31dc1cd48179486 0x1ed45c38c6713b6 0x2ea477c817108e 0x12bc189825f018e)) (q (w 0x23bc224848b1722 0x12be40b80f10ce6 0x23be1d883ad0a21 0x3c433989078916) (w 0xda4189844b102e 0x12bc1cf839b0852 0x112c47087e6895f 0x19402e831304be))) (q (q (w 0x12be40b80f1095e 0x31f24c4c4490915 0x34c2374a4381aa 0x310e2218667185b) (w 0x20ca627c6430ab1 0x205c0788c431942 0x31de12f82a098bb 0x210c3f2818715da)) (q (w 0x31f640b85950b56 0x112c150818717d1 0x3c43398aed04be 0x31f45414be9902e) (w 0x20bc62e804901e2 0x12be40b8673095e 0x190c2af8c6d0ab1 0x13dc23f4c5d8c62))))) (q (q (q (q (w 0x20ba636c319062e 0x31540814c6998d2 0x290a257c4af106e 0x290e18a8319017a) (w 0xc4c3f2805d18d1 0x117441980cb15da 0xc5418c80ff017a 0xc4a576c4af0092)) (q (w 0x12bc576803901d2 0x32c65d44af902e 0x31a602e810295db 0x1aac6274c7d81da) (w 0x35413f8a3108d6 0x213441987ff04ae 0x192c32686510ca6 0x2fb2257c817095e))) (q (q (w 0x12464f46ab81da 0x194418a83191506 0x12bc2c38c431066 0x2fe25f6c81701e2) (w 0x2f40b581010726 0xc5c328845d0ae6 0x161c18d83150632 0x210c40b80f10ce6)) (q (w 0x2e441894c438b5a 0x310c419844315da 0x12bc40b8bed105e 0x5ac4938c2c97db) (w 0x205c18d83170ae6 0xc6418b89bd1086 0x16b45f688370b0e 0x36407f4c43895e)))) (q (q (q (w 0x120c642c0bd189f 0x310c419865108ba 0x20dc18a8319062e 0x1240814c4397da) (w 0x20bc2c38c9f9506 0x20dc4de8c43095e 0x12be18c831717da 0xc5c06c80f118e9)) (q (w 0x2fb640b89bd8632 0xc6456ccad901fd 0x20cc5f6cbed062a 0x12be257864b0cce) (w 0xc6418b850908fd 0xc6c18b892e9887 0x31d65bf829a925f 0x319a650cc570fc9))) (q (q (w 0x100423584a509c6 0x3c4221848b091a 0x31b441b88170ce6 0x2ca401e810289c7) (w 0x19cc221848d09c6 0x31b441b881701e2 0x167c2c58c7e89c7 0x32860328ca098ff)) (q (w 0x1243ff8a83105e 0x2f442681011236 0xc6463f845d1882 0x193c40b80f1062a) (w 0xb4c35a4c7f9066 0x151c259884d0b9a 0x211c3da8bc91882 0x193c419831b062a)))))) (q (q (q (q (q (w 0x210c0c387e49793 0x2f2440b858b0b42 0x191c493829f043a 0x19cc63f863f0c62) (w 0x20dc271881701e2 0x138e257883f18da 0x210e2578599107d 0x2f262578ca1107d)) (q (w 0x20ba620c647053d 0x2a0e0248bc91506 0x1f940818bc917d1 0x3c4257883f18ae) (w 0x138e40b84e31076 0x11a241dc8431505 0x40a541c4d70cc6 0x138c41b8c551076))) (q (q (w 0x20ee0c382a089c7 0x2f2606a866b0501 0x18ac16f89bd14ad 0x152c0a4827b0502) (w 0xc5442387b51486 0x12bc41f864f0636 0x205c27187ff04ae 0xf45fc44af9086)) (q (w 0x327a271c6730076 0x12bc19f882f0b4a 0x19cc4da44af961a 0x20fe06a891a905f) (w 0xf6420084cf18cd 0x110c245848d08da 0x213433188170ce6 0x138c08144af895e)))) (q (q (q (w 0x20dc2578b291087 0x26f442888171886 0x2f407f44af902e 0x95c3348280909b) (w 0x20cc3288bec937b 0x32414044af895e 0x40a521c66902c2 0x212c0804b0d80ca)) (q (w 0x2ca638481809097 0x26f20fbc1f702c9 0x232c1494be982c2 0x4400a877c97db) (w 0xdcc5df4c4390e2 0x2efe33784890916 0x180262ac0c70ef9 0x96413e4c578436))) (q (q (w 0x8e447c4c6782c2 0x31b6338829c91f3 0xdd263fc4370905 0x327e2be857f0cde) (w 0x32861e784950755 0x23fa5b9c66f16e5 0x5f2651c2eb05e2 0x15ce2b78573041e)) (q (w 0xb22654c53b1421 0x84c15381cb0e56 0x16462c88c02996b 0x300e05f80c10db5) (w 0x32e621184290021 0x1a5c00f86db1941 0x32ee137869904e2 0x2df2420c84104e1))))) (q (q (q (q (w 0xb1434c4b7d8cce 0x106c0998522997f 0x32a62d78ca89983 0x562476c4d511d9) (w 0x1b6437e80e715ea 0x1a7a661c7170e26 0x3316162826f03d6 0x39c14980350905)) (q (w 0x33261f3835c998f 0x1f22665c4471365 0x165c2c587a517d2 0x3b4074875e999b) (w 0x4fc09d8a1e999f 0x33462e78b02943f 0x299c0ef4cd38f92 0xa8c52b82f905be))) (q (q (w 0x1f4c09b8cd3199e 0x334a533c64d04ae 0x13d44e94cd58cd2 0x19cc33887c10f9a) (w 0x19dc3268cd514ce 0x3356078848c94cf 0x1f32533c58714cd 0x4ec2d68cd793f2)) (q (w 0x161c6698587027e 0x28c43de4cd38c9a 0x4e42a583250656 0x15545184cd9827e) (w 0x143c1bb45559792 0x122c24682a1030a 0x1f0433989e50fce 0x333c2aa87bd086e)))) (q (q (q (w 0x334c3dc8cd90f92 0x299c3e28629086a 0x161c12b813f027a 0x30ba2aac6770c9a) (w 0x1f724f2c13f0272 0x16c466b45558aaa 0x4fc09d89e50f72 0x22f2533c64f0b0e)) (q (w 0x334e3328c2f84ae 0x2c0a2aac5550fb2 0x1f6425986b50b9a 0x1f242c58a2511a2) (w 0x6e4173827902c2 0x19440c2805b0536 0x35406487bd0ebe 0x18d43158555017a))) (q (q (w 0x1f3433987c10fba 0x212c3dc42798ce2 0x1f043158257143e 0x19c43e68ccd0ce6) (w 0x9e6667827917d2 0x1f4c09b82df04f5 0x155613c8ccf14ae 0x4dc2aa815d1445)) (q (w 0x333c1518a570fa6 0x3243af413784f2 0xa840c281370aab 0x4de12b8279199e) (w 0x27ca13cc5cf1569 0x169c3d2484b8316 0x2342511c13713e7 0x17b43ee4b038ca2))))))))) (q (q (q (q (q (q (q (q (w 0x4ec511813f0ae2 0xa842aa818f0f9a 0x684024810104ae 0x1e9451181390276) (w 0x335c3ee4137826e 0x4ec09f81370ce2 0x120209bcccf1446 0x2ea435a455591ce)) (q (w 0x288e072829291cf 0x1aba666c13d0276 0x1d7a66bc4db0bce 0x232266cc011002a) (w 0x110c63d48c985e6 0xa5e179829699b7 0x30ea5b0c53b16c1 0x4dc61dc7ad05e6))) (q (q (w 0x4ec4fc41378fba 0xf2c1c349f9827e 0xf6e1ed834299bb 0x18a266fc4eb13a5) (w 0x4fc09e8657086e 0x19dc27a86c099c3 0x339625e8c2099c7 0x19343e4859919a1)) (q (w 0x19a41658c6699a3 0x339e1bf851e98cf 0xcd2674c4390c51 0x142a585490bb6) (w 0x1ea432c813f0272 0x26ec3d24ceb826e 0x1bb439b8ceb0b42 0x1409e8273018a)))) (q (q (q (w 0x1ea432c81390012 0x1ee43de80d3026e 0x34c3dc8c7b0f92 0x100c1ba4ceb8f7a) (w 0x16c07d4ced8afa 0x97c3af4cef81da 0x19c40c38cef0542 0x1d7c06c86b68ebf)) (q (w 0xdf423a834906f2 0x165450f437999de 0x1e942d581a08d6f 0x4ec07d875f0092) (w 0x250c59e475f8272 0x1f34667875e943f 0x33ac66687ad0d6e 0x18a421a87bd01a6))) (q (q (w 0x4fc09b87a90cb2 0x33b4508475f827a 0x333633b87dc967b 0x97414e475f8ebe) (w 0x1d7c6668ce0999f 0x333606c8c068ebf 0x1ea432f859f13c9 0xb7418549e5826e)) (q (w 0x141436382e70d92 0x1d64341871f0be6 0x117424c83c9098a 0x1f443d881c708b6) (w 0x4fc09e86290a2a 0x10dc09b87a90cbe 0x179a341c75f0fb2 0x19843d8c3e303fa))))) (q (q (q (q (w 0xb0435886b30232 0x1ea409c813d04de 0x1a0c05e86c9026e 0x19d43af87d909be) (w 0x197c09f813d0c52 0x4fe21b81370f52 0xde43e68ca90f91 0x3ea1bcc6b713ca)) (q (w 0x1ee40328683999a 0x313c149437986f2 0x4f409d83790f5a 0x169c0d043798f8a) (w 0x1a0c09c813b0092 0x4fc3e283790f4a 0x4e409e82728277 0xde609b87a9027f))) (q (q (w 0x1ea432f813b017a 0x1cdc395413b826e 0x270a341c2c9066e 0x18fc4d946b7817a) (w 0xb2462880c48f5b 0x71c0e08009000a 0x261fd8532800b 0x1609d875f0009)) (q (w 0x131a09dc67d0c51 0x1413741c1878a 0x194c09c813d06f2 0x2552002c1370f52) (w 0x71e5b383e70c3e 0x33621bcc6711095 0x162c532475f8fa6 0x1f1616089228f73)))) (q (q (q (w 0x311a3e8c53b11b9 0x163c4fc47d381d6 0x231417d86009097 0x2fe4150829b06da) (w 0x23760788673030e 0x4dc3d48653027d 0x248e26d8a44827f 0x46423586671641)) (q (w 0x212c3e649c388da 0x143e088dd1097 0x1364333846c91bb 0x1d7c0788c8893cb) (w 0x19cc23683d9099e 0x198c00287c10886 0x1405e813e800b 0x1f242d787cc800b))) (q (q (w 0x143de8a6713f2 0x16bc42540058b0e 0x237400287d919a2 0x4fe05e88e4800b) (w 0x163ee80051875 0x2f450f475f93e6 0x194c00287a504e6 0x4e409b87a9027a)) (q (w 0xc6c3a740058ebe 0x4e618d8746826f 0x14e209ec31b0e95 0xc6c3a645398636) (w 0x1d2e2c589e28e8f 0x29ca3a6c6671861 0x19cc619474f87aa 0x1e9633289028ebf)))))) (q (q (q (q (q (w 0x32823d4c2d51895 0x16bc3e847bd8b7a 0x16262c489308f83 0x2d323e4c65d1069) (w 0x19ac5cf47cd8b16 0x1f662608bcc8fa3 0x2aea3eec67317f1 0x16f43b748358cbe)) (q (w 0x212e32d89608edf 0x263a46ec6571681 0x199455f49038c32 0x258611c8cb69263) (w 0x2c2a4c7c6c91559 0x197440c49f38b32 0x27e632a8b449033 0xfd250fc1e316d5))) (q (q (w 0x18dc2c143f58a0a 0x96c521457f8afe 0x290e2c68acc8b07 0x29da3e8c4470fa1) (w 0x194c5404a4580be 0x237626088dc94cb 0x287a4fcc3c513f1 0x103c1fa4a1f8caa)) (q (w 0x165c2d0889087eb 0x29ce0a888e494cf 0x25246018ad108b1 0xe24209840d009a) (w 0x104e00280c1070e 0x29de25a84bb0755 0x14dc0a8865d0a95 0x2d6431f8c789503)))) (q (q (q (w 0xb8c27286b10d66 0x545c04aad81ae 0x7e464984709577 0x24145ac86b30c7e) (w 0x198c27280d705c6 0x28a65148c08957f 0x462566c58b1501 0x2b4635987b18f62)) (q (w 0xa9c0508b471295 0x67c139826f040a 0x5d4124895f0526 0x794137494b800a) (w 0x5d4124894b033e 0x2c2e5a4819e9297 0x9244a5801904e5 0x252e0d08287102e))) (q (q (w 0x1b6c590c13d0c51 0xd4c1a880df0512 0x205c23f84811162 0xcb45a0c005050e) (w 0x116421b86570656 0x9ca5a2c4370cae 0x146064b4782ae 0x2d360ba82929693)) (q (w 0x25c422e8c0314ed 0x9ca5acc0050cbe 0x17d438b4b678cba 0x93412586c10db2) (w 0x174c2a282730c42 0xaa41474b6b800a 0x290c3f74b81854e 0x2aba5cfc821110e))))) (q (q (q (q (w 0x2abe23f8387086a 0x20025b8c89516e1 0xf5c2f346178c2e 0x3bc07587809003) (w 0xca42e88546979b 0x11b230cc6230c32 0x12e422c4bb39766 0x1b6c5a48bf98756)) (q (w 0x9441494c09800a 0x25ec22c4c0d81be 0x83c2fd497b8982 0x1b3437480c29863) (w 0x78c0ad4c33800a 0x3ac06480fe9877 0x19ac4248bc8988f 0x13dc441484981aa))) (q (q (w 0x173c61b4c4b89fa 0x31e62e78a4a98a3 0x142449ac2f31269 0x254c4fa4ca181ca) (w 0x160e2c187d092a7 0xc723e8c0d51761 0x96c323846f1816 0x3543e8814104fe)) (q (w 0x32de16a87d18cd6 0x107c4308ac10f29 0x5400b4ac18832 0x14b2666c79f0022) (w 0x39c61940098012 0xcb44a44cd181be 0x1a4c2ea845b08be 0x137c35a4cd9800a)))) (q (q (q (w 0x125c24e851e99c3 0x80c107861099d7 0x30a630f8c2899db 0x2ad440c84570f91) (w 0x33c60a885a10b9e 0x182c30881e70edd 0x110624e844099e7 0x33d601c803d0911)) (q (w 0x15241e585d311fd 0x276267bc0050a96 0xa5267cc66f06ce 0x1b0267dc2f301ca) (w 0x1b0a67ec67d09fe 0x1d0c1ae48c7918e 0x194457c852a99ff 0x13fc28288fe9a03))) (q (q (w 0xf142904d03800a 0x144f74d058a46 0x2116002884493df 0x1b3255ec0051579) (w 0x1400546cd800a 0x1b4600286d08017 0x1b6a4a4c0051291 0x1436946db800a)) (q (w 0x1b6600286d88da7 0x1c6238bc0050e2d 0x143894719800a 0x1b5e00286d68e27) (w 0x72a387c0050e1d 0x1454441cb800a 0x2c5e0028b169513 0x2cc247fc00511fd))))))) (q (q (q (q (q (q (w 0x1460b4b31800a 0x32d60028cb4982f 0x2102651c0051945 0x1465d4841800a) (w 0x300e0028c029977 0x6ea002c0051985 0x151a661c05b030a 0x5fa683c8ff0652)) (q (w 0x1d6a684c6d90e16 0x7060e08d0b8e46 0x2d82686c4a50a21 0x1b6438b4b618b5a) (w 0x344603c812e9a1f 0x15f2689c8c50541 0x345629d81870b5e 0x345e43c81510fd9))) (q (q (w 0xeaa68cc0610369 0x1b3436f4d1b9806 0x56436c87009a3b 0x1c5c3788b529a3f) (w 0x5f25a9c6d90da6 0x1b1a690c7130e12 0x10643084d238a0a 0x1d5c27a86c69a4b)) (q (w 0x16c08147578c52 0x5400887889a4f 0x1b6c1d54d299116 0x10341a583869a57) (w 0x117c13589029a5b 0x18942b84903897a 0x257a697c1750526 0x122a698c17905e2)))) (q (q (q (w 0x34ce225867301e6 0x46269ac15104e5 0x25fa0fec1fd03f6 0x3c414f497f8286) (w 0x20ba69bc6470c72 0x1d64261482f81e2 0x7c68f4d398e3e 0x30aa68fc26f04e2)) (q (w 0x83c4af4c2b83f6 0x12e465188ff11e2 0x34ee16282c30982 0x17cc36083e90c15) (w 0x1174135854c9a7b 0x34fe329832b0b3e 0x3506282834b08fd 0xd441a98c030279))) (q (q (w 0x6241b985809a87 0x2846194d458cde 0x352620689489a8f 0x352e27984ed0e91) (w 0x20ea6a6c3271a55 0x5ac502483b8ce2 0x171426f86b2940b 0x353c67888a49a9f)) (q (w 0x16126a7c2ff0606 0x137c4524d51830e 0x3334219853318f2 0xdf46a787f70486) (w 0xef41dc83b3044e 0x234443f4c798606 0x17242e385b118c6 0x5444b948d18ca6))))) (q (q (q (q (w 0x234632988d10fee 0x44a6a7cb0310fd 0x1cc403180b500e6 0x2f4605810501fe) (w 0x22a26a9c3b303a6 0x22946aac4eb1162 0x234425986b30a5a 0x354c18182e70b8a)) (q (w 0x31e617f8c7910c2 0xc0c2178af90a65 0x2be617f8d530ca6 0x15640d3862b0af9) (w 0x91422e83250aba 0x318c43f843715f2 0x171c0e985ad1aa6 0xbfc2e485c503b2))) (q (q (w 0x2be663c88950ca6 0x17142e586610d5d 0x321664288b49aaf 0x35542984d599606) (w 0xee41d984331aab 0x355c4528af905ce 0xc0c17f8c79112a 0x22a452682fc95f3)) (q (w 0x356e0ee81d90206 0x356a6aec0d90205 0x229457c8d55012a 0xb9c63c88951aae) (w 0x23fa04ac2ff0606 0x17d446984ef0586 0x22a41f988470b76 0x12f42ea85d70a3e)))) (q (q (q (w 0x31e60b5857c95f3 0x18ac5b885b912c6 0x2be445286af1aae 0x89c5608d250c26) (w 0x7743eb85c70b96 0x17141de83b90766 0x218417f83030b92 0xecc1dc8d290fee)) (q (w 0x25245ac4ac1877a 0x12c02783ef0ba2 0xe344ca8d250c26 0xcac20d88470b76) (w 0x355c57c88a496b3 0x2d6444a8d250c26 0x2b041218ccd0836 0x34a417f8303044e))) (q (q (w 0x21841de83b30772 0x3452560c8610b4a 0x1acc4524af98ce2 0x2d662e284b3097a) (w 0x22542d68c631a9d 0x2b046a98b5911a2 0xecc2e380951a52 0xc0c2e483bd0772)) (q (w 0x16b464a409585fe 0x23462e485c50cce 0xb9c4548c4b1161 0x13d44584ac188ea) (w 0x172c33186ae96b3 0x76417e4c958b8a 0x28cc4174d4f83ba 0x28ce1738d4f1152)))))) (q (q (q (q (q (w 0x21fc1738a251151 0x356e01e83749aab 0x3fa519ca331aa9 0x357e06c8d5581a6) (w 0x28cc4524d618522 0xbfc04a8871192a 0x169443040958606 0x166444a88d11467)) (q (w 0x2f461928bd0992b 0x3640cc813f01f5 0x124124829112be 0x2dc40a881a4827f) (w 0x171c0d88c649ac7 0x11c2bd41b18b92 0x31962e485c70afa 0x25440882ff0fa1))) (q (q (w 0x63c4f385849acb 0x1a5a6b3c5c90b8e 0x11740a68545058e 0x2f43948b71114a) (w 0x9ec36986690cca 0x9440a4801b04fa 0x68c3108627049e 0x6ac3fb828f033e)) (q (w 0xee41d9822702d6 0x19444088847077a 0x3ea6b4c8290b0e 0x161401e804501a2) (w 0x9c6328d671ad2 0x204417385c90b8e 0x28241c34d6790e2 0x264425984bd1116)))) (q (q (q (w 0x2dc41958665114a 0xee41d983bd0cd2 0x31fa4c8c34910c2 0xe4c1b3887f1aba) (w 0xe4e1a485871322 0x9fc32480b30e61 0x642504c5c90b96 0x171c1c985850356)) (q (w 0xe4e14385c903b2 0x15f40c881a9126d 0x17240ec85c70726 0x20446b288710606) (w 0x359c5048287012a 0x25440882ff1aca 0x14242458b8c8353 0xef41dc83b309d6))) (q (q (w 0x15f41c889908727 0x2e3414c8531090e 0x13f428483931116 0x20a445488b109d6) (w 0x2dc445285990352 0x282431886690cca 0xee41d985c71ace 0xc0c17385c9077a)) (q (w 0x21c404a881105fe 0x1cfc1ae41a99aca 0x18ac5eb42998e92 0x25440882ff0352) (w 0x204412b8d4e8353 0xa8204ac1a9012a 0x5d414741a981e2 0x4140d781668727))))) (q (q (q (q (w 0xbfc0e980d104f6 0x9fc05b8730926f 0x19a40688c0b01fe 0x68a49bc2ff126e) (w 0x9241c9499182ea 0x22946ab8d628727 0x138c43f85091162 0x3b445481030092)) (q (w 0xecc2cb83931052 0x282617383bd0772 0x3b46a7c8cd1051 0x1fdc02d810301b2) (w 0xc0c17382271412 0x204404a889d05fe 0x31c07f4a09926e 0x92414880d91ac7))) (q (q (w 0x1944eb88609acb 0x20a407488a90206 0x89c1218ccd1aca 0xb9c1de83b90766) (w 0x24dc4088095113a 0x22924ebca090e62 0x18ac43f86af144a 0x249c45482a10fce)) (q (w 0x17142e580e904be 0x2b40824d6585ce 0xe4c4144d678206 0x275c3fb81931aca) (w 0xb9c0ec8a090e62 0x25444e82ff0606 0x1cc204ac9371022 0x149217fc0e901da)))) (q (q (q (w 0x13f469449378266 0xcfc333855893af 0x277a504c5c90b8a 0x2ee44144d658292) (w 0x35a627e851e9773 0x5ac0ba829d1051 0x12f448184589ad7 0x1d4c61c87209207)) (q (w 0x188c6048421017e 0x17541f4802d0706 0x18442ba85710d82 0x22a42f68a630cee) (w 0x211c2dd86cb0a2a 0x67c0d1814f114a 0x19846b5881110e2 0x18cc32586690cce))) (q (q (w 0x164c04a82270c56 0x225412280810fee 0x1cc23a9c1d903a6 0x2e346b3810301de) (w 0xef41dc83b31216 0xcfc4388d530092 0x158419285650b6e 0x67c0d181490ab6)) (q (w 0x1fdc2c985c90b8a 0x20a417f829a9813 0x1d4c604816b02ea 0x1fdc44a8095044e) (w 0x19dc5844305860a 0xb746ab47538bda 0x158419f85b69613 0x199c2e485c50ab6)))))))) (q (q (q (q (q (q (q (w 0x13ac20585309813 0x229433b86c10c22 0x354c3a98d289aa7 0x22a42f68b09114a) (w 0xef41dc83b3044e 0xc143fb88950b26 0x1d4e2eb88fe860b 0xa52140c0d10501)) (q (w 0x20a40ba8b0985e6 0x64a6a9c0d901e2 0x2644414829b09c6 0x1fdc2b281d90092) (w 0x354c04a82270206 0x1fdc45483050b1a 0xecc1dc83bd171a 0xa0612b82809aa7))) (q (q (w 0x95c1518c270539 0x22a40ba8cfa853b 0x309e3fb88291aa6 0x18ac0e981670501) (w 0x2540ec8c27053a 0xa06182853d0aca 0xd44139843f1661 0x22d424288cb0902)) (q (w 0x5dc14d80d90a12 0x1f341e5819f02d6 0x163404a8227159a 0x54432e8d531152) (w 0xa0440887f7060a 0xa0440881511772 0x1fdc182858d044e 0x18ac31d88bc8503)))) (q (q (q (w 0xc162d98a08853b 0x1b24694841f11b1 0xc2c35485328c77 0x2364205841f1116) (w 0x299452688288d53 0x19443880bd0206 0x222c43084d71376 0x204446c841f083a)) (q (w 0x1abc35682c113ba 0x7642e582270d52 0x90c66680950b8a 0x17b41d983bd0772) (w 0x18ec4548281114a 0xee41218ccd044e 0x22a42f683b3077a 0x192231dc8a50502))) (q (q (w 0x17242e584430ce6 0x11439846a984ae 0x1941ce8d670206 0x107444a88610b66) (w 0x298c46c85cf0816 0xecc1de83b9199a 0x89c2c788a90bda 0xa0631d82810486)) (q (w 0x6c231dc6db19fd 0x17142ae85590c56 0x2f408241b18b92 0x1940d8832508ba) (w 0x227446888710ca2 0x18ac2ad49dd8502 0x5442be88951413 0x68c0d2816b0292))))) (q (q (q (q (w 0x29362e485c50b8e 0x74c531c1650ab5 0x22a25dcc5c90b8a 0x19c4613c8291942) (w 0x33ee631887f0afa 0x318c4ee843710fd 0x218444a87f710e2 0x16942cc85a7192a)) (q (w 0x171c2e48281113a 0x21fc21b8870992b 0x171c63188d113ba 0x2346140889d0b92) (w 0x15fc2bd81a71411 0x218420e83870692 0x171c0d8832511a2 0xa0444e85c90b8a))) (q (q (w 0xef41dc8243199a 0x39443f41a78766 0x6c612482930cde 0x21c405e86631391) (w 0x12c027832516d6 0xe2c1c389950d7e 0x15ec1a483751152 0x20a4124828f0362)) (q (w 0x16ec0b581870312 0xa0444e8653108e 0x229430885c70b92 0x218420e86130b9e) (w 0x2dc41138243199a 0xecc1de8c95034e 0x5a40dc46bf8772 0x1afc2bf8c9f007a)))) (q (q (q (w 0x17241dc85c703a6 0x32540d38281113a 0x172467d41a784c6 0x92451146bf8b8e) (w 0x5ac0c3882911a3 0x69c631887f0d7e 0x171c2e48281113a 0x3c463f887e834f)) (q (w 0xd240c8829f01b2 0x199c2bd8c6510e2 0x22542ad862b0c66 0x5ac0cf89630292) (w 0x17243fb85c503b2 0x2f44a146bf8b8e 0x20a45b88a7312c7 0x15f431586711772))) (q (q (w 0x69c3fb8a4d0d7e 0xecc2e38227192a 0x2542e483bd0772 0x69e1318281113a) (w 0x357235fc4eb1165 0x161c0d182930092 0xbcc09f49dd8492 0x364562413f8fee)) (q (w 0x288e1a489829413 0x29361248a090205 0xd7c3a483270711 0x18a423c849d0882) (w 0x19fc14886c50be6 0x4dc3a182eb170a 0x1b6436d800b0ac6 0x15c39844418da6)))))) (q (q (q (q (q (w 0x2184220809f149a 0x52c0a788950b5a 0x5cc09f81a502a2 0x16ec113865313ba) (w 0x161c140889d108e 0x69c3fb82450492 0x4fe45481d903a6 0x21fc24285091151)) (q (w 0x161406c80f10692 0x4fc41486710536 0x227404a85c90b8e 0xbfc487413f8502) (w 0x4fc2bb818f0e62 0x2540d38281113a 0x11044ee88288883 0x89c3fb813f02d6))) (q (q (w 0x1514139413f834e 0xd2407d8387017a 0x6c4149858501b2 0x6c612485c90b8e) (w 0x3ec06c8cb50521 0x194c472826f017a 0x37c24044418492 0x21fc21f84ff093b)) (q (w 0x1c1c33786d10e42 0x12c1a4817f0b0a 0x55c2a2838d1326 0x17d42f981b10882) (w 0x211c2e485bb0b8e 0x174420e8653113a 0x6ac0ca85cf0ba6 0x184c45486110366)))) (q (q (q (w 0x33342d88861083a 0x2dc411385870486 0xef40d3813f0b5e 0xa0444e83b90766) (w 0x3c407683748097 0x20a4338829b0b0a 0x4fc2d881ab0096 0x17241dc85c7034e)) (q (w 0x12e140889d012a 0xa8a09fc0530345 0xa0444e867105fe 0x2560258811012a) (w 0x309a0d3c0c90e61 0xc7a0d8c87f012a 0x20440d887d7188e 0xdcc0d841b38096))) (q (q (w 0x6c6140889d0366 0x3ec02580d11021 0x6ac0c880430076 0x204414e85850af6) (w 0x7642e3804b012a 0x6c4140889d0b92 0x25602189f68097 0xa3a0d5c0e50909)) (q (w 0x102c29541b1933e 0xa062218a828367 0x17242e386711aa1 0x11060918480853b) (w 0xeac2bbc0dd0db5 0x7a40f685488faf 0x27de078829a93bb 0x2af2526c0630739))))) (q (q (q (q (w 0x2a025b5c24b049a 0x53c0d24c278656 0x319668e805498c7 0x28861ac80e71441) (w 0x1a5263fc0c70e61 0x32ba64ac6790972 0x10dc45a845b01b2 0x20443548870995f)) (q (w 0x192e32586530ca2 0x1dea354c2e717a9 0x11c1bb4bd58e32 0x33ee2f888fe996b) (w 0x147a67fc6770d2d 0x23fa68ec41909ea 0x184a6a8c5d30ba2 0x138c3984d53882a))) (q (q (w 0x5242b04d578206 0x35ae16082709abb 0x9ba4f8c4f513e1 0x17dc3604d6d8496) (w 0x12e45cb4d6f89f2 0x15b40d04b978656 0x5dc1ac87b89ae3 0x19941718ce09ae7)) (q (w 0x14aa670c5c50b96 0x5cc3694d75885e 0x35e61498d778e26 0x35ee16e86610d69) (w 0x35f633c84950d29 0x35fe33d82c30d2d 0x23fa6c0c5f50e25 0x79c3054d8383ca)))) (q (q (q (w 0x361e5648d858c22 0x182a485c3251215 0x92c15b4d89879e 0x362e27e88a8856f) (w 0x17242e286610ac1 0x363e38787069b1b 0x1a546c8c3c50c15 0xfb41c34d938baa)) (q (w 0x363c0bf4d9587d2 0x365e6c988fe9b1f 0x3fa184c2d50611 0xd444308c7d034e) (w 0x22920d3c89d14e2 0x5ac0d34a7199c2 0x69e151829b0ce2 0x69a151c43712f5))) (q (q (w 0x355a0d3ca4f05fe 0x69c43f80f1188e 0x40c67a8730834f 0x338616a830692f7) (w 0x76453881a705fa 0x24f20d3c04b03ba 0x31ba538c6c90096 0x31fa637c6c909be)) (q (w 0xbfc14d80ff012a 0xbfe53888a5149e 0x40c07f84e318fd 0xbfe17f887f01e2) (w 0x20a453889fb1149 0x31c4bd44e385fe 0x21fc35f8a0901fe 0xbfc414824909c6))))))) (q (q (q (q (q (q (w 0x69c4088a71114a 0x1c340be41a79116 0x138e26c846c85ff 0x22a2445c4d908d5) (w 0x25ee2d381a7834e 0x1cc2538c58f034d 0x12c032892d1ace 0x25ec3fb8a71113a)) (q (w 0xc220d3c1a71466 0x334c45286cb1582 0xc260d385150096 0x22a41848ca11051) (w 0x25ee06880fe8613 0x20e2538c8b501b2 0x18742b84d578656 0x17b46cdc9d31b33))) (q (q (w 0x22540a88cf69b3b 0x194c42385bb0b5a 0xc3c16e86ca9b3f 0x69c28a804b060e) (w 0x19c46cf857a9b43 0x171c49585f5113a 0x35ea6cfc6c70b92 0x172c68e85b90966)) (q (w 0x15ec43081a70b8a 0x2184456889d0ce2 0x19fc1a483ef1b3e 0x1b1445289550c3a) (w 0x2b0445c86c7158e 0x29fc4148da105ce 0x13d42e485c70fee 0xc2440881a71152)))) (q (q (q (w 0x2b0631585848613 0xd2414e892b1139 0xb9c17e88b912aa 0x7740ec83091b42) (w 0x7660d388a909ea 0x1b4a0eec0e5180d 0x3945f6429d81ce 0x82c10985708613)) (q (w 0x97c0c28730980f 0x9ba6bdc29f0536 0x9c26cfc95f032e 0x20441238da1909a) (w 0x3c43398b77053e 0x192e0ec887f0c96 0x1e7a5bbc04b19c1 0x33860d389410266))) (q (q (w 0xba417781231af1 0x92442385bb017e 0xd240248ba29af3 0x199c24680fd0ac2) (w 0x17146bc88710886 0x2f467088610b92 0x2ee25d1c1d910fe 0x2e8c315866f0b6e)) (q (w 0x2f467088110fee 0x1e7a5d1c1d910fe 0x106420f88611282 0x2ddc0d38ba30a46) (w 0x22a24a0c0bd05ce 0x22525d1c8291412 0x53c0a8814b1282 0x29945d1826f0292))))) (q (q (q (q (w 0x2ddc40886530492 0x1fdc173864b1052 0x25061738b768c97 0xb9c07886731af5) (w 0x2dde32581d910fe 0x21840308cc10f3d 0x2f40d38ce101f6 0x1e7e646879e9773)) (q (w 0x148c63988610836 0x106e05e81a71772 0x2ee607780eb0e61 0x2ddc4148a650836) (w 0x204432581d910fe 0x288c2c2441b9282 0x5ac0ba889d0cde 0x21fc0d385c90b8e))) (q (q (w 0x2ee44bd464b83b2 0x36824a0c1d910fe 0x194c20d88a9133e 0x1e7a511c9411022) (w 0x3c46a7479f9982 0x76443f8a2301b2 0x106e4a088110836 0x5d444e866f15a5)) (q (w 0x288e2e485c702d6 0x172c318843515f5 0x185c4b545c58b8a 0x30822e5c1510656) (w 0xdcc24846178966 0x2f406385c50e62 0x2294495889d01fe 0xb9c45485111162)))) (q (q (q (w 0xef41dc8673060e 0x76443f85150096 0x2044329841b0582 0x1b5a2e2c1a71282) (w 0xb2439288a905e2 0x12c56148a98b76 0x288c4af841b0582 0x250440881d910fe)) (q (w 0x116c1938d4895a7 0x229425e89030a3e 0x2b4c43083431b1a 0x52442385bb0766) (w 0x31c3988027029e 0x2f41398151112a 0x113c32981a70492 0x22a21d9c9411022))) (q (q (w 0x33840f28521097a 0x257c5c080490346 0x76443f8a2301fa 0x171441483b30836) (w 0xece4a08811034e 0x8c4398c1ed0c25 0x106c15384191152 0x22960d38ce5034e)) (q (w 0x104c22b83850a3d 0x19bc2c288e50692 0x5ac325889d0332 0x2184452895f0726) (w 0x17242dd85c70766 0x20a40ec887f108e 0x204432981a70b8a 0x144441743b39282)))))) (q (q (q (q (q (w 0x69c28a83bd0772 0x59460488948773 0x20440e980bd14e6 0x14dc4a541d38fee) (w 0x74c63d889502a2 0x22741dc88291446 0x110c32985bb11c2 0x76443f83b310e2)) (q (w 0x74e4a088110fee 0x218406986171385 0x106c16081a703a6 0x1fdc1d988710886) (w 0x2e8a0e9c1d910fe 0x3c4414824901e2 0x20440ec887f03a6 0x16c63f41d39282))) (q (q (w 0x2f44728149036a 0x2c34430879f0096 0xc1c173895f02d6 0x171441481a70096) (w 0x2504408841b0582 0x355443841d383a6 0x2b0c14841d383a6 0x36420d82c10096)) (q (w 0x74c07888290492 0x250440881d910fe 0x74c6c581a683a7 0x76619588da83a7) (w 0x74a1d9c0c10da5 0x52447243b98b4e 0x16c66181bd1052 0x161c02580bd18fe)))) (q (q (q (w 0x25ec40880ff03a6 0x2fc2025c3b90fee 0x69c21b804b01b2 0x69c5dc887e834f) (w 0x166444a404b8096 0x74c0258871060a 0x74c51983b90fee 0x69e1f786108097)) (q (w 0xd7401680350345 0xfcc1f4861083a7 0xee60198d46860b 0x12bc21b88b508fe) (w 0x18a42fa8ae0877b 0x1c34054867d19fa 0x1cf43a186d10e42 0x104e019831503a6))) (q (q (w 0x69a20dc0230349 0x1b6c3a181d31992 0x10dc45a847f0066 0x235445a80df034f) (w 0xcc45af84588b77 0x72438886288b8b 0xcdc5fc45c78b86 0x1d6c26245c98e76)) (q (w 0xe94262464b8e46 0x1c8e664847e8e23 0x1e7e32884b91715 0x1d0c1d58b9706b9) (w 0x30342df8d2a8fef 0x602408c1751486 0x20a60d081a50406 0x682423c3ed0e3d))))) (q (q (q (q (w 0x1b244984861806a 0x12cc13c487185ae 0xb5413d81491566 0x19d4360487f8a7a) (w 0x19ec34b48958d6a 0x68c0df8180913b 0x22964148c3b02b6 0xc32454c70d1051)) (q (w 0x1d8c31448d5844e 0x1c1c38088a48ec7 0x68a46dc6d10db2 0x2c5a481c1a11876) (w 0x24c6309822b167e 0x250600e83811691 0x1caa4a5c9d30c75 0x7940e5c2c90396))) (q (q (w 0x25ee2b688288e57 0xeaa38ac6d90e29 0x13fc28286770546 0x1c1c2b788289447) (w 0x80c47f870f07e6 0x25ea519c1a1034a 0xc5c1d58cf30e1a 0x2cec1ae497b8342)) (q (w 0x1d2436d873f0152 0x238c33b83ef0756 0x3243c44a438066 0x1743bf4ad3831e) (w 0x29ec07f81030192 0x17b45cf4ae190e2 0xa8250cc5651432 0x95c599867115a6)))) (q (q (q (w 0xe941758c1695a7 0x18ec59582310e2e 0x208406f85bb0db2 0x223c50c888715a6) (w 0x2b84446866505ae 0x11fc01980d9095e 0xccc29e88b5086e 0x16ec2094a198656)) (q (w 0x194430883ef0bda 0xccc21b847f116a 0x1e3c11a88150656 0x1b24299840b085e) (w 0x286440489771026 0xb5455944138a7a 0x286640a85bb81a2 0x12bc20984b91486))) (q (q (w 0xf24259847f116a 0xcac199853d08b6 0x104e328843708ba 0x2c2e388110c75) (w 0xea42e086290152 0xcac20985c3074e 0x11741e484af0666 0x11fc019865108b6)) (q (w 0x22921d3c8b5086e 0x1c7c3a486f90e12 0x67c2b681808753 0x171e06e8b488827) (w 0xe041a88b411149 0x1c34381867712a2 0xa2c48148118756 0x1c344524a438c52)))))))))) (q (q (q (q (w 0x2ace29c813d0df2 0x2acc31484990751 0x290a1d4c8db0152 0x236e09e87010932) (w 0x6842b588a90279 0x18a43a081369153 0xe961d2849906ba 0x5d45a480230341)) (q (w 0x34aa521c94106a2 0x240a559c32d0696 0x1cec31487030ad6 0x254419b80a90932) (w 0x2b4e01983c91692 0x25ec210c2350841 0x33f438f8751034a 0x2b4c01181a10ada))) (q (q (w 0x22d401983c90ca2 0x10dc23f835706a2 0x18a42b38cfc92f7 0x25044a880a90932) (w 0xd441ab897b003a 0x11fc01983c90ca2 0x22924bdc8b5086e 0x1ccc39d87050e06)) (q (w 0x177c3054705866e 0x33241f78ad38462 0x1c2c3b2874106ba 0x8c0d288290e0e) (w 0xd2c1d447058e0a 0x10dc3288705065a 0x2502382c0330792 0x25ec382874181ba)))) (q (q (q (w 0x10dc23f80330792 0xfbc6914705916a 0xa3414583a50532 0x25045a480230342) (w 0xf2401980df1486 0x1b6c36c88da874b 0x250421b832d1566 0xf2401980df1486)) (q (w 0x236e1188c168ecb 0x194438287650749 0xe9645a843708fe 0x223c45586350f49) (w 0x205441682570542 0x1be406e86cc8e0b 0x68c0d080231876 0x5ac3a08033095e))) (q (q (w 0x12cc06c84af0e0a 0xc423a0c0330792 0x1d023d2c2d70d92 0x11fc25783a51546) (w 0xd721d2c8b5086e 0x1cfc19680231ae2 0x238c1f787491022 0x10dc23f80330ca2)) (w 0x741916a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,140752589652175),(5,1805979735667294212),(8,1053962173398220935),(10,1053962173398220947),(11,80274013601808),(32,13825794191),(37,235),(63,125355601207437),(74,1368199),(102,134153036538003),(135,119859250946199),(139,8117549280517545934988),(155,222108194734179),(156,218259904036963),(157,4685995466161178427442),(158,224307217989731),(159,3837251556495415623697),(172,10773348923201055662084),(173,10773348927599370608644),(178,98967590600869),(179,125355869667493),(180,125356406571173),(190,10846928735012546469894),(191,10847144907794660253702),(192,10847144912193109417990),(200,819750800968704134),(201,1035923583082487942),(211,141574414202818588480566331471958793928708),(212,1108003718115508390),(213,51682885550135),(216,572008833883758630),(217,123709958094929),(224,2515281262251981731508037960171586),(227,4685909891720273322016),(229,4575269945379467411500),(233,807168341448865030987638505513),(236,35062686146501874832449572),(238,53332153114679),(251,98967322140813),(254,130306893258900),(264,30239925592079),(267,140749770711190),(271,495453140528291910),(298,15089697890763104739346),(310,32988905898004),(315,81922072674356),(316,563007134804705316),(317,103366241058964),(320,1139534415213011140),(322,1153060604975792276),(331,571987392601571350),(332,2150187984958800258232302042628102),(333,104465886920854),(334,119989097627488584571437060),(337,4612235521359440683085),(347,4501284810151336255514),(358,128655545450658),(360,9335106447525834768546),(361,1139539361270186146),(367,1053946228801650850),(368,1153060604975915181),(370,69825498578976),(383,15089679871965743341574),(386,57180980633648),(388,51682885427238),(393,9798991939),(398,108312768168070),(399,109412279795846),(400,116009349562502),(401,15234908294),(410,11953868503918762827780),(411,11953940561512800755716),(412,11953940565911115702276),(417,116561924391109),(418,125358017413317),(419,125358554316997),(429,12027664488512367419398),(430,12027736546106405347334),(431,12027736550504854511622),(439,122060220784775),(442,963883583378350214),(443,1035941177416278150),(444,8781695141208258961583),(445,1035945575865442438),(457,463904850171043881),(466,1382790499314465536560895249569850169535922217),(467,27915897532174918728401351167548137492),(468,47724955782181062724921902790119454679237436704568343572269547524),(469,15053020595190753755202),(471,112710814679174),(473,119989023840511190087385094),(474,113810326306950),(476,2619734924631008780292),(477,120407396073606),(478,3468379745757710950404),(479,119860593524899),(492,1098995421161300116),(493,130306356609221),(506,69824827482185),(521,48851380450074652261753782491328839686),(525,3837233542096905895941),(528,831924723608170158330560782377),(544,423386199232077857),(550,1126021967399051411),(559,50583239688212),(565,120960574849172),(569,9445872501804441968788),(580,122060220711062),(583,1013428127551529110),(590,423386199232012307),(599,67),(625,1099002018432434324),(668,213861857525859),(680,633901773896676369315980345541),(682,572017632124526614),(686,1062977070777794724),(689,1416241616446957777358985134688689933623803908),(697,727940178971584252433408524294),(699,15089828501747421724676),(703,1071984270166769830),(705,959376683940782227),(708,69825901404230),(712,56631426146377),(733,125359090999464),(738,35062686146509021792321613),(739,2028456384904249913171785786900484),(740,4549522180959663712017986005454338909389996036),(741,3726625148993387438100),(751,13429788191944442740780),(755,130307430383788),(756,138554371571884),(765,13503584176538181550126),(767,16040902862),(768,16040706222),(779,121502545199177),(780,468429892154400841),(781,138001528119390),(797,252563344724350999821138575364),(805,307041169819187842248950251586),(833,2515266401832911423230920765046788),(838,309522188570411273565680205885),(848,636377653827673173427274530994),(852,100616454529047),(853,1107986125593673863),(857,1153060608667254972),(859,120960573808661),(863,122604070346807),(870,1751936540138848260),(871,30240126844950),(872,1769950938648330244),(873,1787965337157812228),(874,140750106255527),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,4280131071041755308100),(880,3350793),(883,3350799),(885,3252501),(887,3318037),(889,3350811),(891,3350817),(893,3219749),(894,3252517),(895,3285285),(897,3350821),(898,544743793241672071908442947636),(900,3252519),(902,3350823),(903,1769972931565568044),(904,12839492374438441771084),(905,1783483730447679532),(906,163425616602537183589726994436),(907,1819512527466643500),(908,1842030525603495980),(911,14352044320389790793794),(912,14499618272979467206722),(913,807167736690847856388574085126),(915,3219773),(917,4575269945379467436078),(918,3350845),(920,468418345805676589),(922,3252549),(923,3285317),(924,3318085),(927,3252551),(928,778601280548268840028927774082572516307469897257003065352),(930,14942340130748496445506),(931,216060880781411),(932,14610298737421724516418),(933,60480052568102),(934,1031445275242807497),(935,1153060607123661005),(937,2535571103424878000936832075251758),(939,4460317839036154660388270801052775187088883762),(943,968391031162069127),(944,15053110685878018850874),(945,8194405478246155261184816139681842),(946,711157259079509459551742843690859223480690297008214581271),(947,9798991979),(948,92368775725096),(950,125354124558436),(951,307042076661112988414421516332),(955,109960961769544),(958,116558031536212),(959,138548264091772),(960,9798991998),(961,117657543163990),(962,100065357119542),(963,126453636186214),(964,123155101302880),(965,8634116662475879710870),(969,98965845491764),(975,68725584339004),(978,139103321890992),(980,14765432986),(982,16980598997),(984,1067478470777864340),(985,40136738152465),(987,37782953658532082641051652),(988,56631627399206),(990,15053034108739421585474),(992,8523427204579471057065),(994,1153060600143388733),(996,3984965149812410720297),(998,59380540940324),(1000,14295728309),(1001,127008023060627),(1003,2150158273491163044391430826016772),(1004,68726255427661),(1006,118210789040294),(1011,8486470663287281696936),(1019,4549522180959663716974581976554782967875518470),(1024,130307430424748),(1035,1491011),(1036,3984965149811403989012),(1044,727940178934492589958258294790),(1047,122060220833975),(1048,4949474988140540958171541778694204),(1050,382843355748802580),(1052,3837377668281373466665),(1053,1040432131183288470),(1054,9335065928322052685958),(1055,139102516601013),(1056,19275956037725488262696618093675855876),(1057,118209782136967),(1058,19275956037725488262696618095085256710),(1059,117571947095157761389420610),(1060,1026937825176993960),(1061,3984965149814021595204),(1062,1228821),(1063,108314177585303),(1065,563005482785480745),(1072,3837242545447534395399),(1080,9335079445721897148584),(1087,6678478040792505843813),(1093,123709353918612),(1098,626471413061253009550160543838),(1102,563013732343971899),(1106,400220582430492951235215441899464352120836),(1108,2109618216711164516482955071258630),(1110,463922444504809545),(1111,463924093772251215),(1112,69827377741886),(1113,69827377741879),(1114,51682885672982),(1115,4612208495363965493316),(1116,69825297276990),(1117,69823140833611887920095368),(1118,16376045746),(1119,3837386676579804168214),(1120,463922444504735766),(1121,69827377766455),(1122,1071984270166614182),(1123,572017629976780822),(1124,69825297047574),(1125,51682885394454),(1126,34088551882774),(1127,47832917008437),(1128,47832447229990),(1129,69827377725500),(1130,140750240579633),(1131,120960574963893),(1132,60480052396080),(1133,172881056573550247822200849275543070580777),(1134,563007134804648013),(1135,74357498236005668642955430),(1136,1040449725517078678),(1137,69827377872990),(1138,30240126828564),(1139,626473226745202394265299959840),(1140,968384434159239314),(1141,572010484829126688),(1142,9003024534998502449353),(1143,15034212557),(1144,69827377872958),(1145,8634107674520226177159),(1146,1026943867390058592),(1147,1112523260997050516),(1148,1053944579265732770),(1149,30240126607365),(1150,990909029768831124),(1151,262470492037476332793191841836),(1152,3837377660034230853670),(1153,722988418703555085364703068164),(1154,1153060609606779061),(1155,9076807008793224913046),(1156,855784545856962695),(1157,108307734503444),(1158,10067533960),(1159,1107989974219931795),(1160,4280113054991763529764),(1161,5192923329947815094563755007525026),(1162,9999908916),(1163,8560316187477995470984),(1164,1053947328648847525),(1165,139100503318676),(1166,1108003719122149526),(1167,4280113056093489889316),(1168,127554691555464),(1169,1153060607928934588),(1170,69825297342526),(1171,116010759012502),(1172,522464290582978580),(1173,69825901346878),(1174,1040442026653720711),(1175,69825968529475),(1176,309520072655079037836261228585),(1177,1044934630963486856),(1178,572008835561480214),(1179,53332488618001),(1180,14429905059),(1181,10134470710),(1182,17181941936),(1183,117111747322004),(1184,247610980067397176060280905734),(1185,1212425),(1186,8560320698775009566884),(1187,887266306565939270),(1188,262468981064678267941168398340),(1189,21103969119813489081924574069359951876),(1190,623995532908949338447685451972),(1191,522450545815232548),(1192,2150183033198643116711202311913476),(1193,37783211994028203464687652),(1194,572010484829143110),(1195,76473561146694288360972484),(1196,9335097462319832735908),(1197,76473634987712128721838227),(1198,1098977826827305021),(1199,34088551882790),(1200,1153049059701104804),(1201,172041),(1202,47832917008434),(1203,572025879938302044),(1204,76473634987712128990462130),(1205,3726683695789549985833),(1206,1026920778988101686),(1207,53332622442513),(1208,454914145604223049),(1209,4280059002999135305748),(1210,1026930674592751688),(1211,8412616116498780954676),(1212,8412616117598292582454),(1214,1098981675453816996),(1215,8634116660276118233255),(1216,105011884277870),(1217,436889300727308296),(1218,936841640957542536),(1219,9003042535651304448173),(1220,1108007568822427798),(1221,4612208495363965493268),(1222,4612172464368527114300),(1223,9335106467317178187921),(1224,3837386668332997222408),(1225,454907547729051716),(1226,454910296977907782),(1227,382843355278901268),(1228,1098977826827509908),(1229,109960827248721),(1230,9335097462319832473764),(1231,69825297104947),(1232,4280081520999218651204),(1233,391851654179504150),(1234,68727664844892),(1235,1108003719927218271),(1236,936845491127328910),(1237,563013731270230067),(1238,963862685744357416),(1239,75566940623001156706558099),(1240,67707446857794294348103816),(1241,16980287698),(1242,1108007568553975958),(1243,563017031415668781),(1244,10067542025),(1245,13490266260),(1246,1031424932129833108),(1247,69827176415279),(1248,9003056068993060806820),(1249,8117526774614976856212),(1250,1013430876867518663),(1251,9003056068993060470893),(1252,1098996520874180756),(1253,35062833733974057470427156),(1254,4058752127208035762198),(1255,5192923331761572817436508843057330),(1256,77380587561805233492656290),(1257,69827176489054),(1258,9076811512392852299974),(1259,8265123243004034801759),(1260,1108009218089869510),(1261,118210789040275),(1262,4280113054993776877613),(1263,9003074083391569952837),(1264,454910297112084500),(1265,495453140528439334),(1266,1031448024021876884),(1267,1107994922022486151),(1268,99515734925349),(1269,16040648878),(1270,990895283725705364),(1271,314470321470415540720478142508),(1272,55313042283370591749333065),(1273,68726255534148),(1274,68727664844860),(1275,118210252169382),(1276,563007134804615245),(1277,69827377684535),(1278,1153050159749660834),(1279,554003234286264390),(1280,1153060607928934601),(1281,8560329705973257527462),(1282,9076870067985173766183),(1283,9076838540034976899143),(1284,83021651173426),(1285,105011884302430),(1286,4612208493165546078244),(1287,138552827412575),(1288,8560329705973257527465),(1289,117111142907997),(1290,12617949348),(1291,468414497984487432),(1292,1026941672594849844),(1293,140750240473255),(1294,1040435979809603759),(1295,563007134804353069),(1296,3837386685925653004295),(1297,8275537592843072004576358370549826),(1298,69827377684542),(1299,103366240018453),(1300,126457260343401),(1301,1035944471051493460),(1302,463918595878494230),(1303,9076843046387410083975),(1304,117112082825397),(1305,649855940319078408425519405348397537324635987579183890438),(1306,69827377815646),(1307,609138439011874827515152629926),(1308,846778996742291630),(1309,69824827531286),(1310,124806717800596),(1311,8781690634858913120422),(1312,140753528930479),(1313,1159778963275878535142117317764359790344159238),(1314,8523422693281852891271),(1315,1013430327111630998),(1316,3837283095438514528273),(1317,59378527240209),(1318,1044949476249747601),(1319,105011884302423),(1320,1040432131183132807),(1321,79173293318185),(1322,1108016912255041711),(1323,1107986125795221654),(1324,1040435979809628310),(1325,109407715909714),(1326,8560329696077853819015),(1327,100615380787239),(1328,77380587633871626778149068),(1329,604186074354943536044875022504),(1330,32989040254996),(1331,126459138875433),(1332,626471412470813050467133530206),(1333,954842291477291049),(1334,792725353370058887),(1335,900799095143538729),(1336,99512111259733),(1337,454893802491289620),(1338,9076838540037124833391),(1339,123314344747336099095494722),(1340,9261364533069014925476),(1341,9298185943824139460677),(1342,963869838073323654),(1343,69824827285557),(1344,3837386693623106936873),(1345,1139534415078768836),(1346,959359089606967336),(1347,8486403092793753395252),(1348,119989355976491107170304004),(1349,14942340133497879494722),(1350,1035926878865449012),(1351,1026930674659663941),(1352,125356406022196),(1353,15301853289),(1354,125356540239926),(1355,15302459497),(1356,138553766936681),(1357,125358553505876),(1358,959382732328419462),(1359,15302295669),(1360,100616589467688),(1361,51682885673015),(1362,100617394774068),(1363,454896551270432809),(1364,9445786911418470383761),(1365,140749770719407),(1366,9445872510600803426485),(1367,40545916528959928319303275651009159238),(1368,14315051745353585434628),(1369,144294679154210597108698960016868626284550),(1370,4612172464368527310884),(1371,468427692459982856),(1372,4612154448320481894468),(1373,8634058124478226407589),(1374,2150190453584585897409895756611588),(1375,1153060608130326709),(1376,9039976579837755703462),(1377,12617908287),(1378,69822679760918),(1379,69825498669118),(1380,15053020599039849799746),(1381,495453140394049613),(1382,463926291520200745),(1383,53332421550112),(1384,9445872501804106219668),(1385,7383104138108248221198556644909097),(1386,522468140417458196),(1387,34088551628819),(1388,675603721484910660),(1389,522470889196527684),(1390,572010485097603104),(1391,5963285945831363328468749115490310),(1393,617050326775963684),(1394,9445872510600199241915),(1395,125356205211813),(1396,3837386691973973729321),(1397,69826371133495),(1398,125908377215123),(1399,1139527817807634633),(1400,5132053810960900509426757543903312),(1401,69822679752751),(1402,247725470047715335),(1403,119860593524862),(1404,1071983720276615337),(1406,69827176415291),(1407,8523620411),(1408,7181500496),(1409,50583374045204),(1410,36876517584270787801923605),(1411,572016533284118608),(1412,69822679662614),(1413,31435871794148946349441060),(1414,13490266262),(1415,563003285440167968),(1416,138546250604604),(1417,69827377799228),(1418,1747430194417139756),(1419,37783211994021603106471980),(1420,138553499025584),(1421,4612154448320481894436),(1422,53331616145440),(1423,2150158270771006118243477641134124),(1424,123314935128719799530176562),(1425,68727262240860),(1426,4501528025423478743095),(1427,69827176046639),(1428,14647174191377277050886),(1429,69825296998447),(1430,35062833733974056664997893),(1431,1040453574143418569),(1432,25390246441303524251942918),(1433,1098981675453816980),(1434,522476387627212836),(1435,4501528025423478759483),(1436,247725470584791078),(1437,4501528028173533069362),(1438,40878466961410820634091620507504132230),(1439,563013731270139949),(1441,37783211994028203464949828),(1442,2576175541549289389421073097367607),(1443,4280099517803394138117),(1444,247610980104290664207699984388),(1445,4280131071041889673252),(1446,463901001544704022),(1447,3837386691975785865248),(1448,4280131071041889673284),(1449,1182067456647239044499895981469228862462279684),(1450,139100503318692),(1451,4280113054993441464356),(1452,572025878663061566),(1453,8523702366),(1454,69825297104955),(1456,9076870067985376272585),(1457,9003002018100078477460),(1458,37783211976012153473048612),(1459,454892702778294292),(1460,4612235521360849674285),(1461,2150190453584401461496005454520324),(1462,3837359659931050491912),(1463,3837107435808439205893),(1464,1026940575633997924),(1465,1040449725718405270),(1466,69827377766462),(1468,69827176439870),(1469,9003002017000365523125),(1470,1031445275377049801),(1471,105011884277854),(1472,33539064520742),(1473,116554742882388),(1474,69826370846779),(1475,70730204196258027646017698),(1476,2150187984959095415146879673450502),(1478,981902380337037398),(1479,309521886080652391837457596442),(1480,968389382095954055),(1481,7859249836836194402440),(1482,752158315127275528),(1484,14295687349),(1485,8560329699926614810760),(1486,9003038045797384519828),(1487,69521499588933697965695072),(1488,138546787393631),(1490,122408425186410819356295234),(1491,119688342092277903713206338),(1492,121502545199136),(1493,1008921229187940551),(1494,134153036538019),(1495,36876517584269138131869719),(1496,12148048020),(1497,604181237950603219490953248902),(1498,5132058769975424581210929393451142),(1499,609136625549358428175966994566),(1501,76473782561661418051313829),(1502,7674750867053080666247),(1503,1040453574143000726),(1504,990904630581035153),(1505,906210194015744717419274641447),(1506,16040730798),(1507,4612154448320548937801),(1508,117110136520868),(1509,12027664488512367419431),(1510,14429642878),(1511,468430992672694351),(1512,896324634722041929),(1513,553999385324347465),(1514,1652879341253935148),(1515,134153036538034),(1516,1153045214564835529),(1517,905323042179301416),(1518,1139534412930891924),(1519,1139534415078654100),(1520,77380587498732848007151760),(1521,563007134804508732),(1522,4612154448319676489788),(1523,14429905044),(1524,1031424932129874068),(1525,609136323133309965396133789758),(1526,423386197419933718),(1527,1108007568553951415),(1529,125355600715816),(1530,83019436843090),(1531,53332622778400),(1533,486445940870610961),(1534,950370033166598281),(1535,815249950120132648),(1536,1035950523265114246),(1537,15089819494550180372486),(1538,9297915687712309362728),(1539,468430992672546863),(1541,1212551),(1542,47832447107091),(1543,936845491127328904),(1544,666607517950468178),(1545,76473782561666368001245357),(1546,69826236964912),(1548,104466222522513),(1549,69825498521632),(1550,53332488675408),(1551,959370086871089300),(1552,53332622934089),(1553,92368977051688),(1554,1108003720128938134),(1555,31435871794169839217975337),(1556,69825297277007),(1557,140753394712749),(1558,134154714497220),(1559,16376062133),(1560,13503584176538181550119),(1561,2435204416456364179460),(1562,35062833733974059618172948),(1563,522476937315917860),(1564,522469789684899860),(1566,9445786911418336108692),(1567,9335097462319832506541),(1568,1108001519562055830),(1569,981901280825409620),(1570,4501528025423478710325),(1571,14429888659),(1572,6510329873),(1573,14362091615),(1574,67103500524395383366008980),(1575,1212439),(1576,563013732008763428),(1577,8560329674634894049415),(1578,116558232862804),(1579,16040706225),(1580,1031427680908943508),(1581,69825498636355),(1582,8560320690527531335848),(1583,4280086022948169146423),(1584,1013430876867518665),(1585,3837161484502867968005),(1586,21763099804354644795244548),(1587,125906632220841),(1588,13490110599),(1589,1040449725517054102),(1590,1040435979809603750),(1591,16980476129),(1592,7933032307332180639879),(1593,110512261218452),(1594,6752256010987735302238),(1595,1107986124788383891),(1596,9076870068535266394151),(1597,1031441426750709908),(1598,13490380935),(1600,1139548160517644476),(1601,1139534415078768788),(1602,51682885672981),(1603,1153045214564835473),(1604,1108003719927685270),(1605,1031445275242733716),(1606,92918800089233),(1607,1013427027905642644),(1608,1108007568553951367),(1609,130307430326444),(1610,563013732344225877),(1611,562982942461566996),(1612,671100120179580978),(1613,1139528917520589001),(1614,16980304085),(1615,589329584920792348176835461254),(1616,8523538487),(1617,2576128490155799620174094440783916),(1618,14295416968),(1619,139103322226908),(1620,1040457421293019305),(1621,110510986133639),(1622,1013431976714674377),(1623,5018036857288994250837),(1624,69827377815614),(1625,1031445275242733749),(1626,1035941177416278183),(1627,1745077),(1628,8634089656273023344775),(1629,1393962651979177473847603705964290427169423366),(1630,9003056070092773687460),(1631,4612235521359775965229),(1632,53332622778385),(1633,1044935730676441223),(1634,4612208486565254938669),(1635,391858251249369095),(1636,12027736547755672788998),(1637,16980287635),(1638,981897982155816976),(1639,1107989974488637606),(1640,26296571794562482562048004),(1641,16980041909),(1642,1108003719927611575),(1643,5192923331761572794916313897599148),(1644,170160459477453228790756673432216603361286),(1645,1031442526463664276),(1646,4021858626415561875526),(1647,122604070322279),(1649,572025879535558743),(1650,563003286044188745),(1651,3579091739247060246597),(1652,4501528025424082935858),(1653,53332421533776),(1654,57179973738535),(1655,100616656552071),(1656,563005484463202345),(1657,2515291169097210980392989583048770),(1658,122060220211335),(1659,157908632631880289472034510006674132418596),(1660,1040455223679312073),(1661,2251609940426824538008949281472556),(1662,69826371084375),(1663,572025879938302012),(1664,8302034746641488691220),(1665,2576128491667288936085707345477676),(1666,53332622811168),(1667,10597091255186772397815503801025967503148503646252),(1668,252559716987521837668862312452),(1669,12876304794493026664514),(1670,123160269398222),(1671,262463237744553761983627837444),(1672,5476483349289677751891024563798022),(1673,74357719601440899416244374),(1674,9076870067985376010409),(1675,8412679160296561352741),(1676,792726454291169425),(1677,2150158272886700134584118252052486),(1678,572010485164728393),(1679,19275834343267866352692088810019897350),(1680,262460819745340580137078677510),(1681,572017631654699070),(1682,495453140125556784),(1683,11342626951),(1684,1008926177124515936),(1685,262470492037476332790507159556),(1686,3837359664329499680836),(1687,4058752127205888040982),(1688,572013781216305199),(1689,122060220588179),(1690,4280099517803394310164),(1691,118211661512887),(1692,262472305979671137239970709570),(1693,21104029996757394931255398484823957557),(1694,572024230133956687),(1695,32644723754748930249170997),(1696,572004986935435337),(1697,2028486098790218399601680219283477),(1698,8560329705974398263431),(1699,2435204417556077133828),(1701,119687567288493311217205314),(1702,17614096571487847391846150224063021060),(1704,269902968825080357342314709038),(1705,486445939528638512),(1706,1745046),(1707,31435797935129352399659049),(1708,51683221233749),(1709,963883583378350217),(1710,9003074083391570214949),(1711,1744919),(1712,117102149558322),(1713,1228947),(1714,9003074083391569174565),(1715,1204360),(1716,69825498677328),(1717,851244104804614164),(1718,522450546083668004),(1719,572024229798355023),(1721,463926292795170823),(1722,1013431976714641553),(1723,17613609726801645310645872814238875652),(1726,563013732344258651),(1727,563013732343963701),(1728,14610393324560650289196),(1729,2150158270771006118243477641109550),(1730,60480119504941),(1731,1010192321428087877940015546413),(1732,495453139857178701),(1735,262474118076930293647676858374),(1736,495455339618738253),(1737,4612235521360984342605),(1738,468426593351049284),(1739,1393962651979258630728558080276634832304717868),(1740,554003234286264358),(1741,4685968447862754492454),(1742,572014334193680422),(1743,287220829678269266493870317609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518309,get4 s2518309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb543348b331059 0x205444c80d11023 0x12bc3a08aa312f7 0x1d061d284b90792) (w 0x37c1f788e312f5 0x741c0894112a2 0x12bc1d284b90e82 0x194422d845d0792)) (q (w 0x22d421b847f0066 0x91c45e43a5874e 0x203c44986290cd2 0xe943a0c5c30b82) (w 0xe9621b8651074e 0xe9e1ab817111fd 0x20b2570cb290e25 0xab43144afb99a6))) (q (q (w 0xe043b283a89653 0x10dc456832d0696 0x106a1d4c0330792 0x15dc53b441b803a) (w 0x12cc2dd45778066 0x7cc44a47658a7a 0xa7c183878b0c66 0x2034691867105ce)) (q (w 0x1ff42bb88af07de 0x12cc21b847f01b2 0x12c25e881305ba 0x22d425787651546) (w 0x12cc29e83331432 0x11fc01985c68aef 0xa623b2c4af0b8f 0xb9c36383ef0ada)))) (q (q (q (w 0x6940d08227060e 0xb543b2801d0046 0x1d9623f8033095e 0x89c18382e711b5) (w 0x171c00e8023034a 0x12bc3b2881305ba 0x2a8c617882c8b8f 0x205425985bb0cd2)) (q (w 0x19442bb83a90b8e 0x10dc23f88b5095e 0xea625e84b50792 0x52459a89410341) (w 0x2a441382830516 0x334c06882e3048e 0x203c45186290cca 0x12f41d485c30b82))) (q (q (w 0x11fc1e48033074a 0x194445a845b08ba 0x24aa145c4af086e 0x16021d2cd9d14be) (w 0x186c18543a9831e 0x2dfc14f45778d62 0x77a2e3c6350cea 0xa8417c82fb0286)) (q (w 0x184230dc04b053e 0x2dba3b2c3ef15a6 0x7c0d248db8032 0x17043144a198032) (w 0x19a45994ad38b86 0x2d0616a882b0b76 0x2d7e1f383ef0c15 0x2dbe3288049195d))))) (q (q (q (q (w 0x20843648bad0509 0x2dde48d82d70cca 0xee25bfc2290e25 0x22d422c847f0042) (w 0xa2c25784370ca2 0x52c0f2826c8773 0x2bf633f8afc9717 0x2e5e5c58b2b0e25)) (q (w 0x1b141f7867d0755 0x27744a04ba38d8e 0x9cc13681a50c4a 0x2e8c17a87130296) (w 0x11741e48afd172e 0x1b6c369865108b6 0x22d421b847f0066 0x3745ad8b97895e))) (q (q (w 0xbac4924bb9916a 0x52c5a485631566 0x92406f88e502a2 0xf2445a847f0066) (w 0x10dc328845b08ba 0x1c244e9882897e3 0x92c0f282030e26 0x9b40d281a10c42)) (q (w 0x53c00e88e504e6 0xcc328845d1772 0x2d6c45a843708fe 0xbd42fa86c69773) (w 0x7b41644bf98e26 0x267a604c54d1072 0xb24389826f05ea 0x8c42094c178e52)))) (q (q (q (w 0xf3c6c84413837e 0x305c2098cfd098a 0x2acc6a1813a8827 0x2fc21b832b064e) (w 0x182630481a48277 0x2fc260bcc850515 0x2e5a5f8c8e5029e 0x31fe45a8c3b81ba)) (q (w 0xd5c2b68cfd0755 0x3ec02488290342 0x1f1441c4caf8662 0x54465784590f92) (w 0x1f1636484370ca2 0xf0c1e58b070c75 0x194409d83370742 0x300c39d80bf0182))) (q (q (w 0x52c57e8bf88277 0x2fc0608b5b0da6 0x22d421b847f0066 0xe041a8882897f3) (w 0xcdc1d0894a995f 0x1cec09d8621195e 0x1b443838b5b0f8a 0x2f460180bf0182)) (q (w 0x36421b847f0066 0x2bf4209413b916a 0x2d6c5fc813b08b2 0x1d7436986890ca2) (w 0x30436887071806 0x22d421b847f0066 0x4ee2578bb9017e 0x158a209c2eb16b9)))))) (q (q (q (q (q (w 0x4ea2b1c2490296 0x2e5a09dcc171546 0x5441998273049a 0x1f16328843708ba) (w 0x222445a814f1875 0x68452f899e9297 0x252c139824d1282 0x36425788210f8a)) (q (w 0x222445a847f0066 0x194422d845d0792 0x22242578bf1086e 0x297e62788b49297) (w 0x158a4a5cc851295 0x4ec4a5456382a2 0x238c451413b982e 0x238c164494b8b7e))) (q (q (w 0x1c2439288290ada 0x80c5c587130dae 0x9b40d081a50496 0xcc0a7801d04e6) (w 0x194422e88b508fe 0x252c63f8bb9886e 0x252e45a80d9109a 0x22c416282f10e25)) (q (w 0x305c551894a97f3 0x1c24414413b8276 0x252e0d08713074e 0x2e8c1f381230a45) (w 0x2bf4118894a9877 0x116456d8b2b0976 0x64010801f1432 0xcc5ad84af077a)))) (q (q (q (w 0x22d421b865108fe 0x32162578d4698ff 0x2e8c33f82310e31 0x2cac14684bb0d8a) (w 0x7c50c81a108b2 0x31fc1de80190042 0x11fc45a84af0516 0x4ec3288b5b086e)) (q (w 0x22bc456895098ff 0x19fc15386c499c3 0x29dc39682c89a93 0x352425e8b5b1a9f) (w 0x35c41a586829ae3 0x2e5c12682711a92 0x11fc257814f0296 0x12f43e284bb08ba))) (q (q (w 0x19445ad843708b6 0x9345dc8b968d07 0x19445ad868304e6 0x12ec61d8a768d07) (w 0xf0c5d147c596b6 0x148428f8b978246 0x1a0c60187c508b2 0x11fc0198b5b095e)) (q (w 0x1a0e45a84370ca2 0xb245dcc1e5033d 0x347431d4c3b851a 0x1b1c5d183ef0976) (w 0x9bc5fc8c3b0726 0x1b4c39484130ac6 0x37c5f880c11806 0x12bc63f86830492))))) (q (q (q (q (w 0x194423f803316b6 0x4ee09d88b5086e 0x183a341cb411025 0x1c4c11581a3041e) (w 0x12e431485df0496 0x2acc1bf81370932 0x25045a4877106a2 0x52c36d86d30db2)) (q (w 0x12bc21b814f02a2 0x1a4c164460f8792 0x32bc5a4881913ba 0x1b4c36887290e0e) (w 0xcc22d845d0792 0x9b445a843708fe 0x1944139824b0c4a 0x1c9425c82c89683))) (q (q (w 0x2e2c10186d71296 0x2d0400e81a1034a 0x183c139826d0496 0x116c22e83c9095e) (w 0x10dc23f80330ca2 0xd2c19b460f916a 0x1d643ad871f0e6e 0x4da392c3c9098a)) (q (w 0xd2c1a887378e8a 0x1ccc1ab85388eb7 0x18a43ad833712a2 0x2d061e487250d1e) (w 0xd2c3ad87450ec5 0x2fc609b86288ec7 0x229c45a80dd0c1d 0x1c4a307c13b0516)))) (q (q (q (w 0x177a5fcc2310456 0x12e43a44c3b879e 0x8bc5bf4c7f8982 0x2dfe09a8d10845f) (w 0x6825b7cb6f0349 0x1c4c117820318ca 0x35b26b8c4af0da6 0x2cec0c04d6d8586)) (q (w 0x20a259dc1c5055a 0xe843884d7998ca 0xe340298b7e8e23 0x13140e282b3078a) (w 0x1d7424c8761056a 0x82c106812e9af7 0x81c102812e9b17 0x34426c6cd8b033e))) (q (q (w 0x41a688cd8d05ee 0x14c09a8d110936 0x18a412582691052 0xd446a18c7f1af6) (w 0x300c21b847f0696 0x1bd437886e50e5e 0x30436887070da6 0x35ee22b88a7095e)) (q (w 0x81c1028135025d 0x10843054207845e 0x126431485670c1a 0x1c4431d84c50bbe) (w 0x2426c8c4af0066 0x319403b82150246 0x81c03bc4af0346 0x1c4c08386290ace))))))) (q (q (q (q (q (q (w 0x1bd43788761157a 0x368625780330da6 0x23e09a8121011d 0xad4159823516fd) (w 0x182a6d1c1c50c52 0x36843098da30ace 0xf441e783c50acf 0x52c1348d910746)) (q (w 0x1bd437287710eaa 0x1d74388863b0da6 0x1d5605084af0066 0x12bc55e8d71033d) (w 0x22e04586109b23 0x22c09780850c21 0x6940cf8c650ada 0x4d46884085895e))) (q (q (w 0xbdc042808b845e 0x1cbc1258d91037e 0x229c36986f50dca 0x4ba042c4af0c76) (w 0x224041822f054e 0x22a42b58c65033e 0x126c042826f0c52 0x229c36984c50932)) (q (w 0x21625787110c76 0x41c6c8808b03dd 0x1b94397824b04ce 0x12bc36986f50de2) (w 0x15ac0cf408b914e 0xb243b081e50c52 0x224041812e83df 0x15ac632819f0107)))) (q (q (q (w 0xa9c15586291152 0x9bc0f782f7855a 0xe8c1e883cf0116 0x1c4431d8755010a) (w 0x28436987290eba 0x21645384af0066 0x664047c08f1b15 0x12bc36986f500ee)) (q (w 0x81409a8b5280ef 0x41c3898077045e 0x9a403586290cf6 0x1bd437886e30296) (w 0x1de25780a10da6 0x229c369822f034d 0x1b44383882918ca 0x22d421b847f0066))) (q (q (w 0x4dc03b8d6d095e 0x31fc1f383ef06ae 0x35ec04284c10972 0x30436c86d31806) (w 0x229c01984af0142 0x22d421b865108fe 0x81c04781a280ef 0x18a425086810e26)) (q (w 0x2acc0a5826900d6 0xdfc6a18327195e 0x1bd437184370702 0x30436887070da6) (w 0x1ae25780a10066 0x9a4135869f0acd 0x1b4c37a86e50296 0x28425780330c76))))) (q (q (q (q (w 0x364416281ee810b 0xbdc25786d30e52 0x18ec042808b04de 0xe8c1e183cb079a) (w 0x11640358b490742 0xcc0608c0300ee 0x11fc45384af0142 0x1ae45a84370ca2)) (q (w 0x126c0e282a716fd 0x2d5c2628c0900a6 0x25c46ab8c7f1052 0x10dc1a583510656) (w 0x1ca437a86e5095e 0x1a4c388407782a2 0x1f2454088390c76 0x300c3ae80c108ae))) (q (q (w 0x31941178b6e810b 0x1dc04281511052 0x1d743688707114e 0x1ac06086d31806) (w 0x28423f80330276 0x10dc257860f116a 0x79c5b7408b8ca2 0x2140a887cd1b22)) (q (w 0x1b4438388a700ee 0x3043698c030eba 0x11fc019813b00d6 0x12bc30788b50142) (w 0x2160458651086e 0x24040d0808318c9 0x9bc59d82a70556 0x54403b80850496)))) (q (q (q (w 0x1d7438388a700d6 0x30460186d30da2 0x183c050813b095e 0x10dc328847f0066) (w 0x173c596406b916a 0x5ac259870512f6 0x8400f81a108b2 0x183c09d83bd0032)) (q (w 0x22d421b865101b2 0x6641c6406b80d6 0x20e108821480ef 0x21624c82ad0ec1) (w 0x22e060814f11c9 0x18a2047c3cb0d3d 0x1aa0d3c28f0566 0x339c22c406b9546))) (q (q (w 0x1d8c594827083df 0x10dc3ad8ab3049a 0x12ec53b8c0308ba 0x7bc1a58437096a) (w 0xcc2578651114e 0x81e21b88b508fe 0x194410384bd03dd 0x318a0f7c43708fe)) (q (w 0x4da103cb491282 0xab4569862919c2 0x1ce40a5872d0592 0xcdc13882730e76) (w 0x252a001c003049a 0x6841258203114e 0x53c0458b8b04e6 0xc5a48941040e)))))) (q (q (q (q (q (w 0xcc257865108ae 0x7bc45a843708fe 0x602001c4bb096a 0x9a4083819f1b1a) (w 0xacc09742078496 0x81c3148761056a 0x9a40e28756840f 0x31940d181a50302)) (q (w 0x2c10381230266 0x1b4438386d30de2 0x4dc07284af0142 0x1b6445783ef07e2) (w 0x12bc23f80330142 0x9a41178d788017 0x1b4438386d30496 0x30ec3054207895e))) (q (q (w 0x81c31487610386 0x28436c81370ee2 0xacc6cf41c3895e 0x9243148761010a) (w 0xfbc00581370386 0x229c53b88af07ce 0x2840608c030db2 0x194425a800308ba)) (q (w 0x10dc23f8033095e 0x147a001c1ef116a 0x2840608b490786 0x1944001845b08b2) (w 0x10dc23f8033095e 0x4ec03581ef116a 0xf9c1e185c88007 0x2c8c28f80c11806)))) (q (q (q (w 0xc25e845b08b2 0x22d423f803303de 0x4ec25784370ca2 0x2bec40a400380d6) (w 0x2f445a80e50d06 0x12f425980030516 0xee2005c13b00d6 0x33b2001c00b0006)) (q (w 0x35c43a189011992 0x1b6c36c8d910e2e 0xcac0f6824d0496 0x2064139826d0666) (w 0x54459a84af08ba 0x394414400b8ca2 0xd2c308823518ca 0x29dc54083e707de))) (q (q (w 0x1b443838c0308ae 0x2c06080bf095e 0x10dc23f88b50066 0x2160a88651166a) (w 0x332463286090f99 0x2144b8851f083e 0x1d0c05f80c102a2 0x1ac001800b1806)) (q (w 0x10dc23f8033095e 0x2aca001cc17116a 0x300a005c32706a6 0x2c1d5848301c6) (w 0x140405f8437064e 0xb4430406b8a0e 0x300c042c0e30906 0x10dc28385010756))))) (q (q (q (q (w 0x70e07184828277 0x14b20f7c6c9111d 0x7bc275888f09be 0x142400184f71156) (w 0x93436d42078006 0x206413983330f7a 0x141c0a8845b08ba 0x2aa108c4af086e)) (q (w 0x5d431d40ab81be 0x141c03584830526 0x2fc124843701ca 0x5d435e8b20842b) (w 0x229a117c2930522 0x141c1d5428b8a12 0x93436d828b0557 0x6641c5428b895e))) (q (q (w 0x1cec09e83370aea 0x120c28387d6855b 0xa2c56982711682 0x30e422d84c1097a) (w 0x194421b84af08ba 0x5bc11581a28517 0x5be4a888ff009a 0x2fe2159c6891621)) (q (w 0xe2c0d183370e6a 0xfa424180290062 0x994159816f07da 0x2140a584af0496) (w 0xcdc39c81368567 0xa4018838b0aea 0x18a424183e907e6 0xb0c3478b4102de)))) (q (q (q (w 0x52c1598ad304e2 0x130425e828b010a 0x12bc22e8c3908b6 0x23c20b7c651086e) (w 0xa2e2df88a71586 0x80c145894b1465 0x92c16082c5044e 0x9b40d081a50c4a)) (q (w 0x40a7801d04e6 0x117461c84c102de 0x10dc257865108b6 0x16f41e5813a82df) (w 0x99c31084570d3a 0x4ea101c4af04d2 0x2c44145c4c1095e 0x9a4133820308b2))) (q (q (w 0x5bc21b86890ca2 0x2b4c257806a8407 0x9ac34f4269886e 0x83409280908567) (w 0xd740cf80550906 0x1c5c6c88d711052 0xacc13782c3058a 0x1c1c36686df0db2)) (q (w 0xf2c1e684af0da2 0x9a419b83a10786 0x12bc601873b0e86 0x80c56980bf0182) (w 0x5bc22b8651086e 0x30403589508123 0x18a433d8bf8841b 0xcdc39987350a72)))))))) (q (q (q (q (q (q (q (w 0xc41c581a30aea 0xfa41f984830052 0x304257820d07da 0x1e7c047843715a6) (w 0x115c048808504d6 0x5bc32884370406 0xaaa047c003040e 0x4b2048c4af1806)) (q (w 0x41c1148205026a 0x4e4314867b11fe 0xd41ac802f0346 0x1bcc0718483005a) (w 0x2b4c25783ab0dee 0x10dc56984af18fe 0x130424a84bd0ca2 0xa2c0a580910a0e))) (q (q (w 0x23c22c84950982 0x5bc05f820315a6 0x10dc10380030ca2 0x21409d8210805f) (w 0xbc0a888dd166a 0xc25784370ca2 0x1b6c156402f840e 0x1f5c06f83e907e6)) (q (w 0x1a3c5a086290906 0x30e413884bd0982 0x22c22d845d11ca 0x924663865115a6) (w 0x141c63f408f886e 0x1b4c3288ad30277 0x924663808f017e 0x5be04584af086e)))) (q (q (q (w 0x23c0b7821508b1 0x22c1038003095e 0x924663865115a6 0x257a047c02f086e) (w 0x1c5c0b68901040a 0x2fc16182c50db2 0x23c0a888e504de 0x9240458ad3198e)) (q (w 0x10dc3288207005e 0xe04452402f895e 0x1e22047c483145a 0x17b45f8416f81da) (w 0xd4c0e142038d72 0xcdc39c87008387 0xa4018838b1206 0x41f683e90906))) (q (q (w 0x240c0188482841b 0x25443808353009a 0x836000820d0e8a 0x84628085071a56) (w 0x284380870b011d 0x844545820d12a2 0x23e28085070042 0x21210acb771029)) (q (w 0x29438a89bd0292 0x12bc0e48ad31126 0x18f42ac41c9817a 0x141c453864a8453) (w 0x11741e48c390a12 0x9a621b865108b6 0x9a2145c0df15ad 0x2c31d4269895e))))) (q (q (q (q (w 0x137c65342ab8042 0x1f7c14242ad9012 0x2f428482ad03de 0x11d450784eb04d2) (w 0xace2f18164855b 0x77a15ac5cd1ab9 0x12c3c541df8096 0xb4e02582d285ef)) (q (w 0x253216fc04b05bd 0x12c16643378096 0xe0602589fc859b 0xb421d0c04b1231) (w 0x12c4e842d18096 0xee60258aa88747 0x421dec04b1225 0x12c00a40118096))) (q (q (w 0xf360258b86802b 0x30f21e8c04b11e5 0x12c4c743f18096 0x126e02588f88933) (w 0x2aea250c04b1971 0x12c4bf44c58096 0x69e12781a68097 0x159e60688db0185)) (q (w 0x6fc59f81e915bd 0x1d0c393870d058e 0x351c241835d0e7a 0x7ac0ad45c9895e) (w 0x65427b800282b7 0x5be074816e8c13 0x72640781c9104d 0x120c01880291205)))) (q (q (q (w 0x1c0437780c28c1f 0x120c01680351206 0x1a7a31dc00701c6 0x1d1c314867b0b92) (w 0xaac1ae80a50e7a 0xf2c31d8c850906 0x141c280808f064e 0x10dc22b80210392)) (q (w 0x81c00184af0ca2 0x183a047c195005e 0x1bb438f86ff07da 0x406181c90dd2) (w 0x184a0e4c4af000e 0xaae30585fb0456 0x18a414c868b0706 0x351c45280a50906))) (q (q (w 0x229c3a287791866 0x7c4144383895e 0x1c2409c83830032 0x141c4538c7f0dfa) (w 0x125426081c90a12 0x10dc103808f08b2 0xc257802f0ca2 0x56c0cf408f832a)) (q (w 0x1c5c118861082b7 0xdfc618816d05d2 0x25443bc8c0d0516 0x842578a8b0422) (w 0xbc28085070a12 0x39424181950006 0x25720e4c437011e 0x224c34e82470cd2)))))) (q (q (q (q (q (w 0x16f42e1880f15a6 0xf2c1e18930840f 0x182415682070392 0xbc05e84570006) (w 0x72621b8651032a 0x1a2c38b82310c19 0x294145862905d2 0x84633d8b24840f)) (q (w 0x30a1bfc2311431 0x84438b837f040e 0x1de42b38c3102da 0x31fc54586eb0272) (w 0x142428382ad0982 0x116430484af005e 0x194421b808f0392 0x22f2047c1950006))) (q (q (w 0x1d0404741c98cd2 0x6540178651086e 0x20544088898811f 0x654001802f0a12) (w 0x236c6194207817a 0x81c0ba8c0d1442 0x23c0ca84af005e 0x81e25e8b02811f)) (q (w 0x25ea156c669185d 0xc1a1bfc195005e 0x4a41454383844e 0xa62055c2510156) (w 0x10dc106800b1486 0x654257802f0006 0x141c24180ab114e 0xc61c845d01ca)))) (q (q (q (w 0xdfc22d84c1032a 0x2ae04784370ca2 0xc05584f704d1 0xc284808f032a) (w 0x38c6a3408f832a 0x27a434f40ab895e 0xb1a094c5cf156a 0x2c2c47f420d93ba)) (q (w 0xe9c5854251874e 0xfb4128829884d3 0x17740428d470906 0x1a6434f867b0a8a) (w 0x12bc01780030f3e 0xccc4b888dd032a 0x23c328843708b2 0x18a433d820c84a3))) (q (q (w 0x1c05282990a6e 0x1bac39684830186 0x12bc3a483ab0156 0x18a40528c328157) (w 0x35f42a2853f010a 0x2aa052c4af093e 0xbc12880a50a0e 0x25c446e81950006)) (q (w 0x194421b84590666 0x23a052cb03011e 0x2ae052845717c6 0x1e609a80790259) (w 0x68c043808d0259 0x2cec03c8a4900a6 0x1bdc16381c5054e 0xa64373870d0e5a))))) (q (q (q (q (w 0x28c24183ed0fee 0x12bc21b80070142 0x18942608003092a 0x15340a685470a6e) (w 0x29425e84570d26 0x23c3288195005e 0x1ba4283871e80f3 0x1a4c59680790186)) (q (w 0x125425786510156 0xbc04784c10006 0x23c203cc0a5032a 0x2c9c0cf820f0416) (w 0x9a438b40878cee 0x1a2c2ee862904a6 0x278a046c5370a92 0x2272051c1710be2))) (q (q (w 0x28c47f867b166e 0x14dc046814d0a8a 0x1d1406e84830532 0x28e0038495095e) (w 0x28a055c6d71629 0xcac26080030a0e 0x29421b807908ba 0x28e0478651032a)) (q (w 0x120c0e984210555 0x35cc04280e30a8a 0x1cfc36987790ea2 0x10dc3a487450e3e) (w 0x23c1958333095e 0xc24a80a30a0e 0x10dc03c845d0982 0x19440ca80a5097a)))) (q (q (q (w 0x1a5c2a2808c8147 0x94c054820d0906 0x67a046c5370c52 0x20a40c08055046a) (w 0x2a43148543010e 0x1c04682990906 0x15625787450cee 0x18a434b82a904a9)) (q (w 0x1b6c04285430a8a 0x1c34370872d00aa 0x28c28286771446 0x1e422e83330656) (w 0x10dc05284950982 0x12bc01780030ca2 0x2cd202ac08f032a 0x34416a827b0292))) (q (q (w 0x194402a8079901e 0x1560478195005e 0x23fa043c5010531 0x5345b2408d85d2) (w 0xfb414c832b011a 0xa2c241816d02ea 0x10dc00380df181a 0x15446e84af0ca2)) (q (w 0x6540018495011e 0x2a6369813a8147 0xc2578437010a 0xccc05280a3032a) (w 0x12bc054412d811e 0x29405181950006 0x232054c08f0666 0x120c14a83ed05de))))))) (q (q (q (q (q (q (w 0x53405480e702e6 0x23742578437025a 0x29424a808f00aa 0x2592054c1950006) (w 0x15446e84af011a 0x236c0b68507011e 0x2142ee86251866 0x12bc017854d0a96)) (q (w 0x28c0ca8003092a 0x10dc054845d014a 0x4b6328808f00aa 0x30c24188470dd1) (w 0x1174096801f19a2 0x29424a80a30152 0xbc0018651086e 0x15446e8195095e))) (q (q (w 0xbc3288079011e 0x22aa02ac08f032a 0x2f427b8509042a 0xbc328843708b6) (w 0x1e602a81950006 0x120c0ba83ed010d 0x10dc00380df181a 0x2eb41d14007895e)) (q (w 0x1d22043c2d70cca 0xcc425785070a02 0x814280808c8147 0xa540a683ed03a6) (w 0x5cc0428d730906 0x28c39f86d301ce 0xcc42578333000e 0x10dc328897108b2)))) (q (q (q (w 0x6540018079011e 0x14f443888aa800f 0x12cc304888f011e 0x1e60ca8055000e) (w 0x13ac03c8ca71025 0x12cc304888f0006 0x6540178055000e 0x1e0ca80030a12)) (q (w 0x1dfa017c0150f09 0x443c34055802a 0x229c0034079802a 0xe0ca80030a12) (w 0x331a003c5b10729 0x2192042cc030492 0x10dc05e89bb12e2 0x23e58180030ff6))) (q (q (w 0x28e00a80110f25 0x312a052c0030ff5 0xb0441840a988ea 0x5843348c59147a) (w 0x4b40358814825b 0x116419289bb10ca 0x10dc05e88ab1132 0x294257808f0ca2)) (q (w 0x543b4406b9606 0x45415e849a811f 0xb7426f893d0616 0x223c0f787df017a) (w 0x319c3438cd6814b 0x8e4170849b077a 0x4b633282d70f4a 0xc4418582f90935))))) (q (q (q (q (w 0xb4c24d8aaa826b 0x116a09dc135059e 0x10dc3fd80a9014a 0x1ae03580030ca2) (w 0x212054c62b11ed 0x16bc65e4085886e 0x1560088054838b 0x1ad4036806f0bcd)) (q (w 0x52450641d38232 0x83655080fe840b 0x23210acd270f25 0x233c53282ef058a) (w 0x2422042c3ab010a 0x31c3c4408d81da 0x1254283808484a3 0x2162608287102e))) (q (q (w 0x94e334816112f9 0x20b412b893b1075 0xd4429b857284ab 0x22640e182551142) (w 0x3444dd8be910ca 0x20542838c7f0e12 0x214400187fb086e 0x40a12ac82d00d6)) (q (w 0x9a643280651276 0xd24163cca91141 0x1b4c06e8483145a 0xdf4428832d151e) (w 0x11721bfc4370386 0x9a41bf81c30122 0x194421b850718fe 0x214400187fb092a)))) (q (q (q (w 0x954416806b0982 0x226454782048123 0xb544dd8c5904f6 0x20520e1c65101a2) (w 0xc3fd81c3010a 0x4ea042c09100d6 0x20b43ef84f703de 0xc3fd80851156)) (q (w 0x1ad41f180728123 0x9ec320815d03a6 0x3445eb8c590232 0x1ac259866505c6) (w 0xc3fd80851156 0x2946b5830a80d7 0x92446782e703de 0x24427b806b102a))) (q (q (w 0x19443fd80851156 0x19e4251406b8006 0xe5c2d98800810b 0x2212048c0650736) (w 0x20ea052c8871952 0x4404741c384be 0x74e5868862811f 0x77a017c011005d)) (q (w 0x349c3c0420585f2 0x22d406c80ff018e 0x1ae00187fb00d6 0xb4a12acd3f1319) (w 0x1842134c135042e 0x1914508437f8be2 0x28ea1d1c5b11076 0xf2e05e80ff01b2)))))) (q (q (q (q (q (w 0x3ec45e805d17fd 0x1fe406c866501a2 0xc27a8207116a 0x4640b18072840f) (w 0x34416a85bb04f6 0x12cc6808d750852 0xf8e21b865108b6 0x13ac45a80d917b5)) (q (w 0xf2c10387ef07c6 0x297a103c0030fc2 0x142403543cb89ea 0x18a443f875a87c7) (w 0x1f8c5a282890972 0x3641a887f314b2 0x1b1445a847f05ce 0x1fe433b83e30546))) (q (q (w 0x2f41e587ef17ba 0x1fa43d387e50ca2 0xa260358003086e 0x1fc21e5c0d10795) (w 0x10dc22e832b055a 0x3445ee42ad8ca2 0x37c00584b90ff2 0xf2c3f782ad0fc6)) (q (w 0x116c28488b508fe 0x81c3f4828908ba 0x10dc3f287a70fc2 0x81e03580030ca2) (w 0xa263c385b11421 0x4b2156c18718d9 0x39451d412d8d92 0x1086364813a8797)))) (q (q (q (w 0x6f2241c75b0c51 0x58463385b30936 0x81617d8204837b 0x4b63328bad0259) (w 0x297a24fc3e314e1 0x24ac406453f87c6 0x36406382148a87 0xf8c29f8207116a)) (q (w 0xcb46a64207893e 0xc8c1448776842b 0x127e2fa86c28513 0x10dc33b84b90905) (w 0x192a241c3170ca2 0x14fe1ab89d30cfa 0x19c465489eb1a29 0x15ce173808c8acf))) (q (q (w 0xc54005824d0905 0x17d430644838656 0x3043698c7e8b93 0x182622e8459017e) (w 0x120c39f8a3506b9 0x19dc15184b918fe 0xcc47183ef0c12 0x10dc32884af08fe)) (q (w 0x2fc0608d0e8c1f 0x116c65f8d490c77 0xcc109860f11a6 0x12bc45a847f11c6) (w 0x194421b86771162 0x183e1f1820700d6 0x61c0a18421113d 0x74c3dd82688843))))) (q (q (q (q (w 0x36456c4269961a 0xf8c3288437116a 0xcc36d87c48d03 0x117423f80bf0182) (w 0x194421b84af116a 0x1a0e1f1820700d6 0x1c94210867d18e9 0xcac1a88515062a)) (q (w 0x9a2210c0d9065a 0x11fc21081d30d92 0x1ac21b88b501b2 0x74e340860f07c6) (w 0x29425a80dd0015 0x1a0418a832b06a2 0x10dc23f834903a6 0x1dda052c3e3116a))) (q (q (w 0x20ec081825f00b6 0x15cc3c3426990ba 0x3fc1f780c70d8e 0xe8c44384b50532) (w 0x2941d2834904d2 0x22d406c847f0066 0xc541f1806b086e 0x2960e986810792)) (q (w 0x1ac36482dd0aed 0x25e433084b307c6 0x294415868106fa 0x349c3c241d38c1e) (w 0x12d423f800b013e 0x22d40e980d91042 0x1a0418a83e3086e 0x14fc412409f814a)))) (q (q (q (w 0x11fc1a4839b0b62 0xf8c03584370a2a 0xf2418a83250c1e 0x27c40d80650d02) (w 0x315c2bf41d3814a 0x16c4496818907ca 0xd2440d88250532 0x29dc10582fe84d3)) (q (w 0x9a41ab892b1b3a 0xcc07f80c70f0a 0x12d445a80d908fe 0x10dc04f81d31042) (w 0xc541f1806b0006 0x27e05286810792 0x27e04f83e31ab1 0xa8c30484b90905))) (q (q (w 0x10dc6a086510cee 0x85c1698be0814b 0x2943fc84990d92 0x1e9c3f2820700d6) (w 0x11fc01980d90fc6 0xc04f88b5086e 0x3fa052c4b307c6 0x2943f48c7d1846)) (q (w 0x27c45a80d90fc6 0x116a052c3e30006 0x36432880a5109a 0x2961f188b5086e) (w 0x9cc13881e902b1 0x2c53b824d0e06 0x10dc6a0832d0656 0x2e22b84b50ca2))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c30882e70705 0xa641f383ef03a7 0x1fe400582dd074a 0x12f425d84b50d06) (w 0x3643f187e500d6 0xf8c45a847f0066 0x81c21b80a50fde 0x2e5a005c003013e)) (q (w 0x116c290851f1806 0x2943f7800b08b2 0x1f94103806b0ca2 0x22d421b847f0066) (w 0xe1f18003013e 0x2e8a005c3c5070d 0x1b6c369871305e2 0xf246a4802303d2))) (q (q (w 0x92422e827304e2 0x1aa04fc287102e 0xe001820714fe 0x16fc2e185090d81) (w 0xe00188a70006 0x4d41c082390599 0x2964f5857c80d7 0x81e00c8021156d)) (q (w 0x2672134c5350b01 0x17b44ff42a382be 0xe0e1718a1485ff 0x1e021d1c5b118a5) (w 0xf6c2ad43c580b6 0x144c29443db8abe 0x1ab41d683b107ae 0x315c2bd43e394c2)))) (q (q (q (w 0x120e59385c88843 0x2f141d683471175 0xdac2bf821b18ae 0x17e02f8189125a) (w 0x14fe2f881790ae1 0x522b9c5d50ea5 0x33da2f8c4cd09ba 0x359c3c9460f8c3a)) (q (w 0x1a0e6768d088d03 0x28a345c3650021 0x15fa34ec4cb09b6 0xd442c446b98bd6) (w 0x1b461a98d2a8d7b 0xc7a36fc0231069 0x12e447f46e193ce 0xc0c66746e38982))) (q (q (w 0x1c8c28f46e58936 0x1bb607482a08dcf 0x1bbe07480ed0eed 0x9d2378c15511fd) (w 0xd5c69542758292 0x5ec68746f586b2 0x1ae61a486b882f7 0x2be42b382250535)) (q (w 0xc0c66146f7830e 0x1b940dd46ff811a 0x1c0e16081188dcb 0x24f416e82390779) (w 0xcf411486ac8e0b 0x72a114c6610bc2 0x1c56153871183d2 0x158a325c4150c95))))) (q (q (q (q (w 0x8641de4563829e 0x120406c83a48e47 0x1a1c12c89ce8e4b 0x1c9e5d682e103be) (w 0x852394c719045d 0x8ec3934215862a 0x311218ac2d70f4a 0x7d40b247278cbe)) (q (w 0x1ce661f82048e5f 0xc42142c0d10509 0xde239cc30b0e72 0xb6c16982051482) (w 0x183a39cc53b0e72 0x1b1c36285f50be6 0xacc2af460f95fa 0x61c37242b38ab2))) (q (q (w 0x198415946e58ce2 0x1c1626f87048567 0x1d0a39dc0430b01 0x10dc22d86e71806) (w 0x18bc21046e78ca2 0x19d4358830d0c56 0xfbc69186c105ce 0x12ec25a829907ca)) (q (w 0xd2401986e70966 0x10dc27a8955116a 0x1d062d38bf28843 0x1f8a3a8c5a70fd1) (w 0x169c3d387390796 0x1d4e00187410b0e 0x1e4420f813311d5 0x248409a83110486)))) (q (q (q (w 0x161c21047558b0e 0x2a5433087048843 0x248409a83cb1042 0x206a3abc58700ca) (w 0x1d5c3dd81350796 0xc3a984af0842 0x248424d81ba826b 0x4d616e81348843)) (q (w 0x20923a9c5a70fe5 0x1f3c3a983cb00d6 0x1fea09ac003026a 0x166444247618b4e) (w 0x1ac551882c8ec7 0x223a035c4751896 0x2a4c330806b0e0a 0x1eec032892080d7))) (q (q (w 0x161c3b0806b0f17 0x1f82035c003026a 0x2eb414241358b4e 0xc3a08661026a) (w 0xb5c09a47bd80d6 0x1ef603580030f7a 0x1e3c1de81331751 0x24f433082430472)) (q (w 0x1f1438288088f8b 0x1c1654886610a12 0xa8c24d804b036d 0x58629d8c6702c2) (w 0x1e2c03582850e09 0x6de00185870f7a 0x12c40180650841 0x6dc16d82cf05ae)))))) (q (q (q (q (q (w 0x1ac00185870f7a 0x1f3c142880c836f 0x20520dbc06b036e 0x6dc3b0878b050a) (w 0x1ae001858700d6 0x6de10280e905ed 0x1ae00185a500d5 0x364159832515b1)) (q (w 0x169c3f784f5116a 0x19442c3843704c6 0xa163b087410d92 0x33406c8cab0ed1) (w 0x1fbc27a88b501a2 0x14ec14281350b4e 0x19843b087510d92 0x1a9c53140cd8e82))) (q (q (w 0x14ec06682db05ae 0x161c3a086610ea6 0x27a066c06b0006 0x1b9c06c80df109a) (w 0x9246638955116a 0x27e27a8651086e 0x221404f86e51529 0x161c54b80650b32)) (q (w 0x4cc2ab88e6850b 0x2f1431a87910732 0x15fc2c082430472 0xe8c1b58189125a) (w 0xe66032853b0cc2 0x1e121d1c0c714bd 0xc7c654449b8732 0x13d41d1849b0dfe)))) (q (q (q (w 0x1bfc0db87888937 0x1b241e5849b1042 0x6de2c3853b0546 0xe8c40d86ff0eed) (w 0x6dc42c84f5013e 0x6de3648587050a 0x6242bf85eb15d5 0x126c1d1879306d6)) (q (w 0x2a44364880909ea 0x6de2c381b71006 0x1e0437f81dd0731 0x2a4c23a8c4b0746) (w 0x161c0db81ef10ca 0x3242cc876c836f 0x2a5c2c3827f00be 0x326025842080bf))) (q (q (w 0x194499805f04b2 0x6dc3328161152e 0x1e2c03584af089e 0x17e0018587019a) (w 0x1e1c06380e901fd 0x203404f88250dfe 0x22840328891037a 0x12bc42e8599110e)) (q (w 0x17a04fc5870f16 0xc066809f05ba 0xc2d2806b0d92 0x1d5c1e5875480bf) (w 0x169c3fa8065114e 0x1ae02f885f0006 0x222445384f516b5 0x1ae02f806b0d92))))) (q (q (q (q (w 0x1fd204fc0650191 0xb6c167809f0b4e 0x161c44d885f00d6 0xc2d2805f0006) (w 0x1ae2c7800280bf 0x1e2c3d3405f80be 0x33610d83788193 0x1dda0b0c0a50b01)) (q (w 0x22420dbc0150022 0xcf44ab41bd8b1e 0xa163388d128437 0x1ad2167c58d1695) (w 0x9ba19ec68509a6 0xf5c53043798ac6 0x1344c143998d5a 0x126e2f78cfa8747))) (q (q (w 0x31522c6c14b04dd 0x19bc5b046a781a6 0x18662cd86188dcb 0x259a373c6691559) (w 0xc644a446ff8c9a 0x1d5632e8b468e0b 0x309a3abc5971321 0x12bc632478b8b46)) (q (w 0x1f1632c89b68f7b 0x27a3e6c6551419 0x13f4624409f8b62 0x1fde32c8cc48faf) (w 0x25ca400c66b1765 0xc5c14c48118cbe 0xc6e18d875a8533 0x35422b9c5bd0ae5)))) (q (q (q (w 0xc5c37a475b8b7a 0x126e2df849a8deb 0x152a418c64d0d31 0x19042e3483b8cb6) (w 0x171632d85c48b8f 0xe9a18ac6610629 0x193c09443a7862e 0x211e59a8cf68253)) (q (w 0x32ea348c69119b1 0x7e4649484d8cb2 0x1ad432384710aae 0x1994272827f0c82) (w 0x35e17180d704f6 0x4b2171c6e7157d 0x170418d412d85ae 0xc5636483148637))) (q (q (w 0x1a42094c5990251 0xcac4f045c18b7a 0x1b9e1fc857a8d23 0x214620a80511a55) (w 0x218634284cb07c5 0x1832438c05d0739 0x21441c4487f83da 0x17ea428c5a9070e)) (q (w 0x85442848a597aa 0x22be0f087129153 0x299c3f8858b0fe5 0x1d462d287509177) (w 0xa7a46ec5a70fc5 0xc7a473c6370c8a 0x162c45048eb86d6 0x23d444348f39132))))))) (q (q (q (q (q (q (w 0xb4457281de91eb 0x16640de42d18cca 0x18f431786b0837b 0x23e62cc87ca91ef) (w 0x20322b3c2250acd 0x163c42e49098b1e 0x60601581809227 0xef248cc6850d59)) (q (w 0x1df21dec30d0476 0x2486009800f09ca 0x24b60a281430541 0x77a498c24b04e5) (w 0x168440c49338316 0x25260a788289283 0x252e26584db1885 0x251629d85ad1289))) (q (q (w 0x25360f581e30c25 0x1c8e18587230621 0x25465e283f90b09 0x25560c386711679) (w 0x255e191831f1421 0x24422b3c56715f1 0x55e0ab8755065e 0x2a2421e86190e91)) (q (w 0x92c13846198902 0x16143228c6c9223 0x22e41a485eb05ce 0x19c424084850aaa) (w 0x197632e8d348aab 0x39c14980350909 0x25966c48cf292bb 0xdd24b3c3490711)))) (q (q (q (w 0x169430549718022 0x15f4201897092e7 0x11c402583410b02 0x18d431f86870d0a) (w 0x25c62d7853b0cc6 0xefc00880150639 0xc9441c497b8682 0xe2c19486d092ff)) (q (w 0x52c0024329871a 0x1b24391400582a2 0x124c7c2dd0da3 0x1614388170492) (w 0x1202226c44d0029 0x13fe27f8991887a 0x12bc36686e90189 0x18442ec8d80818b))) (q (q (w 0x1d245fc84150c26 0x1b4c0718a888bb3 0x31400f826e81c7 0x127621f849c8dd3) (w 0x2676178816d12bd 0x70a4dbca0708fd 0xb4c2bb41c381d2 0x1b242758217125a)) (q (w 0x1aaa496c781194e 0x19c4331892d0ce2 0x320c223864709ae 0x12042758ca68d57) (w 0x320c21a86ab01b2 0x1b1a355c4d701a6 0x1424496c8b9136e 0xa8414d864505ce))))) (q (q (q (q (w 0x32c3c449b78ce2 0x4fe11a813e937b 0x26dc0c789bd01fd 0x10f454485d8936f) (w 0x5bc4db49cf8902 0x20b20b7c6ab111e 0x11d407b46ab919e 0x26de0698c83088e)) (q (w 0x27461e983fd0021 0x274424084eb0a55 0x26dc02280430b0a 0x18e421a8643088a) (w 0x5bc0698c8317be 0x10e6aa80d909ae 0x1274117820b0e31 0x10fc06f8c0d0516))) (q (q (w 0x9243298a730ac6 0x8be4728a6503d2 0x8bc4dbc0e715e9 0x1b64101422f8492) (w 0xa2c0b9847913c3 0x2e045c28d490522 0x29cc0a7822f05d6 0x8be124865311ca)) (q (w 0xa4436284790405 0x1b64175867f170a 0x80e12489b70ac6 0x20244478a7f1041) (w 0x9b2021c16f0086 0x5be0a888390d6e 0x299235bc20505ed 0x1ba612486530dd2)))) (q (q (q (w 0x31ba4f3c3451505 0xc2c188820503e6 0xb0402f86c90f7e 0x27a653f881c83e7) (w 0x7ce02f880503e6 0x17c3df813b13d1 0x258c0d249e98d92 0x17344ef496384da)) (q (w 0x215452587b313bf 0x198429d87390b5a 0x258c0a4815110d6 0x1efc24c879714d6) (w 0x258e2d388690d92 0xa2c24e82eb0e51 0x52c101843f01be 0x2994553826f003e))) (q (q (w 0x258c40e8249133a 0x194c43784af03e6 0x201443489e90fd6 0x17c021887500be) (w 0x34c2728ad083e7 0x9b41268b308407 0x133c2228468849b 0xbbc6c7428b8cc6)) (q (w 0x9245a6472992ba 0x7340e882fc92c7 0x27ae19287c893d3 0x208249ac0e51269) (w 0x138469449fd9942 0xcfc14544cf899e 0x4418e846893ff 0x18fc065874f077e)))))) (q (q (q (q (q (w 0xf8c239853310c2 0x221f1c4d70cc6 0xdc42c2447389ae 0x34aa0c6c5fd031a) (w 0x16944894371887a 0x14a621185288bfb 0x218626b800907c5 0x279a489c4990865)) (q (w 0x198c1cc874f0c7e 0x1544145439989ae 0xc822a8c6630d0a 0x2f4568463f877e) (w 0x3143958a1893cf 0x26746a4849d0e57 0x281e12489b709ea 0x11b407e844717f9))) (q (q (w 0xb3c0cb874a941b 0xbac1bc42cf8c9e 0xde612489b7093a 0x9bc4db8b5d0ac5) (w 0x2d6c124849d06f2 0x6940c0819e86f3 0x30542f682ce8e97 0x80e16e8202859f)) (q (w 0x18c21a8a5b072d 0xb8c40a4a0f95de 0xc5c18c847e9423 0xc6624e80c4862f) (w 0x28565298bfb0f45 0xef417382050d55 0x1acc2e685e3142a 0x284433184e50fbe)))) (q (q (q (w 0x80c16e87fb0ec2 0xef630f87248407 0x10d45fa46ab93a6 0x28465e989d28e4b) (w 0x316c1bc8a07045d 0x194c27a85a716b6 0xde60c78c6c845f 0x281e33184e50e45)) (q (w 0x17c50389210aed 0x36722bbc4f50cc6 0x15dc101492182ea 0x2eb43d5420385ba) (w 0xe5c1b2808e8aef 0x18c507828b0ed2 0x1fa4205833f15da 0x223a503cbf70a46))) (q (q (w 0x14244e94a218406 0x1ac433a8043110e 0x288416e82030cc6 0x28862f68d2e8407) (w 0x80e27282e30405 0xb8e3d887ad1901 0x1eb616e84e501a6 0x37654480dd01c5)) (q (w 0x2b1a071cd0b098d 0x1c9450644c78246 0x93441c472588da 0x2ada126c151154e) (w 0x148a3d8c051065e 0x1c340c041c7838e 0x2d6c4534181833e 0x25bc503878c9447))))) (q (q (q (q (w 0x25be23a89ad0f5a 0xace19f8cb30565 0xa2c3c0868b072d 0xcfc5768063141e) (w 0xa62345c8650f46 0xce23f84810066 0x260c1c380510671 0x6fc3b742998832)) (q (w 0xa641a882ab0bf6 0x1c7c39087330ee6 0x12bc20c8cf30b7e 0x2fdc20f868a837f) (w 0x34c50642998816 0x8bc17b881a8d17 0x46403680d71006 0x1e5442e82dd01a6))) (q (q (w 0x11aa3b9c05f0d12 0x283619f8a0781a6 0x2fdc20f89d30ee6 0x2b1c24082e701b2) (w 0x71c0e0843d0cfa 0x148c259829916b6 0x17c34483170a42 0x70627b87ad12de)) (q (w 0x7060e084f71a09 0x14ec2ac86a50565 0x198c3a88753067e 0x110456341c78b0e) (w 0x1fec23a89ad087a 0x1fec56188b88533 0x89c0248c1105ba 0xf3c1e48613156e)))) (q (q (q (w 0x1064069829901c6 0x1fec4d68d1d07ea 0x17c23a86890fea 0x1dd214cc4af0382) (w 0x2adc15580511512 0x11c40df8325079e 0xd2c21a843d08f6 0x147c2598aaf06a2)) (q (w 0x1adc41641bf8832 0x22843ef806d01ca 0x35940d242b381b2 0x28540298a490b9a) (w 0x12041598a530f46 0xd44450853b037e 0xb740698119155e 0x14f4331805f0d12))) (q (q (w 0x106428f84b3095e 0x20a41188ca2837f 0x14455b8023034a 0x284421f88b90db6) (w 0xace3a2870b0756 0x14423d8afd139d 0x38c1e48ab7070e 0x110620c84af087a)) (q (w 0x15842ae853b0b6d 0x69419285cd0292 0x8d40298a490c26 0x3742ec46a586fa) (w 0xf2455b805115fa 0x147c1fa84af01c6 0x1a2402f8a230832 0xfd42208481098e)))))))) (q (q (q (q (q (q (w 0x288c20c851f037e 0x7043d6805f0d12 0x6fe23a8c4b0532 0x1c920e0c6cd0e65) (w 0x1fa44d684e501a6 0xa6633184750f4e 0x24844e983bd1035 0xcfc2728a06877b)) (q (w 0x1ada263c8650883 0x4643dd806d0dde 0x1f5c3ca470b81a6 0x200c117881b0e16) (w 0x139416e80d710ba 0x8be02f8689077a 0x8ba1dec4b3140d 0x6fc26382990882))) (q (q (w 0x1eb426384f50f5a 0x163c0e341bf837e 0x1eb40df85150406 0x71e17a86c6837f) (w 0x402117c0cb0f01 0x217a14cc46b109e 0x1e52263c7d50e4a 0x364639870b991a)) (q (w 0x131c071843d0902 0x107c06984b3095e 0x148468285230822 0x18661a58618898f) (w 0x26ca103c2070189 0x1c960728481086a 0x17ec20c89650a3d 0xd2c0bf870d0ef6)))) (q (q (q (w 0xd4105843d06a2 0x120446584850522 0x1a2449a80e517da 0x6fc29e84af032a) (w 0xb1c41647738f5a 0x1dd605a80f6858f 0x15fc07d877b8312 0x1e4441280610b5e)) (q (w 0xc1c3e782048aff 0x32a43ce824300da 0x2bc42f581330afe 0xb7408c8115058e) (w 0x34c557834906a2 0x11d420c851f0966 0x1dcc5fb87ad0cc6 0x16cc1cf42c7837e))) (q (q (w 0x131a2bfc33f00ca 0x6fc331805f0d12 0x1bbc40d44c7858e 0x4cc0698c8b0e16) (w 0xb1c39284c709ca 0x5a163c1bf0f5a 0x3c0a081431a32 0x37c14e44c78026)) (q (w 0xe1c00e8338853b 0x13dc163401d8716 0x1bbe321821a858f 0x1c2e41289351141) (w 0x2bb419f88eb0735 0x1694432472580ca 0x1eb62d2881a8ee7 0x1c964a281410e49))))) (q (q (q (q (w 0xdec00886ef15dd 0x15fc145839b07f2 0xdee19f866300ca 0x11d42bfc1bd0bfa) (w 0x1bbe1638587037e 0x2a4c27a89351529 0x1dec0dd4829858e 0x1cc030824301f6)) (q (w 0x46408a8c810bc2 0x139406982dd12e2 0x20a429d82a30e4a 0x161c0df84750dde) (w 0x161c2bf477b858e 0x22842ca88648aff 0x20342ca88029053 0x35c5228956909f))) (q (q (w 0x1dec2c381bf0386 0xb1c47c8a970dde 0xdd42b3808c91d7 0x2be465484030e4a) (w 0x161c3bd86ef11d6 0x6fe23a81bf058e 0x2842163c2f30361 0x80c0f786ef8a12)) (q (w 0x6fc44381bf10b2 0x1dee23a88608e4b 0x22b419284351505 0x14b420584eb070e) (w 0x22b61a884d70a66 0x182c0db85cd1231 0x24299840b0e9e 0x198c45688650bda)))) (q (q (q (w 0x1c2a475c4d70ea2 0x13ac3a784330932 0x135c004852d0a66 0x1c94475870b8f9e) (w 0xf8a392c7250d92 0x24500808f13fe 0x6fc3f784d70d92 0x9321f1c4750e4a)) (q (w 0xe9c4048b85054e 0x33f42e985d1107e 0xb3c2c48b9f13c6 0xdf402f81ef0bda) (w 0x1c941018d731112 0x22141f1858f037e 0x80e3928441037e 0x1dea126c6c910c1))) (q (q (w 0xf8e10183a78d92 0xf61cf803d0729 0x1c941cfc4d71419 0x1e2101c3e30406) (w 0xcec250887106ca 0x320c5ef883d088a 0x1c942da80d30f9e 0xe7c0df8203110e)) (q (w 0x6fc3928203110e 0x216435e888e8407 0x26f21b2c1bf110a 0x24ac14c82e7011a) (w 0x223c53f85091042 0x6fc65b88090f8e 0x554423408d80ca 0x2bf41ac820b1a42)))))) (q (q (q (q (q (w 0x16244f18cfd1256 0x193c2f6850914fe 0x22240ca888f0a6e 0x32dc40483e5110a) (w 0xd9404681bf099e 0x12bc10181bf11ea 0x32c1e2408d874e 0x155c35641558206)) (q (w 0x1a142a8828b12c2 0x329c368851305a6 0x223c26b87df0012 0x6fc331847503de) (w 0xd662d9837a83df 0x7be10181ef0119 0xd640df86ef10b1 0x7bc046820308ea))) (q (q (w 0xdee17981ee86cb 0x1aaa1cfc6c91159 0xd641cf881b0a12 0xdec101808d08ea) (w 0x24aa046c36503de 0x15fc0f7808d0a12 0x1c2a046c4750406 0x11d412686c906b2)) (q (w 0x2340df88870406 0x23465b8042811b 0x11c1ba4043837e 0x1212023c57b0afa) (w 0x284062408d8c32 0x7be1e08748837f 0x183a101c6d70e35 0x2454082424d924a)))) (q (q (q (w 0x166c1958ab886b3 0xdd607888e086cb 0xdee44981511669 0xe7e1b385b10b01) (w 0x20ea1d3c4191601 0x110c24343c58656 0xa7c32389a687c7 0x260451180f10ce6)) (q (w 0x110641385bf0b86 0x229a267c631090d 0x1242220c87d0882 0x5b46bb4551886a) (w 0x15fe62e84688aaf 0xa922e1c5a91a49 0x188c23f460f81e2 0x183230ccbcf07d2))) (q (q (w 0x286a323c5cf0b3a 0x18dc19b46ad843a 0xd2c19446bd8c56 0x132c29643298716) (w 0xec41db89128da3 0x25dc61a880a8763 0x1c2e28686d08ddf 0x17c40347258d92)) (q (w 0x17c3be474f900a 0x16b439c477b8086 0x17b43ad887b10f2 0x184430985f50be6) (w 0x13ac20583b115fa 0x132c249852d0a66 0x1fb411a8883106e 0x12643cc86c90276))))) (w 0x1fb42d387250f86 0x1c943e186c90276 0x763 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,17614035657403322253988199937570127876),(3,8523332621290513662121),(4,140752589652175),(5,3837341644433029382212),(8,119860593524871),(10,119860593524883),(11,80274013601808),(14,802216581217963559589350285382),(23,981897982156128310),(25,2150187986168168849249794175631432),(30,1044949476249731207),(32,13825794191),(33,16980287575),(35,609138438975003871660595593416),(37,1040433780048076967),(42,1135026966690889852),(47,16979255381),(53,6912925781),(59,31435023117832311015792677),(60,1035947774888738918),(63,125355601207437),(65,33247747683392912806502438),(66,4612109407376003186714),(67,1153060608130064552),(69,382836208453361669),(70,262473817173825626826856382468),(71,981897982156013608),(72,8744662023328234832041),(74,1368199),(79,1040442027324833961),(81,981897982156111924),(82,74357498236005667568992422),(84,135802303979668),(85,3910984495093021786156),(98,378313914779222020),(100,127554288156712),(102,8560329707621518287023),(107,16980287669),(110,14647138180724012105732),(113,307041169708493863709275947074),(135,119859250946199),(139,8117549280517545934988),(148,815232904803950684),(150,139103321890985),(154,98967321649204),(155,222108194734179),(156,218259904036963),(157,1153060605110067362),(158,224307217989731),(159,468414496172720145),(170,959359639430013054),(171,35062686146495275748982789),(172,10773348923201055662084),(173,5922733506630612869701197491388420),(176,9076843046387410387110),(178,98967590600869),(179,125355869667493),(180,125356406571173),(183,66498778860209895488528425),(189,17614360195764928077432756408097587204),(190,10846928735012546469894),(191,10847144907794660253702),(192,8295763050251305427222683013382153),(198,9076838540037728886919),(200,819750800968704134),(201,1035923583082487942),(211,4280086022948034895910),(212,1108003718115508390),(213,51682885550135),(216,572008833883758630),(217,123709958094929),(219,981897982156275784),(222,15436906601),(223,378315014492176388),(224,1463706163987136516),(225,127005875314835),(226,9003051565391419875492),(227,69826371108911),(228,15369412786),(229,4575269945379467411500),(233,6936547789347587080272),(236,35062686146501874832449572),(238,53332153114679),(239,102266259734690),(247,14610744602581732540482),(249,1139537711398125655),(251,98967322140813),(254,130306893258900),(257,1373656164356964396),(258,105015642783906),(259,31435650356673160478343174),(262,100616589443112),(264,4612208489865736052791),(266,262470492295739760873408970758),(267,140749770711190),(269,76473561146694288360972489),(271,495453140528291910),(276,77380587552798586611278025),(279,117107988676734),(294,2576153253793247949535326067212324),(296,123155302629472),(297,1031427681043259561),(298,2535568626940742380267085696106549),(308,9076843046385531273315),(310,32988905898004),(314,6087947994869833023508),(315,81922072674356),(316,563007134804705316),(317,103366241058964),(320,1139534415213011140),(322,8781695141205171814550),(324,59848580340443732211712072),(325,139102919499972),(331,571987392601571350),(332,8117526759769019416712),(333,104465886920854),(334,14647106643980540108804),(337,9335097462319832473769),(341,906210193905181372408134221865),(342,1040435979809603753),(345,95042366073922744087321812221986553375959708311298054),(346,9003042556542897201189),(347,4501284810151336255514),(355,69825297047590),(358,12685000866),(359,572016533216993321),(360,77380587498728999716487330),(361,139100905914530),(367,103915996954786),(368,1153060604975915181),(369,9335079442972648374420),(370,69825498578976),(379,1040435979809554582),(383,572024779621326918),(386,57180980633648),(388,51682885427238),(393,9798991939),(394,9335101965919392800913),(395,6308945987),(396,28412966872745217745797124),(397,30226798351064124178899015),(398,108312768168070),(399,109412279795846),(400,116009349562502),(401,15234908294),(404,144297005587169337887797048780043556290564),(410,11953868503918762827780),(411,76171329691790631067287748),(412,11953940565911115702276),(414,1139544861982810300),(417,116561924391109),(418,125358017413317),(419,125358554316997),(428,9127493684),(429,12027664488512367419398),(430,12027736546106405347334),(431,12027736550504854511622),(434,563005485268770889),(439,122060220784775),(440,2150150844642001512495151921020932),(442,1040449725517078711),(443,1035941177416278150),(444,1040435979809603719),(445,8412237773999182356521),(447,468430991464464431),(448,140749770719394),(449,16980025508),(457,463904850171043881),(460,77380587534781988608811208),(463,74357461319993474833260710),(464,105015844151461),(465,436889300727308295),(466,6752183940747769995358),(467,58830852202569),(468,74357498236005667501957255),(469,15053020595190753755202),(471,112710814679174),(472,1139534415481200726),(473,119989023840511190087385094),(474,113810326306950),(476,1153024870982107281),(477,120407396073606),(478,14295793757),(479,119860593524899),(482,3837377684775725768740),(485,69824827531319),(486,8043748802220925706402),(488,1031448024156020871),(492,1098995421161300116),(493,73753035317191154599526564),(497,1108007568553976006),(504,1153024870847832212),(506,69824827482185),(521,69825297080375),(525,468412297619251205),(528,1044937379474096264),(544,7181353014),(550,9224371956932157210771),(559,50583239688212),(565,120960574849172),(569,1153060607929000143),(577,572024230133956655),(580,122060220711062),(583,1013428127551529110),(588,1139534413065109649),(589,33551491928950896100589612),(590,51682885427219),(591,69827176153135),(592,1013429776953188487),(599,67),(610,981897982156251301),(611,96768365977616),(615,1108020213407473862),(625,1099002018432434324),(639,69825095983126),(660,9445746397716005118153),(668,213861857525859),(671,468430992672481327),(673,8486312991664617537588),(680,9076798001593164415059),(682,69822218338743175975985174),(683,2150098843603716459575852614696964),(686,1062977070777794724),(689,21103644531929143198848045331077283846),(691,1040457420823257257),(697,37782953658532082238308398),(699,134153036390452),(703,604184865318402917431044898984),(705,959376683940782227),(708,69825901404230),(710,4279914870218672152617),(712,56631426146377),(733,125359090999464),(736,2535571097077574703578763847958534),(737,495449290224042025),(738,3837377684775725842509),(739,1130504121851306078),(740,572016533283668015),(741,3726625148993387438100),(748,65799361919847723191458143597205340201),(751,13429788191944442740780),(755,130307430383788),(756,138554371571884),(760,123709890871443),(765,13503584176538181550126),(766,15436677225),(767,16040902862),(768,16040706222),(772,20771540456122315135675938593732730886),(775,9076766462650871070886),(779,121502545199177),(780,3837386685927398170694),(781,1107986125593870486),(797,2150145887743171664255145149112326),(799,8043730788922128744582),(803,563010433339228201),(805,2515281263158786803705049862709314),(814,454892702778335252),(832,98965174403124),(833,2109623162728739484342333489594372),(837,9003002016999761264790),(838,309522188570411273565680205885),(840,454910297112125460),(846,9335065932723052249140),(848,636377653827673173427274530994),(850,604183956373012938784044818449),(851,10000318548),(852,100616454529047),(853,6752080345311889571927),(854,17181302951),(857,1153060608667254972),(859,1040432130780577942),(860,1044962118283944007),(862,9298271529816292950212),(863,122604070346807),(870,1751936540138848260),(871,30240126844950),(872,1153060607929073883),(873,1787965337157812228),(874,140750106255527),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,4280131071041755308100),(879,3136216737647807332357),(880,9076694401208206770322),(881,2535563671855448907461402672087084),(882,1071983720276877513),(883,74357719601440902302277839),(884,3099323250600973582342),(885,3252501),(886,1107986125593821331),(887,4624884620054237022499286485991444),(888,17614319690372888063741565640496234533),(889,3350811),(890,262474421489161483201370275844),(891,1040457420286271638),(893,3219749),(894,3252517),(895,69827377856604),(897,120956212314173),(898,32039670540121858879045636),(900,3252519),(901,1153060607929049303),(902,3350823),(903,1769972931565568044),(904,4575269945379467411493),(905,1783483730447679532),(906,4575269946479180365861),(907,1819512527466643500),(908,1842030525603495980),(911,14352044320389790793794),(912,14499618272979467206722),(913,9445872510600199241890),(914,139103322202327),(915,4501446953483360460853),(916,144296673138186089538664762078392423350311),(917,168797668373308219157782227330172413165574),(918,3350845),(919,103915929796773),(920,468418345805676589),(922,3252549),(923,262474119626695511910847709250),(925,74357498236005667501695111),(927,3252551),(928,15302197353),(930,14942340130748496445506),(931,216060880781411),(932,14610298737421724516418),(933,727940178934492593807220351012),(934,1031445275242807497),(935,1139528367697461300),(936,13423149161),(937,126455112343654),(938,454892702778163205),(939,463901001410486280),(941,32946955232168386186657838),(943,968391031162069127),(944,11275321449),(945,125359358812256),(946,7383104136294711827751480903393321),(947,9798991979),(948,92368775725096),(950,125354124558436),(951,307042076661112988414421516332),(953,13422805097),(954,963870386218524806),(955,109960961769544),(957,139098019905623),(958,116558031536212),(959,138548264091772),(960,9798991998),(961,117657543163990),(962,100065357119542),(963,126453636186214),(964,123155101302880),(965,3800484189480675614761),(969,98965845491764),(975,68725584339004),(978,139103321890992),(980,14765432986),(982,109963377451062),(984,3837377684225164386309),(985,40136738152465),(987,37782953658532082641051652),(988,56631627399206),(990,2656412220204165152772),(992,8523427204579471057065),(994,68727664451629),(996,3984965149812410720297),(998,563007134804508708),(1000,14295728309),(1001,127008023060627),(1003,8523620369),(1004,68726255427661),(1006,118210789040294),(1011,8486470663287281696936),(1019,563000534513369133),(1024,66498779337645340180627590),(1032,414377898519330836),(1035,1491011),(1036,3984965149811403989012),(1044,126457259999337),(1047,122060220833975),(1048,68727664771132),(1050,382843355748802580),(1052,3837377668281373466665),(1056,19275956037725488262696618093675855876),(1057,118209782136967),(1058,19275956037725488262696618095085256710),(1060,1026937825176993960),(1061,3984965149814021595204),(1062,170161456337575601869779096912309474443270),(1063,1035937877538447412),(1064,17614096554155175573891340048665821190),(1065,563005482785480745),(1087,495453137709432877),(1093,123709353918612),(1098,626471413061253009550160543838),(1102,563013732343971899),(1106,311994441502579288907440308268),(1108,17614096571487847391850653825233993734),(1111,1783520567308533806),(1112,69827377741886),(1113,69827377741879),(1114,51682885672982),(1115,4612208495363965493316),(1116,69825297276990),(1117,126459139391593),(1118,16376045746),(1119,3837386676579804168214),(1120,463922444504735766),(1121,69827377766455),(1122,1071984270166614182),(1123,572017629976780822),(1124,69825297047574),(1125,51682885394454),(1126,34088551882774),(1127,47832917008437),(1128,47832447229990),(1129,69827377725500),(1130,140750240579633),(1131,120960574963893),(1132,60480052396080),(1133,468396903785209861),(1134,100066833276982),(1135,74357498236005668642955430),(1136,1040449725517078678),(1137,69827377872990),(1138,30240126828564),(1139,124807321936022),(1140,968384434159239314),(1142,9003024534998502449353),(1143,15034212557),(1144,69827377872958),(1145,126459139047529),(1147,1153060608063275196),(1148,15302156393),(1149,30240126607365),(1150,990909029768831124),(1151,262470492037476332793191841836),(1152,3837377660034230853670),(1153,722988418703555085364703068164),(1154,1153060609606779061),(1155,9076807008793224913046),(1156,126455917649972),(1157,108307734503444),(1158,10067533960),(1159,1107989974219931795),(1160,522450546083667988),(1162,9999908916),(1163,8560316187477995470984),(1165,139100503318676),(1166,1108003719122149526),(1167,4280113056093489889316),(1168,4685941425714630156329),(1169,1153060607928934588),(1171,116010759012502),(1172,522464290582978580),(1173,69825901346878),(1174,609136323133165828765366542398),(1175,69825968529475),(1176,522449995925061652),(1177,8523233532201361793186),(1179,53332488618001),(1180,14429905059),(1181,10134470710),(1182,17181941936),(1183,117111747322004),(1184,486444288650321940),(1185,1212425),(1186,1040457422299799716),(1187,887266306565939270),(1188,5963285945831363350983996258435077),(1189,9335065932723455115348),(1190,57179973722149),(1191,522450545815232548),(1192,74357461319990176701071526),(1193,37783211994028203464687652),(1194,574474002033391393988452622470),(1195,70126220757662197359984774),(1196,9335097462319832735908),(1197,76473634987712128721838227),(1198,423386197420032007),(1199,34088551882790),(1201,463901001746030614),(1203,896273505350877192),(1204,76473634987712128990462130),(1205,3726683695789549985833),(1206,1026920778988101686),(1209,60480387940425),(1210,1026930674592751688),(1211,8412616116498780954676),(1212,8412616117598292582454),(1213,1031444175731146949),(1214,1098981675453816996),(1215,7268485594932174037033),(1217,436889300727308296),(1218,936841640957542536),(1219,9003042535651304448173),(1220,1108007568822427798),(1221,4612208495363965493268),(1222,4612172464368527114300),(1223,1139544861244620962),(1224,51683154124822),(1225,454907547729051716),(1226,454910296977907782),(1227,382843355278901268),(1228,1098977826827509908),(1229,109960827248721),(1230,571987392802971689),(1231,69825297104947),(1232,4280081520999218651204),(1233,391851654179504150),(1234,68727664844892),(1236,936845491127328910),(1237,563013731270230067),(1239,75566940623001156706558099),(1240,67707446857794294348103816),(1241,16980287698),(1242,1108007568553975958),(1243,391843407506776071),(1244,10067542025),(1245,13490266260),(1246,1008923424519667808),(1247,69827176415279),(1248,9003056068993060806820),(1249,8117526774614976856212),(1250,1013430876867518663),(1251,9003056068993060470893),(1252,1098996520874180756),(1253,35062833733974057470427156),(1254,4058752127208035762198),(1256,1076480171736342663),(1257,69827176489054),(1258,9076811512392852299974),(1259,8265123243004034801759),(1260,1108009218089869510),(1261,118210789040275),(1262,4280113054993776877613),(1263,9003042556540749717573),(1264,172882718453370703447757678031432704901124),(1265,495453140528439334),(1266,1031448024021876884),(1267,9445872501804106219541),(1268,12819284141),(1269,7268503610982702424105),(1270,990895283725705364),(1271,314470321470415540720478142508),(1272,55313042283370591749333065),(1273,68726255534148),(1274,68727664844860),(1275,118210252169382),(1276,563007134804615245),(1277,69827377684535),(1278,1008906380612730967),(1280,1153060607928934601),(1281,8560329705973257527462),(1282,9076870067985173766183),(1283,14765695172),(1284,83021651173426),(1285,105011884302430),(1288,572013783833829449),(1289,117111142907997),(1291,468414497984487432),(1292,468400752277233669),(1294,1040435979809603759),(1295,563007134804353069),(1296,4685941425712012795926),(1297,876638),(1298,69827377684542),(1299,103366240018453),(1300,126457260343401),(1301,1035944471051493460),(1303,9076843046387410083975),(1304,117112082825397),(1306,69827377815646),(1307,609138439011874827515152629926),(1308,846778996742291630),(1311,8781690634858913120422),(1315,1013430327111630998),(1317,59378527240209),(1318,1044949476249747601),(1319,105011884302423),(1320,1040432131183132807),(1322,1108016912255041711),(1323,1107986125795221654),(1324,1040435979809628310),(1326,8560329696077853819015),(1330,32989040254996),(1332,626471412470813050467133530206),(1334,792725353370058887),(1335,900799095143538729),(1337,454893802491289620),(1338,9076838540037124833391),(1339,123314344747336099095494722),(1340,9261364533069014925476),(1341,9298185943824139460677),(1342,963869838073323654),(1343,69824827285557),(1345,1139534415078768836),(1346,959359089606967336),(1347,8486403092793753395252),(1348,119989355976491107170304004),(1350,1035926878865449012),(1351,1026930674659663941),(1352,125356406022196),(1353,15301853289),(1355,15302459497),(1356,138553766936681),(1357,125358553505876),(1358,959382732328419462),(1359,15302295669),(1360,100616589467688),(1362,100617394774068),(1363,454896551270432809),(1367,40545916528959928319303275651009159238),(1368,14315051745353585434628),(1370,4612172464368527310884),(1371,468427692459982856),(1372,4612154448320481894468),(1374,2150190453584585897409895756611588),(1376,9039976579837755703462),(1378,69822679760918),(1379,69825498669118),(1380,15053020599039849799746),(1381,495453140394049613),(1382,463926291520200745),(1383,53332421550112),(1385,63778855731250),(1386,522468140417458196),(1387,34088551628819),(1389,522470889196527684),(1390,572010485097603104),(1392,262474118076966323544475885574),(1393,617050326775963684),(1395,125356205211813),(1396,3837386691973973729321),(1397,69826371133495),(1398,125908377215123),(1400,5132053810960900509426757543903312),(1401,69822679752751),(1403,119860593524862),(1404,1071983720276615337),(1406,8523595835),(1407,8523620411),(1410,36876517584270787801923605),(1411,572016533284118608),(1412,69822679662614),(1414,13490266262),(1415,563003285440167968),(1417,69827377799228),(1419,37783211994021603106471980),(1420,138553499025584),(1421,4612154448320481894436),(1422,53331616145440),(1423,2150158270771006118243477641134124),(1427,69827176046639),(1429,69825296998447),(1431,1040453574143418569),(1433,1098981675453816980),(1434,522476387627212836),(1436,247725470584791078),(1441,37783211994028203464949828),(1447,3837386691975785865248),(1448,4280131071041889673284),(1450,139100503318692),(1451,4280113054993441464356),(1452,572025878663061566),(1455,59380607868999),(1457,9003002018100078477460),(1459,454892702778294292),(1460,4612235521360849674285),(1461,2150190453584401461496005454520324),(1462,3837359659931050491912),(1464,1026940575633997924),(1465,1040449725718405270),(1466,69827377766462),(1468,69827176439870),(1469,9003002017000365523125),(1470,1031445275377049801),(1472,33539064520742),(1473,116554742882388),(1474,69826370846779),(1476,2150187984959095415146879673450502),(1478,981902380337037398),(1479,309521886080652391837457596442),(1480,968389382095954055),(1481,7859249836836194402440),(1482,752158315127275528),(1484,14295687349),(1485,8560329699926614810760),(1486,9003038045797384519828),(1488,138546787393631),(1490,122408425186410819356295234),(1491,119688342092277903713206338),(1493,1008921229187940551),(1495,36876517584269138131869719),(1496,12148048020),(1498,5132058769975424581210929393451142),(1499,609136625549358428175966994566),(1500,3837197511650619736100),(1501,76473782561661418051313829),(1502,7674750867053080666247),(1503,1040453574143000726),(1504,990904630581035153),(1505,906210194015744717419274641447),(1506,16040730798),(1507,4612154448320548937801),(1508,117110136520868),(1509,12027664488512367419431),(1510,14429642878),(1512,896324634722041929),(1516,1153045214564835529),(1518,1139534412930891924),(1522,4612154448319676489788),(1523,14429905044),(1525,609136323133309965396133789758),(1527,1108007568553951415),(1531,53332622778400),(1534,950370033166598281),(1536,1035950523265114246),(1537,15089819494550180372486),(1538,9297915687712309362728),(1539,468430992672546863),(1541,1212551),(1543,936845491127328904),(1545,76473782561666368001245357),(1546,69826236964912),(1548,104466222522513),(1549,69825498521632),(1550,53332488675408),(1551,959370086871089300),(1552,53332622934089),(1553,92368977051688),(1554,1108003720128938134),(1556,69825297277007),(1557,140753394712749),(1558,134154714497220),(1563,522476937315917860),(1564,522469789684899860),(1568,1108001519562055830),(1569,981901280825409620),(1571,14429888659),(1572,6510329873),(1573,14362091615),(1574,67103500524395383366008980),(1575,1212439),(1576,563013732008763428),(1579,16040706225),(1580,1031427680908943508),(1583,4280086022948169146423),(1584,1013430876867518665),(1588,13490110599),(1589,1040449725517054102),(1590,1040435979809603750),(1591,16980476129),(1592,7933032307332180639879),(1595,1107986124788383891),(1596,9076870068535266394151),(1597,1031441426750709908),(1598,13490380935),(1599,119688268305299409180672066),(1601,1139534415078768788),(1602,234199826416320516),(1603,1153045214564835473),(1604,1108003719927685270),(1605,1031445275242733716),(1607,1013427027905642644),(1608,1108007568553951367),(1610,563013732344225877),(1611,562982942461566996),(1612,671100120179580978),(1613,1139528917520589001),(1614,16980304085),(1615,589329584920792348176835461254),(1616,8523538487),(1617,2576128490155799620174094440783916),(1618,14295416968),(1619,139103322226908),(1620,1040457421293019305),(1622,1013431976714674377),(1624,69827377815614),(1626,1035941177416278183),(1627,1745077),(1632,53332622778385),(1637,16980287635),(1638,981897982155816976),(1641,16980041909),(1642,1108003719927611575),(1645,1031442526463664276),(1646,4021858626415561875526),(1647,122604070322279),(1649,572025879535558743),(1650,563003286044188745),(1652,4501528025424082935858),(1653,53332421533776),(1654,57179973738535),(1655,100616656552071),(1656,563005484463202345),(1657,2515291169097210980392989583048770),(1658,122060220211335),(1660,1040455223679312073),(1662,69826371084375),(1663,572025879938302012),(1665,2576128491667288936085707345477676),(1667,10597091255186772397815503801025967503148503646252),(1668,252559716987521837668862312452),(1670,123160269398222),(1675,8412679160296561352741),(1677,2150158272886700134584118252052486),(1679,19275834343267866352692088810019897350),(1682,495453140125556784),(1684,1008926177124515936),(1686,3837359664329499680836),(1688,572013781216305199),(1689,122060220588179),(1691,118211661512887),(1692,262472305979671137239970709570),(1693,21104029996757394931255398484823957557),(1694,572024230133956687),(1698,8560329705974398263431),(1700,69825297096763),(1701,119687567288493311217205314),(1703,20605184110272661390041570891260182572),(1705,486445939528638512),(1706,1745046),(1709,963883583378350217),(1711,1744919),(1712,117102149558322),(1713,1228947),(1715,1204360),(1716,69825498677328),(1718,563013729055580196),(1719,572024229798355023),(1721,463926292795170823),(1726,563013732344258651),(1727,563013732343963701),(1729,2150158270771006118243477641109550),(1730,60480119504941),(1731,1010192321428087877940015546413),(1737,4612235521360984342605),(1738,468426593351049284),(1739,1393962651979258630728558080276634832304717868),(1740,554003234286264358),(1741,4685968447862754492454),(1742,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d40f986ab10d9 0x1fac2d3805f0086 0x1b443df84eb0276 0x14541d8805f0086) (w 0x1b2434284cb120a 0x7ce1b084868277 0x2d421d8c50f0a51 0x366436145298656)) (q (w 0x7ce28781f28da3 0x1ce61a485eb146d 0x14ec2c281431265 0x20f617a849e9077) (w 0x1f0a41fc50f17b1 0x17c3df48479272 0x19cc66a48618f86 0x310c02f8b8d10e3))) (q (q (w 0xc7418f83211506 0x137c00483bf002a 0x4ec3648c7d1402 0x85c07885129127) (w 0x14cc219892305a6 0x4ec364852d0012 0x310a09dc4991126 0x218210bcb8d00be)) (q (w 0x211a24cc13b1272 0x137c24c813b0086 0x121c32185848277 0x190c24344998cde) (w 0xfe400883768a27 0x9240ba8296908f 0x2bdc0478079005e 0x36426584db0d3a)))) (q (q (q (w 0x258c56288a0852f 0xbcc46348618492 0x21843fd87f30bda 0x17b411a88d890c3) (w 0x20b441287e30f22 0x2884406486190c2 0x21843fe88150fc2 0x364205813b1452)) (q (w 0x1b2429888470912 0x40a423c4db0996 0x143c008829700ce 0x132c26d813b108e) (w 0x3645628af6852f 0xbc03382490206 0x136c09d869d0022 0x4fc3c844db8996))) (q (q (w 0x205209fc81b0fc6 0x161c09f86cf1612 0x3bc24c8bb702d6 0x12241fe864301b2) (w 0x143c1b68531090e 0x1b2414b866f09b6 0x248c219413f8276 0x14cc364800905ba)) (q (w 0xb7449142978d92 0x10b409f829689b7 0x143400485330146 0x2faa09fc6c90a5a) (w 0x6c403c816b0cde 0xc7c19182f30726 0x23c0178af7077e 0xa5c2168011002a))))) (q (q (q (q (w 0x24275850d027e 0x1b2409d85330a5a 0x143c643413f89be 0x67c0ba8078852f) (w 0xbc3a88191193e 0xa5c62b8011011e 0x1abc13e81490a9e 0x91415f8259062a)) (q (w 0x1c8c10c84cb03be 0x89c170830b1246 0x1e9404382d70aee 0x4ec09f82630cca) (w 0x90c49e413f8d92 0x8e449e42198d92 0x1b2426d42458d92 0x10cc26f853284fb))) (q (q (w 0x4fc10c86c904fa 0x9f631584ce8433 0x1f7c14bc2f31199 0x122406c87af0f56) (w 0x122407780eb076a 0x864287853107f2 0x1b2409d813f025a 0x19411c81b4827f)) (q (w 0x13ac2f584988433 0x5d44cf861100f2 0x333414a8291046a 0x364205842f05e6) (w 0xc741e68103072e 0xb861df80150022 0x21c5b881510145 0x1e43378bb70b5a)))) (q (q (q (w 0x333411a8757034a 0x169c170804900c6 0xf343568219011e 0xefc09d802f0646) (w 0x1c2c5008011002a 0x21e364813f107e 0x1243ab8a3f00f1 0x23c0c885a705c2)) (q (w 0x4ec0178323079a 0xc441138011002a 0x20fc50083bf05a6 0xbe364870b027e) (w 0xbc11e809118dd 0xf3430082d30622 0x4400a83bf063a 0x20fc3858a0115ee))) (q (q (w 0xc2a017c6c9027e 0x5943d282d70742 0x7340eb8087048a 0x20fc3858af7005e) (w 0xbe364813f1402 0x1e632886531009 0x21e34d86150d3d 0x122424684ab0a21)) (q (w 0x13e42f986c68123 0x175c2e78d1e827f 0x238c35c847e8323 0x1e3c031880283af) (w 0x25ec26a84688433 0xb86162858c848b 0x125c09c8baf0901 0x17cc10985730e26)))))) (q (q (q (q (q (w 0x238c45889d30826 0xc562eb86770c9a 0x93c10884790521 0x127c65881390e2e) (w 0x125465187490e8a 0x193433b83150a0a 0x121a18ac5d7079e 0x2072219c31f0642)) (q (w 0x1a9223cc81f00be 0x1dc42ef4497883a 0x105c56544ab8e32 0x133e27a8a108997) (w 0x136e33d86790ae5 0x23fa298c2cd0615 0x10c434454f978e 0x51c2c0458d80be))) (q (q (w 0x19bc1b385df8286 0x10c3a7469b8f86 0x13341df469d900e 0x27c2f687868d3f) (w 0x76c0078013039e 0x51c0a18a3e8d5b 0x1a7e26e869e8d5f 0x1aba005c3c90015)) (q (w 0x27ec3ed46b986ce 0x12cc043474f8ef6 0x165c064475788d6 0x1dc600187be8193) (w 0x3c44178c010919 0x1d5a3d2c4430ce6 0x3223abc3250a8a 0xefa064c5870b2a)))) (q (q (q (w 0x24e43c143bf8892 0x211e26e8cac8f5f 0x116a1d9c0bf0765 0x301c47f48618876) (w 0x1f543da86230872 0x116c25e8d4e9127 0x9cc15381e91126 0x9243ea87b514ca)) (q (w 0x16541c548938cbe 0x3260648002915b 0x1240308a17002d 0x3582463c00f0026) (w 0x1df412487df05e6 0x2c32475c00f0026 0xe4c14887a701b2 0x49c29248f58492))) (q (q (w 0xbcc3c041278a3e 0x3c00988f51227 0x1c9c33e878091eb 0xc9c10a856b0e0a) (w 0x12446388ad065a 0x50426381b5083a 0x257c47587d50286 0x92414880e101b6)) (q (w 0x1ddc2ca83930f4e 0x15ae007801311ea 0xbc3e387d70f01 0x1702456c00f0026) (w 0x64426d8387160a 0x184452585690ada 0x5c20e88ad0fb6 0x5e42b582270486))))) (q (q (q (q (w 0x257c3d380db01c2 0x9243da83930522 0x165447580c90f06 0x4c32988f50eee) (w 0x3c0098913001e 0x1e9c3568aea802f 0xbcc27e81b102ea 0x6462848a3482f3)) (q (w 0x24e43e1877b0fb6 0x1f7c00780130f0a 0x32c435489cc8ad3 0x5c2b4456b8bda) (w 0x1e141798cb0802f 0x1efc06487831272 0x3c0a281411792 0x1f6c3c087ab0026))) (q (q (w 0x3260078013002e 0x1eac16b86650aed 0x15a200bc0170192 0x4c3c087bb02f2) (w 0x13ec28f40c9801e 0x15bc30e8d6e82f3 0x17dc064834d0b2a 0x1f6a064c0170fbe)) (q (w 0x1dec28284fb91c6 0x13ea2b4c00f0026 0x15a43c1802f0a16 0x3243e387df0bee) (w 0x5e00b800f0026 0x17a40a381411381 0xefc5da40c98ab6 0x3c009858506da)))) (q (q (q (w 0x183a1dfc1470286 0x13ee0a181450ce6 0x31b43c384cf0fbd 0x50c00781450026) (w 0x1eba267c4fb0f86 0xb9c45887db0ef6 0x3c26787df09fa 0x3c00987850026)) (q (w 0x1f543da808c899f 0x3c009877a811b 0x13ec4f987da89f7 0x12040468623065e) (w 0x5040e780c8811b 0x277c15540c9828e 0x1da402882b3071a 0x2a243bc80c90b5e))) (q (q (w 0xd4c25f87490e8a 0x10f4242851f0696 0x1a2446084810f9e 0x1f543da81470282) (w 0xc3be86670832 0x1f2c00780130b4a 0x1dec3ed408d811a 0x2360078013011a)) (q (w 0x1da42dd8a730f25 0xace00780130eda 0x1e4c04481570651 0x89c1598cb7098e) (w 0x1ed43b685cf0c26 0xc3be864d0faa 0x55e00780130b4a 0x2994124868f0c51))))))) (q (q (q (q (q (q (w 0x2abc3c9847b0636 0x55c29e86670392 0x12fc25b82070d4e 0x1df45fb851f0966) (w 0x1f6c2d280030c9a 0x23407380df09f6 0x106400781450026 0x1a9c236408d899e)) (q (w 0x110c20c851f0966 0x4c04687830efa 0x1df433380df801e 0x15820abc00f0026) (w 0x1abc2f08349128e 0x17ac3e7866f077e 0xb743ef8af10bda 0x12cc25e87db0cc2))) (q (q (w 0x51c0a081570a3e 0x4c04687830832 0x1f3a0abc5a5001e 0x2bc42f685eb0d5e) (w 0x224c4af42078fbe 0xeac3c38c030ada 0x4c2f583ef0b0a 0x1ed40a38143001e)) (q (w 0x8da159c3490faa 0x1c3c30e871d12d6 0x1f7c20986c115e6 0x182c69285d30112) (w 0x18ac33287930566 0xd2401682dd040e 0x12ec25a8ab70fb6 0x1f541958365132a)))) (q (q (q (w 0x12cc5fb808d0f06 0x4c0ab876d0a3e 0x106426785a5001e 0x2240ca8236811b) (w 0x1c7464f838b0b72 0x1c3c3e783e507de 0x17ac6bf849b11fe 0x184c3058a1f0412)) (q (w 0x1e4c25f84b70b9e 0x50c331866b0fb6 0xdf43ea87b5028e 0x3c009876d0832) (w 0x80e10182368113 0x2343be808901bd 0x1db43278bf70a3e 0x4c20c85a502ae))) (q (q (w 0x13f43ef4089801e 0xbac5c240898112 0xc9c2ea88b6811b 0x55e2f68aea81bf) (w 0x81e2b88bcb0add 0x1f743c28aeb0fbd 0x1f3c1b386b90bd6 0x50c3bd8783002e)) (q (w 0x3c00980890f76 0x2ad419283bc8567 0x33c40a887c90efa 0x1f3c04f87690b4e) (w 0x3c0ed81cf002e 0x1a6a194c5cf0026 0x5042d689450ee2 0x9ec1948792877b))))) (q (q (q (q (w 0xacc3ed81410582 0x169c1de876d017a 0x76c0e7809f0ed2 0x2243dd80170f9e) (w 0x4a2194c00f0026 0x1eac5e487bf097a 0xef43b6832910a6 0x1f3c04f87690b4e)) (q (w 0x5040a281cf002e 0x4c04487bb03b6 0x2f415987db001e 0xca6326898a8253) (w 0x27c1de85a70ed1 0x73c3e580170f9e 0x4c04487bb03b6 0x12f419443bf801e))) (q (q (w 0x1eac5e487bf0653 0x1f3c04f87691282 0x51400981cf002e 0x173c0ed8141001e) (w 0xacc3ed8129077e 0xe4a044c0890f76 0xf4c04e409f85e6 0x23e2094c34307ba)) (q (w 0x1f7a064c5870192 0xe7a0e7c9f50cee 0x1f3c3dd87a70cde 0x50c2c785a50b4e) (w 0x3445d841db828e 0x2942ef42b38282 0x163c06487cf0c56 0x7540a381430b0e)))) (q (q (q (w 0x50c0a28c6c814b 0x1f7c3c280c9949e 0x3c009877b0fb6 0x1e1c1a8856a828b) (w 0x1ddc18a8785028a 0x17343338561067e 0x27d434c86970f96 0x1ed40a381430282)) (q (w 0xacc3c986530faa 0x1df43ed87df0cee 0x4c3bd80a50006 0x3243ef4143801e) (w 0x3c009877b0fb6 0x4c007874e8193 0x3c3ef80c90f0a 0x2362064c7cf0026))) (q (q (w 0x13ac6818b270366 0x3242f68a351b26 0x50c16282c309b2 0x19dc05280030efa) (w 0x1f1c3ea87b50fbe 0xacc3c986530112 0x3c009877b0fb6 0x36414b8784814b)) (q (w 0x32635f89b5105e 0x85421a8d3b08b1 0x38406d848b109a 0x140c28588cd01b2) (w 0xef43bb88b305e6 0x92433b87d50f6a 0x194c33780c90f7e 0x3c3c187df0d7e)))))) (q (q (q (q (q (w 0x34f469d41438026 0x1db42e781cf134a 0x1e1406487bf0286 0x1f6c33786771272) (w 0x1ed400b802f0f9e 0x1e4c04487c70faa 0x2943c181db0566 0x3e00780130fbe)) (q (w 0x1e1a044c5d50d29 0xc8c2c3858f0b02 0x37a052c00f063e 0xbcc3c240c98982) (w 0x37a0a1c0f101bf 0xc8418f848d0ce6 0x180206fc143001e 0x5162c0857b0442))) (q (q (w 0x24820a3c6771349 0xe8418841b38b26 0x19ac23441cf8616 0x166419b8b7083ab) (w 0x19a45b841db8b0e 0x10ca159c59903b6 0x13ac65887870cde 0x37c007877f1162)) (q (w 0x2de21dec02f062b 0xebc1de8d2901be 0xefe00783bb076a 0xed41d783bd13ad) (w 0x1e121e9c00f0776 0x19240b582570362 0x1e1c2f5866f0b0a 0x19d41e9892b0d8e)))) (q (q (q (w 0xc8418f8323077e 0x3c18a866501be 0x19cc5758784862b 0xefe33787870bda) (w 0x1dfc1df802f1a51 0x19bc3c385ed11e2 0x3c1d783bb076a 0x144424843bf81be)) (q (w 0xed4190831f01e2 0x1e1a1e9c00f0776 0x13ac49586c714ea 0xa440b580d90922) (w 0xf4c3c2824912be 0xc8c18a8793077a 0x37c0078321063e 0x1a9c23540df877e))) (q (q (w 0x37c3c043158966 0x1df43538c7a81bf 0x2ad405e8a12877b 0x1db42e781511282) (w 0x169c001877d077a 0x37c5c68321063a 0x3c1dd83af076a 0x37c5c6877b0efe)) (q (w 0x3c1dd83af076a 0xebc1da83bb036e 0x13cc47f43bd801e 0x148c10484bf096e) (w 0xefe30586130a4a 0xf4e007831d140d 0xeec0db84671375 0x1da400783af076a))))) (q (q (q (q (w 0x30b20dbc3d3077a 0x3c0db8321063a 0x5ac4688784836f 0xc2c780a50512) (w 0xc7c18e8b710d7a 0x2e343be83bd0ed2 0xeec06f81b7042e 0x29600783b5075e)) (q (w 0xc8c001866d03b5 0x85c3be8b8d063a 0xed41d783bb01be 0x98c052853d001e) (w 0x161c00140a5836e 0xeec06f8b8d014a 0x1df400783af076a 0x12cc5bd40a5836e))) (q (q (w 0x28c43be41b78cd6 0xc8c3bd82b30006 0x37c5c68321063a 0x3c1d783b50776) (w 0x27b2052c0a50f26 0x7f42b081db83ea 0x95619582548513 0x16142bd81870b71)) (q (w 0xef626c84688567 0x34a420c84ed0a3d 0x26945b88667077a 0xc8418e8679062a) (w 0x1dfc2d280030efa 0xed406f8b8d0ef6 0x29400783bb075e 0x8ac676819e862b)))) (q (q (q (w 0x16bc15487690ae6 0x11dc18d87870c52 0x1cd40a4801d06a2 0x352c33383370ac2) (w 0x2dc42e685d509e6 0x269434c86950a3e 0xc7418987670646 0x1694001877d0c9a)) (q (w 0x37c5c6877b0efe 0x3c1dd83af076a 0xef60528419062a 0x1214197829d0f09) (w 0x14641a58d2d0566 0xefc38988ff0f0e 0x35fc2f582090936 0x1db42e7860b0c26))) (q (q (w 0x1a9c238862b0cce 0x12fc0db87930f8a 0xc8c20c83bd0966 0xc7c18e83130ece) (w 0x1df4326837d0642 0x1dec3bf85a50006 0xebc1da80df171a 0xc54052800f0776)) (q (w 0xc503877c836f 0x37c5c680a50b4a 0xc741dd83af076a 0x6dc69484d9001e) (w 0x2e342d280030efa 0xeec1d783b501be 0x30720dbc0a5001e 0x37c5c680a50832)))))))) (q (q (q (q (q (q (q (w 0x3c1dd83af076a 0xa744458d28853b 0xc3be831d0d4e 0x37c5c680a50b4a) (w 0x3c1dd83af076a 0xc3be8a13053b 0x37c5c680a50b4a 0xc741dd83af076a)) (q (w 0x7543c98c99001e 0x188414e84b30d1e 0xc326877d036e 0x2943bd85a50efe) (w 0xebc19080df171a 0x3c1dd831d076a 0x37e2878c90814b 0x238a0dbc50d1921))) (q (q (w 0xc16182829d8be6 0x2adc5af802d1711 0x12ec25a8419132a 0x3b43c143138656) (w 0x35460f431581d2 0xcbe02b87828647 0x2a9a1ddc05b0f05 0x1a8c13f43bd9356)) (q (w 0x11621dfc6650c82 0x1d120ecc65b03b2 0xffc04b43d38696 0x8ec1664097813a) (w 0x7440fa8a388477 0x18844fa43ff839a 0x1e045c8882c8867 0x52413b8aed11ca)))) (q (q (q (w 0x21d466d80bd0886 0x131e069887488cf 0x21d4221866709c6 0x131c5e680fc899f) (w 0x11bc1928ab689f7 0x131c43286670886 0x133c447887508ce 0x25ea267c4fb0092)) (q (w 0x2efc24684a50802 0x133c414866f09f7 0x1f7c237846d179a 0x119c43a86670886) (w 0x110c27d4467898e 0x101424444c78cde 0x1cec5db44cf8806 0x19bc1b689d489f7))) (q (q (w 0x15ae48f88a08ad3 0x3132262c48f0989 0x15de221850d0992 0x19ac23181db02d1) (w 0xf642628b9c83b7 0x76e221857703b6 0x238445088f3123d 0x226432784430292)) (q (w 0x18ac48343d9864a 0x76c1ec8b9d068a 0x15aa0edcbcd0886 0xdcc11743d98c9e) (w 0x76c221866f091a 0x76c47983d883b7 0x119c19288990292 0x22aa0edcbcd10ea))))) (q (q (q (q (w 0x12cc331822f84f2 0x22aa13cc46b08de 0x11a21ecc64f18a2 0x22841ec866309ca) (w 0x12321ecc4430292 0x138457b836d179a 0x8bc33784430516 0x110c0a484690966)) (q (w 0x2f44e5422f87b2 0x205445585cf04f2 0x524117866b0cc6 0x2a4c44c864f0886) (w 0x76e43a846703b6 0x280a0aac15501fd 0x974156422f8a76 0x155a12ec1870842))) (q (q (w 0x34c08242798586 0x55649d81548517 0x160c1ff89e502d1 0x302c0d780f7088e) (w 0x55414381051376 0x239413b41af81fe 0x5240aa81af017a 0x1e8a0aac1db10ea)) (q (w 0x4140308c4b1982 0x223c06989bb10ca 0x55643a81db02aa 0x6be43a8cb71029) (w 0xc1c49d828705f9 0x7440f881f501fe 0x34c1318165039a 0x55643a8155035e)))) (q (q (q (w 0x192a0d7c3c30671 0x14344c441db881e 0x7d6268846c83e3 0xdc213bc61d0d19) (w 0x152c3148153087e 0xce6069888a855b 0x11b21b8c4d90a55 0xf663358447019e)) (q (w 0xffe0f281e304d9 0x11b2210c0b1063d 0x136419c8c0b153a 0x119e5d2871688c7) (w 0x1316065805d0f25 0xe7c3c9895b0095 0x14ec6a2866f0546 0x2a4409a89090cc2))) (q (q (w 0xf54051439f8b0e 0x323a252c4a507f6 0x17cc37143418682 0x3bc075879289a3) (w 0x2e9c33e89d289c3 0x15ae39e873f0e42 0x5ac1a4891d0549 0xd7a2bbc5710ade)) (q (w 0x16a44ca8ab7009a 0x173c16745958832 0x2a3428488e2859f 0x177e23a869d1026) (w 0x15cc47f8b691829 0xbd417685030a16 0x19344788d93146a 0x165c40787ff0cee)))))) (q (q (q (q (q (w 0x17a6546880d0fc2 0x201c2f4802f1025 0xec405145df8bbe 0x17de17686e28bd3) (w 0x174c60a81e3186d 0xdcc3af460f8c9e 0xd9c2c4880c8c97 0xbc405546658692)) (q (w 0x15ac103466d85d6 0x16a411886128d1b 0x1a6e2f588e28d2f 0x8ee1c0823b0771) (w 0x28a05dc2610175 0x1922122c667048a 0x2b4058848b095a 0x131c05b864884c3))) (q (q (w 0x984236846f0952 0x14ec33786670886 0x9862d28802816f 0x2cbc1b384a50729) (w 0x98419f8b7d1212 0x20121caca910b0e 0xd121dcc8070006 0x102c6b444a98cce)) (q (w 0x205426f88090966 0x131e3398bee895b 0x255a351cca90269 0x1a8c1b581350386) (w 0x10c454885870f56 0x204a351c90907aa 0x1a8c3fe88091186 0x12b41ea84e9076e)))) (q (q (q (w 0x133405146a3902a 0xf5413084230d53 0x33e405146a38d46 0x14ec19b46ad8846) (w 0x161c548833f0cce 0x1a8c13084ad07aa 0x307440446a39212 0x102c05184230d5f)) (q (w 0x2cbc40383d50966 0x132435746b9894a 0x102c59788070d72 0x121a357c4a50966) (w 0x1ab41b384e9094e 0x201400188070cde 0x12b41ea84a50d5e 0xf5435446ad8d46))) (q (q (w 0x14ec56084968d53 0x184c0b585451016 0x14c0d181a5142e 0x153a357c7e1046a) (w 0x19e433d822d0466 0x173c4d286130c3a 0x20544fd8806845b 0x16bc3fe857b0cde)) (q (w 0x8b4405853b15f2 0xf94205880f0ffe 0x109c3c783f907fa 0xfe4213878f0d5e) (w 0x12cc20586a907fa 0x200c25688130d46 0x102c60e422d8d5a 0x8b440484b30467))))) (q (q (q (q (w 0x201c33783e28a9f 0x2eac1db84e90a9e 0xf54252822d0862 0x23c2116c6ad095a) (w 0x20541f1c2f3151a 0x1aa617988f08a9f 0x131e263854f0ff9 0x17342ac85cf1015)) (q (w 0x205431586370dfe 0xe3c1c884e11312 0x12941ea87ab079a 0xe3e25688130966) (w 0x108c05184a7098d 0x204c11684a507aa 0x230c40a4391895a 0x1ff41c88809094f))) (q (q (w 0x12941c7848901e2 0x117a1c7c4ad1026 0x23521c8c0bd064e 0x32c4160861105ce) (w 0x149c40a88d3151a 0x203435184b30816 0x131e2568813045a 0x32c43fe81ed0cd9)) (q (w 0x205433988d3160e 0xedc2748443090e 0x203c26384311756 0xf5425284b30816) (w 0x8b4406838f0d46 0x201a116c4ad1026 0x8ce259822d0466 0x201411984d91011)))) (q (q (q (w 0x1a8c11688070006 0x8ce29b89f2845b 0xe3e23584a908d9 0x1d6a1eac2f30a85) (w 0x12962a3813f0bea 0x147c40282811011 0x1a741e483c30662 0x2022198c3251026)) (q (w 0x201419a82810832 0xa0619288130d3a 0xa044bb8665000d 0x78c3f086130816) (w 0x1c7c47f8733029a 0x151c19280230662 0x17d42f98a8d0eb6 0x104c40787ff049a))) (q (q (w 0x1b1433e861d0d8e 0x22cc409869d05e6 0x138447040078a7a 0xcc61cf869c8503) (w 0x1a1419ac2dd0d69 0x2a3440a439f845a 0x149425d84b519e6 0x1b943c788090266)) (q (w 0xf941fe84250846 0x14f419887ff0146 0x8b45be88050816 0xcd21e1c6890d3a) (w 0xf0c10dc21b0c7a 0xe7e1168661073e 0x12b62f586e51519 0xb7440a84fd15e2))))))) (q (q (q (q (q (q (w 0x131e34e86610662 0xf0c26387251011 0x102c116839f07ae 0x8a42f4439f8d3a) (w 0x8a634e86c90e16 0xf0e3eb8a4d0f1d 0xe7c3d583cd102a 0x13a634e82291012)) (q (w 0x86e33085e10435 0x8c440687c10fc1 0x1ff430e88ff040e 0x2bac3608afd1656) (w 0x1cf41be847509fa 0x10443ff880f0e42 0x12b4263860d082e 0xb7435a88150b9a))) (q (q (w 0x1a7424986610662 0x202410d84e90d0a 0x8a6269821b8452 0x1a7427383cd0785) (w 0xe7c11488150f56 0xbc404421b8436 0x1a7210dc69d0436 0x13141cb4229805e)) (q (w 0x19cc0788576873f 0x1b1c3fe861d05ce 0xcc434e892113a6 0x20342d987e109fa) (w 0x8a4404821b0b5a 0x86e34e8815095a 0x121c1e1c3490add 0x1602262c4350c46)))) (q (q (q (w 0xd9c29d85ad0442 0x8862ff86010cde 0x1222263c05d072d 0x2ff408144e986ce) (w 0x138434e844b0f56 0x13f440a45278d3a 0x1c43887fc8a87 0x202c198869d0cca)) (q (w 0x13f4293821b153e 0x86e1148809102a 0x268217bcc1905ed 0xfbc1c34331864e) (w 0x13e420686c10a4f 0xe34016835e8a9f 0x3bc6aa4577870e 0x17a648a89ba8b67))) (q (q (w 0x17fe29d85af1a89 0x40a332c9fb0ff9 0xbcc3fe466d81de 0x1ab666088028d47) (w 0x14fc265808d11fd 0x14fe2f685370c1e 0xa82357c37318d5 0x1ae6339825f01e6)) (q (w 0x122427583d51029 0xda43fe828101de 0xa0640184431722 0x18ac3c980cb09c5) (w 0xf5627084430916 0x204c4598be70ff9 0x13ac3c980cb1906 0x177a1eac44307aa))))) (q (q (q (q (w 0xf54077805b0d5e 0x204a1eac8150886 0x129e3fe84a7193a 0x1e4c253825f0fcd) (w 0x200c140806511c2 0xdb468642818886 0x129c3d2882f13b6 0x129e140837d0a2a)) (q (w 0x18ac19289670919 0x32c253846d08d6 0xe5402484430f26 0x13ac66043958502) (w 0xa0402b8cf50f1e 0xf544044281872a 0x2452140c4e10502 0xf0c2444395889e))) (q (q (w 0x113c48a81008787 0x122a080c4e10502 0x14fc67942818cde 0x2a3420c8cb1027e) (w 0x2b1c406880f0ffe 0x12363268cfe87ab 0xa8a112c2250c01 0xd0a151c53b0b5e)) (q (w 0x1b7434844a787ba 0x1862271c32b0b9e 0x3a43be43e787ce 0x189c5b3453f81da) (w 0xdac1d445df88ba 0x7ec4be46198ce2 0x19a429d81630ab6 0x14ec0b183db0b5a)))) (q (q (q (w 0xae459943db8cd2 0xae405c8a588573 0x2962059c6690166 0xaec15f8b33015a) (w 0x14ec33880b30c92 0xf6a059c66904ae 0x156c0fd8283019e 0x14ec0c581df02c6)) (q (w 0x2cc009866904ae 0x2b411282a48173 0x15f4501840304ae 0x33e338853b0172) (w 0x58c2ad81fb0505 0x29540ef418b8cd2 0x2e42be80cf0316 0x14ec33880130166))) (q (q (w 0x63c1da40b384ae 0x19c43708581028a 0x3c05982570a76 0x19c41b983a88167) (w 0x33e22489688173 0x15e412b86ed0dc1 0x2ce33880b3001e 0xb2c16f8a551075)) (q (w 0x95c3388b331332 0x62e059800f0cd2 0x19a410282df130d 0xa0e0768a5083f7) (w 0x95c1bc8a5503f5 0x19c40c78585001e 0x7ea059c0b30a76 0x3c3388a5914ae)))))) (q (q (q (q (q (w 0x7ec05680a483f7 0x1fb2059c18b0166 0x212a0c5c7eb00be 0x12e404241fb8656) (w 0x32c1da40858872 0x132426a808e854b 0xb401589a28573 0x202c4f988128577)) (q (w 0xb2e6508874857f 0x19a413f825b0149 0x1bfc1e38cdc85bf 0x84c471400b8016) (w 0x163c3a943799162 0xf6e26b894a8753 0x108218ac0f10629 0x19646bf44218282))) (q (q (w 0x6de22481b68ab7 0x263a2bcc6571929 0x196c294458189be 0x12ae2de84aa8a53) (w 0x9da170c65905c1 0x3bc0a142778c2a 0x185607688428287 0x762324c5a30f61)) (q (w 0xc5c54441d98656 0x37618b80dc8d7b 0xaca18bc6670afd 0x19541de42b38ce2) (w 0x15fe2d485d8877b 0x125a126cb350499 0x16a43524497832a 0x114485839a8b53)))) (q (q (q (w 0x2f40018587014a 0x17660818d67020a 0xf2c3b046a580ca 0x1b7600180e911ba) (w 0x358a370c5a70ff1 0x176402e80a50dba 0x163c44f45d98d4a 0x1d1424f87168d4b)) (q (w 0xf2e1e5882a8dbb 0x218a17ec2fd1855 0x27ec3d646ed8b4a 0x161c3a8847512aa) (w 0x1bb42fe8a970a76 0x18a2387c00300be 0x75a38ecad30e6e 0x1dcc38781890a12))) (q (q (w 0x17c3a885fd0dda 0x75e0018587086e 0x2cc40144378bb2 0x2cc3f045d99036) (w 0x17662ec85ab0fc6 0x253a387c1e50919 0x1934162848d03d6 0x15cc26186fe8e4b)) (q (w 0x1a6239bc71f0eb2 0x1cee16086770ca6 0x67a3a7c05f10d5 0x180c28f47539672) (w 0x13ac5df475991c6 0xaa415382908ebf 0x14ec2d688de8ec3 0x10c43647678cde))))) (q (q (q (q (w 0x238a3b6c87b00be 0x2221f6c3ed07de 0xfa447140898792 0x175458f43e987d6) (w 0x1a6434a876103da 0x1fe402187ea8ee3 0x1dee25987028eef 0x1df62cb8175117d)) (q (w 0x1e1622284c90e99 0x9723d2c653129d 0x22ac2c383cb0ace 0x1bb403286a51532) (w 0x1ef212ec0030dc2 0xf2e0d0819f046a 0xaea2b3c14f0db5 0x3ac3bf42bb8052))) (q (q (w 0x29f445e46a581de 0x35407f8c0b0d4a 0x1a9407f40d58cd6 0x354439825d1102) (w 0x10ec10a40d581a2 0x1a9622f845b0872 0x2d42370c0ef18d1 0x1c122c5c64f0b16)) (q (w 0xcac22f8691079e 0x1dfe20f89368ddb 0x200c10c86e10d01 0x188c19282be8d03) (w 0x24540198a071916 0x204c40784b3096e 0x10644018411082e 0x187c33c8032857f)))) (q (q (q (w 0x105c20882bf0d2a 0x193440786130832 0x1d32019c0031026 0x8b421580a3088a) (w 0xcfc0318397084a 0xafe48a8aae80c7 0x1a44376861f0a9d 0x3ec05e88150dde)) (q (w 0x2adc024804d01e2 0x404402832b0c92 0x14f4407813b1012 0x193c10d88030b3a) (w 0x2012212c8130d3a 0x40434e442b8202 0x8a611488128ddf 0x1bb430f854f1029))) (q (q (w 0x200c195880f0d22 0x19bc13447af8436 0x5d40cc880d0a96 0x3214149419982d6) (w 0x1896195854b0c4a 0x1cfc0d3849b0b29 0x170c1f787490e0a 0x1ebc312819d0a82)) (q (w 0x1ffc40785d10ba6 0x1343248adb08ea 0x10644c983490332 0xcac1148809156e) (w 0x1a7421287fd1006 0x204c10d85b90c9e 0x6662ce81950a7a 0x66442585290625))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc40782291012 0x1674195869d08ea 0x10ac409821b1006 0x2ac20ccc8130d3a) (w 0x54c33c82770e3e 0x167455a89a5010e 0x352405541a78b9e 0x10bc1b842779626)) (q (w 0x2240ce838d1006 0x141469c8b5713f2 0x1ffc40786770dfe 0x13ac40488050b3a) (w 0x6642e786551afa 0x1bfa189c2350f1e 0x14ac40a83718966 0x145c0d343ef9012))) (q (q (w 0x203c27583ef0832 0x27e420585cf0ffe 0x1f320d3c59d0332 0x2ac19c814d064a) (w 0x205458985c91a92 0xfac0d380331012 0xc1dc86470c26 0x1a242ce880f08ea)) (q (w 0x692019c1990b9e 0x53417983ab0302 0x26fc15380ab1a7a 0x205433b8b131162) (w 0x16743ff880f0982 0x40440285cf0af2 0x5360cc8033100e 0x5340c0c1471029)))) (q (q (q (w 0xd9c1cb414d8332 0x2ae44018219064a 0x4044028365083e 0x12cc0c041a78816) (w 0x13ac0d388090a56 0x201c309840b029a 0x20342e7859d0066 0x13843af40338332)) (q (w 0x2c5c58986e31a92 0x1eac40a86771a7a 0x173c32a87ff101e 0x8c41158199101a) (w 0x167422783b90066 0x6060c08198829b 0x1a3c2a387570a91 0x201432a859d0c3a))) (q (q (w 0x6640c089150b9e 0x13d46a44181829a 0x6044fa80ab102a 0xcc118822b101e) (w 0x5344028101100e 0xc4c13b40ab8332 0x40440380ab102a 0x8ac118814d100a)) (q (w 0xce0cc880f0066 0x2ae25e8a071009 0xcc0cc82cf1029 0x2ae25980aa8067) (w 0x202a0a6c34b16d9 0x282c14f41818066 0x1e4c5df825f09d6 0x205433887ab0c2a))))) (q (q (q (q (w 0x202409d881301e2 0x69e0c787928333 0x1e4c0c78a0b0535 0x205455280ff0196) (w 0x201c21b88050a12 0x202409d88130332 0x1bec0ad4199902a 0xd7c2c2873d02d6)) (q (w 0xe1c028804d0692 0x56e20c8565156e 0x22c41ba82e71a6d 0x86c40988150772) (w 0x65440a813509fa 0x198460942778332 0x12f440982dd059f 0x10642e3851f0966))) (q (q (w 0xee407886b70a86 0x60413b88030bb2 0x65414387ab100a 0xa6a13bc8150332) (w 0x171c17389af034e 0x201c27a86711162 0x1a7440988150332 0x9dc333853b0202)) (q (w 0x1e4a0c0caa50302 0x61c0e187dd06e6 0xa6a0ccc1810fc2 0x1f840c381a7949e) (w 0x1a7440988070302 0x60655288150332 0xc5c2ac83df066d 0x4d41dc8667067e)))) (q (q (q (w 0x190c1ba41998d3a 0xc4e48a811884ef 0x8ca18bc6330d69 0x357c2404365864a) (w 0xf7e23a83b909ee 0x48c08d8b8f1579 0x2d3c24287b90a3e 0x10fc15686f507ce)) (q (w 0xf7c313861f087a 0x247c2ed85dd02a6 0x202c29b8d730b16 0x1ffc4078325067e) (w 0x1a74409864d09ee 0x60440685970772 0xf1c34a411b88ea 0xd620a9c4bf0a3e))) (q (q (w 0x13dc29081330432 0x204c1be811b0156 0x165c00184750d3a 0x2052055c181101a) (w 0x2ac08dc80313e2 0x1a744098181101a 0x46c40640ab88ea 0x11d434e88130302)) (q (w 0x11d42c783b88237 0xab622785e88433 0x2ac3f0811b0432 0x1ab2055c181101a) (w 0x46e40985430436 0x201408d84bd0efd 0x46e05588070202 0x46c28f84190d01)))))) (q (q (q (q (q (w 0x201c0808805097a 0x205208dc5430156 0x213c40680f1074a 0x204c2a181810436) (w 0x2ae05588070236 0x183208dc50b0bed 0xbd42b988ff0e1e 0x364c281850b05da)) (q (w 0x203c33b8a8d1962 0x204c326880d0ffe 0x20240c089090276 0x205210cc8150156) (w 0x204c4068219146a 0x2ac40481810276 0x2ac46187fc8157 0x35a210cc8090303))) (q (q (w 0x5942b043598832 0x1a5c0ad85cd064a 0x14ec47f81e10462 0x17ac2fa85f30cde) (w 0x6cc2098af1101a 0x12cc25d84b50a32 0x204c33082dd06b2 0x1ff43ff880f0432)) (q (w 0x202c40280030772 0x106405581350066 0x240a0adc8090fc2 0x1bf43698173009a) (w 0x86605587fd0ffe 0x56e404815b1835 0x238c1788d9308cd 0x12f433b86ff0bae)))) (q (q (q (w 0x12b440988f1011a 0x203c0ad88030436 0x1e440287fd0ffe 0x4d4019880b0772) (w 0x56e05587e11012 0x20521dcc5d70d2d 0xd442fd415b82b6 0x1d1439a8779003a)) (q (w 0xf1e27984ed1a96 0x22743bc8bc31701 0xafa1efc8ff0e8a 0x12cc25b83df0696) (w 0x182c10483c70a3e 0x113c3ff880f0c26 0xee440586670c9a 0x82605587fd0832))) (q (q (w 0xaec028849d0381 0xd2c0a684f3003a 0x7dc3978312829b 0x2adc29d83250ac2) (w 0x86400e8051150e 0x12cc25b87490e6a 0x202c407849d0a3e 0x1f8420c814d06fa)) (q (w 0x7063ff80ab0ffa 0x5b469282130529 0x11f410885730456 0x1cd400e84770636) (w 0x5340e084ed1a96 0x1ffc40782090b9a 0x1f843fe864d089e 0x106440586670156))))) (q (q (q (q (w 0x7425f8c1c803b 0x7608088070832 0x6620a6c0e50ef9 0xe7a0ccc5ad0a76) (w 0x31ec574822d0692 0x1ff432185350e9a 0x70619f80ab0fc2 0x8d430982b5033d)) (q (w 0xd240a641f7883e 0x7040fb878f00c6 0xcfc0cc880d02ea 0x202c333801d1006) (w 0x201c05587e10ffa 0x20240ad80330202 0x4d440481810fc2 0x760ad86ef1026))) (q (q (w 0x202410d81811025 0x15ec5e885588067 0x17ac546866f0a76 0x1b0c30f833080c7) (w 0x14f4330806319e6 0x40403c88050ffe 0x18e20c8813158e 0x202401983591005)) (q (w 0x1ff427e8006826b 0x984003c80b0156 0xcc404810100f2 0xbc40f384aa829b) (w 0xf5446c808d12e6 0x16bc406808d951a 0x98425d814d0a7a 0x7409a8805097a)))) (q (q (q (w 0x106408080ab0ffa 0x53601988031012 0x2ac3fe85650119 0x2ac351408d8832) (w 0x714210811482b7 0xb4c19280cf021a 0x60c02583870146 0x15ec2be834906da)) (q (w 0x18c67985e10bd6 0x14ec151815b027e 0x234406866f0bfe 0x1ffc3d5853d0cc2) (w 0x98440984b50976 0x4d42598805097a 0x202420c8101003a 0x1c0a680331006))) (q (q (w 0x2024080807904c2 0x2d6440940078066 0x202400388070d3a 0x205405587fd05e6) (w 0x1a441a48550800f 0x79c101401d932a 0x1a019c60b0c22 0x115c37f404b8452)) (q (w 0x36458440638c06 0x1ff424c848902d6 0x1e62f588150156 0x205413084ad1521) (w 0x1ff435f8078811b 0x1e602588150156 0x205402580ab0cc9 0x205203cc079100e))))))) (q (q (q (q (q (q (w 0x1ff403c804b0d52 0x2ac3fe83e30156 0x201a025c8150096 0x2b5a03cc815144a) (w 0x6407e80c301b2 0x2f405587fd0092 0xe2c03183888147 0x205402583490146)) (q (w 0x180c1b8852a80c7 0x84437140a38816 0x1bfc309845103ca 0x17cc2fa864d091a) (w 0xa4401487048187 0x30c2b9824f0422 0x28c1c58387065a 0x1c03184e30272))) (q (q (w 0x193405587fd0bea 0x1d2437588b109d6 0x2c3ff880f0be6 0x140c0258349102a) (w 0x4041b388051006 0x159402588b100f2 0x2ac3fe82f3102a 0x111c3c9400b902a)) (q (w 0x10dc4028785048a 0x2341b1836b100e 0x1c00582611522 0x2ac3fe86a90096) (w 0x1e0038229102a 0x15bc30e82f30d85 0x12c1a480ab0ffa 0x242440a8a8d101a)))) (q (q (q (w 0x5b43a94007800e 0xa616b80068017 0x12e0db80df0021 0x1b72031c0430e9d) (w 0x1e645886c307e6 0x23645c8c291945 0x274a051c6af0149 0x32c05240ab85fe)) (q (w 0x33e2e787c88187 0x21ca06fc0ef0d5d 0x328a080c88104ba 0x1c9432988b102a6) (w 0x19ec418410d8cee 0x136429641358586 0x1d841058710829b 0xef20adc2930522))) (q (q (w 0x27ac23541818966 0x2920c1c4b30d26 0x6663e98367098e 0x2334149820b02f5) (w 0x174052417b8492 0x36414b41b781fa 0x71606380a48383 0x2920f3c4d511f9)) (q (w 0x2920fbcc470dc2 0x97c05242039816 0x2dcc3f38b910413 0xa105c0f10886) (w 0x3cc05242198752 0x3a4052421b81ea 0xd8428784088453 0x220c21b8874845b))))) (q (q (q (q (w 0xec01c829a848b 0x276c0f883cc8077 0x21b2127c67301e6 0x1d62130c87b086e) (w 0xa5625e86ff09fa 0x1a151c55b11fd 0x199c5b142b59732 0x12340f5826c8577)) (q (w 0xbd447f42bf858a 0xf3424842d385da 0xbfe2c6887685af 0x26a2031c06310f1) (w 0x7345e28601080e 0x206405e81828627 0x5ba0c1c151156a 0x86c051416f8302))) (q (q (w 0x3fc60582288147 0x173c32a89528303 0xd2e27689908637 0xd8e2e786551685) (w 0x39e07383530909 0x952151c7c50545 0x173c1b184e308a6 0x3bc05242558b36)) (q (w 0x300c63f86a486a7 0x205c393813d0272 0x18ea1b1c657050e 0x2774683437182e6) (w 0x135c1cc8532873f 0xef61a98bbe8733 0x19741708d6d06e1 0xa1c40b899d12be)))) (q (q (q (w 0xdc60a886590492 0xa1c40b82c504f1 0xef40758bbe84f3 0x3446238202877b) (w 0x2fc06082788407 0x7d622281f4878f 0x173c4c687570635 0xf565178a5c8637)) (q (w 0xf7e3f4832b0fd5 0xe6a18fc5f1063d 0x2921b5c36b145e 0x15a21cdc0150022) (w 0x13ec24443e3886a 0xdb427d84ce87cf 0xf9e28983e687d7 0x289a1f7c685042d))) (q (q (w 0x2f9427187cd0582 0x101e2cd832b0cb6 0xe6a204c0110c7d 0xc7220fc4d309ce) (w 0x2be23484b1015e 0xc42210c4290735 0x115c04344258486 0x10cc32c898d04e2)) (q (w 0x10e447f40878b9e 0x10a4286808e8857 0x10be41f85330a5a 0x11a216ac2d5000d) (w 0x302c3b4443392f6 0x1f44003446781a2 0xd961b287f088ef 0x24fa1fbc34d07ed)))))) (q (q (q (q (q (w 0x494466447d81a6 0x147c24cc525024e 0x1da2256c4190937 0x34c0c044c781d6) (w 0x1e1404744cf8fc6 0x1d443a084290846 0x138621b87ea89a7 0x2dcc3e980ef0ed1)) (q (w 0xfa404288fe89c7 0x54c0f682f5023a 0x22c441885210a3e 0x2bf425e86770dfe) (w 0x1fea042c4fd0ca2 0x13f4267811d9166 0x2a1410643e98ff6 0x32c43f9420d98fa))) (q (q (w 0xe45c944cf8ff6 0x15a45b984a1011e 0xda417984cf19f2 0x1f8c1f487ef0ff6) (w 0x23a250c443041a 0x318408a87690216 0x1bfc24684b30582 0x79c66d87f10b9e)) (q (w 0x1fbc3fd84a1150a 0x27ec3fd410b87d2 0x42c3f6820d0fc6 0x1da41ec81648217) (w 0x156419b85e509aa 0x199c19f89450a76 0x8362c387410752 0x1b241d8870b011d)))) (q (q (q (w 0x1ddc3f68c9b09ae 0xec608587f9089e 0x138c1ecc92b0fe5 0x82c3f184fd05e6) (w 0x113c3bb87ed0ff6 0x42e08583b10fde 0xf9a105c36118e1 0x101433783670b0e)) (q (w 0x1d041d486e50442 0xb5c225876886c3 0x2e416bc7a70436 0x10141d683b706c2) (w 0x19bc372853b0442 0xd862c387410752 0xeb41db840505ad 0x19cc0a2857b0172))) (q (q (w 0x1fa213bc27706ce 0x42c33184710c2e 0x10d419284550fd6 0x33ac07142d7817a) (w 0xeb63fa87e50a3e 0x180c1d684530a3d 0x9c416b85470ba2 0x4ec5aa87ef000e)) (q (w 0x2c4c15787f90c52 0x193c33f8d490d8a 0x9bc0a487fb0be6 0x328c6a4824b0fc6) (w 0x180c28f84b50eb6 0x1b1436085f50be6 0x166432787f50fca 0xabe2e985d10ff6))))) (q (q (q (q (w 0x19fc33e86bb0949 0x1f94137854503a6 0xabc16e86210c9e 0x74e3fd85990ff2) (w 0xb5e2fa8b2b0c21 0x174c3fa81d30396 0x1fec2cc82af0cfe 0x180c0e3875a83a7)) (q (w 0x19f433f81d30822 0x74e3fd87e5055e 0x74c157c02f0fdd 0x74e3fc844f0316) (w 0x1ddc1d6cc9d0fd9 0x173c3fc81d30fd6 0x1fac00187ec83a7 0x83610687508763))) (q (q (w 0x2a142758c831809 0xa4406c86af0916 0x235c17980070492 0x110c33785690572) (w 0x11b44e2827c87cf 0x115626c850f0886 0x11b413e84eb0239 0x1fe422a83770572)) (q (w 0x4762218a851906 0x1a068c0d1000d 0x18b453c425b84b6 0x17d4593861086ef) (w 0x228c021886e88ab 0xc02182ca88e3 0x122e650881c8597 0x3052250c58f0d55)))) (q (q (q (w 0x10541c641eb83d6 0x3bc5b940898112 0x5760ae8006882b 0x1a252c8bd000d) (w 0x9ec003427f84fe 0x133e335800684f7 0x1a271c669000d 0x964003425784ae)) (q (w 0x58e0b1800684b3 0x5a20b2c26302c9 0x29f4003416984c6 0x13b648d800684c7) (w 0x1a27dcc59000d 0x241400343f187e2 0x144e3d480068a0b 0x1a294c801000d))) (q (q (w 0x160c003452d996e 0x150e42480068a67 0x1a2a2ccd3000d 0x72400345498b76) (w 0x94e12980068393 0x1a096c12d000d 0x2a4003455197ba 0xe0e1c180068153)) (q (w 0x1a06bc0d7000d 0xb4400343238646 0x7560ea800685a3 0x1a1dfc3bf000d) (w 0x2cc00342df85be 0x35606a80068167 0x1a0fbc1f7000d 0x101c00342038406)))))))) (q (q (q (q (q (q (w 0x1e2338006880f 0xcce19989290ea9 0x2612233c31501f5 0x53c13c456f80c2) (w 0x257c53288e501b6 0x344627457b919a 0x12cc0e485488b07 0x16361488771048e)) (q (w 0x16562d382350349 0x31f418a8d630f05 0x241f786b08b3b 0x9342e286f087df) (w 0x187445c86510b32 0x1b1c2fa85f30d8a 0x198416e83ee8b77 0x124c17985bb10f2))) (q (q (w 0x280427582170826 0x2441b887d194e 0x4ec23c886709be 0x21ea1f7c2450d92) (w 0x100420281b30b0a 0x108c36a852f09d6 0x17842f1821705a2 0x1fb409d84790f86)) (q (w 0xa447b86b3025a 0x1b2428286850c6a 0x1acc50085e6825b 0xbf210bc6c90052) (w 0x9140968217039a 0xa428286b30d0e 0x137c09d86c907de 0x188c4f38690825b)))) (q (q (q (w 0x18c2cf832b0a8e 0x4b442b88670ca2 0x137c36486b30b9a 0x18c330872280c7) (w 0xb7426f86c90f86 0x14dc2f6820680c7 0x15e424182a2825b 0x81e33b85cf1a7a)) (q (w 0x20dc43e82178fb2 0x914031810110ce 0x140c16942d18b32 0xb5427d42d38a16) (w 0x26ec42b840710f2 0x219c031810101a2 0x16946ca8a3485fb 0x1be442b85390e3e))) (q (q (w 0x12e426089bb0c52 0x304229845702b2 0x29944a78831017a 0x654328883710fa) (w 0x207c39286770492 0x17cc28588e287df 0x100641b887d1a76 0x1e2241cc3900f1)) (q (w 0x175445982f30a06 0xfbc16184010dfe 0x9143928677106e 0x18c080881f05fa) (w 0x85a1f7c87d10ce 0x20dc43e83ef0b32 0xbf412288670202 0xbcc40f421780c6))))) (q (q (q (q (w 0x15ec229871c85fb 0x12e433b824906e2 0x1944458850b0982 0xdc42c1858c86e3) (w 0x85c3f6881f1962 0xbf4458850b0cee 0x219c25c88370ca2 0xdc643e80630202)) (q (w 0x257c16183c70905 0xf1e45881ed0cee 0x18a405e824704fd 0x1e409e84391872) (w 0x19dc41b887d0e32 0x138c45881ed0582 0x1c144f043ef90f2 0x10062f98a190142))) (q (q (w 0x30e42e0841b0f6d 0x2e040b9840108be 0xf1c1f787610552 0x127c65886050be6) (w 0x175417e86c31162 0x1a6437f85a7028e 0x20dc43e867706e2 0x194440f80630202)) (q (w 0x85e10b87ed10ce 0xbbc38b42a9848a 0x9b217ec6d905d2 0x25521b8c0c10dbe) (w 0x14ec37b8ca9008a 0x1ce42ae40458b5e 0x18441c5862f02d6 0x68c19281490b9a)))) (q (q (q (w 0x1654525841d092e 0xdf411a8053142e 0xe2a1e3c1950b4a 0x1e0a1f7c1a3140a) (w 0x18cc1418315121a 0x1822200c53b0ac2 0x1343828401064a 0x21ec29d83ef0092)) (q (w 0x21f42f585ed0c06 0x53c0a485cd106e 0xe14382860887df 0xc5414d4385809a) (w 0xb9c1c281a302d6 0x53c1f788f10c22 0x1944064883710fa 0x2b821f7c5a5060a))) (q (q (w 0xe1422a86110bda 0x67c0d2802b00a2 0xa8a015c6771ada 0xac1f785790b92) (w 0x19dc3e28287060a 0x3242d2820710f2 0x67e328887d106e 0x19dc2bc8d3d0545)) (q (w 0xc1c08d873a834b 0x181447188f105ce 0x21f41138b27034a 0x3242d2811b906e) (w 0x69633b87c50ca2 0x21ec2db89c71829 0x18ac31b86710292 0x694182819f0056)))))) (q (q (q (q (w 0x21f410387c510f2 0xdf41548287106e 0x219c32880c90b4a 0x4040ca82450cee) (w 0x95c0e4402b80c6 0xac20388790552 0xae031810110ce 0x101c43c82d504a5)) (q (w 0x1fb4031810110ce 0x46a0cfc2a90056 0x119a08dc6770f8a 0x90c03083070222) (w 0x102c20e87990ade 0x17b4658861105ce 0x21e4022887b0236 0x1fb40cf824505a2))) (q (q (w 0xdf42d280c90056 0x18c08088670ca2 0x1674154402b8552 0xa92015c02b10ae) (w 0x18e07f829b012a 0x2563e1802b062a 0x534015411190ee 0x5ac29d89508237)) (q (w 0x8d42ca81a31a2e 0x109c42b879900a6 0x11dc26c852b0846 0x21ec338811b0602) (w 0x23c445885ed09d6 0xb9c01587ed0b4e 0x4ec440888305f6 0x14d42ad839e80a7)))) (q (q (q (w 0xacc28185cf1626 0x14c42b804510f2 0x21f4088842307f2 0x4ec440864d106e) (w 0x21ec2fa85f30bd6 0xa2a022c8770bda 0x21ec01581c30776 0x34c0fa40538bda)) (q (w 0x21f439b83c1171a 0x17d42f9844f106e 0x1a642ea8d388223 0x11408882c30ab6) (w 0x20dc43e84eb0a56 0x136433385f3089e 0x19dc2f6887b0166 0x4ec440802b0c9a))) (w 0x4590ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(2,17614035657403322253988199937570127876),(3,92368775053352),(4,140752589652175),(5,3837170492802037260324),(7,163),(8,119860593524871),(10,119860593524883),(11,1335399),(14,4990022472861050915551807011364884),(20,16980090932),(21,123709421158486),(23,16980386007),(25,272378849014286535341637959696),(29,104465886683271),(30,1044949476249731207),(32,13825794191),(33,16980287575),(34,38053492268122840188209758409377661014),(35,609138438975003871660595593416),(37,9076811512392852275335),(41,68009973384038087830397014),(42,1135026966690889852),(47,16979255381),(49,7859245324989021569174),(53,6912925781),(59,31435023117832311015792677),(60,21104030036375405381759748364321636396),(63,125355601207437),(65,33247747683392912806502438),(66,4686036002956273950786),(67,4612154448319676383285),(68,37783433390985883387764744),(69,382836208453361669),(70,2576128491365168193177187795787820),(71,981897982156013608),(72,9076807008792956420246),(74,8301998717301761171542),(75,932341889620869256),(79,572013781216305193),(81,1040449725516931218),(82,1196166),(84,135802303709236),(85,572014334193680454),(87,41543324325933788479248346887901847686),(89,127008962437172),(91,69823915677937124003561619),(92,8560329705974398378119),(93,7748474768760792842387),(97,14295408774),(98,378313914779222020),(100,563013730800607305),(102,8560329707621518287023),(103,4612154448318535475241),(104,1220660),(106,16912449588),(107,16980287540),(110,1787980734951661572),(111,127008023134343),(113,307041169708493863709275947074),(115,423386198628032519),(128,138552828133500),(133,117111478616104),(134,21104029996758604189170456233704349749),(135,119859250946199),(136,332151151284386502101852129401536158285882),(139,8117549280517545934988),(142,4665511346845184636705584255000616),(147,53332488618047),(148,7822320315492031668360),(150,807175292846227397334841016392),(154,68725651234869),(155,222108194734179),(156,218259904036963),(157,16980385975),(158,224307217989731),(159,69825498570814),(161,968356942811488319),(162,9076843046387410649286),(163,69827377799260),(169,4612235521360111845453),(170,11073994836),(171,69825901371447),(172,10773348923201055662084),(173,37480611392546948035944470),(174,95119098552372),(176,9076843046387410387110),(177,125905692565556),(178,94569275629621),(179,125355869667493),(180,125355869642805),(183,64379912048927321551708201),(188,53332488618063),(189,17614360195764928077464281604348329988),(190,10846928735012546469894),(191,10847144907794660253702),(192,1499284),(193,527400239652400104080677445673),(197,1139528367697362984),(198,9076838540037728886919),(200,69827377815639),(201,1035923583082487942),(204,1040449725382860996),(211,6752256010987735326807),(212,1108003718115508390),(213,51682885550135),(215,11953940565911451246596),(216,572008833883758630),(217,572013783833567273),(219,110510986133650),(222,15436906601),(223,378315014492176388),(224,83021651173429),(226,1220742),(227,69826371108911),(228,15369388084),(229,4575269945379467411500),(231,140750106345637),(233,50778906268939938762760232),(234,990909030104334388),(235,13422485589),(236,3837377681477190885412),(237,307041169819187842249151553602),(238,53332153114679),(239,102266259734690),(243,1013427027905683604),(245,572013780746477605),(247,14610744602581732540482),(248,1108009218089869462),(249,9076811512392852299977),(250,134155117174932),(251,14430052404),(253,3984965149814021595209),(254,130306893258900),(257,1761332),(258,105015642783906),(259,2576175536713955086375327120244789),(260,12282388614),(261,968387732828618887),(262,76170628629913895904813096),(264,4612208489865736052791),(266,262470492295739760873408970758),(267,8301998720050002911318),(268,126455112196181),(269,14429905047),(271,495453140528291910),(272,1076486219453022409),(274,16040706239),(276,12282159238),(278,71939388270291888180371598),(279,8560329707622524969126),(281,68726389776452),(285,140749770604689),(290,14363033726),(294,314471832664633096645871386660),(295,68010010372119423368839315),(296,123155302629472),(298,37783211962492558833647669),(299,12282388532),(300,12550823988),(301,12013690932),(302,138546787311701),(304,126458200227942),(305,963868736682508340),(308,9076843046385531273315),(310,32988905898004),(314,6087947994869833023508),(315,70126220901794979031351336),(316,2535563662182935433296210846433284),(317,103365100077108),(318,134705074331846),(319,1098981675118002228),(320,1040453574143393942),(321,127005875388551),(322,8781695141205171814550),(324,73752924623212613851259028),(330,69827377766485),(331,69822679785494),(332,8117526759769019416712),(333,104465886920854),(334,69827377741903),(337,20771662155538044358540889757403488302),(341,906210193905181372408134221865),(342,117111478624308),(343,1139528914499797032),(345,71939609689777462985670839),(346,14295687220),(347,4501284810151336255514),(348,8302030245798761267240),(349,8449599695888791928980),(351,572025875709927444),(355,69825297047590),(357,139095200948279),(358,12685000866),(359,9335178527112722612397),(361,38387305910391853193617452),(362,1548340),(363,572014333589585967),(367,1031427678694064180),(368,562979093835259945),(369,9335079442972648374420),(370,69825498578976),(379,8523251549349388402833),(382,262463237929061735117369688068),(383,139103255052384),(388,51682885427238),(393,131403452096657),(394,12282159190),(395,9335178530961013309619),(396,28412966872745217745797124),(397,7858979576871576707132),(398,108312768168070),(399,8302030241950000758918),(400,116009349562502),(401,117110606282804),(404,563009333559468052),(407,963850594338021462),(408,4280081520999218651209),(409,4280099535395781509125),(410,1139548161054703836),(411,76171329691790631067287748),(412,15101239492),(414,1139544861982810300),(416,1031448024021835924),(417,116561924391109),(418,125358017413317),(419,125358554316997),(421,53332421566486),(425,14429642898),(428,69825498677321),(429,12027664488512367419398),(430,12027736546106405347334),(431,12027736550504854511622),(432,968384432078397480),(433,1393962650317561361859560861567850310311256070),(434,8412602599105513709608),(437,74357498236005667703390343),(439,122060220784775),(440,46733271146501),(442,1040449725517078711),(443,1130533264211607716),(444,69827377741871),(445,8412237773999182356521),(447,468430991464464431),(448,140749770719394),(449,16979886132),(455,8117526774615245389972),(456,671086927717965897),(457,463904850171043881),(458,14295408692),(460,9445872501804441968840),(461,14631420108),(464,105015844151461),(465,436889300727308295),(466,6752183940747769995358),(467,58830852202569),(468,15436415081),(469,15053020595190753755202),(470,1139527814988087336),(471,112710814679174),(472,963886879764971560),(473,14647097636781151133702),(474,113810326306950),(476,562993938785738793),(477,963863238788849750),(478,127008492937378),(479,1157564209300668468),(481,67103315764164038528655458),(482,3837377684775725768740),(483,1108011407313805329),(485,257513290348916331126603169796),(486,8043748802220925706402),(488,1031448024156020871),(489,1002763471676183598563062243394),(490,74357498236005668173193351),(492,8486258948469089091624),(493,1139534415615606868),(495,7822320299544079278120),(497,1040455223410810963),(499,571996308160258320677709733928),(500,959359087996051496),(501,4990064567963310287404698722287784),(502,69827377619015),(504,1153024869102944308),(506,69824827482185),(507,33249260492063837212188686),(511,29140346839060),(516,981900731069595794),(521,69825297080375),(522,1040449725718405255),(527,16980353230),(528,1013429776953229513),(530,140750106206353),(533,2150145892881844370974055009206316),(535,77379554481079565491175464),(537,73752924596189917716562126),(539,712789),(544,7181353014),(550,9224371956932157210771),(554,572024229865324591),(559,50583239688212),(561,1099002018432041108),(563,100615247167574),(565,120960574849172),(568,68176902283348),(569,1153060607929000143),(572,1139528367697477686),(574,14295867593),(580,122060220711062),(581,954863185084211284),(582,69827377856572),(583,1013428127551529110),(587,9003042489464432959505),(588,3579096242847157248053),(589,436899746758975541),(590,51682885427219),(591,69827176153135),(592,824228557710147671),(594,16376021044),(595,116561655931021),(596,1103499020385976517),(597,37480722248663321169739820),(598,436899746289213493),(599,67),(610,74357129229002821289697363),(611,968366288995926056),(613,495453140394188877),(615,16443416628),(616,21104030009140724628202379155176013868),(617,8301994214800168394792),(621,4612240021110173220910),(624,116559507546152),(625,16443547700),(628,1040453574143320214),(630,139100503048244),(639,69825095983126),(649,14765211700),(659,4095645602710534299716),(660,66498779337645338905329716),(662,1744948),(664,140750240465058),(665,959376683135295540),(671,116560514703444),(673,1026937824975585332),(674,16980041780),(676,125359090892852),(679,38387896246746154290192452),(680,1139534411655708724),(682,69822218338743175975985174),(683,2150098843603716459575852614696964),(685,68726724976693),(689,21103644531929143198848045331077283846),(691,123615100264526885496700934),(692,1040455223410835663),(693,809651172998585131979917328450),(697,37782953658532082238308398),(699,807168341448901064183173947460),(703,8032148671855894959514784274792489),(704,139104597319842),(708,69825901404230),(709,59380540940356),(712,56631426146377),(724,73752924361926861394354193),(729,14430150791),(733,21103644618595827572617410329906200629),(737,495449290224042025),(739,1130504121851306078),(741,3726625148993387438100),(751,35062575393970490674806804),(763,21104029996757394931255398484958101548),(766,15436677225),(775,69825901404205),(778,14429905031),(780,8560329705973458854023),(781,1107986125593870486),(805,1040449725718257799),(814,454892702778335252),(822,14429520007),(833,2109623162728739484342333489594372),(837,9003002016999761264790),(838,1416247061962520352205627439264572794152222786),(840,454910297112125460),(843,486432745120440361),(845,131400163369054),(847,123709890871459),(848,636377653827673173427274530994),(850,287234129043011769866463117318),(851,10000318548),(852,69827377872951),(859,1040432130780577942),(860,118209782268051),(862,14647138180724011745284),(863,122604070346807),(870,1751936540138848260),(871,30240126844950),(872,4685968447862754230310),(873,1787965337157812228),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(880,14430052487),(881,2535563671855448907461402672087084),(882,1071983720276877513),(883,74357719601440902302277839),(884,3099323250600973582342),(886,2211045120614873819911350741155844),(889,3350811),(895,69827377856604),(897,120956212314173),(898,32039670540121858879045636),(900,3252519),(902,3350823),(904,4575269945379467411493),(905,1783483730447679532),(906,4575269946479180365861),(907,1819512527466643500),(908,1842030525603495980),(910,20273079947803985136043448682431397938),(912,14499618272979467206722),(913,9445872510600199241890),(914,572025875844210733),(915,4501446953483360460853),(916,144296673138186089538664762078392423350311),(917,168797668373308219157782227330172413165574),(918,3350845),(920,468418345805676589),(923,172884213733444008428458626167940841947182),(927,3252551),(928,15302197353),(930,14942340130748496445506),(931,216060880781411),(932,14610298737421724516418),(933,727940178934492593807220351012),(936,13423149161),(944,33539064520726),(945,125359358812256),(946,7383104136294711827751480903393321),(947,1040457422434017446),(948,92368775725096),(950,139103657705574),(951,307042076661112988414421516332),(953,13422805097),(954,963870386218524806),(955,756672912958324776),(957,81373256458301),(960,9798991998),(961,117657543163990),(963,126453636186214),(964,123155101302880),(965,3800484189480675614761),(975,68725584339004),(978,32989040255012),(982,109963377451062),(985,40136738152465),(994,68727664451629),(998,563007134804508708),(1001,127008023060627),(1003,8523620369),(1019,563000534513369133),(1032,414377898519330836),(1035,1491011),(1047,122060220833975),(1048,68727664771132),(1050,382843355748802580),(1052,3837377668281373466665),(1054,8523825199),(1056,19275956037725488262696618093675855876),(1058,19275956037725488262696618095085256710),(1059,123709957972169),(1064,17614096554155175573891340048665821190),(1072,522468140014272531),(1087,495453137709432877),(1098,626471413061253009550160543838),(1106,311994441502579288907440308268),(1108,17614096571487847391850653825233993734),(1111,1783520567308533806),(1112,69827377741886),(1113,69827377741879),(1114,51682885672982),(1117,126459139391593),(1121,69827377766455),(1122,1071984270166614182),(1124,69825297047574),(1125,51682885394454),(1126,34088551882774),(1127,47832917008437),(1129,69827377725500),(1133,468396903785209861),(1136,1040449725517078678),(1137,69827377872990),(1138,30240126828564),(1139,124807321936022),(1140,968384434159239314),(1142,9003024534998502449353),(1143,15034212557),(1144,69827377872958),(1149,30240126607365),(1151,262470492037476332793191841836),(1152,3837377660034230853670),(1159,1107989974219931795),(1160,522450546083667988),(1163,8560316187477995470984),(1169,1153060607928934588),(1171,116010759012502),(1173,69825901346878),(1174,609136323133165828765366542398),(1175,69825968529475),(1176,522449995925061652),(1185,1212425),(1188,5963285945831363350983996258435077),(1190,57179973722149),(1191,522450545815232548),(1196,9335097462319832735908),(1198,423386197420032007),(1199,34088551882790),(1201,463901001746030614),(1205,3726683695789549985833),(1206,1026920778988101686),(1209,60480387940425),(1210,1026930674592751688),(1212,8412616117598292582454),(1213,1031444175731146949),(1215,7268485594932174037033),(1217,436889300727308296),(1220,1108007568822427798),(1226,454910296977907782),(1227,382843355278901268),(1229,109960827248721),(1230,571987392802971689),(1231,69825297104947),(1234,68727664844892),(1240,67707446857794294348103816),(1241,16980287698),(1242,1108007568553975958),(1243,391843407506776071),(1244,10067542025),(1246,1008923424519667808),(1249,8117526774614976856212),(1250,1013430876867518663),(1252,1098996520874180756),(1256,1076480171736342663),(1257,69827176489054),(1260,1108009218089869510),(1261,118210789040275),(1265,495453140528439334),(1268,12819284141),(1269,7268503610982702424105),(1271,314470321470415540720478142508),(1275,118210252169382),(1277,69827377684535),(1278,1008906380612730967),(1283,14765695172),(1284,83021651173426),(1288,572013783833829449),(1291,468414497984487432),(1292,468400752277233669),(1294,1040435979809603759),(1297,876638),(1298,69827377684542),(1301,1035944471051493460),(1306,69827377815646),(1315,1013430327111630998),(1330,32989040254996),(1332,626471412470813050467133530206),(1334,792725353370058887),(1335,900799095143538729),(1337,454893802491289620),(1339,123314344747336099095494722),(1341,9298185943824139460677),(1343,69824827285557),(1346,959359089606967336),(1351,1026930674659663941),(1353,15301853289),(1355,15302459497),(1357,125358553505876),(1360,100616589467688),(1371,468427692459982856),(1374,2150190453584585897409895756611588),(1379,69825498669118),(1380,15053020599039849799746),(1382,463926291520200745),(1383,53332421550112),(1386,522468140417458196),(1389,522470889196527684),(1390,572010485097603104),(1393,617050326775963684),(1395,125356205211813),(1397,69826371133495),(1398,125908377215123),(1406,8523595835),(1407,8523620411),(1415,563003285440167968),(1417,69827377799228),(1420,138553499025584),(1421,4612154448320481894436),(1422,53331616145440),(1427,69827176046639),(1451,4280113054993441464356),(1452,572025878663061566),(1455,59380607868999),(1461,2150190453584401461496005454520324),(1465,1040449725718405270),(1466,69827377766462),(1473,116554742882388),(1474,69826370846779),(1480,968389382095954055),(1482,752158315127275528),(1485,8560329699926614810760),(1488,138546787393631),(1491,119688342092277903713206338),(1499,609136625549358428175966994566),(1500,3837197511650619736100),(1501,76473782561661418051313829),(1502,7674750867053080666247),(1503,1040453574143000726),(1504,990904630581035153),(1510,14429642878),(1523,14429905044),(1525,609136323133309965396133789758),(1531,53332622778400),(1534,950370033166598281),(1537,15089819494550180372486),(1541,1212551),(1543,936845491127328904),(1545,76473782561666368001245357),(1549,69825498521632),(1552,53332622934089),(1553,92368977051688),(1554,1108003720128938134),(1568,1108001519562055830),(1572,6510329873),(1573,14362091615),(1579,16040706225),(1583,4280086022948169146423),(1591,16980476129),(1595,1107986124788383891),(1596,9076870068535266394151),(1597,1031441426750709908),(1598,13490380935),(1604,1108003719927685270),(1611,562982942461566996),(1613,1139528917520589001),(1614,16980304085),(1616,8523538487),(1618,14295416968),(1624,69827377815614),(1626,1035941177416278183),(1632,53332622778385),(1637,16980287635),(1647,122604070322279),(1649,572025879535558743),(1650,563003286044188745),(1652,4501528025424082935858),(1655,100616656552071),(1658,122060220211335),(1660,1040455223679312073),(1662,69826371084375),(1668,252559716987521837668862312452),(1670,123160269398222),(1677,2150158272886700134584118252052486),(1688,572013781216305199),(1689,122060220588179),(1691,118211661512887),(1694,572024230133956687),(1705,486445939528638512),(1706,1745046),(1709,963883583378350217),(1711,1744919),(1715,1204360),(1718,563013729055580196),(1726,563013732344258651),(1729,2150158270771006118243477641109550),(1730,60480119504941),(1731,1010192321428087877940015546413),(1737,4612235521360984342605),(1739,1393962651979258630728558080276634832304717868),(1741,4685968447862754492454),(1742,572014334193680422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9c04a82ed0221 0x4ec44080451162 0x11643b802b0cce 0x25ec23483151881) (w 0x140c45882e7012a 0x199c26c80450926 0x19c409d88810056 0x11643b85ed10f6)) (q (w 0x173c58981830569 0x14c3f6804510f2 0x21dc09d88810056 0xa9c5938d82808b) (w 0x123469e860d1afa 0x19346c988e311e2 0xbd439b40538cee 0x364c281850b05da))) (q (q (w 0x19dc02288f111c6 0x2204326883710fa 0x21dc015844f0276 0x32c1dd87ed0b4e) (w 0x220c18a80ff0206 0x1e0a022c8770056 0x11b422380959816 0x2f401584d90cce)) (q (w 0x1454022881f14ca 0x220436483988223 0x2f401588790636 0x1454022881f14ca) (w 0x118a088c37d0222 0x1f0c08884cf072a 0x241cd41118056 0x1082004c6c91246)))) (q (q (q (w 0x199c219411b8846 0x2e44052414d8886 0x32c0f3419f8886 0x4e0cf8013049e) (w 0x36446682f31141 0x12c4ec89890a52 0x209428687cf0886 0x12220cfc01319f2)) (q (w 0x11b4057836901de 0x1f3c0cf862b0c6a 0x2be2218cf90a1a 0x17ac478802f113d) (w 0x1e1c01f822d05e6 0x2094315846d015a 0x108c2b481f31142 0x67e0098443091e))) (q (q (w 0xa5c06c86bf1369 0x326c44f8013104a 0x23b4315833b03aa 0xe6a009c8a10886) (w 0x4c057c19f015e 0xe5c01c80a48027 0x4c5b98367015a 0x2bc214833b03ce)) (q (w 0xda45de8c248027 0x32c00b83ae8073 0x79c476862b0072 0x4c22184290676) (w 0x1c8439e812c8073 0x140c2c585bd0ba2 0x8cc45540ad8a16 0x123c5238010815f))))) (q (q (q (q (w 0x12c052401186d2 0x4b606580390886 0x11a418e80ef0021 0x32c00b812d0c56) (w 0x4b601c80130886 0x11ac00980170639 0x4b4236862b0096 0x12c2009c0390886)) (q (w 0x542868989016a 0x18ac31681f30026 0x110c01c812d08da 0x22840a388908027) (w 0x2b44954017913e 0x2bc44c403985e6 0x208c119882a8097 0x54075848e815b))) (q (q (w 0x5600984d50992 0x2be1cb8cf50769 0x119405740b5867e 0xe43548896815f) (w 0x11d40de80ad0096 0x3c05a881706fa 0x110c13e846f064a 0xfc11685eb002e)) (q (w 0x19cc05a80af014a 0x123c287856903e6 0x3c1cd811b079a 0x132426b84b30886) (w 0x4e00a801309aa 0x1efc54d86610b01 0x51200ac8670596 0x17c12e401787d6)))) (q (q (q (w 0x40c063832e8073 0x168c0ec403f81fe 0x5cc07082928097 0x2be07780fc815b) (w 0x31c1d740b580ba 0x51e18a80fe825b 0x5ce107821312bd 0x67e2d3822b0c22)) (q (w 0x344252825b0129 0x34c63d409589c6 0x11845fe8104834b 0xdfa0decaed001e) (w 0x6f450341c38456 0x10220d2c1a5067e 0x11fa0dec447088a 0x13cc2f78357043e))) (q (q (w 0x79e01c877683ab 0x4c08e8cf50cd9 0xf6208ec7a7077a 0x13ac3fd82f307ce) (w 0x2a1407f411d823a 0xd2405587f30c96 0x3c42758c250ff6 0x4743f1882f0ce6)) (q (w 0xd92009c0130ea2 0x476236846b0cce 0xb9c3f18aa100c5 0x1e9c3fd8a2513f6) (w 0x18e00987ed03ce 0x1d04269833f0079 0x1fb4021820d0ea2 0x14a01ec5870026)))))) (q (q (q (q (q (w 0x16e42e780470bd6 0x18ac31786670fe2 0x1fd408e846d0fe6 0x11e3f681e70fca) (w 0xf743f887030635 0x11c22281bd12f6 0xf403182b908d6 0x42c00987ed03ce)) (q (w 0x1b6a009c0d30ff6 0x1b2c11d403d805a 0x230c66087e30f1a 0x13dc08587fb0fd2) (w 0x1fbc02181e70f4e 0x5cc36140478026 0x42e19289c880c7 0x4e00983e90fdd))) (q (q (w 0x4c3fc80470759 0x105c2b5835a8027 0x17b43058b5f0832 0x173419a40478b1e) (w 0xd401787ef008e 0x36744e980ab0cea 0x1fb43f287f50b1e 0x28d401c87f90cc2)) (q (w 0x11e3fd80130fd6 0x47633b802f0ff1 0x3fc14f80b10145 0x19bc3f18d3701e2) (w 0x1fec45882e71166 0x1fcc00987510762 0x17cc38e40a3808e 0x2c635a88950cea)))) (q (q (q (w 0x23fc0f281e3129d 0x182c30985f302e6 0x12d416e80b10b9a 0x1fbc20c83310a3e) (w 0x1fd43fd802f0826 0x1fac1d886510fca 0x20d2058c2490026 0x114c04688e503d2)) (q (w 0x106428f84bb08a2 0xbc05887ef0872 0x14f43f287f50ff6 0x1fac3f487510762) (w 0x1fe433080470026 0x6340a2408d8146 0x1ad41b981df0aa6 0xefc16f825902c6))) (q (q (w 0x1c8c06884a50706 0x19bc29d87a70052 0x1fcc00987510762 0x28c3fc8661008e) (w 0xb6c6094029811a 0x3c43fd86b70b8e 0x1fe433080290fc6 0x1e9c3a883b10146)) (q (w 0xa602387f30026 0x9dc0b582c70fc5 0x4c2d6818b0ece 0x1a6c372408d8ff6) (w 0x23604687f90ff6 0x234051c4370fd9 0x2eda046c0130fd6 0x2c6337800d13b6))))) (q (q (q (q (w 0x1da41b589d107a9 0x19bc2d6853b0162 0xa2058c3670dca 0xa602387f3011a) (w 0x19bc2758449090d 0x11e01480b106ce 0x1f8a058c41912e5 0x15c057414585e6)) (q (w 0x2be27e87ee80af 0xb0c6b6837102b1 0xa8c3a285730e02 0x1f14281850b107a) (w 0x4ec3fc80c90cee 0x14f43f287f5015e 0x4c3f587e90ca2 0x1fec02380290166))) (q (q (w 0x2ce12381c8815f 0x1c1c3a38ce90e41 0xa3c148803102fe 0x56412480b282b3) (w 0x19dc478849f07e6 0x14f43f287f50192 0x1fa432885650052 0x1fec00987eb008e)) (q (w 0xaba023c0af0fc6 0xa402387f909fa 0x1f8c3fd82f30ff6 0x142c0144047815e) (w 0x2bc41e85f6815f 0x17b40298cb10bae 0x4c3f587e50fea 0x14e33b80470fe6)))) (q (q (q (w 0x2be281850b0755 0x32c415382f50e32 0x1f943fa85ed1b26 0x1bfc33b869903da) (w 0x14c00987eb0ca2 0x14e02387f30052 0x47409d81450d85 0x1fe427e87ef0bda)) (q (w 0x11c3f9802900a6 0xa402383a88053 0x4c3f580a30ff6 0x11e00984e08053) (w 0x19cc22580f30921 0x72412d800680a7 0x1fcc1f18362800f 0x1a941d987131a62))) (q (q (w 0x12cc29e87e50fea 0x4c3f586570052 0x2332051c67707ca 0xbcc018c95f0062) (w 0x1f8c00382c30146 0x143c1b78c2317ce 0x20c43f686ff03da 0x23c3fd8677086e)) (q (w 0x137c26e84cd0ff2 0xa425980130fd6 0x12cc1ac40078fd2 0x1fec3f480070fde) (w 0xecc35240078052 0x337c26240a38cbe 0x1f8a059c5ed0c3e 0x116c05e8be715d6))))))) (q (q (q (q (q (q (w 0xa425985ed0166 0x4c3f586510ff6 0x5a059c00706c2 0x16b4372836704ee) (w 0x1fca00bc0070a76 0x1f8a00bc0170166 0x19bc33987f302ae 0x5e3f687fb002e)) (q (w 0x5c27a808d0431 0x1c00987eb0ff6 0x1374266808e802f 0xa600b87ef0052) (w 0xf4401484c7091d 0x5c3f780470fda 0xdbc2634007800e 0x1334047848f0a1e))) (q (q (w 0xd242c4401789ba 0xa63f980070fe2 0x13ac3f182f31255 0x1fec014848913b6) (w 0x131c3b487d30fe6 0x81c36487f88053 0x3443fd85870782 0x17405a89170022)) (q (w 0x10bc014836901de 0x1fac3f287f5002e 0x5e00387f10026 0xa63e986e10ed1) (w 0x13e45af81d303ed 0x17b42c484cb0d1a 0xdf423a87e50fea 0x22ec3f987f10a6e)))) (q (q (q (w 0x5c3f780070052 0x10640ed40178ff6 0x11e00385488053 0x2adc53b803d070d) (w 0x1fe401787ef0832 0x7c0238255017e 0x188c2598d3d0d22 0x151c0fd854d0c3a)) (q (w 0xf7c32d87e50fea 0x1fa42cd80130fd6 0x11e00b80070fe2 0x13e45d383b30dd9) (w 0x1fd42a0801b03a6 0x174400987eb0fca 0x1d22046c0070fe2 0x152c1d9861d0a9e))) (q (q (w 0x1f943fa808d0bbe 0xb432d8adb0ba2 0xf7c20c8387156e 0x1fa400387f10b36) (w 0x1522016c0130fd6 0x1c3f881d90966 0x4c3f580170fd2 0x524068827a811b)) (q (w 0x31bc3f7802d011a 0x17342e787f905ba 0x5c3f4859b008e 0xcca00bc0070fe2) (w 0x5c3fd402d8182 0x5c3a083b0802f 0xaa003c013000e 0x11ca009c44f00be))))) (q (q (q (q (w 0x328412240178d92 0x5e00b802f0056 0x198c35886850011 0x4c1ed80150d92) (w 0x2616e8017005e 0x3422009c3fd0dcd 0xba446740158062 0x11e1788062802f)) (q (w 0x6542d4862b078d 0x216257808480c7 0xe341c380190079 0x21d402f88828033) (w 0x207421b881e807b 0x20744598874811b 0x17c3cc408f90e6 0x4ec40f40b38f2e))) (q (q (w 0x4cc3cc411d8012 0x2542cc8878828b 0xa54296886682b3 0xbcc12641639106) (w 0x15141c1881f0292 0x193c0ac8883095e 0x58c440809510f2 0xab429941599896)) (q (w 0x302c13180f70a86 0x114068821701fe 0x254441815910ee 0xb5413d40958406) (w 0xa5443240f781a2 0x9641d0415990aa 0x3dc0e483110616 0xf84212807281ef)))) (q (q (q (w 0x744289811300fe 0x9ec07b81cf07e2 0x122c0aa40738d96 0x1cc02f84ed01ae) (w 0x23202fc27b012a 0x11d4122807393f6 0x8a430d407f812a 0xc1a06bc25719de)) (q (w 0x138c573816713d2 0x98c052827f01d2 0x25423a8c0b01fe 0xc8c03f409584f6) (w 0x9ec0a0855101aa 0x29402d810480ff 0x57406b807f04b6 0x9ec054805f012a))) (q (q (w 0x169c001405f85aa 0x17e068805e80ff 0x118a02dc05b000d 0x6e4003409581a6) (w 0x3463e980a48153 0x103c0d7847b10a1 0x9e40cf87330d9e 0x53c0a880050d9a)) (q (w 0x10f421f8249136e 0xf4c1c440d58586 0x1c5c02880210112 0x354472800b018a) (w 0x10fc21e86e90586 0x16ac32984af0c3e 0x2e12482e1136e 0x6fa062c2a71709)))))) (q (q (q (q (q (w 0x35e01880d5803e 0x3de40f804308f1 0x11c2089c3770d69 0x3ac0a141418072) (w 0x57632c8d6c8287 0xef20b1c69f063d 0x16fc4524167801e 0x62e2c981c282ff)) (q (w 0x322016c65f0059 0x53c00240c98cae 0x63632c8254800b 0x5ba0cfc4af05f9) (w 0x8f4003416f8306 0x6be11f80068307 0x1a0dcc239000d 0x16bc00341bf8486))) (q (q (w 0x7262d880068387 0x1a030c061000d 0x164003406580ca 0x6b60d6800680b3) (w 0x1a0c4c189000d 0x57c0034187830e 0x6160c2800682bf 0x1a0dac1b5000d)) (q (w 0x6540c940078376 0x5960ca81648327 0x16da0ddc1950b71 0x6542da41cf832a) (w 0x19e0ca806683a3 0x1e208bc00d022d 0x7e40b240798b7a 0x21820cac55f0ab2)))) (q (q (q (w 0x1ae405241d38ca2 0x78e032800683b7 0x23fa0d4c6730351 0x12fc27c851708aa) (w 0x1dec41c41e78cee 0x168c0a8832b0096 0x6b463b80a483db 0xdc04c41ad80b6)) (q (w 0x17546a94037813a 0x1d7438d84c3046e 0x2520f9c7190dae 0xc6c44c81f78cce) (w 0x34c36488ab001e 0x270c318809483f7 0x136406981fb0582 0x7ee0078773048a))) (q (q (w 0xd14314853d0271 0x270c38983dd086a 0x80e16082c30232 0x4442f685f50e4a) (w 0xce426c80d311e2 0xac33b82f30b4a 0x328443e888110ae 0x17c329824903f6)) (q (w 0x12465241fb8d92 0x99403480d9004a 0x80c08c88cb04ce 0xc9406984d90582) (w 0x7dc4b640258672 0x209c0078025091a 0x206c32687c51422 0x1b24415882d0cee))))) (q (q (q (q (w 0x1f1438980dd00be 0x142445882f505da 0x20b4046867700be 0x207c40d882b104e) (w 0x3fa012c6c903f6 0x3b405240698196 0x1a2076cd670206 0xec052406981d2)) (q (w 0x1a451282e701da 0x3a606c85548077 0x24b20fbc7c50e25 0xa6c15082e70c8a) (w 0x19c40c3855501b2 0x22402781f283f7 0x292027c69502a6 0x226076805b80b6))) (q (q (w 0x2522076c50903f5 0x1c2406e800100a2 0x1adc2fa88ae8003 0x15fc67e84ff01b2) (w 0x142457e8a230002 0x12bc0768287001e 0x7da0a9c5a507ea 0x1424000857f0cfa)) (q (w 0x7ce6af84fe8003 0x7cc2b9804f0e89 0x1f1438b871301ba 0x20ac1bc80010cee) (w 0x2bf4511881d01ee 0xfd40a9850914fe 0x12bc23a86530b4a 0xec40d400183ae)))) (q (q (q (w 0x215402188631942 0x21b2000c00103ae 0x20942fe80030076 0x11d43b6889f13f6) (w 0x10c42a40018002 0x17b44718a1110c6 0x6000850900d6 0xee5f386150389)) (q (w 0xf0a027c5cf02dd 0x1b0c06c84eb0c3a 0x17b417988cd1256 0x61407a829a81bb) (w 0xff41ea80a481eb 0x1b942d6853b0442 0xa5c41041538cde 0x4520b7c0d901e2))) (q (q (w 0x19408241d78582 0x168402741f381a6 0x2ee08480ba83ef 0x42653280bd0635) (w 0xe3a0fdc4a908d5 0x5a2103c8ef1a1a 0x5a600380a90306 0x249a106c1c9030e)) (q (w 0x83e0788375030e 0x76a0a9c7d302a5 0x8740c941db830e 0x97c07986b9053e) (w 0xbfc0c8888c8427 0x3b4443419188ea 0x69c44640ed8322 0x250a0d3c47505fe)))))))) (q (q (q (q (q (q (q (w 0x5ac0c781a1137a 0xc434805f02a2 0x64444380ed0b42 0x3a607481a681db) (w 0x644443850901da 0x3a6074888681db 0x21a40d0c1a50001 0x69e284805f116a)) (q (w 0x36414f825f0f11 0xb9c074818f034e 0x221c3388509144a 0x11d417f888d0322) (w 0x3a64fe80ed110a 0x2392076c06101f5 0x12010c0230042 0x8e4728c970586))) (q (q (w 0xeaa0c7c2c31221 0x15cc2ea815d0ace 0x3a6074888e8323 0x69e0c381c3045d) (w 0x67c0a788db11c9 0x5d41c982e1029f 0x67e06d80e10492 0x85e004813b1035)) (q (w 0x866004813b1039 0x22ac44f809f1055 0x1a60348088843b 0x57c03681af03fd) (w 0x3fc063805a8113 0x1640da415f8206 0xe9c42f4059830a 0x87e0308c0e835f)))) (q (q (q (w 0x21da076c0bd01d9 0xc40f422181d2 0x115c00c4229903a 0x6c55b4019817e) (w 0x36c116c6db042a 0x2994472815b01c2 0x2b3c58e8a770032 0x92414388170a4a)) (q (w 0x17bc1d5415b8832 0x12d425d80191b0a 0x48c174812702f6 0xdc420c8287102e) (w 0xfda0bdca65017e 0x147c53b822f8bde 0xc409081251806 0x205c532817b119a))) (q (q (w 0x1cc20bdc419050e 0xbbc0e5423383ca 0x8b453b423785d2 0x644cb422d896a) (w 0x8bc53b8215045a 0x49406d851f096a 0x8dc46680310242 0x205c0ad817b0466)) (q (w 0xe32090c419050e 0x117400d84390052 0x30401088e508be 0x6e3298287102e) (w 0xe6a014c40d02f1 0xdc04d806f00f6 0x10b4213839a806f 0x8447d8ab680f7))))) (q (q (q (q (w 0x49621d87268043 0xca2044c5e30111 0xc1a0bccb1b04d6 0x6e4298417b837e) (w 0xf5c2184215861e 0x1b404e809703fe 0x14ec05c81da845b 0x62406840b98386)) (q (w 0x23140d4422f8ece 0x10643414237830e 0x8e614388170042 0xa4c4af812302b5) (w 0x36c11c423d8492 0x5e40434239919a 0x632043c85b12ea 0x127468441798656))) (q (q (w 0x13dc18482ef01ce 0x862d28021119e 0x1d22073c3550745 0x39c01484f10146) (w 0x12f42578ce50192 0x74e05f81d2831b 0x15cc26d82c3056d 0x260c01a81a30456)) (q (w 0x1de405182ab009a 0x13c408f87450e92 0x3242578029024e 0x169c20c852519ca) (w 0xecc420411f897a 0x1341a7838a824f 0x115c03b423f881e 0x9243288a6504de)))) (q (q (q (w 0x90e1b980a480ef 0x114c389813d0421 0x194453281271806 0x4e409286d2827b) (w 0x4f4161868f0e26 0x8ac1778082824b 0x20e124816d02e6 0x74c36981350e25)) (q (w 0x115c3e64135895e 0x4d40928a7302a2 0x22c25780ad0106 0x49612485a705c2) (w 0x1d9462f8451070d 0xd241344135826e 0x5444ca81bb078a 0x1dac3a481350a7a))) (q (q (w 0x36c36686d30db2 0x12d411981cb0ec2 0x8f424d816b00ee 0x19441be83a70832) (w 0x2b404584af0aca 0x1de04182490b4e 0x4d60f680bd0b95 0xd4a09bc1cd0325)) (q (w 0x67c4b1413d81d6 0x5d406d814e82db 0x924056839312c6 0x126c3498b5e829f) (w 0x1cfc56487a506ba 0x1c4c38c80050016 0x258c0d5849d0902 0x13dc04180170696)))))) (q (q (q (q (q (w 0xb844db85a701ca 0x2864011400b8492 0x65c16087a48107 0x39417386cf061a) (w 0x18320cbc227119e 0x5fe280817f0ae6 0x2f020cfc24905c1 0x25ec15d41cd81a6)) (q (w 0x7b648780a483a7 0x25fc44b42118436 0x7340e9846b0582 0x8120e6c39b01a6) (w 0x744fb8899059e 0x29dc2488019196a 0x20b458e867301e2 0x12cc22483b710ea))) (q (q (w 0x3c34284190a4a 0x2e8427582dd09fa 0x22820e9c3a717ee 0x13f410dc8750242) (w 0x74e1d381d317ee 0x2fdc29284bd1705 0x74e0e982278832 0x18cc02d8bbb0369)) (q (w 0x6a435c8183036b 0x20b407881870d6e 0x1a1420f82dd02b6 0xedc45588a710ea) (w 0x41a127cc1b001e 0x1d4098812f014e 0x93c0e9407585ce 0x41e5878874814f)))) (q (q (q (w 0x29e2578227014d 0x14a097c0c70f01 0x12402d838b0692 0x48401d882c80a7) (w 0x13f443a88a1097a 0x2fdc20c8525074e 0x2a3c05c882c8263 0x1d2439f857702b6)) (q (w 0x2fdc29284950976 0x229c2b2841908ea 0x1244202858483a7 0x61c0d489270c8a) (w 0x89e1b6866f01e2 0x106443a810703a5 0x12bc0988bf709fa 0x31c05d410787ca))) (q (q (w 0x2940ef844b01d6 0x26c04e807d00da 0xe6a01bc1bf006e 0x219203ec0a7020e) (w 0x13f443240a785ca 0x5ec03a809a8177 0x218c57f82dd037e 0x1bcc05d8521097a)) (q (w 0x29c4cd8ac900c2 0x2b7442f85150862 0x18401b407590ca 0xedc053840b1336) (w 0x1f442a800f00ea 0x19040d44037895e 0x19842f081850d6a 0x7407d8899025a))))) (q (q (q (q (w 0x20b433980f100a6 0x29dc0ad801905ba 0x22ac25988a7163a 0x3c20c8525097a) (w 0xdc43a8bf709d6 0x27200ecc1b095e 0x266c030806f037e 0x7405d85230816)) (q (w 0x4bc07d401d806e 0x13c43a480a3004e 0x3c407d4037914e 0x23943888a6480eb) (w 0x1d41c8803680fb 0x126441680f100a6 0x146401484af09d6 0x18cc19e40298a36))) (q (q (w 0x1b40fc81a9022e 0x81417c818500b2 0x3c16e817b037e 0x8f40908238806f) (w 0x4bc0138037105a 0x5ec5e682e701f6 0x229c09987a300c2 0x12f445582dd0966)) (q (w 0xa601484190a3e 0xde03081c500e9 0x14e33980f503d9 0x61c0c280370f39) (w 0x157c1198274806f 0x14ec47f81c30032 0x17d44128a770cc2 0x1b1c495813f1046)))) (q (q (q (w 0x4a4173899f0b76 0x1e4403081bf02f6 0x20ac16e87d715fe 0x12ec25a84bd0ca6) (w 0x6a435c81b480b3 0xb644f78b19006e 0x4cc10281e10306 0x12ec25a84b30a2a)) (q (w 0x1b1433f86c70b8e 0x1464078805305ce 0x288c28e8059001e 0xa4257801d0a32) (w 0xbcc09f4037803a 0x23940f482c880b3 0x1d6396801914ca 0x104c03a805914ed))) (q (q (w 0x1d628e84bd0a32 0x26e17881730d8d 0x288c2578075006d 0xde00e80290a32) (w 0x346a014c3590051 0xbcc03e8ac70062 0xdc0144075852a 0x22442d4029803a)) (q (w 0x2bfc09987950b76 0x56416c886309fa 0x14c1738205158e 0x219442f84af01e2) (w 0xde0078029003a 0x104c04d805900e9 0x219442f85190976 0x105c208807480b3))))))) (q (q (q (q (q (q (w 0x26c28f886510be 0x206c02c80bb0826 0x12bc0148865006e 0x5241164029803a) (w 0x38c0d6879716ae 0x4fc11b813310d6 0xb745158183059e 0x1b1c43985eb040a)) (q (w 0x12cc28c88b10b8e 0x19cc419886f0a2a 0x3c1738ac701e2 0x1e5c205821e806f) (w 0x60c27e81330a3e 0x3c40298037040a 0x3640764037801e 0x4cc464807d0f2e))) (q (q (w 0x26c209886f1166 0x7401b881d09fa 0x76329802910ea 0x1eb42fe80b9152d) (w 0x31e40d84029803a 0x13f457582f30bd6 0x17f454b866f0a76 0xa400e87730b0e)) (q (w 0x116400c845c803b 0xd3402887050756 0x2b6c1c3838d0782 0x64a014c3250686) (w 0xbec181806d14da 0x1914473861b0542 0x8ec0148195006f 0x12bc007867301e2)))) (q (q (q (w 0x22840738419039e 0x19cc32983c70f46 0x11d4220882d10ca 0x6344554053803a) (w 0x219445080530cc2 0x14e23a8441003a 0x128a014c0290ab1 0x2e1415884ef096a)) (q (w 0x12ac3b787050cfe 0x66c1c68327065a 0xa429a85910ae2 0x170c0588d850b9a) (w 0x194c07385ed0316 0xa620c853d095e 0x2f040a480bd132d 0xc941a184e712b2))) (q (q (w 0xdc02cc661032a 0x19cc16e80f10476 0x1e744128037801e 0x110400e84970052) (w 0x740e7866108ea 0x266c308402980a6 0x17b401b808994de 0x73c014881b10ba)) (q (w 0x1e82014c053003a 0x19cc1e380378476 0xa441586cb10c6 0xa54007801d0a2a) (w 0x1e2c44c402980a6 0x2b32029c8651142 0x26e412882312f2 0x27607884fd0749))))) (q (q (q (q (w 0x26e2051c0c50395 0x2adc05e80a781e2 0x224419580bb8b96 0x31455e409d813a) (w 0x2dac32e826f017e 0x544307802d13c6 0x27442e885b0bda 0x194c01480530136)) (q (w 0x11d4220801d095e 0x464141812e8053 0x204413984b3048e 0x178c03681ff0292) (w 0x194c16e86b70482 0x198424b87a301e2 0x1a82016c00f10ca 0x1e0408c844b04be))) (q (q (w 0x1adc11d805700da 0x3c401680bd05ba 0x125c3d1853b0cde 0x20b400788650cc2) (w 0x7408f88aa805b 0xa42b284750882 0x2a3c05d405390ca 0x20b4029802d1132)) (q (w 0xb6014801d10ca 0x1d2a029ca690161 0x23fc38482310296 0x12ec02985f30afe) (w 0x147c16b84b3096a 0xb7420c84fd15fe 0x11d4220801d095e 0x14e01680290aca)))) (q (q (q (w 0x14a04dc23f024d 0x18c01b40538cc2 0xa54415800f0832 0x7428a80530d96) (w 0x72c1374037805a 0x267c36381490bea 0x90403682e703fe 0x1adc17b81e10bc6)) (q (w 0x2bfc3eb879505ba 0x3c344865309fa 0x564431405381e2 0x110401b881b00a6) (w 0xde016802908ea 0x6430e854f14ed 0x5442e5896b0096 0x12e41189790033))) (q (q (w 0x1c4c1b8809b14ed 0x147c16b81cb0e32 0x78420c84fd15fe 0x1a2400780f10d6e) (w 0xb420c804b0ca6 0xdc25784750882 0x62025c01d0052 0x12c14a889714f6)) (q (w 0x110400e84af0832 0x6601b802d08ea 0x24042f5816b0509 0x12e04082350112) (w 0xbdc17384fd0499 0x544078804b0f2a 0x216c043886305ba 0xdc0dd80191036)))))) (q (q (q (q (q (w 0x742578653005a 0x1245ca40198052 0xa240b281128053 0x1ad408c863d094e) (w 0x5440ec402d8cc2 0x86c3378076806f 0x12f400e81af0032 0x1034293404b8976)) (q (w 0x2bfc03e807508ae 0x267425d84bd15d6 0x7425781af0096 0x12e00c84ad0032) (w 0x2bac57f85f300e9 0x21944ce84bb00a7 0x14a031c4af10be 0x18c4ce849b082e))) (q (q (w 0x12c257885f10ca 0x21b200cc01d0032 0x1e5c07882f7074a 0x12e43a84fd1892) (w 0x14e2fa822b0b85 0x18e138871504e5 0x12e40e82e70095 0x24c40e540758032)) (q (w 0x1340288841033a 0xf3c55b86970c26 0x2b1c09f80e30792 0x194c34482dd00ea) (w 0x14c20c886f095e 0x7400c887510aa 0x14614e88fe809b 0x12fc25b818f03ce)))) (q (q (q (w 0x194c0268873057e 0x2154029886f095e 0x13600e801910ea 0x12e00c82dd0095) (w 0x38a03ac0a7156d 0x1a240258ac7027e 0xf2443a886f095e 0x207402680bd00ea)) (q (w 0x142025c01910aa 0x12dc1dc84fd15fe 0x1d41e4804b10e6 0x1064029804d017a) (w 0x2154437801d095e 0x12e00c881d10ea 0x292026c641062d 0x143c0a640519ace))) (q (q (w 0x17d426840538a1a 0xe040c1820480eb 0xb143894077801e 0x7c41cd40818586) (w 0x3c0ef4087891e 0x26e00782cc8113 0xc8204ec00f0701 0x3c5df40a7801e)) (q (w 0x2ee00782048163 0xa62062c00f0d6d 0x3c34540e3801e 0x3ae007823a81cf) (w 0x25205bc00f016d 0x3c4744095801e 0x3e007821481db 0x1b4a02dc0cb00b5))))) (q (q (q (q (w 0xe6a065c0e101b6 0x14e287805309aa 0x38630d81370541 0x58417d82091439) (w 0x61c0e4853b0c32 0x70c2be40f58ce2 0x26c2083c53b030e 0x2240878223076e)) (q (w 0x5ec03680fb057a 0xc2a044c061037e 0xa0a03bc6cb00ee 0x7f40368067009a) (w 0x13608c80c501f6 0x2ee03680bb060d 0x38e27280d301c5 0x3ee43281a51131))) (q (q (w 0x41a087c1e510fd 0x6443a41078ce2 0x47e3b6889e8227 0x48622080091145) (w 0x49e1ff81eb04d9 0x2202094c21910e5 0x43c093411d823a 0x2409d882c821f)) (q (w 0xd540bb85748013 0x194c0518844824f 0x43e2f6810e8147 0x11d412280431155) (w 0x4be1be8000825b 0x17cc03a8ad511fd 0x63c38c80af11c6 0x92c38e41318ca6)))) (q (q (q (w 0x194c45880790a16 0x1d447140798cee 0x114c03c82ed05a6 0x1f14469848d0f3e) (w 0x10ac31440758cee 0x99c1d98139047e 0x4c403a82c30102 0x19dc3e28653107a)) (q (w 0xe6a03ac1790192 0x6443640798a1a 0x4de329837a8103 0x222209cc0191039) (w 0x20aa09fc5bf19c6 0x35c14840f781ee 0x35e12482eb02ba 0x19cc079825f0c35))) (q (q (w 0x221409d889681e7 0x53627e81c68277 0x21da00ac01512bd 0x4a4434411d823a) (w 0x22ac004888e8253 0x33e408d8b9a8013 0x21ac0d3881c82a3 0x56e00c885482b3)) (q (w 0x21620a0c14110f9 0x484444415d842e 0x5c417a86d08243 0x366a0b2c5970bf2) (w 0x28a0b8c5f902e2 0x274a051c5ed021e 0x364c3e2892f05a6 0x194c2f6858f1962))))))))) (q (q (q (q (q (q (q (w 0x1ca4467410f8cee 0x5ce12484f70612 0x5de2b6861f1b2d 0x11320bcc1c102bd) (w 0x1940a8416382c6 0x161c54b876310f2 0x69401541518b32 0x5442d2822110ae)) (q (w 0x4f609e815e82a3 0xf44028415182a2 0x21ec44885fd00ca 0x1462cc8151110e) (w 0x270a0a8c02f1055 0x34c318810500ca 0x12cc160802b012a 0x5ee33b89a51626))) (q (q (w 0x4720afc31502bd 0x220c43c822102f6 0x90c159417b827a 0x27dc35c8645044a) (w 0x61c10782270352 0xac33380948307 0x144204ac13d02f6 0x59c0528c89016e)) (q (w 0x2de33784430b66 0x4c405780311805 0x32402388b305e6 0x222425786770e4a) (w 0x5841008014808f 0x257c466816b01b6 0x21a4023801b05e6 0x2164410816f016e)))) (q (q (q (w 0x19bc117853b0172 0x223c44488870386 0x1440bd80950442 0x27ec0944015895e) (w 0x30c0c481688037 0x403281c9020a 0x1941064047802a 0x11c09480730002)) (q (w 0x11e00a843708ea 0x11c21b806910e9 0x146023882d002a 0x3554605877503ad) (w 0x4b408480d309b2 0x2a4c14384751132 0x144074843710ea 0x1a023c015008e))) (q (q (w 0x5842018d5b019a 0x19c40c38107034e 0x11a003c53b0386 0x40a028c0150342) (w 0x2a202dc0ff00b6 0x30c07c818902aa 0x1dcc50b87a2812b 0x124030832510ca)) (q (w 0x2541a08105066e 0x694333805100b6 0x5407484370086 0x146023853b0386) (w 0x100c0038c5703c5 0x2340ac8187020e 0x21d400d81c30a7a 0x10dc23a804700a2))))) (q (q (q (q (w 0x27ec4504007802a 0x98408f8069104a 0x1e00a8475000e 0x9c200ac41501a1) (w 0x6e329826f01aa 0xf52023c4430501 0x190c0de80a70026 0x11f44d98ccb0c72)) (q (w 0x4f444140139102 0x1c257802080a3 0x10c43185650043 0x257418c408d80a2) (w 0x924138826f003e 0x1c27b801f8ca6 0xb140b98006812b 0x113c02880950586))) (q (q (w 0xe9a046c08d0aca 0x1c046885f0b4a 0x20b2046c1f30aca 0x1c046851500ee) (w 0x27203bc0430aca 0x26c0dc882d0d96 0x1594003851500ee 0x60a03bc043011a)) (q (w 0x1dc41688830172 0x7cc0008077811a 0x15944618006811b 0x2243cc409580ee) (w 0x46408a84fd1982 0x215c44084e505ba 0x1dc2b280070a2a 0x4f40698095011a)))) (q (q (q (w 0x540e4801280ef 0x4e04a808d00ee 0x1b2c5fb80eb0289 0x145440f88571896) (w 0x2340098565000e 0x45203bc13d0d12 0xb743cc81190112 0x2fdc09980d309ca)) (q (w 0x145442b88811896 0x1dc0468565000e 0x76c64e882a8113 0x4c03b80890b66) (w 0x194106881e80ef 0x4c03b81a5002a 0x7744414013811a 0x4c2b2800710ea))) (q (q (w 0xd9c48b401582f2 0x7411780650392 0x15940038015003b 0x3d410640158026) (w 0xc3b9807780ca 0x4c43a8883105a 0x2360008089802a 0x207441380850201)) (q (w 0x1c046807708f2 0x22400a80130aca 0x1dc0af881e80ef 0x1c009801d002a) (w 0x8442e40138aca 0x13dc0d540158026 0x54010c351003b 0xd2c177817680ef)))))) (q (q (q (q (q (w 0x233c00e84810612 0x194c00b84f701ca 0x17f40ea885f095e 0x7600a801300ee) (w 0x7c4a785171299 0x17f400e87f7058a 0x92422780130ca6 0x740108862803b)) (q (w 0x3a00ac043002a 0x16c06c88cd05ce 0xa1c00a8221004a 0x1a441681f300a2) (w 0x560698466801f 0x220200ec79900c2 0x13d4250401f81c6 0x3c0f980008043))) (q (q (w 0x3c504805a8087 0x312c51a40518492 0x114009887b001e 0x3e0218051103e) (w 0x4746258cc10039 0x14407b804310ae 0x19400f401d801e 0x74007805101ee)) (q (w 0x76122800f8086 0x7e00e800f00e5 0x7400f8ca101ed 0x21d403588a0803b) (w 0x21b200fc013001e 0x4c44d8007010a 0x1282003c01f001e 0x1c00f801d0a12)))) (q (q (q (w 0xe40108128800f 0x7400f8007023e 0x220a003c013001e 0xac110801d852a) (w 0x3e003800f10ce 0x4c43d81571105 0x7e003800f023a 0xd40be870d1591)) (q (w 0x36740a680330cfa 0x17b462489d30156 0x220c2578c4b15fe 0x474009887b10fa) (w 0x163c007801f000e 0x1e009800710f6 0x1a007cc9d1155 0x7ec0fa4007827a))) (q (q (w 0x27c410401381a6 0x7e003888f110e 0x188403180bd036d 0x5c451a89d31256) (w 0x12242758a23001a 0x1c329836901de 0x52c04583ca801b 0x258c0ba814f01b6)) (q (w 0x9c006882d10ea 0x3bc24484eb1446 0x361be800706d2 0x230c03e80bd0169) (w 0x22844128aff133a 0x288c00f81a5001a 0xda4077848909d6 0x6cc411400d800e))))) (q (q (q (q (w 0x39a010c007159a 0xfec6128d0d0c56 0x340e8839d122e 0x3bc02e83690912) (w 0x27c003400d800e 0x300c6c38abc804f 0x12bc05180c1017e 0x17b40a68007021e)) (q (w 0x19f46ce80ab006a 0x82019c4fd13a6 0x30c0d286630216 0x43c10e8033103a) (w 0x37441384fd15fe 0x2ee44a74021800e 0x20b40a781750296 0x1c3298021114e))) (q (q (w 0x3f40f28ae28043 0x2944a780c70396 0xc406c80db0ac6 0x230c179899d1192) (w 0x209444d84fd15fe 0x7c00680211142 0x360038653095e 0x101410586e5068d)) (q (w 0x1054058809111de 0x2941b3866f01de 0x58a006c00d0fa6 0x21c00880ed0c6a) (w 0x3644238489091e 0xbcc45988cd09d6 0x340178007043a 0x209c08788248023)))) (q (q (q (w 0xbc003821d0022 0x5b44164011801a 0x87400888a71142 0x46006802f000e) (w 0x2384275864317d5 0x23340b580d909d2 0xbcc1b3866f12be 0x25b44f540218022)) (q (w 0x5440a981991046 0x33e408d80070042 0x33a010c00d0022 0x54c0cc8899064a) (w 0x33e408d80210012 0x1c00685150022 0x3600385a70076 0x34003809f0101))) (q (q (w 0x874017801f193a 0x4c1cd4011800e 0x1b8c1e089c510da 0x1bfc2ad82a30966) (w 0x36406d84890322 0x7c275850b0a06 0x230c45980ad119a 0x12bc013889b05e6)) (q (w 0x67c4ce8249001a 0x460088677000e 0x48c0cf8bf70011 0x2194453814f0256) (w 0x258c0038393001a 0x4600380111142 0x3274009c00d0271 0x544415801f0043))))))) (q (q (q (q (q (q (w 0x209c416810f0022 0x11a008c011104a 0x30c3378c89040e 0x3400fc44301be) (w 0x14540e080278022 0x2f3400f400f801e 0x1454008800d1186 0x734033400f801e)) (q (w 0xbc1cd80fd09aa 0x322402380270a1a 0x30c3378007001a 0x704008844301be) (w 0x11a013c00f0012 0x70401380110d7e 0x14c0fb88988063 0x19bc003804703e2))) (q (q (w 0x9c018888f179a 0x6a007c00f0022 0x1f446680db0e56 0xbcc05688c315fe) (w 0x6e003899d0492 0x34089801910de 0x17cc0f74019801e 0x1b1436380550cfa)) (q (w 0x2c425784eb0a1e 0x233406c80cb03e2 0x19bc257888d05e6 0x4a404580090022) (w 0x9e003800f0032 0x1b1c33e85f30afd 0x1c25784130d8a 0x140c1af88a88063)))) (q (q (q (w 0x1b6c3a180310a16 0x2b446680db0196 0x12bc013815d05e6 0x9240088565001a) (w 0x4a404584750012 0x484003800f0032 0x94200cc4750032 0xb4343806f022e)) (q (w 0xf1c2f086b50f36 0x57401780070cc2 0x107c1cd82dd001a 0x1ecc037879a804f) (w 0x9c442832b026a 0x57401780070736 0x13ac0b34027801a 0x643448011011e))) (q (q (w 0x1594092400f801e 0x64003800f0022 0xb42df86a8805b 0x229c092402d8032) (w 0x1594003800f005a 0x2082007c0190022 0x3c0a8882b0042 0x2dd40a1801e8033)) (q (w 0x20b400885150026 0x4e0078019001a 0x30c1a0807902cd 0x13c06f85691046) (w 0x6400880070886 0x1d440e401f801e 0x12bc0098821003e 0x20b40088565000e))))) (q (q (q (q (w 0x34007881b104e 0x30c1c7400f8032 0x16cc64488ef1a1a 0x3c43398443105e) (w 0x13f40258c208023 0x1454008811302b6 0x4e0078287001a 0x2f4322805701c1)) (q (w 0x12bc16e80a300b2 0xa1c22080f10ce6 0x1c0e78475001e 0x22141e3879b001a) (w 0x5942f6878b024e 0x1c0078673110e 0x2234094800d10b2 0xa42c240198012))) (q (q (w 0x7fc1b680970292 0x9040368313004e 0xf1c2f1879b067a 0x1c339853b0cc2) (w 0x31416d800d10b2 0x13200fc00f01e2 0x172c01b80bd0966 0x2164003801f0276)) (q (w 0x31416d8129001a 0x64446800f01e2 0x4c007800d0022 0x1b1c30381a28033) (w 0x13ac0b582e70716 0x34cc35c82110692 0x218c02480a513b6 0x6401781030c2a)))) (q (q (q (w 0x3400380130012 0x2600780f10ce6 0x2164434810f00e9 0x1c2578011111e) (w 0x3c1438441001a 0x26009800908ea 0x1041cd80710131 0x3cc35c836d0482)) (q (w 0x29403d89db0426 0x7c4081861500ce 0x19cc00680070012 0x1c2d3800f01e2) (w 0x504227801a8013 0x1cac472400d8012 0x1624e80050f4a 0x233c00b84f705de))) (q (q (w 0x220c0048141000e 0x1c00480ad001a 0x12006c249089e 0x5044db84f50826) (w 0x1c4ce82490012 0x2400680f6800b 0x2453f811c801b 0x3dc006811d025a)) (q (w 0x12bc005400d8012 0x2446188828017 0x194c06b818e801f 0x69402788788023) (w 0x432009c009000e 0xa341a5848507da 0x1c4c01186d311b6 0x13d409f8011093a)))))) (q (q (q (q (w 0x67c257899d16b2 0x1c12489b70a2a 0x3c00580068023 0x6940d7400b889e) (w 0x2e003800b026e 0xce426c814f0405 0x9244ce86770222 0x21f40058221033e)) (q (w 0x215c003865301a6 0x2444180090026 0x1af2009ca7f001f 0x1c4c072849d0106) (w 0x67c46782ef002e 0x141c0bf4019800e 0xdf401281970032 0x5c177896301f6))) (q (q (w 0x67c25788cf01ca 0x1c0278013001e 0x34004800b0442 0x2e0068013114e) (w 0x2440f80011059 0x2c0278823034a 0x1e92000c007001a 0x158c2ab8ac90466)) (q (w 0x2b1c03e80a11806 0xbcc57f895f119a 0x88412484af015a 0x2674433808b10fa) (w 0x2400082291106 0x219c4418295000e 0x2e00480010442 0x1fc43a80110009)))) (q (q (q (w 0x8a400382210016 0x401580090002 0x9141148a7f0012 0x2ea000c0010012) (w 0xb7400a81190126 0x69442b84970f32 0x34c00386630002 0x16004888109ca)) (q (w 0x139400282dd05c5 0x219c004888101a6 0x1f5c01e40058012 0x2204002844f0442) (w 0xc5401f400b8012 0x400580b30012 0x244408005089e 0x113c004802a8017))) (q (q (w 0x51a002c00b000a 0x219a005c00101a6 0x14110800b003a 0x145402240058012) (w 0x160048001000a 0x2606981810001 0x31f4353853f01fd 0xc004800110aa)) (q (w 0x2443a812f000a 0x1c2d380050006 0xbe 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h32 h44 h56 h59 h60 h64 h66 h76 h78 h92 h96 h108 h120 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u80 := (R u96 (R u78 (R u76 Z815 76) 78) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4037,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1129,(R u101 Z1995 101),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z353,Z4131,Z353,Z353⟩,(R Z1338 u92 92),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u96 Z1636 96),(R u15 Z2395 15),Z3495⟩,⟨Z962,Z1822,Z2644,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4056,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1168 85),Z2033,(R u57 Z2925 57)⟩,⟨⟨(R u1 Z408 1),(R Z4153 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1391 u92 92),(R u37 Z2296 37),Z3187⟩,⟨(R u15 Z729 15),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3560⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1873 37),(R u60 Z2662 60),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4088,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1222 96),Z2086,(R u121 Z2941 121)⟩,⟨Z479,Z1500,Z2346,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2548,Z3649⟩,⟨(R u21 Z1045 21),Z1905,(R u37 (R u21 Z2719 21) 37),Z3997⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4109,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1280 121),Z2150,(R u121 Z2977 121)⟩,⟨(R u15 Z529 15),Z1544,Z2372,Z3359⟩,⟨Z924,Z1796,Z2592,Z3765⟩,⟨Z1076,(R u101 Z1940 101),Z2796,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4041,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1133 21),Z2009,(R u56 Z2875 56)⟩,⟨⟨Z370,Z4135,Z370,Z370⟩,Z1353,(R Z2218 u108 108),Z3158⟩,⟨(R u78 Z650 78),(R u96 (R Z1654 u92 92) 96),(R u15 Z2401 15),Z3501⟩,⟨Z972,(R (R Z1842 u44 44) u164 164),(R u56 Z2648 56),Z3872⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4060,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1188,Z2048,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨(R u1 Z420 1),(R Z4161 u127 127),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1452 21),(R u101 Z2310 101),Z3203⟩,⟨(R u15 Z740 15),Z1724,(R Z2482 u108 108),Z3601⟩,⟨Z1021,(R u37 Z1885 37),(R u56 Z2666 56),Z3983⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u57 Z1239 57),(R u121 Z2102 121),(R u121 Z2945 121)⟩,⟨(R u76 Z488 76),(R (R Z1524 u14 14) u32 32),Z2356,(R u96 Z3306 96)⟩,⟨Z883,Z1765,(R Z2563 u178 178),Z3665⟩,⟨(R u21 Z1057 21),(R u37 Z1910 37),(R u101 (R u85 Z2745 85) 101),Z4001⟩⟩,⟨⟨⟨Z247,Z4115,Z247,Z247⟩,Z1296,(R Z2164 u108 108),(R u121 Z2981 121)⟩,⟨(R u76 Z541 76),(R u15 Z1565 15),Z2376,Z3412⟩,⟨(R Z934 u66 66),Z1800,Z2607,Z3774⟩,⟨(R u21 Z1081 21),(R u37 Z1960 37),(R Z2803 u120 120),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4045,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R u56 Z2019 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R Z377 u136 136),Z4141,(R Z377 u136 136),(R Z377 u136 136)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2222,Z3176⟩,⟨(R u78 Z714 78),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z2432 u79 79) u127 127),Z3519⟩,⟨Z983,Z1850,(R u56 Z2653 56),Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4080,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1195 56),(R Z2058 u120 120),(R u121 Z2933 121)⟩,⟨(R u65 Z440 65),(R u21 Z1461 21),Z2325,Z3207⟩,⟨(R (R u15 Z749 15) u143 143),Z1729,(R (R Z2486 u80 80) u108 108),Z3613⟩,⟨Z1028,(R u101 Z1891 101),Z2683,Z3989⟩⟩,⟨⟨⟨Z157,(R Z4101 u127 127),Z157,Z157⟩,(R u57 Z1251 57),Z2122,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u78 (R u76 Z497 76) 78),Z1533,(R u78 Z2362 78),Z3319⟩,⟨Z898,Z1773,Z2579,Z3689⟩,⟨(R u85 Z1062 85),(R u37 Z1914 37),(R u56 Z2765 56),Z4005⟩⟩,⟨⟨⟨Z289,Z4119,Z289,Z289⟩,(R (R Z1311 u28 28) u154 154),Z2168,(R u121 Z3040 121)⟩,⟨(R u76 Z548 76),Z1571,(R u15 Z2386 15),Z3445⟩,⟨Z943,Z1810,(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨(R u85 Z1103 85),(R u37 Z1971 37),(R u56 Z2813 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1157 85),(R u56 Z2028 56),(R u57 Z2917 57)⟩,⟨⟨(R Z403 u80 80),(R Z4147 u127 127),(R Z403 u80 80),(R Z403 u80 80)⟩,Z1384,(R u37 Z2284 37),(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 (R u1 Z1677 1) 37),Z2439,Z3525⟩,⟨Z992,Z1867,(R u60 (R u56 Z2658 56) 60),Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4084,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u96 Z1213 96),(R u57 Z2070 57),(R u121 Z2937 121)⟩,⟨(R u65 Z447 65),(R u85 Z1475 85),Z2335,Z3225⟩,⟨(R u21 (R u1 Z836 1) 21),Z1737,Z2511,Z3639⟩,⟨(R Z1039 u92 92),(R u101 Z1896 101),(R (R Z2699 u120 120) u124 124),Z3993⟩⟩,⟨⟨⟨Z173,Z4105,Z173,Z173⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u170 170),(R u57 Z2953 57)⟩,⟨Z512,(R u96 (R u78 Z1540 78) 96),(R u78 Z2368 78),Z3325⟩,⟨Z906,Z1785,Z2588,Z3742⟩,⟨(R u85 Z1068 85),(R u101 Z1936 101),(R u56 Z2769 56),Z4013⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4125,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1331,Z2183,(R u57 Z3111 57)⟩,⟨(R u76 Z593 76),(R u96 Z1580 96),Z2390,Z3488⟩,⟨Z954,Z1815,Z2630,Z3824⟩,⟨(R u85 Z1109 85),(R u101 Z1985 101),Z2824,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4038,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u56 Z2862 56)⟩,⟨⟨Z359,(R Z4132 u127 127),Z359,Z359⟩,Z1339,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3129⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u96 Z1641 96),(R u15 Z2398 15),Z3496⟩,⟨Z969,Z1825,Z2645,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),Z2042,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1392 u92 92),(R Z2299 u173 173),Z3188⟩,⟨(R u15 Z730 15),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3561⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1875 37),Z2663,(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4089,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1225 96),(R u121 Z2093 121),(R u121 Z2942 121)⟩,⟨(R (R Z480 u12 12) u14 14),Z1507,(R Z2351 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1760 u66 66),Z2551,Z3651⟩,⟨(R u21 Z1046 21),(R u37 Z1906 37),(R u37 (R u21 Z2720 21) 37),Z3998⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4112,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1288,Z2160,(R u121 Z2978 121)⟩,⟨(R u15 Z530 15),(R u78 Z1545 78),(R u78 Z2373 78),Z3375⟩,⟨Z927,Z1797,Z2593,Z3767⟩,⟨(R u21 Z1077 21),(R u101 Z1941 101),Z2797,Z4018⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4042,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1140 21),Z2011,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨Z371,Z4136,Z371,Z371⟩,Z1355,(R Z2219 u108 108),Z3166⟩,⟨(R u78 Z651 78),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u15 Z2402 15),Z3505⟩,⟨Z980,(R (R Z1843 u44 44) u164 164),(R u60 Z2649 60),Z3899⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4063,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1189 56),Z2050,(R u121 Z2930 121)⟩,⟨⟨(R Z429 u137 137),(R Z4167 u127 127),(R Z429 u137 137),(R Z429 u137 137)⟩,(R u21 Z1455 21),(R u101 Z2313 101),Z3204⟩,⟨(R u15 Z743 15),Z1726,(R (R Z2483 u80 80) u108 108),Z3602⟩,⟨Z1022,(R u37 (R Z1888 u5 5) 37),(R u60 Z2667 60),Z3984⟩⟩,⟨⟨⟨Z148,Z4094,Z148,Z148⟩,(R u57 Z1242 57),(R u121 Z2106 121),Z2946⟩,⟨(R u76 Z489 76),(R u96 Z1527 96),Z2358,(R (R (R Z3311 u120 120) u124 124) u127 127)⟩,⟨Z894,Z1770,(R Z2565 u178 178),Z3666⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u101 (R u85 Z2746 85) 101),Z4002⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4116,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1305,(R Z2165 u108 108),(R u121 Z2982 121)⟩,⟨(R u76 Z542 76),Z1566,Z2382,Z3415⟩,⟨Z936,Z1801,Z2610,Z3810⟩,⟨(R u21 Z1083 21),(R u37 Z1961 37),Z2806,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4048,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),Z2022,(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z391,Z4142,Z391,Z391⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2276,Z3178⟩,⟨(R (R u78 Z718 78) u80 80),Z1659,(R (R Z2434 u79 79) u127 127),Z3521⟩,⟨Z985,Z1854,(R u56 Z2654 56),Z3905⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1198 56),(R Z2060 u120 120),(R u121 Z2934 121)⟩,⟨(R u65 Z441 65),(R u21 Z1462 21),Z2329,Z3208⟩,⟨(R u15 Z786 15),Z1732,(R (R Z2487 u80 80) u108 108),Z3632⟩,⟨Z1034,(R u101 Z1892 101),Z2689,Z3990⟩⟩,⟨⟨⟨Z160,(R Z4102 u127 127),Z160,Z160⟩,(R u57 Z1254 57),Z2124,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u78 Z1536 78),(R u78 Z2365 78),Z3321⟩,⟨Z899,Z1774,Z2580,Z3690⟩,⟨(R u85 Z1064 85),(R u101 Z1932 101),(R u56 Z2766 56),Z4006⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4122,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R (R Z1312 u28 28) u154 154),(R Z2169 u108 108),(R u121 Z3041 121)⟩,⟨Z554,(R u15 Z1572 15),Z2387,Z3449⟩,⟨Z944,Z1811,(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨(R u85 Z1106 85),(R u37 Z1972 37),(R u56 Z2814 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2029,(R u57 Z2918 57)⟩,⟨⟨(R Z404 u80 80),Z4148,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1388 u92 92),(R u37 Z2285 37),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z725 15),(R u37 (R u1 Z1678 1) 37),Z2444,Z3545⟩,⟨Z995,(R Z1868 u108 108),(R u56 Z2659 56),Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4085,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1216 96),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨Z455,(R u85 Z1482 85),Z2340,Z3226⟩,⟨(R u21 (R u1 Z842 1) 21),Z1749,(R u121 Z2516 121),Z3641⟩,⟨(R Z1040 u92 92),(R u101 Z1898 101),Z2700,Z3994⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4106,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1271 121),(R (R Z2140 u44 44) u170 170),(R u57 Z2954 57)⟩,⟨(R u15 Z524 15),(R u96 Z1541 96),Z2369,Z3327⟩,⟨Z908,Z1787,Z2589,Z3746⟩,⟨(R u85 Z1069 85),(R u101 Z1937 101),Z2770,Z4014⟩⟩,⟨⟨⟨Z333,Z4126,Z333,Z333⟩,(R Z1335 u92 92),Z2185,(R u57 Z3112 57)⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u96 Z1584 96),(R u15 Z2391 15),Z3489⟩,⟨Z956,Z1817,Z2641,Z3825⟩,⟨(R u85 Z1111 85),(R u101 Z1986 101),Z2832,(R Z4033 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4039,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R u56 Z2863 56)⟩,⟨⟨Z360,Z4133,Z360,Z360⟩,(R Z1340 u92 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3137 121)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u96 Z1647 96),Z2399,Z3498⟩,⟨Z970,Z1831,Z2646,Z3870⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4058,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1170 85),Z2044,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z414 1),Z4159,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1393,(R u101 Z2304 101),Z3198⟩,⟨(R u15 Z731 15),Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3598⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1879 37),(R u60 (R u56 Z2664 56) 60),Z3981⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4090,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1231 u120 120),(R u121 Z2096 121),(R u121 Z2943 121)⟩,⟨(R (R Z481 u12 12) u14 14),Z1518,(R Z2353 u14 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1761 u66 66),Z2560,Z3661⟩,⟨(R u21 Z1050 21),(R u37 Z1907 37),(R u101 (R u85 Z2736 85) 101),Z3999⟩⟩,⟨⟨⟨(R u76 Z187 76),(R Z4113 u127 127),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1293,Z2161,(R u121 Z2979 121)⟩,⟨(R u15 Z531 15),(R u78 Z1546 78),(R u78 Z2374 78),Z3385⟩,⟨(R Z930 u66 66),Z1798,Z2594,Z3769⟩,⟨(R u21 Z1078 21),Z1958,Z2798,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1141 21),Z2016,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨Z373,Z4139,Z373,Z373⟩,Z1358,(R Z2220 u108 108),Z3167⟩,⟨(R u78 Z654 78),(R u96 (R Z1656 u80 80) 96),Z2409,Z3506⟩,⟨Z981,(R (R Z1844 u44 44) u164 164),Z2651,Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4064 u127 127),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1192 56),Z2052,(R u121 Z2931 121)⟩,⟨(R u65 Z434 65),(R u21 Z1456 21),(R u101 Z2316 101),Z3205⟩,⟨(R (R u15 Z745 15) u143 143),Z1727,(R (R Z2484 u80 80) u108 108),Z3604⟩,⟨Z1025,(R u101 Z1889 101),Z2676,Z3985⟩⟩,⟨⟨⟨Z151,Z4099,Z151,Z151⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u78 Z491 78),(R u96 (R u78 Z1529 78) 96),(R u78 Z2359 78),Z3317⟩,⟨Z896,Z1771,(R Z2567 u178 178),Z3668⟩,⟨(R u85 Z1060 85),(R u37 Z1912 37),Z2753,Z4003⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4117,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1309 u28 28) u154 154),(R Z2166 u108 108),(R Z2998 u124 124)⟩,⟨(R u76 Z546 76),(R u15 Z1569 15),Z2383,Z3417⟩,⟨Z941,Z1808,Z2613,Z3811⟩,⟨(R u21 Z1085 21),(R u37 Z1969 37),(R u56 Z2811 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4049 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1154 u151 151),(R u56 Z2023 56),(R u57 Z2915 57)⟩,⟨⟨Z398,Z4143,Z398,Z398⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2278 37),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 (R u1 Z1666 1) 37),Z2435,Z3522⟩,⟨Z989,(R Z1865 u108 108),(R u60 Z2655 60),Z3906⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1201 56),Z2064,(R u121 Z2935 121)⟩,⟨(R u65 Z443 65),(R u21 Z1467 21),Z2330,Z3209⟩,⟨(R (R (R Z803 u12 12) u14 14) u32 32),Z1734,Z2488,Z3635⟩,⟨(R Z1036 u92 92),(R u101 Z1894 101),(R (R Z2695 u120 120) u124 124),Z3991⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4103,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1256,Z2126,(R u57 Z2951 57)⟩,⟨(R u76 Z501 76),(R u96 (R u78 Z1538 78) 96),Z2366,Z3322⟩,⟨Z901,Z1775,Z2583,Z3696⟩,⟨(R u85 Z1065 85),(R u101 Z1933 101),(R u56 Z2767 56),Z4007⟩⟩,⟨⟨⟨Z300,(R Z4123 u127 127),Z300,Z300⟩,(R Z1313 u154 154),Z2170,Z3105⟩,⟨Z558,(R u15 Z1573 15),Z2388,Z3471⟩,⟨Z945,Z1813,(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨(R u85 Z1107 85),(R u37 Z1974 37),(R u56 Z2815 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),(R u56 Z2030 56),(R u57 Z2923 57)⟩,⟨⟨(R Z405 u80 80),Z4149,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1389 u92 92),(R u37 Z2287 37),(R Z3183 u190 190)⟩,⟨(R u15 Z727 15),(R u101 (R u65 Z1692 65) 101),Z2450,Z3546⟩,⟨Z1001,(R Z1869 u108 108),(R u56 Z2660 56),Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4086,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u96 Z1219 96),(R u57 Z2076 57),(R u121 Z2939 121)⟩,⟨Z459,(R u85 Z1487 85),Z2341,Z3227⟩,⟨(R u21 (R u1 Z847 1) 21),Z1750,Z2541,Z3644⟩,⟨(R Z1041 u92 92),(R u101 Z1901 101),(R u37 (R u21 Z2710 21) 37),Z3995⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4107,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1274 121),(R (R Z2141 u44 44) u170 170),(R u57 Z2955 57)⟩,⟨(R u15 Z525 15),(R u96 (R u78 Z1542 78) 96),(R u78 Z2370 78),Z3328⟩,⟨Z920,Z1788,Z2590,Z3749⟩,⟨(R u85 Z1073 85),(R u101 Z1938 101),Z2771,(R Z4015 u127 127)⟩⟩,⟨⟨⟨Z336,Z4127,Z336,Z336⟩,(R Z1336 u92 92),Z2188,(R u57 Z3117 57)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R (R Z1605 u79 79) u127 127),(R u15 Z2392 15),Z3491⟩,⟨Z957,Z1818,Z2642,Z3854⟩,⟨(R u85 Z1112 85),(R u101 Z1987 101),Z2851,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4040,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1132 21),(R u101 Z2000 101),(R u56 Z2869 56)⟩,⟨⟨Z363,Z4134,Z363,Z363⟩,Z1341,(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨(R (R Z643 u5 5) u14 14),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u15 Z2400 15),Z3500⟩,⟨Z971,(R (R Z1839 u44 44) u164 164),Z2647,Z3871⟩⟩,⟨⟨⟨Z88,Z4059,Z88,Z88⟩,Z1182,Z2046,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z417 1),(R Z4160 u127 127),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1449 21),(R u101 Z2307 101),Z3199⟩,⟨(R u15 Z734 15),Z1723,Z2475,Z3599⟩,⟨Z1016,(R u37 Z1880 37),(R u60 (R u56 Z2665 56) 60),Z3982⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R u121 Z2100 121),(R u121 Z2944 121)⟩,⟨(R u78 (R u76 Z486 76) 78),(R (R Z1521 u14 14) u32 32),(R Z2354 u14 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1763 u66 66),(R Z2562 u178 178),Z3663⟩,⟨(R u21 Z1053 21),(R u37 Z1908 37),(R u101 (R u85 Z2742 85) 101),Z4000⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4114,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1294,Z2162,(R u121 Z2980 121)⟩,⟨Z532,Z1553,(R u78 Z2375 78),Z3390⟩,⟨(R Z932 u66 66),Z1799,Z2606,Z3773⟩,⟨(R u21 Z1080 21),(R u37 Z1959 37),(R Z2802 u120 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4044,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),(R u56 Z2017 56),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R Z376 u136 136),(R Z4140 u127 127),(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2221 u108 108),Z3168⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2413,Z3517⟩,⟨Z982,Z1845,(R u60 (R u56 Z2652 56) 60),Z3901⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4079,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1194,Z2055,(R u121 Z2932 121)⟩,⟨(R u65 Z437 65),(R u21 Z1458 21),(R u101 Z2317 101),Z3206⟩,⟨(R (R u15 Z748 15) u143 143),Z1728,(R Z2485 u80 80),Z3609⟩,⟨Z1027,(R u101 Z1890 101),Z2677,Z3986⟩⟩,⟨⟨⟨Z154,Z4100,Z154,Z154⟩,(R u57 Z1248 57),Z2117,(R u60 (R u57 Z2948 57) 60)⟩,⟨Z495,(R u96 Z1530 96),Z2361,Z3318⟩,⟨Z897,Z1772,Z2574,Z3670⟩,⟨(R u85 Z1061 85),(R u37 Z1913 37),(R u56 Z2764 56),Z4004⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4118,(R u78 Z288 78),(R u78 Z288 78)⟩,(R (R Z1310 u28 28) u154 154),(R Z2167 u108 108),(R u121 Z3039 121)⟩,⟨(R u76 Z547 76),(R u15 Z1570 15),Z2385,Z3418⟩,⟨Z942,Z1809,(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨(R Z1102 u150 150),(R u37 Z1970 37),(R u56 Z2812 56),Z4025⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4051,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u85 Z1156 85),(R u56 Z2025 56),(R u57 Z2916 57)⟩,⟨⟨(R Z400 u80 80),Z4146,(R Z400 u80 80),(R Z400 u80 80)⟩,(R (R Z1367 u59 59) u155 155),(R u37 Z2281 37),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u78 Z721 78) u80 80),(R u37 (R u1 Z1672 1) 37),Z2437,Z3524⟩,⟨Z990,(R Z1866 u108 108),(R u60 Z2656 60),Z3907⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1203 u32 32),(R u57 Z2067 57),(R u121 Z2936 121)⟩,⟨(R u65 Z446 65),(R Z1470 u157 157),Z2332,Z3210⟩,⟨Z830,Z1735,(R u57 Z2490 57),Z3637⟩,⟨(R Z1037 u92 92),(R u101 Z1895 101),(R (R Z2698 u120 120) u124 124),Z3992⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4104,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u121 Z1265 121),Z2135,(R u57 Z2952 57)⟩,⟨(R u78 Z504 78),(R u96 Z1539 96),Z2367,Z3323⟩,⟨Z903,Z1782,Z2586,Z3703⟩,⟨(R u85 Z1066 85),(R u101 Z1934 101),(R u56 Z2768 56),Z4008⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4124,(R u15 Z308 15),(R u15 Z308 15)⟩,(R (R Z1314 u28 28) u154 154),Z2181,(R u57 Z3106 57)⟩,⟨(R Z564 u79 79),(R Z1575 u32 32),(R u15 Z2389 15),Z3475⟩,⟨Z946,Z1814,Z2629,Z3823⟩,⟨(R u85 Z1108 85),(R Z1983 u167 167),Z2823,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1167 85),(R u56 Z2031 56),(R u57 Z2924 57)⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R Z1390 u92 92),(R u37 Z2290 37),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 Z728 15),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3559⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1870 u108 108),(R u60 Z2661 60),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4087,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1220,(R u57 Z2080 57),(R u121 Z2940 121)⟩,⟨Z469,(R u85 Z1488 85),Z2343,Z3231⟩,⟨(R u21 (R u1 Z849 1) 21),Z1752,Z2547,Z3645⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2716 21) 37),Z3996⟩⟩,⟨⟨⟨Z177,Z4108,Z177,Z177⟩,(R u121 Z1277 121),(R (R Z2143 u44 44) u170 170),(R u57 Z2956 57)⟩,⟨Z528,(R u78 Z1543 78),(R u78 Z2371 78),Z3351⟩,⟨Z922,Z1791,Z2591,Z3756⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1939 101),Z2778,(R Z4016 u127 127)⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u79 79),Z4128,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1337 u92 92),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u96 Z1634 96),Z2394,Z3493⟩,⟨Z959,Z1819,Z2643,Z3865⟩,⟨Z1128,(R u101 Z1988 101),(R (R Z2853 u120 120) u127 127),Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
