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
private def s2518309 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227955796) (lf 57349) (lf 57349)) (lf 12819243183) (lf 123709085573265) (lf 1728691)) (node (lf 44533509529617) (lf 279253416822489110) (lf 14832853203) (lf 1126035162746568894)) (node (lf 120958896783508) (lf 581699) (lf 6913040483) (lf 3178833)) (node (lf 1384489) (lf 1044949476249731208) (lf 893035) (lf 100066832859176))) (node (node (node (lf 4630683653) (lf 15772450916) (lf 4630683653) (lf 4630683653)) (lf 3288702993) (lf 14295916691) (lf 16443547861)) (node (lf 14161191059) (lf 4501284810151336230938) (lf 123709890978005) (lf 3244301)) (node (lf 319523) (lf 97926681079912863791333380) (lf 9003074085041038983332) (lf 3252619)) (node (lf 1044928033423917192) (lf 5436448837) (lf 110016824868412175078228012) (lf 116560312827956))) (node (node (lf 13355901063) (lf 3959840787) (lf 134705007206549) (lf 16980599003)) (node (lf 1482901) (lf 12685058221) (lf 9298167940976811344076) (lf 3227943)) (node (lf 88255274378863047984037892) (lf 56630687948871) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 1925295) (lf 15906480269) (lf 7315726385) (lf 12214689846))) (node (node (lf 110512261177481) (lf 522446697188851732) (lf 122609976533143) (lf 139104127525053)) (node (lf 14429905047) (lf 12819292335) (lf 1008928926708973774) (lf 3326269)) (node (lf 56628540203047) (lf 1646665) (lf 7047258185) (lf 14227767331)) (node (lf 11611185293) (lf 16040845519) (lf 679987) (lf 1597547)))) (node (node (node (node (lf 286739) (lf 125358687682646) (lf 286739) (lf 286739)) (lf 11745419407) (lf 123709085524113) (lf 958565)) (node (lf 792713258540826760) (lf 1107989974220161190) (lf 14698569883) (lf 17249050849)) (node (lf 2214780943) (lf 1630403) (lf 59930162520133) (lf 3342685)) (node (lf 26940786647049) (lf 12175328519692063703106) (lf 1941739) (lf 116559507521576))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 11879702673) (lf 8043744303020015894674) (lf 2023655)) (node (lf 14161240211) (lf 16845889723) (lf 14832853205) (lf 3227925)) (node (lf 1368227) (lf 125908377215173) (lf 56631493189671) (lf 3277179)) (node (lf 368675) (lf 7315497029) (lf 139104127393965) (lf 126455917625396))) (node (node (lf 40134925950983) (lf 12148170899) (lf 1098995421161226388) (lf 2072701)) (node (lf 1237015) (lf 16980091053) (lf 53332690001999) (lf 3195179)) (node (lf 125906229469349) (lf 98531217821735768159698950) (lf 1908841) (lf 138548129792016)) (node (lf 1417261) (lf 7449747535) (lf 495455339618631728) (lf 13423370312))) (node (node (lf 13758505101) (lf 1098981675319574692) (lf 1108003719927611542) (lf 9445872513899808129212)) (node (lf 10067542152) (lf 12819292335) (lf 53332689952801) (lf 3227973)) (node (lf 88859811120685952352403462) (lf 44535120437257) (lf 860201) (lf 15033172003)) (node (lf 1433647) (lf 5436465225) (lf 2007267) (lf 116561655005256)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 1728595) (lf 8389566549)) (node (lf 936845489248239752) (lf 9076653868811560468630) (lf 68725987057755) (lf 3227907)) (node (lf 6375858203) (lf 46734412161093) (lf 4280131071041755430948) (lf 3228003)) (node (lf 468400752277356552) (lf 1925325) (lf 1941613) (lf 126455112319016))) (node (node (lf 4764917767) (lf 11879653521) (lf 46734814781461) (lf 16577781943)) (node (lf 46732801122309) (lf 68723570810925) (lf 15101305045) (lf 3326235)) (node (lf 29140078370853) (lf 1026937276964839618) (lf 468430992672604198) (lf 10939924496)) (node (lf 876603) (lf 14027432133) (lf 7449927759) (lf 12214362166))) (node (node (lf 9740061023700435124228) (lf 1482805) (lf 52232641470535) (lf 68727329366077)) (node (lf 3691175943) (lf 16980091061) (lf 6376054863) (lf 3326251)) (node (lf 1026919682631049378) (lf 118210990497927) (lf 860263) (lf 12080930868)) (node (lf 4094009381) (lf 7449862223) (lf 958563) (lf 14362894422))) (node (node (lf 96216999387271) (lf 1098981675319459988) (lf 6241869907) (lf 17248805055)) (node (lf 1228936) (lf 12752224432) (lf 53332622835744) (lf 3211591)) (node (lf 100616656707719) (lf 468418346611146760) (lf 128108608659625) (lf 15435874339)) (node (lf 7449485359) (lf 6510223437) (lf 2023651) (lf 126457259802696)))) (node (node (node (node (lf 1409359877) (lf 15772418144) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 6107619411) (lf 7852433461)) (node (lf 3422724115) (lf 4094124059) (lf 68725987057741) (lf 3326211)) (node (lf 6509830161) (lf 55530236715013) (lf 9003074085041039229092) (lf 3342701)) (node (lf 97318121808009) (lf 1794243) (lf 8389501005) (lf 100067638165556))) (node (node (lf 13355786375) (lf 3959857203) (lf 522464291522641940) (lf 8389615675)) (node (lf 12147925139) (lf 1548475) (lf 139103053717709) (lf 3227941)) (node (lf 55528088969221) (lf 43435608825863) (lf 128108608413863) (lf 9664225296)) (node (lf 1532077) (lf 14832738501) (lf 16040911023) (lf 117659958689846))) (node (node (lf 13490004103) (lf 33538661720085) (lf 51682885648406) (lf 563017031415988284)) (node (lf 12282159251) (lf 4228309039) (lf 15101321431) (lf 3178813)) (node (lf 56628003282983) (lf 7896134315035445444742) (lf 7047274537) (lf 1335363)) (node (lf 11879686309) (lf 16040730831) (lf 1007699) (lf 15302418532))) (node (node (lf 44531361898505) (lf 34088551858214) (lf 8255168603) (lf 1153058960071049406)) (node (lf 14698111123) (lf 17181425840) (lf 1153045214564942032) (lf 3244363)) (node (lf 127005875298439) (lf 1044949476249747652) (lf 128108541542568) (lf 1925283)) (node (lf 4228243471) (lf 6510223377) (lf 2056403) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 15772319828) (lf 155653) (lf 155653)) (lf 11879702671) (lf 123709085556937) (lf 9224480056518695862450)) (node (lf 2951695233922430500872) (lf 100617327796375) (lf 16846135515) (lf 17249050849)) (node (lf 120958896734348) (lf 680003) (lf 106993846205060452603936802) (lf 3342673)) (node (lf 26940786663461) (lf 647245) (lf 909419) (lf 11274838056))) (node (node (node (lf 4630814725) (lf 138553766936676) (lf 4630814725) (lf 4630814725)) (lf 3288670225) (lf 14698602707) (lf 16443547829)) (node (lf 10403111059) (lf 12819341499) (lf 139103322218715) (lf 3244303)) (node (lf 417827) (lf 97926681115943859833552900) (lf 1892455) (lf 3162491)) (node (lf 1044931881915957384) (lf 6241787981) (lf 139104127590605) (lf 117659824472116))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 1098999269653364932) (lf 16980598971)) (node (lf 1745045) (lf 1548469) (lf 1826911) (lf 3309863)) (node (lf 88255274414894044026257412) (lf 56630687883271) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 1532067) (lf 1695823) (lf 7315529777) (lf 15772074038))) (node (node (lf 13490266249) (lf 522450545680875540) (lf 1108007568553951430) (lf 9445872513900345131228)) (node (lf 118209782145171) (lf 1564855) (lf 1843297) (lf 3244351)) (node (lf 56628540137479) (lf 44535120453701) (lf 7047258153) (lf 14228414548)) (node (lf 15906218149) (lf 16040714383) (lf 549502932790951986) (lf 1925315)))) (node (node (node (node (lf 9518817198302440767492) (lf 126458199326806) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 1008921229322191048) (lf 958549)) (node (lf 936828446616682632) (lf 1107989974220161174) (lf 9224371956933029675162) (lf 3162371)) (node (lf 4228128791) (lf 1728707) (lf 59930162520101) (lf 3318163)) (node (lf 468400752277372964) (lf 1695949) (lf 1958123) (lf 117659019165736))) (node (node (node (lf 4764803079) (lf 16912449643) (lf 4764803079) (lf 4764803079)) (lf 11879686313) (lf 1744981) (lf 2023639)) (node (lf 7748434236364146507923) (lf 9224227824150620029082) (lf 16980353243) (lf 3277077)) (node (lf 1466531) (lf 125908377247941) (lf 61029808136231) (lf 3309947)) (node (lf 483373) (lf 5167947789) (lf 1067481769849749676) (lf 12080472116))) (node (node (lf 40133315338245) (lf 12550856883) (lf 9003002017000365523092) (lf 68727732019293)) (node (lf 3691175955) (lf 2072765) (lf 6510338135) (lf 3244331)) (node (lf 125906229502117) (lf 118211393167559) (lf 7047274597) (lf 11274616867)) (node (lf 3288703013) (lf 6375989319) (lf 60480119504944) (lf 14227767363))) (node (node (lf 112161729937549) (lf 1098981675319574676) (lf 1108007568553853078) (lf 9335178535360133824700)) (node (lf 10067542152) (lf 12819341489) (lf 53332555735073) (lf 3260741)) (node (lf 100617059377319) (lf 468418346611163204) (lf 7047028777) (lf 15033720928)) (node (lf 3288719399) (lf 6510223439) (lf 2007251) (lf 117661166649416)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 5839167571) (lf 8389566517)) (node (lf 1204243) (lf 1531963) (lf 68725718605909) (lf 3252619)) (node (lf 6375858199) (lf 55530505183301) (lf 4280113054993776934948) (lf 3309923)) (node (lf 97318121824421) (lf 1695939) (lf 8389501029) (lf 11275165736))) (node (node (lf 4765048839) (lf 797232803100295312) (lf 51132995510293) (lf 16577650871)) (node (lf 1243022085866012676) (lf 1423171021246464044) (lf 139103322218701) (lf 3244321)) (node (lf 55528357437477) (lf 1630279) (lf 495453140528185382) (lf 92368640737296)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 7449927727) (lf 13087719478))) (node (node (lf 9740205138888510980100) (lf 33538661834789) (lf 47834326425623) (lf 68726792364093)) (node (lf 5838659591) (lf 16980091053) (lf 123710025195735) (lf 3211569)) (node (lf 1368103) (lf 127007083520135) (lf 7047274569) (lf 12214255651)) (node (lf 7315234853) (lf 4058707078566841466894) (lf 958547) (lf 15033172035))) (node (node (lf 113261375774854) (lf 1499191) (lf 8255152219) (lf 16846282943)) (node (lf 1212552) (lf 140750240579760) (lf 53332488618016) (lf 3227975)) (node (lf 127005875314855) (lf 110514274869385) (lf 128108608430249) (lf 15436374118)) (node (lf 4228243495) (lf 6510223433) (lf 2023635) (lf 13422649416)))) (node (node (node (node (lf 2483101701) (lf 138553498501216) (lf 2483101701) (lf 2483101701)) (lf 3288719377) (lf 5839151123) (lf 16980549861)) (node (lf 3025491222364862709779) (lf 8254890043) (lf 68725718556749) (lf 3350935)) (node (lf 158336117121040) (lf 55531042086981) (lf 8707908163813707907236) (lf 3285391)) (node (lf 128104984289445) (lf 1925339) (lf 8389500973) (lf 12080144436))) (node (node (lf 10134610055) (lf 3557187603) (lf 522468140014665748) (lf 8255135803)) (node (lf 14295408787) (lf 16980091067) (lf 14832804045) (lf 3260709)) (node (lf 55528894341157) (lf 56630687899719) (lf 131407143297191) (lf 13087408144)) (node (lf 1925293) (lf 15906480325) (lf 16040714415) (lf 123157516910646))) (node (node (lf 110512261111943) (lf 270245118056103956) (lf 47834259308566) (lf 563017030879117372)) (node (lf 14429642899) (lf 1432179320012849198) (lf 15101321423) (lf 3195197)) (node (lf 30239321546759) (lf 8486430125394151096454) (lf 860261) (lf 1597603)) (node (lf 12685025453) (lf 14027448463) (lf 1007667) (lf 15435874371))) (node (node (lf 44533509398543) (lf 34088551858198) (lf 8255135771) (lf 1153058960070918334)) (node (lf 119859250946194) (lf 17181409456) (lf 140752589668560) (lf 3260747)) (node (lf 6715398561535624495238) (lf 936859236700815496) (lf 128108541313192) (lf 16912449571)) (node (lf 7449600047) (lf 101553310987325458780586000) (lf 2056371) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 138552693194836) (lf 286725) (lf 286725)) (lf 16040468655) (lf 114912724066449) (lf 2007157)) (node (lf 2951695242168969052172) (lf 105015642742935) (lf 14832853147) (lf 2105597)) (node (lf 2214813719) (lf 811075) (lf 15504023779) (lf 3178845)) (node (lf 22542605918217) (lf 745549) (lf 876643) (lf 13087604776))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 11215841098488869093392) (lf 14430134419) (lf 16443416757)) (node (lf 12013723795) (lf 16845873339) (lf 15101305051) (lf 3326223)) (node (lf 811043) (lf 117111747322053) (lf 61029808365639) (lf 3187075)) (node (lf 1044931881915941000) (lf 7315529805) (lf 139104127590573) (lf 123157382692916))) (node (node (lf 1122313) (lf 12282405043) (lf 990909030104334484) (lf 2056411)) (node (lf 14295670933) (lf 16980091061) (lf 53332690034775) (lf 3326247)) (node (lf 99517413531813) (lf 98530627489893313900199942) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 1925307) (lf 5436465223) (lf 60480388137040) (lf 138550679928886))) (node (node (lf 1207006484530044932) (lf 134702859460757) (lf 999917328870719638) (lf 9445872513900345131196)) (node (lf 118209782145159) (lf 1564847) (lf 53332690051153) (lf 3350935)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 57731139051561) (lf 14362001443)) (node (lf 15906349229) (lf 1712209) (lf 2023669) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 14362173526) (lf 1204359) (lf 1204359)) (lf 12819226767) (lf 941365585509941392) (lf 958517)) (node (lf 936845489248256140) (lf 1107986125593821334) (lf 1810525) (lf 3187075)) (node (lf 6375612439) (lf 1859779) (lf 59930162274341) (lf 3162467)) (node (lf 468396903785332744) (lf 1679555) (lf 1925347) (lf 123156577386536))) (node (node (node (lf 4764852231) (lf 16913358972) (lf 4764852231) (lf 4764852231)) (lf 97318390276241) (lf 51132995625029) (lf 2023607)) (node (lf 1220629) (lf 1548349) (lf 123709890928845) (lf 3293461)) (node (lf 1859747) (lf 954875284611965122) (lf 495453140528414790) (lf 3342715)) (node (lf 483375) (lf 7315628109) (lf 1135037413930401964) (lf 15772057652))) (node (node (lf 40134925950981) (lf 12282388627) (lf 1098999269653250196) (lf 68727732019261)) (node (lf 5838659603) (lf 12685058221) (lf 6510338127) (lf 3260715)) (node (lf 810742502202319010) (lf 127007486189767) (lf 7047274597) (lf 11275624488)) (node (lf 4094042157) (lf 7449731143) (lf 59380607877168) (lf 14228676692))) (node (node (lf 3154255887) (lf 1098977826827436180) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 1228948) (lf 17248542897) (lf 53332622934096) (lf 3293509)) (node (lf 96218610196615) (lf 468414498119122952) (lf 7047028777) (lf 15301640227)) (node (lf 4228259887) (lf 53331750395977) (lf 2007219) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 6107603027) (lf 7852564565)) (node (lf 1543675923) (lf 4228358203) (lf 53332555767885) (lf 3260675)) (node (lf 279240770828025870) (lf 55531042054213) (lf 4280131071041755185188) (lf 3342691)) (node (lf 97318121824393) (lf 1794255) (lf 7315693645) (lf 15771959336))) (node (node (lf 10134560903) (lf 1466419) (lf 522468140014780484) (lf 2056315)) (node (lf 1243039678052057092) (lf 1423205656064114732) (lf 15101305037) (lf 3326241)) (node (lf 29139809902597) (lf 47834058006599) (lf 131407277777063) (lf 98965710602256)) (node (lf 1433773) (lf 15906513101) (lf 13503516619794991923246) (lf 109963377180726))) (node (node (lf 9731907719) (lf 33538661834773) (lf 52232641372183) (lf 563017031416119388)) (node (lf 5838921751) (lf 1564735) (lf 15101321435) (lf 3309873)) (node (lf 30239724216359) (lf 127008023109831) (lf 7047274537) (lf 12215148598)) (node (lf 7315365933) (lf 14027448519) (lf 958515) (lf 15033983072))) (node (node (lf 1187857) (lf 34638307680279) (lf 6241869851) (lf 16577716415)) (node (lf 1270064576834265106) (lf 17181425852) (lf 141302345474257) (lf 3342663)) (node (lf 127004935774343) (lf 114912455614601) (lf 128108474212521) (lf 1925155)) (node (lf 3154436111) (lf 53331750363153) (lf 2023603) (lf 15772221512)))) (node (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 26941055115281) (lf 14430150867) (lf 16980549845)) (node (lf 10134659219) (lf 8254906427) (lf 12839366271999406669900) (lf 3178761)) (node (lf 1335331) (lf 55531042021381) (lf 9003056068993060733092) (lf 3309935)) (node (lf 792726454291169416) (lf 1053962173398220994) (lf 68726792429645) (lf 13087703092))) (node (node (lf 11208351879) (lf 3959873587) (lf 121510330785941) (lf 13946297033705294348346)) (node (lf 12147925139) (lf 139100906021045) (lf 16980353237) (lf 3309861)) (node (lf 55528894275589) (lf 47833655336967) (lf 9076870068535266394310) (lf 109960827043856)) (node (lf 1433763) (lf 13758931085) (lf 1076488969238724782) (lf 125356540198966))) (node (node (lf 11342585993) (lf 522450545680990244) (lf 51682885550102) (lf 4612235521360850026556)) (node (lf 12282159239) (lf 12819325111) (lf 14967070935) (lf 3244349)) (node (lf 56628540153895) (lf 8486466154191170060422) (lf 7047258185) (lf 13422362659)) (node (lf 15906250925) (lf 14966972615) (lf 811091) (lf 15436636262))) (node (node (lf 26940249612297) (lf 30239925518358) (lf 4501428942933745877018) (lf 1153058959534047422)) (node (lf 103364428988556) (lf 1597507) (lf 140752589652176) (lf 3293515)) (node (lf 8486322024707362447522) (lf 1044945627757707400) (lf 128108407095464) (lf 16912769148)) (node (lf 4058562945784431820814) (lf 123709085573321) (lf 1859795) (lf 125358553464916))))) (node (node (node (node (node (lf 155655) (lf 123159664394326) (lf 155655) (lf 155655)) (lf 12819226791) (lf 123709085556881) (lf 1024117)) (node (lf 114910844559497) (lf 855784546461073558) (lf 14967070875) (lf 2105569)) (node (lf 4228128795) (lf 1614019) (lf 1876069) (lf 3277149)) (node (lf 26940786663433) (lf 745551) (lf 1007723) (lf 109962437656616))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 11879702697) (lf 14698569875) (lf 1135041811574325428)) (node (lf 14161207443) (lf 12819325083) (lf 139103053766869) (lf 3178773)) (node (lf 1351843) (lf 125907840344261) (lf 61029808365607) (lf 3219847)) (node (lf 385069) (lf 6241755205) (lf 130307497500845) (lf 125356405981236))) (node (node (lf 40133315338247) (lf 12550840499) (lf 1098999269653364884) (lf 2056379)) (node (lf 14295670933) (lf 1548461) (lf 6510338139) (lf 3162411)) (node (lf 125905692598437) (lf 98531217785703672605851654) (lf 9076870067985174806694) (lf 15771762704)) (node (lf 1053944579064430754) (lf 6376005711) (lf 60480388137008) (lf 13422362691))) (node (node (lf 11611021453) (lf 846776247694688404) (lf 1108007568553951382) (lf 9445872513900345000124)) (node (lf 963870385950048390) (lf 12819325111) (lf 53332690051105) (lf 3178821)) (node (lf 88859811084653856798556166) (lf 44535120453641) (lf 860233) (lf 14362632278)) (node (lf 15906218125) (lf 53331750412361) (lf 2056437) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 15772336214) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 1008921229322190992) (lf 8389566565)) (node (lf 936845489248256136) (lf 1107989974220062870) (lf 53332555817045) (lf 3195139)) (node (lf 6375858209) (lf 1613893) (lf 4280131071041755430980) (lf 3195235)) (node (lf 468400752277372936) (lf 1794253) (lf 2056427) (lf 125355600674856))) (node (node (lf 2617434119) (lf 11879686289) (lf 51132995624981) (lf 16577781975)) (node (lf 46732801122323) (lf 68723570860085) (lf 139103322218709) (lf 3244315)) (node (lf 1351717) (lf 1026932878649893058) (lf 495453140528414758) (lf 9663963152)) (node (lf 483363) (lf 6241755149) (lf 1957999) (lf 138550545711156))) (node (node (lf 40134926016521) (lf 12550824083) (lf 1761367) (lf 68727731888189)) (node (lf 47832446984211) (lf 139100905971885) (lf 6376087639) (lf 3309867)) (node (lf 1026915284316102818) (lf 127008023060679) (lf 57731273498665) (lf 12080021539)) (node (lf 7315267629) (lf 5302181903) (lf 1007733) (lf 14362001475))) (node (node (lf 9961593105863934074886) (lf 9002857884217955877012) (lf 6376104027) (lf 17248936127)) (node (lf 10067542152) (lf 17248526513) (lf 53332622934048) (lf 3342661)) (node (lf 127005338443943) (lf 468418346611163144) (lf 128108608659657) (lf 15302156388)) (node (lf 3288719375) (lf 5436448841) (lf 2056439) (lf 125357748158536)))) (node (node (node (node (lf 106663500726406) (lf 15033262176) (lf 106663500726406) (lf 106663500726406)) (lf 26941189333009) (lf 5704933395) (lf 7852564533)) (node (lf 1812111379) (lf 4094124083) (lf 68725987057749) (lf 3293443)) (node (lf 423372451980984334) (lf 46734143692805) (lf 9003074085041039229124) (lf 3178861)) (node (lf 128104984289447) (lf 1925327) (lf 7315693613) (lf 138549740404776))) (node (node (lf 11208302727) (lf 3691421747) (lf 522468140014780436) (lf 8389615707)) (node (lf 1220755) (lf 12685107381) (lf 16980386013) (lf 3178789)) (node (lf 55528894308389) (lf 56630151028807) (lf 135805324288167) (lf 100065222246416)) (node (lf 1417379) (lf 14027432077) (lf 16040911055) (lf 116560447045686))) (node (node (lf 11342520455) (lf 29140480991253) (lf 51682885648454) (lf 563017031416119356)) (node (lf 47832446984199) (lf 4228341815) (lf 123710025162959) (lf 3309875)) (node (lf 25841275035655) (lf 127008023044231) (lf 7047274569) (lf 1597475)) (node (lf 3984766962290204639244) (lf 14966989007) (lf 1007715) (lf 15301640259))) (node (node (lf 26939175854089) (lf 34638307581975) (lf 6376087635) (lf 1153058960071049438)) (node (lf 12550627475) (lf 140750240579760) (lf 140752589668572) (lf 3162443)) (node (lf 127005875364007) (lf 128106595147913) (lf 128108541542600) (lf 1335403)) (node (lf 7449468967) (lf 5436416017) (lf 2056419) (lf 138551887888456)))) (node (node (node (node (lf 2483200005) (lf 15301697636) (lf 2483200005) (lf 2483200005)) (lf 3288703017) (lf 14698586323) (lf 16980549813)) (node (lf 10403094675) (lf 8254873627) (lf 12839492374438441861196) (lf 3211529)) (node (lf 303139) (lf 97926090784102505085681668) (lf 9003074083391570215076) (lf 3342703)) (node (lf 1044931881915957412) (lf 1679437) (lf 68726792429613) (lf 109963242962996))) (node (node (lf 11208417415) (lf 3691405331) (lf 117112149942421) (lf 2072827)) (node (lf 117110136283283) (lf 16980091067) (lf 16980353229) (lf 3211559)) (node (lf 88253503491431971867082756) (lf 56629748359175) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 1532079) (lf 15906611405) (lf 7449976881) (lf 126456051843126))) (node (node (lf 13490069641) (lf 522450545680990228) (lf 122609976631495) (lf 563013732344234044)) (node (lf 14429642887) (lf 1564859) (lf 14967038159) (lf 3277117)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 7047258153) (lf 13423108168)) (node (lf 12684992677) (lf 16040714439) (lf 811059) (lf 1925187))) (node (node (lf 44532435656713) (lf 34088551759894) (lf 14967087323) (lf 1153056760510791870)) (node (lf 120956615032972) (lf 565315) (lf 1859683) (lf 3342667)) (node (lf 8486285992611741450374) (lf 1044949476249747592) (lf 1925227) (lf 98967321215016)) (node (lf 11879702695) (lf 114912858284177) (lf 1859763) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115a31ec5870c79 0x132422b482f8676 0x15443df48318682 0xa1c2fa828e9067) (w 0x99c2f68270850f 0xa3e122828a84cf 0x3f241ac41308b1 0x10d241bc1df03c2)) (q (w 0x71a41cc6550bb2 0x13f241dc2df05ca 0x179c334483d8d0e 0x132c22e46698cda) (w 0x20fe161826a8cdb 0x210631584df08c5 0x210e29885df04f9 0x1482422c33b08b9))) (q (q (w 0xbc228dc51b0bd2 0x17e433b4521832a 0x176c13d48478be6 0x212e2f084589093) (w 0x111622685eb0889 0x187433185f9088d 0x213611b827a889b 0x18fc331484f81aa)) (q (w 0x104c21b48518c3a 0x2156315846690a7 0x104c42bc0d508b5 0x11942f9846a90b3) (w 0x11ae26b834b08cb 0x199a42dc5010a59 0x199a42ec63f0d0a 0x187c42e485f8c7e)))) (q (q (q (w 0x1a1c27b4861858a 0x21962a885ca90c7 0x145a433c5dd0a25 0xd3c2a148698aea) (w 0x21b61a7846890d7 0x10ea437c23704c1 0xc94221443b8c16 0x21ce305843890e3)) (q (w 0x119243ac63f0cc9 0x1a0c42f487786a2 0x21e62fa826a90bf 0x20ea43dc22b038d) (w 0x21ba43ec7631006 0x6c00c886f8c1a 0x7e40fa827890ff 0x2206192844483f3))) (q (q (w 0x96e13185d504b5 0x1bf2131c15304f1 0x6cc1c486cf0e16 0x22161a880169107) (w 0x187c443c2c50ccd 0x6cc34d86d09113 0x222e20e84468da3 0xa1a446c62d0515)) (q (w 0x104c21c488f82e2 0x224e05b80e89123 0xb140a2883b05e5 0x225e126828a912b) (w 0x71a44cc5df0a25 0x30c3d0489b8c86 0xec41bf489d8182 0x7640e3489f86fa))))) (q (q (q (q (w 0x228e168826a9143 0x2212173c2e7038d 0x140428948858612 0x49c09481a0914b) (w 0x22a62c88668914f 0x21da448c60b1121 0x1804146487789a6 0x18b414648ab8be6)) (q (w 0x22be2f08438915b 0x13f2367c6cf0365 0x5d40d148b1891a 0x3e424548b38ae6) (w 0x30407940f9884e 0x1d54319828c884f 0x228a245c1290256 0xbea451c2450c3e))) (q (q (w 0x12ec44048b58596 0x22de02f80ea9103 0x147245cc04501e5 0x18fc33b48bb8652) (w 0x22fe3908690917b 0x16b2460c00b0d96 0x230e28b851d03c6 0xaf615e82cf038d)) (q (w 0xe2400588bf0df1 0x231611b825c917f 0x1442463c7210df1 0x190c30148c98bae) (w 0xab413548cb849e 0x233e11b8278919b 0xafe15f82d3038d 0x143a169c69b0d31)))) (q (q (q (w 0x1a6e21a86998bba 0x62a468c24b0c05 0x23562af88d3826e 0x98246bc24b038d) (w 0x159428948d9825e 0xb7417a48db826e 0x23762c987bc85bb 0x71a46fc3f309e5)) (q (w 0xfe427848e18c8e 0x239618a843491c7 0x1a4634986910015 0x1a4e13085e1086d) (w 0x1e9a473c5930fdd 0x9a2474c79f062a 0x5bc0e348eb848a 0xfcc2b5836e91db))) (q (q (w 0x230646081b291df 0xdaa478c14b11d5 0x1b2c0d948f387e6 0x10dc2ec86548d97) (w 0x23de2eb850e91eb 0x71a37cc6f90711 0x1962166c2cd056e 0x23ee21a88f98bb2)) (q (w 0xc5447ec55d06d5 0x232e21288ca91ff 0x240630c88af04c1 0x1cf2481c1df04d5) (w 0x1462482c3f307f2 0x1a2c00549078b4a 0xab4178468b8d1a 0x242617186788d1b)))))) (q (q (q (q (q (w 0x19e2470c58f11c1 0x8dc13e490b8c7e 0x116c2f0827c921b 0x183c2c98654921f) (w 0x236033808c9223 0x180a489c5db0cb1 0x102a48ac421049a 0x23e044808f00d2)) (q (w 0xdba48bc0c901d1 0x2b421b491987e6 0x247620e84669237 0x247e2cd82b10cad) (w 0x3ca490c04501d1 0x32422d492380c6 0x14741dd8518924b 0x24a61878444924f))) (q (q (w 0x24ae13085df0a21 0x14b2104c20900e5 0x24be22d892d8bba 0x199417a85a51075) (w 0x9a2498c63f058a 0x77433285fb03b2 0x19e03381029267 0x71a49ac5b9038d)) (q (w 0xbe417a81db0572 0x108c269846283b7 0x38c2128468926f 0x76413349398c66) (w 0x20b4166493b85f6 0xb1c0e3493d858a 0xc3c28f493f8572 0x250e30a84389283)))) (q (q (q (w 0x9a24a2c5010a5d 0x251e0dc8247029e 0x252602080430519 0x14c24a5c12f04cd) (w 0x141429f494d8bba 0x2546103817e929f 0x25424a9c03701e1 0x11a4146828b1292)) (q (w 0xb8449f495181c2 0x13f24aac2f905f6 0x256625989578806 0x122e4a880e10915) (w 0x5fa458c3e51161 0xa2c09481ff01ba 0x164c32b49518512 0x2576199854692b7))) (q (q (w 0xf9427e495f8b5e 0x258e2c9851492c3 0x99a4b2c48d0889 0xfdc1b849678182) (w 0x25ae0ff82f892d3 0x116a4b6c33b0a61 0xc3c1bd496f929a 0x18b4171828892e3)) (q (w 0xcec4a6845692e7 0x181c3058804929b 0xa1401f817a92eb 0xcec22d4285840e) (w 0x228610088a092ef 0xbec1358271048e 0x25e6062844884e3 0x150a4bdc5470af5))))) (q (q (q (q (w 0x17fc136497d8c52 0x18bc2a3497f8bd2 0x189420e89789303 0xbe410286789307) (w 0xed427e49859076 0xb4e169800a930f 0xbd24c4c04f06e1 0x17324c5c2ad05aa)) (q (w 0x25ac144498d87ee 0xcec299496b85c2 0xb9e17482e6931f 0xa324c8c20b0511) (w 0x264e122828f040e 0x9b24cac631051d 0x136442a49039206 0x252e156894a932f))) (q (q (w 0xa1a4ccc5af0d01 0x1404298499b83fe 0xb8c316828e933b 0xdc01e8088933f) (w 0xafc102890a9343 0xb844cd82f89347 0xe2446386e885c3 0x16644cdc321118f)) (q (w 0x162433249a58b26 0xbd413582710bf6 0x17bc33f4271858a 0xc5441145ef8cfa) (w 0x924073467d8fee 0x7840a7467f848a 0xf601e8208934f 0x269a104c1290509)))) (q (q (q (w 0x4a40be4285824e 0xd7e184835e82fb 0xd6a2dec58b0b79 0xc241ac435b8612) (w 0x10a6185842886b3 0xcb2198c3070661 0xc1c197432d860e 0x5ee094817a865f)) (q (w 0xd720bfc12902fd 0x16242d5435d8612 0x16b62c485ac8b57 0x5320a7c127029d) (w 0x49c0a8414d824e 0x228609388a082a3 0x168241fc0c1107d 0x4840b245a18b02))) (q (q (w 0x5a6090816882cb 0x90a0b3c12102cd 0xbfc19142438246 0xc8617f83208647) (w 0xd221a2c3010689 0xc041a343498602 0x4fe08f813e868f 0x16d218fc2ff063d)) (q (w 0x161428145b58b06 0x50608f81408a07 0x22ca0a1c11f0285 0x188445d48b380b6) (w 0x241e30d89069177 0x236a4bcc62512f1 0xb3c49948db8c2e 0x24ce0e18946859f))))))) (q (q (q (q (q (q (w 0x26924a3c2ef1345 0x49c44a49a38b02 0x24c630d8930912b 0x2a245c2730915) (w 0x1a3c00546978d2e 0x2e34a800a8d1f 0x6ca34ac6c70365 0x1b340d946c78d92)) (q (w 0x90e36b82428367 0xe22364c6f70711 0x1bf41c446cd8df6 0xe2637f83888daf) (w 0x140a37bc7110a05 0x1c3c28146fb8e2a 0x1bfe38985028dfb 0x18f2281c70d0a05))) (q (q (w 0x1cb431e470d8e52 0x1c46395863c8e1f 0x1a5231ec7230c79 0x1c9436446958e4a) (w 0x140e39285028d93 0x1b6a31ec7250c79 0x1c9c34746db8e4e 0x1b1e39386c68d1f)) (q (w 0x1aa237ec7270df9 0x1c8435c46a98e42 0x1b0639086c08d73 0x1bca374c7210dd1) (w 0x1c8437b46f38e42 0x1aee38d86ba8def 0x2a375c71b0dd5 0x1c6c0d9400b8e36)))) (q (q (q (w 0x1b3638d86cc8367 0x1bb2356c70b0d59 0x1c2c34b46ed8e16 0x1b5e38586d68d2f) (w 0x1ac2352c6e50d49 0x1b9436246b18dca 0x1b8637286e08d8b 0x5a35ac6e50d69)) (q (w 0xe4c00b46e58fc6 0xc2e18580168727 0x5a183c307002d 0x1f8400b470b8eae) (w 0xbf617e80168e27 0x5a184c309002d 0xe3400b430d861a 0xe661cc8016871b))) (q (q (w 0x5a38ac785002d 0x1f2400b471b8fb2 0x1c8e3e680168e43 0x5a392c7e7002d) (w 0x1ecc00b47278fa2 0x1cae3ee80168e53 0x5a396c7d5002d 0x1cec00b47578f3a)) (q (w 0x5600a839c802f 0xe7239dc75b0739 0x1de439d40118022 0x1b963bc86e4873b) (w 0x1c4a385c11d0e15 0x1d6417e47138eee 0xc36096830c85fb 0x1bfa37dc1250df5))))) (q (q (q (q (w 0x49428146ff824a 0x1bf609286fc8a07 0x1c5237bc1250ded 0x1dbc38d47158e9a) (w 0x1c863af87208e37 0x1c92391c7630e45 0x1d9c39347258efa 0x1ca63aa87288e4f)) (q (w 0x1cb2395c7730e55 0x1d443ab472d8ed6 0x5e39880168e77 0x251a167c61f059d) (w 0xbfc4d1473185d6 0x1d6e34289308eaf 0x982245c6330915 0x4dc49547858bbe))) (q (q (w 0x197c2c8851e8f3b 0x1f2609b85148f67 0x1f3609b889904b9 0x1f4611d82391181) (w 0xc1a3e6c6170f99 0x256a3eac0dd01b2 0x35413d47d98c26 0x1f86307895a8fbb)) (q (w 0x5cc3f1c6310a85 0x135426d80108fcf 0x16ac0f286669257 0x111c22283bb0bf2) (w 0x1136257844d0c3a 0x24c60d081d902a1 0x22ce0ba85731166 0x9b24a3c23704bd)))) (q (q (q (w 0x268e0a4895b8492 0x1ff24d2c2e71119 0x1ea24d3c60b0c12 0x1a424d4c79f0676) (w 0x116422e841b067a 0x134426786d69357 0x26be2ad87a6935b 0x26c62ad85670fdd)) (q (w 0xc2a4d9c55b0ff9 0xc1a4dac8ab02e2 0x36438a49b78842 0x35441a49b981ba) (w 0x37406c873a9377 0x26362b3898c937b 0x26fe09b861704b9 0xafc39882e505f1))) (q (q (w 0x2706187844a8e63 0x26fa398c73105e9 0x11a23ecc7d90bb6 0x24cc0e349c38192) (w 0xbec17a82cf0402 0x2716373831e9267 0xa1613382850205 0x183c28885d70ca9)) (q (w 0x105c20a88be938f 0x27261f98370917f 0x144a4e5c3f109e5 0x2b42ee8267025e) (w 0x273630a843b086a 0x226a457c8af04bd 0x226e334866703ba 0x273e0ac815f1181)))))) (q (q (q (q (q (w 0x24ca4e8c63f0cf5 0x71a499c2c50c3e 0xbc2114c22f0452 0xfc41c449d385aa) (w 0x5744a249d587d6 0x276626384ee93af 0x276e090811f0315 0x151a4eec48f0711)) (q (w 0x8fc13d49df869e 0x278e056843893c3 0x27544ecc48f13b1 0x279e247843493cb) (w 0x27424f4c1690315 0x123445449eb8c56 0x272e24a89ca93db 0x199a4f7c15d0a61))) (q (q (w 0xd2c42049f1877e 0x21c625c887093e7 0x9f24fac0c908cd 0x1a144e849f782b6) (w 0x27ee246843693f3 0x17124fec5910b89 0x1db24ffc5810b06 0x280608f81250a22)) (q (w 0x143a218c4310bc5 0x1f5c3f28a038b26 0x20aa502c2ff060a 0x281e2c085870cae) (w 0x1a54504c6d90565 0xb8c1784a0b8536 0x164c24b89c6941b 0x27964f284f2941f)))) (q (q (q (w 0x2822508c4cd09e1 0xb8c3404a138d92 0x19542c38a0a942b 0xef41974a0b8cbe) (w 0x285e2c38654865f 0x1a0250cc23d0bc5 0xbfc21a4a1b8c56 0x1a1443a4a1d8606)) (q (w 0x28860108514943f 0x288e317834f08c5 0x8418f82d30ddd 0x9141354a2585fe) (w 0x28a62c28510944f 0x9e2515c2970bc5 0x160450b4a2d83da 0x28be28085e2942f))) (q (q (w 0x28c6090811f0319 0x1a6a519c1cd0cbd 0x195251ac59d0636 0x16741d08a3791ee) (w 0x28ee01885309473 0x28f60f881eb1289 0x182451fc5010a21 0xf2c1e8852c9483)) (q (w 0x28ee0178a3a9487 0x9e2522c3a1063d 0x14042874a4785aa 0x292e07a81169493) (w 0x21d2510c1391441 0x293e30f8a4d858a 0x29461d383ad0a29 0x14f2529c8611055))))) (q (q (q (q (w 0x167c28a4a55869e 0x28a62c08a2894af 0x29662cf81cd0cad 0xdba47bc8f70cad) (w 0x7bc5254a5b87ce 0x167c4648a589497 0x297621785e294b3 0x1c6a52fc01f0319)) (q (w 0x28ca530c0150022 0x18cc1474a33839e 0xb143be893c94c7 0x2996063844a927b) (w 0xc1a533c0ad0201 0x541844a69824e 0xe841d2883894d7 0x29be37986f894db))) (q (q (w 0x18dc32c4a718692 0x54008872694e7 0x194c1504a75901e 0xd4407284688543) (w 0x105421a4a778c66 0x288e20e8a2294f3 0x11b253dc0e502fd 0xc3c1b64a7d884a)) (q (w 0x279e20a89e694ff 0x1732540c5b50b8d 0xf542054a838b26 0x2a1e2c78676950b) (w 0x2a26095812704d1 0x1f12543c58b150d 0xab447d4a8b892e 0x164c34d49cd939a)))) (q (q (q (w 0x99a546c615092e 0xb0c5444a8f8586 0xd2c1a88a6a9523 0x2a4e31b865494d7) (w 0x150c29e820b02f5 0xcc61988378952b 0x16f254bc15d0315 0x27ac45e8a99841e)) (q (w 0x2a6e212830a93d7 0x9f254ec15d0b69 0x143a54fc1210246 0x2a8630783130b3a) (w 0x2842551ca1d0f95 0x290c2784aa587ce 0x2a9e0b082789487 0x14b2554c16304f9))) (q (q (w 0x290c555c3c9078a 0x273630789cc9487 0xd62556c4dd08c5 0x2abe02083dd08c2) (w 0x13ea558c0c104d5 0xf741af4ab387fa 0x2ad602c871486bf 0x1a1c41d82c11275)) (q (w 0x9c630f82709277 0x18b43984ab78d12 0xc544e6473185c6 0x2ae601b817e939b) (w 0x164c47bc60f11ed 0x2af607080ec9577 0x1a1c17182e103b5 0x135c01c835a83b7)))))))) (q (q (q (q (q (q (q (w 0x3ba55fc46708d2 0x119a560c28d006e 0x132c22c4ac381c2 0x2b1e2ad878e958b) (w 0x242a398c6850e61 0xfcc2784ac98d0a 0x38445584689597 0x2b3e1fc85cc959b)) (q (w 0x26161638985127d 0x14b2568c0590615 0x20d2569c5b1066e 0xd40794ad58996) (w 0x32441a4ad781da 0x1a2c373832095b3 0x2b7608c84ee95b7 0x9aa56fc4cb09d9))) (q (q (w 0xb1c1784ae18c4a 0x2b961f984ec95c7 0x2392573c4cb09e1 0x141428c48e58c2a) (w 0x27362b089cc95d3 0x11a24c8c20f1321 0xfcc2e64aeb883a 0xb2c25e885c95db)) (q (w 0x7760ee82f2897b 0x110a501c60f1405 0xc542894aef883a 0x2bce09789c695e3) (w 0x2baa57ac3290885 0xc5421d4aeb81ca 0x14042a5851095ef 0x11bc23b843695f3)))) (q (q (q (w 0x484091827895f7 0x1f5c2ad8a0495fb 0xbd415388a0940b 0x184450e42a785f6) (w 0x9245344aff892e 0xbf2580c26704d6 0x8dc2f1409f813e 0x238e08c88e29607)) (q (w 0x2c1617f83030871 0x281630386491409 0xbfc180856711e5 0x18242ad850e960f) (w 0x215a584c30505fe 0x2c2242bc3030602 0x215c3e74b0b8b26 0x1ce602f8738961b))) (q (q (w 0x2c3e18183011249 0x18a42db834d0a79 0x2c4e2b185129623 0x1ec258ac14904cd) (w 0xa6c50c485790ae 0x29563178a54962f 0x17ba58cc1930a7d 0x5417e4b1b89b6)) (q (w 0x28762468a1c963b 0x287650e84b10f95 0x27c17e80a301d9 0xc042b6836c813f) (w 0x18bc2344b1f85fe 0xbfc09b8b129643 0x532589c60d060a 0xb2c3344b2383c6))))) (q (q (q (q (w 0x2c9e45c836c964b 0x1f3a594c06301dd 0x18bc4364b2b88b6 0xc1418089ee90db) (w 0x186c1658666965b 0xa9c1334b2f8d0a 0x2cc61948448854f 0x1f1a599c4390f95)) (q (w 0x199259ac7db10da 0x169430d863f0592 0xc0c31a85e2966f 0xc0422d4b39860a) (w 0x1740744b3b8606 0x111c1dc8448967b 0x118c0208466967f 0x2d0e326850e9683))) (q (q (w 0x19ea5a2c03f08d1 0x145a54cc6771532 0x184c12f4b478652 0x2b412f4b49846e) (w 0x2cc63108b309697 0x21c620e861d10e1 0xc0c5a6c9e301d5 0x1f1a5a7c60b05fe)) (q (w 0x5d44be4b51960e 0x19a24bec3530a0a 0x1a2427b4987930e 0x2d5606187ca96a7) (w 0x32406f8b3b0f9d 0x3ac5a78b549677 0x15c58f878296af 0x2d5e59d8b57008a)))) (q (q (q (w 0x1f1c02c8b3b01e1 0xc9c1bd4b3b96ae 0x2cec04f4b578806 0x2cee1948444813f) (w 0x2cb63ed8b2d0f05 0x2e412484250155 0x21dc0084b5981b6 0x4458e446b88d6)) (q (w 0x2d5c23548778fbe 0x11ae02c80df06a2 0x15242b785751659 0x2cb605680ea963b) (w 0x11ae3ef846b1619 0x27c17e8b591619 0x2cc2235c7b108d6 0x1a0c2264b578842))) (q (q (w 0x11363eb8b0b0fca 0x11325accb0b0fc9 0x2c12226c46b018a 0x1f2c23587d70c12) (w 0xbf2226c0ad089a 0x4bc079805912b6 0x182418282ff0a26 0x2c2c3f2861f0ab6)) (q (w 0x1136226846b0fae 0x159c17f8301164d 0x221a226c44d0f8e 0xc041b6446b8d12) (w 0x21cc3e5488785fe 0xc0c22680ad018a 0xc0c4f1444d85fe 0x1f2c3cd860d05fe)))))) (q (q (q (q (q (w 0x21dc26987ce90e7 0x130c1db83d708ae 0xc0c18084f709fa 0x21cc04f80ff0d0e) (w 0x1e6c3068a1d089a 0x187425e40ff889a 0x115c26c87ce876f 0xc0c18088630986)) (q (w 0x2d0207fc0ff0962 0x2ec17e444d8846 0x134e212886c897b 0x1f1a439c6a90db9) (w 0x3fc3e98b0713e6 0x12e42538877083a 0x256c42b87ce92b7 0x287602c839292b7))) (q (q (w 0x2c1606f80db05f9 0x119a4adc95b16b1 0x2c3420e862b160a 0xe02582c7b10986) (w 0x13b41f283f90e72 0x1f1c58e8329160a 0x1f4c4ad87d7160e 0x1ce63d8848d01fe)) (q (w 0x10d24adc05705f9 0x123439c87cb0c16 0x40239cc2ff0606 0x2bfc5aa4b058182) (w 0x2c2e07f87d30fca 0x1ce422283291409 0x1f9457f87cb1616 0x1f4c5a880ff0fa6)))) (q (q (q (w 0x16445844b0b81fe 0x2c3630e888a9613 0x10e258ec2cb1615 0x19ac30e87cb14ce) (w 0x27c17f8303163a 0x2c2c11b8b390e72 0x1ec63048b090f62 0x2c12445c0c51115)) (q (w 0x2c2c39c809f05a2 0xb463eb87b10f36 0x1e6a3d8c32915dd 0x182c30687cb1116) (w 0x186c42b87cf0e72 0x402445cb0b05a2 0xc0c21c80ad0596 0x1ec43e5809f05fe))) (q (q (w 0x1f4c4458b070f8e 0xb44585861b01fe 0x27e39c88570f9e 0x21dc49c8a1d06f9) (w 0x27c3ef875914d6 0x93405b80aa81ff 0x119c53b848705fa 0x38431980ff0846)) (q (w 0x51c4d240ff813e 0x3843ef87590916 0xbf41268425013e 0xed41a8834f0a36) (w 0x3fc04f838106fa 0x1094436848a81ff 0x18c02c82fd049a 0x3fe04f80e101fe))))) (q (q (q (q (w 0x1122080c0c51665 0x107431082d18186 0x215e2fe85168e73 0x38439c8b4f0f95) (w 0x934146488b813e 0x1f6c3c1817312b6 0x24e604f85570ada 0x10941468173157d)) (q (w 0x384319895b049a 0x24e44434a1d813e 0x1f1c445804501c2 0x3fe04f863301fe) (w 0x17f428e8b230a2d 0x2b446c488b8bd6 0xc0426584569273 0x2c7c3e34a678606))) (q (q (w 0x1f3c58780f0957f 0x2b408040ff81fe 0x2afa080c2ff0606 0x256c17e878300b2) (w 0x2b421c87cb0176 0x11417f830301da 0x36417e495b81fe 0x27c07f895b006a)) (q (w 0x256e05d8b5681ff 0x215a55fc05901e1 0x9ac4bc84450cc2 0x1f2c3cd8245018a) (w 0x181c305860d0fca 0x3fe04f80ff0c0a 0x2d32330c0dd1581 0xbfc1818887008a)))) (q (q (q (w 0x152439c87cb0c16 0x1ce604f80e101fe 0x54c07783771599 0x182c21c8531015a) (w 0xc1417f83030602 0x27c07086330a92 0xbf242bc56f0fb6 0x1f2c20e895b14ee)) (q (w 0x27c39c87c710ae 0x22ac168473981fe 0xc14180853102a6 0xc0449287db013e) (w 0x1ce43e785490606 0x3b242bc0ff0ade 0x2bbe0568ac18192 0x1f2c305843908b6))) (q (q (w 0xbfc181830110ae 0x3c242bc7390f9e 0x1524583c887008a 0x249442b80ff0f8e) (w 0xc0c18087390f9e 0x3240708b2a81ff 0x27c39cc3030602 0xc0c4f180ec90af)) (q (w 0x1f2c42bc85705fe 0x3fe07f86050c42 0x1e0a492c1530a61 0x12ec43b49e39626) (w 0x11a41ee844508fe 0x18cc070841d08ce 0x21de53387cf013e 0x21dc25e803901e1))))))) (q (q (q (q (q (q (w 0x384319841d08d2 0x12f653387cf013e 0x2cd243bc2e3050d 0x278a584c5610a9a) (w 0x221c3e389e380c6 0x3bc45180450f36 0x10e457f80ad0fca 0x38417f83031612)) (q (w 0x2c263e58609013e 0x1f942c882bf0cd5 0x2a8c57f850f091a 0xc1417f87df0eb2) (w 0x1e0a551c6090f96 0x15342b187db02e6 0xa2c1038aa3013e 0x17e42f586011156))) (q (q (w 0x27c07086331612 0x1f5c53387cf097a 0x156c3eb420781fe 0x278c3eb44bd81fe) (w 0x221c3e347db81fe 0x2872443c0450fb6 0x2c4c3c180f10fb6 0x1f4c07080ff0fae)) (q (w 0x221a103c09f040e 0x1a0c42847db897a 0x1f6c0784851895e 0x81e10387cf161e) (w 0x9b23edc1730519 0x264a443c0c50c4a 0x9b42f282cd0e72 0x404289812f04ce)))) (q (q (q (w 0xc1417f87df0eb2 0x91407f87d70c12 0x12f404f82070f36 0xdc01c8acc81ff) (w 0x159c58341018c66 0x281407f83290f8e 0x40608080f081ff 0xafc0e381dd10e9)) (q (w 0xa2c143824b0416 0x18b41718ac90d0a 0x187404f87df0eb2 0x27c39c80ff0fca) (w 0x77605680ec81ff 0x914103c62304d9 0x1f2c3058856897b 0x2e413640ff81fe))) (q (q (w 0x3c239cc6230292 0x136433b47c780c6 0x1f960f0814c8faf 0x9f207bc0f70555) (w 0x5439148579096 0x2a6a455c8030022 0x18bc232846706ae 0x281605b872293c7)) (q (w 0x28760a4824704d1 0xa2243dc22710f5 0x104c22d4a678c62 0x2a8e314853c9537) (w 0x14fc2a0862f06b1 0xeb4237838895ff 0x234631888d0960f 0x2b4a584c5050fcd))))) (q (q (q (q (w 0x2c416945538aa6 0x125c47d4ad3815e 0xff420180109617 0x1f463e8825e961f) (w 0x2ab23d8c6210f61 0x13c2211c62b0846 0x2c22556c3f50232 0x27dc0a04b098ae2)) (q (w 0x1b2c34b86b901ae 0x74c32f4b138d9e 0x25aa58ec2b104ba 0xbd449f89850bf6) (w 0x25ae31682e30d0e 0x35c13e803308b5 0x2c7e1e28346930b 0x268e02b89a30e15))) (q (q (w 0x1172591c4cb1595 0x3643854b278666 0x4844b64b2b81ba 0x164c500496d824a) (w 0x2bc2599c76d1403 0xbd2578c125023e 0x91441f4b358d0e 0x2d0605c870a9673)) (q (w 0x1d2a4a7c177129d 0x182c4294b4d8ad2 0x2d46595899e969f 0x9f253dca7b0511) (w 0x48c0908b5581aa 0x2d4406a875296af 0x2d6e54f875296b3 0x2c025accb5916a2)))) (q (q (q (w 0x5bc0ba82bd1682 0x2c0628281a10a3a 0x2d7600880150e15 0x241a5accb590ec9) (w 0x10745984b5f8296 0x18c0a48b0096c3 0x1d743a587710eda 0x159c2b485510ab6)) (q (w 0x187c3ba811d0a92 0x85416282f29603 0x1d4c57e82d513b6 0x29325b1cb0116a2) (w 0x47c30485110b22 0x2936580861f024a 0xb141798a1d10f5 0x2d8c3a58a4d0eda))) (q (q (w 0x1dd408e8afd05aa 0x1a145a887530c3e 0x2c064ed874a949b 0x11b25b1c3bb0659) (w 0x104c2f14b658bf2 0x2d9e09281230c22 0x1c2a5b4c5590a5d 0x3b25b5c35701b6)) (q (w 0x2dae1ab8b6b1682 0x48c09089c304f9 0x2b924e1cb510ea6 0x2dac4e14b6d892e) (w 0x2d044d149c38c5e 0x17ac300883e9347 0x28724e1cb591386 0x2c525acc623056e)))))) (q (q (q (q (q (w 0x2d060b68b410586 0x268e31180571345 0x5244d18b410339 0x1dd408e8b5910f6) (w 0x2d061b184ec9347 0x268c16680c11629 0x28c24d1c775023a 0x270c3b885591242)) (q (w 0x1d4c54f80c90182 0x24864d1874b16a2 0x29343bd86071401 0x1dc4490876d0a9a) (w 0xf7c1ac49219386 0x15c07449a38a7e 0x93438549c381ba 0x18c40b989c3051a))) (q (q (w 0x2804064866c9403 0xd84227833306ba 0x155c4b6435d9386 0x1d2c2b6818c8cdb) (w 0x4840748a01008a 0x22e4518496d823e 0x1dc4595896c9387 0x184c5994a018cda)) (q (w 0x112a518c9210e9e 0x1f9a526c6210652 0x12ec46149a39346 0x18841948a4d0a0a) (w 0x15442ad87710eda 0x1924526c5490eea 0x5d41a985429657 0x15443b8870b1667)))) (q (q (q (w 0x15242f985fd0842 0x2cac05682608e17 0x184c08f81230e16 0x1c2e5a689210e9e) (w 0x1c2e38585670eb9 0x1d7410a89231601 0x1d4c1718a0105e2 0x2b40908ac104fa)) (q (w 0x47c12e82ad04c2 0x24843a786130246 0xa22385c7610e16 0x1dc443d81730496) (w 0x4742b485510e96 0x8c43974a018eea 0x276c2e6874b07f2 0x25ac10a87691402))) (q (q (w 0x193417182f10c5a 0x48c12e82ad16ce 0x184c08f8775023a 0x2d5c3a989210e9e) (w 0x32456a470b8e16 0x276e11881a28e5f 0x2bc216ec2dd10f5 0x24843a786190ac2)) (q (w 0x2bc615688a89403 0xe9c24f863d0e09 0x6bc21b843908e6 0x49409185e309c6) (w 0x104c490874f0c32 0x79c2d5463d8e16 0x40c30d81e78782 0x97415686670cd2))))) (q (q (q (q (w 0x24843a7811f0246 0x12dc31e80ad0d12 0x178c31a870b0ef6 0x1d3c30c81250246) (w 0x1db2092c4131242 0x28041ae87711612 0x1cbc074435d8cda 0xd743ae80630783)) (q (w 0x1d4c560827c86bb 0x1da4091812106ba 0x1142b4818c86bb 0x1d2c1e0811f0242) (w 0xd1a1aec76906ba 0x4941ae43c18de2 0x47c0918260824b 0x2b41aec9210e9e))) (q (q (w 0x24843a78619024a 0x18f60568928824b 0x1415a88730169 0x160d781a90012) (w 0x12004c3d709f9 0xd7412e81250e16 0x1d3c306811f0246 0x18c44a740059242)) (q (w 0x18b41718ac8824b 0x3240708b5a8353 0xd763ba8b5c835f 0x27b2336c54d1339) (w 0x36c269470b855a 0x140d7876489a7 0x1db62598986835f 0x40c2228621065d)))) (q (q (q (w 0x24fc16e432f888e 0x1dd408e82e112aa 0x2bf44c5825c85bb 0x47c09182dd0ea6) (w 0xb76490874f0c1a 0x97410a82ad05f5 0x48c09085690316 0x24843a7860d023e)) (q (w 0x48416e874a8243 0x148455c4121835e 0x25b4074828703fe 0x97415682e3141a) (w 0x48c3068261015a 0x7fe08f89210e9e 0x1d4c54f810b15f9 0x237c0ffc1af03fe))) (q (q (w 0xb763bd8769092e 0x26d2170c0ad10dd 0x1d94212811d01c2 0x5c41c64521800a) (w 0x2234143835d049a 0x215433884dd09be 0x1d9408e852101c2 0x48208ec121000a)) (q (w 0x1a1c090435d8d0a 0xb74594875c8243 0x21bc05681af0c92 0x24843a78121023e) (w 0x1dea0d7c11d0ea6 0x28c20d7c1af06ba 0x1d8420e8b31149a 0x2b40028765035e))))))))) (q (q (q (q (q (q (q (q (w 0x48c306811f04c2 0xd743bd89210e9e 0x21542618aca85bb 0x1d7454f80c903fe) (w 0x4743a9876905ba 0x1d940d78761083a 0x2d34002c121000a 0x98405689c2823b)) (q (w 0x48c30680050e96 0x47408f89210e9e 0x47618286fe800b 0x1bea08fc3050ded) (w 0xc142814121860a 0x6be18286fc8247 0x25120ffc685166d 0x188457a42dd8a9a))) (q (q (w 0x140e3198aea86bb 0x2c12235c61f08d5 0x160458345218586 0x1bee3118a1c8def) (w 0x290237ec6170f91 0x18cc56646ff8a9a 0x1d3e34288948e97 0x23ea3a9c619115d)) (q (w 0x185434d475d8c22 0x1d863088a348d37 0x27aa3b2c5d311f1 0x156c50147698c56) (w 0x1dd630b879c8ee3 0x29b23bdc60f1471 0x72c52c479d8c22 0x15042f885448f93)))) (q (q (q (w 0x151612487388a83 0x22ca39cc54f13ad 0x18344a3405b80b6 0x1d8624d876090e7) (w 0x1e723bdc3a30ef5 0x183c3e4479d8936 0x225609b886e8f93 0x22fc56989dd0869)) (q (w 0xdb41f683e70092 0x22be00280b106d6 0x22ce24784950711 0x140409b86170a25) (w 0x239438586fc91f3 0x40a385c5610f9a 0x23ee33481e783ce 0xa5404a8a3b1181))) (q (q (w 0x62c130825d03da 0x57411b88cf04fa 0x73412e48c1800a 0x57411b88c10316) (w 0x248651e818a9183 0x8dc460801904c1 0x23060c68273013e 0x14040ae854f0c2e)) (q (w 0x1ce639c8583026e 0x2b6a494c13d04c1 0x57413e4947800a 0x19042558888929f) (w 0x25b61dd866892ab 0x239421c8ad31165 0x9e24c3c0050c32 0x27024c5c295052e))))) (q (q (q (q (w 0x267622b836b0822 0x180a4dac82114c1 0x2c924e0c63f0c5a 0x174421b49c38d0a) (w 0x17443c249d78bba 0x15c0b881a08ba3 0xc4c2ca850e8f0b 0x10d22e9c5dd0ba6)) (q (w 0x251c4eec3890926 0x9f24f5c00505a6 0x16d24f6c0cf047e 0x1a9c0594a0183ee) (w 0x50a501c0050d16 0x2e40764a1d8396 0x164c4c640b981b6 0x28d606c872c9463))) (q (q (w 0x2a3a464c8c90fc1 0x2b5c1834a39818a 0x9ac12486010892 0x18940628a39024e) (w 0x24d2520c2c31473 0x24d631485470b16 0xfe43fa82290e79 0x5400b4a4d87e6)) (q (w 0x13da52cc7470022 0x35c50140098012 0xc5c45f4a61819e 0x194c2cc84370876) (w 0x11dc2764a6d800a 0x7dc2e5447188e2 0x136c27c447783d6 0x135453a44f987fa)))) (q (q (q (w 0x201c34284f712b2 0x10cc37e4a8f8fd6 0x158c2c989c70eea 0xe42324a9f826e) (w 0xd3c49b4ab9806a 0x1bd41a349378c5e 0x13c41d184ee959b 0x273e00289ce95b7)) (q (w 0x2a345c0050d15 0x14347400b800a 0x22fe00288be8d1f 0x1a42169c00505a5) (w 0x1434b4691800a 0x1b3e00286ce8d2f 0x1b2a368c0050da1 0x1434a46cb800a))) (q (q (w 0x1b1e00286c68d2b 0x26aa0d9c0050365 0x1450549ab800a 0x220e00288829417) (w 0x1f42512c0051449 0x1456947d1800a 0x160028b1295a7 0x68a575c3e71105)) (q (w 0x143a57ac05702e2 0x59a57ec8830626 0x1b3a580c6970d86 0x1bc08b4b058d2e) (w 0x202409b878a960f 0x2c9602e819c9627 0x1a72595c1530339 0x1a5c35e4b378d16)))))) (q (q (q (q (q (w 0x1abc5254b4d8282 0x292e34b86910d9e 0x59636586c102c9 0x178a5a8c3f30b95) (w 0x44396470d8e1a 0xe225abc819002a 0xcd41b54b5b85a6 0x9643b24b5d87ce)) (q (w 0x25b25b3c4970876 0x4dc130496d8772 0x23b609488ec96d7 0x2dbe06f8ab901d5) (w 0x18042f980e10515 0x1b24382849c96e3 0x97c00f8b4c893b 0x96428a4b4d84ba))) (q (q (w 0x183418a85610872 0xcf4569812096e7 0xd5c2a14b758676 0x280a5bbc62f02ea) (w 0xf9c45f4b79812a 0x132426286f896f7 0x26940b588d696fb 0xb9c340416b850e)) (q (w 0x26961888b5a91af 0x25723edc6310fb5 0x12dc334495d82a6 0x2a7c4164b7f8b12) (w 0x2dfe17582ed16fe 0x13f451884b71059 0x1e541188a59081a 0xe4410a836116fe)))) (q (q (q (w 0x28c6176839b072e 0x15cc52a8853101d 0x214e306858d0b16 0x214c3ca81370d25) (w 0x2d3c40746938c1a 0x28c03580fc90a7 0x3cc07686e500be 0xe440dd80ad15ae)) (q (w 0x8dc0a9828096ff 0x1f0c29f880f01aa 0x15cc171867509b2 0x13dc27e84090466) (w 0x162c0dd8693091a 0xbb416a858d0382 0xbac51887f516fe 0x10244fd84fc8503))) (q (q (w 0xbac5bf860d05da 0x64c2f2853e8813 0x10e4187851b0a2e 0x203c20984090466) (w 0x6ec2b78b7f14aa 0x16342c481c10b16 0xa04410860d05d6 0x163c30d86648467)) (q (w 0x2bbc41a42818b12 0x29d233acb4f0813 0x1234261867509b2 0x10344fdc4fd09f6) (w 0x8cc1cd83970722 0x2abc543440d85da 0x162c07882090a8e 0x3240784a318b1a))))) (q (q (q (q (w 0x1f0c11b827b15df 0xb540438a310c62 0x8cc206823113f6 0xbb41cd83970722) (w 0x130c3148a86810f 0x14fa119c49709da 0x26d42be88d502a6 0x20b433282810bca)) (q (w 0x163c10a8a4d0466 0xe440e287790b16 0x16342c4839b072e 0x2d5c3ca82eb05da) (w 0x10361cd8391072e 0xf342ca88bf130d 0x2d442e680470096 0x1f7c2bf837111fe))) (q (q (w 0x20b2023c31507ea 0x11c41082810466 0x10341188a5907ea 0x2d5c17582ed042a) (w 0x1fd41cd8391072e 0x10da023c7f50ace 0x19a4416404b892e 0x8ce2c4848d092e)) (q (w 0x20842b78a5510a5 0x11c5bf82330d26 0xe442c5808716ae 0xbb42c6839b072e) (w 0x15bc5a3404785d6 0x21e2c685890c42 0xd62119c4c315c9 0x30c07642818072)))) (q (q (q (w 0x9ec349c0c9081b 0xb5417187c3046e 0x1fd2023c0471006 0x208404388538ace) (w 0x1a5437349878ab6 0x742198a4503ee 0x1dd428a85cd0b8e 0xabc4e388d50322)) (q (w 0x18342c987d90562 0xb8407449fb826e 0x9ec46780c9030a 0x2c62170c045046e) (w 0x66e2c6858b0336 0x28c629f80430a79 0x28e2522c58d0b16 0x28e602387ad05d6))) (q (q (w 0x162c0bc89490a8d 0xacc32b4b198b1a 0x20b421c81330a1a 0x187c05686dd136a) (w 0x9a413386910c46 0x8f411f812f0036 0x62c0c785db0bc2 0x54c0cb879504f2)) (q (w 0xe6c1cb8391042a 0x152430587ad0fbe 0x3040744b478f86 0x2d1c2a380390082) (w 0x162c0128a451632 0x200c3d682d50b1a 0x20644b0836a9633 0x20b44e6848d092e))))))) (q (q (q (q (q (q (w 0x188c4da83150c3e 0x1fd41cb83910736 0x2bbc54d49618666 0x25841bb834f101e) (w 0x1b924b0c3330a92 0x163c13586030142 0x65c0bd4b478b1a 0x7042c589610a8e)) (q (w 0x109a4b0c2730b1a 0x258429f817b032a 0xbb42c681c10b16 0x11c3d68a391006) (w 0x28e458c8b4704e6 0x109e02387ad05d6 0x109c4b0c2e30f85 0x1be43798346884f))) (q (q (w 0x109c2f28ab09633 0x109e02387ad05d6 0x162c1ab82630a8d 0x203a131c7c30b1a) (w 0x2a1c26182631376 0x8d451c880305aa 0x11c3d682450f86 0x1b9421385f505da)) (q (w 0x11c3d684270492 0x98e0ae8278808f 0x99c0798199029d 0x66617581bb0182) (w 0x3b413580a50dc9 0x66431180c115ae 0x5740c740a585d6 0x98e11b82628333)))) (q (q (q (w 0x1f0a175c2d512c2 0x32406e8427909a 0xbac3ca805701e2 0x1eb4023882705aa) (w 0x2dc0764047814a 0x8dc13d80c905d7 0x2943d682d512c2 0x3ca023c0470dca)) (q (w 0x1b92052c0f1013a 0x13ca4b0c0d901ba 0x188428b4a398232 0x2a1e2c685890652) (w 0x1f0a54bca970f85 0x2ac60a9815d0512 0x2d1e24b8b670869 0x18dc21b82590cb1))) (q (q (w 0xfac5a3899b082a 0x130c27683f307e2 0x1a1c5ab84970d02 0xe5c1c8858b0b1e) (w 0x20b43ef857f0736 0x1eb4401818b026a 0x188c310861b1562 0x8542f285ed0c0a)) (q (w 0x20843ca8555008e 0x3c406f86e49563 0x224453a8b67814a 0x1141cd83970722) (w 0x15ec194880316fe 0x146428f830f0a46 0x16240c5818f025e 0x2dfe3ca85550b1a))))) (q (q (q (q (w 0x5743e18961050d 0x8545588b7f02a6 0xbbc3ca8821008e 0x203c4dd87c29563) (w 0x17bc315862d0986 0x2dfe2c5858f0cf2 0x2e0655880471006 0x146428f83290af5)) (q (w 0x2e0e310858d0b12 0x163c33c862d152d 0x2e0c09785550b16 0x148c02382151702) (w 0x155655887951042 0x9b254bc59b1105 0x4bc09b87ad0182 0x19b2558c2150316))) (q (q (w 0x5745584b818666 0x17942fa862d0f86 0x11c3ca854f0cf2 0x2ac62aa858f0b16) (w 0x4bc09b82690f59 0x18b43e1815d0316 0x9a62a785e50bea 0x9a4340844f09c1)) (q (w 0x8541cd83970d0e 0x162c023879505de 0x2e1655885550b1e 0x29ee4cf824514f5) (w 0x14c4022833306fd 0x29ec3e1815d031e 0x29343d68b8514ea 0x2be42e6813707ca)))) (q (q (q (w 0x14040e281c10ef2 0x148c2bc86090a9e 0x1a1441685930a0e 0xe5c3438b5704d2) (w 0x2ac4177839b0722 0x8543ca8555008e 0x1794165866484d3 0x11c2c486851592)) (q (w 0x200a1bfc58f0b16 0x1a1c5bf89230186 0xfe41fb88190fea 0xdfc41685930b9a) (w 0xe5c1188a59042a 0x154413483910736 0x17d441f4555808e 0x15d454346658bca))) (q (q (w 0x211440187f514f7 0x1f0c06a8a87906a 0x18ac31684c3101e 0x162c41086790bde) (w 0x2d343d64ab18b1e 0x200c4418a41047a 0x35c24b84910ca6 0x15fc54384ed019e)) (q (w 0x2d5c41081810fbe 0x181c1cd8391072e 0x166c2d985b10996 0xfe42e688650b32) (w 0x2964558868716ae 0x2a1e1c8839b072e 0x2b2c3fa806316cd 0x18ac34084c30232)))))) (q (q (q (q (q (w 0x1a025b3c58b0b1e 0x2a1c3e1862d09c2 0x163c2c58b67101e 0x2964558868716ae) (w 0x8541c8839b072e 0x11c2a882690462 0xdfc41642698aaa 0x18cc301426984d2)) (q (w 0x9142c6858f083a 0x15561698acc86ff 0x29360e287791499 0x146c28b85e50335) (w 0x3ca0cdc58d0b12 0x66c1878439015a 0x21c401860b00c6 0x1462543c269104e))) (q (q (w 0x14fc4108ab18bca 0x6440a9812f026e 0x16342c4858b031e 0x6ec0a68518959b) (w 0x14fa5b3c58d0b12 0x104c4074b7f8c52 0x1e544018a55150e 0x15a44c387f51042)) (q (w 0x9a441385670ab6 0x200a4c3c58b0b1a 0x21c543880f0826 0x209c2c6858b14aa) (w 0x64c558408784d2 0xdac19985410a7a 0xc3c04387f507ee 0x16342c4858b0336)))) (q (q (q (w 0x8c452c8269104e 0x21e1c8839b072e 0x9f431780d5101d 0x5cc3e18ac9046e) (w 0x9a4413804702a6 0x17342c9882d0b16 0x8c452c87f507ee 0x261c04389b5042a)) (q (w 0x66e1cb83910736 0x2bfc01c81510341 0x162c0dd819b0a82 0x9a4413858d072e) (w 0x21e1288987010e 0x66e2c5858d16fd 0x1f0c2a0c23716a9 0x203c0cd815302e6))) (q (q (w 0x9a4413808714aa 0x203a043c58b0b1a 0xa2c06480e11536 0x2914401833302f6) (w 0x17942f686210a7a 0x235409788210a32 0x16240e081530316 0x66e2c5858d0f2a)) (q (w 0x26d444a80ad1171 0x17943188b670f86 0x1e54566819b0a7e 0x162c10a8987010e) (w 0x16341cd83970722 0x9441348827008e 0x9f40228aee810f 0x66e11b8549031e))))) (q (q (q (q (w 0x15f245cc33311dd 0x152428389fb06c2 0x27ee0568872930f 0x13b4022865301d2) (w 0x2abc52688ef0b9a 0x261c410856f0fea 0x130c199882d16ae 0x1a0449a8ac90d0e)) (q (w 0x6ec10a86290cf2 0x7143bc858b0b1e 0x15fc1cd83970722 0x9a441380470b1a) (w 0x261e3ca80870a92 0x203c22e84c30d01 0x151c06480e10666 0x261c3e18631050e))) (q (q (w 0x11c2c6858b0b1e 0x225a4c3c269104e 0x14dc0bc86e512c2 0x21c1348827130e) (w 0x66c3e14537808e 0x1e544c381530a6e 0x11620cdc087042a 0x18a45644537819e)) (q (w 0x17342c9882d112f 0x29642b987f507ee 0x26d410a85490462 0xe6c043819b0ae2) (w 0x9a441383970722 0xa3a043c58b008e 0x9a4413863112c2 0x66e04387ad008e)))) (q (q (q (w 0x19e4340868709c1 0xe5c2c5858f0c52 0x209c023c0470736 0x2e4184428f84d2) (w 0x21c3d6828f0ef2 0xa3c1ab8046851f 0x5ea023c269104e 0xc54410428f807e)) (q (w 0x21c06087ac92c3 0x5ec01f803701d2 0x19942a3853d032e 0x162c043819b0f5a) (w 0x9a4413858d0382 0xfc4a94047808e 0x21e06a845c807f 0xb4a0bdc2590875))) (q (q (w 0x14420cbc389019a 0xa1a0cdc1d103aa 0x18ac3eb426981c2 0x23e2332c58b0b1e) (w 0x4d40c847d7862a 0x261e59b805292a7 0x25be1a180d712dd 0x1b2a522c0b70dc9)) (q (w 0x124c32a4a4d8d72 0x3245964a558c6e 0x29662098835086e 0x182c3d6837f1005) (w 0x140a1bfc6050c1a 0x5f60bf817d0086 0x1c7a021c0431689 0x16cc441417f8da2)))))))) (q (q (q (q (q (q (q (w 0x164c09b8af88a07 0x18b44844a878c26 0x147a484c58b0b1e 0x125c4e64aaf825e) (w 0x2ac611c825c939b 0x2b3618a849314f1 0x57e0af83430cd9 0x1a42083c10708f9)) (q (w 0x9f423ec6cb02b6 0x2cb60ae885695df 0x2cde31b846f0ca9 0x2d1631c82af0cad) (w 0x1712484c6871211 0x22425bfc5cb039e 0x186c28f4891861e 0x1afa5c2c58d0b12))) (q (q (w 0xe8c2e24b878d8e 0xdaa5c4c5990caa 0x59a5c5c3c70796 0x2e244414b87970e) (w 0x163c3168a14971b 0xb0c1784a158b16 0xdbc19d8826971f 0xddc1b9851a9723)) (q (w 0xdde258844486e7 0x11c34382c305f5 0xb544274b939032 0x1a1c3e182f9172b) (w 0x11c5c987ad1212 0x1a1c33249099032 0x199640c8909101e 0x1f3240cc0c101d9)))) (q (q (q (w 0x17942a34909862a 0xe5c2708a149727 0x199422784e30736 0x9dc59389348737) (w 0x7143bc81bb02a6 0x9ec0ae88270b1a 0x132c06a88571096 0x35456a4b278cca)) (q (w 0x1eb4520880315ab 0x2e5e1cd87c30cca 0x1e525ccc0d70d21 0x2c9e1cd87c3164e) (w 0x2e425cdc0d510ad 0x1d1c3fa893507f2 0x11402e80630502 0x6ec5cd8153033a))) (q (q (w 0x16341cb81c50ef2 0x4bc593844f008e 0x1f0c11b866504ba 0x1a345cb860d0736) (w 0xe6c3e18047172a 0x58c4b741c5972e 0x7cc0fd852e8503 0x199426581c4872f)) (q (w 0x9340b886e4838b 0x9721cdc28b050e 0x97a3bcc8cf0306 0xa2c3d6823503ba) (w 0xdfc070863314c6 0x2e3a0eec1c5101e 0x4643a3437f808e 0x2bba531c665116e))))) (q (q (q (q (w 0x2bc16b82d90216 0x2bbe11b87df0afe 0x147c199804514fd 0x1074310846901d6) (w 0x16342c48aef1006 0x203c0568a630fea 0x15ec5b34589838a 0x1e542c485e50c5e)) (q (w 0x203c0568a630f5a 0x22dc3a34589838a 0x13c41f983f90fea 0xb541bf86650b12) (w 0x11842a34589815a 0x5743158681104e 0x163c064828f04fa 0x1e542c681c10b16))) (q (q (w 0x1624410428f8f86 0x4bc09a81370262 0x8dc439828f04ba 0x1f0c1bf87ad0c1a) (w 0x71440782d503ba 0xb541bf45898f2a 0xe6e319839a86ff 0x71440782d501c2)) (q (w 0x2ab43a34a7f8b12 0x3a4577c7f500ba 0x2c9e056866514c6 0xfd459ecb3d0e8d) (w 0x2c9c2788b290fea 0x1b92593c0ad0cca 0x2c9c5b3c0df01b6 0x203c53f87c310e6)))) (q (q (q (w 0xdfc3d68589038a 0x18bc45c854686ff 0x162c0a9815d104e 0x71440786650b1a) (w 0x203c5b388188b13 0x25841b848b9838a 0x1d1c37283f50a8a 0x1994022805d00ae)) (q (w 0xd3c48c87f487eb 0x61431785470666 0x98c12e8153104e 0x16342c58237119e) (w 0x18340e2880f0cca 0x1f0c17181dc8a8b 0x1eb43ca837f0a8a 0xb8c14541dd9172))) (q (q (w 0x2cf23a3c2350a8b 0xb8c1cd4919955a 0x2ca4577819c8737 0x9740568153025e) (w 0x1f0c11b8873119e 0x203c33280470736 0x1eb4306837f038a 0x109a0eec1dd1172)) (q (w 0x203c0ee80c901c2 0x22e43d6837f038a 0x209c31789de83bb 0x16342c5815302ba) (w 0xc542e888da86ff 0x1234572439b826e 0xab40238a0c884f 0x1a1441645d183ba)))))) (q (q (q (q (q (w 0xab402389d292c3 0x203c1bf88cf03ba 0x277e45c87ad038a 0x13b421b831116f5) (w 0x2e144168497168e 0xe444ef87f5065a 0x4d409787df0afe 0x208405b86e5004a)) (q (w 0x8dc0568261026e 0x1eb4215860d0cca 0x125c4b043919172 0xb5453182f709de) (w 0x203c023837f119e 0xe440ee82ad038a 0x1eb433285d10f86 0x7542e643919172))) (q (q (w 0xb544b082f6905b 0x2db40ee82ad008e 0xda427649618cca 0x21bc19988af0866) (w 0x209c0c2862f0a8e 0x233c13181530b12 0x162c1c887f512c2 0x203c3ef858d0afe)) (q (w 0x19942e887c3038a 0xda645c87ad0c1a 0x22540a68b831041 0x1e543d681bb015a) (w 0x4dc28088c08723 0xe4459888210fbf 0x5f443b87c306fe 0x15fc0e0886d104e)))) (q (q (q (w 0xda4401841d0c1a 0x1eb43ca81c5101e 0x109c197417d9172 0x19940be87f50186) (w 0x200c20e81dd055a 0x714407879506d2 0x9ec16a828e82fb 0x8dc07087c30192)) (q (w 0x203c0be80e10f86 0x5f645c87ad038a 0x4bc0ce80571489 0x246402380ad10de) (w 0x233c0a987c70fea 0x199402382f105aa 0x77415685d10f86 0x5f60be88b90f5a))) (q (q (w 0xab402389d304f5 0x1f0c11b80c903ba 0x714407817d01c2 0x209a0bec8b90f5a) (w 0xccc1a785df0a62 0x203c1bf846504f2 0x7060be84c3038a 0x1094124862b0c05)) (q (w 0x714407858d0b1e 0xa3e18a886683bb 0x1804372803908d9 0x188c13581dd0bea) (w 0x3040748267029e 0x71440781bb0586 0x286a0a7c17d0986 0x714407858b0b1e))))) (q (q (q (q (w 0x28520ddc17d0986 0xb842c441dd8986 0xb540e088cf0fea 0x53c3d687950376) (w 0x53e0be81dd0f86 0x6ee401841d10a9 0x3a20e0c35106f5 0x1f1c3fa80c107ea)) (q (w 0x54c46742e1829e 0x4bc178819d05aa 0x8dc12f886f055a 0x291402b81dd0f86) (w 0x3b40be8047015a 0x53c30582e10f5a 0x130c0e2880f0376 0x7144078b6702fa))) (q (q (w 0x5f60588690829f 0x21ba0ddc569029d 0x2bd40d287c3025e 0x11c0568a4500ae) (w 0x1eb4076814f0a92 0x11e0dd87951032 0x104c02380c91589 0x2d9c40741c58cca)) (q (w 0x2082023c047038a 0x11c4018a7b0ab6 0x214c0dd8795029e 0xf342e54047829e) (w 0xac019818e829f 0xf1c2e541bb868e 0xc45bc41c587a2 0x104c41a845703bb)))) (q (q (q (w 0x8c0c842e181fe 0x6ec58f814e86d3 0x115c01882d30dea 0xb4a0a7c413106a) (w 0x16642e6437f81ae 0xc844ee43918f3a 0x1c1c24f43f58dde 0xe1c24f44278d9a)) (q (w 0x182c2498a72870f 0xe2456683468aff 0xc6c21a45898dea 0x6440f581688b17) (w 0xf2c364458d831a 0x1746019818c8b1f 0x5a2332c6390cad 0x28740a1818f034e))) (q (q (w 0x1b142c646cd8b1a 0x1e5634387ba8dcb 0x178a3d6c21505ed 0x7342e647118e22) (w 0x1fd643087c48f87 0x204c16182e31669 0x28740c748038f7a 0x28cc505480f831a)) (q (w 0x251a40cc5cd0432 0x1b7a410c01d06ca 0x7340d9c2b50366 0x90e34b82428dbf) (w 0xf4435f852d0b19 0x6440f588830d8e 0x218440d452d831a 0x3041618284904f))))))) (q (q (q (q (q (q (w 0x3544b5872890a7 0x24ac26a839d002a 0x13e441e84f70806 0x214c3d288e90d0e) (w 0x141c21b848d106a 0x11c30584130872 0x219e29285e289f3 0x63429486e50241)) (q (w 0x251c011818c8dcb 0x22be410833b02ba 0x22e618b833516b5 0x17121fdc22307f5) (w 0x1fd2460c21f0b42 0x21dc3cc4919933e 0xbea48cc91912c3 0x1e524e9c2c50d12))) (q (q (w 0xb0c31182a7144e 0x11c40180c10a42 0x223409581da8f2b 0x1e543d2879905c6) (w 0x3244dd81db808e 0x182c21b8835091a 0x20fa27cc4f90826 0x207c2f18623046a)) (q (w 0x1e562c385850f56 0x200e1a081591105 0xda24eec29b0bc5 0x26ec3cc4369803a) (w 0x199c2f285ed0a8a 0x1ebc31f86850596 0x1234064850710a6 0x1fd24efc497106a)))) (q (q (q (w 0x214c31189bb1672 0x2cba3fac497091a 0x1ebc3d38a0b8c7e 0x125c24689df0fea) (w 0x104c305843709f2 0x1fd60bc854289f3 0x23061e688c10b95 0x6424efc01914bd)) (q (w 0x178a50ac019003e 0x289a50ec5870b0a 0xb0c3e288530c46 0xf141e685c4948b) (w 0x182c0228a5894bf 0x298e188838894b3 0x1eec3448a8904e1 0x9c645182c50c3e))) (q (q (w 0x772451c2170d95 0x20d421a84570042 0x13e407f84130c16 0x4c40e6825a83bb) (w 0x1f340ea82b494e7 0x170c0c84a7b8a2a 0x102620484f894ff 0x2b361b2833b0b19)) (q (w 0x1632385c3150e15 0x63436588030d82 0x2c9e07f8b7895df 0x2cbe418882f1335) (w 0x2cd645986e10569 0x1722522ca450f5d 0x172610c818f03ee 0x1b2a59cc62d0a89))))) (q (q (q (q (w 0x178c2d082390b92 0xd8c08e84730926 0x251c38c833b1172 0xb4c34886971042) (w 0x104c09a81370262 0xad22e4c3a701fe 0x251c3ba819b0ca6 0x1a3c36e86bf159a)) (q (w 0x10dc21c83a70d22 0x20d420984570062 0x98411c85df04b6 0x124c15a4b3d8c16) (w 0x7ac34a8aef0db2 0x740c6819114e6 0x98412d8239167a 0x10e41d380ff0b92))) (q (q (w 0x115c018860b086e 0xc822e4c8350826 0x1c1c36486eb066a 0x1b661d3849f0e0a) (w 0xcec383c6d70239 0xd040914b3d866a 0x2cf4190899b0dce 0xe9c36c864f0bc6)) (q (w 0x2cf436b8710968f 0x3342e44711866a 0x18b43a345c9906a 0x3242e487c1143a) (w 0x104c30584f9106a 0x87c10c86ca8b93 0x2d9e1d685a08e8f 0x2dee24d84930df1)))) (q (q (q (w 0x1f0210ec21d1145 0x11c3bb881712d6 0x204c3b7896a9147 0x2c1a5c1c0470f7a) (w 0x29640c84b858236 0x7ac4c3818c94b3 0x3fc34886cb043a 0x2ac61578ab0971f)) (q (w 0x6b414d8a2f02d1 0x2e464c3858c945f 0x2e121c3c383070d 0xa741d18371009e) (w 0x1c3c14f849f035a 0x45a5cbc70908e6 0x45a5cec1f303ea 0x2e740c581ef03da))) (q (q (w 0x2e7c16d8b06973f 0x2c1c23a80f4960f 0x95c2c6804f0236 0x2dec5cb85e30472) (w 0x115c19a833b16ea 0x1a8c3718ad30826 0x1afc34886b30d5e 0x228c07f80b10d1e)) (q (w 0x46c08b4b978866 0x7be10e81ef03da 0x14942e383fb0b89 0x127c2d084730bc6) (w 0x3fc01883870aaa 0x7f408580848b43 0x3fc0c7898700da 0x178c29281ef00db)))))) (q (q (q (q (q (w 0x1c3c4e786cb01ea 0xc434886b30d5e 0x4240414ba181fe 0x88c5c240838236) (w 0x6b42f1829f053a 0x2e8c29285c49747 0xe8c292cba10b9a 0x16841c283af075a)) (q (w 0x1c64381813104ae 0x155434886b30d46 0x3fc0188709070e 0x2e3c0c545a1812a) (w 0x172a381c0ff139e 0x1e42e5407f80fe 0x261c295807f022e 0x1e607f81910316))) (q (q (w 0x1fe10e811b160d 0x1c0c0d382db00f2 0x1acc35186e30472 0x3fc2aa88a30d22) (w 0x87414a811680f3 0x261c0c5807d00ee 0x9742f186e50a52 0x127c239847500f2)) (q (w 0xe1c2aa88a30d22 0x1fc0eb407981fe 0x8e412a80f50e06 0x1acc35786a30dc6) (w 0x1fe45180ff0d22 0x7342f185290315 0x45a0ebc2b50e1e 0x62c03bc07d00ee)))) (q (q (q (w 0x178c3728529130e 0xb6e14d82950532 0xeb403f825d03ae 0x168403c8385075e) (w 0x1b7438483870aaa 0x3fc01880950d22 0x20c5ce40799146 0x1acc03681850107)) (q (w 0x292a036c0ff0d22 0x1b410e81ed0236 0x178c31c80f50d96 0x1a84098825700ca) (w 0x25434886b30d5e 0x8740a7406d81fe 0x16344c388a30d22 0x115c018868f0d7e))) (q (q (w 0x2ac407f88350826 0xf341a0811d00da 0x126c2498b7b078a 0x1a445698b9700f2) (w 0x3fc04a80b10d2e 0x182c22b88a30062 0x63a036c8350826 0x18ec36581ef0106)) (q (w 0x95c03285e308f6 0xc4456688b90262 0x104c1b2836316ea 0x1afc34886b30d42) (w 0x25401880b10d1e 0x197c292406581fe 0x1a8c098825704b2 0xc42aa86910d66))))) (q (q (q (q (w 0x75a03cc09501fe 0x1a4436e87030562 0x1fc12e82db01fe 0xea41d5855500f2) (w 0x251c1c183850742 0x2b4c036843500ca 0x3fc04a80310162 0x104c30584571146)) (q (w 0xa545c24065906a 0x29ec0278475035a 0x2dec2c68a51093e 0xcec18a88e51212) (w 0x1a8c07f8413066a 0x1b609b86dd0d66 0x1f342aa8653070d 0x2c421986fd11f2))) (q (q (w 0x296203ccad30e12 0x4dc2c68987043a 0x1afc451806d00f2 0x1a4456987090d1e) (w 0x115c01880650162 0x3fc2e48835012a 0x296203fc60b0826 0x4dc37f8703039e)) (q (w 0x1afc451806d00f2 0x1a4456987090d1e 0x115c01880650162 0x3fc2e48835012a) (w 0x1e603f860b0826 0x234c0c68077130d 0x97451782950532 0x4dc03680790472)))) (q (q (w 0x1c2435f88a300ca 0x2c456986910d1e 0xc42e4809501fe 0x20d4209860b08ae) (w 0xe24362816880cb 0x2882036c3350676 0x123448c81db0b26 0x7c0c6843502a6)) (w 0x172417080190042 0x20d4209860b0192 0x6141b8406580ca 0x3cc8cf00ef))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,140752589652175),(5,1805979735667294212),(8,1053962173398220935),(10,1053962173398220947),(11,80274013601808),(30,13825794191),(31,1368199),(33,1108003719927357575),(35,235),(37,4612208489316181753876),(45,8523422693281852891271),(50,415979288813396001076315340841),(51,990895283725566097),(54,144294679154188313281223648958407906746374),(59,31435023117832311015792677),(60,2109568691251464629348921954869285),(67,51682885550135),(70,936845491127328910),(71,67707446857794294348103816),(79,1491011),(82,1204360),(92,14429888659),(123,9224227824150620029075),(124,1126021967399051411),(127,67),(128,118209782136967),(131,36875705900513246224834593),(142,222108194734179),(143,218259904036963),(144,224307217989731),(145,213861857525859),(146,8781695141208258961583),(159,10773132750418941878276),(160,10773348923201055662084),(161,10773348927599370608644),(166,98967590600869),(168,125356406571173),(175,463926292795170823),(178,262460819745340580137078677510),(179,10847144907794660253702),(180,10847144912193109417990),(181,70729171034457117501440150),(189,3394583752918373408805),(190,119989023840511190087385094),(191,1652879341253935148),(203,2150158273491163044391430826016772),(204,3837386668332997222408),(205,4280113054993776877613),(212,16980492471),(215,216060880781411),(217,4575269945379467411500),(221,807168341448865030987638505513),(224,7933036810931673301127),(226,57180980633648),(237,8117242987358332567604),(238,6198529397714756214836),(243,1067478470777864340),(252,30239925592079),(255,16980418733),(259,1031423832416878740),(260,105014636109975),(270,14610298719827592028177),(276,1053944579265675409),(281,122602056810569),(289,163425616602537183589726994436),(301,32988905898004),(305,463904850171043881),(307,103366241058964),(308,118210252169382),(312,1139510221459947574),(320,468430991934283783),(322,8412706192895818137748),(323,104465886920854),(327,35062686146501874832449572),(336,309521886080652391837457596442),(339,9445786911418336108692),(350,9335106447525834768546),(351,1139539361270186146),(358,1053946228801650850),(359,1153060604975915181),(360,134154714497220),(361,1842008532686258180),(366,60480052568102),(368,3468379745757710950404),(371,1053947328447479970),(373,1228947),(382,9798991939),(387,108312768168070),(388,109412279795846),(389,116009349562502),(390,15234908294),(399,11953868503918762827780),(400,11953940561512800755716),(401,11953940565911115702276),(406,116561924391109),(407,8117526774614976856212),(408,70126110207823587592184006),(418,12027664488512367419398),(419,12027736546106405347334),(420,12027736550504854511622),(428,963883583378350214),(429,1035941177416278150),(430,1031445275242807497),(431,1035950524204638342),(436,468412297619251205),(441,8707894637619850805385),(443,123709353918612),(447,123615875086332472095555588),(451,1567320846489067599),(452,15053020595190753755202),(454,112710814679174),(456,563007133730840624),(457,113810326306950),(459,468430992672546863),(460,120407396073606),(461,3726625148993387438100),(462,119860593524899),(475,2072789),(480,14462706763836066160646),(506,4549522180959663712017986005454338909389996036),(509,831924723608170158330560782377),(516,756656420283916340),(518,1745046),(529,14698602694),(531,307041169819187842248950251586),(532,981902380739747986),(536,36876517584270787801923605),(541,50583239688212),(546,120960574849172),(550,1108007568822427783),(562,122060220711062),(565,1139548159779504309),(568,53332421533776),(571,57179973738535),(574,17613609726801645310645872814238875652),(581,8486470663287281696936),(590,262472305979671137239970709570),(606,1031424932129833108),(617,127008023060627),(636,6198529394965842657300),(641,2251609940426824538008949281472556),(653,1062977070777794724),(656,14765432986),(662,649855940319078408425519405348397537324635987579183890438),(667,423386199232012307),(672,47832447229990),(674,135252212596886),(681,56631426146377),(682,252563344724350999821138575364),(703,68725584339004),(708,4549522180959663716974581976554782967875518470),(709,4280099539246220197965),(710,727940178934492589958258294790),(711,117571947095157761389420610),(725,130307430383788),(726,138554371571884),(730,1648378493358686254),(734,131407076245678),(744,3837242545447534395399),(745,468429892154400841),(759,140753462083774),(798,120960573808661),(816,1107986125593673863),(818,563013732343971899),(820,1153060608667254972),(822,56631627399206),(826,51683221233749),(830,9298185943824139460677),(831,963869838073323654),(837,1751936540138848260),(838,12752126013),(839,1769950938648330244),(840,1787965337157812228),(841,1744919),(842,1751958533056086060),(843,1823994134176776196),(844,4280131071041755308100),(845,3984965149814021595204),(850,3350799),(852,3252501),(854,3318037),(856,3350811),(858,3350817),(860,3252517),(861,3285285),(864,3252519),(866,3350823),(867,1769972931565568044),(868,14352044320389790793794),(869,1783483730447679532),(870,400220582430492951235215441899464352120836),(871,1819512527466643500),(872,1842030525603495980),(875,14942340130748496445506),(876,168797668292208300976705727962812414181380),(877,3219773),(879,4575269945379467436078),(880,3350845),(884,3252549),(885,3285317),(886,3318085),(889,3252551),(891,15053034108739421585474),(892,14610298737421724516418),(893,1031427681311695017),(894,3984965149812410720297),(895,59380540940324),(897,144297005627689582487645614026992335765508),(899,262474119626695511910847709250),(901,633901768398830479986183807017),(902,990389512408798300771340206130),(903,1837536825943212090),(904,11327931276832353142278277163362668470620937207858),(905,9798991979),(906,92368775725096),(909,125354124558436),(912,109960961769544),(913,116558031536212),(914,138548264091772),(915,117657543163990),(916,100065357119542),(917,126453636186214),(918,123155101302880),(919,83019638169685),(920,139103925887138),(924,463926290647785513),(925,98965845491764),(931,1783483730447704105),(933,118210789040294),(935,9335106443127452672165),(937,382843355748802580),(939,37782953658532082641051652),(941,1139539363954598050),(942,563000536661000252),(944,563007134804648013),(946,68725651431484),(948,9445872502903752286414),(950,1153060607928934588),(952,68726255534148),(954,3984965149811403989012),(956,287220829678269266493870317609),(957,563007134804615245),(962,1044935730206638215),(970,522476387358621748),(974,68725181653069),(982,140750240579633),(984,1031445275377049801),(985,4949474988140540958171541778694204),(993,486445939729866797),(995,13490266262),(996,563007134804353069),(998,3837377668281373466665),(1000,19275956037725488262696618093675855876),(1002,108314177585303),(1003,31435871794169839217975337),(1004,563005482785480745),(1005,1040432131183288470),(1006,47832917008434),(1007,2353021988747794063949504964796454),(1008,68727664844860),(1009,8560329705973257527462),(1010,98967322140813),(1011,8560329705973257527465),(1018,74357498236005667501957255),(1025,144296839210555928168030771995941166981159),(1031,722988418703555085364703068164),(1036,309520072655079037836261228585),(1040,247610980067397176060280905734),(1043,1008927274957766752),(1046,468418345805676589),(1047,463922444504809545),(1048,463924093772251215),(1049,126456051867702),(1050,51682885672982),(1051,95118830026900),(1052,4612208495363965493316),(1053,128655679652002),(1054,15101296848),(1055,16376045746),(1056,118211594543302),(1057,3837386676579804168214),(1058,463922444504735766),(1059,140753462083795),(1060,67624126308374),(1061,51682885394454),(1062,34088551882774),(1063,47832917008437),(1064,139104060448981),(1065,125359090999464),(1066,122060220809366),(1067,423386197419933718),(1068,47834460635191),(1069,495453140528439366),(1070,139104597278908),(1071,1139544861244620988),(1072,16980345013),(1073,15101313244),(1074,60480052396080),(1075,36876517642827479434977330),(1076,73753182891143743537709225),(1077,74357498236005668642955430),(1078,1040449725517078678),(1079,30240126828564),(1080,1139528917520589001),(1081,32989040254996),(1082,1153060609204256956),(1083,12282282134),(1084,1112523260997050516),(1085,1053944579265732770),(1086,116561051746388),(1087,30240126607365),(1088,117111747322004),(1089,262470492037476332793191841836),(1090,968384434159239314),(1091,117110136520868),(1092,1153060609606779061),(1093,8560320690527531335848),(1094,104465887019158),(1095,855784545856962695),(1096,108307734503444),(1097,10067533960),(1098,454893802491289620),(1099,139104194715838),(1100,4280113054991763529764),(1101,5192923329947815094563755007525026),(1102,9999908916),(1103,1044947826982305928),(1104,1053947328648847525),(1105,7181434934),(1106,4280113056093489889316),(1107,127554691555464),(1108,1153060607593250925),(1109,981901280825409620),(1110,100617260679318),(1111,1159778963275878535142117317764359790344159238),(1112,140752588611665),(1113,123314344747336099095494722),(1114,17181941936),(1115,110510986133649),(1116,144294679154210597108698960016868626284550),(1117,8560320698775009566884),(1118,1153060609338491102),(1119,262468981064678267941168398340),(1120,7383104136294711827751480903393321),(1121,623995532908949338447685451972),(1122,522450545815232548),(1123,11990861078954968186946),(1124,37783211994028203464687652),(1125,76473634987712128721838227),(1126,1098977826827305021),(1127,34088551882790),(1128,75566866777478066511241399),(1129,3837377660034230853670),(1130,454892702644117542),(1131,619044377362300580600430821538),(1132,743157713747722260),(1133,3726683695789549985833),(1134,1026920778988101686),(1135,53332488560672),(1136,138000387637410),(1137,6510329873),(1138,454914145604223049),(1139,1026930674592751688),(1140,8412616116498780954676),(1141,1098981675453816996),(1142,8634116660276118233255),(1143,436889300727308296),(1144,9003042535651304448173),(1145,468427692459999300),(1146,4612208495363965493268),(1147,4612172464368527114300),(1148,3837386693623106936873),(1149,9445872501804106219668),(1150,454907547729051716),(1151,454910296977907782),(1152,382843355278901268),(1153,1098977826827509908),(1154,109960827248721),(1155,9335097462319832473764),(1157,1153060609338491070),(1158,30240126844950),(1159,391851654179504150),(1160,68727664844892),(1161,563013731270230067),(1162,75566940623001156706558099),(1163,9933226007),(1165,671100122327326802),(1166,1108007568553975958),(1167,563017031415668781),(1168,31435871794148946349441060),(1169,13490266260),(1170,752158319288533062),(1171,9003056068993060806820),(1172,4280099517803394138117),(1173,1053966022829768839),(1174,495453140528291910),(1175,4058752127208035762198),(1176,70126110063691354737000584),(1177,77380587561805233492656290),(1178,69823804902881143901438114),(1179,1040455223679312073),(1180,743175859917463602),(1181,8634089641427737002132),(1182,103915996954748),(1183,128655545450658),(1184,9003074083391569952837),(1185,454910297112084500),(1186,495453140528439334),(1187,247610980104290664207699984388),(1188,1107994922022486151),(1189,99515734925349),(1190,3837386689776091471910),(1191,463901001544704022),(1192,74357424264358147099336872),(1193,3837161484502867968005),(1194,140754468692149),(1195,1153045214430601417),(1196,1153060607928934601),(1197,125908377215123),(1198,9076870067985173766183),(1199,9076838540034976899143),(1200,810739202458566708),(1201,4612208493165546078244),(1202,117111142907997),(1203,12617949348),(1204,468414497984487432),(1205,128657961443490),(1206,1153060606586691772),(1207,3837386685925653004295),(1208,936859236700323909),(1209,12282380454),(1210,16913170549),(1211,463918595878494230),(1212,117112082825397),(1213,609138439011874827515152629926),(1214,8560329707622726180999),(1215,124806717800596),(1216,8781690634858913120422),(1217,118211795779765),(1218,391858251249369095),(1219,21763099804354644795244548),(1220,3837283095438514528273),(1221,33539064520742),(1222,59378527240209),(1223,4058752127208035786790),(1224,1108016912255041711),(1225,1107986125795221654),(1226,1040435979809628310),(1227,123709488251030),(1228,1126035161672564847),(1229,2150183033198643116711202311913476),(1230,40545916528959928319303275651009159238),(1231,12282405014),(1232,792725353370058887),(1233,40878466961410820634091620507504132230),(1234,17614096571487847391846150224063021060),(1235,15302557813),(1236,8486403092793753395252),(1237,119989355976491107170304004),(1238,14942340133497879494722),(1239,125356406022196),(1240,15302459497),(1241,125358553505876),(1242,1026940575633997924),(1243,959382732328419462),(1244,100616589467688),(1245,51682885673015),(1246,100617394774068),(1247,454896551270432809),(1248,9335151503865019818162),(1249,16980476124),(1250,14315051745353585434628),(1251,4612172464368527310884),(1252,468427692459982856),(1253,53332018831392),(1254,6678284360168126455881),(1255,2150190453584585897409895756611588),(1256,1153060609338359998),(1257,139103321890992),(1258,15053020599039849799746),(1259,54432000286740),(1260,53332421550112),(1261,1044928033423761544),(1262,4280086022948169146418),(1263,468396903785209861),(1264,34088551628819),(1265,1040453574143000726),(1266,123314344747335549339582496),(1267,522470889196527684),(1268,5963285945831363328468749115490310),(1269,11419275129165534473241578837830406115883382521860),(1270,47832447107091),(1271,3837386691973973729321),(1272,77380587633871627382005948),(1273,118211594543305),(1274,1108007568553951255),(1275,247725470047715335),(1276,139104731513022),(1277,81917643251765),(1278,130299510718544),(1279,7181500496),(1280,1648378493358686247),(1281,2435204416456364179460),(1282,116558232862804),(1283,138546250604604),(1284,1747430194417139756),(1285,16980418780),(1286,12617965744),(1287,4612154448320481894436),(1288,53331683303456),(1289,2150158270771006118243477641134124),(1290,468400752277233669),(1291,68727262240860),(1292,4501528025423478743095),(1293,1126030763626258622),(1294,63778855731250),(1295,139104597409980),(1296,35062833733974056664997893),(1297,1040453574143418569),(1298,25390246441303524251942918),(1299,1098981675453816980),(1300,522476387627212836),(1301,4501528025423478759483),(1302,247725470584791078),(1303,48851481854698355088701521834906279942),(1304,9076870068535266394247),(1305,563013731270139949),(1306,1008906931979468896),(1307,37783211994028203464949828),(1308,53332488618001),(1309,468430992672219143),(1310,468430992873758767),(1311,4280131071041889673252),(1312,1745077),(1313,3837386691975785865248),(1314,76170443959800179789840436),(1315,105007051849766),(1316,4280131071041889673284),(1318,1319612968828518444),(1319,140754468831413),(1320,4280113054993441464356),(1321,120958426775659),(1322,563013732344225877),(1323,37783211976012153473048612),(1325,3837359659931050491912),(1326,36876517584275186922176533),(1327,59380607868999),(1328,26296571794562482562048004),(1329,1010191111911886874112713859138),(1330,9003002017000365523125),(1331,1040435979809603750),(1332,108312969494662),(1333,70730204196258027646017698),(1334,170160459477453228790756673432216603361286),(1335,12064648055249806393410),(1336,2150187984959095415146879673450502),(1337,238717721305751572),(1338,981902380337037398),(1339,968389382095954055),(1340,522468140417458244),(1342,9076798001593164415123),(1343,4021858626962901467144),(1344,110620697459888932323196974),(1345,563007134804607024),(1346,1008921229187940551),(1347,563006585048571945),(1348,134153036538019),(1349,9297978721614351212598),(1350,4612154448320481894468),(1351,76472675621901303900979272),(1352,16376045731),(1353,563013732344234075),(1354,609136625549358428175966994566),(1355,2535571103424878000936832075251758),(1356,9445859000901500125390),(1357,47834460635158),(1358,110620808023233943598080039),(1359,563005484463202345),(1360,4612154448320548937801),(1361,1071984270166999238),(1362,53331616145440),(1363,463904850171019311),(1364,463901001544548359),(1365,468430992672694351),(1366,53332622778385),(1367,9003074083391570214949),(1368,563013729055580196),(1369,1153045214564835529),(1370,905315893877219368),(1371,1139534412930891924),(1372,122060220211335),(1373,563007134804508732),(1374,14429905044),(1375,13490110599),(1376,1212439),(1377,1108007568553951415),(1378,53332153090070),(1379,125355600715816),(1380,139104731644094),(1381,53332622778400),(1383,486445940870610961),(1384,950370033166598281),(1385,15089819494550180372486),(1386,53332153114679),(1387,1212551),(1388,83019436843093),(1389,53332622811168),(1390,53332622934033),(1391,53332488675408),(1392,959370086871089300),(1393,12752126125),(1394,53332622934089),(1395,53332153073696),(1396,9003074085041173471396),(1397,17614238560735380151456110419145769004),(1398,486445940870815792),(1399,649855939588238367722630427534622787267645688717579976710),(1400,1153060607592603709),(1401,6087988553658181394524),(1402,1044935730676441223),(1403,454914145604149268),(1404,522476937315917860),(1405,522469789684899860),(1406,10597091255186772397815503801025967503148503646252),(1407,589329584920792348176835461254),(1408,252559716987521837668862312452),(1409,4501528025423478710325),(1410,262463237744553761983627837444),(1412,1040457421293019305),(1413,4612208489316181639228),(1414,1139531666433941652),(1415,8634089656273023344775),(1416,1044962122311262409),(1417,8412679160296561352741),(1418,1031427680908943508),(1419,4280086022948169146423),(1420,2150187984958800258232302042628102),(1421,1153052361591742654),(1422,4612208486565254938669),(1423,12027736547755672788998),(1424,1040449725517054102),(1425,53332153016352),(1426,792726454291169425),(1427,234199826416320516),(1428,110512261218452),(1429,792726454156722215),(1430,3800452665381587591190),(1431,1182079708474612026951274028812962803644645380),(1432,1031441426750709908),(1433,74357498236005667703169159),(1434,20605184110272661390041570891260182572),(1435,563013732344258651),(1436,12282380438),(1437,1031445275242733716),(1438,2150183035919168982243682177048642),(1439,1098995421161300116),(1440,3579091739247060246597),(1441,309522188570411273565680205885),(1442,563013732343963701),(1443,86811188807872247159316229733786183511705428364247044),(1444,562982942461566996),(1445,671100120179580978),(1446,19275834343267866352692088810019897350),(1447,50583374045204),(1448,495453140125556784),(1449,139103322226908),(1450,47832447205414),(1451,1008926177124515936),(1452,125906632220841),(1453,262470492037476332790507159556),(1454,3837359664329499680836),(1455,9335097462319832539309),(1456,1031442526463664276),(1457,130306356609221),(1458,9261373532570748764310),(1459,13429788191944442880044),(1460,495452590436589606),(1461,4280099517803394310164),(1462,563003286044188745),(1463,122060220301447),(1464,118211661512887),(1465,32644723754748930249170997),(1466,2028486098790218399601680219283477),(1467,8560329705974398263431),(1468,2435204417556077133828),(1469,119688268305299409180672066),(1470,119687567288493311217205314),(1471,60480119504941),(1472,109408320004134),(1473,125351037239350),(1475,262474118076930293647676858374),(1476,4612235521360984342605),(1477,468426593351049284),(1478,1393962651979258630728558080276634832304717868),(1479,144297004998900219733260746104014727331844),(1480,3278351118597758155380098846740212285612015620),(1481,9039976579837755703462),(1482,105009199374389),(1484,119989097627488584571437060),(1485,51682885427238),(1487,31435539509557940829028378)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2518309,get4 s2518309 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2518309 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3a03fc1f903f9 0x21ba041c4730536 0x1e20a7c0b1026a 0x127c38783a3053a) (w 0x1e6384843308e6 0x55446781ed031d 0xc441c4863b000a 0x4c403c843506ca)) (q (w 0x1e619a82370826 0x10d40e683650321 0x97414d8083056a 0x1e611b841300f2) (w 0x2dec31b8a630869 0x28745ba85e300f2 0xcd436e8413046e 0x73e1d4865e80f3))) (q (q (w 0x178a0ebc8270f49 0x1eaa0f7c279053a 0x176c32a41f994a6 0x1964dd806483fb) (w 0xa6640f8a0b1055 0x97a16dcb410869 0x22e411d871113ba 0x1f021c2c413167a)) (q (w 0x8d411b86290a8a 0x10e21d6ca1d104a 0x12544598ad3070a 0xb6c19a8413091e) (w 0x32407f860b075a 0x20bc41a84570062 0x125c16d43ad8826 0x104c22b860b075a)))) (q (q (q (w 0x251c410895285b7 0x178c597811c875b 0x1b8415a829b143a 0x98437786ed0262) (w 0xc11d832104be 0x2bbc45687c08007 0x8d411c815303d6 0x53c5398261031a)) (q (w 0x251c41083ad026a 0x3fc30584330006 0x104c22b80310192 0x125424782db106a) (w 0x62c5cf81688007 0xa6e11c825701ea 0x1c3c14f829d022d 0x1c3208bc29b0bc6))) (q (q (w 0x6440b48257035a 0x45c08c8987031e 0x1afc34886af0016 0x35407f80950d1e) (w 0x1a5c41883cf023a 0x3fc22b8031012a 0x95c10e8b908017 0x1a3c35f86910472)) (q (w 0x2d9c2e2411781fe 0x45c2f1870f0356 0x25434b811d0e32 0xa743bc411781fe) (w 0x8dc2f1870f0106 0xf34005811d022e 0xa644598831078a 0x2540588ad30d2e))))) (q (q (q (q (w 0x123424780030872 0x115c01880ff0c16 0xe16d88350826 0x2c44a383a109d9) (w 0xc21b8435012a 0x115c01880ff0c16 0x19416d88350826 0xf141d083f48007)) (q (w 0x285c27680b115a6 0xc24b8437086a 0x20d422b803105b6 0x19407f84130c16) (w 0x291443089608007 0x7c0c6815301aa 0x20d417080c90032 0x123400184f9015a))) (q (q (w 0x772005c065092e 0x11da001c00b0006 0x2e3c37a88d3163e 0xb4c34b87030d9e) (w 0xc540ea823b0472 0x1dd4130825b063a 0x4dc51480ff0872 0x3542c6400b8c16)) (q (w 0xcd42e58223130e 0x22cc47c83c5079a 0x1a3c35f8ad30866 0x2c05880af01fe) (w 0x104c22b88350062 0x20e09b860b1452 0x2c7c4c38a7f0dfd 0x20c47284ed07f2)))) (q (q (q (w 0x1bd405780b1026e 0x194001800b15a6 0x104c22b803101fe 0xe12001c409106a) (w 0xcf445c400b867a 0x34c56940658622 0xc44032838908b6 0x133c041c0af0826)) (q (w 0xac2e8411789a2 0x2b4c0d5c0d308b6 0x104c26884cf0712 0x173210ec31b03bb) (w 0x45c4cd83a10752 0xa6626780b1038a 0x1ef431682e313f1 0xa6c30d86668537))) (q (q (w 0x17ec2a2429d8c7e 0xad612985e2853f 0xb6e31682e313a1 0xb2c14e84b70f75) (w 0xa2214ec4c305b6 0x25ac170c12b0252 0x1f1440d82e30c5a 0x1a1414e4385808e)) (q (w 0xa7c340429d870a 0xeb6022818e853f 0xa7600184cb0539 0xc7437b823b05a5) (w 0x10dc21c877504c2 0x3fc20984d1026e 0xebc514821c875f 0x4dc0d580ff0c16)))))) (q (q (q (q (q (w 0x2df424f421d8826 0x87421a8a5108de 0x2bc56986910e12 0x28a40d583af0162) (w 0x104c305829d026e 0x1a2a10ec00301fe 0x1b64382845b019e 0x26a1e7c3a7093e)) (q (w 0x33c22d409b819e 0x266c348800b07eb 0xe9c1e784c916fa 0x53c21b843915f6) (w 0x8dc4c2860b143a 0x5742aa400b8826 0x45c22d827d079f 0x8dc20980d509a2))) (q (q (w 0x8dc50e8409815e 0xf3a239c0ff0826 0x35422d827d00f2 0x1a4456982370826) (w 0x11cc21a8387015e 0x2c56987090c16 0x8dc4c2814f0006 0x132c07f821d0826)) (q (w 0x11bc24f400b8006 0x11cc21a407994a2 0x1c2409b841300f2 0x162a03cc0ff15a6) (w 0x1e42648b7d1166 0x21bc0578ad30d22 0x28744c2800b026e 0x182c10e8237029e)))) (q (q (q (w 0x2e00180ff0826 0x228c03cc4d10711 0x87607f823b05a6 0xc84299818506dd) (w 0x65a11dc6ef0242 0x97c5a3845b09a2 0x126c24b821d143a 0x3fc21c8afb086e)) (q (w 0x63a10ec60b0826 0x220c02481570432 0x192450341579336 0xc843748746870f) (w 0xbc1b7818f079f 0xf2c1e3845b004e 0x8e4129838702ae 0x94e0d5813101fe))) (q (q (w 0x14cc19086ed0239 0xf44013802f06de 0x55c2f1845b078e 0x97c157864f168e) (w 0x6ac0988253143a 0x10dc24d8497043a 0x104c07f843915f6 0x2bbc29641578c16)) (q (w 0x8e415881eb1146 0x96c0c681910bbe 0x409a801d04c2 0x2bec24b849b02ae) (w 0x3fc30584370872 0xea40ee41578826 0x176c219865d0b02 0x87607f825704aa))))) (q (q (q (q (w 0x94e24d80ff03b9 0x95410e8435140e 0x104c324860b04ae 0x3fc08b421d82ae) (w 0x19ea12ac413143a 0x197a12bc62d05c6 0x434042438784b2 0x62c029845b03ea)) (q (w 0x1c0c5c7858d068e 0x97415782b10d9e 0x1a2c34e8697070e 0xeac07f868f0d7e) (w 0xc841c183a10752 0x2b4c37786f504aa 0x287405780b101fe 0x10cc3058413043a))) (q (q (w 0x45c4cd405382ae 0x18e43a340858162 0x1b9c37481230bc6 0xdbc0c785330642) (w 0xf4422d8027005e 0x3fc04283cb078e 0x73c2098a1d0162 0x14c0d582590afe)) (q (w 0x182c209821d0866 0x14e001800b02ae 0x1e607f8ad300f1 0x21619e804906d9) (w 0x85c0f6811b0229 0x178c31c888301ea 0xd0c016818f023e 0x34c22d802b0066)))) (q (q (q (w 0x3fc1c486b50d62 0x287407f8b7b143a 0x11bc24b860b0826 0x4c403c84d10936) (w 0x10d4237849b04a6 0x2bc10e8a1d00a6 0x2c001860b02ae 0x7741d7402d8826)) (q (w 0x4dc3b08a290356 0x3fc209860b005a 0x8ea016c00b0006 0x33c1e383d105a6) (w 0x2d1c2f1845b032e 0x97c24b849b0c9e 0x10dc21c886f15f6 0x26143058a1d029e))) (q (q (w 0x14ca029c413046e 0x13445bd407982ba 0x1a443058a1d01eb 0x8dc4c28053015e) (w 0x48e0a780ff0826 0x14c09184090869 0x53c005800301fe 0x8dc4c2860b143a)) (q (w 0x233a029c02d0826 0x1b3c0aa88d303da 0x2bc15782b10d2e 0x14c09b886f04ba) (w 0x8dc0a78a1d130a 0x104c305800b005a 0xd94366400b81fe 0x1af2016c45b12ee))))))) (q (q (q (q (q (q (w 0xdbc40783210dda 0xf1c22d8027005e 0x116a029c0010796 0xcf4024880f005e) (w 0x14c36b899b0d7a 0x37439240538002 0x13440298b5a8247 0x1b0c0164157899e)) (q (w 0x14c4cd80950d7a 0x13440108157135a 0xb6c3cc402d899e 0x73e3428271032f) (w 0x90c25e812f0355 0x6c450e881f0132 0x65a0d8c0ad01fe 0x7e421341978d0a))) (q (q (w 0xe9c2468afb09a2 0x104c30584370872 0x7d606789e083bb 0x15520eec0ff03b9) (w 0x2d4a10bc02100ca 0xbd210ec7a5096e 0x2a2411dc0471276 0x187c34282c50487)) (q (w 0x9ac2fa89f884a7 0x1dac0ff82c51076 0x94c023861f1026 0x130c0ee80ad043a) (w 0x1a1c1618242843b 0x1ebc411881b0c46 0x8760ee80ad043a 0x2aba121c5a50299)))) (q (q (q (w 0x11c41d42538b22 0x71e02381c684ab 0xafa138c0470e9d 0x11c16642bf808e) (w 0xb6e02388c2859b 0x1d6a1b2c047127d 0x11c4504383808e 0xb9e02382e6870f)) (q (w 0x24ca15ec0470579 0x11c44d43ab808e 0x8a60238228875f 0x52008c0470021) (w 0x11c4954015808e 0x11ce023893a8813 0x29aa23ac0470e61 0x11c153447b808e))) (q (q (w 0x127e023896a854f 0x2c3a25ec04710f5 0x11c46b44f9808e 0x14b602388ec8a4b) (w 0x7ba023c04702d5 0x277c059416b847a 0x7444f441ef93da 0x1b1415981a71466)) (q (w 0xd1c37886f50db6 0x69e07f8b7908b6 0xa0a1c1d30285 0x1f022a2c1810996) (w 0x203a0d8c7ab0362 0x155622d802f004e 0x203c35e86ad0165 0x34c22d802b0066))))) (q (q (q (q (w 0x69c32f458b800e 0x1bc40d785e30c72 0x116c10b83470132 0xc441d4858b164e) (w 0x6c426884cf005a 0x182c20984330042 0x2c14e800301fe 0xf2c2aa402d8302)) (q (w 0x1a9c35586c90d76 0x1c00080b30362 0x8642e641a781fe 0xd9c0d7c5c50b6a) (w 0x116c2f18b190c96 0x280c5bc86cd0132 0x3fc45186d70e3a 0x6400f858c8363))) (q (q (w 0x1ae4360811f0362 0x69c26888a316f6 0xb421a846f0936 0x2c3058413053a) (w 0x15140c0800301fe 0x69e10f85ca805b 0x8ec17c82050599 0x1b3a0d8c5ef0d0e)) (q (w 0x28040aa82d7034e 0x1c744f681f506c6 0x3fc4d681571336 0x2c26784d10042) (w 0x35422d81810006 0x23320abc413005a 0x207c32e82350c46 0x16042c387ab143a)))) (q (q (q (w 0xea41d08818834f 0x151410e81a702ae 0x2c05684330006 0x55e209860b0302) (w 0x192c367821f0b8d 0x2640fa85e305ae 0x85e31c8a18834f 0x2ca14ec21f1429)) (q (w 0x85c367829d034e 0x1c740f78a0102aa 0x2dec4d686a9023e 0x2c268821d0936) (w 0x55c21a854501fe 0xc3058413005a 0x188c41f402d8302 0x104c3ca802c82af))) (q (q (w 0xb60c0800b0c16 0x69e3dd82c3144d 0x1a1c0d8c4730361 0x188c54881a703df) (w 0x17ec4a841a79706 0x18b4171825705f2 0x69c3d287990d0e 0x60400184c30016)) (q (w 0x15140168523015a 0x25bc4ef8a02843b 0x2c10e815d13da 0xb6016818101fe) (w 0x69a10ec497169d 0x26f40ed41a78182 0x10dc24681a70f32 0x130c005860b0826)))))) (q (q (q (q (q (w 0xb410e81810006 0x26c08881f4834f 0x22bc58c409b847e 0xc209805300ca) (w 0x14e0c080ff0016 0x14c40b80c103dd 0x354268845b0136 0x130c42986231522)) (q (w 0xc57d8439043a 0x10dc24d848d0302 0xb4209860b034e 0x14c43187a480a7) (w 0x104c10e8437091a 0xc261800b0c16 0x772029c02d0302 0x2c00180530996))) (q (q (w 0x2de2016c02d0302 0x1ca2029c0ff01a6 0x252c32f406592e6 0xaca04dc593138e) (w 0x248444141118336 0x200c49041a79006 0xf2c0d38b1883b7 0x167c0d58b7908b6)) (q (w 0x196432f86390a1a 0x3fc00580030afe 0xc7447287610302 0xb43058413086a) (w 0x178c31c8110834f 0x1c04c8b190a02 0x1aa4370845b0166 0x3fc37c838900a6)))) (q (q (q (w 0x178c04c8a0280a7 0x2cdc28685090356 0x14a04cc0ff08f2 0x2c0d3809909a2) (w 0x23943b081810006 0x182c2098435063a 0xb2029cb4f005a 0x26602984331576)) (q (w 0x1be08d806f0229 0x63c03d80810229 0x28bc0378989009e 0x1ad415981ad052a) (w 0x2c6435286c50dc2 0x25c22d83cb0b12 0x3fc2098007012a 0x177c24d800308de))) (q (q (w 0x1454099850f0a02 0x14c24b84330ca6 0xb430581810016 0x1ee013818e80df) (w 0x2cc35384d10d91 0x2643298a2100de 0xc23780ff0c16 0x604005802d0936)) (q (w 0x76c367406f80a6 0x192c2cf85e30482 0x2512040c5010a22 0x199204bc1590b66) (w 0x25c44186391456 0x140404081330a1a 0x1b5c066845b1632 0x206003846f01fe))))) (q (q (q (q (w 0x20204bc6951411 0xc5424d800309a2 0x14c209806f0872 0x206016860b0302) (w 0x116c0dd83fb035d 0x57c0d580d30a1a 0x1bcc348871d0e02 0x104c37c86d70d92)) (q (w 0xb418a831d01fe 0xc237808109a2 0x104c03784390936 0x182c0c08053092e) (w 0x99c0978a2880df 0x2063d580c10586 0x604005860b00de 0x133c58c406f805a))) (q (q (w 0x44616b88828133 0xc54088813314ad 0x5540ae83cb1632 0x33c4f681f508b6) (w 0x3fc3058413000e 0x11bc016806f0ec2 0x3d208ac1810006 0x104c0d580f58d22)) (q (w 0x4540c0800301fe 0x46e016831d00a6 0x60400180ff01e9 0xb418e8053022a) (w 0xf2c16c811081eb 0x35c0ad845b04fe 0x104c08d813301ea 0xb4037876101fe)))) (q (q (q (w 0x604001805308de 0x3fc08887dc81eb 0x1344016806f0ec2 0x177c50189df02aa) (w 0x145428981ab0b3e 0xc23780ff0016 0x10e402981150302 0xb4037841301ea)) (q (w 0x163c353411b8c16 0x7c53080b308b6 0x45407a84390236 0x182c209805308de) (w 0x60407f800b0006 0x204016806f0ec2 0xb40c0800b0c16 0x132c0e7838480a7))) (q (q (w 0x182c2098437015a 0x60400184c30016 0xf2c04c406f80a6 0x33c4f6845b02ba) (w 0x1e07f8413000e 0x3fc26884cf0df1 0x133c08840818636 0x4cc1e581bb03da)) (q (w 0x6ac0af845b04fe 0x1bcc34880d702b6 0x3fc18e80070102 0x182c47284350636) (w 0xc037802d0826 0x65c3d740078302 0xc261886280df 0x1c246854503ae)))))))) (q (q (q (q (q (q (q (w 0xe0c0800b00a6 0xeaa003c0150e51 0xb428387770d0a 0x20ac0c0800b0f56) (w 0x1e32001c0530006 0x2612005c74d03de 0x14e569802d846e 0x182c209891b0015)) (q (w 0x2394390400b8006 0x2b4305809a8103 0x1a1c3be81b08133 0x26605680991036) (w 0xbe417d82c104a9 0xb3412a82f48167 0x2ce05982270456 0x1e0204cc099169d))) (q (q (w 0xe24569849f005a 0x1e343bf8761086e 0x182c209874d0f2e 0x95207ac0ff0006) (w 0x45617c82fb058e 0x1a6c32f825911d1 0x2b44918593138e 0x46e5a785070c16)) (q (w 0x2b449188e50fed 0x182c209811b086e 0x133c261809901ea 0x25a04cc4cb09a2) (w 0xea454b40f58c72 0x196432f81e90c72 0x1cea08dc2ad06ca 0x9520cbc0150022)))) (q (q (q (w 0x69e17a82fb0456 0x2e26184cb0015 0x178c08e81610a65 0x171c4a3864d06c6) (w 0x16bc10a83910b96 0xab434b85ef05ee 0x2d3415786cf172a 0x8dc0168b1d0d2e)) (q (w 0x1e34343849f0f02 0x2c3bf80af0996 0x1e5c21b84350042 0xc30584130e9a) (w 0x2e07f80990986 0x4ac09382070edd 0x10d418787b28357 0x188c58a897f055a))) (q (q (w 0x132c409881b0292 0x6ac0f7860b0826 0x10d20d6c4c3015a 0x134408d4117822e) (w 0xab43ae865908f2 0x1d443d28687034e 0x46e07f860b0f5e 0xb8c0d8c84f0f75)) (q (w 0x69c178868705aa 0x1d5c10a865f055a 0x104c21a80830532 0x133c26880b10c16) (w 0x1fdc04184348377 0x134426781bb1246 0x46c07f860b0826 0x2b404c81ad0996))))) (q (q (q (q (w 0x45c39040838016 0x20c009800f1246 0x104c0d684cb0236 0x2c07f80990c16) (w 0x4a4032400b815a 0x196009812b001e 0x12f2005c00b169d 0x99c1358271048e)) (q (w 0x20e30f82c51512 0x13e404cc0150e29 0x256427d84a307fa 0x1e34472878716a6) (w 0xbe208bc0030826 0xaec08dc255097a 0x6b634281a70592 0x4c00789230101))) (q (q (w 0x45c21b80ad035a 0x1a1430584130996 0x2172040c4c30016 0x45e30d82cb096e) (w 0x6ee001878f0f1a 0x6b43b581170edd 0x2c04084cb0376 0x2062f288788017)) (q (w 0x972029c41300a5 0x14a40b341178bb6 0x73e2d785ee8377 0xa9a059c6870165) (w 0x30429082c30d0e 0x28c56b872c83af 0x30407680c10a42 0x28e265800b091a)))) (q (q (q (w 0x2c051848d03ad 0x75e4dc80ec8147 0x69c15c82c70235 0x1dfc0d3c6870237) (w 0x125c3d287510006 0x1e920edc0a30016 0x2d4c05181dd8996 0x123426181db0f5e)) (q (w 0x442051c0a30016 0x213c43982d90562 0x223a0edc38900a6 0x28d407641ef81ba) (w 0x81e05b872c83eb 0x1eec17181ef03ea 0x28c24d87d303b6 0x125c001878d08de))) (q (q (w 0x11d20fac4d10016 0x1dac0d6424180ca 0x7d4265878d1036 0xb840d341f58006) (w 0x1e0212bc2e30c5a 0x127a138c755034e 0xc13882570e9a 0x76a138c1f504af)) (q (w 0x9cc04f846f09a2 0x28c138800b0936 0x1afc0dd85e283b7 0x2bc029868f0e1e) (w 0xb5c1d384390162 0x109c13e845b05b2 0x76c26880d5109e 0x138c005846f0006)))))) (q (q (q (q (q (w 0x8dc209802d03ea 0x182c1388273013e 0x8ac571400b8146 0x11e173804680a7) (w 0x1d343c084750f2d 0xb8c02980468147 0x3240d680650f8a 0xc0518065106a)) (q (w 0x2c4dd8675092e 0x28e06a87ba80a7 0x3b2091c1230f89 0x1e3417181ef040e) (w 0x20d40518ad90006 0x217a029c0530016 0x95c02940a38c36 0x1f6a005c00b1376))) (q (q (w 0x4404c4053849a 0x1e00880068133 0x59a0ddcb7311ed 0x15cc3f341db83e6) (w 0xaac0e341ef8e56 0x15d425e81a483eb 0x672103c14916b2 0x1e620b6c16d00ae)) (q (w 0xc5c4d2425781aa 0xc340f7872084e3 0xa66166826e83df 0x1be214ec1d304b9) (w 0xe8c1b542a78d82 0x5cc29788248567 0xae62c2858302a6 0x195424b80b3102d)))) (q (q (q (w 0x2ce2c387770b02 0x20ac246891b0105 0x182c20980b303f2 0x2c3d580030f26) (w 0x1e4c15c89728107 0x8d411b87c10006 0x20c2c285870bc6 0xe00584130c16)) (q (w 0x2e00c80211391 0x150a041c4c31331 0x51c48340b389fe 0xae62d281c683f3) (w 0xaee28e8b630a31 0xb062d981610a5d 0x52170c599152d 0x1cea18dc4a5096a))) (q (q (w 0x11dc580431d814a 0xe4619e8b5a870b 0xc221d1c0230ea5 0x124c44143ab9292) (w 0x36414643fb8936 0x104e1b282fa851b 0xd0e1a1834116b5 0x25f2213c1631609)) (q (w 0x29340a044738aea 0x11e625f88fa88eb 0xeba249c1d10365 0x7fc12a42018402) (w 0x21721d7c67b03ff 0xf844e844f98596 0x9c2284c63f0cf2 0x82c143427185fe))))) (q (q (q (q (w 0x96c57887748a2b 0x14be30c8b028a43 0x13b20efc1df0299 0x90c28e454587d6) (w 0x2b1a121c61b0a2e 0x15a43c345558ad2 0x229c25e81a28b0f 0x162e2b487908b13)) (q (w 0x90a2c7c5690e99 0x11fc0088015060e 0x163c0ff89d10a12 0x18a442e8875077e) (w 0x15242aa861b0a0a 0x16862dc88968487 0x15542c781ff057e 0x156c40942438486))) (q (q (w 0x1d7c03188a68b4b 0x17462dc853e8b93 0x155231dc5690efd 0x90c30f8a890706) (w 0x90e2c58243058a 0x152412185c90359 0x90e00185670006 0x90a1c1c52d0b11)) (q (w 0x18c1c142438d0a 0x192e2a880028707 0x17243a642438486 0xb2412a85a08cbb) (w 0x4439045a1857e 0x154440e4675802a 0x71c29685d08cf3 0x153c51f45d18c52)))) (q (q (q (w 0x1a862de890a8d3b 0x198a15cc6430571 0x19a2321c5a3097e 0xae615f86670572) (w 0x23ba15fc5090d41 0x16c428146a18092 0x1a8e098825c8a07 0x10a2352c48701f5)) (q (w 0x2812054c0a90912 0x15742e944898186 0x190e30d86428ba7 0x24a2354c303117d) (w 0xbfc4a346ad8c2e 0x6662ac81988d5f 0x1f5a292c62d0a49 0x184c48f46b18aca))) (q (q (w 0x1ad630789628d67 0xe0a120c2730481 0x186c15c43838ae6 0x1afe3088b0a8573) (w 0x266a362c6131639 0xc0458c46cd85fe 0x8ee343823a8db3 0xb82182c3051679)) (q (w 0xc041a142e18b02 0x140e2c185028687 0x144a36dc6070cb1 0xcf403646dd8c2a) (w 0x26e304809a80db 0x27aa328c65114d9 0x161418246e18d52 0x1b6180806c860b))))))) (q (q (q (q (q (q (w 0x194204dc55b0135 0x184437045818b02 0x1b8618a89428ca3 0x1b8e1f7804d16b5) (w 0xdb2331c3b90cc5 0x1b8e2b5836b0dc6 0xf02372c9f110e9 0x5fc2da43c18d8e)) (q (w 0x1bbe26d8ab282ff 0x135420480150e75 0x161e2b385868813 0xa2e2f885ff0515) (w 0x1dca378c3530611 0x19e237ac76f0a9a 0x92c2e846798ab6 0x5cc1738a670bfe))) (q (q (w 0x1bfe2ad876e8def 0x2052380c5510f51 0x93c15547038aa2 0xc861908a788557) (w 0x1482382c5510fe1 0xa40b44521826e 0x1c26171850882d3 0x71a386c5a110b9)) (q (w 0x158c3ba470f82ee 0x163609a858c8e23 0x1c6625184b31155 0x1cc6282856f1175) (w 0x74e0e981cb0b99 0x80617a820105f5 0x1d3e0b986311345 0x1d4e18683090fcd)))) (q (q (q (w 0x4f435683191131 0x10642e986f8827b 0x97a356c4591356 0x185c5b547558472) (w 0x9f4019845c8eb7 0xccc1b6475d81ae 0x1de61ec85468ec3 0xe740088015060d)) (q (w 0xc4c1c847958656 0xc8a1c8c37106de 0x4c400247b38dce 0x1a241004005826e) (w 0x8dc00247d78596 0x1382002c273013e 0x1162270c38b071e 0x1a9c05a47db8832))) (q (q (w 0x26aa3f3c0ff0d16 0x972069c69101a6 0x14da401c7e7003e 0x55446745378836) (w 0x14e06c80529033 0x27da410c0bb0e59 0x18f412d482581ae 0x21ca31ec1370f9a)) (q (w 0x200e11b860d1006 0x26fa413c5911281 0x18b43844831846e 0x1d7416c8b868e13) (w 0x20ee11b894e906b 0x148242fc0d51659 0xcec3c34521815a 0x217e06a845d10be))))) (q (q (q (q (w 0x4b41ce841f0c05 0xc3c37e48758256 0x4e418c851290f3 0x5742a0487b8aca) (w 0x22662578008911f 0x1c1244dc41916b5 0x8541d647058ace 0x228605688fa875b)) (q (w 0x28a43efc15d0fbd 0x1b7c50a48a3826e 0x60c16e46df8fce 0x62a34ec6090d3a) (w 0x220a0b4c19102d2 0xc0c22b48a78526 0x4d43f343018602 0x22b629b87e68607))) (q (q (w 0x299a457c05f06f5 0x2a243a848b982f2 0x26ac06680d2917f 0x13418c89c8819b) (w 0xc0429b837e81a7 0x16c41a0885a86ff 0x233605687749187 0x115c22c80310db1)) (q (w 0x234e06184448db3 0x147c28d85050af5 0x6441878591025e 0x88c02789890b9a) (w 0x1a2c37348d786c2 0x23b624688d291d3 0x18c00b82310339 0x49c094875f07f2)))) (q (q (q (w 0x1ab247cc013001e 0x2c3f346ad866a 0x18c2ba83808017 0x2c9400b49078652) (w 0x4c00781270252 0x24660678b989213 0xdbc1b5801d0645 0x1a3c20d83f49237)) (q (w 0xdbc00e80510d3e 0x3fc19d828106d6 0x84e2dd821280a3 0x256c19486f106f9) (w 0x159c3da428180c6 0x1cc4093828087eb 0x1ea42ab879e8503 0x1a3e26180868b77))) (q (q (w 0x1a7e2d7852b0bde 0x9de49782770a65 0x1f9a356c6ad08b9 0x227407946f1812a) (w 0xf7e1ef85bc923f 0x24862ae83151519 0x28a2494c4850981 0x150a40fc81f026e)) (q (w 0x27fa495c34f0ae6 0xc5436e493387e6 0x24ee24b86da8dbb 0x1c4a49fc41d08c5) (w 0xa1c5b8824d0086 0x38431982e31672 0x2da2021c80d0f82 0x118a2c2c5850b06)))))) (q (q (q (q (q (w 0x55423e49418bd6 0x250e445844288fb 0x115a4a2c56b16a1 0xf1e55583c70bba) (w 0x251e2c9855f0b8d 0x17c62f285f105b5 0xe461b783350721 0x180a251c4a309ed)) (q (w 0x19a24a4c12b025a 0x90c3d1494b8592 0x90c391494f8f42 0xc545244951876e) (w 0xccc2d7897a92a7 0x151c094870e92c3 0x135c559470f8a0a 0x29d412188aa89af))) (q (q (w 0x118c2fe854692c7 0x441ad496b8c5e 0x136427b496f87aa 0x25024bdc4b70d12) (w 0x18343d049418bca 0x17540fe497d8c16 0x196c2e7865e83fb 0xca42ba851a8bab)) (q (w 0x16dc1aa8aa28cb7 0x166c2c98b4c8cbf 0x1cd402f879e92ff 0x1a8e15886a2930b) (w 0x3d62ea80f50ca9 0x261e3dc82430f6d 0xb8246bc3f711ad 0xbd24c4c6390c6e)))) (q (q (q (w 0x2a84441499986ca 0x172c1fb87429337 0x14c3c287529347 0x90c1db87fa8ea7) (w 0x4a40968542934b 0x26e63b3862f069e 0x277626f84dd032d 0xe724a7c3b7129d)) (q (w 0x4a44c049e1894a 0x18744a44981825a 0x12d44f049e9883a 0xace1d382b293c3) (w 0x27ae2c985c31235 0x13ec27b83b30739 0x21d6322887493e3 0x26022c7c5c90b1d))) (q (q (w 0x12342ea45c9869e 0x156432e4981888a 0x27de00187628cbb 0x2606187850d1301) (w 0x15242ab88bb0ebd 0x197245dc12d024e 0x5f2500c5490aae 0x105c21b417d815e)) (q (w 0x10541cb88829407 0xe5e3bb87590bba 0xe5c21b84971669 0x21cc130829503a2) (w 0x186411b87770eb2 0x9862ab836e83a3 0x1bd629188bb0de9 0xa45dc00f0911))))) (q (q (q (q (w 0x25a400b4a019402 0x3c009804500ba 0xcec594875e940b 0x1a7c45d874d125e) (w 0x213c13e82d502ba 0x9cc3b380e701aa 0x4c39186f5046e 0x248c3a6469f801e)) (q (w 0x1d7c5b0871b1146 0x1bd4306800f0026 0x1364556876a9147 0x112419989410986) (w 0x28141fb830f04c2 0x5c022841d0dea 0x3cc007801300ba 0x574349827c8893))) (q (q (w 0x3c00984490e2a 0x1a7c45d88a3046e 0x1a7e00780130e46 0x9ec3a680c90f8d) (w 0x282611b8a0784c6 0x4c39188bb1145 0x42c56548a3801e 0x57413e82630226)) (q (w 0x1dac45d84490e2a 0x1a7c45182370d0e 0x112600780130e46 0x106447c82e10b89) (w 0x21c22c88450a56 0x5743b5874d0996 0xb5c16c877d0d0e 0x35442783b704fa)))) (q (q (q (w 0x1bd434f84490ece 0x4c11b87590e46 0x43c2794449801e 0x41c4ec46f589da) (w 0x27541cb8637098e 0x1b1436886f50f3a 0x1dac24b8551020f 0xb6434286870efa)) (q (w 0x1ddc3ac8a0905ae 0x41a1cbc449046e 0x8dc3bb8759092e 0x41e16c82d70aa2) (w 0x135c26c89e109ed 0xafc3be81070ed6 0x148c0de82d50c56 0x4c2248a010e4e))) (q (q (w 0x8dc5038397001e 0x1df434288b4872f 0x14a4354852f0c6e 0x98418b831104e2) (w 0x6741fb8045140a 0x1ddc09481271212 0x34406588cf0892 0x98c3a6823704f6)) (q (w 0x4c1cb87210aae 0x1a1445e4317801e 0x130c2d785298c56 0x25ec3b58aad16a2) (w 0xdac2188580916b 0x149c295897f1312 0x22d43be85cb131a 0x854118801707ee))))))))) (q (q (q (q (q (q (q (q (w 0x32c0688161062e 0x98c13d88cf0e9a 0x280439382370eb2 0xe5c39085570892) (w 0xc5e00780130c1a 0x17bc27d83d913c1 0x1dac34384d909ee 0x11245008727020e)) (q (w 0x3c009831705aa 0x1df434282be820f 0xc5c16a862b020e 0x4c2248a010e4e) (w 0x41e29181bd001e 0xd6a18bc5490cb9 0x120c33b439787aa 0xe72218c5bd073a))) (q (q (w 0x13ec25084ad07fa 0x12b44ab444989ee 0x136c26a839d0a4f 0x192224c6870892) (w 0x250441f4107820e 0x1a1c26c84fb072e 0x1d921cbc12b001e 0x2b445f8437055a)) (q (w 0x1dbc0d586230b03 0xe5c3b58497139a 0x221c3b1860b06c2 0x1df409581270ea2) (w 0x4ac2c0826c8357 0x9b63058751024e 0x1c6c24b82650135 0x1d8c00780130c46)))) (q (q (q (w 0x259c0958127110e 0x1d8c3be849704da 0x49c0838751110e 0xecc21842658256) (w 0x13ec26b84f7072f 0x9943b5868709b2 0x6f431581ab0ebe 0x1d8c50087270a46)) (q (w 0x49c0838751110e 0x6ae00780130256 0x1d44162861f117d 0x41e08381ab04cb) (w 0x14042668aab09d9 0x125c13686230e36 0x994443877d0ec6 0x41c093812b0ea2))) (q (q (w 0x6ae18b800f0026 0x41c45184970a89 0x1d9c1a0808684db 0x41c266810704da) (w 0x281a136c0650356 0x18ac15f823705aa 0x1df44a886850e4e 0x148c0de81ab04da)) (q (w 0x3c00980650ebe 0x9b626684ec8357 0x67410a85b110c9 0x1e215fc129024e) (w 0x11415f87150b62 0x3c009855704c2 0x41c0d5833707ce 0xe5c27d41ab80ca))))) (q (q (q (q (w 0x1c9c31584d909ee 0x1a1c22487631402 0xf0c29181bd0ebe 0x4c0d5876b020e) (w 0x108c4f84261801e 0x1a7c39d42bf89b2 0x1d9c5008723110e 0x4ac0328687057e)) (q (w 0x4c0d5876b024e 0xf0c130836106b6 0x41e291800f020e 0x6ae34384d909f5) (w 0x16b40968127124d 0x27f428f42618a32 0x1ddc3ac86ac857f 0x3c0098950862f))) (q (q (w 0xe5c3b8877c872f 0x116418b85dd0632 0x49c0db8260862f 0x209c0d74261825a) (w 0x15c438a804d06e2 0x1b5c4d5871d04c2 0x13b419a84990df2 0x11643b9841908ba)) (q (w 0x4b40938649108a 0x18841f987770eb2 0x4c2b380030e46 0xc5e18b876f001e) (w 0x4c18b89510ef9 0x225439d4317801e 0x4c38d871510a6 0x4f41c84431801e)))) (q (q (q (w 0x2904484873b00fa 0x164c2e682150862 0x181c3bb87590e36 0x4c2b380030e46) (w 0x193c2f1413d801e 0x114c1828873046e 0x18840ab899d0e76 0x2c244813d0a0e)) (q (w 0x13b424684990922 0xc30387231596 0x33c1cb877d0ace 0x4ac009831701ae) (w 0x2e03283f3001e 0x13b42468489088d 0x1c9c391841d07e6 0x2e00780130016))) (q (q (w 0x3c00987230c42 0x125c505877c819f 0x33c276813d891a 0x74446740cf87e6) (w 0xe243958ad30a56 0x4c2d783cd0a8e 0x1d640968129001e 0x270a0e8c3330eee)) (q (w 0x1cec0e885c50b22 0xb2c42e85e50c3e 0x123c4e4877d0056 0xc5449088ff092a) (w 0x33c38d84ed091a 0x1942b3800f0026 0x60411241d187e6 0x2bfc1b7857d00fa)))))) (q (q (q (q (q (w 0x1dcc1e183cd0da6 0x2d1428188830d8e 0x17143e481f10b5e 0x126424885930b9a) (w 0x1874312877d0e76 0x1ddc3ac812d0252 0x4c38d83f306c2 0x744391800b001e)) (q (w 0x1c6c3048acb09da 0x4c1f98567019e 0x33e265800b801e 0x220c5a289830ea1) (w 0xccc1b5830f0626 0x1c9c20e862b08c6 0x1f241e881f1019e 0x164c59b85cd0b8a))) (q (q (w 0x4c38d855d0c1e 0xfcc3bb8759001e 0x33e3be800b0986 0x2d143a880c704dd) (w 0x195415684991106 0x1d64093812b0cae 0xccc23140c78eee 0x164428f830f06d6)) (q (w 0x1884261812d024e 0x3c0098727083a 0x195c3e180c683a3 0x152400583f303a2) (w 0x10744a4863504c2 0x188400780130e4e 0x31e3be8607019e 0xf0c1e88795057d)))) (q (q (q (w 0xafe310812d024e 0x191415f84c7018d 0x1c9c315841d1292 0x9842a4800f0026) (w 0xfcc00580cf0c42 0x17340f885c4818f 0x2c1f980c703a2 0x1c9c31582610a92)) (q (w 0x33c310800f0026 0x16443ca851e818f 0x21d2067c5c50b6e 0x33a0e8c395071e) (w 0x188409681270b5e 0x2c26580c6819f 0xafe083872a818f 0x2d6a063c3b7018d))) (q (q (w 0x2bdc20b85d30032 0x279c3bb875911ca 0xac0058b8b0c2a 0xc542ae837111fe) (w 0x1d8c00780130e36 0xd2218bc3f3018e 0x125437c86f3020e 0x2e2c1b8802b062e)) (q (w 0xc5400189e711fe 0x4c38d855d0c2a 0xfcc3bb8759001e 0xc5e06387630016) (w 0xc5c063813d0ec5 0x55c426873a818f 0x4ac00986f5021a 0x20e209ec4f3001e))))) (q (q (q (q (w 0x4f2188c3110b32 0xc5c005806507e6 0xf84511400b818e 0x2c3af82bf0b92) (w 0x3c00989510e4e 0x24f4439873a80cb 0x18cc3358729055a 0x1ec44f480ad0b56)) (q (w 0xe742538641161a 0x6dc438861d00ca 0x1924005875f037a 0x3c00989510e4e) (w 0x31e537834480cb 0x1a1421184790739 0x231405682ad0b6e 0x1ca41328137112a))) (q (q (w 0x15bc38a871b0e96 0x26e41a785c90ae6 0x1d8c30581070ee6 0x4a44a8872700ca) (w 0x3c009800b0ebe 0x271c18788ec80cb 0x2a7c09b86fd0e46 0x1dcc1c187150ad2)) (q (w 0x3c0e181b7020e 0x26e209ec5930026 0x49c2b7873113ee 0x99c09e873a837b) (w 0x1943be8127055a 0x15a40de871b015a 0x70c0db83830e2a 0x2c3af81070ee6)))) (q (q (q (w 0x26a09ec00f0026 0x1d444438763092e 0x6f438d813d0fb2 0x1dcc1c187150ad2) (w 0x49c09581b7020e 0x4c005875f0386 0x2b4032877d001e 0xc5e2488a92827b)) (q (w 0x1c521a2c60711e9 0x1dcc1c181bd0ad2 0x70c0db876f020e 0x3c009800b0ebe) (w 0xe4624b8344837b 0x1c443a888870ec6 0x41c3b983830e2a 0x3c0958013036e))) (q (q (w 0x6f42c981c3024e 0x1d7c032877d027a 0x98437f400b8016 0x74406740658a92) (w 0x17142c9876f0c42 0x12b4250839c819f 0x1bfc31080648257 0x4f626d84fa80cb)) (q (w 0x4ae343883d0256 0x4b409483d50ef1 0x151c2d780ce836f 0x4ac1f281b706b2) (w 0x112408387730c52 0x1dac096812900ca 0x25443be844f0016 0x163a032c00f0026))))))) (q (q (q (q (q (q (w 0x1d8c00185490ace 0x6dc4f0406580ca 0x136431581ab09ee 0x4c03287270d0e) (w 0xafc005876b001e 0x143a005c013001e 0x10ec2ee848d1152 0x1962cc8654801f)) (q (w 0x15242a885430e55 0x33e0058309061a 0xbea083c49b0621 0x110a095c2f5070e) (w 0xb6c4da412d8c4a 0x26d20dbc5490ab6 0x6f62ad81b70c46 0xfe433a88af002d))) (q (q (w 0xc1c1cc83e507e6 0x2c1c683930612 0x1c6c46688fa802f 0x164438a861b0ad2) (w 0x270c08d873b10ba 0x18fc34288890596 0x13b424684970e4a 0x13645ab80170986)) (q (w 0x2c1cc838d0726 0x123424484448387 0x130c18384ed03a3 0xe4c26c8b57002e) (w 0x1c8c0058399071a 0xc2c18484630386 0x2cc200bc62b0016 0x25920e1c7230912)))) (q (q (q (w 0x4dc38889c7015a 0x1c8c0e1871b0b26 0xc2c18385690006 0xe341c9801714ea) (w 0x2544392800b0732 0xe341c9801714ea 0xe6433a800b0732 0x70e005838d0726)) (q (w 0x126424884c91105 0x173427984f103e2 0x4ec08b42618b8a 0x45e30b86b30562) (w 0xafe005830711a5 0xe6433a84411245 0x1c54005838d0726 0xb4215fc2bf0386))) (q (q (w 0x2c15f830b060e 0x54c2a08728857f 0xc2a880cf03de 0xc2418389b50be2) (w 0x29d439181c30e2a 0xe6400b82bf12c6 0x33e0058393071a 0xc340018627036d)) (q (w 0x258c3918a75060e 0xe4c1c68399002e 0x94406785070016 0x152400140cf857e) (w 0xe6400b8a75019e 0x1c8c005838d0726 0x123453240cf857e 0x25e439141b78c4a))))) (q (q (q (q (w 0xc344a881bd0006 0x5c53a830b060e 0x2c1c683930732 0x6ea067c0cf0e76) (w 0xa9c0b341bb862a 0x5cc2be4167866a 0x110a0dec5470a7a 0x131427641c38962)) (q (w 0x70c5ab81ef87e6 0x74448889b50c42 0x1c8c18583070c6e 0x254439285670006) (w 0xe341c9801714ea 0x70e067800b0732 0xb8410c84770315 0x178c2b882970e2a))) (q (q (w 0xcec22883050e56 0x147c374812f1236 0x13245be862105b6 0x13b44da85910b32) (w 0xc3448886590caa 0x181c18382fd0e26 0x1c942b380030e46 0xe4c00b8a7512a2)) (q (w 0x70c0058399071a 0x1ca20e8c0cf07e6 0x6f422e83191232 0x1cac273833516ba) (w 0x140c13086cb1106 0x17345a285af03e2 0x188438d85930b8a 0x1acc244844b0bca)))) (q (q (q (w 0x123424c81b70e76 0x1c4c18683f303a2 0xc2c184830705fa 0xc391860706c2) (w 0x29d44a887250ace 0xe641c68393002e 0x6de0e180cf0016 0x159c00188d30e45)) (q (w 0xe4c00b8a75019e 0x2c1838399071a 0x1c8c0db8b570962 0x5c53a85670006) (w 0x2c1cc838d0726 0xfcc56f41b7819e 0x5c53a80cf037b 0x2c1cc838d0726))) (q (q (w 0x70c1bb8b568387 0xc39183070912 0x5c53a80cf0ace 0x2c1cc838d0726) (w 0x28cc0f880f48387 0x74632685c50b9a 0xc39189650385 0x5c53a80cf0ace)) (q (w 0xc1c1cc838d0726 0x4b439d8b4b0016 0x176c0e1848d0c9e 0xc3038723036e) (w 0x33c4a885670e4a 0xe34185801714ea 0x2c1cc83070726 0x6de2ec845a825b)))))) (q (q (q (q (q (w 0x29c20e1c6830945 0x23fc4e48a5f0056 0xc5424a848f07e6 0x36406e872684c3) (w 0xafe0628ae0854f 0x26fa168c0570e4d 0xa3c21a42fd9226 0xcd436b428f8c2a)) (q (w 0xfb424c84f28617 0xc46194888a861b 0xc6604883db0111 0x1f82188c3111661) (w 0x121407d438d8bb6 0xabc23e40fb8206 0xe5e1d083228727 0x2d0a1ccc4a9088d))) (q (q (w 0x106c44d439d8bae 0xe8628985e30272 0x111a1bbc0c306ed 0x12c41bb8ad7136e) (w 0x2ec02c873a87b7 0x10c606d846887c3 0x24ac39d88cb0a59 0x14145bb862f03f2)) (q (w 0x26bc31d87010c36 0xecc0cb41f98a92 0x65a1ebc47f07ae 0x1ca220c4070802) (w 0x36c39d42118422 0x1241a4444381be 0xfcc2b588ff1392 0x394071873a8893)))) (q (q (q (w 0x11de11e847c8897 0x11e62b5821f0b99 0x1e9223fc9110f4d 0x159c3cf449b8356) (w 0xd3c1eb83788947 0xca43d887011446 0x135e4d785490946 0x2152296c44308d1)) (q (w 0x11341ad458193ba 0xf8c108435b8846 0x1e8c00187a08423 0x253c1ec8528889b) (w 0x12ac0cb452987ae 0x2b0a294c5290766 0xd94155458f8c66 0x5bc1c18255019e))) (q (q (w 0x8c40d281a3028e 0x26bc239806106c2 0x102c207863b0e02 0x13041ca8483090a) (w 0x152429483b30ea2 0xaae2528196819f 0x33c1d984a307fa 0xff449b8196819f)) (q (w 0x188428282da8707 0xecc2a489af0652 0x1c0406784a30a52 0x103e56f87a4819f) (w 0x12341f2819707fa 0xf5c51187a30766 0x120c250840e8907 0x12341f28a230f46))))) (q (q (q (q (w 0x1204231440f87ae 0x18bc1c1834f0982 0x103c3d080030f46 0x33c29483b307ae) (w 0xaae1d982aa8707 0x1e9c2828b9311ad 0x25a42e681530a1a 0x88c027818f0322)) (q (w 0x8844cd440f8efe 0x175c31b86390436 0x8862c989110b9a 0x1e9c28285711545) (w 0xf943d5879b0442 0x1cd41ea83d90786 0x100439a840f0802 0xf9415583d907aa))) (q (q (w 0x14a43d780cf091a 0x2b7a110c3830f3e 0x1e9424682ab87ca 0x18bc49f440f8442) (w 0xe54260840f0f46 0xf5c110840b150a 0x8861c185290766 0x11ec24084430b01)) (q (w 0x65a1c1c3b30ea2 0xe0c1d983fd0846 0x108c1ff8196881f 0x1e9427981190e6a) (w 0x12341f28383081e 0x211c42043838766 0x65c4b783d9081f 0xecc1eb84f5094a)))) (q (q (q (w 0x2102110c2210706 0x2a141ca84c1083a 0xe0c1d982210816 0xaac3d142218a52) (w 0x1e92155c48d0442 0xc3d082ab0962 0x33e06782210f46 0x8861ec83d5081d)) (q (w 0x253a155ca3b1551 0x8436641f983f2 0x18ac0ff85088707 0x1a1431583ae87af) (w 0x102e4bd894e875f 0xf5a1f0c3e106f5 0x190c4ee44818d0a 0x1d44342863f075e))) (q (q (w 0x11b2242c94f0907 0xdea141c6010506 0xd3c23244c180b2 0xdec1dd866289eb) (w 0x3c21ddc5eb08be 0x253c212875115a2 0x65a22fc94f0886 0x14a64a7845f13e6)) (q (w 0x12ac33385e50a59 0x14b6320894f0596 0xd3c31589dd1531 0xe5422f894f0a5a) (w 0x19a222fc5290c82 0x95416485a9097e 0x216c2d7862b1216 0x1d44199834f0f52)))))))) (q (q (q (q (q (q (w 0x253c24287a703f2 0xdec03185788593 0x25b433483b506f2 0x121416482cb097e) (w 0x1eb42e342c988be 0x954242cac90b5e 0x12fc33485910b52 0x1d44164862f0b42)) (q (w 0x1a1422f894f03f2 0xb2605d873a83f3 0xdac1b8802b0691 0x46e3a8811a8693) (w 0x1c60388213011d 0x1e84109c0df0819 0x13cc26584970f46 0x1c439a8119155a))) (q (q (w 0x1e7c1f984e305ca 0x117e34287ae80e3 0x16240a8857500e2 0x6d40df822702da) (w 0x1c608d803f00ae 0xfcc279849708bd 0x8c439a8119123e 0xd9408d805705e2)) (q (w 0x1c63cf875100e2 0xbb40ce814704a9 0x46c01f805700e2 0x24c40d140718ea2) (w 0xfc02b80710aee 0x1c644e8922807f 0xc3d180df0f8d 0xfe01f870100e2)))) (q (q (q (w 0x16e01f847300b5 0x46e282857116ed 0x24840b6c1ad0f5d 0x46c3d3879f0ea2) (w 0x1e7c2b380030f46 0x15c48f803f00b6 0x1e943a881a6807f 0x33c27b403f807e)) (q (w 0x2ab43cf405b89f6 0x6fe1ab8b208237 0x11ea037c4c300dd 0x10c448e80ab090e) (w 0x111419287510886 0x107422385ed0bca 0x37c31584688157 0xbb63cf841d06a2))) (q (q (w 0xc9620e8443132d 0x110c20e84bb0b01 0x1cec05d80ab06a3 0x2ce2055c79f05da) (w 0x1d8423442ed849a 0x111c22285e5061e 0x107439d80bb06a2 0xd4605584d7008a)) (q (w 0x2ae439a84c31559 0x2ae1a880ab00aa 0x110c05583250f49 0xc96343805a8157) (w 0x10ac44e435189b2 0x10ac44e80ee8863 0x65a055c4430156 0xd94178445f895a))))) (q (q (q (q (w 0x11ee3228a9888d3 0x117a106c20d00e5 0xef4196445f8942 0x164c34c86e0877b) (w 0x17ec1444487862a 0xf1a144c62d0d02 0x106c37143c5878a 0x183c18b43c78832)) (q (w 0x18c41a987f4862f 0x14640f288ea86a7 0x15bc31185050296 0x188c282814b0576) (w 0x494107829089af 0x289a092c63102ee 0x29c4ca420f8546 0x29e31180a1041e))) (q (q (w 0xaa4513809d1329 0x18c40538603054a 0x29e31182450a0a 0x79413780bf09ad) (w 0x5dc0e3814b0a32 0x4c31182450a0a 0x19cc30140bf814e 0x91404e80a10522)) (q (w 0x141405f853f0c46 0x79413740a18c62 0x796311814b0a32 0x2840f28991038d) (w 0x4c05380bf0a7e 0x4e12285050c62 0x14f409481790611 0x4c28286310a7e)))) (q (q (q (w 0x2a415e81f48143 0x270431f85b905ce 0x188c122850516be 0xd4c19640a78142) (w 0x16b416d851914d2 0x23843018429071e 0x188c12285050c62 0xc1a053c0a70026)) (q (w 0x52c28e82bb06a6 0x29c00986230a0a 0x1f8c0208308814f 0x14140538177024a) (w 0x29e0058013048a 0x52c0f2843f0a39 0xa4433982e70c06 0x4b40bc87e30082))) (q (q (w 0x4c31182450a0a 0x28431880a70016 0x18c41ab87f48143 0x29c0098016814f) (w 0xeaa009c5050142 0x2c29c8245051a 0x1c3a009c6310026 0x240c15b82cd1322)) (q (w 0x188c1228631144e 0x23c200bc0130016 0x28631182e7059a 0x2c12288b91322) (w 0x141431881790a8e 0x264c05040138026 0x2860058631132a 0x4c050809d0259)))))) (q (q (q (q (q (w 0x2f40964013802e 0x1e24121878a802f 0x2863ca8516813b 0x15c402381470f09) (w 0x28631080a0814f 0x2a60bc804110ed 0x243a05ec3150d35 0x1eba05fc02b0052)) (q (w 0x252a092c7a70ee2 0x191c2e841298b52 0x92409641778bee 0x9520f2c62304d6) (w 0x124457541f58016 0x83e56d84ef09e2 0x76e13d81db04f9 0x1c22122c5510b15))) (q (q (w 0x12bc38c426f8d0a 0xa8e07082a6851b 0xa020e1c4d50385 0x184c5a242818aea) (w 0x88626f8220854b 0x1f5a153c61114a9 0x18544a942a9896e 0xaf630986a2856f)) (q (w 0x402173c5cf0739 0x137c207410181ba 0x34e2b280d2860f 0x26aa147c315051d) (w 0xc0406643098602 0xc063108942819b 0x1f7a17ec60f05f9 0x17e41dd432d8a9e)))) (q (q (q (w 0xe3e2e089ea86a7 0x7421cec61312fd 0x60446b41d193fe 0x22c10180728757) (w 0x155c41440738122 0x11cc096408b8fee 0x20a42a688228123 0x1ed42ab87be8407)) (q (w 0x104448837c8777 0x2b40018549025a 0x103e07880a501e6 0x18a454a442980c6) (w 0x1554282854901b2 0x1e5a21fc003048a 0xc6c41e44738ad2 0xbac21f834d06ea))) (q (q (w 0x9142078059025a 0x20a2175c0030852 0x2b4491434d8aa2 0x10dc50b838286eb) (w 0x1040534383886a 0x29e2828b090e9e 0x29c1fa833310b1 0x2c2c389b10e0a)) (q (w 0xc175844f0a92 0x52400b8298881f 0x8d411b84a30c46 0x5bc5aa89b10b0e) (w 0x103c2a1815302ea 0x141431480a707ea 0x2c2c389b10e0a 0xbac0018549089e))))) (q (q (q (q (w 0x287438385e2802f 0x1ed4009879e814f 0x1e04009877e8533 0x1962009c2990ada) (w 0x1ff214cc63708de 0x28b40c542eb8486 0xa5c14a827a881f 0x14142b7886a8853)) (q (w 0xedc3ff443f8c5e 0x192237c80b0486 0x4645734065874e 0x166450943a787f2) (w 0x196432a842903aa 0x1e5c1db878889af 0x13dc1d984fa89e3 0x15640ae88428a33))) (q (q (w 0x14b630688c48a53 0x1e1457a81d9008d 0x9cc3be87250246 0x1df43a9834c808f) (w 0x14c10141238a92 0x15240918147008e 0x11c37b834c808f 0x206a023c5490efa)) (q (w 0x11c3e2801715aa 0x11e00184730006 0x2fa029c13505a5 0x1543924027804e) (w 0x37c06d8724817f 0x48c33f883e8247 0x189406280ed15ae 0x204409180ec818b)))) (q (q (w 0x3040628805008e 0x105420b8270818b 0x2afa091c43b086e 0x1534524420381be) (w 0x13342a2434d8c12 0x105632c85d51312 0x1e62239c3f91471 0xb84506829704f6)) (w 0x133408684c70caa 0x13cc276810f03a2 0x20ac79b082a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,17614035657403322253988199937570127876),(3,981897982156128310),(4,140752589652175),(5,163),(7,42540427780247549262988569820449505300),(8,119860593524871),(9,69823915592342885311627316),(10,119860593524883),(11,15100207189),(19,47832446869511),(22,391858251249393671),(30,13825794191),(31,98967389003828),(33,7181353014),(35,138546787311701),(37,4612208489316181753876),(40,257522661221307970811783872528),(41,123615100264526885496700934),(45,1153045214564614196),(50,563017031415865413),(51,990895283725566097),(54,2150158273491089243907087965470759),(55,810716109023395892),(56,110512260677684),(57,7674773355910401163398),(59,31435023117832311015792677),(60,4058752127206894788649),(61,3837138962656239214599),(63,33247747683392912806502438),(64,135802303979668),(65,1126035159524434015),(66,3837314620635906121735),(67,51682885550135),(69,1135033563357347945),(70,936845491127328910),(71,67707446857794294348103816),(72,1040457421494231186),(75,3910984495093021786156),(76,981897982156013608),(77,815232904803950684),(78,1139528367697362984),(79,1491011),(80,71335183677961896652873934),(81,1139536614907412668),(82,1204360),(83,20273079947803985136043448682431397938),(84,127006949171335),(85,118211795648564),(89,9076843046385531273315),(92,14429888659),(94,3984965149814021595209),(95,1134987380178100348),(98,16912916604),(99,2150158273188931589491075288940550),(102,1787980734951661572),(103,121510062096436),(105,454916893577650181),(122,309520072655088045033636872236),(123,9224227824150620029075),(124,1126021967399051411),(125,6936813526467566780556),(127,67),(128,14429905031),(131,563013730800607305),(136,2150158270771006118244576951386156),(138,17181311138),(139,68726255165485),(141,7379508330749369942033),(142,222108194734179),(143,218259904036963),(144,224307217989731),(145,287234129043011769866463117318),(146,9298185932827278213172),(148,1153060607593390253),(149,140750106345637),(150,1196166),(158,140752589553871),(159,10773132750418941878276),(160,10773348923201055662084),(161,10773389486384832880644),(166,98967590600869),(167,382836208453361669),(168,125356406571173),(171,15369412786),(175,463926292795170823),(178,262460819745340580137078677510),(179,1182078345683406479799258878105598260983160838),(180,727940178934492593807220351012),(181,4280086022948034895910),(182,810740852531888180),(187,9261310487120881983650),(189,3394583752918373408805),(190,14647097636781151133702),(191,33551602663459632861003820),(203,981897982156111924),(204,463901001410486280),(205,4280113054993776877613),(211,15100879010),(212,16980492471),(213,15101255888),(214,16979927202),(215,110620697459888932457660457),(216,8264961052936457666613),(217,4575269945379467411500),(219,67625804152854),(221,309517654655852341341196984373),(222,53332488675401),(223,1040449725516660871),(224,7933036810931673301127),(225,16980386011),(226,57180980633648),(227,102266259734690),(231,140752388079727),(232,309522188570411268616669863988),(233,57179973722149),(235,100616589443112),(237,88859811125191751070040070),(238,1008905278953545780),(239,103915929796773),(242,1031427680908771462),(243,1067478470777864340),(247,436899747497435209),(250,1564844),(252,139101711269940),(254,68726725247027),(255,139103590408354),(256,9445872510600199241890),(257,14430052487),(259,8449514108801221148808),(260,105014636109975),(262,113262516625542),(263,20771337609746077662833545067477958688),(264,16040190086),(265,14430150791),(267,4612208489865736052791),(270,563003285574426644),(272,140751918473423),(276,102266460979345),(281,122602056810569),(285,1013413282399404180),(288,2072759),(289,16979255381),(290,15436415081),(297,9003042556542897201189),(298,12819202210),(299,819754094066827287),(301,32988905898004),(304,147019596890412735428237780022402501648450),(305,463904850171043881),(306,16979877940),(307,103366241058964),(308,118210252169382),(310,53332488618063),(311,16980238519),(312,262470492295739760873408970758),(315,33249297426088228964261943),(320,1040457422299799721),(321,74357129229051205103542439),(322,8412706192895818137748),(323,104465886920854),(324,1071978769857044646),(325,124807321936022),(326,1139534415615606868),(327,3837377681477190885412),(332,563013731471810620),(333,1139536064949289014),(334,4280135550448905371693),(335,9076870063034956439702),(336,309521886080652391837457596442),(337,12282159190),(338,68726724976693),(339,68726725238869),(340,139104597319842),(341,3837386691972967055367),(345,468425493705203782),(346,36876517584269137997635621),(347,3984965150914137202761),(348,9445872502353861918882),(349,73753035317191154599526564),(350,562979093835259945),(351,117110606307506),(352,468430992672481327),(356,959365686676734004),(358,103915996954786),(359,1153060604975915181),(360,963863238788849750),(361,1842008532686258180),(365,76171329691790631067287748),(366,60480052568102),(368,37782953658532082238308398),(371,4612240018362937671741),(373,1139536064278200407),(374,12282151059),(382,4612140932571314167849),(384,70126147137343280272277672),(385,25389397751446952978038790),(386,30226798351064124178899015),(387,1153052360920654022),(388,14647138180724011745284),(389,1002763471676183598563062243394),(390,563003284903239712),(392,70126147105811484737077396),(395,563009333828001883),(396,932341889620869256),(397,123709890871443),(398,98965174403124),(399,11953868503918762827780),(400,6571787943898795526732278374400004),(401,11953940565911115702276),(402,123709957767220),(406,35062759942494163139207209),(407,8117526774614976856212),(408,70126110207823587592184006),(417,262474421489161483201370275844),(418,563009333223923732),(419,12027736546106405347334),(420,807168341448901064183173947460),(422,59380540940356),(424,123709488005172),(425,5192923323600253524790751226568840),(428,963883583378350214),(429,74357424408493128867758280),(430,1031445275242807497),(431,1035950524204638342),(434,12685000866),(436,468412297619251205),(441,8707894637619850805385),(442,13490266133),(443,15101239492),(447,15089860038491833032708),(449,20771540441269150579615138970130284616),(450,2109623162728739484342333489594372),(451,105015844151461),(452,15053020595190753755202),(454,68726255222835),(455,802222928410557927520064815153),(456,563009333559468052),(457,170158797070203461017491916287379673071620),(459,11953940565911451246596),(460,1098998719897550996),(461,3726625148993387438100),(462,2535571091334512887541831674511366),(464,91301835343189238699085421358885380340879785040617478),(465,3136216737647807332357),(467,6510272529),(469,9003042489464432959505),(470,797212457570738214),(471,9335178527112857051298),(475,2072789),(477,1035937877672665142),(478,116561655931021),(480,2150187981331801415933833607741446),(482,468430991934496847),(483,17614035719307276279697861985073176582),(487,2150183028967181355598220370452484),(491,9445872502353526644898),(493,1099002018432041108),(495,131407076188334),(496,527425328294674895945791086644),(506,109963377451062),(509,2535563671855448907461402672087084),(516,8302039249149591191604),(517,139103321882676),(518,1745046),(519,31434100677034289236590628),(521,140749300940962),(522,255922251124464495446799508622311422328878),(529,14698602694),(531,17614360195764928077432756408097587204),(532,33539064520726),(536,14295408692),(541,50583239688212),(543,1040457422434017446),(544,8302016732799110881332),(545,118209580818484),(546,120960574849172),(548,54168109884108101851208680145387290665),(549,968374537279430708),(550,963886880570277940),(559,8302030245798761365556),(562,122060220711062),(564,104465417224354),(565,1139548159779504309),(567,139103657705574),(568,53332421533776),(569,6510313489),(570,262473513614020486333089488900),(571,2150098842696874520912291057254404),(572,486432745120440361),(573,9445840977706360725710),(574,2150098843603716459575852614696964),(575,8412526014272146997300),(576,1139536614236217506),(577,1139536614235996212),(578,77380587615827538769444968),(579,37783211976012154614128660),(580,10000318548),(581,8486470663287281696936),(585,4575269945379467411493),(589,968388281174327348),(590,262472305979671137239970709570),(591,15100993698),(593,109963243233332),(606,102266461036706),(608,936859236700815495),(617,127008023060627),(619,170161456540426936819285972956510392057878),(624,123160269340877),(632,92367298920488),(634,1040453574143320214),(636,16980541660),(641,33551491928950896100589612),(644,1153060609338237118),(650,1076464776828543126),(652,140752589668557),(653,1062977070777794724),(656,633901772789443812001715757097),(658,9224444015624163000482),(659,1153045213960839369),(660,463909248217456662),(662,32989040255012),(663,4501446953483360460853),(667,51682885427219),(672,47832447229990),(681,56631426146377),(682,15302197353),(703,68725584339004),(706,58830784634918),(707,13423149161),(710,5963285945831363350983996258435077),(711,122060220809399),(720,139103724609698),(722,125359358812256),(730,1648378493358686254),(733,1035937877538447412),(734,131407076245678),(744,70126220951326327857029282),(746,68726725247036),(797,98967321649204),(798,66498778860209895488528425),(801,1153060609606852813),(805,6912925781),(808,170158797759864815615706548080821821030404),(813,8707894644217054830756),(815,1044962122311327951),(816,1107986125593673863),(818,563013732343971899),(820,1153060608667254972),(822,56631627399206),(828,15436906601),(830,9298185943824139460677),(837,1751936540138848260),(838,12752126013),(839,122601385541687),(840,1787965337157812228),(841,1744919),(842,1751958533056086060),(843,1823994134176776196),(845,3984965149814021595204),(846,4058770141607484596265),(848,436889300727308295),(850,122608030015634),(852,32039670540121858879045636),(855,30225949719762040749342724),(856,3800484189480675614761),(857,68727664451629),(858,563007134804508708),(860,3252517),(861,3285285),(863,563003285440069692),(864,3252519),(866,563000534513369133),(868,14352044320389790793794),(869,1783483730447679532),(871,1819512527466643500),(872,1842030525603495980),(875,14942340130748496445506),(876,2150187986168168849249794175631432),(877,68727664771132),(878,3837377684775725768740),(879,168797668373308219157782227330172413165574),(880,454910297112125460),(881,17614096554155175573891340048665821190),(882,9445872513900344877244),(884,3252549),(885,3285317),(886,3318085),(887,140752589545673),(888,378315014492176388),(889,3252551),(890,53332488618047),(892,14610298737421724516418),(893,1031427681311695017),(894,3984965149812410720297),(896,126455917649972),(897,126458870440032),(898,15436677225),(901,633901768398830479986183807017),(902,1139544861647274146),(906,92368775725096),(909,125354124558436),(915,117657543163990),(918,123155101302880),(919,83019638169685),(924,463926290647785513),(925,98965845491764),(931,1783483730447704105),(938,522450546083667988),(939,37782953658532082641051652),(941,454892702778335252),(942,423386197420032007),(948,9445872502903752286414),(950,1153060607928934588),(952,68726255534148),(954,3984965149811403989012),(957,563007134804615245),(974,68725181653069),(982,140750240579633),(985,14315123807345938309124),(995,13490266262),(996,563007134804353069),(998,3837377668281373466665),(1000,19275956037725488262696618093675855876),(1002,108314177585303),(1004,563005482785480745),(1005,51683154124822),(1006,47832917008434),(1008,68727664844860),(1010,98967322140813),(1011,378313914779222020),(1025,3099323250600973582342),(1031,722988418703555085364703068164),(1036,279253417023889449),(1039,8412237773999182356521),(1040,1008923424519667808),(1042,391843407506776071),(1046,468418345805676589),(1047,463922444504809545),(1048,454896551404675113),(1049,126456051867702),(1050,144296673138186089538664762078392423350311),(1051,95118830026900),(1053,463901001746030614),(1054,15101296848),(1057,3837386676579804168214),(1058,463922444504735766),(1060,67624126308374),(1061,51682885394454),(1062,34088551882774),(1063,47832917008437),(1064,139104060448981),(1066,122060220809366),(1067,423386197419933718),(1071,7379454290852376666167),(1072,16980345013),(1073,15101313244),(1075,36876517642827479434977330),(1076,73753182891143743537709225),(1078,1040449725517078678),(1079,30240126828564),(1081,32989040254996),(1083,12282282134),(1084,7268503610982702424105),(1085,4280099542543949438981),(1086,116561051746388),(1087,30240126607365),(1088,117111747322004),(1089,262470492037476332793191841836),(1090,968384434159239314),(1094,104465887019158),(1095,463918594066391081),(1097,10067533960),(1098,454893802491289620),(1099,139104194715838),(1100,1153060607929000143),(1102,9999908916),(1103,1044947826982305928),(1104,9445872501804106219541),(1106,4280113056093489889316),(1107,463021614547717266309927780396),(1109,981901280825409620),(1110,28412966872745217745797124),(1112,140752588611665),(1113,123314344747336099095494722),(1115,110510986133649),(1118,1153060609338491102),(1120,7383104136294711827751480903393321),(1121,468430992874070095),(1122,522450545815232548),(1123,11990861078954968186946),(1124,37783211994028203464687652),(1126,5497616179906585468969),(1127,34088551882790),(1128,75566866777478066511241399),(1129,14765695172),(1130,454892702644117542),(1132,743157713747722260),(1133,3726683695789549985833),(1134,1026920778988101686),(1135,53332488560672),(1136,138000387637410),(1137,6510329873),(1139,1026930674592751688),(1140,1463706163987136516),(1143,436889300727308296),(1145,468427692459999300),(1147,4612172464368527114300),(1149,9445872501804106219668),(1150,454907547729051716),(1151,454910296977907782),(1152,382843355278901268),(1154,109960827248721),(1155,1031441426616492201),(1157,1153060609338491070),(1158,30240126844950),(1160,68727664844892),(1162,75566940623001156706558099),(1163,9933226007),(1164,14647106643980540108804),(1165,802216581217963559589350285382),(1167,9127493684),(1169,13490266260),(1170,752158319288533062),(1172,9298167940976408625307),(1174,495453140528291910),(1175,4058752127208035762198),(1177,58830852202569),(1178,69823804902881143901438114),(1180,743175859917463602),(1181,563017030140862524),(1186,495449290224042025),(1187,563010433339228201),(1190,3837386689776091471910),(1191,139102583685172),(1194,140754468692149),(1196,1153060607928934601),(1197,125908377215123),(1198,9076870067985173766183),(1199,9076838540034976899143),(1200,609136927596228781012104896583),(1201,9335034403677772824780),(1204,468414497984487432),(1205,8781690632659889864870),(1206,1153060606586691772),(1208,936859236700323909),(1209,12282380454),(1210,16913170549),(1211,463918595878494230),(1213,16980386007),(1214,14228553845),(1216,64380760693730304969900069),(1218,810723254305456144),(1219,1139528367697477686),(1220,4612240021110173220910),(1221,33539064520742),(1222,59378527240209),(1223,4058752127208035786790),(1228,140750240465058),(1230,40545916528959928319303275651009159238),(1231,12282405014),(1232,792725353370058887),(1233,67705159056165602192859184),(1234,139103254085719),(1235,15302557813),(1236,8486403092793753395252),(1238,14942340133497879494722),(1239,125356406022196),(1240,15302459497),(1241,125358553505876),(1245,51682885673015),(1246,100617394774068),(1249,16980476124),(1250,14315051745353585434628),(1251,4612172464368527310884),(1252,468427692459982856),(1253,53332018831392),(1255,2150190453584585897409895756611588),(1256,1153060609338359998),(1257,139103321890992),(1258,15053020599039849799746),(1259,54432000286740),(1260,53332421550112),(1261,1044928033423761544),(1263,468396903785209861),(1265,1040453574143000726),(1266,123314344747335549339582496),(1267,522470889196527684),(1270,47832447107091),(1271,3837386691973973729321),(1273,118211594543305),(1274,1108007568553951255),(1276,139104731513022),(1277,81917643251765),(1279,7181500496),(1281,522468140014272531),(1286,12617965744),(1287,4612154448320481894436),(1288,53331683303456),(1290,468400752277233669),(1291,68727262240860),(1293,1126030763626258622),(1295,139104597409980),(1296,35062833733974056664997893),(1298,25390246441303524251942918),(1304,9076870068535266394247),(1305,563013731270139949),(1307,37783211994028203464949828),(1309,468430992672219143),(1310,468430992873758767),(1312,1745077),(1313,3837386691975785865248),(1315,105007051849766),(1319,140754468831413),(1320,4280113054993441464356),(1325,3837359659931050491912),(1326,36876517584275186922176533),(1327,59380607868999),(1338,981902380337037398),(1339,968389382095954055),(1342,9076798001593164415123),(1344,110620697459888932323196974),(1345,563007134804607024),(1347,563006585048571945),(1349,9297978721614351212598),(1350,4612154448320481894468),(1351,76472675621901303900979272),(1357,47834460635158),(1358,110620808023233943598080039),(1361,1071984270166999238),(1362,53331616145440),(1363,463904850171019311),(1366,53332622778385),(1368,563013729055580196),(1370,905315893877219368),(1371,1139534412930891924),(1374,14429905044),(1376,1212439),(1378,53332153090070),(1380,139104731644094),(1383,486445940870610961),(1384,950370033166598281),(1385,15089819494550180372486),(1386,53332153114679),(1387,1212551),(1390,53332622934033),(1391,53332488675408),(1394,53332622934089),(1396,9003074085041173471396),(1398,486445940870815792),(1401,6087988553658181394524),(1404,522476937315917860),(1406,10597091255186772397815503801025967503148503646252),(1408,252559716987521837668862312452),(1416,1044962122311262409),(1417,8412679160296561352741),(1419,4280086022948169146423),(1421,1153052361591742654),(1425,53332153016352),(1427,234199826416320516),(1428,110512261218452),(1429,792726454156722215),(1432,1031441426750709908),(1433,74357498236005667703169159),(1435,563013732344258651),(1436,12282380438),(1437,1031445275242733716),(1439,1098995421161300116),(1444,562982942461566996),(1448,495453140125556784),(1451,1008926177124515936),(1452,125906632220841),(1458,9261373532570748764310),(1462,563003286044188745),(1463,122060220301447),(1464,118211661512887),(1470,119687567288493311217205314),(1471,60480119504941),(1472,109408320004134),(1475,262474118076930293647676858374),(1476,4612235521360984342605),(1478,1393962651979258630728558080276634832304717868),(1485,51682885427238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2518309 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20e27680830b95 0x1e7c4c282030639 0x17741878124863b 0x227436c88d31676) (w 0x1ebc3d5848d0922 0xfcc3cf83eb07e2 0x176431b86d8824b 0xfc41f581250caa)) (q (w 0x181c3d585cd07e6 0xd72092c0030f5e 0x33c2028197083e 0xca402f837b07fe) (w 0x151644e899c87ff 0x1eba192c3250f49 0x2ac3d0454d8482 0x1596055894e8a9f))) (q (q (w 0x270a205c40b0f5d 0x1e7c18a843b091a 0x2ca2bbc59103f2 0x6143d485130c5e) (w 0x9f22c0c15302ba 0xc5428985df164e 0x5ac28184488a27 0xf3437c86a90de6)) (q (w 0x144c0c4850b128a 0x1eac2ca85970aee 0x34c4f3844f0f36 0x23f419985810092) (w 0x102c3d289c907e6 0x15343cc879f062a 0x7e42be8609129e 0x157c0c085070f5e)))) (q (q (q (w 0x1a6c15b826081a7 0x1eac20587a501a6 0xc544a7844f0f36 0x1ebc0fc879f0abe) (w 0x34e3d7894f0a9e 0xb9c0b5c6c91389 0x24442ea81390c6e 0x9862c9855f138e)) (q (w 0x130c19283f309ca 0x34c3bd879b0f56 0xd8c22b42b78abe 0x175413085d905ce) (w 0x1dec00185931222 0x123441e42618abe 0xadc09287a504c2 0x251c2e683c907ca))) (q (q (w 0x1eac2278003089a 0x164c324855f0f36 0x125c24d412581a6 0x4943d180ab0f42) (w 0x26144b8426181a6 0xd3c24d83f90d36 0x157c13080bd0f3e 0x1e8406987a90b26)) (q (w 0xf9409287a30156 0x34c2c9855f0b9a 0x10ac1a8844c824b 0x125c07a42618abe) (w 0x183c3d582610f4a 0x87c10c80d30b26 0x246413e40f5824a 0xab450687470f32))))) (q (q (q (q (w 0x175409c81830c72 0x1eac4e3891103fa 0x8542c9855f0f36 0x1e8405587a3024a) (w 0x14420fec0d301ea 0x175c327850f1302 0x164c3d0860f0abe 0x3d406981fd113a)) (q (w 0x28343ee879883fb 0xab404b8295052e 0x8543d581fd0fc2 0x1e8c092821f0432) (w 0x34c07a87a10156 0x218c26a8440812f 0x234c3d040f5907a 0x3d43d28125892e))) (q (q (w 0x164c1a6830f091a 0x251a07ac0d3012e 0xdf20fec5930d3a 0x1e7c4c281831702) (w 0x140c3bd83130b9a 0x3d448886370c72 0x15e42af879b00ea 0xc3c28385230302)) (q (w 0x164c57c8133069a 0x34c04b81fd0c1e 0xd4401c835e80eb 0x1e7c19283790702) (w 0x17343d283e507ee 0x1d439a8223159e 0x141c2bc834d061e 0x34c2c9855f0302)))) (q (q (q (w 0x49201cc0970a46 0x1040964075891a 0x275204bc0f1014a 0x296a069c593062e) (w 0x5e439d40f5866a 0x26f40b98876824b 0x4cc01c877e8267 0x71c47088d083fb)) (q (w 0x145c1df82da843f 0x113431083290602 0x15bc130c94f0c76 0x7f43d385050266) (w 0x1b8c2678456852f 0xc3c0498085078e 0xe2c1e182db0e76 0x14fc199817906b2))) (q (q (w 0x18c43cd87ab1546 0x113431085050efe 0x253c09982730026 0xa2215bc7a30f3e) (w 0x1e9c15b853907ba 0xd6215bc29703fa 0x2a614b82b70152 0x5e44de82ed0e75)) (q (w 0x141431880a90a8e 0x282054c1fd0f4e 0x245432281970b4e 0x18c40bc85350e76) (w 0x21dc2db86210a0a 0x18842828751043e 0x4cc1398013089a 0x2a42dc81fd0f4e)))))) (q (q (q (q (q (w 0xa42050c9bd052e 0x2843008421024a 0x4c2268631137a 0x9cc0fe87a7052e) (w 0x14ec34040138266 0x93409240a188da 0x4c2258b3910ee 0x2a644e81028027)) (q (w 0x14ca009c2e30025 0x1162092c1eb03e2 0x113c22684cb0d26 0x41415089ce8267) (w 0x117433684ed0216 0xe841a183c51486 0x17842ec84190836 0x16742cf81390266))) (q (q (w 0x14040af834d114a 0x1eac18783290f4e 0x1ebc30384cb0f36 0x1ea42ac844d129e) (w 0x1952082c44f0026 0x4ce24c84ed074a 0x13bc08c8985123d 0xd8408280750996)) (q (w 0xc227894f0f5e 0x1d600987a90ab2 0x2534064815310ed 0x1d43cf8105908a) (w 0x132c00987a90ab2 0x1e7c2dd810480eb 0x2ca2082c0130f52 0x154422641398592)))) (q (q (q (w 0x10ac038415f889e 0x1d43bf810502be 0x4e26580130f52 0x46a03ac8930e75) (w 0x9cc3d7806f03f2 0x1bc24b847280df 0x4c3d180ab0f42 0xb8c5b8858e80df)) (q (w 0x4c3d184c3020b 0x13b41f9831c8237 0x2ac3d0849700de 0x153408d80130f46) (w 0x1e943a8849e8027 0x12440740138026 0x1e6c35c869102b6 0x2792024c0130f32))) (q (q (w 0xb6414a86d1021e 0x1eac32c865503aa 0x125c00987990f36 0x1be3cf81f90f5e) (w 0xe0c01083cf0389 0x18dc31c8437086a 0x170c20a411b8bb2 0x125c3bf82150432)) (q (w 0x1d5a0afc1f90f5e 0x172c274836913b2 0x196415684cd02be 0x1eac01c811b0caa) (w 0x1e7c0fc87af092e 0x1ea20afc77f0c76 0x1e640a9815d087e 0x16fc03d41978026))))) (q (q (q (q (w 0x10d4010815f0d5e 0x9fc2f0823f086e 0x46c32a806f04f2 0x4c31d87990f56) (w 0x65c0fc87af092e 0x1dfc01c87a70f3e 0x19540e885d480df 0x1ee24b879d0b32)) (q (w 0xa9c32a85d90705 0x1b2437683208237 0x6c0a186b70d7a 0x46c2e1818f0316) (w 0x1ec03784ed07d6 0x7e43d78497032e 0x1e9c3cd87ab0f3e 0x1be3bf863b0072))) (q (q (w 0xfcc24b84c709d9 0x43442484d680f7 0x1e643cd87ab0dea 0x133427684f30026) (w 0xfcc24b84ed00f6 0x46e2cd847880f7 0x1bc241807b0f5d 0x18ec01c844d0f4e)) (q (w 0x1dfc3d287a112fa 0x246c19d85b480df 0x2df436b86e90e3a 0x262a03dc4c9098a) (w 0x1b5c332871d153a 0xcd42a241439106 0x13b424684910286 0x17342e281f100f6)))) (q (q (q (w 0x181c215879b0f56 0xfcc08d87a70c42 0x23a203dc0130f32 0x246c013804d0a6e) (w 0x9e19a80f50992 0x147c3f281df0151 0x26a44e48505061e 0x1ba4024891b009a)) (q (w 0x13b424684910df2 0xd843d387ab0a6e 0x1e643bf83f3004e 0x9fa024c79b0026) (w 0x8640aa8b5103f6 0xc1422a821705c2 0x2df4374891b08a2 0x16440138049098a))) (q (q (w 0x10ac3cd87ab00f6 0x4c3bf87990c0e 0x9e1f987a70c42 0xfcc013849915bd) (w 0x14a2013c0ab0f46 0x1414130404981aa 0xccc1f0407b8ade 0xd7459889ef019e)) (q (w 0x1dfc3cc85fd09fe 0x62a054c3290026 0xfe411185cd04a6 0xffc19980488287) (w 0x57405481430e6a 0x1e7c194807b0f52 0x1e643d38621004e 0x2ac3d180130efe))))))) (q (q (q (q (q (q (w 0x1dfc3d2806f0072 0x1bc2b287af0c76 0xfac26484ec804f 0x11407a40398f4a) (w 0xcd422e80c901d2 0x2274491879f0946 0x1ebc0138039092e 0x1e94264844f129e)) (q (w 0x1c4591879e8073 0x1ebc3d28497004e 0x76a024c44f129e 0x1b0c01381811096) (w 0x139c00987990dae 0x1e9424884990092 0x1eac227894f0f5e 0x95a037c79b0072))) (q (q (w 0xcf419d806f0026 0xdbc00e837e80df 0x159c037845d06d6 0x12641c480130f32) (w 0x113c4a787af0922 0x139c01c879b0f56 0xe63d2804909d6 0x227401389230f3d)) (q (w 0x253c3d787a5092e 0x1e9201cc039089e 0x1e82024c039037a 0x1e644d782811376) (w 0x1243cf80270026 0x176423f406f83ba 0x1bc22684590502 0x4c3cc81dd01aa)))) (q (q (q (w 0x113c4a787af004e 0xe6024879f0072 0x113409c80a501cd 0x1e7c03180390e02) (w 0x4c227803f0092 0x46418e4013804e 0x13bc00987a30f4a 0x7e43d7849706c2)) (q (w 0x1e8c05587a10f4a 0x125c0b640398026 0x9c3a883f309da 0x1e9401c879f0f42) (w 0xe600987a30156 0x4c3d184430f8d 0x237c3cf4049804e 0x6b43d784970092))) (q (q (w 0x1e8401387a50ea2 0x1be00987a30156 0x1c044d784d30121 0x4c3d180270946) (w 0x1e8c221807480e3 0x1d6013803f0026 0x110c39d833314f9 0xfc03a804506de)) (q (w 0x9c03880490f3e 0x4c3d184c30c56 0x1e9401c806f09d2 0x218c00484088027) (w 0x11141d880130d0e 0x4c3d180170f42 0x1e8c00b889d019e 0x9e009883d0026))))) (q (q (q (q (w 0x9c22f84db0649 0x1e8c00b87a109c6 0x136402d40278026 0x4c3438013004e) (w 0x9e1ca847a8027 0xdf41da83d514e9 0x1884483857510d2 0x55420740398652)) (q (w 0x70c3778962807f 0x29d202dc9590093 0x13f400483b50386 0x12602484af10a2) (w 0x1241c584b3151d 0x4a024c80706c2 0x2d64009406f859a 0xaac065869680e3))) (q (q (w 0x1af434a823d04f6 0x72c011813f0d6e 0x1d628085110a1e 0x29d203dc2c50025) (w 0x19ea048c4d509b6 0xbaa054c6290c8a 0x130c5b640ab876e 0xdac4af85ca819f)) (q (w 0x3d605d812c81cf 0x6fa09cc5930df9 0x8fc23b413f81be 0x204402388048287) (w 0x9e26e802682bf 0x191426e80f91109 0xabc31c86da81f3 0x65e25884f682db)))) (q (q (q (w 0x9ec21481f30925 0x123417e41bd84fa 0x194c43c8444837f 0x9435741c3891a) (w 0x105c1d480230a1a 0x12c1a2843b025a 0x183405680b710de 0x13040964025892e)) (q (w 0x109a025c4d3069e 0x8dc426827d03e6 0x3ac02c812c8397 0x75605b812c83a3) (w 0x2e40edc2030259 0x77e56b812c83bb 0x4b20f5c063040d 0x109424541f9849a))) (q (q (w 0x1f1c096824d09a6 0x4b20fec0e10406 0xd4143420381b2 0x3ec07e4035806e) (w 0xa944414037858e 0x81e00187fa81f7 0x202210fc9a5100d 0x4c40c640ab8156)) (q (w 0x2a626a80a8831b 0x1f54096824d1119 0x2b40e1423d8016 0x70e09b89c70eea) (w 0x8fe2db8355060d 0x1272129c40709f9 0x6fc31e425794a2 0x3b456b8202837f)))))) (q (q (q (q (q (w 0x1ad4032831e84c3 0x164c30788c88523 0xa5e556873e852b 0xa8625584bf1155) (w 0x876121821d008d 0x1f6a153c92901f9 0x183c51b42ab898a 0xcf422e42b78b26)) (q (w 0x1acc07d42c581ae 0x121c21781ba81f7 0x6ee2ae8593056e 0x9fa15bc0df0259) (w 0x9cc04f827b0286 0x9fe2db8b1a8287 0x278a164c19b15f9 0xac41c942cd856e))) (q (q (w 0x97416dc273013e 0xb3406d89e285cf 0x30405c81de859b 0x2bc05882da8173) (w 0xbae20f839883bf 0x164c47b89810529 0x46008812c85fb 0xc0625a831b094a)) (q (w 0x22f2008c0150021 0x21ea182c5b709be 0xc1e13d81430bbe 0xc4e25584bf0021) (w 0x1c3425384b90021 0x4211fc00b047e 0xb9c13e431b8806 0x1eca173c613046e)))) (q (q (q (w 0x1354008431d8d92 0x94c27b8009063f 0xac414e865684a7 0x10cc2ea429d8c26) (w 0xe3430988f704be 0xb0c00943218b26 0xc9611083008587 0xd0e2c985991235)) (q (w 0x21321a2c21516a1 0x1d42e3434d93ea 0x22f428085af0582 0x1e4412282d50f1e) (w 0xc1428483d709be 0x25542c884bf0132 0x1e0c1288a4f10c2 0x182c342874d0f26))) (q (q (w 0xedc04e862b0f12 0x1ccc117808c80eb 0x22f423983e307b2 0x26428484df04aa) (w 0x1d3424684bf0956 0xedc04e862b0d0a 0x27e416a834c811b 0x7d4242422f8c56)) (q (w 0x137c26e80990252 0x274315855b045e 0x17ac1db80750026 0xb2c34286690b22) (w 0x23427c861b0f1e 0x23619b83d280eb 0x13cc37a810d1099 0xfcc094c4ed013b))))) (q (q (q (q (w 0x36c38a422f8f0e 0x10740618b6f10aa 0x17c01280f2848b 0x11cc399822f06c2) (w 0x1e5c1228789092e 0x43413d422f80ea 0x13b427986f5046a 0x1e1c3c783f302ae)) (q (w 0x4c0ee80c10136 0x9143c48497045e 0x74204dc0750f2e 0x4c00680df004a) (w 0x1a40ee805f00e6 0xf941f987330f0e 0x3624b84ed08e6 0x188415682fd0f1d))) (q (q (w 0x220459f832f0b0e 0x1e2420e80c30976 0x137c26e8099001a 0x1d43cb809b0986) (w 0x1e1c42f8166801b 0x220a04dc7930f06 0x164c17e819b14be 0x30c598878f0aaa)) (q (w 0x26c30387930f06 0x177416b82d90266 0x215c13d85d90822 0x1d7422c82ab08ba) (w 0x132c06a87891096 0x1d43cb860715aa 0x982006c00d0f16 0x1e5c24b87890186)))) (q (q (q (w 0x2dc203ac7810482 0x1c5204dca7705c6 0x1c5204dc09b05da 0x1e0404d80e501c6) (w 0x1d411981048137 0x1d604d87870f02 0x2ce4074824d1569 0x8742c380ad0e5e)) (q (w 0x1d43c587810006 0x1e0406181d680eb 0x3600680750f12 0x343c6868709f5) (w 0x136c180883c80eb 0x1d6006878d00ea 0xec400b83770f11 0x136c26c80990f16))) (q (q (w 0x266006878d09aa 0x343c68687032d 0x13da04dc0750132 0x1e2400b878b064a) (w 0x1a1c03a80990136 0x13c2006c00d0f1a 0xfec09140758006 0x26e06080128133)) (q (w 0x3061ca84dd06b5 0x2002071c2490025 0xa82099c82b076e 0x218434286290a12) (w 0x1d8c4be89a703fe 0x25120abc003076e 0x1a1448585af0f5a 0x59e31487630b42)))))))) (q (q (q (q (q (q (q (w 0x7243fe80d5060d 0x1d8c16a825503fe 0x17741b188da8337 0x116422e85c50ffa) (w 0x3542c885a30026 0xa34008866908d6 0x16bc261821f0152 0x242c28489d102ce)) (q (w 0x168431f86290336 0x1924099844f0d0a 0x55c00183b70ec6 0x59e3b181ac82af) (w 0x19240ab8075076e 0xfbc1b840758006 0x1a1c110406580ca 0x51400941578356))) (q (q (w 0x66e1358012828b 0x4a0e8c2670025 0x188c00941d78c3e 0x876123801283bb) (w 0x4a0a4c1490025 0x9440a6414b8296 0x5461288150829b 0x4a110c99f0025)) (q (w 0x2184009422f859e 0x91614280128467 0x4a123c6fb0025 0x274c00942499482) (w 0x8ee11d801284ab 0x4a133cab70025 0xafc00940818102 0x7960f2801284d7)))) (q (q (q (w 0xc42062c0c50025 0x7ac009425184a2 0x4e05c801283d7 0x21bc065813505b5) (w 0x2e642688cf10e6 0xa162b482230321 0x12634484e30091 0x143c2ee88a10dc1)) (q (w 0x182c0558561062a 0x164402487eb0ff2 0x12625b86890cd2 0x1d9c024861b0401) (w 0x12616584b70d12 0xbd20d3c767034d 0x77c05c420183ea 0xa8604d823a83bf))) (q (q (w 0xab43b3880d03be 0x1e2c3fc804902be 0xa820efc7b9034e 0x1d9c15681df119e) (w 0x1d9c15041df8f72 0x10bc36d42a18586 0x11f40908639042e 0xaf4418815b05a6)) (q (w 0x98c43980b1015e 0xafe3058237119e 0x1f3c40681df0542 0x1fe43dc804902be) (w 0x29720efc1a70f16 0x18e456986db0242 0x9f423e815b02ba 0x2c405782bd1062))))) (q (q (q (q (w 0x2034150823710e6 0x1ee4024815f0f9e 0x69c3c587f90c16 0xb3c15682f4859f) (w 0xb3e0ef82d50d0e 0xbf617c83ad01d1 0x1a5c16b82d90d9d 0x1ee406582ce8603)) (q (w 0xc1c0a78300860f 0x9d415082bd01a2 0x69c3c581df059e 0x1fe43e7880d0f72) (w 0x96a024c04902be 0x127a058c0b10746 0x146a024c0490ece 0xdbc2f4815312c2))) (q (q (w 0xc3c09785910b96 0x26341fb83ab031e 0x88c0278969050a 0x69e0c0856706c2) (w 0x77e0c7895d06dd 0x30c12f86190ff1 0x524404425b815a 0x5262b4855b0f16)) (q (w 0x1a243b680090021 0x9d61fe831a8013 0x9140e8848d15e5 0x9141568294848b) (w 0x82434042458b26 0x2c442db857312d6 0x118c2fe85f908ca 0x27ca104c34f0c5e)))) (q (q (q (w 0x177c4f74285883a 0x186c154427984f2 0x1fa214ac7631366 0x1fe414a807500b6) (w 0x11a03ac6890ffe 0x57413c40478486 0xb540e7807884f3 0x6e401b41cf84f2)) (q (w 0x56c068827c806f 0x6ac1d9886282b7 0x37c07541ab89b2 0x201a02cc05901bf) (w 0x3ae21584970092 0x202a0dcc2a30441 0x1e2c128856f1076 0x3bc01c87b90192))) (q (q (w 0x17f420f8ad10cc2 0x2cc439385f30c02 0x201a01cc76712b6 0x3be310876707b6) (w 0x13bc1f684c70dad 0x43c572422189e6 0xbac00a83c30442 0x1f3c40686c50d9e)) (q (w 0x1084223848d167e 0x541db8810802b 0x1fac13d82d905ae 0x5607680c9046e) (w 0x543dc82a301d9 0xe456b872701de 0x204200ac2490c42 0xbec4048685048a)))))) (q (q (q (q (q (w 0x5141c3814b0292 0xb7c0fa81d1025e 0x3be560884c8073 0x204201cc03905aa) (w 0x1e2c58980b903fe 0x21bc16a8767101a 0x8ac168819c8173 0x4bc46781530172)) (q (w 0x7d416a886f016e 0xe404d8039015a 0x1bc4fd80ee8073 0xb541728039055a) (w 0x1d9c1b240398ece 0x7dc0fd88ce80df 0x262423888668173 0x16641e686d702fe))) (q (q (w 0x11ca077c59b0d9e 0x3bc1a1814981d6 0x8dc05c86cf0dda 0x166c40485cb00e2) (w 0x1f3c406898d0b26 0x1c61fc82930c0e 0x196a077c1491021 0x1fe20a4c9231272)) (q (w 0x164c404814901de 0x181c11b8acf0b22 0x2022077c7eb1022 0x1c407782471506) (w 0x12f4403874107f2 0xbc434382150462 0x204401c806f05ea 0x21ca037c767035a)))) (q (q (q (w 0x1c615682c306ea 0x13cc276810f1099 0x1fe407680eb0192 0x164c23a40ef900e) (w 0x1b6c36285d50c72 0xb44595890c821f 0x50204ac093012a 0x50634a86390fc2)) (q (w 0xce40a0813b1235 0x1aac36486bb0dd6 0x25440180b50d4e 0x10ac08784910932) (w 0x96c097801f01de 0x203411b887304ba 0xab430381810f9e 0x1c43f5880707e6))) (q (q (w 0xbc434382c31022 0x1bc0f4822705f2 0x1be01c8767035a 0x11cc0a989db0e81) (w 0x9407680c9121a 0x1fe402480eb100e 0x202403181eb0502 0x15442ad87eb1016)) (q (w 0x204403785490ace 0xdca037c767035a 0x15bc28285430b22 0x202c0978acf0c52) (w 0x6640c8874102a6 0x3cc022805f031e 0x1e2c2b48361004a 0x8542158049100e))))) (q (q (q (q (w 0xabc26382e080e3 0x17340e289891276 0x25141f980b909da 0x1f3c10a80710fd6) (w 0x1bc3c580eb0ad2 0x1c62158049100e 0x7a44c483eb0de9 0xd9449d85d5057e)) (q (w 0x201c03882f1055a 0x203421580eb0092 0x1e2c01c87cf0ece 0x2e42e5407180de) (w 0x272204ac5690432 0x30c00a40b58646 0x5640480710ff2 0x8541488aed100d))) (q (q (w 0xbc407586ed0d0e 0x271c36785d705ea 0x2ac428882ad1442 0x1f643ad8593007e) (w 0x15a415e8015026e 0x1bc3c58039101a 0xbf200ac2370c1a 0x574056890d0192)) (q (w 0xab42d0880b10e6 0x54408868505ea 0x1e2c01c87670ad2 0x87449a401580de) (w 0x77428280410336 0x914404404183ca 0x574074880b0082 0x6440c5804502a6)))) (q (q (q (w 0x85409781d91022 0xbd417881d10d0a 0x1e2c3b385690072 0x1bc00a809b0586) (w 0xe652f891a802b 0x3ca020c0c31661 0x256c005843d15a2 0x106020832911a6)) (q (w 0x115a037c6070ca9 0x13242d88341125a 0xae01582d280e3 0x10e2075c62115d1) (w 0xfa42e240ef8822 0x15602a80de821f 0xbe467802f1099 0x37e1de83b9054d))) (q (q (w 0x48e30c817d0245 0x12209dc17b051d 0x16a0a0c42b0486 0x16e4bd83b70d12) (w 0x59a0a4c6891131 0x320a5c97b0282 0x155c347814b039e 0x1243f480750676)) (q (w 0x16c344897b0282 0x1904004405b8292 0x26344861d0cce 0x3419680a30155) (w 0x2440080750296 0x25ec0a0828d0c1a 0x21f2004c2cb00b6 0x99c17a822f0862))))))) (q (q (q (q (q (q (w 0x25ec0a0826504aa 0x26004807b0d12 0xaa02dc2d7109d 0x661b8836b0032) (w 0x3da015c8e10105 0x7d42e88177049e 0x20e54587b680eb 0xa051c2a50d9d)) (q (w 0x2ae3dc87b707ea 0x1ee206fc0df0205 0x1ee207bc0090482 0x5061208103802a) (w 0x52600a81b90f71 0x66a0a5c1a50019 0x287a0b3c1d700f6 0x75c03d8233077e))) (q (q (w 0x17a42ff819a80f7 0x4e009814882ef 0x5262f385fb0335 0x144406485dd1589) (w 0x4bc2ad859301da 0x2ccc38d417b8026 0x26c42aa814500ea 0x1ff400185490cf2)) (q (w 0x5ec1034075824e 0x20403a80130ab6 0x744093823b02ee 0x18140b380c504d6) (w 0x1d6009819b03ba 0x3f441b822900d5 0x19c427086a505e2 0xda035c12b024e)))) (q (q (q (w 0x1ac34081f503c2 0x5240408013089e 0x8740e881270476 0x1cda009c07501c6) (w 0xbc201bc7bb08e6 0x74409381c7040a 0x1ae0098075043a 0x74403581d905e1)) (q (w 0xe1c337841280d7 0x874009806b05ca 0xb0c0e8812700ea 0x1ae2b480028027) (w 0x32009c09b0025 0xe9c39f405780ae 0x1ef402087b480eb 0x3160d0800c8103))) (q (q (w 0xfa41cb84530dc5 0xb6c04a86e7121a 0x4d409b80050d16 0x106420d8237104a) (w 0xc2c1b640e3855e 0x1b3c026802100ca 0x38c437803f0fce 0x106c20c8803055e)) (q (w 0x15b430680ff0bb2 0x19611b82bd104a 0xfbc2f186370dad 0xdc435a8121066a) (w 0x277c010815d06da 0xfbc0d740e3809a 0x3f631b864d0dae 0x164c4888b3704ad))))) (q (q (q (q (w 0xf2c07e85e30242 0x246429b845b12ee 0x1b4438f80e30d22 0x231455886cb0d9e) (w 0x15b4306886f007e 0xfe11b82bd104a 0x60c2f189891501 0x1b444f6811f0e3e)) (q (w 0x4d411b80050d96 0xd9c0c740e3826e 0x38c04a81550432 0x183407f833b00b6) (w 0x19411b82bd0ada 0x10bc09d87cc812b 0x3f638583150736 0x1b92093c01f0de1))) (q (q (w 0xedc4c3412b8c7e 0x137426f80108277 0x12fc2558006828b 0xee01d820c800f) (w 0x242023c0470265 0x152c461409189b2 0x5262fa82828267 0x2ac2013c62b004d)) (q (w 0x18a418241678c26 0x30631580c082ef 0xeba0bdc4df0411 0x2c16641998c7e) (w 0x5fe2c1817e8337 0x5aa05ec5610179 0x1844083416b85fe 0x28631480a0820f)))) (q (q (q (w 0x120d0c61d047d 0x16641c74005826a 0x6b630981ba834b 0x26a0d7c0ff0601) (w 0x70c0df4025804a 0x6e6115800c8137 0x320ddc22d0019 0x8c400641bf844e)) (q (w 0x7462b8800c8387 0x320ebc5750019 0x64c00641d98ae6 0x6560ca800c8327) (w 0x3202ec05d0019 0x18c006406180c2 0x5be0b7800c80c7 0x320bac1750019))) (q (q (w 0x51c006417382e6 0x5c60b8800c828f 0x320cfc19f0019 0x68c006419d833a) (w 0x5360c0814c801b 0x15ea0d1c1810af9 0x6042bc41dd8302 0x44c16c820e8303)) (q (w 0x243415e810b05ae 0x7960ae823704c6 0x147428b81e30299 0x78e3058a02829b) (w 0x21dc59c85fb0141 0x5cc4b940a196e2 0x43e2d8810e83d7 0x4b20fbc0bb01d9)))))) (q (q (q (q (q (w 0x7fe05280f101ba 0x4b20fbc0d903ed 0x4b201ac1ff006a 0x7fe0ff820780ae) (w 0x334000804d0b19 0x4040ea404d8d82 0x164c04d40cd957a 0x5c407282868137)) (q (w 0x108c25480f881cb 0x3e41428b5681f3 0x18c07940f98ed6 0x158c04d40f38186) (w 0x10440980f30203 0x220407c821f1036 0xae447d40f98186 0x142417b8313040a))) (q (q (w 0x204a0eac2cb1216 0xcac22242058202 0x291c50d42098976 0x1e44f785af0bbe) (w 0x5c443b420d82ba 0x43c37c417181ba 0xa1c0bc823c841f 0xb643dd421d8faa)) (q (w 0x4bc28f821d0443 0x18840e885050316 0x171c2c885931026 0x113c10f881b0ed6) (w 0x7ec0f981ed05aa 0x8762a480030ff6 0x89e40980410fd9 0xc3fd82dd131e)))) (q (q (q (w 0x152410e88150457 0x204a10ec1fb03e6 0x263a116c81505ba 0x205402087ed0aae) (w 0x192c3fd422d845a 0x7ec0f98815045a 0x3140b98220845b 0x25e04b8542818b)) (q (w 0x18a41b282f10326 0x18c062876b00c6 0x16942b385050fda 0xb540f4800300d6) (w 0x4a062c22d043a 0x70c23440f981f2 0x159c2e583f70e86 0x64e3b580f90fda))) (q (q (w 0x204c097859101d5 0x15a446a818b0b8e 0x8b406287fb0326 0x7b40f981fb043a) (w 0x31600981e905aa 0x37643b80dd0405 0x80c07440eb82a6 0x11406e81791042)) (q (w 0x15a410c80eb031e 0x37440c87ba81bb 0x4c062806b0ff6 0x15642d9822a81bb) (w 0x37606e881502b2 0x8ac0a9820310ed 0x154406e81710b66 0x8dc55340eb902a))))) (q (q (q (q (w 0x1eea0acc8150026 0x3ae062815901d6 0x62e0f5817103f1 0x31406e80eb0362) (w 0x8443740c58026 0x2c042a040238046 0x24c1b7833d0046 0x1d0c2b383f712d2)) (q (w 0x18c02e87ed0e5a 0x3143e9804500ae 0x1fea02bc0130a46 0x16bc19981931536) (w 0x14fc2a18215037e 0x18a40e88505001a 0x1f8426882c881bb 0x177420c845d0fda))) (q (q (w 0xb401980f90bb2 0x45c0018b870ff6 0x37440985a50b26 0x243413d82d500b6) (w 0x181c40b87d301aa 0x206c11b8523018a 0x15c009844f043e 0xb40a98540805b)) (q (w 0x19401f402d8026 0x2d2415780048067 0xcc3f6405790de 0x8435a88130082) (w 0x206c40b87d305ce 0x1fec2b4844f043e 0x8dc412830300d6 0x254113402180d6)))) (q (q (q (w 0x87c40d8817026e 0xce03587fb089e 0xcc0b3803f0781 0x14dc20d845b0796) (w 0x31440b87d30042 0x206c15e882500d6 0x8611b844f043e 0x14dc20d81c501c5)) (q (w 0x2d2402b8183055e 0x354486802110de 0x8dc0168569057a 0x31430388170fa6) (w 0x87c40d85230026 0x262415a4021889e 0x251c2e381690242 0x181c1568a0d042a))) (q (q (w 0xb636085690026 0x2e22019c2af0ea9 0x164c113403f82fe 0x134422e8a5f066a) (w 0x206c03587fb0ad2 0x81204ac44f043e 0x3763fd87ed0082 0x16640b380530711)) (q (w 0xfc07d405385c2 0xaf419e8053054a 0x11742ec841b0832 0x171201fc4591096) (w 0x632071c11b02fe 0xfbc1b3888300da 0x1b61528b3701c6 0x1b2c0bf802d0531))))))))) (q (q (q (q (q (q (q (q (w 0x205c3e982e10da2 0xb62cd86070f76 0xabc11c8299014d 0x26242c98599005a) (w 0x205c3e9845100da 0x15a40108523018a 0x4c03580dd0c0e 0xb6227821f1036)) (q (w 0x404286e90645 0x164c2cc80530df2 0x1bc15980fa8003 0x6dc20d84190002) (w 0x37401f802d08b6 0x1f4c0358569012a 0x4c0628607102e 0x113c10f881b0a46))) (q (q (w 0x9340bc872c8003 0x40648b3910ee 0x601087bb0316 0x24bc26185af0511) (w 0x3243f6833b08ba 0x2054171887701f2 0x8600187fb0002 0xb62cc82b300dd)) (q (w 0x10641e8829d0222 0x25dc13b845d036e 0x206c40b87d304f6 0x8dc062844f043e) (w 0x440a833b0026 0x1eec07c87ed01aa 0x54c00187fb0042 0x8600088150aa2)))) (q (q (q (w 0x1fea01fc0010e05 0x1fb401f800301f2 0x14e06c82ec807f 0x14c42ee80d512ed) (w 0xfc01085570676 0xa7a036c001102a 0x1b43dd862d05c6 0x20bc4bb84c30192)) (q (w 0x8ac29885af0bba 0xfc19d85570042 0x2d5a000c001102a 0x186c0cc812b09ba) (w 0x863b585a102ee 0x75201fc423043d 0x7643ad806d815a 0x243416a81530a86))) (q (q (w 0x204c315876b04f6 0x8dc10f834f0042 0x1bc064886c80df 0x4ac2f585e900f6) (w 0x5dc1a7803f16ae 0xfe3b585a1043e 0x1be056831311f5 0xc54037800f0dc1)) (q (w 0x6843fd400f9026 0x1dac2d08177001e 0x8440986090042 0x277c437400f843e) (w 0xaf4010c1af026a 0x34411b815d04c6 0x98c14d407b8196 0xb8c0724085903a))))) (q (q (q (q (w 0x2412087b6812b 0x9c0d580108013 0x31626c819a814f 0xd2053c157014d) (w 0x4201ac2e300a6 0x42054c27f0152 0x3060d581570182 0x9d206cc1f703fd)) (q (w 0x37627d84f70942 0x149c06e84db063d 0xc6401e808881bb 0x6ec0a5800d03c2) (w 0x2dc103408980ba 0x1fca05bc0f101da 0x440340e39266 0x1edc00187b881cb))) (q (q (w 0x2bc219801881d7 0x9c400d89c88033 0x344065801b85a6 0x64439886f037a) (w 0x13cc4ec8aa51166 0xfcc11b8273013e 0x2dfc2d8838881f3 0x72c24784950032)) (q (w 0x27c08582d70dea 0x2bc05883f304e6 0x16c404640b190e6 0x2b4c27688b3011b) (w 0x21340178109021a 0x9cc04f88730162 0x73441640b187e6 0xb5c16c81b281f7)))) (q (q (q (w 0x123c00d88b28223 0x6c00c89008037 0x123c04688b304e2 0x42408680cb09da) (w 0x3ec088884d005e 0x9cc04f80f90162 0x2745b6401987e6 0x37a00dc49707e6)) (q (w 0x1afc21d82ad015a 0x23624b830f077a 0x275a04ec3e704d9 0x2c62a9810f0ca6) (w 0x37e20384010021 0x45416581b90401 0x82c13441098d0a 0x4360d482e30b7a))) (q (q (w 0x2c084410f84de 0x254029812c8223 0x46e08887c5012b 0x4d63fb810f0f69) (w 0x1fda0abc153033d 0x206c41588290032 0x4c382811b0222 0x1b1415786d08237)) (q (w 0x177c2eb85b30cb2 0xdbc01485310a66 0x1be41c48123067e 0x2db4083809d098e) (w 0x182c3dd849707e6 0x10c00980ff012a 0x2543da4029889e 0xa404a87be82cf)))))) (q (q (q (q (q (w 0x210a014c70502ce 0x34619f80d102c6 0x2bc0be839d041d 0x58e11b857f10e6) (w 0x2e42d881230d95 0xfdc4c685cb0ca6 0xac410a81c30e86 0x41c40b8163055e)) (q (w 0x5f4058809882cf 0xbc416a81590d96 0xab415882af02ce 0x41c00d881702c6) (w 0x4c06880ff0c16 0x6e40df802a8133 0x262015c2f1042a 0x4b204cc0290e0a))) (q (q (w 0x15407480b181b6 0x94239873d00ba 0x9601487ed092e 0x9404c801b1029) (w 0x96009811b0052 0x29a014c1b903e9 0x30401240558d0e 0x25604a87b6804b)) (q (w 0x26601287630211 0x2d4447085af1435 0xbc410a81b9037e 0x8c43f89c88237) (w 0x54c103819c82b3 0x49c3f3890d0126 0xbbc2968873025e 0xcc3654163855a)))) (q (q (q (w 0x32c0b086910fce 0x7d442688cf0392 0xa5a0b0c60d05aa 0xbc408d81c30986) (w 0x1d8c068816302c2 0x26440287cb1002 0x155c3fd809502b2 0x46e01287e90ffe)) (q (w 0x3440df81611331 0x20140ac811b022a 0x20043b180950132 0x1fa42ab87fb0f96) (w 0x30400980250ffe 0x25602981fe804b 0x25404cc01501d5 0xe01287050006))) (q (q (w 0x2543db83a700a1 0x1fe42ab87fb07e6 0x9400187e90ffe 0x6fc0fa89988007) (w 0x2c34381150372 0x76a001c003004b 0xfac50840a5814a 0x34620b852e8183)) (q (w 0xc08ac0630149 0x154432580990237 0x45456a880a8133 0xc04c88150f7e) (w 0x5c05380488133 0x1a3204cc0990d0e 0x4bc0a3852d03ea 0x190c00840a78296))))) (q (q (q (q (w 0x1a1431f8481004e 0x4ac00841618016 0x1a14240861b004e 0x9641c8412b8016) (w 0x20cc0754163941e 0x2054325880682cf 0x6360e182f082d3 0x57a04cc0950131)) (q (w 0x5c02441938212 0x70c030814a8093 0x70c03080a68297 0xc03a806183ae) (w 0x1edc08d87f90132 0x1d604a80990ff6 0x29e17c81bf1331 0x4a203ac02500e9))) (q (q (w 0x1b440b580d30932 0x45c01182a5062e 0x201409987710b26 0x2c08a81090ff2) (w 0xb043fd87cb1002 0x154403a87fd0a02 0x2643ff800306c2 0xc04a87b68007)) (q (w 0x238c39f40038132 0x4c01280028047 0x150c1ab82108007 0x23a03ac03d0a7e) (w 0x227c008409580ba 0x764031842302f6 0x4243e24099869e 0x5cc13441158016)))) (q (q (q (w 0xc08a811b85c6 0x237405e87bc822b 0x3c205ec7b5092e 0x654470868108c2) (w 0xda099c2f10372 0x74424b81f50112 0xd94099416b8006 0x18a429f853d02de)) (q (w 0x16e41b2802a8267 0x14140e8816b0266 0x1ed41fa83f3017a 0x125c00186290016) (w 0x2f6001811b022a 0xc05e811b0f75 0xbcc2d78344817b 0x45634285a1112e))) (q (q (w 0x674097868d1189 0x16542cb88a68237 0x17340e380b9079a 0x8540dc81bf16a2) (w 0x279c4e480450236 0x454411867d11fa 0x182c001800b07e6 0xe1208dc273013e)) (q (w 0x9cc04f815907e6 0x233c08580f8813f 0x54c0b5c23704fa 0xc0e885490236) (w 0x2134065809e82e7 0xbe16a88cf005e 0x38c001852302e6 0x4243fb409f8a92))))))) (q (q (q (q (q (q (w 0x2f4005809f0213 0x148c0178114813f 0x70c04a402f8ace 0x1d407c81190e92) (w 0x141432f856701c6 0x2f4017809f0c52 0x5aa03ac00b0006 0xa400640958ace)) (q (w 0x11404a81530236 0xbc03a867d1392 0xc005856701c6 0x1c32014c09f017a) (w 0x5dc005861b0626 0xa4084402f8d0a 0x51c0ab40298016 0xb540fa88cf0372))) (q (q (w 0xa400d80bc808b 0xac0c6890480eb 0x18a409985b906ca 0x74402281d10a0a) (w 0x239c0b183208057 0x125c01580958fde 0x634239873c8057 0x11409985b906ca)) (q (w 0xac2a489b10a0a 0x2c014849700ea 0x3a014c0bd0006 0x268a007c5670d0a) (w 0xd94178818d042a 0x141409985af0b72 0x159c0e8804503a2 0x11618a81ac8057)))) (q (q (q (w 0x206c022802b1025 0x2f401487ed001e 0xc04c80030016 0xa400581928053) (w 0x70c56e87368057 0x2b72022c4cb001a 0x2240fa40758996 0xd9403a8737031a)) (q (w 0x1524031804502de 0x1ee407580ab092e 0xc005818b01ca 0x52015c02b0052) (w 0xa401580e515aa 0xa406280488053 0x220a014c0130006 0x2a0c08b82a50436))) (q (q (w 0x1bcc1a483230b26 0xc3424886f90dd2 0xfcc08c81290182 0x892015c56702b2) (w 0x2a0c08b85c503e2 0x1b541a483230b26 0x1be436b86e90de6 0xec0c6404587e6)) (q (w 0x14b405682ad01d2 0xf40ce812f10de 0x17402283c3011e 0x124424c873f0386) (w 0x200429181290056 0x113c08888050f96 0x159c3fd815907e6 0x62c3db80990fd2))))) (q (q (q (q (w 0x2c02015c0290006 0x2e6c16c82c50a6e 0x159c0ac884f0996 0x1edc3e585230077) (w 0xf601480030316 0x27b448680d71449 0x21bc4e38a510d6a 0x1ff409781530b26)) (q (w 0x70c030814b001a 0x1edc30683a70e7e 0x18c00181d90316 0x116014803d0fd2) (w 0x5d44868489122d 0x26cc282809702a6 0x1fa40ec8063008a 0x1edc01587f9007a))) (q (q (w 0x18a408888050316 0x9401487fb0006 0x145429240298026 0x522015c1b505d2) (w 0xa1c4468a1b07be 0x2d9433d402b8056 0x73c16a80c90666 0xf631582631076)) (q (w 0x1ef2022c2d513f1 0xb2c3da812b0d62 0x114030c4df021a 0xcfc35040458c56) (w 0x66407e808480c7 0x19240058685026a 0xa402285690052 0xcc2022c02900c2)))) (q (q (q (w 0x6041c5834b07b2 0x2c0cc8769117a 0x1a14315802900c3 0x10140c0838080eb) (w 0x4ac042c96d00be 0x43434282cb0e6e 0x238c34280270022 0x11403a84c309be)) (q (w 0x43c3df40458052 0x27640634045808a 0xc400c810b0182 0x442d7839f00f2) (w 0x161416a84df1592 0x574131883b007a 0x15a407f862b0c92 0x90c0a08685004e))) (q (q (w 0x3f40b0881c8033 0x50400c86850ad2 0x18ac03040318486 0xb2c04240618d0a) (w 0x238c008874502c2 0x1fc403084c309be 0x1a1401380190062 0xa41218141008a)) (q (w 0x131c09186f88033 0x2db40838063013a 0xaea013c49701fe 0x17b407480ad11b2) (w 0x1d2414580bf046a 0xb8c07080531672 0x9c41187c5034e 0x1ac021860b0d62)))))) (q (q (q (q (q (w 0x532013c62b0052 0x38459c828b0bda 0x1fdc04a82e3011a 0x640ee80270f6a) (w 0x292013c0290ad2 0x20c01b803180be 0xde08280270032 0x1ef403983270381)) (q (w 0x2a1c02f8069080a 0x33401487c50e6e 0x137c26e88e30022 0x9c00c80370986) (w 0x8a41568a0c804f 0x3b411a824b04b6 0x1d04151800b1672 0x1ac01bc49708e6))) (q (q (w 0x9c0b3815f0052 0x33c01540278032 0x2ce40fe85fb0fe2 0x202c41482e301c2) (w 0x6400580270f7e 0x21ba013c02900d6 0x22cc4418ad30262 0x3044e589d909de)) (q (w 0xb5c16c810b0226 0x574131883b0b0a 0x10e11b815b01fe 0x11cc3f880310e89) (w 0x10c41484970036 0x6601380290032 0x11942fc83330419 0x78a018c62b08ce)))) (q (q (q (w 0x10c4054045815e 0xa403580270032 0x6406681688033 0x10e0b0881a804f) (w 0x20542ac881700f5 0x20ec39c88130086 0x20540b480270f76 0x15400cc0290032)) (q (w 0x20ec0648030804f 0x6401380488063 0x1c29088fa8033 0xbc34287bd02ee) (w 0x15a400c800b0b42 0x66c00c40078052 0xc9c54687bc804f 0x1ed41f2804b061e))) (q (q (w 0x13745b684ed0022 0x20c01384c309be 0x643dd80070f8a 0x282003c0290ad2) (w 0x4b2021c0e105c6 0x64029887702f2 0x1f42003c00701c2 0x10cc03b405582fa)) (q (w 0x8dc305887304ba 0x5dc037889480c3 0x168401786850fde 0x1942017c0290016) (w 0xb4c1f583f101a6 0x3fc0ad801b0252 0x182c50b814f046e 0x1fb200dc497008a))))) (q (q (q (q (w 0x3e342800f007e 0x10bc3658121042d 0x182c439805515a6 0x47c0688690807f) (w 0xfc157864f0d96 0x86416c807e807f 0x15611b81550172 0x114348816d0d95)) (q (w 0x10cc35a404581fe 0x11401f8895026e 0x53c07f815b00aa 0x206c11b8569057a) (w 0xdaa007c817001e 0x4744608b17085a 0x1b7419980b2807f 0x141c09b88ff0346))) (q (q (w 0x1a5c38b86f9007e 0x10a4065868b0d22 0x18424780fb0366 0xfcc0b5812902a6) (w 0x148c30583611266 0x15a40ad814f01fe 0x270a01fc055046e 0x25b402583b50766)) (q (w 0x2c2d0802f0d0a 0xc3c05680ee805f 0x1cc1bd8059027e 0x17c2028069069e) (w 0xfc01787490fee 0x64314860b11c6 0xe7c26180070052 0x9c26f84dd0022)))) (q (q (q (w 0x3c01480070036 0xa400c8523000e 0x1c0628018800f 0xa40358141000f) (w 0x1ac01b8806801f 0x6c3dc40198052 0x201c007815f0032 0x124014806b000e)) (q (w 0x1b2a003c013000e 0x3e0a182d705b2 0x17ec17180430055 0x4b200cc0e11672) (w 0x8c03482291342 0x92c00c84c3028a 0x14c13480e11672 0x1fec00382e30016))) (q (q (w 0x6600387b7000e 0x1c3db84d90209 0x5643f440198032 0x32406584f50fce) (w 0x1ff43ff884d0eb6 0x27e40cc803d05aa 0x1a143fd862b0016 0x8dc014856902b6)) (q (w 0x6e00c80070026 0x16440f388cd0ff9 0x12344e182cb0c86 0x1a1431f83f30252) (w 0x8e01480070ad2 0x21b4156812b0ff9 0x22dc0568873112a 0x4c00c8029000e)))))))) (q (q (q (q (q (q (w 0xae06d82b6804f 0x17c2028353004e 0x238c39f80230fd2 0x1c00986850ff6) (w 0x6c0a284c30032 0x49c0c2890c8037 0x194c0ef8873118a 0x15a44a285cd0b5e)) (q (w 0x297c477402387e6 0xcc32981891106 0x8dc15e887310de 0x9e24c84910ad2) (w 0x3c0c386e90169 0x9c3f380cb121a 0x56428385050046 0x15411b82bd02b6))) (q (q (w 0x15a41f981290932 0x24c518812c8047 0x14443f385af09fe 0x164c09b875b0b8a) (w 0x1ffc01187fd0346 0x1fa41f981e502b2 0x8dc0ad87cb1002 0x66c3ff40238ad2)) (q (w 0x1ec41d40278062 0xc9c09c87fc805f 0xbc3ff804b061e 0x514471873f080a) (w 0x200401180270986 0x25d440287fb0c56 0x6401485690036 0x8200dc0070026)))) (q (q (q (w 0x98c41d815d0196 0x1ffa010c23702b6 0x6c26c8031018a 0x6401480070ad2) (w 0xd43db40198026 0x1b4437401b800e 0x14dc3ff80050c52 0x15402d883b05aa)) (q (w 0x2c06a884f0996 0xa400d87fb1002 0x1a1400c80070ff2 0x297a011c007100a) (w 0x14b41a381290ca6 0x1403286f313aa 0x14dc22c86cb0da2 0x16c155883b010e))) (q (q (w 0x15a406a84cb00aa 0x9e11b82bd104a 0x1fe43fd801b0046 0xa440087cb0032) (w 0x24011c013000e 0xbe0038805000e 0x1a5c018ca1500ad 0x2a41cf89ad0a6e)) (q (w 0xb54367883b0ffe 0x213c02a805b01aa 0xaf434388250ad2 0x643fc802f046e) (w 0x1c01488010f96 0xbe200dc01b0046 0xab4296402f85c6 0xb5448682f70306))))) (q (q (q (q (w 0xce10a884f01aa 0x643fc802f0f6e 0xa400d8687042a 0x171a003c023000e) (w 0x66267817f05c2 0x1f12003c0070025 0x8dc15e401b85c6 0x84c058840c8047)) (q (w 0xac43654029800e 0x2c1b2402f855e 0x2e00580a6806f 0x231a01ec0bb040d) (w 0x17342e583430b62 0x10e03381f4807f 0x67400681d102a1 0x63401b82c702de))) (q (q (w 0x554002400d8386 0x13c1118191031e 0x372022c5370ad6 0x101c41e40498d0e) (w 0x11bc414404b895a 0x15e24881ee809f 0x28f40d287c90145 0x1b5c01f831d0dd2)) (q (w 0x761b7801d0df2 0x201201fc05102c9 0x3dc40840098012 0x16601487b880a3) (w 0x207a02fc0291015 0x4ec3e240618c1a 0x146028880680c7 0x22023c0471019)))) (q (q (q (w 0x87c0288017076e 0x2e6c41a884e8013 0x2e3200bc2370996 0x2da032c52b0bb2) (w 0xd4081402b8056 0x9400040678056 0xf4078400180ce 0x49c12f403d81da)) (q (w 0x52033c60d04ba 0x3fc01d40158056 0x1fdc291803b8002 0x22b2034c015076e) (w 0x97c12e801f0eba 0x132c00fc60d046e 0x5c000406b8002 0x5403582af0562))) (q (q (w 0x5e03485230856 0x5c3f985671265 0x63200bc0f30002 0x2b9439b848d0086) (w 0x132c0c587b5155a 0x10e00b80c30002 0x2ab439b805d0019 0x62c17287b50996)) (q (w 0x5c02180370002 0x62c02c400181e6 0x600380170002 0x36000803b0fe1) (w 0xcec00bc4cb010d 0x19201dc00d006f 0x11645cd82ab05b2 0x132c06a884f002e)))))) (q (q (q (w 0x1fcc07f860d00b6 0x401d870500e2 0x13940e94017801a 0x1b14158801f118a) (w 0x43068705002e 0x1fda00bc2370856 0xedc0068017006e 0x213416a800a801b)) (q (w 0x394343803d0192 0x2e0798015001a 0x4942988a3b007d 0x28cc2eb81b700fa) (w 0xc3401682a50b9a 0x741b783a90932 0x15c1f9807111e6 0x1efc19d87c101fe))) (q (q (w 0x392006c60d0002 0xeec3da800d004a 0x36005842b0002 0x17742d789250511) (w 0x21144bb892f0986 0x36400640158676 0x3d41038916801b 0x5c400d8053002a)) (q (w 0x22c02780630fee 0xedc0058001001a 0xd43dc400d81e6 0x4001800b001a) (w 0x1b7c43740018056 0xb6429b80050a5a 0x4427805b0996 0x1c029008e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,434216),(1,307040565393144498183939203078),(3,212),(4,139102583226464),(7,119687567099314086233686020),(8,14631420108),(9,52),(12,170158465493455450114984224665665920155692),(16,32040371606456006462505001),(17,562980193548214313),(19,2535563673064448541073924247953449),(20,215),(23,14610384314609596538926),(24,170158797840999398838298250188817399169029),(25,9445124809146998595625),(28,6571768138067387896639742546640969),(32,15369674953),(34,2150168177011292778922054330425361),(35,14362312811),(36,15101239497),(37,123709353992337),(38,8052374135008961297316442509058089),(39,126458199507046),(40,117656066457686),(42,30240126918697),(43,563003285842878537),(45,47832715681845),(47,15435874390),(48,1026879545892315177),(49,117659959001142),(51,3099323249501260668934),(64,959366782899519542),(72,123710025072726),(77,7858875982535073374249),(84,1153048513301020862),(111,123709689569425),(113,109958344278113),(114,15034138720),(115,4990044759106894365655393764933680),(127,67),(128,959335446885081129),(148,436899746758975541),(158,140752589553871),(160,16980295766),(172,3837359656631307509765),(173,30239925542919),(203,140752589668565),(260,125908377247892),(297,140752589652113),(304,1499284),(388,14647138180724011745284),(401,11953940565911115702276),(469,9003042489464432959505),(652,140752589668557),(667,51682885427219),(869,1783483730447679532),(884,3252549),(892,14610298737421724516418),(1053,463901001746030614),(1063,47832917008437),(1089,262470492037476332793191841836),(1095,463918594066391081),(1112,140752588611665),(1122,522450545815232548),(1158,30240126844950),(1230,40545916528959928319303275651009159238),(1279,7181500496),(1291,68727262240860),(1394,53332622934089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2518309 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x56c00181411021 0x8dc21580010052 0x112001c02900c6 0x12c28c87490986) (w 0x223c16a804f0152 0x11c000884f00b6 0x1fdc343802900c6 0x39402880090092)) (q (w 0x9a001c0290006 0x1ba401c400581fe 0xabc01786531106 0xc8c073400981fe) (w 0x3c0a981830dd2 0x244628067121a 0x56409484990922 0x14143f5805507e6))) (q (q (w 0x56c21588090082 0x8402f8629046e 0x4306880d0046 0x40400040098052) (w 0x1400040098012 0x38a002c42b0012 0x400280610082 0x8240488196800b)) (q (w 0x30c343809b1012 0xa400280e50002 0x14dc01883088013 0xb6402d86cb01aa) (w 0x2e0008023109e 0x1fc405480c30411 0x3634380490fde 0xcc00584d10031)))) (q (q (q (w 0xb6441d800d0d0e 0x213c06a805b05aa 0x26c004802301fe 0xa400280e50002) (w 0x1a1c45840098006 0x3940048a1713fe 0xc3068029000a 0xcd402686f8800b)) (q (w 0x123424c899d0676 0x18841f9805715ca 0x407f87bd0102 0x30c07284cb0f82) (w 0x1401487b90006 0x2600180010202 0x128400880df0279 0x1cdc34382530096))) (q (w 0x1ef404086210756 0xc00280090136 0x30c13080070002 0x4c0008569000e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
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
  have good : Claims4 f s2518309 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4118,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1157 85),Z2046,(R u121 Z2944 121)⟩,⟨Z373,(R (R Z1367 u59 59) u155 155),(R u101 Z2307 101),(R u127 Z3263 127)⟩,⟨(R (R u78 Z720 78) u80 80),(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3689⟩,⟨Z989,(R Z1870 u108 108),(R u37 (R u21 Z2710 21) 37),Z4018⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4143,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 Z1198 56),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R u65 Z441 65),(R Z1470 u157 157),Z2356,Z3375⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,Z2593,Z3854⟩,⟨(R Z1039 u92 92),(R u37 Z1906 37),Z2778,Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1254 57),Z2162,(R u121 Z3137 121)⟩,⟨(R u78 (R u76 Z497 76) 78),(R u96 Z1537 96),Z2376,Z3501⟩,⟨Z906,Z1782,Z2643,Z3908⟩,⟨(R u85 Z1068 85),(R u101 Z1941 101),(R u56 Z2872 56),Z4059⟩⟩,⟨⟨Z186,(R (R Z1312 u28 28) u154 154),Z2214,Z3204⟩,⟨(R u76 Z548 76),(R u96 Z1584 96),(R Z2430 u79 79),Z3604⟩,⟨Z954,Z1818,(R u60 Z2661 60),Z3995⟩,⟨(R u85 Z1108 85),(R u101 Z1998 101),(R u57 Z2928 57),Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4125,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1167 85),Z2055,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z400 u80 80),(R Z1389 u92 92),(R u101 Z2320 101),(R u96 Z3306 96)⟩,⟨(R u15 Z729 15),(R u101 (R u65 Z1698 65) 101),Z2547,Z3749⟩,⟨Z1001,(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2736 85) 101),Z4023⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1216 96),Z2112,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R u65 Z450 65),(R u85 Z1488 85),(R u78 Z2362 78),Z3415⟩,⟨(R u85 (R u65 Z868 65) 85),Z1752,Z2610,Z3870⟩,⟨(R u21 Z1045 21),(R u37 Z1911 37),Z2799,Z4043⟩⟩,⟨⟨Z151,(R u121 Z1271 121),(R Z2167 u108 108),Z3158⟩,⟨Z512,(R u96 Z1541 96),Z2387,Z3519⟩,⟨Z924,Z1791,Z2647,Z3916⟩,⟨Z1076,(R u37 Z1961 37),(R (R u56 Z2882 56) u184 184),Z4080⟩⟩,⟨⟨(R u78 Z288 78),(R Z1336 u92 92),(R Z2220 u108 108),Z3208⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u127 Z1597 127),Z2444,Z3635⟩,⟨Z962,Z1831,(R u60 (R u56 Z2665 56) 60),Z3999⟩,⟨Z1129,(R u56 Z2017 56),(R u121 Z2932 121),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4131,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),Z2064,(R u57 Z2952 57)⟩,⟨(R Z405 u80 80),Z1393,Z2332,Z3321⟩,⟨(R u15 Z740 15),Z1723,(R Z2563 u178 178),Z3769⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1892 101),Z2753,Z4027⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1225 96),Z2126,(R u121 Z3040 121)⟩,⟨Z479,Z1518,(R u78 Z2368 78),Z3449⟩,⟨Z894,(R Z1763 u66 66),(R (R Z2618 u59 59) u179 179),Z3899⟩,⟨(R u21 Z1057 21),(R u101 Z1932 101),(R u56 Z2812 56),Z4051⟩⟩,⟨⟨(R Z162 u12 12),Z1288,Z2181,Z3176⟩,⟨(R u15 Z529 15),(R u78 Z1545 78),(R u15 Z2400 15),Z3525⟩,⟨(R Z934 u66 66),Z1800,(R u60 (R u56 Z2652 56) 60),Z3984⟩,⟨(R u21 Z1081 21),(R u37 Z1972 37),(R u57 Z2916 57),Z4084⟩⟩,⟨⟨Z332,(R Z1340 u92 92),(R u37 Z2281 37),(R u127 Z3247 127)⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨Z970,(R (R Z1844 u44 44) u164 164),Z2677,Z4003⟩,⟨(R u21 Z1133 21),(R u56 Z2025 56),(R u121 Z2936 121),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4136,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u56 Z1189 56),(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨(R u1 Z414 1),(R u21 Z1455 21),Z2343,Z3327⟩,⟨(R u15 Z786 15),Z1728,Z2589,Z3817⟩,⟨Z1027,(R u101 Z1898 101),(R u56 Z2767 56),Z4034⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),(R (R Z2141 u44 44) u170 170),(R u57 Z3112 57)⟩,⟨(R u76 Z488 76),(R u96 (R u78 Z1529 78) 96),Z2372,Z3491⟩,⟨Z899,Z1772,Z2630,Z3904⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R u127 Z2850 127),Z4055⟩⟩,⟨⟨(R u76 Z176 76),Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u76 Z541 76),(R u15 Z1570 15),(R u127 Z2414 127),Z3598⟩,⟨Z943,Z1813,(R u60 Z2656 60),Z3991⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),(R u57 Z2924 57),Z4088⟩⟩,⟨⟨Z360,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2290 37),(R u127 Z3259 127)⟩,⟨(R u78 Z651 78),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R Z2485 u80 80),Z3665⟩,⟨Z982,(R Z1865 u108 108),(R (R Z2695 u120 120) u124 124),Z4008⟩,⟨(R u21 Z1143 21),(R u56 Z2031 56),(R u121 Z2940 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1158 85),Z2048,(R u121 Z2945 121)⟩,⟨(R Z376 u136 136),Z1381,(R u101 Z2310 101),(R u127 Z3293 127)⟩,⟨(R (R u78 Z723 78) u80 80),(R u37 (R u1 Z1677 1) 37),Z2511,Z3696⟩,⟨Z990,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37),Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4146,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 Z1201 56),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R u65 Z443 65),(R u85 Z1475 85),Z2358,Z3385⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,Z2594,Z3865⟩,⟨(R Z1040 u92 92),(R u37 Z1907 37),Z2796,Z4040⟩⟩,⟨⟨(R u65 Z130 65),Z1256,(R Z2164 u108 108),(R u121 Z3138 121)⟩,⟨(R u78 (R u76 Z498 76) 78),(R u96 (R u78 Z1538 78) 96),Z2382,Z3505⟩,⟨Z908,Z1785,Z2644,Z3909⟩,⟨(R u85 Z1069 85),Z1958,(R u56 Z2875 56),Z4060⟩⟩,⟨⟨(R u76 Z187 76),(R (R Z1314 u28 28) u154 154),(R Z2217 u108 108),Z3205⟩,⟨Z554,(R u127 (R u96 Z1586 96) 127),Z2435,Z3609⟩,⟨Z956,Z1819,(R u60 Z2662 60),Z3996⟩,⟨(R u85 Z1109 85),(R u101 Z2000 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4094⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4126,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1168 85),(R Z2058 u120 120),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z401 u80 80),(R Z1390 u92 92),Z2325,Z3317⟩,⟨(R u15 Z730 15),(R u101 (R u65 Z1703 65) 101),Z2548,Z3756⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u101 (R u85 Z2742 85) 101),Z4024⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4158,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1219 96),Z2117,(R u127 (R u121 Z3037 121) 127)⟩,⟨Z455,Z1496,(R u78 Z2365 78),Z3417⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,Z2613,Z3871⟩,⟨(R u21 Z1046 21),(R u37 Z1912 37),(R Z2802 u120 120),Z4044⟩⟩,⟨⟨Z154,(R u121 Z1274 121),Z2168,Z3166⟩,⟨(R u15 Z524 15),(R u96 (R u78 Z1542 78) 96),(R u15 Z2389 15),Z3521⟩,⟨Z927,Z1796,(R u56 Z2648 56),Z3981⟩,⟨(R u21 Z1077 21),(R u37 Z1969 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4081⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1337 u92 92),(R Z2221 u108 108),Z3209⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u96 Z1634 96),Z2450,Z3637⟩,⟨Z967,(R (R Z1839 u44 44) u164 164),(R u56 Z2666 56),Z4000⟩,⟨(R u21 Z1130 21),(R u56 Z2019 56),(R u121 Z2933 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4133,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R u57 Z2067 57),(R u57 Z2953 57)⟩,⟨Z406,Z1447,Z2335,Z3322⟩,⟨(R u15 Z743 15),Z1724,(R Z2565 u178 178),Z3773⟩,⟨Z1016,(R u101 Z1894 101),(R u56 Z2764 56),Z4028⟩⟩,⟨⟨(R u1 Z104 1),(R Z1231 u120 120),Z2135,(R u121 Z3041 121)⟩,⟨(R (R Z480 u12 12) u14 14),(R (R Z1521 u14 14) u32 32),Z2369,Z3471⟩,⟨Z896,Z1765,(R (R Z2619 u59 59) u179 179),Z3900⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u56 Z2813 56),Z4052⟩⟩,⟨⟨(R Z163 u12 12),Z1293,Z2185,Z3178⟩,⟨(R u15 Z530 15),(R u78 Z1546 78),Z2409,Z3546⟩,⟨Z936,Z1801,(R u56 Z2653 56),Z3985⟩,⟨(R u21 Z1083 21),(R Z1983 u167 167),(R u57 Z2917 57),Z4085⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1341,(R u37 Z2284 37),(R u127 Z3252 127)⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R u96 (R Z1654 u92 92) 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨Z971,Z1848,Z2683,Z4004⟩,⟨(R u21 Z1140 21),(R u56 Z2028 56),(R u121 Z2937 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4139,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u56 Z1192 56),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨(R Z429 u137 137),(R u21 Z1456 21),Z2346,Z3328⟩,⟨(R (R (R Z803 u12 12) u14 14) u32 32),Z1729,Z2590,Z3823⟩,⟨Z1028,(R u101 Z1901 101),(R u56 Z2768 56),Z4036⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1245 57),(R (R Z2143 u44 44) u170 170),(R u57 Z3124 57)⟩,⟨(R u76 Z489 76),(R u96 Z1530 96),(R u78 Z2373 78),Z3493⟩,⟨Z901,Z1773,Z2639,Z3905⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),(R u127 Z2852 127),Z4056⟩⟩,⟨⟨Z177,(R (R Z1309 u28 28) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u76 Z542 76),(R (R Z1575 u32 32) u63 63),(R u127 Z2416 127),Z3599⟩,⟨Z944,Z1814,(R u60 (R u56 Z2658 56) 60),Z3992⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),(R u57 Z2925 57),Z4089⟩⟩,⟨⟨Z363,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2296 37),(R u127 Z3260 127)⟩,⟨(R (R Z670 u69 69) u79 79),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R (R Z2486 u80 80) u108 108),Z3666⟩,⟨Z983,(R Z1866 u108 108),(R (R Z2698 u120 120) u124 124),Z4013⟩,⟨(R u21 Z1144 21),Z2033,(R u121 Z2941 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4122,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1159 85),Z2050,Z2946⟩,⟨(R Z377 u136 136),Z1384,(R u101 Z2311 101),(R u127 (R u96 Z3294 96) 127)⟩,⟨(R u15 Z725 15),(R u37 (R u1 Z1678 1) 37),(R u121 Z2516 121),Z3742⟩,⟨Z992,(R u37 Z1875 37),(R u37 (R u21 Z2719 21) 37),Z4021⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R Z1203 u32 32),(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R u65 Z446 65),(R u85 Z1482 85),(R u78 Z2359 78),Z3390⟩,⟨(R u21 (R u1 Z849 1) 21),Z1749,Z2606,Z3866⟩,⟨(R Z1041 u92 92),(R u37 Z1908 37),Z2797,Z4041⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R Z2165 u108 108),(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u76 Z501 76),(R u96 Z1539 96),Z2383,Z3506⟩,⟨Z920,Z1787,Z2645,Z3911⟩,⟨(R u85 Z1073 85),(R u37 Z1959 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4063⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1333,(R Z2218 u108 108),Z3206⟩,⟨Z558,(R u127 (R u96 Z1588 96) 127),Z2437,Z3613⟩,⟨Z957,Z1822,Z2663,Z3997⟩,⟨(R u85 Z1111 85),Z2011,(R u121 Z2930 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4127,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1169 85),(R Z2060 u120 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z403 u80 80),(R Z1391 u92 92),Z2329,Z3318⟩,⟨(R u15 Z731 15),(R u101 (R u65 Z1704 65) 101),Z2560,Z3765⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1890 101),(R u101 (R u85 Z2745 85) 101),Z4025⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4159,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1220,Z2122,(R u127 (R u121 Z3038 121) 127)⟩,⟨Z459,Z1500,Z2366,Z3418⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1760 u66 66),(R (R Z2615 u59 59) u179 179),Z3872⟩,⟨(R u21 Z1050 21),(R u37 Z1913 37),(R Z2803 u120 120),Z4045⟩⟩,⟨⟨Z157,(R u121 Z1277 121),(R Z2169 u108 108),Z3167⟩,⟨(R u15 Z525 15),(R u78 Z1543 78),(R u15 Z2391 15),Z3522⟩,⟨(R Z930 u66 66),Z1797,(R u60 Z2649 60),Z3982⟩,⟨(R u21 Z1078 21),(R u37 Z1970 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u15 Z308 15),(R Z1338 u92 92),Z2222,Z3210⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R u96 Z1641 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3639⟩,⟨Z968,(R (R Z1842 u44 44) u164 164),(R u60 Z2667 60),Z4001⟩,⟨(R u21 Z1131 21),Z2022,(R u121 Z2934 121),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4134,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨(R u1 Z408 1),(R u21 Z1449 21),Z2340,Z3323⟩,⟨(R (R u15 Z745 15) u143 143),Z1726,(R Z2567 u178 178),Z3774⟩,⟨Z1021,(R u101 Z1895 101),(R u56 Z2765 56),Z4029⟩⟩,⟨⟨(R u65 Z116 65),Z1235,(R (R Z2138 u44 44) u170 170),Z3105⟩,⟨(R (R Z481 u12 12) u14 14),(R (R Z1524 u14 14) u32 32),(R u78 Z2370 78),Z3475⟩,⟨Z897,Z1770,Z2627,Z3901⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R Z2832 u63 63),Z4053⟩⟩,⟨⟨(R u76 Z172 76),Z1294,Z2188,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z531 15),Z1553,(R u127 Z2411 127),Z3550⟩,⟨Z941,Z1808,(R u56 Z2654 56),Z3986⟩,⟨(R u21 Z1085 21),(R u101 Z1985 101),(R u57 Z2918 57),Z4086⟩⟩,⟨⟨Z353,Z1353,(R u37 Z2285 37),(R u127 Z3256 127)⟩,⟨(R (R Z643 u5 5) u14 14),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2475,Z3651⟩,⟨Z972,Z1851,Z2689,Z4006⟩,⟨(R u21 Z1141 21),Z2029,(R u121 Z2938 121),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4141,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1194,(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨(R u65 Z434 65),(R u21 Z1462 21),(R Z2351 u14 14),Z3351⟩,⟨Z830,Z1732,Z2591,Z3824⟩,⟨(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),Z2770,Z4037⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1248 57),Z2150,(R Z3129 u63 63)⟩,⟨(R u78 Z491 78),Z1533,(R u78 Z2374 78),Z3495⟩,⟨Z903,Z1774,Z2641,Z3906⟩,⟨(R u85 Z1065 85),(R u101 Z1938 101),(R Z2855 u120 120),Z4057⟩⟩,⟨⟨(R u76 Z184 76),(R (R Z1310 u28 28) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3183 u190 190)⟩,⟨(R u76 Z546 76),(R u96 Z1580 96),(R u127 Z2420 127),Z3601⟩,⟨Z945,Z1815,(R u56 Z2659 56),Z3993⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u57 Z2926 57),Z4090⟩⟩,⟨⟨Z370,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2299 u173 173),(R u127 Z3261 127)⟩,⟨(R (R u78 Z718 78) u80 80),Z1659,(R (R Z2487 u80 80) u108 108),Z3668⟩,⟨Z984,(R Z1868 u108 108),(R (R Z2699 u120 120) u124 124),Z4014⟩,⟨(R Z1154 u151 151),Z2042,(R u121 Z2942 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4124,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),Z2052,(R u60 (R u57 Z2947 57) 60)⟩,⟨Z398,(R Z1388 u92 92),(R u101 Z2317 101),(R u127 (R u96 Z3300 96) 127)⟩,⟨(R u15 Z727 15),(R u101 (R u65 Z1692 65) 101),Z2541,Z3746⟩,⟨Z995,(R u37 Z1879 37),(R u37 (R u21 Z2720 21) 37),Z4022⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1213 96),(R u121 Z2109 121),(R Z2998 u124 124)⟩,⟨(R u65 Z447 65),(R u85 Z1487 85),Z2361,Z3412⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,Z2607,Z3868⟩,⟨(R u21 Z1044 21),(R u37 Z1910 37),Z2798,Z4042⟩⟩,⟨⟨Z148,(R u121 Z1268 121),(R Z2166 u108 108),(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u78 Z504 78),(R u96 (R u78 Z1540 78) 96),(R u15 Z2386 15),Z3517⟩,⟨Z922,Z1788,Z2646,Z3913⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1960 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4079⟩⟩,⟨⟨(R u78 Z287 78),(R Z1335 u92 92),(R Z2219 u108 108),Z3207⟩,⟨(R Z564 u79 79),(R u127 Z1592 127),Z2439,Z3632⟩,⟨Z959,Z1825,(R u60 (R u56 Z2664 56) 60),Z3998⟩,⟨(R u85 Z1112 85),Z2016,(R u121 Z2931 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),(R Z2061 u120 120),(R u57 Z2951 57)⟩,⟨(R Z404 u80 80),(R Z1392 u92 92),Z2330,Z3319⟩,⟨(R u15 Z734 15),Z1712,(R Z2562 u178 178),Z3767⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z4026⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1222 96),Z2124,(R u121 Z3039 121)⟩,⟨Z469,Z1507,Z2367,Z3445⟩,⟨Z883,(R Z1761 u66 66),(R (R Z2616 u59 59) u179 179),Z3898⟩,⟨(R u21 Z1053 21),(R u37 Z1914 37),Z2806,Z4048⟩⟩,⟨⟨Z160,(R u121 Z1280 121),Z2170,Z3168⟩,⟨Z528,Z1544,(R u15 Z2395 15),Z3524⟩,⟨(R Z932 u66 66),Z1799,Z2651,Z3983⟩,⟨(R u21 Z1080 21),(R u37 Z1971 37),(R u57 Z2915 57),Z4083⟩⟩,⟨⟨(R Z323 u5 5),Z1339,(R u37 Z2278 37),(R u127 Z3246 127)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u96 Z1647 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3641⟩,⟨Z969,(R (R Z1843 u44 44) u164 164),Z2676,Z4002⟩,⟨(R u21 Z1132 21),(R u56 Z2023 56),(R u121 Z2935 121),Z4106⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4135,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1188,(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨(R u1 Z411 1),(R u21 Z1452 21),Z2341,Z3325⟩,⟨(R (R u15 Z748 15) u143 143),Z1727,Z2588,Z3810⟩,⟨Z1022,(R u101 Z1896 101),(R u56 Z2766 56),Z4032⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),(R (R Z2140 u44 44) u170 170),(R u57 Z3111 57)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u96 Z1527 96),(R u78 Z2371 78),Z3488⟩,⟨Z898,Z1771,Z2629,Z3902⟩,⟨(R u85 Z1061 85),(R u101 Z1935 101),(R u127 Z2849 127),Z4054⟩⟩,⟨⟨(R u76 Z175 76),Z1296,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3180 u64 64) u190 190)⟩,⟨Z532,(R u15 Z1565 15),Z2413,Z3560⟩,⟨Z942,Z1811,(R u60 Z2655 60),Z3990⟩,⟨(R Z1102 u150 150),(R u101 Z1986 101),(R u57 Z2923 57),Z4087⟩⟩,⟨⟨Z359,Z1358,(R u37 Z2287 37),(R u127 Z3258 127)⟩,⟨(R u78 Z650 78),(R u96 (R Z1656 u80 80) 96),(R (R Z2484 u80 80) u108 108),Z3661⟩,⟨Z980,Z1854,(R (R Z2694 u120 120) u124 124),Z4007⟩,⟨(R u21 Z1142 21),(R u56 Z2030 56),(R u121 Z2939 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4142,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 Z1195 56),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R u65 Z437 65),(R u21 Z1467 21),(R Z2353 u14 14),Z3352⟩,⟨(R u21 (R u1 Z836 1) 21),Z1734,Z2592,Z3825⟩,⟨(R Z1037 u92 92),Z1905,Z2771,Z4038⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1251 57),Z2152,(R u127 (R u121 Z3132 121) 127)⟩,⟨Z495,(R u78 Z1536 78),(R u78 Z2375 78),Z3500⟩,⟨Z904,Z1775,Z2642,Z3907⟩,⟨(R u85 Z1066 85),(R u101 Z1939 101),(R u56 Z2863 56),Z4058⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z1311 u28 28) u154 154),Z2207,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u76 Z547 76),(R u127 (R u96 Z1583 96) 127),(R u127 Z2425 127),Z3602⟩,⟨Z946,Z1817,(R u56 Z2660 56),Z3994⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u57 Z2927 57),Z4092⟩⟩,⟨⟨Z371,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u127 Z3262 127)⟩,⟨(R (R u78 Z719 78) u80 80),(R u37 (R u1 Z1666 1) 37),Z2488,Z3670⟩,⟨Z985,(R Z1869 u108 108),Z2700,Z4017⟩,⟨(R u85 Z1156 85),Z2044,(R u121 Z2943 121),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
