import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549740404776) (lf 57349) (lf 57349)) (lf 7315365933) (lf 5436448837) (lf 9372022478413690945710)) (node (node (lf 13490069641) (lf 15034138710) (lf 13490069641) (lf 13490069641)) (lf 12282388627) (lf 14295916691) (lf 8255135803)) (node (lf 1270064576834265106) (lf 4228341815) (lf 139103322218709) (lf 3326223)) (node (lf 56628003282983) (lf 8412670172895966150788) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 1409359877) (lf 13087719478) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 15906611405) (lf 811091)) (node (node (lf 44532435656713) (lf 138553766936676) (lf 44532435656713) (lf 44532435656713)) (lf 134152566751396) (lf 134155184283858) (lf 563017030879117372)) (node (lf 4228079639) (lf 140200551866551) (lf 8523604055) (lf 3309863)) (node (lf 127005338427527) (lf 113812943986823) (lf 128108608659657) (lf 116557896908816))) (node (node (node (lf 2617319431) (lf 14362894422) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 14027448463) (lf 1859795)) (node (lf 14161207443) (lf 9076653868811560468630) (lf 1108007568553853078) (lf 2089087)) (node (lf 1351843) (lf 581699) (lf 1153045214564942032) (lf 3227973)) (node (lf 128104447402121) (lf 43985364631620) (lf 2056427) (lf 1597603))) (node (node (node (lf 40133315338247) (lf 117661166649416) (lf 40133315338247) (lf 40133315338247)) (lf 401425) (lf 123709085556937) (lf 16980549813)) (node (lf 47832446984199) (lf 8389107771) (lf 16846151899) (lf 17249059040)) (node (lf 95119098552453) (lf 97926090784102505085681668) (lf 522476937181675588) (lf 3211601)) (node (lf 1433773) (lf 876621) (lf 1135037413930401964) (lf 16912449571)))) (node (node (node (node (lf 9518817198302440767492) (lf 13087703092) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906250925) (lf 7315497029) (lf 7315529777)) (node (node (lf 9731940485) (lf 15772336214) (lf 9731940485) (lf 9731940485)) (lf 33538661834789) (lf 8043744303020015894674) (lf 16980598971)) (node (lf 12684894363) (lf 516151) (lf 16980386013) (lf 3293461)) (node (lf 56628540203047) (lf 43435608825863) (lf 60480052314150) (lf 3252619))) (node (node (node (lf 4630683653) (lf 15033876534) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 5436465223) (lf 2023669)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 34638307680279) (lf 1761367) (lf 141304224768189)) (node (lf 423372451980951566) (lf 139650796044462) (lf 140202833862875) (lf 3244331)) (node (lf 8486322024707295297670) (lf 127008023109831) (lf 128108541542600) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 3288719377) (lf 16040845519) (lf 1024117)) (node (lf 46732801122323) (lf 4094124059) (lf 6241869907) (lf 69827176415294)) (node (lf 1351717) (lf 1630403) (lf 1153045214564843680) (lf 3211591)) (node (lf 1044931881915957412) (lf 114912455614661) (lf 7315693613) (lf 14228414548))) (node (node (node (lf 9740061023700435124228) (lf 13422649416) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1466419) (lf 1008921229322191048) (lf 17114783975)) (node (lf 14429642887) (lf 8389107757) (lf 1810525) (lf 3195139)) (node (lf 125905424130181) (lf 125907840344261) (lf 128108474425509) (lf 3277149)) (node (lf 1433763) (lf 12175328519692063703106) (lf 7449927727) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 15033860148) (lf 1597573) (lf 1597573)) (lf 12684992653) (lf 7315496973) (lf 7248412720)) (node (node (lf 13758734477) (lf 15436873830) (lf 13758734477) (lf 13758734477)) (lf 270245118056103956) (lf 51132995510293) (lf 68727732019293)) (node (lf 120958896832666) (lf 1040447) (lf 16980353229) (lf 3195173)) (node (lf 88859811120685952352403462) (lf 56630687948871) (lf 128108608413863) (lf 3342715))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 11879702671) (lf 7449731143) (lf 2007219)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 34088551759894) (lf 47834259308566) (lf 141304224522429)) (node (lf 1843361) (lf 4094042145) (lf 140202699612375) (lf 3277107)) (node (lf 26940786647049) (lf 7896134315035445444742) (lf 1925227) (lf 11274616867))) (node (node (node (lf 13355786375) (lf 1925187) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 1712209) (lf 8389566565)) (node (lf 1243039680132456466) (lf 4501284810151336230938) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 55528894308389) (lf 46734412161093) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 1044931881915941000) (lf 128107132035269) (lf 68726792429645) (lf 1835171))) (node (node (node (lf 11342520455) (lf 117661971955796) (lf 11342520455) (lf 11342520455)) (lf 3959873587) (lf 5839167571) (lf 16577781943)) (node (lf 963870385950048390) (lf 139100906021045) (lf 1567320846287716428) (lf 3293443)) (node (lf 125906229436549) (lf 125907571875973) (lf 9003074085041039229124) (lf 3318163)) (node (lf 1925307) (lf 1925325) (lf 110621361574202983892762670) (lf 109962437656616)))) (node (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 14027432077) (lf 958515)) (node (node (lf 113809185431687) (lf 17047486590) (lf 113809185431687) (lf 113809185431687)) (lf 522450545680875540) (lf 522468140014665748) (lf 68726792364093)) (node (lf 6375612443) (lf 4228309039) (lf 6376087639) (lf 3326245)) (node (lf 100616656707719) (lf 98531217785703672605851654) (lf 8781695141208057757862) (lf 100065222246416))) (node (node (node (lf 13221798021) (lf 13423370312) (lf 13221798021) (lf 13221798021)) (lf 16040452263) (lf 4058707078566841466894) (lf 2023603)) (node (lf 5570207763) (lf 1107989974220161190) (lf 1108007568553951430) (lf 9445872513900345000124)) (node (lf 303139) (lf 4161142816) (lf 141302345490653) (lf 3309885)) (node (lf 26391030824968) (lf 44535120453701) (lf 1007723) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 3288702993) (lf 12396576851988690042896) (lf 7852564533)) (node (lf 47832446984211) (lf 12550824091) (lf 14832853203) (lf 9445881518900173848766)) (node (lf 88253503491431971867082756) (lf 55530236715013) (lf 59930162520133) (lf 3260747)) (node (lf 483375) (lf 1044945627757707400) (lf 139104127590573) (lf 15436374118))) (node (node (node (lf 11342520453) (lf 14227955796) (lf 11342520453) (lf 11342520453)) (lf 12282405043) (lf 5839151123) (lf 8389615707)) (node (lf 1310870) (lf 16980091061) (lf 139103053766869) (lf 3211529)) (node (lf 8412526040113556504708) (lf 125908377182341) (lf 9003074083391570215076) (lf 3342691)) (node (lf 4094042157) (lf 1794243) (lf 140203773255855) (lf 125355600674856))))) (node (node (node (node (node (lf 286725) (lf 139649252048936) (lf 286725) (lf 286725)) (lf 3984766962290204639244) (lf 6241787981) (lf 7449976913)) (node (node (lf 13490266249) (lf 125358687682646) (lf 13490266249) (lf 13490266249)) (lf 12550824083) (lf 14698602707) (lf 114248139091603012690067514)) (node (lf 12550627475) (lf 516155) (lf 15101305045) (lf 3178773)) (node (lf 30239321546759) (lf 1630279) (lf 60480052543558) (lf 3285391))) (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 3154436111) (lf 15906480269) (lf 811059)) (node (node (lf 2951695242168969052172) (lf 139653278580836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 1098981675319574692) (lf 134154714497220) (lf 4612235521360850026556)) (node (lf 6375858199) (lf 140200551833775) (lf 8523604047) (lf 3326247)) (node (lf 127005875298439) (lf 127008023060679) (lf 128108608659625) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 1835075) (lf 4764803079) (lf 4764803079)) (lf 3288719401) (lf 14966972615) (lf 1859763)) (node (lf 12013756563) (lf 1531963) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 1368227) (lf 680003) (lf 1013431976714698912) (lf 3260741)) (node (lf 128104447385737) (lf 40136872591368) (lf 1941613) (lf 13422362659))) (node (node (node (lf 40134925950983) (lf 15034024008) (lf 40134925950983) (lf 40134925950983)) (lf 97318524493969) (lf 114912724066449) (lf 16443547861)) (node (lf 12282159251) (lf 68723570860085) (lf 14967070875) (lf 17249042656)) (node (lf 125905692598437) (lf 97926681079912863791333380) (lf 522476937181675556) (lf 3244369)) (node (lf 1417379) (lf 745551) (lf 1957999) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 109963242962996) (lf 1106053) (lf 1106053)) (lf 12684992677) (lf 5167947789) (lf 7382859856)) (node (node (lf 11611021453) (lf 138552827412566) (lf 11611021453) (lf 11611021453)) (lf 33538661834773) (lf 1744981) (lf 17114816731)) (node (lf 12684845197) (lf 8523341879) (lf 139103053717709) (lf 3326229)) (node (lf 56628540137479) (lf 56630687899719) (lf 135805726957799) (lf 3187075))) (node (node (node (lf 4630814725) (lf 125356540198966) (lf 4630814725) (lf 4630814725)) (lf 4058562945784431820814) (lf 6376005711) (lf 2056437)) (node (node (lf 7674638256168252850316) (lf 139653412798566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 34088551858214) (lf 52232641372183) (lf 141304224719085)) (node (lf 1318945) (lf 4228358193) (lf 123710025162959) (lf 3260715)) (node (lf 1384489) (lf 118211393151111) (lf 128108541542568) (lf 15771762704))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 401455) (lf 14966972559) (lf 958565)) (node (lf 46732801122309) (lf 8254890043) (lf 8255152219) (lf 69826371108926)) (node (lf 29140078370853) (lf 1728707) (lf 1153045214430625952) (lf 3227975)) (node (lf 8560081976655523119240) (lf 128106595147973) (lf 8389501005) (lf 14362001443))) (node (node (node (lf 9740205138888510980100) (lf 15772221512) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3691421747) (lf 941365585509941392) (lf 17114783959)) (node (lf 14429905047) (lf 68723570810925) (lf 68725718605909) (lf 3227907)) (node (lf 99517413499013) (lf 112713432342661) (lf 130307766132933) (lf 3293533)) (node (lf 1532079) (lf 1695949) (lf 8523735119) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 14027432133) (lf 1007733)) (node (node (lf 918828891648401540) (lf 1835115) (lf 918828891648401540) (lf 918828891648401540)) (lf 522450545680990244) (lf 522468140014780484) (lf 68727732019261)) (node (lf 120958896832652) (lf 4228341815) (lf 9298167940976811344076) (lf 3227941)) (node (lf 100617059377319) (lf 56630151012359) (lf 131407143297191) (lf 10939924496))) (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 16040468655) (lf 5302181903) (lf 2056439)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 100617327796375) (lf 51682885550102) (lf 139104127525053)) (node (lf 15100813457) (lf 34088887386144) (lf 140202699579599) (lf 3309875)) (node (lf 26391030841380) (lf 8486430125394151096454) (lf 893035) (lf 11275624488))) (node (node (node (lf 10134610055) (lf 1597547) (lf 10134610055) (lf 10134610055)) (lf 3288703017) (lf 5436465225) (lf 8389566549)) (node (lf 1237015) (lf 12819341499) (lf 6376087579) (lf 9445881521099734106302)) (node (lf 55528088969221) (lf 55530505183301) (lf 15504023779) (lf 3162443)) (node (lf 385069) (lf 1044949476249747652) (lf 68726792429613) (lf 15301640227))) (node (node (node (lf 13490004103) (lf 15034122324) (lf 13490004103) (lf 13490004103)) (lf 3691405331) (lf 6107603027) (lf 16577650871)) (node (lf 10805764233) (lf 16980091067) (lf 123709890978005) (lf 3326211)) (node (lf 6641602578041397330052) (lf 125908377247941) (lf 9003074085041039229092) (lf 3162467)) (node (lf 1053944579064430754) (lf 1695939) (lf 140203773452495) (lf 116559507521576)))) (node (node (node (node (lf 1597587) (lf 138550545711156) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 14832738501) (lf 1007715)) (node (node (lf 113811198713999) (lf 126459138850916) (lf 113811198713999) (lf 113811198713999)) (lf 103366241173668) (lf 121510330785989) (lf 563017031416119388)) (node (lf 4228128791) (lf 69823216672815) (lf 8523604059) (lf 3211559)) (node (lf 127005875314855) (lf 98531217821735768159698950) (lf 9076843046387410583718) (lf 9664225296))) (node (node (node (lf 882795696314450053) (lf 14227767363) (lf 882795696314450053) (lf 882795696314450053)) (lf 12819226767) (lf 14027448519) (lf 2056419)) (node (lf 3422740499) (lf 1107989974220161174) (lf 999917328870719638) (lf 9445872513899808129212)) (node (lf 319523) (lf 4026925088) (lf 123710025212065) (lf 3350935)) (node (lf 92919941079177) (lf 40136939708425) (lf 1941739) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 3288670225) (lf 123709085573321) (lf 7852433461)) (node (lf 3691175943) (lf 16845856923) (lf 16846135515) (lf 9408965512754617893054)) (node (lf 88255274378863047984037892) (lf 55531042086981) (lf 59930162520101) (lf 3293515)) (node (lf 876591) (lf 1044949476249747592) (lf 130307497500845) (lf 1925155))) (node (node (node (lf 13490004101) (lf 15772319828) (lf 13490004101) (lf 13490004101)) (lf 12550840499) (lf 102157552558725185994768402) (lf 8389615675)) (node (lf 1228936) (lf 16980091053) (lf 14832853205) (lf 3227913)) (node (lf 1368103) (lf 8412670172896167502018) (lf 9003074085041038983332) (lf 3178861)) (node (lf 7315267629) (lf 1925339) (lf 1144045712696983758) (lf 126455112319016))))) (node (node (node (node (node (lf 155655) (lf 100067638165556) (lf 155655) (lf 155655)) (lf 11879686309) (lf 7315529805) (lf 7449976881)) (node (node (lf 7379454313395251101828) (lf 126458199326806) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6863008549520194945170) (lf 14430134419) (lf 17114833147)) (node (lf 14698111123) (lf 8523341883) (lf 139103322218701) (lf 3227925)) (node (lf 56628540153895) (lf 47834058006599) (lf 60480052543526) (lf 3309935))) (node (node (node (lf 4630585349) (lf 116560447045686) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 8707854109071898083468) (lf 679987)) (node (node (lf 2951695242168969035784) (lf 15435915366) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 134153036538020) (lf 1098999269653364932) (lf 563013732344234044)) (node (lf 279240770828025870) (lf 105015844192430) (lf 12913288357382577635406) (lf 3162411)) (node (lf 6715398561535624495238) (lf 118210990497927) (lf 128108608430249) (lf 15033565200))) (node (node (node (lf 2617434119) (lf 1835203) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 16040714439) (lf 1728691)) (node (lf 14161240211) (lf 4228358203) (lf 1794139) (lf 69827176546398)) (node (lf 1466531) (lf 811075) (lf 1153045214564941984) (lf 3293509)) (node (lf 128104984289417) (lf 43985364631560) (lf 8389501029) (lf 13423108168))) (node (node (node (lf 40134925950981) (lf 125357748158536) (lf 40134925950981) (lf 40134925950981)) (lf 97318390276241) (lf 123709085556881) (lf 16443547829)) (node (lf 14429642899) (lf 4094074925) (lf 14698569883) (lf 3162371)) (node (lf 99517145063557) (lf 97926681115943859833552900) (lf 522473088689405988) (lf 3277139)) (node (lf 1532077) (lf 876623) (lf 8523735143) (lf 17046683683)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 11611185293) (lf 7315628109) (lf 7382859824)) (node (node (lf 13758505101) (lf 139652339056726) (lf 13758505101) (lf 13758505101)) (lf 29140480991253) (lf 51132995625029) (lf 17114816699)) (node (lf 103364831690892) (lf 516143) (lf 14832804045) (lf 3293467)) (node (lf 88858040197222780681601030) (lf 47833655336967) (lf 131407277777095) (lf 3219847))) (node (node (node (lf 2508919334607006007301) (lf 126456051843126) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11879702695) (lf 7449747535) (lf 2007267)) (node (node (lf 7674638256168252850312) (lf 16912449643) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 34088551858198) (lf 51682885648454) (lf 141304224653533)) (node (lf 270353) (lf 4228358177) (lf 140202833862871) (lf 3309867)) (node (lf 26940786663461) (lf 127007486173319) (lf 128108541313192) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 3288719377) (lf 16040714383) (lf 958549)) (node (lf 1243022085866012676) (lf 4228341811) (lf 6241869851) (lf 141304358756543)) (node (lf 55528357437477) (lf 1859779) (lf 1859683) (lf 3260743)) (node (lf 1044928033423917192) (lf 110514274869385) (lf 8389500973) (lf 14362632278))) (node (node (node (lf 9731907719) (lf 138551887888456) (lf 9731907719) (lf 9731907719)) (lf 3959857203) (lf 1008921229322190992) (lf 17114783927)) (node (lf 118209782145171) (lf 11658900734477227950124) (lf 68725718556749) (lf 3252619)) (node (lf 125906229502117) (lf 125908377215173) (lf 128108474179749) (lf 3342685)) (node (lf 1925295) (lf 1679555) (lf 8523735087) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 14832771277) (lf 958563)) (node (node (lf 1140973575) (lf 1925344) (lf 1140973575) (lf 1140973575)) (lf 522450545680990228) (lf 522468140014780436) (lf 68727731888189)) (node (lf 2214813719) (lf 69823216705591) (lf 1826911) (lf 3260709)) (node (lf 96218610196615) (lf 56630687883271) (lf 9076870068535266394310) (lf 92368640737296))) (node (node (node (lf 11074117765) (lf 139650191573046) (lf 11074117765) (lf 11074117765)) (lf 12819226791) (lf 7449862223) (lf 2023651)) (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 105015642742935) (lf 122609976631495) (lf 9445872513900345131228)) (node (lf 15100813457) (lf 4161241136) (lf 1008928926708973774) (lf 3195197)) (node (lf 22542538801160) (lf 8486466157489704943750) (lf 909419) (lf 12080021539))) (node (node (node (lf 11208351879) (lf 1925315) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 5436448841) (lf 8389566517)) (node (lf 3691175955) (lf 12685107355) (lf 4501428942933745877018) (lf 9445881521099733975230)) (node (lf 55528894341157) (lf 55531042054213) (lf 8634112179769926238370) (lf 3195211)) (node (lf 483373) (lf 936859236700815496) (lf 110016824868412175078228012) (lf 15302156388))) (node (node (node (lf 9731907717) (lf 125358553464916) (lf 9731907717) (lf 9731907717)) (lf 3959840787) (lf 5704933395) (lf 2056315)) (node (lf 10738647176) (lf 12685058221) (lf 139103322218715) (lf 3350935)) (node (lf 8412490009117514285188) (lf 117111747289221) (lf 8707908163813707907236) (lf 3228003)) (node (lf 1417261) (lf 1794255) (lf 140203773452463) (lf 117659019165736)))) (node (node (node (node (lf 873787397950718084) (lf 139650057355316) (lf 873787397950718084) (lf 873787397950718084)) (lf 4228259887) (lf 15906480325) (lf 1007699)) (node (node (lf 113261375774854) (lf 15301697636) (lf 113261375774854) (lf 113261375774854)) (lf 1098981675319574692) (lf 1098999269653364932) (lf 563017031416119356)) (node (lf 6375612439) (lf 8523341879) (lf 69825364418639) (lf 3227943)) (node (lf 127004935774343) (lf 118211393167559) (lf 9076870068535266164902) (lf 13087408144))) (node (node (node (lf 1105927) (lf 14228676692) (lf 1105927) (lf 1105927)) (lf 16040583343) (lf 14966989007) (lf 2056403)) (node (lf 10403111059) (lf 1107986125593821334) (lf 1108007568553951382) (lf 9335178535360133824700)) (node (lf 417827) (lf 1597507) (lf 141302345474257) (lf 3178821)) (node (lf 128104447402149) (lf 44535120453641) (lf 1958123) (lf 1597475))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 401449) (lf 114912858284177) (lf 16980549861)) (node (lf 5838659591) (lf 1548349) (lf 14832853147) (lf 141304359002337)) (node (lf 88255274414894044026257412) (lf 46734412128261) (lf 55531981545509) (lf 3342667)) (node (lf 876603) (lf 1044949476249731208) (lf 139104127393965) (lf 1335403))) (node (node (node (lf 110512261111941) (lf 138552693194836) (lf 110512261111941) (lf 110512261111941)) (lf 12148170899) (lf 14430150867) (lf 8523833435)) (node (lf 10738647176) (lf 1135011022429913260) (lf 16980353243) (lf 3326217)) (node (lf 30239724216359) (lf 7822338331541218279556) (lf 1892455) (lf 3309933)) (node (lf 4094009381) (lf 1053962173398220994) (lf 1076488969238724782) (lf 11275165736))))) (node (node (node (node (node (lf 286727) (lf 12080144436) (lf 286727) (lf 286727)) (lf 12685025453) (lf 6241755205) (lf 7449747505)) (node (node (lf 1155085) (lf 14362173526) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 14698569875) (lf 16980599003)) (node (lf 119859250946194) (lf 4228309039) (lf 15101305037) (lf 3277077)) (node (lf 56627600613383) (lf 56630151028807) (lf 56631426072614) (lf 3342703))) (node (node (node (lf 2483200005) (lf 117659958689846) (lf 2483200005) (lf 2483200005)) (lf 4228243471) (lf 1695823) (lf 549502932790951986)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 134155184283844) (lf 141304224768237)) (node (lf 423372451980984334) (lf 1144019321196298414) (lf 123710025195735) (lf 3195179)) (node (lf 8486285992611741450374) (lf 127007083520135) (lf 128108474212521) (lf 125353990062096))) (node (node (node (lf 4764917767) (lf 15301640259) (lf 4764917767) (lf 4764917767)) (lf 3288719401) (lf 13893165199) (lf 9224480056518695862450)) (node (lf 945853788618670227) (lf 4094124083) (lf 6376104027) (lf 69827176546366)) (node (lf 1859747) (lf 1614019) (lf 9445746397716005126304) (lf 3342661)) (node (lf 792726454291169416) (lf 43985364615176) (lf 7315693645) (lf 14227767331))) (node (node (node (lf 40134926016521) (lf 126457259802696) (lf 40134926016521) (lf 40134926016521)) (lf 97318457409704) (lf 123709085524113) (lf 16443416757)) (node (lf 12282159239) (lf 8389107765) (lf 9224371956933029675162) (lf 3187075)) (node (lf 125906229469349) (lf 117111747322053) (lf 522476937181429796) (lf 3178845)) (node (lf 1925293) (lf 876635) (lf 7449927759) (lf 17046986878)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 15906218149) (lf 6241755149) (lf 7382630448)) (node (node (lf 13758472325) (lf 15302656100) (lf 13758472325) (lf 13758472325)) (lf 33538661720085) (lf 51132995624981) (lf 2072701)) (node (lf 120957017735308) (lf 8523341871) (lf 16980353237) (lf 3178789)) (node (lf 88859811084653856798556166) (lf 56629748359175) (lf 131407277777063) (lf 3309947))) (node (node (node (lf 9463472261) (lf 12214689846) (lf 9463472261) (lf 9463472261)) (lf 12819243183) (lf 6375989319) (lf 2007251)) (node (node (lf 7674638256168252833928) (lf 16913358972) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 30239925518358) (lf 51682885648406) (lf 141304224653501)) (node (lf 1319057) (lf 4228259873) (lf 140202833862863) (lf 3326251)) (node (lf 22542605918217) (lf 127008023044231) (lf 128108407095464) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 876611) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 8781650092566125265038) (lf 958517)) (node (lf 1243039678052057092) (lf 8254906427) (lf 6376087635) (lf 140203773386943)) (node (lf 29139809902597) (lf 1613893) (lf 6913040483) (lf 3293511)) (node (lf 1044931881915957384) (lf 128106595147913) (lf 7315497005) (lf 1835043))) (node (node (node (lf 110510650499207) (lf 139651399532616) (lf 110510650499207) (lf 110510650499207)) (lf 3557187603) (lf 1728595) (lf 16577781975)) (node (lf 118209782145159) (lf 12685107381) (lf 1567303803656110156) (lf 3260675)) (node (lf 125905692565637) (lf 117111478853765) (lf 130307497435301) (lf 3211615)) (node (lf 1532067) (lf 1794253) (lf 69826438291503) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 8707709976289488437388) (lf 15906513101) (lf 958547)) (node (node (lf 9961593105863934074886) (lf 16913268860) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 522446697188851732) (lf 522464291522641940) (lf 68727329366109)) (node (lf 4228128795) (lf 8523341883) (lf 69825364451415) (lf 3309861)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 9076870068535266394278) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 7449731087) (lf 2023635)) (node (lf 3422724115) (lf 855784546461073558) (lf 122609976533143) (lf 9445872513900345131196)) (node (lf 1335331) (lf 4161241120) (lf 1144037465621479630) (lf 3277117)) (node (lf 26391030841352) (lf 1646665) (lf 876643) (lf 12080930868))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 401453) (lf 5436416017) (lf 7852564565)) (node (lf 5838659603) (lf 12819325083) (lf 14967087323) (lf 9445881521099197104318)) (node (lf 55528894275589) (lf 46734143692805) (lf 1876069) (lf 3244363)) (node (lf 876589) (lf 8560226109437932765320) (lf 139104127590605) (lf 15435874339))) (node (node (node (lf 110510650499205) (lf 126458065109076) (lf 110510650499205) (lf 110510650499205)) (lf 92484965266054652776169490) (lf 6107619411) (lf 8523849851)) (node (lf 10738647176) (lf 139100905971885) (lf 15101305051) (lf 3178761)) (node (lf 8412526037914533249156) (lf 125907840311429) (lf 9003056068993060733092) (lf 3309923)) (node (lf 3288703013) (lf 1925327) (lf 131407143362735) (lf 15033761832)))) (node (node (node (node (lf 1089541) (lf 12214362166) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 13758931085) (lf 1007667)) (node (node (lf 1187857) (lf 15772450916) (lf 1187857) (lf 1187857)) (lf 134153036538034) (lf 120960574963908) (lf 563017031415988284)) (node (lf 6375858209) (lf 8523341871) (lf 6376054863) (lf 3260711)) (node (lf 127005875364007) (lf 127007486189767) (lf 9076870067985174806694) (lf 109960827043856))) (node (node (node (lf 1543577607) (lf 14362001475) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 16040730831) (lf 2056371)) (node (lf 12013723795) (lf 1107989974220062870) (lf 1108003719927611542) (lf 9445872510601273245884)) (node (lf 811043) (lf 565315) (lf 123709890896033) (lf 3195205)) (node (lf 128104984289447) (lf 44535120437257) (lf 1925347) (lf 1335363))) (node (node (node (lf 1122313) (lf 116561655005256) (lf 1122313) (lf 1122313)) (lf 3288670225) (lf 123709085573265) (lf 16980549845)) (node (lf 5838921751) (lf 4094124085) (lf 14967070931) (lf 17249059068)) (node (lf 99517413531813) (lf 55531042021381) (lf 59930162274341) (lf 3178833)) (node (lf 10994736881380318609442) (lf 647245) (lf 1067481769849749676) (lf 1925283))) (node (node (node (lf 11342585993) (lf 139652204838996) (lf 11342585993) (lf 11342585993)) (lf 12550856883) (lf 14698586323) (lf 8523833403)) (node (lf 1310856) (lf 1564735) (lf 123709890928845) (lf 3293455)) (node (lf 25841275035655) (lf 8412634141899923931268) (lf 56631493189671) (lf 3342701)) (node (lf 7315234853) (lf 1679437) (lf 1144045712696787118) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcda341c5b90d05 0xe2c25648b78612 0xadc31c82be9173 0xa6c31882a4856f) (w 0x5ae0b582f50537 0xa6a152c2790575 0x19dc36442bf82ca 0x12ba45ec31d1177)) (q (w 0x83408648bf88e2 0x187424948c18416 0x187436448c38d36 0x231e0f58106918b) (w 0x24a1ebc5a507ad 0x18ac35d48c9883e 0x14cc25c46bb8d7e 0x188c15746bf8cd6))) (q (q (w 0xe2c25948cb8b0e 0x1b4c11c82c0919b 0xbcc17d81f30646 0x18b42bd48cf8d76) (w 0x190c2cb45758aea 0x1794363457b8c72 0x18dc31e86d091a3 0x44c16a810691a7)) (q (w 0x187c15648d5821e 0x12ba46cc6c911af 0x18bc24f48db8c4a 0x18f4250449f894e) (w 0xab2253c65f0d6a 0x237e06f88dd84d6 0x238632f86850d69 0xa0e1418281064d)))) (q (q (q (w 0x12f2193c4710929 0x19dc34f48e38cd6 0x239e06f84b091cb 0x12ee25d86370981) (w 0x128a260c52b073a 0x1e0c38f48e986de 0x23ae31986b48e3f 0x1ae2476c54f0b05)) (q (w 0xbdc35c48ef8d0a 0x172478c6dd0d0a 0x18842b2405d874a 0x23d62d3857091e7) (w 0x12fa47bc3a30b35 0x19dc36248f98746 0x23f6135829691f7 0x12b447fc61d0d89))) (q (q (w 0x126632684989203 0x1b1a481c3670939 0x1a1435b49058cee 0x242633384a0920f) (w 0x1b22485c3a50975 0x1b74477490d8616 0x23f632788fc91df 0x89e11382230555)) (q (w 0xce2487c367093d 0x170c35e491185fe 0xa6430c82909227 0x198432f880c8523) (w 0x24562f2860e8533 0xfa439687710eb5 0x9f414f491783be 0x10cc21b89009233))))) (q (q (q (q (w 0x10de1d2801c8867 0xaea480c15f0535 0x1bd4397491b85fe 0x11f4250472f83be) (w 0x247e33682ba923b 0x1592490c199056d 0x198435c49238c46 0x197c250492585f2)) (q (w 0xf6420983da924f 0x24ae10281f29253 0x24b61b3850d093d 0x197c497c2f9053d) (w 0x24ce19081f29263 0x159221bc349086d 0x50c0e649358a9e 0x170c35d49378282))) (q (q (w 0x242e293890a9273 0x1b2249dc13101ed 0x191415e493d8cfa 0x1a1c273493f8c6e) (w 0x250e33682bc9283 0x77a4a2c625092d 0x1794365472d8e5a 0x25262848924928f)) (q (w 0x233c4a5c6310d69 0x121c08284e6919f 0x253e2f28582929b 0x231425749518a9e) (w 0x255633982bc92a7 0x255e0a181450f76 0x24be13c8661125d 0x20d407380e30039)))) (q (q (q (w 0x20407b495990ba 0x2576095833a92b7 0x4ac4afc05f01fd 0x258e1bc84a292c3) (w 0xaaa4b2c3090669 0x98419d49678616 0x25ae1b6857692d3 0x6ca4b6c1070221)) (q (w 0xc4419c496f8292 0x25ce34286d092e3 0x1ca44bac7890dd5 0x83c2f049778012) (w 0x7ca4bcc5710aee 0x1d5a4bdc2f105ee 0x25d61f4800912ea 0xa4a4bec37912f1))) (q (q (w 0x1e243ab497f84d6 0x260e30d85629303 0xa7a4c2c5d70ae1 0x9ac155498785ba) (w 0xbcc17d81f29313 0x1bce37a86f29317 0x158237ac27d018d 0x263e249898d8c42)) (q (w 0x6ca4c8c27f0c8d 0x9fc0f9499382a2 0x265e33b869a932b 0x191a4ccc30b1311) (w 0x5442b2499b8d0e 0x267e2e2882a933b 0xce24d0c2e70529 0x1a340f949a384ba)))))) (q (q (q (q (q (w 0x269e173833a934b 0x1a724d4c5cd0d39 0xd5424949ab8c0a 0x1bb43758008935b) (w 0x202c1aa88128dd7 0x20ac1aa88228ddb 0x26c6204869a935f 0x50c0cf89950575)) (q (w 0x26d613c829c9367 0x1b1a4dbc19703e5 0x25dc0ef49b985fe 0x26ee0b689b492ef) (w 0xaaa394c72903bd 0x186c2b049bd8c46 0x1d5e3ab83e8937f 0x270617a82ef03e5))) (q (q (w 0x124c4e1c61d0d3d 0x271e1aa83c0938b 0x264a4e4c63f0545 0x82c14f49cb84ba) (w 0x30e0618284939b 0x15ca4e7c0890225 0x187c36449d18bb2 0x1b9c372800893a7)) (q (w 0x1b9e06984b28dcb 0xac24d2c5c11349 0x1a1436949d58612 0x276613582ae93af) (w 0x15da4edc4e90941 0x189425849dd86f2 0x19442e2869a93bf 0x278e28a84bc93c3)))) (q (q (q (w 0x1a7a4f2c08b0155 0xde424f49e78c3e 0x1204140864693d3 0x27b603a80a893d7) (w 0x1282081c1030651 0xc244c449ef8a1e 0x27ce23e84bc93e3 0x1a724fac4e90d35)) (q (w 0x3d24fbc5cd05d6 0x8dc05349f980be 0x27b604489ec93f7 0x3fa16ac2d505f9) (w 0x9843cc49fd8106 0x2806060848893ff 0x150a501c34f093d 0x11f42514a058876))) (q (q (w 0x28260958336940f 0x1484505c3110d91 0x283e3118562941b 0x8dc04e4a11852e) (w 0x215450086469427 0x28062e083fb0b7e 0x285625886210b05 0x1adc31f82050539)) (q (w 0x17943624a178412 0x7840f283289433 0x28762fa81f29437 0x12e250fc52b0971) (w 0x12fa510c4830a4e 0x288e33980ed090a 0x1e5a512c34f0af1 0x195c24b4a2788ae))))) (q (q (q (q (w 0x28ae2a785849453 0xaf239fc78d0e7d 0xa6a516c05900b6 0x11142ff4a2f8292) (w 0x28ce31085869463 0x69a51ac5530b2d 0x13c07e4a37846a 0xaec5168a369473)) (q (w 0x28de07584bf057a 0xa8251dc5e50b09 0x22f251ec0ff0062 0x186c2c14a3f8a42) (w 0x1414230854a9483 0x29161dc84929487 0x28dc4abc0eb12ad 0x149c27b8544946f))) (q (q (w 0x8b407381a6948f 0x292615c82bb0286 0x1a72525c07b01fd 0x17142b34a4d8b8a) (w 0x12fc2c882bc949f 0x13a424f4a5181d6 0x295622b83c694a7 0x67c15c4a5780ce)) (q (w 0x296e1c5858694b3 0x19244724a5d8a9e 0xe2c51984b094bf 0x298e2f186c494c3) (w 0x161a532c4e914bd 0xd3c2124a678706 0x29ae29088ba94d3 0x21f2536c5e30b29)))) (q (q (q (w 0x692537c6490c9a 0x29c611a82b500ae 0x12c2539c5e510ed 0x8bc4954a758716) (w 0x29de028859a9257 0x16b253cc5e511f5 0x148445f4a7b8b3e 0x167c31d86d294fb)) (q (w 0x190c14e4a7f8cd2 0x190c1504a818c5a 0x19bc2cf4a838c5a 0x2a1e3338a06950b) (w 0x22544c4170a95 0x14b425d46f38de6 0x2a3603383c69517 0x2222547c4570c21))) (q (q (w 0x2a4606980eb14fa 0x1eba549c1a30579 0xe2c2c44a9584be 0x2a661698328952f) (w 0xa82499c3231265 0xae254dc66502e2 0xc8c3698a9d8472 0xaf254fc66d0d0a)) (q (w 0x2a8613c82a5046a 0x2a6252cc67114b1 0xf6a54cc2a51542 0x27341504aa3874e) (w 0x2a9629688e2939b 0x2a9e006800b01e1 0x5ec554c2ff056d 0x2ab62f2860c9557))))))) (q (q (q (q (q (q (w 0xa92517c2dd145d 0x153c2c34aaf9266 0x2ace33a86bc9563 0xa7a55ac6771419) (w 0x2aba54cc2791532 0x2a7c4bd4aaf8cda 0x15c15c4ab784f2 0x255e15389569573)) (q (w 0x151255dc5010941 0xe0c5364abd8a2a 0x2afe01984a294db 0x2b06258838307a9) (w 0xd8c1f489810e81 0x2b0e06f88329303 0x1b5e36b86330db1 0x1b6643683551141))) (q (q (w 0x2b1601a820d02e9 0x284a464c0371191 0x50c538405580aa 0x29c60a08ac49427) (w 0x1802142c1450509 0x16f42fd46018b7a 0xed61a483b48bf7 0xeca2fec5bd0bf9)) (q (w 0xd342aa43b38692 0xec61a483b08aab 0x12221bdc34706f5 0xd1c1c044898696) (w 0xdf61a3837c8703 0x6921bfc34706fd 0x50c0d441a58286 0x69e0a181a68353)))) (q (q (q (w 0x177a2ffc5bd0bfd 0x16ec2f045df8b76 0x5d60a081748bc3 0x5da0b9c14102e5) (w 0x5040bc41778282 0x30e16c80c282f3 0x28c216cc1411255 0x16cc2ea492b8b7a)) (q (w 0x63609d818c8bab 0x63a0c8c13b0321 0x4f413b418f8276 0x11ee1a1847a84ef) (w 0xd8a1b2c33f06c9 0xd041cb4363867e 0xe6e1a0839a872f 0x5621ccc3410731))) (q (q (w 0xcfc1b041598272 0x17c62da85f086c3 0x56a2a8c5b70aa1 0x4e40ae415b8272) (w 0x23c633088f082bb 0x25aa4acc7e712b1 0x19744e8496b8cc6 0x27b609789ec93a3)) (q (w 0x128a4eec66313b9 0x19644ce4a318cce 0x2b1606f89d4933b 0x26ca50bc2f7142d) (w 0x147421949b38ce2 0x25f6331897c8867 0x2942563c6530d35 0xa9c51b4a518cde))))) (q (q (q (q (w 0x233e34288ce946f 0x22378c6f10011 0x1bbc00446e98dd2 0x1bbe39281de8013) (w 0x77a392c72703bd 0x1cc413b41df8e56 0x9de39982768e4f 0xfa2395c75307d1)) (q (w 0x1d641f447318eaa 0x1d4e3ad83e88e67 0x11ea1f4c75d07d1 0x1dd42a8447b8eca) (w 0x1d663bc85508eab 0x15423adc7770aa1 0x1e4434145518ee6 0x1a0e3c786828ebb))) (q (q (w 0x1caa377c78b0ddd 0x1e2c2a8472b8f16 0x1c463c687108aa3 0x1ba239ac78d0e69) (w 0x1e3439246e98f1a 0x1cc63c687308e4b 0x1c1237dc7890df5 0x1e2438947058f12)) (q (w 0x1c763c4871c8e27 0x1d2a3a0c7890e81 0x1e243aa474b8f12 0x1c563c187148eab) (w 0x1d323a1c7830e85 0x1e0c004474d8f06 0x77e3c181de8013 0x1bfa399c7830e65)))) (q (q (q (w 0x1dc438446ff8ee2 0x1c363b8870c8e13 0x1d3a3a2c7710e89 0x1dc43b5474f8ee2) (w 0x1bc63b886f08ecb 0x1c023a9c7710ea5 0x1cec38c47018e76 0x1c8e39d87228e33)) (q (w 0x1c2a37ec73b0df9 0x215400e470b8e76 0xfce1f9801c8e77 0x721a5c34b0039) (w 0x1ef400e4347868e 0x1dc6429801c8ed7 0x7219ec33d0039 0xd3400e43498692))) (q (q (w 0xfb61f6801c869b 0x721fcc3f90039 0x212400e47738fde 0x1dde41c801c8eeb) (w 0x723bcc83d0039 0x217400e478390b2 0x1e2e420801c8f13 0x723c6c8210039)) (q (w 0x211400e478f909a 0x1ef6404801c8f23 0xff200ec79d0039 0x1f041fe401b8036) (w 0x4600883fc8f3b 0x1e7200bc01707f9 0x1f7c39d43fd8fbe 0x15560a385548e77)))))) (q (q (q (q (q (w 0x1daa061c1450185 0x1f743b8476b826e 0xcf63df833c8ee3 0x1d621a6c1470699) (w 0x4fc3ad4759827e 0x154609f85508eb7 0x1dca3aac13f0ea9 0x1f543ba47738f66)) (q (w 0x1dde3e287768eeb 0x1e0a3bcc7c90ef1 0x1f9c3c447838fc6 0x1e2e3e6878a8f13) (w 0x1e3a3c6c7bb0f19 0x1f443c8478f8fb2 0x1e763db87bc8f23 0x285a00ec7930039))) (q (q (w 0x26cc15b47938cc2 0x1f0600988c68f7b 0x233a3e2c673146d 0x188c14b47ef8cda) (w 0x20860a88a109013 0x1a9441cc5c30af1 0x128c2748641107b 0x237a420c663093e)) (q (w 0x5442b348458612 0x213649182929093 0xdbc1a5485382a2 0x1404250849f0902) (w 0x9b44bb48558cbe 0xa540a7885984de 0xc40ba485d8522 0x233e15089cd118f)))) (q (q (q (w 0xd1a429c65910a5 0x2932491c0e701c6 0x37c15649b38caa 0x293250bc3091423) (w 0x19c42cd4a378ca2 0x1ae2564c19b149b 0x2b362ef8acb8426 0x128424f841d0c7a)) (q (w 0x1404253c4a70cbe 0x2b4618e88de959f 0xa82569c26b0529 0x24cc48f4ad584fa) (w 0x2b66188833695af 0x98456dc5c5151d 0x202c1c5881495bb 0x1b5411e832495bf))) (q (q (w 0x1baa570c68512e6 0x12bc2598479071a 0x147c28c875295c7 0x2b9e2f2881495cb) (w 0x2ba6451835510dd 0x2bae18883091069 0xa82576c2610671 0x198413c8aef82ca)) (q (w 0x24fc0cc834a95e3 0x2b3656686b495e7 0x2bd6324864b1141 0x242457bc481068d) (w 0xc244114af9893e 0x192c327881295f7 0x39c071877295fb 0x2c0606f88be95ff))))) (q (q (q (q (w 0x2c0e07380e30f39 0x2c160a886590525 0x2c12583c34f0949 0xab24d9c9b30c3e) (w 0x8ec0534b0984d2 0x1cf41b04b0b845e 0xa6c5388112961b 0x158c30d869a961f)) (q (w 0x11cc4ba4b118ca2 0x5242b2497588ea 0x195c24986210536 0x2c5610785de9627) (w 0x25da58bc9450529 0x1b5258cc181030e 0x178c3064b1b8d0a 0x2c7e18e82ac963b))) (q (q (w 0x153c2f281850b09 0x2c8e0c28a2a9643 0x2c962f185150da1 0x1832593c25d0675) (w 0x6ca594c5b30b6a 0xd32595c13b0272 0x1df42ea4b2d807a 0x9cc156477d8ea6)) (q (w 0x2cc63358b1a965f 0x177a599c4e91271 0x178c3074b358842 0x2ce631282ac966f) (w 0x77e17681df0e6d 0xdfa39bc3090671 0x2cee20e82a30072 0x236259ec1850b0d)))) (q (q (q (w 0x12e425f851501a6 0x2d061ce86be967f 0xaaa481c50b1205 0x34c25e4b438c3e) (w 0x2d1e0c182ae968b 0x22cc00880170f11 0x22403b80ae9693 0x2d3627484949697)) (q (w 0x182a5a7c5c30c15 0x1f4a5a8c5b30b6a 0x2d4e09c813f0ac6 0x15825aac64b0acd) (w 0x211c42b8b578b8a 0x22b25acc33f068a 0x2d6e2d985b90d3a 0x2d7620f803706fd))) (q (q (w 0xce25afc2710c4d 0x19ec34f4b61861a 0x2d9633586da96c7 0x2d9e2f481810b09) (w 0x2da610e821f0d8d 0x2dae1a1833f0925 0x2db610e821f0d95 0x2dbe24a86250555)) (q (w 0x87410d8b4316d1 0x19bc1d184b89687 0x2dce13c829e96e3 0x161a5bac5b70ac5) (w 0x86c1584b778c46 0x7e43524b79843a 0x17441ad898e96f7 0x2d8e1708b6296fb)))))))) (q (q (q (q (q (q (q (w 0x10045bfc9bf0d35 0x11c2c34b818ba2 0x87c10d8a2a9707 0x2e1e2a78562970b) (w 0x125424c835b12e9 0x10d42c14b8996d6 0x2e0e0228b829717 0x15825c6c2ff0555)) (q (w 0x10342b34b8f8a9e 0x18fc35c4b91880e 0x16d43624b938546 0x19fc3644b958b72) (w 0x10342b04b97860a 0x2e4e3308b929733 0x2e0a5cdc3a30b29 0x11f42524b9d8a9e))) (q (q (w 0x2e862e186b4973f 0x2dd25d1c5d30acd 0x7e434e4b758b66 0xc1419b4ba58ba6) (w 0x2ea62ad8626974f 0x26fc34e4bab8d22 0x2ebe01c8346975b 0x2ec61708303066d)) (q (w 0x2e962e989831749 0x2dea5d9c0270369 0x1b8c36a4b7b83f6 0x2ede23e88f8976b) (w 0x1b225dcc17b036d 0x5045d74bbb85fe 0x2ef60a48566975f 0x2efe2008405131d)))) (q (q (q (w 0x2f062d985b70ac1 0xb025e1c67f0d8d 0x6c1a44bc582f6 0x100420288c2978f) (w 0x2f2e33c869e9793 0x1cb25d3c2e1174d 0x1e2a5e6c243049e 0x222400d8011002e)) (q (w 0x2f462398492979f 0x2dc2344c6890d79 0xe0c25d4bd388fa 0x2f5e1d183da97ab) (w 0x1284251841b06fd 0xf0a5edc00d17b3 0x5fc0db4bdd869e 0x2f8600b8bae97bf))) (q (q (w 0x130a5f1c01106fd 0x6c5a44a6794ce 0x10ec2344b499166 0x2f9e31f82a097cb) (w 0x2f1e1ce83a5178d 0x2fa6494838107b1 0x69246cc30b11b1 0x2fae2cd85950472)) (q (w 0xf4a2aac5bf0aa9 0x17f25f6c3db0066 0x2cc44b98bef847a 0x12ec06982b097e3) (w 0xdac23183d497e7 0x12141a5407780ee 0x2fd6046811286d7 0x1b6a5fbc6750d3d))))) (q (q (q (q (w 0x1c640ac4bf9864a 0x2d861248b608e33 0x2fee09d813d055d 0x15825c5c3871715) (w 0x2ff632883530ba2 0xdfa5ffcb6b1075 0x1241cb4c01883a 0x2df63288b7c872f)) (q (w 0x300e18381890555 0x160a602c18b055d 0xf02603c42d0852 0xf0441b4c098706) (w 0x12e2605c341067e 0x7fc0ac4c0d8a62 0x3046173869c981f 0x1634609c4450765))) (q (q (w 0x110c25b83b0982b 0x3042444c1780b2 0x306e1b681749833 0x22e260ec0e1031d) (w 0x116c2a44c1f8c3a 0x308e33689d69843 0x127a612c5150d91 0x19c45494c278a02)) (q (w 0x30a62e28bac9527 0x17145d6c6511759 0x3e2616c3551857 0xd541e14c2f81d6) (w 0x30ce02883b29863 0x3ea53bc04f14ed 0x30a261ac2bd009e 0x12f2614c65905ce)))) (q (q (q (w 0x1d407f4c3781d6 0x3ac49f84be9873 0x30f6039834a9877 0x1dca61fc4430765) (w 0xe1c2c14c4180ea 0x22ec4004c438bce 0x311e332829e988b 0x312601c856d02e9)) (q (w 0x312e07c804d01fd 0x15da60dc36f1835 0x1cf41b14c4d9506 0x27340ba4c4f8dca) (w 0x17b433f891698a3 0x12b436586c90862 0x3156333829e98a7 0x26b262bc9f9078d))) (q (q (w 0x1d407a4c598cae 0x2a7611e8a9c98b7 0x17f262ec47d097d 0x15c0d34c5f8892) (w 0x318e2f586c498c3 0x17ac1c284330871 0x10e63288b568867 0x1b5c36a8a9d1349)) (q (w 0xd542b24b579266 0x319e1b6849c98cb 0x31724ddc2f51375 0x9843074c5d81de) (w 0xba45bd833a98d3 0x131c267849496f7 0x4ec09e82aa98d7 0x26ce17389b298db)))))) (q (q (q (q (q (w 0x2eba637c07901fd 0x31c614d829f04fa 0x189a4d5c9ab0d8d 0x1a3c5ac4c7384d6) (w 0xdbc24f4b598c92 0x12f431484a098eb 0x224097811298ef 0x31ee16e88b698f3)) (q (w 0xd1419f864b0ac1 0xd0c1a088e698fb 0x11442338c0a91cf 0x3206099854298ff) (w 0xce4130879b18fe 0x31ec477885b0616 0x215c42184dd09c6 0x1e6c63f854298f7))) (q (q (w 0x1374271812b025a 0x137427284a09907 0x210c6418c7a990b 0xab45a2883e98f7) (w 0x13945a2c309142e 0x320e40f84e304d6 0x31ec3148661100e 0x31f263dc81f10ae)) (q (w 0x18a46414c7d8b8a 0x201c3328b589907 0x201a5accc7b1906 0xcf4134826b147a) (w 0x13940828131168a 0x2d165ac881f09c6 0x239c41f866b0dbd 0x137427181310a8a)))) (q (q (q (w 0x31ec40f8b450d1e 0x2d6618488dc968b 0x239c41f4c7b81a6 0x2d165a2884291cf) (w 0x19a42f9839f0b29 0x321e0b3829a9907 0x19bc42d894f1095 0x32261a283410cd6)) (q (w 0x2352502c52b1409 0xcf40088c8b811e 0x17c1e14c8d90a2 0x281464680bd01ee) (w 0x20dc19f8341167e 0x2f45028c8c967f 0x323e2968aa50972 0xc246478b3f10b5))) (q (q (w 0x2bb259fc1311912 0x2354044879b025a 0x12141a581310612 0x150a59fc7bf167e) (w 0x3226646852b08b6 0x96c646c12d12e1 0x2043f6879b191f 0x2a9407b885b0106)) (q (w 0x2cfc64480c5017a 0x32261848aec967f 0x324609581350f36 0x2d1442188e7167e) (w 0x4419e4b3f903e 0x13a45b54b458036 0x32561b883d49927 0x2cfc64985031075))))) (q (q (q (q (w 0x140441d4c939086 0x324c324864d10ae 0xf0a59fc843167e 0x12fa649c33f0682) (w 0x83c0b94c978cde 0x21061b688409933 0x167a64dc08301f5 0x12c441f4c9d8be6)) (q (w 0x23e633788f8993f 0x32861a283411679 0x128a651c56f0949 0x143c35e4ca586da) (w 0x1c4c0ad4ca78cbe 0x32ae32f8aba9953 0x32b6089802f01ed 0x12fa657c45f0a91))) (q (q (w 0x12c2658c4bd0886 0x3d2659c3430682 0x106c2514cb580fe 0xea435f4cb78942) (w 0x32ee12d83389973 0xb6e16d82d70da9 0x32f62968845107d 0x12f265fc4ff093d)) (q (w 0x177a660c4b900b2 0xeac25d4cc3883a 0x1a4e34985608757 0x1512662c057097d) (w 0x2fbc36a4cc78262 0x195414a4cc98da2 0x1ac414f4ccb84d6 0x3336518849f0c8a)))) (q (q (q (w 0x240a652c6631949 0x333e23e89038cbe 0x11f44f7c65f13dd 0x334e02880fa99a3) (w 0x1ae266ac47d097e 0x2a2435d4cd78c7a 0x336602880f69513 0x3da66dc12d1911)) (q (w 0x337e0398cdd81d2 0x2cfc421813111ce 0x32cc41f4ce1903e 0x324a659c0d301d2) (w 0x4c465980f700be 0x210c59f8ce1106e 0x324e2308542967f 0x32ce230836907a9))) (q (q (w 0xa82670c5e51209 0xdb424f4ce382ce 0x212c65087ec99cb 0x9f424280c69943) (w 0x242c00b4ce781ca 0x20c1ee490b8982 0x214400b8b4499d3 0xeae07483aa968b)) (q (w 0x32cc4854ceb8a56 0x242e03980e9074a 0x32862d085a71941 0x32ce428890b11cd) (w 0x15e4676c2150bc1 0x12041a581710076 0xdb42808a310c82 0x33be3328ce509fe))))))) (q (q (q (q (q (q (w 0x33c66768ca10ae9 0x116c679cca107b9 0x3286650881e99eb 0x33c431d84f509cd) (w 0xcf40b8803b0aee 0x2cfc67384830a4e 0x32cc67a8b450cca 0x216a678cca1103e)) (q (w 0x31c33480d314fa 0xcf413e84870c8e 0x15dc4bc81710d0e 0x33c441f83b50aa6) (w 0x21445a28ca107b2 0x20ec67a8665167e 0x207c3df8cb319de 0x121c2308cf2890f))) (q (q (w 0x339c4734487903e 0x121c1b888e7867a 0x121e40f8cb3167e 0x239a53ec4811949) (w 0x2cfc659848700f6 0x154c2bb4487903e 0x2506293894091cf 0x1cc03d8ad50679)) (q (w 0xcfc2b2814901fe 0x215c330864b068a 0x211c40f8c9118fa 0x4d407f433d890e) (w 0x115c02f879b090f 0xcfc1a08c0b0786 0x259219ec33d106e 0x2d12423c79b04c2)))) (q (q (q (w 0x12b441f85270a56 0x211c63f85430a2a 0xcd2423c3430682 0x98442d8ad58616) (w 0x2342a1879b197a 0x44416e88470832 0x2ffc2748131021e 0xcf4403864f167e)) (q (w 0x107c423433d903e 0x127c088810f05ba 0x207c19e8503167e 0x139a19ec81f1922) (w 0x1ad220cc5290d16 0x104c20b849d0c7a 0x1ec1ea479b8cbe 0x211e17489a8903f))) (q (q (w 0x183a4d4c26b163d 0x178259fc26108ae 0x120c6604b458426 0x302e12e860e97ff) (w 0x23e263ec2e70525 0x20c4674c7f890a 0x32460a48574919f 0xf52650c39f07b5)) (q (w 0x3a425d8073087a 0x32f603980f69967 0x12e2677c03301fd 0x34c1574cf18766) (w 0x33d609588b699e7 0x210a67bc36d173d 0x120c25e433d867a 0x33ee03d80fa99f3))))) (q (q (q (q (w 0x33f623e86630945 0x15c267fc2810579 0x18bc32085771932 0x34060cd81cc9933) (w 0x3e261ac0e71869 0x3ac64f4d038262 0xcf41a1834101a6 0x1af42e18610993f)) (q (w 0xd141a0894e9a0b 0x342633982c09a0f 0x1272685c1311409 0x2382686c5010cbe) (w 0xaf2687c5010dba 0x199c1504d118336 0x345601980fa9a27 0x24ea68bc2d30d75))) (q (q (w 0x14461d4d1981d6 0x14da68dc673009e 0x17c49d4d1d87de 0x348633989f29a3f) (w 0x1af2691c5150a85 0x19941504d2589d2 0x338a694c2791a4f 0x20c07e4d2b8cca)) (q (w 0x34be09580fc9a5b 0x233c07d4d318672 0x327c6818842919f 0x34ce38e8190993f) (w 0x34a269ac20d02e5 0x1f40e64d3782ce 0xb9c19b407d8b4a 0x4400d87789a73)))) (q (q (q (w 0xdaa69dc87b002e 0x19bc25d84bd075e 0xc04059897686d7 0x34f61558c03055e) (w 0x25860db89610675 0xa7269fc2330bfd 0xae26a0c16704f6 0x11c42584d438ce2)) (q (w 0x351e33485949a8b 0x352620684c707d1 0x26425dbc66f176d 0xe40b949918ce2) (w 0x161c112818c9a97 0x154c5644d4d8b06 0x7cc4c586889a9f 0x32406586f28d13))) (q (q (w 0x13d424189409aa3 0x116c23080169283 0x308e4998c229aa7 0x7ca6aac8db0559) (w 0x1ad41098d5785a6 0xbc0e34d598d72 0x216414a402f806a 0x33de3318cf690b3)) (q (w 0x303633584831819 0x15e26adc0eb0975 0x168c6a74d5d8bb6 0xa4c0ff86a49a9f) (w 0x7ac17e4d5f85d6 0x1242584d6183c2 0x31f26b1c0e1055e 0x1a0a6b2c139027a)))))) (q (q (q (q (q (w 0x19546b246838ea6 0x12044f74d658f6a 0x148418889529acf 0x35ae1c184b29ad3) (w 0x39c0718a9b0ed5 0x81c0e34d6d84f2 0x4fc09d8a5a9adf 0x1f4c2e28b5294b7)) (q (w 0x35c607584be96a7 0x168451dca3b0fad 0x19245a9813f0276 0xd5451887c69ae7) (w 0x4fc09c8565069e 0x344c2b68a309aeb 0x66429583b28adb 0x1f1425e84bf057a))) (q (q (w 0x11c43e5867314a2 0x1f4c6b6856d0f8e 0x11bc6b987c31aea 0x4fc09e87cf0c4e) (w 0x15b633b864904f2 0x27340de89330571 0x9e43ed81370542 0x15b43f287c58cda)) (q (w 0x24cc55c4a518cce 0x1f6c09b89cd155e 0x2ae6333866d04f2 0x15a42748bf70c8d) (w 0xb746248175094a 0x120414f82a1139a 0x192413c8ab90ed6 0x199c2b687e50cda)))) (q (q (q (w 0x1be20bac7c714a2 0x174403583610e7e 0x2c4412d81b50aca 0x4ec24f84e912c2) (w 0x4fc09c80070006 0x1f943e287b10c92 0xb741b783b70ada 0x2a6c3e98667053e)) (q (w 0xe0ba87c704f2 0x1f1413c8a9b0b5d 0x1f943e3866702ea 0x2caa001c0030ada) (w 0x14b46ad400784ba 0x1ec42d38b5282eb 0x1f4a1b0c649000e 0x4fc09c8d3718ca))) (q (q (w 0xc1b087c30c92 0x4fc09c8c648007 0x15a600387b086c3 0x169451d40038006) (w 0x4fc09d83610f86 0x9e4498456d8c96 0x247a39fc0030fc2 0x19843e249319222)) (q (w 0x28ea001c0030fc2 0x1f942b687d30b46 0x4ec39f87c70006 0x2b62001c569027e) (w 0x68c2d5413f85ba 0x39c071876a8adb 0x296c46787c28e7f 0x19cc3e5862904f2))))) (q (q (q (q (w 0x1f1669b86710fae 0x18a43e28aef0e7d 0x64c4e047c584f2 0x59403c829b039a) (w 0xc3ed81370e7e 0x7441038d5692c3 0x4dc0b280790536 0x270414d4a3b8fb6)) (q (w 0x258455087db026e 0x18bc0634a518f8a 0x2abc0f982d71532 0x28ec3b58a5102be) (w 0x2a8400187db026e 0x258415e8199054a 0x2c42001c7c504f2 0x145425747c58b8a))) (q (q (w 0x12ba51dc6db12c3 0x67c51a4a518a42 0xc9e3268326946b 0x12ba001c0030ad1) (w 0x2ac43eb48ff91fe 0x1f5e09d83830746 0xa8229dc53b01f1 0x37c1574a5b8c8a)) (q (w 0x1ee255cc13d0276 0x6c3b54aef97f6 0x2d4e0088b2b802e 0x32925fbc16d13a1) (w 0xc246364bfb88fa 0xe0018c498f72 0x31962e182dd0d79 0xf025cdc5531735)))) (q (q (q (w 0x1ccc23d4c6d8812 0x355e20e837c88f7 0x35b623e85031211 0xec26b2c0031ac9) (w 0x3d26b9c597088a 0x3e26bac0e700e2 0xe0c6a74d7781a6 0x24e616e89389af3)) (q (w 0x177a6bdc3110d95 0x19746bec423042a 0x35fe35c86bb0226 0xa4c16e85090d71) (w 0x1ed432d8139027a 0x143c35c4d818006 0x361631e84a49b07 0x197c2808cd71575))) (q (q (w 0x335e31e89ee9577 0x2aea6c3c43d0a95 0x1e439f4d8985ba 0x1ec409880ff01f2) (w 0x1f3c55c87b9000e 0x1cfe33e8626800f 0xeca3d8c6711469 0xf6251ac4430336)) (q (w 0x32b45954ab9869e 0x1f6c28481310a4e 0x1f0a595c0070f96 0x1c3e583610fae) (w 0x12fc00187b50c9e 0x1c3e58c4901d6 0x19743e9862f0c52 0x2bba1b0c65f0f8e))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a3e1c0d301d6 0xb7459947d38fb6 0x1f6e0728c7e8faf 0x1f0e00387c30f95) (w 0x4c42958a891655 0x18cc31e84bd0a12 0x1f2c6c487c71b02 0x4e414982dd000e)) (q (w 0x4f400187b50c9e 0xe1b087c30f9e 0x2a2209cc03906f9 0x11f465543618a0a) (w 0x359400187e08f6b 0x127c3318b5c8007 0xaf23e3c4a10226 0x288c14084bd146a))) (q (q (w 0x20c03c876b090a 0x1ee433980fb1a36 0x4f409d87c312ce 0x3ea09dc0070f96) (w 0x1dae579813d80f2 0x1f2c242813701d6 0x4f41f647b9800e 0xadc3e982810332)) (q (w 0x1b342988533123e 0x4dc3dc80eb11c6 0x1f9400180070f96 0x2d2a001cc490276) (w 0x15a2003c13308ce 0xd143ad40038006 0x4ee1a28754826f 0x15422b4c3450eb1)))) (q (q (q (w 0x108c6764345868a 0x1d56333891c8aa3 0x319a3acc6651375 0x10543cd475b8cc6) (w 0x1ee63398c5c8f37 0x35023e1c5b31a91 0x196442447cb8cca 0x1f4e3338bda8f9f)) (q (w 0x30ea3f0c4ed16f9 0x4b45b047e58ce6 0x1f061fa87c09093 0x271248ec65b162d) (w 0x16cc3be49bb8ca6 0x263e32b898e8efb 0x270a4e2c657177d 0x19ac5f849c38c2e))) (q (q (w 0x2a263338ccc946b 0x2e02410c6591041 0x194c5e44aef8ca2 0x2cae0fb8ba4962f) (w 0x10ca34bc6971755 0x19b45ab44338a3a 0x2d4e3348bb49667 0x16662cc86350b39)) (q (w 0x1f4a2cec27d1a55 0x193c56947d38902 0x271620189c495a7 0x2c5a577c40315dd) (w 0x19445954b1789da 0x10ce22984329657 0x26725abc15111f9 0x18f46514b5d8a9e))))) (q (q (q (q (w 0x143c35c86bb1726 0x6c5f04b6185f2 0x83c66184a49703 0x24945c986bb0c7a) (w 0x2e4e32f850f05f2 0x214c62c87d70f9d 0x2e966be81128faf 0x2e0c4bb4bab8d76)) (q (w 0xa4c10e82c50166 0x262415781b3052e 0x25de001818504d6 0x25dc0d981f90525) (w 0x6ca4bbc18504d6 0x8414b4b85970a 0xa9c19e826b12ee 0x153c0c28659036a))) (q (q (w 0x25de59185b502a2 0xc2da85c90e51 0x2efe0ab8296976b 0x25ca5e4c003189d) (w 0x6141574bdb8dba 0xb1416382aa97c3 0x26f64de858497e3 0x1fda61dc38b0b05)) (q (w 0x312641488911646 0x2022627c54f1875 0x6640e646158c2a 0x105c2ef480980e2) (w 0x3a4072878898bb 0xd4c2e3856098ff 0x130a30bc6210c2e 0xaba651c66b0906)))) (q (q (q (w 0x124a666c0d904e6 0x17c24d8c4ed1362 0x1c0c0664ced844a 0x57268dc0030dca) (w 0x39407c4d2b83ee 0x199c6288d129a83 0x35262a8803a98a3 0x254a6b2c5f50b31)) (q (w 0x254e06f8521063a 0x28da6bec0e30f21 0x16743e949839306 0x28762de8a1c9b03) (w 0x15126c4c6690b3e 0x38468d4d879b0e 0x142435e4d8b81b2 0x86c112860e9b1b))) (q (q (w 0x318e30e8c629b1f 0x12ea6c8c2e90d3d 0x12ea6c9c05700b6 0x245a6cac04d00a2) (w 0x15942b184090b92 0xe8c5104d978006 0x145c3624d998cde 0x235c3634d9b8cfa)) (q (w 0x367e3a883989b3b 0xc28b851d122d 0x119422f80109b43 0x2176001885c9b47) (w 0x1b9258cc0031631 0xc00446e58006 0x1ba600186e88013 0x1bca4bac00312e9)))))) (q (q (q (q (q (w 0xc37546f38006 0x1bc600186f08dd7 0x1cba396c0030e59 0xc394472f8006) (w 0x1bbe00186ee8e53 0x2b8a392c0030e49 0xc5c44ae38006 0x245e00189169713)) (q (w 0x77a5e6c0031799 0xc62941df8006 0x34f60018d3c98a7 0x354242cc00310b1) (w 0xd4c2b040038006 0x1fc3cc4353922e 0x1bc4390818e9aa3 0x110c26b85369b4b))) (q (q (w 0x16845cd4da7897e 0x36a6378872c9737 0x49a6d5c38f0b0d 0x15ec15e4127812e) (w 0x66c2d185969b5b 0x5443fa4daf8aa6 0x1b9437b4db19106 0x36d637887169b67)) (q (w 0x1c740c64db782b6 0x132c3414db98e52 0x1e42341c6271712 0x225400d8011002e) (w 0x36ee37983e89713 0x121433980ed0979 0x36fe0a882969b7b 0x37060e780310391)))) (q (q (q (w 0x165a4a5c63f1295 0x370e32186390b4a 0x371610a82130225 0x3da4dbc143136d) (w 0x1726e3c0e91b2a 0x1760748d931b2a 0x13ba690c0eb1a41 0x36da277c72b0ece)) (q (w 0x364e1498295004e 0x17ac362842b0c15 0x125c14785669b2b 0x12b26e4c64f06aa) (w 0x373628e8dcb870a 0xe2c1c680030ad1 0x193c0aa82929b9f 0x374e0598d1a9ba3))) (q (q (w 0xadc56b81931329 0x375649986da932b 0x34426ebc3511b75 0x142435d4d118ce2) (w 0x376e0cd859e9bb3 0xfc42b881390ae5 0x36ba09cc5bf0b76 0x1441d84ddd8ce2)) (q (w 0x37860a881b89bbf 0x378e2cb805b0b29 0x37963ab874b0731 0xaf26f3c18514b9) (w 0x16b42b84de981d6 0x37b60c282aa9bd7 0x37b26f7c185036d 0x39c39d4ded84d6))))) (q (q (q (q (w 0x5245124df181c6 0x2f565ea8588944b 0x14544448b011061 0x1b4c36b866b0cda) (w 0x245a6f9c5bd0b82 0xc741584df58b9a 0xae463082ba9bef 0x37e633486d298c3)) (q (w 0x1b9a6cfc6f31b3d 0x19c42cf82c10706 0x15cc6a585708dcf 0x37ee23c86269a97) (w 0xec26fec5151179 0x15c0d24dff81ce 0x380e02b8a389c03 0xcd2702c0e501f5))) (q (q (w 0x199c43d4e078622 0x170423784710c8e 0x3ac07e4e098b7e 0x383609780f69c17) (w 0x1ad2628c27918a1 0x383e2dd85c10cbe 0x150a708c9d30555 0x11f46864e1388a2)) (q (w 0x385e49f84bc9c2b 0x376a698c2ff1a61 0x376e2df85bd0ce2 0x20c26e8c2e51ba1) (w 0x1b7a70cc66d0612 0xa3c24c4e1b8a5a 0x170429686da9c3b 0x35c3794e1f8b7a)))) (q (q (q (w 0x12ac1584e2187d2 0x38961348a169c47 0x389e0fe82010ac5 0x1cba714c03711a9) (w 0xae2715c2df05ca 0x9bc58c4e2d8c62 0x198c2b94e2f84da 0x38ce18888ba9c63)) (q (w 0x2ddc4b34e358a2a 0xd545ae4b77830a 0x36ce6d9806a9c6f 0x1a6a71cc7130e51) (w 0x3fa71dc67909d6 0x38643694e3d8256 0x38662de85c105fe 0x3da71fc5151c21))) (q (q (w 0x6ca619c4bf1866 0x388c7084e419632 0x388e0c2830b16ee 0x3312721c12d0675) (w 0x19b43684cc580b6 0x1e1e39787869c8b 0x99a723c05b0765 0x17a448b4e498356)) (q (w 0x393633b869c9c97 0x2422727c6f10e41 0x394614d86450d62 0x394e2e485c7122d) (w 0x294a72ac2dd0669 0x303c2b04a53869e 0x9b41494c0f8aca 0x396613882aa9caf))))))) (q (q (q (q (q (q (w 0x15925cecb9d0de1 0x2ac272dc15306be 0x159272ec187072a 0xc145e14e5f804e) (w 0x171c4e286109cc3 0x10a463184ac9cc7 0x198417c8d8c9ccb 0x2412733c5bb0b82)) (q (w 0x31ac48b4e698c06 0x39b623385429cd7 0x39be39481830dd5 0x387a738c25d0669) (w 0x6144534e1f8cd6 0x19e4263869a9ce7 0x39de36e8e189ceb 0x1752707c5011c1d))) (q (q (w 0x395435e4e79880a 0x39f60fc89169cf7 0x39fe2a783550871 0xba4740c2570669) (w 0x170436e8e449d07 0x9b41684e458b7a 0x3a1e12589169d0b 0x1c6a744c0490de5)) (q (w 0x100c3084e8b8e4a 0x1a6c201860a9d1b 0x10bc1e04e8f8b96 0x17143054e918856) (w 0x3a2e745818e9d27 0x3a5618783050e59 0x234272ac25d1ca9 0xa9274bc5e51482)))) (q (q (q (w 0x222433980eb0652 0x399e73388ae9d33 0x7b474c8e9b956a 0x26c274cc6c103e2) (w 0x1d47064e9d88e2 0xdac1d1846b1d3f 0x338436f88a70a92 0x1b041fb83f10fbe)) (q (w 0x145425d830b0d1e 0x20c474d8889117a 0x1ca21f8ce671d32 0x16c40c186eb108e) (w 0x9c433b864910a2 0xac411282ad04e6 0x1cec00f830b01a6 0x1ffa2d8c0e901ca))) (q (q (w 0x39439d85b118de 0xc2c36383f101d2 0x399c33b8e991062 0xfc60988e9b1112) (w 0x14042d8ccef093d 0x3e45488df110f6 0x25c2428c895115e 0x4ac09a87ab04c2)) (q (w 0x33be33f88d09523 0x22541f88ad11031 0x225454888511062 0x2a4654880f890a3) (w 0x34c5484e6781d6 0x20c4135830b055a 0x22241f888191cce 0x127a428c89510a2))))) (q (q (q (q (w 0x1b7c2a24a918066 0x1b040988e351ccf 0xb9c47284e90d1e 0x22541f888190c9e) (w 0xf342ba43f190a2 0x9740db43cd879e 0x1ffc0bd805f10a3 0x227c33281389d33)) (q (w 0x21ac45385ad1cfe 0x2b7444f413990f6 0x1e43d5873b0b3a 0x14ea39dc07100fe) (w 0x9e43368e451402 0x17042dd86610d6a 0x37cc19286dd1c1e 0x7b436e8e0f10f6))) (q (q (w 0xaf229dc4a903e2 0x280633680fb1d32 0x153c21c807b1571 0x167c45381390b56) (w 0x351451d8383056a 0x16fc2de85c10916 0x227c069866d1c12 0x22bc5008df11536)) (q (w 0x28f255cc2790a76 0x2ae443d86670262 0x280613c8a011be2 0x5ec4538a5d10d5) (w 0x3ec15e8d110106 0x37ce09880fe9573 0x227c55c8df100f2 0x9e43368a011a6e)))) (q (q (q (w 0x36241e785969403 0x1eac12d8def114e 0x1f7c2de81e70102 0xf3e02f85bf03e2) (w 0x79c09c8ddf1b11 0x16fc1fb81f10fbe 0x4e674c848b0952 0x19a412d8def114d)) (q (w 0x4e404083cf0f56 0x1ffc418805f1d32 0x280429d88af1276 0xf0c512889e8273) (w 0x6141c58a5d036a 0x21ac6ef859f114e 0x16ec1fb85bd079e 0xf3e02f84a90b7e))) (q (q (w 0x18dc3d5c5030941 0x20c474c83cf0fbf 0x21ec33387ff1402 0x4e6098813901ee) (w 0x284c158859f1ce5 0x16f42e086db05fe 0xf3e06987ff0b7e 0x19a4453818513a9)) (q (w 0x351428a8383079e 0x1ffc1f888b3117e 0x140c24f43cf81a6 0x1641d883cb144b) (w 0xfdc2de859f0b2e 0x61456243f78b7e 0x12a41fb88a70b7f 0x21ec3338e010fbe)))))) (q (q (q (q (q (w 0x7b43ff8139079e 0xfc44598a011062 0x1cec4354139912a 0x4c409c80ff13fa) (w 0x22cc44a853b115e 0x47419b413987e2 0x20c21fbc123079f 0xb746ec453b908a)) (q (w 0x282407e45bb8b76 0x229c1c5886b0106 0x16ec73887ff1bb6 0x11c406984ad0706) (w 0x383c28a887b117e 0x16ee36e8e771c8a 0xcec17f811b1475 0x11c42de85c1066a))) (q (q (w 0x227c53e87c68e77 0x4444d98107018a 0x4ac43d86db0a72 0xcec39d82ff1c32) (w 0x16f42e0825d066a 0xfee17383fb03e2 0x4c46378df101f1 0x22bc17e83fb0ffe)) (q (w 0x7c40f3866d0b76 0x22cc44a853b1032 0x4e609c881907e2 0xc940f3c0eb1a05) (w 0x7b670f81f103da 0x22220f8c2e71ce1 0xfc4459813903da 0x186c2c24139912a)))) (q (q (q (w 0xbf62f28a1903db 0x3d21f8c6290b3d 0x60c68d43fb80f2 0x14ee6b58d888a73) (w 0x16ee06f88db142d 0x2f122dec0e10dd5 0x170614981b304d2 0xcd44c481ad0525)) (q (w 0x17c5ee473b84d6 0x1ffe1848dec8fbf 0x5441aa86151339 0x20661ab84988c2b) (w 0x23ca418c2010c21 0x19742b9486b86aa 0x222631484bc90f7 0x1cb244ac0cb0dd5))) (q (q (w 0x6da44fc753029a 0x229e1cc80430092 0x22be21a842b0c1d 0x12b4459c0471ba5) (w 0x23ce64f8471117e 0x2c6a4cec1530371 0xb1c19a4a018dba 0x124a166c277059a)) (q (w 0x189a51dc35b1732 0x1c9e2dc81dd0e4e 0x13c255cc4cb0c4d 0x13c2399c7330ed2) (w 0x16dc3934b9987c6 0x19342758bca978b 0x2f762e9869c9797 0x2c8c66685b51b75))))) (q (q (q (q (w 0x86c0c84d6b830a 0x1caa6edc1b50372 0x1240da4df1885e 0x1af433a86c49c03) (w 0x383e33d869c9c13 0x5740db81d30321 0x49270ccddb1a56 0x25c18183370592)) (q (w 0x386204bc243179a 0x1ba4378871b0e2e 0x6d469581b68593 0x941dd8bc89a57) (w 0x391613086109c3f 0xaf4338866d1155 0x39de2c086ca9ce7 0x9da74cc3e709e1))) (q (q (w 0x55414842778de2 0x68c3734e9b85ca 0x2f761748bdc9d43 0xb32751cc9f0e65) (w 0x189c05d86f104ba 0xbb419a42cd8a9e 0x7640e9822105db 0x1ac12d81b30322)) (q (w 0x1c8c37e855d1bb6 0x1d243a886270e6a 0xb346cf83990176 0x7662568047193e) (w 0x2f340d9814d05d9 0x61431382a904e2 0x1bc46cf87390a9e 0x11c64f81d901b2)))) (q (q (q (w 0xf8c26584eb095a 0xd7c45f84710c9a 0x327c71041d986aa 0xd7c0238495080e) (w 0xaa63268471092e 0x9e47398143155d 0x10a460542cd8272 0x76415482ed8862)) (q (w 0x22fc3268495092e 0x2c3a0ecc471095a 0x35ac6cf42a985ea 0x189c05d80090e4e) (w 0x16e41f283e70b6e 0x327c1af835503b2 0x193424a8497080e 0x22fc23884ad008e))) (q (q (w 0x1c3c38e8e188013 0x6e20ecc72b0eae 0x35c5e443e784ba 0x1c3c3918e188dfb) (w 0x762393c3450ad2 0x2ec39386270996 0x101c37e41d98592 0xb8470742c9808e)) (q (w 0x9401583e68dfb 0xeec1c581d88e4f 0x193439382c9070a 0x766023840708e2) (w 0xb261ab83851b75 0x125c64f8b0103b1 0x11c4256864d092a 0x2ca2004c009117e)))))))) (q (q (q (q (q (q (q (w 0x2600481d984ba 0x1cd61c88181122d 0x20d239ccd330e51 0x2aac4a34d6b925e) (w 0x68c2cd42fd85fa 0x2ece0108bb29557 0x3a9601080270371 0x23ce4798ea784ba)) (q (w 0x1c746ed83111ced 0x6d4121824f0e52 0x11c01080271d4a 0x23cc0044e779ba6) (w 0x3aae36e89489d53 0x250a756c6851052 0x20cc45a8eaf84f2 0x16e42db86269d63))) (q (q (w 0x3ad63328b729d67 0x182a754c2871d51 0x1ca2214c4290862 0xa44594245848a) (w 0x193445f8493095a 0xa42459cc9f08e2 0x1ca275bc14b05ca 0xa3c17281b3044a)) (q (w 0x2f3418883350d96 0x32c06486eb0de2 0x327c73b4eb9993e 0x205c5808b97008e) (w 0x11c42568ea90012 0x7e41484e77917e 0x2db43944ea98296 0x19f41f44b6d9d52)))) (q (q (q (w 0x3aa636586c90862 0x6e43118e271c3d 0x1ca40a582970522 0x2e5c5b68ea9063e) (w 0x387e0fd81b896db 0x125424b840716d9 0x11c37986eb0c9a 0x327c45f8471095a)) (q (w 0x10c43994b6d972a 0x3aee36486cb0cfa 0x2db645f80d716d9 0x1ca438e8a191bb5) (w 0x187c13681f90436 0xa5c14881b9036a 0x2db40a7802511fa 0x12b4023864d092e))) (q (q (w 0x2db65ca88bf08e2 0x3ae275ec5ed0d95 0x12b40238b95172e 0x2db65b688bf08e2) (w 0xd441648dcf0e7d 0x1cfe064847106aa 0x376a5b6cb6d1ced 0x1f5a73bc3bb0716)) (q (w 0x1c746ed47d786aa 0x3ae60da87290e6a 0xcd275fcc9f1ba5 0x1ca45e68ec1861a) (w 0x132c313826d0512 0x2f241c582c9026e 0x53c0a886eb0de2 0x11c2038c9f08e2))))) (q (q (q (q (w 0x39dc6d981b88513 0x1ca438d8bcd1092 0x327c37586e90de2 0x13340934ec3808e) (w 0xcc475c86ff07c6 0x86c5e6825b0656 0x3b0c01281b50372 0xa2414b829104da)) (q (w 0x11c2038c9f1d6e 0x12b43268495092e 0xd8a093c8bf08e2 0x1da43958743070a) (w 0xa2620384f10ece 0xe2c1f1c753026d 0xe441a246ff870a 0x1bfc1b189810e7a))) (q (q (w 0x101c14486950c4e 0x22fc06b81268513 0xcca004c00903b2 0x6dc1868db3025a) (w 0x1bc43758bcd0e52 0xc0c1684127993e 0x373c09b857f024e 0x11c426584cd0c4e)) (q (w 0x32c64f80c90de2 0xa3c146814b02a2 0x327c58c81268dff 0x1d0e0988d86824f) (w 0x189c16f84cb0eb9 0xf8474c47678526 0x3a6633682c08ed3 0x94e12982470e51)))) (q (q (q (w 0x3ae627684eb0ead 0x218a122c2510489 0x80c09342518a12 0x1bc4136828b179a) (w 0x36cc0da4127993e 0x1bac39482450436 0xb8c72b4203993e 0xc0c1868728848b)) (q (w 0x100c0d883c69caf 0x1bfc72b84f1066a 0xc3b6814b051e 0x64237fc491193e) (w 0x2f340d98335061a 0x1d9c762c26d0516 0x327c00184710dfe 0x1db43b48dcf0716))) (q (q (w 0x2e6237fcc9f0006 0xa2c19d476787be 0x36cc2bf812d0c4e 0x2e6664f81b90366) (w 0x2f3472b82df1d09 0x132c2668b99049e 0x133664f86f10dd6 0xb9416f8bcd1c81)) (q (w 0x103c20681270526 0x1da437884cd09e2 0x103e64f87671b3e 0x52c1478e571ce1) (w 0x1da437f840f099b 0x1bc4375864d08e2 0x1ba438d80030eda 0x327c05980470196)))))) (q (q (q (q (q (w 0x2d6c17683e88dff 0x1a3c1738bcb09da 0x11c001864d0dfe 0x363c4e542ed993e) (w 0xb7c2078729077a 0x214c6ed82e705ca 0xbb40a88bc116ba 0x1bac32684710922)) (q (w 0x1ba438d80030eda 0x327c05980470196 0x1a045e6833485db 0x3acc31382c91cae) (w 0x39dc0a5828d051e 0x1bac2388dcf06a2 0x32c374871b0de2 0x2cc37584cc881f))) (q (q (w 0xb7c76144cd993e 0x49c149868185ca 0x10242058d9f099a 0x103c5e483df07c2) (w 0x11c64f80b30196 0x3b145e68b98824f 0x1a04149861f04da 0x49c0a88c5916ea)) (q (w 0x193423882ed0926 0x32c374871b0de2 0x49e64f80b3008e 0xbb608d811505a1) (w 0x327c58c82030365 0x245b68126881f 0x49e45f8471095a 0x2609388f30011)))) (q (q (q (w 0xe2c1f487230321 0x89c1154127870a 0x125c2038bc8899b 0xb2c3ae4681892a) (w 0x53c47e42cb8996 0x102435246ff8196 0xaac16786268e47 0x1da630f869a859f)) (q (w 0xd8a004cb010011 0x142444948f3878a 0xd441c682c896db 0x12c406e80029733) (w 0x11c41a88b9907d2 0x373e28f85190192 0x3802720c6871691 0x380606e84b10086))) (q (q (w 0x147c28c83e90006 0x3a161ad8e7788e2 0x1cca063c103018d 0x125c6358103880e) (w 0x22bc0ec864d092a 0x10243084ec384ba 0x373c4c08ec58802 0x3b1e28c80cb115e)) (q (w 0x3a36399840d1d19 0x11c428c8ec70926 0xd469a4ec7915e 0x131c7464d358af2) (w 0x3b1c7614e8d915e 0x11c4326825d03b2 0x12c2761c009193e 0x14242a24ec981ba))))) (q (q (q (q (w 0x5140a182b89d97 0x3b3e02f81b69d9b 0x1f0c768c26f0de5 0x125c410829706be) (w 0x11c428f8151092a 0x2dd47424ed3993e 0x380464f864d1da6 0x13c2742c47102a2)) (q (w 0x3a142498b91098e 0x380476980030eda 0x11c43268ec302a2 0x367a742c009193e) (w 0x373c25882af030a 0x9ac23880df0a3e 0x22bc1f44d9f8192 0x3adc42e86f30486))) (q (q (w 0xa541378291029e 0x18c5e68bde9d87 0x2f7e4c08753122e 0x2f7c21584351815) (w 0x2d6c0a7826d1d86 0xb9c75b8291052a 0x147c1f44bdf8d1e 0x16240d783c49d87)) (q (w 0x3b563a3856906c6 0x125c63584ed17bd 0x11c464f864d092a 0x16cc2048e7697bf) (w 0xa2c30f84910d46 0x39da351cc9f051a 0x2d6c76bc4ed193e 0xa3414586a30926)))) (q (q (q (w 0x2f7c238868f0c9a 0x3acc64f8dce8517 0xa3c352428d88e2 0x88c08e80a28d47) (w 0xe640d9806b0962 0x1cb420782031bb6 0x1a8c14982e305d6 0x1c6c37286f70de2)) (q (w 0x10242058c9f0dd2 0xa341b183df0802 0x327c00187470ea2 0xa2c75980c90196) (w 0x2f7c248864d08e2 0x32c6e789808147 0x189c33d82528407 0xd8c39e8741068a))) (q (q (w 0x1141e281b70b12 0x10ac21a84b1007e 0x32c64f8203085e 0x2f2c39184711d66) (w 0x12440518e01051e 0x2f7c32684710516 0x3b0a051c0091d0a 0xf0a111cc9f0006)) (q (w 0xcea129c38d00c6 0xa3612e8335023e 0x28c2498ed7051e 0x19345ef828b1d66) (w 0x28e2388e850012 0x2dd47008e771da5 0x193405181510fc2 0x3a140048c9f08e2))))))) (q (q (q (q (q (q (w 0x10d43798ed48147 0x12c471080d90856 0x13b434a82890c4e 0x125c47e8c6b052a) (w 0x193475986ff092a 0xa2e238826b1ac6 0x3ae21a2c1850b11 0x193475983df8a3e)) (q (w 0x358c14580c90dd6 0x1bfc64f847104d6 0x102c6cf84928817 0x3a140048c9f0516) (w 0x358c3268eb30dfe 0xa2e051847104d6 0x5f44c9821d1311 0xbac378872d0817))) (q (q (w 0x23f414980c905c6 0x3acc6b1828b02a2 0x3a14051826b0dfe 0x28e64f84710c9a) (w 0x12c453a83bb1c31 0xd8c37980bb0517 0x101c6358ea28177 0x11c43268495092e)) (q (w 0x39c3c843bb8a3e 0xeee1dd8008881f 0x205c456892f105d 0x3b221ddc3bb0146) (w 0x44c086a3871a 0xd8c3a287168e47 0xfc02283c51a56 0x4217842b0962)))) (q (q (q (w 0x34ac02284b097bf 0x260438b838d00c6 0x2f7e0008bdf0ea6 0x3a32081c1030929) (w 0x367e64f81d904ba 0x38c70cc0e70f05 0x2a6c4e68141155e 0x22d433282791a52)) (q (w 0x4e440d88a11066 0x147c5ef8dba9c43 0x1c841454e778a32 0x2f7c4c080b30e2e) (w 0x147c0148e7715ca 0xa2e12e8ec50a32 0x367c2498c9f03b2 0x38026cfc64d08e2))) (q (q (w 0x2dc13b8d290292 0x327c0ee8eb3113a 0x28c6cf80089d0b 0xb246f243bb8776) (w 0x285c258818504e6 0x11c406f851f158a 0x31ac562818303b2 0x193424a8497080e)) (q (w 0x17d45ed42c988e2 0x3645974d9f8cd2 0x3b0e64f82c89d47 0x327c12e8ea51a35) (w 0x3b2601083c69d8b 0x2b1475181831d89 0x1842761cec30612 0x3b0c1dd4ec584ba))))) (q (q (q (q (w 0x7ca1ddc0090146 0x4e43f741f38272 0x25f609c897c8fdf 0x262a3dec1390f79) (w 0x4e44e0498b8272 0x25e609c89789383 0x24ca16cc13905b1 0x4e44bd49338272)) (q (w 0x2ade09c8ab692f7 0x2b5a557c139155d 0x4e40084ad78272 0x5e09c80168023) (w 0x2f8a00dc1390035 0x4e45e34be38272 0x2cce09c8b32978f 0x3562485c1391215))) (q (q (w 0x4e46114d598272 0x354e09c8d529847 0x368a344c1390d11 0x4e45c04da38272) (w 0x375609c8dd49703 0x26524dbc139136d 0x100c76441398272 0x3b0e34783ba932b)) (q (w 0x17c2167c271059d 0x327c68d421f843e 0x3b560ff815c9da7 0x20ba207c0e3081d) (w 0x34aa742c8171d0a 0x10bc2588045007e 0x1c0c383872b0e2a 0x1400080cd1d0a)))) (q (q (q (w 0x19944c34707993e 0x19ec5af4d2b84d2 0x29d405980cc96bf 0x327c1f489810e16) (w 0x443ce4e858052 0x223c75a88289daf 0x28c14580089d6b 0x19342388493193e)) (q (w 0x6cc2bf81368517 0x1a545e6815d0c4e 0x1c4c14682e105d2 0x12c42178eb90ea6) (w 0x11c468d8dd3016e 0x131c64f80a30c9a 0x3a9c76cc4ed0012 0xa2c26384ed0e0e))) (q (q (w 0x28c004864d08e2 0x22746958b5a8517 0xa2c383c8171d66 0x3b0c051864d08e2) (w 0x2b1475185388517 0x11c424980290612 0xa2c64f80a30c9a 0x3b640c18ac48a73)) (q (w 0x76475385390516 0x2ec14484b08517 0x1c5c39080d70e82 0x2b9473b875707d2) (w 0xa3464f8bdf0a3e 0x2463584970146 0x1934145849509da 0x1c9c24b40bb88e2)))))) (q (q (q (q (q (w 0x2ec238864d0516 0x28c32684710e0e 0xc1c39640bb9d86 0xa2c16480ba8513) (w 0x2ee1dd8009193e 0xa2e0db803f0961 0x17145888a2f0d49 0x1cd45c28916851b)) (q (w 0xeee39a8b848593 0x12c421782c91bc9 0x157c2e98e011ba6 0x2f2c34f86a50cf6) (w 0x1f8464f80a30012 0x11c4249835f18b2 0x346a164c0bb0c9a 0x15647008627016e))) (q (q (w 0x327c2688e750abe 0x6dc1de86108a73 0x396c2a78dda8e0f 0x3340008021004e) (w 0x9d41dd872c8e4f 0x158c34885d30c4e 0x1ac0db42758a9e 0x245c37d8bcd1092)) (q (w 0x379439a87570ea6 0x2cc258842f00d7 0xa2a1ddcc9f000a 0x1bbc5e6842f02fe) (w 0x346c38187090e56 0x14e41dd8c9f019a 0x2d8c164835f05d2 0x11c41938c590926)))) (q (q (q (w 0x1f8405180090c9a 0x2a746ea417f8176 0xa6c31582f51382 0x20a433682790542) (w 0xa2e3e888111132 0x157c37e8c9f00d5 0x12c46f28275029a 0x131c64f875301ae)) (q (w 0x1934238851f000a 0xd7c0bf87e10012 0x2f32035c0bb06aa 0x12c42af88a70dfa) (w 0x1bac06e8e5d1c02 0x147c3ab87530e96 0x11c41af835500d6 0x2ec3f08c9f0c9a))) (q (q (w 0x1ae004817f098e 0x153c13a86970ac1 0xcd4110812684eb 0x47c16841278366) (w 0x19c0938097179a 0x159c6ed86910d32 0x1c043ab871d0ea6 0x131c2178de507d2)) (q (w 0x49e0d78706812f 0x49c0db8ced0c19 0x1a5c5d682e1179a 0x1e1413a8de5012e) (w 0x2d4258842f0ea6 0x131c00280b3016e 0x1c1438e8726812f 0x125c04b83df016b))))) (q (q (q (q (w 0x28c326847100d6 0x5fc05d87e1193e 0x25e00485210012 0x205c5ba8a2f16b5) (w 0x2ec051864d012e 0x14646f240978d1e 0x9d61898916824f 0xd5413a814d1745)) (q (w 0x5f40c2842f1bca 0x3646668ea30962 0x327c3268471000a 0x131c05d80970fc2) (w 0x9d450842c98012 0x2ec04b87e1193e 0x346c5d9817d0a3e 0x159470085d30c46))) (q (q (w 0x131c64f80a30ace 0x125c0bf82c90012 0x2ec04b847100d6 0x37c438143bb8c9a) (w 0x9c6c580cd0962 0xb2403584970776 0x1934238817f098e 0x1f8464f80a30012)) (q (w 0x285a035c0bb012e 0x76403540978c46 0x614217812680d7 0x1406c8ccd0962) (w 0x1d5a093cc9f08e2 0xd6c64f851f0a32 0x87428c827482ff 0xac40a6842f114e)))) (q (q (q (w 0x60c7008e5d0962 0x5fc3a586eb01c2 0xd6c64f835f024e 0x11c43268c590926) (w 0x37142ef41278176 0x5fe08986bd0846 0x2c40988a4b0f05 0x97445340b5816a)) (q (w 0x87672e80dd0962 0x19b43ab8c350169 0x21b428f851904f2 0x206c4198897116a) (w 0x1ac64f80a30012 0x124c1ad849518b2 0x2d605d864d08e2 0x150435a84610bbd))) (q (q (w 0x198436e868511e2 0x375454e897a8593 0x19b434289cd053e 0x20a43e8889904f2) (w 0x50459943bb8cc2 0x9e44e683df8542 0x2428a86dd1d5a 0x14541dd8d6b0cc2)) (q (w 0x302a29cc0b50012 0x4c42a445d388a2 0x1b745ed85e30ba6 0x2044402881d0cda) (w 0x145405180b50a72 0x2d600485210012 0x292c07c80e30f05 0x225c4368c350262)))))))))) (q (q (q (q (q (q (w 0x6c4731453980d6 0x1ccc5c889c5078e 0x327c32684910a72 0x147c03584c70176) (w 0x16aa0d8c66d0012 0xe0c6f283d90afa 0x35c3c184b100f6 0x14e63ab86eb0162)) (q (w 0x28b45f4856d1d61 0x14e400580e700e6 0x1b643ab874b043a 0xd3c1af835506b6) (w 0x9e433681b1092e 0x122c41988b50a3e 0x155c64f864d08e2 0x1ac05a84c70176))) (q (q (w 0x20a20d8c1ab0012 0xb244d7421d925e 0x19a4416854f0ac2 0x1ad417885c315c2) (w 0x20d436e868511de 0x13a42ab85150c9a 0x50415042f18cc2 0x1b7447883de8a73)) (q (w 0x35ac1efc2790cc2 0x2ec0d8821d05e2 0x2428a80b509d2 0x178c2e985408363) (w 0x207436e866d17b6 0x6c4408881b100a 0x13a403585150146 0x242908009016a)))) (q (q (q (w 0x1ccc04b8a3a8147 0x2ec64f864d08e2 0x2426380a300d6 0x1a14330817e80d7) (w 0x5c3c7409785f2 0x2205ac0110036 0x1aa051c0a3024e 0x76400480a30a3e)) (q (w 0x1ae2d283d28013 0xc051c26b1ac5 0x49e326828c8177 0x3b5a0bfc6651899) (w 0x1f520d8c01b002e 0xbc60a281411a4e 0x321c54182dd1079 0x1dca2b6c1670cca))) (q (q (w 0x2dca2e9c0110036 0x2b8234bc661156e 0x35fa37dc63904f6 0x11c405d47018d0a) (w 0x1c1e5c18d4c8177 0x1a92393c0890075 0x2014419883d85ce 0x20cc2b6882a938b)) (q (w 0x59c2d3817e8adb 0xa4a0bfc8a110da 0xa342b64a118c3e 0x124c1a780090fd6) (w 0x332516c64d08e2 0xfa4184870b1d46 0x2a7603f879e8e17 0x12437783070561))))) (q (q (q (q (w 0x2d6e0668d1b0e06 0x15642bf872f0ad1 0x3a8c6668627060e 0x362c2588b5b016e) (w 0x1c2c2688e751b22 0x2d8c51685598a3e 0x124c0148287067a 0x1c2e193864d08e2)) (q (w 0x2b147518e890961 0x14641f4830901be 0x1c2c4198a2d8a3e 0x11c42498029067a) (w 0x285a385c3270c9a 0x2d6e3268e9d0c3e 0xd6c1a7856d02fe 0x1934238849306a2))) (q (q (w 0x20045ad87ea82ff 0x5fe004870b02fe 0x20b22b6c5a311cd 0x10d42ba85830b46) (w 0x157c101882b085e 0x187c30d82930292 0xb9c2e1869f1796 0x243f58805138a)) (q (w 0x124c1a78495067a 0x1c2e326847102fe 0x357c149855f1b25 0x28c135883d05ce) (w 0x11c424984950192 0x2438585590c9a 0x12542498029067a 0x15663268b6308e2)))) (q (q (q (w 0x15642048b5b1389 0x1934238817f0926 0x364c0fb83348ab3 0x15fc0c7470b8526) (w 0xb7c172872c8aff 0x20cc422881a91cf 0x2b5a0bfc17f0ab2 0x34a454d816d15fe)) (q (w 0x1ecc40181270ff2 0x15660bf82790012 0x1dd415c816b1265 0x4c444d8d750336) (w 0x1c8c37580b11d0a 0x223c336851f0eae 0x34dc09382f11146 0x124c0148b6b0ab2))) (q (q (w 0xa1c193864d08e2 0x27f2093c17f04f2 0x1fe4432816b8262 0xb7475a829f0cca) (w 0xd6c1a884090d4a 0x124c1538009024e 0x5fc13c864d08e2 0x284434f41278a32)) (q (w 0x20f4173855f0ab3 0x1bb25adc7e9138b 0x27142ab881102d6 0x1fc24e2c64d16b6) (w 0xfc3fd85a1078a 0x52425885830aea 0xa4c217842b086a 0x88c30f861b0406)))))) (q (w 0x170c204869f1796 0x1fa43fc883d05ce 0x49c4e2834f16d6 0xc9c32684710926) (w 0x35e440a4b5b8012 0x1bac0598e850962 0xa423887570e46 0xb739026))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1013420428889301125),(4,5839167529),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,792726454290980997),(42,13825794191),(46,999917328266281095),(53,8523332621290513662121),(59,923348437818286213),(62,8523301078498788278405),(75,9408979013656687059104),(81,391858251249393671),(90,1035947774888738918),(93,123615875171906914477318165),(97,100067639189659),(99,76774538038325307646328979),(129,20605386956650711919535965336192434196),(147,5111615392500217735807260676513877),(155,222108194734179),(156,77076031587433920668647574),(157,218259904036963),(158,11342626949),(159,12684615712),(172,10773132750418941878276),(173,10773348923201055662084),(174,10773348927599370608644),(181,15101141161),(185,810742502202318980),(186,1148541614467629239),(187,1026919682362613892),(188,1026919682631049348),(191,76169041727998261761597525),(198,10846928735012546469894),(199,10847144907794660253702),(200,10847144912193109417990),(210,819750800968704134),(211,1035923583082487942),(212,1035927981531652230),(216,981897982156111924),(236,876585),(239,37480611392548597437677612),(243,15101255863),(246,67627347927078),(248,68723637919785),(249,102266259734690),(257,1182075624255299484124242446721565670907486229),(270,139103254782006),(271,13503584176538181550129),(273,2150170653798582344836374688079878),(275,30239925592079),(290,563013729055580196),(296,139103053611080),(297,391853304319385607),(314,2150158270771006118244576951386156),(315,163425616602537183589726994436),(321,1144019320726470803),(322,837769598330101906),(324,14905446627756328017964),(325,8265141234307565010996),(326,815220259816251484),(328,32988905898004),(332,139104663273524),(333,12617949348),(338,1107989974220185750),(340,8412706189046990569632),(347,104465886920854),(351,103366241099909),(356,631425893006363295082123698357),(357,15053110685878018875453),(358,77075773324009688204820582),(359,4280086022948034895910),(362,1135011022027194523),(364,105015844151461),(365,9445881518899099820187),(374,4501275802401721557015),(376,12148039780),(382,824241203704553566),(403,50583374045204),(414,1491011),(418,495452588557656105),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,124804368744580),(425,1293590241111605697808843381229015308232409132),(432,9445872500153832145056),(433,11953940561512800755716),(434,11953940565911115702276),(437,8523395679379461947524),(445,1026937276964864197),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(459,12027664488512367419431),(460,12027736546106405347334),(461,12027736550504854511622),(469,122060220784775),(472,963883583378350214),(473,1035941177416278150),(474,1035945575865442438),(477,9335061429671502528566),(486,8707894637619850805385),(487,52230963560471),(491,69823140833611887920095368),(495,77078356066365883635130549),(497,262474119626695511910847709250),(499,2751758344),(500,15053020595190753755202),(502,923326993851793540),(504,9039976579837755703462),(505,932334193106534532),(507,6375833623),(508,986377388634980484),(509,92919471194245),(510,119860593524899),(517,454893802491338793),(519,123157584470148),(524,9408852908469007302810),(532,7248404551),(537,69824827482185),(539,7933005284632488460420),(540,68726255534148),(573,2150158273189152981948456065581074),(579,15100682376),(580,981902380739747986),(588,50583239688212),(591,14765695172),(595,1153060608130384085),(605,122060220711062),(608,1013428127551529110),(614,33247747683392912806502438),(631,32039965719555534293139522),(668,134152566751395),(669,42373828161867756138708394333491093526),(680,16913375373),(682,15436906723),(684,4612208486565724725284),(692,224307217989731),(694,9003051565391419875492),(698,1062977070777794724),(701,1071984270166614182),(703,88859700516782703827542022),(716,1071984270166769830),(718,125906229469331),(728,120960574554245),(733,6308945975),(734,119989097627488584571437060),(735,56630687752233),(736,40877614981342250285772216507033788452),(745,8043708269822064246824),(746,13429788191944442740780),(751,130307430383788),(752,138554371571884),(760,13503584176538181550126),(765,139654017630414),(766,131407076245678),(767,139654017433774),(768,1144045712428351662),(778,3726625148993387438100),(779,55530907869257),(832,19275834390316237638592738916032364548),(833,6328078753869232509845562166845425766568632177058751040241668),(836,76473561164703735578198178),(841,37783470284472382948671549),(843,9445881522744773222562),(849,47834259333127),(861,1153060608667254972),(863,1148536116574019782),(875,1153061708313116862),(876,9298185943824139460677),(882,1751936540138848260),(883,4827785482278566801817606686490711),(884,1769950938648330244),(885,1787965337157812228),(886,8412616116498780954676),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,945855437886111891),(893,77380661434346622783234227),(894,68727262249019),(895,382836208453361669),(896,9445881522747256307872),(898,3252501),(899,88859848212345678522023959),(900,3318037),(901,19275834343268471073869827253957967878),(902,3318043),(904,3219749),(905,3252517),(906,3285285),(908,15089670863666976956420),(910,3252519),(911,3285287),(913,17614299407966004716580256585609658375),(914,1769972931565568044),(915,882795696649994373),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(920,14499618272979467206722),(921,37480611536681379444654146),(922,144296839210555928168030771995941166981159),(923,3691380768),(924,262474118076966323544475885574),(925,4279923881266553200681),(927,11601962833829737342501603917040870190543802638342),(928,3252549),(929,140752589652175),(930,3318085),(933,3252551),(934,3285319),(935,3318087),(937,14942340130748496445506),(938,120960709206197),(939,14610298737421724516418),(940,125906363785389),(941,1031445275242807497),(942,15053110685878018850874),(946,3318109),(947,191323345494095),(948,563013732344234035),(949,7785350250756844994706),(952,80273342496875),(953,756685010740740136),(954,1026900988382969956),(955,900800198816596040),(956,954843394345042004),(958,307042076661112988414421516332),(961,1134987379439861884),(963,1652879341253935148),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,123155101302916),(969,1153060604975915181),(973,1153060607123661005),(974,810728206269186100),(981,134155519828178),(984,8781695141208258961583),(986,139103322169557),(988,968391031162069127),(990,1040435979809554582),(992,113811198795911),(993,15053034108739421585474),(994,68726255484964),(995,8117526774614976856224),(997,1031427681311695017),(999,486444289657053225),(1001,1026937826452086931),(1003,633901768398830479986183807017),(1005,127008023060627),(1007,108311089848390),(1008,68726255427661),(1010,118210789040294),(1015,633902378470230605125892980886),(1023,56628540252201),(1028,1044935730206638215),(1036,414377899861377029),(1039,936859236700815493),(1040,486444288650321940),(1048,43984559145005),(1052,9003042556542897651821),(1054,563013732344234037),(1056,69218862391226613965422652),(1058,5838921781),(1059,68727664967725),(1060,385041),(1062,4280099526050402705444),(1064,2751774728),(1065,454900949786730537),(1066,9335065928324670046342),(1068,19275956037725488262696618093675855876),(1070,19275956037725488262696618095085256710),(1077,4280099535397795209252),(1085,9335115478367811158180),(1092,1103503968926580886),(1098,119989023840511190087385094),(1103,17614319690372888063741565640026431525),(1107,98531217785703672605704233),(1111,6375989296),(1113,3468402264857574277141),(1115,4026982432),(1116,463922444504809545),(1117,69827377741886),(1118,69827377741879),(1119,51682885672982),(1120,95118830076058),(1121,4612208495363965493316),(1122,69825297276990),(1123,1026915284316102793),(1124,108313439240333),(1125,463909248217432086),(1126,463922444504735766),(1127,9003038039198368415894),(1128,69827176489022),(1129,1153061708313116883),(1130,990911775527551116),(1131,67624126308374),(1132,69825297047574),(1133,51682885394454),(1134,34088551882774),(1135,47832917008437),(1136,9445881522748330311893),(1137,1148539965200285846),(1138,572025879938170940),(1139,1819512527668027438),(1140,1098995421161267333),(1141,9445872512251077689564),(1142,60480052568134),(1143,9408979022453115945148),(1144,9408979012007419617453),(1145,802215371554238147716746117124),(1146,73753182891143743537709225),(1147,74357498236005668642955430),(1148,1040449725517078678),(1149,69827377872990),(1150,30240126828564),(1151,572017632124526614),(1152,103366241132713),(1153,1139527817807634633),(1154,69827377872958),(1155,9445881522748867313852),(1156,120960574963893),(1157,1031448024156020871),(1158,69827176415287),(1159,120960574922953),(1160,12818186272),(1161,9335178535359059820653),(1162,69825901232176),(1163,262470492037476332793191841836),(1164,134153036538003),(1165,1107986125593690175),(1166,382843355748802580),(1167,1148522370866495638),(1168,855784545856962695),(1169,887309742778802308),(1170,1153060609606779061),(1171,139102986608850),(1172,1044947826982305928),(1173,139654017376430),(1174,14295867593),(1175,16980041909),(1176,9408663734190281719840),(1177,1148522920622260386),(1178,522474188402360356),(1179,127554691555464),(1180,1153060607592603709),(1181,15100723336),(1182,69825297342526),(1183,116010759012502),(1184,1139534415481462938),(1185,1148518522240155798),(1186,522464290582978580),(1187,69825901346878),(1188,1153060609606820021),(1189,1153060608667254963),(1190,1126021967399051411),(1191,69825901379654),(1192,69825901404230),(1193,8523538487),(1194,968374537145335958),(1195,14429905059),(1196,1143997327339405366),(1197,110511657238673),(1198,10805018672),(1199,1310729),(1200,122601385639958),(1201,1099004217455689861),(1202,4026982448),(1203,69822679760934),(1204,4026794001),(1205,8560320698775009566884),(1206,8117549280517546049682),(1207,90712930852902),(1208,8523218976),(1209,9445881522749001547998),(1210,262468981064678267941168398340),(1211,463926290647785513),(1212,76171329691790631067287748),(1213,1139514621721690274),(1214,76170886956420413016080517),(1215,522450545815232548),(1216,2150183033198643116711202311913476),(1217,4612208495364569268260),(1218,76473561146694288360972484),(1219,134152566751293),(1220,34088551882790),(1221,139100905914530),(1222,522476937181552708),(1223,486444291267928132),(1224,75566866777478066511241399),(1225,454892702644117542),(1226,3431441215018022117381),(1227,572025879938302044),(1228,69822679785510),(1229,76473634987712128990462130),(1230,454889953395015685),(1231,1026920778988101686),(1232,563013728652902420),(1233,4161085472),(1234,1148555905367113890),(1235,68723033899040),(1236,69822679785494),(1237,38388007008285834059677745),(1238,4280099539246220197961),(1239,8412616117598292582454),(1240,4612235521359306440781),(1241,68726255165481),(1242,1098981675453816996),(1243,1040433780048076967),(1244,105011884277870),(1245,563000536661000252),(1246,495452588020785190),(1247,554006533089566788),(1248,103915996954786),(1249,68725651431484),(1250,54406274023590885853798440),(1251,454910296977907782),(1252,1130537659506532516),(1253,55528894308390),(1254,134152566751405),(1255,990895282853126277),(1256,9335097462319832473764),(1257,69825297104947),(1258,3691298838),(1259,9445881522749001547966),(1260,30240126844950),(1261,134154714497117),(1262,8560320698775009263749),(1263,47833453846550),(1264,68727664844892),(1265,1108003719927218271),(1266,7674638263316085088398),(1267,563013731270230067),(1268,125908847075461),(1269,75566940623001156706558099),(1270,114358941237381),(1271,16980287698),(1272,3691421734),(1273,1108007568553975958),(1274,995364245313847404),(1275,563017031415668781),(1276,10738647049),(1277,53199193175658590463164552),(1278,13490266272),(1279,100065222246449),(1280,9408979023552627589310),(1281,14765695045),(1282,8302025743298712887456),(1283,134154848739524),(1284,10805035068),(1285,8523825246),(1286,8523825239),(1287,522476937181290532),(1288,554006529867948068),(1289,105014636109975),(1290,495452589698629654),(1291,5838921778),(1292,69827176489054),(1293,17047216301),(1294,9408915964908889538722),(1295,9076811512392852299974),(1296,1108009218089869510),(1297,118210789040275),(1298,15101239492),(1299,810727103200305204),(1300,454910297112084500),(1301,60480052568102),(1302,262472003526819271502291460100),(1303,12147204133),(1304,117112082825397),(1305,56630419439654),(1306,77380661434351023514378446),(1307,68727664844860),(1308,91819959566471),(1309,4280099542544755081293),(1310,1098977826827403397),(1311,69827377684535),(1312,67627347927110),(1313,9445872500153832251552),(1314,35062243352584862363623495),(1315,1153045214363574432),(1316,74357424264358147099336872),(1317,13490192517),(1318,8560329705973257527462),(1319,563013731874275364),(1320,69824827506710),(1321,14294949957),(1322,40136737955848),(1323,40136738152465),(1324,1040435979809603759),(1325,134154580041892),(1326,463926292795432998),(1327,69827377725500),(1328,463918595274227734),(1329,131400163344478),(1330,121504558719036),(1331,609133602644441497256705409062),(1332,8707854109071897624645),(1333,69827377684542),(1334,9076843046387409870919),(1335,16913170549),(1336,125355601207437),(1337,1035944471051493460),(1338,463918595878494230),(1339,9076843046387410083975),(1340,69827377815646),(1341,609138439011874827515152629926),(1342,125908377215123),(1343,77380661366797577248817318),(1344,124807187701924),(1345,15235195044),(1346,8781690634858913120422),(1347,118211795779765),(1348,1157564206750924981),(1349,1148541614467629206),(1350,360328106927792145),(1351,59378527240209),(1352,120960574365829),(1353,1040432131183132807),(1354,1143993478645424169),(1355,495452589698654246),(1356,9372054009105486356630),(1357,125906229543045),(1358,900812843401150480),(1359,9445881522744773197999),(1360,1107986125795221654),(1361,8560329696077853819015),(1362,1148541614467727510),(1363,117659959222405),(1364,100616455241791),(1365,74357498236005667501957255),(1366,69826236964912),(1367,9408663735841026490518),(1368,56631627399206),(1369,9335151509363249086587),(1370,8523849815),(1371,77380661434328480908484770),(1372,4280086028997496553522),(1373,1153060607929000124),(1374,1153045214430232671),(1375,1098995421160743045),(1376,62871559093858647918919702),(1377,1135007169977704471),(1378,5838921766),(1379,563017030879117397),(1380,8560329705973257527465),(1381,77380587633871627382128813),(1382,77380587633871626778149068),(1383,1153060608130425045),(1384,69824827285557),(1385,32989040254996),(1386,69823015346224),(1387,9408663734191759048854),(1388,8523317280),(1389,563005483657854993),(1390,68726255329297),(1391,8486403092793753395252),(1392,77380661434359819607163062),(1393,119989355976491107170304004),(1394,14942340133497879494722),(1395,1035926878865449012),(1396,9371972920119111884869),(1397,17047142463),(1398,4161011729),(1399,68726255394893),(1400,1139511323186765957),(1401,63777589254200074196631684),(1402,16913301621),(1403,7859263343234412232836),(1404,8117526758669507674244),(1405,109963377180735),(1406,15302295669),(1407,824251100920053800),(1408,51682885673015),(1409,824257697989820468),(1410,454896551270432809),(1411,1098999269653364805),(1412,98410451886102),(1413,7047444454062500708488),(1414,14315051745353585434628),(1415,8412706192895818137760),(1416,563009333827960868),(1417,6936790978778857381956),(1418,130307430383781),(1419,68725181653069),(1420,2150190453584585897409895756611588),(1421,9445881522749001416894),(1422,16039903280),(1423,69822679760918),(1424,572013784303329321),(1425,495452590638030889),(1426,9445881521099733065823),(1427,4026867744),(1428,876592),(1429,68726255132717),(1430,124804368728071),(1431,34088551628819),(1432,9445881522747390746814),(1433,77380661294713593589498018),(1434,130307430523052),(1435,16039673904),(1436,45633893752854),(1437,604186376438693866780916883634),(1438,463924642386993193),(1439,7382573073),(1440,1148536116574019785),(1441,69822679752751),(1442,138554371571901),(1443,247725470047715335),(1444,1144034165945630846),(1445,7674750854956036792453),(1446,995359295028215828),(1447,15905701968),(1448,876624),(1449,77078319285472674971369662),(1450,59380406452260),(1451,454893802491289620),(1452,3691421718),(1453,5111583206059196315920113299284053),(1454,463926291520200745),(1455,4612208489865736052791),(1456,9445872510600803426485),(1457,68727262117947),(1458,9408965508355497582782),(1459,56631425884201),(1460,69827176046639),(1461,63777849122883),(1462,16980353131),(1463,35062243352573865502228500),(1464,1040453574143393993),(1465,136953301189333518098429958511866025859100218245939221),(1466,63778855886884),(1467,572013782222954537),(1468,30239858483222),(1469,563013731270107168),(1470,563005484933226573),(1471,4612208495364569530436),(1472,981897982156251301),(1473,56631425687559),(1475,522476937315917860),(1476,123159933731020),(1477,463924644064911433),(1478,105007051849766),(1479,522476937315917892),(1480,522473088353935396),(1481,1153060608130326709),(1482,8523702366),(1483,8523595835),(1484,2150158273491421285300415744196626),(1485,9076870067985376272585),(1486,122407539720160235898421252),(1487,1098999269787607236),(1488,9445872513900345000045),(1490,1067478470777864352),(1491,69827377455136),(1492,36876517633819180668436517),(1493,9445872501804106219680),(1494,563009333827764284),(1495,108312969494662),(1496,8389091360),(1497,22542538678277),(1498,14610321265866765189166),(1499,1040449725718405270),(1500,91812442480648),(1501,105011884277854),(1502,743157717439127620),(1503,4280099517803394138117),(1504,63778855886916),(1505,69826370846779),(1506,120896862088018261816279058),(1507,65894390187793823386845316),(1508,247610980104290664207699984388),(1509,68725584339004),(1510,1819512527466668073),(1511,981902380337037398),(1512,522468140417458244),(1513,1040453574143418569),(1514,8191322725117680476198),(1515,8560329699926614810760),(1516,9003038045797384519812),(1517,9408979023553500029150),(1518,563017031416061997),(1520,463901001544704022),(1521,8412697195593711812805),(1522,1008921229187940551),(1523,138005085331620),(1525,609136625549358428175966994566),(1526,1044949476249747589),(1527,131407076245695),(1528,33539064520742),(1529,8191322751502737924134),(1530,990904630581133457),(1531,9335097462319832539309),(1532,631424986976139917556660486318),(1533,125908511531209),(1534,563005485335814217),(1535,1108007568822427783),(1536,1067478469435760772),(1537,56628540227631),(1538,463901001544548359),(1539,56631426162767),(1540,109406776270916),(1541,7382630441),(1542,140202431144134),(1543,722992045518114597826852093956),(1544,563017031416119349),(1545,1076486768202145926),(1546,1076488417469587590),(1547,122608969900183),(1548,981902380739747991),(1549,7859218307238809895077),(1550,727939573918184966781059522583),(1551,553999385324347465),(1552,9445746397715132653728),(1553,77380661434355418943291554),(1554,122604070322238),(1555,139103322153156),(1556,68726255288373),(1557,68726255288380),(1558,563005484463366204),(1559,14429905056),(1560,454910296508121096),(1561,609136020496080757307890466966),(1562,135252212596871),(1563,1108007568553951415),(1564,10738606213),(1565,495452590436966473),(1566,7785431311700773118084),(1567,1035950523265114246),(1568,6198763614035793461288),(1569,56631426146377),(1570,9297915687712309362728),(1571,125906699329714),(1572,8486511180289758052453),(1573,1310855),(1575,495452590638293065),(1576,8412674664949647474820),(1577,21103644601263457986108502108830941228),(1578,117110606307506),(1579,720658409120669764),(1580,454914145604223049),(1581,87970997739653),(1582,130307430424748),(1583,131407076384942),(1584,74357424264358147099312296),(1585,69825297277007),(1586,9335178535359059173437),(1587,9003042553245503996105),(1588,7382630417),(1589,522469789684899860),(1590,490936345016475718),(1591,11342708869),(1592,1098986623591686278),(1593,4501528025423478710325),(1594,120960574890117),(1595,8191345278856858321046),(1596,120958896709765),(1597,10133889077),(1598,563013728652902436),(1599,1144032512986611838),(1600,1013431976714698897),(1601,9408884439714182586569),(1602,134155117174939),(1603,125906699329705),(1604,3691249681),(1605,8117549289861649940613),(1606,8523218961),(1607,8523161617),(1608,1062977070777794597),(1609,8302034753246612496544),(1610,8449545644995674964101),(1611,1040449725517054102),(1612,70126147096801536703266948),(1613,13490266262),(1614,77078097838972647616594086),(1615,67),(1616,8560329696078257004680),(1617,9408839397120100843670),(1618,125908377288905),(1619,1139548160517644476),(1620,14647165178680061501444),(1621,139103322153170),(1622,990895282853167237),(1623,9445746397715132317841),(1624,1108003719927685270),(1625,7933032307332180639879),(1626,92919471194257),(1627,134154714497229),(1628,1148544913002610895),(1629,34087612186641),(1630,110511657238663),(1631,123709353992388),(1632,1108007568553951367),(1633,130307430326444),(1634,1108003719927357575),(1635,140752589668572),(1636,77380661420849021262217422),(1637,562982942461566996),(1638,47832447107091),(1639,1139528917520589001),(1640,16980304085),(1641,13355892871),(1642,1108003720128544903),(1643,16980598997),(1644,109412145610887),(1645,450577),(1646,118208238518407),(1647,118210990178439),(1648,69827377815614),(1649,1099004215307944105),(1650,125908847075529),(1651,118209647952019),(1652,1044949476249731241),(1653,123709488226439),(1654,13503584176538181550119),(1655,69825901084731),(1656,609136020754357694537387278470),(1657,83016819294246),(1658,10805018679),(1659,1031445275377049801),(1660,1108007568822427798),(1661,13490110597),(1662,125908511531204),(1663,1107986124788383891),(1664,8560329682331811217544),(1665,1843350),(1666,76473782561661418050551856),(1667,8523669571),(1668,7932955736241568268438),(1669,1013430876867518663),(1670,1139534415078768836),(1671,1148557009039925461),(1672,1040432131183288470),(1673,117110136520868),(1674,13221675141),(1675,9445872506202152755387),(1676,123709488029832),(1677,2435204416456364179460),(1678,1144037465621381325),(1679,15100723209),(1680,122060220833975),(1681,1013430876397371487),(1682,9335178535360133562461),(1684,125906363785380),(1686,110512261300374),(1687,10067443745),(1688,105013427896368),(1689,14647174191377277050886),(1690,604186074244249544311061151885),(1691,125906363785385),(1692,68723637919776),(1693,981901280825409620),(1694,17614360195764021198591594200123359236),(1695,139654017433777),(1696,14429716627),(1697,1040435979809603750),(1698,47834460635158),(1699,9408911461862038323398),(1700,9298226474024447312005),(1701,604186074354943536044875022504),(1702,88859848212345678522023942),(1703,1040457421293019305),(1704,819748050108334096),(1705,1013429776953188487),(1706,423386197889835030),(1707,1067469673342738564),(1708,633901773896676362166604251298),(1709,122060220711095),(1710,73752924623204367514050724),(1711,4612208486565254938669),(1712,138551150149807),(1714,9408884439712303276198),(1715,16980287635),(1716,8523538454),(1717,1144053405720756278),(1718,123709488275637),(1719,6973648475517619568776),(1720,1108003719927611575),(1721,4990047236500344315685013342699654),(1722,100616656650375),(1723,1310743),(1725,8523726942),(1726,1008906931979468932),(1728,959376683940782227),(1729,9445872513900344942780),(1730,1130537661654278340),(1731,1153045214430617760),(1732,631419243840446821342454792354),(1734,9335178535360133865660),(1735,5369094183),(1737,19275834343267866352692088810019897350),(1738,69827176529999),(1739,19275956124392777173162765053535305764),(1740,1040455223679312073),(1741,69826371084375),(1742,572017629976780822),(1743,9408979015306290380975),(1744,2576128491667288936085707345477676),(1745,1013429776952729733),(1746,252559716987521837668862312452),(1747,628947897160025248592247275670),(1748,262463237744553761983627837444),(1749,463924642588180487),(1750,74357719601440899416244374),(1751,9076870067985376010409),(1752,8412679160296561352741),(1753,21763099804354644795244548),(1754,1319590975911280644),(1755,247607956756593339174915981316),(1756,262460819745340580137078677510),(1757,262470492037476332790507159556),(1758,122060220588179),(1759,4280099517803394310164),(1760,1044931881915957381),(1761,8781690621112601616550),(1762,130306893258912),(1763,122060220399751),(1764,32644723754748930249170997),(1765,423386199232208969),(1766,572004986935435337),(1767,2150170652891814139102065022378005),(1768,55528894382125),(1769,2435204417556077133828),(1770,631424986976139917556459077794),(1771,17614096571487847391846150224063021060),(1772,1153060608667295932),(1773,88859811120683203371794438),(1774,1071983720276615337),(1775,963883583378350217),(1776,454892702644117512),(1777,9076870068535266394247),(1779,3800484190580187258921),(1780,1108003718115508390),(1781,604186074281156559751379189928),(1782,463904850171043881),(1783,463901001410486280),(1785,1843336),(1786,2535571103424878000936832075251758),(1787,69822679662614),(1788,9445881521099197178046),(1789,4501528025423814213651),(1790,122604070346807),(1791,7896134315035445354647),(1792,391858250309730311),(1793,11208491143),(1794,14429610120),(1795,8523317296),(1796,626471413061253009550160543838),(1797,118209782218888),(1798,10067517576),(1799,563013732343971899),(1800,572008833883758630),(1801,1013431976714305617),(1802,1139534415213011140),(1803,9076798001592157913238),(1804,9297983254904349687932),(1805,1157563657800638679),(1806,3394583752918373408805),(1807,490917101146767368),(1808,9297726534879094947892),(1809,572013783363805225),(1810,12013199415),(1811,522473088689348653),(1812,8117549285463603429509),(1813,1842030525804879918),(1814,1108020211259728038),(1815,2150190453584401461496005454520324),(1816,8707908163813708046500),(1817,8523849822),(1818,14966317181),(1819,3800484189480675614761),(1820,1319612968828518444),(1821,563013732344225877),(1822,1114145),(1823,1004372540053184550),(1824,9372085538152712339582),(1825,4026925073),(1826,7248412689),(1827,1035941177416278183),(1828,97318457409577),(1829,2251609940426824538008949281472556),(1830,572025879938302012),(1831,1328598175166021636),(1832,9482765981702570795172),(1833,269902968825080357342314709038),(1834,12684083241),(1835,217710416355372),(1836,34088820334630),(1838,463926292795170823),(1839,4280099542543613730821),(1840,8523726907),(1842,572008835561693263),(1843,9372081020260507680928),(1844,572025879468318782),(1845,157908632449298982912766683067547977613332),(1846,8302034753246343725201),(1847,17613609726801645310645872814238875652),(1848,4161241129),(1849,6752310062980900307046),(1850,563013732344258651),(1852,13429788191944442781740),(1853,76473782561670216290910256),(1854,2150158270771006118243477641109550),(1855,563006585048834121),(1856,4161241133),(1857,8389115949),(1859,262470492037476332793191866412),(1861,262474118076930293647676858374),(1862,4575269964073514057776),(1863,563017031416135757),(1864,52232104517700),(1865,68726859538512),(1866,1819524075560099884),(1867,69825901150270),(1868,9408695262138332397718),(1869,55528894341140),(1871,10067517573),(1872,4827785482278566801817604606115927),(1873,47832917008403),(1874,26391030702085),(1876,1010197459362776192571587182654),(1877,1148557009979449525),(1878,1148557005415686198),(1879,1148518522441482390),(1880,76169005104756330836492342),(1881,63778855731250),(1882,1008909682771525686),(1883,29140078370836),(1884,119688268305299409180672066),(1885,2576173060833507544699557974130750),(1886,69825297104943),(1887,234199826416320516),(1888,4026925103),(1890,7248412713),(1891,168799329948907393868123383640443687665685),(1892,360328106927628293),(1893,1153060607929073824),(1894,135252682399907),(1895,75319768064038),(1896,15089733919010300411908),(1897,234198726703366148),(1898,10773389486384832880644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dcc1a8816b1015 0x2dac408851f0a32 0x11c42498127138a 0x2d6c00483270c9a) (w 0x1d144794b5b82fe 0x56c2588717007e 0x357c149842f0856 0x2f2c111861f0406)) (q (w 0x20f417384090d3e 0xa409389c516b6 0x11c4193849316d6 0x1b62093c0090c9a) (w 0x124c004880102d6 0x225c32684710aae 0x34dc4504203824e 0x49c400817f0406))) (q (q (w 0x373c436417f8012 0x1254249813113fa 0x215c44b817f1036 0x193423881271002) (w 0x116430841278012 0x80e17c8c8682ff 0x242388a2d0fd5 0x34c5604717993e)) (q (w 0x27f416480fb0a7e 0xeec41a89af0106 0x14e2164c34f08e2 0x28b41644539828a) (w 0x327c093851508e2 0x155c1ad835f0e2e 0xb2632684710926 0x59c33086fb0541)))) (q (q (q (w 0x20a441586dd0a7f 0x1bee00488350fd6 0x200c3fb86851d55 0x1abc2bc47178012) (w 0x59c643853f1506 0x3aac447453f8cc2 0xa823a2c6850a7e 0x1d1445181671c4a)) (q (w 0xd3c33085150e2e 0x11c416486fb0926 0xb2609385150c9a 0x1fdc36e89cd1665) (w 0x198400487b31006 0x1b7434b46fb84f2 0xa9c33083bb0a72 0x124c4678ae88777))) (q (q (w 0x9e432684711a6e 0x1bec57883bb12b2 0x145433082c9054e 0x2342ef42c9824e) (w 0xeee08986bd0116 0x177e36e81311d95 0x1bee09385151052 0x1e5a2efc5df0fed)) (q (w 0x1c5e09581351912 0x1d1616488110df6 0x27f440583511459 0xcf400487e90e8a) (w 0xb2424a84930052 0x211437d84710c9a 0x211440e46fb8df6 0xb2437d88350e8b))))) (q (q (q (q (w 0x233e03f80fe8df7 0xb24479c1311021 0x155c1a88b72938b 0x27144fe86ed1016) (w 0x243f4851f0a32 0xc9c16486fb193e 0x271632684710926 0xcec1ad82e5122d)) (q (w 0x98442483031d8e 0x4ac09787a515da 0x146428f864d193e 0x11441208b36945b) (w 0x16941eb8dc10b32 0x9040e843d78336 0x223c76385a702d2 0x22441ca822306b6))) (q (q (w 0x12c43c8838307ae 0x35d407a80d301c6 0x373c4318083145a 0x2423887f70a32) (w 0xf5e1a7864d193e 0x262c00c800f0eed 0x35d44fe82510e02 0xc8c6e781310bbe)) (q (w 0x27141eb86dd1636 0x19b464f83270926 0x1454004864d08e2 0x49e37d81270d1e) (w 0x4c44fe8dcf10dd 0x207424a84931132 0xb24093880310b6 0x49e004864d08e2)))) (q (q (q (w 0xb2619a86990c19 0xf5e48b8b79044a 0x1bee40089fd10d9 0x1cb204bc203012d) (w 0x2b9419b884905d2 0x2bb43d2420389da 0x4ac0978309138b 0x80e0968202945b)) (q (w 0x9c410188cf0f49 0x25c44b8309142e 0x1fdc19e84e9145a 0x25e09388290012) (w 0xa6c415899f1779 0x4c47094203990e 0x321c4d78202919f 0x168c749882a8407))) (q (q (w 0x26dc10c8d650be2 0x80c17782f51382 0x27f43dd864d119e 0x29d441683830262) (w 0x208c23880d30962 0x4c400487eb13fa 0x167456e882a8407 0x1fc03887990f1a)) (q (w 0x208c10180f500f2 0x243f5813113fa 0x9c474183d68407 0x131c1848ac5142e) (w 0xf5e06f84ed0a3e 0x233e33281670ad9 0x33b40c78b790591 0x3ae438e80090716)))))) (q (q (q (q (q (w 0xb266a28049024e 0x2b943c283d70405 0x1454274851f09da 0x80e093833d012e) (w 0xf5e1018ead1065 0x200434286dd1249 0x249609384e90012 0xdf4436853f10c9)) (q (w 0x28ec00f89fd078e 0x1243118d1b0042 0x285c75184970962 0x100c2038309158a) (w 0x11c4245873307fe 0x14fe06f833d0c9a 0x14fa560c6dd0a89 0x80c1eb89250262))) (q (q (w 0x131c28a851f012e 0x103c5574097824e 0x80e3e8815f02ca 0x145400487f70516) (w 0x3e2145c097054e 0x103e52583d795fe 0x1fea154c7590551 0x2c3c4e08e7f033e)) (q (w 0x2bfc15c8a9b0ff2 0x1fc41548aaf1266 0x243d98131081e 0x240229fc66d04f2) (w 0x240619189331382 0xafc3bb838b0f1d 0x64c0cd84b11382 0xa9415c80d301c6)))) (q (q (q (w 0x249633682791202 0xa6c1aa82dd1855 0x3c0a082f10eee 0x27f46ba89250032) (w 0xa6a178c4710262 0x6644a149259ade 0x57c03c892495d3 0x13a4178853e924b)) (q (w 0x14fe1458097024e 0x2bc600483df1001 0x1e0a57fc1310515 0xae40718933124a) (w 0x1f8c33682791286 0x66c52e88a8924b 0x1bec4928b0f82f6 0xa9c0048e211aea))) (q (q (w 0x14fc57883df15fe 0x13a428a80970516 0xb245624097824e 0x10bc3a987850612) (w 0x13b426384710962 0x202c145c0df024e 0x243f4880713fa 0xb2604b88110262)) (q (w 0x1c0229fc0971021 0x151237dc6dd1316 0x206c29f86dd0e2e 0x49c27485150592) (w 0xba40ac42c9812e 0x204c2e28bad0ace 0x7c1c18adf1a9e 0x1fa40698b030962))))) (q (q (q (q (w 0x1fc51383c68a7f 0x1fa429f80f500be 0x14fe3f489fd1016 0x1c061c18d4f15bd) (w 0x1c8c37980d70962 0x14fc1aa86ed06ae 0x1fa423889fd1016 0xb2440281310012)) (q (w 0x131c1f4864d1022 0x49c75c871309da 0x14fe28f8097100e 0x13a42a0845118d1) (w 0x1b7428a81350f2e 0x2f6c2f185451036 0x204429f881b0dba 0x25c16488050cda))) (q (q (w 0x25e09384e90a2a 0x92412a8303122d 0x926173833b066e 0x2b4c18c82eb04e9) (w 0x9d61f480bb11be 0x223a164c0e71241 0xe544488d4f1856 0xc06e84b10706)) (q (w 0x1fdc42184710922 0x157c391453f8012 0xac34e86eb0e2f 0xa54148861f04de) (w 0x9d4414853f092e 0x131c2388eb907d2 0x49c173884309da 0x14fe28f864d012e)))) (q (q (q (w 0x9bc14a82df0d05 0x125c1af854f0dd6 0x1c8e1308e8c8d07 0x327c29f812f0f4a) (w 0xbec0894921824e 0x178c3d28dd50116 0x2484746860b04c2 0x19b434287d109d2)) (q (w 0x147c3998403081a 0x49c64f84c70a2a 0x211429f88971052 0x1c3c0ad453f812e) (w 0x92627682489243 0x2f406084190035 0xf6c078892908b6 0x20b40418d2d0b4a))) (q (q (w 0xe0c1c683951046 0x88c01e80dd0962 0x1bca492c4710952 0x9bc015869d0e2e) (w 0x125c14a82910c3e 0xb9c28f83e9124a 0x13a4326847109da 0x14fc0988c9f098e)) (q (w 0x243f58127012e 0x1c5c56088328e2f 0x14fc09884e90a2a 0x4b41244717824e) (w 0xa541ab8ed08493 0x11c43518223092e 0x327c28f83e90c9a 0x1e5473687f0924b))))))) (q (q (q (q (q (q (w 0x30a46a78864944f 0x12c41c1839510ce 0x124411189fd01ba 0xb9c4928a2708e2) (w 0x327c28f824909da 0x2428a84e9098e 0x1a742af89808447 0xa54148861f0056)) (q (w 0x147c4928223092e 0x193423884ed05ce 0x14fc0988c9f098e 0x88e38b8127012e) (w 0x1b7458d83230df5 0x92633687b31002 0x1a24c0cac110d9 0xf1c37486f90e46))) (q (q (w 0x9244fe89810d46 0x101c24b80cb0192 0x88c28f87330806 0x2432684710e2e) (w 0x327c26384e90a2a 0x49c04b853f0262 0x131c28f82748447 0x49c27682a7067a)) (q (w 0x189a124c0970446 0x1ba43ae871b0afe 0x125c06580c90176 0x12c418c8313080e) (w 0x37c46f8733055e 0x131c00482490a3e 0x9ac23880a3024e 0x193411182a7067a)))) (q (q (q (w 0x59c4da4097812e 0x8bc4e040a38cca 0x1e40b282bf038e 0x66c68882b912b2) (w 0x20d413c87e70ce2 0xe2c2a78d4c8177 0x228c35180bb1156 0x4c44fe8d3710de)) (q (w 0x207428f8eb90e3a 0x216c004880308e2 0x25c41a81271132 0x20c4ac80fc8177) (w 0x2494111c86f18de 0x131c05d82e70262 0x226427680091006 0x21ba05dc097024e))) (q (q (w 0x2440189fd0516 0x226442d80bb0262 0x35ac45a40bb812e 0x2262124c0970176) (w 0xcca13ac0970262 0x395c09681c70482 0x5540348149051e 0x1b9445186f71722)) (q (w 0x3240cd8d4f0dd6 0x1a8c24b83c71156 0x88c201840714ea 0x216c263864d0e66) (w 0x256403c801f04ea 0x34c2588383106a 0x200c05d8249103a 0x11c409380970012))))) (q (q (q (q (w 0x100c2038c568493 0x92442d87330446 0x2440180bb098e 0x147c13a8127012e) (w 0x1af421180928447 0xa6c31f815f0776 0xafc14f8c870226 0x13a4124c66105f2)) (q (w 0x2ec45a8275024e 0x1d1404b80091006 0x1b4204bc0970446 0x4ac07c40bb888a) (w 0x275c2248534824f 0x24cc09c42239636 0x157416586268273 0xa5c14a8bbf0de6))) (q (q (w 0x24041524275892e 0x25c45f428b8cda 0xc4e0a485628597 0x1eea165c0df0595) (w 0xcce0a281431286 0x11c432688b30929 0x2c0414588288a3f 0x3542145c7f70fa2)) (q (w 0xf1c09880f508ae 0x14d664d82f11046 0x1fac55781310551 0x374c01085350553) (w 0x13a40238c9f0922 0x14d606980090666 0x1652154c3330551 0x270433485f50b46)))) (q (q (q (w 0x59c643882d1506 0xbc441189af0716 0xaa419983831936 0x9e457442a98012) (w 0x14d4154849685e3 0x13a4069864d08e2 0x34c004828b01be 0x147c45f8471095a)) (q (w 0x3444140879c8517 0x326c07a8adf00f2 0x4c43f488051aea 0xa2c40880df0553) (w 0x11c445f80d3095a 0xbdc14e428b8012 0x1f4413c8aaf0406 0x37c414451f8cc2))) (q (q (w 0x225c45f80d30a3e 0x273228fc0090fee 0x200413c8aaf0cc2 0x14d619980090fd6) (w 0x20b454185a30aed 0x26bc330838b02ce 0x14fe1a78ac31046 0x34dc4e686610db1)) (q (w 0x12b429f8279155e 0xccc32684710926 0x14d40698c9b01a6 0x22fc06f88bf01a6) (w 0x12b229ac0970516 0x17642bc855315be 0xd3c37681630cba 0x1fa432684710926)))))) (q (q (q (q (q (w 0x1edc09c881b0012 0x34c64d80090fd2 0x243f48805117e 0x25c14585351602) (w 0x9e410182a08a6b 0x356415242038cc2 0x198436e80d31542 0x200445f866d0d0a)) (q (w 0x14fe00487b30fd6 0x21b22aece191065 0x20cc7108eb1161e 0x1b7434b8eac8aff) (w 0x13a429f8c9b0afe 0x147c45f80d30666 0xa2e04b828b0a6a 0xf641ea85a718b9))) (q (q (w 0x2c04145451f8106 0xaa4256428b812e 0x34c408800908e2 0x37c04b828b117e) (w 0x1a02145c097117e 0x353c44742a98056 0x218c1c583551122 0x4ac72b83368a6b)) (q (w 0x2cc06580f90dd6 0x1a0229fc2e701a6 0xac5cc869d0abe 0xa4424b861f04de) (w 0x2f2c3268471052a 0x4e40fa853e8aff 0x34c3e888431052 0x210c173857f01be)))) (q (q (q (w 0x14fe02380090fee 0x395c095812f1389 0x2cc06580f90dd6 0x1f4409c81f51086) (w 0x243fb882901a6 0xa5c13a82a88d03 0x1af2154c497092a 0x223c32e85d905f6)) (q (w 0x16142f487290d06 0xaf4448817b0722 0x9a4311826d1a22 0x1a1442183b70552) (w 0x1f4409c81f50cda 0x101c274882901a6 0x1a0424a849701ae 0x12b4023853f112e))) (q (q (w 0x193400487f708e2 0x14d404b828b117e 0x19344148681092e 0x11c1c180090fee) (w 0x25c45f8471095a 0x178c59f42a98516 0x22fc06f82a88a6b 0x353c45442a9812e)) (q (w 0xa04688453f8db2 0x1a0e6cf86fa8d03 0xe145cc8eb90925 0x395a34bc64d08e2) (w 0x4b419d833704aa 0x1a8e098895a84ab 0x1e7a36cc7f10f2a 0x1b640988d2d196a))))) (q (q (q (q (w 0x1bac34b80d304aa 0x2f2c2bf80c90196 0x11c64f800905ce 0xb0c50e87fa8aff) (w 0x95c36c872d0716 0x178c30682610496 0x1fbc2e18dc51846 0x200436e85090262)) (q (w 0x952161c7b30fd6 0x262a12ac84911ce 0x154c477859b032e 0x19a4284865d0b46) (w 0x29fc11d80ac8d2f 0xbec4db85f504c6 0x11445d582f31316 0x1a43cc807f078e))) (q (q (w 0x1a5c4d782550f76 0x1b74284838b105a 0x243dd88331046 0x1be437586f10706) (w 0x32464f80cb0dd2 0x14246e287ee8477 0x9543d646d98dba 0x4e407a807f0db2)) (q (w 0x4c4696823b0666 0x15fc06980090586 0x11c06586eb0de2 0x1a0a11dcc9f0192) (w 0x37c11d42c38a12 0x25c45f8471095a 0x174a11dc28b0552 0x14bc52185d3802e)))) (q (q (q (w 0x177e36e85df0fe2 0x182c3088781043d 0xe2c1ab83b90dd2 0x10a439984c50bbe) (w 0x34c64f87ef0b86 0x125420384e9008e 0x1ecc326823b092e 0x15fc00488010dba)) (q (w 0x25c45f8471095a 0x1fac06b82a90516 0x25c45f81310012 0x34b4436421f8552) (w 0xccc36c81388853 0x34c2148d2d1046 0x14fe29f88328853 0x1eec4d786971059))) (q (q (w 0x356432e889a8bbf 0xaec1998a9f1a22 0x9a42ef86850cda 0x35c37881370c4e) (w 0x1ccc265853f0dba 0xe2c1c2835506ae 0x34c64f8429076e 0x101c27480470706)) (q (w 0x87c2388497092a 0x22fc256857f0262 0x11c411d82a9012e 0x36da09bc64d0516) (w 0xa5413a802b05ca 0x4dc13580d911fa 0x15fc11d8495092e 0x327c45f84ad008e)))))))) (q (q (q (q (q (q (q (w 0x1934238828b0552 0x2eb209bc0970012 0x9e4688421f9b92 0xc1c12583388477) (w 0x22ac340878884eb 0x35d407a838b00f2 0x226464d813110de 0x2440182cb106a)) (q (w 0x4dc25688bf01a6 0x2b2204bc09708e2 0x4de2d28d110c86 0x350a145c521012d) (w 0x170c2b342a98336 0xcce1ab8dd68597 0x103c214c12b15b1 0x19c43fd838b0fe2))) (q (q (w 0x198414f8a9905ba 0x1fac13c8ab51002 0x1154764440f8d82 0x1d3c1ae8399092e) (w 0x1c6c39087310dd2 0x10c42c08225031e 0x3643658e110cfa 0x11c004830b121a)) (q (w 0x22fc3268471095a 0x34c207835d812e 0x1fb414588bf095a 0x103e04b800908e2) (w 0xf0a265c5ed0d8d 0xe361c684b1007e 0x219229fc61b11a1 0x2ad404b457f9936)))) (q (q (q (w 0x374c4ca8eba8b03 0xc4433e83330926 0x12b40238341141a 0x373445f80b30b02) (w 0xa2c04b864d08e2 0x1a0e1888eba8bbf 0x125c2038341156a 0x11c425685df064e)) (q (w 0x177e04b828b0c9a 0x15fc69b8c9b1045 0x1bcc0148e5e8aff 0x10c42bf8a3b07d2) (w 0xc4430d867d0d96 0xd04069840f141a 0x193423884ad008e 0xa2c45f80b30bbe))) (q (q (w 0x1bcc7544431812e 0x15fc1af831101ae 0x12b4023834101a6 0xc9c24b840708e2) (w 0x22fc32684710862 0x177c20780970516 0xa2c256834106ba 0x24ac6d7435d88e2)) (q (w 0x1b22207c6711a9e 0xadc2b282ff0c36 0x374c0cd8813004e 0x201c1db8adf0e02) (w 0x34c1ae88050fd2 0x11c424b84ad008e 0x25c14588bf0c9a 0x326c40544318012))))) (q (q (q (q (w 0x34c00487e90862 0x10c61ae828b117e 0x1fa22bfc7010dd9 0x34c00485df9936) (w 0x11c4256857f117e 0x10c400487e9100a 0x25c4a9835d0516 0x10c60ff829286bb)) (q (w 0x18322bfcb690669 0x32c6d446978bda 0xf1c54e46d98192 0x1a4098840301ea) (w 0x327c18882551d52 0x1bac37986f91936 0x32c02386e90de2 0x34c24b84ad0192))) (q (q (w 0x243268471117e 0x327c145835d012e 0x4bc12a87a48df7 0x11c07c86f10dd6) (w 0x1c0625680c90196 0x11c445f80d3092e 0x327c145835d0c9a 0xcfc34146fb8df6)) (q (w 0x25c23884ad080e 0x160637d85810516 0x1a0e203833f0e65 0x3aa430f812109a9) (w 0xd446e6873f0666 0x11c00180c90926 0x11c43268495095a 0x3d412a8a9c8243)))) (q (q (q (w 0x1bac37881210262 0x34c64d84ad008e 0x327c1458097117e 0x193424a80cb0192) (w 0x11e1ae858108e2 0x22fc19380d30e01 0x11c238835d193e 0x340a023c5810516)) (q (w 0xa2c45f809781a6 0xa540fe815a8243 0x4843fb4255852e 0xf02023c009008e) (w 0xbfc15441218806 0x16e461d86c7114a 0x9da145c5b70b6a 0x2274058856106be))) (q (q (w 0xb7415f80a30ee2 0x7742dc85b30d3a 0x20bc40b884f0b6e 0x22746a788a483bb) (w 0x12c45ba8383072a 0x16e429086c484ef 0x229215fc0470b6a 0x16d40bd819b0b0a)) (q (w 0xd542b0435d8b6e 0x30ec4528d4f113a 0x16dc2da85b30c9a 0xe5600480470ffa) (w 0x1d340c685850731 0x77445643998e3e 0xc9c27483df01ce 0xe541cc8bc5016e)))))) (q (q (q (q (q (w 0x34c25883831126 0x11c4313835d057a 0x76c1f285b90c9a 0x243fe85b70b6a) (w 0x9e415f88b10cda 0x14540238817105e 0x564069827683b7 0x2f141ae8715057a)) (q (w 0x11c40ed80050002 0x243fe81d70c9a 0x9e415f88b10cda 0x5660238817105e) (w 0x22fc069835d0579 0x75e00480470ffa 0x20bc336827902b2 0x11c15f88b1102e))) (q (q (w 0x2f04623889c82b3 0xd54467889c83b7 0x16dc2da8c3b114a 0xd3c00480470ffa) (w 0x7740b5886883bb 0x1a7416e889303b6 0x205c00487fd0b66 0x11c42dc862704d2)) (q (w 0x5ae02385b70c9a 0x76e5e08ce31139 0xa415083131791 0x23c428f86b484ef) (w 0xc9c27488930dba 0xd3c0ee886904ee 0x22b4342866103b6 0x213c1f085b302d6)))) (q (q (q (w 0x22c440b80090ffa 0x189c1398269057e 0x56402385b70b72 0x11c432684b10706) (w 0x2b120b5c15901be 0x5ac07084b10092 0x22720acc47102b2 0x5ae0a4816716ea)) (q (w 0x76e2dc85b31821 0x27f4458828b10d1 0x224c5b681311582 0x243fe81db115a) (w 0x189c134826b105e 0x19340ac85b70b72 0x2628a804708e2 0x1b140eb866d1161))) (q (q (w 0x20bc13485b50012 0x11c42dc862704d6 0x11c0ac85b70c9a 0x11e6b9859a8013) (w 0x35620acc92b0b2d 0x35242ba41d78646 0x71c103893283b7 0x24aa0eec66d0572)) (q (w 0x34446e182b7047a 0x274209bc19b026e 0xd3c4dd427782c6 0xafe2f28a408517) (w 0x7ca189c2f90535 0x25ec3e58a8113a2 0xc9e0e681d1045a 0xe5603c80710f05))))) (q (q (q (q (w 0xa6a1cccd570ae5 0x24dc19343df9382 0x8640f9432782ce 0x17a40c4858487c3) (w 0x11c62e58df487cb 0x6a26ac1350f2d 0x365a28fc4f70a0e 0x10b430645818c36)) (q (w 0xdf44bc46fb8c22 0x1c5611e898a8e03 0x1c5e2f9866917b5 0x6c238fc3a1002d) (w 0x15fa391c4f50a0a 0x92c34b457f861e 0x1d1658e85968e7f 0x25423a6c5e30b31))) (q (q (w 0x17cc1d8475d8716 0x1eee015891c8f03 0xf520d4c22d0351 0x13ac48b422d888e) (w 0x32a472b444789da 0x1fbe0aa89168f97 0x1d32427c18b1b51 0x28742bd474d8706)) (q (w 0x7ca2bdcd4304fe 0x56a459c26504c6 0x40c24b48bf9c72 0xa2618082888207) (w 0x23c6284898b11dd 0xf1a480c311128d 0x1154399492580d2 0x250e1988610926f)))) (q (q (q (w 0x160a4acc98b0d71 0x112458d49818c46 0xcca4cac6850da6 0x24e44104333867e) (w 0x29c44e4433f8522 0x24e632d8c729043 0x16024e4c07b01e9 0x1b2c36485ed0bd6)) (q (w 0x15c2cd4581972e 0x28762fa859693a3 0x15b61b881690ad9 0x166a119c2330f61) (w 0x26dc50e415982b2 0x26123d8c66903e6 0x19c46d6498586d2 0x352c1058572936f))) (q (q (w 0x1d360bd874c8417 0x43250ec50911dd 0x17d44c54a27842a 0x275a520c2fb1846) (w 0x1bc44734a438bfa 0x175c28886b494e3 0x1ad431d8d4a94ff 0x2176187885c9503)) (q (w 0x2b32541c4050ef9 0x26545214a9d882e 0x290e54e86b4932b 0x302a54ec5c31d89) (w 0x177435d4ac39506 0x183a574c98b03e6 0x4c455e4af18d86 0xc346998e5695ff))))))) (q (q (q (q (q (q (w 0x392a587c3091603 0x2342124b1d8bce 0x175c1b4851108c6 0xb940208b009667) (w 0xcec19c89cb0372 0xa4a580c15104ba 0x138c0834b378296 0x314272848889c7)) (q (w 0x122603181b6818b 0x2872161c1310585 0x14c46514b5b8cba 0x2db63378b9a96d7) (w 0x2d825b9c2791535 0x19244cb4b618cca 0x2de609a8e6c932f 0x25d253fc65d14fd))) (q (q (w 0x19645df49758686 0x2e663368dd4970b 0x36ca5cdc6731c2d 0x1b041664ba3993e) (w 0x27de32a89f6859b 0x922527c651149d 0x195460842498262 0x20f632a883c977b)) (q (w 0x26c25dfc6551abd 0x16cc23849b18ca6 0x2f162d98e5288e3 0x1a7a58ec5b51639) (w 0x195c2b24bc98c92 0x28ee32b8a3a97bf 0x399239ac3410e69 0x2ca47464be98856)))) (q (q (q (w 0xa36325828c9823 0x2462615cb751b2d 0x330a48cc66105f2 0x1914252856f041e) (w 0x143c14f863f0d7a 0x311e17c829b0cc2 0x9225b0cb611725 0xd5451442498a12)) (q (w 0x2e4e0958abc9453 0x36ea626c43b0b29 0x31a622a8c5d80ca 0x2402639ca830c1d) (w 0x18fc1604ca38a42 0x1cc1ed4ca98c66 0x118422d801099c7 0xf0463483c29a37))) (q (q (w 0x17c63c385f098d3 0x36323c3ca6d0d95 0x19845d281131042 0x1b2a410c2f90a12) (w 0x28323a6ce110e9a 0x104c1be4a6d8cea 0x190c15d4d278792 0x1e1c25646358c6a)) (q (w 0xd223c3c3110a42 0x32c5384d2b874e 0x190c13f87b09a5b 0x1ec60cd89331a86) (w 0x364a207c23d081d 0x26a2699c1d505be 0x54419f4d3781a6 0xa440ab8858867f))))) (q (q (q (q (w 0x6426a2c6591d36 0xdb461341918082 0x1a1456588e09a93 0x53c6ed4acb8cbe) (w 0x13d42828d3a9a97 0x154c2d0896a9a9b 0x3704107817892d7 0x8bc0f94d4f8392)) (q (w 0x154c0b489dc9aa3 0xd341a48ac89aaf 0x103e2078ddc869b 0x1d5a564c8e71a89) (w 0x12bc57184770c2e 0xb741988d048c2f 0x167c3218d429a0b 0x23141c185e305fe))) (q (q (w 0x19c425784b311fe 0x19646df48ff8a42 0x26a460e89989a8b 0x197c2878958983b) (w 0x11ac6d1837e92b3 0x129a6afc4130876 0x298c37344a78a1e 0x2eec31d863f0cea)) (q (w 0x96c0dc463b8cea 0x5c00d83468dcf 0x298e1bc837307fa 0x2f8c00d834b0949) (w 0x2eee1fe80170022 0x18ea5f1c37f1b09 0x2345f1463b8a42 0x197c08989cf0776)))) (q (q (q (w 0x253400d4be38a1e 0xdc01980a89ac7 0x92c6d24d6586fe 0x2b544cc80e104ba) (w 0x1c7460e4d6b9352 0x1c0c0674c1d8e52 0x2b8a6b7cc9f0dca 0xa4a6b9c6eb01ba)) (q (w 0x24426bccd6f004e 0x5f44c449118256 0x1c449d4d7f8636 0x11447624d8581ce) (w 0x362e35a854b0b86 0x1b24462867d18a5 0x314e682832d08aa 0x1dd242ec85d0669))) (q (q (w 0x1dcc3bb81511a92 0x365e0698d689b23 0xaf43c480d311fd 0x19c40cd8c6f1aea) (w 0x15ac3a248ff8262 0x1d166538be30b86 0x743a282dd10b9 0x97452b8eb70286)) (q (w 0x1dc43c487730696 0x1204320863d076e 0x11242a14745869e 0x16bc2cf845114c6) (w 0x17c53b8051078e 0x19c407381a301ee 0x1dc624f834f076e 0x3a946b780b31ad1)))))) (q (q (q (q (q (w 0x1d143c4877304ba 0x24327838d0ee2 0x19042378671193e 0x38a432288ff069e) (w 0x1284240847f0262 0xe36280849f0cbe 0x1d1612e82610f29 0x2712340c0e30d01)) (q (w 0xb24095812f05fe 0x286c66147719aea 0x24fc4a5840f094a 0x197c0cd8d11056e) (w 0xb94629440f8a1e 0x28344b883350cea 0x97442ec5210622 0x327c287840f0fee))) (q (q (w 0x22646cb88930cbe 0x23fa1c6c38d0dc2 0x103e65584810c8a 0x23fe6c883e70ee5) (w 0x68c2cf85f71315 0x16bc2b58a631b1a 0x5465e8a7700a2 0x23fc09886710cbe)) (q (w 0x309c09880f700be 0x11fc24086410c7a 0xcc49d48ff9956 0x1e2247fcc2711fe) (w 0x35a443749c59ad2 0x34c07389c518ea 0x1204280840f11fe 0x129a207c38d1956)))) (q (q (q (w 0x1b84431850f19ca 0x1e721c6c38d081e 0x309c65584811a2a 0x19c46558645186a) (w 0x2942207c38d1022 0x103c06984a108de 0xe3440e88110a02 0x12a4078438d8cbe)) (q (w 0x5a207ccab0902 0x150a253c413087e 0x12bc28a88ff8262 0x16402b859f094e) (w 0x11bc320847f081e 0xe346558c270c6e 0x103e68180d30a02 0x35aa4e2c47f13dd))) (q (q (w 0x193c5698293004e 0x29464d480d904d6 0x20a2070c0e1168d 0x103c408889915a2) (w 0x29b435c438d871a 0x103e0958ad905ba 0x283e0a88a0f1609 0x29b632f8b0710a5)) (q (w 0x223c501ca0310a5 0x35e45694b478fee 0x248a5f1c26b0c9e 0x127c07c8c851c52) (w 0x30d632f81111ace 0xfee1fd8d750ef1 0x21fc6cb86810012 0x27e40dc4c538012))))) (q (q (q (q (w 0x167a642c25d02a2 0x14442f87a10a6a 0x191a29accbd00da 0x14d43bc82810c76) (w 0x17c06281b702f6 0x19c425480f70222 0x154c6cb8cad04ba 0x21fc6cb8c8510ea)) (q (w 0x142462987f305ba 0x21d229ac00910e6 0x1fcc29a865d190a 0x2443f8d9718a6) (w 0xfee34083fa8a6b 0x1fcc31dc25d1c0d 0x20346cb853507f6 0xfee004838d10fe))) (q (q (w 0x21fc1fd89531049 0x21cc0988009071a 0x2c121fdc009071a 0xb74582453584d6) (w 0x13e423f849c98a7 0x9ac5f04c858cbe 0xff423f864697c3 0xc9265ec145028e)) (q (w 0x127a661c1e103ca 0x197c4708acd083a 0xd3c3e74d158d0a 0x309c01c8d129ad3) (w 0x2e22628c27918a2 0x167a285c4f90a16 0x17dc0d08d6b875a 0x35d62f18a148343)))) (q (q (q (w 0x32aa6bcc43f0b29 0x140432f8a430c7a 0x36461fe834a9b1b 0x1b5238bc52f0e2d) (w 0x189453a496192c2 0x34ea6cbc0df142e 0x1b9a6cfc6b50bae 0x120461e4dad80ce)) (q (w 0x36be63a84a101ee 0x192c5c381ad1455 0x36ce55685e5035b 0x360a6dbc11b11b5) (w 0xd0c2564d838d0a 0x33346b743418682 0x2ecc13580e1030a 0x2e82070c18515a6))) (q (q (w 0x307c50c4bb38cea 0x36fe0d080169b77 0x308c44880e11051 0x183417f85e31bf2) (w 0x170c5b08811066a 0x1f4400488e11596 0x226412e868505ba 0x2ab2070c50f0fee)) (q (w 0x16b2470ca191766 0x1ad4540863d18ce 0x197c2be8aad0b86 0x283c31e8ba09503) (w 0x2242536c65f14da 0x29b4447838d1502 0x2d8417d88110c9e 0x97407086c105ba))))))))) (q (q (q (q (q (q (q (q (w 0x572070c50f0fee 0x360c44c4a6d8046 0x30aa565c0e10cbe 0x17942a781811b36) (w 0x22442908a189743 0x197c35c8675071a 0x2d8456586c101c2 0x335c65340e18a1e)) (q (w 0x2b8c06b8d729597 0x143c5d28ca695c7 0x179c1c888ec9767 0x308e5ca88b08723) (w 0xf52633c12f1765 0x154c2d6471f8e3e 0x170c0a485790aea 0x2a3430881b9069e))) (q (q (w 0x2a361db825f00ce 0xe2c2378b070785 0x11742e94cd79172 0x143c24f4d7388c6) (w 0x1c1c2594d8386da 0x370645c838b0c42 0x30726e1c5e51b35 0xc2c17286cb044a)) (q (w 0x2e545cb8be31332 0xe161c28616972b 0xdb404185a707b9 0x16f606c85bc8c2f) (w 0x3a2a5f1c0410dd5 0x237415783070602 0xf0401283649b93 0x5a43934dcd878a)))) (q (q (q (w 0x11746504dcf86f2 0x374e32089849943 0xf625a7cb4f0ae1 0x20c53e836d1a56) (w 0x12042504d2b9aae 0x105c20985709bab 0x25ac0a08d2a9baf 0x5c6e989029a57)) (q (w 0x32141ec843b076a 0xdb432f80830c2e 0x374e008834a9207 0x28365068521183d) (w 0x344c54489cd1835 0x233260dc2790cbe 0xcec19a811b023e 0x11dc28c88b8983f))) (q (q (w 0x3b143068455163a 0xb7c17286bd0b86 0x197c12e8c1f05ba 0x143c44886851086) (w 0x1b843fb88631022 0x16fc10e4ddb81c2 0x87644887f71bb6 0x27142e945bf959e)) (q (w 0x140468785d70e86 0x36ec2078abc9bb7 0x140432f8ddb1006 0x362c16e895c881f) (w 0x2af612e868511de 0x152c6c5879b1c81 0x1e6e280865f1b0e 0x7d45414d8b8262))))) (q (q (q (q (w 0x2ab46058d9b1b77 0x362c2f284331502 0x197c347825d157a 0x327c20785570a02) (w 0x366c28e8dba881f 0x23845408aad1816 0x97455e886f0bca 0x1a3c64f840f0fe2)) (q (w 0x8742ab85010cbe 0x25743cd440f8b7e 0x197c55d8abd05ba 0x298a3cdc25d0a02) (w 0x2424613847f0e86 0x8742df840f0a02 0x1fe44a88802881f 0x2d741a78c268b7f))) (q (q (w 0x16fc50688a3103a 0x87420786dd0716 0x2e842f28e6091c3 0x9744c981510722) (w 0x20dc405886510de 0x1b7457e88e10fe2 0x20d2470c21d081e 0x23844518de718a2)) (q (w 0x103c36e838b0b7e 0x3144415495d843a 0x16fc4ae8e230eba 0x87420786dd0716) (w 0x398439a45bf91c2 0x25442c28d9b0e6b 0x17946d985c90b8e 0x21a4432886f0a9e)))) (q (q (q (w 0x103c36e85bf0fe2 0x101439845bf843a 0x95c38d8aad0c1e 0xc3c1858db9031a) (w 0x186c02288d1060a 0x30ec50a85891b36 0x1ff440184330bca 0x22e23aec38b0fda)) (q (w 0x188422881351a46 0x2cfc61d8c0b0f5e 0x15c43208d0c91c3 0x3b141e085c3069e) (w 0x2e0c62e495d8cbe 0x335c310847708f2 0x150c28a88b9119a 0x115422b87af026a))) (q (q (w 0x23842f3895d08a2 0x7641c585010cbe 0x1b743ae8a0d193e 0xcec05081b88ebb) (w 0x1d8410081ff08b2 0x10145f487310efa 0x9746cd8aad1816 0x20dc434886f0bca)) (q (w 0x16fc2ab875d0fe2 0x16b4347840f0dba 0x1b743cd440f843a 0x197c42e45bf9156) (w 0x974452884b0a02 0x1af23aec8670b7e 0x191456a82dd1676 0x24244168c270c7a)))))) (q (q (q (q (q (w 0x197c3ae881518a2 0x1fec2df825d0a02 0x2af22dfc21d081e 0x1d76280865f0dba) (w 0x140432f885d1029 0x22ac12e88a51096 0x103c3fd88670eba 0x1f04088475d843a)) (q (w 0x117c056826705f2 0x1ea404c806d026a 0x2fdc5318a5715f2 0x190423f834f06f2) (w 0x16b43ae8909184e 0x219c3ec87fb0a02 0x8762df821d081e 0x99e28086dd1a29))) (q (q (w 0x1fdc1338ca31005 0x8743fb850119ca 0x2d1c6328b86881f 0x223c325865f02a2) (w 0x8c3758bb48b7f 0xd3c66681b3171e 0x6146f783e5059e 0x20a4624849f08de)) (q (w 0x16fc4088c1b1212 0x87472e854f1086 0x1a14207825d0c96 0x143c070888f0dc2) (w 0x338a167c21d1b06 0x2b3c16743e59aa6 0x116c6a983b48b7f 0x17c64283dd07b2)))) (q (q (q (w 0x5445ae81b9069e 0x17242e387348ebb 0x2ab44a88a2b1b36 0x76412e881d15ce) (w 0xb7457583348e6b 0xd3c5c785c30d7a 0x306c4848c270c7a 0x97436e85010cbe)) (q (w 0x12a4325875d0e6a 0x97416786dd043a 0x248c6d74735881e 0x388c098849f1056) (w 0x1cd44518c750faa 0x103c32f85bf0dba 0x16ac10e82cf0a02 0xb3c6a4821c881f))) (q (q (w 0xe8405a42cf881e 0x11fc1b38d5319c6 0x1f646558c2710aa 0x16fe02782c0881f) (w 0x224410e85ab081d 0xb3c4488d49059e 0x2ce453a421d843a 0x21145b08810859f)) (q (w 0x1cd62558d9c881f 0x2714111832312b1 0x1f4425486850cda 0x328c44c42239052) (w 0x344a111c40f0446 0xd3c2b281491ca2 0x153c42288111512 0x2332207c88f0c96))))) (q (q (q (q (w 0xadc36d80d30a2a 0x8246a745658cda 0xc8c287898b0d7a 0x178c0bd85651266) (w 0x16a44318c4f14ba 0x223c3e8821d0cbe 0x143c63a45658d0a 0x2bcc4f7475d8f22)) (q (w 0x15943ae800b01ce 0x20a4101866d13d6 0x88c3708685081e 0x8743e885550cbe) (w 0x34c3ef80fa8407 0x21bc1c582cf184e 0x254439a89468447 0x88e18482230bca))) (q (q (w 0x4ac09a8aed0f5d 0x88c184895313fa 0x88e101821d04ce 0x1b2c30d84ab0b05) (w 0x17941858d9d0d8e 0x80c11182671146 0x359c63787888447 0xb3e41a8d850262)) (q (w 0x88c101821d04ce 0x88e12b8aac8407 0x240a101cca30405 0x35d436d440f8b4e) (w 0x1c746e085150246 0xe2c60f82571cae 0x1154572412385fe 0x1c742e18dc10c22)))) (q (q (q (w 0xb944738e57194e 0xc3409182dd0656 0x6ac18488290cda 0x48e3428893193e) (w 0x3d40718dcf0f21 0x4ac09687a500fe 0x3d44e78d7c8657 0xb743d2807f025e)) (q (w 0x143c195833715da 0xbec65342c98592 0x20a416489330bb2 0x103c431812311be) (w 0x12a43e888990d0a 0x309a091c21d0406 0x1b743a189c514c6 0x1fc24342c98a02))) (q (q (w 0xb740988c348657 0xcac3d78261183e 0x1f9c41a840f10de 0x80c25483090592) (w 0x121e0918501043a 0x121c16488df059d 0x328c10e82030246 0x1cc42e78aac8247)) (q (w 0x6346dc871b04ae 0x10cc50a8589008a 0xc142f28d9b0716 0x14fc61d418d861e) (w 0x48c6238810859f 0x32ac0b38a5a860b 0xb3a243c65f103a 0x12ae18582cf8bca))))))) (q (q (q (q (q (q (w 0x202c0b38a5b1211 0x30ec2db818c8a7f 0x14fc25582cf0bca 0x197c20782c9090e) (w 0x12a40918c9f0356 0x87410183050a02 0x6361368d328247 0x95c17284311559)) (q (w 0x92c639873e8407 0x99c455430583a6 0x1e3a218c1231122 0x36140988d6718de) (w 0x8744a98487905a 0x10c609184311122 0x307428b85ed0609 0x36416f82e5172a))) (q (q (w 0x26644d48a51008a 0x243478433090e 0x155c452884b0356 0x219c44882c91156) (w 0x12a410e8431081e 0x191468940d98246 0x36440a81671212 0x2244280821d0862)) (q (w 0x190c5f540d98246 0x389c0ef41238c72 0x188c138817d066a 0x192c50b8ac50612) (w 0x974449868f043b 0xc163fb888f108a 0x283c19a85c9161d 0x2c040958bb305ba)))) (q (q (q (w 0x5440dc80411126 0x1a1444789cb04ba 0x103c4978810881f 0x192c2be83051052) (w 0x1fdc44c80d9111e 0x10c636083fa881f 0x20a449780d9081e 0x21144084305860a)) (q (w 0x170c54787a4881f 0x12ca243cca718ce 0xcec08d811f070a 0x210c24382dd066a) (w 0x23521c2c88f1126 0x2ebc09784a508fe 0x9840e3802f0f4a 0x31d443183850482))) (q (q (w 0x1dc43c8801f00f2 0x103c414819b0d02 0x197c44c86850a1e 0x36421880d9060a) (w 0x99c1c6402f988e 0x872182c02f01b2 0x200c45188b104ba 0x2b3c36e82870d1e)) (q (w 0x150a10ec02f060a 0x357c22182dd1412 0xe45f58bbb0546 0x191431b800b06ea) (w 0x16bc484847f0c82 0x1d3425643858616 0xcdc09585430a2a 0x1af420982dd0616))))) (q (q (q (q (w 0x8741c28c0106fe 0x309c62880d90cbe 0x1404484846f0c7a 0x8762d7802f060a) (w 0x1b7410e87871069 0x314406c8acf0b5e 0x2424320846f0c6e 0x87601783050a02)) (q (w 0x32f21c2c3a707c9 0xe1457c8beb073e 0x11fc320863d0c6e 0xa8a1c2cc751212) (w 0x25ea1cfc6bd162a 0x150a1f2c8551b7e 0x974224833b0256 0x50c3d98cbd0b3e))) (q (q (w 0xf441cf82dd07ca 0x8741b383850796 0x18f4322864108fe 0x24246288c270c6e) (w 0xc1428080d90cbe 0x18f45d9421d805e 0xc14124802e870b 0x1abc105402f843a)) (q (w 0x273c0d183488417 0x1e942cb8595025e 0x170c3068a8f0bc6 0x1f442a9820b0d7a) (w 0x47c08d853a8417 0xbcc19d8335033e 0x87616e82fb1316 0x1e42179c0b31add)))) (q (q (q (w 0x4bc4e785151d42 0x178c3d286450db6 0x18345478933094a 0x1af42e185d90ad6) (w 0xbc2a989eb0fa2 0x1a1432f80d90cd2 0x27ac3e8820b043a 0x38412e88451052)) (q (w 0xbc2a987f71022 0xe34342865f0cd2 0xa8a105c50f01b2 0xd2a10ec6bd0ade) (w 0x191c4f58aa101ce 0x19c413c86a912f6 0x197c4148eb516e6 0xc163e885530aae))) (q (q (w 0x35546768ae50f09 0x114c06f8309158a 0x170c308860d08aa 0x9743608685194e) (w 0x210c2be82f90dc2 0x82c18287f71126 0x36401780e110c6 0x21143d888288417)) (q (w 0x9dc3e88811071a 0x36401785530b46 0xc9c0388790860b 0x168c6ab83050b3a) (w 0x82e06c802f0416 0xe32182c3790af1 0xb2601780d90592 0x14e41a381a112f5)))))) (q (q (q (q (q (w 0x11fc1bc8a63043a 0x18dc31e86450902 0x154c32f8909184e 0x5c4182421d8a02) (w 0x36410e82c8860b 0x191a105c20b005e 0x1ab4070421d8ce2 0xdb42b88d4919ca)) (q (w 0x168469585530cbe 0xbe105802f01b2 0x1faa06cc93d0b01 0xa4a070c8030616) (w 0x1c6c0ab872505be 0x374432c818f1b4a 0x164c22285fc8417 0x18f465484c30472))) (q (q (w 0xb2633686d50dae 0xf7c13189fb038d 0x4bc007808902ca 0x3ac47c426380fe) (w 0xe3629684b8864f 0x2cc20b5c16b0391 0x22b436e82771266 0x168c0b58817177a)) (q (w 0x16e43ee85b30aa6 0x1ff20b5c19b0a5a 0x726452823b03b2 0x54411dc35517bd) (w 0x72607581c884ef 0x5ac449439f910e 0x7643fe8b290482 0x22741cf88170c9e)))) (q (q (q (w 0x20bc44388b1114a 0x21a41d1806a82d7 0x114470a887906aa 0x16cc5de8b51115a) (w 0x2f041a788a50b72 0x7643fe88930c96 0x205a035c16b110e 0x221c417806b0392)) (q (w 0x5ae23e84b880d7 0x160c1ae83830fc9 0x16dc2da81d90ffa 0x1ae443806b105e) (w 0x278a0e4cbbd102d 0x3ac33982bb0c8a 0x16e44dc86c11846 0x1b2a15dc82f0b6a))) (q (q (w 0xadc5cd82ff0a2a 0x16dc2da858486bb 0xf4631784b8873f 0x1ae44382bb00d5) (w 0x35ba15dc17d1cdd 0xf9664f86eb1d72 0x12b2207c0eb0581 0x10c6603842b0c42)) (q (w 0x28d2243c5c50c19 0x540f944ab8dba 0x19bc72383b3047e 0x8fe1fa8cf90976) (w 0xeca29dc4f5198d 0x274053453f9982 0x15963178d588aab 0x15ae0a281470c8d))))) (q (q (q (q (w 0x295a02dc05b0581 0x149c29d456f86aa 0x2034004880e8b03 0x173e3148e2c8b6f) (w 0xbc2fec0090ef1 0x1aa61ce84b88cb3 0x1b1a356c355171d 0x14ac354473583da)) (q (w 0xe0c2f18a7a8d53 0x132e18f84ca8e9b 0x1f323aec52b1841 0x19cc6b8477192ae) (w 0x2f3c0048d3a8f0b 0x12e4320859e8f0f 0x190425c479b8cde 0x1f7e3358bda8f83))) (q (q (w 0x20de21d80170765 0x23aa42ac52b195d 0x18a41e8485d8c52 0xe36335838c87a3) (w 0x2276326864f1019 0x1a9230cc6190ed1 0x14da350c6a10c26 0x137e25d84bf09be)) (q (w 0x1a962f983a91a8d 0x34c23b4c0eb1935 0x3ac15b81c50482 0x9fc16c8809038b) (w 0x3ac15b8673057a 0x71403c8d0091bf 0x255c22183b30692 0x9fc15b82d90502)))) (q (q (q (w 0x1da40758673057a 0x14b450041c591be 0x1a1437047698cd6 0x127246fc6bb0d7a) (w 0x2cda470ca6309fe 0x309425e42eb85d6 0x18ce319863d0cea 0x12e2475c5c30d41)) (q (w 0x12e2481c6390c8a 0x13ba4acc3490696 0x2445d85170a3a 0xc2c3b487888a2f) (w 0x24412451d85fe 0x115c546495d904e 0x1cbc3bf85d49373 0x1ef411e89b6938b))) (q (q (w 0x11c23dec1e1033e 0x12ca4dbc67b0cf2 0x245a4f1ca15164a 0x1e41a649fd97fa) (w 0x1a040cd81cd1012 0x240178872869b 0x28063248c7c9013 0xe8c0a181470b35)) (q (w 0x6c2504c7cd0cde 0x16da507c5330a62 0xff250ac80f005e 0x50c5424a3589ee) (w 0xb9c19a4a51828e 0x2a1633c8b1c9503 0x165c2cd81e91255 0x1f8c32c878b0cde)))))))) (q (q (q (q (q (q (w 0x51c00a8019001e 0x1fc0e64a898286 0x2cfc00e81430282 0x2a3600a800f0032) (w 0x1f4429686dd0a91 0x302c19c84510256 0x1e2c546877304ba 0x5400c800f0cb2)) (q (w 0x2aee3b487d0951b 0x178c5448a8d05fe 0x19643c5866f0b2e 0x1ddc0a381430fc6) (w 0x2a2600c8015001e 0xbfc20783090f19 0x3c0a28019151b 0x2af60a1866f002a))) (q (q (w 0x1f5251ac5071469 0x349c4e385e10aea 0x28d42a1845108ca 0x5040f1852d026a) (w 0x24ac1d483830d1e 0x2cfc00e859b03d2 0x19bc2cb85e30f92 0x3c00c8143028e)) (q (w 0xdfa3e4c7d1002a 0x199c65b84f314c6 0x9ac3db89091462 0x3484069878d055a) (w 0x3c00c852d13e6 0x1e243e8847d002a 0x178c55e87c9120a 0x19bc2cd85970752)))) (q (q (q (w 0x3c3bb81470286 0x1f645448019002a 0x50c00a80468f93 0x254c3c64047828e) (w 0x11c33486710fce 0x3c3ec87c90f9a 0xa8a023c019002a 0xb7417387b70cce)) (q (w 0x3c3bc8141028a 0xf3a151c0150032 0x12c433a86db05fe 0x1f8c4e18bc9095a) (w 0x19a42cf83830cb2 0x3c00a80190f12 0xf3e0a181470fb2 0x1f2623b84c70959))) (q (q (w 0x3a1a090c4070241 0x1ecc2d187751656 0x540078019179a 0x24ae3ee87bf0ea6) (w 0x2a262e286091b99 0xa8c19a892b1c1e 0x4843ab87410012 0x167c1c187c90f7e)) (q (w 0x51c3ec87890cd2 0x19643f186490286 0x1f740078019002a 0x47c08d84b28e83) (w 0x1d04181892b0676 0x110c1e787c90242 0x1e24334859f0706 0xa8c3ec81470286))))) (q (q (q (q (w 0x6400a86590fc6 0x2ad42138009001e 0x19643f180470eee 0xf3e00a800f0032) (w 0xc2c34e840d0a2d 0x1f9c3c6867714be 0xec42cf86690ce2 0x1f8c32482a3079e)) (q (w 0x50c3e686590012 0x1f643ee87bf028e 0xf3e00c8015001e 0x1a7428d840d09dd) (w 0x241445d843511ca 0x1efc32482a30cee 0x33443f144b38fba 0x3c3bc84b30a2f))) (q (q (w 0xff2259c0150032 0x11f4315868b196e 0x14b46908bf88e83 0x12cc3c487410fa2) (w 0x3c3bc81ef03d2 0x51454680150032 0x5400780190286 0x50c0a28a8c8967)) (q (w 0xf3c3ec866f0e83 0x2a3600c8015001e 0x19742bc8a9d0ee5 0x399a54ec7d50b46) (w 0x14543e88131146a 0x2af6360868f1176 0x114469389c71539 0x6409885090a86)))) (q (q (q (w 0x51c0a08015001e 0x145454ec48b0706 0x1dd413b820a959f 0x15ac330865d0f3a) (w 0x11406a8a9d096a 0x236433a861b044a 0x1b2436589d31c22 0x2af43f187d1159e)) (q (w 0x1b04194840f0f1a 0x7bc0f48143028a 0xea425987dd0f7e 0xf3c3ec866f14a2) (w 0x540078777008e 0x1f7a105ca8d0032 0x12d63e882778a5a 0x2a042bc86650f6d))) (q (q (w 0x1dcc762825d0b86 0x349c4e387d50b46 0x4c451a854308a2 0x12d43f187d10a5a) (w 0x50400a800f0032 0x29441d48383028e 0x2a3410587890916 0x19bc52883a90966)) (q (w 0x3c3bb87d9079e 0x82e0238019002a 0x4c451a84650a85 0x14b41fe8b3f003a) (w 0x3c00c85f3181a 0x1e321e7c5e3002a 0x241417f830b081e 0x5400781450032)))))) (q (q (q (w 0x168c3ea44b38286 0x302c30587b30b8a 0x1e241e787d0896b 0x5400780190966) (w 0x35ea1e7c58b0bc6 0xc2c6ce44b38a2a 0x12ec3c680d30fbf 0x3c00c84b31ab6)) (q (w 0x11c60a87e7002a 0x12ce00a820b0bc6 0xff251ac52d0fa1 0x16042a48545082a) (w 0x28d43e886dd026a 0x12cc2f98b3f003a 0x3c3bb83cf0fc6 0x5460a85e30032))) (q (q (w 0xf3e3ec80470416 0x298c1b9868b1979 0x97430685c30af2 0x642d186630ee6) (w 0x51c0a08015001e 0x383c33c892a8967 0x1dd42e28a370c1a 0x12d422a84530966)) (q (w 0x5400780190be6 0x1f9a259c58b0bc6 0xa8c32484b3156a 0x196400487e30ef2) (w 0x11c10583cf0f9a 0x5400780190eee 0x478fb2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1013420428889301125),(4,712789),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(23,16980287575),(35,13423108198),(42,13825794191),(45,74356280566225577106915463),(46,999917328266281095),(53,7181353014),(59,923348437818286213),(62,8523301078498788278405),(75,1843223),(81,1031427681043259561),(90,1035947774888738918),(93,77380661420849020725223623),(97,100067639189659),(98,117661972979867),(99,76774538038325307646328979),(108,314471832738420072940709593124),(112,1144014372185038888),(129,2515306024981776357365230143553556),(144,51132458672198),(145,70126220825223339737153670),(147,1228833),(155,9371986431471575703702),(156,9408663730893022838934),(157,218259904036963),(158,11342626949),(159,12684615712),(172,76775866388575340004229286),(173,10773348923201055662084),(174,10773348927599370608644),(181,1108007568553976006),(185,810742502202318980),(186,1148541614467629239),(187,1026919682362613892),(188,1026919682631049348),(191,101553753695671329147453456),(198,287232314694934548753382785030),(199,10847144907794660253702),(200,10847144912193109417993),(208,9076838540037728886919),(210,819750800968704134),(211,1035923583082487942),(212,1035927981732978822),(214,4058770141607484596265),(216,981897982156111924),(226,67405547439784214637387942),(228,810716660591591531),(235,5192928284428645734132113135296674),(236,876585),(237,76170886956403917052772485),(238,5172482445580949881309593787973768),(239,37480611392548597437677612),(243,15101255863),(246,67627347927078),(248,68723637919785),(249,102266259734690),(257,4685995468907407097901),(270,75566866777478066511208626),(271,309517654545099817655030284341),(273,69826236964909),(275,30239925592079),(278,7674777890300112265352),(281,8560329707621518287023),(285,454917444139032612),(287,323985703827996526502515824529388394954894),(290,563013729055580196),(292,139103321890985),(296,139103053611080),(297,391853304319385607),(298,722992045481018437799791198212),(305,99517144899717),(307,1148557008503054549),(314,3691372576),(315,1148557009174143191),(321,1144019320726470803),(322,837769598330101906),(324,1819512527802261548),(325,887277852243435580),(326,99514191749212),(328,32988905898004),(332,139104663273524),(333,12617949348),(337,89618586959933),(338,1107989974220185750),(340,1040435979809603753),(347,104465886920854),(349,2150098843603716459575852614696964),(351,69827243597894),(353,9408979015306290380962),(356,77380661294731186580938902),(357,1067416890139770916),(358,9408663735841026392166),(359,572013783363952702),(362,1135011022027194523),(364,105015844151461),(365,9445881518899099820187),(373,4612208465124576829481),(374,4501275802401721557015),(376,9408663735840825065607),(377,378315014492176388),(382,824241203704553566),(386,73753182891143744342892677),(393,16980025508),(403,1040449725517078711),(405,15100878993),(409,262470492295739760873408970758),(414,1491011),(415,77380587498685011130130452),(416,6308945987),(418,495452588557656105),(419,887298196832829572),(420,896305396087570564),(421,950348591616016516),(422,8560329682331811217570),(425,1293590241111605697808843381229015308232409132),(430,7932924201696448471150),(432,9445872500153832145056),(433,11953940561512800755716),(434,11953940565911115702276),(437,8523395679379461947524),(445,1026937276964864197),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(450,9335079439124223459488),(454,1148541614467727558),(456,56631627538511),(458,1135000024628928636),(459,12027664488512367419431),(460,4949482416688578056022604863799428),(461,12027736550504854511622),(463,7181492262),(469,122060220784775),(472,963883583378350214),(473,1035941177416278150),(474,1035945575865442438),(477,626473226745166383066574487697),(486,8707894637619850805385),(488,134705074331846),(491,824251101524033576),(495,99517480599714),(496,102266125434927),(497,262474119626695511910847709250),(498,309517049787010546424902369284),(499,2751758344),(500,15053020595190753755202),(502,923326993851793540),(504,9039976579837755703462),(505,932334193106534532),(507,6375833623),(508,986377388634980484),(509,1144053409076641879),(510,119860593524899),(517,454893802491338793),(519,9076766462650871070886),(524,9408852908469007302810),(532,10805567548),(536,463918595811434566),(537,69824827482185),(539,7933005284632488460420),(540,68726255534148),(547,2535563671855448907461402672087084),(568,37782953658532082238308398),(573,2150158273189152981948456065581074),(579,68726859538480),(580,328789163828887559),(588,50583239688212),(591,14765695172),(595,1076480171736342663),(597,77078356088885531173904590),(605,122060220711062),(608,1013428127551529110),(613,8523825199),(614,33247747683392912806502438),(618,1013408883009814544),(623,76775866352537745550262422),(625,122608030015634),(631,32039965719555534293139522),(645,1139533865859850446),(651,118211795509372),(654,626465669888513292906875314231),(655,123709890871443),(666,454896551404675113),(668,16376045731),(669,1153060607929073883),(671,609136020754357694537387278535),(680,16913375373),(682,510084495341827310257418862726),(684,4612208486565724725284),(686,9297839136966555172918),(690,633901773896568270827745034402),(692,224307217989731),(693,1126035163149123747),(694,9003051565391755419781),(695,454910296507883537),(698,1062977070777794724),(701,631419546256333135290557579426),(703,69827176136751),(704,1153060607929049303),(716,1071984270166769830),(718,125906229469331),(728,120960574554245),(731,117661972725812),(733,6308945975),(734,14647106643980540108804),(735,74355948493304302285168775),(736,40877614981342250285772216507033788452),(743,134702926586022),(745,981897982156013608),(746,13429788191944442740780),(751,905322491214725160),(752,138554371571884),(760,311994441502579288907440308268),(765,139654017630414),(766,954843394345042007),(767,139654017433774),(768,1144045712428351662),(778,3726625148993387438100),(779,1031441426616492201),(780,68726725247027),(793,1130521714037350462),(794,124807321936022),(797,8523317289),(812,1139490979067232343),(832,127005875314835),(833,4575269962973801201733),(836,76473561164703735578198178),(841,37783470284472382948671549),(843,69826236514351),(848,68726725247036),(849,123708548235409),(850,9408884439714182652111),(852,9076811512392852299977),(854,4280131070491999510601),(861,1153060608667254972),(863,1148536116574019782),(875,1153061708313116862),(876,2150145887743171664255145149112326),(882,1751936540138848260),(883,22542404427784),(884,1769950938648330244),(885,1787965337157812228),(886,8412616116498780954676),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,945855437886111891),(893,7248404528),(894,68727262249019),(895,382836208453361669),(896,5111771404985539376773186914418820),(898,3252501),(899,88859848212345678522023959),(900,3318037),(901,19275834343268471073869827253957967878),(902,3318043),(904,3219749),(905,3252517),(906,1139542110183596194),(907,1148557008704381135),(908,15089670863666976956420),(910,3252519),(911,65894131933376791251583111),(913,9335065932723052249140),(914,1769972931565568044),(915,882795696649994373),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(920,14499618272979467206722),(921,37480611536681379444654146),(922,572017632728301606),(923,3691380768),(924,262474118076966323544475885574),(925,4279923881266553200681),(927,8523710511),(928,74356870740418401955512383),(929,140752589652175),(930,11275468849),(933,3252551),(934,609136927596228781012104896583),(935,3318087),(937,14942340130748496445506),(938,120960709206197),(939,14610298737421724516418),(940,125906363785389),(941,1031445275242807497),(942,9445746393866841956512),(946,3318109),(947,191323345494095),(948,1148557008301646014),(949,7785350250756844994706),(952,12282257494),(953,756685010740740136),(954,1026900988382969956),(955,900800198816596040),(956,954843394345042004),(958,307042076661112988414421516332),(960,77077839584549018143350918),(961,1134987379439861884),(962,118211594469559),(963,981902380739707084),(964,1143994578694602878),(965,963850593599782998),(966,819735405523927094),(967,1035908187637710950),(968,123155101302916),(969,1153060604975915181),(973,8781690632659889864870),(974,810728206269186100),(981,134155519828178),(984,77077581330114941900103842),(986,139103322169557),(988,968391031162069127),(989,3136216737647807332357),(990,1044962119425319062),(992,1108010317802823878),(993,15053034108739421585474),(994,68726255484964),(995,8117526774614976856224),(996,51133398310982),(997,32040223852353383504846852),(999,486444289657053225),(1001,1026937826452086931),(1003,633901768398830479986183807017),(1005,127008023060627),(1007,69826370789398),(1008,68726255427661),(1010,118210789040294),(1015,17614319690372888063741565640496234533),(1023,56628540252201),(1028,16980377687),(1036,414377899861377029),(1039,936859236700815493),(1040,9335079445719279796384),(1048,43984559145005),(1051,8486484173537817460935),(1052,9003042556542897651821),(1054,68726725247029),(1056,69218862391226613965422652),(1058,5838921781),(1059,68727664967725),(1060,385041),(1062,4280099526050402705444),(1063,17614360195764928077432756408097587204),(1064,2751774728),(1065,454900949786730537),(1066,9445746393866841620625),(1068,19275956037725488262696618093675855876),(1070,1153060609405583580),(1077,4280099535397795209252),(1085,9335115478367811158180),(1092,1103503968926580886),(1098,119989023840511190087385094),(1102,14228553845),(1103,17614319690372888063741565640026431525),(1107,98531217785703672605704233),(1111,6375989296),(1113,837766848812695697),(1115,4026982432),(1116,463922444504809545),(1117,69827377741886),(1118,69827377741879),(1119,262473513614020486333089488900),(1120,95118830076058),(1121,4612208495363965493316),(1122,69825297276990),(1123,1026915284316102793),(1124,108313439240333),(1125,463909248217432086),(1126,463922444504735766),(1127,1040457421158785193),(1128,69827176489022),(1129,1153061708313116883),(1130,990911775527551116),(1131,67624126308374),(1132,69825297047574),(1133,51682885394454),(1134,34088551882774),(1135,9335151509363517784252),(1136,604183958476455246671172452557),(1137,1148539965200285846),(1138,572025879938170940),(1139,1819512527668027438),(1140,1098995421161267333),(1141,130300517253180),(1142,60480052568134),(1143,9408979022453115945148),(1144,9408979022453115568290),(1145,12080914484),(1146,73753182891143743537709225),(1147,74357498236005668642955430),(1148,1040449725517078678),(1149,69827377872990),(1150,30240126828564),(1151,123709958095056),(1152,8523669598),(1153,122060220711091),(1154,69827377872958),(1155,9445881522748867313852),(1156,120960574963893),(1157,1031448024156020871),(1158,69827176415287),(1159,120960574922953),(1160,12819111984),(1161,9335178535359059820653),(1162,69825901232176),(1163,262470492037476332793191841836),(1164,16980025491),(1165,1107986125593690175),(1166,382843355748802580),(1167,1148522370866495638),(1168,14315123785353289572356),(1169,887309742778802308),(1170,653656521952603979257793789956),(1171,139102986608850),(1172,1044947826982305928),(1174,14295867593),(1175,16980041909),(1176,9408663734190281719840),(1177,1148522920622260386),(1178,522474188402360356),(1179,307041169708493862060008480834),(1180,4501446953483360460853),(1181,15100723336),(1182,69825297342526),(1183,116010759012502),(1184,1139534415481462938),(1185,59378997108769),(1186,522464290582978580),(1187,69825901346878),(1188,1153060609606820021),(1189,1153060608667254963),(1190,1126021967399051411),(1191,69825901379654),(1192,69825901404230),(1193,8523538487),(1194,968374537145335958),(1195,14429905059),(1196,74357129229031411410845828),(1197,110511657238673),(1198,117661972742198),(1199,1310729),(1200,633902378359595160180791853078),(1201,1099004217455689861),(1202,4026982448),(1203,69822679760934),(1204,4026794001),(1205,1040457422299799716),(1206,8117549280517546049682),(1207,90712930852902),(1208,8523218976),(1209,9445881522749001547998),(1210,32039670540121858879045636),(1211,463926290647785513),(1212,76171329691790631067287748),(1213,1139514621721690274),(1214,76170886956420413016080517),(1215,522450545815232548),(1216,60480052314163),(1217,4612208495364569268260),(1218,76473561146694288360972489),(1219,134152566751293),(1220,34088551882790),(1221,139100905914530),(1222,522476937181552708),(1223,486444291267928132),(1224,75566866777478066511241399),(1225,454892702644117542),(1226,77380661434359820144066734),(1227,69827377856604),(1228,69822679785510),(1229,76473634987712128990462130),(1230,454889953395015685),(1231,1026920778988101686),(1232,563013728652902420),(1233,4161085472),(1234,1148555905367113890),(1235,68723033899040),(1236,69822679785494),(1237,38388007008285834059677745),(1238,4280099539246220197961),(1239,8412616117598292582454),(1240,563017029335531597),(1241,68726255165481),(1242,1098981675453816996),(1243,4612240021110173220910),(1244,9003042524648805048337),(1245,563000536661000252),(1246,495452588020785190),(1247,554006533089566788),(1248,103915996954786),(1249,68725651431484),(1250,307042076882518952194490089516),(1251,454910296977907782),(1252,110511657238661),(1253,55528894308390),(1254,134152566751405),(1255,990895282853126277),(1256,74357498236005667501695111),(1257,69825297104947),(1258,3691298838),(1259,9445881522749001547966),(1260,30240126844950),(1261,134154714497117),(1262,8560320698775009263749),(1263,47833453846550),(1264,68727664844892),(1265,633902378359595112352035946518),(1266,7674638263316085088398),(1267,563013731270230067),(1268,125908847075461),(1269,75566940623001156706558099),(1270,114358941237381),(1271,16980287698),(1272,3691421734),(1273,1108007568553975958),(1274,995364245313847404),(1275,68727664451629),(1276,10738647049),(1277,53199193175658590463164552),(1278,170158797780179415287230888715701123924012),(1279,100065222246449),(1280,68723033915428),(1281,8117526714682196795433),(1282,8302025743298712887456),(1283,134154848739524),(1284,1044962120633180246),(1285,8523825246),(1286,69825901289545),(1287,9408843898519966613556),(1288,554006529867948068),(1289,105014636109975),(1290,139102583685172),(1291,5838921778),(1292,69827176489054),(1293,17047216301),(1294,1148557009576796348),(1295,9076811512392852299974),(1296,1108009218089869510),(1297,118210789040275),(1298,15101239492),(1299,1067456477390962842),(1300,454910297112125460),(1301,60480052568102),(1302,15033704503),(1303,12147204133),(1304,117112082825397),(1305,56630419439654),(1307,68727664844860),(1308,91819959566471),(1309,454917444139106381),(1310,1098977826827403397),(1311,69827377684535),(1312,77380661434351571055337634),(1313,77380587633871626778149073),(1314,35062243352584862363623495),(1315,1153045214363574432),(1316,74357424264358147099336872),(1317,13490192517),(1318,8560329705973257527462),(1319,68726255288356),(1320,1071983719337214115),(1321,14294949957),(1322,40136737955848),(1323,40136738152465),(1324,1040435979809603759),(1325,134154580041892),(1326,463926292795432998),(1327,69827377725500),(1328,463918595274227734),(1329,1031444175731146949),(1330,121504558719036),(1331,609133602644441497256705409062),(1332,8707854109071897624645),(1333,69827377684542),(1334,10773348927599370608649),(1335,16913170549),(1336,262463237855265752722788368388),(1337,1035944471051493460),(1338,463918595878494230),(1339,9076843046387410083975),(1340,69827377815646),(1341,609138439011874827515152629926),(1342,125908377215123),(1343,1153060609606852813),(1344,68723637919792),(1345,307042076661112990063823175724),(1346,309522188385939315482914406444),(1347,118211795779765),(1348,802222928410557927520064815153),(1349,1148541614467629206),(1351,59378527240209),(1352,120960574365829),(1353,1040432131183132807),(1354,1143993478645424169),(1355,495452589698654246),(1356,9372054009105486356630),(1357,125906229543045),(1359,9445881522744773197999),(1360,1107986125795221654),(1361,8560329696077853819015),(1362,1148541614467727510),(1363,117659959222405),(1364,100616455241791),(1365,74357498236005667501957255),(1366,69826236964912),(1367,9408663735841026490518),(1368,56631627399206),(1369,9335151509363249086587),(1370,8523849815),(1371,77380661434328480908484770),(1372,4280086028997496553522),(1373,1148557007630352547),(1375,1098995421160743045),(1376,9408979012007554154656),(1377,2515291170608368254910175734235177),(1378,5838921766),(1379,563017030879117397),(1380,1000287592003346619396503273478),(1381,139104060350652),(1382,77380587633871626778149068),(1384,69824827285557),(1385,32989040254996),(1386,69823015346224),(1387,9408663734191759048854),(1388,8523317280),(1389,563005483657854993),(1390,68726255329297),(1391,8486403092793753395252),(1392,77380661434359819607163062),(1393,14647138180724012105732),(1394,14942340133497879494722),(1395,1035926878865449012),(1396,77380587498742194661343394),(1397,17047142463),(1398,4161011729),(1399,68726255394893),(1400,572009384847597616),(1402,16913301621),(1403,7859263343234412232836),(1404,8117526758669507674244),(1405,109963377180735),(1406,15302295669),(1407,140752589652063),(1409,824257697989820468),(1410,454896551270432809),(1411,1098999269653364805),(1412,98410451886102),(1413,7047444454062500708488),(1414,14315051745353585434628),(1416,563009333827960868),(1417,6936790978778857381956),(1419,68725181653069),(1420,2150190453584585897409895756611588),(1421,9445881522749001416894),(1422,33551491928950896100589612),(1423,69822679760918),(1424,572013784303329321),(1425,495452590638030889),(1427,4026867744),(1428,876592),(1430,124804368728071),(1431,34088551628819),(1433,1139536613565079697),(1434,130307430523052),(1438,463924642386993193),(1439,7382573073),(1440,1148536116574019785),(1441,69822679752751),(1442,138554371571901),(1444,1144034165945630846),(1445,7674750854956036792453),(1446,995359295028215828),(1447,73753035317191153525047376),(1449,77078319285472674971369662),(1450,59380406452260),(1451,454893802491289620),(1452,3691421718),(1453,1148557008570163388),(1454,463926291520200745),(1455,4612208489865736052791),(1457,68727262117947),(1458,9408965508355497582782),(1459,56631425884201),(1460,69827176046639),(1461,1148538315932745878),(1462,1071983720276877513),(1463,35062243352573865502228500),(1464,1040453574143393993),(1465,125906363785349),(1466,63778855886884),(1467,572013782222954537),(1468,1013431976714641553),(1469,563013731270107168),(1470,563005484933226573),(1471,4612208495364569530436),(1472,981897982156251301),(1473,56631425687559),(1474,454892702778163205),(1475,522476937315917860),(1476,123159933731020),(1477,463924644064911433),(1478,105007051849766),(1479,522476937315917892),(1480,522473088353935396),(1481,1153045214429700129),(1483,8523595835),(1484,77078245444448234050519202),(1485,999917327058518166),(1486,122407539720160235898421252),(1487,1098999269787607236),(1489,2656412220204165152772),(1490,1067478470777864352),(1491,69827377455136),(1492,36876517633819180668436517),(1493,9445872501804106219680),(1494,563009333827764284),(1495,108312969494662),(1496,8389091360),(1499,1040449725718405270),(1500,91812442480648),(1502,68727664902197),(1503,563000534513369133),(1505,69826370846779),(1506,32946955232168386186657838),(1507,65894390187793823386845316),(1508,68727664771132),(1509,68725584339004),(1510,1819512527466668073),(1511,981902380337037398),(1512,522468140417458244),(1513,1040453574143418569),(1514,8191322725117680476198),(1515,8560329699926614810760),(1516,9003038045797384519812),(1517,9408979023553500029150),(1518,563017031416061997),(1520,463901001746030614),(1521,14647012053542475210756),(1522,1008921229187940551),(1523,138005085331620),(1525,609136625549358428175966994566),(1526,1044949476249747589),(1527,131407076245695),(1528,33539064520742),(1529,8191322751502737924134),(1530,990904630581133457),(1533,125908511531209),(1534,563005485335814217),(1535,1108007568822427783),(1537,56628540227631),(1538,463901001544548359),(1539,56631426162767),(1540,109406776270916),(1541,7382630441),(1542,140202431144134),(1543,722992045518114597826852093956),(1544,558498586837925936),(1545,1076486768202145926),(1547,122608969900183),(1548,981902380739747991),(1551,463918595274407984),(1555,139103322153156),(1556,68726255288373),(1557,2353009607533532761802151983169572),(1558,563005484463366204),(1559,14429905056),(1560,454910296508121096),(1561,609136020496080757307890466966),(1563,1108007568553951415),(1564,10738606213),(1565,495452590436966473),(1566,7785431311700773118084),(1567,1035950523265114246),(1568,6198763614035793461288),(1569,56631426146377),(1570,9297915687712309362728),(1573,1310855),(1574,74357719601440902302277839),(1575,495452590638293065),(1577,851235858467405865),(1578,117110606307506),(1579,720658409120669764),(1580,454914145604223049),(1581,87970997739653),(1583,131407076384942),(1584,74357424264358147099312296),(1585,69825297277007),(1588,17614096554155175573891340048665821190),(1589,522469789684899860),(1590,490936345016475718),(1592,1098986623591686278),(1594,120960574890117),(1595,8191345278856858321046),(1596,120958896709765),(1597,10133889077),(1599,1144032512986611838),(1600,1013431976714698897),(1601,9408884439714182586569),(1602,139102919499972),(1603,125906699329705),(1604,3691249681),(1605,8117549289861649940613),(1606,8523218961),(1607,8523161617),(1608,1062977070777794597),(1609,8302034753246612496544),(1610,8449545644995674964101),(1611,1040449725517054102),(1612,70126147096801536703266948),(1614,77078097838972647616594086),(1615,67),(1616,8560329695528098078856),(1617,8523669591),(1618,125908377288905),(1620,1130507972356915350),(1621,139103322153170),(1622,990895282853167237),(1624,1108003719927685270),(1625,7933032307332180639879),(1626,92919471194257),(1627,134154714497229),(1628,1148544913002610895),(1629,34087612186641),(1631,123709353992388),(1632,1108007568553951367),(1633,12819284141),(1634,1108003719927357575),(1635,140752589668572),(1636,77380661420849021262217422),(1637,562982942461566996),(1639,1139528917520589001),(1640,16980304085),(1641,13355892871),(1642,1108003720128544903),(1644,109412145610887),(1645,450577),(1646,118208238518407),(1647,118210990178439),(1648,69827377815614),(1649,1044949476249747591),(1650,125908847075529),(1651,118209647952019),(1652,1044949476249731241),(1653,123709488226439),(1655,69825901084731),(1656,609136020754357694537387278470),(1657,83016819294246),(1658,10805018679),(1659,1031445275377049801),(1660,1108007568822427798),(1661,13490110597),(1662,125908511531204),(1663,1107986124788383891),(1665,1843350),(1666,76473782561661410802638881),(1667,8523669571),(1668,7932955736241568268438),(1669,1013430876867518663),(1671,1148557009039925461),(1672,1040432131183288470),(1673,117110136520868),(1675,9445872506202152755387),(1676,123709488029832),(1677,1013429776953188485),(1678,1144037465621381325),(1679,15100723209),(1680,122060220833975),(1682,9335178535360133562461),(1684,125906363785380),(1686,2150145887743282344719585862893574),(1687,10067443745),(1690,604186074244249544311061151885),(1691,83021651173429),(1692,68723637919776),(1694,17614360195764021198591594200123359236),(1695,139654017433777),(1696,14429716627),(1697,1040435979809603750),(1698,454892702778335252),(1699,9408911461862038323398),(1701,727939572700690847966047551493),(1702,9335065932723455115348),(1704,860289795288826018),(1705,1013429776953188487),(1706,423386197889835030),(1708,633901773896676362166604251298),(1709,122060220711095),(1710,73752924623204367514050724),(1712,138551150149807),(1713,9224371956932157210771),(1714,564563529583925776382690467982),(1716,887268506998317097),(1717,74357719596934552620417159),(1718,123709488275637),(1721,8043721778971679006760),(1723,1310743),(1724,74357498236005668240351430),(1725,8523726942),(1727,571987392802971689),(1728,959376683940782227),(1731,1153045214430617760),(1732,631419243840446821342454792354),(1734,9445872501804441968849),(1735,5369094183),(1736,65894242622850078675615876),(1737,19275834343267866352692088810019897350),(1738,69827176529999),(1739,56630687899703),(1740,1040455223679312073),(1742,572017629976780822),(1743,42540427933790804372825411950757920852),(1744,2576128491667288936085707345477676),(1745,1013429776952729733),(1746,252559716987521837668862312452),(1747,628947897160025248592247275670),(1748,262463237744553761983627837444),(1749,463924642588180487),(1750,40134926172177),(1752,8412679160296561352741),(1754,1319590975911280644),(1755,423386197956911137),(1756,262460819745340580137078677510),(1758,122060220588179),(1761,69825901322327),(1762,130306893258912),(1763,122060220399751),(1764,2150187974379776882291625731211270),(1765,423386199232208969),(1766,97926681115946059326627910),(1768,55528894382125),(1769,65894242622850079749456006),(1770,134155184283795),(1771,9003056068993060839629),(1772,1153060608667295932),(1774,1071983720276615337),(1775,963883583378350217),(1776,454892702644117512),(1777,9076870068535266394247),(1780,1108003718115508390),(1781,604186074281156559751379189928),(1782,463904850171043881),(1783,463901001410486280),(1785,1843336),(1787,69822679662614),(1788,9445881521099197178046),(1789,4501528025423814213651),(1790,122604070346807),(1791,7896134315035445354647),(1792,391858250309730311),(1793,11208491143),(1794,14429610120),(1796,626471413061253009550160543838),(1797,118209782218888),(1798,10067517576),(1799,563013732343971899),(1800,572008833883758630),(1805,1157563657800638679),(1806,3394583752918373408805),(1807,490917101146767368),(1810,12013199415),(1811,522473088689348653),(1812,8117549285463603429509),(1813,1842030525804879918),(1815,2150190453584401461496005454520324),(1816,8707908163813708046500),(1817,8523849822),(1818,14966317181),(1819,3800484189480675614761),(1820,1319612968828518444),(1821,563013732344225877),(1822,1114145),(1823,1004372540053184550),(1825,4026925073),(1826,7248412689),(1827,1035941177416278183),(1828,97318457409577),(1830,572025879938302012),(1831,1328598175166021636),(1834,12684083241),(1835,217710416355372),(1836,34088820334630),(1840,8523726907),(1844,572025879468318782),(1845,157908632449298982912766683067547977613332),(1848,4161241129),(1849,6752310062980900307046),(1850,563013732344258651),(1852,13429788191944442781740),(1853,76473782561670216290910256),(1854,2150158270771006118243477641109550),(1855,563006585048834121),(1856,4161241133),(1857,8389115949),(1861,262474118076930293647676858374),(1863,563017031416135757),(1864,52232104517700),(1866,1819524075560099884),(1867,69825901150270),(1868,9408695262138332397718),(1871,10067517573),(1873,47832917008403),(1874,26391030702085),(1879,1148518522441482390),(1881,63778855731250),(1883,29140078370836),(1886,69825297104943),(1887,234199826416320516),(1888,4026925103),(1890,7248412713),(1894,135252682399907),(1895,75319768064038),(1897,234198726703366148),(1898,10773389486384832880644)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dcc105c25d090d 0x642d085a50eea 0x1eca1e7c015001e 0xd3c12e845119d2) (w 0x17145d6860d0c16 0x1de4151896b0eea 0x641e78a090012 0x1f640a08015001e)) (q (w 0x1d043c543cf808e 0x12ce00a8019001e 0x7a415383251575 0x3c32c878b03de) (w 0x12ea25ac0150032 0x1e3420780eb0d9e 0x1e2c0a18145096a 0x5400780190cb2))) (q (q (w 0x3ac6ce878c896b 0x17fc22484bb01a6 0xe8c25984b50fce 0x1f8c32c878b0cde) (w 0x640f485e3079e 0x11c3ec8015001e 0x12ce1d18a50879f 0xa8c4b58a370ee9)) (q (w 0x1f640a080090ef2 0x5432c87e30cee 0x12cc3e6800f0032 0x13a435044b58fb2) (w 0xa8c2e2858b893e 0xf2c00487750ef2 0x19a42cb859f0b42 0x19643f184b50f12)))) (q (q (q (w 0x11c1e784b30f9a 0x640a381430fb2 0x344a023c015001e 0x1a820a1c141028a) (w 0x1dd42e28c2914a6 0xa8c0a1879d1082 0x19240a080090ef2 0x3c00c86590fc6)) (q (w 0x5047184143802a 0x17143f143cb828e 0x3c00c80150cb2 0x5342de8706879f) (w 0x1d4c48b87570e42 0x19e453a84ad086a 0x383c2b183590c3a 0x8941e78b8f0d3a))) (q (q (w 0x153c6278a5d17fa 0xa8c1c587dd0f7e 0x19643f186490012 0x5360078019002a) (w 0xf2c2bb83730bc1 0x78c0a687d50cc6 0x243bc81470282 0x3c00c80150cb2)) (q (w 0x37343038c1e829b 0x12b421a872b0e7a 0x187433c81211876 0x1efc34e86a10c36) (w 0x1924004838b0fba 0x6400a86590fc6 0x1f242774359801e 0x1efc2c1861b1792))))) (q (q (q (q (w 0xf0421884050fba 0xd642e18579069e 0x198c0a381410546 0x1f8c00487790faa) (w 0x3c00c80150cb2 0xd3c1e086030716 0x198c1ac85c30af2 0xe2c0a381410faa)) (q (w 0x1f8c00487790546 0x11c0a187770cb2 0x51e00a800f0032 0x5340a385570b51) (w 0x3c00c81430eee 0x50e023857d002a 0x3ac6908c3f097d 0x162a0a3c47d0ce6))) (q (q (w 0xf020a6c34f0abe 0x25921accc07070e 0x53461443878482 0x193c151877912fe) (w 0xf2e00a8019001e 0x1e2c1e589570f19 0x145c00a8019001e 0x64007878b0ef2)) (q (w 0x19ac2b543cb802a 0x239434f87890cea 0x11f415184a109d2 0x5400c800f0ef2) (w 0x3c3bc85170c9e 0x1f5433180150032 0x643c587790796 0x1eda151c015001e)))) (q (q (q (w 0x5143bc82a31a26 0x5400780190282 0xa8e29c87b6828b 0xf2e07f80810039) (w 0xc2419b812b025a 0xf3e00a800f0032 0x1dda218c12d0039 0xa6c16e83cf1cfe)) (q (w 0x6402387e30282 0x19943ba8015001e 0x643c682a30cc2 0x50c0a28015001e) (w 0x50c3c589570f6e 0x50600a8019001e 0x12aa151c5d70af1 0x1ffc3b943cf8a5a))) (q (q (w 0x3c3b8878d008e 0x324a259c019002a 0x175c5d244b58a0e 0xc9228bc5110d7a) (w 0x50c3b881ef03d2 0x160c21789168ad7 0x17944a3861b0cfa 0x1f743df830b11a2)) (q (w 0x162c55d87888b17 0xb9c16f82e50fc6 0x9ac60183ff15a6 0x6400a800f0f1a) (w 0x1bc40c589f08b17 0x16f63ee87bf11ce 0x4bc03f808d0aa9 0x7a41208261003a)))))) (q (q (q (q (q (w 0x50c0a084b307d6 0x259400c8015001e 0x162c06480cb0b7a 0x15ac0a2826b1806) (w 0x1e2c0a087710f1a 0x3c00c80470286 0x34c65a4145802a 0x746f682ad0f66)) (q (w 0xc2419b812b025a 0x1dc43c6826b008e 0x6400a800f0286 0xf2c11f401d8282) (w 0x183c069824104c2 0x1f9c30085e5055a 0x2742a186dd08a2 0xff42938581064a))) (q (q (w 0x15f40f781e903c6 0x3c3c6851d008e 0x4c42848019002a 0x12ec06988dc808f) (w 0x4c4023852b140a 0x1e34135851d0a12 0x11e00c8015001e 0x1f420f1c0c91129)) (q (w 0x1dc417387e3008e 0x50c3c58145003a 0x5400780190282 0x561c786ea801f) (w 0xeca00cc4750929 0x19cc207401d8876 0x50618a8bc2808f 0x50e1a885cb1185)))) (q (q (q (w 0x5162c283970b05 0x1a6a0f4ca531621 0x14b44f941ef9072 0xe5e18e8dec847f) (w 0x19dc18589ab15a9 0x14b44ac43cb8c92 0xfcc5c4866b001e 0xff600783f907da)) (q (w 0x50a207c5cb0d35 0x23643c4414389da 0x34c075878d07fa 0x3c1a58349097e) (w 0x251c3c744b38a2a 0x1e2428a84b30cde 0x34c25d44b387fa 0xd24468861f055a))) (q (q (w 0xff43c484b3001e 0x19cc337878d0f1e 0xc4400784b312b2 0x17fa1fec3fd0f12) (w 0x12ce2cd85950472 0x127a28ec67713c1 0x20f22aac00f068e 0x197c3ba87830b8a)) (q (w 0x15562aa84e90cc6 0x15541a583470945 0x17f45e74555801e 0xfe41fe85550ad7) (w 0x155600783f307da 0x1de22b5c3fd0ad5 0xd2c1a380091462 0xfcc1fc83fd179e))))) (q (q (q (q (w 0x15543ce800f07da 0xff62f0857887db 0x30ea10fc355043d 0x66c2d745558bca) (w 0x12b22c2c59f0b2a 0x33022c5c4771cea 0x149c66045bd8a56 0x180630e84b08bfb)) (q (w 0x1cb2303c6dd0a75 0x26b232cce951d7a 0x56a390c61d0c26 0x9b414982950196) (w 0x39c178473d85be 0x38c073878a85e3 0x1d4036878a8e83 0x1c403c878a8ee3))) (q (q (w 0x1dde4f38b048eeb 0x2d223c7c25b1c85 0x124a3dfc45f08ca 0x127a3e4c65710d6) (w 0x110405347d58072 0x9740d94441815e 0x20e630f8a368fbb 0x20d4420c26b1401)) (q (w 0xb9c4ed855890d7 0x11f433187aa912b 0x298a461c89910fe 0xdac25f84d70886) (w 0x12ea472c66f08fa 0x2faa495c4450892 0x13ec008495793a2 0xb9c2ac49598a1a)))) (q (q (q (w 0x128c40e865f116a 0x1f5401c84e9150e 0x192c23e814918fe 0xea450f49659146) (w 0x13cc008496b8cde 0x22aa4d5c7d509fe 0x23e647c89ad926a 0x26ac251852b1111)) (q (w 0x28c40bb488988fa 0x2e02444c47d1112 0x2f6427989d18982 0x5dc33384a1196e) (w 0x259444c88890072 0x2226461887f08fa 0x11f429384f318ed 0x21ac0cd8d0892cb))) (q (q (w 0x26b2194c3b30652 0x2e041b38329075e 0x5e422181e103ca 0x199c25f84bd103a) (w 0x192c0a486290c62 0x22d401c834f1146 0x5e64b2847d1956 0x5e465b89d117b1)) (q (w 0x5e601c847d12ca 0x192c23e814911f1 0x12f2194c34f1146 0x18a41f583ef0a6e) (w 0x5e41948bd906fe 0xe463f803908fa 0xe643f88c31112 0x13a432f87c51169))))))) (q (q (q (q (q (q (w 0x11f40a4849f0946 0x21fc46180391146 0x8040fd833a8073 0xca62a98a4c82f3) (w 0x41a1b3c0bd0219 0x14de08984dd89ba 0x2be4250866302ed 0x21ae281889882ef)) (q (w 0x52403f83e71005 0x1b9c401488980be 0xbfc2e748c380be 0x210444a8337106a) (w 0x12046c0881d05ce 0x6ec03887890c92 0x22243d788c30106 0xbc45a81490062))) (q (q (w 0x37cc44c4889911a 0x222643f80391112 0xb23eac86b0fa9 0x1bc406884090822) (w 0x380421387090ea6 0x270c5a48bcd0cf2 0x2d8c2ac86a11792 0x22c4274850d09f6)) (q (w 0x19240dc833110b6 0xe4446802f116a 0x5dc444814910fe 0x1b43c480b10902) (w 0x38f402f88c30f5e 0x21fc0a487e70faa 0x44a016c8031112 0x1eba01cc10f05aa)))) (q (q (q (w 0xb471e807f025a 0x33cc07b402d9112 0x24da068c05f035e 0x149c67c410f88a6) (w 0x6be27d84a082ef 0x150a16ac61b0d25 0xcc57b44098a06 0x289462580ff0942)) (q (w 0x32ea208c1310a06 0x39425f4693825a 0x2f1c1ce80108e13 0x10f420a81b08f13) (w 0xdcc65f47d589ae 0x119422f81b086e7 0xfbc2838c8a8fcf 0x22262f5844690d7))) (q (q (w 0x225607480e50f39 0x1ec22e822d13d9 0x1de03b8796845b 0x152a461c30b128d) (w 0x149c3f348f98266 0x6c24b2c5450a96 0x259427b88550a0e 0x29942a349658266)) (q (w 0x274618b8446935b 0xe0c1d189511029 0x27ce13882ba93cf 0x6c2390c721158d) (w 0x191a470c66311c2 0x128c26d88e5017e 0x19bc331847d0942 0xa1226dc00d0aa6))))) (q (q (q (q (w 0x1ee432385ff03d6 0xebc2708a0f0b3e 0x19bc23e8cc51982 0x258c3ce428587de) (w 0x11f43db84db050a 0x6c2142c5530cc6 0x198c23e8285196e 0x32c44b18894850b)) (q (w 0x19bc331847d050a 0x30345ff83b2850b 0x1ee6284881089c3 0x6c2472c673186d) (w 0x36640d8496389ee 0x116c4084a0588b6 0x2042504c4150362 0x12e2504ca0909e6))) (q (q (w 0x28141d1851309b2 0x2034004880f0cde 0x1ee420a87d51412 0x258e20a89629413) (w 0x204c2a983f11371 0x2954308817b0abe 0x97c03381b70372 0x9644fe43f18fd2)) (q (w 0x186c33c867b049a 0x9362e289e10c22 0x19bc40e8a3f101d 0x168c40285951a8e) (w 0x93440985531bba 0x109c2288817100e 0x117c3cb843b087e 0x10ec22f879707e2)))) (q (q (q (w 0x13a42288963087e 0x282440587b91036 0x19bc0b5424d9022 0xc74573890484b3) (w 0x24122afc81d07e3 0x30342af4963863a 0x204a2afc8e5100a 0x13dc40849fd8b8a)) (q (w 0x282620a87b70f12 0x116c0d884d90abd 0x9343ea8a09082a 0x136640887b91036) (w 0x1afa2afc3510931 0x2b9c59f48d391a6 0x10fc3cb88d3103a 0x13dc0d887e7106e))) (q (q (w 0x202c20a87d50a7a 0x2012504c24d09b2 0x20743398ce10616 0x144c23e86bf0972) (w 0x28242348be507ea 0x205426c84150faa 0x9363dc881b049a 0x136640685031021)) (q (w 0x936126880f0012 0x144e21f843b11a5 0x3b123dcc30b0d8d 0xd3c51247d58b8a) (w 0x119c722879691a7 0x287e37e8b1c9413 0x204c3cb85c51c89 0x934228875b08ce)))))) (q (q (q (q (q (w 0xfa412b87189463 0x310c3ea86110056 0x17145c38b8f17fa 0x205c40388130a9e) (w 0x202c32484c508a2 0x128238cc47f1462 0x2034331847f049a 0x10e238cc80d0e32)) (q (w 0xdb440987d58a9e 0x1c64234849f069e 0xfbc1fa880d049a 0x28d61308c8c8e33) (w 0x11a43708cf71485 0x1ed434383ef07ea 0x3032343ca15049a 0x12ac2348c850792))) (q (q (w 0xa6450a8687141e 0x20342be87191036 0x11a21e4c3ef07ea 0x283c5668bd30dba) (w 0x93414c8a15050a 0x1a2c1f783f5101a 0x12ae16e89ce850b 0x81c04e8075014d)) (q (w 0x2244e780391ac2 0x198c25046878016 0x4cc3438a2506fe 0x11ac234847f049a) (w 0x205414283ef07ea 0x3012142c80d0792 0x2db457343c99706 0x15b41f646878bc6)))) (q (q (q (w 0x15c05f82b30246 0x6c42418b6b0c8e 0x16842cd85f3130a 0x19741d18b6d0aa6) (w 0x2fe3428a150cd6 0x1a1c40e82771021 0x1352091ca150bc6 0x2fbc3ae812b15da)) (q (w 0x9dc3b486dd05fe 0x2fe05f8a151022 0x154c2d082390b35 0x17ec2ff866f0746) (w 0x15b603983d48567 0xe8c40a83111d2d 0x356c40245fb8706 0x17ec25d80d30fbe))) (q (q (w 0x2fc40e8d7b0a2a 0x285205fca150246 0x1f7c40241239ab6 0x285425d80d30246) (w 0x204c50a89e70a2a 0x227a091cd7b017e 0x20342b087e906b6 0x2edc6158bc50b4a)) (q (w 0x34c30d867d0b32 0x23645cb890d02f6 0x204c40b88071c22 0xe8c2f585ed0bc6) (w 0xc2c50a812315ce 0x2fe05f8afd100a 0x2b9c1adc3a30975 0x2fc28a8a150246))))) (q (q (q (q (w 0xac40bd879a8bf7 0x14542fd80d30bff 0x178c402830b017e 0x28540918ae70746) (w 0x6c46468076817f 0xfb44088a150982 0x1fa42cf825d0346 0xc9c09b86410906)) (q (w 0x2fc33785e30fb6 0x28540918ae70746 0x285405f80eb0d82 0x1e5c36e896480ef) (w 0x2fe50a812d1022 0x72c091cbaf07b1 0x90412e87e90b4a 0xac40bd80bf0672))) (q (q (w 0x3a4402807b0612 0xe8c07587db112a 0x34c03b881d142a 0x9c41398da8826f) (w 0x92c15882ad0316 0xc2405f833904ae 0x3ac44a8805003e 0x207450a8817100e)) (q (w 0x4dc40a80d300ee 0xc9e03d8c3c826f 0x2a94391823d0ac9 0x9dc3b486dd0982) (w 0x1a1450a87b71022 0x1de09b8077103a 0x347209bc27105a1 0x26fc364456587d6)))) (q (q (q (w 0xf1c021839a8bf7 0x28fc40246878782 0x152412685448e33 0x133c05c847a8ebb) (w 0x11ee1d78c968173 0x19cc14080ed0579 0x12f431487aa899f 0xcc51247ab88fa)) (q (w 0x1eac4dfc89512cb 0x32ac719881a8f57 0x1eae23e87ab0a2a 0x1eac40e89bf1549) (w 0x334440d47ab88fa 0x1eae3d58810937f 0x12ac4f489fd0d39 0x192440881350a06))) (q (q (w 0x49426981008957 0x1c3437880950252 0x212419b82e90e5a 0x9cc2558797025a) (w 0xc24156861f04e2 0x201400f8817100e 0x26fc069889501d6 0x2543d580fa812b)) (q (w 0x40633784bc812b 0x6c2092c1fd0acd 0x3932094c5270a56 0x1a2c66444ab8c92) (w 0x356411e897289a7 0x1cd2386c6850daa 0x26fe18587ab8bca 0x21ae098800d10d5)))))))) (q (q (q (q (q (q (q (w 0xdf2166c7590599 0x28a23acc037083e 0x26361aa85c5131a 0x19b436d863f0571) (w 0x1f6c1d1812293cf 0x39c07187788247 0xb4c1038d508ef3 0x11e463449fd838e)) (q (w 0x187c1754a0f88ee 0x1092521c655108e 0xc0c3774a4d9a6a 0xebc5554a51861a) (w 0x120c4cd4a538ce2 0x441bb82a29337 0x1fd2151c66502e2 0x39c549437790a2))) (q (q (w 0x2dcc1f6485184f2 0xb3454c485190a2 0x1994338857d01c6 0x2b5c54c42cd90a2) (w 0x1fd2428c279139a 0x29963f989cd8012 0x15c2546c12d0f49 0x334a549c66314c6)) (q (w 0xeb464e4a9d80b2 0x245a1d6c1a30ce2 0x2aae45e873f1cea 0x1b1a55dc355131d) (w 0x19dc5de83350c0a 0x13fc2e94abd85ce 0xb9c5d64ac789e6 0xb6613f82d8959b)))) (q (q (q (w 0x20c68882b7039e 0x2b3e0cd85a5069a 0x1c3211fc66b047d 0x142432e8af38dba) (w 0x2bf6284854295ef 0x2c0632e85d71cf5 0x1bb44098bc50bf5 0x19f448b82571602)) (q (w 0x1b242f685eb0cea 0x1c8c1ff83110d96 0x14542958129172e 0x22744068807102e) (w 0x5dc6d14129812a 0x4a41b58afd0bf7 0x203a44ec0770f6e 0x2bf650a881b156a))) (q (q (w 0xba419a81fb0d39 0x265c2028c6c9603 0x14046a64b0f8242 0x142e280850a962b) (w 0x181a3a0c0eb0e81 0x19744c246078a52 0xc163328304930b 0x1c222fec4830bf9)) (q (w 0x14cc2894709890a 0x2c963298e3a8a27 0x1ab2574c51115d1 0x16cc4e246ad8cae) (w 0xbae32a82ea938b 0x281216ac61305a9 0x1a1428b461388c2 0x156632a85588a2f))))) (q (q (q (q (w 0x21423e4c3550f91 0xd0457145398a72 0x161633885848683 0x30ca3bbc6510eed) (w 0x196c39e48519962 0x3665ba80d88e7b 0x2724dcc1ab1371 0x2a605780a90462)) (q (w 0x28164468ad5104d 0x20f42ac85c31921 0x2b8e173834f0922 0x15462a88dc50071) (w 0x722595c8c90071 0x3c49941c98b66 0x2cde00883ec9663 0xf8e75983e30c4d))) (q (q (w 0x199446781670731 0x1e143c643998aa6 0x1c323c2c3490696 0x1e3629686dd07a2) (w 0x1e4259cc00910e9 0xab259dc0e501d2 0x23da163c2c7058a 0x23de33785530b42)) (q (w 0x3302560c52d1581 0x361a5a3c66b0a5a 0x119405a4b498dbe 0x24017887696a3) (w 0x2214668887696c3 0x336400e4b7596c2 0xbe463c4b818976 0x3a446e83f9102a)))) (q (q (q (w 0x23944168b8101a6 0x4142a184670622 0x1f64293894109ca 0x22142848ac11156) (w 0x2d42082c1330012 0x175c21243f988be 0x3164249889b069e 0x231433e85eb0e66)) (q (w 0x229442586c90d96 0xc4432683ff0d1e 0x95c0bf44e590ce 0x1cc448b8bc50ec2) (w 0x1b2c33e85ed0bd6 0x22944258b970d92 0xedc4558311013e 0x2342728b331136))) (q (q (w 0x145429580b507fe 0x22ac08283f90a86 0x221409985091582 0x14ac2a1409f8012) (w 0x27c5ba410588be 0x5fe5b08884813f 0x2b621b0c13106c1 0x22ac1b082dd025a)) (q (w 0x5fc04f87a90a5a 0x2d21b0c509198e 0x14242c083610e86 0x28d43d440b582fe) (w 0x2d436e88ab013e 0x2d6203840e813f 0xd86400802f0fe5 0xfe611082290b11)))))) (q (q (q (q (q (w 0xf42203c5130a91 0x6144df440f8a7e 0x14fe2818c7489cb 0x232a2a4c37919f9) (w 0x13cc3ad4589830a 0x193c4bf474388fe 0x1f6664488328ec3 0x4ac004888b01d6)) (q (w 0x3fc425c1350f5a 0x26fe2748c78914b 0x28f655f86451479 0x2afe03a806d0f05) (w 0x2b0607480e50f05 0x2422599ca5710d9 0x10425a8c47f09e6 0x1f8e44b86670fc6))) (q (q (w 0x2d865bb838317e5 0x2f9a4d1c3091345 0x18bc52d4b758c56 0xe5408486f494b7) (w 0x42652d829b01f6 0x42407988a5112d 0xe52084c7e310fa 0x222c08480ff1a82)) (q (w 0x4263f1887d0012 0x6ec09584cf0fb1 0xcac07d80f90f5a 0x5945608783112e) (w 0x21f4004888b0212 0x1c407d41098fc6 0x24445810901d2 0x3a5a084c7e310fa)))) (q (q (q (w 0xcae28a84bb0706 0x125423984750665 0x9e44aa43958932 0x3942428aa48deb) (w 0xb744df84948f07 0x1a4c19a8ed30f5a 0xc2400f864d1002 0x9cc13886f1179a)) (q (w 0xac415681830c4a 0x200442b88ad0612 0x3ac5608833003e 0x222c084828701a6) (w 0x3e43f1887d0012 0x1f8c425887c8fb3 0xc24349484b8fb2 0x96c09787ac90af))) (q (q (w 0x229609588b512e2 0x4ac09a8aed0f59 0x255644b83090fb2 0x18bc4aa85391065) (w 0x2294335884b154a 0x21f4004888b112e 0x4243ec88010fc6 0x1f663258b8e8213)) (q (w 0x1264514840d12e9 0xeac0d847e386aa 0xecc510484b8bfa 0x194442348a58362) (w 0x4a440e49558cee 0x285403b8d5b02ea 0x27e461849bf9036 0x3ac09a89bf0706))))) (q (q (q (q (w 0x206c50a80771016 0x25440649bf9022 0x206c50a89bf13f3 0x206c04a8a14937f) (w 0x296c2b7880c94b7 0x1dc40589bf0f2e 0x31e444a456f9036 0xb7440e8509113a)) (q (w 0xc2419c8335017e 0x2fe09a8a150cde 0x2c8c40e85e304ed 0x204405f88151642) (w 0xd5452b879704ba 0x206c50a80771016 0x28544fc856f100a 0x1cac58640bf9036))) (q (q (w 0x54c33c82d50adf 0x171458889e10d42 0x8a444f856282a7 0x28dc19a861b0cf2) (w 0x121c21686511c1e 0x17147628aef04ba 0x11640958aec913f 0x1c943b184090452)) (q (w 0x6c43a4874b0a5e 0x11442c5892d114e 0x204440582e905c2 0x54c44f84ef098a) (w 0x2bbc12e8487085a 0x203404a880f1d8a 0x205c05f86510b8a 0x2ee42cc4153900e)))) (q (q (q (w 0x6da204c383077a 0x278411282d5077e 0x10242c584ef122e 0xba40a983b70b5e) (w 0x10b4577889f05c2 0x203c2438ec50bc6 0x201c40b880d012a 0x171432881ab0aae)) (q (w 0x54e12e80bf102a 0x31e4296889506d5 0x295c27487971022 0x30b41aa8abb05ba) (w 0x122c2db85c50f6e 0x184c47f42d5817e 0x16dc27488110a5a 0x2ee43cd44098916))) (q (q (w 0x121c1ea85e300be 0x9742e2898f069e 0x16dc29686130746 0xb5440584090916) (w 0x20540a98811017e 0x245c73a8e3282a7 0x3654762869715de 0x207433b89550dfa)) (q (w 0x1944403881702a6 0x54e12e80bf0b8a 0x121a16ac4e9132d 0x20420d6c5c5035a) (w 0x2c74592880d144a 0xba476281ad15de 0x1f6444f834f05c2 0x54c2e28807102e))))))) (q (q (q (q (q (q (w 0x277c15640bf817e 0x6b61ba849e82a7 0x2cac0f2821112d9 0x1b42108c49f11aa) (w 0x18bc20743758c56 0x117c2fe88a48813 0x15d2207c7e708ca 0x2047064487882e)) (q (w 0x1f60b0807c8d2f 0x1d2e1d4852b1ab5 0x22723b1c0bf1025 0x202c4dc8797026a) (w 0x1d8c32e8a1500ee 0x20743388a1501d6 0x1d76098875c8ec7 0x206c40e8e350dbe))) (q (q (w 0x1e723b1c8110ec6 0x259407b48958346 0x227e04a8afc913b 0x1f941d7813d0f39) (w 0x1fa40cd868101d6 0x4f640e8afd0ec6 0xd362d181630699 0x2c442748b07149d)) (q (w 0x28542db881b0b8a 0x161436784c28d03 0x1e7434083af0b0b 0x4f4338814902c2) (w 0x1edc1a68813159e 0x1b3e33885848d03 0x1e40e381c51735 0x2b3c36783af0f3a)))) (q (q (q (w 0x190c1408681069a 0x15f43608e730c62 0x4e40cd82b7127e 0x71a0e2c13d0f6e) (w 0x2b743cb807f1166 0x1a040e28a151036 0x2b3c405834d1026 0x24fc15b87b70272)) (q (w 0x9fc14086430c62 0x4f42be86c11ce6 0xd343d841398336 0x2b6c40d41c58b46) (w 0x9943cb80eb142a 0x204c0cd81c70482 0x1edc09e8139038a 0x71403c8b02838b))) (q (q (w 0x2c0a0e2c1391016 0x58609c81c502c2 0x36242fa8c170db5 0x18fc321827f03e6) (w 0x1edc0b089330552 0x4e40cd813d0ce2 0x1ec403e8b0282c3 0x1edc09c81610b4a)) (q (w 0x1b6a03ec19b027a 0x2fc3f441399952 0x35740d8416180fa 0x26420e2c66314c6) (w 0x25e2154c1f3134a 0xdb424f85710842 0x168450a85b70cc6 0xd360b088130aa6))))) (q (q (q (q (w 0x283c63485190959 0x1e741a780b104a6 0xfac213897d12f2 0x165c1c181a30762) (w 0x19c440388171a8e 0x198c2a987e9027a 0x202c50a807d0b6e 0x110c4f34681901e)) (q (w 0x58440986810b22 0xec22c8c13d069a 0xec61a68591153a 0x1a2c0e2825d12dd) (w 0x1e7424089eb0552 0x1f42db86630fd2 0x67c0bd87b7027a 0x19c41d8859f0346))) (q (q (w 0x16460b088130aa6 0x1a2c4d2816f0389 0xdcc37141c58f6e 0x7146fc8a150362) (w 0xec42cf819f0b22 0x204c2a985b70ce2 0x1292340c13d02c2 0x1b6c340847f09ae)) (q (w 0x4f42c88379038a 0x167c0cf85b70cc6 0x204c2a986710762 0x14bc40841c582c2) (w 0x5bc27481ee8b23 0x18f433a89a5094a 0x1edc1bc85910db6 0x5720f7c6630c92)))) (q (q (q (w 0x6dc03280631b6a 0xaa40fa825d0366 0x7bc3ce80b10902 0x5ec0cf81a3038a) (w 0x201c3db83b10b3e 0x206c3f4813d0ce2 0x198c4058553142a 0x204c03e834d0b6e)) (q (w 0x176c549415d82c2 0x1e744f5868b0362 0x154c33881a30b1e 0x68e09e85f30cc6) (w 0x1e5c036893b1021 0x32a44f58b3f0f3a 0x19c43db82a90346 0x204c2db86630aa6))) (q (q (w 0x5742fa85e302c2 0x2c0c1a6880b027a 0x120444a82c08347 0x19c458181a30c8a) (w 0x10844f441a38b6e 0x7161bc86630ae2 0x6c40e2858f1a85 0x16dc2a9864508fe)) (q (w 0x17cc0d181611026 0xde4251813d02ba 0x204c2db86630346 0x164c36d415d82c2) (w 0x1a1437141618986 0x1b6c2c980468347 0x5d4552863d0c8a 0x19c407588110a5a)))))) (q (q (q (q (q (w 0x44a0aec15d027a 0x4ac28181c58116 0xcd419c879705ba 0x7be406825d0d26) (w 0x6c2154c7e91022 0x1d2c1b5817710d6 0x203c29687b701d6 0xbfc59882a90012)) (q (w 0x4f4338807d02ba 0x79c408407d9022 0x203209ec48b0b6e 0x13ba0aec13d113e) (w 0x205c512834f1d22 0x4842638811100e 0x203404a880f0716 0xaa603e8815027a))) (q (q (w 0xe2c22888d30781 0x203404a880f0a86 0x205428a8811027a 0x2034281812b00fa) (w 0x2bca1a6c811027a 0x203a14cc2990a02 0xec61c18adf02d6 0x108609e84a11019)) (q (w 0x23b44f08bfd1509 0x108433188130a9e 0x19245bd8b63100e 0x1edc14c881b069a) (w 0xedc1d882a9102a 0x207433688110a2a 0x1f409e880d02ba 0x4f440688110a06)))) (q (q (q (w 0xd3609e84d88553 0x7d430080dd1b71 0x15bc5cc880f016a 0x1274015862b012a) (w 0xd3c37e8e75170e 0x17142f182250bce 0x2ac447680bf0872 0xd343ad88130a9e)) (q (w 0x202c1538807102e 0xa6440d86490552 0x207433688110a2a 0x1edc09e880d02ba) (w 0xf5205ac07d102a 0x28c43f4834f0106 0x204c2a780bf0872 0x2d41c185030eb6))) (q (q (w 0x1f440a82a91016 0x204428a82991036 0x20340ae881d0cda 0x177a05ac7b7027a) (w 0x1d6c5818813017e 0x202c09e880d18ea 0x4f440688110a06 0x178c0bd81388533)) (q (w 0x4e633685830b0e 0x1f440a838b0531 0x4f44068095101e 0x2f742e28a1e8553) (w 0x12b4476861d08ee 0x23841ff88130552 0x201c294852f0362 0x57440e807d102a))))) (q (q (q (q (w 0x19244078811016a 0x203404a8a151036 0xbb45d842a9827a 0x2cc40f78db905c2) (w 0x161c09c85e905fe 0x34c5c188471876 0x2334312861d0c42 0x205c14c838b1172)) (q (w 0x20440ae881d054e 0x2054154880f016a 0x285440d864900fa 0x2d609e880d012a) (w 0x12043db876b0fd1 0x4e609e880d016a 0x150c44e849b1931 0x26e43cb81350fce))) (q (q (w 0x11fc31783b70b5a 0x2fe05f88130356 0x2fc40583271275 0x12c428a80d30272) (w 0x120423787b7095a 0x203405a847d101e 0xf5205fc07d027a 0x57663a836f049a)) (q (w 0x6ac1ea836d0b55 0x1e7409c8d5319c6 0x2b7c193815d1606 0x1f43db80bf0706) (w 0x11f4407847f0902 0x204409e880d016a 0x15e40b485ac80fb 0xc1c37740b58ae2)))) (q (q (q (w 0x19fc18a8136817f 0xc2c0c28b60826f 0x171450482848273 0x11fc25086631026) (w 0x9342288a151036 0x20444078009101a 0x37540988210827b 0x2a3c2e288130cc6)) (q (w 0x116c3cb880b04c2 0x104c09e81b10fce 0x203c004880d093e 0x93450a881b1022) (w 0x5762818c80827b 0x20444078009101a 0x14542dd413d827a 0x203c03e8805027a))) (q (q (w 0x1f466d8804827b 0x4f609e81b18f2e 0x11542e589430d39 0x4f609e881c83df) (w 0xf12108c52d0eb9 0x1e741c1801f17c6 0x1f9c3948bff1442 0x1e5c6c7827304e2)) (q (w 0x336c15882ad1d06 0x184c40587830612 0x1f44028807102e 0x4f433588110a5a) (w 0x103a126c451103a 0x4f4335881108ce 0x336c3cb4285903a 0x1f4402824d050a))))))))) (q (q (q (q (q (q (q (q (w 0xa161fa84d2849b 0x141c4258c390f39 0x14b43c181350a86 0x207409e866b1022) (w 0x8420d8c1b1049a 0x4f40d8881b0dba 0x204404b881d1022 0x178c2ff8ae6812f)) (q (w 0x20443ef81290616 0x1f44028097142a 0x12ea09ec81b00ee 0x25c50a88110252) (w 0x4f4069881b00ee 0x180c2488996827b 0x5ec0698df68363 0x1f4402879b0976))) (q (q (w 0x20146fe85e3012e 0x84609e809700fa 0x25c09e807d0e31 0x25a108c211101e) (w 0x2014108813d12c6 0x1f440283f100fa 0x203a09ec097027a 0x2cba108c09714d6)) (q (w 0x8407b80cd01a6 0x4c403e880500be 0x6c41e140cd9022 0x4f41c180cd078a) (w 0xb542a140cd812e 0x111a0d8c4510c06 0x184424681f916be 0x17b432484ab132e)))) (q (q (q (w 0xfc4ba424d8bd6 0x11c41388b5f055a 0xf141e08357049a 0x3344c6813b0362) (w 0x20142f688110262 0x22ec28a864900fa 0x205c2f587570e0a 0xe0c04b8b0f100e)) (q (w 0x2034405851b027a 0x22ec10880950746 0xc7404b857d027a 0x258c04b807d100a) (w 0x33604b807d100a 0x114422b84d50a85 0x4a409e83a90e46 0x285403b880b012e))) (q (q (w 0x6c640880cd1036 0x105c3f485a30ae1 0xd3c3cb846b1372 0xf0437685530cba) (w 0x23cc2a183830362 0x25c04a880d0252 0xea439180771016 0x33440d813d142a)) (q (w 0x30c4cd42119022 0x150c10887e71282 0x1bb432e855311e6 0x1c8c09481b10782) (w 0x25433783a9101a 0x206c03b8a151016 0x25c408807d019a 0x1ee203bc13d0706))))) (q (q (q (q (w 0x1f440285830c36 0x2b9c40a813d0706 0x245a03bc077012e 0x2e9c4b88b690286) (w 0x19dc3248b01023a 0xc4445d851b0a46 0x8944d8891680fb 0xab4158862504e2)) (q (w 0x1924580890500fa 0x22ec28d85230cee 0x10bc2c1407d8622 0x25e294853a812b) (w 0x336294852f179d 0x4a62fe85bd002d 0x1b5209ec3af1b11 0x14e20d8c6690d16))) (q (q (w 0x2ce2108c62f0c6e 0x69453d424d805e 0xa6623d83ec834b 0x6b2154c2bf1431) (w 0x3a423d41ad89fe 0x199c0798a3c857f 0xb5613989f281e7 0xbb6445800910f9)) (q (w 0x8aa142c5310509 0x89c2f781891686 0x253421b41898636 0x2f22113c68b0a62) (w 0x1dda115c2e30cf6 0x35a424f431589d2 0xfb21a6c4e90d32 0xec63ed83a30ada)))) (q (q (q (w 0x23741578221109d 0x1cc1f643f184d6 0x33e2207c9c901ee 0x243a210c66b0a62) (w 0x337c1f6447b89fe 0x281a246ca4b1a82 0x37ea24dc66718e2 0x224054449d84de)) (q (w 0x3bc07683ec894b 0xe74295844e895b 0x134e004887e8963 0x5dc3c444d5911a) (w 0x136633980ed1446 0x14ee442800910ed 0x2e7a29bc5370219 0xc7c48b456d8cc6))) (q (q (w 0x2024440456f862e 0x161e12688828ae3 0x23042b98213144d 0x164630f8bbc8b1f) (w 0x2c422d5c5c50e41 0x152a1a6c151069a 0xba439745b788ca 0x176e2fd85428b7b)) (q (w 0x296218ac3151405 0x12b414c45df8646 0x17ee4d9888a8533 0x312c071807507d9) (w 0x260a2fec0f901fe 0x422ffc5c50ca2 0x44a300c50709ee 0x2c5c48b46039382)))))) (q (q (q (q (q (w 0x1a0628488f88c27 0x3dc62d806d0695 0x17143288b7e8d9f 0x166425383da8ca3) (w 0x36c69643db87b2 0xcf44d48293052e 0xa5e32d826b054e 0x19444c6848f043d)) (q (w 0x3a41f6421f8b8a 0xab416a82b08ca3 0x1b6216ac2a7067a 0x264c2058d450306) (w 0xcf413582df05ca 0xd4a205c25d054e 0x36342a543539c4e 0x6c2b546d98a02))) (q (q (w 0x14142808011002e 0x1946328836a8ad7 0xdaa24dc49b00ed 0x1da328c65101ca) (w 0x11fc0d746ed9626 0x2eb40a685fe835f 0x29dc551414d8b8a 0x1c6610d83348e0b)) (q (w 0x1fca390c51111a9 0x2fb2391c7f106aa 0x354c6e9475d9a36 0xf623b1c46108b6) (w 0x36423b5c3a714ee 0x15c1ed47778022 0x5c59b404d809a 0x141c28f84f707b7)))) (q (q (q (w 0xf6e00d83da8f2f 0xf6a2dbc1330b6d 0x4cc2db8a4710aa 0x1e762328c808267) (w 0x1ec63e089570975 0xd546168a2f149d 0x17cc29989728f6f 0x1dde00b87768f83)) (q (w 0xab416a85cd0c31 0x1f962f584708c33 0x13f627e851107b5 0x5ec745821902b1) (w 0x11841ed47e78afa 0x1f3c200861088c3 0x1f3e2c984c28803 0x34e23f4c2e71995))) (q (q (w 0x14a41ed48058612 0x201e2db85451b0e 0x18ac1e880bb0811 0x1a82204c52d0177) (w 0x19545d682950922 0x18442018b1c9013 0x140c6ea44038c1a 0x171441c88089017)) (q (w 0x1f760c287dc9013 0x16da05fc301017d 0x13e4493480d8a0e 0x1afc222897289f3) (w 0x31d2407c66b0a66 0x243f9481192b2 0x20561ff85d29027 0x32ca40bc9470ff5))))) (q (q (q (q (w 0x241b0481b873a 0x14546558c4486c3 0x9ac15680d3097a 0x2b1c484831d00ee) (w 0x207623e866f12d6 0x11f42508d0b07a1 0x200a41cc5030a56 0xf4428a852d117a)) (q (w 0x20e41d98ac70942 0x20e623e8cab1002 0x3102425cd6d00ed 0x3e407f8c4b01ca) (w 0xfd429884e0909f 0x9f613e807689c3 0x22562f68b690c1d 0x284244ecaf10671))) (q (q (w 0x5e419d8bbd03ee 0x2eda0bcc2e50c9e 0xbd403b489f81d2 0x57e0af807685eb) (w 0x1da14ec29d00ed 0xa9403b42a18542 0xa7e14f8076854b 0x1da14dc29b00ed)) (q (w 0x199c03b46618cc2 0x199633280768ccf 0x1da0b2c16500ed 0x9ec03b427984f2) (w 0xbbe177807684f7 0x1da0b3c16700ed 0x5c403b416d82da 0x5ce143817282e3)))) (q (q (q (w 0x1da17cc2f900ed 0x242403b42f785ee 0x229e4978076914b 0x1da459c9b500ed) (w 0xa1c06148c19382 0x233654380768187 0x1da3c9c79300ed 0x2a6403b48d392f6)) (q (w 0x23b655b807691c3 0x1da479caaf00ed 0x2be403b48f99536 0x1f4e3e9807691ff) (w 0x1da484c94900ed 0x339c03b490f990e 0x24be6898076924f 0x1da4a1c2871ac1))) (q (q (w 0x1d5403b49499a52 0x16762ce80768eab 0x1da4a6caa100ed 0x3abc03b495596e6) (w 0xa36146807692af 0x1da467c8cf00ed 0x92403b40a38146 0xf7e1ef80768493)) (q (w 0x1da189c31300ed 0x246403b48219042 0x256662a80769233 0x1da1fdc28707f5) (w 0x98c03b4305860a 0x25964c3807684c7 0x1da01cc2870071 0xa1c0e442f185e2))))))) (q (q (q (q (q (q (w 0x14e629c80768393 0x2caa151c2a300ed 0xe6403b496d850e 0x25be1438a4c8733) (w 0x1542166c2cd00ed 0x2d4403b4287850e 0x1bd637a80768aa3 0x1da084c10900ed)) (q (w 0x84403b497b96ea 0x3ce07980768423 0x1da3dbc7b700ed 0x25145c240778c06) (w 0x1d0407a435f86be 0x36451d87ee8c07 0x1b2430d88c50c9a 0x1fbe36585ed0bd6))) (q (q (w 0x25f62a785e50289 0x15be291851b0add 0x1eee06587bb0521 0x18b40bd874d0ae9) (w 0x5242e1860f078a 0x115c4dc81b7069e 0x19c52a86e7151e 0x97e0d583b704be)) (q (w 0x1d3627d850d07b5 0x39d41628b691cf9 0x24142558d950c1a 0x19dc3248e8f11f6) (w 0x1b6c0d186d691f7 0x116c23041a38cd2 0x1b5e0a4829a88c3 0x8a42168aef122d)))) (q (q (q (w 0x10b62e2820b1d8a 0x2c942238b7d122d 0xbbc14e49838b8a 0xb842de42ef84f6) (w 0xe8c40f83b08b7b 0x1e6c50986da8763 0x12ec64185f30b4a 0x19bc25c86410c7a)) (q (w 0x1224378479b8746 0x38e476a49878576 0x2d024c7c5c50b9a 0x3c3c2499188fa) (w 0xe9407484ba8f0b 0x1cc43a4897c874b 0x146c3ec85b30b8e 0x1f5445a497d8a46))) (q (q (w 0xdbc00783469363 0x12843148129093e 0x139a094c47b08fa 0x6c2938cf9017a) (w 0x18a431586a90252 0x4a623e847b0942 0x22a4455851d1135 0xc744be8946868f)) (q (w 0x26c64d888a292fb 0x1f5641587d51065 0x13cc00d80e50981 0x228200dc12909fe) (w 0x1f544d8897d12c6 0xcf44c883b70952 0xf44251834f17f6 0x12c42f1834708fa))))) (q (q (q (q (w 0x128c1b783ed00a6 0x1aa41e8867317f6 0x2644260852b12d6 0x3c1ed84610f12) (w 0x13cc28084e908fa 0x6e00d812909fe 0x14e27a85050f11 0x2db2094c95310e1)) (q (w 0x240c15043478566 0x3ac10844a387a2 0x4d461c44b191ca 0x18a431c82a08a0b) (w 0x101e29684068c73 0x1496398876f0a49 0x45608a81170559 0x45e0c180db055d))) (q (q (w 0x26723b7c14b1c3d 0x143c44547d580ca 0x3764445450f85ce 0x2e4a4b1c2dd05ce) (w 0x2fc490497d89d2 0x26c65d88b1c933b 0xfd41f784690151 0x34005808911aa)) (q (w 0x25543a04469825e 0x26d617c829e9367 0x8a611282291311 0x1a8433d85c5117d) (w 0x220233dcbc9177e 0x1782350c7cd0822 0x1b407d46b38d66 0x215c15687a301a6)))) (q (q (q (w 0x9f4413878b0612 0x1fd40b8826904f2 0x1994487829b053e 0x9e448f42ad85ba) (w 0x223417f8309104e 0xab46978ad9066e 0x3c245fc59d0eea 0xe1c41340f19292)) (q (w 0x3c402b80e7038e 0x59c2ce8775117e 0xc247384057855a 0x15c3fa882701e3) (w 0x22da1c3c9b3055a 0x5241f3459d855a 0x17c3b8827d0542 0x15c3fa866501ea))) (q (q (w 0x1dc62ce83870256 0x16743b8812d0f45 0x5ec767893a8b3b 0xcd444082ff056e) (w 0x17c1f3477184b6 0x4bc4a480f50292 0x167441387710f46 0xab402b87f5070e)) (q (w 0xab655380fa80af 0x5bc2bc82150075 0x8565cc82ac82df 0x200c1b082e714bd) (w 0x188c4a742ad8fea 0x5242ac82931152 0x198c01785e10af2 0x80c4e243878c9e)))))) (q (q (q (q (q (w 0x188c556830f080a 0x39c452f8c0b1cc2 0x22142f2858304ba 0x80e3278557070e) (w 0xbc1738503112d 0x80e27482030a1e 0x2234016802f07f9 0x198c24582ad0406)) (q (w 0x33941f5838309d2 0x198c320816f042a 0x11141d084430692 0xdb41ea83dd0b42) (w 0x11f453e83270c2e 0xa72016c00f0c7a 0xb40b883050d66 0xe841a48ce502de))) (q (q (w 0x1904322866307d6 0x29f4007832707aa 0x16407d402d86da 0xf742d0847d076a) (w 0x3c193836d07aa 0x2162016ca7d005a 0x52c0a7862316ce 0x1dda0b7c291052a)) (q (w 0x23d41ec84170876 0x19041b686630b4e 0x29f4007832708fe 0x97448a4203805a) (w 0x11443fb88911132 0x1b442b886e2842b 0x10f41ec85a1042a 0x10543bb843f0876)))) (q (q (q (w 0xb43b1820319ca 0x18f423f847d064e 0x29f41b6800f0c6e 0x13fc6a9871e805b) (w 0x1cc3ad836d0e86 0xb44748a7d07da 0xb465242038cc6 0x8562808570805b)) (q (w 0xab6240847f0eed 0x15d202dc05900b5 0x1b340eb434991d6 0x371c41c41d78d0a) (w 0x2b1c2d8436d8036 0x1ecc1b6896b0ca2 0x207440b436d88fa 0x14542968803063a))) (q (q (w 0x30bc3f5431d86da 0x1faa18ec131063a 0x200c4f68a3f07ae 0x4d40ae852f0896) (w 0x117c18e87f506c2 0x1fc44af8a5486db 0x4c41a7854308c2 0x2ad4401852f144a)) (q (w 0xd841b687950a06 0xdb61fa831d0fea 0x128461486630ff1 0x104c1ed82ad0aa2) (w 0xdb4563849f069e 0xe1e18e87f506c2 0x1fe408982dd0299 0x14a41ed8a63083e))))) (q (q (q (q (w 0x4c42a585430dbe 0xdb4563802f144a 0xe1c18e87f506c2 0x5b60b6829c863b) (w 0x14e218ec31d0fed 0x14345fa436181d6 0xe1e230854086db 0x18321d0cea30e15)) (q (w 0xb9412b829303fe 0xed60248db883ff 0x95c30682010669 0x19ac296870c87ab) (w 0x1ecc532865d0dba 0x4142e943d7863a 0x19ac5bc813509c2 0x7425c43dd8a5a))) (q (q (w 0x16b46eb8641168e 0x19ac09884b50a86 0x19e45e4401d8a5a 0x1fda1f3c917088e) (w 0x15f44808803003a 0x131409689b0803b 0x2d21fec7ed08c2 0x1dcc32088d5006e)) (q (w 0x11ac41b83ab0d7e 0x17342e583fd09c2 0x114430786110b86 0xf742a187950e8a) (w 0x15f400e87830262 0x14b433583d71002 0x763fb89011006 0x23943f5812d1009)))) (q (q (q (w 0xf7201bc62f0a5a 0x199401b87950f3a 0x20042be852d003a 0x240440187f707ae) (w 0x7618e87f3139a 0x237201bc30f1d79 0x5c439340b585fe 0xf041a7830911ba)) (q (w 0x3034210838301a6 0x19442a180751b46 0x1ecc45e88030a5a 0x1fec3fb813514ca) (w 0xf7618e87f1003a 0x174c2db8e1b0f39 0x1a3c33780eb02ee 0x150a1fec135020a))) (q (q (w 0xf7440184510a5a 0x4d41fe87eb117a 0x743fd8a650fee 0xb9c72143dd863a) (w 0x336c3f582cd07fb 0x1fec1ee87950e8a 0x17ac1f143dd803a 0xf8e35e8e090cea)) (q (w 0x1cc2202c1f712fd 0x167c38d83a9102a 0x17ac0bd818f02ee 0x34c022867d0bc6) (w 0xdc48686cb1c22 0xf5c40180e111b2 0x1fb43fe82a70fee 0xc74532866f0aa6)))))))) (q (q (q (q (q (q (w 0xf74400801d0ff6 0x245c16e8e80831f 0x274c46285eb07c6 0x1b2433e80370d96) (w 0x2e5c1ff85d70622 0x1d2c40181770ba6 0x155c3f687fd07ae 0x19743f9866f0c9a)) (q (w 0x1fac07583dd1002 0x743fd8a65031e 0x29920c7c7f7063a 0xda426c43dd863a) (w 0x1c141e9877317d6 0x1ecc6cc84610eba 0xe8c33785a10aa6 0x4c5118bea87a7))) (q (q (w 0x121c23643e38cde 0xf646b9843f0062 0x1c121ecc37117da 0xf643b9876b094e) (w 0x19bc2d0855307c6 0xf661e983a316da 0x63c1ee83d30fed 0x12e200ec01d0ff6)) (q (w 0xe8c33785150906 0x33720c7c01d07b2 0x4bc42743d380da 0xf663f58cdb0f2a) (w 0x1944210886b0eed 0x1fdc3c188e50e96 0x1ecc40183d901d6 0x20021eec01d0a2a)))) (q (q (q (w 0xcd4319862f1a0a 0x1b0c07588e5157a 0x1d1422b8b3f113a 0x19421f1c5150f2a) (w 0x19bc07581350bb6 0x7428a87b307c6 0xb341ee818f0fe2 0x1e520c7c3d90fee)) (q (w 0x183c22884571902 0x520fdc5e503f6 0xf1c1e0802108ea 0xd4422a84990926) (w 0x1ca439789c50f86 0x1fb43fe847103f6 0xc743f9864d0a2a 0x11541118916802b))) (q (q (w 0x1fb43fe80150c16 0x7428d87f70bca 0x148c0c787fb0aae 0x33bc3fd4015803a) (w 0x363c0f64021862e 0x1cfa0f6c5e5112a 0x1fb422a89050efa 0x146c0e987fb0bca)) (q (w 0x8400a831f0a46 0x7b42ab801d031e 0x63c3fd8021002a 0x86291801c802b) (w 0x173401084cb13a1 0x1ff42f288fb19c2 0x1fec18e87f30fda 0xfa2010c677031e))))) (q (q (q (q (w 0x1cbc0e9c51b0a46 0x3a3c67082c5063e 0x8043f687fd0bca 0x19344cb86770d3e) (w 0x74010831d0fe6 0x512010c18f0ff6 0x1b1c392861b0e92 0x2a0c39f41459786)) (q (w 0xc441ea814503da 0x8428d85230bca 0x742ab87ed0ffa 0x540c787fb0952) (w 0x8623087f6802b 0x7ee2eb896f0545 0x33240fd886b0dc5 0xdc4320839d0f12))) (q (q (w 0x120c31787b30042 0x54401866b0c7a 0x207c00e8515031e 0x8624183710042) (w 0x121401083a50695 0x8600e85150f66 0x139c0858b090539 0xec04785d30d16)) (q (w 0x7428a866502e2 0x34c5a088dd06e2 0x238c072877300f6 0x1fac184866b1982) (w 0x200c00e851511ca 0x37aa010c021002a 0x1a6c17385c30cca 0xf5c40086531792)))) (q (q (q (w 0x63c00a88030fee 0xee010831d0fe6 0x153421585ad169d 0xd3c21784350b06) (w 0x63c3fd801d1d22 0x1992047c0210fe2 0xec248808f1342 0x188c30d854d069e)) (q (w 0x63c3fd85831d22 0x200432980210fe2 0x5440187f707ae 0x10bc21a831d0fe6) (w 0x1e0c596408f803a 0x5c431380b71da6 0x170c01d85750a9a 0x2c94571834f06ae))) (q (q (w 0x131c2688c6b17a2 0x16b40a1852508e6 0xf5c4008653011e 0x200c01087f10fee) (w 0x1ff4254818f002a 0x7418e87f30fda 0x5618e87f3139a 0xb9c258807d0fd5)) (q (w 0x1fcc3f687fd14be 0x14ac00a84e9063a 0x174c28488010fe2 0x7600a850709ee) (w 0x15d2010c31d1025 0x2f44173834f02e2 0x170c2e6847107ce 0x1d1459f8a8f0bd2)))))) (q (q (q (q (q (w 0x2d8c3f687fd0f2a 0x194c0a1801509d2 0x16b4427831d0fe6 0x109c28488010ff6) (w 0x14ac1d587830ee6 0x5428384f70ba6 0x1fd400e88030262 0x113a01dc7f10042)) (q (w 0x1d2c2cf81a5046e 0x154c1d486a50be6 0x19ac203853d0076 0x14ac00e83ab1006) (w 0x174c09880210fea 0x7600a850709ee 0x19cc24280ed0985 0x262402288dc8077))) (q (q (w 0x7600e87f6808b 0x1f632d81e30729 0x5428384f70ba5 0xdc440f408f8fee) (w 0x116c26080e50ee6 0x141c27b808f0f12 0x1fdc01087f51216 0x563d98015003a)) (q (w 0x4c40728a4b0ee5 0x1fe41c18950803b 0x1faa010c7fb002a 0x12ec51185151186) (w 0x1e0c3fd88030042 0x744e487730fb6 0x1fdc0988cdf0262 0x142428e8800803b)))) (q (q (q (w 0x8600a87f909d2 0x1bf439f8d951305 0x195c2e28677108e 0x28a40f188a6811f) (w 0x318c07080430e52 0x1b2c1e383c1006e 0x17ac2298e911cc2 0x23c40086c10e46)) (q (w 0x1fcc00a87f90fe2 0x2de3fe87ed063a 0x19f45e884c70d89 0x182c307824b178a) (w 0x1bca070c6571cc2 0x8c3f18c0f0192 0x1c442a6823b0ac2 0x19bc3a487510b2a))) (q (q (w 0x178c2f287fb0d0e 0xf04021838301c2 0x195c3f687fd078e 0x1fe4254831d0fe6) (w 0xc4449e40e1802a 0x14545cb8037122e 0x1fdc3ca80211902 0x384228845508ae)) (q (w 0x1c8c3f687fd016e 0x743f8831d0b5e 0xc4a010c0150ff2 0x17242b3814902aa) (w 0x1ff404788010042 0x1fcc39186570fda 0x543fc801d063a 0x1da438a86ba8043))))) (q (q (w 0x23e28486dd04ee 0x1fda05bc0cb06bd 0x170c2e28801011e 0x200c00a87f90f66) (w 0x14b4161408f8042 0x1ecc10f88010fee 0x1ab43fd80211006 0x1fcc3918657011e)) (q (w 0x1fe400e87f1063a 0x30243d840e1802a 0x4c42a184b108a2 0x200c33585af0a5a) (w 0x13a435687fb0042 0x1fcc391808f1576 0x1fe400e87f1063a 0x563fb80e1002a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15089819494550180372486),(3,1013420428889301125),(4,712789),(7,163),(8,119860593524869),(10,14429782056),(11,119860593524871),(12,522468140014272531),(13,123709488275657),(22,15369674953),(23,16980287575),(27,8523595823),(28,9298149899636374077493),(29,999917328065290387),(34,34088551882759),(35,968378385771675814),(38,70126220915305778919956615),(41,76472860120872193237770402),(42,13825794191),(43,125908443381812),(45,9076694405056833142919),(46,999917328266281095),(53,7181353014),(59,8117351107838545592372),(62,8052379083746471807875246555832326),(74,495452590437032015),(75,1153061709319774427),(79,139103657795686),(81,1031427681043161140),(84,62871743399174749788635270),(90,105007051874326),(91,522473087816867845),(92,2150170652589545835751205056823317),(93,633902378212016725990781411528),(95,1751958533391704108),(97,100067571884085),(98,117661972979867),(99,76774538038325307646328979),(102,9408852910117939150934),(104,5903205829057104355337),(108,38387674872304820753514532),(120,4026982441),(121,959349742952816692),(128,1040453574143393942),(129,2515306024981776357365230143553556),(130,8302025743298712567953),(132,16912449588),(135,37480611536681379645956162),(138,30239925477403),(139,30239925542919),(144,51132458672198),(145,70126220901794977823129734),(146,4280131069390273093677),(147,1228833),(148,963886877013344311),(153,1153045214430683281),(155,571990141984759834),(156,8191322712472826601513),(157,218259904036963),(158,5172586445541567549735895783719047),(159,12684615712),(160,69826370822199),(161,563013730800607305),(162,21103725760616362507641567295012454444),(163,8486470664937690030214),(166,117106377793596),(169,391851654649405462),(172,76775866388575340004229286),(173,10773348923201055662084),(174,1013431976244936849),(175,95119098552372),(176,42374213577181429352227435052864430230),(178,92919806599220),(179,125905424130100),(181,1108007568553976006),(182,9003042535650968838196),(183,2353021988444197365335708125003782),(185,774711505958502453),(186,1148541614467629239),(187,1108009218089869462),(188,68723033874464),(191,139103657705574),(196,572013781216280623),(198,287232314694934548753382785030),(200,10847144912193109417993),(208,9076838540037728886919),(209,9408911461311812714686),(211,1035923583082487942),(212,1035927981732978822),(214,123709353992325),(215,16376357077),(216,9445881510652762874046),(226,990895283725664401),(228,68727664894005),(233,15053115179580162408514),(235,631425893596650097140116676770),(236,876585),(237,76170886956403917052772485),(238,5172482445580949881309593787973768),(239,37480611392548597437677612),(241,14647097636781151133702),(243,15101255863),(244,7858875984734096760868),(246,69825901232175),(247,4612235521358769496097),(248,68723637919785),(249,102266259734690),(255,522478033471684653),(257,125909182619849),(261,68726859538473),(264,116010758881332),(266,139103053725909),(270,75566866777478066511208626),(275,631415919036265033522105041028),(276,61026586763311),(277,68725651234869),(278,932355636938809477),(281,8560329707621518287023),(285,454917444139032612),(287,1148541614467752086),(290,563013729055580196),(292,139103321792564),(294,139103522553943),(296,139103053611080),(297,391853304319385607),(298,722992045481018437799791198212),(300,1040453574143418566),(303,1108011407313805329),(305,92918464421940),(307,1148557008503054549),(314,3691372576),(315,1148557009174143191),(316,12282388532),(317,12550823988),(318,12013690932),(321,1144019320726470803),(322,9445881518899636953303),(323,1135037412990517301),(324,1819512527802261548),(325,887277852243435580),(326,68726255484980),(328,32988905898004),(331,314468809648900597147781857298),(332,8523364151434700537988),(333,12617809972),(334,1098981675118133300),(335,134153036513332),(336,134152365310004),(338,1107989974219931700),(340,69825901346886),(342,117112150016204),(345,9372022475663905243337),(347,104465886920854),(349,2150098843603716459575852614696964),(351,127008023134343),(355,33539064520726),(356,77380661294731186580938902),(357,1067416890139770916),(358,127008962437172),(359,572013783363952702),(362,32038821863774984626946052),(364,860288146155643045),(365,9445881518899099820187),(373,562979093835259945),(374,138552828133500),(375,134152969289780),(376,1148518521635921972),(377,378315014492176388),(378,12684992564),(379,139100905906228),(380,16980090932),(382,824241203704553566),(386,8707894651364685422644),(393,16979886132),(394,7858875980883054469161),(398,14295564328),(403,950370033166598281),(404,8560329707622524969126),(405,7932775561465114124350),(409,262470492295739760873408970758),(414,1491011),(415,77380587498685011130130452),(416,1787980734951661572),(418,495452588557656105),(419,9371986446866886279369),(420,70126147029229946415054908),(421,950348591616016516),(422,64379912066941720128299049),(425,1293590241111605697808843381229015308433834030),(428,463924642991120452),(429,1040453574143320214),(430,7932924201696448471150),(432,1108019663181635636),(433,11953940561512800755716),(434,11953940565911115702276),(435,846764701010518156),(437,8523395679379461947524),(438,959379433189539985),(441,125909182619853),(442,9445881518900643741918),(443,963862685005692936),(445,1026937276964864197),(446,954875284611965060),(447,1026932878649892996),(448,1026937276964839556),(450,9335079439124223459488),(451,9445746397716005208265),(454,1148541614467727558),(456,56631627538511),(458,287234129043011769866463117318),(459,572013781216305193),(460,574474002144062851230515363892),(461,12027736550504854511622),(463,7181492262),(464,157907635365995820838862173559008774127622),(469,122060220784775),(470,9408879933364500881543),(472,1040449725382860996),(473,1035941177416278150),(474,262464748901864310168371920935),(477,626473226745166383066574487697),(484,463924641380319239),(485,69827377463351),(486,8707894637619850805385),(487,9408979014756534509774),(488,134705074331846),(489,118208238592135),(490,7382482989),(493,14631420108),(495,95668518797364),(496,102266125434927),(498,309517049787010546424902369284),(502,9798992004),(504,17614360195764928077464281604348329988),(505,932334193106534532),(507,6375833623),(508,56629546967087),(509,1144053409075879989),(510,68723033899025),(512,3984951625818382401577),(513,267426181756996974043675885612),(514,4279914871318385139757),(515,9445881507353758130336),(516,633902378212016725990982738120),(517,32040260844930069581701161),(519,110511657238674),(520,134155519828130),(524,9408852908469007302810),(528,140202431144086),(532,10805567548),(534,2535563674273484960086553321111593),(536,657604719426961441),(537,69824827482185),(539,7933005284632488460420),(540,68726255534148),(544,7637744768020833730696),(547,2535563671855448907461402672087084),(560,123709689569481),(564,8265132246900795310213),(568,37782953658532082238308398),(573,123709353992393),(580,328789163828887559),(582,14430052512),(588,50583239688212),(589,968391030490578996),(590,4501528025423814238227),(591,14765695172),(593,999917328065134644),(594,62871743399174749520183429),(597,69827377856572),(598,118209782145156),(600,122060220588084),(601,76775866388575340004491462),(602,1013431975708008608),(605,122060220711062),(608,1013428127551529110),(613,8523825199),(614,33247747683392912806502438),(615,118209782268051),(617,139652204838999),(618,139652339761278),(621,69823915677937124003561619),(622,121508518387858),(623,76775866352537745550262422),(624,9408947489558740263112),(625,122608030015634),(626,69825901027369),(631,32039965719555534293139522),(636,139102919499986),(638,16980353230),(642,15100682373),(645,139103053717710),(649,1153061706769506511),(651,9408979022451773505696),(654,69827377799260),(655,123709890871443),(666,454896551404675113),(667,846778995265650828),(668,1108019661033881652),(669,126458200227942),(671,123709353959557),(676,125908511531141),(680,123709756710964),(682,572013784102264905),(686,9297839136966555172918),(687,414377900130246676),(690,139653010940109),(692,224307217989731),(693,1139534415615705294),(694,1031445275377049796),(695,38387305910391853193617452),(696,16980377814),(698,1062977070777794724),(701,631419546256333135290557579426),(703,69827176136751),(704,1153060607929049303),(706,2843679889047787981286815719659978111321563286),(707,139103523487844),(708,463909248217456662),(709,4612208495363898400838),(711,73753035317191151981953178),(712,68726724927539),(716,1071984270166769830),(725,563005484933226569),(731,1153045214430601361),(733,6308945975),(734,1842040974185308206),(735,74355948493304302285168775),(736,40877614981342250285772216507033788452),(743,134702926586022),(746,13429788191944442740780),(751,1148544910854865071),(752,138554371571884),(760,311994441502579288907440308268),(765,9298122839000980299817),(766,12282232977),(767,68726255222820),(768,123709890871429),(769,824246701866909782),(771,140204712927451),(777,20771337592412197324946041076980236332),(778,3726625148993387438100),(780,309517049750045019376686645252),(794,124807321936022),(796,16577232948),(797,8523317289),(808,1040453574143000708),(812,14905541226990418739244),(816,16980549684),(818,16443547700),(819,16443416628),(829,20771337597356400662571190830609244164),(832,1153060607928959121),(833,4575269962973801201733),(835,98531217821736868141146180),(836,76473561164703735578198178),(841,4161085457),(843,13490110609),(848,134154781630550),(849,123708548235409),(850,9408884439714182652111),(852,9076811512392852299977),(854,486445391383535689),(861,1153060608667254972),(863,1148536116574019782),(871,7785255670216062550161),(875,12616892453),(876,9445872501804441968800),(882,1751936540138848260),(883,22542404427784),(884,1769950938648330244),(885,1787965337157812228),(886,6936430685860395515956),(887,1751958533056086060),(888,1823994134176776196),(889,1842008532686258180),(890,968374536339898420),(893,7248404528),(895,382836208453361669),(896,5111771404985539376773186914418820),(898,74357498236005668173193351),(899,88859848212345678522023959),(900,135254360244371),(901,19275834343268471073869827253957967878),(902,633902378470275654318923940002),(904,3219749),(905,3252517),(907,1148557008704381135),(908,34088887377959),(910,3252519),(912,9335034398726480347276),(914,1769972931565568044),(915,882795696649994373),(916,1783483730447679532),(917,14352044320389790793794),(918,1819512527466643500),(919,1842030525603495980),(921,37480611536681379444654146),(922,572017632728301606),(923,3691380768),(924,262474118076966323544475885574),(925,4279923881266553200681),(926,88255274563521079140515880),(927,8523710511),(928,100615448461398),(933,1040455223410811063),(934,14832804046),(935,3318087),(937,14942340130748496445506),(938,120960709206068),(939,14610298737421724516418),(940,116561655931021),(942,8560302679977648242821),(944,32989040255012),(946,3318109),(947,191323345494095),(948,1148557008301646014),(951,490921499461754888),(954,963863238788849750),(956,954863736451006548),(958,307042076661112988414421516332),(960,77077839584549018143350918),(961,140202833797267),(962,968354193227153462),(963,981902380739707084),(964,8043748802220925706402),(965,963850593599782998),(966,631425893670446080635820359842),(967,4026867729),(968,123155101302916),(969,1153060604707446836),(971,15101305038),(973,9408879931166014693577),(974,1013431976714674321),(981,69825901084710),(986,139103322169557),(987,563005484463366196),(988,69827176546359),(989,46733271146501),(990,1044962119425319062),(991,9371959419221404950654),(992,77380661434359820211380431),(994,68726255484964),(995,8117526774614976856224),(996,454914145604149284),(997,32040223852353383504846852),(999,609138741169524748726241124502),(1001,1026937826451808308),(1002,454903697760395269),(1003,633901768398830479986183807017),(1004,59380540940356),(1005,127008023060627),(1006,56628540153892),(1007,69826370789398),(1008,68726255427661),(1009,2211045120614873819911350741155844),(1010,314474553006017673191443873838),(1011,345767763258634889695437556463690940997638),(1012,68723168157716),(1015,21103644618595827572617410329906200629),(1023,56628540252201),(1027,9445881507354093289617),(1028,563005484463259701),(1029,134155519828115),(1030,140752589529233),(1031,9445881522746920943823),(1032,117111814430853),(1036,414377899861377029),(1037,968387732828618887),(1040,9335079445718407315508),(1048,43984559145005),(1054,68726725247029),(1056,68723168157732),(1058,5838921781),(1059,68727664967725),(1060,385041),(1061,123709488275508),(1062,4280099526050402705444),(1064,74357424376962982666829974),(1065,454900949786730537),(1066,9445746393866841620625),(1067,3691323409),(1068,19275956037725488262696618093675855876),(1070,1153060609405583580),(1077,15101173893),(1085,9335115478367811158180),(1092,21104030009140724628202379155176013868),(1103,1040449725718405255),(1106,120960574963764),(1107,16980041780),(1111,6375989296),(1113,1098981675453677620),(1116,463922444504809545),(1117,69827377741886),(1118,69827377741879),(1120,103915527094324),(1123,1026915284316102793),(1124,108313439240333),(1125,463909248217432086),(1126,118211795779636),(1127,1040457421158686772),(1128,69827176489022),(1129,1139514621251829812),(1130,990911775527551116),(1131,67624126308374),(1132,69825297047574),(1133,51682885394454),(1134,34088551882774),(1135,9335151509363517784252),(1136,9372054009105486102580),(1138,122060220809399),(1139,1819512527668027438),(1142,77380661434328480908329012),(1143,9408979022453115945148),(1144,9408979022453115568290),(1145,9408663730892552978484),(1147,1040457422434017446),(1148,125906027847732),(1149,4686036005156035575874),(1150,30240126828564),(1151,8117526748222268145716),(1152,8523669598),(1153,122060220711091),(1154,69827377872958),(1155,9445881522748867313852),(1156,1153060609606819892),(1158,69827176415287),(1159,125906699231284),(1160,12819111984),(1161,9335178535359059820653),(1163,262470492037476332793191841836),(1164,16979746868),(1165,1107986125593690175),(1166,382843355748802580),(1167,1148522370866495638),(1168,14315123785353289572356),(1169,887309742778802308),(1170,653656521952603979257793789956),(1171,118207835955252),(1172,1044947826982305928),(1173,131406069620886),(1174,14295867593),(1175,117109935079476),(1176,9408663734190281719840),(1177,1148522920622260386),(1178,522474188402360356),(1179,307041169708493862060008480834),(1180,4501446953483360460853),(1181,15100723336),(1183,116010759012502),(1184,1139534415481462938),(1185,138551150108725),(1186,522464290582978580),(1187,69825901346878),(1188,125906363646004),(1189,1153060608667254963),(1190,1107986125392363572),(1193,8523538487),(1194,125906363392052),(1195,1148518521434718260),(1196,117110606282804),(1197,110511657238673),(1198,117661972742198),(1200,633902378359595160180791853078),(1201,77379960331966627763953717),(1202,134152364466228),(1203,69822679760934),(1204,4026794001),(1205,1040455223410835663),(1206,76170444090417765539774517),(1208,8523218976),(1209,9445881522749001547998),(1210,32039670540121858879045636),(1211,463926290647785513),(1212,76171329691790631067287748),(1213,16845668404),(1214,1153045206041075745),(1215,522450545815232548),(1216,60480052314163),(1218,9335097462319832735945),(1219,551275048163643787629194193084654450524164),(1221,139100905914530),(1222,4612208491515204935700),(1223,309517956960900548364993863684),(1224,1148536116775346377),(1225,454892702644117542),(1226,77380661434359820144066734),(1227,69827377856604),(1228,69822679785510),(1229,76473634987712128990503090),(1230,262473513798528459466831339524),(1231,1026920778988101686),(1233,3691323424),(1234,1148555905367113890),(1235,68723033899040),(1236,69822679785494),(1237,1013427027972497541),(1238,633893310382759229058416877628),(1239,8412616117598292582454),(1242,139104596934708),(1243,4612240021110173220910),(1244,1099004208059064337),(1245,563000536661000252),(1246,495452588020785190),(1249,68725651431484),(1250,37480722248663321169739820),(1251,454910296977907782),(1252,110511657238661),(1253,55528894308390),(1255,990895282853126277),(1257,69825297104947),(1258,3691298838),(1259,9445881522749001547966),(1260,30240126844950),(1261,134154714497117),(1262,8560320698775009263749),(1265,633902378359595112352035946518),(1266,7674638263316085088398),(1270,114358941237381),(1271,16980287698),(1272,3691421734),(1274,995364245313847404),(1275,68727664451629),(1277,53199193175658590463164552),(1278,57733181517058012800630920),(1279,100065222246449),(1280,68723033915428),(1281,8117526714682196795433),(1282,9371909859826039488560),(1285,8523825246),(1286,69825901289545),(1291,5838921778),(1292,69827176489054),(1293,17047216301),(1294,1148557009576796348),(1297,118210789040275),(1298,15101239492),(1300,454910297112125460),(1301,60480052568102),(1302,15033704503),(1305,56630419439654),(1306,1040401),(1308,91819959566471),(1312,77380661434351571055337634),(1313,68723033874473),(1314,35062243352584862363623495),(1316,74357424264358147099336872),(1319,68726255288356),(1320,213862125658156),(1321,8560329705974398378119),(1322,40136737955848),(1323,40136738152465),(1326,463926292795432998),(1327,69827377725500),(1328,463918595274227734),(1329,1031444175731146949),(1330,117661972627496),(1331,609133602644441497256705409062),(1332,8707854109071897624645),(1334,10773348927599370608649),(1335,16913170549),(1336,262463237855265752722788368388),(1337,1035944471051493460),(1338,463918595878494230),(1339,9076843046387410083975),(1340,69827377815646),(1343,1153060609606852813),(1344,68723637919792),(1348,802222928410557927520064815153),(1349,1148541614467629206),(1350,15033565217),(1352,120960574365829),(1354,1143993478645424169),(1355,495452589698654246),(1359,9445881522744773197999),(1362,1148541614467727510),(1364,100616455241791),(1365,172884213936297819861400088050945768218668),(1366,69826236964912),(1369,9335151509363249086587),(1370,8523849815),(1372,4280086028997496553522),(1374,69827377479733),(1375,1134987380178100348),(1377,2515291170608368254910175734235177),(1378,5838921766),(1380,1000287592003346619396503273478),(1381,139104060350652),(1382,563009333827764277),(1384,69824827285557),(1385,32989040254996),(1386,69823015346224),(1387,9408663734191759048854),(1388,8523317280),(1390,68726255329297),(1392,77380661434359819607163062),(1394,14942340133497879494722),(1396,9445872489157440684194),(1397,17047142463),(1398,4161011729),(1402,16913301621),(1403,77078356160945324436471970),(1405,109963377180735),(1407,140752589652063),(1408,563017031415742509),(1410,454896551270432809),(1412,98410451886102),(1413,7047444454062500708488),(1418,1139534415615606868),(1420,2150190453584585897409895756611588),(1421,9445881522749001416894),(1422,33551491928950896100589612),(1423,69822679760918),(1426,68726725238869),(1427,4026867744),(1428,876592),(1432,140200551833772),(1433,9298059801249372774417),(1434,130307430523052),(1437,123159731953796),(1438,463924642386993193),(1442,138554371571901),(1443,1148541614467727495),(1444,9372081020260373356704),(1445,7674750854956036792453),(1446,995359295028215828),(1449,77078319285472674971369662),(1450,59380406452260),(1451,454893802491289620),(1452,3691421718),(1453,1148557008570163388),(1454,463926291520200745),(1455,4612208489865736052791),(1458,9408965508355497582782),(1459,56631425884201),(1461,1148538315932745878),(1462,1071983720276877513),(1463,35062243352573865502228500),(1464,1040453574143393993),(1468,1013431976714641553),(1476,123159933731020),(1477,463924644064911433),(1478,105007051849766),(1480,522473088353935396),(1483,8523595835),(1484,77078245444448234050519202),(1485,999917327058518166),(1486,122407539720160235898421252),(1489,2656412220204165152772),(1490,1067478470777864352),(1492,36876517633819180668436517),(1493,9445872501804106219680),(1495,108312969494662),(1496,8389091360),(1502,68727664902197),(1508,68727664771132),(1509,68725584339004),(1510,1819512527466668073),(1511,981902380337037398),(1514,8191322725117680476198),(1515,8560329699926614810760),(1517,9408979023553500029150),(1520,463901001746030614),(1526,1044949476249747589),(1528,33539064520742),(1530,990904630581133457),(1535,1108007568822427783),(1537,56628540227631),(1541,7382630441),(1542,140202431144134),(1544,558498586837925936),(1545,1076486768202145926),(1548,981902380739747991),(1555,139103322153156),(1556,68726255288373),(1559,14429905056),(1560,454910296508121096),(1564,10738606213),(1565,495452590436966473),(1569,56631426146377),(1573,1310855),(1574,74357719601440902302277839),(1575,495452590638293065),(1577,851235858467405865),(1579,720658409120669764),(1583,131407076384942),(1584,74357424264358147099312296),(1589,522469789684899860),(1596,120958896709765),(1597,10133889077),(1599,1144032512986611838),(1601,9408884439714182586569),(1606,8523218961),(1607,8523161617),(1610,8449545644995674964101),(1615,67),(1616,8560329695528098078856),(1617,8523669591),(1621,139103322153170),(1622,990895282853167237),(1624,1108003719927685270),(1627,134154714497229),(1628,1148544913002610895),(1629,34087612186641),(1632,1108007568553951367),(1633,12819284141),(1639,1139528917520589001),(1640,16980304085),(1642,1108003720128544903),(1645,450577),(1647,118210990178439),(1648,69827377815614),(1653,123709488226439),(1656,609136020754357694537387278470),(1658,10805018679),(1661,13490110597),(1663,1107986124788383891),(1665,1843350),(1666,76473782561661410802638881),(1667,8523669571),(1671,1148557009039925461),(1675,9445872506202152755387),(1676,123709488029832),(1679,15100723209),(1680,122060220833975),(1682,9335178535360133562461),(1691,83021651173429),(1694,17614360195764021198591594200123359236),(1695,139654017433777),(1696,14429716627),(1697,1040435979809603750),(1701,727939572700690847966047551493),(1706,423386197889835030),(1709,122060220711095),(1713,9224371956932157210771),(1714,564563529583925776382690467982),(1717,74357719596934552620417159),(1723,1310743),(1724,74357498236005668240351430),(1727,571987392802971689),(1731,1153045214430617760),(1735,5369094183),(1737,19275834343267866352692088810019897350),(1738,69827176529999),(1739,56630687899703),(1740,1040455223679312073),(1743,42540427933790804372825411950757920852),(1744,2576128491667288936085707345477676),(1746,252559716987521837668862312452),(1747,628947897160025248592247275670),(1749,463924642588180487),(1750,40134926172177),(1752,8412679160296561352741),(1755,423386197956911137),(1756,262460819745340580137078677510),(1758,122060220588179),(1761,69825901322327),(1763,122060220399751),(1764,2150187974379776882291625731211270),(1765,423386199232208969),(1768,55528894382125),(1771,9003056068993060839629),(1774,1071983720276615337),(1775,963883583378350217),(1776,454892702644117512),(1777,9076870068535266394247),(1780,1108003718115508390),(1783,463901001410486280),(1785,1843336),(1791,7896134315035445354647),(1793,11208491143),(1794,14429610120),(1797,118209782218888),(1806,3394583752918373408805),(1810,12013199415),(1812,8117549285463603429509),(1813,1842030525804879918),(1815,2150190453584401461496005454520324),(1819,3800484189480675614761),(1823,1004372540053184550),(1825,4026925073),(1826,7248412689),(1827,1035941177416278183),(1828,97318457409577),(1831,1328598175166021636),(1834,12684083241),(1835,217710416355372),(1836,34088820334630),(1840,8523726907),(1844,572025879468318782),(1845,157908632449298982912766683067547977613332),(1848,4161241129),(1852,13429788191944442781740),(1855,563006585048834121),(1856,4161241133),(1857,8389115949),(1861,262474118076930293647676858374),(1863,563017031416135757),(1864,52232104517700),(1867,69825901150270),(1868,9408695262138332397718),(1871,10067517573),(1874,26391030702085),(1883,29140078370836),(1887,234199826416320516),(1888,4026925103),(1890,7248412713),(1894,135252682399907),(1897,234198726703366148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2200ec2010249 0x5453240219c3a 0x181c1c34015863a 0x15aa047c52d0dba) (w 0x30c4cd40e189ea 0x10fc62640c39282 0x42e2eb83da81db 0xa9c19e89870e59)) (q (w 0x5564a9887e824b 0xd3c1aa8a2510e1 0xb74565887082e3 0x221c32782950fc6) (w 0x16a40e5418f8b86 0x281424082410eea 0x24920d2cd0f1956 0xcdc19a812d0c12))) (q (q (w 0x1ca437483010df2 0x69443881e30192 0x63c69e828f02f6 0xd642e1814902ae) (w 0xf240b887d9126a 0xcf42be854f1806 0x37440d583b7054e 0x161c124826b0c9e)) (q (w 0x124618418f910e 0xc1c38c41a58082 0xa9c19e81a51b4a 0x4b40348c3083f7) (w 0x1be43b383390736 0x1d443b683070436 0xc6d286e90042 0x3244f881a503f6)))) (q (q (q (w 0x1a3c153833d016e 0x1af20d2c64f02e2 0x7ee16e828f0596 0x19fc10d80451d15) (w 0x189c4468a050616 0xa9c2e1855b1a1e 0x806443864f04d6 0x1cfc10fc0451b49)) (q (w 0xcf4687888d0616 0x86c10f4223854e 0x1c5c4468a050616 0xcf4111841d179e) (w 0x372210dc17f054e 0x1613580050166 0x80400281570435 0x11fc4f881fb12fe))) (q (q (w 0x309c655863d08de 0x69443885010cbe 0x5c44438dd10356 0x1f1a059c26b0c9e) (w 0x6960988509070a 0x3a443b2865909a9 0x258c39984f10dba 0x11cc2b085c3081a)) (q (w 0x21c451484990c42 0xa5416e82df034a 0xa9c19e81710166 0x193c6e883b70d1e) (w 0x221c2c3824904d6 0x9241358a17031e 0x1c5c58a88ee8167 0xce4095882082e3))))) (q (q (q (q (w 0x2cc00a830904ba 0x7ee0988820831f 0x14d20c7c845031d 0x221c00a82018816) (w 0x161c0c7887103f6 0x4ac39b418f8166 0x281416e81a483f7 0x9740fd86d90dba)) (q (w 0xedc153818f005e 0x2872059c0b3002a 0x254c19a84d505ba 0x2cc32e825d0612) (w 0xfec487418f805e 0xcd416e8171034b 0x86e004865d0612 0x86c10fcd9702fd))) (q (q (w 0x86e0c780150166 0x25c38b8b151b3d 0xbc0aa865d0d0a 0x193c38540978012) (w 0x556153833d04d6 0x88e0598097043d 0x59c467803303a1 0x5fc2d183fb0732)) (q (w 0x88c36e887f059e 0xedc10d8241065e 0x2cc0c78015005e 0xb740d2421b8012) (w 0xc2404b83370dba 0x63c00a821b043e 0x2cd435c40978166 0x27f415c418f8d6e)))) (q (q (q (w 0x39841878da0834b 0x17946708a791d1e 0x202210dc677108e 0x276c34f421f85ce) (w 0x28e05180148447 0x56c1c989810525 0x8de38980cb03c6 0x53c0b78b191b55)) (q (w 0xa44311826d04de 0xc2c55e416f852a 0x165c3c0859a8493 0xa8e1d1838c84df) (w 0x1e8a161c5f50649 0x2482162c7a10012 0x1bbc3dd82930fde 0xcbc12b833113a6))) (q (q (w 0xdc7628611098a 0x11441ed888d172e 0x361c2db88070a2a 0x20fc44385450d02) (w 0x170c440812b0c9e 0xb2e22b8e44806f 0x170c16580370f45 0x39c4022870a806f)) (q (w 0x193c14b830b051e 0x180a167c6230192 0x3044505430780fe 0x209c183801504ba) (w 0x221c446873f059e 0x186c3d1812b107e 0xc3e36e8880859f 0x1a3c3108493059e)))))) (q (q (q (q (q (w 0x872167c64f0596 0x24e4313882704d2 0x221c249810f0cfa 0x1241e1421d907e) (w 0x8744ba848900c6 0x2234556817f0aa6 0x1bec2b884550dba 0x221c347825d1d8a)) (q (w 0xa3c385421d8c9e 0x1cfc1858297008a 0xa5e13580c90c9e 0x209c14b830f1119) (w 0xb3c10e8015060e 0x44c0888089018a 0x122c41f88870196 0xb2c3d183bb0aae))) (q (q (w 0x170c35586af0d4e 0x24da062c0370256 0xcc468284730df6 0x31448e8499092e) (w 0x193c41f88870d1e 0xdc35386ab0b86 0x19f463586c8818b 0xb7c17286fb122e)) (q (w 0x1cfc3278331065a 0xb042628c18843b 0xddc75b817b122e 0x19c46ee8647002a) (w 0xefc17f817f0aa6 0x184419a8aad0bc6 0x1cfc41f88870c1a 0x193c14a826d04d2)))) (q (q (q (w 0x274a167cad3104e 0xb3c19782571cd6 0xa5430f826d1b2a 0x221c446873f043a) (w 0xd44245864f107e 0xb2c3d183bb061e 0xdc35586af0d4e 0x876062812b0b86)) (q (w 0x5414b8307104d 0x223212bc83f110e 0xefc0dc828f0c76 0x223412b825d1d8a) (w 0x31410e8c79061e 0xb2c3d183bb0aae 0xdc35586af0d4e 0x1ad201bc12b0b86))) (q (q (w 0x1d02062c6850dba 0x64c0d282bd00f2 0x21344c581491b62 0x258c35d885d1296) (w 0x1424441864b0f9a 0x7460e88014834b 0xa7a10ec7b7111d 0x5212bc62d0c86)) (q (w 0xa5e447816782ce 0xb3e3178645053d 0x2532183c27d0541 0x304c36d430f81d6) (w 0x14416784be863b 0xa7a167c0e901f6 0xfb214fc62b0c7e 0xc662580ff0062))))) (q (q (q (q (w 0x88a038c0710029 0xb441142238caa 0x73400a432f9056 0xd462dd8880839b) (w 0x1854247802110a5 0x23ca010c7d706aa 0x13e43c4435981d6 0x6e21afc47d199e)) (q (w 0x1c740a889930322 0xbce01382f28323 0x21821bbc8dd008a 0x64c46043858012) (w 0xe1e13c8ecd0572 0xbd404583670a6d 0x57c1ef436783ca 0x98c1f6438d83c2))) (q (q (w 0x3c1c688f301c6 0xad41c3426385e2 0x1e414d80f503ba 0x19b4095827902ca) (w 0x10c407180f883bb 0x98c178812b03ba 0x28943bc41dd801e 0x3cc3d042639246)) (q (w 0xad607f82631872 0x243d18c390f15 0x38c07380eb056a 0xad6095812d001e) (w 0x292415c89fb18c1 0x2241b380751266 0x38c15a87a50f22 0x3c336827901ce)))) (q (q (q (w 0xad609581dd025a 0x25344ab8a39034d 0x19b409581dd056a 0x177c01883de83bb) (w 0x7740958279001e 0x77609580f901c6 0xf7c50d81bb118d 0x253415282bd0cca)) (q (w 0x6ee007827911c2 0x98a15ac12d0589 0xad2178c7410012 0x3ac178807501e6) (w 0x4ac07f800f024e 0xc4445d810881e7 0x226444085710a42 0x49e07980eb03ba))) (q (q (w 0x218c4488a0d1101 0x6ec04086710ce6 0x49c546889901ea 0x49e0ee812b01e6) (w 0x13a41968e69132d 0x4ac2288547135a 0x77610788b28377 0x83e413802f12b9)) (q (w 0xad6298853307b5 0x3321c3c3ef0e41 0x16e40e440cd8a5a 0xa1633582848393) (w 0x1f02122c6550489 0x19ac270438d8cd2 0xe66283879c8727 0x1c9a1cec5330f35))))))) (q (q (q (q (q (q (w 0x19844da43a580ea 0xf0600786508777 0x25921e4c5b50be1 0x19ac3c643d785ce) (w 0x2e61a180b887b3 0x2ea05bc65b016d 0x19ac20440bb8c52 0xf762f687e48687)) (q (w 0x9ba1f1c5b3131d 0x34714426f8cd2 0x50e3298142801b 0x26320eac1d50e79) (w 0x19a40b043e78cae 0xfa633b857e82c3 0x31a1f7c12f0d9d 0x172c54440c78506))) (q (q (w 0x10262d987e28507 0xc52200c5c70801 0x99400a4315869a 0x57e0af801484cb) (w 0x521a6c5a30029 0x169400a440b8b4e 0x6fe0df80148827 0x5203fc07f0029)) (q (w 0x1e400a40838106 0x5960b2801480f3 0x520e0c1c10029 0x65400a41938326) (w 0x65e0cb8014832b 0x520cec19d0029 0x58c00a419b8336 0x5a60b4801482c7)))) (q (q (q (w 0x520e1c1c30029 0x66400a41bd837a 0x71e0e380148333 0x520e7c1cf0029) (w 0x6ac0d340158396 0x5ce0d58172834f 0x16b20e5c1ab0b5d 0x6ac042441f8356)) (q (w 0x6ae0a4829c810b 0x10ae33281670aed 0x2562218c5911401 0x193400c443b84f2) (w 0x1e426783ec8033 0x113e04181ce887b 0x37a222dc0830399 0x164c6ad446b8ce6))) (q (q (w 0xada236c6710db6 0x76a117c193045e 0xfb20edc16906e2 0x1e403881c119fe) (w 0xdc6572872c8383 0x12e057804b0155 0x2ae44584ab1119 0x352a23fca3314e9)) (q (w 0x1c741a0800100ca 0xd06017885e8003 0x91414a802702b5 0x1c4439282e304da) (w 0x121e27983da8903 0x2af218ac5c50629 0xb9474044a78622 0x3f603f80fc8973))))) (q (q (q (q (w 0xfb2261cd790a85 0xacc21f870517da 0x19bc5b685a10aa6 0x13ec11342b38746) (w 0x89e4c88811181a 0x133c48f8323034d 0x1cc1f687db0502 0x3ac07d807b0106)) (q (w 0x136663d80f889a3 0x20a2270c19b08d5 0x23941c180d30b12 0x2e2429986bf1962) (w 0x21cc23e88910726 0x223a273c8810cd6 0x2e345b244f1862a 0xd1459e85e30c46))) (q (q (w 0x1e407d4345830a 0x154c0b489dc89eb 0x5ec5ea44f7869a 0x179417e835d0a2a) (w 0xcae195894685fb 0xd7644887db0565 0x29c227cc3791199 0x38fc09c44ff81aa)) (q (w 0x11544e2450d830a 0x110e2218e468a1f 0x10f2292c1650535 0x199c47045358336) (w 0x9f40b382a08a6f 0x3fa29ec6670fa6 0x6a40e6455980f2 0xb640e741a983a2)))) (q (q (q (w 0x7ca16cc2b7057a 0x24cc13f82b70326 0x2ad444b427f95ae 0x6ca2adc4a90ae2) (w 0x5240af824302fa 0x158600488728487 0x90c0f9827b12b2 0x90e10c87d10536)) (q (w 0x20a22b0c43b0ac1 0x1f4446085610486 0x92c76042438432 0x225c121856185ce) (w 0x218a121c4a90ae2 0x28ac54b888f005a 0x23f22b3c00910e6 0x13c2014c02b0052))) (q (q (w 0xae4398863005a 0x5ec0cd8a611121 0x70c18383ec89e3 0x1cda0e1c07100f2) (w 0xfdc45c456b951a 0xa2472c43f794ea 0xaea127c24f179a 0x15a215dc2e105d2)) (q (w 0x1bc423c849d07ee 0x1cb43a3836504a6 0x192444988430e5e 0xac1738a430486) (w 0x225c34885cb0012 0xc0c129c4a90ae2 0x12a42b8889703e2 0x19e42774365829e)))))) (q (q (q (q (q (w 0x3b1434e86fb08aa 0x1924449884306ca 0xb9c004802b04ba 0xd962548571112e) (w 0x2f244db88af1b95 0x127617389c3107a 0x9141488ea504a5 0xac24e83650862)) (q (w 0x90c421825d0012 0x12a42b8889705ce 0x269c1b88db68057 0x172c1228a011502) (w 0xca2129c4310b9a 0x2244148c19b069a 0x218c1418c3b0706 0x225c0048873005a))) (q (q (w 0x94c30284a90ae2 0x188c2e6872f0e8e 0x280421882451052 0x90c44988431082) (w 0x9162548571112e 0x1c1c302861b0d39 0x2244278838b0ace 0x102c1a6817b10c6)) (q (w 0x192441481d1038e 0x9042548571112e 0xa0e13087a500fe 0x1c3c05f80450741) (w 0x9ac3f4802702b6 0x7dc240871b0506 0x90c32488931086 0x12a42b8889705ce)))) (q (q (q (w 0x223c01582450292 0x18740698960817f 0x7d4423827f0cea 0x7c3e5415b8cda) (w 0x224c07380e30f22 0x1b5462f86d283ef 0xadc0f0863f0336 0x56c0fb827f123e)) (q (w 0xbfc42288290cda 0xac12280bf1502 0x156c44c86490fa2 0x12a42b886e3112e) (w 0x3894414402b911e 0x19940b389490542 0x1d4a05fc88f0056 0x1464138872d03de))) (q (q (w 0x3a0c46b8339115e 0xc241a88a1701be 0x90c32488931086 0x12a42b8889704ba) (w 0x24439802d10c6 0x2c9a0adc88f017e 0x7be093827907ae 0x19940f7815b1051)) (q (w 0x225c01580bf111e 0x21ca015c4a90ae2 0x225c0158009029a 0x293a05fc4a90ae2) (w 0xb9c14d814903d2 0x2443980bf05ba 0x15c444b802b0b8a 0xb640e6402b8952))))) (q (q (q (q (w 0x56e0d5823a817f 0xfb451184431b79 0x6ae0388079087a 0xc9466182d3031d) (w 0x7de0c289bc83d3 0x1741938c9507d9 0x105c68b405d890a 0x16042a0801115c2)) (q (w 0x18bc3b483c111ca 0x19ac1c680e10e1a 0x7a2008c52d001e 0x8f4342817500ba) (w 0x384226880f0a26 0x14c29683d104ee 0x14e3b4800f011e 0x19ac2968b4719e1))) (q (q (w 0x23e314837480bb 0x8ee2508cb7090d 0x20a407581c101e9 0x5ec53341c18cd6) (w 0x153431a846b0d9a 0x3ac33586430c82 0x17640b185728487 0x1e41f642458cba)) (q (w 0x29a169c0710507 0x73c106844100aa 0x15603f826503a2 0x1e941aa845718ad) (w 0x9144398863111e 0x3c075827f00aa 0x20a437182430382 0x6fc55440559122)))) (q (q (q (w 0xbec3d2821715da 0x58c2bc8759025e 0x1b8c2d4865d0bb2 0x4ac00780eb04fe) (w 0xa3c20440a78486 0x90452a833b00c2 0x52409781d10f4a 0x1ab405b89351886)) (q (w 0x218c44783550a9e 0x90c053824510e6 0x3ac13f864f0dc6 0x22440d5812b001e) (w 0x3fa02ac82900aa 0x18607c80e305a6 0x15637180550ae1 0x14e2053c15f1165))) (q (q (w 0x19b429c416381c6 0x6fe0b282a08357 0x58c0d580e707da 0x198441482790cda) (w 0xcda02ac6e300aa 0x3bc37a41639236 0xbdc05340ef8332 0x24ac4b940a78cc2)) (q (w 0x7945748b890a66 0x20a4075827f03c2 0x154007866b050a 0x188c12a40558ae2) (w 0x1ca462182370e26 0x2a320cccb1d122e 0x6645d8812b01fa 0x1eec0fa81431796)))))))) (q (q (q (q (q (q (q (w 0xb9c73f856104fe 0x218c414889701d6 0x12a403588731122 0x1543278c9f001e) (w 0x6ae015888080ab 0x28c0c7405580aa 0xf7a053c8ed014e 0x3c1ac830f02be)) (q (w 0x15441481c18cd6 0x198405340558356 0x11fa053c00f0d0a 0x7e4418420d82f6) (w 0x11cc08783c683f3 0x23f424c84970046 0xa9c19e80cb0052 0x18241e340298c9e))) (q (q (w 0x75419a86ad06aa 0x1c3c39488e700d2 0x1b9437586f10dee 0x62c46e84b901aa) (w 0xcf44f8830919b6 0x9ac0148c03054e 0x87c06a8d9280d3 0x62c46e84b905ce)) (q (w 0x218c4f8830900d2 0xcf444988731122 0x154135864f054e 0x73c0b385a883ab) (w 0x25ec3684217838e 0x56c14b829c846f 0x5ec15582690c46 0xce416e8241042e)))) (q (q (q (w 0x1e420adc863066e 0xbe448c83d30a4a 0x2204330815b0256 0x1e9403f83090056) (w 0x34c584415b99b6 0x59c51680f50542 0x4243db888f0cca 0x336c3d2807f02b6)) (q (w 0x75443988630612 0x724456405580aa 0x7562648ab882b7 0xa244ce8b9d07e1) (w 0xb9c0bc83370602 0x62c0aa42179082 0x2bda0aac9f10612 0x90e335852d001e))) (q (q (w 0x1e0c1698d191065 0x24ac07581e8848b 0x9dc12180bb0bf2 0x1b7434283cf0ed2) (w 0x332121c52d048a 0x1a1436e8af714fe 0x1ab42e181a4848b 0x1b74122858706aa)) (q (w 0x90c4ae82ed0cda 0x69602a8009001e 0x1b741e78131080d 0x90c45680688487) (w 0x2ec2fc81e88487 0x1a141e7876904ee 0x1a205dc52d0dba 0x240d28243110e))))) (q (q (q (q (w 0x27c454406980aa 0x1a602a8069034b 0x5e41258bb10331 0x1eec64f864d134e) (w 0x50c17381799796 0x5a414583a48333 0xeac08283ed09d2 0x5a6098839907b6)) (q (w 0x382c0cc812d0f31 0x14b4173813102d2 0x155c3c182d30726 0x664404882a8333) (w 0xb9c0988e0b105a 0x3da0ccc78305a6 0x327c10b812b18f6 0x1ea20f4c7e90192))) (q (q (w 0x202444d816919b6 0xe4c169819903d2 0xb9c3dd852d0f06 0xb9c404817882d3) (w 0x17f416241798286 0x5520ccc131025a 0x6644ae87e90192 0x5a429d880902f2)) (q (w 0x1a402a82e70392 0x109c1f2867a80d3 0x23741ed82210316 0xfb4069886b13b2) (w 0x2b4c0648dc701ee 0x9ac16987bb0ec2 0x142421f854682d3 0x14b436e83cf04ee)))) (q (q (q (w 0x3c12883d882f3 0x21b41e78277088a 0x208a0ccc00910c2 0x4c41698e0b02d2) (w 0x14b443487830726 0xb9c433800910c2 0x1a602a80690332 0x2ec22281670945)) (q (w 0x4240e083cf04ee 0x15c05940bb8a5a 0xbb436e80a712ba 0x1a402a80090176) (w 0x371c14180fe8177 0x5a629687830262 0x2641ed419980aa 0x26602580ad011a))) (q (q (w 0x2b6232845f07b5 0x14ec73f80571105 0x1a400480bb0332 0x240b4886080d3) (w 0x58a034c06900aa 0x239470586450256 0x33d407b40bb81d6 0xb4c05d882518f6)) (q (w 0x2ee335852d0f06 0x364c38381571c9d 0x189431081f50526 0x35c06e83f704fe) (w 0x209433689e301a6 0x20ec36e8685012e 0x35e32788710716 0x11dc5de8c4308e1)))))) (q (q (q (q (q (w 0xfdc181861d0c42 0x30ea0abc38b07f2 0x18845408bbd0c0a 0x55e1fb81570c3a) (w 0x20ec00780d710fa 0x35e42f887710e2 0x313c52e85e91b71 0x19744f1824d01ba)) (q (w 0x1a1404b8a1d0c52 0xb9416f887d0dba 0x21e406b82dd05ce 0x21dc42f88710716) (w 0x25c053882481af 0x83204bc8710dba 0xbfc15282b901a6 0x19b40938279066e))) (q (q (w 0x365c42f40dd8716 0x35c43b80dd104a 0x217c0cc887100aa 0x162c1a940dd80d2) (w 0xe442a785c50bd2 0xa6a0b1c38b189e 0xb740b1887502ce 0x29bc43e80dd05c2)) (q (w 0x66443880d7012e 0x217c43c883b10ee 0x1c3202ac05500d2 0x62c465406981c2) (w 0x15204bc38f01b6 0xfb206bc82909a2 0x1b7402940dd8e12 0x58e09884d880a7)))) (q (q (q (w 0x3fa0c5c0091101 0xbb20ccc1310106 0x11d449c41c196b6 0x7a626888288393) (w 0x35c02a8a2d0919 0x14b425840d78316 0x13ac34c8402841b 0x1bec3098610842f)) (q (w 0x1a144844221964a 0x1540cc80d68487 0x26ec1a7834881af 0x66406b8872849b) (w 0x1b74053405580aa 0x1e9406980fc814f 0x28b41848cdb11ba 0x14d405f40d79052))) (q (q (w 0x154c529819b01d6 0x11a43d240fd869a 0x271c27e83ed08ae 0x218c1c183a9075e) (w 0x225c2c2819b099e 0x190c44782d3043e 0x3f449f84cf056e 0x66c33480eb08d6)) (q (w 0x2fa06bc0d700aa 0xca41378a7700b2 0x66c3348553069a 0x2fe06b818a80b3) (w 0x364a008c6dd0021 0x5a405f40d7808a 0x35e4ce80d684ab 0x15d43ac803903ea))))) (q (q (q (q (w 0x32409884e9050e 0x1fa40a487bb049a 0x914176884105ce 0x19a40078557069a) (w 0x221c19e864d00aa 0x2fc4ae826b0012 0x87c176424584aa 0x218412288830166)) (q (w 0x2fc004825512ba 0x14b40758b9a848b 0x9be02c8054849b 0x290435d81311749) (w 0x1b7438b80e104ff 0x9bc441821f05da 0x2fc004824504aa 0xf6a05fc055001e))) (q (q (w 0x20c606839d1252 0x2fc122c3a30826 0x15ea12ac18b00aa 0x116c0e782051662) (w 0x8160cd84130106 0x1d74242804d0695 0x36641d182a31516 0x181c4c28786809b)) (q (w 0xda420c878684df 0xfb42ba80c1017a 0x4c40ed828701ee 0x193414981490f2e) (w 0x8144ae826b0106 0x320c13782ed05ce 0x104c12a804d0aa6 0x2f60078055017e)))) (q (q (q (w 0x154c334859b074e 0x30605f80550826 0x154060819d0179 0x4c4230854a817b) (w 0x1b7438b80e10c0e 0x2f4441821f05da 0x15405f8413009a 0x2f612a8009001e)) (q (w 0xfb205fc4130099 0x9ec0af81bd027a 0x2464189852504ae 0x3c02a82f90776) (w 0x17d46f140c1817a 0x9ec0af83ed03e6 0x2464189852504ae 0x30433482f90776))) (q (q (w 0x2f402a800f0212 0x4f613c84e08183 0x15dc20e8b450535 0xd340b386650ae6) (w 0x4f4414419d8aa6 0xa7209ec0bd00aa 0xc940d841bd84f6 0xf6c0f081e50a62)) (q (w 0x10ac352841d0bc2 0xd340b386650ae6 0xa9c05e80550aa6 0x4f4060868f0dc6) (w 0x30405e8863043a 0x3060d58055048a 0x4f629686dd00d1 0x1b74330871700d1))))))) (q (q (q (q (q (q (w 0x302034c52d0cd2 0x34c0b0416982d2 0x5ec15582af05fe 0x54134863f0c8a) (w 0x84c1be8033053a 0x15dc20e85e10412 0xd340b386650ae6 0x90a00ac0550aa6)) (q (w 0x30405e80338dba 0x2405e80568363 0x1edc0cc886083b7 0xbb40ed8883017a) (w 0x30400481690362 0xdda060c873017b 0x5a63f488410612 0x5c20d8c6dd04fd))) (q (q (w 0x1b7452081b10cba 0x154007871701c2 0x3d20b8c0bd0182 0x52403f83a505e2) (w 0x2b742ff834f0f42 0x4c4173800f1852 0x5c443e805910ea 0x3c102885f049a)) (q (w 0x1540cd80bd0182 0x5c6422887081eb 0x3d441280550022 0x2ea0d8c0bd0182) (w 0x5c406080bd05ce 0x6c443e80f5104a 0x14a43c340bb817a 0x99403f81c681eb)))) (q (q (q (w 0x81442f8add0f42 0x21f443a893302be 0x29c0cd82cd1a86 0x2ec02a800f04f2) (w 0xf02053c0c1017a 0x21d456e87a10a0a 0x29c412887d002a 0x3c05f885f00d2)) (q (w 0x15405d80c10a5a 0x2ec0194015817a 0x10e443a40bf8182 0x363c1ef83b902ce) (w 0x9c40248e8b0432 0x2b1474181530c46 0x3c06f8309142e 0x2ec02a857d10f2))) (q (q (w 0x2fc43e801510e2 0x2f442f80a7104a 0x183200ac0c10332 0x2d942f18c0b0a1e) (w 0xb9416f82ff061a 0x1a143478b270672 0xef44c0404984ba 0x11544e2876f03fe)) (q (w 0x2d942f18c0b0c1a 0x1a3c17f8303061a 0xa053c25d0d0a 0x1dfc27484950912) (w 0x175435e84730302 0x114c2e1877d138a 0x1934605860d08aa 0x12e471b825d0d1e))))) (q (q (q (q (w 0x2ee73882df05ba 0x1f205ec1870911 0x2e6439485d91a4a 0xb7c2f185e90bce) (w 0x39c425c80bb05ba 0x1a14326800f014e 0x97405e865d1c6e 0x78c0b740a7802a)) (q (w 0x52c2e040bb9cae 0x1af416e83350176 0x144412e868503ae 0x14cc29883db0bae) (w 0x223c32e80bd014e 0x218c075825d1c6e 0x193400788911052 0x327c335800900d6))) (q (q (w 0x2444081e9002a 0x218c05e80ba814f 0x290c17381f103d2 0x224444b825d0316) (w 0x193405388431126 0x1ffc44840a7802a 0xd12053c015014e 0x12f425d863d0706)) (q (w 0x32400c40bb8cd6 0xd0c11e88f0817b 0x1b745ed876900a6 0x1c02029c52d0cd6) (w 0x97c3d68e9f0732 0x107c4368e371142 0x10dc4358788817f 0x1904241800f017e)))) (q (q (q (w 0x5d447280eb0c5e 0x1e0c296866b1066 0x3c053801500a6 0x1e5c5bc839280a7) (w 0xe64238842707b6 0xc0c18687990442 0x290c0f8878f1796 0x2fe296825d05ce)) (q (w 0x1b6c74c8239034d 0xbfc0f8405b80b6 0x3ac31e864500b6 0x19ac05f817511ca) (w 0x240358c9f0a5a 0x14e00a8053014e 0x2ee5f080d30175 0x54053852d00a6))) (q (q (w 0xbfc0f881a480a7 0x3ac31e864500b6 0x14b4335817511ca 0x30618481f0817f) (w 0x2fc416809f1152 0x14e053801500a6 0x183473885c312c5 0x2f6c58d85e305fe)) (q (w 0x31205fc6dd04ba 0x178c30685c30b9e 0x9744ca89d70472 0x2fc29780e10dba) (w 0x258a0b7c0150cda 0xbfc4998e710bba 0x1b7405f80cd02de 0x5be3368015001e)))))) (q (q (q (q (q (w 0x302c5bc845310c1 0x11c421385e70f2e 0xc3418182c50442 0x974443883f0f1e) (w 0x5429d8bcb0012 0x10941b4838482e3 0x119404685c308a6 0xb1411084711816)) (q (w 0x1e3c1868303163a 0x14bc066879707fe 0x7c44418bcb02e2 0xbb42fd82e71486) (w 0x14ec443883f02de 0x14c053800904ba 0x5be029895d002a 0x21643f482dd0381))) (q (q (w 0xfc011814b1a7a 0x300c6f787dd1106 0x9ac0c28be112ee 0x20fc443825d02de) (w 0x29c00480530a76 0x11c201fc0150c9a 0x13a43cb883d084e 0xc0c3c782c516f2)) (q (w 0x14e0f882e7061a 0x18bc31881611d31 0x262c053c5c311be 0x17cc2fa860d09fa) (w 0x39c417f81a30bc6 0x5412e8685001e 0x395c0c8804882c3 0x12a4035830d065a)))) (q (q (q (w 0x1832024c2e504ba 0x1a140d185e3014e 0x29c0e28932814f 0x137408640a781d6) (w 0x2e6401d83210116 0x13f42f983a90346 0xce40958a8d014e 0x3c0b082dd0092)) (q (w 0x1a14075803f0afa 0x218c00a825d1052 0x302c73c860c8077 0x68c37785e30ef6) (w 0xbfc18683030296 0x9747388b050526 0x3ac1ad803a8093 0xe1a01dc03f1052))) (q (q (w 0x262c08940a78502 0x13f40538e99033e 0x4ac54682ff011a 0x2fd2053cb271ce2) (w 0x5444e2414b825e 0x1e946d682cb1092 0x218a0b0c3ff0296 0xb7c27e816109a2)) (q (w 0x3c05382dd05ca 0xf6c41480eb007e 0x5401d85330a62 0xbfc164403b912e) (w 0x3ac34781f10dc6 0x5860f18858814f 0x114c03183890789 0x5844ad886302df))))) (q (q (q (q (w 0xc341818e57122e 0x2c9c5e5812b151a 0xb9c52181f10f76 0x12a40358c9f0c9a) (w 0x14cc29883db07fe 0x20a4075803b014e 0x354092403b802a 0x5f446e84b905be)) (q (w 0x9ac4f883090092 0x218c014825d03b2 0x19340ec803f06b6 0xec63d803b002a) (w 0xa600a803b0182 0x175c1848e550d79 0x223c34284fd0cba 0x14c429983db112e))) (q (q (w 0x30400a81d90402 0xa601d80150052 0x358c5b583af07d9 0xee1ed868b07b6) (w 0x123c394856916bd 0x193456981610006 0x4ec0e486ea8093 0x12417186950e52)) (q (w 0x91c18c84cc8093 0x29e135817d0452 0x2f4375822b0e51 0x124452740bd993e) (w 0x2f40248b5702a2 0x1bfc64f8117014e 0x1cea024c26b05d6 0xc240be88dd09fe)))) (q (q (q (w 0x29e135811713e2 0x3ac210886b07b5 0x29c41940bd8e96 0x327c32688ad017a) (w 0x30e43cc40bd803e 0x11e2368046822f 0x45c472863d0c8a 0x2c9c3c782ff0256)) (q (w 0x2f4173852d03e2 0x208c2d0804c8277 0x4ec00a404d9056 0x4ec0ad80488277) (w 0xf042be8015017a 0xa4296803f0022 0xa600f80a68023 0x12600480111101))) (q (q (w 0x2f632e85d70189 0x1bc442488e70f1d 0x6e402080c91746 0x2dc4e58021067e) (w 0x33405e888302a2 0x24443883f017e 0x5407086dd04ba 0x2a2010c6690e2e)) (q (w 0x14c04080cd011a 0xf40b7886108ce 0x8842388161084e 0xc341818e57058a) (w 0x4c4540878f1796 0x20fc32687bb1486 0xbb4173825d110e 0x24024803f0042))))))))) (q (q (q (q (q (q (q (q (w 0x24c2008c011002a 0x8613c812701d6 0x7f45f885e903bd 0x22443ee818503ee) (w 0x76441483091ce2 0x4400a825d0042 0x9740108828807b 0xea01fc011002a)) (q (w 0x145c27e89cf1676 0x524177403b8cc2 0x5ec11a81f30366 0x167c2a981ca8093) (w 0x68c66180490b32 0x19ac01d85f30752 0xad401d839d0cc2 0x39c409582dd0a2e))) (q (q (w 0x3c2b583090672 0x5412e80210cc2 0x42401e803f0022 0xf8c110403b8022) (w 0x37bc2f48023007b 0x3a0c12e81f70fba 0xba4170803c807f 0xf612e8b2704ea)) (q (w 0xfe73882e1007d 0xf401f832d01e1 0x20a43ee8def0046 0x224c421825d0042) (w 0x54008803d9122 0x1f3c04740498076 0x3ac10886e3057a 0x4413c866b06c2)))) (q (q (q (w 0x14e024803b0d1e 0x18fc4d2816d111d 0x2d4c2e285f50c56 0xb8417f82210346) (w 0x2c9c19c82dd05d2 0x210c347800f04ea 0x54008825d1126 0x22c16d83e0816f)) (q (w 0x1a6408981110442 0x1b4205fc2dd09d2 0x18fc13d8b530586 0xb5406a82ba818b) (w 0x5ec47b886300ca 0x1f140d981b9111e 0xc2412e88931086 0x223c2f1820a81c3))) (q (q (w 0x382047c665011e 0xb8414e80bf0292 0x3147418e7105ba 0x19ac0078309151a) (w 0x97444988430d1e 0x54414808f0256 0x1a3c00886e3016e 0x14c41480490076)) (q (w 0x9ec13e84e28093 0x19942d5888e80a7 0x5244318053053a 0x106c20a80e10762) (w 0xb740a5810d09d2 0x3a0c7388a2d011a 0x8441483090ad6 0x12401e82b504ba))))) (q (q (q (q (w 0x8600a80110076 0x1a43b4891102f1 0x26c724403b8212 0x2240578367007b) (w 0x117c03a8e9f13da 0x39fc415825f0f32 0x19ac1c9882307b6 0xfb4435820d105a)) (q (w 0x1263c1852d1b8e 0x6cc24984751631 0x17142e583e306c6 0x85c2de82210e8e) (w 0x21243c78bb105d2 0x2a2029c25d025a 0x2240038367007a 0x14c3cc846713da))) (q (q (w 0x1241db840f00f6 0x19346e383ed003e 0x1ac64f87830a5a 0xec106882d0952) (w 0x54010800f04ba 0x1e01081310022 0x17cc34682d716c9 0x44c086860109ba)) (q (w 0xf6a01ec0890a5a 0x12631e868b12d6 0x23042fa8b0b16c9 0x14b403a8089007a) (w 0xf643580490f06 0x267c02686651371 0x2ec417482210b8a 0x1ac64f88490f1e)))) (q (q (q (w 0x5412e803b0952 0x8340968007001e 0xf43cc80110042 0xf04008820d001e) (w 0x4c4010852d000e 0x1a40bc40078042 0x1ea40698e9e8077 0x764741803f05aa)) (q (w 0xf600f8c9f0612 0xf201fc2311c91 0x14b46e383ed10ae 0xea4300403d8f06) (w 0xb740698cad0976 0xc247418e7105aa 0xf412e8b29003e 0xec0848015000e))) (q (q (w 0x446e383ed001e 0x1e01087830a5a 0xc240ec8e8305a9 0x8409880068077) (w 0x199417a816c800f 0x2a2c31e805a8043 0xf6296866b154a 0x2202026c0d313a9)) (q (w 0x6ca029c009000e 0x9e415c817b0dae 0x2c9c19c82dd05fe 0x209c093866d04ba) (w 0x63a02dc0150012 0x1984476890703ba 0x16a03ac6dd0d0a 0x206202dc0070022)))))) (q (q (q (q (q (w 0x268c02d407b9d4a 0x29b40d94089802a 0x1d5c0be8713036e 0x23e59286fb0442) (w 0x35475f82bb16dd 0x97403d861901b6 0x122475f82b080f7 0x23c0be87d507ce)) (q (w 0x1ea047c1430442 0xba4170808f0d32 0x221c41f80f1065a 0x1ee326825d0012) (w 0x1162047c0f10029 0x5f43af81b70142 0x3b1437d82210e56 0x220c2e287e1164a))) (q (q (w 0x23c17482e100ae 0xcc176808900f6 0x16c443883f0022 0x1c004805304ba) (w 0x464398007802a 0x19ac13b892b0279 0xbfc023803c80a7 0x1914029887d03e2)) (q (w 0x3ac472863d0c5e 0x2094296800f041a 0xf60088015000e 0x2ec43b80290781) (w 0x44296883b10f2 0xf400a80070c9e 0xbfc0fb88768053 0x9dc3b480690bc6)))) (q (q (q (w 0xf4003800f10fa 0xa60148011002a 0x7c74f80d30075 0x1e8409a8dc707da) (w 0x44296878310ae 0x54003803d0052 0x29fc29780f48053 0x1b74014800f15ee)) (q (w 0x1aea01dc6850022 0x170c2e48e2f18a6 0x2d742a78563004a 0x21da012c1510c9e) (w 0x6e40128bab1482 0xec43a81511396 0x21e400785090262 0x5412e86dd1076))) (q (q (w 0x9600380110cda 0x2a7c17f82cd1329 0x3cc13c833900ea 0x1b74007866d004a) (w 0x9600a801104ba 0x9441288450065 0x1c008802910e2 0x33a012c00710fa)) (q (w 0x1c0c14a8479029e 0x294446d84af04a6 0x192408d811f061a 0x7c452182e7134e) (w 0xa4438883b10f2 0x97400a8025000e 0xd446a4033802a 0x1de407184c509d2))))) (q (q (q (q (w 0x247c216828d0536 0xb8417f88750262 0xce433282dd05d2 0x3cc13c81ef164e) (w 0x44012883b10f2 0x54003803304ba 0xf24238860c8023 0x5f40c2842f0a32)) (q (w 0x3a0c0a98d5504e2 0xc2406f8a17158a 0x44412803384ba 0x21c4012883b0d82) (w 0x1e00a80070052 0x126a008c0eb0549 0x563aa86b1059e 0x19ac0b58cc10639))) (q (q (w 0x197c65b402588fa 0x9406980b48053 0x19ac01482b5097a 0x96342800708fa) (w 0x19ac3718829002a 0xbcc46e4015800e 0xc2404b87e91082 0x122c4488897006b)) (q (w 0x210201dc025000e 0x21b457d87e906ee 0x94003848b0076 0x2ebc11b40259052) (w 0xf6c0b58cc1088a 0x1d5420d853d056a 0xe4c00a8025119a 0x56003847d0cd6)))) (q (q (q (w 0x333c15a835f02d5 0x10da012c00f0cd6 0x24b41ed403b9c0a 0x264401286e3050a) (w 0x335200ac007002a 0x19ac003814701d6 0x34840034025802a 0x33ec01d84be807b)) (q (w 0x9423e80eb0106 0x19ac003800f002a 0x965ac8832802b 0x1e0c1f685491055) (w 0xee23e8b47029a 0x2d9431586750445 0xb9c01d88dd05fe 0x111411f80d308fa))) (q (q (w 0x94003866b02d6 0x11145ed823f01a6 0x3484335800702d6 0x1c23e805d000e) (w 0xee4258006804b 0x11e2568279037d 0xee00a80250075 0xec003801b0029)) (q (w 0x32e428584a08077 0xec029c65f08fa 0xb9c0a6405b800e 0x13dc44b888f00bb) (w 0x16c003803b0782 0x267c566882a80b7 0x16340e640699066 0x276417f817b0db6))))))) (q (q (q (q (q (q (w 0x127c1a7806911ba 0x26ac02483db09e6 0xf0416981ad09ee 0x19ac0b587830f6a) (w 0x34c01d847d12d6 0x3484003805b047e 0x5944974049800e 0x1b8c33583c1018a)) (q (w 0x1c024803b00a6 0x66c02386f480b7 0x25ac11d40478cce 0x11c02d866708fa) (w 0xee003803b0092 0x3c113892d0f11 0xecc1f584e6808f 0x5ac01d848b0952))) (q (q (w 0x1c23e866b1982 0x1c335816b008e 0x223c18a8896808f 0x1c02983c10a92) (w 0x2242023c0470076 0x34c2c483db1972 0x12f465b838309f6 0x11f4335816b0eaa)) (q (w 0x1c02386670076 0x37ca01dc03d1052 0x25ac1ed84f31522 0x1e0c1f681ad004a) (w 0xec23e8b470036 0xec003884b000e 0x225c0148006804b 0xf6c296800708fa)))) (q (q (q (w 0xa601285330a62 0x5a201dca630ad9 0x14b401488290916 0xa62014c007004a) (w 0x3ac0cd84f5099e 0x14b4003847d002a 0x32da00ac029004a 0x54014c66708fa)) (q (w 0x94299853107b6 0x334444b4015800e 0xec447403d85ce 0xa401e874d1406) (w 0x14cc29883db000e 0x56012852d002a 0x16e42da87b900d5 0xc6c11486ca804b))) (q (q (w 0x1cec0228a708077 0x946bf864f0616 0x1261a68572808f 0xcaa029c09f1121) (w 0x222202dc30b1a6e 0x5dc1ed40698bda 0x3c0f940758982 0x22600788c080f7)) (q (w 0xfca047c00f11a5 0x3c1b5409b801e 0x2a600786888143 0x136a057c00f11e1) (w 0x3c1f740b5801e 0x1de0078076816f 0x104205dc00f11fd 0x3c17840bf801e))))) (q (q (q (q (w 0x3e0078262818b 0x3ea067c55f122d 0x121405b40db85a6 0x14ac26140df90a2) (w 0x32c2070c66f0752 0x12204dc09b01d2 0x165a024c5530cc6 0x3c62a9819b069a)) (q (w 0x22c4f2804b0139 0x44c01c8943040e 0x202c05b84a08073 0x35940068663001e) (w 0x4c41f583f50896 0x3e512815d0916 0x2ab2025c02d1141 0x9742f28dc31586))) (q (q (w 0x4d403f80fe8117 0x3ce22e83da813b 0x22a2078c67101e1 0x3b41ed40f582fe) (w 0x154c1a680c31bae 0x1ee445840c38cba 0x3b62dc85b500d6 0x2e5c18b811905a1)) (q (w 0x3ee33b82e304da 0xee13a811d0075 0xb7c09b8115066d 0x12e4022803b1d16) (w 0x9ac4b3830b163e 0x1b2433e87ee8077 0x33a086c311172e 0x1b2428d85231822)))) (q (q (q (w 0x472b40cf8996 0x5441a4001823e 0x544424115904e 0x149c1ed41199156) (w 0x22d400a888a8237 0x4de00a8898823f 0x54458413b9102 0x83c419413d910e)) (q (w 0x193c2028ad4828f 0x14c454414d85ca 0x193c5d4829280a7 0x5862308bd682a7) (w 0x59645180151105 0x5a61a6855310f5 0x5ae43a82911049 0x217a079c46301e5))) (q (q (w 0x13520b6c8610012 0xc7c39a416f800e 0x2520b8c5ef0302 0x1ee40a286cb0c36) (w 0x218204ac30b004a 0x6c43f41458682 0x6e00a886f1132 0x11842a0847b0199)) (q (w 0x85444686070dba 0x5bc2b88145005e 0x1bc04c41758036 0x21ba037cb4b07da) (w 0x21fa04cc861002a 0x15bc50c4179800e 0x338474789f71a0e 0x60633b864f0bca)))))) (q (q (q (q (q (w 0x1aa2037c0f300dd 0x19bc1a382b3090a 0x1c69f81ce830f 0x6ac43082030106) (w 0x3c414880fd088a 0x5020c5c6710336 0x5ec3f385970bc6 0xc2c0a68999008a)) (q (w 0x4c46bb89a88283 0x20c2098160831f 0xc4455e80528107 0x17145de41618232) (w 0x15643a041918cee 0x2e44399419f81f2 0x68e64f864f0f92 0x6ac0cfc131033d))) (q (q (w 0x6940c78826834b 0x99c445418f8356 0x2234003888300ba 0x36a0c7c1ab031e) (w 0x36e0cd80eb099e 0x2b22041cd990105 0x10c3cc80031092 0xf1c39387510e9e)) (q (w 0x5241bd89c70d0e 0x68c03c886b08a2 0x148c28d83c10a86 0x208c4d7810d0a2a) (w 0x33440988509104a 0x9464f88331056 0x58404180db094e 0x9401d4003831e)))) (q (q (q (w 0x35dc46e40038006 0x36c08a813115d6 0x63c00180150232 0x36c01d88288007) (w 0x4ec4488893031e 0x37fc3de40038006 0x62c0ac85f7076e 0x19c40cd80f10522)) (q (w 0xea021c553069a 0x1b040218827110e 0x2fa021c003110a 0x1406b40838cc6) (w 0x9c02485e103ea 0x2b4c1b9897f0292 0x327c327868f05ce 0x42a002c26b0aae))) (q (q (w 0x222c68787170c0e 0xb402c8827000a 0x2214021888d000e 0x3e2002c003110e) (w 0x150c07084b3096e 0x20cc06181310a12 0x19bc1a68015094e 0x940a0855301b6)) (q (w 0x154c337834d002a 0x10e0b08003000a 0x23743f380d50319 0x2bac4f884b9008a) (w 0x19bc09e8c9f0c9e 0x154c06d8115002a 0x140218119069a 0xea002c0030aae))))) (q (q (q (q (w 0x3f4414813b1126 0xc0d588910cde 0xfec1764003800a 0xc2548249000b) (w 0x28d43d6403b8d82 0xac01784a7013a 0x64400240438006 0x21d400186c10952)) (q (w 0x1600180090086 0x12a40a3805d1055 0x1e9c1308e428087 0x2fa024c2e700ba) (w 0x4b457682ff0b9e 0x66c04e80490f5a 0x1260048179005e 0x5e402488450085))) (q (q (w 0xc0158009000a 0x377c11981ce800b 0x3c41488159088a 0x154c1a686710336) (w 0x27fc19d404980b2 0x1e6202cc12b026a 0x30e02f807f14aa 0x3fa06ac26107f9)) (q (w 0x25e41a780590186 0x51c19782e706e6 0xbc2a9834d0aae 0xb401580490cc6) (w 0x211400184a9000a 0x34fc22740598006 0x66c07884450092 0xd342ab895d02d6)))) (q (q (q (w 0x1c43f803b000e 0x24254800500b2 0x4ac4b440058006 0x27406a87a88077) (w 0x1401584a901ea 0x1740b240058006 0x16623e81008093 0x12061ccd11065)) (q (w 0x4d43d140d78afa 0x170c06682cb0a8a 0x2cc36e8d0f017a 0x2204446888b042a) (w 0x46404c848b006a 0x122059c0d7108a 0x12642280b3005a 0x122c02481751115))) (q (q (w 0x12642280b3076e 0x2ce1738c9f02ad 0x274030803b0f3d 0x6ac17380b31046) (w 0x182002c049000a 0x51c059c1ab0262 0x10a002c049000a 0x2cc002802d0092)) (q (w 0x10e0cc81aa800b 0x274030803b0f45 0x12441382e71102 0x197c350403b800a) (w 0x1401d80499116 0x1201dcab5000b 0x35c01d80f5141a 0x274021886c813b)))))))) (q (q (q (q (q (q (w 0x2e201dc02f0076 0x24142e88153086a 0x220c2558ad31176 0xc2c01a8861005a) (w 0x19dc443848b04d6 0x10a4030404385ce 0x2214021882705ce 0x12401d80d7000a)) (q (w 0x15426940058076 0x2ad401dc0d7000a 0xec506885e8087 0x10c00480d701ea) (w 0xbb42b88199000a 0x1cba01dc0050086 0x2b640e980fb1602 0x19dc64f864f0622))) (q (q (w 0x13b4443804385ce 0x21c417383e91792 0x1402a888d0cee 0x221453c80d70076) (w 0x35c0028055111a 0x78c08140618076 0x187433e8b8b0e52 0x251c73080950c36)) (q (w 0x327c32785e511a2 0x6240a68061110e 0xc2c022888504d6 0x21c406b8055111a) (w 0x2912022c0050076 0x187412581ed1822 0x3a5c25c88d1076a 0x193c18889010f56)))) (q (q (q (w 0x1144438871193e 0x221403085e51cc2 0x1402a803b111a 0x6640b6404581ae) (w 0x1401d8881008a 0x1ed401a811e800b 0x22ac245813b0036 0x1400a84a9022a)) (q (w 0x10c45d401b81ae 0x2ef452f840d0622 0x604001403585ce 0x1401dc4a9004a) (w 0x12a402d80028087 0x10c0618045800a 0xd200dc01b000a 0x11440f640358cee))) (q (q (w 0x398428a83b50a86 0x240474b87ab0972 0xc4428481310bca 0x20a425480250006) (w 0x10e0228833000a 0x10c09d81630229 0xec021c0050952 0x87c0aa403b800a)) (q (w 0x4543f480c905ce 0xc021803b10fe 0x1400a84a90036 0x6c07582fc8037) (w 0xe00284a90006 0x14254819f0275 0x452001c0030036 0x1a0a002c8b1014e))))) (q (q (q (q (w 0x15a424b876703aa 0x11c5ab84750032 0x21cc3b686ff03c6 0xb7c01e8e2b0e52) (w 0xc2c12481830e76 0x5344cc8d7f072e 0x20a409d889304d6 0xc32784a9193e)) (q (w 0x1e940978c2e8033 0xc00c83110d26 0x4842494019826e 0x74c30e839b0666) (w 0x1b2c36385230a36 0x1ce437982250ea2 0x6cc0dc8b1900c6 0xb9416f8331051e))) (q (q (w 0xc0358c9f0c9e 0x6e06580c90622 0xc4d48c8f022d 0x3941f6801f000a) (w 0x193c07c8c4b01a6 0x542548003193e 0xf6a002c0190262 0x7e09881050296)) (q (w 0x7ac211862f0151 0x138c00b84bf03ca 0x4c6758dc700a2 0x44c088801f010a) (w 0x27a009c509195a 0x1f6c1c186df0552 0x1e142a585151446 0x272423084b50a0e)))) (q (q (q (w 0xa9c00a807500e6 0x3ac09880f702ee 0x5e00c80050ce6 0x2afc00f874b0a3d) (w 0xc4434987ad01be 0x3dc33981770006 0xb9c16e813101d6 0x5dc00182dd0026)) (q (w 0x4c407580f70ce6 0xc00280170c76 0x37840b240138032 0x108c5118173079a) (w 0xc03a840f0122 0x3dc02f86730952 0x29200bc13101d6 0x4b400b809908ae))) (q (q (w 0x7c54a80870f5e 0x47c2848cad0226 0x5400182dd05ce 0x3dc02f867302ee) (w 0x5e254813101d6 0xc34b878f0f5d 0x4c0758017002a 0x29a201dc019000a)) (q (w 0x7c01c83c30d5e 0x147c046880d0706 0x1d2c3c283db1446 0x1efc74f80df00da) (w 0xec04c878f0f5e 0x542548003002e 0x17c3398177054e 0x4c400280eb01ee)))))) (w 0x2c0130032 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17614339965353339842755797790524514337),(1,434216),(2,1761333),(3,2089172),(4,712789),(6,990911778010693765),(7,557139516457749766244853538961),(8,1108003718585311284),(10,2089175),(13,2576078971042886395443482760323093),(14,522473086676082733),(16,125906028175412),(18,8523702358),(20,118211795853364),(21,1835095),(22,15369674953),(23,16980287575),(24,11074273426),(25,4649142504361413763113),(26,572025879266762798),(27,5132036479801309560133411154599969),(31,97318322954281),(36,117662039375958),(37,1135024217575620708),(38,10133889062),(41,15436054630),(43,125908443381812),(44,1040453574143418518),(46,117106377793589),(52,2576175538225186111841110736715820),(53,7181353014),(55,8043685736430227832977),(56,9195020328),(59,990887586271690804),(60,9195003944),(61,12483674284),(62,8052379083746471807875246555832326),(63,9731907624),(65,15369773269),(68,12685000756),(69,2576173059927034513896972019400745),(71,139100905914420),(75,56629748228103),(76,109959619199048),(77,9076766473647597699204),(80,1040453574142902404),(81,1031427681042202664),(83,35062759775835688024743940),(85,9372081014205542219836),(86,123709689569425),(87,1148557009576796334),(90,8523427206779434082451),(91,116008544256145),(93,990909025003536436),(95,16376406229),(96,68723168157737),(98,123707340284036),(99,9371891850381238648979),(102,1148541615004549206),(103,1416266120433564436575222092938539701480292372),(104,5903205829057104355337),(106,8389042193),(108,38387674872304820753514532),(110,1108003719121780868),(118,17046528086),(119,968374534258720808),(121,119860794826897),(130,8302025743298712567953),(132,16912449588),(135,37480611536681379645956162),(138,100064014549046),(140,126452293746774),(141,1013432526134952140),(145,70126220901794977823129734),(146,17613751703668870946134825588492484612),(147,12281348129),(148,963886877013344311),(153,1153045214430683281),(156,8191322712472826601513),(157,15033417814),(158,8456593494),(159,12684615712),(161,68725181620297),(162,1139528366891368520),(163,117659959001142),(165,120960037912721),(166,69822679785517),(171,37782732284089650062524469),(173,16912310325),(174,1013431976244936849),(175,95118829191208),(179,125905154768936),(180,9335115477818054836264),(182,117661972889672),(183,14363033726),(184,69825900961833),(188,14228111444),(191,139103657705574),(195,9371986446867557441737),(201,100617059360808),(202,96218475716648),(203,127005338427432),(206,1135034115058729000),(208,9076838540037728886919),(212,70126183859667699789512744),(213,1835222),(215,16376357077),(221,77379554490038381133307937),(222,1098981675722113076),(225,1099006411377377320),(227,792724804889280552),(230,1044926384022028328),(232,1044931881580167208),(233,15053115179580162408514),(239,37480611392548597437677612),(241,14647097636781151133702),(243,15101255863),(247,1098978922781376553),(248,68723637919785),(252,5369208877),(253,10804977712),(255,522478033471684653),(264,116010758881332),(269,38388006981258741489000514),(278,932355636938809477),(279,824256050333138984),(295,14905446623357677412390),(296,139103053611080),(300,1040453574143418566),(321,80273543839784),(333,12617809972),(335,16845865012),(342,117112150016204),(351,127008023134343),(354,117661972430864),(355,33539064520726),(357,7248355345),(358,127008962437172),(380,16980090932),(386,8707894651364685422644),(387,134151425646644),(391,1108003718115483700),(393,16979886132),(394,959335446885081129),(405,968356391780409406),(407,959366782899519542),(414,1491011),(422,128108608659496),(430,9371977436918852427878),(435,779210706599944244),(438,959379433189539985),(441,125909182619853),(447,1026932878649892996),(448,1026937276964839556),(458,287234129043011769866463117318),(463,7181492262),(470,9408879933364500881543),(480,127008492937348),(485,69827377463351),(489,118208238592135),(490,7382482989),(493,14631420108),(494,38388006958742391747002426),(500,69827377463343),(502,9798992004),(509,1144053409075879989),(512,454905897119252521),(519,110511657238674),(521,128108608430120),(527,128108541313065),(537,69824827482185),(541,117110606323764),(547,2535563671855448907461402672087084),(582,14430052512),(594,62871743399174749520183429),(597,69827377856572),(604,4161183789),(605,122060220711062),(618,139652339761278),(623,76775866352537745550262422),(626,69825901027369),(636,1031442526463107124),(642,15100682373),(645,139103053717710),(646,7932671965476793278505),(654,69827377799260),(658,103363018915880),(667,9372053992063055872052),(669,126458200227942),(670,959376681658122280),(671,123709353959557),(680,123709756710964),(682,572013784102264905),(685,15033426007),(686,9297839136966555172918),(690,139653010940109),(693,123154966437936),(707,139103523487844),(711,73753035317191151981953178),(734,1842040974185308206),(735,74355948493304302285168775),(796,16577232948),(816,16980549684),(818,16443547700),(819,16443416628),(841,4161085457),(843,13490110609),(849,123708548235409),(883,22542404427784),(886,6936430685860395515956),(888,1823994134176776196),(890,968374536339898420),(916,1783483730447679532),(925,4279923881266553200681),(928,100615448461398),(938,120960709206068),(939,14610298737421724516418),(956,954863736451006548),(965,963850593599782998),(969,1153060604707446836),(971,15101305038),(987,563005484463366196),(988,69827176546359),(1005,127008023060627),(1006,56628540153892),(1007,69826370789398),(1008,68726255427661),(1029,134155519828115),(1032,117111814430853),(1037,968387732828618887),(1059,68727664967725),(1061,123709488275508),(1066,9445746393866841620625),(1067,3691323409),(1103,1040449725718405255),(1106,120960574963764),(1107,16980041780),(1117,69827377741886),(1118,69827377741879),(1124,108313439240333),(1126,118211795779636),(1130,990911775527551116),(1131,67624126308374),(1132,69825297047574),(1148,125906027847732),(1149,4686036005156035575874),(1150,30240126828564),(1153,122060220711091),(1154,69827377872958),(1158,69827176415287),(1161,9335178535359059820653),(1164,16979746868),(1171,118207835955252),(1181,15100723336),(1186,522464290582978580),(1187,69825901346878),(1193,8523538487),(1194,125906363392052),(1197,110511657238673),(1198,117661972742198),(1206,76170444090417765539774517),(1208,8523218976),(1210,32039670540121858879045636),(1214,1153045206041075745),(1227,69827377856604),(1228,69822679785510),(1231,1026920778988101686),(1244,1099004208059064337),(1253,55528894308390),(1255,990895282853126277),(1270,114358941237381),(1271,16980287698),(1274,995364245313847404),(1281,8117526714682196795433),(1291,5838921778),(1298,15101239492),(1313,68723033874473),(1323,40136738152465),(1327,69827377725500),(1329,1031444175731146949),(1335,16913170549),(1337,1035944471051493460),(1365,172884213936297819861400088050945768218668),(1369,9335151509363249086587),(1370,8523849815),(1384,69824827285557),(1397,17047142463),(1402,16913301621),(1407,140752589652063),(1423,69822679760918),(1427,4026867744),(1433,9298059801249372774417),(1444,9372081020260373356704),(1446,995359295028215828),(1450,59380406452260),(1459,56631425884201),(1462,1071983720276877513),(1464,1040453574143393993),(1468,1013431976714641553),(1483,8523595835),(1535,1108007568822427783),(1544,558498586837925936),(1573,1310855),(1596,120958896709765),(1599,1144032512986611838),(1606,8523218961),(1615,67),(1616,8560329695528098078856),(1617,8523669591),(1629,34087612186641),(1640,16980304085),(1645,450577),(1647,118210990178439),(1648,69827377815614),(1665,1843350),(1679,15100723209),(1696,14429716627),(1717,74357719596934552620417159),(1727,571987392802971689),(1731,1153045214430617760),(1747,628947897160025248592247275670),(1763,122060220399751),(1783,463901001410486280),(1785,1843336),(1793,11208491143),(1840,8523726907),(1848,4161241129),(1871,10067517573),(1887,234199826416320516),(1890,7248412713),(1897,234198726703366148)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x112440d8b6d0701 0x227c05084df0aca 0xe8c337800b01d2 0x4e28a8b708017) (w 0x12200bc11b0781 0x51c1358005142e 0x3040014019800a 0x20c415401f8032)) (q (w 0x140d5801f062a 0x29a00cc0190006 0x1ca40f188fd029e 0xc2c0c1873b05be) (w 0x221c438814d1332 0x1c26a8d7f193e 0x193c002801912ba 0x13544ae8ad10006))) (q (q (w 0x6600c8005000e 0x2ba00fc0050355 0xb04646888d0646 0x2dc49d87a3009e) (w 0x18dc322874107da 0x202c4f781af001a 0x197c00c8131144a 0x974438888b0a02)) (q (w 0x3600f8003000a 0x6c01b8ab3019d 0x31e43a086a302da 0x12e416282dd05be) (w 0xc4464689711ce2 0x221c00c82a7193e 0x1424001825d02de 0x197400f800d0916)))) (q (q (q (w 0x5b200dc0051116 0x30445bc875700fa 0xb1428a85230a36 0x327c1888c8d01b2) (w 0x104200850902de 0x272c12e81510372 0xc32780050916 0x222c443801b0b0e)) (q (w 0x3600f800d000a 0x6e1b7822d1021 0xeb4083841f0b1d 0x361c4b686df03ca) (w 0x1904156878b016e 0x128440581af0e82 0xb4331837306f2 0x2894281805d1106))) (q (q (w 0x4c4006868f0006 0xde0028019003e 0x1c26a83e90069 0x1444382e7006e) (w 0x6c2ae400d801a 0xa9c04080f701c6 0x6bc531401b825e 0x347c37340358cc6)) (q (w 0x12c29f8151018a 0x3401780190006 0x3401780031666 0x3a01bca25069e) (w 0xdfa007c50308be 0x280c16e836d139e 0x6c00780351142 0x289428180370f5a))))) (q (q (q (q (w 0xc00c801f0262 0xfb2007c00d005e 0x354007401b80da 0x19142df893a806b) (w 0x128406283ed0c6e 0x289433183791016 0x31449d40378a06 0x201cc53f0102)) (q (w 0x641538c9f02ae 0xb9c59381f11486 0xe4432800d0006 0x6401b80350f4e) (w 0x7c18a802f02b6 0x3c00681f105fe 0x323443f40018006 0x340048001000e))) (q (q (w 0x1292007c00304ba 0x39c3bc85a11942 0x20465186a302fe 0x4c400782c508ce) (w 0x514003887f0032 0x24000887d000a 0x7fa007c01f001a 0x29cc2aa808b0c46)) (q (w 0x3c1fd84330a76 0x193c0028c9f0aae 0x21f4003887f0006 0x1600680090002) (w 0x327c290831101b1 0x544003887f0c9e 0x34004800510ea 0x21fc55a80030002)))) (q (q (q (w 0x340048001000e 0xe185850c8003 0x59c29e86390135 0x427c847d005a) (w 0xafc1d480dc800b 0x3344084400d8cde 0x3ac29b400f8002 0x42401780568033)) (q (w 0x422007c001001e 0x34c195401f8002 0xbe2f2830b0fbe 0xf6c1f684d717fd) (w 0x1d5427c8639060e 0x402b4005800a 0x59c3328004806b 0x1600080290002))) (q (q (w 0x2242014c953006a 0x22ec28a81391096 0x298a01bc0010616 0xafc1f680b5001a) (w 0x427c88cd08fa 0xde0078037001b 0xf6c09885031691 0xdc440855106e6)) (q (w 0xa4360800f0d1e 0x6aa014c9530002 0x2152002c0050106 0x5436f87af026a) (w 0x211c5b38124806f 0x187c311827104e6 0x37bc01181fb01a2 0x974324813d0fba)))))) (q (q (q (q (q (w 0xc146b580ba8047 0x6dc2e1850302f6 0xb404c80670596 0xf6c2f9855304ba) (w 0x2234334855106e6 0x57201cc001001a 0x33401c87a3015a 0x8c08c800d111a)) (q (w 0x26409d855106e6 0x36000800f005a 0x3c153833d0065 0x360148005001a) (w 0x6600086730031 0x212c01a80151052 0x560068001006a 0x68441640238056))) (q (q (w 0x23241e180770716 0xd3c07b80b700be 0xa600086410c6e 0x145404980ad0a85) (w 0xa406984af11aa 0x2ec322846f0042 0x140c4058379114a 0xf6c3328131144a)) (q (w 0x8c000855106e6 0x540068557065e 0x199400081ee801b 0x340028001001e) (w 0xfb403c81a8800b 0x23c0de807a801b 0x7440e68793032a 0x23a007c00100e2)))) (q (q (q (w 0x1e429281cd032e 0xc1c00783ed001a 0x414d400f8002 0x40188312802b) (w 0x8e00086608043 0x1992014c0010ccd 0x417c402d8002 0xce00080888063)) (q (w 0x1bb201cc001011d 0x40ef403b8002 0x1060008926807b 0x3b4a021c0010ea9) (w 0x44aa40458002 0x1260008ebe808f 0xc4a025c001114d 0x448c404f8002))) (q (q (w 0x156000884a80a3 0x1bd202bc0010599 0x4108405b8002 0x18600087b680bb) (w 0xd9a033c00102cd 0x414f406d8002 0x1d6000812680e7 0xc3a03bc00102bd)) (q (w 0x4183407d8002 0x20e00081c28103 0x10ea042c0010145 0x429240878002) (w 0x22e00080ee8113 0x672046c00111f1 0x4008408f8002 0x4600480348003))))) (q (q (q (q (w 0x1eba001c0030275 0x246072869710ae 0x6e07b8e9f0035 0xaac1ab80271289) (w 0x93c18480970de2 0x17c05881b7036a 0x1341cf80f70036 0x1abc00a401b830a)) (q (w 0x19c0b4834d001e 0x52c00b400f805a 0x1b2200bc10518f2 0x13a013c67d098e) (w 0xc1ae405f80ce 0xb1a001c4a910c6 0xf2049cb97023a 0x6dc0dc817d03fa))) (q (q (w 0x1ae40248b4c812b 0x193433a861d11ae 0x9cc02240498062 0x304408e8395163e) (w 0x1243dc890d0bd6 0x24c04a806300ca 0x39c412e8339003e 0x224c016830b0c9a)) (q (w 0xcf436080030dc2 0x7c02f800510e6 0x16f40a181d28007 0x2db41e588bd10c6) (w 0x241444885e30bda 0xcf4185800319c2 0x6ac449800510e6 0x11601780528007)))) (q (q (q (w 0xfb2024c01f001e 0x12ec48180e9011a 0x145430d85830706 0x14e2f289470d8e) (w 0x19c1e582dd0029 0x5c3cf40498092 0xb740958cdb04a2 0x1b040c38e710672)) (q (w 0x12412e830b0006 0x1e84284801680c7 0x124c013810e811b 0x7e422a83bf12ea) (w 0x19342f685eb007a 0x1f7c08e86ca804f 0x9c04640958616 0x6cc0dc818300ca))) (q (q (w 0x2542f6803d03fa 0x3b416e812b0126 0x1473883390d26 0xc25486c1067a) (w 0x18c024825d0616 0x74a013c045003e 0x16f40dd8ec50b96 0x17b428a8e710672)) (q (w 0x241436f88bb0b6a 0x1a3c00186c1067a 0x9c024825d0616 0x15141ee89f48007) (w 0x241445e85150a36 0x4a2013c30b0cee 0xe0018011000a 0x32022c0071119))))))) (q (q (q (q (q (q (w 0x4c46f98c4b0106 0xb4040805f011e 0x24001813b00ce 0x36002800302f2) (w 0x103a015c02b0275 0x61402681310122 0x1c04c81870232 0x12600680050006)) (q (w 0xda00bc135002d 0x1b7a01bc7970a12 0xdc09980170062 0x4d4326801b1156) (w 0x1c4dc801b8f5e 0xc0bc833d005a 0xac0068049000a 0x14001816f0006))) (q (q (w 0x1400181790012 0x36007808e8007 0x344168aeb00a5 0x19c0408007022a) (w 0xc2548005005a 0xf540b8803c801b 0x17941888ce11ce2 0x2152007c5e51cc2)) (q (w 0x5c3cb85090dbe 0x39c416e800f105a 0x25c4646812b0f32 0xc4412e8829105e) (w 0x1c001800d106a 0x14001895d000a 0x11c04083ec8007 0x360018067005a)))) (q (q (q (w 0x44007c0030116 0x1c411781c68023 0x14023800d0ef2 0xe4001819300ce) (w 0x86a006c003010a 0x20ec43c817914de 0x15c43b800f10e2 0x14006887d0006)) (q (w 0x1d44b8400d8022 0x2007c25d0006 0x19cc03a833905fe 0xe006825d0006) (w 0x16002800902f1 0xd2006c00f0019 0xe0068003000a 0x11f43378da700b1))) (q (q (w 0x145412c40058086 0x142c06983a911b2 0x1474448801f000a 0x1b0402184e9005e) (w 0x21cc4408003111e 0x1b0400c40059052 0x21a002c873000a 0x2202006c075027e)) (q (w 0x244c5aa4005800a 0xec039814909d2 0x3e0118031009e 0xc00f888f06aa) (w 0x1bc01f89ec8023 0x1f6c07983ed00da 0x74200bccdf12b6 0x2c20982410246))))) (q (q (q (q (w 0xbc095889112e2 0x1e9403f86c1091a 0x3c00f400b99b6 0x2c431806106aa) (w 0x2362005c003111e 0x5c06984830026 0x1f84555400f8d2e 0xd54008801d0b8a)) (q (w 0x2542f5800f10c6 0x39c4447856b0126 0xce409584e51122 0xc326830b04ba) (w 0xcf401288290016 0x1dc03d4005800a 0xfb4020801505ae 0x404580330112))) (q (q (w 0xfb2005c67300fa 0x3a7c02e83d3018e 0x1f400080eb025e 0xce412d87a50ce6) (w 0x19cc00082ff0016 0x6ac360800500ea 0xa405f40058ab6 0x3e02a88268017)) (q (w 0xfb2008c1310041 0x350414140139c06 0x560988df31b8e 0x7c02880110009) (w 0xce409580268023 0x25f419b401784ba 0x6600288bb14be 0x265c45d84e915fd)))) (q (q (q (w 0x1200ec8830b8a 0xb8428a8017002a 0x327c57a80191176 0xc002830b0d1e) (w 0x74360868f0dbe 0x1a3c36f80050616 0x5600186c10022 0xb8417484471049)) (q (w 0x12ac00785ed0bd6 0x1ac4cf899711f6 0xc0088c9f000a 0x56025800f802a) (w 0x1a2002c1e70009 0x265c47d82e105d2 0x342e288710156 0x1ac64f86c11106))) (q (q (w 0x5400f800f054e 0x1600780050006 0x160028ab50021 0x37cc681807918fd) (w 0x4ec0058007008a 0x2fc015400b800a 0x24006c1790052 0xaa005c0050016)) (q (w 0x14006400f800a 0xfb2008c48b001b 0x24401b8cdf18f2 0x39c43d7813105ba) (w 0x11404c8aeb19b6 0x2c0028009022a 0x6a00ac011001a 0x45400a835514ae)))))) (q (q (w 0x228c004804510b6 0x44006800b000a 0x350400940038006 0x32ec3d781350a0a) (w 0x3ac000805b05fe 0x11400180750ce6 0x2c002800f0012 0x44003800d0022)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  intro h15 h28 h32 h44 h48 h52 h56 h59 h60 h64 h74 h76 h78 h92 h108 h120 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4032,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1085 21),(R u37 Z1906 37),Z2858⟩,⟨⟨(R u76 Z185 76),(R Z4124 u48 48),(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1277 121),(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨(R (R Z643 u5 5) u14 14),(R u32 Z1554 32),Z2367,Z3390⟩,⟨Z943,Z1763,Z2613,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4052,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u101 Z1939 101),(R u57 Z2926 57)⟩,⟨⟨Z371,Z4146,Z371,Z371⟩,(R (R Z1338 u74 74) u92 92),(R (R Z2166 u74 74) u108 108),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 Z736 15),Z1592,(R u15 Z2401 15),Z3505⟩,⟨Z981,Z1798,Z2676,Z3907⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u101 Z1988 101),(R u121 Z2942 121)⟩,⟨(R u65 Z447 65),Z1393,(R Z2221 u108 108),Z3211⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1672 1) 37),(R Z2482 u108 108),Z3635⟩,⟨Z1025,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3992⟩⟩,⟨⟨⟨Z148,Z4104,Z148,Z148⟩,(R u56 (R u32 Z1202 32) 56),Z2048,(R u121 Z2979 121)⟩,⟨Z532,(R u32 Z1504 32),(R u101 Z2316 101),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z921,Z1734,(R (R Z2562 u52 52) u178 178),Z3690⟩,⟨(R u85 Z1060 85),(R u37 Z1876 37),(R Z2803 u120 120),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4037,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u56 Z2875 56)⟩,⟨⟨(R u78 Z284 78),Z4128,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1293,Z2112,(R u121 Z3138 121)⟩,⟨(R u78 Z700 78),(R u32 (R u15 Z1559 15) 32),(R u78 Z2371 78),Z3418⟩,⟨Z954,Z1772,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u37 Z1959 37),(R u121 Z2930 121)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,Z1353,Z2170,Z3188⟩,⟨(R (R u15 Z749 15) u143 143),(R (R Z1603 u79 79) u96 96),Z2411,Z3521⟩,⟨Z988,Z1808,(R (R Z2694 u120 120) u124 124),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1190 32),(R u101 Z1998 101),(R u60 (R u57 Z2947 57) 60)⟩,⟨Z469,(R u21 Z1455 21),(R u37 Z2281 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z883,(R u101 (R u65 Z1698 65) 101),(R Z2486 u108 108),Z3644⟩,⟨(R Z1037 u92 92),Z1845,(R u56 Z2766 56),Z3996⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4108,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1235,(R Z2058 u120 120),(R u121 Z3036 121)⟩,⟨(R u76 Z547 76),(R u32 Z1515 32),Z2329,Z3319⟩,⟨Z925,Z1750,Z2571,Z3746⟩,⟨(R u85 Z1065 85),(R u37 (R Z1888 u5 5) 37),(R u56 Z2813 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4041 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1110 85),(R u37 Z1915 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z293 78),(R Z4134 u48 48),(R u78 Z293 78),(R u78 Z293 78)⟩,(R (R Z1309 u28 28) u154 154),Z2135,Z3166⟩,⟨(R u78 (R Z720 u74 74) 78),(R u32 (R u15 Z1563 15) 32),(R u78 Z2375 78),Z3489⟩,⟨Z962,Z1782,Z2630,Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R u121 Z2934 121)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3200⟩,⟨(R u78 (R u76 Z816 76) 78),(R u32 Z1620 32),Z2420,Z3559⟩,⟨Z1001,Z1813,Z2700,Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4092,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,Z2011,(R u57 Z2951 57)⟩,⟨(R (R Z482 u12 12) u14 14),(R Z1470 u157 157),(R u37 Z2290 37),Z3258⟩,⟨Z898,Z1723,Z2511,Z3651⟩,⟨(R Z1041 u92 92),Z1856,Z2770,(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4114,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1248 57),(R u57 Z2067 57),(R u121 Z3040 121)⟩,⟨(R Z564 u79 79),Z1533,(R (R Z2353 u14 14) u48 48),Z3325⟩,⟨Z929,Z1754,Z2588,Z3756⟩,⟨(R u85 Z1073 85),(R u101 Z1892 101),Z2832,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u101 Z1935 101),(R u57 Z2918 57)⟩,⟨⟨Z333,(R Z4140 u48 48),Z333,Z333⟩,(R (R Z1314 u28 28) u154 154),(R (R Z2143 u44 44) u170 170),Z3178⟩,⟨(R u15 Z728 15),(R u15 Z1570 15),(R u15 Z2395 15),Z3496⟩,⟨Z970,Z1788,Z2643,Z3902⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4080,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1168 85),(R Z1983 u167 167),(R u121 Z2938 121)⟩,⟨(R u1 Z415 1),(R Z1389 u92 92),(R Z2217 u108 108),Z3207⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2464,Z3603⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1819,(R u37 (R u21 Z2720 21) 37),Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u56 Z1198 56),(R Z2033 u48 48),(R u57 Z2955 57)⟩,⟨Z528,(R u85 Z1490 85),(R u101 Z2307 101),Z3262⟩,⟨Z904,Z1728,Z2547,Z3666⟩,⟨(R u21 Z1050 21),(R Z1868 u108 108),Z2797,Z4004⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4118,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1265 121),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R u78 Z1545 78),Z2361,Z3352⟩,⟨Z934,Z1758,Z2592,Z3774⟩,⟨(R u21 Z1078 21),(R u101 Z1898 101),Z2852,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4033,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1102 u150 150),(R u37 Z1907 37),(R u56 Z2862 56)⟩,⟨⟨(R u76 Z187 76),Z4125,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u121 Z1280 121),(R u121 Z2102 121),Z3129⟩,⟨(R u78 Z650 78),(R u32 (R u15 Z1556 15) 32),(R u78 Z2368 78),Z3412⟩,⟨Z944,Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1141 21),(R u101 Z1941 101),(R u57 Z2927 57)⟩,⟨⟨(R Z377 u136 136),Z4147,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1339 u74 74),(R (R Z2167 u74 74) u108 108),(R Z3183 u190 190)⟩,⟨(R u15 Z743 15),Z1597,(R u15 Z2402 15),Z3506⟩,⟨Z982,Z1799,Z2677,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4085 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1187 32),(R u101 Z1995 101),(R u121 Z2943 121)⟩,⟨(R u65 Z449 65),Z1447,Z2222,Z3231⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1677 1) 37),(R Z2483 u108 108),Z3637⟩,⟨Z1031,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2753,Z3993⟩⟩,⟨⟨⟨Z151,(R Z4105 u48 48),Z151,Z151⟩,Z1214,Z2050,(R u121 Z2980 121)⟩,⟨(R u76 Z541 76),Z1507,(R u101 Z2317 101),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z922,Z1735,(R (R Z2563 u52 52) u178 178),Z3691⟩,⟨(R u85 Z1061 85),(R u37 Z1879 37),Z2806,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4038,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z287 78),Z4131,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1294,Z2117,(R u121 Z3143 121)⟩,⟨(R u78 Z705 78),(R u32 Z1560 32),Z2372,Z3420⟩,⟨Z956,Z1773,Z2625,Z3866⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4057,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1154 u151 151),(R u37 Z1960 37),(R u121 Z2931 121)⟩,⟨⟨Z403,Z4153,Z403,Z403⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2188,Z3195⟩,⟨Z777,(R u32 Z1608 32),Z2413,Z3522⟩,⟨Z989,Z1809,(R (R Z2695 u120 120) u124 124),Z3913⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u56 (R u32 Z1191 32) 56),(R u101 Z1999 101),(R u60 (R u57 Z2948 57) 60)⟩,⟨Z479,(R u21 Z1456 21),(R u37 Z2284 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z894,(R u101 (R u65 Z1703 65) 101),(R Z2487 u108 108),Z3645⟩,⟨Z1038,Z1847,(R u56 Z2767 56),Z3997⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4109,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1239 57),(R Z2060 u120 120),(R u121 Z3037 121)⟩,⟨(R u76 Z548 76),Z1518,Z2335,Z3321⟩,⟨Z926,Z1751,Z2579,Z3747⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R u56 Z2814 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1111 85),(R u101 Z1932 101),(R u57 Z2915 57)⟩,⟨⟨(R Z296 u69 69),(R Z4135 u48 48),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1310 u28 28) u154 154),(R (R Z2138 u44 44) u170 170),Z3167⟩,⟨(R u78 (R Z723 u74 74) 78),(R u15 Z1565 15),Z2376,Z3491⟩,⟨Z967,Z1784,Z2639,Z3899⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1159 85),(R u37 Z1971 37),(R u121 Z2935 121)⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1381,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3204⟩,⟨(R u78 Z818 78),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2425,Z3560⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1814,(R u37 (R u21 Z2710 21) 37),Z3982⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u56 Z1195 56),(R u56 Z2017 56),(R u57 Z2952 57)⟩,⟨Z512,(R u85 Z1475 85),(R u37 Z2291 37),Z3259⟩,⟨Z899,Z1724,(R u121 Z2516 121),Z3661⟩,⟨(R u21 Z1044 21),(R Z1865 u108 108),Z2771,Z4001⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4115 u48 48),(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1251 57),(R u57 Z2070 57),(R u121 Z3041 121)⟩,⟨(R u76 Z596 76),(R u78 Z1536 78),Z2356,Z3327⟩,⟨Z930,Z1755,Z2589,Z3765⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2849,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4048,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1130 21),(R u101 Z1936 101),(R u57 Z2923 57)⟩,⟨⟨Z336,Z4141,Z336,Z336⟩,(R (R Z1335 u74 74) u92 92),Z2148,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u15 Z730 15),Z1571,(R u15 Z2398 15),Z3500⟩,⟨Z971,Z1791,Z2644,Z3904⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4081,(R Z87 u74 74),(R Z87 u74 74)⟩,(R u85 Z1169 85),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨(R u1 Z420 1),(R Z1390 u92 92),(R Z2218 u108 108),Z3208⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2465,Z3613⟩,⟨Z1018,Z1822,(R u101 (R u85 Z2736 85) 101),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1199 32),Z2042,(R u57 Z2956 57)⟩,⟨(R u15 Z529 15),(R u85 Z1493 85),(R u101 Z2310 101),Z3263⟩,⟨Z906,Z1729,Z2548,Z3668⟩,⟨(R u21 Z1052 21),(R Z1869 u108 108),Z2798,Z4006⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4119,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1268 121),Z2086,(R u57 Z3112 57)⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R u78 Z1546 78),(R u78 Z2362 78),Z3353⟩,⟨Z936,Z1759,Z2593,Z3810⟩,⟨(R u21 Z1080 21),(R u101 Z1901 101),(R Z2853 u120 120),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4034,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R u56 Z2863 56)⟩,⟨⟨Z190,Z4126,Z190,Z190⟩,Z1282,(R u121 Z2106 121),(R u121 Z3132 121)⟩,⟨(R u78 Z651 78),(R u32 Z1557 32),Z2369,Z3415⟩,⟨Z945,Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1142 21),Z1957,(R u57 Z2928 57)⟩,⟨⟨(R Z379 u136 136),Z4148,(R Z379 u136 136),(R Z379 u136 136)⟩,(R (R Z1340 u74 74) u92 92),(R Z2168 u74 74),(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R u15 Z745 15) u143 143),(R (R Z1600 u79 79) u96 96),(R Z2403 u48 48),Z3517⟩,⟨Z983,Z1800,Z2683,(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4086 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R u101 Z1996 101),(R u121 Z2944 121)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1678 1) 37),(R Z2484 u108 108),Z3639⟩,⟨Z1034,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2764 56),Z3994⟩⟩,⟨⟨⟨Z157,Z4106,Z157,Z157⟩,Z1220,Z2052,(R u121 Z2981 121)⟩,⟨(R u76 Z542 76),(R u32 Z1511 32),(R u101 Z2320 101),Z3317⟩,⟨Z923,Z1737,(R (R Z2565 u52 52) u178 178),Z3703⟩,⟨(R u85 Z1062 85),(R u37 Z1880 37),(R u56 Z2811 56),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z288 78),Z4132,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1296,Z2122,(R u121 Z3144 121)⟩,⟨(R u78 (R Z718 u74 74) 78),(R u32 (R u15 Z1561 15) 32),(R u78 Z2373 78),Z3447⟩,⟨Z957,Z1774,Z2626,Z3868⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4058,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1156 85),(R u37 Z1961 37),(R u121 Z2932 121)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3198⟩,⟨(R u32 (R u15 Z785 15) 32),(R u32 Z1609 32),Z2414,Z3524⟩,⟨Z990,Z1810,(R (R Z2698 u120 120) u124 124),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1192 56),(R u101 Z2000 101),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R (R Z480 u12 12) u14 14),(R u21 Z1458 21),(R u37 Z2285 37),Z3247⟩,⟨Z896,(R u101 (R u65 Z1704 65) 101),Z2488,Z3647⟩,⟨(R Z1039 u92 92),Z1848,(R u56 Z2768 56),Z3998⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4112,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 Z1242 57),(R Z2061 u120 120),(R u121 Z3038 121)⟩,⟨Z554,(R Z1525 u14 14),Z2346,Z3322⟩,⟨Z927,Z1752,Z2583,Z3749⟩,⟨(R u85 Z1068 85),(R u101 Z1890 101),(R u56 Z2815 56),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1112 85),(R u101 Z1933 101),(R u57 Z2916 57)⟩,⟨⟨(R u15 Z305 15),(R Z4136 u48 48),(R u15 Z305 15),(R u15 Z305 15)⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2140 u44 44) u170 170),Z3168⟩,⟨(R u15 Z725 15),Z1566,Z2382,Z3493⟩,⟨Z968,Z1785,Z2641,Z3900⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4064,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1166 85),(R u37 Z1972 37),(R u121 Z2936 121)⟩,⟨⟨(R u1 Z411 1),Z4167,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1384,Z2207,Z3205⟩,⟨(R u76 Z821 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2430 u79 79),Z3599⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1817,(R u37 (R u21 Z2716 21) 37),Z3983⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),(R u56 Z2023 56),(R u57 Z2953 57)⟩,⟨(R u15 Z524 15),(R u85 Z1481 85),(R Z2299 u173 173),Z3260⟩,⟨Z901,Z1726,Z2537,Z3663⟩,⟨(R u21 Z1046 21),(R Z1866 u108 108),Z2778,Z4002⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4116,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u57 Z1254 57),(R u57 Z2074 57),Z3105⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R u78 Z1543 78),Z2358,Z3328⟩,⟨Z932,Z1756,Z2590,Z3769⟩,⟨Z1076,(R u101 Z1895 101),Z2850,Z4024⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4049,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1131 21),(R u101 Z1937 101),(R u57 Z2924 57)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4142,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R Z1336 u92 92),(R Z2164 u108 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R u15 Z731 15),(R u15 Z1572 15),Z2399,Z3501⟩,⟨Z972,Z1796,Z2645,Z3905⟩⟩,⟨⟨⟨Z88,Z4082,Z88,Z88⟩,(R u85 Z1170 85),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨(R u65 Z443 65),(R Z1391 u92 92),(R Z2219 u108 108),Z3209⟩,⟨(R u21 (R u1 Z847 1) 21),Z1659,Z2475,Z3632⟩,⟨Z1019,Z1825,(R u101 (R u85 Z2742 85) 101),Z3990⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R u56 (R u32 Z1200 32) 56),Z2044,(R u121 Z2977 121)⟩,⟨(R u15 Z530 15),Z1500,(R u101 Z2311 101),Z3293⟩,⟨Z908,Z1730,Z2551,Z3670⟩,⟨(R u21 Z1057 21),(R Z1870 u108 108),Z2799,Z4007⟩⟩,⟨⟨⟨Z183,Z4122,Z183,Z183⟩,(R u121 Z1271 121),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1548 u96 96),(R u78 Z2365 78),Z3359⟩,⟨Z941,Z1760,Z2594,Z3816⟩,⟨(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R Z2855 u120 120),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4036,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u37 Z1910 37),(R u56 Z2869 56)⟩,⟨⟨Z247,Z4127,Z247,Z247⟩,Z1288,(R u121 Z2109 121),(R u121 Z3137 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u32 Z1558 32),(R u78 Z2370 78),Z3417⟩,⟨Z946,Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4055,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1143 21),Z1958,(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1341,(R (R Z2169 u74 74) u108 108),Z3186⟩,⟨(R (R u15 Z748 15) u143 143),(R Z1601 u96 96),Z2409,Z3519⟩,⟨Z985,Z1801,Z2689,Z3910⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4087,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u56 Z1189 56),(R u101 Z1997 101),(R u121 Z2945 121)⟩,⟨(R Z455 u74 74),(R u21 Z1452 21),(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1692 65) 101),Z2485,Z3641⟩,⟨(R Z1036 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2765 56),Z3995⟩⟩,⟨⟨⟨Z160,Z4107,Z160,Z160⟩,(R (R Z1230 u96 96) u120 120),Z2055,(R u121 Z2982 121)⟩,⟨(R u76 Z546 76),(R u32 Z1513 32),Z2325,Z3318⟩,⟨Z924,Z1749,(R (R Z2567 u52 52) u178 178),Z3742⟩,⟨(R u85 Z1064 85),(R u37 Z1885 37),(R u56 Z2812 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1109 85),(R u37 Z1914 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z291 78),(R Z4133 u48 48),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1305,Z2124,Z3158⟩,⟨(R u78 (R Z719 u74 74) 78),(R u32 Z1562 32),(R u78 Z2374 78),Z3488⟩,⟨Z959,Z1775,Z2627,Z3871⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4059,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R u121 Z2933 121)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3199⟩,⟨(R u78 (R u76 Z814 76) 78),(R u32 Z1614 32),Z2416,Z3525⟩,⟨Z992,Z1811,(R (R Z2699 u120 120) u124 124),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4091,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1193 32),Z2009,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R (R Z481 u12 12) u14 14),(R u21 Z1462 21),(R u37 Z2287 37),Z3257⟩,⟨Z897,Z1712,(R u57 Z2490 57),Z3649⟩,⟨(R Z1040 u92 92),Z1854,(R u56 Z2769 56),(R Z3999 u48 48)⟩⟩,⟨⟨⟨Z174,Z4113,Z174,Z174⟩,(R u57 Z1245 57),Z2064,(R u121 Z3039 121)⟩,⟨Z558,(R u78 Z1532 78),(R (R Z2351 u14 14) u48 48),Z3323⟩,⟨Z928,Z1753,Z2586,Z3752⟩,⟨(R u85 Z1069 85),(R u101 Z1891 101),Z2824,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1128,(R u101 Z1934 101),(R u57 Z2917 57)⟩,⟨⟨(R Z323 u5 5),(R Z4139 u48 48),(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1312 u28 28) u154 154),(R (R Z2141 u44 44) u170 170),Z3175⟩,⟨(R u15 Z727 15),(R u15 Z1569 15),Z2394,Z3495⟩,⟨Z969,Z1787,Z2642,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),(R u37 Z1974 37),(R u121 Z2937 121)⟩,⟨(R u1 Z414 1),(R Z1388 u92 92),Z2214,Z3206⟩,⟨Z830,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2432 u79 79),Z3602⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1818,(R u37 (R u21 Z2719 21) 37),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u56 (R u32 Z1197 32) 56),(R u56 Z2030 56),(R u57 Z2954 57)⟩,⟨(R u15 Z525 15),(R u85 Z1487 85),(R u101 Z2304 101),Z3261⟩,⟨Z903,Z1727,Z2541,Z3665⟩,⟨(R u21 Z1048 21),Z1867,Z2796,Z4003⟩⟩,⟨⟨⟨Z180,Z4117,Z180,Z180⟩,Z1256,(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z1544,(R u78 Z2359 78),Z3351⟩,⟨Z933,Z1757,Z2591,Z3773⟩,⟨(R u21 Z1077 21),(R u101 Z1896 101),Z2851,(R Z4025 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4051,Z35,Z35⟩,(R u21 Z1133 21),(R u101 Z1938 101),(R u57 Z2925 57)⟩,⟨⟨Z353,Z4143,Z353,Z353⟩,(R (R Z1337 u74 74) u92 92),(R (R Z2165 u74 74) u108 108),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u15 Z734 15),(R u15 Z1573 15),(R u15 Z2400 15),Z3503⟩,⟨Z980,Z1797,Z2646,Z3906⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4083,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨(R u65 Z446 65),(R Z1392 u92 92),(R Z2220 u108 108),Z3210⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1666 1) 37),Z2476,Z3633⟩,⟨Z1022,Z1831,(R u101 (R u85 Z2745 85) 101),Z3991⟩⟩,⟨⟨⟨Z141,Z4103,Z141,Z141⟩,(R u56 Z1201 56),Z2046,(R u121 Z2978 121)⟩,⟨(R u15 Z531 15),(R u32 Z1501 32),(R u101 Z2313 101),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z920,Z1732,Z2560,Z3689⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),(R Z2802 u120 120),Z4008⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4123,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u121 Z1274 121),(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),Z1553,Z2366,Z3388⟩,⟨Z942,Z1761,Z2610,Z3817⟩,⟨(R u21 Z1083 21),Z1905,(R Z2856 u120 120),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
