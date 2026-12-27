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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040583343) (lf 5839167571) (lf 141304224719069)) (node (lf 13490069641) (lf 1107989974220062870) (lf 14832853205) (lf 3195197)) (node (lf 990895282853200012) (lf 46734412161093) (lf 9076870068535266394310) (lf 1335363)) (node (lf 26940786663433) (lf 745551) (lf 1007699) (lf 15435874371))) (node (node (lf 1335443) (lf 401425) (lf 522468140014780484) (lf 69826371108926)) (node (lf 7674566190327676371080) (lf 4094074925) (lf 69825364451415) (lf 3244363)) (node (lf 1351717) (lf 125908377247941) (lf 876643) (lf 16912449571)) (node (lf 1044931881915957384) (lf 5436448837) (lf 2056403) (lf 138551887888456))) (node (node (lf 1543577607) (lf 12282388627) (lf 51682885550102) (lf 3227907)) (node (lf 1237015) (lf 4228309039) (lf 6913040483) (lf 3309935)) (node (lf 125906229502117) (lf 98531217821735768159698950) (lf 139104127590573) (lf 139649252048936)) (node (lf 1417261) (lf 5436465223) (lf 16980549861) (lf 15301697636))) (node (node (lf 40134925950983) (lf 1098981675319574692) (lf 6376087579) (lf 3178789)) (node (lf 10738647176) (lf 4228358193) (lf 134705543946405) (lf 116557896908816)) (node (lf 88859811084653856798556166) (lf 40136939708425) (lf 140203773255855) (lf 116560447045686)) (node (lf 3288719399) (lf 5436465225) (lf 8389615675) (lf 3288719399)))) (node (node (node (lf 286727) (lf 26941189333009) (lf 5839151123) (lf 139104127525053)) (node (lf 11611021453) (lf 8254890043) (lf 16980353237) (lf 3350935)) (node (lf 51681207468046) (lf 55530236715013) (lf 9076870068535266164902) (lf 14227767331)) (node (lf 26391030824968) (lf 12175328519692063703106) (lf 679987) (lf 1597547))) (node (node (lf 1409359877) (lf 97318457409680) (lf 1098999269653364932) (lf 140203773386943)) (node (lf 1204243) (lf 11658900734477227950124) (lf 8523604055) (lf 3277139)) (node (lf 55528894341157) (lf 8412634141899923931268) (lf 1925347) (lf 98967321215016)) (node (lf 483363) (lf 7315497029) (lf 1728691) (lf 126458065109076))) (node (node (lf 4764917767) (lf 33538661834773) (lf 1108007568553951430) (lf 3326211)) (node (lf 3691175943) (lf 8523341871) (lf 1876069) (lf 3219847)) (node (lf 8412490009117514285188) (lf 127008023060679) (lf 1135037413930401964) (lf 109963242962996)) (node (lf 4094009381) (lf 7449731143) (lf 16443547829) (lf 15435915366))) (node (node (lf 9740205138888510980100) (lf 30239992635415) (lf 14967070875) (lf 3211559)) (node (lf 10738647176) (lf 507952) (lf 9003056068993060733092) (lf 9664552976)) (node (lf 127005338443943) (lf 43985364615176) (lf 7449976881) (lf 12214689846)) (node (lf 4228243495) (lf 5436448841) (lf 17114833147) (lf 4228243495)))) (node (node (node (lf 9518817198302440767492) (lf 3288703017) (lf 14295916691) (lf 9445872513899808129212)) (node (lf 1171471) (lf 12685107355) (lf 8523604059) (lf 3342661)) (node (lf 303139) (lf 97926090784102505085681668) (lf 128108608430249) (lf 15301640227)) (node (lf 97318121824393) (lf 1925325) (lf 2007267) (lf 17046683715))) (node (node (lf 4630683653) (lf 3557187603) (lf 1098999269653364932) (lf 9445881521099197104318)) (node (lf 10403111059) (lf 12685058221) (lf 122610177982670) (lf 3162467)) (node (lf 88255274414894044026257412) (lf 56630151028807) (lf 7315693645) (lf 109962437656616)) (node (lf 1417379) (lf 14027432077) (lf 958549) (lf 139652204838996))) (node (node (lf 13355786375) (lf 522450545680990244) (lf 1108007568553853078) (lf 3293449)) (node (lf 12282159251) (lf 69823216672815) (lf 522476937181675588) (lf 9663963152)) (node (lf 56628003282983) (lf 118211393151111) (lf 7449927727) (lf 126455917625396)) (node (lf 12685025453) (lf 14027448463) (lf 17114783959) (lf 16912449643))) (node (node (lf 110512261111943) (lf 34088551759894) (lf 8389369947) (lf 3162411)) (node (lf 12550627475) (lf 581699) (lf 56631493189671) (lf 11274616867)) (node (lf 127005875364007) (lf 1044949476249747652) (lf 7382859824) (lf 13422362691)) (node (lf 11879702695) (lf 5436416017) (lf 2072701) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 401453) (lf 8043744303020015894674) (lf 69826438225983)) (node (lf 44533509398543) (lf 16845856923) (lf 778327) (lf 3293511)) (node (lf 1351843) (lf 125907840344261) (lf 128108407095464) (lf 876579)) (node (lf 128104984289445) (lf 1794243) (lf 2023651) (lf 125357748158536))) (node (node (lf 11074117765) (lf 12282405043) (lf 52232641372183) (lf 2105596)) (node (lf 46732801122323) (lf 1564735) (lf 770140) (lf 3309933)) (node (lf 99517145063557) (lf 56630687948871) (lf 68726792429645) (lf 126455112319016)) (node (lf 1925295) (lf 14832738445) (lf 8389566517) (lf 15772336214))) (node (node (lf 11208417415) (lf 103366241173668) (lf 6241869907) (lf 3227925)) (node (lf 14429905047) (lf 140200551833775) (lf 128108474425509) (lf 100065222246416)) (node (lf 56628540203047) (lf 8486466154191170060422) (lf 69826438291503) (lf 139650057355316)) (node (lf 15906218149) (lf 16040845519) (lf 16577650871) (lf 139654889193596))) (node (node (lf 11342520453) (lf 855784546461073558) (lf 8389369933) (lf 3309867)) (node (lf 12684845197) (lf 1630403) (lf 56631426072614) (lf 12214255651)) (node (lf 8486285992611741450374) (lf 1044949476249747592) (lf 958563) (lf 14362001475)) (node (lf 12819226791) (lf 114912724066449) (lf 563017031416119356) (lf 12819226791))))) (node (node (node (node (lf 155653) (lf 16040452239) (lf 6107603027) (lf 141304224653533)) (node (lf 110512261177481) (lf 9076653868811560468630) (lf 16980353243) (lf 3277117)) (node (lf 120958896832652) (lf 55530505183301) (lf 9076870068535266394278) (lf 1597603)) (node (lf 26391030841380) (lf 876623) (lf 1007667) (lf 15436636262))) (node (node (lf 1597587) (lf 97318524493969) (lf 522468140014780436) (lf 141304358887647)) (node (lf 7674638247921714299016) (lf 8389107765) (lf 6376087639) (lf 3260747)) (node (lf 55528357437477) (lf 125907840311429) (lf 1007723) (lf 16912769148)) (node (lf 1044931881915941000) (lf 6241787981) (lf 2056371) (lf 139651399532616))) (node (node (lf 2617319431) (lf 12550824083) (lf 122609976631495) (lf 3252619)) (node (lf 3691175955) (lf 516151) (lf 106993846205060452603936802) (lf 3342703)) (node (lf 125905692565637) (lf 118211393167559) (lf 130307497500845) (lf 100067638165556)) (node (lf 3288703013) (lf 6376005711) (lf 16980549845) (lf 15772450916))) (node (node (lf 40134925950981) (lf 134153036538020) (lf 14967087323) (lf 3195173)) (node (lf 10738647176) (lf 4161241136) (lf 9003074085041039229124) (lf 117657408552976)) (node (lf 88859811120685952352403462) (lf 43985364631620) (lf 1076488969238724782) (lf 117659958689846)) (node (lf 4228259887) (lf 5436465225) (lf 8523833435) (lf 4228259887)))) (node (node (node (lf 548871) (lf 3288719401) (lf 102157552558725185994768402) (lf 9445872513900345131228)) (node (lf 13758505101) (lf 4228341811) (lf 16980353229) (lf 3178821)) (node (lf 51681207435278) (lf 55531042086981) (lf 9076870067985174806694) (lf 14228414548)) (node (lf 97318121824421) (lf 1695949) (lf 549502932790951986) (lf 1925315))) (node (node (lf 2483101701) (lf 1466419) (lf 120960574963908) (lf 9445881521099734106334)) (node (lf 1543675923) (lf 12685107381) (lf 8523604047) (lf 3195229)) (node (lf 55528894275589) (lf 8412670172895966150788) (lf 2056427) (lf 100066832859176)) (node (lf 876603) (lf 7315628109) (lf 9224480056518695862450) (lf 14227955796))) (node (node (lf 4765048839) (lf 29140480991253) (lf 999917328870719638) (lf 3350935)) (node (lf 5838659591) (lf 1040447) (lf 59930162520133) (lf 3277179)) (node (lf 8412526040113556504708) (lf 118210990497927) (lf 1957999) (lf 116560312827956)) (node (lf 7315234853) (lf 7449862223) (lf 16443416757) (lf 15772467302))) (node (node (lf 9731907719) (lf 34088551858214) (lf 9224371956933029675162) (lf 3227943)) (node (lf 1310856) (lf 491568) (lf 9003074083391570215076) (lf 15771762704)) (node (lf 100616656707719) (lf 128106595147973) (lf 7449747505) (lf 15772074038)) (node (lf 3154436111) (lf 5436448841) (lf 16980598971) (lf 3154436111)))) (node (node (node (lf 1106053) (lf 26941055115281) (lf 14698602707) (lf 9335178535360133824700)) (node (lf 1140973575) (lf 12819325083) (lf 778331) (lf 3162439)) (node (lf 319523) (lf 97926681079912863791333380) (lf 128108474212521) (lf 15302156388)) (node (lf 128104984289447) (lf 1695939) (lf 2007251) (lf 17047249022))) (node (node (lf 4630814725) (lf 3959873587) (lf 134155184283844) (lf 9445881518900173848766)) (node (lf 12013723795) (lf 139100905971885) (lf 139652943790286) (lf 3309923)) (node (lf 99517413531813) (lf 43435608825863) (lf 7315693613) (lf 116559507521576)) (node (lf 1532077) (lf 14832738501) (lf 958517) (lf 125358687682646))) (node (node (lf 10134610055) (lf 522450545680990228) (lf 9076798001593970114710) (lf 3326217)) (node (lf 14429642899) (lf 8523341879) (lf 522476937181675556) (lf 10939924496)) (node (lf 30239321546759) (lf 127008023044231) (lf 8523735119) (lf 12080472116)) (node (lf 15906250925) (lf 14966972615) (lf 17114783927) (lf 16913358972))) (node (node (lf 9731907717) (lf 105015642841239) (lf 68725718605909) (lf 3195179)) (node (lf 14698111123) (lf 680003) (lf 61029808136231) (lf 11275624488)) (node (lf 127005875298439) (lf 936859236700815496) (lf 7382630448) (lf 13423370312)) (node (lf 12819243183) (lf 5436416017) (lf 68727732019261) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 3288670225) (lf 1744981) (lf 69827176546398)) (node (lf 114910844559501) (lf 1548349) (lf 8523604047) (lf 3342663)) (node (lf 1368227) (lf 125908377215173) (lf 1925227) (lf 1925155)) (node (lf 792726454291169416) (lf 1925339) (lf 2023635) (lf 126457259802696))) (node (node (lf 13221798021) (lf 12550840499) (lf 51682885648454) (lf 3162371)) (node (lf 46732801122309) (lf 4228341815) (lf 770128) (lf 3342701)) (node (lf 125906229469349) (lf 56630151012359) (lf 68726792429613) (lf 11275165736)) (node (lf 1532067) (lf 15906480269) (lf 7852564565) (lf 138552827412566))) (node (node (lf 13355901063) (lf 1098981675319574692) (lf 8255152219) (lf 3277083)) (node (lf 118209782145171) (lf 105015844192430) (lf 130307766132933) (lf 9664225296)) (node (lf 56628003266567) (lf 8486466157489704943750) (lf 110621361574202983892762670) (lf 12214362166)) (node (lf 15906349229) (lf 14966972559) (lf 2056315) (lf 15906349229))) (node (node (lf 13490004101) (lf 1107989974220161190) (lf 68725718556749) (lf 3326251)) (node (lf 14832607393) (lf 1728707) (lf 60480052314150) (lf 12215148598)) (node (lf 8486322024707295297670) (lf 1044949476249731208) (lf 958547) (lf 14362894422)) (node (lf 11745419407) (lf 114912791199944) (lf 563017031415988284) (lf 11745419407))))) (node (node (node (node (lf 286725) (lf 1450033) (lf 5704933395) (lf 141304224653501)) (node (lf 13490266249) (lf 4228358203) (lf 139103053717709) (lf 3309885)) (node (lf 6375858199) (lf 55531042054213) (lf 8781695141208057757862) (lf 13422362659)) (node (lf 22542538801160) (lf 745539) (lf 811091) (lf 876611))) (node (node (lf 873787397950718084) (lf 97318390276241) (lf 522464291522641940) (lf 141304358887615)) (node (lf 7674638256168252850312) (lf 8389107757) (lf 8523604059) (lf 3293515)) (node (lf 29139809902597) (lf 125908377182341) (lf 1941739) (lf 17046683683)) (node (lf 385069) (lf 7315529805) (lf 1859795) (lf 117661971955796))) (node (node (lf 4764803079) (lf 6863008549520194945170) (lf 118211661586583) (lf 3260675)) (node (lf 5838659603) (lf 8523341879) (lf 15504023779) (lf 3252619)) (node (lf 125906229436549) (lf 127007486189767) (lf 139104127393965) (lf 12080144436)) (node (lf 4094042157) (lf 7449747535) (lf 16980549813) (lf 138553766936676))) (node (node (lf 40134926016521) (lf 1499191) (lf 14832853147) (lf 3309861)) (node (lf 1310870) (lf 507964) (lf 9003074085041039229092) (lf 125353990062096)) (node (lf 100617059377319) (lf 40136872591368) (lf 1144045712696787118) (lf 125356540198966)) (node (lf 3288719375) (lf 663631) (lf 8523833403) (lf 3288719375)))) (node (node (node (lf 286739) (lf 3288719377) (lf 14430150867) (lf 9445872513900345131196)) (node (lf 13758472325) (lf 8254906427) (lf 1826911) (lf 3195205)) (node (lf 1319057) (lf 46734412128261) (lf 128108608659657) (lf 14362001443)) (node (lf 92919941079177) (lf 1679555) (lf 2023669) (lf 16912449603))) (node (node (lf 4630585349) (lf 3691421747) (lf 134155184283858) (lf 9445881521099734106302)) (node (lf 3422724115) (lf 139100906021045) (lf 140202699612375) (lf 3277149)) (node (lf 88253503491431971867082756) (lf 1630279) (lf 1941613) (lf 11274838056)) (node (lf 10994736881380318609442) (lf 14027432133) (lf 1024117) (lf 15772319828))) (node (node (lf 10134560903) (lf 33538661720085) (lf 1108007568553951382) (lf 3178761)) (node (lf 5838921751) (lf 69823216705591) (lf 55531981545509) (lf 3309947)) (node (lf 1368103) (lf 127007083520135) (lf 8523735143) (lf 117659824472116)) (node (lf 7315365933) (lf 14966989007) (lf 1135041811574325428) (lf 138553901154406))) (node (node (lf 11342520455) (lf 34088551858198) (lf 1810525) (lf 3309863)) (node (lf 1269787) (lf 1597507) (lf 9003074085041038983332) (lf 138548129792016)) (node (lf 127005875314855) (lf 110514274869385) (lf 7315529777) (lf 138550679928886)) (node (lf 7449468967) (lf 663629) (lf 17114816731) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 3288703017) (lf 14430134419) (lf 9445872510601273245884)) (node (lf 9961593105863934074886) (lf 16845889723) (lf 6376054863) (lf 3211591)) (node (lf 417827) (lf 97926681115943859833552900) (lf 128108541542600) (lf 15435874339)) (node (lf 128104447402121) (lf 1794255) (lf 2007219) (lf 116561655005256))) (node (node (lf 11074084997) (lf 3691405331) (lf 1761367) (lf 9408965512754617893054)) (node (lf 12013756563) (lf 16980091061) (lf 6376104017) (lf 3342691)) (node (lf 95119098552453) (lf 56630687899719) (lf 8389501005) (lf 117659019165736)) (node (lf 1925293) (lf 15906480325) (lf 8389566565) (lf 126458199326806))) (node (node (lf 11208351879) (lf 522446697188851732) (lf 1794139) (lf 3211535)) (node (lf 12282159239) (lf 8523341871) (lf 522473088689405988) (lf 92368640737296)) (node (lf 56628540153895) (lf 7896134315035445444742) (lf 8523735087) (lf 15772057652)) (node (lf 12684992677) (lf 16040714439) (lf 16577781975) (lf 17046683755))) (node (node (lf 92918464454789) (lf 100617327796375) (lf 6241820749) (lf 3244331)) (node (lf 119859250946194) (lf 811075) (lf 60480052543558) (lf 12080021539)) (node (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 7248412720) (lf 14227767363)) (node (lf 11879702671) (lf 663569) (lf 68726792364093) (lf 11879702671)))) (node (node (node (lf 1335431) (lf 401449) (lf 46734814781461) (lf 69827176546366)) (node (lf 114910844690577) (lf 4094124085) (lf 778319) (lf 3162443)) (node (lf 1466531) (lf 117111478853765) (lf 893035) (lf 1335403)) (node (lf 8560081976655523119240) (lf 1053962173398220994) (lf 2023603) (lf 13422649416))) (node (node (lf 882795696314450053) (lf 12148170899) (lf 51682885648406) (lf 3187075)) (node (lf 1243022085866012676) (lf 516155) (lf 753744) (lf 3211631)) (node (lf 125905424130181) (lf 98530627489893313900199942) (lf 110016824868412175078228012) (lf 15771959336)) (node (lf 1925307) (lf 8707854109071898083468) (lf 7852564533) (lf 139652339056726))) (node (node (lf 13356032135) (lf 134153036538034) (lf 6376087635) (lf 3293467)) (node (lf 118209782145159) (lf 1144019321196298414) (lf 128108474179749) (lf 13087408144)) (node (lf 56628540137479) (lf 1646665) (lf 140203773452495) (lf 13087719478)) (node (lf 15906218125) (lf 16040714383) (lf 8523849851) (lf 15906218125))) (node (node (lf 110512261111941) (lf 1107989974220161174) (lf 12839492372788973043788) (lf 3277107)) (node (lf 120957017735308) (lf 1859779) (lf 128108608413863) (lf 548899)) (node (lf 1384489) (lf 630851) (lf 958515) (lf 15301640259)) (node (lf 16040452263) (lf 114912791199888) (lf 563017030879117372) (lf 16040452263))))) (node (node (node (node (lf 548869) (lf 3288719401) (lf 6107619411) (lf 141304224522429)) (node (lf 9731940485) (lf 4094124083) (lf 14832804045) (lf 3326269)) (node (lf 34086605471758) (lf 46734143692805) (lf 9076843046387410583718) (lf 13423108168)) (node (lf 26391030841352) (lf 876635) (lf 811059) (lf 1925187))) (node (node (lf 1089541) (lf 97318457409704) (lf 522468140014665748) (lf 141304358756543)) (node (lf 7674638256168252833928) (lf 68723570810925) (lf 69825364418639) (lf 3342667)) (node (lf 55528894308389) (lf 7822338331541218279556) (lf 1958123) (lf 17046986878)) (node (lf 483375) (lf 6241755205) (lf 1859763) (lf 125358553464916))) (node (node (lf 2617434119) (lf 1482805) (lf 122609976533143) (lf 3293443)) (node (lf 47832446984211) (lf 516143) (lf 8634112179769926238370) (lf 3187075)) (node (lf 6641602578041397330052) (lf 113812943986823) (lf 1067481769849749676) (lf 13087703092)) (node (lf 7315267629) (lf 6375989319) (lf 16443547861) (lf 139653278580836))) (node (node (lf 9740061023700435124228) (lf 34638307680279) (lf 14967070931) (lf 3326245)) (node (lf 1228936) (lf 4161241136) (lf 8707908163813707907236) (lf 126453501706256)) (node (lf 96218610196615) (lf 43985364631560) (lf 7449976913) (lf 126456051843126)) (node (lf 7449485359) (lf 5436465169) (lf 114248139091603012690067514) (lf 7449485359)))) (node (node (node (lf 548883) (lf 401455) (lf 14698586323) (lf 9445872513900345000124)) (node (lf 918828891648401540) (lf 12819341499) (lf 6376087639) (lf 3227973)) (node (lf 1335331) (lf 55531042021381) (lf 128108608659625) (lf 14362632278)) (node (lf 128104447402149) (lf 1794253) (lf 2056437) (lf 16913031292))) (node (node (lf 2483200005) (lf 3959857203) (lf 134154714497220) (lf 9445881521099733975230)) (node (lf 3422740499) (lf 16980091067) (lf 140202699579599) (lf 3318163)) (node (lf 88255274378863047984037892) (lf 47834058006599) (lf 8389501029) (lf 13087604776)) (node (lf 1433773) (lf 15906513101) (lf 958565) (lf 138552693194836))) (node (node (lf 11208302727) (lf 270245118056103956) (lf 1108003719927611542) (lf 3211529)) (node (lf 47832446984199) (lf 8523341883) (lf 59930162274341) (lf 3342715)) (node (lf 30239724216359) (lf 127008023109831) (lf 7449927759) (lf 125356405981236)) (node (lf 11879686309) (lf 16040730831) (lf 17114783975) (lf 139653412798566))) (node (node (lf 13490004103) (lf 30239925518358) (lf 6241869909) (lf 3326247)) (node (lf 1270064576834265106) (lf 565315) (lf 1892455) (lf 139647641436176)) (node (lf 127004935774343) (lf 128106595147913) (lf 7382859856) (lf 139650191573046)) (node (lf 7449600047) (lf 663625) (lf 17114816699) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 3288702993) (lf 14698569875) (lf 2089087)) (node (lf 113261375774854) (lf 12550824091) (lf 8523604055) (lf 3227975)) (node (lf 811043) (lf 117111747322053) (lf 128108541542568) (lf 15436374118)) (node (lf 97318121808009) (lf 1925327) (lf 2056439) (lf 117661166649416))) (node (node (lf 13221568645) (lf 92484965266054652776169490) (lf 52232641470535) (lf 2105598)) (node (lf 945853788618670227) (lf 16980091053) (lf 6308986960) (lf 3178861)) (node (lf 125905692598437) (lf 47833655336967) (lf 8389500973) (lf 125355600674856)) (node (lf 1433763) (lf 15906611405) (lf 8389566549) (lf 14362173526))) (node (node (lf 13355835527) (lf 522450545680875540) (lf 6376104027) (lf 3178773)) (node (lf 14429642887) (lf 140200551866551) (lf 522476937181429796) (lf 98965710602256)) (node (lf 56627600613383) (lf 8486430125394151096454) (lf 69826438291535) (lf 138550545711156)) (node (lf 11611185293) (lf 13893165199) (lf 16577781943) (lf 17047576702))) (node (node (lf 110510650499205) (lf 105015642742935) (lf 8389369941) (lf 3260715)) (node (lf 10805797005) (lf 1614019) (lf 60480052543526) (lf 12080930868)) (node (lf 8486322024707362447522) (lf 1044945627757707400) (lf 1007733) (lf 14228676692)) (node (lf 16040468655) (lf 114912858284177) (lf 563017031416119388) (lf 16040468655)))) (node (node (node (lf 1597575) (lf 3288670225) (lf 51132995510293) (lf 69827176415294)) (node (lf 6493974569610265067656) (lf 8389107771) (lf 1040479) (lf 3195211)) (node (lf 1859747) (lf 125907571875973) (lf 909419) (lf 1925283)) (node (lf 1044928033423917192) (lf 1679437) (lf 2056419) (lf 15772221512))) (node (node (lf 1105927) (lf 12550856883) (lf 47834259308566) (lf 3195139)) (node (lf 1243039678052057092) (lf 8523341883) (lf 1859683) (lf 3285391)) (node (lf 99517413499013) (lf 98531217785703672605851654) (lf 139104127590605) (lf 138549740404776)) (node (lf 1053944579064430754) (lf 1695823) (lf 7852433461) (lf 126459138850916))) (node (node (lf 1122313) (lf 134152566751396) (lf 8255168603) (lf 3326235)) (node (lf 963870385950048390) (lf 139650796044462) (lf 130307497435301) (lf 109960827043856)) (node (lf 88858040197222780681601030) (lf 44535120453701) (lf 140203773452463) (lf 109963377180726)) (node (lf 1433647) (lf 1712209) (lf 8389615707) (lf 1433647))) (node (node (lf 11342585993) (lf 1107986125593821334) (lf 139103053766869) (lf 3309875)) (node (lf 120958896832666) (lf 1613893) (lf 131407143297191) (lf 1597475)) (node (lf 26940786663461) (lf 647235) (lf 1007715) (lf 15302418532)) (node (lf 12819226767) (lf 1728595) (lf 563013732344234044) (lf 12819226767))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb922f3c5230bcd 0xcd421d47db8586 0xce424a843a8fbb 0x9e42ce82808fbf) (w 0x9642ca826284f3 0x4fe09f82b104b3 0x962131c23904f9 0x177430f42818272)) (q (w 0x10f23f1c2d30fc3 0x160421047e58802 0x160430f47e78bee 0x1fae28883748fd3) (w 0x184630a858f0c21 0x112230ac4990881 0x9ba3f6c5d1095e 0x1f8a3f7c4f90b0e))) (q (q (w 0x164427647f1893e 0x169c28144e789ce 0x153430e44ed8b3a 0x40c14880f48fe7) (w 0x160c13640fd81fa 0x10f23fac61f0523 0x164c21547f78b12 0x8b4136442b8866)) (q (w 0x182a3fcc0cd0867 0xb723fdc5c30bd2 0x108a121c2430482 0x174422642dd8802) (w 0x1ffe2ee85fa8ffb 0x1142400c0cd087d 0x10ba225c44b0b36 0x130427a4451863a)))) (q (q (q (w 0x2016364869e9007 0x141a403c58509a9 0x20261a485d502da 0x113a405c3490a0d) (w 0x177430d480d8692 0x20461168254901f 0x109a409c5810c35 0xc5c21444278b62)) (q (w 0x205e2ee861c902b 0x6fa40cc5e90c19 0x464099813b0f86 0x20761a5844a9037) (w 0x97240fc2c50c3d 0x16cc40848218b3a 0x208e01580291023 0x184a412c2b905d1))) (q (q (w 0x20a623688278a5a 0x93e12b857d049d 0x1a9212bc57f09a9 0x6b41c486790d5e) (w 0x20ae0b5827e8afb 0x92416c23d04b9 0x4cc12c482f8696 0x6b4325867a9063)) (q (w 0x20ce206842c8cf7 0x10ea41ac5d304f9 0x90413e48378fd2 0x20ee2c384d49073) (w 0x20f615a85c50c1d 0xde241fc5c30859 0x6fa420c377075a 0x121c2154843839e))))) (q (q (q (q (w 0xb141744845862e 0x21261208024908f 0x170c425c2b504b9 0x213e16b81be909b) (w 0x1352417c2f9105d 0x14b430848518982 0x21562f1861e90a7 0x215e2cd85a904fd)) (q (w 0x109242cc5d304fd 0x19e40d6485b8b12 0x21762a686208cf3 0x175c1a6884904fd) (w 0x3cc235484982da 0x153427a4417882e 0x10f2430c4c110bf 0x176413f48638fd2))) (q (q (w 0x46c08e86fb10cb 0x8e42e2884a90cf 0x35406880249097 0x10ba434c7930ede) (w 0xb0c171486b864a 0x21be162826a90db 0x1af2438c31b09d1 0x60a35ec389100a)) (q (w 0xb2c17448058242 0x21d62f4862a90e7 0x19d443bc6c50c81 0x7642a448798022) (w 0x6fa43dc4e309d2 0x1a82156c2ad0566 0x21de1c4801110ee 0x94243ec32510f5)))) (q (q (q (w 0x1b14350487f845a 0x220e2bf84d29103 0x138a442c4970875 0xa6c17348878a7e) (w 0x222e29f84e49113 0x9aa446c29b04b9 0xadc0df488f845a 0x127c25d42af855e)) (q (w 0x192632586489123 0x192e210858509a1 0x60a449c23f0b55 0x8fc0df4895824e) (w 0x22662ee85f6912f 0x95244dc2c5111d 0x49c26a489d8242 0x22862978764913f))) (q (q (w 0xba2451c3ef0979 0x17bc0df48a5843a 0x229e15182ea8bdf 0x17e2454c5370bf1) (w 0xfd425d45698ad2 0x22b618284209157 0x42457c3df0979 0x17ea320c6430c82)) (q (w 0x162421146438b6e 0xc143a748b184aa 0xa8c32148b38e92 0x1d94182875e916b) (w 0x22e610282e8916f 0x46c0b8889704f9 0x22f611c825a9177 0x22ec11f82950b55)))))) (q (q (q (q (q (w 0xa560b8811b037e 0xd9a0b4c169037d 0x21e40d648bf87de 0x5060a088bc90f3) (w 0x22d4151858304a5 0x16dc12948b58b6e 0x230e1f783629183 0x9aa33ac6750359)) (q (w 0xae431a48c58b0e 0x23262bf84d0918f 0x6fa350c6a10711 0x17ea155c2b10556) (w 0xd8a465c4210b02 0x87444a48cd860a 0x23460ea825c919f 0x1b7a05ac0b50489))) (q (q (w 0x1392122c3ef07ea 0x160c30f48d38a82 0x235e23a842091ab 0x18ee31e863b0021) (w 0x17ba31ec0c10881 0x123425c45ef8a56 0x236e161827091b3 0x9ba46ec5e90c59)) (q (w 0x11b421648df845a 0x10fc2c4826e91c3 0x23962c4843e91c7 0x239e2da852f0bed) (w 0x10aa474c5830bf5 0x125c3a048eb864a 0x9042d548ed8e6a 0x22c1fd48ef8822)))) (q (q (q (w 0x23c6086809f014a 0xb7a479c0730141 0x122421640f181e2 0x23de161888e91eb) (w 0x23ca47cc40d0899 0x21407548f3810e 0x23f6060843e91f7 0x186a47fc21b05d5)) (q (w 0xbfc21549018aaa 0x2416206842e9207 0x241e25482cb0c3d 0x242612a858709a5) (w 0x13d20fdc1fb012d 0x153430d490b8b0a 0x6bc0d982de921b 0x24462af81be921f))) (q (q (w 0x176406d8415089d 0x245617f84ea9227 0x13da48bc5bb0849 0x1b2434649198982) (w 0x16c02e827e8d1b 0x247609082589237 0x15f22b2c3d50ac9 0x140a2acc5570ab2)) (q (w 0x7e40bc491f898a 0x113c13f827d1236 0x153448c491b81b2 0x248e2a684f69243) (w 0x2496075803504bd 0x13d23f1c4a90fc5 0x14b430649278afe 0x219e06c88669253))))) (q (q (q (q (w 0x1ec075491b9236 0x24b629785f89257 0x152c497c32d0a15 0x24ce29784d69263) (w 0xda249ac46d0855 0x13e2032c06507e6 0x24e62608937866a 0x13e249dc5ad0ffd)) (q (w 0xbfc26a493d865a 0x16b42d887ae927f 0x9dc02c81749283 0x18343e9494383f2) (w 0x251e2a687a8928b 0x210a4a4c335087d 0x144283484383e6 0x25362a6880e9297))) (q (q (w 0x97a4a7c4a90fc9 0x142a4a8c5910b4e 0x172c48249538baa 0x1926324801092ab) (w 0x1ee24abc3f30ae9 0x253e06080d9129e 0xb7a4acc17304fd 0xb64427495b851e)) (q (w 0x17240a2825e909f 0x98c0fc827e92bb 0xcb421d41f98472 0x98c0fc895a92bf) (w 0x258e1a6837892c3 0x37a468c8d104bd 0x9e206fc0150026 0x15c24b2c14d0572)))) (q (q (q (w 0xa6c48e49678a9a 0x25a62a58634923b 0x213c131496b8572 0x25be26084f892db) (w 0x9724b8c5dd120d 0x25b24b0c23912c2 0xc6c0a4496d8ba6 0x9ea4b9c25f085e)) (q (w 0x994433497580b2 0x25de01b842e90cf 0xc4c1c488810d1d 0x18c42cb86329103) (w 0x1e8418287c48c63 0xe40eb81488c67 0x15602a81fa92f3 0x25e20fdc11b1285))) (q (q (w 0x46c0bb49438232 0xd6e17c835a82ef 0xd5a2b1c5270ac5 0xbf4263435785f2) (w 0xd5617c8354898f 0xcaa20cc2fb0831 0xbdc193432b85ee 0xca617b8328864f)) (q (w 0x5ea0bac11b02e9 0x46c0bc417b8236 0xd6617c835882f3 0x15222a3c5250a8d) (w 0x4640a445498a4a 0x51e08c81468293 0x2d20a5c1190295 0x46442140b5852e))))))) (q (q (q (q (q (q (w 0x15962938564852f 0x57a29ec51d0a79 0x44c0b1415f8226 0x586089816082c7) (w 0x102a11bc115046d 0xbbc18a440b85e6 0xc4e1778312862b 0xd0219ec2f10679)) (q (w 0xbc419f434185e2 0x4b6088812c867f 0x156a188c2ef0621 0x1484261455b8a3e) (w 0x4be088812e8987 0x21a2098c1110261 0x170444548438e4e 0x21c62e3887090d3))) (q (q (w 0x23ca445c5c111a5 0x172c21748d3821a 0x25e62de889e91e7 0x22ea46dc0cd11b5) (w 0xbe442448bb8bae 0x21f62e3887c9093 0xa522acc51f0ab1 0x99448d42958bae)) (q (w 0x191e32380109237 0x4231fc63f0021 0x19c40d640118c8a 0x19c633981ac8c8b) (w 0x8da0d6c6770359 0x19fc11b46738cfa 0x19de34e8388846f 0xe2233ec69f0711)))) (q (q (q (w 0x1a941c4467f8d46 0xe2635383888d3b 0x130a205c6a90815 0x1acc261469f8d6a) (w 0x130e35884c28d47 0x179a352c6cb0bcd 0x1b342f346a78d9e 0x1a4e36386928bcf)) (q (w 0x19da322c6c70c89 0x1b1c26146778d8e 0x198e36486628987 0x1aaa340c6c90d01) (w 0x1b2431f46a98d92 0x19c636486708c7f 0x196233ec6c90cf9 0x1b1433546598d8a))) (q (q (w 0x1a3e362868e8cd7 0x4234bc6c50d2d 0x1afc0d640118d7e 0x19fe35f867e835b) (w 0x1972328c6af0ca1 0x1abc34c465d8d5e 0x191e35786468d33 0x199a34ec6af0d39)) (q (w 0x1a2432f46678d12 0x19be344866e8cbf 0x1a1a329c6890ca5 0x1e2c01246878d12) (w 0xe4e1c980248d13 0x9217dc2fb0049 0x1bfc01242f785ee 0x1abe3c480248d57))))) (q (q (q (q (w 0x92176c2ed0049 0xbf401242f985f2 0xe361c6802485fb 0x921ccc3990049) (w 0x1dfc01246b18e5e 0x1ad63b980248d67 0x9235fc7770049 0x1e4c01246c58f1e)) (q (w 0x1b263bd80248d8f 0x92365c75d0049 0x1d1c01246cd8f06 0x9636e80248d9f) (w 0xe72011c0230739 0x641ce46dd8e06 0x7e00f839c8033 0x1a221cec71f0db9))) (q (q (w 0x47c26346898e3e 0x2d608e80b4898f 0x1aba355c10f0d55 0x1c0417646af8e3a) (w 0xbf608f82fc85db 0x1a8a34fc1170d3d 0x45c26146a3822e 0x1ac637986b08987)) (q (w 0x1ad2359c7130d65 0x1c2c35f46b58e0e 0x1b1639186c48d7f 0x1b22363c7270d8d) (w 0x1bec36546c98e1e 0x1b3638b86cc8d97 0x92367c6f70d9d 0x22ec13c40258da6)))) (q (q (q (w 0x1b762ec891a8da7 0x242237fc58704a9 0x14b42754703824e 0x11b42d285ff0e0f) (w 0x1cbe2e3842b085e 0x135a3a3c2c30ff1 0x20ec128475d824e 0xd40a44773824e)) (q (w 0x1dca3bbc25f11a2 0x34417b47738b7a 0x16e4496477b81aa 0xb0c066826c8eff) (w 0x1e262da892c8f07 0x5b43c5c5d70a0d 0x151c0ed860e8f1f 0x1fe616987f88f27))) (q (q (w 0x20d241dc22d04a5 0xb2c17248bb909e 0x246e29789569213 0x16bc3d3492d8442) (w 0xea42be49578b62 0x134c26a851d038e 0x1d2419a875092f7 0x18bc10082da92fb)) (q (w 0x1d424bfc5e910ea 0xc143d149818a9a 0xb0c3b749838f8e 0x88417449858596) (w 0x1dec17c8376930f 0x97a4c4c0d101aa 0x5ac17d498b8272 0x1e4c305498d90ae)))))) (q (q (q (q (q (w 0x16b42d787c48f27 0x2646161875e931f 0x264e2d785b30e9d 0x265606a80d10d61) (w 0x1b3a4cbc0cd0fc9 0x140a4ccc0d501a2 0x16f4128499b82da 0xbfc218499d824e)) (q (w 0x1dfc2c1899c933f 0x2686115826c8eff 0x268e0f981ff013d 0x40a4d2c68b0621) (w 0x17da4a1c2591286 0x269e2da84d30afe 0x21de202840310ed 0x12f24d4c3ef06d1))) (q (q (w 0x48426a49ab87da 0x16ec210858504b2 0x190c2c188c0935b 0x5440ab88788c87) (w 0x55e2f4862e82a3 0x9b243cc49f0971 0x124442a48c185a6 0xf941f6838890ab)) (q (w 0x26c6298856e935f 0x15d24d9c1551231 0x12e2414c4bd1052 0x87417549b58926) (w 0x147428f8570936f 0x44c08881829373 0x26f623783889377 0x156a4dfc3490a15)))) (q (q (q (w 0x1ae429e49c18d82 0x11bc4da46b98d3a 0x10824e2c9af1387 0x58c0c149c788de) (w 0x272e2e881569393 0x1a0e15481ad0d05 0x13e24e6c4751355 0x127c31049cf82aa)) (q (w 0x3043fa49d185a6 0x274e224844f091a 0x20524eac3430fd9 0x160c1354815890a) (w 0x2766060844c93af 0x276e0438077014d 0x277628e851f0add 0x44408b84d30e21))) (q (q (w 0x27862d784d693bf 0x1e344f1c52f09a1 0x279617782f50efa 0x269a4f3c5dd0f11) (w 0x12f24f4c52f08ee 0x127425d49c5938a 0x17da4f6c9af13d7 0x8cc2c549ef8a46)) (q (w 0x27ce16382e893e3 0x18d24fac5e10bf5 0x172c22849f78ba2 0x78c0f3861c88a3) (w 0xbcc177842093f3 0x78c0f3862093f7 0x7844eb89f893fb 0xd2422449d783c6))))) (q (q (q (q (w 0x192434849ff8baa 0x1a4617780310622 0x13e2500c52109a5 0x7841384a038b0e) (w 0x14744f74a0583c6 0x44c088818493df 0x28260e285fe940f 0x282e29c830b0c95)) (q (w 0x17da4fac29f13e9 0x283629c83a11192 0x2462507c04909f1 0x134a508c1e703c2) (w 0x28562d78a138982 0x108c213830b10ed 0xf2c27a4a1793f6 0x283a50dc3c71433))) (q (q (w 0x13042684a0f808e 0x9842d1860e943b 0x148c28f861a943f 0x288e2f2861e9443) (w 0xeac2684a25857e 0x287e2e28a1e944f 0x10c2514c3490a01 0xa6c1724a2b881a)) (q (w 0x186a517c2b9145b 0x126c518c4bb078a 0x280628e8a009467 0x28d629d81c50bf1) (w 0xd9a464c8c90bf1 0xec17b4a3787c2 0xa7c15e82e49473 0x14ec4418a349477)))) (q (q (q (w 0x28260e38a088a77 0x203251ac6390c5d 0x46451c4a3d881a 0x147429084d09473) (w 0x29062f2861c947f 0x1f9a521c02305f1 0x114a3f3c3a1074a 0x12e2522c63504ee)) (q (w 0x84433c4a4788ee 0xb241744a49840e 0x6400f86c89497 0x18d2526c7b90046) (w 0x23444b94a4f8b3e 0x25ce22885cb047a 0x17641a580dd089d 0x294e201842094a3))) (q (q (w 0x27fa52ac23304d9 0xecc19449ff881a 0x5452bc42d085e 0x296e24f87d894b3) (w 0x1a8249ec93d08a5 0x271a52ec49b0922 0x152c31049c78806 0x29862ad857094bf)) (q (w 0x1f5a531c52f0ae9 0x2996293852b0c56 0x141a533c5a304bd 0x1db2534c4530b4a) (w 0xa6c4654a6b88ee 0x14bc3254a6d935a 0x290a537c5bb08ee 0x17da521c3430696)))))))) (q (q (q (q (q (q (q (w 0xa941754a718bbe 0x2104195837694e7 0x1fd616287f48657 0x141c28081fd02e9) (w 0x131e29484c694eb 0x29de1bc803706e1 0x112a53cc2010ac5 0xbea53dc34b01ba)) (q (w 0x176c2fd4a7d882a 0x2a060aa855a94ff 0xf841b183c70975 0x27ce10689f29507) (w 0x28161618a0505d1 0x2a16089811504dd 0x2862508ca1105d1 0x14e426843318662))) (q (q (w 0x1dd250cc5b50606 0xf844f54a8793f6 0x286e50d84ba9513 0x282a19ec04b0679) (w 0x17c0ce4a0b8b6a 0xb040ac826a9517 0xf141e084f4951b 0xd8a50dca1b151f)) (q (w 0xb1c5084a91865a 0xbbc1b187709423 0x16d45364a9385e2 0x2a56256844894db) (w 0x17e254bc1cb0259 0xf541ab4a998546 0xf4c22383549537 0x2c407a4a9d80b6)))) (q (q (q (w 0x2a7e06082788163 0x29b2550c06f0d61 0x175c4ac4a6d860a 0x2a8e29788c892b3) (w 0xd92464c5b51191 0x13c4a54aa5860a 0x9fc02780e69297 0x16f41518aa2954f)) (q (w 0x2aa629684d09547 0x12ea555c0d90899 0x215c2274aad87de 0xfd42ba4aaf81b2) (w 0x2ace03782fa9563 0x1ac255ac3d306ad 0x127c42e4ab780e6 0x12643f24ab98596))) (q (q (w 0xec26e81489577 0x2af619a836289bb 0x2afe072804d01d5 0xc4a1bac3df06e9) (w 0x12da560c63b0d16 0x172c12e4ac38932 0x2b1e18289ac958b 0x12ea564c3ef096d)) (q (w 0x16ec4564acb8932 0x2b36206844e915b 0x13524f1c5b513c5 0xc6c2144acf860a) (w 0x506158814095a3 0x109a158c0dd1599 0x123c25c4ad3860a 0x28241754ad588e2))))) (q (q (q (q (w 0x11742114a09854a 0x454135445d88ae 0xa8c3bf4ad78226 0x11dc2db89fa8eff) (w 0x97411e8a3893f7 0x15a430e4ad984b2 0xbcc116858a8ad3 0x17c44f24adb85ea)) (q (w 0xc742154add8b5a 0xbbc17888c295bf 0x21c086810295c3 0x88414d86db15c7) (w 0xbb416182e905ca 0x1a92079c46501e6 0xa6c3ed4465835a 0xbbc2d784d095cb))) (q (q (w 0xbc44004ae785ea 0x3cc3ad480185e6 0x2ba62978ae681e7 0x304575c2c30865) (w 0x2bbe400877895db 0x1402578c0810db5 0x2bce2e7855d068a 0x14b457388eb0ef9)) (q (w 0x20fc309841105f6 0x12242f485c30e02 0x962475c2e50536 0xbc44424af58276) (w 0x20043ad4af785e6 0x28c07b80a49003 0xf7c04c86db00fe 0x42404882050976)))) (q (q (q (w 0x24616182e901da 0x162c2d8847d0971 0x19c41448233053e 0x86c04a86550d52) (w 0x7140f280910e5a 0xdfc17282e90212 0x2c3c286fd05e6 0x3b41c2837d05ea)) (q (w 0x23ac3ba40918586 0x2562d685b10f1a 0x2c414c82931469 0x174420688eb0ffa) (w 0x2bd43be40b18586 0x14b410e8ae70e5a 0x3b62f485c50c26 0xa742c581e108c9))) (q (q (w 0x3b43a2822d111e 0x2a1c4fd846d0f1a 0xa6c0e280b10eea 0x1e4404a82e905ca) (w 0xb0c048848d093e 0xbd43c286fd05e6 0xa244f84095870a 0x1de2058c2f505e6)) (q (w 0x3cc3ad8801012a 0x3ce1618986812b 0x62c28140f78db6 0x8c00c82ec83cb) (w 0xbbc17883648533 0xdfe2ea844e86fb 0x16cc17a82ef113d 0x195618d872e88cb)))))) (q (q (q (q (q (w 0x1de2354c08501cd 0x1754406472f887e 0xbd417889ce901b 0x23ae26f8430913f) (w 0x1e024e7c31b085d 0x12243094a8792de 0x7143414ae78b86 0xba417289d70162)) (q (w 0x11341e9844e8163 0xbcc178843e93af 0x2bee03f80e095f3 0x2bf621683b3085d) (w 0xba23f6c34f0fd9 0x16c2264aff8436 0xed42a34b018892 0x2c161a8844a9607))) (q (q (w 0x113a583c2c305d1 0x29e43174b0980b2 0x16e41294a798c56 0x171c4e74b0b845a) (w 0x20562e18814939f 0x170c47a4b0d881a 0x1dc2587c40d11eb 0x1440734b1195c2)) (q (w 0x2c56206844f1627 0xd2c225848d0121 0x1de406b8ae10ee2 0x2463ad80951002) (w 0x2c204ac9fb0f19 0x2c616287850dfa 0x2c5e2cb85a11601 0x1bc58cc0d701c5)))) (q (q (q (w 0x35c57c87789637 0x17c1be4af98182 0x2be657c80e3163b 0x97a58fc54d102d) (w 0xc6c2154b218276 0x1e0444f872c9647 0x8f420a80b6913f 0x2141bd4b2581a6)) (q (w 0x1e1c00f8298964f 0x2c1606b8b048533 0x227e2868513113d 0x13a2594c411139d) (w 0x2ba43c64b2b898a 0x2cb616282e295d3 0xdca597c0c104d9 0xa944544b3180f6))) (q (q (w 0x2cce11688c09153 0x2cd611083f30ae5 0x2c0259bc1db0a91 0x8742b94b398826) (w 0x2cf615182509677 0x1dda59fc4151019 0xb4c4e94777810a 0xbc443087810baa)) (q (w 0x27543c883430eb6 0x1df24e9cae10ee2 0x2b843b889d3139e 0x48427349d3881a) (w 0x11fc4e982989683 0x20043bc49d3890a 0x1bc1c949d393a6 0x35c06982ec9687))))) (q (q (q (q (w 0x2ba64e98ae8968b 0x1744226886b1689 0x123457785c7081a 0x16b456d85dd0f22) (w 0x2bc41bd486b8eb6 0x21ac25b83df07ea 0x2b843b8889f0636 0x1e342368ae90efa)) (q (w 0xbb2435c75b13a6 0x273c192877115f2 0x25540488b25081a 0xca403782ec913f) (w 0x2c9444f80eb006e 0x103457e89550122 0x2074176489f8b96 0xfc43b88451168a))) (q (q (w 0x227c25e810d0db6 0x1234048840d164a 0x1d143ad8aef0972 0x108240ec46d10d6) (w 0x11b440e87750b62 0x2b7240ec2ef05e6 0x1dd440e842b0636 0x21ae588878d13f6)) (q (w 0x93444fc7db0eb5 0x13545878775084a 0x21ac17a82ef05e6 0x274e2d788010ef2) (w 0xba407680b10f21 0x17c440e82b50586 0x274c3a285af10d6 0x28aa058c77d0eb6)))) (q (q (q (w 0x20cc3ba40ed8636 0x20043bc881d0b62 0x200643580b10b82 0x6b24e9c29b113d) (w 0x1b6c30b86a513e6 0x43431b829d0542 0x274c07f860f113e 0x2441c287850dfa)) (q (w 0x1d6c56d85db0be2 0x2074058886b0b82 0x43407b40b19002 0x2c43a282b501fe) (w 0x2074435875b0122 0x244c5a183768123 0x1e1c3808a430532 0x90405b40b18122))) (q (q (w 0x1134528846905da 0x3642ec80b10826 0x22ec25940b18122 0x1e1c38086dd026e) (w 0x1764226838f0716 0x90420a809101b2 0xd2c1a484e705da 0x2441bd8377075e)) (q (w 0x203436e40b18162 0x1bc1768241082a 0x24406c80b1010a 0x3de209844c8163) (w 0x2c40d6c07b01cd 0x1b6a058c09101b2 0x171c2174385821a 0x36407346a5881a))))))) (q (q (q (q (q (q (w 0x90413f475b8122 0x1d6e58e875a9003 0x10ea058c0b10ee2 0x207617982f10932) (w 0x2c6058886b8ef2 0x39a44fc0d5154d 0x2aba4e9c37d00be 0x13e40a680e706de)) (q (w 0x3642ec82f505e2 0x1dc428687810122 0x1b6a1b7c0b10eb6 0x9e404082b9130e) (w 0x13e4060814d01ce 0xbc42868781087e 0x2c404882f505e6 0x1dc2058c36f0ef2))) (q (q (w 0x23f405886db93a6 0xbcc178836f0ef2 0x30406c872e8163 0x1cbe17982f106df) (w 0x209431a475b8122 0x1c0442786d291fb 0x1de2369c0910f0e 0x194433649d3910a)) (q (w 0x5b4543465180ce 0x11943964a87829a 0x118c2438298954f 0x113422783d30856) (w 0x2442ec80d9081a 0x2a9a56dc81d0ef2 0x1d141be8771010a 0x1e34073884b00be)))) (q (q (q (w 0x1dd404880d913f6 0x20743bc8adb154f 0x9fa058c0b10efa 0x172c12f481d82da) (w 0x28e41b6891295b7 0x3642ec889f01ce 0x13c0288aae913f 0xc6c36d4ae98bb2)) (q (w 0x2a1a56ecadd0162 0x23e2543c09105e2 0x2c3c4e94aef8bb2 0x9e24e9c2f305e2) (w 0x1df4232872d150e 0x24457087710636 0x13443be44658162 0xa6c309852d0a82))) (q (q (w 0x119415c884f05ca 0xbd417787870e02 0x17a42d985c30122 0x1e342448add0f1a) (w 0x274c3c8446595ba 0x119656e878d08ca 0x258444285d90ef1 0x8e4468896d0f22)) (q (w 0x1c0417884650e8a 0x170c04882f30f0e 0x2443978add0f1a 0x1cbe236861288cb) (w 0x17b44fd84210f1a 0x1b4c2ae81d50532 0x1dd42d882ef05e6 0xc6426f84e108ca))))) (q (q (q (q (w 0x227a0eac0b10db6 0x22143bc880d0b52 0x2c404882f305e2 0x75636d81d50f22) (w 0xa66058836d01cd 0x175c0ea85011622 0x1c04048877b098a 0x2bdc3bc41d58162)) (q (w 0x1b4c14a8791082a 0x13143c3888b0b82 0x5cc17680950122 0x11943ba82990a0e) (w 0x2c4380877b098a 0xa5604885d703aa 0xa5419388690129 0x2c426284650eea))) (q (q (w 0xc7c36d409583aa 0xbc41b780b1012a 0x97a04ac09105e6 0xe12058c2390b92) (w 0x9e415c82e90436 0x1d6c27c814d01ca 0x75604882f505e2 0x75439686a90db5)) (q (w 0x24417982f106de 0x172459042958f02 0x25604a82948533 0x15440af83f30ca1) (w 0xdf427a84f91526 0x144c28787710f02 0x2c00382f102fa 0x254048826505ea)))) (q (q (q (w 0x1e042868b10800f 0x254003872d03aa 0x1df42328aa6800f 0x39a003c86b000e) (w 0xa34171400b8eee 0x7560eb8146812b 0x67a14ac13b0161 0x9ba03ec51100fa)) (q (w 0xd4c53e436d8fee 0xdbe2ea844b089a 0x14021bec5d704f5 0x17541aa43858b9e) (w 0xe221f9c5030a0a 0x28f2232c3ab08ae 0x175c44944e18baa 0x51e01d81468ca3))) (q (q (w 0x13d427c81ed02bd 0x1b4e262878e82bf 0x1b6e05c80bb0c91 0x14f23adc4771195) (w 0x9b23b8c1270546 0xa3c0df47778fee 0x183c30581db0efb 0x3b62e380ec8f03)) (q (w 0x21ae2e884131529 0x112a445c3f10975 0x150c275489381b2 0x1b4e28786d28a87) (w 0x158a44fc1cb0bfd 0x9424e9c20307ba 0xcfa153c2a7113e 0x45459e489f8782)))))) (q (q (q (q (q (w 0x1a742f34a3d8222 0x1bd42dc8a3c94fb 0x2a1e24c8aac947b 0xb2c07780990211) (w 0x179c32d86d110e6 0xe8c34e867f021a 0x2b2c25c89c30782 0x10042d8858b0876)) (q (w 0x6a408b800d022a 0x26624c87190dfa 0x1bc355841111e9 0x26438480e700f6) (w 0x6a63908a870e0a 0x354068895d0d55 0x44c49b465b8472 0x14bc4ef46d1822e))) (q (q (w 0x196c4b049378e22 0x196e30b85ad126e 0x2432549c5c9126d 0x175c3868715092e) (w 0x16b4549865b0bb2 0x364227465b8bba 0x2a5649187149527 0x20aa553c5cb1315)) (q (w 0x213c13d482b81ba 0x43c12f88d1031e 0x2b762e982390e36 0x2b862e5865b0e4a) (w 0x23444b6884f12e9 0x174c11c871b021e 0x29fc2d549758b96 0x52421884d908da)))) (q (q (q (w 0x97c468829b09ba 0x25d4355841104ba 0x1c942e985ad0472 0x1c2457085cb0cb6) (w 0xc44346864e8293 0x61426a853900d2 0x11b417589a70436 0x2400281130856)) (q (w 0x1bc42d681170222 0xd7432d872515ba 0x172c12e829b063a 0x1c2411c895d0e22) (w 0x257428c40058292 0x172c0a48add0472 0x1432d87250e12 0x2610e89ba800b))) (q (q (w 0x243788513126d 0x2b3c38841498b5a 0x16b408b8111052a 0x1600281490e0a) (w 0x52608b8111159d 0x14004c0090de1 0x1c142888a94800b 0x16bc08b81130292)) (q (w 0x1c8411c884c89b3 0x209441a44dd800a 0x1c842e28adc8a73 0x143c54a4005800a) (w 0x1439284d90e22 0x45c08984dd0e12 0xa6c48440058012 0x35406886aa89b3))))) (q (q (q (q (w 0x1b44005870489bb 0x1764386858d0472 0x2e14a85d70e2a 0x1634005898b09b9) (w 0x594155400b8472 0x4e403c8259033e 0x1438d810f09ba 0x68c0e8877c8cb7)) (q (w 0x43c09c807904b2 0xaac12c468d8e36 0x196c0fc871b021e 0x164c05b477d8016) (w 0x25b40df829312c2 0x1a34355877d0266 0x7e4002871b021e 0x196c13f816b04c6))) (q (q (w 0x269a002c00b0472 0x5c448f400b8a5e 0xb762d882dc8cb7 0x10f2002c0050011) (w 0x25bc38a468d9026 0x1df6089832d0692 0x45408980cd04dd 0x213654286f89027)) (q (w 0x6400f80230d55 0x24de20689ce923f 0x25d637c82c315ad 0xa6c3094005800a) (w 0x15d4175846d0a5a 0x262e11083f5097a 0x28a24ddc4150d55 0x44c4914a29898a)))) (q (q (q (w 0x19fc2054923822e 0x152c24686308817 0x2a161ec801e94ff 0x102a4b9c41112e5) (w 0x1451e440b88b2 0x140c1ea8354947b 0x35403680e0952b 0x1e412086aa959f)) (q (w 0x5b456780e104fe 0x30430a4ad78bae 0x10d4196835915ae 0x3921accacf06ba) (w 0xebc27146158182 0x2b760608aba95af 0x1437a85bf0291 0x214e14d885295c3))) (q (q (w 0x151a578c2cb0c41 0x1c4257cc3bb03ba 0x2b841ac87150da6 0x2b7407043598da2) (w 0xd6438280850da3 0x1be430a826e86b3 0xd6608a811306b2 0x444089805f0309)) (q (w 0x2641ac86f10da2 0x16842184099947a 0x1c1456f84dc86b3 0x204c37c8a870352) (w 0x1c8404c87090912 0x2a1c3824099947a 0x11f204cc09911f6 0x26400441a98746))))))))) (q (q (q (q (q (q (q (q (w 0xf042c088848133 0x175c32d44dd9466 0x12341ef84ba8c2b 0xf4c0b683568cb7) (w 0x5243be87048da3 0x1bd42d980990e1a 0x25d406c844f000a 0x164c2c680990e1a)) (q (w 0x170c38485c10e22 0x30406c884c8293 0x204e38d891e8e13 0xdda404c4c51011) (w 0x2cfa426c31f00f6 0x104c54248fb81a6 0x252c406844b1082 0x213447d86ab01ae))) (q (q (w 0x175426283490a02 0x247e04c870d0e36 0x7c43589230e49 0x112c1bc8841079a) (w 0x1c6c06b834b00de 0x247c38a80990e1a 0x21344dd844e8e37 0x45c08984f9065a)) (q (w 0x248c39285d10e36 0x264386891f0e2a 0x36413786f88e37 0x454089871b0182) (w 0x1bc238dc0990e1a 0x1bc602f8085140e 0x21d425788131082 0x24643be854b10d6)))) (q (q (q (w 0x174438d87110226 0x26438689230e4a 0x264384870c8e23 0x104c1e688128e13) (w 0x2104384880d0896 0x1c341a486f106f2 0x1bc638887150132 0x154c1d3841f0815)) (q (w 0x186c25b83630b16 0x113c392848d065a 0x16842ed85e9089a 0x45c00681150b2e) (w 0x26438687190dfa 0xfbc00286f50b66 0x102e23684bc801b 0xa6c1f7800d0c1e))) (q (q (w 0x454384825504a2 0x1437a85b30222 0x5243788705001b 0xc9e01d83268de3) (w 0x1437a85b313bd 0x1bf42d089288dfb 0x34382850d101a 0x45412881490536)) (q (w 0x16cc04c870d0222 0x1c2437880050dea 0x12b42578812801b 0x183c40c862b076e) (w 0x94427b829b0a96 0x45c08881150226 0x174400286f50b66 0x1c942f480990e1a))))) (q (q (q (q (w 0x52400687151246 0x2bea002ca3d0e42 0x1b4413f400d821a 0x10544898241089a) (w 0x2ba404280790d56 0x21bc37c85d901ce 0x1c3408a81130e12 0x1e407341118132)) (q (w 0x43c06c898d0227 0x45604c870d082a 0x9040b581130719 0x12bc41a82791026) (w 0x3643fe8627095a 0x264386810f022a 0x25d40888725000a 0x2662468aac800b))) (q (q (w 0x1a8a002c0050011 0xbd434f400985ea 0x44617a84c2821f 0x28aa08ac5cb1065) (w 0x17240a041178b96 0x5262e38ad08283 0x20aa158c5d90561 0x147423244c38bb2)) (q (w 0x1a7e287880888cb 0x2962351c5bd0eb9 0x844b946ab8b96 0x1bc62ec8aae8da3) (w 0x1ae237ac5b71195 0x16ec32546b98a3a 0x1be64c789e48c97 0x1c0a37ec1c90ee1)))) (q (q (q (w 0x16d450647038b7a 0x1c262db87e68e0b 0x291229dc1c30a75 0x864539470d8bb2) (w 0x1c562e78a348e23 0x141628285990a11 0x1aaa14cc23d0531 0x16cc41d45098822)) (q (w 0x1c161d187048d57 0x14ea384c47b0e11 0x26f4210453b8b6a 0xf8403088770db6) (w 0x2ec1b1836507d2 0x11d41c44719800a 0x13044bc471b88de 0x287c2d088ea8e43))) (q (q (w 0xad4244860f0c22 0x76458184308e4b 0x20f450f86110b42 0x1d762e18489056a) (w 0x9523b8caf90205 0x14560477d8256 0x109436d871a8fcf 0x202600285bf115a)) (q (w 0x204e142828704d5 0x79c0f188c509ed 0x20ce19a84f49057 0xffc4cf483b8982) (w 0x16aa41ec43b06c6 0x22ea426c5e90ba6 0x1bfa462c0d910ce 0x5ac0cf45798af2)))))) (q (q (q (q (q (w 0x34c36346ff80da 0x14c426848cb81ae 0x15ec181c30311d7 0x104c229491f8b0a) (w 0x8d413749238ba2 0x195c05e4929818e 0x4c205ec0050c76 0x34c07249738386)) (q (w 0x127c24c87bc92eb 0x218a4c7c4b9131b 0x218e06684a905a6 0x14224ddc8830f11) (w 0x149c48849bd8532 0x277e2e7850b1223 0x27960f081ed0ae5 0x1ae2503c5811461))) (q (q (w 0x28362b78573038e 0x287e02c805d0895 0x13602680510895 0x134c1d485330af9) (w 0x186a515c00509aa 0x1872518c5e30942 0x1a6c19f42918522 0x1284253857c9467)) (q (w 0xe8c25c44a1800a 0x142ac44a78976 0x54600281508ab3 0x18ea4bdc00512f5) (w 0x14008463b800a 0x18fe002863e8023 0x192243bc00510ed 0x143204649800a)))) (q (q (q (w 0x191e00286468c83 0x19ea33cc0050cf1 0x1433a467b800a 0x191600286448ceb) (w 0x285a338c0050ce1 0x142be4a17800a 0x28d60028a488afb 0x1a42341c0050d05)) (q (w 0x1436d4691800a 0x1b6e1f0857c800b 0x28f6323866d02c1 0x6a433fc67f0d59) (w 0x1ab623184b28353 0x19e2514c50d1451 0x32c21e4a458c8e 0x29661f787969493))) (q (q (w 0x1bb2542c07f0335 0x1932557c7a107e2 0x191c3324ac18c76 0x2b861f7857295bb) (w 0x162c50b845b14f9 0x29f63248388942f 0x10542ec80db0899 0x1674288850295d3)) (q (w 0x76c0814af98b4e 0x46c0b441db83ba 0x2bbe06c8aee82d3 0x154c30d83c30add) (w 0x2c4605580bc95f7 0x2c7624a848f0d41 0x9e445d8165112d 0x2cfe4278634912f))))) (q (q (q (q (w 0x20725a1c30114f9 0x5b4285481d8bae 0x138c19384e4968b 0xc9e29485250722) (w 0x11b423b86110fa5 0x170c3064b478a4a 0xd52306c5250a56 0x139c3e14b4980a2)) (q (w 0x266e2eb899a9697 0x97456c85a911e5 0x7925a6c5cb157e 0x66629485270332) (w 0x796281805d0a01 0xcfa5a7c48d14c9 0x9fa5a8c6a10d2e 0x5541354b5381b2))) (q (q (w 0xe5c2588a6496ab 0x5540c34b578736 0x2d561168b5496b3 0x2d6e06880d50d11) (w 0x149418d85c709c5 0x125c3464b5d8a52 0x14dc2be4b5f8a9a 0x2d8e258863496c3)) (q (w 0x14ac20685d90b55 0x2d962e582390a52 0x28ca5b3c5cf0c59 0xcb431e4a338c92) (w 0x18f62eb850b0506 0x138a5b4cae70fa5 0x14940da84e5028e 0x30446041478a52)))) (q (q (q (w 0x2dae19688be9183 0x20e25b6c6350fad 0x10f241cc68916b6 0x1640ba4b6f818e) (w 0x6d4288822682eb 0x34c0734b718372 0xbfc1828b4a96e7 0x4340714b4b8a4a)) (q (w 0x6e40da822696eb 0x23f62e788fc96ef 0x2de610285270a56 0xb9c3e9829b0c19) (w 0x15cc2ba86190a5e 0x143c3e1863707de 0x18363eb8b77040a 0x5b45bdc8470ed5))) (q (q (w 0x1e7c3068b7d8a06 0x125c3dc85d513fe 0x14a42938b790fae 0x2df2306cb77040a) (w 0x81424b87b90baa 0x2de6294852716ee 0x14ac5bc88fd0fad 0x233247ec527040a)) (q (w 0x1ee42ea850b065a 0xfbc2948527092e 0x1f5c54889de96f3 0x1f0c18283ef16f2) (w 0x2dc428781930f3e 0x6d430687ad11fa 0x2ddc29481bd0e3e 0xb8c14d8ae68c1b))))))) (q (q (q (q (q (q (w 0x18e41b183050f5a 0x277c53282b9065a 0x6d430b85cf0c6a 0x6f438f85270a56) (w 0x64c10285290a4a 0x2ddc1f7850f0f86 0x1eb247ecb710f3e 0x1f4c38d860b0b86)) (q (w 0x155429785330cf6 0x2b842ba846d0aa6 0x1f5c31b8a25096e 0x1e7c3e183ef11fa) (w 0x146c2958b710a1e 0x2ddc10287870a4a 0x206c272460d8c1a 0x14940de81b90f86))) (q (q (w 0x149c4cd481b8a52 0x1f5c5bd88fd8a52 0x266e5bb82050c1a 0x1d5246ac8d504d5) (w 0x223c14d8a6584b2 0x140c15c814d05c6 0x266c2e786350332 0x14ac30688fd0ed6)) (q (w 0x2ddc10285290a4e 0x1f5c16288368333 0x724338460d8b9e 0x178c0b08a2b0cd2) (w 0x11c2a985550afe 0x2cb45128621103e 0x146c16288d50fea 0x5f427782050f0e)))) (q (q (q (w 0x1f0c2d78199091a 0x2c1a41bcb770a1e 0xb1446a499b840a 0x209413c4a918fae) (w 0x2a744cd876b02da 0x266e0cc8b77040a 0x14a429385d71689 0x277c41b87d6968b)) (q (w 0x1c7c29381b50a0a 0x2d143b58529037a 0xe14548471f96ee 0x1dac38f814d0326) (w 0x2ddc2948527168a 0x39a38fc199091a 0x1ee4246836d0182 0x6641a4814d0322))) (q (q (w 0x266c5b888fd0ed6 0x140a1b6cb770e3e 0x1ee43b5836d0c1a 0x266c5b8834911fa) (w 0x664246871f065a 0x666294852716ee 0x14ac31b8b1f1289 0x185c0cc87cb0a4a)) (q (w 0x2a3c546857c86db 0x15fc2f183a5039a 0x259c2b98a410b06 0x1e1c28d854d0fe6) (w 0xb140cc87cb040a 0x2d7a306c205165a 0x18842bf84f50872 0x6643e5854d0fe6))))) (q (q (q (q (w 0x6645af87ca8e3f 0x23f649f8430906f 0x14ac14d82a316d1 0x34c344493f8a4a) (w 0x22bc1bd494581ae 0x135401d83050f3e 0x6d409081970296 0x1f2c3e184c1048e)) (q (w 0x11b449f87ad0332 0x149415187d30c26 0x28aa0a5c52b0536 0x12dc2a7855108be) (w 0xdec19683df09ea 0x10742c5808506ee 0x1e1c28d8249049a 0xa740cc87cb0982))) (q (q (w 0x184c236893f0f5a 0xa6c29282a30fa6 0x15d20cbc2ff0a56 0x133c593820507be) (w 0x2d2c3cf81971162 0x24fc3d685b305fe 0xa8c3e9861308da 0x65e295829b0a4a)) (q (w 0x65c26a824d084d 0x14ac309846d0296 0x1f0c26085b30a4a 0x1f4c14d81990f96) (w 0x52e49f87ad0546 0x65e0cc8a1b0f95 0x21dc2a8815b1231 0x100c3c3851b0afa)))) (q (q (q (w 0x109421383ab032e 0x1354268824d0256 0x6643e584c10b66 0x24fc3d6829d0542) (w 0x27404d81028257 0x6d4114808306f6 0xc143cf82ff0372 0x12dc4308b4e8137)) (q (w 0xdec1bb83df065a 0x11b430082290106 0x1f2c0dc81b50136 0xc143cf82ff0332) (w 0xe2406286488137 0x1f0c2e4881a82b7 0x8a621c8270832f 0x134a126c22b0f05))) (q (q (w 0x15f220ec1c9039a 0xa8433d445f83de 0x165413d4601853a 0x22c604083789037) (w 0x1f824cdc5c709c9 0x280c4374a918596 0x2d743e14a0382aa 0x2d162d885af0f5a)) (q (w 0x12c25a7c3050e41 0x12c61cd839701b2 0x18d2560cac100d1 0x1dac2e982790962) (w 0xae4293852b0586 0x11cc2fb44b19172 0x18343eb48b98bbe 0x16541b6460d8962)))))) (q (q (q (q (q (w 0xdb614d84b10fae 0xb8c1b682df04f5 0x8140de81b90596 0x1dac2ec84b10fae) (w 0xae454f436d8c1a 0x12c43eb871f106e 0x1ee2306c36d0f72 0x12c43eb836d0e3e)) (q (w 0x1f5c306876b058a 0x8a446a436d8962 0x8a60aa82c51406 0x5e2258c93f05d5) (w 0xac2027c04f0322 0x5de0bc817700ba 0x1d520c8c05d1611 0x1a2413a8aa70962))) (q (q (w 0x5ec1ab8913089e 0xe5c0dc81770322 0x17440cc836d040a 0x62c2724191881a) (w 0xdb429485250326 0x1f0c2e382270563 0x5340dc81b51272 0x1ee40cc87cb06da)) (q (w 0x241a0c8c79f0322 0x53419a84f90afe 0x1e7c0c887d706da 0xac2258c1990f96) (w 0x24843e1460d8b8e 0x1f2c1b6814d0c1a 0x5dc0c887d70332 0x6640dc84b10f72)))) (q (q (q (w 0x19ec361417786da 0x15f415e82e68323 0x12ec41484570536 0x1e1c28d852b097a) (w 0x24642a883c9040a 0x14c4299837907be 0x1f4c2e18b4509a2 0x5dc1bb82ff13c6)) (q (w 0x25bc19681b9009e 0x13041b6814d0326 0x1f2c5bb860d0f86 0x1741ab404f8332) (w 0x6d40c9822682ef 0x942173c36d0372 0x1d6c2c18b4b0242 0x1f4c23b82a30bf6))) (q (q (w 0xc9c2e485c10eaa 0x1eb42d8879f05ce 0xcec4404327809e 0x15fc2ef87e709f2) (w 0x17fc01880b90752 0xa8c321875b0bf6 0xdb40a687870a36 0x13242d881990f96)) (q (w 0x1eb423b832706ba 0x20142724199809e 0x14940cb85c90e7a 0xdb40a682050a52) (w 0xac40a341978992 0x1d540cc87d30b82 0x1f0a0a3c2e7032e 0x15f2095c1470256))))) (q (q (q (q (w 0x1e1c28d81978aa2 0xa6c04d812a8333 0x17342c687c30f5a 0xbac0278147048e) (w 0x814175404f840a 0x64c0a3804f0296 0x53410288950e7a 0x13e0a387c306da)) (q (w 0x26e3e985c50c25 0xdb40c5804f14c9 0x13c14d82ea809f 0x6e40da8227040a) (w 0x4ae2ee85f8809f 0x15f20a3c1150f59 0x24d20a5c5330a62 0x484275418b85fe))) (q (q (w 0x89e23b8a6c8327 0xac626a8a9709a1 0x28d2173c47314a5 0xbc26a43278c8e) (w 0xdb615f8a408677 0x17da258c21d05c5 0x15f22e6c5df08ae 0x864171460d838a)) (q (w 0x174c5ab4643854a 0x11d425e471f8fae 0x2486107857c906f 0x1f5a501c2a1053a) (w 0x19c43344a65893e 0x17dc1d1856e94db 0xf1c1b14a978a6a 0x2c262ea87ca953f)))) (q (q (q (w 0x58254fc3c3153d 0xafc33c4a6d94da 0x249c3f94b458592 0x1cc5ba49278a9a) (w 0x2d5e2f287f29697 0x1eb201bc0370855 0x8e44a78b5b154e 0x2a9e10e8872929f)) (q (w 0x218c3b54b5b8fae 0x12ec1f886ea96bb 0x2d6e5ad873c96bf 0x253c40e8ab90f95) (w 0x2d745ad87d70472 0x15fc27b494f8fae 0x2d6e2a6890d1573 0x129c5aec3c50af9))) (q (q (w 0x188442a82a113fa 0xb2c48488731596 0x125c3c3851b144a 0x253e4a787550fae) (w 0x196633a8659017d 0x149c29582b916c5 0x10d42e9839b072e 0x212c31c439b929e)) (q (w 0x253c30b84350e3e 0x15f44e187ac8e3f 0x714107893f053a 0xba417284a707ca) (w 0x12643c3851b1596 0xe6e38f87550736 0x1e0a38fc07901c1 0x1fde24c80cd0fee)))))))) (q (q (q (q (q (q (q (w 0x1c6a1cdc39b0ed6 0x146c25c84bb07ca 0x33c320494f8f0e 0x2da642587d296c7) (w 0x9040b581130d11 0x26dc39e827d04f2 0xe6c3dc85d901b2 0x1daa5b8c2e50572)) (q (w 0x9425b8cb710fb6 0x8b4171888f02fe 0x1f2c223850a96ef 0x1f5c0aa85d10c6a) (w 0x3040ba88c104de 0x14a40dc85270a56 0x142a0bac76b0e7a 0x5543e585d516d6))) (q (q (w 0x1ee42948527029a 0x11dc5b444478736 0x23065b287ad0972 0x5543e585d5137d) (w 0x26fe2948527029a 0x71410384770d05 0x1cf428d82e90972 0x2d94236814696cb)) (q (w 0x1cf44df88130972 0x1d54460876b0586 0x111c0c082e8828f 0x1dac161873d088f) (w 0x2da61cd87b91182 0x2dc45b4881316c9 0x1d54460876b0586 0x12e2460c39b0f72)))) (q (q (q (w 0x23043d6811508da 0xe6c3dc81470f3e 0x26a0a3c75516e2 0xc144d6822708da) (w 0x1e7c19489550f5a 0x1ee429283910a56 0x1aa204dc7c30736 0x96409c809b128a)) (q (w 0xa6c1cd87b915ea 0x26e3aa814716e2 0x6620a3c2c316a9 0x1f2c26084f51436) (w 0x113c40687c3065a 0x184c2c685930b82 0x12e4253846d08de 0xe6c3dc85250a56))) (q (q (w 0x1f4c14e82a10536 0x2dc449f87ad0546 0x53446741998136 0x15e438c832d0a16) (w 0xc145a789790f96 0x14a428d8527024e 0x2b22113c5b30f0e 0x14ac2e0861308da)) (q (w 0x89a292c29b0a4a 0x14943e18b4f1612 0xa8c3e9839b0f72 0x26c5b8893f0f5a) (w 0x6643cf42278e7a 0x8b40ba4199844e 0x66406c82db0ed6 0xe6c3dc81bd0372))))) (q (q (q (q (w 0x8ac44e41758136 0x13c0b584c30336 0x15f2027c06d0b66 0x89e4f9819987ce) (w 0x129c086846f0dd6 0x21407184b90976 0x20e21f3c7870a36 0x12e2261c27902d6)) (q (w 0xd5c3868627168e 0x2dc40e827f01e2 0x14ac34484150482 0x130c1cb81b90a4e) (w 0x144a743978bb2 0x1e1c1cb803f009e 0xe5e0868b5e809f 0x1e7c1cb871f009d))) (q (q (w 0xf840f0857c809f 0x12ec25382e908de 0x223c3c3851b0972 0x1e7c027876b0586) (w 0xa6c1cd87b907ce 0x24fc3d6829d0542 0x13e0ba809b16e2 0x30406c8aeb0ed5)) (q (w 0xe6c3dc809b009e 0x26e0e68574809f 0x176413182b91149 0x5d639e839b0f72) (w 0xd242c384f90f95 0x26fc225826b065a 0x13c246839b0f72 0xf9e1828806872f)))) (q (q (q (w 0x1e7a261c49f16d9 0x111e1618397088e 0x8d40308063064d 0x9ac0c281830466) (w 0x146c12c8121088e 0xb0c1cb879f0f0e 0x1d540ba876b15ca 0xae426141758e7a)) (q (w 0x13c24685270a56 0x22941cd87b90bb2 0x111c44743278e7a 0x5d4193876b0586) (w 0x14ac4fb41758e7a 0x12341cd87b90a4e 0xe5e5328327809e 0x1bac08183f10815))) (q (q (w 0x38403c807f011e 0x261a0dac391036a 0x127c3eb83270572 0xc9e027810d0dd6) (w 0xb9415c8acf1071 0x3840da80790536 0x1764354879f064e 0x5d60ba839b0f72)) (q (w 0x6f40dc82db072d 0x5d60ba804f809e 0x1ee40ba80d9009d 0x2ec320404f8736) (w 0x1a74091867882eb 0xf2c1e18572836b 0x10ec0248b108373 0x6f600384010fca)))))) (q (q (q (q (q (w 0x8dc145828705c5 0xc2c5138420846f 0x6ac339858a8517 0x11bc35041ab8a46) (w 0x10ec25384b90782 0x29f2193c4010976 0x5544d989290a3e 0x6240f081628723)) (q (w 0x12c0c24397830a 0x184c2ed861a8097 0x111e2f085f88737 0x4c40c381a502c5) (w 0x162a261c39712e6 0x199426144f98bce 0x146e31f86470cd2 0x9fc2eb85d30f9d))) (q (q (w 0x191c10e82368a4b 0x8de260858b015e 0x7a4293c2a905c5 0x60c0b181a7034a) (w 0x13341cb80690436 0x162c340866f0ca6 0xcfc05786950d36 0x12400382371466)) (q (w 0x48c29342378876 0x99c1198a350306 0x1a1426081550b16 0x8dc06386471466) (w 0x11cc21d8049000e 0x10042d8838108b6 0x8de182830f0fca 0x108c1d3800702b5)))) (q (q (q (w 0x1004212830f0092 0x46c4b6415b8b62 0x99e02782390a4a 0x56c1e483c11675) (w 0x16c42118425046e 0x56e200843b0fca 0x28ca11bc06f0d89 0x2bc00881ab0722)) (q (w 0xe0c1c385210b16 0xc3c182815b0a46 0x108c21283a7000e 0x100421d80490b62) (w 0x19ac26140118fca 0x56e33b86a10cc2 0x1f9a0d5c21d0311 0x19bc2614381818a))) (q (q (w 0x43e088810f0cc2 0x56a088ca5f0a09 0x2bc087858b08b6 0xe9c1c040af8a36) (w 0xa7c223410f8092 0xb401981aa82b7 0xd8419a80ae8703 0x16c41c0810f065e)) (q (w 0x2be02483a70802 0x43e183832f14f9 0x10940038997015d 0x100421d85b10846) (w 0x26e2008c0110fca 0x4600880af843a 0x162a1b0c84b0edd 0xe0444043878512))))) (q (q (q (q (w 0xe0623783a7000e 0xe465ad896510b9 0x622261c1730a0d 0x87428dc029005e) (w 0x162a008c011037a 0x15ba0dec5230a42 0x19d2293c3c10792 0x178c1c442098412)) (q (w 0x14a6310861f0792 0x622295c5550c41 0xb3451145e78ada 0x19961e084ba859b) (w 0x17962f282850c3d 0x19ce51086650e35 0xcbc19a869d0011 0x2434e84f88013))) (q (q (w 0x174c14144f9865e 0x82610982088d03 0x8240f08ac10309 0x61600386410cea) (w 0x13c42c5824905d5 0x7ac08442098306 0x6140c1410983d2 0x1f9a0a8c00702a2)) (q (w 0x7ae2118425074e 0x84e22d82890d4d 0x926135828d0b15 0x100421d835f1595) (w 0x14057871a851b 0x16c41468421084a 0xcbc3f28049000e 0x94a146c4010876)))) (q (q (q (w 0x43c11884f9070e 0x1421284010012 0x100423784750e36 0x19941c04387865e) (w 0xa3405784010876 0x2ec32083268703 0x10ec02480070156 0x82222dc7e50802)) (q (w 0xe0c0de8a330496 0x1c2d8845b0a46 0x2ac200843b0092 0xa3410e80bb0fca) (w 0x16c42008381084a 0x1f9c1d084b6837b 0x108c21080ab0176 0x12400385b1037a))) (q (q (w 0xa343f284010876 0x227c4f241bd8022 0x19e40c2869b112a 0x8bc324864702a2) (w 0xc3c18281cd0462 0x10943818255049e 0x16c40938a01000e 0x2b04066839682a3)) (q (w 0xf241978573043e 0x107c38d87210782 0x1c31f8669000a 0x1240a880bb0172) (w 0x2804200843b0fca 0x28520c2c1270b62 0xfd444f8ac10bce 0x49c0c288ad096e))))))) (q (q (q (q (q (q (w 0x1434d80b90176 0x12400381bd02a2 0x443f284010876 0xc0419b810e8023) (w 0x10fc022804a821f 0x3c405b404b8196 0x3c61d485748197 0xe6275803903a9)) (q (w 0x3c64d780f10711 0x54619b806106c9 0x420c2c0d50d89 0xa41b440118932) (w 0x75610e8574837b 0x6fa0c9c52d0325 0x13c43e41bf809e 0x92e02782ae8413))) (q (q (w 0x21ea146c04f0555 0x13c14b42ab809e 0xabe027884e852f 0x25b2156c04f0559) (w 0x13c45d4337809e 0x6602780188703 0x8a00fc04f003d 0x13c5214023809e)) (q (w 0xe860278780872f 0x2cfa278c04f1189 0x13c0b444f9809e 0x13e027889682d3) (w 0x2f2124c2330491 0x27bc3e840bd800e 0x7260e489c88bcf 0x1b3a344c5e113e1)))) (q (q (q (w 0xb0433c46a78032 0x269c48e85fe8dd7 0x76c2a3470d8a5e 0x76e08186130776) (w 0x76a38cc11904bd 0x76e15a85e90b8a 0x1a9e011801f0d4d 0x1c7e00c80230d61)) (q (w 0x1c862ce823b12fd 0x57a39ec58d1041 0xa8c2ff415f941e 0x1dae2c182508eab) (w 0x19e23c0c50f1655 0x17ea3c3c29d0542 0x47438c479f8ed6 0x1714390825e8e33))) (q (q (w 0x22404585468e43 0xb922a3c1030c26 0x4ec3c047ad853e 0xa3441847b98b92) (w 0x25f23e1c2d9055e 0x285a369c32d0da6 0x19041188253053a 0x1f2e212830f0982)) (q (w 0x22f23e9c661025d 0x1f623ebc5c90276 0xeec04747e786c2 0x168c09985470c26) (w 0x97457a810304b2 0x23e2e282b50502 0xeee2d88305070d 0x13a403c3d50c55))))) (q (q (q (q (w 0x84c2c5404f855e 0x2022109c649099a 0x10041c3832f0776 0x84a1c3c4770b62) (w 0x109412a82530efa 0x174c3e182628427 0x1cfc391876d0eae 0x12ec1fa86d88777)) (q (w 0x133642580e5021a 0x43425d83f50dad 0xeec06084cd01ca 0x1f9400880cd0182) (w 0xeee24c84b908ee 0x3bc084855109ed 0x93c11782a10afa 0x109401982550af2))) (q (q (w 0x19045a8865f000a 0x31419383c1135e 0x10ec02480071596 0x11bc3f284010b62) (w 0x1241c384b908ea 0xeec200843b0fca 0x1600384990972 0x1bea084c0cd1575)) (q (w 0xc9e08e811b10b2 0x1e437282990049 0x1db214cc06d00fe 0xcc0f54185830a) (w 0x109421182550426 0x84e2a58b3483d7 0x1c7a12ac2411039 0xd843ac43bb803e)))) (q (q (q (w 0x42452387e686c3 0x12e2084c0050932 0x10ec0248791070e 0x4243ac87e50802) (w 0xba21c3c499000a 0x1d62266c2c1041e 0x1264002810908b6 0x144c1ba8aca88b7)) (q (w 0xce435087cb0f8e 0xbfc024832d0f22 0x11bc3d18425074e 0xdd620085b10846) (w 0x144440e85a70f1d 0x116c52383748af3 0x1dbc2bc87cf010a 0x100421d832d0f46))) (q (q (w 0x4243ac87e50182 0x1400887410932 0x94c15181ea86eb 0x16c41ba822d018e) (w 0x100421d80490f22 0x1408487590fca 0x161c3845b0932 0x5b41be41098952)) (q (w 0xdd642e875083d7 0x9721c3c3071685 0x25c439f85c509b2 0x6f222dc72b0472) (w 0xc3419f842507d6 0x19b433e863f0d32 0x13cc0f681610cd2 0x188446a85e30792)))))) (q (q (q (q (q (w 0x44162881f018e 0x16c4200843b0092 0x116c0dec0050fca 0x14008872d0212) (w 0x116e2aa861c861b 0xa6226cc6a90f31 0x12ec1f8890704ae 0x2c4420f80e7005e)) (q (w 0x12417880c10972 0xc3408487e50876 0x95e00285b10802 0x95c212835f0975) (w 0x4242d884010876 0xa54354875e84af 0xc419d429989b2 0xa6414583890c92))) (q (q (w 0x15fc2f186210792 0x30418689070596 0x100421d804905e2 0x1f9405582570b62) (w 0x14a2145c0050212 0xc3c16580c50c92 0x12417880c10532 0x10941d384010876)) (q (w 0x16c4200828b05ba 0xc3400281090fca 0x4ec595425784ae 0xbc40de82568517) (w 0x6f620081090876 0x135415c857f0c3d 0x5b43a7802f04f2 0xd744be86d31622)))) (q (q (q (w 0x6f43a187290e8a 0x109421d80490182 0x4243f285b10802 0x1d2212bc011000a) (w 0x4439482570d52 0x6f408487e50182 0xa6636988b284af 0x30400886a90e51)) (q (w 0x100421d82990fca 0x95c00887290e86 0x1443181bd0212 0x72e0e58250837b) (w 0x19ca12bc5550ae1 0x2e405d80490c92 0x10043f284250876 0x4240de80050b62))) (q (q (w 0x21242bc4299800e 0x11bc062810e85bb 0x100421d829905de 0x1882087c1090fca) (w 0x2422178cb450ab2 0xbbc34e82f10542 0x178c48342f1874e 0xbc619c82f0861b)) (q (w 0xc34178866516a1 0x1241d382ef144a 0x10043f2843b021e 0xa6408481bd000a) (w 0x43e33586a0800b 0x1600281090971 0x186a084c3a306c5 0x1428f85230952))))) (q (q (q (q (w 0x5b427b87c8837b 0xa66290851f029a 0x1cec3f280c104fe 0x1264178c011000a) (w 0x1d4c3b485d30472 0x6f600281bd0faa 0x1f2418287b90f81 0x1cec290851f1066)) (q (w 0xc3617f8011000a 0x148c28e84770bed 0x28fc59087c08677 0xd7c2e487c086bf) (w 0x1714145435f947e 0xcec18787d10f82 0x1f243ce8a330a22 0xd7c27b82ff061a))) (q (q (w 0x162c11582690876 0x10043f280c7019e 0x147c1c185230b62 0x6f424c87850a42) (w 0x44002873b0ea6 0xbc42e987d48023 0x8ac28f84990c36 0x148c2c5822d0ed2)) (q (w 0x4429085b10802 0x2a542834005800a 0x6f62b285028023 0x2be413c82010ac9) (w 0x9a60b68579103a 0x962145c4990971 0x1b436242f1856a 0xa3412c430d80f2)))) (q (q (q (w 0xd7e29a8b608677 0x28f21c1c5b70841 0xf142b843a393ca 0x83c12b44018aea) (w 0x13662a585048953 0x5ea294c55d06a9 0xf5c1b9417b83e2 0x11ec239857c83e3)) (q (w 0x11ce19684d887af 0xdf411f891109d9 0x89411181be88f7 0x13b6331864e89b3) (w 0x1baa29ac2211561 0xb2c42e45598576 0x184429686a28acb 0x10f406083908af3))) (q (q (w 0x18b41ec81568723 0xbbc1c341578bd2 0x93c4298702870f 0x197e2af85028c5b) (w 0x4f618f813d0f01 0x141a332c1f70c29 0xd1428241bd837a 0x6400f86b4868b)) (q (w 0x5a432f46698046 0x221a0b4c5cf037e 0x534239465f8632 0x1066233841888e7) (w 0x1e1a233c56311b9 0xe9435c46738c8e 0x1bae1d787928da7 0x182a0abc15708cd)))))))))) (q (q (q (q (q (w 0x151430844678dd6 0x2dd22a2c24b037e 0x83c3c346eb8182 0x18562af86148df7) (w 0xef20cbc54f032d 0xc6424583f90116 0x12b449143198a7e 0x1e062ea8a288e3f)) (q (w 0x1c923c2c23912b9 0x16b444c47258b92 0xbce17988768f73 0x13e22dec5bd0ef9) (w 0x175453444f98ba6 0x1f2e0038ac08efb 0x24ca133c61704cd 0x16e454c47e58b6a))) (q (q (w 0x1d562dc87548fcf 0xa9a3adc5b70eb5 0xbd400442a78b72 0xbd628e835e8013) (w 0x65a0a5c51d0295 0x16b42fd41978a3e 0x5660ac882a86bf 0x3c226ac5bb09a9)) (q (w 0x16bc38640f185de 0x20265008a2a8e1b 0x20862e282b51059 0x10c426f81d91605) (w 0x9742d186130b52 0xad412c85c50912 0x1c96392875c89bf 0x3c2004c5210011)))) (q (q (q (w 0xc1448b40f19372 0xfac0318a7c8ebb 0x182e1d9860a9057 0x165e2cb85a30505) (w 0xd92418c1cd0ae1 0x156a415c3631056 0x83c33d41918322 0x11cc31048398432)) (q (w 0x11ce24b888511aa 0x21262cc85a704f9 0x183a427c46d0515 0x5a2429c59f0b22) (w 0xabc1be85a7047e 0x1fdc3a1416982da 0x18b6093862c90b3 0x1a7444f84590875))) (q (q (w 0x10c0b144598d32 0x1fa41e4845e82c7 0x10f4220868d080e 0x117e24b8a25094e) (w 0xe6e29685670735 0xba234cc2071495 0x2d1437dc2e50df6 0x1314286887090ef)) (q (w 0x21ee0f981be90e3 0x1e3a43ec2191689 0xbaa17ec2fd05f2 0x1e1a3c7c2e510fa) (w 0x21de43b878f034a 0x125c43b83e508b1 0x142c2d3837c90ef 0x1fa4196854b0572))))) (q (w 0x175c21e84410d1a 0x125c3f484728d1b 0xd96196836488e7 0xbda43ec21b0311) (w 0xc841ce801f0046 0x881864a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(3,67),(4,30226798351064124178899015),(5,68726255484964),(6,11342626961),(8,609136625549358436973267959942),(12,119860593524869),(15,119860593524871),(17,119860593524883),(18,657604719426961424),(27,120960574365829),(28,604186074244249544311061151885),(37,391858250309730311),(38,122060220211335),(39,9408663730893022838934),(42,13825794191),(50,40136738152465),(62,8523301078498788278405),(71,1139531664151879840),(72,1491011),(74,67623992123440),(76,1826889),(77,43984559145005),(87,876585),(88,125906363785380),(90,100067639189659),(94,234198726703366148),(101,76774538038325307646328979),(111,117659959222405),(118,1031445275377049801),(120,1837518131225468976),(121,450577),(123,1108007568822427798),(126,990911775527551116),(132,418877101442646084),(135,10884056434532395089986),(136,70126220825214540153864254),(137,11342626949),(138,120960709206197),(139,990910129817288885),(149,572025879938302012),(150,10773132750418941878276),(151,10773348923201055662084),(152,10773348927599370608644),(158,9003051565391755419781),(159,12148121733),(160,125906363785389),(163,56628540252201),(164,1031445275242807497),(165,32946955232168386186657838),(168,391853304319385607),(171,77380661434359820144066734),(172,56628540219439),(173,68727262249019),(175,88859848212345678522023959),(176,10847144907794660253702),(177,10847144912193109417993),(180,77077581330114941900103842),(186,119989023840511190087385094),(187,1035941177416278183),(188,1035923583082487942),(189,1035927981732978822),(194,9297839136966555172918),(197,14294949957),(200,311994441502579288907440308268),(201,9003042556542897201189),(203,33551491928950896100589612),(204,2150158271677700482952799449350161),(212,2515281262251981731508037960171586),(213,2751758344),(214,13490110597),(218,17614319690372888063741565640026431525),(220,6375989296),(222,76775866388575340004229286),(223,102266259734690),(228,5963280981679716535897700746731526),(229,4280135550448905371693),(234,7248412713),(237,9408979013656687059104),(242,9076870068535266394247),(245,1040435979809603753),(248,7674777890300112265352),(252,1107986125795221654),(253,105014636109975),(260,76170886956420413016080517),(265,16039616529),(275,262470492148156797235449135121),(276,572013783363805225),(283,9298064316948259307644),(289,1144019320726470803),(290,13422952529),(292,4280086022948034895910),(293,139100905914530),(294,12013199415),(295,32988905898004),(298,1040432130579153043),(299,69826236514351),(300,12617949348),(305,1107989974220185750),(307,9408663735841026392166),(308,9371986431471575703702),(316,104465886920854),(320,103366241099909),(325,753751),(326,103915996954786),(328,572017629976780822),(330,125906363785385),(331,105015844151461),(332,100616656707691),(339,563000534513369133),(341,76171329691790631067287748),(342,1139514621721690274),(343,1148522920622260386),(344,722992045518114597826852093956),(358,69825297080375),(366,69822882498114117493244036),(371,563013731203326020),(374,80273342496835),(376,16980025508),(377,32039670540121858879045636),(378,37782953658532082238308398),(379,887298196832829572),(380,896305396087570564),(381,950348591616016516),(382,574474000446768720772995268740),(385,522473088689479753),(390,1135000024628928636),(392,11953868503918762827780),(393,11953940561512800755716),(394,11953940565911115702276),(396,1139536613565079697),(403,140198672515126),(404,1026932878649892996),(405,70126110207819738898301060),(408,463924644064911433),(411,9408663735841026490518),(413,99517480599714),(414,12027664488512367419431),(415,12027736546106405347334),(416,12027736550504854511622),(418,8781695141206782714022),(426,963883583378350214),(427,1035941177416278150),(428,1130537661654278340),(429,1035945575865442438),(431,68727664771132),(432,1144053402029178932),(434,109406306467848),(438,8523726907),(439,8523395679379461947524),(442,8486312991664617537588),(446,1040435979809603750),(447,1040449725517054102),(448,9408663734191759048854),(449,563000536661114948),(450,9408911461862038323398),(451,262470492295739760873408970758),(452,15053020595190753755202),(454,923326993851793540),(456,6752080344761529720914),(457,932334193106534532),(459,65894390187793823386845316),(460,986377388634980484),(461,626471412470813050467066298449),(462,119860593524899),(464,633901773896676362166604251298),(465,252563948965760251819355848708),(477,981897982156013608),(491,2535563671855448907461402672087084),(499,4280099535397795209252),(505,589329584920792348176835461254),(512,7248404528),(517,1810512),(523,1126021967399051411),(524,1004420378876600466),(526,522473088689348653),(531,50583239688212),(533,14765695172),(537,34088551882774),(547,563013732343971899),(549,122060220711062),(552,959382182841196677),(556,4516045199375589387113056489969447148821430278),(557,69827176153135),(558,522469789684899860),(559,4685950424115912736790),(562,15053034108739421585474),(563,77380587633871626778149073),(569,8560329651539981877303),(573,631419546256333135290557579426),(592,2576128491667288936085707345477676),(595,770125),(596,8523710511),(600,4161241129),(609,74357498236005667501957255),(611,15436906723),(614,450607),(618,454917444138991652),(620,837766848812695697),(622,69824827498575),(623,16980287669),(624,1040449725718405270),(627,1062977070777794724),(630,2400521),(632,1148536114761842860),(636,77078245444448234050519202),(642,1071984270166769830),(644,1026937826452086931),(653,26391030702085),(658,6752310062980900307046),(659,7248404551),(660,77077839584549018143350918),(661,69825297104943),(666,884753),(668,1148518522240024624),(669,68726255132717),(670,13429788191944442740780),(673,73752924623204367514050724),(674,77380587498742194661343394),(675,626473226745166383066574487697),(676,138554371571884),(684,1819512527802261548),(685,13503584176538181550126),(689,131407076245678),(690,8523669598),(692,38388007008285834059677745),(700,633901772789619450735701172265),(702,262470492037476332793191841836),(715,1130507972356915350),(734,454892702778163205),(742,563013732344258651),(754,69825297096763),(755,138546250604636),(759,1148555905367113890),(768,1842030525804879918),(773,77380587633871627314897093),(774,2150158270771006118243477641109550),(776,1153060608667254972),(778,9408884439714383716527),(790,77380587498685011130130452),(792,1153061708313116862),(793,9298185943824139460677),(797,1751936540138848260),(798,4827785482278566801817606686490711),(799,1769950938648330244),(800,1787965337157812228),(801,8389115949),(802,1751958533056086060),(803,1823994134176776196),(804,1842008532686258180),(805,486444291267928132),(808,75566866777478066511241399),(809,3350793),(810,69218862391226613965422652),(812,262468677910742027815115440132),(813,1827025),(814,3318043),(815,76473561146694288360972489),(817,3219749),(818,8560329707621518287023),(819,3350821),(820,981897982156275784),(821,3252519),(823,3350823),(824,1769972931565568044),(825,262463237855265752722788368388),(826,1783483730447679532),(827,14352044320389790793794),(828,1819512527466643500),(829,1842030525603495980),(830,14499618272979467206722),(831,12876304794493026664514),(832,9408695262138332397718),(833,37480611392548597437677612),(835,3350845),(836,4612208489865736052791),(838,69822218338743175975985174),(839,3252549),(840,25390246441303524251942918),(841,3187015),(843,3252551),(844,8523210793),(846,14942340130748496445506),(847,8523427204579471057065),(848,14610298737421724516418),(849,486444289657053225),(850,125908511531204),(851,981897982156111924),(852,13490266262),(853,32989040254996),(854,139652943814862),(855,80273342496875),(856,756685010740740136),(857,1026900988382969956),(858,900800198816596040),(860,307042076661112988414421516332),(862,13540387581146570522690),(863,954843394345042004),(866,1134987379439861884),(867,1143994578694602878),(868,963850593599782998),(869,819735405523927094),(870,1035908187637710950),(871,810728206269186100),(872,959377233696587923),(873,307042076661112990063823175724),(877,2150158271677700514482395692777516),(878,8486470663287281696936),(885,9731899415),(888,118210789040294),(890,563000536661000252),(892,16913301571),(893,222108462858293),(894,110016271317446433922424869),(895,1044935730206638215),(897,486444288650321940),(898,68726255394893),(899,9003042556542897651821),(900,68725181653069),(902,99514191749212),(904,1024045),(906,9408974522152426127550),(908,16376045731),(909,15053020596840490975298),(911,1148538315932745878),(912,77380661434346622783234212),(914,140754468642997),(919,9335178535360133562461),(926,16577429685),(931,5838921781),(938,68726725247029),(941,68725181546556),(942,454910297112125460),(949,554006529867948068),(952,1067478470777864352),(953,454900949786730537),(955,423386197889835030),(957,887309742778802308),(958,70126220933327874010955926),(959,68726255165481),(960,1071983720276877513),(961,5838921778),(962,125906363785349),(963,1819512527668027438),(964,68727664844860),(965,8560329705973257527462),(967,222109872504892),(969,77380587633871626778149068),(975,4612208486565724725284),(982,8389115963),(988,69827377856604),(993,9408699765738161119394),(997,2656412220204165152772),(1001,14315123785353289572356),(1003,1031427681043259561),(1005,491575),(1006,463922444504809545),(1007,56630687973455),(1008,69827377741886),(1009,69827377684535),(1010,68726255288356),(1011,68727664902197),(1012,69825297276990),(1013,69823140833611887920095368),(1014,1148544913002610895),(1015,463909248217432086),(1016,8523849783),(1017,69827176489022),(1018,69825297047574),(1019,712759),(1020,69824827285557),(1021,9445881522748330311893),(1022,1148539965200285846),(1023,572025879938170940),(1024,1107986124788383891),(1025,60480052568134),(1026,90712930852902),(1027,77380661420849020725223623),(1028,2353009607533532761802151983169572),(1029,74357498236005668642955430),(1030,1040449725517078678),(1031,69827377872990),(1032,30240126828564),(1033,33539064520742),(1034,1139527817807634633),(1035,69827377872958),(1036,9445881522748867313852),(1037,1108020211259728038),(1038,1040432131183288470),(1039,69827176415287),(1040,16980025491),(1041,30240126607365),(1042,1564720),(1043,9335178535359059820653),(1044,9335178535356911452208),(1045,17614096554155175573891340048665821190),(1046,134153036538003),(1047,7933005284632488460420),(1048,60477233561645),(1049,495452590436966473),(1050,1148522370866495638),(1051,5704908877),(1052,224857241894961),(1053,495452590638293065),(1054,604181237950080740354748391494),(1055,139102986608850),(1056,1044947826982305928),(1057,1143997327339405366),(1058,14295867593),(1059,8523276336),(1060,124807321936022),(1061,16980041909),(1062,77078356151936474907336882),(1063,1810519),(1064,522474188402360356),(1065,1153060608063275196),(1066,8523571262),(1067,116010759012502),(1068,100067638435892),(1069,522464290582978580),(1070,69825901346878),(1071,69825901379654),(1072,69825901404230),(1073,8523538487),(1074,968374537145335958),(1075,14429905059),(1076,9335097462319832735908),(1077,140202431144134),(1078,4026982448),(1079,69822679760934),(1080,1040457422299799716),(1081,1040432),(1082,9445881522749001547998),(1083,172881056735816952291613031463921859862534),(1084,1040476),(1085,860289795288826018),(1086,22542404427784),(1087,522450545815232548),(1088,1031444175731146949),(1089,554006533089566756),(1090,69824827506758),(1092,12684083248),(1093,6308831249),(1094,134152566751293),(1095,34088551882790),(1096,1040464),(1097,122060220711095),(1098,454892702644117542),(1101,69822679785510),(1104,1026920778988101686),(1105,753737),(1106,507945),(1107,8389042224),(1108,68727664967725),(1109,770065),(1110,454914145604223049),(1111,1712220),(1112,1044949476249747601),(1113,8412616116498780954676),(1114,563000536660877332),(1115,8412616117598292582454),(1116,563013732344225877),(1118,1098981675453816996),(1119,4899520520),(1121,4899520580),(1123,9408965512754617892927),(1124,563009333827764284),(1125,1144032512986611838),(1126,454910296977907782),(1127,55528894308390),(1128,134152566751405),(1129,114358941237381),(1130,572008833883758630),(1131,522464291522715716),(1132,1826908),(1133,5838921766),(1135,30240126844950),(1136,134154714497117),(1137,391851654179504150),(1138,47833453846550),(1139,68727664844892),(1140,563013731270230067),(1141,522473088689479748),(1142,1144031964371345448),(1143,75566940623001156706558099),(1144,7600959375060564557960),(1145,117112082825397),(1146,16980287698),(1147,3691421734),(1148,1108007568553975958),(1149,127008023060627),(1150,604181237950603173855851462692),(1151,4026867729),(1152,69827176415279),(1153,14765695045),(1154,134154848739524),(1156,1040444),(1157,60480052420678),(1158,69827176489054),(1159,17047216301),(1161,118210789040275),(1162,9003074083391569952837),(1164,60480052568102),(1165,563005483657854993),(1166,12147204133),(1167,55530907869257),(1168,262470492037476332793191866412),(1170,1098977826827403397),(1171,69825901150270),(1173,13490192517),(1174,68726255329297),(1175,9076870067985174544455),(1176,9076838540034976899143),(1178,14295793757),(1179,125908511531209),(1180,463926292795432998),(1181,69827377725500),(1182,609133602644441497256705409062),(1184,16913170549),(1185,8412706192895818137760),(1187,1035944471051493460),(1188,463918595878494230),(1189,9076843046387410083975),(1190,69827377815646),(1192,15235195044),(1193,8781690634858913120422),(1194,118211795779765),(1195,15302557813),(1196,1040432131183132807),(1197,139650796069038),(1199,109407715909714),(1200,9372054009105486356630),(1201,8560329696077853819015),(1203,69826236964912),(1204,9408965512753543889007),(1205,9408965512753543241791),(1207,56631627399206),(1208,8523849815),(1210,14429716627),(1211,1098995421160743045),(1213,19275854704914700384683229046326542372),(1216,1035926878865449012),(1217,9371972920119111884869),(1218,17047142463),(1219,507921),(1220,70125113953013925757911172),(1221,139105000128529),(1222,17047404639),(1223,17047404636),(1224,109963377180735),(1225,15302295669),(1226,824251100920053800),(1228,824257697989820468),(1229,8707908163813708046500),(1230,454896551270432809),(1231,1098999269653364805),(1232,98410451886102),(1233,7047444454062500708488),(1234,14315051745353585434628),(1235,563009333827960868),(1236,4899504136),(1237,753741),(1238,6936790978778857381956),(1239,1837526928123895874),(1240,60479918178381),(1242,753755),(1243,491561),(1245,4612208495364569268260),(1246,959376683940782227),(1248,14905536726140107472942),(1249,745557),(1250,1837526928258146370),(1251,63777782014020),(1253,9445881522747390746814),(1254,696397),(1255,125908377288905),(1256,8523726903),(1257,16040902799),(1258,1148536116574019785),(1259,1108003719927685270),(1260,1108007568553951255),(1261,7674750854956036792453),(1262,876624),(1263,631419243840446821342454792354),(1264,59380406452260),(1265,68726255534148),(1266,5369094183),(1267,69827377799228),(1268,68726255427620),(1269,655439),(1270,1837526928123879490),(1271,68727262240860),(1273,385041),(1274,68727262117947),(1275,9408965508355497582782),(1276,69827176046639),(1277,8389304387),(1278,69825296998447),(1279,1040453574143418569),(1281,262470492037476332793393225777),(1282,3691372566),(1283,69825297277007),(1284,68727262117933),(1285,563005484933226573),(1286,307042378892567893171361120322),(1288,6913040431),(1289,522476937315917860),(1290,59380540940324),(1292,563005485335814217),(1293,6913015887),(1294,522476937315917892),(1295,122060220457095),(1296,8523702366),(1298,8523595835),(1302,1548350),(1303,1564861),(1304,69826371084375),(1306,1819512527466668073),(1307,43435608817672),(1308,108312969494662),(1309,1024059),(1311,63778855886916),(1312,69826370846779),(1314,262463237744553761983627837444),(1315,8389378133),(1316,51682885648391),(1318,981902380337037398),(1319,9408947493957323702462),(1320,968389382095954055),(1321,522468140417458244),(1322,34088820334614),(1323,9003038045797384519812),(1324,117661166649425),(1325,139654889177183),(1326,14610393321811133169730),(1328,110621361560689984376537134),(1329,68726255386672),(1331,138005085331620),(1333,1135007167897313334),(1334,262474118076930293647676858374),(1335,68726255427652),(1336,563013732344234075),(1337,8389001261),(1338,609136625549358428175966994566),(1339,1044949476249747589),(1340,77380661420849021262217422),(1341,999917328266616967),(1343,1153061705090981983),(1344,906210194015744717419274641447),(1345,5302198340),(1346,792726454291169425),(1347,712777),(1348,647241),(1349,8560081976655523119113),(1350,56628540227631),(1351,56631426162767),(1352,8523849822),(1353,1108003719927611575),(1355,563017031416135757),(1357,1076486768202145926),(1358,122608969900183),(1359,52232104517700),(1360,7416347802642181816360),(1361,68726255288373),(1362,454910296508121096),(1363,1040425),(1364,1067416890140016708),(1365,1108007568553951415),(1366,770121),(1367,1135017066924834897),(1369,7785431311700773118084),(1370,1035950523265114246),(1371,6198763614035793461288),(1372,67627347927078),(1374,463918595744276548),(1375,1310855),(1377,6174728272),(1378,117110606307506),(1379,6936790978778857381961),(1380,6308986953),(1381,712784),(1382,1108003720128938134),(1384,9003042553245503996105),(1385,454914145604149268),(1386,8389353559),(1387,73753035317191154398240964),(1388,1098986623591686278),(1389,117110136520868),(1390,1319590975911280644),(1391,120960574890117),(1392,7382573104),(1393,120958896709765),(1394,1548343),(1395,1139548160517644476),(1396,122060220588179),(1397,3691421718),(1398,10133889077),(1399,122060220833975),(1400,8523726942),(1401,9408884439714182586569),(1402,125906699329705),(1403,8523538499),(1405,69827176529999),(1406,134154714497229),(1407,4161085457),(1408,1108007568553951367),(1410,122060220784775),(1411,450608),(1413,562982942461566996),(1414,1139528917520589001),(1415,16980304085),(1417,13355892871),(1418,1108003720128544903),(1419,138003609215111),(1420,118208238518407),(1421,118210990178439),(1422,14610298740171107565634),(1423,69827377815614),(1425,125908847075529),(1426,118209647952019),(1427,1044949476249731241),(1428,125908377215123),(1430,69823015346224),(1431,83017289097266),(1432,936859236700815493),(1433,69822679785494),(1434,7382573073),(1435,138554371571901),(1436,1108007568822427783),(1437,7382630441),(1438,563013728652902436),(1440,1062977070777794597),(1442,1819524075560099884),(1444,963883583378350217),(1445,10067517573),(1446,117110606307488),(1449,1108003718115508390),(1451,69825901084731),(1452,463901001410486280),(1454,2251609936497483573855380341899308),(1457,119989097627488584571437060),(1459,9445881521099197178046),(1463,423386199232012307),(1465,14429610120),(1466,10067517576),(1467,4279923881266553200681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a9a443c68b0629 0x10f244bc47f090a 0x195c05f4899880e 0x2dba05fc0070c76) (w 0x53c44746578812 0x125419f42d185a2 0x2ac349843d087e 0x1a43e5864d0812)) (q (w 0x146c0c181890086 0x10ea034c98b043a 0x88436a433f9262 0x34412a443f843a) (w 0x1fa419f862084ab 0xeb41e7801e867f 0x146e14d8772875b 0x2452326c9030ee5))) (q (q (w 0x8c434846938a5a 0x103c21447cb849e 0x10b2214c5c308fe 0x23f23f4c43d07fe) (w 0x1a8a44ec3ff0b0a 0x15ec44e46a385fe 0x38c2088ab28af7 0x11b42bc489f885a)) (q (w 0x1425384b90d22 0x15e4348851a8af3 0x227421e804b0156 0x129c25c846d0c5a) (w 0x49c2d785c3000a 0x15e656f889e8a37 0x16bc509817f1231 0xffc4af837282ff)))) (q (q (q (w 0xed4316c8150102 0x17a43fd87310f26 0x170c3a08aad087e 0x1a4625d83df05d6) (w 0x174c34e85590e55 0x123c3c9862f073e 0x8642f4848d092a 0x1cb439d87410d22)) (q (w 0xae417585c3043a 0x1a46427829b05ca 0x1e3c2b58a310d39 0x12ec25384dd05d6) (w 0x1e3e24b8a2115ee 0x183a348c29b0d22 0x170c3c9c5e9109e 0x101c02488848ff7))) (q (q (w 0x117c5a2857d08b2 0x18f40b881bf0382 0xae42a587390e56 0x187c30d890d103e) (w 0x12a42d185db0bd6 0xe6c26e860f10a6 0x12ec2538aad08da 0x1cec379872d0972)) (q (w 0x1fec3a088ed144a 0x1d621cdc5c3086a 0x17a43e3851b0e4a 0x12e4556846d0c1e) (w 0x117e1cd84990b86 0x1164341866d0391 0x221421e804910ee 0x2ab448681a9080e))))) (q (q (q (q (w 0x176c30f881f05c2 0x129c23684dd0c1e 0x1e3c34c84b90976 0xe6c2e180050be2) (w 0x125c5128a2115ee 0xe6e348845f0393 0x11b418d83590c1d 0x126455684b90f46)) (q (w 0x16041c843598b86 0xd1c1dd4391921a 0x18b421486b106e6 0xc6c5948adf0102) (w 0x12ec398846d07be 0x10fc24c8aad0972 0x26dc14d839b05d6 0x1e4c3a044298536))) (q (q (w 0x29fc25c445f8b86 0x183c296846d0ae2 0xae41ac85e91032 0x117c10e85c305d2) (w 0x10a40e484290736 0xb9410c85588393 0x3043f4435985d6 0x2ab4398839b8af2)) (q (w 0x122408684990de6 0x18dc2f4898b0daa 0x11f2214c5c30392 0x1f2c3b9445f8cfe) (w 0x26a223ec127133a 0x2b9a26ec0630612 0x2fa28dc4890ee2 0x4341cd45598462)))) (q (q (q (w 0x1c0c27980688737 0x8742b888cf024e 0x285422c89c080d3 0x7bc03486830246) (w 0x184c024852d0ae2 0xa6c142843b087a 0x6a44db82e9080e 0x1c00285f108da)) (q (w 0x170c14583ef043a 0x2b2c05785e90c2e 0xfb421481c90c6e 0xf9456540699596) (w 0x15c2034c0690af3 0x126403445eb92d2 0xa6c086851a80d3 0x170c4c586e5136e))) (q (q (w 0x72431b84290bd2 0x18ec345406980d2 0xfe41fb83ba8853 0x16140af84408a37) (w 0x92220c7dd066a 0xdcc040806f07ea 0x2b441ff843b065a 0x12ec23683df15be)) (q (w 0x1264594831b0972 0x13cc09281828c1f 0x1e1c22c86470c3f 0x3144c8884b0e92) (w 0x7bc024879d000e 0x10f421d852d0ae2 0xba414d840715ce 0x1e7410e89b70352)))))) (q (q (q (q (q (w 0x129c55683e50e62 0x142f884b90976 0x72431b85e9000e 0x1a42e1860f0932) (w 0x10ac3bd80e68093 0x1e741cd86e880d3 0x3436f41a98e3a 0x101c21e80c10d52)) (q (w 0x11b400381a908be 0x129c25d83e507ea 0x142f88aad0972 0xdea006c0490b86) (w 0x12618d80850a26 0x46408d8a850049 0x6a60108017003a 0xc520e4c0c716c5))) (q (q (w 0xc561b38363005a 0x23c21cdc59f0a15 0x3222cc5610406 0xeac22f400d8932) (w 0x183e208842c8b3f 0x259a316c48915bd 0x72e10c82a10396 0x18ee2ce85a714e9)) (q (w 0x2fa20ec41d0d05 0xc9427540ab8156 0x133c0c440bf828a 0xfbc10e89a903aa) (w 0x1d04162872a8c7b 0x13fc1ea85628cff 0x16842cb845303fa 0x7f62e9862f0c62)))) (q (q (q (w 0x20322cbc30514dd 0x1444283469181b2 0xfbc4ee46998692 0x135618284d48dcb) (w 0x1a7c381c6e50f39 0x1f243e080af0e76 0x1faa34fc7690f6e 0x1e7437483490106)) (q (w 0x27741ef83ef07ea 0x2bc39d8a3f05fe 0x1f2434f85af0f6e 0x1ba623b835e8d3f) (w 0x1bc2392c40d0891 0x1cec27a8299065a 0x1da4290851f015e 0x1d4a14cc7b70d3e))) (q (q (w 0x164c22445218fce 0x1dc606c82828d3f 0x2a3c1e185850875 0x1dee29785708ee7) (w 0x27a3c7cb0106ad 0x47c2d54793812e 0x143a647c1823a 0x163440d47cb8e96)) (q (w 0x1fae00286be8fd3 0xb5422d47fb801a 0x2056433870e88b7 0x175422485a50a15) (w 0x1a7e2c6869e9033 0x206e2d885b30e95 0x17f62fe85770bfd 0x213e2ae834f0709))))) (q (q (q (q (w 0x214e50489f50ce9 0x209243bc0d90d51 0x209606c8279040a 0x184430985e90c6d) (w 0x1b5c04087488c23 0x90406d80b68c6f 0x16a4224489d882a 0xbec224489f8b3a)) (q (w 0x45c35f48bb85f2 0x1d8208bc46d08ee 0x23163b188c1800a 0x14f633d86bb0a79) (w 0x242235dc3ed1361 0x1e417e48dd8546 0x9540b6819f0dfe 0x1bfe2d68b3c85fb))) (q (q (w 0xd2408d811f0a0d 0x1a9a476c70f0baa 0x1f2a47ec4af095a 0x60a481c74d001a) (w 0x241e0918a13038e 0x244608f811b12a5 0x6a610282210351 0x245620685c30f81)) (q (w 0x1dc448bc2c30d95 0x2a2c37949198572 0x2b8459d8367040a 0x1ad408d811907de) (w 0x152c010801d002e 0x17542838503065a 0x248e38b811f0236 0x47c08d801d0021)))) (q (q (q (w 0x1c9c43186ca8023 0x1c3c00885cf0bae 0x7400b87171246 0x172c13040118042) (w 0x47414d82a30dee 0x8400b86bf0232 0xae41724261803a 0x1c8c1af85db0c6a)) (q (w 0x8436385cf0ff6 0x218e38b8017003a 0x248e20384570875 0x2482084c3a70211) (w 0x1bcc28786b30a76 0x7400b8021146a 0xe9e38e87010d3a 0x111c297856d0629))) (q (q (w 0x1413082e3074e 0x1c0408486a10d1e 0x173c285832d1246 0x46c08f87170d8e) (w 0x743fd87230b5a 0x24a638e80170042 0x24a415e83a705d5 0xf4c43189230212)) (q (w 0x1b1c2e7850b065a 0x98438b811f0236 0x8400e87fb0e46 0x25c41df8005002e) (w 0x1fec39180110d6a 0x218e00e80170042 0x175c39387e30d95 0x218c1aa850b0b9e))))))) (q (q (q (q (q (q (w 0x46c38787fb0e46 0x7400b8717023e 0x1fc436548638042 0x1afc3f0848d15de) (w 0x24a600e8021002e 0x24a4498cb0f0e45 0x7401080170d7e 0x24562f489149253)) (q (w 0x2454391826105c9 0x5c35f89290d8e 0x47448c801d0042 0x7400b80210236) (w 0x46c08e8918922b 0x218c38b85d51233 0x24a6010801d002e 0xfbc2ba869306c5))) (q (q (w 0x143c2e086b1043a 0x46400e80170042 0xc144614933823e 0x5c01089330d66) (w 0x1b2c3f88723003a 0x47430b82df0ee2 0xcb40dd81b70236 0x1c5c2ea8911122a)) (q (w 0x5c35a801110c6 0xb6a16fc021003a 0x6c42f4863509e2 0x17540dd81b7023a) (w 0x12f438483a689e3 0x124c24e89f505d2 0x1234278872308ee 0x24a416f86c7155a)))) (q (q (q (w 0x218c2ea89150b62 0x7400b86b50e2e 0xa42008c0110042 0x6a43794291858a) (w 0x1ad41f78ae11676 0x742a58021002e 0x8743bd40118022 0x144435986b10353)) (q (w 0x7400b80210a1a 0xf7c59386f285bf 0x15c42b782ff043a 0x21c4359852f1192) (w 0x23b400286bf04c2 0x7400b802105be 0xb7e00887170232 0x8400b89190d91))) (q (q (w 0x1fec17483a7803a 0x87400e80170042 0x1b242ea86990d62 0x152c16f87230ff6) (w 0x5c010811f0236 0xb7e0088717003a 0x1aca278c3491221 0x1afc13088710f12)) (q (w 0x177438b8119000a 0x8400e87fb0e46 0x1c5c278870f002e 0x10ac23685fc8d33) (w 0x1afc130852f0ee3 0x14341b580050d66 0x1b1c2e785030a16 0x1c3c3fd87230d32))))) (q (q (q (q (w 0x1c5c00882df09e2 0x5c010811f0236 0x47456d4011803a 0x62c2fe411b8232) (w 0x1954359852f1546 0x1afc130811b0d9e 0x1c8c2d68119000a 0x7400b80210ff6)) (q (w 0x47c08c899a8237 0x1fec297872285bf 0xdae00b8021003a 0x19b409181c902bd) (w 0xf2c34e857d0d42 0x16042ef89490876 0x17e422384d30612 0x28640f6836b143a))) (q (q (w 0x1c04260883b1272 0x1413083350e3a 0x743fd87230b5a 0x15220afc0170042) (w 0x171c16f84e90642 0x4640d8815f0e26 0x1fec00286bf023e 0x57e00b8021003a)) (q (w 0x1a2c18a856b05d5 0x20cc21d83cb0cee 0x15fc2c085df0212 0x1c7438085f90bfa) (w 0x1c8c2d68005066a 0x5c010801d0ff6 0xd7c25a843a8363 0xd8c27a857f0b0a)))) (q (q (q (w 0x6c429684eb05fe 0x171c08f811904c2 0x1c8c00286bf0e26 0x5c010801d0ff6) (w 0xbfc1b18567066a 0x171c0d8852d09d6 0xcd408f81190e26 0x1c8c00286bf04c2)) (q (w 0x4408d86b50ff6 0x47e00e80170042 0x57c08f84c90a29 0x5c010811b0d6a) (w 0x46e00884ef003a 0x3645778ab5089d 0x1dc208fc40d0bb2 0x2a8c0afc2ff099e))) (q (q (w 0x16cc13086bf10fe 0x6c600e8021002e 0x1b240d888670d95 0x24c400e8021002e) (w 0x8400b86c90d7e 0x17443e041b1803a 0x1ffc2fd86c70bb6 0x1034130842d08da)) (q (w 0x7401080170d7e 0x5c35f89310b66 0x1c4c2e3801d0042 0x8436486bf0362) (w 0x1bda0d8c01d002e 0x47435f81b115b6 0x7400b80210232 0x4645728258823b)))))) (q (q (q (q (q (w 0x7400b80210d96 0x46c36488670dee 0x46600e8021002e 0xe720d8c53f09d5) (w 0x1ac20e4c4ad095e 0x20543658011028e 0x51e010801d002e 0x1b2c08680f30049)) (q (w 0x986010801d002e 0x4044c3808b0049 0x122c13080f50586 0x1aac14d82a30e46) (w 0x5c365838f0376 0x23da0ddc021003a 0x1c043c3864702ba 0x22c3c942618e3a))) (q (q (w 0x884012810d00fe 0x51c1c581b7040a 0x7400b811b0232 0x2ec130886d0042) (w 0x8b454681bb0172 0x46440a86cb023a 0x5c01080110236 0x3dc1ce408b803a)) (q (w 0x3aa0a3c1c90ba2 0x1f6c36541b78102 0x7400b811b102a 0x27342be41bb8042) (w 0xa8438082c510aa 0x4408e8a8d053a 0x1c7440a86cb045a 0x5c010811b0376)))) (q (q (q (w 0x5d2130c119003a 0xffc21181758172 0x223c060815d0ffa 0x7241d385b10866) (w 0x1c6c13086c70ba2 0x19ec33a8701077e 0x8b4008811d151a 0x1c7415088150d96)) (q (w 0x1b2404581bb053a 0x5c01081190236 0x155c4e8411d803a 0x3040a3872704c2) (w 0x205436582c30866 0x1b2404580110232 0x7400b80210236 0xe1c1b14011823a))) (q (q (w 0x13dc19e84f4802f 0x862388a70803b 0x2cb2045c7070bed 0x16b42ee82c50ad2) (w 0x1b2c52a857c8233 0x3644e689c3093a 0x2ab424684530182 0xbec17c82ed0d5e)) (q (w 0x83c10c85d10022 0x196c1b9411b85d2 0x46c33480830892 0x174417d82f905ee) (w 0x8743588987004a 0xe641c6839305d2 0x2c3c35f40258022 0xbe45494025804a))))) (q (q (q (q (w 0x174408dc01105f6 0x15b42e689ae823b 0x19ec08b84b9097a 0xb94151829f0d9e) (w 0x1abc26682e90432 0x16b400882f705da 0x94362811d0d96 0x45e33d89c4804b)) (q (w 0x942e8811b122d 0x943fa86c6804b 0x113c06080d90d96 0x123400882fb05f2) (w 0x175442e86cc8237 0x94363848d0236 0x9b4060844a8237 0x4417c87f30b06))) (q (q (w 0x1b3401286c70236 0x22ec2ec85d50d96 0x1b1c16580110236 0xbdc2154025804a) (w 0x14bc3aa411b8022 0x171c2e186b30d8a 0x10ba08dc11b08da 0x4408d82fb05ee)) (q (w 0x46c3f58a4c8237 0xe4c1c68399004a 0x23cc35f411b8022 0x293417d82f7000a) (w 0xe341c98399004a 0x9608d86cf0022 0x146208dc54909d5 0x476285850102da)))) (q (q (q (w 0x51e1f7848f096d 0x6ee1b88ad70555 0x94412980bb025d 0x1b220e4c29d045e) (w 0x4b2130c0d101aa 0x17cc330870503aa 0x3c34186450afa 0x2672001c2890006)) (q (w 0x11dc3ec400f91d2 0x16ec1f384208513 0xfa423c84bc85bf 0xbde01d842a85db) (w 0xc2605383d1013d 0x1e7a19ec22d0dfd 0x1ec21afc2a311c2 0x434377436b926e))) (q (q (w 0x11b407184bd07e2 0x10bc01d88cb085a 0xdac3d185c7081a 0xbfc4d443718f62) (w 0x1e8c2e3840d085e 0xdc402f87b106d6 0xf541ec844a86d7 0x121c240801886e3)) (q (w 0xe6642887ce871b 0x16bc2068121101a 0x11321cec2ff0f8e 0x16341c5838f0966) (w 0x10341ce8a570652 0xca601d88cb0076 0xca21ccc5af0731 0x1f1a194c7b106d6)))))))) (q (q (q (q (q (q (q (w 0x2c3ec43998732 0x10ac217846d0b86 0xca43e3840d0242 0xbaa005c7b106d6) (w 0x1e2a0e3c1cd038e 0x11b44c74329898a 0x1fc0d5874086d7 0x1d020d5c05f0242)) (q (w 0x1fa21cec05f10fa 0xd7c172876f0572 0x26f43ac82a3067a 0x1b436385ad0822) (w 0x1bbc1ce8085031a 0x1f6409080350356 0xb720c6c7bd001a 0xe643fb876f1086))) (q (q (w 0x2c8c21582ff0e4e 0x1e8c4c6888a8357 0x1ef4090836b0356 0x83432c824e8357) (w 0xbac1178231042e 0x4e43ac82a30dfe 0x4843ea81ab004e 0x2c3de800d0fb2)) (q (w 0x43407541ab8f62 0x2c0c681ab0dde 0x11c40cc41ab8f62 0x2b2c25389f3054a) (w 0x1bbc47f8a3b0516 0x1e443ea810d131a 0x6ac3a080eb0f7a 0x1ef400687d9031a)))) (q (q (q (w 0x10b2005c7b10016 0x23d43ec418d8902 0x172c30741998546 0x11dc38484bc8357) (w 0x85e069844e841b 0x62117c3cd07f9 0x25a118c3970686 0x34c36742038406)) (q (w 0x7c446942dd81ae 0x24320f8c07b07ee 0x1a5c33e8a5d0bc6 0xb1442e435f8d2a) (w 0x26a4030834086d7 0x1b3a1cbc3ef119a 0x200a1ccc0dd01b6 0xb3c1eb439d865a))) (q (q (w 0x13602682fa874f 0xcb41a488610ea1 0xd7e1af801c8797 0xb7210ac2150ae9) (w 0x23f43fe43d195be 0x21ac59c835687b3 0x80e1ee820286af 0x2aaa1eec46d115d)) (q (w 0xb1430e43e78bb2 0xb4e169837487e3 0x2bc21bac2dd1019 0x1e044c044b5893e) (w 0x4f401244f18a96 0x16405982750c76 0x1a9c209871f0b56 0x1434283855d0cbe))))) (q (q (q (q (w 0x17041a48781098a 0x1662f489030ba2 0x15f414386eb04d9 0x1ca44e6846f0106) (w 0x15ac10e874b097a 0xb9417480ed0432 0x21d43a182b90c06 0x150447e84f90c6a)) (q (w 0x1bdc3a987450a7e 0x1b5c2a8854f0ba2 0x1d642f485c11316 0x152c3c0875109e2) (w 0x28bc30940839206 0x12f4246846d0c6a 0x2362059c5e90976 0xae4308863508da))) (q (q (w 0x15ac17582e90536 0x17442e080830166 0x152c27887590bd2 0x275444b40839206) (w 0x3b6481840d01da 0x1b5c24183190d4d 0x27542f485c11316 0x9cc3a1413d9206)) (q (w 0x161c25f826d0b56 0x30415c832d09ea 0x23f41ec86350892 0x240c2e880830632) (w 0x17a42e0898b0dae 0x1ca2139c0590ea2 0xae42898275914a 0x8c431a83f71162)))) (q (q (q (w 0x174437b88fd0d4e 0x17a42e0898b0dae 0xc6448182730826 0x17a42e0898b0dae) (w 0x7dc31b80a284e7 0xd741c583b90ac6 0xf7402c89d30dae 0xdcc03b804c8147)) (q (w 0xbfc05188fd0462 0x4f41ff84150842 0x1bdc23683dd0906 0x262c36b874b1206) (w 0x3b440d85e90b82 0xd7431b404d84e6 0x1de2f485c11316 0xfb41f281c70d71))) (q (q (w 0x1ca410e8b3b0ae2 0xdec118851308aa 0x132437b874506e6 0x17c448180770106) (w 0x16ac1f380b480ef 0x13d4209846b097e 0x170437b832d0462 0x1d4447e804d0bd2)) (q (w 0x240c04185d100b2 0x92c26d861080b3 0xfdc2b080771162 0x1bdc02c886b0d4e) (w 0x17044c586d71206 0xc6402682730bd2 0x17a42e0898b0dae 0x1660378372809b)))))) (q (q (q (q (q (w 0xd243a882cb124d 0x224c3a14077865a 0x1dc22580c10522 0x1343ac8af1091a) (w 0x240a026c9030106 0xa443a140779126 0x240c22580c100ee 0x1d3c48183cb091a)) (q (w 0x6d203bcaf1009a 0x1d2c26887290616 0x1384404814b0a22 0x3042bf85e30a0a) (w 0x1fd4512881f029a 0x1d3c3a9874511aa 0xd242a985550a96 0xb1448180771302))) (q (q (w 0x20e02689930e86 0x2604051c3490895 0x20c246890300ee 0x9c40a68818816b) (w 0x20c24680b50182 0xd242a58743058a 0x20e48180771302 0x20c1348aa70e51)) (q (w 0x36430b80771302 0xdda03bc9030106 0x1ca4288819d1472 0x5341748205043a) (w 0x1d0c03d82c304e2 0x36447d82dd01ae 0x20e06089030692 0x57411982351489)))) (q (q (q (w 0x864107827104da 0x1d0c01382c305d2 0x1d4c3a280d905ba 0x20c3a880c11206) (w 0x2d640187508107 0x110c1b983b50c15 0xe743a840ed8b26 0x1343a7880d089e)) (q (w 0x1d6404189030ba2 0xf74233413d80ee 0x67603d8ab282bb 0x240c311815d01d9) (w 0x3b62c985e9009a 0x112c19683490169 0x104c353819d01da 0x152c1b8813d082a))) (q (q (w 0x240c026874f0dee 0x13603b87590106 0xfd411088891051 0x2d45ba86d6816b) (w 0x164c20a82b9033a 0x174437b844d0c6a 0x1d6404189030bd2 0x2dd2026c04d00ee)) (q (w 0x12ec1fa86d70c6e 0x20c1ae804d091a 0x1de18088d6809b 0xd8c1b480450681) (w 0x3b61a9837e8107 0x176412080db04fd 0x2dc2348230827b 0x1bdc1e8821711f2))))) (q (q (q (q (w 0x16542c6842b062e 0x1d6205bc40d085a 0x112c2e8848d05a6 0x1d0c1ba80d7089e) (w 0x10340098a510696 0xdc16e415d8e92 0x11b44518748806f 0xde16e803700f6)) (q (w 0x1fc43ac848707b1 0x2c3c3ab41f7881a 0x1d0c01b81f704d3 0x7dc12086dc83ef) (w 0x1ec40686cf016e 0x10343a4815d010a 0x7dc46c8aee816f 0xd94227415d88da))) (q (q (w 0x10b4215858d05fe 0x2dc02f840d02ba 0xf740814037806e 0x814043810d014e) (w 0xb0c17282e90536 0x118407740b78e86 0x191c049810b020e 0xb9415286790cba)) (q (w 0x8d405b86d713e6 0x1d14161826d0466 0x3643a180270ea6 0x24e01b80c105ba) (w 0x9a205bc4930af9 0xdc07340938126 0x175422640378126 0x3be0e282e88127)))) (q (q (q (w 0x29e2081c5ad0255 0x71c2be41078bda 0x21d2085ca1d1422 0x17a431783a10402) (w 0x5760ff80968257 0x9ea0fbc14104cd 0x7fe2e986350b46 0x1afa100c3c10ee5)) (q (w 0x21ea133c0d501a2 0x20aa134c28f03a2 0xef2139c4070812 0x16d401040398072) (w 0xa4601683108043 0xb4e16382bd0c89 0xc062eb83530985 0x51400c83230361))) (q (q (w 0x3544ac41b18b92 0x9218bc2390623 0x258218bc3170f0a 0x175c27780d103ee) (w 0x25820fbc3170b92 0xc5e11c88d10702 0x1ccc18cc0050e69 0x142c31482828647)) (q (w 0xd9602d8b128507 0xa5a1b8c3050c95 0x9e40d08297847e 0x144417e8085103a) (w 0xe942be437582da 0xbac17285ff03c6 0x238a1bfca0913ea 0x1b6a1cec0450086))))))) (q (q (q (q (q (q (w 0x129c25c84bb08e2 0xee625f892e8743 0x240c3ab89710e99 0x98606c8260877b) (w 0x2fa1e5c5cb1059 0x105410b40bf8b92 0xf462db88b8842f 0x14f21ecc48b0a89)) (q (w 0x16e43cf44098a3a 0xb7e18282de8843 0x47218bc719062d 0x16d4007411d8bae) (w 0x7262df81c8801f 0xdfa221c9ef10a5 0x7d404b437f93de 0x2d02050c0a70142))) (q (q (w 0x107c3aa84210a5a 0x1482053c2a305fe 0x4415741f58a3a 0x6600c8024883f) (w 0x11562ef84570bf5 0x20da230c0050f4d 0x3641c0446787d2 0xa1c142826c8987)) (q (w 0x1314286880a89b7 0x343d444f18baa 0x14163da84f7800a 0x1cca28ec3f51595) (w 0x13ea290c73f001a 0x1a7a0f4c1e903de 0xc94352453d8f1e 0x155e0aa87ee8a8b)))) (q (q (q (w 0x8da2b0c46d0af5 0x11b4571423780f6 0x15a606881848ac7 0x24922b5caad0f41) (w 0x1db22b6c9770b52 0x1041ce45698ad2 0x1cc03586c48083 0x35c06986c480e7)) (q (w 0x15ee16188a4873b 0x15b414d87db0ad1 0x172c07280eb169a 0x1aa436882368adb) (w 0x2bfc376423781ce 0xa6c1e580730b57 0x16e6161873f0fb6 0x6ae0d580fb0795))) (q (q (w 0x39a2dcc5b901cd 0x12ea186c9bd061a 0xe040398a5b155e 0x8e407388d10356) (w 0x8dc18685b90eda 0x1ce2b685cb0e46 0x97456d80fb05ed 0x172c3b685690472)) (q (w 0x2b620d5c56d00e6 0xb944aa80d70536 0xb0c2e587f70f76 0x16aa039c1ab00e6) (w 0x5044a1873f021a 0x130c236828d0f86 0x9f415c81f90e46 0x1eec2e8823901b2))))) (q (q (q (q (w 0x50603987af000a 0x1eea0d5c8a50e7d 0x1cc3d7800510ee 0x50445187a10356) (w 0x36411c827d0572 0x1ebc00287bb0ba2 0xb0c0d5414180e6 0xa041ce86a88357)) (q (w 0x1cc3d780050f76 0x8de3d087db0536 0x21440b042818356 0x136c40981210192) (w 0x1a1c1548259034e 0x26b4541871b0cde 0x1e343e887c50c66 0x1cc3d785b1048e))) (q (q (w 0x2bd414d835d02fa 0xba417281c50536 0xa040b0c1ab0586 0x3fa0d3c1410eda) (w 0x12ec2368aaf021a 0x6fc149828f0972 0x176413e81f9121e 0x5843b680d90472)) (q (w 0x143dd872306ba 0x1f6424f80730f5e 0x71434140ff834e 0xba450282e509b6) (w 0x8dc3b641618586 0x1eec1ae86a901b2 0x69e03987af000a 0x3fe0d380ff0f41)))) (q (q (q (w 0x21920d3c58f14cd 0x5043b642378472 0xa6c2b184228283 0x2bfc17180bd0dda) (w 0xb0c01385b10e7e 0x8d41198647146a 0x9c413681530b12 0x1cfc3c687d10586)) (q (w 0x3641ce876d004e 0x1eec07f82470182 0x39403987af000a 0x86c08686ec80e7) (w 0x50211ac7d910e6 0x1cc39f82350356 0x16bc50e407381fe 0x1d741d582f281ff))) (q (q (w 0x29ca0a0c305084e 0xfd425e41ab8422 0x1a9c2078148846b 0xdcc1fb83dd07f2) (w 0x22a2140c31b0102 0xa3e2ee828d8b6a 0x21442c580030129 0xe5c2608551032e)) (q (w 0xbcc3248697015a 0xf240a083890d42 0x1d2c18288cd138e 0x1842988533006e) (w 0x18f426e81d51676 0x1d243a2875307de 0x240c21a85af009a 0x1d2a001c21d0eae)))))) (q (q (q (q (q (w 0xdc4814095806e 0xbde0f782e8815b 0x8434e86c10ab6 0x87429787450ea6) (w 0xc360018705078a 0x134a1cbc6771349 0x15fc2ef81ef036a 0x16d4223878905c6)) (q (w 0x1c1410e877b078a 0x7520dac52f03aa 0xc297877b061a 0x291a186c617043a) (w 0x1734548439d891a 0x75412b87050afa 0x1774147815b15f6 0x1d143a9830d0eb2))) (q (q (w 0x874001852f0b6a 0x14bc0bf877a84af 0x1c14010819682ff 0xa7c15281d502fe) (w 0x14bc3a28753036a 0x26ba001c00304ae 0x28da0bfc52f0042 0x239413641b5865e)) (q (w 0xa3e2c9853c84af 0x15f2186c3af09cd 0x2045ba43c5893a 0x108e1f084ba87f3) (w 0x21e203ec13500f9 0x1d643a5842788ee 0x2ab430c82e88987 0x1d2410e83ef1676)))) (q (q (q (w 0x1d5a269c759009a 0xef2261c4d30986 0x130e3ac84c3006e 0x1bc41a981130d9d) (w 0x1ca40b6825501b2 0x44e3ac83bd0986 0x956287813705f9 0x269c236899f0fc9)) (q (w 0x240c3e587570a5e 0x474314845285fb 0x1b3c17e8353023b 0x44c2eb8121026a) (w 0x1bdc12a874f06ea 0x4762eb811c85fb 0x1b3c03c88250335 0x9541ba811d06a6))) (q (q (w 0x16542d3824105fa 0x215c27786170a4a 0x1bdc027816d04f2 0x13640cd43bd8226) (w 0x1d5c49686d700fe 0x1d3c17e83bd1206 0x13c1ba874904aa 0x165442b82790dee)) (q (w 0x149411f82410b4e 0x5b408984ef0c2e 0x143c12a8168809f 0x240c48d875684ab) (w 0x81411286d701b2 0x9543a7816d0336 0x95637b8113009e 0x1d2412a80791331))))) (q (q (q (q (w 0x4d44cc4255809e 0x18d212ac04f04aa 0x6fc4ef855f153a 0x7ac2d185a7047e) (w 0x175c37b8255055e 0x7ae027816d0226 0x14440b4807d1331 0x44c37b804f03d6)) (q (w 0xc394404f82da 0x150c353407d809e 0x19420b4c5c71102 0xaaa0f5c1bf0bde) (w 0xc6c21584e3076e 0x143448187cb0b8e 0x1f43a78255898a 0x20ac251843a85fb))) (q (q (w 0xbfc054815104e6 0xefc10482ab0d9e 0xcb40b983550716 0x1d143a983850a06) (w 0x131439481130bae 0x240c02787cb0b8e 0x7fa0a8c74d0e92 0x1d3c0a884fd07a6)) (q (w 0x54608982fd00fa 0xbf40a8836506a9 0x5a410e880482a3 0x104447781eb0bda) (w 0x1f2c2e387290d9e 0x53437b8113009e 0x544285817302e2 0x1f43a784c50bae)))) (q (q (q (w 0x17bc0a1816883ff 0x18e20b4c6f70bda 0x7fc0b48b671206 0x175c0a8850b02e2) (w 0x1f43a784c50f96 0x234c36b41698226 0x12341e683db1116 0x50c236808a83ff)) (q (w 0x16842ed85ef0862 0x1bdc19281ff0c6a 0x4c2045c5c70b5a 0x61c031806115ba) (w 0x7ac0e0821d0306 0x22c36780a90822 0x5340b8817302d2 0x1d1437b81510a16))) (q (q (w 0x1d5c39481130bae 0x171c3a484c51206 0x1d3c02782fd0f96 0x874570407d80fa) (w 0x1f42a5804f0e52 0x6ea03ec2fd0e92 0xd2406c880d0b26 0x1d3c18f850d098a)) (q (w 0x1ca43a4804d0006 0x13fc31a408b809e 0x123425d413188a6 0x5a62f4863882a3) (w 0x152c0a881fd0c6a 0x22c2eb83ef1676 0x1ca403e80d90226 0x1bdc1b7408b809e))))))))) (q (q (q (q (q (q (q (q (w 0x22e03e808b0732 0x1d24026839d0ead 0x254045848d155a 0xf14523407d80fa) (w 0x22e4e18a3b041a 0x13c03e82b904e9 0x1f606c83f8809f 0x12f436b83ef0e92)) (q (w 0x106c3e58477046a 0xadc2a08610812b 0x28342e0854b09f2 0x1bdc1b188cd1166) (w 0xfbc0a885e90e8a 0x44e3ab804d0e92 0x1b5c0ee810d0201 0xadc05a80f50c22))) (q (q (w 0x18d427c82b905ae 0x12f423685e90dee 0x2d6026874907de 0x4ac05a86251069) (w 0x114c2c985a9082a 0x1bdc089832d0e3e 0x119c4e180d90bb2 0x12f423681511512)) (q (w 0x1d2420d87cb07de 0x25604a8757009a 0x2174196848d1125 0xb2c0278751124e) (w 0x106c3e580950eb2 0x2d6260841c812b 0x1d2c01b8a870e99 0xbfc51d810a81eb)))) (q (q (q (w 0x8040a4842b0e9e 0x2b2c253846d08e2 0x16b43a287530516 0x1d3424c89030eae) (w 0x3d43a4874b006e 0x3d604a804f0ea2 0x13ea080c37f0979 0x7a417481e103ce)) (q (w 0x1d4424c87dc8227 0x10343a683ff009e 0x4ae04a874b01ea 0x5263a589350515) (w 0xbfc18d810b0e9d 0xa2c0a484a708e2 0x1d243ef84991476 0x240c3ab85ad0256))) (q (q (w 0x3d41ff840d0e9a 0x1d143a980950e96 0x17da027c04f0ea2 0x25623c84b7074a) (w 0x3d602787f10e85 0x2ca085c2c10c89 0x2b840ea854b0a5a 0x1342e0874907de)) (q (w 0x174410e80030e9e 0x4ae23b88a28167 0x5263ac80b30eae 0x294c22e80310625) (w 0x110c33d868f135e 0x273425c84bd0e22 0x11dc4fa8149099a 0x1d4c3ac80b30eae))))) (q (q (q (q (w 0x13c00187430e8a 0x206c3a1821d108e 0x13c394874b0f96 0x52629b82148167) (w 0x1b0418a83350ab5 0x123c58e869d0d1e 0x2a044094151892a 0x15f434e84470d82)) (q (w 0x5c4197883c82e3 0x54425b846d08e2 0x1d4c2ba856f03ce 0x171c2d6841b0e8a) (w 0x1d0c1f781490e9e 0x195c2144149809e 0x125418a804100c6 0x9c2020c32f036a))) (q (q (w 0x82c0a78ae103de 0x2421c868905ea 0x2c743478315086e 0x5240208aad091e) (w 0x16b420d87450ea6 0xfbc02787290e86 0x2423c8ac28013 0x2601b874d07de)) (q (w 0x273a020c0cd0aad 0x64c0c140638b4a 0x5261fa821f0aea 0x1b5c140832d0081) (w 0x1d440aa80630292 0x243a4831b04aa 0x1ca43a1874f0b8e 0xc01b874d009e)))) (q (q (q (w 0x2162001c7290166 0x3d40014009809e 0xe05980ad0eae 0x10602680f50ead) (w 0x1043a483ef1121 0x13452387568083 0x243a680370e96 0x18c556874880c7)) (q (w 0x261c4b58b3480c7 0x194c0dc80f0815b 0x23c41838067040a 0xd4402b836306ce) (w 0x15e01f83ef065a 0x19244d480290849 0x584061871b070e 0x1054367803f093a))) (q (q (w 0x18c3a2875307fe 0x11dc40d804f0e86 0x1d3401b874b08de 0x3241c3403f8012) (w 0x1b3c054849d02c2 0x114c196805706c6 0x5f43a982dd007e 0x123402087590ba2)) (q (w 0xfbc027874300c6 0x1d2c23784770e92 0x1fc004874d006e 0x18d201fc0030dae) (w 0x92c11189a308b2 0x1fc01f8ae3010e 0x1d5c2f480ad0dae 0xfbc25e846d08ee)))))) (q (q (q (q (q (w 0x174400186f70e92 0x18c24680410eb2 0x243a680370e96 0x11dc504808a8007) (w 0x1d4c001804d0eae 0x1d0c266874b0e8a 0x1d3401b881b009e 0x3cc36b40038012)) (q (w 0x13c3a18003021a 0x261ca81068007 0xde3c2826104c5 0x129c25d81c516b9) (w 0x12d44fe8855144a 0xfe16582e91212 0xc5a020c35313bd 0x1182026c5930b36))) (q (q (w 0x35c076404f801a 0x18e11c8ada80af 0x22e3dd80050f5d 0x20ba004c4ad0011) (w 0x2a62f684ad082e 0x10aa056c46d001d 0x2ce23685f50d46 0x92076c39b0c69)) (q (w 0x16647d834900b2 0x3c62e884ad01ed 0x24ac4ba8b1b0049 0x172c56c890481eb) (w 0x37406d8024820f 0x54606880248293 0x1ef40b0c0050f61 0x13e02787b282e3)))) (q (q (q (w 0x285442883a90521 0x61e1e783fa8307 0x2ce09380b3134d 0x15f20c3c3b1030d) (w 0xa9433d41939202 0x2b6056864c836b 0xbac10882070741 0x26ea0ddc4991476)) (q (w 0x22620f3c52f0b6a 0xa6c1ac41e9891e 0x3040a6877c83ff 0x1132100cb331136) (w 0x35c012420981a6 0x41c001420b86de 0x82c069836e820f 0x8464d680028417))) (q (q (w 0x79a0c6c40f0319 0x57e29788c902be 0x17f20f3c94b12c5 0x11dc29789e9123a) (w 0x16d444187e6842b 0x1cc41828732843f 0xd344a583768447 0x8c00f80188497)) (q (w 0x7e241848b0033 0x62011c29d14d9 0x2c2a12ac47f090a 0x19dc44342718546) (w 0x1a7c403828e84e7 0xaec08542758b1e 0xa0623f883e8217 0xa3e15c89d90865))))) (q (q (q (q (w 0x27a148c38d15bd 0x168421742038406 0x2c3c39a42ab8b1e 0xfe24f803e8577) (w 0x2ada160c0050a41 0x3940758abf01a6 0xb7624a842285af 0xbf61ca84ad06ad)) (q (w 0x12e211ec23d0005 0x27e42b9430788e2 0x343d543138aaa 0x70c3b543158fa2) (w 0x16cc0e382eb0fce 0x35c27041c78542 0x4ce0998002865f 0xa12dc25b0005))) (q (q (w 0x4fc001425f84be 0x98e1318002827f 0xa12ec25d0005 0x1714001425984b2) (w 0xd462e58002869b 0xa1aac5c90005 0x8e400141398272 0x8ee11d80028473)) (q (w 0xa09dc13b0005 0xad40014145828a 0xace1598002856b 0xa1abc84b0005) (w 0x25540014359917a 0xdbe468800286cb 0xa156c2ad0005 0x25440014337866e)))) (q (q (q (w 0xdfe284800286eb 0xa1c2c4510005 0x2b64001438795ea 0xe6e59280028733) (w 0xa1cecadb0005 0x2c40014295852a 0x45608a80028163 0xa0fcc1f90005)) (q (w 0x1c3400143b18f0a 0xef63eb8002876f 0xa047c08f0005 0x1cf400141db83b6) (w 0xcee19d8002878b 0xa1e6c7210005 0x137c00142f185e2 0x103e410800287b7))) (q (q (w 0xa208cac50005 0x223400140bf817e 0xf2e1e58002882f 0xa0fac24703e9) (w 0x6c40014317862e 0xe612380388363 0xa0fbc1f70005 0x1cc0014237846e)) (q (w 0x69e0d3800280e7 0xa01bc0370005 0x134001406380c6 0x91e5638002809b) (w 0x16f2001c2150005 0x6210ac30f10b6 0x1832187c481090e 0x15c42e6828513f2))))))) (q (q (q (q (q (q (w 0x203c40b810315f6 0x40e2ee85ad152e 0x173c31a81690c61 0xf5c505857c82d3) (w 0x6d21ebc52f07a2 0x2cc402c41b5853e 0x7ec31a40598692 0x2bcc2ae85111032)) (q (w 0x11242d285a10896 0x27520fdc3490baa 0x35c225441d881a 0x167412f44238696) (w 0x32413744258b1a 0xec12c426f82a6 0xd44206836514ae 0xa8c24487ba8077))) (q (q (w 0x21fc08587d28853 0x282085c0bb05ca 0x3f41ca838f07f6 0x43400a8013010e) (w 0xa8c053875a802b 0x972050c477116a 0x296425e40a7856a 0xae42e9803681fb)) (q (w 0x1f6c17287bd0ec6 0xe3e3bc87b7007e 0x1d8a1cac6090a91 0xa5614a838715ca) (w 0x1d8a1c3c29b071d 0xe1c12e82390af6 0xa561aa82950e6a 0x39a1c3c23d04b9)))) (q (q (q (w 0x77401e40df81be 0x37a0a1c14309d6 0xa8c49d40df89f2 0x77639a87410582) (w 0x9443e6858710bd 0x152427581210842 0xe3e2d985c7001a 0xb241d281cb0811)) (q (w 0x2cec1b6858712ce 0x13d410e84b11276 0x13241c787b50a9a 0x221421441cb8b66) (w 0x46a0e5c46d0396 0x72c3de800b001a 0x11b42e3841b03ba 0x2c8c1c5832d07fe))) (q (q (w 0x171c2d2814301be 0xf541a383d305f2 0xc6c1b9837b0a1a 0x1034594819d0092) (w 0x96a024c0110b42 0x1240a280bf072a 0xd1c17c8b230286 0x16942d485c70716)) (q (w 0x2ca4008819d06e6 0x16c07340498636 0xdec286840d06b6 0x440ce831b06e6) (w 0x1bb2024cb290092 0x2c8a05fc7bb0a3a 0x1264e7804907ba 0x17da06fc599149d))))) (q (q (q (q (w 0x242c21d411b8b5a 0x50e24a854f0672 0x1cec1c0803f0e81 0x1bcc1a8836f0e5a) (w 0x10f20cec72b0472 0x1cdc24c84b90ac2 0x67406089950762 0x1cac03183510242)) (q (w 0xf942be419d8fee 0x129c1838a3b03c6 0x2b2c0e388a705ca 0x1cb439d84990546) (w 0xe820cec19d0582 0x171c39887370a76 0x12b41dd8afd108a 0x1cac1f3848d095e))) (q (q (w 0xbac17281e30586 0x1034396873b1476 0x1d04151819d0e6a 0x171c4f387368397) (w 0x72c206846d085a 0x776151819d0e6a 0x16b40ee82a30bf5 0xc5a0e5c1cb0bba)) (q (w 0x7761a885d901b2 0xb062e887f10e81 0xe141618a2d0075 0x35c06986b1064a) (w 0x67439a8365081a 0xec16089d68077 0x6341dd81dd0e56 0x67439a840d15fa)))) (q (q (q (w 0xfa01dc1cb06a2 0xaea0c6c72d0e76 0xee01d873f033a 0x8642b881cd05c5) (w 0x1cac0ff8ae2833b 0x35c06980d90d62 0xfd434e86d507f2 0x12ec398846f07ca)) (q (w 0x1cec55689cd0972 0x1ccc00287350e5a 0xb2429541cb8076 0x7fe15c843283bb) (w 0xc8a0e1c1c310fd 0x244c53a42bb8076 0xff200dc5d50036 0x146c1e78035061a))) (q (q (w 0xd618f8a7706ee 0x1ac412583ad03cd 0x1434262801b006a 0x6e1a487810baa) (w 0x175424684130891 0x6e0e5801b0692 0x15ba01ac2ff1185 0x11dc25e41e787de)) (q (w 0x1ae0358b188497 0x3cc36a810d05ad 0x280c17442c18e56 0x124c24e82e508ce) (w 0x28342a5816885af 0x127416b84670572 0x1324396873b0926 0x1ccc0fb81cb091a)))))) (q (q (q (q (q (w 0xfbc12583ef0076 0x6c39887410582 0x72a00dc03b0e66 0x20a00dc01b093e) (w 0x119c506424b8d2a 0x124424d81e705ea 0xec399872d07de 0x13240e587390a9a)) (q (w 0x2d5c39c41e78036 0x279455c42c1859e 0x12a2167c54d0626 0x1cb41f588170d72) (w 0x12940d287390a9a 0xb040f382d50956 0xb3c26481cb0036 0x6c39c82c103ce))) (q (q (w 0x3be07782e4834b 0xe9a0f3c4ab0395 0x2c7c29b81e708b6 0x1cb439d854d0206) (w 0x6c39c803b0e66 0x12ac1c441038bba 0xa1416a867b094a 0x1cec2a68a97163e)) (q (w 0x17742fd81cd0e5a 0xec39985b10f72 0x6c39c81cb0206 0x15fc34a801c8207) (w 0x736520861d0ce2 0x73416786d30951 0x12ac2a682cb033a 0x1cb439d8103094a)))) (q (q (q (w 0x1ce421a81cb0992 0xba2081c1a50036 0x146c21f857312d6 0xe40d8419d87be) (w 0x8c453c86390a7e 0x67418f85a50686 0x168420985930de6 0x6c08187410ba2)) (q (w 0x67459881cb091a 0x17440e5848d063e 0x40c20985a10e82 0xe421182fa8073) (w 0x72c24686f3082a 0x3e44d0825a8073 0x2341dd85ed08d6 0x12341aa8145007a))) (q (q (w 0x2754219831f0396 0x34c358807b0182 0xb0c2e88b010ffa 0x72c24683e70e56) (w 0xe601c81030e82 0xe4398812b0e7d 0x1cc201ec03b0e66 0x5a046c0391146)) (q (w 0x9ac06180c909e6 0xd5c143872b04da 0xb9407782d70552 0x1a1c2a586350572) (w 0x11bc23a871b141a 0x17c42f483ef011a 0x1324396873b007a 0x6c39c81cb091a))))) (q (q (q (q (w 0x1cc408187410ba2 0x127401d87330072 0xec39983190396 0x6e0a2825a802f) (w 0xe644780470865 0x16dc11682a70215 0x6e201ec2a3116a 0x19dc1f084b7041e)) (q (w 0x1dc09786610c8a 0x16042ef85e10842 0xa8c2db84c90dd2 0xa9a023c8b50176) (w 0xa8c37480470b06 0xfbc2058016808f 0x6c358408d8e62 0xeec10b889f160a))) (q (q (w 0x122c15a85d10462 0xec37983230906 0x6e1aa808d002e 0x27d42498921160d) (w 0x1cfc1068a090b62 0x1cec24683c30036 0x1d0400b846d0e5a 0xec39985b1031a)) (q (w 0x1cac00b846d0972 0x6e00b846d097a 0x3c4225848b0461 0x1cec01e8aed0e7e) (w 0x5c23684c90de6 0x1cac0c68741011a 0xaec00d803b0e66 0x5c23684b9091a)))) (q (q (q (w 0xfd403e86d48037 0x5c23684bd0036 0xa2c39a401b811a 0x5e00b846d0036) (w 0x23ec4958b1b0d61 0xd7c24d85648037 0x1cb439d854d0d76 0x1cdc260835d086a)) (q (w 0xf600b801b0e72 0xec10b8aa10655 0x159c25d407d802e 0x24ac03e832d1006) (w 0x1d042e887390e6e 0x6c00b8517007a 0x14d40db86d4811b 0x1ac420a820881e3))) (q (q (w 0x1234495807d0696 0x1d042e880f1011a 0x6c00b8517007a 0x1d6c26784208037) (w 0xf623b82a30eaa 0x14d415e849d0295 0x11bc4c389f31156 0x1cdc39683f5097a)) (q (w 0x1b5401d8733002e 0xf5a00dc01b021a 0x22a40ad84a915f6 0x1f62dd852f0bba) (w 0xd5a046c67d0495 0x11433a875d02ea 0xd8c0ee8a070cfe 0x2a7c1b6862106d2)))))))) (q (q (q (q (q (q (w 0x185c111855307c6 0x1cdc398807d0e7e 0x1cb401d8733002e 0x115c30d40f18e76) (w 0x83c0a585e314a6 0x16ec1b6856f0ae6 0xac405c864881f3 0x1354268802b0282)) (q (w 0x1a6c2808663097e 0x1ce404185d50d2a 0xcb407c854b0a9a 0x1cec1b48363008a) (w 0xec39985bb0e5a 0xfbc00b8737086a 0xec28c822301e2 0x5c39b801b0e62))) (q (q (w 0x48409482f081e3 0x1cfc078853309ae 0x16ec396873b00fa 0x6c01d87330446) (w 0x2f203ec0170e6e 0xd8c022802f080a 0x26a456988ad05be 0xd34309846d07de)) (q (w 0xec1118733056a 0x2f600b87370e62 0x193c54f888b00cd 0x2e40ba863f0d42) (w 0x2e454181408173 0x11429885bb138e 0x852078c3ef06c6 0x26a407880bb8176)))) (q (q (q (w 0x14bc39f85e9017a 0x16ec396873b0a5a 0x1cc401d87330446 0x1d0400b87370036) (w 0x11405c40bd80fa 0x271c4d4847506c6 0xdc4396873b07de 0x13442c2875d005e)) (q (w 0x88c2dd80bd09ae 0x6c398803b0e66 0x76a022c0170e6e 0x14d439f86d5021a) (w 0xdc423680450b2e 0x1ccc03e8741017a 0x1cdc00d87310076 0x2aa43094017802e))) (q (q (w 0x2a9200dc5db0afe 0xac4000802b0682 0xe2433e86670d2a 0x161426a84030b76) (w 0xda41e08aa48003 0xec00b8322808b 0xee01c8a6c802f 0x2a5c1b682c90941)) (q (w 0x22a42a68b1f129a 0xef400b407d8bba 0xe8454480b68173 0x2f62228680816f) (w 0x141a07cca6b0ec1 0x46a081c5030a52 0xb6a085c3830b02 0x14371411b8abe))))) (q (q (q (q (w 0x81443941298dc2 0x5060d18016825f 0x5162c885a704b9 0x97209dc13b002d) (w 0x97a0a5c5930b52 0x3640fc415b847a 0x67654d8634831b 0x39c028814b089d)) (q (w 0x168c12e405181ae 0x8d436c414b8b1e 0x1b603680168347 0x1d7a0d2c2390621) (w 0x5a0d8c7650092 0x23ec012419f833e 0x72e093821e836f 0x8c20e6c0d9066d))) (q (q (w 0x76e2068b0d0502 0x49c44a81630311 0x58e33a84090cd6 0xe4017c02f0155) (w 0x2d43b340ab8866 0x1da4556875f00b2 0x16bc1d783b50be2 0x17aa02cc53f0eca)) (q (w 0xb1c2968059091a 0x174417085e9057a 0x20c202cc9850572 0x124c31a857d0a96) (w 0xf941f684b9091a 0x2442e880b5897a 0x77623685e90ed2 0x79e3b1800d1189)))) (q (q (q (w 0xa6c2f4861303ba 0x12b4257801883bb 0x15c42a586350413 0x79c2e885e900b2) (w 0xae44c282c305c2 0x27b42be40598a5a 0x8561508601041b 0x8541a6805903b9)) (q (w 0xb8405a847508de 0x1da415e82c70122 0xae40f385d10bd2 0x83202cc9850586) (w 0xbac10c81dd8cf6 0xb1c048847508de 0x1d8402c8769057a 0x270c2be420d8586))) (q (q (w 0xb941f283ed057a 0x85e10c820f097a 0x5c36c810d011d 0x184429681d50a6a) (w 0x722047c34d056a 0x11d438d857d0cce 0x115418341c988de 0x14e029815c843f)) (q (w 0x7d20aec0050629 0x174400441f58a46 0x88e2e882fc8013 0xb9a0fdc4af03f5) (w 0xd3405342358b6e 0x82e008820a814f 0x105a0c8c51f0321 0xbbc1cb424b8546)))))) (q (q (q (q (q (w 0x2ee2df80ba84b7 0x40a13ac58d04e9 0x173c09841038b9e 0x32e12180ca8263) (w 0x2b200dc5770035 0xc9c1c040ad8166 0x5a059c23904ca 0x4d400b4225844a)) (q (w 0x4ce0998016826b 0x5a121c50f002d 0x144400b42818a26 0x1fe03f8016850f) (w 0x5a042c085002d 0x1d400b407980f2 0x1c6038801680eb 0x5a09cc139002d))) (q (q (w 0x59400b4195832a 0x59e0b3801682cb 0x5a0b7c16f002d 0x4dc00b416d82da) (w 0x63e0c78016826f 0x5a0b5c16b002d 0x68400b419b8336 0x5e60be8178802f)) (q (w 0x26d20bec17d0a31 0x2141bb41a188e2 0xac62e9800a854f 0x12a15dc2390821) (w 0x12e128847d0b12 0xb0603c813d0049 0x2d4a164c085033d 0x5ac01242cb8bb2)))) (q (q (q (w 0x5940f98278859f 0x654400802483e7 0xcfa0cac07900da 0x9e413f82b90b4e) (w 0x175c0b6868d0182 0x2b629780ac85ab 0xa4443584810151 0x3540a840a9883a)) (q (w 0x20d416c817882a3 0x9447d8241027a 0x39c03d808500de 0xa0c22542d781b2) (w 0x1a441a485a90b4a 0x5e2141c0d90ba2 0xc84215417994f6 0x4e403142db890e))) (q (q (w 0xb9e03c80e685c7 0x364348816d10ad 0xbe6192836485df 0x5da17dc0c30ce5) (w 0x4e412c42fd87a6 0xc460b682c0861b 0xdfc11e813b04bd 0x1e4075423d86a2)) (q (w 0x5040bd819e8627 0x9fc14b801682f7 0x5940df429784f2 0xe04157823f04f2) (w 0x2c609d80b0847f 0xc601980311021 0xc560b682430651 0xc6611c824b136d))))) (q (q (q (w 0x2ba218dc297033d 0xb04012891305fa 0x2d62160c06d00f2 0x1d410142fd8436) (w 0x61c04f40138026 0x274c2b98205014a 0x41437d40758a96 0x119c4e18aad0d3a)) (q (w 0x231c37d40a59512 0x2a24556869d091a 0x1d4082c4671386 0xfbc4c586d900fe) (w 0xa642e8875f0ec2 0x18e42e085e9086a 0x3640ca80e080eb 0x61e28a85d100ea))) (q (w 0x14540c3813b05e1 0x3c41b441878c72 0xfbc3b280ff0176 0x1d7c3b08075116e) (w 0x24f203ac4350532 0x21241658627029a 0x17442d385a5097e 0xbb81b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9683585822810724056103795356985412945772724781096),(1,68726255427636),(2,712789),(3,67),(4,1153061707776221399),(5,139649050722388),(6,16980287575),(7,4612140932571314167849),(8,163),(9,72239811696543703319486504),(10,990901878916186245),(11,1044931881714384936),(12,14631420108),(13,76473561092628545931092036),(14,98531513046213137300832328),(15,16980353230),(16,68726725320795),(17,2150187976193165593699170983927814),(18,9798992004),(23,378322711207911430),(24,37936842579973),(26,13221044294),(27,9076829513045653504052),(28,34088551882759),(29,17614339903451804111510816558892253223),(30,68726255427637),(31,8523694146),(32,5172586445541567549735895783719047),(34,3726625152293264719880),(35,4644981316285982675695985943289896),(36,15369674953),(37,19275854677678206057915487457489788964),(38,116010758881332),(39,139103523487844),(40,1108003718450700340),(41,113262516691087),(42,13825794191),(43,127008023134343),(44,1139510766987632701),(49,117110270623796),(50,40136738152465),(52,8117526759769019318404),(53,118208238592135),(54,9195020328),(56,110510113611816),(57,16912449588),(58,23478213707735945648113406431870483784327772938280),(59,522464291522715721),(60,9195003944),(62,38388006981258741489000514),(63,9731907624),(65,98531217821736868141146180),(66,13490004008),(69,138552828133500),(70,17614339972784909714679224528248799298),(71,9335043393275981905972),(72,1491011),(73,1040453574143393942),(74,563017031416004685),(76,1826889),(77,43984559145005),(80,1044961016020639797),(81,1040453574143320214),(82,3911092589731355467799),(83,16980000820),(84,9408825884122061283490),(85,3099332257800228478997),(86,959335446885081129),(87,876585),(88,125906362728488),(89,1148518521837371444),(90,347129557624168723106838430314872911036462),(91,309517049159798754662337069100),(92,1031427681042202664),(93,9482774996600688664679),(94,631414407583770546413858341030),(95,138552827576444),(101,9371891850381238648979),(111,1148548762098712766),(118,631423777755140872551546732710),(119,507949),(121,450577),(122,14430052512),(123,1108007568822427798),(124,1135023666544484406),(126,117661166698582),(128,37783211921962911301910588),(129,631419546256495281921452195974),(130,5172633493308537682151073275985973),(131,968391030490578996),(132,51132458672198),(133,563009333223923780),(135,10884056434532395089986),(136,70126220825214540153864254),(137,6912786479),(138,120960709206068),(139,32039928803539491790110764),(140,69827377463351),(141,9408915964909225197750),(142,347126400342684525696321383179562964672662),(143,8486470664937690030214),(148,117661972430864),(149,8389304393),(150,10773132750418941878276),(151,1450111),(152,5172633488774476053746941877870742),(153,95118829191208),(154,95118829854760),(155,125905692565544),(156,90718635196456),(157,125905154768936),(158,118209782268051),(159,11610923060),(160,1044931881580167208),(161,6912925775),(162,15235252276),(163,50583642497097),(164,118209782145156),(165,16845865012),(168,12282159236),(171,77380661434359820144066734),(172,56628540219439),(173,134151425646644),(174,8322375767),(175,117106377793596),(176,139652204838999),(177,1382794583035216102059409738841015872605487145),(178,100617059360808),(179,96218475716648),(180,1148548762367148222),(181,100616522227752),(182,127005875298344),(183,127004801294376),(184,139652339761278),(186,14647097636781151133702),(187,1035941177416278183),(188,569519521387268814209994252329),(189,70126183859667699789512744),(190,128108407095337),(191,15053106172381310361666),(193,802220208106179431311551528969),(194,9297839136966555172918),(195,349852647063461339690293513577529128435752),(197,14294949957),(198,1108003718115483700),(199,128104313167912),(200,38085258954455229361668140),(201,21103969149528886392166476535352999980),(203,33551491928950896100589612),(204,9371905371622259269685),(205,792724804889280552),(206,5172633493308243056726681073467526),(207,1044926384022028328),(208,1024091),(209,100065222557750),(210,127005875036212),(211,16845668404),(212,68726859538473),(213,8388976681),(214,13490110597),(216,959366782899519542),(218,1842040974185308206),(219,1040449724912550020),(220,6375989296),(221,37782842964554092319834153),(222,76775866388575340004229286),(223,102266259734690),(225,4279914871318385139757),(227,8389042221),(228,17614299415393040341754722489284788264),(229,563009333827641385),(230,9408807852128613974068),(234,7248412713),(237,9335020892328396644514),(238,32039854976030800305569836),(242,9076870068535266394247),(243,139102583701558),(244,6107619350),(245,5172618633494152180603390147264674),(248,932355636938809477),(249,824256050333138984),(250,8389484597),(251,127008962437172),(252,1107986125392363572),(253,1148544913002586313),(254,77380661294731186580938902),(255,105007051874326),(256,574474001885821943895132921909),(260,140202699579596),(261,127008492937348),(262,1139527266171854911),(264,6936430685860395515956),(265,16039616529),(266,262470491963644317753300918318),(267,3911124121525816885297),(271,68727262109756),(273,1148544363515273416),(274,97318390079528),(275,262470492148156797235449135121),(276,572013783363805225),(279,122609573920912),(280,8043748802220925706402),(282,68725584339012),(283,968374536339898420),(284,12282388532),(285,12550823988),(286,959376681658122280),(287,9408663730892552978472),(289,128108608659496),(290,13422952529),(291,6936430685860395556916),(292,4280086022948034895910),(293,134152364990525),(294,12013199415),(295,32988905898004),(298,139103053717710),(299,391851654649405462),(300,12617809972),(301,262470492258846274375459053572),(302,134153036513332),(303,134152365310004),(304,100615448461398),(305,1107989974219931700),(307,954863736451006548),(308,105016045478050),(311,30239925542919),(312,68723168157716),(313,2150183033198864486649485104529412),(314,77380661398322226495414472),(316,104465886920854),(320,128108474212392),(321,9408879927316784275622),(323,128108608430120),(324,1144052852273684565),(325,753751),(326,68727664844845),(327,74357129229057802709164085),(328,117111814430853),(330,125908443381812),(331,609136623778200762978118205480),(332,7181353014),(339,1044945627757707304),(341,16846069956),(342,1139514621251829812),(343,1148522920622260386),(344,1112489724348448852),(345,139100905906228),(346,16980090932),(349,117110606323764),(352,8486470657789723222056),(356,1044945625609961512),(357,118209782366374),(358,69825297080375),(359,824250550828695592),(360,571987392802971689),(361,213862125658156),(362,8523219990610918957096),(363,140202162593975),(365,15369674957),(366,5839118409),(367,454914145604149284),(369,959367334869762088),(371,10067419176),(374,8389238857),(375,1040449724912951336),(376,16979886132),(377,32039670540121858879045636),(378,37782953658532082238308398),(379,7449477167),(380,1031442526463107124),(381,2150098844510410864821968847290372),(382,463901000940527624),(384,8560329705974398378119),(385,522473088689479753),(387,8389378139),(388,7637744768020833730696),(390,103363018915880),(391,14832804046),(392,8523364136588206456872),(393,10738507816),(394,1040457421293019176),(395,1108019661033881652),(396,1098978922781376553),(397,74357498019799896817729576),(404,8560329707622524969126),(405,70126110207819738898301060),(407,1040449725718405255),(408,463924644064911433),(413,95668518797364),(414,68723168157732),(418,8781695141206782714022),(422,16980549684),(424,16443416628),(426,16443547700),(427,16980041780),(428,1098981675453677620),(432,1144053402029178932),(434,118211795779636),(437,69825901346871),(439,134152365383732),(442,15235055668),(446,1040435979809603750),(451,134153036259380),(452,15053020595190753755202),(454,121510330744965),(456,824228557710147671),(457,932334193106534532),(460,1098986623591301172),(461,118207835955252),(462,117109935079476),(465,252563948965760251819355848708),(472,125906363392052),(475,68726255484980),(476,9076870067981147463751),(482,16577429556),(485,117110606028852),(486,77380661434346622783094836),(488,68726725238869),(492,9445872489157440684194),(493,16980287540),(504,69827176546359),(505,589329584920792348176835461254),(508,13490110609),(512,7248404528),(516,37480722248663321169739820),(517,1810512),(519,16979746868),(520,117110606282804),(524,1004420378876600466),(526,1148536116775346377),(527,140200551833772),(530,16577232948),(531,8523849813),(532,8154424768003639320629),(533,14765695172),(537,34088551882774),(544,88859848194340627136561192),(549,122060220711062),(559,307041169708493863709275947074),(562,15053034108739421585474),(563,5704884297),(569,8560329651539981877303),(573,631419546256333135290557579426),(595,770125),(611,15436906723),(614,450607),(621,33539064520726),(622,55530236485637),(630,2400521),(632,1040457422434017446),(635,139103656788055),(636,77078245444448234050519202),(642,139103657705574),(654,712721),(658,6752310062980900307046),(659,7248404551),(666,884753),(668,1148518522240024624),(674,125908511531141),(675,626473226745166383066574487697),(684,3099291723202411151364),(685,13503584176538181550126),(693,138551887888478),(700,712783),(701,450601),(702,262470492037476332793191841836),(715,68726255427657),(719,307042076882487434695424983106),(754,69825297096763),(755,138546250604636),(766,68726725247036),(768,1842030525804879918),(776,1139544861982818492),(778,9408884439714383716527),(783,33551491843369857588731909),(790,139102516748421),(792,1153061708313116862),(798,55530236485640),(800,1787965337157812228),(801,8389115949),(803,1823994134176776196),(818,8560329707621518287023),(826,1783483730447679532),(828,1819512527466643500),(829,1842030525603495980),(830,14499618272979467206722),(832,9408695262138332397718),(833,37480611392548597437677612),(841,9003042556540749717573),(843,3252551),(846,14942340130748496445506),(848,14610298737421724516418),(854,139652943814862),(861,7382802509),(862,13540387581146570522690),(882,876617),(885,9731899415),(890,563000536661000252),(892,16913301571),(893,222108462858293),(894,110016271317446433922424869),(897,1638507),(904,1024045),(906,9408974522152426127550),(914,1108007568553976006),(919,9335178535360133562461),(931,5838921781),(938,68726725247029),(955,423386197889835030),(959,68726255165481),(961,5838921778),(963,1819512527668027438),(982,8389115963),(1005,491575),(1008,69827377741886),(1009,69827377684535),(1014,1148544913002610895),(1016,8523849783),(1019,712759),(1020,69824827285557),(1031,69827377872990),(1032,30240126828564),(1033,33539064520742),(1041,30240126607365),(1043,9335178535359059820653),(1047,7933005284632488460420),(1052,224857241894961),(1056,1044947826982305928),(1058,14295867593),(1062,77078356151936474907336882),(1063,9408884439714182652111),(1076,9335097462319832735908),(1077,140202431144134),(1079,69822679760934),(1101,69822679785510),(1102,118209782169747),(1104,1026920778988101686),(1105,753737),(1107,8389042224),(1109,770065),(1110,454914145604223049),(1119,4899520520),(1120,116560447070262),(1121,4899520580),(1122,117661972742198),(1126,454910296977907782),(1127,55528894308390),(1130,572008833883758630),(1133,5838921766),(1134,8523849781),(1135,30240126844950),(1136,134154714497117),(1139,68727664844892),(1141,522473088689479748),(1144,7600959375060564557960),(1146,16980287698),(1147,3691421734),(1149,127008023060627),(1155,4280108551390592573478),(1167,55530907869257),(1168,262470492037476332793191866412),(1169,51133398310982),(1181,69827377725500),(1184,16913170549),(1187,1035944471051493460),(1189,9076843046387410083975),(1195,15302557813),(1197,139650796069038),(1207,56631627399206),(1208,8523849815),(1213,19275854704914700384683229046326542372),(1217,9371972920119111884869),(1219,507921),(1220,70125113953013925757911172),(1221,139105000128529),(1222,17047404639),(1224,109963377180735),(1236,4899504136),(1237,753741),(1239,1837526928123895874),(1243,491561),(1249,745557),(1251,63777782014020),(1253,9445881522747390746814),(1254,696397),(1259,1108003719927685270),(1261,7674750854956036792453),(1262,876624),(1264,59380406452260),(1265,68726255534148),(1267,69827377799228),(1269,655439),(1274,68727262117947),(1275,9408965508355497582782),(1277,8389304387),(1279,1040453574143418569),(1286,307042378892567893171361120322),(1288,6913040431),(1290,59380540940324),(1292,563005485335814217),(1293,6913015887),(1295,122060220457095),(1306,1819512527466668073),(1308,108312969494662),(1309,1024059),(1315,8389378133),(1316,51682885648391),(1328,110621361560689984376537134),(1329,68726255386672),(1347,712777),(1348,647241),(1350,56628540227631),(1357,1076486768202145926),(1363,1040425),(1366,770121),(1374,463918595744276548),(1380,6308986953),(1381,712784),(1382,1108003720128938134),(1386,8389353559),(1391,120960574890117),(1392,7382573104),(1394,1548343),(1397,3691421718),(1398,10133889077),(1399,122060220833975),(1405,69827176529999),(1406,134154714497229),(1408,1108007568553951367),(1411,450608),(1414,1139528917520589001),(1415,16980304085),(1418,1108003720128544903),(1419,138003609215111),(1430,69823015346224),(1431,83017289097266),(1433,69822679785494),(1434,7382573073),(1435,138554371571901),(1436,1108007568822427783),(1444,963883583378350217),(1445,10067517573),(1465,14429610120),(1467,4279923881266553200681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17042a0813709c9 0x90420a884c81e3 0x1b403c802481ff 0x74c0ec8140826f) (w 0x3fc09b80e0832b 0x7243d341d381b2 0x5344b78113077e 0x114c165832d02ee)) (q (w 0x12340e985930b2a 0x7042e884bd0976 0x4406c823f01e2 0x15404f4113848a) (w 0x50400b81d70612 0x8fc089807f044a 0x41202ac01101b2 0x43436c81138426))) (q (q (w 0x1d7c3b0876700ea 0x174400386390bd2 0x15203ac4350532 0x1c31c80bb030e) (w 0x15603a84350532 0x20c26584cf12f5 0x15cc50682c7057a 0x152c37d86950ade)) (q (w 0x1274082869d0cfa 0x12f4556845708ea 0x1543cd87a907de 0x1c31c85e90be2) (w 0x10d414c85d10b66 0x12f415b872e80ab 0x4342a085c1048a 0x36411f86390bd2)))) (q (q (q (w 0xb3a041c5150022 0x102a09ac297026a 0x7441128613048a 0x17a407f81350282) (w 0x4411f81950ba2 0x1e6408287a681ff 0x1894229832d12de 0xb2c13e814d0c4e)) (q (w 0x17a407f85930b2a 0x8fc07885d1000e 0x18e405d801101b2 0x1b9a041c2c10106) (w 0x1e6c3d4810d0226 0xa6403a80550106 0x18e42f484350ba2 0x4dc0754055800e))) (q (q (w 0x1e9203ac0e501a2 0x277456587970226 0x4342f48129048a 0x79c03a85d3000e) (w 0x15631c80550107 0x4ec23682470ec9 0xfbc15a82f1011e 0xd62047c75f0ec2)) (q (w 0x2cc15680bb8266 0xd342e880d903f2 0x3fe06883168167 0x97a082c5d3062d) (w 0x35401281138272 0x8e42e980ff020a 0x154047c34d011e 0x37411b40558c72))))) (q (q (q (q (w 0xacc05d40d582d6 0xae437d40bb869a 0x270c246869d1396 0x1d845448aad08ce) (w 0xa6400380550ebe 0x270c10a40dd886a 0xba414e89cd041e 0x55c15c800705ca)) (q (w 0xc22082c5d1035e 0x6403f810d0112 0x8144c383d90dc2 0x55c15c82e9020a) (w 0x36411f81af0366 0x242e8801101ba 0x20c21a829900aa 0x165c02387648107))) (q (q (w 0x1d7c3b0876d01f2 0x2a2434e86fa8113 0x123422b81fd0572 0x119c1f78aad097a) (w 0x11dc10b82ea81bb 0x1c06e87a10546 0xbb449040dd81b2 0x2a24175821f1476)) (q (w 0x3743ca87af0546 0x8fc0e085b3000e 0x154044801101b2 0x10d414c8083000e) (w 0x1e5c02387b280ab 0xf60028477007a 0x11e3ca8a870f49 0x22c0fa8007007a)))) (q (q (q (w 0x23c01ec08300aa 0x1d7c07c88a280ab 0x4cc19d408380aa 0x174400881cd031a) (w 0x3f2041c03d0106 0x11e023800508ee 0xf402a80730106 0x15641c8388807b)) (q (w 0x99404880a515d5 0x270c14e82148107 0x1e6c1728a8d139a 0x99404880831322) (w 0x422041c703045a 0x124c2b7845f09e6 0x2ab425e860108ca 0x24447b87db1512))) (q (q (w 0xfbc1168a8d04ca 0x1c0c04187950f52 0x71404d40898be2 0x226044803c811f) (w 0x1ebc04dc2a30fb5 0x20e01e80890106 0x66c00b813b0a29 0x53440982a88113)) (q (w 0x1a14012806d0112 0xa6c34e830d070e 0x270c54480ef040a 0x2c1c3ed82c308ce) (w 0xd3438182650122 0x69c31540a580e6 0x29609580a481bb 0x161c07eca1b0af9)))))) (q (q (q (q (q (w 0x2240a6826b1026 0x1334102821905ca 0x2c1c16189cd1386 0x1fc38182650122) (w 0x2943cd80f30dbe 0x15f423c8682814b 0x1fc044814d1026 0x83c11084570dc2)) (q (w 0x2ab425e82050432 0x24458387db1512 0x1e541f7870304ca 0xf601e8083014a) (w 0x168458b8a9b0891 0x20e2e8862f0c62 0x1d82044c1f50fa1 0xa543d940a58fee))) (q (q (w 0xc441189a8820b 0xbac02c80f88063 0x1b640d18221130e 0x1641754129821a) (w 0x27da095c221130e 0x4c25d8053091a 0x21c1ef83f7013e 0x35c069802513b6)) (q (w 0xba2009c08501ca 0x814175805380b2 0x17a409586d90026 0x228414080a08027) (w 0x4c07c876d0eaa 0xf2009c03d0252 0x39a009c01305ae 0x4c01e808515da)))) (q (q (q (w 0x1661f289ea8027 0xaf410a805505d5 0x16434e86fb058e 0x21e4e18007139a) (w 0x3a408680f30dc1 0xb5c3b08aed0ec2 0x4e009803d010a 0x27e00287b7010d)) (q (w 0x21407540a18026 0x1474370810d01d3 0x4c094c7a5007a 0x14401240138142) (w 0x174415a840f061a 0xbac10682168143 0x62095c09105ca 0x4c0504135895a))) (q (q (w 0x55e00980730143 0x12f41fa810d0db1 0x3d416b85f101f2 0x45a0b5c03d02ae) (w 0x99404884cd0e22 0x11dc4fa85f10bce 0x45e0b581570b62 0x13e20abc30b11d5)) (q (w 0x2ec42680ff0832 0x8e42e985e9069a 0x11dc0da810082d7 0x742a5816b0116) (w 0x1641c486a10d2e 0x1ecc2608a111386 0x1ed43878295098e 0xd744e687790f6e))))) (q (q (q (q (w 0x45c0028013007a 0x1bac26d401d8b62 0x2c1c09589c300aa 0x231400287790f6e) (w 0x1ecc26081571436 0xd344c586e3052a 0x4ae00285e90b62 0x1ecc09580030115)) (q (w 0x740028085052a 0x143da8013007a 0x59c0bd401d822e 0x4ec042833b033e) (w 0x1c2c009803d0502 0x43407a4117803a 0x1ebc29785350dc2 0xf408b87a70142))) (q (q (w 0x286c12d40a1803a 0x11c423c8a150066 0xedc29784c113c6 0x2cc05887af0f4e) (w 0x4c01e835d0142 0x743d487ab0e16 0x4c00e81288027 0x9dc134819a8027)) (q (w 0xce3fb87a4803b 0xf60cf805d02f5 0x21a02ec4791355 0x3bc01140a18e06) (w 0x2c1c3ed81e10072 0x21a011c8f70586 0xc4418d40b18f3a 0x1314180816d01b2)))) (q (q (q (w 0x16a405e40b38486 0x1704078841f03d6 0x90c1948615098a 0x16c18d40bd82da) (w 0x90c19481031296 0x16e0b685cf098a 0x6da078c9910865 0xd2414382a7063e)) (q (w 0x62081c4f102de 0x21443581fb1082 0x28408bc349050e 0x11ea04fc09f0026) (w 0xb2400b81cf083e 0x2860b68287010a 0x24401883ef0745 0x104012412984ca))) (q (q (w 0x51411d8133031e 0x29c20782f1061a 0x27c0088013056a 0x139430282588083) (w 0x4ae1a684c50276 0x940df855f03c9 0xc340a2823b0266 0xad4053840f05e2)) (q (w 0x1cc02080a78b9e 0x10604f80130022 0x13a41da8b3704b1 0x90c09d835509ca) (w 0xbfc0854145898a 0xd5427284e90a5a 0xf32085c4c50276 0x4ac4278869026a))))))) (q (q (q (q (q (q (w 0x4ae26282430276 0x2cd409684ed00cd 0x149c19983c90a66 0x1141f1802b119a) (w 0x1af42ad402b860a 0x15d42b78527041e 0x11b423a86110a5a 0x247c0158000808b)) (q (w 0x618288ad05be 0x1e62015c2430215 0x45c23b83b71146 0x11dc04f80130056) (w 0x107c1be40418082 0x19e11c816d0176 0x233423782b50089 0xd343db87790002))) (q (q (w 0x22c3cb810507de 0xa1c0534001800a 0x4430b808b0002 0x10404f801309de) (w 0xc00287b28003 0x4c00084770056 0x1d82000c041013e 0x4405e802b8046)) (q (w 0x1ebc3d5801309de 0x25c47840418002 0x1b841a78353044a 0x4dc4c5811d05b2) (w 0x169c2d48279047e 0xb2c06c813d0b2a 0x5b400085e90022 0x152c1dc40458026)))) (q (q (q (w 0x25e35d81090606 0xac00080450f5d 0x1043d5801309de 0xae00981170002) (w 0x115c24e847900a9 0x2ab425e82eb057a 0x1e52020c3ef05ca 0x1eac0204045822e)) (q (w 0x401582a30eea 0xae0008013008a 0x440508a870f29 0x1e9405280010026) (w 0x522015c0010056 0xdf413f82af027e 0x173c008823902da 0x117a020c02b0026))) (q (q (w 0x940b78045812e 0xa6c22b8387061a 0x1f6c55684bd1512 0x4ac4ab87a707de) (w 0x1eac2e785f1069a 0x45c3ca802b0eea 0x402087610026 0xbb415280b6812f)) (q (w 0x27e3ed84cd1476 0x45c3ca809700e6 0xac3ba87ab0026 0x10600080410ec2) (w 0x4c01580670149 0x10400087a50002 0x4405080468057 0xac3d780410026))))) (q (q (q (q (w 0x104019402b8002 0x6000802b0ec2 0x21a015c3b5166d 0x1a02019c001015e) (w 0x18442c985950262 0x5a42a585710a5a 0x157400f40418bd2 0x298200fc1690082)) (q (w 0x18040b186c30802 0x10614e82a1043a 0x11e5a581730049 0x2dda033c2a3136d) (w 0xb0c0a7843305f6 0x25e116826f11ee 0x1cc10e8053136d 0x14e2029c0010066))) (q (q (w 0x14c050c23901b2 0x14e0198001043a 0xae414282c70169 0xb1c17a40a585d2) (w 0x18bc2ed85f71386 0x12f415c848d0786 0x8742e882e90972 0x11dc2d889f513f6)) (q (w 0x14c2f880010c72 0x8d434983d080a7 0x1c5408d862a814f 0x15f205ac5a30476) (w 0x1644e182c7120e 0xdc13d87b3029a 0x8e42e987b70ef2 0xae44db8285139a)))) (q (q (q (w 0x1d8c3da821d05d2 0xde00080050b62 0xc12e834d0115 0xbac0fb829b0f66) (w 0x1d8c11c821d006e 0x400280530066 0x2019c0010af6 0xfe43ca4037936e)) (q (w 0x14d40ea86e107de 0x167a029c0010066 0x2ab425e81b908ae 0x60c0c4405987de) (w 0x1a2c35b84090dfa 0x29416982c70756 0x16414e82a10b66 0x1eac0298059843a))) (q (q (w 0x1ebc2f485d10eea 0xcc3d480d90002 0x14e000821d05d2 0x1b8447d80470505) (w 0x123455688ab0f2a 0xcc10e82b9003e 0x36401b829b0002 0x87401b805305d2)) (q (w 0x1d8400080330f5e 0x8743b080a10066 0x2da00fc0330002 0xa8c050403785da) (w 0x7c000821d136e 0x200fc0330ec2 0x7e00f80478af6 0x164323861f0ae1)))))) (q (q (q (q (q (w 0x104524843b018a 0xb1c20381e90cf2 0xba422f82a1053a 0x2b2c1f283ed136e) (w 0x1ebc2f4821d0516 0x174c3ba87ab0c2e 0x1e9400084990ec2 0x40338033003e)) (q (w 0x1d82020c357008e 0x8743d78041160e 0x772020c0010066 0xa9414f82c70342) (w 0x1eac4db82e900ba 0x4019821d0eea 0xbd42b840018082 0x5541e384a30322))) (q (q (w 0x95c3bb8233029e 0x3343c188db0c86 0x98a019c21d0586 0x78c01b404181b2) (w 0xb9415e82eb038e 0xda029c2a3008f 0x49c0254037840e 0x28ec0d580368097)) (q (w 0x1440834037960e 0x12f2028c1150c0e 0x10343af83ef11c2 0x67202cc6390b86) (w 0x10342e887251602 0x2862e18afc80bb 0x113402e80c103fd 0x10342e880a10412)))) (q (q (q (w 0x14402ec5e90002 0x42e8863900b2 0x123413a842c80a3 0x103425e8aad08da) (w 0x1d7c02cc3ef0002 0xa3c04140a580a2 0x20e000840d0ba2 0x264413880ab0679)) (q (w 0x420d80590f42 0x166052805100ba 0x2c041ea8a3901b9 0x8f410480190e4a) (w 0x1641b281150766 0x10342e8822300a2 0x76c39240518002 0x442e88b0d0412))) (q (q (w 0x1765b9882e80b3 0x18e400488450031 0x4028841d00b2 0x47c06c8b148013) (w 0x14600485d10002 0x2140d6805d089d 0x24028840d01b2 0x262e880010022)) (q (w 0x44a028caeb0ed9 0x10b202cc1490472 0x170c20687ed04aa 0x296000800900bb) (w 0x24414c80530ed9 0xbfc15587148157 0x2ac21988c30572 0x3c43af40ab8002))))) (q (q (q (q (w 0xa8c0af40ab8156 0xcb406080aa816f 0x174421a8725089a 0x400489ff081a) (w 0x53407640a5814a 0x30421988df0572 0x17442ae834f08a6 0x292055c001081a)) (q (w 0xe72052c00115de 0x174410580b50272 0x294004805d0c72 0x16411b40b58002) (w 0x29405a835102da 0x8c202cc0010012 0x29600880a9108a 0x24414c80530ebd))) (q (q (w 0x53406f83f28153 0x30413688df0572 0x10342e88057089a 0x2ac116800113fe) (w 0x2ae052844880af 0x11340608b0f00a1 0x1462e88001081a 0x10d405486390105)) (q (w 0x1c9405280510be2 0x12f2028c0010ba2 0x1e841f788c30316 0x29605687648107) (w 0x1e645708181117d 0x237c02b854b015a 0xcb402e8083014a 0x103422680c10e4a)))) (q (q (q (w 0x82c2a2817d0ba2 0x402889ff00b2 0xd2028c00115de 0x43928365065a) (w 0xba201ac0510ba2 0x16401a821d1322 0x1744055403595de 0xb1c0da4051881a)) (q (w 0x1a7451a82eb05d2 0x68451d8a890712 0x14401a405785da 0x103457e40358002) (w 0x26401a405186a2 0x45c05087a080b3 0x19ec4d7405d881a 0x28ec0e382e5058e))) (q (q (w 0x7d4041c1a10546 0x400484bb00ba 0x12bc2568019091a 0x260038059006a) (w 0x458788450f41 0xd425784ad0032 0x2b43cc405d80b2 0x12bc256801905b6)) (q (w 0x1740008059006a 0x12bc2568019108a 0x1440048001006a 0x12bc25680190002) (w 0x21c3d84009806a 0x1b940048aad093e 0x243ea8086806b 0xd4058879480b3)))))))) (q (q (q (q (q (q (q (w 0x1763d5803e806b 0x148c28f83f10531 0x17204cc03f010f 0x1c01f405d8eea) (w 0x1392052c2990143 0xa243d840a98486 0x2b600881be8157 0x2622058c0110559)) (q (w 0x441c940b58022 0x2f600882308177 0x1a2062c0110675 0x4441740698022) (w 0x76008801c819b 0x1902008c011047d 0x275a061c0c90186 0x64a05dc0bb01ae))) (q (q (w 0x177424b847108f2 0x13142e380a88193 0x5b412185028153 0x18b403440dd898a) (w 0x15741a240df8912 0x3762eb80dc81db 0x51a078c5050f99 0xd43de410588e2)) (q (w 0x243b741078002 0x243da41098ec6 0x243dd410b8f9e 0x243ea41138fb2) (w 0x79c3b641178f6e 0x16cc0e18b2c8237 0xea42fe411d8542 0x47e1f4847906c6)))) (q (q (q (w 0xee162803b1135 0x4ae3e380090f65 0x8040a6848d0221 0xa62088c2c51136) (w 0x143ca412d82ba 0x5743db41318f2e 0x4de0008170826b 0x4f63cb80090f45)) (q (w 0x12a09fc0010f61 0x16cc0e5800f0756 0x2dc3b2400f8546 0x5a025c4350236) (w 0x6f41ea8b490cca 0x175c0b680dd062a 0x16e02d84c50486 0x237406ec0b70255))) (q (q (w 0x5b40978016828f 0x5e14380850ec6 0xcbc153831d036d 0x2b7a097c2870692) (w 0xc6c076826104aa 0x5c2eb816d0f7a 0x51c09787630f76 0x14a00bc085050e)) (q (w 0x124c0224053800e 0x14c54484bb097a 0x175c09580070b66 0x4f420d83ef02da) (w 0xa6400b80a50212 0x175c059805a802f 0x5c02480a50212 0x15ac0038082802f))))) (q (q (q (q (w 0x3404484991596 0x12c00b4045802e 0xe32029c0450092 0x2d40058adf01da) (w 0x5b42eb831b0592 0xa1c042841b00a6 0x34044803f008a 0x1fdc00bc007002e)) (q (w 0x11408b8022808b 0x94a022c01709de 0xbe2d98251005e 0x12344c6840d0125) (w 0xa7401d81ed0c42 0x21bc01c8087005e 0x13bc21980c1023a 0xb1430b822d0836))) (q (q (w 0x2352017c045002e 0x31c06787a10252 0x3459987e3092e 0x13bc02282c5005e) (w 0x11cc0174039802e 0xe41438045058a 0x1f8c0b04017802e 0x23743de402f8002)) (q (w 0xbe00b8001005e 0xbc09a803f02e1 0xbe00b8001000e 0x5c00087d50045) (w 0xd24088402389de 0xbc01a82870046 0x4b401f4023802e 0xe600b8136805f)))) (q (q (q (w 0xe400b88dd0115 0xec2f8802e8077 0xbe01180070072 0xa6417780a10211) (w 0x8c0178435006a 0x30c2194017802e 0xfbc018857505c2 0x10a433a86130a5a)) (q (w 0x1edc003829b053a 0x17a42e1822d151a 0x26c3dd87db0f7a 0x1d1c09e80170216) (w 0x8c15087da8047 0x8c02480dc8047 0xa6c00d402f8e8e 0xbfc161858b05ca))) (q (q (w 0x122447a842b07fe 0x130401787bb0b86 0x16cc01180490256 0x5c3a3810b045a) (w 0x1f24023879a8037 0x8e1518017000e 0xc1c453814300a9 0x1c24c8a3b094e)) (q (w 0x8e011800d0112 0x129c49182dd021d 0x1c24c828b0882 0x3c43d08335025a) (w 0x3400d80170046 0x12400d804a8047 0x2b7c034402f8046 0x1c2d9810108da)))))) (q (q (q (q (q (w 0x21456a85790546 0x2fa011c02f0046 0xbe03a800d021a 0x8e00d80230236) (w 0x4f43db8007008d 0x982018c2a30046 0x122408680e1002a 0x1d8c4c586e300fe)) (q (w 0x1eec2f485c30036 0x5601187bd0062 0x4ac05b80df0f75 0x1d8c00a8049010a) (w 0x25c400ac01b0046 0x6c3fc811a8037 0x6c0174023802a 0x1edc050401b8046))) (q (q (w 0x5600d80150047 0x5c00a801302c1 0x6a017c9710037 0x6e01781350142) (w 0x1ef2017c4270f79 0x54009801b0046 0x26c0844013802e 0x44a00ac013086a)) (q (w 0x4c21a8015161e 0x6e0038098802b 0xe60098031886a 0x1640094015802a) (w 0x4c00480390f62 0x2140734015802a 0xe6009801501b2 0x275c16086ad00d1)))) (q (q (q (w 0xd42068aef05ce 0x3642ec8009002e 0x4e01c8013002a 0x6c3ea80970211) (w 0x34c06b8025004e 0x2421a800701ce 0x1bba00ac0130b66 0xc43e7810905fa)) (q (w 0x1ec037802511f6 0x10d400a805f0102 0x1f6a00ac0130012 0x424083840d0332) (w 0x5400484350062 0x2b7c44e80cc802b 0x2bbc25986ad08d2 0x10d413280a4802f))) (q (q (w 0x15c09e4027802a 0x23d44eb8113002e 0x4c003840d159a 0x99414c80d90bb2) (w 0x89a00bc009086a 0xc600384bb094e 0x3dc34e839f0179 0xc4246849d0896)) (q (w 0xaf415087871386 0x86c17482eb058e 0xd43d883f90dde 0x17640098007002e) (w 0x10d4132829901b2 0x5600a80270012 0x5408d857b0025 0x6c2013c09b002f))))) (q (q (q (q (w 0x1d8c20d8013001e 0x1d8c15181bb002a 0x540fa8007004e 0x25a007c0170026) (w 0x19d40ba8811024a 0xb140a98b77053a 0x1edc3d2811d1136 0x40b882d1000e)) (q (w 0x16cc00a800f118a 0x5c446287f90026 0x3e00780150002 0x26da00bc0150045) (w 0x75429686110536 0x1224024879707de 0x5400987bb0b86 0xa40218558804f))) (q (q (w 0xa6c0c48251049e 0x13c2a38127119e 0x262c371810d004e 0x17a42e185b30912) (w 0x1e9400b87bd043a 0x5e00980150f76 0x5c20d8023026d 0x15c3cb4017802a)) (q (w 0x543db8013000e 0xc740f882908047 0x1ecc0248022804f 0x5400b80130efe) (w 0x401787a48047 0x5e00a80170046 0x38c06880270309 0x8e08682650102)))) (q (q (q (w 0x1e8200ac015017d 0x3c00a8023150e 0x4a007c017001a 0x1ec2007c00f00ce) (w 0x3c3d580010142 0x2ea007c017000a 0x12409d823d084a 0x4e00782f9081a)) (q (w 0x560078b0f00e5 0x54039800d0529 0x3c0394015801e 0x942318b38802f) (w 0xbe4212815b0032 0xa52009c013022a 0xd540094019801e 0x3c028800f0276))) (q (q (w 0x8e3f880148027 0x90c054802b09d1 0x4ec00a85f106aa 0x1fdc14a4027801e) (w 0xda014c00f0026 0x4f408b82650122 0xca015c0150092 0xac00a82650122)) (q (w 0x6c2011c0230052 0x3c09d84c900c6 0x47c01682728053 0x41419a8367157a) (w 0x9c3b383ef0286 0x9641ba829b0ed2 0x5420d84c900c6 0xa4003800f0276))))))) (q (q (q (q (q (q (w 0x422009c0130032 0x1c02b4027807e 0x8c0d880130ed2 0xc62014c0150992) (w 0x541aa802b801e 0x8c0148013001e 0x9403c817a8027 0x8e04e822e802b)) (q (w 0x3c09d82f100e5 0xde442080228053 0x5040cf803d143e 0xa0404280f5002a) (w 0x4ec1aa815b0206 0x46407c4015801e 0xcc2011c5f11276 0x17f456482f50afe))) (q (q (w 0x42c05389f50bf6 0x8c3d880ab027a 0xdd412c81df0536 0x2440098355018a) (w 0x51400785ad0be2 0x5409d80290be2 0x4c00f800f0032 0x1da401340158032)) (q (w 0x7c2bd8014803f 0x11cc27b40158122 0x22a00fc2c50452 0x4ec21a801305e2) (w 0x1f8c4624023801e 0x58421a80130046 0x1a0a011c0130002 0x2cb416683ef011e)))) (q (q (q (w 0x7c0a7850d0262 0xdac10e84f711aa 0x1f8c162808b02ba 0x3c24b84350026) (w 0x5401188c102c2 0x96200ac0130002 0x3c12f401f801e 0x9e007834c8047)) (q (w 0xd52014c00f06a1 0x3c11c402d801e 0xc600782b4805f 0xdba019c00f06c9) (w 0x3c0584035801e 0xe60078210806f 0xe6a01dc00f0731 0x3c1ce403d801e))) (q (q (w 0x10e0078114807f 0xd82022c00f0761 0x3c1e24047801e 0x12e00782f08093) (w 0xf2a027c00f0821 0x3c18b4051801e 0x15600781f680a7 0x18a02bc00f046d)) (q (w 0x3c0264059801e 0x16e00783da809b 0x4ea001c00f0005 0x3c1c3405f801e) (w 0x19e007814a80c7 0x4e2034c00f0349 0x3c099406f801e 0x1d6007818c80e7))))) (q (q (q (q (w 0x2e203dc00f02b5 0x3c15d407f801e 0x20e007830c8103 0x352043c00f01fd) (w 0x3c1714089801e 0x3e00780408117 0x1ef2020c0050031 0x1ec012408f8002)) (q (w 0x5402f802d008a 0x1ee00a8089005b 0x7cc0cd40418082 0x114016826700da) (w 0x540b2805f0026 0xb600a807f006e 0x1eac09f894100f9 0x1ea403d87a50eea))) (q (q (w 0xb43d7801500aa 0x3a016c0410026 0x542ec82e90572 0x4fa00ac02d043a) (w 0x4e0098037800a 0x62016caa70059 0x4e01680150026 0x56014806f0045)) (q (w 0x5401280db00a5 0x1764014802f0112 0x275c07d80488033 0x3ec189402381ca) (w 0x35c069803b004a 0x1034014830f0046 0xcaa011c0330086 0x2140418063019a)))) (q (q (q (w 0x209c4f0402d8026 0xe4033812108da 0xce01380310096 0x7c14980730159) (w 0xe60418025007a 0x1d4051817900ad 0x32c012403b8bb2 0x4345a5804d00d6)) (q (w 0x176403a800f01b2 0x1440418024807b 0x10e48f80768083 0x175c04580870049) (w 0xa43df876500d2 0x3400b40258026 0x6c002805d0036 0x1d92024c7f1008b))) (q (q (w 0x4c24b80250722 0x254146857c804b 0x147c4f380210bca 0x2bec3f0880f03de) (w 0x16d400385dd092e 0x6c01280078a5e 0x1d92010c049008a 0xa400380130056)) (q (w 0x11400d80210092 0x203c16a8946800f 0x125c21a8005118a 0x291c3d340218fc6) (w 0x239a012c013092e 0x1eac0d582bf0192 0x2bec00287e10042 0x1c012852f0df2)))))) (q (q (q (q (q (w 0x125c02285f10bba 0xe2003c0130036 0x1764007807512b6 0x14cc4f0400f8112) (w 0x1bc00e401b8246 0x4c3fb812a803b 0x860098765000e 0x13c1158b2f01cd)) (q (w 0x1c020810900e2 0xae02d8016804b 0x3d4019c9830065 0x5c07986ef021a) (w 0x140848001026e 0x1c0158021027e 0xa6c012402b8026 0x1c08482c305ca))) (q (q (w 0x94001813e804b 0xe00380210056 0x1eb4077815901f9 0x28641618b070342) (w 0x13040488003027a 0x8408481170056 0x92c0af4003800e 0xac01487830456)) (q (w 0x840018005027e 0x14d436c4021800e 0x4c074810d1142 0xe6543875e804b) (w 0x84001802b004a 0x1ef413080108007 0xa400c8015006a 0x23a008c007005e)))) (q (q (q (w 0x1c0088001001e 0x5441588052801f 0x106c014801500b2 0xdc008c007005e) (w 0xe0038003001e 0x1dbc0058ae5003d 0xc4016400f800e 0x106c0198027050e)) (q (w 0x1f1c00187cf001e 0x3e00980070f7a 0x20c17f829b0de9 0xd24195837708ee) (w 0x4c09f8085050e 0x165c09e4015800e 0x1f64011813f002a 0x1f1c00187cf001e))) (q (q (w 0x3e00980070f7a 0x4fc005824d007d 0x1dbc0078005000e 0x16c000400b800e) (w 0x3cc371400f8016 0x5604280eb021a 0x4f40038117013d 0x1d8c00787bb002a)) (q (w 0x1c00580090122 0x43428e86d88013 0x243fb808501d6 0xe43fb80088017) (w 0x2004c00b0012 0x2e00387cf0022 0x54403c801d0105 0x2c0b6852506fa))))) (q (q (q (w 0x240018007005e 0x87458381088007 0x2e00380030013 0xbdc0da400f8fee) (w 0x298c0d4817f02be 0x5c057800f0eca 0x24410e800b001a 0x202005c0130006)) (q (w 0xc10e82eb0536 0x1c09f800b8016 0x340028008801b 0x2aa004c003000e) (w 0xec24684b9008e 0x2c004826501b2 0x65a004c003000e 0xbcc26081550492))) (q (q (w 0x2b8403083c9011a 0x10c26e88c30036 0x42410e863d07de 0x1e8c00287910faa) (w 0x16ec0048983138e 0x1c00680030f8e 0x194377803d0026 0x23c00487a31306)) (w 0x1c005800d000a 0x2c00080130006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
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
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1170 85),(R u57 Z2067 57),Z3196⟩,⟨(R u76 Z185 76),(R Z1392 u92 92),(R u78 Z2362 78),Z3599⟩,⟨(R u78 Z721 78),Z1723,Z2641,Z3991⟩,⟨Z995,(R u37 Z1879 37),(R u57 Z2924 57),Z4089⟩⟩,⟨⟨(R u65 Z31 65),(R u56 (R u32 Z1202 32) 56),(R (R Z2138 u44 44) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z401,(R u32 Z1511 32),Z2394,Z3665⟩,⟨Z883,Z1755,(R u37 (R u21 Z2719 21) 37),Z4013⟩,⟨(R Z1040 u92 92),(R u37 Z1906 37),(R u121 Z2940 121),Z4112⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z512,(R u32 Z1558 32),(R u57 Z2490 57),Z3824⟩,⟨Z927,Z1791,Z2797,Z4033⟩,⟨Z1076,(R u37 Z1959 37),(R u121 Z2977 121),Z4142⟩⟩,⟨⟨Z151,(R Z1339 u74 74),(R u37 Z2291 37),Z3488⟩,⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R u32 Z1608 32),Z2587,Z3907⟩,⟨Z959,Z1822,Z2852,Z4054⟩,⟨(R u21 Z1130 21),(R u48 Z2016 48),(R u57 Z3112 57),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),Z1188,(R u57 Z2080 57),Z3204⟩,⟨(R u78 Z287 78),(R u21 Z1456 21),(R u78 Z2374 78),Z3613⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1728,Z2645,Z3995⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4093⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1232 u96 96) u120 120),(R Z2164 u108 108),Z3257⟩,⟨Z406,(R Z1525 u14 14),(R u15 Z2401 15),Z3703⟩,⟨Z901,Z1761,(R u101 (R u85 Z2745 85) 101),Z4017⟩,⟨(R u21 Z1053 21),(R u37 Z1911 37),(R u121 Z2944 121),Z4117⟩⟩,⟨⟨(R u1 Z103 1),Z1294,(R Z2217 u108 108),Z3327⟩,⟨(R u15 Z529 15),(R u32 Z1562 32),Z2541,Z3868⟩,⟨Z932,Z1799,(R Z2803 u120 120),Z4038⟩,⟨(R u21 Z1081 21),(R u37 Z1970 37),(R u121 Z2981 121),Z4148⟩⟩,⟨⟨(R Z163 u12 12),Z1355,(R u101 Z2317 101),Z3500⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2591,Z3912⟩,⟨Z969,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u56 Z2863 56),Z4059⟩,⟨(R u21 Z1140 21),(R u48 Z2022 48),(R u121 Z3132 121),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1193 32),(R u121 Z2100 121),Z3208⟩,⟨Z300,(R u85 Z1481 85),(R u48 Z2385 48),Z3641⟩,⟨(R u21 (R u1 Z836 1) 21),Z1734,Z2683,Z4001⟩,⟨Z1021,(R u101 Z1892 101),(R u121 Z2932 121),Z4101⟩⟩,⟨⟨(R u1 Z44 1),(R u57 Z1245 57),(R Z2168 u74 74),Z3261⟩,⟨(R u65 Z443 65),(R u78 Z1543 78),(R (R Z2430 u79 79) u112 112),Z3765⟩,⟨Z908,Z1771,(R u56 Z2765 56),Z4022⟩,⟨(R u85 Z1061 85),(R u101 Z1935 101),(R u60 (R u57 Z2949 57) 60),Z4123⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1310 u28 28) u154 154),(R Z2221 u108 108),Z3357⟩,⟨(R u76 Z541 76),Z1571,(R (R Z2562 u52 52) u178 178),Z3898⟩,⟨Z943,Z1809,(R u56 Z2813 56),Z4043⟩,⟨(R u85 Z1104 85),(R u101 Z1988 101),(R u121 Z3037 121),Z4158⟩⟩,⟨⟨Z177,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u48 Z2332 48),Z3517⟩,⟨(R u78 Z650 78),(R u37 (R u1 Z1672 1) 37),Z2610,Z3981⟩,⟨Z980,(R Z1865 u108 108),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4079⟩,⟨(R u85 Z1156 85),(R u48 Z2029 48),Z3158,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u56 (R u32 Z1197 32) 56),Z2112,Z3231⟩,⟨Z363,(R u85 Z1493 85),(R u48 (R u15 Z2389 15) 48),Z3649⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,(R (R Z2699 u120 120) u124 124),Z4005⟩,⟨Z1028,(R u101 Z1898 101),(R u121 Z2936 121),Z4106⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1265 121),Z2188,(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124)⟩,⟨Z469,Z1553,(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3816⟩,⟨Z923,Z1782,Z2770,Z4027⟩,⟨(R u85 Z1068 85),(R u101 Z1940 101),(R u57 Z2953 57),Z4128⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1335 u74 74) u92 92),(R u37 Z2281 37),Z3415⟩,⟨(R u76 Z548 76),Z1597,Z2571,Z3902⟩,⟨Z954,Z1815,Z2824,Z4049⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),(R u121 Z3041 121),Z4167⟩⟩,⟨⟨(R u76 Z181 76),(R Z1388 u92 92),(R u48 Z2343 48),Z3524⟩,⟨(R u78 Z705 78),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3985⟩,⟨Z985,(R Z1869 u108 108),(R u57 Z2916 57),Z4083⟩,⟨(R u85 Z1166 85),Z2050,(R (R Z3180 u64 64) u190 190),(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1171 85),(R u57 Z2070 57),Z3198⟩,⟨Z186,Z1393,(R u78 Z2365 78),Z3602⟩,⟨(R u78 (R Z723 u74 74) 78),Z1724,Z2642,Z3992⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1880 37),(R u57 Z2925 57),Z4090⟩⟩,⟨⟨(R u65 Z32 65),Z1214,(R (R Z2140 u44 44) u170 170),Z3245⟩,⟨Z402,(R u32 Z1513 32),(R u15 Z2395 15),Z3666⟩,⟨Z896,Z1757,(R u37 (R u21 Z2720 21) 37),Z4014⟩,⟨(R Z1041 u92 92),(R u37 Z1907 37),(R u121 Z2941 121),Z4113⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1280 121),Z2207,Z3322⟩,⟨(R u15 Z524 15),(R u32 (R u15 Z1559 15) 32),Z2511,Z3825⟩,⟨Z928,Z1796,Z2798,Z4034⟩,⟨(R u21 Z1077 21),(R u37 Z1960 37),(R u121 Z2978 121),Z4143⟩⟩,⟨⟨Z157,(R (R Z1340 u74 74) u92 92),(R u101 Z2304 101),Z3489⟩,⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2588,Z3908⟩,⟨Z962,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2855 u120 120),Z4055⟩,⟨(R u21 Z1131 21),(R u56 Z2017 56),(R u57 Z3117 57),(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R u56 Z1189 56),Z2086,Z3205⟩,⟨(R u78 Z288 78),(R u21 Z1458 21),(R u78 Z2375 78),Z3632⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1729,Z2646,Z3996⟩,⟨Z1016,(R u101 Z1889 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z4094⟩⟩,⟨⟨(R u1 Z38 1),Z1235,(R (R Z2165 u74 74) u108 108),Z3258⟩,⟨(R u1 Z408 1),(R u78 Z1532 78),(R u15 Z2402 15),Z3743⟩,⟨Z903,Z1763,(R u101 (R u85 Z2746 85) 101),Z4018⟩,⟨(R u21 Z1057 21),(R u37 Z1913 37),(R u121 Z2945 121),Z4118⟩⟩,⟨⟨(R u1 Z104 1),Z1296,(R Z2218 u108 108),Z3328⟩,⟨(R u15 Z530 15),(R u32 (R u15 Z1563 15) 32),Z2547,Z3870⟩,⟨Z934,Z1800,Z2806,Z4039⟩,⟨(R u21 Z1083 21),(R u37 Z1972 37),(R u121 Z2982 121),Z4149⟩⟩,⟨⟨(R u76 Z172 76),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3501⟩,⟨(R (R (R u76 (R Z617 u74 74) 76) u92 92) u108 108),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2592,Z3913⟩,⟨Z970,Z1847,(R u56 Z2869 56),Z4060⟩,⟨(R u21 Z1141 21),(R u56 Z2023 56),(R u121 Z3138 121),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1194,(R u121 Z2102 121),Z3209⟩,⟨(R u15 Z305 15),(R u85 Z1487 85),(R u48 (R u15 Z2386 15) 48),Z3642⟩,⟨(R u21 (R u1 Z842 1) 21),Z1735,Z2689,Z4002⟩,⟨Z1022,(R u101 Z1894 101),(R u121 Z2933 121),Z4102⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1248 57),(R (R Z2169 u74 74) u108 108),Z3262⟩,⟨(R u65 Z446 65),Z1544,(R (R Z2432 u79 79) u112 112),Z3773⟩,⟨Z920,Z1772,(R u56 Z2766 56),Z4023⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R u60 (R u57 Z2950 57) 60),Z4125⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1311 u28 28) u154 154),Z2222,Z3359⟩,⟨(R u76 Z542 76),(R u15 Z1572 15),(R (R Z2563 u52 52) u178 178),Z3899⟩,⟨Z944,Z1811,(R u56 Z2814 56),Z4044⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z3038 121),Z4159⟩⟩,⟨⟨(R u76 Z178 76),Z1379,Z2335,Z3519⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1677 1) 37),Z2613,Z3982⟩,⟨Z982,(R Z1866 u108 108),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4080⟩,⟨(R u85 Z1157 85),(R u56 Z2030 56),Z3167,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1199 32),Z2117,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z395,Z1500,(R u48 Z2390 48),Z3651⟩,⟨(R u85 (R u65 Z868 65) 85),Z1752,Z2700,Z4006⟩,⟨(R Z1036 u92 92),(R u101 Z1901 101),(R u121 Z2937 121),Z4107⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨Z479,(R u32 Z1554 32),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3817⟩,⟨Z924,Z1784,Z2771,Z4028⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),(R u57 Z2954 57),Z4131⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u92 92),(R u37 Z2284 37),Z3446⟩,⟨Z554,(R (R Z1600 u79 79) u96 96),Z2579,Z3904⟩,⟨Z955,Z1817,Z2832,Z4051⟩,⟨(R u85 Z1111 85),(R u101 Z1999 101),Z3105,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z182 76),(R Z1389 u92 92),Z2346,Z3525⟩,⟨(R u78 Z713 78),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3986⟩,⟨Z988,(R Z1870 u108 108),(R u57 Z2917 57),Z4084⟩,⟨(R u85 Z1167 85),(R (R Z2058 u112 112) u120 120),(R (R Z3181 u64 64) u190 190),(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1182,(R u57 Z2074 57),Z3199⟩,⟨(R u76 Z187 76),(R u21 Z1449 21),Z2372,Z3603⟩,⟨(R u15 Z743 15),Z1726,Z2643,Z3993⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1882 37),(R u57 Z2926 57),Z4091⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),Z1220,(R (R Z2141 u44 44) u170 170),Z3246⟩,⟨Z404,(R u32 Z1515 32),(R u15 Z2398 15),Z3668⟩,⟨Z897,Z1758,(R u101 (R u85 Z2736 85) 101),Z4015⟩,⟨(R u21 Z1044 21),(R u37 Z1908 37),(R u121 Z2942 121),Z4114⟩⟩,⟨⟨(R u1 Z92 1),Z1282,Z2211,Z3323⟩,⟨(R u15 Z525 15),(R u32 Z1560 32),(R u121 Z2516 121),Z3854⟩,⟨Z929,Z1797,Z2799,Z4036⟩,⟨(R u21 Z1078 21),(R u37 Z1961 37),(R u121 Z2979 121),Z4146⟩⟩,⟨⟨Z160,Z1341,(R u101 Z2311 101),Z3495⟩,⟨(R (R (R u76 (R Z614 u74 74) 76) u92 92) u108 108),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2589,Z3910⟩,⟨Z967,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2856 u120 120),Z4057⟩,⟨(R u21 Z1132 21),(R u56 (R u48 Z2019 48) 56),(R u57 Z3118 57),(R u21 Z1132 21)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u32 Z1190 32),(R u121 Z2093 121),Z3206⟩,⟨(R u78 Z291 78),(R u21 Z1462 21),Z2382,Z3633⟩,⟨(R u78 (R u76 Z814 76) 78),Z1730,Z2676,Z3997⟩,⟨Z1018,(R u101 Z1890 101),(R u121 Z2930 121),Z4099⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1239 57),(R (R Z2166 u74 74) u108 108),Z3259⟩,⟨(R u1 Z414 1),Z1533,Z2420,Z3746⟩,⟨Z904,Z1765,Z2753,Z4020⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1932 101),(R u60 (R u57 Z2947 57) 60),Z4119⟩⟩,⟨⟨(R u65 Z116 65),Z1305,(R Z2219 u108 108),Z3351⟩,⟨(R u15 Z531 15),Z1566,Z2551,Z3871⟩,⟨Z936,Z1801,(R u56 Z2811 56),Z4040⟩,⟨(R u21 Z1085 21),(R u101 Z1986 101),(R Z2998 u124 124),Z4152⟩⟩,⟨⟨(R u76 Z175 76),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3505⟩,⟨Z618,Z1659,Z2593,Z3916⟩,⟨Z971,Z1848,(R u56 Z2875 56),Z4063⟩,⟨(R u21 Z1142 21),(R u56 (R u48 Z2025 48) 56),(R u121 Z3143 121),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u56 Z1195 56),(R u121 Z2106 121),Z3210⟩,⟨(R Z323 u5 5),(R u85 Z1488 85),(R u48 Z2387 48),Z3644⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,(R (R Z2694 u120 120) u124 124),Z4003⟩,⟨Z1025,(R u101 Z1895 101),(R u121 Z2934 121),Z4103⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1251 57),Z2170,Z3263⟩,⟨(R u65 Z449 65),(R u78 Z1545 78),(R u48 Z2437 48),Z3774⟩,⟨Z921,Z1773,(R u56 Z2767 56),Z4024⟩,⟨(R u85 Z1064 85),(R u101 Z1937 101),(R u57 Z2951 57),Z4126⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1312 u28 28) u154 154),Z2276,Z3384⟩,⟨(R u76 Z546 76),(R u15 Z1573 15),(R (R Z2565 u52 52) u178 178),Z3900⟩,⟨Z945,Z1813,(R u56 Z2815 56),Z4045⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z3039 121),Z4160⟩⟩,⟨⟨Z179,Z1381,(R u48 Z2340 48),Z3521⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3983⟩,⟨Z983,Z1867,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4081⟩,⟨(R u85 Z1158 85),(R u56 (R u48 Z2031 48) 56),Z3178,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u56 (R u32 Z1200 32) 56),Z2126,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z399,(R u32 Z1501 32),(R u48 (R u15 Z2391 15) 48),Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),Z1753,(R u37 (R u21 Z2710 21) 37),Z4007⟩,⟨Z1038,(R u101 (R Z1904 u69 69) 101),(R u121 Z2938 121),Z4108⟩⟩,⟨⟨(R Z87 u74 74),(R u121 Z1271 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨(R (R Z480 u12 12) u14 14),(R u32 (R u15 Z1556 15) 32),(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3820⟩,⟨Z925,Z1787,Z2778,Z4029⟩,⟨(R u85 Z1073 85),Z1957,(R u57 Z2955 57),Z4132⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1337 u74 74) u92 92),(R u37 Z2287 37),Z3447⟩,⟨Z558,(R Z1601 u96 96),Z2583,Z3905⟩,⟨Z956,Z1818,Z2849,Z4052⟩,⟨(R u85 Z1112 85),(R u101 Z2000 101),(R u57 Z3106 57),(R u85 Z1112 85)⟩⟩,⟨⟨Z183,(R Z1390 u92 92),(R Z2354 u14 14),Z3559⟩,⟨(R u78 (R Z719 u74 74) 78),(R u101 (R u65 Z1704 65) 101),Z2630,Z3989⟩,⟨Z989,(R u37 Z1874 37),(R u57 Z2918 57),Z4087⟩,⟨(R u85 Z1168 85),(R (R Z2061 u112 112) u120 120),(R (R Z3182 u64 64) u190 190),(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u32 Z1187 32),(R u57 Z2076 57),Z3200⟩,⟨(R u78 Z284 78),(R u21 Z1452 21),(R u78 Z2373 78),Z3604⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1727,Z2644,Z3994⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1885 37),(R u57 Z2927 57),Z4092⟩⟩,⟨⟨Z35,(R (R Z1230 u96 96) u120 120),(R (R Z2143 u44 44) u170 170),Z3247⟩,⟨Z405,Z1518,Z2399,Z3670⟩,⟨Z898,Z1760,(R u101 (R u85 Z2742 85) 101),Z4016⟩,⟨(R u21 Z1050 21),(R u37 Z1910 37),(R u121 Z2943 121),Z4116⟩⟩,⟨⟨(R u1 Z102 1),Z1288,Z2214,Z3325⟩,⟨Z528,(R u32 (R u15 Z1561 15) 32),Z2537,Z3866⟩,⟨Z930,Z1798,(R Z2802 u120 120),Z4037⟩,⟨(R u21 Z1080 21),(R u37 Z1969 37),(R u121 Z2980 121),Z4147⟩⟩,⟨⟨(R Z162 u12 12),Z1353,(R u101 Z2313 101),Z3496⟩,⟨(R (R (R u76 (R Z615 u74 74) 76) u92 92) u108 108),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2590,Z3911⟩,⟨Z968,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2862 56),Z4058⟩,⟨(R u21 Z1133 21),(R u48 Z2020 48),Z3129,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u56 (R u32 Z1191 32) 56),(R u121 Z2096 121),Z3207⟩,⟨(R Z296 u69 69),(R u85 Z1475 85),(R u48 Z2383 48),Z3635⟩,⟨Z830,Z1732,Z2677,Z3998⟩,⟨Z1019,(R u101 Z1891 101),(R u121 Z2931 121),Z4100⟩⟩,⟨⟨(R u1 Z43 1),(R u57 Z1242 57),(R (R Z2167 u74 74) u108 108),Z3260⟩,⟨(R u1 Z420 1),(R u78 Z1536 78),Z2425,Z3756⟩,⟨Z906,Z1770,(R u56 Z2764 56),Z4021⟩,⟨(R u85 Z1060 85),(R u101 Z1934 101),(R u60 (R u57 Z2948 57) 60),Z4122⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1309 u28 28) u154 154),(R Z2220 u108 108),Z3352⟩,⟨Z532,(R u15 Z1569 15),Z2560,Z3872⟩,⟨Z941,Z1808,(R u56 Z2812 56),Z4042⟩,⟨(R u85 Z1103 85),(R u101 Z1987 101),(R u121 Z3036 121),Z4153⟩⟩,⟨⟨(R u76 Z176 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u48 Z2330 48),Z3506⟩,⟨(R (R Z643 u5 5) u14 14),(R u37 (R u1 Z1666 1) 37),Z2594,Z3917⟩,⟨Z972,Z1854,(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4064⟩,⟨(R u21 Z1144 21),(R u56 (R u48 Z2028 48) 56),(R u121 Z3144 121),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1196 32),(R u121 Z2109 121),Z3211⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1490 85),(R u48 Z2388 48),Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),Z1749,(R (R Z2695 u120 120) u124 124),Z4004⟩,⟨Z1027,(R u101 Z1896 101),(R u121 Z2935 121),Z4104⟩⟩,⟨⟨(R u65 Z65 65),Z1256,Z2181,(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124)⟩,⟨(R Z455 u74 74),(R u78 Z1546 78),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3810⟩,⟨Z922,Z1774,(R u56 Z2768 56),Z4026⟩,⟨(R u85 Z1065 85),(R u101 Z1939 101),(R u57 Z2952 57),Z4127⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1314 u28 28) u154 154),(R u37 Z2278 37),Z3412⟩,⟨(R u76 Z547 76),Z1592,(R (R Z2567 u52 52) u178 178),Z3901⟩,⟨Z946,Z1814,Z2823,Z4048⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),(R u121 Z3040 121),Z4161⟩⟩,⟨⟨Z180,Z1384,(R u48 Z2341 48),Z3522⟩,⟨(R u78 Z699 78),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3984⟩,⟨Z984,(R Z1868 u108 108),(R u57 Z2915 57),Z4082⟩,⟨(R u85 Z1159 85),Z2044,(R (R Z3179 u64 64) u190 190),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u56 Z1201 56),Z2135,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u32 Z1504 32),(R u48 (R u15 Z2392 15) 48),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),Z1754,(R u37 (R u21 Z2716 21) 37),Z4008⟩,⟨(R Z1039 u92 92),Z1905,(R u121 Z2939 121),Z4109⟩⟩,⟨⟨Z88,(R u121 Z1274 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨(R (R Z481 u12 12) u14 14),(R u32 Z1557 32),Z2488,Z3823⟩,⟨Z926,Z1788,Z2796,Z4032⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1958,(R u57 Z2956 57),Z4141⟩⟩,⟨⟨Z141,(R (R Z1338 u74 74) u92 92),(R u37 Z2290 37),Z3449⟩,⟨(R Z564 u79 79),(R (R Z1603 u79 79) u96 96),Z2586,Z3906⟩,⟨Z957,Z1819,Z2850,Z4053⟩,⟨Z1129,Z2011,(R u57 Z3111 57),Z1129⟩⟩,⟨⟨(R u76 Z184 76),(R Z1391 u92 92),Z2361,Z3560⟩,⟨(R u78 (R Z720 u74 74) 78),Z1712,Z2639,Z3990⟩,⟨Z990,(R u37 Z1878 37),(R u57 Z2923 57),Z4088⟩,⟨(R u85 Z1169 85),Z2064,(R (R Z3184 u64 64) u190 190),(R u85 Z1169 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
