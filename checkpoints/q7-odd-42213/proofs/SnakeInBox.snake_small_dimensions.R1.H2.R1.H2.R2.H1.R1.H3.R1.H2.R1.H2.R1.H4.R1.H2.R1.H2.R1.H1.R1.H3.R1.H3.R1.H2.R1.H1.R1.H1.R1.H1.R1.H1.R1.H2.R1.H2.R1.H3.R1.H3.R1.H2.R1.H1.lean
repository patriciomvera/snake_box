import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2609681 : Store4 := (node (node (node (node (node (lf 57349) (lf 34638307581975) (lf 53332690034775) (lf 3195211)) (node (lf 7674638256168252850312) (lf 35738356260897) (lf 66527500754985) (lf 126455917625396)) (node (lf 12148121765) (lf 647245) (lf 17114783927) (lf 12148121765)) (node (lf 4228259887) (lf 14430134419) (lf 3318163) (lf 4228259887))) (node (node (lf 10000375941) (lf 4501284810151336230938) (lf 14967070935) (lf 3342687)) (node (lf 12147925125) (lf 117111747322053) (lf 15638012073) (lf 117661166649416)) (node (lf 127005338443943) (lf 14832738445) (lf 2056411) (lf 127005338443943)) (node (lf 1450033) (lf 990910679573102740) (lf 3326231) (lf 1450033))) (node (node (lf 1122313) (lf 12953559221) (lf 8302034753247350751392) (lf 3309947)) (node (lf 155037179535378) (lf 56630687948871) (lf 140203773255855) (lf 139653010145376)) (node (lf 468400752277372964) (lf 16040845519) (lf 69827176415294) (lf 468400752277372964)) (node (lf 12953460909) (lf 123709622509769) (lf 3260711) (lf 12953460909))) (node (node (lf 13490266249) (lf 106115691372719) (lf 61029808365639) (lf 1835104)) (node (lf 1843361) (lf 44535120453701) (lf 2023651) (lf 1843361)) (node (lf 1433773) (lf 14027432137) (lf 2105593) (lf 1433773)) (node (lf 12282388627) (lf 8255168603) (lf 3309885) (lf 12282388627)))) (node (node (node (lf 1106053) (lf 34088551759894) (lf 69825498701903) (lf 3342667)) (node (lf 3422740499) (lf 35738289143840) (lf 15638257865) (lf 116560447045686)) (node (lf 30239724216359) (lf 1695949) (lf 2039929) (lf 30239724216359)) (node (lf 4228243471) (lf 46734814781461) (lf 3211529) (lf 4228243471))) (node (node (lf 1543577607) (lf 16845889723) (lf 17114587351) (lf 3309923)) (node (lf 47832446984211) (lf 117111478853765) (lf 69826438291503) (lf 139651399532616)) (node (lf 127005875364007) (lf 7449747535) (lf 16846119099) (lf 127005875364007)) (node (lf 35737416605737) (lf 51682885648454) (lf 3326235) (lf 35737416605737))) (node (node (lf 9740061023700435124228) (lf 1564735) (lf 9445746396616225063072) (lf 105562780467216)) (node (lf 104464343318670) (lf 12027736550504854511622) (lf 130857454665904) (lf 104464343318670)) (node (lf 97318121824421) (lf 53331750412305) (lf 9445881521099733975230) (lf 97318121824421)) (node (lf 12953460881) (lf 136904298930389) (lf 3195179) (lf 12953460881))) (node (node (lf 11745239183) (lf 140200686117039) (lf 495453140528414790) (lf 98967321215016)) (node (lf 15101075617) (lf 44535120453641) (lf 2056403) (lf 15101075617)) (node (lf 4094042157) (lf 15101206729) (lf 17248821441) (lf 4094042157)) (node (lf 32988906012708) (lf 14698569883) (lf 3178821) (lf 32988906012708)))) (node (node (node (lf 1409359877) (lf 135252212596902) (lf 123710025195735) (lf 3178845)) (node (lf 14161240211) (lf 1153027620231151776) (lf 15638257833) (lf 139650191573046)) (node (lf 56627600613383) (lf 6241787981) (lf 136905708339416) (lf 56627600613383)) (node (lf 12819243183) (lf 46734747664404) (lf 3244303) (lf 12819243183))) (node (node (lf 4764917767) (lf 35738221977645) (lf 53332690051105) (lf 3285391)) (node (lf 1252047979033059334) (lf 14295801989) (lf 1648386740299874350) (lf 136353669906516)) (node (lf 1035927981531652230) (lf 7449862223) (lf 140754267373756) (lf 1035927981531652230)) (node (lf 11215908654132681342992) (lf 9076798002144061571270) (lf 3178789) (lf 11215908654132681342992))) (node (node (lf 11342520455) (lf 69823350956087) (lf 15637979301) (lf 139647641436176)) (node (lf 122058542678158) (lf 118210990497927) (lf 1007715) (lf 122058542678158)) (node (lf 8560081976655523119240) (lf 12396644407632502292496) (lf 17249067257) (lf 8560081976655523119240)) (node (lf 3557187603) (lf 15101272265) (lf 3326251) (lf 3557187603))) (node (node (lf 927837190414786694) (lf 17114325179) (lf 131407143297191) (lf 117659019165736)) (node (lf 29139809902597) (lf 468418346611146760) (lf 1728691) (lf 29139809902597)) (node (lf 3984766962290204639244) (lf 6107603027) (lf 3162371) (lf 3984766962290204639244)) (node (lf 103366241173668) (lf 1567305453124927564) (lf 3342661) (lf 103366241173668)))) (node (node (node (lf 4630683653) (lf 4094124083) (lf 140202833862863) (lf 3342685)) (node (lf 1243022085866012676) (lf 1613893) (lf 1908905) (lf 123158187999296)) (node (lf 10847144907794660253702) (lf 6241755149) (lf 8523833403) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 990910679573217476) (lf 3211543) (lf 16040452263))) (node (node (lf 11208351879) (lf 106115557187765) (lf 53332622934048) (lf 3187075)) (node (lf 14496727176) (lf 43435608825863) (lf 17114718415) (lf 136353804124246)) (node (lf 57727112241189) (lf 14027448463) (lf 69827243532351) (lf 57727112241189)) (node (lf 11879702673) (lf 1108007568621101254) (lf 3326245) (lf 11879702673))) (node (node (lf 11342520453) (lf 11732696719620923932718) (lf 15168209060) (lf 1572928)) (node (lf 158336117121040) (lf 1035945575865450695) (lf 811059) (lf 158336117121040)) (node (lf 385069) (lf 15101206735) (lf 17249067257) (lf 385069)) (node (lf 12282405043) (lf 1794139) (lf 3227955) (lf 12282405043))) (node (node (lf 2951695242168969052168) (lf 17114325167) (lf 9076843046387410583718) (lf 100067638165556)) (node (lf 11611218085) (lf 8560226109437932765320) (lf 16712130775) (lf 11611218085)) (node (lf 12684992677) (lf 14430150867) (lf 3227907) (lf 12684992677)) (node (lf 103366241058964) (lf 15101305045) (lf 3260743) (lf 103366241058964))))) (node (node (node (node (lf 155653) (lf 34088551858214) (lf 69825498701915) (lf 3244363)) (node (lf 1204243) (lf 35738356162593) (lf 57731273269289) (lf 139650057355316)) (node (lf 12148056197) (lf 745549) (lf 16577781975) (lf 12148056197)) (node (lf 7449485359) (lf 981902380739747986) (lf 3326211) (lf 7449485359))) (node (node (lf 11074183301) (lf 12819341499) (lf 17114587355) (lf 3162467)) (node (lf 14295408773) (lf 13758963909) (lf 136904835670185) (lf 123158724870216)) (node (lf 100616656707719) (lf 1695823) (lf 2056379) (lf 100616656707719)) (node (lf 35737416622121) (lf 1761367) (lf 3244315) (lf 35737416622121))) (node (node (lf 40134925950983) (lf 12953559213) (lf 9445746397716005191840) (lf 3342715)) (node (lf 155037179789339) (lf 56630687883271) (lf 1144045712428351662) (lf 139653412798566)) (node (lf 468396903785332744) (lf 16040714383) (lf 69826371108926) (lf 468396903785332744)) (node (lf 11879686289) (lf 15101272279) (lf 3309863) (lf 11879686289))) (node (node (lf 1207006484530044932) (lf 12953575607) (lf 61029808365607) (lf 1884262)) (node (lf 12953329809) (lf 57729259987013) (lf 2023635) (lf 12953329809)) (node (lf 12483674284) (lf 114912724066449) (lf 17249018081) (lf 12483674284)) (node (lf 1482805) (lf 4501428942933745877018) (lf 3326269) (lf 1482805)))) (node (node (node (lf 1204357) (lf 104465887019174) (lf 69825364451415) (lf 3211601)) (node (lf 3025491222364862709779) (lf 35738289045536) (lf 15638257833) (lf 117659958689846)) (node (lf 56628003282983) (lf 14631420108) (lf 1153058410315186392) (lf 56628003282983)) (node (lf 7449600047) (lf 51132995510293) (lf 3326217) (lf 7449600047))) (node (node (lf 2617319431) (lf 9224227824150620029082) (lf 17114587343) (lf 3342691)) (node (lf 47832446984199) (lf 13490495621) (lf 69826438094895) (lf 117661971955796)) (node (lf 127005875298439) (lf 6375989319) (lf 17248788669) (lf 127005875298439)) (node (lf 26941055115281) (lf 51682885648406) (lf 3178785) (lf 26941055115281))) (node (node (lf 9740205138888510980100) (lf 35738356244535) (lf 1859683) (lf 117657408552976)) (node (lf 122056529363086) (lf 118211393167559) (lf 140753461969072) (lf 122056529363086)) (node (lf 92919941079177) (lf 53331750395977) (lf 9445881521099197104318) (lf 92919941079177)) (node (lf 1466419) (lf 15101272277) (lf 3244331) (lf 1466419))) (node (node (lf 13892722831) (lf 17114341567) (lf 495453140528414758) (lf 100066832859176)) (node (lf 1351717) (lf 468418346611163204) (lf 2056371) (lf 1351717)) (node (lf 4094009381) (lf 14027399313) (lf 17249018081) (lf 4094009381)) (node (lf 32988906012692) (lf 1810525) (lf 3227973) (lf 32988906012692)))) (node (node (node (lf 2483101701) (lf 135252682399910) (lf 15101321435) (lf 3195229)) (node (lf 1220629) (lf 9445602264933595480224) (lf 128108608430249) (lf 109964048269376)) (node (lf 56628540203047) (lf 6241755205) (lf 140754200363224) (lf 56628540203047)) (node (lf 16040468655) (lf 50583239688212) (lf 3178773) (lf 16040468655))) (node (node (lf 4765048839) (lf 1423172670715281460) (lf 53332689952801) (lf 3309935)) (node (lf 10738630792) (lf 954875284611965060) (lf 17114718439) (lf 139652204838996)) (node (lf 1384489) (lf 7449731087) (lf 16779018428) (lf 1384489)) (node (lf 106114751783081) (lf 999917878962176198) (lf 3195173) (lf 106114751783081))) (node (node (lf 13490004103) (lf 69823350956079) (lf 15571108036) (lf 1376296)) (node (lf 1318945) (lf 127007083520135) (lf 1007699) (lf 1318945)) (node (lf 1044928033423917192) (lf 123709085573321) (lf 2105599) (lf 1044928033423917192)) (node (lf 3959873587) (lf 16711950553) (lf 3178801) (lf 3959873587))) (node (node (lf 2951623176328392572936) (lf 12819292335) (lf 9076870068535266394310) (lf 123156577386536)) (node (lf 1315075283132653572) (lf 114912455614661) (lf 1126035161941164210) (lf 1315075283132653572)) (node (lf 11879686309) (lf 5704933395) (lf 3187075) (lf 11879686309)) (node (lf 103366241173652) (lf 1567303803656110156) (lf 3162439) (lf 103366241173652)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 15101321423) (lf 3211615)) (node (lf 1243039678052057092) (lf 46734412161093) (lf 16712016041) (lf 126456722931776)) (node (lf 10847144912193109417990) (lf 14027432133) (lf 8255135803) (lf 10847144912193109417990)) (node (lf 12819226767) (lf 990910679573217428) (lf 3227927) (lf 12819226767))) (node (node (lf 13355835527) (lf 12953559227) (lf 53332622835744) (lf 3195259)) (node (lf 14496825480) (lf 56630687899719) (lf 17114718383) (lf 139652339056726)) (node (lf 26940786663433) (lf 14966972615) (lf 69826438225983) (lf 26940786663433)) (node (lf 106114751766697) (lf 1108007568553951430) (lf 3162407) (lf 106114751766697))) (node (node (lf 13490004101) (lf 106115691405495) (lf 15570862244) (lf 1638472)) (node (lf 158336117375009) (lf 963883583378350214) (lf 679987) (lf 158336117375009)) (node (lf 483373) (lf 123709085573265) (lf 17249067233) (lf 483373)) (node (lf 12550840499) (lf 6376104027) (lf 3178813) (lf 12550840499))) (node (node (lf 7674566190327676371080) (lf 9371810785588751548590) (lf 9076870068535266164902) (lf 105565196386356)) (node (lf 12148088997) (lf 8560262138234951729288) (lf 16712130743) (lf 12148088997)) (node (lf 11611185293) (lf 14698586323) (lf 3252619) (lf 11611185293)) (node (lf 1499191) (lf 15101305037) (lf 3293511) (lf 1499191))))) (node (node (node (node (lf 155655) (lf 34088551858198) (lf 53332690001999) (lf 3260747)) (node (lf 1543675923) (lf 35738221944865) (lf 66527500509225) (lf 105565330604086)) (node (lf 810742502202318980) (lf 745551) (lf 16577781943) (lf 810742502202318980)) (node (lf 3154436111) (lf 1744981) (lf 3350935) (lf 3154436111))) (node (node (lf 13221666949) (lf 12685107355) (lf 140202699579599) (lf 3195235)) (node (lf 14295670933) (lf 112713432342661) (lf 1957999) (lf 126457259802696)) (node (lf 127005875314855) (lf 5436465223) (lf 17114816731) (lf 127005875314855)) (node (lf 26941189333009) (lf 47834326425623) (lf 3277083) (lf 26941189333009))) (node (node (lf 40134925950981) (lf 12685058221) (lf 9445746397716005126304) (lf 1179664)) (node (lf 119859250946194) (lf 12027664488512367419398) (lf 140753462165712) (lf 139654620758136)) (node (lf 468400752277372936) (lf 1712209) (lf 9445881521099734106334) (lf 468400752277372936)) (node (lf 12953460905) (lf 14564384969) (lf 3326247) (lf 12953460905))) (node (node (lf 112161729912964) (lf 140200686117047) (lf 56631493189671) (lf 2031736)) (node (lf 15101075617) (lf 40136939708425) (lf 2023603) (lf 15101075617)) (node (lf 1417261) (lf 15101206733) (lf 2105569) (lf 1417261)) (node (lf 29140480991253) (lf 14967087323) (lf 3326271) (lf 29140480991253)))) (node (node (node (lf 1204359) (lf 1107989974220161190) (lf 69825364418639) (lf 3293521)) (node (lf 12013707411) (lf 35738154827808) (lf 16712016103) (lf 123157516910646)) (node (lf 30239321546759) (lf 1679437) (lf 140754200477928) (lf 30239321546759)) (node (lf 4058562945784431820814) (lf 50583239802948) (lf 3244301) (lf 4058562945784431820814))) (node (node (lf 4764803079) (lf 1548349) (lf 1843297) (lf 3211631)) (node (lf 1252030384766599174) (lf 14295867589) (lf 1648386740300070990) (lf 123159530176596)) (node (lf 819750800968704134) (lf 7449731143) (lf 17181917404) (lf 819750800968704134)) (node (lf 35737416572945) (lf 47834259308566) (lf 3244321) (lf 35737416572945))) (node (node (lf 9740205152082650513412) (lf 69823350956091) (lf 23757373539) (lf 123154966773776)) (node (lf 122058542678170) (lf 127007486189767) (lf 1153052362061512880) (lf 122058542678170)) (node (lf 792726454291169416) (lf 53331750363153) (lf 9445881518900173848766) (lf 792726454291169416)) (node (lf 3691421747) (lf 14564368585) (lf 3260715) (lf 3691421747))) (node (node (lf 11745222791) (lf 12819325111) (lf 468430992672604198) (lf 105564391079976)) (node (lf 29140078370853) (lf 468414498119122952) (lf 1859795) (lf 29140078370853)) (node (lf 3020201997) (lf 15101206673) (lf 17249018049) (lf 3020201997)) (node (lf 29140413874196) (lf 53332555817045) (lf 3260741) (lf 29140413874196)))) (node (node (node (lf 4630585349) (lf 1107989974220161190) (lf 123710025162959) (lf 3244381)) (node (lf 46732801122323) (lf 1153027620231053472) (lf 2040041) (lf 116561118134336)) (node (lf 56628540137479) (lf 5167947789) (lf 2056315) (lf 56628540137479)) (node (lf 12819226791) (lf 121510599237829) (lf 3227925) (lf 12819226791))) (node (node (lf 11208302727) (lf 1423172670715281452) (lf 53332555735073) (lf 3342703)) (node (lf 118757994430600) (lf 1630279) (lf 16040911055) (lf 123159664394326)) (node (lf 26940786663461) (lf 14966989007) (lf 17181671612) (lf 26940786663461)) (node (lf 11879702697) (lf 1108007568621101266) (lf 3227941) (lf 11879702697))) (node (node (lf 9731907717) (lf 69823216705591) (lf 15571108004) (lf 1474612)) (node (lf 53330676293649) (lf 127008023109831) (lf 1007667) (lf 53330676293649)) (node (lf 1044931881915957384) (lf 14027448521) (lf 17249067233) (lf 1044931881915957384)) (node (lf 3691405331) (lf 16711885001) (lf 3244337) (lf 3691405331))) (node (node (lf 2951695233922430500872) (lf 140200551833775) (lf 9076870068535266394278) (lf 126455112319016)) (node (lf 1315079681447600132) (lf 8560262142083443769540) (lf 17114800375) (lf 1315079681447600132)) (node (lf 12685025453) (lf 6107619411) (lf 3195139) (lf 12685025453)) (node (lf 99517749035156) (lf 15101305051) (lf 3211591) (lf 99517749035156)))) (node (node (node (lf 10000343173) (lf 4228341787) (lf 17114603743) (lf 3277151)) (node (lf 12147925139) (lf 46734143692805) (lf 15638012073) (lf 139650862661696)) (node (lf 100617059377319) (lf 14832771277) (lf 1702429936633724986) (lf 100617059377319)) (node (lf 16040583343) (lf 972894631594852500) (lf 3277079) (lf 16040583343))) (node (node (lf 13356032135) (lf 12685107381) (lf 53332488618016) (lf 3219847)) (node (lf 118757994430600) (lf 47833655336967) (lf 16040714415) (lf 126458870415456)) (node (lf 26940786647049) (lf 16040714439) (lf 69827176546398) (lf 26940786647049)) (node (lf 97318390276241) (lf 119311441764553) (lf 3211559) (lf 97318390276241))) (node (node (lf 11342585993) (lf 12953575611) (lf 1892455) (lf 1736788)) (node (lf 1319057) (lf 1035941177416278150) (lf 67076786634802) (lf 1319057)) (node (lf 483375) (lf 14027448465) (lf 17249067201) (lf 483375)) (node (lf 12148170899) (lf 8255152219) (lf 3244349) (lf 12148170899))) (node (node (lf 7674638247921714299016) (lf 1581121) (lf 1908841) (lf 109963242962996)) (node (lf 11342749829) (lf 8560262142083443769480) (lf 17114783975) (lf 11342749829)) (node (lf 12684992653) (lf 14295916691) (lf 3260675) (lf 12684992653)) (node (lf 34638307680295) (lf 14832804045) (lf 3342663) (lf 34638307680295))))) (node (node (node (node (lf 141838207991812) (lf 30239925518358) (lf 69825498701911) (lf 3293515)) (node (lf 3422724115) (lf 35738289143856) (lf 1908967) (lf 109963377180726)) (node (lf 1368103) (lf 181425459019852) (lf 16577650871) (lf 1368103)) (node (lf 7449468967) (lf 51132995625029) (lf 3178761) (lf 7449468967))) (node (node (lf 13221798021) (lf 12819325083) (lf 14967038159) (lf 3228003)) (node (lf 954862087049461892) (lf 14295834821) (lf 69826438291535) (lf 136352864600136)) (node (lf 127004935774343) (lf 6376005711) (lf 17114816699) (lf 127004935774343)) (node (lf 35737416622097) (lf 52232641372183) (lf 3293467) (lf 35737416622097))) (node (node (lf 40134926016521) (lf 864795044787683500) (lf 9445746397715736690848) (lf 98965710602256)) (node (lf 14966841505) (lf 12027736546106405347334) (lf 140753462165680) (lf 14966841505)) (node (lf 468400752277356552) (lf 53331750412361) (lf 9445881521099734106302) (lf 468400752277356552)) (node (lf 11879653521) (lf 16711885015) (lf 3162411) (lf 11879653521))) (node (node (lf 1216014783430647814) (lf 12953575599) (lf 61029808136231) (lf 2080894)) (node (lf 12953329809) (lf 57729796874311) (lf 2056419) (lf 12953329809)) (node (lf 3288703013) (lf 123709085556881) (lf 2105537) (lf 3288703013)) (node (lf 33538661720085) (lf 16846151899) (lf 3350935) (lf 33538661720085)))) (node (node (node (lf 9798992004) (lf 135252682399922) (lf 12913288357932669026382) (lf 3342673)) (node (lf 14161191059) (lf 869299194305052832) (lf 15638257865) (lf 126456051843126)) (node (lf 56628540153895) (lf 5436448837) (lf 140754200477912) (lf 56628540153895)) (node (lf 11879702695) (lf 50583239802900) (lf 3211535) (lf 11879702695))) (node (node (lf 2617434119) (lf 35738222026805) (lf 53332690051153) (lf 3244399)) (node (lf 1252047976952643590) (lf 13758931077) (lf 1648378493358686254) (lf 126458065109076)) (node (lf 1035923583082487942) (lf 5302181903) (lf 17181917372) (lf 1035923583082487942)) (node (lf 11215841098488869093392) (lf 51682885550102) (lf 3277089) (lf 11215841098488869093392))) (node (node (lf 9731907719) (lf 35738356211759) (lf 1892579) (lf 126453501706256)) (node (lf 999903581619568782) (lf 127008023060679) (lf 140753059315888) (lf 999903581619568782)) (node (lf 1044931881915957412) (lf 12396644407632502292552) (lf 9408965512754617893054) (lf 1044931881915957412)) (node (lf 3959857203) (lf 16711885013) (lf 3309867) (lf 3959857203))) (node (node (lf 13892968591) (lf 140200551866551) (lf 495453140528185382) (lf 109962437656616)) (node (lf 24741763391493) (lf 468418346611163144) (lf 1859763) (lf 24741763391493)) (node (lf 4094009357) (lf 5839167571) (lf 17248821441) (lf 4094009357)) (node (lf 32988905898004) (lf 53332555767885) (lf 3293509) (lf 32988905898004)))) (node (node (node (lf 2483200005) (lf 4228358203) (lf 15101321431) (lf 3277149)) (node (lf 46732801122309) (lf 1153027620096835744) (lf 1908937) (lf 117660629778496)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 8523833435) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 121510330671253) (lf 3326229) (lf 11745419407))) (node (node (lf 13355786375) (lf 1423171021246464044) (lf 53332622934096) (lf 3252619)) (node (lf 14496825492) (lf 47834058006599) (lf 16040911023) (lf 126458199326806)) (node (lf 22542605918217) (lf 16040730831) (lf 2089087) (lf 22542605918217)) (node (lf 12953460911) (lf 1108004270019068102) (lf 3309861) (lf 12953460911))) (node (node (lf 110510650499205) (lf 69823216672815) (lf 127558517031076) (lf 1490998)) (node (lf 158333969637392) (lf 127008023044231) (lf 811091) (lf 158333969637392)) (node (lf 1044931881915941000) (lf 114912858284177) (lf 17249067201) (lf 1044931881915941000)) (node (lf 11289668611578937106450) (lf 9150593986187843240136) (lf 3195187) (lf 11289668611578937106450))) (node (node (lf 2951695242168969052172) (lf 17114325175) (lf 8781695141208057757862) (lf 139649252048936)) (node (lf 99517413531813) (lf 7969930299079227113608) (lf 16712130791) (lf 99517413531813)) (node (lf 11879686285) (lf 5839151123) (lf 3219847) (lf 11879686285)) (node (lf 846776247694688404) (lf 14832853205) (lf 3227975) (lf 846776247694688404)))) (node (node (node (lf 13221568645) (lf 8254906427) (lf 140202699612375) (lf 3318163)) (node (lf 14295408787) (lf 1459208065542299652) (lf 16712016073) (lf 116561655005256)) (node (lf 96218610196615) (lf 14832738501) (lf 2089211) (lf 96218610196615)) (node (lf 16040452239) (lf 990909030104334484) (lf 3293463) (lf 16040452239))) (node (node (lf 891803995215036551) (lf 106115557138605) (lf 9445746397716005191888) (lf 3277179)) (node (lf 155035032051730) (lf 56629748359175) (lf 140203773452463) (lf 136354475212896)) (node (lf 57727649128485) (lf 13893165199) (lf 69827176546366) (lf 57727649128485)) (node (lf 11879686313) (lf 14564384981) (lf 3227943) (lf 11879686313))) (node (node (lf 13490069641) (lf 140200686117051) (lf 57731273252903) (lf 1753174)) (node (lf 1581217) (lf 1646665) (lf 2056439) (lf 1581217)) (node (lf 163831125229612) (lf 123709085556937) (lf 141304358772929) (lf 163831125229612)) (node (lf 12550856883) (lf 6376087635) (lf 3277117) (lf 12550856883))) (node (node (lf 7674638256168252850316) (lf 35738356260913) (lf 66527500755017) (lf 123157382692916)) (node (lf 99517413499013) (lf 8560262142083443753096) (lf 17114783959) (lf 99517413499013)) (node (lf 3288719399) (lf 14698602707) (lf 3293443) (lf 3288719399)) (node (lf 30239992635415) (lf 1826911) (lf 3162443) (lf 30239992635415))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea2363c2bb0751 0x84a364c2c1080a 0x83a105c20b09ca 0xdbc1d5421383b2) (w 0x97c13481628d97 0x9a6269854084bf 0x80a366c2bb075d 0x3cc0af82570212)) (q (w 0x15cc2bd85b10b96 0x1b3e00385710af2 0x1b4627284ef08e9 0x1b4e27184e90a89) (w 0x81236ac5210a59 0x73410246d789aa 0x1b6e28f852c8db3 0xed236ec36f071d))) (q (q (w 0x138c1dc46df89fe 0x105416583b38766 0x170631885c08773 0x2ea370c4df0a59) (w 0x99c0b146e381c2 0x37c05d425d84ba 0xf3c1ea869e84cf 0x1a9c1e686b08dcb)) (q (w 0xf4c35146e58dca 0xf4435346e787aa 0x14c2373c6e70d7e 0xea2374c51f0aae) (w 0x1b6c34e46eb86de 0x1bbe36d86768ddb 0x14c2378c63d0c01 0x90437446f38a3e)))) (q (q (q (w 0x147c12285308deb 0x9e40b146f78aaa 0x140413b820e8df3 0x19b424e86928df7) (w 0x1a4c1e686948dfb 0x1c0616783b68dff 0x14f2381c4170769 0x1c1e1d4870589a6)) (q (w 0x1a62150c2a10731 0x1b02384c69307a2 0x14ba385c6a907a2 0x9442a0470d8a3e) (w 0x1c462aa86f28e1f 0x144a389c5990159 0x6ec0b1449f893e 0x6240c282028e2b))) (q (q (w 0x1c5e1b48448830b 0xeca38cc1cd03d9 0x13ec288471b8852 0x16062c0859e8e3b) (w 0x181a2cfc4eb0a5d 0x57c18385cf0c3e 0x1c8625d81628e3f 0x1c1a391c23b0486)) (q (w 0x3a199c32f0666 0x12ec263470785a2 0x1c9e12085308e4b 0x1ca606f826b0529) (w 0x17460af85850ba1 0x83a395c3790735 0x9a41d4472d8a02 0x1cc6091820a8e5f))))) (q (q (q (q (w 0x1b7a399c123007d 0x18dc2cd46df8852 0x1cd60ec81f28b37 0x1cde17d831b05f9) (w 0x58a2d0c5850b41 0x784007473982e6 0x9be13781628e77 0x1cf633f80e90cf5)) (q (w 0xeca39fc36f0721 0x145c2a04741882e 0x1d161fd843e8e87 0x57a3a3c5010421) (w 0x1cec10845cf8b9e 0x1cee092850505a6 0x8423a4c2690755 0xa9c1ce474b8a0e))) (q (q (w 0x1d3e02f80b48e9b 0xa2a3a8c31b08a5 0x944101475384a2 0x1d5e0e681e88eab) (w 0x7aa294c52909e5 0x101c1d4475989b6 0xc1c378862c8eb7 0x1d7607581408de3)) (q (w 0x1d543afc4d50e1d 0x7341014761880e 0x1d9628f85448ec7 0x172c3b3c6370af1) (w 0xa642294769800e 0x1db612281628ed7 0x7e4278852b073d 0x8f43b6452b83ea)))) (q (q (q (w 0x1c3b386028edb 0x6c0a14767860e 0x15d42bb87128edf 0x9241014577800e) (w 0x1dce0ec81f48ee3 0x344065822704f5 0x160e2c2858284f7 0x7cc136817902c5)) (q (w 0x16160ec821303ea 0xe323bac1df09e5 0x17a414f476b8ed6 0xc1c2ff87778ae6) (w 0x92428a85408ef3 0x1df60ef81628ef7 0x80a3bfc2510ec5 0x684146478189aa))) (q (q (w 0x1e1629381628f07 0x1a3c3c3450879 0xe3a2bcc57b0af2 0x14a22bdc1ed09b6) (w 0x174431a452986fe 0x1e2e3be820e8f13 0x57a3c6c1d903e1 0x13540f547698ed2)) (q (w 0x1e460e681ea8f1f 0x80a2e5c5cb02bd 0x180c183479389b2 0x1e5611c81628c07) (w 0x1a3cbc4d50a81 0x15c22b9c5730ae2 0x10e22b8c0070eee 0x108c2a7477787fe)))))) (q (q (q (q (q (w 0x147c2a345258a4a 0x12bc12687888f33 0x1e6e29e85410316 0x1e760e687550d65) (w 0x10e23cfc2b108ad 0x72c0f547a1880e 0x19c420386768f47 0x1e9e138854e8f4b)) (q (w 0x1923d4c5610a19 0x1eae040807f00aa 0x1eb602f80dd0175 0xed23d7c70f0cb1) (w 0x6b414647b186f2 0x1ed602080b28f67 0x1c2293c5270f4d 0x18405e47a7832e))) (q (q (w 0x1ede06a8644817b 0x7ba3cac23f0f29 0x5cc0f847b981d6 0x143a3ddc52f09d6) (w 0x5cc0fc43c98792 0x10742a447bd852e 0x129c254871e8f7f 0x1f0e26b846c8f83)) (q (w 0x11ba3e2c44f08e9 0x6dc14a47c7821e 0xfec1af84488f93 0xa5c0e0825c86bf) (w 0x105422347cb8522 0x11441ce47cd86b2 0x2ec00e80b688a3 0xe861f583a08f9f)))) (q (q (q (w 0x14c43e8c4eb03e5 0xe341c883eb0126 0x1f56094820c8fa7 0x1a923ebc7c30759) (w 0x1ce23ecc4850902 0x2941ce47398322 0x1f7627781f08fb7 0x1f6a3efc4ef03e9)) (q (w 0x160c00347db86f2 0xa540ce84ca8b07 0x140c23c47e1836e 0xbc23f1c44f090e) (w 0xaec1d647e5808e 0x1fa624a85128fcf 0x9ba3f5c497099d 0x664106426f84ea))) (q (q (w 0x84c0ca8210841b 0x148c0b1827583b2 0x141410947ed89be 0x1fc6124820a8fdf) (w 0x84a3f9c18f0415 0x145429947f584de 0x161613a85848fef 0x84a3fac5010fe9)) (q (w 0x151a109c2650a02 0x97414a47f98f0a 0x125428640e581ca 0x90c11d81628ff7) (w 0x1ffe22784728ffb 0x1fce13087f30529 0x15342a484bb0f09 0x200e0ec86fa9003))))) (q (q (q (q (w 0x12cc29386f91001 0x70414b452789fa 0x139c22c46f9847e 0x9c42a448058a5a) (w 0x7ca3c2c78502c6 0x15322cfc2410b3e 0x1e9a2a5c54b09be 0xf041dc454d8072)) (q (w 0xf061df87da8773 0xcca3d3c2450f75 0x15fc0034333881a 0x15d62ba80068aff) (w 0x57a003c57d000d 0x17240af457d8b8e 0x57e2e6815e8b8f 0x75a2e4c5d903ad))) (q (q (w 0x17fc18341d78bae 0x175e30083068b9b 0xc1a2ecc605060d 0x182418345ff8c0e) (w 0x1806313844c860f 0x1132302c62b0899 0x18a422646078c4a 0x1136311844c8c13)) (q (w 0x1472311c63f0a39 0x18ec28e46258c86 0x1476320851c8c4f 0x17ca2ddc6390b75) (w 0x18e42be45f38c72 0x173631c85cc8afb 0x16ca226c6390899 0x18f430945b38c7a)))) (q (q (q (w 0x15d631e85748c27 0x75a2e3c63d0b8d 0x18f42eb41d78c7a 0x181e31e86068baf) (w 0x1652313c63d0c4d 0x18dc2da45958c6e 0x16fe31b85be8b6b 0x17da2f5c6370bd5)) (q (w 0x18dc2e445f78c6e 0x180631b86008b93 0x17e22f6c6310bd9 0x18c400345f98c62) (w 0x57e318815e800f 0x169a2ecc6310bb1 0x187c2f745a78c3e 0x17ee30f85fa8bdf))) (q (q (w 0x15fa306c61f0c19 0x187c2ff457f8c3e 0x17962f385e48bff 0x16a22dcc5e70b71) (w 0x179c2e245a98bce 0x162e2f3858a8b8b 0x178a2cbc5e70b2d 0x141423c45e38bce)) (q (w 0x6fc12345e7824a 0x14d429684cf0a46 0x7740fa461f8932 0x9bc396462981f6) (w 0x27c051800e8c57 0xda425082fc8c63 0x19f415d86808c6f 0x18ee25984c68c73))))))) (q (q (q (q (q (q (w 0xaf42bc463d8922 0x18fe1d583af06ee 0xa5221fc359087d 0x8c0f8464184c2) (w 0xdcc1b887668c87 0x1f6e28f85488f77 0x812403c4030e85 0xfb41c6480983aa)) (q (w 0xfb420184389017 0x203e21487da901b 0x13fc3ed481189fe 0x98c13586909027) (w 0x205e2918530902b 0x8dc40cc15f0bbd 0xa861fe82a0846f 0x1f6a40dc10d040d))) (q (q (w 0x74c26e481d8aae 0x208621383b2903f 0x208e0c081830a7d 0x20960c081830a85) (w 0x6040bf87811045 0x174e2be85d28f03 0x154c3b248278362 0x20ae13b87da9053)) (q (w 0x11b2416c5531025 0x5fc104482f89b2 0xc423648318302 0x10a42a44833805e) (w 0x20d628f827709fe 0x150212cc21f04b1 0x20e612688378a32 0x20ee2a985670d39)))) (q (q (q (w 0x203e27f8553101d 0x102421d83290a79 0x20f6013800e8653 0x1c0241fc0170285) (w 0x15021dec379077a 0x18bc25748418492 0x21160e184ca9087 0x1d92423c5190a7d)) (q (w 0x91438648498972 0x211625288449097 0x852379c5530de5 0x18d4257484d820e) (w 0x68c0d485ce909f 0x214e129828a90a3 0x215625b812908e9 0xed242bc5531095))) (q (q (w 0x9bc2a448598a0e 0x216e28f85531096 0xe3242ec8390e3d 0x148c299485f86e2) (w 0x1d7e3af820490c3 0x7040db825f0ff1 0x148418547f98aba 0x724071829290c7)) (q (w 0x72615a83b281c7 0xa4e24782cf05f9 0x21961aa83610615 0x1e12433c5230a5d) (w 0x212c4098765033a 0x212e3b6852e9027 0x17fa434c2791001 0x180a435c4090806))))) (q (q (q (q (w 0x202a436c4090806 0xfac21c480b86e2 0x21c6252854290df 0x7060e081b702c5) (w 0x21ce1dd84ed08f1 0xeca43ac2cb0615 0x9443af4877859e 0x190e32181f28ebf)) (q (w 0xbda43cc10f0281 0x15e02b82a506c6 0x1b6a152c381001d 0x9e42a3487b87fa) (w 0x9cc3ea45478976 0xe5e1cb81f68fab 0xd1c175832b0875 0x21fe01982c490fb))) (q (q (w 0x220612781130405 0x462441c34d0875 0xd4c22348858156 0x66c03843538836) (w 0x19220dc0cd0196 0x2040bb80210642 0x14c007402180f6 0x97c11f87bc80cb)) (q (w 0x14043cc407b8abe 0xc862b2852c82ef 0x98c3f987fd0521 0x13f425987f884c7) (w 0x105401b82dc8f7b 0x1c0a3f9c3b5076e 0x155c3cc47038786 0x98e2b382628ff3)))) (q (q (q (w 0xa42288c4950a21 0x19d2443c6f904be 0x115a444c66f08fe 0xcb4163488b8fbe) (w 0x1c603880d0911b 0x11523e1c7c30d8d 0x113c22a488f8202 0x15662ac87fa9123)) (q (w 0x832449c44f08a5 0xde41db419d833a 0x1fee2b087fa841b 0xda422348958dc2) (w 0xf6c1ef838e888f 0x225e2b3853487bf 0x152a44cc1cd09b9 0x67c068489b8976))) (q (q (w 0xdb4222419f8a96 0x11ca44ec56506db 0x3ec0fc42cd859a 0x13f42598544913f) (w 0x207e10d881e8a8b 0x1b7e1bc83bf0dbd 0x1c02450c503076d 0x10ac2a547018a06)) (q (w 0x90c29748a38972 0x147c2a348a58a3e 0x22a606f8290914f 0x22ae1da833b076d) (w 0x2ca3a7c0dd0e9d 0xe72456c0dd00ba 0xa2a457c39b063e 0x15ac28948b1835a)))))) (q (q (q (q (q (w 0x1d8608787609167 0xa3a24fc3d5093d 0xb4439b428f84ba 0x15a4074844285a3) (w 0x22de20e8444916b 0x131245cc1c5099d 0xdf43a648bb8326 0x22f62b4872686fb)) (q (w 0x81245fc251050d 0x230e0e688c184a2 0x332462c37f0769 0xfac21e40cd8492) (w 0x1c061c08700918f 0x13e627c85610a15 0x229a285c22d0a5d 0x154c40948a78aa6))) (q (q (w 0x232615388929027 0x1b6a465c76d0a65 0xefc39548cd8aa6 0x10841da472b814a) (w 0x13b4229437f86fe 0x18a604e8628919f 0xdf2468c1e10421 0x121c449437d813e)) (q (w 0x234e2b285349127 0x143a46ac5070429 0xf3c28745518aa2 0x996132820a91af) (w 0x1b6a46cc06105fd 0x49410848db8aaa 0x7c01280b891bb 0x1ec628387b0803f)))) (q (q (q (w 0x1f6a3d1c7a3041d 0x237e28082770aa6 0x144627d83cf0a21 0x1ea2470c4fb0ff5) (w 0xfac299448d891a 0x18405d47a9871a 0x2122472c3d111c7 0x18342e144198832)) (q (w 0x3ec3b9460d86a2 0xed416b82a48ee7 0x1da2152c5030766 0x2204103824b010a) (w 0x76c0f847698406 0x6cc38a41f181f6 0x1c5627e84728367 0x1dd21dec5030779))) (q (q (w 0x13f423d47758a0a 0x95c38f48498966 0x9c08248e784aa 0x23ae229817911d3) (w 0x11a42368187022d 0x179e22785e6822f 0x23b604a80970b05 0x5da113c2270189)) (q (w 0x89c065417784de 0x74400d857684df 0xe2c0f581ef039a 0x23c61e183b291df) (w 0x3ca479c48b0bcd 0x15fc2da80ab1036 0xeb247ac5cf0b96 0x23de05582070066))))) (q (q (q (q (w 0x1d2612884070e91 0x1f12389c5d70e25 0x676282819d0252 0x18ba3e2c2cf0fc5) (w 0x1c141d548f98bee 0x23ee1fc872a8e0b 0x204247ec4fd0f7d 0x13f43cc48118492)) (q (w 0x162c02548ff8966 0x8fe11f825e8b17 0x240607087cf0549 0x7c2147c0df051d) (w 0xb8421b41f18472 0x1e5412f87c88473 0x2ca3cac8870df2 0xf4438b47c980a2))) (q (q (w 0x2f61e880bc8e2f 0x2dc059806107ad 0x240e06b843a910f 0x8d414f85ed0bbd) (w 0x24161e785128bbf 0x1372483c3350891 0xc441f949098a2e 0xc94269875a9217)) (q (w 0xd1421d490d8652 0x244601382b2921f 0x23fa452c5571149 0x13d42a848ff8aa6) (w 0xdf61e6837c8aa3 0x1f52380c3c50e01 0x158444a47d58a0a 0x1b561fb86d4912b)))) (q (q (q (w 0x216a489c83b0dd9 0x15743ca485b8a02 0xeee28383ba8f2b 0x11de23b84e108f5) (w 0x204a23dc4f50ab1 0xfbc18344f589fe 0x1f64444455987da 0x222630284dc9027)) (q (w 0xdb248ac5550ec9 0xc7c488436d8ab6 0x225422984550ab7 0x13841e783d51223) (w 0x158424a850d0a26 0x20ae280882a8a1b 0x86610b82190405 0x60c0c0879308d5))) (q (q (w 0x91612285348f27 0x260068009014d 0x362eb861b081d 0x245e05481d5040d) (w 0x24662b985930131 0xadc375832705dd 0x24760b380f49237 0x227a48fc4bf0a9d)) (q (w 0x248e05289218482 0x2462221c9070885 0x1efa483c0a90156 0xbc05747bf84d6) (w 0xeca492c2050406 0x102c29e4927806e 0x1b5c29f49298a2e 0x24ae2fe82c68daf)))))))) (q (q (q (q (q (q (q (w 0xd6e1b3835b0615 0x10e21b3c5551055 0x1ae2496c43b0622 0x462497c3cf077e) (w 0x185a498c57f0b86 0x24d648589338bb2 0x5ec264834300f9 0x5ee26184c880fb)) (q (w 0x161a49bc1730991 0x15fc2db49398ae6 0x10342a1493b81e6 0x188c2038542927b) (w 0x92c428462389ba 0xbaa49fc289051a 0x21624a0c347056e 0xc7c29a49438702))) (q (q (w 0x1fe639187f8863f 0x2d24a2c4eb0a59 0x5c49d4927924e 0xea249dc1e903d6) (w 0x18124a3c40d056e 0x252615d82bd11da 0x180a4a5c0851231 0x12ba4a6c4050802)) (q (w 0x4743be494f8306 0x1d9a315c20b0c56 0x141446e477d8536 0xb6e01b82da91bb) (w 0xb1a4a8c48708e9 0x180a4a9c6030bee 0x43c10149558c02 0x2566087814492af)))) (q (q (q (w 0xbaa4abc1cd12ad 0x160c495495b8576 0x115447484529257 0x257e30084dc92bb) (w 0xeaa4b0c53909b9 0x1e5c10149638152 0x16f40b585c692cb 0x25a61d3820892cf)) (q (w 0x25ae11782310ba1 0x9a4363496d8ab2 0x43c417875492df 0xde4283870292e3) (w 0x25d6078814692e7 0x12a3e1c2bb0f85 0x2ac3eb49399272 0x43c3e147d78586))) (q (q (w 0x43c417820292ef 0x1fc63f88268905f 0x15da4bcc3ff12c9 0x25a44b2497b812a) (w 0x25a6087825112e2 0x7a24bec03d05b9 0xa641d0497f81d6 0xee01d82dc8743)) (q (w 0x41216ec0eb08b1 0x75426e40238046 0x260e1f7843c9303 0x16f210ec21d0185) (w 0x173a4c2c1190b8e 0x253a4c3c253049a 0x3b44c346f18de2 0x6b40238287028e))))) (q (q (q (q (w 0x262e19683069313 0x11aa4c6c16703d1 0x11c177498f89a2 0x264e09a87629323) (w 0x7a24cac1150fad 0xa1c09ac763026a 0x2494003859c932f 0x22c606a88b09333)) (q (w 0x266e12481070ec5 0x5124cec0970af1 0x267e163802d0066 0x1b2c1d480311295) (w 0x10741b349a186de 0x268e00d814686cf 0x217a4d2c5710719 0x17c4183829f07b6))) (q (q (w 0x17bc4c3893c90bf 0x13724d3c29f0ef2 0x185c1f849a987ba 0xc141f849ab8bb2) (w 0xdb620e836c935b 0x10344d7c94f108d 0x26bc2e549b1930e 0x1874207462f8c5e)) (q (w 0xc941f68602935f 0x10ec1d4892d0872 0x90432c49b386de 0x195c1098658936b) (w 0x1fbc34849b78cce 0x26e640a86e90d86 0x1a6434283670d39 0x26ec12089b89377)))) (q (q (q (w 0x51c0bf811a9373 0xcc0a149bd8286 0x14cc28a853c937f 0x270e0ec87469383) (w 0x3d40a281590235 0x26f24e2c9bd123a 0x9f44db49c78b8a 0x2726128853e936f)) (q (w 0x272e296851f0ccd 0x27124e6c51d09b9 0x15d42bf85bd0b6e 0x2746187829e939f) (w 0x5124e9c6f50d21 0x51a4eac143123a 0xb942b849d782d6 0xd9c34149d9802a))) (q (q (w 0x8d24edc6790cfe 0x119c2a148199032 0x277e160871e93bb 0x15042a183dd1315) (w 0x1c5a4c5c57f130e 0xd9c35447178aca 0x200c36043678d0e 0xda417a49e18d1a)) (q (w 0x1fd432b42f5891e 0x1bde1f586670dee 0x190c095809d001d 0x76439a85050422) (w 0xb1c23084dc8c87 0x1fd618283dd1252 0x17ac2f9861507e2 0x15c414f80890bd2)))))) (q (q (q (q (q (w 0x278e1d480310626 0x180c2d885bf1389 0x2a44e249e58b9a 0xc1c2dc85c50b06) (w 0x279e15b82e50576 0x27a626e81ff13a9 0x18142d885c51389 0xaec26e89eb889a)) (q (w 0x15dc4f1808905ca 0x27b61d480310e1e 0x27b41ee89e713c5 0x19641d480310626) (w 0x1a6a4f1c36f0d96 0x844124850513ba 0x277608381d90416 0x1224438c87108ed))) (q (q (w 0x1a14100810f0d36 0xad433d869313ba 0x2776083836f0752 0x172408d87f513bd) (w 0x17262e385bd0b96 0x9444b4888d0a85 0x6a442885fb0b92 0x50c0bf89dd1072)) (q (w 0xa7400a801b028e 0xc418989e30006 0x1726365836f0752 0x11944ea80410dc5) (w 0xb043bc83dd09ba 0xa7c2f885b906de 0xd9e1b383d10626 0x15c405486f713b5)))) (q (q (q (w 0x276c4f083130062 0xc418985710152 0x13741ee89e48dc7 0x1bde4e7808913d6) (w 0x18142db83dd13d1 0x160c2bf8307111b 0xb9415d86f70152 0xc4c1b786e3056e)) (q (w 0x1d1c32b46e38062 0x236c34147478cce 0x13740e5874693bb 0x166c056474787ba) (w 0x27764ee867e93bf 0x50c23289c70c09 0x27862c080ac938f 0x1c4c16089bd0b86))) (q (q (w 0xc41b789c70e8e 0x1822389c143020e 0xf7416384dd0bf6 0x1c2c17a4747860a) (w 0xbd646d86c30d52 0x1af4385c4891091 0xbd4424c6a30d82 0x50c0838713021e)) (q (w 0xc14e80150036 0xa641f586cb0dc6 0xdbc1d482b50626 0x1dbc2b842f58b92) (w 0x17264ec82bb021e 0x1b8e14e82b70ecd 0xe42389c3d10e9d 0xbd61b7838f05ea))))) (q (q (q (q (w 0x3a42b78241052d 0x225e12088968edf 0x19fc33e873d0e2d 0x9f41f58717912e) (w 0x1cf61b783a90576 0x17c42dd85b91389 0x1c5a2ddc29f0bd2 0xadc37b471784fa)) (q (w 0xfac1b78717053a 0x1af238bc0310626 0x22f4120868d0c86 0x19f41e882668c87) (w 0x137428a86430cfe 0xa7c04485e9089a 0x10400a82e513b2 0xc4c1f5873d0e2e))) (q (q (w 0x1b2c1b783a90062 0x254c196893c8c87 0x50c10081ff0e8e 0x17244ec85710036) (w 0x1c5e18980310152 0x1b8c2c1857f1119 0x17244ec836f053a 0x1cf618980310152)) (q (w 0xdbc1d486430e2e 0x137c45e46438d96 0x76410982110d82 0x99433c421393a6) (w 0x26e2109c2130d06 0x17bc14f89db0576 0x50c00d891d0b6e 0xd9c3604265828a)))) (q (q (q (w 0x2244ed86f51372 0x99400a82e513b2 0xc4c1f58213020e 0x1b02109c27d0062) (w 0x22d2132c76f0dea 0x19f434183d1083a 0x51c0d082650cfe 0x1cf44ec85710036)) (q (w 0xfac32182130152 0xdbc1d480310626 0x26dc32a42138d96 0xa5c11f829486cf) (w 0x212407486670abe 0x19541b783a9056a 0xe4410982f4847f 0x262a109c36f071e))) (q (q (w 0xa0c49e42f58b06 0x1c7c192832d0876 0x1c7a321c8390346 0x190a085c2c10216) (w 0x86c26e46438352 0x168400180ac8e2f 0x1bda3a3c5590ef2 0xa7415b82e50e7a)) (q (w 0xc4189836f0d8e 0x50c100893c8def 0x15c44a9801b065a 0xc405485c913b2) (w 0xfb418987468e7b 0x16ec2c585f08e8f 0x544d1458b853e 0xc9421d80d50b16))))))) (q (q (q (q (q (q (w 0xc432187470d92 0xc4c1f686f70e7a 0x1964365836f0752 0x195c40186668b17) (w 0xdac24482f88b77 0x1aa432886c300be 0x6c0a381ad119a 0x2a42e489d90ae2)) (q (w 0xc4c14c83eb0b76 0x114a2ddc031056a 0x1b24340844f0912 0x1d1c00185c88913) (w 0x19f4244877912a6 0x1bdc2c586590b76 0xea401883130532 0x12261f686cb06de))) (q (q (w 0x34c12485670521 0xc94196843b127a 0x195a2c5c3a90ef2 0x119c4a945bb8416) (w 0x16ec1248543065a 0x5400d8143020e 0xc439e82410b16 0xa5a2c5c6550752)) (q (w 0x68421d80d31076 0x254c00d8325028e 0x2a42e489d90ae2 0xc41898241136e) (w 0xfb4365836f0752 0x1bdc2c5865504fa 0xdbc1d486cb0912 0xe4410983ed0626)))) (q (q (q (w 0x11e2109c36f071e 0x210410744898256 0x58a2c5c4df0a2a 0x986107825b04c2) (w 0x51a2ddc011107d 0x253a2e4c011002e 0x26842e481a90f12 0x150c4b2832d030e)) (q (w 0xdbc1d4896904a2 0x278442846439072 0xc404285c90def 0x20e4321873d8aee) (w 0xc410980850cb2 0x1e26365836f0752 0x1a641f589b50e21 0x270c32b48038d3a))) (q (q (w 0x5c0a181070cce 0xdb241fc9a10022 0x199c330864501c2 0xfac4d085c9035a) (w 0x15541f586da86db 0x1e241b688029083 0x159c3e947898426 0x1e241b7838b0482)) (q (w 0x15da3e9c1e30426 0x22361d488498062 0x1f4c1c680191295 0x1b2c1b783a90062) (w 0x22323e9c1e30426 0x172a446c6cb06de 0x31406641a5834a 0x72c0ed81dd0406))))) (q (q (q (q (w 0x3160a080eb03ee 0x2cc07f806507ad 0x1dbc06f828f016e 0x9040f981dd03f2) (w 0x3b411881ee819b 0x51c13f879681ff 0x5400d81ed03de 0x7de04b897a8397)) (q (w 0x3fc18981cb05e9 0x8c445f41cb8722 0x15e42bf85cb10a2 0x214018873c851f) (w 0x84c33d86431072 0x1b2c1b783a90fa6 0x3b40b481ee85eb 0xcb428b83068c87))) (q (q (w 0x174439ec5430a82 0x26aa13fc1a304fe 0x15042a18517065a 0xaec08d81448edf) (w 0x17bc2df829f05ca 0x1dbc12989870b96 0x8b4469411b84fe 0x22340e881eb04ff)) (q (w 0x225e1b7838f07d6 0x1b3c37182550e85 0x2a438c80ed0ae2 0x1b2c1d48031039a) (w 0xdbc1c783910626 0x74408d81ea8e87 0x1a6441c80ff0396 0xea40188743112e)))) (q (q (q (w 0xe3c1c883130d96 0x9fc34c411b86de 0xc07881cb03de 0xc41c783eb0236) (w 0x46e365836f0752 0xdbc1d4803112f5 0x242245ec0970d96 0xdbc14d86e31292)) (q (w 0x42414748db812a 0xc432c88390efe 0x25c365836f0752 0x46c0fb82f5012a) (w 0xdbc1d4803105ea 0x644e7411b8d96 0x113c24b8638851f 0x195217ac45908b6))) (q (q (w 0x3c43a147d38fa6 0x9fc0f747438e32 0xe3c1f5889701e2 0x26f213fc74306de) (w 0x15da44bc2e50576 0x9fa48ec031012e 0x1dc49c493d917a 0x5a40b781471297)) (q (w 0x19c07681e9129f 0x255c12b82550b96 0xa7c180830f1256 0x164447685f111b6) (w 0x73404a80970af2 0x20de12a883692f7 0x262e0e680ed0d9d 0x181426e85150a61)))))) (q (q (q (q (q (w 0x8d40b48141021e 0x20dc4c581e9045a 0x36c4bd838d07d6 0x16b42ee893d039a) (w 0x25c04a88ed0af2 0xea4018856904fe 0x46c13e86cb06de 0x37c131411b8fa6)) (q (w 0x46e08d866084ff 0x14c60bf86431031 0x7bc0a18147039e 0xe44078801503da) (w 0x1b244de47d386de 0x16642ce85d70b82 0x42c2df89bc8b83 0x2b2085c1430b96))) (q (q (w 0xe3440583ef0b82 0x26840088019002e 0x2141b783a90062 0xcb437845c18d96) (w 0x80408783ef0a86 0x17240a1838d1016 0x26840088019002e 0xea436582130b82)) (q (w 0x1de22e0c11b06de 0x1502378c6c90d8e 0x150a10bc519042e 0x8d40a28987030e) (w 0x1c7c2f182e5104a 0xfb42ac89530bfe 0x177a49ec21707de 0x24f419682b7134e)))) (q (q (q (w 0x7440f586f1042e 0xc407880ed111a 0xfb41c886cb0752 0x177e1b7838f07de) (w 0x7440e587d31119 0xc41c785df03da 0x7dc365836f0752 0x1b2c1b783a90062)) (q (w 0x8d40b481408397 0x12ba2efc2510402 0x1d8c2a18109065a 0x262c0f485df12ae) (w 0x15e431a85dd106e 0x2a43a1809711da 0xc42e081cb039a 0x46c365836f0752))) (q (q (w 0x72e14c88048237 0x121c259844f0e29 0x177e44b85708b83 0x1c5601880f10aed) (w 0x212400a86f7028d 0xc438a81ed039e 0x3ac41d81ca8def 0x16f42ef41cb87d6)) (q (w 0xe3c1c883130aea 0x1b2c1b783a90062 0x50c29881468bbf 0x7bc0e785df002a) (w 0xe4437b81cb03da 0x1b2c1b783a9071e 0x17b415b829e8397 0xfc430886170b9a))))) (q (q (q (q (w 0xaec4aa45318626 0xd3c03b45cd856e 0x1162025c1450096 0x14c41ee84dd0896) (w 0x27322efc29906de 0x185e15b85cd0bfe 0x7440f680eb0bbd 0xe3c1c881cb0006)) (q (w 0x46c109836f0752 0x6960d581a48397 0x6ae22c844f0cc5 0x50a2efc49708b5) (w 0x172c0d2817f1272 0x1e244ee47158af2 0xa3a3a1c11b07d6 0x19ea147c2bb05ca))) (q (q (w 0xc044d647899006 0x200e042891c8fa7 0xd3c039c0730361 0xd3e4a581448363) (w 0x72a401c8030751 0xc44306488d917a 0x172417889bd035a 0xe344d08011002e)) (q (w 0xdbc15b82bb051e 0x22f604285768c1b 0x1b2c1b783a90062 0x19f43898646923b) (w 0x17240d6883f0cfe 0x24c08d860d123a 0xea401881cb010a 0x183644686cb06de)))) (q (q (q (w 0x641c683670f11 0xdbc0e5811b123a 0x26a20e5c60d111a 0xc4c37183678c12) (w 0xdbc0e6838f0722 0x4dc178460d8576 0xc4441fc7630e27 0xf7431283f10496)) (q (w 0x7341b7894909ba 0x172a446c38b0c32 0x63248ec1410212 0x21441278109030a) (w 0xa6c371851b11ea 0x22344a4838d09ba 0xadc15d84ad0c1a 0x160c31a857f06de))) (q (q (w 0x15c2256c0ed039a 0x22361c783910626 0x26923b4c10f0ed1 0x189249ec3010fa6) (w 0x268e1ee894b8436 0x269604b80f10e31 0x15fc1b7860d1119 0x2694256460d934a)) (q (w 0x2472256c0a90156 0x7a4118822f10a2 0x15e4256891d839a 0x2a405589a50afe) (w 0x269e09b8762895b 0x1894188821f107d 0x18641c583dd07e2 0x1d8c0c08144907f))))))))) (q (q (q (q (q (q (q (q (w 0xc1c28d88f50212 0x20fc1c682e50536 0xadc0e6836f01da 0x5a417281468a37) (w 0x86c4d18235071a 0x7341b7851b03d2 0xdbc0e6894909ba 0x15e42c184ad0bba)) (q (w 0x2a4055860d134a 0x160c30c893c895b 0x12e031804a8a37 0x12c18c8311069d) (w 0x160c30781850097 0x15d42c485790b1a 0x1774033804a8bbb 0x16442c685830c1e))) (q (q (w 0x43c2ba85890af2 0x18c0d8404b9256 0xc6418880728363 0x1e4c09e80670362) (w 0x16342c1860f0096 0x24ac08785d50b22 0x12e2bc85ad01b6 0x1ca0d8c18900cd)) (q (w 0xc541a78793027a 0x12c1c68571061e 0x734076876901b6 0x6c408785d50b5a) (w 0xdbc28d892b12ae 0x1c52025c5790b22 0x5040f481690432 0x146c495810f0096)))) (q (q (q (w 0x1834256836f039a 0x12e05580a9134a 0x116427088a70ed9 0x1372039c52f05ea) (w 0x33433f413d843e 0x268410940cd8d32 0x1b2c1b783a90096 0x1d0a17ac1cb0236)) (q (w 0xbd400c838d04fa 0x1b2c1d4804b0426 0xc561b781cb0236 0x994341855f116d) (w 0xc543c480cd01be 0x24c1d183850a12 0xe341f585c90342 0x12c10982f50032))) (q (q (w 0x72c08d86cb0752 0x64178834506de 0x12c10982f50022 0x72c365811b0752) (w 0x8fc3c440cd86de 0x17240d080cd06da 0x440a1810f020e 0xbd400c838d002e)) (q (w 0x1b2c1d4804b0426 0x12e1b781cb0236 0x7aa066c2390719 0x1b8c0e886170e2e) (w 0xe440e5c36f0b9a 0xfb41f7855911da 0x33411cc2b706de 0xdbc36583a90062))))) (q (q (q (q (w 0xa042268622819b 0x10ec2f485ed045e 0xc94196829f03d6 0x1d1c00181d10d92) (w 0xdbc1d480310dee 0xe2c1f783ed0d96 0xc4054860c847f 0xdbc1d486cb047e)) (q (w 0x25d211fc38b019a 0x1822132c57113b2 0x8d410d84dd0de2 0x17c42f780ed0bc6) (w 0x74414f81eb03da 0x5fc08542f58006 0x190c0f68143039e 0x276413280f1134a))) (q (q (w 0xe2c11f82f50ae2 0x1b2c1b783a90062 0x42e1f783ed019a 0x5140f38201050d) (w 0x3542bb8939123a 0x25c2bf85791366 0xdbc1d48031010a 0x264c2bb423f8d96)) (q (w 0x73c117828303d2 0x15fc2bc88511366 0xea40188085012e 0x334365823f06de) (w 0x8fe1b7810b0722 0x18c09b80751205 0x87c0ad81e90ec6 0x73426e86251346)))) (q (q (q (w 0xc941978609117a 0x16b42c6857f0d92 0xea401880850af2 0x268c10f813480c7) (w 0x22f40e684dd0c4a 0x156436480630c12 0x25c476857f047e 0xfbc0858391010a)) (q (w 0xdbc1d4803107da 0x177c32d40638d96 0x15c418784368217 0xe3c1c68085012e) (w 0xdbc1d4803100c6 0x46c02580cd0d96 0x18e46686828097 0x46c066c8cd0ccd))) (q (q (w 0x1c9c376411b87d6 0x2682031c83b00c6 0x84c1b7838d0032 0x23fa025c11b0096) (w 0x233208dc68104d6 0x73c428413587d6 0x72e15e81ca82b7 0x84e1b78135071d)) (q (w 0x3c4132815b03d9 0x72c3bc80030002 0x8b43dc880482b7 0x9964698565047f) (w 0xb7211fc23f0a69 0x74429981ed09ce 0xfac47780ad045a 0xbbc14f42dd8532)))))) (q (q (q (q (q (w 0xe9c16e80010052 0x56c1d642dd8626 0x17fc2cd85eb05ba 0x1b04202842f129a) (w 0xc4c14c821304ca 0xe3c1c883df07d6 0xaf4371415b86de 0x88c39042138536)) (q (w 0x5e427088010eca 0x14bc24b85df08a6 0x11a40d542658a3e 0x1164265844b094a) (w 0xbbc0d080eb068a 0xbc01481450286 0x225a0d5c3a70aee 0x15d426e85bd03ca))) (q (q (w 0x84c4a482bd07c2 0x99432d81ab075a 0x25404b83ff06de 0x1a1a0f2c5530532) (w 0x84c1d642dd9056 0x154c13282dd0356 0x6ae14c83ff06de 0xdbc09a81e50719)) (q (w 0x7961e88446826b 0x199c025813502b5 0x56e415868c826b 0x50a16ec02d137d) (w 0xb741d6802f0052 0xe4418989aa85bb 0x26241a842f5871e 0x10c16e82ef03ce)))) (q (q (q (w 0x1de4476860b0426 0xdbc18385ff0bae 0x36218ac095012e 0x261c1438289035a) (w 0x196a197c0ed03ce 0x1984070856503ca 0xc5618a834f8536 0x11141ac88630a59)) (q (w 0x12c1ff856501c2 0x19841b7838d07d6 0xc541c689ab061a 0x102c20682f507fe) (w 0xdbc09a804b080e 0xfac14c823e826b 0x20ec1b7838f0722 0x1f6c280865685eb))) (q (q (w 0xffc4dd88150cce 0x6ac1c643159076 0x10041b788cd07d6 0x25c04a8667062a) (w 0x159c34c41ab85ea 0xa6411f82f58aca 0xc561c7839107d6 0xd461b2835910c5)) (q (w 0x198407084450a5a 0x113c419866286b3 0xb7407584590896 0x1de410988ed075a) (w 0x25404b836f060e 0xfac1c6834f0532 0xc541b782f506b2 0x6ac203840b081a))))) (q (q (q (q (w 0x12c09a83ff06de 0x56e0ad86c0826b 0x1a620d5c5690d81 0x1a7218ac5570aaa) (w 0x1a120d5c3150356 0x1040a243159056 0xeb40548572869f 0xc4c1f885310c22)) (q (w 0xdb6054808a86b3 0x72c225c0a90759 0x101c4a687790af2 0xf7c1898359080a) (w 0x23dc4d2838f0722 0xbba0e5c36f039a 0xc9c28d824b134e 0x188420786250656))) (q (q (w 0x181426e832f07c2 0x23b448e80ed0ed2 0x15cc2d585790afe 0x73447b81cb012a) (w 0x24aa197c9a506de 0x12c21acc207021e 0x43c4ab846f0316 0x13744a48609089b)) (q (w 0xc1418183e110be 0x12b631a836f039a 0x181426e821f0c49 0x87e0e6876308de) (w 0x18140f4894b09b9 0xbbc10f810f026e 0xcac19383310a36 0x87e31081cd081e)))) (q (q (q (w 0x2542bf88ed095a 0x146411044ad86de 0x3b40f386cf04aa 0x14ec2374221839a) (w 0x253a258c10f12ae 0x86c11a815900ce 0x19e258860509ba 0xa6c187822103d2)) (q (w 0x102c20680c1060e 0x73406d84ad12f6 0x176c2d588ed06de 0x163c00385a50ae6) (w 0x87a0acc0950aea 0x87e04a88ed06de 0x43c256c5391111 0x19a258c207040a))) (q (q (w 0x7a425883a705d6 0x87c06d80c10442 0xf6c1f887d30622 0x18641978159071a) (w 0x15cc2ed85ab11da 0x15d42c780070b4a 0x269402581cb012a 0x4d41b781cd11ee)) (q (w 0x3061d3835880cf 0x86c0f480eb0215 0x73430284dd0c4a 0xa6414d80c1089a) (w 0x10044a68559071a 0x18d40338405080e 0x72c04a88ed0af2 0x73447b89a50096))))))) (q (q (q (q (q (q (w 0x198a033c13506de 0x30628f854909fa 0x13f422784b312a1 0xcac05683ac8217) (w 0x23b400383070b3a 0x4d604a809706de 0x56615e804305d9 0xeb43f382e51389)) (q (w 0x14b43f686908397 0x1b0210dc6db048a 0x86c10fc5530aca 0x14b210dc3eb13b6) (w 0x19fa110c2450fda 0x10344d5432f8aca 0x19c10d83130096 0xe3c1c8804b07be))) (q (q (w 0x17bc2db421b86de 0xbc17789d5053e 0xcac19383ad0052 0xbc1d643278002) (w 0x16dc15e804313aa 0x419385ff0ef2 0xfc61f580cc86b3 0x86c203836f071e)) (q (w 0x1064185421b8096 0x15544ee83f507f6 0x72a20cc67f0d06 0x72e04285b70b86) (w 0x1136333885b0cad 0xdbc2bb828f0759 0x11344ed428f8032 0x72c147444d87fe)))) (q (q (q (w 0x6414d83590bfe 0x1f9432341cb86de 0xfac222889d068a 0x79433e81cb071a) (w 0x3841ff836f065e 0x1134206840b0cfe 0x196c07081e4851f 0x11162738452865f)) (q (w 0x10340e583ff065d 0x1384229432f8816 0x146e35184970b0a 0x102c04981cb065e) (w 0x1a1a197c299081a 0x1a340e580e103ca 0x103420583ff065e 0x72c2b2851a83cb))) (q (q (w 0x1a320e5c2990126 0x7940e5832f8aca 0x8820e5c40d0816 0x195c1b7838d07d6) (w 0x7942b2866083cb 0x12c147844d0396 0x19e20e5c21b00ce 0x101c1ff868311be)) (q (w 0xffc42d866683cb 0xe3210dc657080e 0x86c0f2422187e2 0x72e033804b0396) (w 0x1a0431c84a50f8d 0x1efc13584fd0a96 0x24520f2c5690a3e 0x86e3b684fd097e))))) (q (q (q (q (w 0x2334147c8930d85 0xcc619583310f8e 0x2a440443f1801a 0x6a44d88850889b) (w 0x160c00d8015028e 0xd642ff83070c66 0x9444b4844d081a 0x1a6a25fc29907e2)) (q (w 0x86e37a87110436 0x146e0ea89610899 0x50c16381ff0759 0x160c00d829d002a) (w 0xdbc304851b09ba 0x540a1455f881a 0x163648b85830036 0x145417ac2f50a59))) (q (q (w 0x17d42c6810f0abe 0xd642ff85d7060e 0x12fc1f8840d06de 0xc4c14c83eb07be) (w 0xfc61b7838f0722 0x12fe341810b0d01 0x157e00c82131255 0x1a722c7c01105e1)) (q (w 0xa422cfc1ab0b3e 0x207203dc0e900f6 0x90412f81f309ca 0x1ea2d2c699114a) (w 0xb44ea407b8482 0xeb22eac10d0b57 0x15d4055810d0b56 0x19c32a45ab8b66)))) (q (q (q (w 0x17cc08782c68bb7 0x16e42f485d50b1a 0xa7e181885f053e 0x21440a380eb00e5) (w 0x15fc30284dd03a6 0x147c00c82990b06 0x92447e40738aaa 0x1554039844d0cc6)) (q (w 0xdbc3f382bd0a3e 0x215c293407385ca 0xa3c03986bd0aa6 0xdbc1d3829f0fce) (w 0xf8400c829907fe 0x13643b8854a80e7 0x43c3e3846d094a 0x149e2a38784851f))) (q (q (w 0x3d40b2845909c2 0x7fc428814101d6 0xa3c30284dd03a6 0x15fc2c182990aaa) (w 0x6404285730b62 0x154c14740f58a3e 0x21443ae84588a8f 0x137422781d303fe)) (q (w 0x151c30286bd0bbb 0xa6402583ff01ea 0x214033857f0b06 0x641b783ad0156) (w 0x314034876c81eb 0x194412481a901a2 0x136402382030ed2 0x24c087846d13aa)))))) (q (q (q (q (q (w 0x1b0c30285dc818b 0x3d436080e1018a 0x15cc2bf85710b62 0xeb404280ab0b06) (w 0xc0c1ec83e100e6 0x19c02583ff06de 0xb1a039c0190532 0x43c00680c58536)) (q (w 0x140548917075a 0x186c30e85ab0bf2 0x12c1b78073081e 0xc2a039c01900ce) (w 0x2d207ac3fb07ea 0xf661eb864d01ba 0x246c020804701ea 0xeb4042857105be))) (q (q (w 0xc0419583270662 0xa6400c80730646 0xdbc1d183850a12 0x19c0e583f10126) (w 0x882039c5db0096 0x171a039c07306de 0x246431685c90352 0x74c0868109095e)) (q (w 0x94410282090dae 0x16bc06c82888663 0x137428c815f046e 0x6b40ff862f0c02) (w 0x17240a181a30352 0xcc44838011002e 0x1034128844d12d2 0x72c03983f106de)))) (q (q (q (w 0x1a6a039c04b00ce 0x1694085807b80f6 0x41c0d584bf0b3e 0xb942b985b113aa) (w 0x186c207829f057a 0x3661ff836f0b56 0x3020afc59f0d05 0xffc06c844d0492)) (q (w 0x24c0af81ab0032 0x1c14f89ae8183 0x43c16187e7122e 0x641b783a70182) (w 0x30608d867a800f 0x1ec27e84b31229 0x10402383d90182 0x137416f81ff13aa))) (q (q (w 0x103c18183e10ae2 0x15cc30d86050b62 0x21405585ab0b06 0xe1400383ad051e) (w 0x641ff836f0746 0x1e049815f0356 0x86a03dc1e50cf5 0x11c1ec807b01ea)) (q (w 0x15c416f891b0082 0xc9c1d6828f010a 0x1c19183010656 0xe8c1c281ab02be) (w 0x6404983ff06de 0x6940b38826800f 0x267c0e985b51062 0x84c47b82dd0baa))))) (q (q (q (q (w 0xdbc2d585f50abe 0x3142ff407b8032 0x1428d86090bf6 0x1034205836f00f6) (w 0x14241f88007074e 0xe341f580628183 0xdbc0af80070a3e 0xfc404980730a12)) (q (w 0x1e02580670396 0x19f4031c3110b1d 0x22d41e889ab120e 0x3161f5867f0cf6) (w 0x3144da87d105e9 0x24c03983ff075a 0x1034205806707e2 0xe341f5804b000e))) (q (q (w 0x2462062c36f0396 0x18e0ac89ab00c6 0x12bc26e81fd0dad 0xbd430386330a2a) (w 0x50c41885f50bf6 0x4400b85c9058e 0x59c2e540d98002 0x267c0e985b51062)) (q (w 0x17d447b82dd0baa 0x18c06c85ab1256 0xfac003840d0816 0x3141d3836f071a) (w 0x19c0e583f100e6 0x4dc0b840638096 0x8cc16382f10276 0xc442f185d10bf6)))) (q (q (q (w 0x9543048319062e 0x146c4d584b10212 0x140438917089a 0x19c1f8807300c6) (w 0xe34003840d0816 0x3141d3836f0396 0x241c1d640078096 0xdbc00380190182)) (q (w 0x1cc03381cb07e2 0x16ec48c40078096 0x43c48b87d700c7 0x19c02583f1000e) (w 0x6448c40078396 0xeb2060c06700e7 0xdbc06080ab00f6 0x100420281cb00ce))) (q (q (w 0x137203dc04b000e 0x17f430385e504b2 0x4f430b40c18bea 0x304163829b0b9a) (w 0x245c22683ad0212 0x1ec00280a9010e 0x101c20281cb06de 0x1ee02580070802)) (q (w 0x19c48b87d71231 0x1ec0e58019021e 0x30641d89ca80f7 0x31648b85bb0131) (w 0xe34060c3eb0181 0x1c203836f00f6 0x3041c7407b8096 0x1c203836f00f6)))))))) (q (q (q (q (q (q (q (w 0xa0c4cf407b8096 0x824187829b087a 0x2ac0868359075a 0xdbc2d585f500e6) (w 0x100420281cb00ce 0xe2c003807b0096 0x189c26e40738032 0xa6c30b40c18c0e)) (q (w 0x92c06085f5058e 0x2a4043844d075a 0x72c1b78073000a 0x1c2008407080a) (w 0x1372039c07b0096 0x214428e828b03fa 0x24fc06280c1903e 0x15642ff85970c12))) (q (q (w 0x1cc1c6843107de 0x1004202806706de 0x72c003840700f6 0x3042c640738096) (w 0x17fc1ac8609127e 0xe4421883ef0ab2 0x19c1b78073071e 0x100420384050396)) (q (w 0x1ce003807b0096 0xe441f7858d060d 0x245c3eb8063071e 0x10142008073021e) (w 0x12c1b781cb000e 0x3a4330400780ce 0x18e4af85ca8097 0x23b4033c1cd11ed)))) (q (q (q (w 0x71437c80e480e7 0x1264445407b8ade 0x6ec12f40c181f6 0x1152062c291052e) (w 0x3e422d40d981f2 0x9dc31540e58932 0x31411d81b28237 0x155c06f80c58e52)) (q (w 0x4f60d982948277 0x194a062c5570189 0x57e09d8159800e 0xa5c148825b0365) (w 0x1ff40d9864082e3 0x199a0b8c1710476 0x1bf417d415f82be 0x6ae13c889a834b))) (q (q (w 0x13940f981cb8eda 0x79628f88570a4e 0x1ca0afc15f0cb1 0x20cc08b407386de) (w 0x24ec0b38286822f 0x119408c41fd83d2 0x814103824f03ff 0x8c42e74213874e)) (q (w 0x18431b421b845e 0x126422d423387a2 0x84c12589cc846f 0x14043844d075a) (w 0x302002c099120e 0x24c1c681590532 0x2f2043c36f0dba 0x30632d809981c2))))) (q (q (q (q (w 0x1db427282790fb5 0x9e40cf421383ea 0x92e0e5852e833f 0x247a127c55304c9) (w 0x1212cc4fd04f2 0xc1c2ca85bf00e6 0x10141b7894d0bfe 0x93c32d40058802)) (q (w 0x1c32b80050536 0xe3400c829907fe 0x161b7815f071e 0x1064270849908a5) (w 0xe3414c80070cd2 0x16002836f010e 0x25fa043c0e10cc1 0x154c2978237045a))) (q (q (w 0x195c00281cd02b2 0xdbc1c682990a3e 0xffc46f40058cce 0x96e06e864482bf) (w 0x16333815f0009 0x57e2a981cb0de5 0x72e00283eb07fe 0x8da132c0c10cc1)) (q (w 0x1cfc147c29901f6 0x72c32a429f8126 0x6d40df81628397 0x113410e836c8587) (w 0x7b41c8801b0af2 0xdbc03381cd00e6 0x180c32b821d8b52 0xf6c202855907de)))) (q (q (q (w 0xffc46f81cb000a 0xffc2a9815a85bb 0x23b41c8415b85ba 0x3420783130c42) (w 0x87430a400d87b6 0xf6c00687d30c32 0xb740ad836f00ce 0x1a6a006c1cb000a)) (q (w 0x238c349415b91e6 0x210400241cb8e12 0x59c03a4005801a 0x2f432d400d82da) (w 0x7fe0ff84dc82db 0x9b6139826d02c5 0x199a0b8c0e902e1 0x34c4434005800a))) (q (q (w 0xb9600d888c85bb 0xbd6211842b0615 0x1db416184bb0995 0x14b4297831d047a) (w 0xb9438c43018a3e 0xb842b842e58722 0xe340428019061e 0xea401886dd086e)) (q (w 0xfa181c6cb06de 0x57a01fc11f00da 0x19542a9830105ea 0xc0c1f580070ca6) (w 0x266c47f406d800a 0x5e429a415f8e16 0x154c25081bf02ae 0x1841f586570236)))))) (q (q (q (q (q (w 0x1b2c01882390cb6 0xc0c036836f0752 0x198a08dc159000a 0x23b42ac86c902be) (w 0x196c08d80a905ca 0xc4181806d0472 0xdbc36583a9056a 0x1dcc33f406d800a)) (q (w 0x57e20e81e48237 0x14402c8629001d 0x79418082f48473 0x19cc1c780930aa6) (w 0x57a0f2c00706de 0x7941c780930aaa 0xea20afc06d06de 0x116422781e58c72))) (q (q (w 0xdbc1c6829901f2 0x13f43c280070cd2 0x24c0cf80bd0c72 0xe3c1d4841d01c2) (w 0x57c334867f0aaa 0x14036800706de 0x57c420866082bf 0x14401f415f80da)) (q (w 0x67e0368660807f 0x198a172c22d0e21 0x107415d83018a8a 0x2f432d851f0aaa) (w 0x1c04980870ca6 0x67c002836f0752 0xb94477406d80da 0xe441c7803107d6)))) (q (q (q (w 0x1436583a906de 0x57c1b7806d033e 0x124c2f340058cce 0x14e412b81fe80db) (w 0x5c205ec205040e 0x6cc0ab415f8ad2 0xf5c07d81f1093a 0x3c02c80b282e3)) (q (w 0x3843e48629033f 0xa5c0dd825c83e3 0x5c405d41bb9152 0x7fe490815882e3) (w 0x14241d1838502e1 0x28403d800f00a2 0x56406f81ff013a 0x46203dc6550cb2))) (q (q (w 0x17144274171830e 0x4417641ff8232 0x1df2172c29d0722 0x61c0ff4303853a) (w 0x150c4b2832d08ce 0xea4018800704a2 0x7fe00286cb06de 0x99418bc7b505e1)) (q (w 0x99604389ab0622 0xaf41d6802905d9 0x1dcc0f8868c8053 0xaf6136820a83e3) (w 0x564002840703e1 0x24c147839083e3 0x56414f81f0851f 0x67e3e4819e83e3))))) (q (q (q (q (w 0x227c116828901a6 0x1ec12881590c52 0xdbc147800503e2 0x75c1b341f182b2) (w 0x16642c0838d04ca 0x5642bb80ad053a 0xea415d80311072 0xdbc4a386cb010a)) (q (w 0x75e03d81f1000a 0x10b41eb82390171 0x14241d1838503ae 0x1a320ebc2df02b2) (w 0x3840cf411b8236 0xc408d85770106 0x10b416e843a833f 0xe4414e82e1033e))) (q (q (w 0x14241d1838503ae 0x7c4365836f0752 0x67e0ac829f02b2 0x46c3b980990d0d) (w 0x46e0cf81590133 0x221c06989df1365 0xe14042811b085a 0xea401885090746)) (q (w 0x5640f886cb06de 0x10ec19287468237 0x264216888701a6 0xe1408d86dd0722) (w 0xea401885090746 0x5640f886cb06de 0x66c4654099833e 0x76439887330b16)))) (q (q (q (w 0x196c32b800f00c2 0x27405086dd07d6 0x5640cf80990126 0xdbc0f883a9056a) (w 0x18144844099800a 0x7c40ff80988143 0xc5a03dc65500f6 0x24c09a80870622)) (q (w 0x1ec1b780290722 0xa6002840b080e 0xaec479815f0d35 0xa41c64099856a) (w 0x24c060402986de 0x4d60af81ca8237 0xdbc0afc11b0721 0x21c059419f8052))) (q (q (w 0x1841c881cb8126 0x101c1b7819f0d46 0x1c3298029000a 0xc4c20389aa8053) (w 0xa4002840d0816 0x8dc0a582bc833f 0x1b740e5829901ca 0x14014819f080e)) (q (w 0x52e04388868053 0x1c32980290cad 0x67e05089aa8053 0xdbc36588030721) (w 0x18a0ebc02900f6 0x23bc2bb823103a2 0x1dbc29882530a2e 0x20e4018831306de))))))) (q (q (q (q (q (q (w 0x1fd2031c2bb053a 0x17ec2ff80ad03a2 0x1a944c382c10b02 0x23bc09288e50462) (w 0x18c124820b010e 0xc421683130ede 0x4d20f8c36f0752 0x1840d24135885a)) (q (w 0x4d407486930e12 0xea415a81f10132 0x14003836f0d96 0x75c14c802900f6) (w 0x12642224099885a 0x18c00240e98a5a 0xa4365836f0752 0x1cec036406380f6))) (q (q (w 0x74407981ec826b 0x23bc2bb85b90462 0x1ec00380630ab2 0xa7436580310716) (w 0xdbc1d48005128e 0x10ec35e40638052 0x7c6028800e834b 0x37c04187cf0176)) (q (w 0xf5c031815b0aee 0xe1416f829d0576 0x2640eb85090746 0xdbc1d48031056a) (w 0x150a031c0290d96 0x23ba0adc9870f82 0xc4c2ff815b0462 0x8e61f6866082b7)))) (q (q (q (w 0x56e01882c102b5 0x82c14081250349 0x150c26a824903d6 0x254c192832d0a7a) (w 0xe2c41c823902b6 0x1a920adc0310626 0x1b433141a591e6 0x34c131406d834a)) (q (w 0x128417c83450876 0x98a0d2c9ab00c2 0x19640d283ed0096 0xa6403682c10cb6) (w 0x14d2025c2b50626 0x56c025406d8ffa 0xdbc36583a900c6 0x75c014807b000a))) (q (q (w 0x1b2a025c6570132 0xdbc1c780291006 0xa60ac807b0096 0x2f410285c50959) (w 0x7341b783a70576 0xc1c18882ea8097 0xb9405485830606 0x19c003804b075a)) (q (w 0x102c03d802906de 0xb1a025c005081a 0x14e42fd84dd08ca 0x2f410382050b86) (w 0x1d9a031c40d074e 0xe440f683130036 0xeb4054811b0133 0x102c206804b00c6))))) (q (q (q (q (w 0xdbc03381cd000e 0x2f6014807b000a 0x150a08dc1cd033d 0x26320adc76302e2) (w 0x6c42e5807702d2 0x1240ad825704aa 0x46c188831905e2 0x16b42c385bd01b6)) (q (w 0x15e42b985750b22 0x1c1c8809700e6 0xaec4a381ff039a 0xdbc03386eb000a) (w 0xa403d86cb0152 0xc0c2c180a080ef 0x251c15d8077053a 0xdbc03381cd000a))) (q (q (w 0x1ec36580a90dd6 0x95c39e40778052 0x5ac2c185790b96 0x7b4050c2170036) (w 0x57c1c5831311de 0x1bac36580a900ee 0xdbc03381cd017a 0x10b4014807b000a)) (q (w 0x1840e58098817b 0x1a8c03183ad0152 0x101c205840d0096 0xdbc03381cd000e) (w 0x2f4014807b000a 0xfb410e86028097 0x251c03b855907de 0xa403d800506de)))) (q (q (q (w 0x7ac18980a080c7 0x1de0e6839103da 0x1d60b7816900e9 0x35c03a800d03d1) (w 0x95c12a843b0b96 0x156439e83250666 0x16b437581cd07de 0x15cc2c3804d0296)) (q (w 0x24c04b80730af2 0x1b2c054806300ee 0x2f402586eb03fe 0x1c28483a3070a) (w 0x1ec002836f00ce 0x5b40a540078052 0x1034181800d810e 0xe8c1c284070816))) (q (q (w 0x24c1c680050a12 0x1c1c7809500ce 0x12e03d802906de 0x3604983850019) (w 0x236c00689d1086d 0x1cc2f8804b0dd6 0x1c1c6838f012e 0x19c0e685090746)) (q (w 0xa403d800506de 0x48c007400582b2 0x3616d8154800f 0x132a014c4b708e9) (w 0x126422a404b897a 0x18e0028664809b 0x63c3b687dd08a9 0x127403ac15302ae)))))) (q (q (w 0x7e203bc0fb00c2 0x3ec03a407b8426 0x1d402c81f080eb 0x76c07b81628133) (w 0x153a050c1f303f2 0x21a43c240a98982 0x18a424c8098817b 0x36e151845a8133)) (w 0x3208dc44f0099 0x77c368833d0586 0x3609288dd11e6 0x91c4a508ed))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,824251651749724292),(4,116560313360519),(6,8560329699376321978537),(15,14497128581),(16,66800826099900788803485832),(17,810742502202318997),(20,9076843046387410395302),(29,1035941177416278159),(31,108863396585607),(37,1153035867709112495),(38,15167987876),(43,7969916788280344584325),(49,136346421878869),(50,110510717608068),(51,391858251249393671),(54,140752253886638),(56,67102983902949884982067334),(57,15089828512194930057237),(58,127555496910984),(59,13490364585),(61,9445881505702208635028),(62,574467050008781183439279890568),(67,1319008),(76,1482921),(80,846776247426293908),(84,77078245480477032680243375),(94,1153061708849987756),(96,123706400735304),(98,140200685936800),(102,1802366),(108,127558516842665),(109,127557107785892),(113,1153027620231151761),(114,13154754729),(116,140752253911209),(122,15101305038),(127,292763115857453076),(133,17114652838),(139,727940178971584252433408524311),(141,15503532196),(145,1044962120431878255),(154,1040442027123482756),(157,17114341545),(158,9445602264933461205152),(187,1153061708312797356),(189,76775349870721431156162734),(194,30239925592079),(206,1044962119425343663),(213,140754602934447),(217,106115355779241),(221,1153027620096778400),(224,12953534641),(228,122060287959111),(229,9127591957),(242,69520614136170277178589236),(251,3136189716049103593478),(254,160950945671151469604966121478),(261,12752183462),(262,1108004270019092678),(268,33539064520742),(269,1819489987679658030),(271,17248010336),(272,69274937475140),(275,119859586490514),(281,123708548628649),(283,13154721956),(287,1153042464039673876),(290,140752253788333),(293,1153061709118423221),(295,140202632356036),(300,1148555359436914863),(301,1318928),(302,12953575596),(303,140200686117036),(304,1107991623487602860),(305,12953510048),(307,14497095816),(308,69825297276990),(310,12819292332),(311,8191336258459906752654),(314,135252212621487),(317,76774980764688875326275726),(319,1581239),(329,8523368657784785150088),(336,972894631594926281),(338,1040453574210543748),(350,12282331302),(353,12483698857),(358,74357719601440902302261449),(360,70125667499474967975755911),(378,17114587340),(384,1153061709118423142),(385,27203967239142594794635270),(387,224306412503116),(394,9445881505702946013238),(399,140751247286460),(400,16779059420),(404,572024229395554336),(407,141299458768950),(423,617050326775963686),(424,16846168273),(425,9445746394416597770400),(429,123709689569425),(431,9445746394416463552672),(446,14295834771),(447,135254628827351),(459,66801010733996155004666020),(464,972894627433259077),(473,122060287959238),(476,123709488226505),(477,999917328870719671),(478,127008023158985),(480,118211795779765),(484,1153058410315129045),(495,52232909922324),(525,8191282198221545406598),(543,9445746397716005191887),(545,9445746396616225054880),(546,16846225604),(547,9445746397715736633504),(549,391858252256043027),(552,8597155632980245651604),(571,1071984270166769830),(573,2089209),(580,74357498236005667501957255),(582,16712122599),(591,17181909193),(634,140202632470709),(636,136904768684247),(645,17181917245),(646,249),(648,16711852215),(658,1148553160883396798),(660,9076816018191838306482),(661,9482585828371627016340),(674,1153061709118496990),(677,1153061708313116862),(678,113260906021007),(680,17114800344),(684,1837521980522930254),(685,995412079304810661),(696,2804229396311381688324),(697,213856219611140),(698,216055242866692),(700,218254266122244),(701,414377898519330836),(702,213858904293420),(703,222652312633348),(704,3318039),(705,224851335888900),(706,135252212621460),(717,3252503),(720,3350807),(723,3318043),(724,3350811),(729,3219749),(730,3252517),(735,3252519),(736,17114652870),(739,216057927548972),(741,217707194990636),(743,222105241501740),(744,224854020571180),(745,167679415926828),(747,216060075294796),(748,220458121805900),(751,13490487460),(763,3252551),(767,222657145061452),(769,217709342736460),(770,27381252195),(777,3219805),(783,9445723872019407601833),(788,12148088979),(792,14295408774),(796,8486403092793753395252),(797,1153061707910537392),(798,1153061707842977961),(799,14647138180724011745284),(867,463922444504809545),(868,463924093772251215),(870,463922444504735766),(872,1071984270166614182),(873,1153061708313116883),(874,17181663445),(876,34088551882774),(877,17181958364),(879,17114521813),(880,17181892828),(882,119305065365576),(883,119305065463880),(884,140202498072764),(887,1153042462161223720),(893,17114259634),(895,977386677893398592),(896,127008023060627),(897,135255031472338),(898,572017632124526614),(899,968384434159108228),(902,17181958332),(903,572024229194113079),(905,31435023117832311015792677),(908,30240126828564),(909,140202229817542),(910,136904768684215),(911,3320765255823988736044),(913,140203773141181),(914,1153061707910086831),(916,140754602696880),(917,120960709206197),(918,140200484724914),(919,572008835561603134),(922,103366375415956),(923,8560262140434176327816),(924,105015844151461),(926,15053115172981817532478),(927,47834460618772),(928,123709555400902),(930,9445746397715736690893),(931,1967624014094070795037493210308614),(932,4685909891719199383574),(933,118209782366374),(934,972894631594893460),(935,118760745894033),(936,127558517137613),(937,571992890495336480),(938,571992890495352870),(939,32989040255012),(940,45633759518740),(941,572010484829143110),(943,572008834085085206),(944,38387195238940657437827113),(945,34088551882790),(946,1153061708850118878),(949,1044959364538605650),(950,12685058222),(954,9224412492627606724791),(955,122602056810528),(957,138001528119390),(959,571992890495377446),(960,69822679752751),(961,97311141625888),(963,114905475416096),(965,1107989974220128428),(966,103366375415972),(967,67623992074260),(968,32989040254996),(969,3837386668333064380454),(970,140200686035104),(971,69825297104947),(972,1153061708850118846),(973,38387896237737305700835372),(974,76774611343354311962173478),(975,1044959372659425413),(976,572010485164728352),(977,9076653868803640696852),(978,9371909852130196578344),(979,140749636509869),(980,1126003266640560196),(981,62871669684270893737582734),(982,14497161361),(983,864760955631550519),(984,999917878962200759),(985,292766963879641105),(987,79171347292193),(989,3136320334185749331972),(990,140203236270257),(992,38387490413869084560539692),(993,3837386689776091471910),(994,127008023060646),(997,140750441906336),(998,9445746394417134690464),(1002,127005875388591),(1004,1035937873579024425),(1006,124807187701924),(1007,124806717800596),(1008,1153035866769580192),(1009,127008023036070),(1010,3837283095438514528273),(1012,17181909208),(1013,140751448645808),(1015,127006345191605),(1016,824249999797502035),(1017,609136020865042665328319463561),(1019,14765490299),(1020,1148553157863260349),(1021,2040054),(1022,12953559214),(1023,1108016365787996358),(1027,69825498669118),(1029,53332421550148),(1030,572010485097603104),(1031,17114521790),(1032,140754602876991),(1033,1035937876733272169),(1035,140752253845691),(1036,288263915149049900),(1037,247725470047715335),(1040,118761685901510),(1041,69827176046639),(1042,69825296998447),(1043,2361444477154332344336),(1044,140204243271902),(1045,140754602934455),(1046,140202632470718),(1047,3837386676580274069545),(1049,468430992672219143),(1050,140754602877111),(1051,69825297080375),(1052,69825297129531),(1053,17248010304),(1054,108312969494662),(1057,1783486482179801134),(1058,1153035865427157103),(1059,69826370846779),(1060,319785261900906500),(1061,140754267054254),(1062,1107989974220161063),(1063,1837529677708247086),(1064,1819489987478298665),(1065,571992890025566240),(1066,9076843046387410460847),(1068,999917878962176183),(1070,314465183056012789434441646124),(1072,14765490363),(1074,14631444681),(1075,17181409467),(1077,1824027674583752780),(1078,1783495277937418316),(1079,121502545199136),(1080,70126220825214540153864254),(1081,74357498236003469619675302),(1082,981902929958609095),(1083,1040453574210543817),(1084,3837386668332997222436),(1085,140754602860749),(1086,3837359659931050475552),(1087,12027664488512367419431),(1088,463906499438460975),(1089,436900845800652817),(1090,727939573918184966781059522583),(1095,127558516908205),(1096,15571148964),(1097,1892548),(1098,2040028),(1100,549493036112338997),(1104,1040450275608510662),(1105,140754602811582),(1106,17114341549),(1108,140750441922748),(1109,1108004270019068111),(1110,11342610577),(1111,972894631594926228),(1112,436884902143926289),(1113,136904768757976),(1116,1153049061915893929),(1117,1153049061915762863),(1119,571992890830938160),(1120,571992890495352854),(1121,571992890495377430),(1122,1108007568822436055),(1123,121502545084448),(1124,127558852714697),(1126,2089180),(1127,15570985156),(1128,135252212498579),(1130,968378385771675814),(1131,140754200477909),(1132,8560262142083443753129),(1136,2039991),(1139,38386715538020300621275180),(1140,887308094182588581),(1141,8560307167632947478693),(1142,1842018980395655174),(1144,123709958054086),(1148,3006791),(1149,123709488275637),(1151,17114652862),(1152,1040455223880646871),(1154,140754200363221),(1157,1567303803656110161),(1158,4685909891720273322016),(1159,114905475432480),(1160,1121523865732415688),(1161,120959164989504),(1169,117110941851817),(1170,10256777048639016419346),(1171,8191327264454791561351),(1172,69826371084375),(1174,53332622811168),(1175,119311306784854),(1176,30829305680793252013326340),(1177,191870819483724),(1178,3431499767861364768844),(1179,1071984268623061157),(1184,3837359664329499680836),(1185,999917878961954963),(1186,17181671603),(1194,459421593857802316),(1195,463904850171043881),(1196,3837386668332997222408),(1197,3837386685927331012676),(1198,1044959370444898472),(1201,423386199232012307),(1202,572008833883758630),(1203,1328595429071634469),(1204,38387232159450402621153321),(1205,1842007985816510510),(1206,240188478282967622498522669102),(1207,4685936917166730846270),(1208,38387232159441056772317225),(1209,123709488275639),(1211,31435871762645741338026025),(1212,1004372540053184550),(1214,1035941177416278183),(1216,549493036112338963),(1217,436895898468458528),(1218,30829748429675369062522886),(1219,1819524072808636460),(1221,2576009637333004807194080471728132),(1223,554003234286264358),(1224,3837283095438648746001),(1226,468430991934283783),(1227,19647332235249081842548777),(1228,25994192765705135744663556),(1230,14647097629632178044934),(1233,1837537925454864445),(1234,382836208453361669),(1242,12685058112),(1248,990895280638247006),(1252,572024230267854903),(1253,17181671550),(1259,3837197513300155637768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609681,get4 s2609681 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609681 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae176802b08d9 0x1122098c18f0261 0xd84267414b86ca 0x48e15a812282b3) (w 0xaf407c81bd0299 0x8c4079414d80ba 0x16220adc1eb03da 0xd14175415f8b66)) (q (w 0x1a9c373844682d3 0x1a9c373835e82db 0x104c185416f8d7e 0x97409e417186a6) (w 0x37c0dd82430476 0x1afc070816c827b 0x5b40b7817082db 0x1afc07086a70dce))) (q (q (w 0x77c014816282db 0x1414136821509de 0x5c61b2830a82df 0x67e19083510c3d) (w 0x4620d2c16b1031 0x3c44c541b192ce 0x6ee1a687e481e3 0x9720dec8a504bd)) (q (w 0x90414882970f4e 0x76e2b0849e83af 0x18a0f8c4b50989 0x90c18f40638a1a) (w 0x115401388e90566 0x7ce227848708a6 0x75a0fcc12b001d 0x63c23b41d781be)))) (q (q (q (w 0x84e286866483ff 0xaca10bc7bd0c75 0x75a10ec103063e 0x90c12e41d78ace) (w 0xc2c1aa84ce8473 0x114c29081c10546 0x113c297886704cb 0x18c0f181f308fa)) (q (w 0x12dc263428f870a 0x11f4263429f8ffa 0xb0643381c0857b 0x1ff40e084b70579) (w 0x4f4031828f0476 0xaf60d98154851f 0x14bc43384e704c9 0xa3e147866284cb))) (q (q (w 0x1aa216dc1c1053d 0x1c9210bc21704ca 0x14bc11d87fd0382 0xb76361851f08fa) (w 0x1154229821d0cf9 0x11f41c2844f04ca 0xb6a170c28f00c6 0x18c23e82e10476)) (q (w 0x46e07d811a85b7 0x1a04120847d04c9 0xa3c03182db0d4a 0x85e23e8216851f) (w 0x115422982410439 0x11f4409844f03e6 0x8760e2829e83e7 0xa3c16f813d03e5))))) (q (q (q (q (w 0x159c1098063070a 0x14bc203877a80c7 0x5b606f816d0522 0x5b436281bd1151) (w 0x19ba0b6c5670a1a 0x1423e813d04ca 0x5b400284810ace 0x664263416d80c6)) (q (w 0x6cc03087fd057a 0x5b411d86530cb6 0x84c002848108fa 0x1daa0b6c56700c6) (w 0x14d429783eb09ce 0x84c23f80048367 0x992031c06302da 0xda43f5416d892e))) (q (q (w 0x7ce0b686a8837b 0x1484109c4b50615 0x5cc18f852f098e 0x11544ae845302f2) (w 0x4cc240869b089e 0x18c32c426588fa 0xa3e151845280c7 0xc2c25b83550989)) (q (w 0x14bc433852102c6 0x131c17981fe857b 0xaf43b684b7098a 0x113c44784530546) (w 0x121424086930d36 0x1dc33641ff88fa 0xaf60ba84c680ef 0x131a166c4b50599)))) (q (q (q (w 0x1c320ccc199031e 0xf5432d42db8aa6 0x25740b9845485c3 0xb96083812282e7) (w 0x148c17cc85502c5 0x121c448431189ce 0xc662bf821a862f 0x2572191c25112ad)) (q (w 0x198a193c52d09ce 0x7a2198c25112ae 0x9244ab433381e2 0xd4e0e7871e86a3) (w 0xe0a1acc223048d 0x1dd4115809107d2 0x10c0a2409183be 0xd7e1df87b08457))) (q (q (w 0x6f206dc49701b5 0x141442a41bd8aca 0xb3624782cc86cf 0x25621b6c42909e9) (w 0x140c43943838902 0xeb620b8900874f 0x1e4a1e8c4951221 0x70c03e43d98226)) (q (w 0x36248800c80fb 0x14b20ffc1ff04c9 0x158c1e484df07f2 0xeb61e183ac8793) (w 0x123203ec35d00f9 0x13841e843db89ee 0x1eb432743d18ff6 0x76c1c283d087c3)))))) (q (q (q (q (q (w 0xfa608387c283b7 0x852026c0fb0099 0x19921f8c4df09d6 0x111429941db83b6) (w 0x12ba200c3eb0532 0x12dc3b6440591f2 0xacc1b2831f098a 0x113c18b84530206)) (q (w 0x15c218fc565090e 0x9e4054430f861e 0x35444140a98856 0x2863b680a084f3) (w 0xdbc39f8401071d 0x10060ed800508fa 0x102e33984810d79 0x103632984810cc5))) (q (q (w 0x103e33b84810d85 0x7dc209c2810f1d 0xcb421d853d0a86 0xeac3ad8031064a) (w 0x150a192c36f080e 0x101c3ad896505ca 0x2704196879a85cb 0x18c1b784070eb6)) (q (w 0xc2a20cc5330a2a 0xa3e22782cd051e 0x137c29082cd0615 0xbcc18d82b2859b) (w 0x107612882e485e7 0x11f40b9863b0ccd 0x5ce22781db000a 0x223c3b683110f51)))) (q (q (q (w 0xd9c28284530532 0x154c0b94445889e 0x137c01441738cce 0x1db41f581990a5a) (w 0x114c14c81b3071a 0x12143514199889e 0x11362a98666888f 0x11f41b781730332)) (q (w 0xc3a232c1db000a 0xea421b80850062 0xa6412783ff0756 0xfac1c7838d0032) (w 0x102c20782df119a 0x141b784651026 0xa3c223430f83b6 0x106426f85210ce6))) (q (q (w 0x11740b281790f52 0xa641c683eb062e 0x1423e844f08a6 0x5e60ed830f06de) (w 0x1423e841d0cad 0x19840ed806306de 0x5e44ae8445061e 0x76c002847d089e)) (q (w 0x13bc107417986de 0x5e4206428f89c2 0xc2a0bcc1db000a 0x13141fa83fb0972) (w 0x204c2078369119a 0x84a187c56508fa 0xb34262832107ea 0x114c18f82a306d2))))) (q (q (q (q (w 0xe14187844f02e6 0x15940ed800508fa 0x23ac18b417382f2 0x89406742cd889e) (w 0x58c1a0824901a6 0x130c1a18287051a 0x13140d081750326 0xb344098369037a)) (q (w 0x8b429b856508fa 0xda445d81bc819f 0x33c0cc876d1026 0x5e42b281730366) (w 0x14031847d06de 0xb4c00740cf83b6 0x9c416184c682e7 0x5e62a988ff0966))) (q (q (w 0x1423e812502dd 0x854124854282df 0x11e423b84ef094a 0x101c282875b056a) (w 0x19e420e867e8327 0x18144d188988333 0x734039838d03d2 0xdbc39f816f0d22)) (q (w 0x21241d541b388ba 0x6f6203841d0eb6 0x1cfc04a80970cc2 0x364031836f0366) (w 0x114c14c831701d6 0x11f4067844f02f2 0x6620d9c1db000a 0x5e40d9868302de)))) (q (q (q (w 0x113c06c806306de 0x76c002847d019e 0x42c0a4863c81b3 0x320a4c3170aa6) (w 0xda40f84135826a 0xfd41fd82b30616 0x3f406c8565033e 0xe14227831708a6)) (q (w 0x18c13e800508fa 0x88206cc0cf03b6 0x11f41b784530532 0x199a0b7c1db000a) (w 0x5be0b784ef0df6 0x1a4436480730ab1 0xe341f588cd0d86 0x1ce06c836f0e7e))) (q (q (w 0x7a404a80970631 0x73438c80671102 0x5e61b786c30d22 0x1c3411687570cad) (w 0x8dc07581790aa6 0x36406780730532 0x1ce0b7866100c6 0xa340d08787099d)) (q (w 0x1ce039865482df 0xe3c1c882e30e8d 0xc941d5803103ee 0x141b784070eb6) (w 0x8da0bcc1db00c6 0x8b414c81ef01d6 0x33c1b784010722 0x1a8c03081ca8333))))))) (q (q (q (q (q (q (w 0x7ec0bc86bd08fe 0x6ce0ed80cf000a 0x150c22f81871261 0x1d7c01882510efe) (w 0xdbc203875b02f2 0x18c0678133000a 0xc640fe417983b6 0x1dfc0e680670226)) (q (w 0x5e435e868d04a2 0x66404a80970366 0x364067813306de 0x19e32a806300e6) (w 0x24c331847f0181 0x33c0ed80050332 0x8ca039c06701b2 0x13140cf80f5067a))) (q (q (w 0x1a0423f867d06d2 0x364033856500e6 0x18c13e800508fa 0x33a031c0cf03b6) (w 0x58a031c0630132 0xc2a033c76d102e 0x10ea039c3f707fa 0x68c42940c1921a)) (q (w 0x3660c88162819f 0x5e622780fd0f3d 0x92425286d10429 0x64c26982690a7a) (w 0x22a0c8c505080e 0x73c0f5419383a2 0x7bc0b3828c8333 0x9a4172419f8462)))) (q (q (q (w 0xcc1d741a3880e 0x1dfa019c0ab040e 0x51a0d9c8c3110a 0xab418541cb835a) (w 0x7460928190839f 0xcb442141db8922 0x7be1d787050c7e 0x1c141d5818b04d1)) (q (w 0x9440d141ef83de 0x7de290832083e3 0x74632b81d10cc1 0xa34144824d10a1) (w 0x7a407685ca83fb 0x172c2df81b2840f 0x15cc2c9809a8367 0x8861bb89628137))) (q (q (w 0x1d6a119c4db03d1 0x9a42a181070246 0x48e12884070eaa 0x42612b81090ec5) (w 0x5c211bc0ab1035 0xfe422484430daa 0x5c607085650796 0x26a156c5d1109d)) (q (w 0x7343c881e9002e 0xb4e07583168587 0x1972171c1710cc1 0xb8e17182e580c6) (w 0xa9c24b88cf0e99 0xfdc1bd8398861f 0x1ba4391854a863f 0x21ec18580730846))))) (q (q (q (q (w 0x1b6a192c26b1146 0x21ec451830b07ee 0xd544ad8692867b 0x5d42658299068a) (w 0x11f43c88093073a 0x1c3436982bd045a 0xfdc0b1830b0972 0x6ac19e852d04e2)) (q (w 0x147c192869b05ea 0xfdc185427190f6 0x1a1413b833c857b 0xbd2138c271064a) (w 0x9c428f854510f6 0xb3624382cc84ef 0x26421a1c47f03e5 0xda60718651069a))) (q (q (w 0x4041b7c39708b1 0x13433b836904ba 0x14bc15d84e709d6 0x9041a181f30a6a) (w 0xff4109404d8d06 0x14d416084c707ee 0x90402686c3090e 0x1fe2026c3250d06)) (q (w 0x132a0f9c24304be 0x97e19a825d82ea 0x14b40748521039d 0xe7c049823e81d3) (w 0x1164011839e847f 0x1ff40e0804a8047 0x97c3b2404b8476 0x5de25c850102ee)))) (q (q (q (w 0xa820d5c42b0355 0x6841a7423b879a 0x19e122806684bf 0x9a2122c1b70ff9) (w 0x1f0c36686c70402 0x5840dc87aa8403 0x72e02381ca8543 0x147c2a283250d35)) (q (w 0x147c17a824a8687 0x20ac32b424b90f6 0x1cc333842b0cce 0x147c0d5884a869f) (w 0xcb420282c68357 0x80c3ad8467030e 0x2ac13485430f2e 0x2ae203874904a2))) (q (q (w 0x1aa402582bb02d1 0x103c14c82a7039e 0x90416680230d86 0x139c27485210486) (w 0x244c466852d0a6a 0x11642708548858f 0x7a44ab80eb0492 0x1c3411681cd0686)) (q (w 0x147c2a28271072a 0xc9418a434387fe 0xd0e1ff8343062b 0xda633d83250d05) (w 0x7cc34989770d35 0x7a4075845909c2 0xbd4127822d039a 0xc9418581770d0a)))))) (q (q (q (q (q (w 0xd0c1668271072a 0x199c1fe83f70e1a 0x1a720bbc369058e 0x1360f1824b009a) (w 0x121416e82cd042d 0x1340bb82650902 0x88412a8332809b 0x3420bbc1cd046e)) (q (w 0xce419a843b01a6 0x1f0a10bc04b068a 0x1a1434d8693109a 0xa9c0e78177042e) (w 0x25140f1823f059a 0x8b429084e909be 0x14542a082490a6a 0x5de02684070a5a))) (q (q (w 0x132c33e863902d1 0x8c0e084970532 0x90412182cd064e 0x148c27484e70a6a) (w 0x26d433d40238a5a 0x14f425281770046 0x101c29685350a2a 0x1f843fe4023809a)) (q (w 0xb04265416981a6 0x14bc28a853d094a 0x5a6203816902ef 0x1fe03f817d0f55) (w 0x91c1ac82250191 0x3260f1807f0386 0x14540b188450a79 0xa84064852f10ce)))) (q (q (q (w 0x5a432c40c980d6 0x5dc025830a82d3 0xd1432c83fd07ee 0x101c01183eb086e) (w 0x9044ae4023809a 0x14b429a84e70486 0x10dc1a281688097 0x12c1f584070872)) (q (w 0x134011847d03fe 0x41c1f840238ca6 0x1c3c3e182490cd6 0x1e9433a866f0a82) (w 0x204c28a83a30dde 0x1b1c09b82328097 0x684040404d8f86 0x10cc14680dd00d6))) (q (q (w 0x19441a28041009a 0xaec0dd82eb05da 0x132a026c6c30d52 0x10ec14683450342) (w 0xce419a80d0826f 0x5a412e824682d3 0x924252813701a6 0x13420385410a7a)) (q (w 0xa9c0e788130096 0x78c166823f0532 0x145427488cd04fa 0x8b429685210a46) (w 0x19a025c6550a6a 0x101c387865704ea 0x137c28a89cb0096 0xd44451404b8a5a))))) (q (q (q (q (w 0x199c0398663069e 0x12c0f182cd0ca6 0x1343868666809b 0x1cc0648644809b) (w 0x10e41a280d301aa 0x9f40268407086e 0x13602583fd07d6 0x199c32a81ab00e5)) (q (w 0x1fa033c04d0096 0x1db4037835d0372 0x35432a80730c8a 0xff41f587a101a6) (w 0x404150816280df 0x19141b7835d00d6 0x34c06a865500e6 0x219c27384eb0f42))) (q (q (w 0x134033806f0a5e 0x8c02583eb07fa 0xf341cc40238cc2 0x2942c2404b854e) (w 0x19e49983f2809b 0x302034c0690541 0x159c32c406f880e 0x12ba03fc42d0046)) (q (w 0x9a4064c53d0316 0x17fc319813789a6 0x5de203866682d3 0xaec26b8117075d) (w 0x125c46741178d8e 0x10e41f5804b02fb 0x154c01141ab854e 0x275c14641b9885a)))) (q (q (q (w 0x194c333879b0352 0xf741d486c705d2 0x18c1a3893506ea 0x10ec03f8439125a) (w 0x6e40bb81b90cb6 0x70e203844c8373 0x10b401181b90356 0xddc02185728357)) (q (w 0x18441d482ef002a 0x19c1f982b71282 0x20c0fc81908373 0x114c0de86570562) (w 0x121c22783a5083a 0xaec333866303de 0xbac17880450107 0x18c21b81b90626))) (q (q (w 0x8c2a9865300fe 0xb4c0a34191885a 0x6e615d82e90cc6 0x4dc38788330159) (w 0xebc26984d706ee 0x20e442881b90752 0x17642ce86330cce 0x6441a3834b0bfe)) (q (w 0x8c2a9865300fe 0x3bc0a340ad885a 0x15043cd80450506 0xea418286670106) (w 0x199c28b83750d8e 0x194c03f81ab015a 0x196c21680230aa6 0x14c03e830a808b)))))))) (q (q (q (q (q (q (q (w 0x3c08286450476 0x114c05280a309da 0x125c2ef830f063e 0x11415383cd06fa) (w 0x11603f81ab01aa 0x11421681c30045 0x198c464865a8047 0x11f43298481090a)) (q (w 0x159c09e40238046 0xc9203ec023008b 0x66c3fe407f8ace 0x2060408297052a) (w 0x18c03385170f5d 0x150c0c381b28107 0xb0c3bf82510462 0xdd40b440ad9072))) (q (q (w 0x16f4309890a81df 0x45e363811706ea 0x1f0c36381070fe1 0x4f634281db0d36) (w 0x22e20a3c8ad0c89 0x20c33341698ace 0xd1c496807d119a 0x64621c83eb0876)) (q (w 0x2b20cdc07d0cb1 0x73401982210402 0x71c2a984cc8067 0x1914333835d0972) (w 0x2b624c80cd00e6 0xcc0d1826903c9 0x66c06a80ad04a2 0x4cc03184990132)))) (q (q (q (w 0xce0c882df0046 0x198c02e848b00e9 0x1a0203ac6450caa 0x244a066c679001a) (w 0x34361413d827a 0x1e0c264400d8d22 0x24a43cd84a50462 0x19c1ee813d001a)) (q (w 0xfac0b480cd119a 0x24b41a28347022e 0x18c1d1843b0872 0x26424c82df0266) (w 0x5341f48662801b 0x10b432b864503a2 0x66c06a80ad0932 0x360198023001a))) (q (q (w 0x534051809f000d 0x35432b8645028e 0x1bfc15388d8800f 0xce24c81690d26) (w 0xf34030849d05fd 0x2ac3544067854e 0x19c0318033119a 0x19c32d40ad8046)) (q (w 0x336011843b068a 0x196c1e6806104cd 0xc7c1ab830a822f 0xa9c1e6806706c6) (w 0x35409ec65b0c8a 0x8c06681170cb2 0x11433d400d801a 0x231c07440cd8132))))) (q (q (q (q (w 0x5a42638345066e 0x3a624c8567038a 0x45e33e89230d25 0x4ee491813b0d05) (w 0x9dc1ac839501c9 0x20ec34e833d0e1a 0x78c20380231226 0xfac116816e81cb)) (q (w 0x147c46685530a5e 0x3a40728667028f 0x3420380230932 0x3340a3868281d3) (w 0xfa066c4990132 0x2a4158800f05b2 0x284272852b04b2 0x18a428f81f500f6))) (q (q (w 0x19ec34e80fb014a 0x8c07480cc807f 0xc5203dc00d080e 0x51a050c3ff0aa6) (w 0xddc22540a98932 0xaec4ca809b019b 0x1fe03f80e481d3 0x1242c480cd0ae9)) (q (w 0x1fe03f800c819b 0x3a4024815f02b5 0x265417582ef002a 0xc02024c1cd0576) (w 0x354024851f0aa6 0x8c099806300fe 0x3403d843307fe 0xbbc00a80cc8093)))) (q (q (q (w 0x1d415d899505d6 0x12409d803f01aa 0xffc01181330746 0x1ec21982df080e) (w 0x342038667001a 0x54050800c802b 0x5403d8023000e 0x1e00684070cce)) (q (w 0x45c09d80770cf5 0x101c011813300fe 0x8a00ac007001a 0x12600a803f8152) (w 0x1c03ac13d0045 0x199c00a804901aa 0x7aa003c00d080e 0xc7c185400d86a6))) (q (q (w 0xcc153835506c2 0x18c03e86ff0d26 0x56003847f0046 0xdf4153817305f5) (w 0xce0bc83cd00c2 0x20a024c1490045 0x101c49684390182 0x1a6c34280490d3a)) (q (w 0xfc00ac01500fa 0x19c0568686807f 0x10ec21c834507d6 0x1c23f81770046) (w 0xb9c3974049807e 0x101c05582510876 0x199a03bc68f0d86 0x1c23e81cd0246)))))) (q (q (q (q (q (w 0xb9c07783a880f7 0x101c037843b125a 0xcc03d86910d0e 0x1c23e802300ee) (w 0xce024803f002a 0x19e434181f10d01 0x54003847d0066 0x8a00ac049007e)) (q (w 0x1a4a00ac0150132 0x1c011847f008a 0x8c022869a8067 0xc7c1aa830a807f) (w 0xa9c1e680670476 0x116153845309da 0x1c23e803f0066 0x87414b40338046))) (q (q (w 0x11f432c81c50ace 0x8c003801501a6 0x11fc03a40338066 0x1c00a80d50cc6) (w 0x7c434140158066 0x11f4011814900f6 0x540198657000e 0x5601180150236)) (q (w 0x198a019c1790269 0x196c003803f88fe 0x8c003847d008a 0x11f401183a30066) (w 0x5c43308015000e 0x56042809a800f 0x82a011c5d3035d 0xe043f9403392fa)))) (q (q (q (w 0x12624a84f8808b 0xe3a033c4b50ffd 0x130c49b406f8eb2 0x1d60b0830906c2) (w 0x4b2009c0130281 0x1de23a8473007a 0x14d203dc3f503ed 0xf4085407d8486)) (q (w 0x18c344403d8b82 0x1434b407f8d16 0x2660ef81c08107 0x26e184831b02f5) (w 0x28603180070d59 0x2662024c3c70091 0x25e0e68095012e 0x11ba054c0951339))) (q (q (w 0xe3a055c115057e 0x32a056c09506e6 0x3061d9841b067e 0x11a2065c255108d) (w 0x1d02066c46b10fe 0x28c1ce40e58786 0x154027800e8147 0x15606a87b2809f)) (q (w 0x19a074c4e308a1 0xcec0e7406785aa 0xde415283b707ca 0xd041d840ef8a06) (w 0x1fa208bc50308e6 0x1044462411b8ad6 0x4d621081ce8247 0x46a051c2a90145))))) (q (q (q (q (w 0x10c4145411b87a6 0x52c185413b8a86 0x4d209ec7cd01ea 0x15b43f44135884e) (w 0x6dc3fe82c08283 0xed41f384f2828f 0x3bc1ce408d811a 0x140c1bc808d0736)) (q (w 0x140c033408d889e 0x3be0e7889280cf 0x51a005c00b0119 0xfac3bb408d8ace) (w 0x52602d8064828f 0x12e421284ff1051 0x19e24380668297 0xbaa064c0c90a81))) (q (q (w 0x10241a3853d065a 0xbc401682c8829b 0xd1c21b415f85d6 0xb5c45041618812) (w 0x5be28388d082d3 0xa2a0b8c5030769 0x22c20b9c987104a 0x5d406c417784a2)) (q (w 0x88c39a40d98446 0x1fba047c08f0fde 0x141404784f30452 0x58a047c1d9089e) (w 0x113c047888f033a 0xc44048408f83b2 0x14143ea876d02c6 0x113c447826d03b2)))) (q (q (q (w 0x5d6227888e8123 0x13cc1bd81cf08a5 0x76423882150452 0x113c1b3888f02c6) (w 0x5e625a85050122 0x114a0bdc79f001d 0x11e4095817b107a 0x244047844f02f2)) (q (w 0x40c0bd41798a0a 0x113c23a812b001e 0x5e42828091011e 0x141416b84888123) (w 0x3c15782128257 0x115c081800e82f3 0x5d40b1852902f2 0x141423c84730252))) (q (q (w 0x244095808f03b2 0x14a417c4129889e 0x40c22b82af0616 0x7642828175001e) (w 0xb54227812b011e 0x23e24380910252 0xbfa048c1df0e71 0x156c18b412986c2)) (q (w 0x13543aa41759126 0x5ee24b845482f3 0x5b20c8c12306b5 0x159c036416d8ace) (w 0x45e16a811680db 0x132423a818f00ed 0xfe01f865a831f 0x260a0cdc95509b9))))))) (q (q (q (q (q (q (w 0x18c34b419d8696 0xbcc0c741ab8d2a 0x140c239810301f6 0x121c4498317089e) (w 0x18c00386ae831f 0x6ce0d68752835f 0x21da0bcc1790a7d 0x121c03b41b9878a)) (q (w 0xdc41b9830280ef 0x23c20dec393071e 0x1f120e0c2d5082a 0x7244b841c3820e) (w 0xcfc01d41c98902 0x73e3ca86548077 0x13f4259844f00ed 0xa5404c820e80ef))) (q (q (w 0x74647f86b68133 0x5e20ecc32b08d1 0x223a0bcc251021e 0x1d120edc44f090e) (w 0x23c32a41e58aca 0x5061708140811f 0x6320f7c0630d59 0x614254811307b2)) (q (w 0x1e040c641f184ae 0x95c0c284a90226 0x13fc20f88c48227 0x1aec03186b2830b) (w 0x7de172865e831b 0x7e635b80630d5d 0x1ad2026c04d0ca9 0x86c0fe41ff8142)))) (q (q (q (w 0x18c35a41fd819e 0x105c0c884408403 0x83e031865e8323 0x7b404bc02f012d) (w 0x73412888c30efe 0x81404b82028427 0x41c1d34097839a 0x80435642158efe)) (q (w 0x85e0e689968403 0x131c19b807307a1 0x125444a808d099e 0x8760a082df0ada) (w 0x88616583c51041 0x88e14a82450521 0x2f20f2c36503c9 0x21d441040bd8852))) (q (q (w 0x1952112c37f0616 0x67c00641dd83ba 0x36144828d0302 0x195203ec56700f9) (w 0x7d432a40f781ee 0x29605286548303 0x1952053c1e3014d 0x8f432a409d813a)) (q (w 0x3ee07d865483eb 0x1952080c1010ca9 0x78c08241038206 0x8a63c68654820b) (w 0x1952119c5850ca9 0x1db432a42378782 0x8f613a86548477 0x195211fc7dd0ca9))))) (q (q (q (q (w 0xdb432a42418fbe 0x91647d86548487 0x22123c72b0ca9 0x63c32a400983c6) (w 0x75e0eb8654831f 0x1ada0edc1db0ca9 0x97c059407780ee 0x95407841e3852a)) (q (w 0x92e272818081e3 0x159c11182390f95 0x3a4125850e8447 0x3a605288d7120a) (w 0x12541e8892f0a25 0x8e62b0849f0ac2 0x3663cc80d9098d 0x1da11cc2390d71))) (q (q (w 0x1d8a03bc6710902 0x1aea0c5c1870316 0x24c0f140c5818a 0x1dc35b8791021e) (w 0xa440db87bd045a 0x9ac0fd855d052a 0x31435d82390ce2 0xb6a03bc6bb039e)) (q (w 0x75405740c5845a 0x20bc3aa82090062 0xab42cd810f0902 0x1da018c2510b96) (w 0x26203bc0df0a6e 0x9ac03b868b0a02 0x1de34b855d01be 0xbfa04cc2a702f9)))) (q (q (q (w 0xc7415e406580ca 0x125c03283550096 0xf3404c837d0146 0xb42c1404b854e) (w 0x1961178198805b 0xc8437084e90e05 0xf1411240998aca 0x5f60b387568147)) (q (w 0x2162047c08f031d 0xdcc4c0418f8786 0x13442fa80cc8333 0x336423853f0b8e) (w 0x5fe411817f131d 0x1b6209ec0e10279 0x6f20dbc763005e 0x141c11941cf8152))) (q (q (w 0x37e06f822283c7 0xb8a112c4850455 0x44016422b885a 0x194a008c2f105d6) (w 0x55c329402d81f6 0x55e3f187d881f7 0x60604e81dd0301 0x25da028c0510ca5)) (q (w 0x12c34341dd8906 0x93e24d86528467 0x3a0a9c1530ca5 0x6a42e842598e02) (w 0x25ac144828d049a 0x5c00a40cf819e 0x1a2c003807e802b 0x25c0db81bc802f)))))) (q (q (q (q (q (w 0x9762508652849b 0x5fa05ec4ff0179 0x141c0c8417f8306 0x3662a980d88307) (w 0x194a0c8c1bf0ca5 0x71432940f781ee 0x7162518652837f 0x194a12fc4990ca5)) (q (w 0x124c32942658916 0x71e0e3865284cf 0x194a0dac1b50ca5 0x184329405d80ba) (w 0x16602c865280c3 0x194a08ec11d0ca5 0x484329411f823e 0x49e09386528243))) (q (q (w 0x194a092c1250ca5 0x3f432940f981f2 0x53e0a7865281fb 0x194a0aac1550ca5) (w 0x4cc096415182a2 0x4be099812e825b 0xbea082c1330209 0x1a52099c3c500c2)) (q (w 0x4b2135c6930096 0xf4c459412d832a 0x208c0114195849e 0xe8c11581fe8047) (w 0x1640b7800e83ff 0xf6c10e869a82df 0x6440da816284e3 0x16c400180f284eb)))) (q (q (q (w 0x8c42c0857d015e 0x7ac0f6821b045e 0x80c04b8205022a 0x22ac0194115839a) (w 0xce2838379041a 0x1af20f6c05d0175 0x3f43cf41c38386 0x34207ec265089e)) (q (w 0x412101c3b30076 0x77c13a407580ea 0x4a20efc74b02aa 0xb2094c2a3092e) (w 0x722102c0eb0426 0x93c28941c992f2 0x4940b742758ac2 0x3ec098815282df))) (q (q (w 0x84404881548263 0xf3c0f740918416 0x13ec02641ef84ea 0x1932026c3a30402) (w 0x2dc06980dd0366 0x18c35683cf014a 0x87434c804d0d1a 0x13623d86c103de)) (q (w 0x6ce1ed83230d79 0x6cc34685110401 0x7bc23d86c1009a 0x1361d1821d0d32) (w 0x13602680a10d7d 0x286092826502a9 0x6600d80190e31 0x6e2ae81bf0e51))))) (q (q (q (q (w 0x7ca048c09102a5 0x54e16d865909fe 0xd40b180f701f5 0x5b40ba40f7823e) (w 0x234243829f0a6a 0x47e02586a8811b 0xa613281210051 0x4860a580f51199)) (q (w 0x10fa0a5c1ad0705 0xb422d4155882a 0x3dc0a7416d84be 0x53e07c845481ef) (w 0x1460288059001d 0x20c34a41b383c2 0x6fe02686b48107 0x7860e688810229))) (q (q (w 0x7be04a838b0021 0x1cb41ff886f1289 0xa220f9c553105a 0x147c0f982490a16) (w 0x7ce0fb86570aa6 0x8062a988350cad 0x8041eb81ed0c95 0x7cc06a80d30a12)) (q (w 0x25a0f6c03f000a 0xb6c11687911022 0x7b40fb80050aa6 0x7b412181f683db) (w 0x20a0f6c65d007e 0x1a4c34d847f02a6 0x484041c66103da 0x7ce031865f03db)))) (q (q (q (w 0x7cc0f6822b0d55 0x56200dc01b0106 0x2f40c288750322 0x154c12e83c50e36) (w 0x6e32e820f0036 0x4ac092816f0121 0x962041c265089e 0xb3c13381330556)) (q (w 0x1c3205ec7c5024e 0x12cc27e855301b2 0x6e00d826501b3 0x994227802d08a9) (w 0x4460888224824f 0x1c4a095c197025d 0x50a097c1e90716 0xe409541338086))) (q (q (w 0x4e00981448073 0x18c124880f0cbd 0x1de0a980768257 0x1da0a2c7510991) (w 0x314143415380c6 0xf409640c58256 0x1403b403d8216 0x316062815280ef)) (q (w 0x42e41681471199 0x804095c0050cbd 0xdac2a984ce825b 0x1f640a981ad0c9e) (w 0x6c096847d0902 0x42a0a3c0c50342 0x3144ab82490506 0x4ac12186630036))))))))) (q (q (q (q (q (q (q (q (w 0x1de03b81470cc2 0xb6c121822d0ead 0x120409f80630d6e 0x31400d814700ee) (w 0x14940a2830a80ef 0x121c227803d00ce 0x13f406281a10036 0x4b40fd80770966)) (q (w 0x31401e81d0818b 0x7ec002807708ba 0x362002c01b025a 0x484002807708fa) (w 0x1632e80630cbe 0xefc019401b8dbe 0xefc05288ae8067 0x22bc185403d86f2))) (q (q (w 0xa2c0bf896a80ef 0x3160cf89870512 0x8a06cc4630331 0xa2c0d3815b09aa) (w 0x261c117821b053a 0x3140cf800d02be 0x674406830703de 0x36408c400d887a)) (q (w 0x8640658925036e 0x8d4473815d0a32 0x73438c879102d6 0x67c079857a8047) (w 0x17fc0b9885c818b 0x32415f802a8197 0x59c0f484d509b2 0x67c14688ed0716)))) (q (q (q (w 0xc1c21c80cb0462 0x10ec1a385ff0c66 0x1e42015c19d101a 0x56a065c719034a) (w 0x199a042c579010a 0x9fc32b40d98036 0x7bc00686590046 0x170c2db8307087a)) (q (w 0x17642ce85ff0bc2 0x21b42fb84030812 0x174059400d833a 0x314322825b0126) (w 0x420185ff0b6e 0x10240ce886d039e 0x96c11186588003 0x341a6842f0002))) (q (q (w 0x202000c0d90746 0x1740e380e70ace 0xd141a686450cb2 0x364000843b0056) (w 0x1e42000c65b0cba 0x25c0f0818b0362 0x1dfc128802f0a86 0x20e40e688c10426)) (q (w 0x95c0c58542801b 0xe240cd40238196 0x23b400880ab0536 0x642ba402f839a) (w 0x249404b85990726 0x6605681cd036e 0x8e21888370045 0x20c29f87c10cc5))))) (q (q (q (q (w 0x5ac11784d30536 0xe3c1c9857b0502 0x141c218840300de 0x1edc02e80b30126) (w 0x104c2a1408181a6 0x9b43d140ab8a7a 0x282062c1650462 0xfbc3e08663038e)) (q (w 0x20e43db805d07da 0xa0413440a18156 0x314050806f071e 0x141c05980930102) (w 0x1edc32d865700ba 0x1a1202ec0d901a6 0x98c32c408181be 0x402e808101a6))) (q (q (w 0x34218801880bb 0x6c1d1866704a2 0x1962000c05d0002 0x1974000800d81be) (w 0x195c28180828003 0xc5a02ec001007e 0x1962040c03f040a 0x113c014817500da)) (q (w 0xe8c06c8081007e 0x402e803f0a06 0x7bc07f40018cba 0xcac0c4871e8053) (w 0x8bc11882ef07be 0x9e40ce807903ce 0x22c40e58047069a 0x11e06a81ad00aa)))) (q (q (q (w 0x102421880cf0ab1 0x1f04014855880ab 0xa61f783ed094e 0xa0426a812f131d) (w 0xa42a1853d0156 0x1540158839086a 0x6f414281108053 0xafc181405d80de)) (q (w 0x2cc02082f105de 0x2b421e805d0126 0x10cc067830680bb 0x174036c4030696) (w 0x73a02ec1610806 0x17fc30188510222 0x4440e785a280df 0x201c1f18283017e))) (q (q (w 0xd2c03783710a2e 0x1740158839086e 0x96c01480ad02c2 0x2c40454047808e) (w 0x61c26a82250606 0x32409b815f0e3e 0x17d406180ff0156 0x16840f7863310a2)) (q (w 0x15642ff85d70b52 0x10d441c83ef07da 0x64a02ec0550056 0x169c2bc80b10186) (w 0xa741c380430b02 0xbac17785cf0b96 0x3fc055832d0956 0xa04054820680df)))))) (q (q (q (q (q (w 0x1cf415c84d504a6 0xe2c0f782eb029a 0x20e421a805d00de 0xfb41f780550056) (w 0x141c13040298052 0x19642b3807d128a 0xfac33386570052 0xa61d180010036)) (q (w 0x1e6c183806d0021 0xacc2698165061a 0x202c1c9838d020a 0x224c18b8299004e) (w 0x58405680470cc6 0x4014801b0cce 0x195c13f86588023 0x66a008c65b0022))) (q (q (w 0xca44ab81b70f76 0x32c011851904aa 0xfbc1f689a5039a 0x43409940238212) (w 0x239c2ac80ed0b06 0x16b2013c3ef07da 0xbc406b80430152 0x6ec013834710fa)) (q (w 0x8c04a80970716 0xbc1834023934a 0x10dc201853b0a72 0x6ec1a6829b02c2) (w 0x85c0db8318804f 0x32a014c10904a2 0x269405680290212 0x3ac18b86628057)))) (q (q (q (w 0xe8c128821312ae 0x6c1d186670046 0x892011c0010022 0x43c07680f1104e) (w 0x23411686630eae 0x1964084856701c6 0x9c32282550492 0x2b401482550056)) (q (w 0x199c0b0824d134a 0x4400d83a30046 0x212008c65b0002 0x9b43c540038006) (w 0x82c0a7811d0047 0x5541854027851e 0xa62b281e500f6 0xeec278803911a9))) (q (q (w 0x142015c0d10076 0x9bc015402f813e 0x250c283812301c2 0xae478803b0786) (w 0x116c02c809b0565 0x9b40c880f901f6 0x9e12f802704e6 0x132201cc0f50131)) (q (w 0x47401184c30322 0x88412e806103be 0x16c03a403b8a0e 0x10e24b812901b6) (w 0xdfc43281490525 0x11e3808503078a 0x1a2201cc3b90071 0x124332405591c2))))) (q (q (q (q (w 0x8440d9809080bb 0x1b62828265024a 0x7e2037c0630d61 0x19941ed805d0096) (w 0x1e610e869c80eb 0x144a03ec21d0d29 0x9aa040c3d5038a 0xf6c3314083843a)) (q (w 0x93c48240858cca 0x1584332408b8cca 0x199403e808b8116 0x101c128896e811b) (w 0x1acc02a805d0472 0x1994042808d0116 0x1c740ee8684811b 0x9c410e83cf092a))) (q (q (w 0x8e43328079080e 0x234332807d00ba 0x8e43b0865680f3 0x214332851100ba) (w 0x152042c079011a 0x2141ed86af0ec2 0x8e403c808d0cca 0x199423d866700ba)) (q (w 0x1a7c2b0808080f3 0x20603c86650116 0x1a92041c0830cc9 0x1d633283db00ea) (w 0x8e403c8761023d 0x20c03a808100ba 0x2384119407580f2 0x1544332807900ea)))) (q (q (q (w 0x1d603c86e50cca 0x1abc02a810f0f39 0x1a542a8866507b6 0x504372808100ea) (w 0x199203ac66500f2 0x17403a81bf0792 0xc8c2a886b280f3 0xf6c357805500fa)) (q (w 0x1e4332819507a6 0x18c02e8075037e 0x261202ac05d0472 0x4432e4075836e) (w 0x197a03cc0550023 0x4355407d800e 0x1ada040c0550d5a 0x1a42041c6c30036))) (q (q (w 0x1a5a042c68b0036 0x1b02045c69d0036 0x197a046c6b50036 0x5f445f409181b2) (w 0xc49240938462 0x19c07740038b6a 0x94403a877e80cf 0x41c1ff887080eb)) (q (w 0x256128877f042a 0x26635080630d3d 0x76204dc0050319 0x2724066854309a2) (w 0x6c354409f84a2 0x1435940a18d42 0x27e049809e8153 0x198a03dc07b0279))))))) (q (q (q (q (q (q (w 0x2ae330865f075a 0xbe05b802f0175 0x1a2a056c2e30155 0x2c03b40b180da) (w 0x45c0b4800f0c62 0x99405883bf06f2 0x152005c0fd089e 0x2c1d1806d002e)) (q (w 0x1e00380548017 0x7aa03bc0550122 0x15200ac1e9002a 0xde40b840b180fa) (w 0xffc05880b3877e 0x8bc03a81870a86 0x24c3aa81b7002a 0x7341c2845d0db2))) (q (q (w 0x2e03b800b04a2 0x18c41cd88ab00e5 0xefc1bc850302d2 0x37c003800b0d2e) (w 0x2041698212800f 0x6ac0c682510346 0x2b4216800504ca 0x2e02a800708ba)) (q (w 0x1d40d081870275 0x64075806502a2 0x41c3558213012e 0x94404987550346) (w 0x18413381ab031a 0x1422e80ad0016 0x2e02a81cd000e 0x2c030c0bd0001)))) (q (q (q (w 0x154003845d015a 0x1b400b400b81be 0x1c03080550016 0x1e02a845d015a) (w 0x364005c0b103ed 0x1604001406180aa 0x198c089821b0b96 0x230c0db8015045e)) (q (w 0xe140e682510126 0xe8c03080070cb2 0x1e42001c6570016 0x197404b801912da) (w 0xb7c089809f094e 0x9441d181cd0002 0xc33180550016 0xe8c0488657000e))) (q (q (w 0x5632c80550016 0x9440f881150cb9 0x540558003039a 0x1ea032c00b0746) (w 0x1b634683c3065e 0x196005801500ca 0x92400c83eb0051 0x38420b80390406)) (q (w 0x1a5434286990786 0x54001800700ca 0x154048800b0746 0x152001c00b0746) (w 0x45200ac007007e 0x54025865d0226 0x2c1d18251039a 0x195c00180070cc6))))) (q (q (q (q (w 0xe06f80610cb2 0x1c05183610075 0xc28380550036 0x31c1af40158016) (w 0x41df802f0066 0x2c0018055000e 0x1c02280508003 0x6600580030a0e)) (q (w 0xa600a80010cc1 0xa400c80870175 0x9a000c0150002 0x6c00a8001077e) (w 0xc2838055000e 0xcc432c40018016 0x244001c0010cae 0xbda003c0550746))) (q (q (w 0x2e4053801f121e 0x1c041de80bb01a6 0x1c0dc83ff059e 0x3c3808002800f) (w 0x2e003805b00a6 0x214045814b0ca1 0x3c380800b0d86 0x10402f805b00a6)) (q (w 0x400d83a3000e 0xc8c0e1400780aa 0x1a3404686990efe 0x15400083a3000e) (w 0x40bb825a800f 0x1a1c13c825a8017 0x2cc05b83ff0016 0x2e1bc81690c62)))) (q (q (q (w 0x34c21c83a105d9 0x2dc1ff82b50082 0x140c059820d0172 0x1a4c1bc81690c62) (w 0x4400380030016 0x6c333800700aa 0xf14008400780aa 0x1543308007077e)) (q (w 0x4d40398398800f 0xd7c28383791156 0xd24322400b800e 0x1974406843b0bfe) (w 0x1d3c3db81fd10d6 0x141c051830d0002 0x5602180008023 0x141c05180550036))) (q (q (w 0x1edc4874019800e 0x29c012805705ee 0x5241ff80a30022 0x6438082cf0372) (w 0x196400580070a0e 0x1e330800b00f2 0x1e00380d900a9 0x1c1df83c500f1)) (q (w 0xeb400140078cc2 0x1f540384003800e 0x30401582270382 0x2d4493804f0292) (w 0x48c4a180e10002 0x63c27883c30a0e 0xcfc2a6400b882e 0x30411380d111aa)))))) (q (q (q (q (q (w 0x1ac07a40119286 0x440c1835b0042 0x2c00480a7003a 0x250c0c7812309e2) (w 0xf0c001850712e6 0x1c20b80e101ca 0xe02a83a30122 0xdc029803502ad)) (q (w 0x252003c00100aa 0x1f64050868705ae 0x121423e83a3078a 0x1f62005c0550002) (w 0x1541bc81690096 0x2c05c80090002 0x16c12c4009800e 0xb3c39b80a28017))) (q (q (w 0x120423e86630a06 0x198a008c00100aa 0x15424080110016 0x121432d80090002) (w 0x2600180550002 0x1a7c10981390efd 0xefc1e280a10d0e 0xc24283a30012)) (q (w 0xb42004c0550002 0x1cda003c47d000e 0x1c00a800b059e 0x11f402a801b0146) (w 0x121432d40078a0e 0xc00380550002 0xf1432d40078012 0x40018485000e)))) (q (q (q (w 0x11c34d400780aa 0x121424080070d26 0x37c00080550006 0xe02a807d0003) (w 0x6001800103ed 0xb412f824108a9 0x43c0e440038002 0x195c331800784a2)) (q (w 0x261d18091077e 0x374035806904f5 0x6ec324835d026a 0xc3ec80090d26) (w 0x12c0eb80a500ce 0x91c03983f7007a 0x400d82370532 0xb412588aa8007))) (q (q (w 0x41bc83bf014a 0x1b0400386bc8013 0x19c00186990d1a 0x6c1fb8245077e) (w 0x75c12380730012 0x405281e30002 0x4c2ba400380ba 0x2bc01885990352)) (q (w 0x82415f81d30112 0x43c4b884a90eaa 0x9442428179094e 0xe001807c8013) (w 0x42b083cf01d1 0x219a001c0030cca 0x3da005c00103ea 0x2740074011836a))))) (q (q (q (q (w 0x7d401281b501ee 0x5b411f82410476 0x412f802d08aa 0x3c02c81308027) (w 0x562408878801f 0x5ec06d84e10145 0x2bc2d085fc8033 0x11840ea8833058a)) (q (w 0x25c43aa8209094e 0x94408781790012 0x7643081628037 0xdac04e870705f9) (w 0x6b402086510172 0x43c00380150286 0x5600083c50902 0x54041817707c1))) (q (q (w 0xf1400c80eb0206 0xc0028047092e 0x199a00ac6570002 0xc5c3ec80198036) (w 0xc5c3318003000a 0x1f6400280188037 0x8ec00e40058cc6 0x140ba808f096e)) (q (w 0x54001801b0202 0x4c33286570002 0x1400181f6800b 0x7d4008800e800b) (w 0x115411f81810476 0x412f802d024e 0x16002800c801f 0x25a4006c1a3035d)))) (q (q (q (w 0x1204006401184a2 0x3612884970022 0x12140d784870021 0xc00680990ec2) (w 0x26c1d180170746 0x1400183a3001e 0x14001806e801b 0x18c34a400d801a)) (q (w 0x14000800303ae 0x1a002c50d001a 0x3c0ff865f0786 0x1a5400286ad0152) (w 0x36000800303ae 0x12dc047822b0cbd 0xc2b2800b02c6 0x34357800103b6))) (q (q (w 0xc356811b0d62 0x4080400b800a 0x460008228801b 0x8f2009c0010475) (w 0x404740158002 0x60008242802f 0xf1401c80070d7d 0x2435140078092)) (q (w 0xf0c03d40098d7e 0x2400dc5650033 0x18c32f8049000e 0x1e00780050016) (w 0x197c003801b0d31 0x2c031800501be 0x400c86c0800f 0x1410f80630cbe)))))))) (q (q (q (w 0x1fda000c0070016 0x129425b853f0026 0x944001801702ea 0x1afc34c808d008e) (w 0x6fc02683db01be 0x600080050d7a 0x4031801b0cbd 0x1403640018016)) (q (w 0x4001807f0002 0x4400680228003 0x428380150026 0xc32e40018cbe) (w 0x100c6 0x0 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h114 h120 h122 h126 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u118 := (R u126 (R u120 (R u114 Z2790 114) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2609681 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1358,Z2383,Z3663⟩,⟨Z404,Z1609,Z2656,Z4043⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),(R u121 Z3038 121),(R u114 Z927 114)⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3326,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1470 u157 157),(R u79 Z2421 79),Z3757⟩,⟨(R u76 Z499 76),Z1749,(R u120 Z2692 120),Z4104⟩,⟨Z969,(R u101 Z1940 101),(R u126 (R u121 Z3137 121) 126),Z969⟩,⟨Z1182,(R Z2169 u122 122),Z3430,Z1182⟩⟩,⟨⟨Z141,(R u126 Z1539 126),Z2483,Z3871⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1782,Z2852,Z4140⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1998 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1223 120),Z2254,Z3503,(R u120 Z1223 120)⟩⟩,⟨⟨(R u76 Z187 76),Z1584,Z2606,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1819,(R u121 Z2936 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1060 85),(R u120 Z2049 120),(R u126 (R u120 Z3301 120) 126),(R u85 Z1060 85)⟩,⟨(R u121 Z1277 121),(R u37 Z2290 37),Z3603,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2390,Z3670⟩,⟨(R u1 Z420 1),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2676 114),Z4054⟩,⟨Z941,(R u101 Z1889 101),Z3052,Z941⟩,⟨(R u21 Z1143 21),Z2126,Z3352,(R u21 Z1143 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1488 85),(R u79 Z2427 79),Z3773⟩,⟨Z528,Z1753,Z2824,Z4113⟩,⟨Z980,(R u37 Z1961 37),(R u121 Z3150 121),Z980⟩,⟨Z1193,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3449,Z1193⟩⟩,⟨⟨(R Z162 u12 12),Z1553,Z2487,Z3903⟩,⟨(R u79 (R Z771 u75 75) 79),(R Z1791 u33 33),(R u120 (R Z2908 u118 118) 120),(R u79 (R Z771 u75 75) 79)⟩,⟨Z1016,Z2020,Z3260,Z1016⟩,⟨(R u120 Z1228 120),Z2261,Z3519,(R u120 Z1228 120)⟩⟩,⟨⟨(R u79 Z334 79),Z1588,(R (R Z2615 u59 59) u179 179),Z4017⟩,⟨(R u76 Z822 76),Z1825,(R u121 Z2940 121),(R u76 Z822 76)⟩,⟨(R u21 Z1078 21),(R u120 Z2054 120),(R u126 Z3306 126),(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3632,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1391 u75 75) u92 92),Z2409,Z3742⟩,⟨(R u65 Z450 65),(R Z1655 u92 92),(R u120 Z2680 120),Z4064⟩,⟨Z946,(R u37 Z1907 37),(R (R Z3102 u92 92) u122 122),Z946⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3385,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1511,Z2439,Z3823⟩,⟨(R (R Z537 u12 12) u15 15),(R u114 Z1758 114),(R (R Z2830 u53 53) u56 56),Z4121⟩,⟨(R Z988 u81 81),(R u37 Z1972 37),(R u126 (R Z3207 u122 122) 126),(R Z988 u81 81)⟩,⟨(R Z1206 u56 56),Z2217,Z3488,(R Z1206 u56 56)⟩⟩,⟨⟨(R u76 Z175 76),Z1560,(R u114 Z2583 114),Z3917⟩,⟨(R u79 (R Z775 u75 75) 79),Z1800,(R u57 Z2923 57),(R u79 (R Z775 u75 75) 79)⟩,⟨Z1038,(R Z2035 u56 56),(R u126 Z3291 126),Z1038⟩,⟨(R u57 Z1245 57),(R u76 Z2267 76),Z3525,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1595 79),Z2639,Z4024⟩,⟨Z897,(R (R Z1844 u44 44) u164 164),(R u121 Z2944 121),Z897⟩,⟨(R Z1102 u150 150),(R u57 Z2070 57),Z3317,(R Z1102 u150 150)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z2353 u14 14) u62 62),Z3641,(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1452 21),Z2416,Z3749⟩,⟨(R (R Z480 u12 12) u14 14),Z1712,(R u120 (R u114 Z2686 114) 120),Z4070⟩,⟨(R Z959 u17 17),(R u37 Z1914 37),(R u57 Z3118 57),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R Z2164 u122 122),Z3424,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1527,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3866⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1772,(R u120 Z2840 120),Z4130⟩,⟨Z993,(R u101 Z1988 101),Z3227,Z993⟩,⟨(R u120 Z1218 120),(R Z2221 u75 75),Z3496,(R u120 Z1218 120)⟩⟩,⟨⟨(R u76 Z181 76),(R Z1577 u15 15),(R (R (R u114 Z2592 114) u118 118) u122 122),(R (R Z3946 u14 14) u78 78)⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1812 u97 97),(R u57 Z2927 57),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1044 21),(R u120 Z2045 120),(R u120 Z3295 120),(R u21 Z1044 21)⟩,⟨(R u121 Z1265 121),Z2276,Z3557,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z378 u136 136),(R u79 Z1599 79),Z2644,Z4034⟩,⟨(R u114 Z922 114),Z1867,(R u121 Z3028 121),(R u114 Z922 114)⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3321,(R u85 Z1107 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u126 Z2367 126),Z3647,(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2385,Z3665⟩,⟨Z406,Z1614,Z2657,Z4049⟩,⟨(R u114 Z929 114),(R u37 Z1875 37),(R u121 Z3039 121),(R u114 Z929 114)⟩,⟨(R u21 Z1133 21),(R Z2112 u97 97),Z3327,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1475 85),(R u79 Z2424 79),Z3765⟩,⟨(R u76 Z500 76),(R u114 Z1750 114),Z2693,Z4105⟩,⟨Z970,Z1958,(R u126 (R u121 Z3138 121) 126),Z970⟩,⟨Z1187,Z2170,Z3445,Z1187⟩⟩,⟨⟨Z151,(R u126 Z1541 126),Z2484,Z3872⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1785,(R Z2858 u117 117),Z4153⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),(R u76 Z2256 76),Z3505,(R u120 Z1224 120)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u79 Z1585 79),Z2607,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u79 Z811 79),Z1821,(R u121 Z2937 121),(R u79 Z811 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2050,(R u126 Z3302 126),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1288,(R Z2299 u173 173),Z3604,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1388 u75 75) u92 92),Z2394,Z3690⟩,⟨(R Z429 u137 137),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2677 114),Z4055⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z3099 u122 122),Z943⟩,⟨(R u21 Z1144 21),Z2135,Z3359,(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1496,(R u79 Z2428 79),Z3774⟩,⟨Z532,(R u114 Z1754 114),Z2826,Z4114⟩,⟨Z982,(R u37 Z1969 37),(R u126 Z3200 126),Z982⟩,⟨Z1194,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3469,Z1194⟩⟩,⟨⟨(R Z163 u12 12),Z1554,Z2488,Z3908⟩,⟨(R u79 (R Z772 u75 75) 79),Z1796,(R u120 (R Z2909 u118 118) 120),(R u79 (R Z772 u75 75) 79)⟩,⟨Z1018,Z2022,Z3261,Z1018⟩,⟨Z1235,(R u76 Z2262 76),Z3521,Z1235⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1589 79),(R (R Z2616 u59 59) u179 179),Z4018⟩,⟨Z883,(R (R Z1839 u44 44) u164 164),(R u121 Z2941 121),Z883⟩,⟨(R u21 Z1081 21),(R u120 Z2056 120),(R u120 Z3307 120),(R u21 Z1081 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2329,Z3635,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1392 u75 75) u92 92),(R u79 Z2412 79),Z3743⟩,⟨Z459,Z1656,Z2683,Z4067⟩,⟨Z954,(R u37 Z1910 37),(R (R Z3104 u92 92) u122 122),Z954⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412,(R u85 Z1159 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1523 u14 14) u62 62),Z2444,Z3824⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),(R Z1760 u97 97),(R u120 Z2837 120),Z4123⟩,⟨Z989,(R u37 Z1974 37),(R u126 (R (R Z3209 u118 118) u122 122) 126),Z989⟩,⟨Z1213,(R Z2218 u75 75),Z3489,Z1213⟩⟩,⟨⟨(R u76 Z176 76),Z1562,(R (R (R u114 Z2588 114) u118 118) u122 122),(R (R Z3943 u14 14) u78 78)⟩,⟨Z777,Z1801,(R u57 Z2924 57),Z777⟩,⟨(R Z1039 u92 92),Z2042,(R u126 (R u120 Z3292 120) 126),(R Z1039 u92 92)⟩,⟨(R u57 Z1248 57),(R u76 Z2268 76),Z3545,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z375 u136 136),(R u79 Z1596 79),Z2641,Z4025⟩,⟨(R (R Z906 u17 17) u50 50),Z1845,(R (R u121 Z2945 121) u122 122),(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1103 85),(R u57 Z2074 57),Z3318,(R u85 Z1103 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R (R Z2354 u14 14) u62 62),Z3642,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),(R u79 Z2417 79),Z3752⟩,⟨(R (R Z481 u12 12) u14 14),Z1723,(R u114 Z2688 114),Z4072⟩,⟨(R Z962 u17 17),(R u101 Z1932 101),(R u57 Z3124 57),(R Z962 u17 17)⟩,⟨(R u85 Z1169 85),(R Z2166 u122 122),Z3425,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u126 Z1530 126),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3867⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1773,(R u120 Z2841 120),Z4132⟩,⟨Z995,(R u101 Z1995 101),Z3231,Z995⟩,⟨Z1219,(R Z2222 u75 75),Z3498,Z1219⟩⟩,⟨⟨(R u76 Z182 76),Z1580,(R (R (R u114 Z2593 114) u118 118) u122 122),(R (R Z3949 u14 14) u78 78)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),(R Z1813 u97 97),(R u57 Z2928 57),(R (R (R Z800 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1046 21),Z2046,(R u120 Z3298 120),(R u21 Z1046 21)⟩,⟨(R u121 Z1268 121),(R u37 Z2278 37),Z3598,(R u121 Z1268 121)⟩⟩,⟨⟨Z401,Z1601,Z2645,Z4035⟩,⟨(R u114 Z924 114),Z1868,(R u121 Z3029 121),(R u114 Z924 114)⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3322,(R u85 Z1108 85)⟩,⟨Z1341,(R u126 Z2369 126),Z3649,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3666⟩,⟨(R u1 Z408 1),Z1620,Z2667,Z4050⟩,⟨(R Z930 u81 81),(R u37 Z1879 37),(R u121 Z3040 121),(R Z930 u81 81)⟩,⟨(R u21 Z1141 21),Z2117,Z3328,(R u21 Z1141 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1481 85),Z2425,Z3767⟩,⟨(R u76 Z501 76),Z1751,Z2806,Z4107⟩,⟨Z971,(R u37 Z1959 37),(R u121 Z3143 121),Z971⟩,⟨Z1188,Z2185,Z3446,Z1188⟩⟩,⟨⟨Z157,(R u126 Z1544 126),Z2485,(R (R Z3896 u14 14) u78 78)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1787 u33 33),(R u120 (R Z2906 u118 118) 120),Z4166⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,Z3258,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R u76 Z2258 76),Z3506,(R u120 Z1226 120)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1586,Z2610,(R (R Z3958 u14 14) u78 78)⟩,⟨(R u79 Z813 79),Z1822,(R u121 Z2938 121),(R u79 Z813 79)⟩,⟨Z1076,(R u120 Z2051 120),(R u126 (R u120 Z3304 120) 126),Z1076⟩,⟨Z1296,(R u101 Z2304 101),Z3612,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1389 u92 92),Z2399,Z3694⟩,⟨(R u65 Z440 65),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2678 120),Z4056⟩,⟨Z944,Z1905,(R (R Z3100 u92 92) u122 122),Z944⟩,⟨(R Z1154 u151 151),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3375,(R Z1154 u151 151)⟩⟩,⟨⟨(R u1 Z92 1),Z1500,Z2435,Z3820⟩,⟨(R (R Z533 u12 12) u15 15),(R u114 Z1755 114),(R (R Z2827 u53 53) u56 56),Z4115⟩,⟨(R Z983 u81 81),(R u37 Z1970 37),(R u126 (R (R Z3205 u118 118) u122 122) 126),(R Z983 u81 81)⟩,⟨Z1199,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3471,Z1199⟩⟩,⟨⟨(R Z165 u12 12),Z1557,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3909⟩,⟨(R u79 (R Z773 u75 75) 79),Z1797,(R u120 Z2910 120),(R u79 (R Z773 u75 75) 79)⟩,⟨(R Z1036 u92 92),Z2029,Z3262,(R Z1036 u92 92)⟩,⟨(R u57 Z1239 57),(R u76 Z2264 76),Z3522,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z343 79),(R u79 Z1591 79),(R (R Z2618 u59 59) u179 179),Z4019⟩,⟨Z894,(R (R Z1842 u44 44) u164 164),(R u121 Z2942 121),Z894⟩,⟨(R u21 Z1082 21),(R u120 Z2057 120),(R u120 Z3308 120),(R u21 Z1082 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2330,Z3637,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1393 u75 75),Z2413,Z3745⟩,⟨Z469,(R Z1657 u92 92),(R u120 (R u114 Z2684 114) 120),Z4068⟩,⟨Z956,(R u37 Z1912 37),Z3105,Z956⟩,⟨(R u85 Z1166 85),Z2154,Z3415,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1524 u14 14) u62 62),Z2450,Z3825⟩,⟨(R u76 (R Z613 u75 75) 76),Z1765,(R u120 Z2838 120),Z4124⟩,⟨Z990,(R u101 Z1986 101),(R u126 (R (R Z3210 u118 118) u122 122) 126),Z990⟩,⟨(R u120 Z1215 120),(R Z2219 u75 75),Z3491,(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z178 76),Z1566,(R (R (R u114 Z2589 114) u118 118) u122 122),(R (R Z3944 u14 14) u78 78)⟩,⟨Z797,Z1808,(R u57 Z2925 57),Z797⟩,⟨(R Z1040 u92 92),(R u120 Z2043 120),(R u126 Z3293 126),(R Z1040 u92 92)⟩,⟨(R u57 Z1251 57),(R u76 Z2269 76),Z3547,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z376 u136 136),Z1597,Z2642,Z4027⟩,⟨(R (R Z908 u17 17) u50 50),Z1865,(R u121 Z3026 121),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1104 85),(R u57 Z2076 57),Z3319,(R u85 Z1104 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u126 Z2358 126),Z3644,(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1461 21),(R u79 Z2418 79),Z3754⟩,⟨(R u76 Z488 76),Z1727,(R u114 Z2689 114),Z4078⟩,⟨Z967,(R u101 Z1933 101),(R (R Z3129 u53 53) u62 62),Z967⟩,⟨(R u85 Z1170 85),(R Z2167 u122 122),Z3427,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u126 Z1533 126),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨(R (R u76 Z617 76) u92 92),Z1774,(R u120 Z2842 120),Z4134⟩,⟨Z1001,(R u101 Z1996 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1001⟩,⟨Z1220,Z2251,Z3500,Z1220⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1582 79),Z2594,(R (R Z3950 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1814 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1050 21),(R u120 Z2047 120),(R u120 Z3299 120),(R u21 Z1050 21)⟩,⟨(R u121 Z1271 121),(R u37 Z2284 37),Z3601,(R u121 Z1271 121)⟩⟩,⟨⟨Z402,Z1606,Z2647,Z4038⟩,⟨(R u114 Z925 114),Z1869,(R u121 Z3036 121),(R u114 Z925 114)⟩,⟨(R u85 Z1110 85),(R u121 Z2100 121),Z3323,(R u85 Z1110 85)⟩,⟨Z1352,(R u126 Z2372 126),Z3651,Z1352⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3668⟩,⟨(R u1 Z414 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 (R u114 Z2674 114) 120),Z4053⟩,⟨Z936,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 Z3041 121),Z936⟩,⟨(R u21 Z1142 21),Z2122,Z3351,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1487 85),(R u79 Z2426 79),Z3769⟩,⟨(R Z510 u78 78),(R u114 Z1752 114),Z2823,Z4111⟩,⟨Z972,(R u37 Z1960 37),(R u121 Z3144 121),Z972⟩,⟨Z1190,Z2188,Z3447,Z1190⟩⟩,⟨⟨Z160,(R Z1547 u78 78),Z2486,Z3901⟩,⟨(R u79 Z760 79),(R Z1788 u33 33),(R u120 (R Z2907 u118 118) 120),(R u79 Z760 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2016,Z3259,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),(R u76 Z2259 76),Z3517,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1587 79),Z2613,(R (R Z3960 u14 14) u78 78)⟩,⟨(R u76 Z820 76),Z1824,(R u121 Z2939 121),(R u76 Z820 76)⟩,⟨(R u21 Z1077 21),Z2052,(R u126 (R u120 Z3305 120) 126),(R u21 Z1077 21)⟩,⟨Z1305,(R u101 Z2316 101),Z3613,Z1305⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1390 u75 75) u92 92),(R Z2406 u15 15),Z3696⟩,⟨(R u65 Z441 65),(R Z1653 u92 92),(R u120 Z2679 120),Z4058⟩,⟨Z945,(R u37 Z1906 37),(R (R Z3101 u92 92) u122 122),Z945⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3384,(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1501,Z2437,Z3821⟩,⟨(R (R Z534 u12 12) u15 15),(R u114 Z1757 114),(R (R Z2829 u53 53) u56 56),Z4117⟩,⟨(R Z985 u81 81),(R u37 Z1971 37),(R u126 (R (R Z3206 u118 118) u122 122) 126),(R Z985 u81 81)⟩,⟨(R Z1205 u56 56),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3472,(R Z1205 u56 56)⟩⟩,⟨⟨(R u76 Z172 76),Z1558,(R u121 (R u114 Z2516 114) 121),Z3911⟩,⟨(R u79 Z774 79),Z1799,(R u120 (R Z2911 u118 118) 120),(R u79 Z774 79)⟩,⟨(R Z1037 u92 92),(R Z2032 u56 56),Z3263,(R Z1037 u92 92)⟩,⟨(R u57 Z1242 57),(R u76 Z2265 76),Z3524,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z346 79),Z1592,(R (R Z2619 u59 59) u179 179),Z4022⟩,⟨Z895,(R (R Z1843 u44 44) u164 164),(R u121 Z2943 121),Z895⟩,⟨(R u21 Z1084 21),(R u57 Z2067 57),(R u120 Z3310 120),(R u21 Z1084 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2340,Z3639,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1449 21),(R u79 Z2415 79),Z3746⟩,⟨Z479,(R Z1658 u92 92),(R u120 (R u114 Z2685 114) 120),Z4069⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),(R u57 Z3117 57),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),Z2161,Z3420,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1525 u14 14) u62 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3854⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z1770,(R u120 Z2839 120),Z4126⟩,⟨Z992,(R u101 Z1987 101),Z3211,Z992⟩,⟨(R u120 Z1217 120),(R Z2220 u75 75),Z3495,(R u120 Z1217 120)⟩⟩,⟨⟨Z180,Z1571,(R (R u114 Z2591 114) u122 122),(R (R Z3945 u14 14) u78 78)⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),Z1811,(R u57 Z2926 57),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R Z1041 u92 92),Z2044,(R u126 Z3294 126),(R Z1041 u92 92)⟩,⟨(R Z1256 u17 17),Z2270,Z3555,(R Z1256 u17 17)⟩⟩,⟨⟨(R Z377 u136 136),(R u79 Z1598 79),Z2643,Z4033⟩,⟨Z920,Z1866,(R u121 Z3027 121),Z920⟩,⟨(R u85 Z1105 85),(R u57 Z2080 57),Z3320,(R u85 Z1105 85)⟩,⟨(R Z1339 u122 122),(R u126 Z2361 126),Z3645,(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1462 21),Z2420,Z3756⟩,⟨(R u76 Z489 76),(R (R Z1735 u33 33) u50 50),(R u120 Z2690 120),Z4103⟩,⟨Z968,(R u101 Z1936 101),(R u126 (R u121 Z3132 121) 126),Z968⟩,⟨(R u85 Z1171 85),(R Z2168 u122 122),Z3428,(R u85 Z1171 85)⟩⟩,⟨⟨(R Z139 u75 75),Z1537,Z2482,Z3870⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1775,Z2850,Z4138⟩,⟨Z1002,(R u101 Z1997 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z1002⟩,⟨(R u120 Z1221 120),(R u76 Z2253 76),Z3501,(R u120 Z1221 120)⟩⟩,⟨⟨(R u76 Z185 76),Z1583,Z2604,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1818,(R u121 Z2935 121),(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,Z3300,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1274 121),(R u37 Z2287 37),Z3602,(R u121 Z1274 121)⟩⟩,⟨⟨Z403,Z1608,Z2655,Z4041⟩,⟨Z926,Z1870,(R u121 Z3037 121),Z926⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),Z3325,(R u21 Z1130 21)⟩,⟨Z1355,Z2382,Z3661,Z1355⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
