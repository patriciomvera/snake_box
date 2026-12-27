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
private def s2581187 : Store4 := (node (node (node (node (node (lf 57349) (lf 140200686117051) (lf 2056427) (lf 1925174)) (node (lf 14631256219) (lf 8560262138234951729288) (lf 69827176546366) (lf 14631256219)) (node (lf 128104984289447) (lf 6107619411) (lf 3309873) (lf 128104984289447)) (node (lf 7084346957107568115856) (lf 17114603743) (lf 12080021532) (lf 7084346957107568115856))) (node (node (lf 13221601413) (lf 1153027620231151792) (lf 130857454665904) (lf 14228676692)) (node (lf 1581217) (lf 1679437) (lf 141304358772929) (lf 1581217)) (node (lf 1417261) (lf 51682885648454) (lf 3342663) (lf 1417261)) (node (lf 103915996881045) (lf 1859683) (lf 442403) (lf 103915996881045))) (node (node (lf 13490069641) (lf 11953832472922519257092) (lf 2056371) (lf 126457259802696)) (node (lf 29140078370853) (lf 7449862223) (lf 3260675) (lf 29140078370853)) (node (lf 7449468967) (lf 6376087635) (lf 3342687) (lf 7449468967)) (node (lf 4501284810151336230938) (lf 9076870068535266394310) (lf 11274838056) (lf 4501284810151336230938))) (node (node (lf 29139004465171) (lf 127007486189767) (lf 13946306040904549089338) (lf 16643981398)) (node (lf 56628540153895) (lf 123709085573321) (lf 3195173) (lf 56628540153895)) (node (lf 11215841098488869093392) (lf 15101305045) (lf 3342715) (lf 11215841098488869093392)) (node (lf 106115557138605) (lf 15638257833) (lf 116560312827956) (lf 106115557138605)))) (node (node (node (lf 9518817198302440767492) (lf 17114325179) (lf 17114718439) (lf 13087801408)) (node (lf 51129505521685) (lf 745549) (lf 9445881521099734106302) (lf 51129505521685)) (node (lf 1044928033423917192) (lf 51132995510293) (lf 3277117) (lf 1044928033423917192)) (node (lf 3557187603) (lf 1843297) (lf 1597468) (lf 3557187603))) (node (node (lf 4764803079) (lf 1153027620096835744) (lf 1007699) (lf 15033983072)) (node (lf 12953329809) (lf 7315628109) (lf 2105569) (lf 12953329809)) (node (lf 4094009357) (lf 123709622493385) (lf 3260747) (lf 4094009357)) (node (lf 846776247694688404) (lf 15571108036) (lf 13423108168) (lf 846776247694688404))) (node (node (lf 11745239183) (lf 117111478853765) (lf 17114800375) (lf 139651399532616)) (node (lf 10773132750418740527108) (lf 14027448463) (lf 3178761) (lf 10773132750418740527108)) (node (lf 16040468655) (lf 1810525) (lf 3342691) (lf 16040468655)) (node (lf 35738222026805) (lf 9076870067985174806694) (lf 11274993704) (lf 35738222026805))) (node (node (lf 46731190509573) (lf 40136939708425) (lf 17114816731) (lf 15772418144)) (node (lf 88859811120685952352403462) (lf 14027448465) (lf 3211559) (lf 88859811120685952352403462)) (node (lf 11879702697) (lf 1826911) (lf 98965710602256) (lf 11879702697)) (node (lf 864795044787683500) (lf 16712016041) (lf 12080472116) (lf 864795044787683500)))) (node (node (node (lf 1089541) (lf 35738221944865) (lf 17114718383) (lf 123158187999296)) (node (lf 1318945) (lf 12175328519692063703106) (lf 9408965512754617893054) (lf 1318945)) (node (lf 483373) (lf 50583239688212) (lf 3178821) (lf 483373)) (node (lf 12550840499) (lf 53332622934096) (lf 15033171996) (lf 12550840499))) (node (node (lf 40134925950981) (lf 811075) (lf 679987) (lf 1925315)) (node (lf 319523) (lf 14832738501) (lf 17249018049) (lf 319523)) (node (lf 12684992677) (lf 16711885013) (lf 3211601) (lf 12684992677)) (node (lf 4161200178) (lf 15570862244) (lf 15436374118) (lf 4161200178))) (node (node (lf 2951623176328392572936) (lf 7822338331541218279556) (lf 1153058410315186392) (lf 14227955796)) (node (lf 12148088997) (lf 16040714383) (lf 3178773) (lf 12148088997)) (node (lf 16040583343) (lf 53332555767885) (lf 3309935) (lf 16040583343)) (node (lf 35738221977629) (lf 57731273269289) (lf 15771959336) (lf 35738221977629))) (node (node (lf 10182981046450943836164) (lf 468418346611163204) (lf 17181917372) (lf 15772467302)) (node (lf 26940786663461) (lf 15101206733) (lf 3162411) (lf 26940786663461)) (node (lf 97318390276241) (lf 69825498701911) (lf 9664380944) (lf 97318390276241)) (node (lf 35738356211759) (lf 15638012073) (lf 12885426230) (lf 35738356211759)))) (node (node (node (lf 4630618117) (lf 35738154827808) (lf 9372022478413690945710) (lf 136352327729216)) (node (lf 53330676293649) (lf 1925327) (lf 17249067201) (lf 53330676293649)) (node (lf 1925293) (lf 990910679573217428) (lf 3162439) (lf 1925293)) (node (lf 32988906012708) (lf 9445746397716005191840) (lf 16643981340) (lf 32988906012708))) (node (node (lf 9731907717) (lf 1859779) (lf 2023635) (lf 17047249022)) (node (lf 1368227) (lf 6376005711) (lf 3187075) (lf 1368227)) (node (lf 3288719399) (lf 1117015867454554312) (lf 3342685) (lf 3288719399)) (node (lf 8254890043) (lf 495453140528414790) (lf 17046986878) (lf 8254890043))) (node (node (lf 7674638256168252850312) (lf 47833655336967) (lf 140754200363224) (lf 15033172054)) (node (lf 6641602578041397330052) (lf 53331750395921) (lf 3326235) (lf 6641602578041397330052)) (node (lf 35737416605737) (lf 12839366271999406604316) (lf 3195259) (lf 35737416605737)) (node (lf 11658630518499585654812) (lf 15638257865) (lf 105565196386356) (lf 11658630518499585654812))) (node (node (lf 14563844233) (lf 114912455614661) (lf 2089087) (lf 16644923512)) (node (lf 468396903785332744) (lf 8265082710607389065360) (lf 3309867) (lf 468396903785332744)) (node (lf 106114751733905) (lf 12913288357932669026382) (lf 136349106503696) (lf 106114751733905)) (node (lf 69823216672815) (lf 876643) (lf 704566) (lf 69823216672815))))) (node (node (node (node (lf 155653) (lf 12953575599) (lf 1957999) (lf 16643981366)) (node (lf 18143888236565) (lf 8560262142083443769480) (lf 69827176415294) (lf 18143888236565)) (node (lf 792726454291169416) (lf 5839151123) (lf 3326257) (lf 792726454291169416)) (node (lf 1466419) (lf 17114587355) (lf 442396) (lf 1466419))) (node (node (lf 11074183301) (lf 1153027620231151776) (lf 140753461969072) (lf 704579)) (node (lf 1843361) (lf 5436448837) (lf 2105593) (lf 1843361)) (node (lf 3288703013) (lf 6308946002) (lf 3162443) (lf 3288703013)) (node (lf 103366241173668) (lf 13060772241828601151522) (lf 1335350) (lf 103366241173668))) (node (node (lf 13490266249) (lf 117111747322053) (lf 1859795) (lf 13422649416)) (node (lf 24741763391493) (lf 14027448519) (lf 3293443) (lf 24741763391493)) (node (lf 7449600047) (lf 8255168603) (lf 3195235) (lf 7449600047)) (node (lf 12819341499) (lf 9076870068535266394278) (lf 13087604776) (lf 12819341499))) (node (node (lf 46731190509587) (lf 113263121064130) (lf 2089211) (lf 17046683734)) (node (lf 56628540203047) (lf 14027448521) (lf 3227941) (lf 56628540203047)) (node (lf 11215908654132681342992) (lf 15101305037) (lf 9663905808) (lf 11215908654132681342992)) (node (lf 12953559221) (lf 2040041) (lf 12080300084) (lf 12953559221)))) (node (node (node (lf 1335429) (lf 17114325167) (lf 16040911055) (lf 109964048269376)) (node (lf 51131384602653) (lf 876621) (lf 9445881521099733975230) (lf 51131384602653)) (node (lf 1044931881915957384) (lf 50583239802948) (lf 3326269) (lf 1044931881915957384)) (node (lf 3959873587) (lf 53332690051153) (lf 13422362652) (lf 3959873587))) (node (node (lf 4765048839) (lf 565315) (lf 1007667) (lf 15436636262)) (node (lf 15100813457) (lf 6241755149) (lf 2105537) (lf 15100813457)) (node (lf 3984766962290204639244) (lf 136904298930389) (lf 3293515) (lf 3984766962290204639244)) (node (lf 103366241058964) (lf 15571108004) (lf 14228414548) (lf 103366241058964))) (node (node (lf 13892722831) (lf 13490495621) (lf 16712130791) (lf 14227783764)) (node (lf 99517413531813) (lf 14966972615) (lf 3211529) (lf 99517413531813)) (node (lf 12819226791) (lf 53332555817045) (lf 3211631) (lf 12819226791)) (node (lf 35738222026781) (lf 1908841) (lf 123156577386536) (lf 35738222026781))) (node (node (lf 46732801187861) (lf 57729796874311) (lf 17114816699) (lf 136354475212896)) (node (lf 127005338443943) (lf 123709085556937) (lf 3227943) (lf 127005338443943)) (node (lf 12953460911) (lf 53332690034775) (lf 105562780467216) (lf 12953460911)) (node (lf 1564735) (lf 15638012073) (lf 15772057652) (lf 1564735)))) (node (node (node (lf 1409359877) (lf 35738289143856) (lf 16040714415) (lf 126456722931776)) (node (lf 35736342732817) (lf 1679555) (lf 17249067257) (lf 35736342732817)) (node (lf 483375) (lf 121510599237829) (lf 3260741) (lf 483375)) (node (lf 1482805) (lf 53332622934048) (lf 15435874332) (lf 1482805))) (node (node (lf 40134926016521) (lf 1614019) (lf 67076786634802) (lf 16643981379)) (node (lf 417827) (lf 13758931085) (lf 141303956119745) (lf 417827)) (node (lf 11611185293) (lf 15101272265) (lf 3178845) (lf 11611185293)) (node (lf 3691397158) (lf 1892455) (lf 1335403) (lf 3691397158))) (node (node (lf 2951695242168969052172) (lf 1630279) (lf 140754200477928) (lf 15772319828)) (node (lf 11342749829) (lf 1712209) (lf 3227925) (lf 11342749829)) (node (lf 1450033) (lf 53332555767837) (lf 3342703) (lf 1450033)) (node (lf 35738221912093) (lf 66527500509225) (lf 136350717116456) (lf 35738221912093))) (node (node (lf 12147925125) (lf 468414498119122952) (lf 140754267373756) (lf 136354877866086)) (node (lf 22542605918217) (lf 15101206729) (lf 3195179) (lf 22542605918217)) (node (lf 11879686313) (lf 69825498701903) (lf 123154966773776) (lf 11879686313)) (node (lf 69823350956087) (lf 136904835670185) (lf 1597494) (lf 69823350956087)))) (node (node (node (lf 2483200005) (lf 106115691421873) (lf 17248886961) (lf 139650862661696)) (node (lf 1297089471455658000) (lf 1794243) (lf 17249067257) (lf 1297089471455658000)) (node (lf 1532079) (lf 972894631594852500) (lf 3211591) (lf 1532079)) (node (lf 32988906012692) (lf 9445746397716005126304) (lf 17046683676) (lf 32988906012692))) (node (node (lf 11342520453) (lf 1613893) (lf 2023603) (lf 116561655005256)) (node (lf 1466531) (lf 7449747535) (lf 3195139) (lf 1466531)) (node (lf 4228259887) (lf 6376104027) (lf 3211615) (lf 4228259887)) (node (lf 4228341811) (lf 468430992672604198) (lf 98967321215016) (lf 4228341811))) (node (node (lf 3422724115) (lf 56630687948871) (lf 2056315) (lf 15435874390)) (node (lf 1368103) (lf 53331750363153) (lf 3178785) (lf 1368103)) (node (lf 26941055115281) (lf 12839352759550854397980) (lf 3219847) (lf 26941055115281)) (node (lf 106115557187765) (lf 15638257833) (lf 12080144436) (lf 106115557187765))) (node (node (lf 118757994430600) (lf 128107668906183) (lf 69827243532351) (lf 17046683755)) (node (lf 468400752277372936) (lf 1728595) (lf 3326251) (lf 468400752277372936)) (node (lf 12953460905) (lf 15101321435) (lf 139647641436176) (lf 12953460905)) (node (lf 11732696719620923932718) (lf 1007723) (lf 15033172022) (lf 11732696719620923932718))))) (node (node (node (node (lf 548869) (lf 140200686117039) (lf 13503516619794991923246) (lf 17046683702)) (node (lf 51131384569883) (lf 8560262142083443753096) (lf 69826371108926) (lf 51131384569883)) (node (lf 1044931881915957412) (lf 14698586323) (lf 3309875) (lf 1044931881915957412)) (node (lf 3691421747) (lf 17114587343) (lf 12885426204) (lf 3691421747))) (node (node (lf 13221666949) (lf 9445602264933595480224) (lf 1153052362061512880) (lf 1597526)) (node (lf 12953329809) (lf 6241787981) (lf 17249018081) (lf 12953329809)) (node (lf 4094042157) (lf 5839142982) (lf 3195211) (lf 4094042157)) (node (lf 103366241173652) (lf 1892579) (lf 12886237248) (lf 103366241173652))) (node (node (lf 112161729912964) (lf 13758963909) (lf 1859763) (lf 15772221512)) (node (lf 29139809902597) (lf 14966989007) (lf 3326211) (lf 29139809902597)) (node (lf 11879702695) (lf 4501428942933745877018) (lf 3228003) (lf 11879702695)) (node (lf 12685107355) (lf 8781695141208057757862) (lf 109962437656616) (lf 12685107355))) (node (node (lf 46732801122323) (lf 126457663250626) (lf 2056411) (lf 126458870415456)) (node (lf 56628540137479) (lf 114912858284177) (lf 3309861) (lf 56628540137479)) (node (lf 106114751783081) (lf 14832804045) (lf 10939924496) (lf 106114751783081)) (node (lf 12953559213) (lf 1908937) (lf 123157382692916) (lf 12953559213)))) (node (node (node (lf 1597573) (lf 1581121) (lf 16040911023) (lf 116561118134336)) (node (lf 51131384569877) (lf 745551) (lf 9445881521099197104318) (lf 51131384569877)) (node (lf 1044931881915941000) (lf 50583239802900) (lf 3326271) (lf 1044931881915941000)) (node (lf 3691405331) (lf 53332690051105) (lf 14227767324) (lf 3691405331))) (node (node (lf 1122313) (lf 581699) (lf 811091) (lf 876611)) (node (lf 15101075617) (lf 14027432133) (lf 17248821441) (lf 15101075617)) (node (lf 11879686309) (lf 15101272277) (lf 3342667) (lf 11879686309)) (node (lf 34638307680295) (lf 127558517031076) (lf 1335382) (lf 34638307680295))) (node (node (lf 13892968591) (lf 14295867589) (lf 17114783975) (lf 123159530176596)) (node (lf 11611218085) (lf 16040714439) (lf 3211535) (lf 11611218085)) (node (lf 11745419407) (lf 53332555816989) (lf 3244399) (lf 11745419407)) (node (lf 33539064504349) (lf 66527500755017) (lf 126455112319016) (lf 33539064504349))) (node (node (lf 46732801122309) (lf 44535120453641) (lf 17248788669) (lf 139653010145376)) (node (lf 95668787273890) (lf 14027432137) (lf 3309863) (lf 95668787273890)) (node (lf 11879702673) (lf 69825498701915) (lf 13087408144) (lf 11879702673)) (node (lf 35738356244535) (lf 16712016073) (lf 136351522422836) (lf 35738356244535)))) (node (node (node (lf 2483101701) (lf 35738289143840) (lf 140203773452495) (lf 12885778496)) (node (lf 53328528777233) (lf 1925325) (lf 2105599) (lf 53328528777233)) (node (lf 10994736881380318609442) (lf 121510330671253) (lf 3293509) (lf 10994736881380318609442)) (node (lf 29140480991253) (lf 53332622835744) (lf 876572) (lf 29140480991253))) (node (node (lf 9740061023700435124228) (lf 1630403) (lf 2056439) (lf 16644595832)) (node (lf 811043) (lf 1695823) (lf 17248821441) (lf 811043)) (node (lf 12684992653) (lf 16711950553) (lf 3244381) (lf 12684992653)) (node (lf 4161200166) (lf 56631493189671) (lf 1925283) (lf 4161200166))) (node (node (lf 6493974569610265067656) (lf 47834058006599) (lf 140754200477912) (lf 136353669906516)) (node (lf 12148121765) (lf 53331750412361) (lf 3326229) (lf 12148121765)) (node (lf 35737416622121) (lf 53332555702301) (lf 3252619) (lf 35737416622121)) (node (lf 33538661785629) (lf 1908967) (lf 139649252048936) (lf 33538661785629))) (node (node (lf 14295408773) (lf 468418346611163144) (lf 16779018428) (lf 139653412798566)) (node (lf 26940786663433) (lf 14027399313) (lf 3244331) (lf 26940786663433)) (node (lf 12953460909) (lf 69825364451415) (lf 126453501706256) (lf 12953460909)) (node (lf 69823350956079) (lf 1925227) (lf 13422362678) (lf 69823350956079)))) (node (node (node (lf 4630683653) (lf 141300197744817) (lf 140753462165712) (lf 13423370312)) (node (lf 1297089473536073756) (lf 1925339) (lf 17249067233) (lf 1297089473536073756)) (node (lf 1925295) (lf 990909030104334484) (lf 3260743) (lf 1925295)) (node (lf 29140413874196) (lf 9445746397715736690848) (lf 11275624488) (lf 29140413874196))) (node (node (lf 13490004101) (lf 46734412161093) (lf 2056419) (lf 13422477384)) (node (lf 1859747) (lf 6375989319) (lf 3227907) (lf 1859747)) (node (lf 7449485359) (lf 6241869907) (lf 3277151) (lf 7449485359)) (node (lf 4228341787) (lf 495453140528185382) (lf 11274731560) (lf 4228341787))) (node (node (lf 369322658980069395) (lf 56630687883271) (lf 8523833435) (lf 876630)) (node (lf 30239724216359) (lf 12396576851988690042896) (lf 3244321) (lf 30239724216359)) (node (lf 35737416605713) (lf 15101305051) (lf 3277179) (lf 35737416605713)) (node (lf 12953559227) (lf 16712016103) (lf 13087703092) (lf 12953559227))) (node (node (lf 1270064574820999186) (lf 119311039013061) (lf 69826438225983) (lf 17047576702)) (node (lf 468400752277356552) (lf 5839167571) (lf 3178801) (lf 468400752277356552)) (node (lf 11879653521) (lf 140202833862863) (lf 1335324) (lf 11879653521)) (node (lf 11732696719070832541742) (lf 1958123) (lf 15435874358) (lf 11732696719070832541742))))) (node (node (node (node (lf 155655) (lf 17114341567) (lf 13503584176538449985582) (lf 12885450816)) (node (lf 33537319477269) (lf 647245) (lf 9445881521099734106334) (lf 33537319477269)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3178813) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 1144037465621479630) (lf 548892) (lf 3959857203))) (node (node (lf 13221798021) (lf 1153027620231053472) (lf 140753059315888) (lf 15033172035)) (node (lf 15101075617) (lf 6241755205) (lf 17249018049) (lf 15101075617)) (node (lf 4094009381) (lf 6308945990) (lf 3244363) (lf 4094009381)) (node (lf 99517749035156) (lf 15637979301) (lf 1597603) (lf 99517749035156))) (node (node (lf 1216014783430647814) (lf 14295834821) (lf 1728691) (lf 136352864600136)) (node (lf 10773096719422698307588) (lf 16040730831) (lf 3350935) (lf 10773096719422698307588)) (node (lf 12819243183) (lf 14967087323) (lf 3309923) (lf 12819243183)) (node (lf 1548349) (lf 9076870068535266164902) (lf 116559507521576) (lf 1548349))) (node (node (lf 29139004465157) (lf 1646665) (lf 2056379) (lf 15033262176)) (node (lf 88859811084653856798556166) (lf 15101206735) (lf 3326245) (lf 88859811084653856798556166)) (node (lf 97318524493969) (lf 1008927827197329612) (lf 92368640737296) (lf 97318524493969)) (node (lf 12685058221) (lf 1908905) (lf 126455917625396) (lf 12685058221)))) (node (node (node (lf 13020446852) (lf 35738356162593) (lf 17114718415) (lf 12885606464)) (node (lf 999903581619568782) (lf 876635) (lf 9445881518900173848766) (lf 999903581619568782)) (node (lf 385069) (lf 46734747664404) (lf 3350935) (lf 385069)) (node (lf 92484965266054652776169490) (lf 53332689952801) (lf 704540) (lf 92484965266054652776169490))) (node (node (lf 40134925950983) (lf 680003) (lf 811059) (lf 1925187)) (node (lf 303139) (lf 14832771277) (lf 17249018081) (lf 303139)) (node (lf 12685025453) (lf 14564368585) (lf 3178833) (lf 12685025453)) (node (lf 34088551858214) (lf 15168209060) (lf 15033720928) (lf 34088551858214))) (node (node (lf 113261375783055) (lf 14295801989) (lf 2039929) (lf 126458065109076)) (node (lf 99517145063557) (lf 16040845519) (lf 3244303) (lf 99517145063557)) (node (lf 16040452263) (lf 51133398294557) (lf 3285391) (lf 16040452263)) (node (lf 35738221977645) (lf 66527500754985) (lf 11275165736) (lf 35738221977645))) (node (node (lf 10182836931262867980292) (lf 44535120437257) (lf 17181917404) (lf 15435915366)) (node (lf 1384489) (lf 114912724066449) (lf 3326247) (lf 1384489)) (node (lf 106114751766697) (lf 53332690001999) (lf 116557896908816) (lf 106114751766697)) (node (lf 69823350956091) (lf 16712016041) (lf 139650057355316) (lf 69823350956091)))) (node (node (node (lf 4630585349) (lf 35738289045536) (lf 140203773452463) (lf 15772155968)) (node (lf 53330676293661) (lf 1695939) (lf 17249067233) (lf 53330676293661)) (node (lf 1433773) (lf 990910679573217476) (lf 3342661) (lf 1433773)) (node (lf 33538661720085) (lf 53332488618016) (lf 1925148) (lf 33538661720085))) (node (node (lf 9740205138888510980100) (lf 1728707) (lf 2023651) (lf 17046683715)) (node (lf 1351843) (lf 5436465223) (lf 3162371) (lf 1351843)) (node (lf 1433647) (lf 16711885001) (lf 3277149) (lf 1433647)) (node (lf 4094124083) (lf 61029808136231) (lf 16644333688) (lf 4094124083))) (node (node (lf 7674638256168252850316) (lf 56630687899719) (lf 136905708339416) (lf 139652204838996)) (node (lf 12148056197) (lf 53331750395977) (lf 3277083) (lf 12148056197)) (node (lf 26941189333009) (lf 51132995575837) (lf 3187075) (lf 26941189333009)) (node (lf 11658630518499585720348) (lf 16712016103) (lf 12080037940) (lf 11658630518499585720348))) (node (node (lf 14295670933) (lf 468418346611146760) (lf 17181671612) (lf 16643981419)) (node (lf 468400752277372964) (lf 15101206673) (lf 3260715) (lf 468400752277372964)) (node (lf 11879686289) (lf 69825364418639) (lf 15771762704) (lf 11879686289)) (node (lf 69823216705591) (lf 909419) (lf 14227767350) (lf 69823216705591)))) (node (node (node (lf 4630814725) (lf 106115557105825) (lf 140753462165680) (lf 14227767363)) (node (lf 1319057) (lf 1053962173398220994) (lf 17249067201) (lf 1319057)) (node (lf 1053944579064430754) (lf 990910679573102740) (lf 3293511) (lf 1053944579064430754)) (node (lf 32988905898004) (lf 9445746396616225063072) (lf 12080930868) (lf 32988905898004))) (node (node (lf 11342585993) (lf 46734143692805) (lf 2056403) (lf 123158724870216)) (node (lf 1351717) (lf 7449731143) (lf 3252619) (lf 1351717)) (node (lf 4228243495) (lf 8255152219) (lf 3318163) (lf 4228243495)) (node (lf 8254906427) (lf 135805189808295) (lf 105564391079976) (lf 8254906427))) (node (node (lf 1220629) (lf 98531217785703672605851654) (lf 8523833403) (lf 1925206)) (node (lf 30239321546759) (lf 12396644407632502292496) (lf 3178789) (lf 30239321546759)) (node (lf 35737416572945) (lf 14832853205) (lf 3309947) (lf 35737416572945)) (node (lf 12685107381) (lf 15638257865) (lf 109963242962996) (lf 12685107381))) (node (node (lf 1270064576834273307) (lf 114912455598217) (lf 69827176546398) (lf 139654620758136)) (node (lf 97318121824421) (lf 6107603027) (lf 3211569) (lf 97318121824421)) (node (lf 12953460881) (lf 15101321423) (lf 11274616860) (lf 12953460881)) (node (lf 12953575611) (lf 1925347) (lf 876598) (lf 12953575611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc82230c3fb08c1 0xdbc190468184ae 0xbf4191468384b6 0x804102811e8d0b) (w 0x81621484828403 0x1a1e1dd842f0365 0x6ba344c257064d 0x31c08a81f901ba)) (q (w 0x12e425f84df09ea 0x1a2e00484b7097a 0x1a3621c843f090d 0x6c2347c46508dd) (w 0x10c419146918856 0x1a560c281b08d27 0xc3234bc46308dd 0x10d4237469985fa))) (q (q (w 0x7fc101811e8d37 0xcc419b863a83ff 0x191c19786548d3b 0xcd431f469f8d3a) (w 0xccc32346a1866e 0x11ca351c6a10cd6 0xc62352c4630932 0xbf4190431980ee)) (q (w 0x124c253861a8d4f 0x1aa634b861a894f 0x1492355c6970ba9 0xa4426686ad8ab6) (w 0x160028001008e 0x1a92357c46308e5 0x82c08f46b183c6 0x18fc197864c8d67)))) (q (q (q (w 0xccc196863a8d6b 0x126430c46b58d6a 0x1162253c4a70cfe 0xcbc30646b787e6) (w 0x10a423f46b98c16 0x90e12183168d77 0x1af630583330c21 0x120a35fc46308e1)) (q (w 0x125c35746c183e6 0xfb61f684588d87 0x17b2362c16f023d 0xe7a363c5df066e) (w 0xccc2c846c985e6 0x6140ce46cb8b16 0x61c23f81fc8d9b 0x110423841fd8856))) (q (q (w 0x17bc03b86568d9f 0x13e429f852a8da3 0x47a369c1150522 0x7941fe86d58822) (w 0x104420f46d783ba 0x1b6e0f184728db3 0x1b760508207044d 0x13ee08a84c709f5)) (q (w 0x88236fc2050641 0x8860f180cb0402 0x3a370c12d023d 0x198231ac5b70c6a) (w 0x1762371c63d066e 0x1832372c5e5015a 0x422373c64d015a 0xc3a374c0b70172))))) (q (q (q (q (w 0x117424146eb85fa 0x1bbe218830e8ddb 0xe7227cc4f90229 0xa7a378c0a30702) (w 0xe7c16583470562 0x5ec11346f3873a 0x1bde10283228deb 0x18962d68625001d)) (q (w 0x1be61f8817b0215 0x6ba37dc2470635 0x25c2c646fd83e6 0x1c060c281988dff) (w 0x66a381c2470759 0xdc419047058862 0xa44356854a8e0f 0x1c2605f83aa8d5b))) (q (q (w 0x1bf4385c42b0d81 0x862387c3710e1b 0x6140d7471183a2 0x1c5623184868e27) (w 0x47a38bc23b0751 0x11b418e471983ce 0x111e0d381ab088e 0x3e2236c1df0e31)) (q (w 0x7ac0d74719803e 0x1c7606d81b28e37 0xc2a38fc2fd0e0d 0x3441d547218476) (w 0x1c9604b83968e47 0x47a262c4c70989 0x1c5c18544c78262 0x12e428882408e2f)))) (q (q (q (w 0x1ca614885230e4f 0x1cae0f5845b0905 0xc32396c1f30e25 0x1cc61a9872f80d6) (w 0xe5a399c2530e0d 0x11ac08f473585b6 0x1ce60c281b28e6f 0x2239dc2d3072d)) (q (w 0xc3225ec4bf097a 0xbe420e44bf8862 0x12fe25f819c8e7b 0x47a39fc4fb0aa5) (w 0x6140cd40eb81d6 0x13d627a81148e83 0x47a293c5270521 0x7442cb41db83b6))) (q (q (w 0x1d1621584828e87 0x12e625c84b70011 0x12de0048727096d 0x1cda393c3530725) (w 0xe0c24847378802 0x7442cd474788d2 0x1d2e1a985808e93 0x16123a6c4630911)) (q (w 0x7bc39f474f8e62 0x11fc2418143080a 0x1d460e8858c8e7f 0x1d4e0c286fd0cad) (w 0xc9a3aac1d10b1d 0x93c1d6475786e2 0x1d6e1b883928eb3 0xc5a3aec24f063d)))))) (q (q (q (q (q (w 0xdc42ea475f848e 0x82424847618b92 0x1d9625184528ec7 0x1d9e03583530d31) (w 0x1623b4c0970b1d 0xe4022476b807e 0x66a3b6c05900ae 0x1b042c2476f80d6)) (q (w 0x11ae23587628ee3 0x1ea027c14d009d 0x1d8e19b814d8086 0x76a3b9c081011d) (w 0x5f43b541db83c2 0x1dd605f819e8ed7 0x1dde192842d0771 0x1de623181e308e1))) (q (q (w 0x11c4220812d0345 0x1df602480588ef7 0x47a3bfc32b08a9 0x4b40d54781882e) (w 0x17c0d247838452 0x1e1e1c0848a8f0b 0xef23c4c42d0775 0x5ac113478b81c2)) (q (w 0xd8c175839e8f1b 0x8a40ba81fe85d7 0xe9c18d478f8446 0x1e4622081a4874f) (w 0x19023c9c7890649 0x1b823cac3d3079e 0x11140d146e1828e 0x111622281a68f2f)))) (q (q (q (w 0xf0a262c4c50011 0x5442114799889a 0x9da0a8c16b044e 0x95c192479b8066) (w 0x1e7e1f184588f3b 0x6aa3d0c2570779 0xf9421347a381ae 0x1e9e39b84888f4b)) (q (w 0x1ea605381ff044d 0x47a3d5c3e308a5 0x1cda3d6c1e503ba 0x1ebe247848b0822) (w 0x1134204846b0d66 0x7840ba822888d7 0x1ec621e83ae8d67 0x82424547b388de))) (q (q (w 0x69239bc737023e 0x123a367c1e30d9e 0x1062246c48d086a 0x8d4132441987fa) (w 0x98e11a826284cb 0x3b2128c23304a1 0x2dc06c40ed8172 0x123e05b86e081b3)) (q (w 0x39a074c0b101d1 0x2cc0c740e78162 0x9061158240831f 0x101a12fc22d04bd) (w 0xfdc202440787ee 0xe8e1fc83a2880b 0x322063c0af018d 0x79c3bd40c9815e))))) (q (q (q (q (w 0x1bce11986f28dc3 0x7f2110c0b70441 0x2bc34541fd830a 0x130e2618008815f) (w 0x2225dc4bb0011 0x13c408a40098982 0x13c627981148983 0x63a08ac4f70229)) (q (w 0x148c148418f8a0a 0x13de292829089e7 0xa42282c5290521 0x14b414845238a56) (w 0x14962a283a28523 0xe8a294c5490745 0x151c1d1452b8a86 0x14b62ae84608747))) (q (q (w 0x11822a1c56108c1 0x157c23045458ab2 0x14662ab851888c3 0x13ca260c5570981) (w 0x156c27044f38aae 0x12ee2ad84ba89c3 0x13da278c55b09e1 0x156c29544f78ab6)) (q (w 0x15162ad85448a57 0x138a269c55509a5 0x155427544e38aaa 0x14962aa852489d7) (w 0x1472289c54f0a25 0x153c004451d8a9e 0x4562a781148013 0x1452282c54f0a09)))) (q (q (q (w 0x14fc28f45158a7e 0x130e29f84c28a3f 0x1432291c53f0a45 0x143c273450d8a1e) (w 0x136628784d889cf 0x1352277c50f09dd 0x143c28544d58a1e 0x140e28785028a17)) (q (w 0x3a287c631001d 0x8dc0074297852e 0x8ce119800e846f 0x3a11ac235001d) (w 0xa4c00742398472 0xa6e14d800e8527 0x3a29fc5c3001d 0x188400745478c3a))) (q (q (w 0x153e304800e8a93 0x3a2aac639001d 0x18ac00745578be6 0x156e314800e8ab3) (w 0x3a2aec5dd001d 0x1624007455f8ada 0x15862d3829e801f 0x1582006c00d053d)) (q (w 0x16d4287429f8b6a 0x8e605e82388a1f 0xe8a294c0b50a51 0x2d429543a3816a) (w 0x2d605a85248a57 0x151a292c59d0a7d 0x16ac2a4453f8b52 0x15262d2854e8a8f))))))) (q (q (q (q (q (q (w 0x155a2a7c5b90aa9 0x16c42ac45558b46 0x15662d7855a8aaf 0x157a2adc59f0ab9) (w 0x15f4007455d8aca 0x157e24c8778801f 0x158633c800d0c69 0xf94179824b0509)) (q (w 0x119c0b981e88acb 0xf9c23b846f084e 0xbcc1f882828adb 0x177c12b85e68b13) (w 0x170e204841e8b4f 0x96425e45dd87c2 0x17ce19183270606 0xc72304c233063d))) (q (q (w 0x1bbc0cd461d8476 0x18a6231848a8c43 0x6c2315c36d0dd9 0xdb41c94631831a) (w 0x18d6103860486db 0x15a239c46708e5 0xd341b646398096 0x116159804486db)) (q (w 0x90a159c0e10775 0x342a4424386ca 0x1bb606f81b28d17 0x1de633e800d0a9d) (w 0xc323bdc4990c51 0x62c21947b58692 0x1ee624c86be8f6f 0x1eee1fd83f70901)))) (q (q (q (w 0x13f60b184c109f9 0xb7616e84f30a5d 0x14be0c581f7035d 0x1ef620484950e29) (w 0x11b23dfc2db0c15 0x1f0605c83fd029e 0xeea3e1c4050901 0x4e40da47c5885e)) (q (w 0x4ec0d747c78276 0x7ee0df81fa8f93 0x17c23e5c2d50a4d 0x12ac30347cd8956) (w 0xfec1fb847e8c0f 0x1f4622f84828f9f 0x1ac433d47d383de 0x12ac30d46b18c2a))) (q (q (w 0xaec23f47d5892a 0x8ca15dc373072a 0x6c07c47d7804e 0x1f5e05b87d68fb3) (w 0x1012345c6170d15 0x5dc211454d8a9a 0x1f760bf857a8fb7 0x1c523efc45f0901)) (q (w 0x79c35f47e1881e 0x1f6e20187da8fc7 0x1012357c4950d5d 0x56427c47e58aa6) (w 0x7d410b47e782aa 0x1f8e24a87e28fd3 0x1fae32f800d0c49 0xc2a3f6c7d30da5))))) (q (q (q (q (w 0x1c2c0d842ff85fe 0x5ac10087a68e17 0x8923d3c49f02ea 0x170a052c17f014a) (w 0x127c20487a707be 0xb8c17685608fdf 0x1fce23384708fe3 0xe4a3fac46d08e1)) (q (w 0xb3424847f78692 0x5d40b5811e8ff3 0x2ec05b81a28ff7 0x1ffe22081a68ffb) (w 0x1a5a385c1f30e15 0x82c244480186ca 0xc540d448038822 0x7c407181ae862b))) (q (q (w 0x201e1658262900b 0x1c9a404c1e30349 0xb841ce4727812e 0x1cc03d42e186fe) (w 0x7843c1480b807a 0x1b3a0f0c4a10402 0x12a423744a1895a 0x20361b0831e8f07)) (q (w 0x1e9e22684090f4d 0x1d32040c1c50101 0xe403d480f8932 0x20461f184568073) (w 0x88a409c3690721 0x173240ac6b30402 0x1b7240bc5c5079a 0x11141d64819893e)))) (q (q (q (w 0x20763c486809037 0xeaa40fc0d50755 0x126c3d54821874a 0x20961d283a89047) (w 0x91c18f43d787ae 0x20a625187aa904f 0xca43af469b8d36 0x1d7e1b084768653)) (q (w 0xe72415c2f3084d 0xd04186439d85e6 0x3840d943418676 0x20be1b88726905b) (w 0x161a418c4110919 0xcb418c458780d6 0x12a417b839a8633 0x8bc11683249067))) (q (q (w 0x20de13083c0906b 0x121a41cc0d10355 0x1c1a41dc44d0812 0x1eda41ec22f045a) (w 0x127437847b78372 0x20fe0e8819a8de3 0x210e0c2884180d6 0x8bc11683250c45)) (q (w 0x8bc2c3830e8c47 0xe0424645878456 0x103c1c2848c908b 0x118c0f28470908f) (w 0x212e23188029093 0x1142426c0a10445 0x7cc10a484f8896 0x214e206842090a3)))))) (q (q (q (q (q (w 0x116227fc4ff02c1 0xc82259c3350966 0x69a116c22f045a 0x12bc22c422f81a2) (w 0x215e12383a890ab 0xfb2387c0e10e1d 0x61441f43ed866e 0x12b40568398907f)) (q (w 0x216e0bd842690b3 0x209a42ec1490839 0x28c1cf482780ee 0xf601e856490bf) (w 0x1b6a2b2c3a50759 0x7cc1094861895a 0x6140f981b090c7 0x219e1a4839690cb))) (q (q (w 0x212a434c4a308b1 0x91c412484b892a 0x21b602f874090d7 0x852437c413083d) (w 0xcbc4134871812e 0x21ce24a8696904f 0xa1243ac4430751 0xf54412487785e6)) (q (w 0x21e62548476904b 0x115243dc49308a9 0x10c142487d8662 0x22061b0831690ff) (w 0xd84441c4970d2d 0xf761ee8764910b 0x6ca3b2c37d0fc1 0x342a347e18d26)))) (q (q (q (w 0x59436248878ca6 0x1b1622683c082cb 0x1b4a444c2630789 0x362445c1f703f2) (w 0xea4098888d804e 0x10f4448c3ab111f 0x224e251847708de 0x422117c05f045d)) (q (w 0x131244ac10d028a 0x1e1a44bc06500da 0x1a4c0d84899892e 0x10c197807a9137) (w 0x138c37680c6913b 0x227e27c84f50986 0x22860d9802b0649 0x1bda451c2b704bd))) (q (q (w 0x1a1237bc1f306e2 0x6cc2d048a586e2 0x1a62058c0b30162 0x12a420e40b380be) (w 0x1aee35d83228b43 0x1e1a453c0d11041 0xdc419148a9889a 0x22b605082289157)) (q (w 0x22be204844d0e99 0x1232458c1c708e9 0x113424548b386d2 0x76c100878c916b) (w 0x101a0edc8150d66 0xd2439046ad8d5a 0x1b2619986c8902b 0x11620a6c3330299))))) (q (q (q (q (w 0x10443d648b78662 0x1df60b3877c9173 0x10ca45dc2c5073d 0xa941ad48bd88ba) (w 0xadc2148706917f 0x9c12842b78576 0x230601682768577 0x2d21d1c2310745)) (q (w 0x8c429440b58462 0x8c6118852a8a53 0x22ba295c4991091 0x112443d4849892a) (w 0x1a6e251869a90f7 0x1a3a01ec3330079 0x1f54354468f86be 0x88624c8220915f))) (q (q (w 0x1fba304c0770c11 0x127c0ed47ef889a 0xf1421b83c683b7 0xf1e2248822878b) (w 0x224a3f7c2950fdd 0xdc4340482387c6 0xd2c1a882909127 0x205e3ca88168697)) (q (w 0x12da461c5290865 0x125c38a44b78162 0x231e0bb8426918b 0x1cda3dac7b508dd) (w 0xac415d48c99096 0xea4466c3ab1197 0xcc419b88cf8d36 0xf8c2298459086e)))) (q (q (q (w 0x95c1dc44538946 0x9c417d861c8773 0x126445a42fb8642 0x79c23b461d88c6) (w 0x13dc29d8378916b 0x234e31b867b11a3 0x1ba46ac18d0365 0x235e05884b909a2)) (q (w 0x32246cc1230191 0x1cc01c48db89be 0x237620b84908073 0x1dc41cc1e31071) (w 0xf241fe878091bf 0x342ae4781889a 0x22ec1cc48e18aee 0x238e24987149177))) (q (q (w 0x11fa3c3c2070f0d 0x1202472c45d06ea 0x148412f46918d22 0xe54152839291cf) (w 0x1cfe058873e91d3 0x2225cc0b10971 0x2c425d40098162 0x131605884c48977)) (q (w 0x130a25ec0b10979 0x2c427c44c38162 0x13ee05884fa89f3 0x130227ac0b109e9) (w 0x2c427844c18162 0x456058811489e3 0x1fb22f9c0b10be5 0x2c436947ed8162)))))))) (q (q (q (q (q (q (q (w 0x1f9e05887e68da7 0x222a27ec0b109f9 0x2c444b488b8162 0x2c6058889e912f) (w 0x14da44fc3310cc1 0x22fe45f88eb8a0a 0x57616e815d0da5 0x132216ec12d0841)) (q (w 0x130c27244c98972 0x112447148ed818e 0x23be1b8848491c7 0x23c6334800d0ab1) (w 0xa42479c2ed0839 0x7b43f348f5898a 0x9c247bc2150432 0x11da47cc2d504aa))) (q (q (w 0x22e440748fb8562 0x3ae05c80ea9173 0x6640cd801b11d9 0xddc12a832091db) (w 0x96444b852891fb 0x46c0f448ff84ae 0xdac293411b822e 0x4f4202490186de)) (q (w 0x1d4197831e827b 0x3b41e442498492 0x240e0bd85d0863f 0x24161fe82f30839) (w 0xeaa483c40108e1 0xffc14a83a90576 0x86c10e89069213 0xffc1ec88568437)))) (q (q (q (w 0x242e1ea83c2843b 0x3f205ac0b50a4d 0x3840d7490d8066 0x244607080fa921f) (w 0x1cf2487c185121d 0xa6414a83fd02fe 0x240e1e789028e7b 0x2422489c3ff10ad)) (q (w 0x116413e873d0656 0x12c41f183a9083a 0x1912195c3ff07fa 0x5fc4708153121a) (w 0x2fc14a829d0532 0xe5a39ec3ff0756 0x23c42cb809506a6 0x194c14e82950532))) (q (q (w 0xb4c39e89051226 0x23842e883fd083a 0xa5414e829902fe 0x241604a83968e7b) (w 0xcc07d80e10c01 0x54c39e83e50c8a 0xa640bf88e10ba2 0x19e44818295053a)) (q (w 0x1ce2195c4ab0656 0xbf4397473981c2 0xcae0bd832a8e7b 0x194a481c25704e1) (w 0x11342444909843a 0x1c7e38f8908921b 0x19c2473c4c511cd 0x11ba484c32b07aa))))) (q (q (q (q (w 0x78c48349158802 0xeac44683a8920f 0x64c1ff8119122f 0x194329491982f6) (w 0x247623d84329237 0x203a484c9091231 0x237c329480f889a 0xda412980ed0d4e)) (q (w 0x113424886c50786 0xffc08e83fd0802 0x246617e83248d4f 0x94c07688df0ca6) (w 0x17ac08e83c30782 0x19c41fe83ff1212 0x202c287491f8656 0x28414c82630666))) (q (q (w 0x68c040808e8a1f 0x3b40bc80ff009e 0x86c14e8299023a 0x10ec05089090bd6) (w 0x98c38f88f0809f 0x13c1e282530a1e 0xff414a8299053a 0x24242f586a70cfa)) (q (w 0x247c10d832b0ce2 0x2064058234809f 0x2041998387009d 0xf0c444844d0cbe) (w 0xa7414c85b507fa 0x284195867107fe 0xefc48f865e809f 0x13e1958671009e)))) (q (q (q (w 0x13c131827b0101 0x13e05082990b6a 0x13e02789090bd5 0xf241e0810101d9) (w 0x19c41ff811d07fa 0x2022027c04f0656 0x17ac03b804f0876 0xd9c23a404f9212)) (q (w 0xa542008907095a 0x17ac0278081853a 0x24242f581e31212 0x5e617b85a0809f) (w 0x464027818107fa 0x3b41e2421b823a 0x19a213dc11d07fa 0x9ec129821b0eae))) (q (q (w 0x212213dc65f0cfa 0x165c04b821703d6 0x54c10d866904f6 0x86e1ea804f0c2e) (w 0x25c2cb427b87b6 0xa661ff8722852b 0x86a14ec745035d 0x1d0c109432b8532)) (q (w 0xe1e027861702a6 0x7cc33e844d0921 0xefe1fe840103d6 0xefc19583870bd5) (w 0x86c1ed804f0c2e 0x7cc36f432b8c02 0x19f21c3c44d0cfa 0x201c19543bf8e1a)))))) (q (q (q (q (q (w 0xff413d83c48783 0x40436283be84f7 0xff4300827b01b6 0x86c027861707fe) (w 0x1f82080c32b06d2 0xcac06d865f06d2 0xe1c1e1421b8c02 0xf7c32f86010436)) (q (w 0xda408082530782 0x185c1ff83fd0656 0x5f42bb4101809e 0x2fc3a181988437) (w 0xa642f581850756 0x13c30b83ff0c02 0xa66102868084f7 0x6041fe81790cd1))) (q (q (w 0x13c13d811d0232 0x194c417859682f3 0x13c30b81791226 0x31407e432b8cbe) (w 0xefe1b88688870f 0x5e419586450cbe 0x10720bcc1010ce2 0xcae1fe82f7093a)) (q (w 0x6d21e0c3ff0755 0x20721ffc60103d6 0x2fc1e0449184ae 0x54c30080e101ee) (w 0x40433885d1079e 0x132401b43c184f6 0x132612e8792806f 0x121a287c3491229)))) (q (q (q (w 0xff420084491026 0x126c20e82d30a1e 0x19a41e0867907fa 0x6040bc867d0656) (w 0x13c08e811904f6 0x180407083fe8233 0x124208ec1010ce2 0x197c300817981c2)) (q (w 0x4741fe848d06d2 0x4641e581010ce2 0x4741f28644823b 0xfac2e8411d8232) (w 0x197a0c0c119023a 0xff424683690d12 0x86a13dc1010ce2 0x9ec0f582170132))) (q (q (w 0x185c0a981810c8a 0x106c08e85d1009e 0x106c08c411d8232 0x86e1f381188303) (w 0x9ee1fe81eb1089 0x180407087c5035d 0x95c13d81010ce2 0x191408086710cbe)) (q (w 0xf2c10d85d107ca 0x47433481810232 0x4761f385d08233 0x60607081f30369) (w 0x19c4300821b0ba2 0x19f402786170202 0x2fc0cc404f8232 0x46607087a08203))))) (q (q (q (q (w 0x1b4a10dc02301b1 0x78c040427b8546 0x1fe0de807e8103 0x9c20dec1eb0429) (w 0x13e2195c2b9057a 0x6d21e0c1f503de 0x13dc2a584050282 0x19c21ffc62f07ea)) (q (w 0xcc1ea827504ae 0xbcc17b86450aee 0x12a420f842305a6 0x107a20dc04f07fa) (w 0xff4254841b023a 0x47632f8669009e 0x84c07e80c10781 0x66220dc15f0066))) (q (q (w 0x12a420f44498246 0xf2c334804f07fa 0xa54474411d823a 0x18ac38382bf07fe) (w 0x6040f98205090a 0x47433e83710c02 0x12ac48342958ba2 0x180214ac2950c2e)) (q (w 0x47433e83710e16 0x185c46f808087ff 0x246a040c29507fe 0x6c06080b1043a) (w 0x18bc1fa87410332 0x38446a421d830a 0x6c06086710162 0xfd43a08199043a)))) (q (q (q (w 0x13d210ec1850c5e 0x6c06086450be6 0xfd43a08199043a 0x61408e83710c5e) (w 0x9d210ec1f903ee 0x12ac11242958066 0x13c0f5821d038e 0x28404085eb0cfa)) (q (w 0xf1210ec3ff0c2e 0x19c412983f587aa 0x81448780db0e0e 0xff4300821d0e26) (w 0x17ac08e867d06e2 0x89a10ec5d10102 0x1c7437c44878956 0x121a24dc1850086))) (q (q (w 0x107a243c04f03d6 0x1a04255867107c2 0x126c3228487040a 0x13c1fe80a10c02) (w 0x17ac08e867d06e2 0xffc30b821d0102 0xd2439285968103 0x1254211846f05a6)) (q (w 0x20402783fd0802 0x206208ec617023a 0x13e040811d009e 0x1322040c1eb1165) (w 0xf9c08640e581ca 0x8760788198823b 0x1cc21fec2130e26 0x197a1ffc8410862))))))) (q (q (q (q (q (q (w 0xac07d404f809e 0xf02200c25f0052 0xc2a243c21903a6 0x974192449b896e) (w 0x90419d82fe8a1f 0x10ca17fc5170522 0x14dc1ac4577867e 0xa341ac45978a0a)) (q (w 0xddc09e87de8b6b 0x14f41bc45d18782 0x18060f185848bd7 0x3a20ddc1bb031d) (w 0x4e607c80fd0272 0x187230bc02b01f1 0x4440c7461d840e 0x116c23f462b8192))) (q (q (w 0x43c074462f88ea 0x4e446c80c901f6 0x1916151839681d3 0x194e22f83b70901) (w 0x197e23784630b35 0x3a2334c4610865 0x12ec26184e909ca 0xa4411e88e68ce3)) (q (w 0x1a440da83f701be 0x20d41ba81f30302 0x19e617e8325057a 0x3ee07c88d901f5) (w 0x12da33ec12701f9 0x85a353c01704d2 0x7440cf4487890e 0x76408a85088dbf)))) (q (q (q (w 0x342ad4115824a 0x1c3625486c88a13 0x113420b820b0e99 0x179444185ee8e3f) (w 0x32606480f68e47 0x95c0708719096d 0x95447a47198d4e 0x78c1144725847e)) (q (w 0x1d5e0568743896a 0x68c1118467091d 0x78c43084ad0e86 0x1e4e0dc8432891f) (w 0x23d23d0c3d90751 0xd3e034834f06ae 0x3f23e2c0130fb1 0x10ca3ecc0130036))) (q (q (w 0x1a5a404c3fb07f2 0xa42409c4970692 0x55c27a4819847a 0x3040e7819e82af) (w 0x1c9447f88bc903b 0x20d603282fd047a 0x19c2430c06b0b09 0xf942d34671803a)) (q (w 0x22261d783b1074a 0x22ce13482570271 0x4a407e8053006d 0x664029c623024a) (w 0x7dc27a80470182 0xa8c473890f03f2 0x145c41a8241050e 0x1b425e84cf112e))))) (q (q (q (q (w 0x614404862300ca 0x7dc3e8412585fa 0x61406080ae8253 0x145e0358590899f) (w 0xf5420483a50d89 0x144c12a82408d8b 0xd64299853709e6 0x95c05a4513854e)) (q (w 0x148c33440b584aa 0x55a41ac255016a 0xf941d8415782b6 0x95c134867082b7) (w 0x16d614385b48ce3 0x15da028c05102c5 0xc3c15387250746 0xbf40c28809061a))) (q (q (w 0x37427a416384ae 0xa9c25b457781ee 0x126a45ec30d061e 0x150a143c2870b6a) (w 0x314366449b8372 0x1f9c2bb48d980da 0x6140cc81cf0392 0x23d607987128aef)) (q (w 0xa1a40cc8190615 0x11b2143c4c50a72 0xebc21b80bd1096 0x212e02784711112) (w 0x17a2444c1bf0865 0x1e4c0cd46b18d62 0x2d43928189106a 0x1a9c1c3479385fa)))) (q (q (q (w 0x56c3054387896e 0x241e0ad858a8d4f 0x166a484c8730bdd 0x1b6c354491390e6) (w 0x2122354c7d51212 0xd2443946db840e 0x61e0c387e6922b 0xc323c9c2590f25)) (q (w 0x67248dc2fd122a 0x40628387030e 0xe1e3c987290006 0x1dd60e387750f65) (w 0x11da48fc8790952 0xe1c19247758eea 0x247c336836f0a46 0xa9c11d891b0cf6))) (q (q (w 0xc3418783410692 0x1c921c3c62305fa 0x1b52392c23d04b2 0x10dc3d787150386) (w 0x56c1d480b70262 0x13c231847107ca 0x13a40ca88b28dab 0x9641a184bb0866)) (q (w 0x162c192872511fe 0xda431182fd0daa 0x165411d806500da 0x2454185849500d6) (w 0xccc1ce419585fa 0x1a140ca8386873b 0x1a141c3806b0b36 0xc940148616832b)))))) (q (q (q (q (q (w 0x21040c38212870f 0xf0429b835903a2 0x199a0c3c5230a0a 0x8ec1538187123e) (w 0xc34187881d0692 0x65c20d82de830f 0x1c94017838704ea 0x13dc39488970a62)) (q (w 0x1b417e82910a46 0x57c04d42df80ca 0x65c1e08213042a 0xe742c543598182) (w 0x106e2c880a30952 0x1ac31182df047a 0x11bc23288e085bf 0x28c419839b05ce))) (q (q (w 0x1e6c20d44e98952 0xd24342836909d2 0xa942c882fd0616 0xb7c18585970542) (w 0x61c03583690b2a 0x1a141b8837506ee 0x61e17e8623032a 0xc3c1a4823b0ee9)) (q (w 0x1f5417e8195861a 0xb7e03585828543 0x12ac30842a18542 0x8ec3ba841b8952) (w 0x1416186830f0692 0x1412298c7250649 0xbf4150837105be 0x19b20c3c685030e)))) (q (q (q (w 0x125c30842a1895a 0xa8430d45058932 0xbc13a42a18a0a 0x14de458819a8a0b) (w 0xe8a289c5130649 0x37421982c1077a 0x2c429681630522 0x130c45e84c5099e)) (q (w 0x734042805d0012 0xd04450880911b2 0xc3c15381850336 0x1b3406082fd061a) (w 0x1ca43c98324810b 0x214289836f06e2 0xc341878341054e 0xbf40c2880911b2))) (q (q (w 0x7b447a8274810b 0x150c15e82b9050e 0xd641a1854106f2 0x15dc41685290866) (w 0x130c44b806b1012 0x19425c84db097a 0xbf40c288a1010a 0x239a0b1c8d90c46)) (q (w 0x101a1acc1b301c2 0x38448783bd0286 0x10cc47f83a3080f 0xa34144834305fe) (w 0x154c17e81851012 0x10cc0df85428a27 0x61438983bd0a52 0x66424d8432837f))))) (q (q (q (q (w 0x6fc07080f30a52 0xae4160828704ea 0x15040c28379057a 0x225c0358513037f) (w 0xa1e17e80650986 0x2bc0fb845f0381 0x2be0c280c1032e 0x384487847d0779)) (q (w 0x43c0238052832f 0x14a421981b903b2 0xa8c0578199032e 0xddc03e8291047a) (w 0x274143812506ea 0x1ac17e81851012 0x12e428384db112e 0x12ec266800909ae))) (q (q (w 0x6fa023c62300ca 0x19444b806b05fa 0x1f623d88c280a7 0x2760d981b101c2) (w 0x11c185833b00a6 0x1a14042889702c6 0xbf40c288a111b2 0x241a023c623030e)) (q (w 0x150c0dc8199017e 0x101c0c285290866 0xc2c11d823d06b2 0xdc41b589010696) (w 0x12f42a9804706de 0x2140358065112e 0x202446c86850c46 0x61c17e81851142)))) (q (q (q (w 0x122c2268592808f 0x1024485405388c6 0x9ca042c44d074a 0x3a2057c259005e) (w 0x3a6192879d04d2 0x194c192410f8482 0x4e427b853b06f2 0x3e4311852309da)) (q (w 0x1410a8050824b 0x6dc092838b071a 0x6ec07e81110226 0x7c00b8019031e) (w 0x1404288810f0006 0x148c27984e509da 0xc3c15383410c46 0xc92001c2fd061a))) (q (q (w 0xbf40018005857a 0x66272862a8007 0x90415e82b90a09 0xe1c00c85150a46) (w 0xa9c00180070002 0xbf4186830f0682 0x17fc02386850c46 0x6615388d08007)) (q (w 0x14624a84a90cd9 0x6631180050031 0x46c23380b7098d 0x13c23b846f0f66) (w 0x1ecc06b8554821f 0xd24087823b0692 0x1792088c20d0476 0x24c24341138952))))))))) (q (q (q (q (q (q (q (q (w 0xf043ef411b82be 0xc940ac87e7076e 0x5c09c80fd01f2 0x1562092c4ed003e) (w 0xce42b9809f0072 0x113c08881130952 0x165c08d8047060e 0x148c092872904ce)) (q (w 0x188c342837705fa 0xc4048019054e 0xc3418786850682 0x964192401985fa) (w 0x14088c7290073 0x78c43c41138002 0xd242eb85fb0be2 0x44c00c82fd061a))) (q (q (w 0xc3c1a0830d054e 0x1a1402380031012 0x244a001c2fd0c46 0xc3400cc34906a6) (w 0x1a14001837105fa 0xd2443986048007 0xd8c3b28508824b 0x17bc24b872306ba)) (q (w 0x3a209cc04f0bca 0x17d2074c4e509da 0x10720b1c4950daa 0x19c41924187859a) (w 0x23220c7c62305fa 0x2fc1d78437017a 0x58c3f1818f070e 0x18c11d82fd092a)))) (q (q (q (w 0x181402785d70b06 0xda417e81250616 0x44c29180e8824b 0x188c17e801d047a) (w 0x74311872901d3 0x63e21e83a882c7 0x3a4051839d0be9 0xdd41b485ff0bf6)) (q (w 0x12a42fd40e986ee 0xd3a074c0e9036f 0x2bc2fa41b980c6 0x28c2c1839d0372) (w 0xda431185ff0bf6 0x3a40db82fd0616 0x11c342812506ee 0x25c2c140e98006))) (q (q (w 0x58c1518397024b 0xdac1b783090bfe 0x58c00c830a82c7 0x88a00cc37105fa) (w 0x18d40f180a10932 0x175c00c85f10c0a 0x1a1400180e906e2 0x20cc2b44003808e)) (q (w 0xddc2cb85230236 0xd241b480a30e46 0xa9c1a085e90bca 0x6617e830d061e) (w 0x169c074c4030f15 0x81c226848d0bce 0x46e25684630f0e 0xc940d880b51239))))) (q (q (q (q (w 0xddc14884c5031a 0x177c11f811b0bde 0x642ec88590666 0x188c2f285e90226) (w 0xa9c1a4834106d2 0x6617e830d061e 0x21cc08dc8250ce9 0x58e15e82c10f16)) (q (w 0x234c46888830ccd 0xbc41cd41b782c6 0x1f9a0ddc0a309d2 0x5c07e81590ba2) (w 0xa442a884c5003e 0x6fe1bb81130a46 0x7cc0c086310f76 0x23420dbc23b036e))) (q (q (w 0x58e31186b102c6 0x7060c6891d0c61 0x131411f825f0649 0xddc17e83a30382) (w 0x7c00b80f883b3 0x11ba143c8d5098a 0x3840ec42b98836 0x13dc148851b050e)) (q (w 0x188c17e81130a46 0x28c24741d986ee 0x202433386150306 0x640db816303b2) (w 0xa9c11d83490682 0x188c17e830d061e 0x2142f34019809e 0x1c9447341638bde)))) (q (q (q (w 0x4c13b41b7803a 0xa84367861a83b3 0x2b40f082228583 0x10ec3bd41e1809e) (w 0x14ac0f18201034a 0xce602785af0c22 0x4e20f0c1e303c1 0x17bc13385a7089a)) (q (w 0xa601480fa8683 0x12dc273834f81be 0x17a4311834105fe 0x642c08063003a) (w 0xd0617e8289064a 0x12ec06f80290649 0xd041bc402989c2 0x160403180290a76))) (q (q (w 0xbf43118019003a 0xd0415a85088683 0x1794391836306ba 0x1e842ef4341809e) (w 0x179c0df83a5047a 0xdd40f986310302 0x188c17e823b0682 0x11c34280030bd2)) (q (w 0x36c20183f4837f 0x7cc12981b50d22 0x1c8c0c085e7064a 0xbf40df830b0692) (w 0x97a0dfc0470006 0xd3c143851901c2 0xbfc12084e70a22 0x212a120c289051e)))))) (q (q (q (q (q (w 0x62c3f380fd017e 0x131426185290866 0x118c00e823b0c46 0x7ac4544289892e) (w 0xa2403186310b26 0x1e7412c8463092e 0x11aa144c26905fa 0x16bc33284950fc6)) (q (w 0x9043ce811b0512 0x8ec1b4862305fa 0x13c1a1828f003a 0x10bc38d848c8237) (w 0x3843c583bb0806 0xbf408d83248513 0x97a08dc0470d0a 0x384468828f847a))) (q (q (w 0x16c46a83251012 0x14f4014851d000e 0xbf408d83790a76 0x7402386850c46) (w 0xc00c82fd000a 0x46e0df8685008e 0x21cc46983570b35 0xc9419d8349057a)) (q (w 0x1a1408d82fd0616 0x6d406f84c48237 0x740f986310cf2 0x56427841bf8c46) (w 0x101446b854b0fb2 0x37c06e83f70372 0x6c40da86910316 0x85215ec1f30c46)))) (q (q (q (w 0xc2a046c08d0112 0x18c40c081bf057a 0x6417e837703e6 0x1a1402380030236) (w 0x16c40f086128237 0x58c1608339010a 0x137c07d80db0542 0x90412c82690972)) (q (w 0xbf4014853b06f2 0x17ba0b1c3690c46 0x7ac02941bf8582 0xda40b180630c62) (w 0x17c0df82a1003a 0x2412085ea80a7 0x38412e879d11aa 0x7431182fd00a6))) (q (q (w 0xbf400282fd064a 0x14e41285e68013 0x47a0b1c04f0401 0x13c379411f809e) (w 0x7fe02781fe83c3 0x1e3a100c04f0441 0x13c3d44221809e 0x9a602787ac8483)) (q (w 0x1cda150c04f08d9 0x13c00642bd809e 0xb0602787f4801b 0x76a17fc04f0ff5) (w 0x13c3d341db809e 0x59602781648673 0x22e2075c04f01d5 0x128430a404f809e))))) (q (q (q (q (w 0x48c27e43418cce 0x62c27187c702ae 0x22841c3834f0802 0xa428d81b70e4a) (w 0x148a0dbc01d05fa 0x7041d1851f051e 0x14c1a081b7000e 0x8ec02f862305fa)) (q (w 0x64004837706ea 0xc2c1a486a8851f 0xbf40df800908c6 0xc00c805f0236) (w 0x762004c685008e 0x6e42cb88d7054a 0x1a420dfc623015e 0x116c2028433035a))) (q (q (w 0x147c15c82310aa2 0x97c07c87c70a36 0x4009801b0fb2 0x1f1c09184f48003) (w 0xd3c200818b09c6 0x239c28d88a1070e 0x188c0df80010052 0xd24004837706ea)) (q (w 0xd0448c82fd0616 0xc00c805f0236 0x4aa000c685008e 0x97c13b80f501e6) (w 0x142c27d851f03ae 0xe8c15582a9054a 0x165c04e80dd03ee 0x16c46a86310382)))) (q (q (q (w 0xd04000800700c6 0x6402f811b0c46 0x241bb8375008e 0x246417e80030616) (w 0x1e6c0dd40018d0a 0xe6c19982d30bbe 0x176437284ad10b2 0xc2c1a480010bca)) (q (w 0x46c023836905fa 0x14bc0ab40018d0a 0x188c25e803701ea 0x414783248027) (w 0x46c023800305fa 0x11f43c540018d0a 0x6a40c18359035e 0x3dc05f86a703c6))) (q (q (w 0xd04148823d0026 0xddc1ba805f0236 0x3ec143823b0012 0x188c26484b909be) (w 0x7400080e111aa 0xc34280470032 0x8f41ce85de8027 0x176437284ad0522)) (q (w 0xa1c00985e50bd2 0x46c02383690c46 0x1a14004837706ea 0xc00080e10992) (w 0x6e41a085e88027 0x4c18587c511ae 0x407088d50992 0x46c02f800906ee))))))) (q (q (q (q (q (q (w 0x11c34282fd0032 0xc92000c0030c46 0x188c02382fd036e 0x41b5836f0006) (w 0x157c30a40098d0a 0x41b880090cf6 0x18742f340098d0a 0x10ca009c5d90bde)) (q (w 0x1484118850d03f6 0x222441a40198a36 0x6412f823d016a 0x18c4192880901ba) (w 0x24003805b11aa 0x188c02382fd0026 0xdc41b7800306d2 0x26342800106d6))) (q (q (w 0xa8c11e8905006d 0x41b5836f0522 0xa1c46b83090d0a 0x132425c84df01f6) (w 0x384023862311aa 0x1e2a009c003003a 0xa2c00cc3f70e32 0x38446a84c90026)) (q (w 0x2600186230012 0x1ba009c7d50cbd 0x4a01bc8d50f8a 0xc2c009c34906a6) (w 0x41b882fd0012 0x4c18640098d0a 0x41b882fd0012 0x191414840098d0a)))) (q (q (q (w 0x188c46b84c5012e 0x83c2004013803a 0x6d4151823d072e 0x4c06f8113064a) (w 0x11c17e80290a36 0xdac1b780030c46 0xc2400080090d0a 0x15142194029803a)) (q (w 0x8f441a40b58462 0x7b405a851b04be 0x1c02d8631064a 0xc31182fd0052) (w 0x41b5837106de 0x1ef2014c0090d0a 0x2d633d866f089a 0x118410b81ad0865))) (q (q (w 0xdc06fc7b70fce 0x148c26a83a311ee 0xd4c1c683510696 0x11c17e80290616) (w 0x2d41b5836f0c46 0xc00083710012 0xa1a014c68506d2 0x44c1d188f701be)) (q (w 0xe341a8834b0a46 0x2d4014830d061e 0xc1b4862305fa 0x1a141b5837106de) (w 0x12da014c0010012 0xe5c07d82a304de 0xd4c04b84df0616 0x188c3e288d70972))))) (q (q (q (q (w 0xa1c00c8290806f 0xdc186830f06a2 0xa407088d50992 0x41b7836b0012) (w 0x11c34282fd0006 0x1e7435e40018c46 0x342ad400380f6 0x660f884f88013)) (q (w 0x155a014c00d0aa9 0x6144504037801a 0x90203dc897008f 0x2d625a817b0d66) (w 0x37e02183f110ed 0x3d606883e71035 0x88c114816f02c5 0x3ee06683aa81f3))) (q (q (w 0x1ac2bf411387ce 0x3341d8411b8b76 0x1ac2cd40cd87ce 0x2c2aa412b8bde) (w 0x62e43085d882af 0x694100819102c9 0x6a60f187fd0356 0x1b7407c81dd02c9)) (q (w 0x12642cf80a101f3 0x6de0068524835b 0x3e20ddc165044d 0x167c37280f98932) (w 0x17c367811a837f 0x126400082fd061a 0x6a605981a88237 0x28407c800b001d)))) (q (q (q (w 0x46c0d481ad0e7a 0x6ac067854e8237 0x42ea81e30166 0x2ce08d86990256) (w 0x20c208dc8030579 0x70615081a98416 0x1f8c08d843b034a 0x16943ea81d788c6)) (q (w 0x1a6402f818b0c36 0x1ea059c0b306d2 0x1e74394407b85fa 0x7661ed85648317) (w 0x66447681230425 0x8061da80e683f7 0x8c60d881b303e2 0x7260e481cf09f1))) (q (q (w 0x9be19980430b11 0x19a2143c3e70761 0x18c4192823103da 0x1e037800700b6) (w 0x15fa02dc49503ad 0xa8c088406f8002 0x25c03183970026 0xdbc311819300de)) (q (w 0xbf4185801d06d6 0x3d2009c0b30d32 0x17c18580130476 0x69a009c2fd0d32) (w 0x37a05dc0bb016e 0x82c31440df8666 0x4460d382a10876 0x125c118c1c108e1)))))) (q (q (q (q (q (w 0x16742ea85cb08c6 0x17c07a83690002 0x4c186830b0476 0x125436a401385fa) (w 0x113410588dc851f 0x175c1ff8582854b 0x13ac03d80068553 0x2404291829109a6)) (q (w 0x1e1b5836f05fa 0xe5c151818b00a5 0x8ec17e8581012e 0xa3c2c54053803a) (w 0x14c1ff8007047a 0x41b7836b0552 0x7411d862306d2 0x2cc009830d0616))) (q (q (w 0xb7c2eb400785fa 0x14e17e8013061a 0x4e421b83e70751 0xc2c11d80010b76) (w 0x1e00382fd0026 0x402059c0a30b21 0x12542388287038e 0x1c0c2806b00de)) (q (w 0xc2c11d846300a6 0xc3409582fd061a 0x16a003c01305fa 0x4e1b4805f0176) (w 0xc3c11d80f50afd 0x4003835305fa 0x12540e086ae80a7 0x14c039800e80df)))) (q (q (q (w 0x4e00383530026 0x1bac11d80d1050d 0x16bc037405380be 0x1c1a4888306d2) (w 0x3440ec40138026 0x17920c5c23b0273 0x70600980070e96 0x23420dfc1bf0bb1)) (q (w 0x8f61ab81d98676 0x8f4195823b021d 0x6fc10685db0b02 0x177c00085bb0712) (w 0x125c05183990666 0x704003834906d2 0x5cc08f40138026 0xfc4083810f82d2))) (q (q (w 0x18c403f805c820f 0x674187801f097a 0xbf4023818500f6 0x149c2c1801f89b2) (w 0x188c1b7834b06a2 0x4c003833b06a6 0xc3a03fc5fb00bb 0xde41538541112e)) (q (w 0x14d20b9c33b11a2 0x5cc2da8539003e 0x188c17e80470676 0x3e605080f8803f) (w 0x61400f88410c22 0x1742e585af00fe 0x4e00980070002 0x1a00fc4df018d))))) (q (q (q (q (w 0x10ca009c0131026 0xd4c2cd405d8402 0x76203fc0070026 0x166c1ab807f0c6e) (w 0xbf40028013000e 0x1e398857e800b 0x11c421381490541 0x1a2a009c2ed11e6)) (q (w 0x3a03fc383070a 0x143424173801a 0x2ec1c081d6800b 0x169c19041bf892e) (w 0x61442085908383 0xccc405852483af 0x22942e580ad03b3 0x39a100c0010b76))) (q (q (w 0x8f646a8631027e 0x17c45284a10b95 0x8f2151c0050002 0x16f401c84c50f3a) (w 0xdd4291829109da 0xa9c11f86850b82 0x23f4151830f061a 0x16fc2dd82010b8a)) (q (w 0x806002800105fa 0x6cc23d81f900b9 0x131440c405d8362 0xdc42ac423f8372) (w 0xa8e41c8073000a 0xa8c05ac0a10169 0xa8c0f187fc8547 0x33c2a442a38402)))) (q (q (q (w 0x18c11f42a98356 0xec001406380d2 0xc3c0c586130a92 0x188c17e803900c6) (w 0x1804308814d0c16 0x28c1bb83750552 0xe00283710c22 0xa8c00180730a91)) (q (w 0x5bc0ff40038402 0x902034c84d0452 0x1a40f281dd02ca 0x1b942ec816f895a) (w 0xdc4001859f0bca 0xe3428201000a 0x13120c5c0a303b1 0x16f4292823d0022))) (q (q (w 0x1e7412c84ef0b82 0xd5c34c4011864a 0x442bf829100c6 0x170417e832504b2) (w 0x62c2e2837706ea 0x400283710b96 0x39c27787e48023 0x6d41db81410056)) (q (w 0x39e17e83250d22 0x39a008c0110d09 0x140f983770002 0x17ec0a685f481cf) (w 0xe40a0c5fb0146 0xdc417e85830372 0x188c008800506ee 0x8ec07a80108073)))))))) (q (q (q (q (q (q (q (w 0xe617e80390616 0xeb41ed879d0bf9 0x8ec17e80d1088a 0xbf401c830f0282) (w 0x14c008800506e2 0x39c00140118022 0x462eb86850022 0xc00880e70d09)) (q (w 0x460b785f08007 0xc17e82df061d 0x14e051816e8073 0x39e25482e70735) (w 0xbf442081890a61 0x8ac00283750006 0x3d406f85f481eb 0xddc2cb85fb0476))) (q (q (w 0xe41158375054e 0x4201cc00506e2 0xa008c0a30b46 0x4401c869905be) (w 0x16f400283710bf6 0x63a008c6850002 0x11da01cc46f07ce 0x2b438640f584d2)) (q (w 0x1e00385ca8283 0x1740d884ef00f9 0xc940c282fd04ae 0x4417e80470002) (w 0x97a03ec0050006 0x11ec28f8433076a 0x1740d981b109da 0x11c03e832506ee)))) (q (q (q (w 0xc0008005030a 0xe342801105fa 0x7cc33380b50c29 0x16cc23f848106e2) (w 0xc2e783f707f6 0xc2f485ff0002 0x462ff8002800b 0xfdc1dc81390cdd)) (q (w 0x400185cf07f2 0x8bc187405d8476 0x7600e84b680fb 0xda433d85b300dd) (w 0x7434c806f8692 0x18b4145807d00ba 0x142f480010b9e 0xfec219818d0306))) (q (q (w 0xbf4008800307f2 0xc3415087848003 0x19bc231806f054a 0x16cc000832504ba) (w 0x60c1b480050cf6 0xbf41fc83fb0866 0x634280030bd2 0xfec21981850bfd)) (q (w 0xc00083f905fa 0xe20683c28003 0x2252002c0990e69 0xdfc073401187e2) (w 0x1762098422803b 0x18a037c3830ac1 0xf9c1d5406386ea 0x2d61a4869880fb))))) (q (q (q (q (w 0x51415087970755 0xfac084c109021a 0x6aa086c0d10086 0xfbc42a41118222) (w 0x44605d81108273 0x4220a6c4450755 0xeaa084c0d10dd2 0x5be084803b0472)) (q (w 0xeaa0c4c3ef10d1 0x32c08f418b886e 0x32e0d281ab0322 0x160209cc3350271) (w 0xddc190418d905e 0xf9c0b741a584b6 0x1134462416f81a2 0x9141d841b5882a))) (q (q (w 0x7661d2807c8373 0x1ada037c38500dd 0x3ac0014201866e 0x3ae21e8467023e) (w 0x8ae1ae83630011 0x1662117c4030789 0x78406f423d8ece 0x166206fc2f304de)) (q (w 0xbb421341e18e62 0x2dc05c8104847f 0x8be129822e820b 0x19aa120c82f0b31) (w 0x21042cc4253847a 0x7843354259830a 0x6740e780c683c3 0x59c08f40c78336)))) (q (q (q (w 0x1384265416782e2 0x96e169827082e3 0xe64170835d0ac1 0x97632386a305d6) (w 0x19ac32386a305d5 0xb841bd856084bf 0x660f680188517 0x7940ee81ff0375)) (q (w 0x972034c0a100d2 0x1f20ddc66b0146 0x19ca12ec783087a 0x97c14542a38d02) (w 0x28c32386a30376 0x1f5c01c41bb8cd6 0x75c2fd425d84ba 0x97e11d862083af))) (q (q (w 0xa2e1c183850051 0x164a152c8430b35 0x2dc03e42a98ece 0xae62d880688557) (w 0x133a15ec1ff0445 0x65c19042df818a 0xbae16d879a832f 0x7fa184c52b02c5)) (q (w 0x88c114832b8dc2 0x88a1a0c1e30677 0x1222195c7430656 0xd0e12b846301d2) (w 0x15a15ec0a70579 0x128c1f6434f8266 0x114c000859886a3 0x23ea1abc2fd0e62)))))) (q (q (q (q (q (w 0x9c446825103ca 0xe941ea83a90756 0x78c2db833a86b3 0xdde2f6833b8142) (w 0xd5e000845306ae 0x4b423b8815075d 0xde62db8229057a 0xde40e3876f0b31)) (q (w 0x180c00082fd030a 0xde60568001074a 0x78c3ab86e10579 0xd5c33583790bda) (w 0x114c00086730b6e 0x94e2568252857b 0x7fa1abc1450789 0x12ac15e43798b6e))) (q (q (w 0xdee229823c857b 0xdec33584ad0375 0x99c1ac437b88a6 0xc1c0c985b700d2) (w 0xdec229825308a6 0x942129c4530ce6 0xcea1bdc0d711f6 0x114c12985ed0956)) (q (w 0xcee0f281fe84a7 0xe1e1d587d70751 0xaf41c5c3cb074a 0x9a4206841e871b) (w 0xe763f982fe8733 0xf2c05b80bd0755 0x1ba40b2810a8747 0x11c421e83868217)))) (q (q (q (w 0x20ac3988664870f 0xe1c0ee82ff0b26 0xe3432085b10796 0xe1a1c6c2bd05fa) (w 0xbfc1cc43b58796 0x9a420b880e8787 0x10c37443c58612 0xbfc36c43f58b52)) (q (w 0xf2c23881dd04d2 0xfe633a84630b62 0xf0a1fdc3b50579 0xfec0ee81e30b3e) (w 0xf0e1c682bd0796 0xed20ecc0d103b1 0xaf41e185e703c6 0x78c1bd438d871a))) (q (q (w 0xe941ac83ab0752 0xbe21acc3cb102e 0x2b405482af058e 0x11dc1148427083e) (w 0x99c1ac83cb02f6 0x4141cc40a9860e 0x2a415c82af82f6 0xc1c1c6826706b2)) (q (w 0x12ac12982bd0796 0x94e1da80008153 0x88c23883710e55 0x213215ec0a10376) (w 0x16dc15e867f0612 0x94a15ec4ab08a6 0x180a129c2bd0956 0x1d0215ec06b0e82))))) (q (q (q (q (w 0x71c15e42f980d6 0x94c0f185ed0b32 0x53c20f42bd88a6 0x59402182690216) (w 0x15fc2be858b0217 0x20ac2e5416583ba 0xbfc3b380690b8a 0xd660ee80010796)) (q (w 0x5941ac83f50b39 0x41e783cb04a6 0x16ea0b2c0a9057a 0x5942ef859f0216) (w 0xf2c12981e303ba 0x2a415e8001079e 0x10f438b410b8956 0x59623b84710692))) (q (q (w 0x782129c5b70441 0x114c12982fd015a 0x1e320f0c45306ee 0x79413480a106f2) (w 0x78622985b703c2 0x12b425388930cd5 0x2a422982fd03c2 0xf3400041e18216)) (q (w 0x2a6054810b03c2 0x42e335823d0bd9 0x1e920f0c3e5070d 0x3429f423d85e6) (w 0xaf60f0864884a7 0x107c232840b0d15 0x4c409688fb08e2 0xe941d589170752)))) (q (q (q (w 0xf2c07783cf0c26 0x1af405180de86b3 0xbf43a7860b0c22 0x41ac85bf0bb2) (w 0xdde05484530c32 0x94415682b10ad9 0xe9403e83a901a6 0xf2c13383cd0c26)) (q (w 0x41bb83590b7e 0x2a418384530c32 0x1034171841c855b 0x1fcc232811f0d16) (w 0xd5a158c5a508e2 0x103420e841f04f2 0xea412282b10542 0x182c30983a5103e))) (q (q (w 0xf2c2d283d3079e 0x1f0413f810684f3 0x5a4305841f084e 0x184c15081df079a) (w 0xeac21e83a508e2 0x9e42df80d1050e 0x186400083cb0b4a 0x2a615684530152)) (q (w 0x41e2df85a50219 0x2a43ea88a50835 0x102420587788153 0x5a6104811e821b) (w 0x20da13fc12f083d 0x51420f42ad8816 0xd5e35084508563 0x1afa0a7c14f0561))))))) (q (q (q (q (q (q (w 0x4b421342b1892a 0xf5c48b83ab04fa 0x1ed213ec3e3074a 0x9f4466437788c6) (w 0xf8c1d283d7109e 0x10dc448847084fb 0xde61f184a3086a 0xd5c19b87310b15)) (q (w 0x128c1bc845105fa 0xde422886c707c6 0x19fa1abc4a307c6 0x4b41d542418482) (w 0x964301437b922e 0xd5c2f682598152 0xe1e06d822e86af 0xea41d588fb0575))) (q (q (w 0xf8c2518471087a 0xea41d083ba8577 0xbf42c180e10e42 0x1a6403583e30692) (w 0xd2415483d104ae 0xcd428b86988553 0x208c13e83490552 0x128c1bc83e308a2)) (q (w 0x3a413f42a9860e 0x17bc1a181c303d2 0x175c19a85e50e1e 0xaa42f385a707a2) (w 0xde413e84510576 0x83418383e31046 0x128c1ab82670152 0x114419a800681d3)))) (q (q (q (w 0x3a42dd83e306f2 0x42c003c2fd0946 0xd24397859881d3 0x42e25482fd08ee) (w 0x1eca13ec3d51041 0x119c0f4813104be 0x2a410680b508de 0x1ac08581c70952)) (q (w 0x1c07485ed0b32 0x2d626181c8800f 0x3a615a81370da5 0x42e1c1838504a5) (w 0x245a0e4c1f3121d 0x164212fc46f087a 0xb7c0cc42a983a2 0xd0e0f5890e8577))) (q (q (w 0xeba0f4c1c303d1 0x8402241318262 0x1161f281b88043 0xaaa0dcc4970ec9) (w 0x12a411e42ab817a 0xab61ef82ac847b 0x37a1abc3cf1221 0x1ff406540df8666)) (q (w 0xe361f188ce8197 0x1cfa13cc27906b1 0xd8423743a18f9e 0xeee252877f086a) (w 0xe321e1c44b07b9 0xb821c6c829086e 0xc1c1c642e18146 0x1f21eec35107af))))) (q (q (q (q (w 0x1e422b43fb81a2 0x424068818b029a 0x2a441f859880f3 0x5361ee86030bda) (w 0xd2411d818f08e9 0x2a41ee82408317 0x207a0c7c3dd0cd6 0x1fcc238811f087a)) (q (w 0xf9420e81490542 0xf742db82f3047a 0x9060c784a9029a 0x23ec20e840d0541) (w 0xea406b825105e2 0x12a41ea83a504fa 0x9443ce867284a3 0x5342db82fd060e))) (q (q (w 0xf740c782410c8e 0xeac0d0805a8483 0x1bc08d843708e2 0x16dc1f280130fc6) (w 0x534120849508c6 0xb0202dc3dd0c8e 0x1be24a84630e3e 0x9042db82fd0546)) (q (w 0x8c208dc3dd029a 0x16dc02d811b06d2 0x534120849508c6 0x61c132405b87ba) (w 0x46e1f5858905e6 0x63a0a6c09710a1 0x52c0424187878e 0xd1c24642419092)))) (q (q (q (w 0x191c0a387f10547 0xf2c1e8841f083a 0x51c15143478822 0xf94009841f06ce) (w 0x11c4150841108de 0x1242009c49508c6 0x191c105848d06d2 0x19cc07083470026)) (q (w 0x180c15084110482 0xc1c24a847108de 0x61c2e985b708c6 0xe320c3c18f000e) (w 0x61c252830707da 0x162c03585de831f 0x143c03186808417 0x16640df867f034a))) (q (q (w 0xc1c00382510ce6 0x19dc02d805f05fa 0x6ec13385b70c66 0x12a40c781870712) (w 0x4ac02d4007830e 0x18e00382010926 0x1ac03188a50165 0x16c02f80070ec6)) (q (w 0x179445585ee80b7 0xbf4100849300b6 0x1c09c83d7000e 0x1c1f4800700f2) (w 0x18e15080ca80b7 0x1a03cc05b04b1 0x16c03c85ed02de 0x1bac0c5830c800f)))))) (q (q (q (q (q (w 0x1c00083cb05fa 0x172c1e7866480b7 0x15fc1e7859280f3 0x19d2059c079105e) (w 0x1212065c5d5079e 0xdc4383829d070e 0x8ec09586ea8273 0x1c00083cb0752)) (q (w 0xab43bc412b874a 0x10720c3c43508ca 0x11c417982a10822 0x62e23184950026) (w 0x4aa0c7c1f30271 0x41e5837b0b86 0x4ac24a83a5000e 0x11bc21a80028257))) (q (q (w 0xc2c1508349029e 0xe941d4823b02ca 0x4c1e9863e8007 0x4e1d1866d0b96) (w 0xd4c0a7c4950b35 0x4ac009830b0006 0xc1c1d283a90476 0x41d183cb05fa)) (q (w 0xda41914013800e 0xd24185823b051e 0x4c40b80cb10e6 0x4e003800105fa) (w 0x17ec0f9808d0b21 0x8ec375830b114a 0x2a41d280130752 0xbf400380010796)))) (q (q (q (w 0x2a400980010166 0xf3c0db4013800e 0xd741b1840f006e 0x32c1798873083a) (w 0x23625483cb102e 0x10743c1835d0219 0x914179818b030e 0xe9409583a904a2)) (q (w 0xe8c1e58307011a 0x4c25480070002 0xe94447827c811b 0x2440e2808e8167) (w 0x86408f82cf03d6 0x52420c82d10426 0x8f420e8153025e 0xf2c059881705e6))) (q (q (w 0x71c23c84a90746 0xbcc42e823c811f 0x23c00182a1102e 0x4c254808d02ca) (w 0xe8c05483cb05fa 0x37a001c0070002 0x3fc2ee40138146 0x23613e8495010a)) (q (w 0x23e003838b0001 0x1814341807b0695 0xd24439867b0cea 0x23c17e86eb0616) (w 0x1b405a407b8c46 0x11c402819900ca 0x19d430281850d9a 0x3fe31182fd0cf6))))) (q (q (q (w 0x1afc0e387010b05 0xa1c05f80ff092a 0xc3b3807b0476 0x1f203dc0a9011e) (w 0x1ec0eb407d8202 0x1cec213407b8152 0x25c07fc21902a6 0x1afc1a481c70b02)) (q (w 0x17bc48485e5092a 0x41e580a900f6 0x2fc143407b800e 0xc3c0e3823b033e) (w 0x16e00182fd00b6 0x11c07180b503f5 0x17ec0f9872d030a 0x1b445286650cce))) (w 0xbf42c3805b00ca 0x1ec047800301de 0x6d8152 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,11275001941),(2,436899746289295377),(3,8053776469),(4,981897982156111924),(6,119860593524869),(7,1081372),(8,905319743711641736),(9,140752589496489),(12,14905446628856175190060),(14,123709823770784),(15,1747420847360221188),(16,13221855373),(20,119860593524790),(27,1035947774888738918),(28,140752253911209),(30,15101141125),(34,13758963876),(35,391858251249393671),(39,9408947469215828779170),(40,17248010336),(41,123708011520162),(45,47834460495892),(46,1153035867709112495),(49,815247201408401556),(52,140750441750690),(54,1008905278416658485),(55,140203236171938),(60,8486511172590022500448),(61,1008905281033920597),(62,1017906428545245234),(63,1148540514217754688),(64,1153061708312076351),(66,17114652838),(70,17114652841),(71,15502860373),(78,123315119501573946314473513),(82,1153027620231151761),(84,5839167552),(87,3837314620635906121735),(88,17613609726801645458228834252303253508),(89,1044962119828013224),(93,12148039828),(99,88253983147315782721110020),(100,722988416932649641539545645060),(101,9371981909726180876393),(102,13154754729),(108,810742502202318980),(111,1153045213155238048),(114,468430991934283783),(115,1013431976714690720),(116,512560070679870683213390626860),(117,75869172023864364499280034),(118,11678318759),(122,1153042463839338658),(124,140200685936802),(125,127558516842665),(127,77379812181486214165528608),(130,127555161366691),(131,905329090364964904),(132,127555496910984),(133,1148540514217820232),(134,1076487319165960318),(135,102266461036706),(136,9445881505702208635028),(137,15168020649),(138,32038895677780574347837468),(140,33249297426088229165522985),(141,77379738971038850479366280),(142,96768365985928),(143,102266259734690),(146,53330676465697),(148,69825297080375),(152,124257968824493),(156,574473998380409084108373213239),(158,1648378493358686257),(160,123709823721665),(166,4685909879624235933725),(167,17248010268),(168,1153035866769580192),(171,1335350),(173,13490487460),(174,144294679032498808326202026140991415001134),(177,1148524020670759074),(178,1153049060572831826),(179,837766848812695697),(180,1148522920018280610),(183,1482921),(184,2400521),(185,119860593524764),(188,31435871762645741338026025),(192,572013781887410217),(196,16711876777),(197,9408884429267144188066),(198,54406347792550033403420724),(199,574473998380409084108373237815),(202,1152968239354388500),(203,2576123542324983460817662684602409),(212,140754602934447),(214,1148524019932536884),(218,1148544913673797839),(219,981897982156013608),(220,140204243165391),(222,105007723020320),(224,69520614136170277178589236),(228,4685936901221664596009),(236,15503630505),(237,1148524019999588512),(240,17181515964),(244,864796144500637868),(253,1338799984786681399450123550998534),(254,96113661366432238636785710),(255,106115691282594),(258,69825297276990),(261,900818887225442325),(269,810742502202318997),(270,2213848007116476194855),(272,1153027620096721056),(277,1013431426019131444),(278,6308945987),(279,1044962118283944007),(280,9445881521098123026594),(281,13221773444),(282,13355991172),(283,14161297540),(284,1859716),(286,15101141168),(287,1153049061714632880),(289,972894631594926281),(292,120960574890117),(297,981897982156275784),(301,941309501624598596),(302,140752589652137),(303,9445777921811200442536),(305,13826064583),(306,15436726471),(308,106115557081250),(311,123708548628649),(316,9445597723395245998121),(317,2150158271677774283444292021501996),(318,1892516),(319,1153052362061357229),(324,633902377325937933076073472041),(325,140202699489334),(327,140202632356036),(328,15053020595190753755202),(329,13758644356),(330,3837283095438648746001),(331,13892862084),(332,4685936917166730846270),(333,14698168452),(334,572008833883758630),(335,119860593524899),(336,103915996954786),(338,9371513489731107610677),(340,1008859097451700277),(341,1384611),(343,9445777927859386949801),(344,2089148),(345,3837386691973973729321),(347,4685909891720273322016),(348,1153047961397436518),(349,172881056005568493751888534610895322628102),(350,1153061155201073224),(352,1153058955708448930),(366,1071984268623061157),(367,21103644531929143198848045331077283846),(368,1153045214162182345),(373,3837359656632179826705),(380,382838957366747165),(381,4462657519994195737160312458649670),(383,106115355779234),(388,140200686117026),(394,66801010733996155004666020),(396,1013430876733325493),(399,74357719596934552016502952),(404,1013430876733325513),(405,77379554359467530802970784),(412,1148544911525945506),(413,106115691421858),(416,1153027619626959008),(417,860244157368016937),(423,62870636653088118829883534),(424,2040009),(427,4464575966839121977352),(428,77378336815775032076140585),(438,572010485097168925),(443,1153061698044313620),(444,136905775022248),(445,1044959370444939432),(451,1044962114592628775),(454,16711844040),(460,77379812785024097892827298),(462,1153027620096843938),(464,38387896237737305700835372),(465,1335401),(467,8597155632980245651604),(474,17181409385),(476,4058752127208774099017),(477,16711950549),(479,572013784035156041),(480,14905541226988472623148),(481,2040039),(482,1148544911526043810),(483,2089209),(494,2039893),(502,17181909193),(506,127554691555400),(508,9445768899764914298982),(509,15168086185),(510,19647332235249081842548777),(511,436895897461628957),(514,1648378493358686254),(524,1144045712428351662),(525,17247764544),(546,124806717800596),(547,9482585828371627016340),(548,270245118056210477),(553,249),(569,140752253845691),(582,1153061708313116862),(584,3837386689776091471910),(601,136904768757953),(604,1751936540138848260),(605,1769950938648330244),(606,1787965337157812228),(607,414377898519330836),(608,1751958533056086060),(609,1823994134176776196),(610,1842008532686258180),(632,1769972931565568044),(635,14499618272979467206722),(636,1819512527466643500),(637,1842030525603495980),(639,14462468055461750177808),(641,3350833),(646,3350847),(655,3318087),(657,14942340130748496445506),(667,1126020856678858772),(675,14228160596),(676,12885983296),(678,1783486482179801134),(679,17046732926),(682,1081398),(684,15033466976),(686,9664757776),(688,1117012568181407864),(694,9445723872019407601833),(707,5704802357),(720,130857454805200),(723,8486403092793753395252),(761,14647138180724012105732),(768,103915996053532),(771,17247526976),(772,8117540287061851127940),(785,67),(786,1081430),(791,990895280638247006),(792,4161200147),(796,7674777876553801015436),(815,140752253337628),(830,3837197513300155637768),(832,463922444504809545),(835,468430990793433126),(836,56631157776457),(837,981897982156210240),(838,1153061708313116883),(839,17181663445),(841,6308945971),(842,4161200181),(843,17181958364),(845,2040028),(846,136903760969800),(847,119305065365576),(850,140202498072764),(853,1153042462161223720),(854,311994441502525245713119985710),(858,119303454752840),(860,977386677893398592),(861,69826371108951),(863,17181958332),(864,572024229194113079),(865,140202833838268),(866,17114652870),(868,1153045214430568608),(869,119303454654492),(870,30240126828564),(871,140750441848980),(872,1143996227424780340),(873,262470492037476332793191841836),(875,1148549309572554914),(877,17114652865),(878,140754602696880),(879,292763115253374996),(881,119305065381960),(882,810736450055700532),(883,954851638131720256),(886,30239925542919),(887,46733808001044),(888,140202833805520),(890,1153027620230996128),(891,572010484829003831),(892,905329639316308104),(893,972894631594893460),(894,571992890495352870),(895,954816452954169377),(896,32989040255012),(897,1044959372659728548),(898,45633759518740),(899,572010484829143110),(900,15571107877),(901,69825297129527),(903,38387195238940657437827113),(904,292763116058705949),(905,34088551882790),(910,11207630898),(915,436900846606229533),(921,896286151345365074),(924,56628540252201),(925,114905475416096),(928,32989040254996),(930,69825297104947),(931,1148553160883396798),(932,1143983578947231797),(934,1153061708850118846),(936,954809304853487669),(937,76774611343354311962173478),(938,47283362570293),(940,1044959372659425413),(941,572010485164728352),(942,990910679572709509),(943,140752589594812),(944,1144006670839177256),(948,53332085841953),(949,936841641964216462),(950,62871669684270893737582734),(952,7084121748533661851676),(953,8191336257911895883918),(954,1153042464039673876),(955,495453140528324678),(956,1144034165945630846),(958,7674633757517434462344),(960,631419243840446821342454792354),(961,16779059420),(964,468430991665971238),(965,4058752127206894788649),(968,138001327235220),(970,1035937873579024425),(972,9408911461862038323366),(974,56630687973449),(975,17181909208),(977,103366240927877),(981,17181909238),(984,16845930660),(985,140752253911204),(988,17114341564),(991,7379562373944026071057),(993,110621398517228526578941998),(996,247725470584791078),(997,980480551227314684194674253890),(998,17247502390),(999,8523702366),(1000,69825297104955),(1001,69825297129531),(1002,17248010304),(1004,468400752277233669),(1005,1153035865427157103),(1006,1144020420103487504),(1008,51682885427238),(1010,1837529677708247086),(1011,14905446628855839596585),(1012,571992890025566240),(1013,119860593524822),(1014,21103644601263457654040081686669410348),(1015,9408879921819226218658),(1017,17181409467),(1019,121502545199136),(1020,77078245480477032680317118),(1022,12617949347),(1023,138000857333908),(1024,140754602860749),(1027,14966915271),(1030,1013428677709955220),(1032,16712122584),(1035,1035937876733272169),(1039,127558516908205),(1042,1892548),(1043,120960574890165),(1044,2040054),(1046,56628540227625),(1048,1153061707239112879),(1053,1153061709118496990),(1054,69825498636355),(1056,382841706011574301),(1057,382841706145816605),(1058,1153061708313141438),(1059,140754602811582),(1060,17114652862),(1064,571992890830938144),(1065,1044962121103048879),(1066,136904768757976),(1067,127558517170377),(1069,1153049061915893929),(1071,1153045214430691536),(1073,571992890830938160),(1074,69823350890549),(1075,121502545084448),(1077,127558852714697),(1078,81917643251765),(1079,1153049061848645807),(1080,436884902144081949),(1081,2089180),(1082,15570985156),(1084,15101296828),(1085,17114800344),(1086,140754200477909),(1087,8560262142083443753129),(1088,1013428677710069956),(1090,17114603733),(1091,981901280825409620),(1093,2576128490155799620174094440783916),(1100,1148555360443572414),(1101,51682885484599),(1102,959377232891216020),(1103,119311306784854),(1105,12027736547755672788998),(1107,127558852452521),(1110,140750441906352),(1111,120959164989504),(1114,140752253788333),(1115,140754200363221),(1117,9445746396616225054880),(1119,2150165702038314504837535380291612),(1120,617050328923709508),(1123,1153049061915730065),(1125,995412079304810661),(1130,3691298835),(1133,1747425245675167748),(1135,117110941851817),(1137,140204444598494),(1138,69826371084375),(1140,53332622811168),(1141,12876304794493026664514),(1143,572017632325853246),(1144,1008926177124515936),(1147,122105418783588137889505312),(1148,3837359664329499680836),(1150,572004986935435337),(1153,3837386685927331012676),(1158,9445881521099197178046),(1159,463904850171043881),(1161,14764982300),(1163,1044959370444898472)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2581187,get4 s2581187 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2581187 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a403d818d0bc9 0x10dc0dc406d80da 0xd8c0e3807d006e 0x21cc35f818506ba) (w 0x1ee25486750bfa 0x1f605482a50c09 0x46a05ac4a906ed 0x1ac10586cb0086)) (q (w 0x1ec1e6807d016a 0x23c001800105fa 0x1c03684a90712 0x61402381fa80f7) (w 0x5940e3858303e6 0x161c02d806b00ca 0xf2c05482fd00f6 0xc07780070002))) (q (q (w 0x9ba023c06d0952 0x107412e822b059a 0x179c1e685df05e6 0x23c03684a9008e) (w 0xc00380010796 0x1c0b78002800f 0xa84239811e8007 0x16e42048798800f)) (q (w 0xc82023c0b9017a 0x147c29188a3067a 0xf54059887880b7 0xd7c1b281b680cb) (w 0x1ee0b5822480db 0x1fa203ec2b70729 0xd8c443408f82aa 0xf6438140a986ba)))) (q (q (q (w 0xd942b040b5874a 0x51c08f410186be 0xd7c1b281728237 0xe9406987588257) (w 0x72c0e984f881a7 0xc0422e8344828f 0x75427c414986ea 0xe1c35d4165839a)) (q (w 0x8141f0818e830f 0x4e20c6c1f306e2 0xc9a09cc371040a 0x8ca015c1b30056) (w 0x63e127824d053e 0x1aec2f982bf0a99 0x50c10241a5864e 0x6960d286bb0646))) (q (q (w 0x2c20dcc1f30271 0x2c631181850182 0x188c25c84d100e1 0x306181832280e3) (w 0x23a41ca836d0f95 0x6fe21881988377 0x121406d822f0e0d 0x7cc1b886fd040a)) (q (w 0x7e406e8712838b 0x1d1422d853683af 0x4fc27d42018906 0x235431880c1013a) (w 0x49c0c282df0606 0x61437686cd0e82 0x1a3c1788028813b 0xcb41b0839f1176))))) (q (q (q (q (w 0x220209fc0a30952 0x3414f82370466 0xe7c45d868f05e2 0x82e254832d06c2) (w 0x13ec3f2422b8146 0x8de43285fa845f 0x18603080670985 0x16440e68165013a)) (q (w 0x75c0c286ed0cce 0x90605f827c813b 0x172c04e82458332 0x8dc20d861100d2) (w 0x16bc31185fb030a 0x179204ec22b0cda 0x195a04ec09d0456 0x17842fb800310ca))) (q (q (w 0x59211bc003013a 0x9462c6806180c2 0x96600185ab00a5 0x1b32128c65104a1) (w 0x944122425d8482 0x6140eb86ed04ba 0x183412c85c70bee 0x195c3268623046e)) (q (w 0x8de001809d0bc2 0x89c114814b04d1 0xf9443a86fa84a3 0xc1418b4259848e) (w 0xf1435f425d86be 0x1a9436b848c84df 0x6dc03682878706 0x6de10388471002)))) (q (q (q (w 0x1ce401b835f050d 0x211c4008069036e 0x1a3c14f4287840e 0x20041038847050e) (w 0xa8e1af8696850f 0xa9640088470d16 0xb4c17189030c15 0xc6c09784230476)) (q (w 0x71c1e5874100be 0x103c35f868d04fe 0x8241af811f0d16 0x1fc0d482a508de) (w 0x118c14385a50c26 0xa2c0d442099002 0xd7c014428784d2 0x211c40082870d4a))) (q (q (w 0x17c410485a3040e 0xf7c40342098412 0x2e405e80470792 0x9bc400807e8517) (w 0x1024231883b0516 0x9be1048479089a 0x2ca145c0430df1 0xb0c18f42ad87aa)) (q (w 0x11c42118435087a 0x102c05082250406 0xb361e682bc8407 0xbf62bd82e90845) (w 0x243c0f5839d0449 0x19d40508605060b 0xda185c5d50b72 0xda41c1810b02f2)))))) (q (q (q (q (q (w 0x211c13482870352 0x200440b86bf040e 0x21ca085c32f036e 0x2004085829f06be) (w 0xa7a085c207108e 0x211c08580690546 0x6a2085c2071002 0x167c004811f0706)) (q (w 0x211c0f181e503ba 0xa1e40086bf040e 0x2942bd82db0529 0xa5618a83ae814b) (w 0x2940ff82a381aa 0x10f422083fb0baa 0xaf423b847104ae 0x17bc0f185b9059a))) (q (q (w 0xd7c1b2810c814b 0xf5423b839d083e 0x16e40f180a50cea 0x13a052c2870bde) (w 0x622027c1e502c6 0x11940c741638662 0x82a01cc46f0072 0xd0c3324189815a)) (q (w 0x7fc0508226857b 0x77417f81e5059b 0xe74456430f8b5e 0x1dd2187c5af061e) (w 0x108a18ac31d00be 0x39e17380e7059e 0x86e1d7821b0639 0x7218fc0a701cd)))) (q (q (q (w 0x17210fc31f043e 0x1760ee826905fe 0xcc2bd80ab0415 0x95c18a823b04e6) (w 0x17bc2ea86750c92 0xca4032881710e6 0x1961b0846f087e 0x15ca055c3850351)) (q (w 0x57c21181dd85d2 0x10fc18c431f82a6 0x211a19ec36108de 0xd944784345840e) (w 0xd2e01c834786be 0x3ec087886f023d 0x43e1f3843d08ce 0xd4e0bd886f04d1))) (q (q (w 0xaac237810f0071 0xcbc121437586c2 0xcb405688ba8487 0x624309437786c2) (w 0x6d61be81b4870b 0x1a1c3c4310f39 0x1e240cb4007916a 0x65e070825707a6)) (q (w 0x37a1c5c16b04d1 0x16740db40ad815a 0x211c055816881bf 0x17143b0868882d3) (w 0xb5c16a8290836f 0x20c04481490722 0x6c26284bd0376 0x30431187410332))))) (q (q (q (q (w 0x1f62041c1850056 0x1db208ac071022a 0x45e08b814982da 0x6ee2ea87610e15) (w 0xe5a1cfc14711ed 0x85a1e2c2d706aa 0x5561cf81f102aa 0x9bc41d810b0c25)) (q (w 0x1fc118439f88c6 0xa1c2d2880108c6 0x12c3b642318326 0x2ac16043c982fe) (w 0x37c2ea43d788c6 0x95c12d40df8b7e 0xf2c2e283fb80ba 0x173411d8247031e))) (q (q (w 0x78c156821b04be 0x10f421f846503ca 0x10062ce846f08ee 0x80c0dbc1b70b99) (w 0xba402c805d0082 0x2542b3817f0096 0xd2403683930122 0x37c23c83710802)) (q (w 0x1062ce85bf0afe 0x91c0c783fb0c91 0x86c33a80cb0476 0x11940f281e3055a) (w 0x11dc2dc843d087e 0x37e457887308de 0x7ac1d784370915 0xe7c0cc890f017e)))) (q (q (q (w 0xc4c35f81c7030a 0xda4231883b0412 0x80c08585f08407 0xda4231883b0412) (w 0x109c1ea830a8407 0x16e43bc805d073a 0xd941af82030c36 0xa1c2f7430b81be)) (q (w 0xb4c18582878bb2 0x37c1a48393072e 0x182c0bc86128617 0xebc21b80bd009e) (w 0x71c0c28199017e 0x42c2f8807f051e 0x80c15682090626 0x19d2027c3650d7e))) (q (q (w 0x17408682250686 0x1f7417484230c0a 0x166c3bc80950af6 0xd7c027861b0b72) (w 0xc2c04880df06ca 0x29430d404f850e 0xed203fc1930462 0xd641e783f9055a)) (q (w 0xaea027c07f009e 0x61437680c103ee 0x2962d1805c80ff 0xb141ca80910ee5) (w 0x17c405282d30592 0x20f418a818f00fe 0x1194233843f0f9e 0x120c0f58477038e))))))) (q (q (q (q (q (q (w 0x13c1b8846f08b6 0x177c2d3825a814b 0xbfc1f2823b0846 0xab42cf825f0436) (w 0x10f423b81e303ca 0x37e2378467087e 0xc7421182e9031d 0x2542b5807702da)) (q (w 0xf943df856a821b 0xb4c211841d02da 0x1c300810d072a 0x29406f85a50bb2) (w 0x116c232847f0806 0xdc42378477087e 0x1f4416f40a5809e 0x30403f81990dda))) (q (q (w 0x9a203fc7cf030a 0x157206fc09102a2 0x15f414f80950792 0xd7c0f280df0016) (w 0x157206fc09106ca 0xe74005857d012a 0x11fc201842302fe 0xdc406f847108b6)) (q (w 0x15c09a876c81bf 0x71c03f85f080af 0x47c3ed847e821b 0x4d623887f308b6) (w 0x15ac0258117021a 0x16942c2868b012a 0xd7c41e837101be 0x2206fc09106ca)))) (q (q (q (w 0x4360f1859f00ba 0xe7405b82950b3d 0x116c23f84030846 0x434238843d0882) (w 0x47a086c36506be 0x1fcc21e84410546 0x12c08b82a108e2 0x161434580950ad6)) (q (w 0x37c08685a50bb2 0xe4c1c8809105a6 0x2941a4835f06ca 0x245a052c04f06e2) (w 0x11dc21e81e503c6 0xb4c06f410d88de 0xd241b883930722 0x78c05985e681bf))) (q (q (w 0x94c205841e8167 0x2cc0f0839d102e 0x4341af836501be 0xf3c1e982790746) (w 0x10402780a50796 0x1a0407981be8083 0x54c02c404f8922 0xe3c10c809f0096)) (q (w 0x15ec169802d009e 0x95c175827104e6 0x108a027c6750c92 0xe5410c82d302a6) (w 0xdc43608554814b 0x63c40b81b7009e 0xc5411d8247049e 0x10fc4398193055a))))) (q (q (q (q (w 0x71c237846508b6 0x68418e40b388ee 0x57c17e40df8f66 0x63c209821902a6) (w 0x1c32f809701be 0x21cc35585ef0b72 0x71c2378465087e 0x49405240f388ee)) (q (w 0xdc423f86c10806 0x116c0e380b301e6 0x211a059c46f08ee 0x15fc04b80f3837a) (w 0xa2086c5d500da 0xdc12982570f16 0x15ec04f80568053 0xf94014840f05a2))) (q (q (w 0xb4c21184270806 0x8641cb815302be 0xd0c4234029838e 0x166c09585930b06) (w 0xb4c1e58426806f 0x8641cb802902a6 0xab40868037012e 0x64c1b2835f038e)) (q (w 0xeba014c0b30692 0x13c11d809f069e 0x104c1e583e5023e 0x108c213804b0816) (w 0x54c0af82d30af6 0x25c0e88219072e 0x17542dc859b0ef2 0x11c43f986bf087a)))) (q (q (q (w 0xd241b2835f0052 0x1fc2c140298166 0x12c08b8135038e 0x15fc2be812b0ac6) (w 0xb4c04880970132 0xdc441e83910726 0x2cc1b283490052 0x17bc07980088053)) (q (w 0x2040524037838e 0xa7c1508411042a 0xa82027c1c70ef2 0x206209840f0b72) (w 0x8640a9873b0845 0xdc0278081014b 0x71c1b2835f0692 0x4aa01bc0b30052))) (q (q (w 0x166c2c0857d07ae 0xf94324404f812e 0xb4c369841d05ae 0x72c1c9839706d6) (w 0x18dc33d80a503a6 0x35408f81370826 0x1de42f78295056a 0x10f422085b90b36)) (q (w 0xdc23887f30d7e 0xd941af8349009e 0x15a01bc0290166 0xa8402682e902da) (w 0x16042be812b0ac6 0x1d6c04880970132 0x47a027c3650692 0xba402580d5022e)))))) (q (q (q (q (q (w 0x15f40958563052a 0x24404b80990b02 0x1fcc21e84410eb6 0xa401b804f08e2) (w 0x104059834906ca 0xf5a01bc30f0053 0xaf442340418b5e 0x17ec02085e5055a)) (q (w 0x172c43986bf068e 0x5b408f40418052 0x12c04f8059025e 0xb4c01680330ae6) (w 0x18fc12b827104e6 0xc5411d8247031e 0x64c156866500f2 0x10fc01485cb0b5e))) (q (q (w 0x13e237846508ce 0x104c18f88630aa9 0xa8406f824f031e 0x10fc232804f0bca) (w 0x18442e585af08de 0xa4020866d006e 0x6042fd404f838e 0x18442e582ad0cca)) (q (w 0x1074171863e8103 0x45a052c3cb07a6 0x244049857305d2 0x104c18f804d0432) (w 0xd1c2c880810542 0x16bc0e3804f06ca 0x19b401b86110b96 0x872027c0290082)))) (q (q (q (w 0x95c1dc83bd085e 0x199421383e50c7e 0xc7c201840b058e 0x292040c21902a6) (w 0x1e62e580790816 0x9cc0f781f504f5 0x95c24088e504ea 0x18fc3328403005a)) (q (w 0xf941ea842300b2 0x47c09088c702ee 0x15cc174804b022e 0x74404080910126) (w 0x16442d786670c4e 0x7cc2fd402d856a 0x15cc174814880b3 0x16410b80910126))) (q (q (w 0x47c209831f009a 0xb42f2829501aa 0xd941a3859100f2 0x11dc21e844108b6) (w 0x19b402784710fe6 0x172c01b86110082 0x15aa014c0290b5e 0x24404a82d30c72)) (q (w 0xc5a016c3930722 0x167a01bc247065e 0xadc29140418ffa 0xf041ca88e906da) (w 0xdc410c821502b2 0x13e04b857e809b 0x67a03cc8eb06b5 0xaa040c08b0112))))) (q (q (q (q (w 0x30411684c50d26 0x2ce3e7867a814b 0x1fb206ac049022d 0x1f40e9808f06da) (w 0x13604b8371009a 0x1082047c37100f9 0xab41bd862f0806 0xc5a06fc3d5074a)) (q (w 0x1ae412383e510ea 0x37c30986890c16 0x1f541b884ab0006 0x1f5206fc3890052) (w 0x101435d40f3877e 0x1f341b8813903f2 0x182c079861307aa 0x13dc2a580df104e))) (q (q (w 0x12ac30a860706da 0xb4c1c9834900fa 0xa43ea8371072a 0xa425585850712) (w 0x50c20240df8712 0x436214820508fe 0x23a409ac3710fa9 0x37e1c4802901be)) (q (w 0x12ac305886b0c25 0x43209bc3cf07a6 0x50e291855101e6 0x5261c484ab0051) (w 0x54629185510219 0x1dc07982fb04aa 0x2241aa819b0bb2 0x188c1c883490116)))) (q (q (q (w 0xc0421887d50c2a 0xb5c16a814281e7 0x1854311830101e6 0xa42c283230faa) (w 0x3ce0a480df0712 0x3cc1c481350051 0x4d61b8859a81e7 0x4b4099802d0d15)) (q (w 0x3642c282430102 0x8c03b84430bb2 0x96412e83a9017e 0x1ae412383e502b6) (w 0x1f541b884ab0c16 0x37c1c480290006 0x4dc2df402381e6 0xa401183cb0292))) (q (q (w 0x6ec2de40238712 0x2060aa8604805b 0x2cc291802d009a 0xe541a682d510e6) (w 0xf1431180230726 0x19ec2918080805b 0xdac43980818ec2 0x8c016837106de)) (q (w 0x202016c3c50c46 0xb541b8836b092a 0xb41a483970726 0x8c1c48029078a) (w 0x1254324402d8c46 0x190c474804d0103 0x1341b88080809b 0xe24014802d0b8a)))))))) (q (q (q (q (q (q (q (w 0x21d2016c0230c46 0xe4c1a4803707ca 0x1b7c3684037848e 0x56c12c80bf00be) (w 0xdc424a832f048e 0xa4001802d006e 0xa2016c0230712 0x862026c389092a)) (q (w 0x166c1d081590cfa 0xc84340826d0afe 0xb5445f8301067e 0x23a401686230006) (w 0xe5401183930166 0x4d4026802d0b16 0x53a026c02d009a 0x13401b805f86e2))) (q (q (w 0xb61c48029005a 0x12e2026c023009e 0x9d400b8303005e 0x95447c85330642) (w 0x166a027c07906b6 0x20612b8623034a 0xa9c13882770062 0x25c0018391009e)) (q (w 0x134011802d0c46 0xe2401484950166 0x164c12080fc809f 0x1f9c193825704da) (w 0x148c059859b0fa6 0x25c02782d505ae 0x134011802d0c46 0xe2401484950166)))) (q (q (q (w 0x83c06180fc809f 0x20424183a10062 0xc8414680970b36 0x166c22e83010d02) (w 0x8c0168097009e 0xe240148495009a 0x8c01680970b16 0xea403a8238809b)) (q (w 0x91c19783e504b2 0xa2026c04d009f 0x8c04b838900be 0x16f2016c02d009a) (w 0x47a026c1c710a2 0xba4205811705ba 0x119c232818f0096 0x9f404f804d08ea))) (q (q (w 0x159c1d283a9049a 0xe4c1ca834905b6 0xe8c1e58267102e 0xa424a85d5005a) (w 0x8c2bf80970712 0x13401b85c4809b 0x136011857f012e 0xf4c32486f70be9)) (q (w 0xa424a8023006e 0xde016804d0712 0x25c2c9886b0b15 0x1341e783d3006e) (w 0x8e01683cb0046 0xf4c1d288570c91 0xf2c24a87610196 0xa4016802306e2))))) (q (q (q (q (w 0xfdc35640238712 0x38c21683010772 0x822016c4910d02 0x83433a80378216) (w 0x103407a404d8956 0xf84023805f884a 0x179a023c17b0956 0xd240168047009a)) (q (w 0xe4c47482d305aa 0x226a016c023072a 0xb4048822703d6 0x5ec25588df0c46) (w 0xd2402f402d8046 0x12ac1ca839305a6 0x11c0488226808f 0xf8409c810503d6))) (q (q (w 0x12ac01686890572 0xda016c02302f6 0x16a201bc4ab041a 0xb403480b90516) (w 0x1d02016c0230956 0xe44023c08b0112 0x17e03a854e809b 0x17d444e80750aa9)) (q (w 0x25c2cd40818122 0x1e422e87708113 0x54203cc6230006 0x12ac42d408b8602) (w 0x8040fc81648173 0x22bc2ec808300ce 0x148c14880a50172 0xf9c0b788730166)))) (q (q (q (w 0xb5416988e90c46 0xe4c1a68349072a 0x1d02065c0230187 0x1062033c1d100ce) (w 0xfc3b5877d0096 0x5f40c68421013e 0x29403385690bde 0x5bc43980b30522)) (q (w 0xd34065862307ce 0xb4c16a82db0692 0x8c1ca839311d2 0x23940ea888a80cf) (w 0x1f542018083090a 0xb5c16a84270842 0x5f4023839105a6 0xb430a856b0bb2))) (q (q (w 0x188c01183e702de 0x11e0338095012e 0x21cc05980790b35 0xb544748047005a) (w 0x19e1c98349072a 0x20e023802d0b09 0x103c0be84950849 0x4ac2b1859b05d2)) (q (w 0x70204ac3e71226 0x7cc4328139040a 0x5bc0418099012a 0x11c133802307ce) (w 0xf6c084404780ce 0x158c2c08593007e 0x5840fe8448807f 0x1c4410a813b027a)))))) (q (q (q (q (q (w 0x1a243e685d703a2 0x13dc28685030a96 0x15b443980b30522 0xb6c1a4834d0172) (w 0xe4c47482d305aa 0xf9c31180ef072a 0x12ac034406782de 0x25c04ac5f10107)) (q (w 0x11c01182ab00ce 0x19c023858280cf 0x1ae4123887e808f 0x19e1f380b90c16) (w 0xcbc02183eb0509 0xc03340a5848e 0x8c1ca82d3008e 0x21cc37b86488167))) (q (q (w 0xd2405280b30197 0x8c1ca839305a6 0x1342ec40b3808e 0x5bc033802d05a6) (w 0x25c02380230006 0x32c033402d8166 0x13601180a50006 0x19e16980a50b15)) (q (w 0x3e2c58249001d 0x19e1a480670721 0xbbc12e82e502e5 0x158c123832f014a) (w 0x19c00740b38b16 0x3e0238023005a 0x3c16980a50be9 0x2040118047072a)))) (q (q (q (w 0x3e0118047001e 0x176446f859f0105 0x219c01c402d82de 0x2e420f82d3058e) (w 0x11e1f384ab02f6 0x19e2ef88df0c15 0x20646f81ad0bdd 0x74429180190429)) (q (w 0xc4c0664019878a 0xa9435f826f03d2 0x8c45787d50c36 0x3fa05cc19306e2) (w 0x32e2388349038e 0x3362318873092a 0x1c440e884490031 0x33433d859b030a))) (q (q (w 0x8c1f380470172 0xdac1b783710c46 0x3342f74019801e 0xb61f3816f005a) (w 0x444223824f0465 0x169430d80d100ee 0x6401640478bb2 0x6600783710046)) (q (w 0x125441d80370be1 0x1a2016c46306d2 0x33206fc49902ae 0x3342f840e387ce) (w 0x8c00c80df07ce 0x3341b88604819b 0x164a00cc00f0032 0x3e2066c613012e))))) (q (q (q (q (w 0xc9206fc6130b62 0x39403880f38606 0xdc05c407184ae 0x132c07984ba806f) (w 0xecc01b40b9806a 0x23406f4037801e 0x31a01bc023006e 0x5c038803502e2)) (q (w 0x95c072827104ea 0x20ec0664035830a 0x26401a8463092a 0xc01b820d012e) (w 0xe3c1b4802301de 0x2e201ac00f0032 0x3941388275002e 0x26401f862304ae))) (q (q (w 0xd40408047012e 0xdc41b4802301de 0x5e0078019071e 0x8c30d87d500d1) (w 0x3c1b880170b72 0xdc400b80190112 0xb40074017801e 0x5c00c8125002e)) (q (w 0x5c00783710c0a 0x20409285f0805b 0x8c00c8017005a 0x176200bc00f06e2) (w 0xdc0338081020e 0x3c1b8802301de 0x48c27d4019802e 0x66414881f103da)))) (q (q (q (w 0x1c440e88355042a 0x38c011402d830a 0x13fa01bc019006b 0xfe0ae84f105b2) (w 0x5c023c0b30045 0x6401b8099012e 0x28402f889c8033 0x7b4091803e806f)) (q (w 0x8540cc839703e2 0x61438881d1005a 0x33c008402d812e 0x17bc36880630a9e) (w 0xdc30d859b005a 0x19ec32485b90086 0x8c07780030032 0xdac1b783710c46))) (q (q (w 0x1812008c017001e 0x3c1b880110032 0x12ac0348022801f 0x3c1e683cb07ea) (w 0x1d42a440118046 0x4435c860b04b2 0x4600783cd0006 0x5ec255810500d1)) (q (w 0x5e011800f0796 0x10c12382350501 0x8a00cc0d3065e 0x30c03c402d811a) (w 0xe4c03e86150046 0x1cca01bc37111d2 0x10c2a88283021a 0xdc35c860b00b6))))))) (q (q (q (q (q (q (w 0xe541c988e905a6 0x186c1b8807d0056 0x184c2f88185005a 0x4400b86150bb2) (w 0x3c1e580230006 0x32c43940118c46 0xd4008401788c6 0x2d405b80188057)) (q (w 0x29402685f48033 0xe541c982d30692 0x21b412c402d8046 0x19242cd832f03a2) (w 0x4401683710c0a 0x17ba016c00f079a 0x4401685d70dee 0x1bdc33a402d8056))) (q (q (w 0x1d240cc40358bfa 0x3c1e58185038a 0x9ac0458320806f 0xdc4047839511d2) (w 0xdc2ff86050bea 0xd400c827d017e 0x188c00783cb0046 0x66016802b0022)) (q (w 0x175c2f781b90bcd 0x4400783cb0032 0x8a008c02d0056 0xa2a008c01102de) (w 0x660bd84ab04a2 0x8c1e680830c15 0x12ac15c402b801e 0x1a2a016c0230c26)))) (q (q (q (w 0x64121825d05c6 0x91c155832f014a 0xac12383a90886 0xaac00783cb005a) (w 0x6600880230122 0x5ec25582af0451 0x66404385848057 0xac2ec81850d9a)) (q (w 0x2441e5827d017e 0x8c007801102de 0x168c04a40198032 0x11a00cc0230032) (w 0x26404b8593079a 0xae00c800f0022 0x2fc01b81b90bdd 0xf2c011808d04fa))) (q (q (w 0x6404b8583001e 0xac0ec802b0022 0xb0c132400f8046 0xcbc02180a50502) (w 0x6040284011848e 0xa42e585fb0836 0x182a00cc00f0cca 0x1b941c285bf032e)) (q (w 0xca400781890416 0x1941b08783087e 0x86a011c0190952 0x17c40f2821f031e) (w 0x10f4254875f0046 0xd843c1843f08ca 0x1e0c21f83190032 0x22011c01906c2))))) (q (q (q (q (w 0xe6c0c782f1062a 0x1b040a9836901ce 0x7cc10a809110c6 0x116c254875f038e) (w 0xd843c1843f08ca 0x642548065027e 0x64254833d0046 0x6626181468013)) (q (w 0x22ba011c1310435 0xd8443c803906a6 0x1ee2015c2ab07ce 0x1844336834b06a6) (w 0xaac02883e70056 0x19b4423834a8057 0x9fc0f4402d80a2 0xd2c01686bf081e))) (q (q (w 0xac10683750cda 0x3c0c983e700a2 0x39415481fa8057 0xb607781850c62) (w 0x1842015c02b0011 0x2400785af0106 0x2420d8374806b 0x16201ac035001e)) (q (w 0x17ec007802d001e 0xac3118009001e 0x12a41ba402b806a 0xae004802b005b) (w 0xf3401680110c7d 0x5bc2f240118796 0x3c00480110056 0x1992008c009005a)))) (q (q (q (w 0x44004800f005a 0x4642982a08013 0xae231844d1131 0xa400484950139) (w 0x35c2ac402d801e 0xb430881e30356 0xd60168077001e 0x12416988c100a9)) (q (w 0x11d2008c2a10022 0x15cc04f80110f22 0x172c2d7815302be 0x37401880188023) (w 0x3dc07e82130033 0x8ec01080af0022 0xeac1d48631017e 0x1441ea81f3103e))) (q (q (w 0x199c3138009074a 0x172c1e9802d0052 0x3c31f8035001e 0x4600785fb0b22) (w 0x218c07b801901f9 0x774210401987a6 0x2bc00c815302be 0xea405f86310476)) (q (w 0xf54205827d03e6 0x199c31383a500a2 0x441a3859107a6 0xd401480090bf6) (w 0x1dc007863f0b96 0x34c2ac4011805a 0x24007801107b6 0x3c442809c8023)))))) (q (q (q (q (q (w 0x2ec119400f8012 0xcb403b880d049e 0x21aa007c011001e 0x26007800907b2) (w 0x183a007c7050619 0x11da008c60d0012 0xc2f1401983ca 0xc2a340218bc2)) (q (w 0xc44340298012 0xf84075402d8fd6 0x17e400185f6806b 0xfe000860e806f) (w 0x2432640478022 0x2401040498006 0xf8c1d4404d8bc6 0x1561f7810480a3))) (q (q (w 0x2f405b83e30755 0x2c01440598b6e 0x2c014c62500b2 0x16625887aa8017) (w 0x1062cf81e30081 0x189202dc0730c49 0x1ac377403b8076 0x10e4408405f9082)) (q (w 0x10e41d340638662 0x9c031831a80cb 0x19fc2a7833100ea 0x2433140278cae) (w 0x1e7a013c657004e 0x82031c335095e 0xde4414402182c6 0xf8c45b40218042)))) (q (q (q (w 0x1c6258879e80cf 0x8fa010c0210bd9 0x2fc022407387ca 0x1ce039815301ee) (w 0x1e60b582690739 0x1e203ec2630d89 0xb541c840798956 0x134010408186e6)) (q (w 0x13624a88008043 0x21e1d283db01f5 0x2260e1812f0235 0x22e13182cb0ff1) (w 0x1722046c0090c3d 0xc330408f8006 0x12b419540918caa 0x9f204ac0a703c6))) (q (q (w 0x1bf204cc8251196 0x127c1a2409d8856 0x29e1b080a8814b 0x2b2054c33305c1) (w 0x12ac0f040ad896a 0x2ce155810e815f 0xd205ac4ab01e9 0xfdc1174035886a)) (q (w 0x2e61f2818a816f 0x1e2a02ec4ab00b9 0xf3c2e340bb879e 0xc30740bd8c9e) (w 0x1f2407b40c38c1a 0xf6412583ac818f 0x12ac3d884708197 0x33e254875e819b))))) (q (q (q (q (w 0x34e00180090c9d 0x120206fc0090b8d 0x384343409d813a 0x22c3c040e3879e) (w 0x11a41c1848a8117 0x1c0403086cc81cf 0x3ce0a9811c81d7 0xaca07ac2f30de1)) (q (w 0x7c426040f9885e 0x81c24f86f481f7 0x18940f187a281ff 0x1c9c307810580b6) (w 0x31a083c6590b1e 0x22421140c781ba 0xdf420782e7091a 0x11c41ae83630fd6))) (q (q (w 0x42623185ad0f06 0x196a085c1db0041 0xd8c3f5410d9092 0x78c010410f86ba) (w 0x7cc070809c8223 0xe941ea881e813b 0x113c00186e2822f 0x1932038c0710d3a)) (q (w 0xc32b411b8006 0x1632092c663023b 0x193a095c58f0006 0x82097c65b0006) (w 0x34c32d41318582 0x4d602486588267 0x21c01a809908dd 0x21e0018658806b)))) (q (q (q (w 0x193209bc0030b1d 0x6141fe413b810e 0x10340538006827b 0x7b407d40078816) (w 0x19e258806681f7 0x107c163806d0719 0xf8c34d8079084e 0x1c413384b10b3a)) (q (w 0x23e04785c6827f 0x50e113838b0445 0x19420a4c00101bd 0x25411b414f8012) (w 0x16ac1844151826a 0x55600080091092 0x16ac05084ab0285 0x2da0abc0010012))) (q (q (w 0xa7410280dd11fa 0xecc1b888ef0252 0x55c0ff812103d6 0x242d581550cae) (w 0x16ac0aa81510002 0x20a090c0010012 0x2409081490b56 0x12ac00c41218002)) (q (w 0x17dc03f81488033 0x71c1b8808d00d2 0x78c01080010b56 0x18ea034c4ab0012) (w 0x48401b407f815e 0x4004807f0012 0xc140a4407f80d2 0x12ac04a80530042))))))))) (q (q (q (q (q (q (q (q (w 0x29a046c0030b56 0x17404641498152 0x18ec11b83d30c9e 0x29c05482e7108e) (w 0x16ac25585c7026a 0x1ce4010405d8006 0x1fc36d8656811b 0x1fe001808d0266)) (q (w 0x2f431d82ad015d 0x23600185c707a6 0x5d409983d5084d 0x1740f581ff121e) (w 0x29c17385ab0956 0x84046807f026a 0x12ac1a080030b8e 0x1b9c36480030b56))) (q (q (w 0x12ac1068003026a 0x17403480ae80bb 0x4cc1ef813880d3 0x217a03fc1f30302) (w 0x1ad425482f30292 0x1a4061807f026a 0x1a600182670b8e 0x4e03484a90025)) (q (w 0x23bc10283b70e0d 0xdc409c829d0c9e 0xc0f980130276 0x11a009c06907e2) (w 0x16ac03480130106 0x68c01040138006 0x1a60d38020808f 0x8203bc0770041)))) (q (q (q (w 0x644010407f8356 0x2360ef80208107 0x82054c0d10041 0x64c06c40bd81ae) (w 0x35e0f3802081a3 0x8206cc2a10041 0x1b3c010413b888a 0x556304802082a3)) (q (w 0x820abc16f0041 0x2e4010406f80de 0x5660c982368173 0x82011c1930045) (w 0x229c0104095812a 0x5763ff802082b7 0x82083c1070041 0x41401041618682))) (q (q (w 0x16e02d8020820b 0x8208bc1170041 0xf0c3274007800e 0x16c0a840218caa) (w 0x32e1d280ca82a3 0x3320a8c4ad02a1 0x71c188823b017e 0x54403584bf05f2)) (q (w 0x192c01b83490256 0x12b40888476819b 0x33425684768223 0x71c17c812a82a3) (w 0x192c066811102a2 0x1d43ae40cd806e 0x1f840c3832680eb 0x54603186548223))))) (q (q (q (q (w 0x18ec12b80f9035d 0x195a07cc0e1079e 0xae0f581f30056 0x18ec42480130cad) (w 0xac30681eb0242 0xe24056805c8027 0xd42e3402b8042 0x16ac015863b07a6)) (q (w 0x176256864f0042 0x174090802b0c75 0xae010864f0c96 0x17602480530021) (w 0x882056c43b00d1 0x48625581430676 0x163a0a1c0ad08a9 0x18c33041639086))) (q (q (w 0x22dc032814282cb 0x7a032c07710fa 0x227c22c401f81f6 0xfb425183e3071a) (w 0x107a0b5c4a30287 0x1982044c74d0112 0x20b42fc416b82d6 0x198a0b6c5c90306)) (q (w 0x1ce432d40ff81fe 0x16b424f82270672 0x3fc33185c9040e 0x3fe33185ad0216) (w 0x1fc05ec0bd0c49 0x5be0e382b08217 0x42e0e3805b0215 0x3ce054803b01e5)))) (q (q (q (w 0x40e0b3871d0205 0x15c410c80930b1d 0xec08585ad0206 0x1a404181830bf2) (w 0xee07980a900b6 0x7cc33180d70115 0x196c04185ad03d6 0x60c0d980db02da)) (q (w 0x5b432d80cb0362 0x2b40ae807f0c4a 0x16c03481830276 0xee05e803b0bf2) (w 0xee01d81050c1d 0x17e4050847901fd 0xc06f405b8c1e 0x18c2e940698b92))) (q (q (w 0x103c036407f80d2 0x174c47184930d2e 0x1fdc34d408380d2 0x174c09f85bf012e) (w 0x172c041876100d2 0x107203fc57f00fe 0x1a6c03682c5059e 0x174c251807f07c6)) (q (w 0x12a41cd406980d2 0x1fe091870080db 0x652007c06b001d 0x1ae03588410862) (w 0x482034c069011d 0xc06640838142 0x5240a0408b860e 0xdda047c08b095a)))))) (q (q (q (q (q (w 0xe2402e40ad895a 0x22c2d580cd041a 0x49423e868080bb 0x2ec1598289085a) (w 0xdfc02e806901f2 0x18ec0158257079a 0x23c256808b019a 0x22c0a840bb815a)) (q (w 0x18f2056c0ad0176 0x54205dc63b0006 0x63c01140bd8006 0x1e0c21e843f08ca) (w 0xc05380bd10f2 0x14a011c0ad02ca 0x242029c17b00aa 0x8c25680530072))) (q (q (w 0x5940568003014e 0x95c07180688047 0x334015863b00ba 0x624011808f0116) (w 0x8c02080948047 0x6d405386c28047 0x108c00381328057 0x83c07c84a905ee)) (q (w 0x4400485ab02a6 0x11a003c0230006 0x84c0d881c70306 0xd5c05f81330026) (w 0x44004800701fa 0x4ca003c0230006 0x61434a882d0026 0xe600183d30012)))) (q (q (q (w 0x15ba023c0930255 0x99c01c8047000e 0x8c001801107a6 0x46409940078012) (w 0x108c213840307aa 0x57c2b784a905ee 0x441e9800902a6 0xa2201cc0230006)) (q (w 0x4cc24b838104ae 0x240f98013024a 0x8c001801107a6 0x74c06e80c8808f) (w 0x139426e809b028e 0xac26184bd02b2 0x4cc0198031005e 0x84c07c8007038e))) (q (q (w 0xe40238631042e 0x99c1c4862307a6 0xc008814f0012 0x5640ad40078046) (w 0x84c0e3802b005f 0x241c483db0026 0x4e01180030022 0x21e423880b3014d)) (q (w 0x84c015c1c70952 0xc008800700d2 0x125c42240318046 0x7cc3bb81250806) (w 0x95c018803383d6 0x4400480130266 0x1c03480230006 0x4cc25480348027))))) (q (q (q (q (w 0x242d58267079a 0x16ac01a40318006 0x7ea01ac0030012 0x3940ab8623030a) (w 0x84413380350266 0xc4009820f0c62 0xc008800700d2 0xba009c4a90046)) (q (w 0xe241ed8035092e 0x440048032805f 0x852019c0230006 0x4cc12b80330056) (w 0x1a40188013005e 0x99c0118011000e 0x2a403440078006 0xae01185f88027))) (q (q (w 0x108c035841301b1 0x163c173821902a6 0xac30785ad021e 0x17e2017c1c70952) (w 0xbc403683690d82 0x119400e87eb0063 0x192c017846f08b6 0x424331802b0c1e)) (q (w 0x183a017c20b0952 0x424331802b0062 0xc6254846f08b6 0x1194018801d0fd5) (w 0x36200ec4a908de 0x24c2b880d5001e 0xd8c087858f05ce 0x82c325801d0692)))) (q (q (q (w 0xac30785ad005e 0xea007c0a3038e 0x163c015860f00d6 0x3c067864b0952) (w 0x1042558160801f 0x113c0a1401d8142 0xf440bc402f8962 0xb32019c3710063)) (q (w 0x1a4089817b0016 0x195c259864d0066 0x1641e383e3086e 0x8403884b1005e) (w 0x861ee85f7089e 0x82017c04f0be9 0xfa4034402180ce 0xce416184248067))) (q (q (w 0x127c362840900fa 0xf942d0403587aa 0x2401b403985e6 0x2c11940418bf2) (w 0x240288560808f 0xa5c02382390c4a 0x11e01482930536 0x53a028c3f100d1)) (q (w 0xccc07a40538006 0x16602780b880ab 0x2c202ec4950111 0x5ec0344067818a) (w 0x1b61f9806880d7 0x1a203ec3e700d1 0x10c034408987b6 0x1a607780ec8087))))))) (q (q (q (q (q (q (w 0xb2045c0ef01a1 0xa4c02382970536 0x13c30640298052 0x52c034402d8c16) (w 0xcc19a8854808f 0x2460038134811f 0x24e33b83c30cdd 0x2561e180210c25)) (q (w 0x17e42fe86890be9 0x29e004863a8137 0x2a6251803308b1 0x2a605483310235) (w 0x2a42fd83871059 0xf0c33283510c7e 0x2a4024866a8153 0x127c03586dc8093))) (q (q (w 0xa241b4803080d7 0x2bc04c40a984ae 0x1e41ea839908ee 0x2b602786488133) (w 0x17da006c00d0051 0xec2011c60d0046 0x1832057c07d0026 0x12432c403f807e)) (q (w 0x17dc00085f88093 0x2ce1ff812a8163 0x5e24a807d002d 0x2e600b80970255) (w 0xfa00bc6ff002d 0x2e43058613079a 0xf340008658807f 0xfc326863f0cca)))) (q (q (q (w 0x2e6001800e807f 0x1c2fb40bd807e 0xfc05e863b0c96 0xffc09b403f80d6) (w 0x17c09540bd8092 0xccc17982850476 0x2f401f80510086 0x5c32640438186)) (q (w 0xfa00bc0430c1a 0x39a00bc01700aa 0x16341b3887103d6 0x2fc02283ab086e) (w 0x21cc0e385f70e02 0x10e32684950562 0x5c01f800b00b1 0x17435f401780d6))) (q (q (w 0xfe204844d092a 0x11600b800b0112 0x1460c280c701d5 0x125410c81c70d7d) (w 0xc2fd858f012e 0x236a02ec00300b6 0x1da410c405f81f6 0x5439c805f024e)) (q (w 0xf3c1ab80e101ee 0x7ac001810d0cba 0x16a00ac05d008a 0x21c00a805d8006) (w 0x4b404540158172 0x540b7821280bf 0x11e0238084802b 0x172035c00100b5))))) (q (q (q (q (w 0x12542134015802a 0x1740af857505ea 0x2c41e583cf0f2a 0x5600a8153008a) (w 0x20c202ec00102c5 0x41c438836903d6 0x71c02e80d90b1e 0x1254000800b0562)) (q (w 0x560358015026a 0x541e780030cb5 0x11c0864015808a 0x11400080150766) (w 0xf2c005803e80bb 0x5605c805d002a 0xf94021403f8bee 0x18ec0988043802a))) (q (q (w 0x118c24a81a90152 0x11401f864f0016 0x16202ec0150c96 0xc431d800b0086) (w 0x192c01f805d06d2 0x10e00a80450c9e 0x21240f587510279 0x11401f8043002a)) (q (w 0x10e021800b00de 0x192c12b80550c75 0x127400a83810512 0xfe01f80450086) (w 0x193c20480471089 0x12740228015007e 0xbb4210403f8086 0x1a40a28747001a)))) (q (q (q (w 0x102422683cb008e 0x18ec3628261010a 0xfc1e7864f07a6 0x14201fc015008a) (w 0x39c2c684370e12 0x1cc1f280a5001a 0x194400e890f03d6 0xfc306849f0c3e)) (q (w 0x11407083cf002a 0x192c05480e50c76 0x127c32783cf0bee 0x54022803f0c1a) (w 0x343f780348087 0x2434234800b014a 0xfc306849f040e 0x5600a80430812))) (q (q (w 0x20a006c35f0019 0x2c08f40358016 0x10e00581fe807f 0x2d2022c00b01b1) (w 0x2c03c40478016 0x156005815480a3 0x26202cc00b02d1 0x7440a6400b8016)) (q (w 0x1a601a861880bb 0x1ea035c05d0b31 0x6600c80470086 0x180c33f806b00d1) (w 0x21cc1a480048087 0x5dc02b82b0800b 0x27c02c82e90096 0x1443985790202)))))) (q (q (q (q (q (w 0x10c32a8495009a 0x1a433086470006 0xc32a4005809e 0x1633080050087) (w 0x11e00280a30cd5 0x1984001820b0ca9 0x16002866b008e 0x11e0cc80610339)) (q (w 0x141e1804f025d 0x136010861a8097 0x116202bc0210c19 0xb202cc33700da) (w 0x1742c9402d8042 0x25433a805d8bfa 0x22da030c0050786 0x12019c0050066))) (q (q (w 0x15c019c0330946 0x7cc14c4069800a 0x195c2fb816b06e2 0x18603080690066) (w 0x25401080310be1 0x5ac002804d06e2 0xf0c02e802180c2 0xf0c04d4031800a)) (q (w 0xdc43878267000a 0x84030803102d6 0xeac21b84508043 0xcc401384a307c6) (w 0xf1c01080050cae 0x128c02c4021800a 0x8400280330c76 0xb60168004804f)))) (q (q (q (w 0x141e1804b0c81 0x8438780ac8063 0xb4018802702d6 0x21ec010802f0042) (w 0xb6010869f000a 0x193c2fb80e10ea5 0x183443d80050786 0x1c434f8027005a)) (q (w 0x12010c0050042 0x9e01080490776 0x15c0e4887b0cad 0xcd41e1864f0bee) (w 0x1240138005011e 0x160b580030042 0x183a010c0090b1d 0x16c33140278056))) (q (q (w 0x73c03f88628057 0x361b2800c805b 0x1972013c0270cb1 0x54092402f80a6) (w 0xc00480228063 0x18f2011c135004e 0x5432b4027814e 0x12e00780488067)) (q (w 0x12026c0410009 0x61412240538012 0x183c029804d0eaa 0x492026c03500a6) (w 0x54061805790ca 0x10401a8005009a 0x7c34a404d800a 0x66c380801b0cba))))) (q (q (q (q (w 0x6e0298755030a 0x48c10c80970041 0x1400d81cf0e02 0xd4029860f0096) (w 0x47200dc0050082 0x14026801b002e 0x10443280c2802f 0xd400b801b000a)) (q (w 0x5c059864a802f 0x5e00b804b0036 0x6c00b80350185 0x460088004802f) (w 0x1c4438080f10365 0x242c7809703a2 0x1041838011030a 0x122008c005002e))) (q (q (w 0x452008c0110456 0x19c38086cd008e 0x1bb41b881290182 0x614002802f0c46) (w 0x1f0a00dc01703ae 0x116c2a58081121e 0x11c4278834903d6 0x7540e68019044a)) (q (w 0x5c0eb80a1038e 0x4ca00cc0510956 0x1c0405f827d0e72 0x163c027863d0032) (w 0xc1c106801b005e 0xaa00cc005002e 0x1402080190012 0x12200cc011041a)))) (q (q (q (w 0x4600880190312 0x66002801500ad 0x8940e382f90b1d 0x2c099890f03d6) (w 0x30c05084ab00a2 0x192c00280170032 0x4400280b10017 0x2dc15f87068033)) (q (w 0x7cc0948485040a 0x6c1b8802d0392 0x4940eb80190002 0x1240588015002e) (w 0x12a000c0050022 0x8c0e4812f02b2 0x4941c480b1002e 0x1400880150002))) (q (q (w 0xf4c02780268003 0xc1c00b80050002 0x442005c00b0023 0x4cc1e5800b06e2) (w 0xc400b8001079e 0x8f2005c0050022 0x12401e827d00be 0xf3c09980410016)) (q (w 0x2e00b80050002 0x5c00083d30175 0x600580050022 0x4c03e813b0755) (w 0x2ac00640058002 0x12541588873008a 0x3603a80548017 0x2600080090075)))))))) (q (q (q (q (w 0x1600080770009 0x532008c0970fed 0x72c0744015838e 0xfc1aa834d03a6) (w 0x119c1c982150ac2 0x4400a847508ca 0x20941268599012e 0xdc43118673022e)) (q (w 0x14387809303e6 0xcc403240058002 0x180a008c0010946 0x19fa002c011000a) (w 0x400280110016 0xd84006400582d6 0x40028049065a 0x142298618800b))) (q (q (w 0x16000801d0012 0x26000808d0fe5 0xa2005c0010075 0xeac057813b004a) (w 0x36000807d0026 0x7cc0c0813901a5 0x10438780d307aa 0x2c002800d0062)) (q (w 0x2c00280428023 0xc30640118022 0x2c0008005003a 0x3a008c4530022) (w 0x100c01c863b0122 0x1934019800d013a 0x1400e860d0022 0x1c05d400d8002)))) (q (q (w 0xfc2068039001e 0x45c00284a90012 0x1954006864f0002 0x44002864d00c6) (w 0x4001800a8003 0x400280368003 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h114 h120 h122 h126 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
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
  have u11 := (R u75 Z512 75)
  have u73 := (R u79 (R u76 (R u75 Z539 75) 76) 79)
  have u67 := (R u79 (R u76 (R u75 Z543 75) 76) 79)
  have u91 := (R u79 (R u76 (R u75 Z544 75) 76) 79)
  have u107 := (R u79 (R u76 (R u75 Z545 75) 76) 79)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2581187 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1583,(R u101 (R u85 Z2746 85) 101),(R Z4060 u91 91)⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),Z1868,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R Z669 u69 69) u73 73) u78 78)⟩,⟨Z1022,(R u57 Z2076 57),Z3550,Z1022⟩,⟨Z1229,(R u79 Z2418 79),(R Z3944 u78 78),Z1229⟩⟩,⟨⟨(R u65 Z68 65),(R Z1654 u92 92),(R u120 (R Z2908 u118 118) 120),Z4082⟩,⟨(R u79 (R u76 Z809 76) 79),Z1905,Z3300,(R u79 (R u76 Z809 76) 79)⟩,⟨Z1076,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3651,Z1076⟩,⟨Z1331,Z2488,(R Z3985 u91 91),Z1331⟩⟩,⟨⟨(R u76 Z185 76),(R Z1735 u50 50),(R u121 Z2941 121),Z4107⟩,⟨Z894,(R u37 Z1972 37),Z3323,Z894⟩,⟨(R u21 Z1142 21),(R u37 Z2287 37),Z3757,(R u21 Z1142 21)⟩,⟨(R Z1470 u157 157),Z2641,Z4020,(R Z1470 u157 157)⟩⟩,⟨⟨Z465,Z1797,(R Z3129 u62 62),(R Z4130 u107 107)⟩,⟨Z945,Z2042,Z3489,Z945⟩,⟨(R Z1205 u56 56),(R u126 Z2367 126),Z3872,(R Z1205 u56 56)⟩,⟨Z1537,(R u120 Z2680 120),Z4039,Z1537⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u79 Z1595 79),(R u120 Z2837 120),Z4066⟩,⟨Z684,(R u37 Z1875 37),Z3259,Z684⟩,⟨(R Z1039 u92 92),Z2135,Z3602,(R Z1039 u92 92)⟩,⟨(R u57 Z1245 57),Z2435,(R Z3948 u78 78),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1658 u92 92),(R u57 Z2924 57),Z4086⟩,⟨(R u76 Z820 76),(R u37 Z1913 37),(R u126 (R u120 Z3304 120) 126),(R u76 Z820 76)⟩,⟨(R u21 Z1084 21),Z2260,Z3666,(R u21 Z1084 21)⟩,⟨(R Z1339 u122 122),(R (R (R u114 Z2588 114) u118 118) u122 122),Z3994,(R Z1339 u122 122)⟩⟩,⟨⟨(R u79 Z334 79),Z1753,(R u121 Z3026 121),Z4113⟩,⟨(R Z908 u50 50),(R u101 Z1988 101),Z3351,(R Z908 u50 50)⟩,⟨(R u85 Z1159 85),Z2329,Z3774,(R u85 Z1159 85)⟩,⟨Z1501,Z2646,(R Z4024 u107 107),Z1501⟩⟩,⟨⟨Z477,Z1822,(R u121 Z3143 121),Z4136⟩,⟨Z962,(R u120 Z2047 120),Z3500,Z962⟩,⟨(R u120 Z1215 120),Z2382,Z3901,(R u120 Z1215 120)⟩,⟨(R Z1547 u78 78),(R u114 Z2688 114),Z4044,(R Z1547 u78 78)⟩⟩⟩,⟨⟨⟨Z35,Z1620,(R u120 Z2841 120),Z4070⟩,⟨Z777,(R u37 (R Z1888 u5 5) 37),Z3263,Z777⟩,⟨(R u21 Z1046 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3632,(R u21 Z1046 21)⟩,⟨(R u121 Z1268 121),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3952 u78 78),(R u121 Z1268 121)⟩⟩,⟨⟨Z157,(R u37 (R u1 Z1678 1) 37),(R u57 Z2928 57),Z4094⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1936 101),(R u120 Z3308 120),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1107 85),(R u76 Z2265 76),Z3690,(R u85 Z1107 85)⟩,⟨(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155),(R (R (R u114 Z2593 114) u118 118) u122 122),Z4004,(R (R (R (R Z1364 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z375 u136 136),Z1760,(R Z3099 u122 122),Z4118⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),Z3412,(R u114 Z924 114)⟩,⟨(R u85 Z1170 85),Z2340,Z3824,(R u85 Z1170 85)⟩,⟨Z1512,Z2657,Z4029,Z1512⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z1839 u44 44) u164 164),(R u126 (R (R Z3206 u118 118) u122 122) 126),Z4149⟩,⟨Z990,(R u120 Z2051 120),Z3517,Z990⟩,⟨Z1220,Z2388,(R Z3908 u107 107),Z1220⟩,⟨Z1558,(R u120 Z2692 120),(R Z4050 u91 91),Z1558⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2858,Z4076⟩,⟨Z797,(R u101 Z1896 101),(R u126 Z3294 126),Z797⟩,⟨(R u85 Z1064 85),(R Z2166 u122 122),Z3642,(R u85 Z1064 85)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2484,(R Z3958 u78 78),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z178 76),(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z4102⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1960 37),Z3318,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u21 Z1130 21),(R Z2270 u107 107),Z3749,(R u21 Z1130 21)⟩,⟨(R u21 Z1456 21),(R (R Z2615 u59 59) u179 179),Z4016,(R u21 Z1456 21)⟩⟩,⟨⟨Z404,Z1774,(R (R Z3104 u92 92) u122 122),(R Z4124 u107 107)⟩,⟨Z930,Z2026,Z3449,Z930⟩,⟨Z1193,(R Z2353 u62 62),Z3867,Z1193⟩,⟨(R Z1524 u62 62),(R u114 Z2676 114),Z4035,(R Z1524 u62 62)⟩⟩,⟨⟨(R u76 Z606 76),Z1845,Z3211,Z4157⟩,⟨(R (R Z1013 u28 28) u148 148),Z2059,Z3524,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1225,(R Z2406 u15 15),Z3915,Z1225⟩,⟨Z1571,(R u37 (R u21 Z2719 21) 37),(R (R Z4055 u91 91) u107 107),Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u79 Z1587 79),Z2806,(R Z4062 u91 91)⟩,⟨Z672,Z1869,(R (R (R Z3234 u59 59) u64 64) u191 191),Z672⟩,⟨(R Z1036 u92 92),(R u57 Z2080 57),Z3551,(R Z1036 u92 92)⟩,⟨Z1235,(R u79 Z2424 79),(R (R Z3945 u78 78) u91 91),Z1235⟩⟩,⟨⟨(R u65 Z69 65),(R Z1655 u92 92),(R u120 (R Z2909 u118 118) 120),(R Z4083 u107 107)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1906 37),(R u126 (R u120 Z3301 120) 126),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3661,(R u21 Z1077 21)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2511 u50 50),(R Z3986 u91 91),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u76 Z187 76),Z1749,(R u121 Z2942 121),Z4108⟩,⟨Z895,(R u101 Z1985 101),Z3325,Z895⟩,⟨(R u21 Z1144 21),(R u37 Z2290 37),Z3767,(R u21 Z1144 21)⟩,⟨(R u85 Z1475 85),Z2642,Z4021,(R u85 Z1475 85)⟩⟩,⟨⟨Z466,(R (R Z1813 u67 67) u107 107),(R u126 (R u121 Z3132 121) 126),(R Z4132 u107 107)⟩,⟨Z954,(R u120 Z2043 120),Z3491,Z954⟩,⟨(R Z1206 u56 56),(R u126 Z2369 126),(R Z3896 u78 78),(R Z1206 u56 56)⟩,⟨(R u126 Z1539 126),(R u120 (R u114 Z2684 114) 120),(R Z4040 u107 107),(R u126 Z1539 126)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u79 Z1599 79),(R u120 Z2838 120),Z4067⟩,⟨Z687,(R u37 Z1876 37),Z3260,Z687⟩,⟨(R Z1040 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3604,(R Z1040 u92 92)⟩,⟨(R u57 Z1248 57),Z2437,(R Z3949 u78 78),(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u37 (R u1 Z1666 1) 37),(R u57 Z2925 57),Z4090⟩,⟨(R u76 Z821 76),(R u37 Z1914 37),(R u126 (R u120 Z3305 120) 126),(R u76 Z821 76)⟩,⟨(R Z1102 u150 150),Z2261,Z3668,(R Z1102 u150 150)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R (R u114 Z2589 114) u118 118) u122 122),Z3996,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z335 79),(R u114 Z1754 114),(R u121 Z3027 121),(R Z4114 u107 107)⟩,⟨Z920,(R u101 Z1995 101),Z3352,Z920⟩,⟨(R u85 Z1166 85),Z2330,Z3820,(R u85 Z1166 85)⟩,⟨Z1503,Z2647,Z4025,Z1503⟩⟩,⟨⟨Z478,Z1824,(R u121 Z3144 121),Z4138⟩,⟨Z969,Z2048,Z3501,Z969⟩,⟨(R u120 Z1217 120),Z2383,Z3903,(R u120 Z1217 120)⟩,⟨Z1553,(R u114 Z2689 114),Z4045,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2842 120),Z4072⟩,⟨Z791,(R u101 Z1890 101),(R u126 Z3291 126),Z791⟩,⟨(R u21 Z1050 21),Z2154,Z3637,(R u21 Z1050 21)⟩,⟨Z1288,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3954 u78 78),Z1288⟩⟩,⟨⟨Z160,(R u101 (R u65 Z1692 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4097⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1938 101),Z3309,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u85 Z1108 85),(R u76 Z2267 76),Z3742,(R u85 Z1108 85)⟩,⟨(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155),Z2594,Z4007,(R (R (R (R Z1365 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R Z377 u136 136),Z1765,(R (R Z3100 u92 92) u122 122),Z4119⟩,⟨(R u114 Z925 114),Z2011,Z3415,(R u114 Z925 114)⟩,⟨Z1182,Z2342,Z3825,Z1182⟩,⟨Z1514,Z2667,Z4031,Z1514⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z1842 u44 44) u164 164),(R u126 (R Z3207 u122 122) 126),Z4151⟩,⟨Z992,(R u120 Z2054 120),Z3519,Z992⟩,⟨(R u120 Z1221 120),Z2390,Z3909,(R u120 Z1221 120)⟩,⟨Z1560,Z2693,(R Z4052 u91 91),Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1634,(R u120 Z2903 120),Z4078⟩,⟨(R (R Z799 u12 12) u15 15),(R u101 Z1898 101),(R u120 Z3295 120),(R (R Z799 u12 12) u15 15)⟩,⟨(R u85 Z1066 85),(R Z2167 u122 122),Z3644,(R u85 Z1066 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2485,(R Z3960 u78 78),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z181 76),Z1712,(R u121 Z2938 121),Z4103⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1961 37),Z3319,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3752,(R u21 Z1131 21)⟩,⟨(R u21 Z1458 21),(R (R Z2618 u59 59) u179 179),Z4017,(R u21 Z1458 21)⟩⟩,⟨⟨(R u1 Z414 1),Z1782,Z3105,(R Z4126 u107 107)⟩,⟨Z936,Z2029,Z3469,Z936⟩,⟨Z1194,(R Z2354 u62 62),Z3868,Z1194⟩,⟨Z1527,(R u114 Z2677 114),Z4036,Z1527⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z1852,Z3227,Z4160⟩,⟨(R (R Z1014 u28 28) u148 148),Z2064,Z3525,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u120 Z1226 120),(R u79 Z2412 79),Z3917,(R u120 Z1226 120)⟩,⟨(R Z1577 u15 15),(R u37 (R u21 Z2720 21) 37),(R Z4056 u91 91),(R Z1577 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1588,(R Z2829 u56 56),(R Z4064 u91 91)⟩,⟨Z681,Z1870,(R (R (R Z3236 u59 59) u64 64) u191 191),Z681⟩,⟨(R Z1037 u92 92),(R u121 Z2096 121),Z3560,(R Z1037 u92 92)⟩,⟨(R u57 Z1239 57),(R u79 Z2428 79),(R Z3946 u78 78),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z70 65),Z1656,(R u120 Z2910 120),(R Z4084 u107 107)⟩,⟨(R u79 Z811 79),(R u37 Z1907 37),(R u126 Z3302 126),(R u79 Z811 79)⟩,⟨(R u21 Z1078 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),Z3663,(R u21 Z1078 21)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 (R u114 Z2516 114) 121),Z3988,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u114 Z1750 114),(R u121 Z2943 121),Z4109⟩,⟨Z897,(R u101 Z1986 101),Z3327,Z897⟩,⟨(R u85 Z1156 85),(R Z2299 u173 173),Z3769,(R u85 Z1156 85)⟩,⟨(R u85 Z1481 85),Z2643,Z4022,(R u85 Z1481 85)⟩⟩,⟨⟨Z469,(R (R Z1817 u67 67) u107 107),(R u126 (R u121 Z3137 121) 126),Z4134⟩,⟨Z956,Z2044,Z3495,Z956⟩,⟨Z1213,(R u126 Z2372 126),Z3899,Z1213⟩,⟨(R u126 Z1541 126),(R u120 (R u114 Z2685 114) 120),Z4041,(R u126 Z1541 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1606,(R u120 Z2839 120),Z4068⟩,⟨Z690,(R u37 Z1879 37),Z3261,Z690⟩,⟨(R Z1041 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3612,(R Z1041 u92 92)⟩,⟨(R u57 Z1251 57),Z2439,(R Z3950 u78 78),(R u57 Z1251 57)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),(R u57 Z2926 57),Z4091⟩,⟨(R u76 Z822 76),(R u101 Z1932 101),(R u126 Z3306 126),(R u76 Z822 76)⟩,⟨(R u85 Z1103 85),(R u76 Z2262 76),Z3670,(R u85 Z1103 85)⟩,⟨Z1352,(R (R u114 Z2591 114) u122 122),(R Z3998 u107 107),Z1352⟩⟩,⟨⟨(R u79 Z346 79),(R u114 Z1755 114),(R u121 Z3036 121),Z4115⟩,⟨(R u114 Z922 114),(R u101 Z1996 101),Z3384,(R u114 Z922 114)⟩,⟨(R u85 Z1167 85),Z2333,Z3821,(R u85 Z1167 85)⟩,⟨Z1506,Z2655,Z4027,Z1506⟩⟩,⟨⟨Z479,Z1825,(R u126 Z3200 126),Z4140⟩,⟨(R (R Z983 u67 67) u91 91),(R u120 Z2049 120),Z3505,(R (R Z983 u67 67) u91 91)⟩,⟨(R u120 Z1218 120),Z2385,Z3905,(R u120 Z1218 120)⟩,⟨Z1554,(R u120 Z2690 120),Z4047,Z1554⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2849,Z4073⟩,⟨Z792,(R u101 Z1892 101),(R u126 (R u120 Z3292 120) 126),Z792⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2161,Z3639,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1296,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3955 u78 78),Z1296⟩⟩,⟨⟨(R Z162 u12 12),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),Z4098⟩,⟨(R u21 (R u1 Z849 1) 21),Z1958,(R u120 Z3310 120),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1110 85),(R u76 Z2268 76),Z3745,(R u85 Z1110 85)⟩,⟨(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155),Z2610,Z4008,(R (R (R (R Z1366 u11 11) u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z400,Z1770,(R (R Z3101 u92 92) u122 122),Z4121⟩,⟨(R u114 Z927 114),Z2016,Z3420,(R u114 Z927 114)⟩,⟨Z1187,Z2344,Z3854,Z1187⟩,⟨Z1517,(R u120 (R u114 Z2674 114) 120),Z4033,Z1517⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z1843 u44 44) u164 164),(R u126 (R (R Z3209 u118 118) u122 122) 126),Z4153⟩,⟨Z995,(R u120 Z2056 120),Z3521,Z995⟩,⟨(R u120 Z1223 120),Z2394,Z3911,(R u120 Z1223 120)⟩,⟨Z1562,Z2700,(R Z4053 u91 91),Z1562⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1641,(R u120 (R Z2906 u118 118) 120),Z4080⟩,⟨(R (R Z800 u12 12) u15 15),(R u101 Z1901 101),(R u120 Z3298 120),(R (R Z800 u12 12) u15 15)⟩,⟨(R u85 Z1068 85),(R Z2168 u122 122),Z3647,(R u85 Z1068 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2486,Z3982,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z182 76),Z1723,(R u121 Z2939 121),(R Z4104 u107 107)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1969 37),Z3321,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1133 21),(R u37 Z2281 37),Z3754,(R u21 Z1133 21)⟩,⟨(R u21 Z1461 21),(R (R Z2619 u59 59) u179 179),(R Z4018 u91 91),(R u21 Z1461 21)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),Z1785,(R u57 Z3117 57),(R Z4127 u107 107)⟩,⟨Z941,(R Z2034 u56 56),Z3471,Z941⟩,⟨Z1196,(R u126 Z2358 126),Z3870,Z1196⟩,⟨(R u126 Z1530 126),(R u120 Z2678 120),Z4037,(R u126 Z1530 126)⟩⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z1855,Z3231,Z4161⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2067 57),Z3545,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u120 Z1227 120),Z2416,(R Z3942 u78 78),(R u120 Z1227 120)⟩,⟨(R Z1579 u15 15),(R u101 (R u85 Z2742 85) 101),(R Z4058 u91 91),(R Z1579 u15 15)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u79 Z1589 79),(R Z2830 u56 56),Z4065⟩,⟨Z683,(R u37 Z1873 37),Z3258,Z683⟩,⟨Z1038,Z2117,Z3598,Z1038⟩,⟨(R u57 Z1242 57),(R Z2429 u107 107),(R Z3947 u78 78),(R u57 Z1242 57)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1657 u92 92),(R u120 (R Z2911 u118 118) 120),Z4085⟩,⟨(R u79 Z813 79),(R u37 Z1910 37),(R u126 Z3303 126),(R u79 Z813 79)⟩,⟨(R u21 Z1081 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3665,(R u21 Z1081 21)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u114 Z2583 114),Z3992,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u114 Z1752 114),(R u121 Z2944 121),Z4111⟩,⟨(R Z906 u50 50),(R u101 Z1987 101),Z3328,(R Z906 u50 50)⟩,⟨(R u85 Z1157 85),(R u101 Z2304 101),Z3773,(R u85 Z1157 85)⟩,⟨Z1500,Z2645,Z4023,Z1500⟩⟩,⟨⟨Z476,Z1818,(R u126 (R u121 Z3138 121) 126),Z4135⟩,⟨Z959,(R u120 Z2045 120),Z3496,Z959⟩,⟨Z1214,(R Z2377 u78 78),Z3900,Z1214⟩,⟨(R u126 Z1544 126),(R u120 (R u114 Z2686 114) 120),Z4043,(R u126 Z1544 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1614,(R u120 Z2840 120),(R Z4069 u107 107)⟩,⟨(R u79 Z774 79),(R u37 Z1885 37),Z3262,(R u79 Z774 79)⟩,⟨(R u21 Z1044 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3613,(R u21 Z1044 21)⟩,⟨Z1256,Z2444,(R (R Z3951 u78 78) u107 107),Z1256⟩⟩,⟨⟨Z151,(R u37 (R u1 Z1677 1) 37),(R u57 Z2927 57),Z4092⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1933 101),(R u120 Z3307 120),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1104 85),(R u76 Z2264 76),Z3689,(R u85 Z1104 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R u114 Z2592 114) u118 118) u122 122),Z4000,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R u114 Z1758 114),Z3052,Z4117⟩,⟨Z923,(R u101 Z1998 101),Z3385,Z923⟩,⟨(R u85 Z1168 85),Z2336,Z3823,(R u85 Z1168 85)⟩,⟨Z1511,Z2656,Z4028,Z1511⟩⟩,⟨⟨(R Z480 u12 12),Z1831,(R u126 (R (R Z3205 u118 118) u122 122) 126),Z4148⟩,⟨Z989,Z2050,Z3506,Z989⟩,⟨Z1219,Z2387,Z3907,Z1219⟩,⟨Z1557,(R u120 Z2691 120),Z4049,Z1557⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2850,Z4074⟩,⟨Z793,(R u101 Z1894 101),(R u126 Z3293 126),Z793⟩,⟨(R u85 Z1060 85),(R Z2164 u122 122),Z3641,(R u85 Z1060 85)⟩,⟨Z1305,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3956 u78 78),Z1305⟩⟩,⟨⟨(R Z163 u12 12),(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z4101⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1959 37),Z3317,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1129,(R u76 Z2269 76),Z3746,Z1129⟩,⟨(R u21 Z1452 21),Z2613,Z4012,(R u21 Z1452 21)⟩⟩,⟨⟨Z403,Z1773,(R (R Z3102 u92 92) u122 122),Z4123⟩,⟨(R u114 Z929 114),Z2022,Z3446,(R u114 Z929 114)⟩,⟨Z1188,Z2347,Z3866,Z1188⟩,⟨(R Z1523 u62 62),(R u114 Z2675 114),(R Z4034 u91 91),(R Z1523 u62 62)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z1844 u44 44) u164 164),(R u126 (R (R Z3210 u118 118) u122 122) 126),Z4156⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 Z2057 120),Z3522,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u120 Z1224 120),Z2399,Z3913,(R u120 Z1224 120)⟩,⟨Z1566,(R u37 (R u21 Z2716 21) 37),(R Z4054 u91 91),Z1566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1646,(R u120 (R Z2907 u118 118) 120),Z4081⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R Z1904 u69 69) 101),(R u120 Z3299 120),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2169 u122 122),Z3649,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2487,Z3984,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z184 76),Z1727,(R u121 Z2940 121),Z4105⟩,⟨Z883,(R u37 Z1970 37),Z3322,Z883⟩,⟨(R u21 Z1140 21),(R u37 Z2284 37),Z3756,(R u21 Z1140 21)⟩,⟨(R u21 Z1462 21),Z2640,Z4019,(R u21 Z1462 21)⟩⟩,⟨⟨Z459,Z1788,(R u57 Z3118 57),(R Z4128 u107 107)⟩,⟨Z944,(R Z2035 u56 56),Z3488,Z944⟩,⟨Z1199,(R u126 Z2361 126),Z3871,Z1199⟩,⟨(R u126 Z1533 126),(R u120 Z2679 120),Z4038,(R u126 Z1533 126)⟩⟩,⟨⟨(R (R Z642 u5 5) u15 15),Z1857,(R (R (R Z3232 u59 59) u64 64) u191 191),Z4166⟩,⟨Z1016,(R u57 Z2070 57),Z3546,Z1016⟩,⟨(R u120 Z1228 120),(R u79 Z2417 79),(R Z3943 u78 78),(R u120 Z1228 120)⟩,⟨(R u79 Z1582 79),(R u101 (R u85 Z2745 85) 101),(R Z4059 u91 91),(R u79 Z1582 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
