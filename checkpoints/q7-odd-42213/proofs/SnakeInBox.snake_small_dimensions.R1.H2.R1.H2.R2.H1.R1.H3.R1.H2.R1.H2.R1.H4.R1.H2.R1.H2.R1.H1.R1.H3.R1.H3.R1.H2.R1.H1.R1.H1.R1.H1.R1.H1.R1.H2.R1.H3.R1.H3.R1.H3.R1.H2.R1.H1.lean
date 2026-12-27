import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2596468 : Store4 := (node (node (node (node (node (lf 57349) (lf 4094009381) (lf 119311307415701) (lf 8389615707)) (node (lf 13758505101) (lf 1482805) (lf 12839492372788973043788) (lf 3260709)) (node (lf 5838675991) (lf 12819316910) (lf 131407143297191) (lf 136349643374616)) (node (lf 1319057) (lf 13758931085) (lf 508966138500743216) (lf 1319057))) (node (node (lf 10000343173) (lf 7449485359) (lf 135804653084887) (lf 141304224768189)) (node (lf 7674566190327676371080) (lf 9002857884217955877012) (lf 53332690034775) (lf 3342661)) (node (lf 17593863946260) (lf 13758931077) (lf 7584161833) (lf 136353669906516)) (node (lf 11611218085) (lf 13893165199) (lf 1007667) (lf 11611218085))) (node (node (lf 10134560903) (lf 8781505959783715618958) (lf 136904298930389) (lf 141304157569248)) (node (lf 29138736029715) (lf 136351858458776) (lf 53332555735073) (lf 3318163)) (node (lf 7969822190145161560200) (lf 126457663250566) (lf 68726792233005) (lf 1966192)) (node (lf 96218610196615) (lf 101553901350691461298487312) (lf 2056371) (lf 96218610196615))) (node (node (lf 2751537157) (lf 132503030849681) (lf 14832853147) (lf 3227925)) (node (lf 117110136283283) (lf 68723570860085) (lf 15637979301) (lf 3219847)) (node (lf 990895282853200012) (lf 1794253) (lf 1648379043718676558) (lf 990895282853200012)) (node (lf 128104447385737) (lf 14430150867) (lf 16712130775) (lf 128104447385737)))) (node (node (node (lf 1106053) (lf 12685025453) (lf 9002984002601856041108) (lf 16980599003)) (node (lf 11745239183) (lf 32988906012692) (lf 14832853205) (lf 3211559)) (node (lf 10268893331) (lf 4094042145) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 15100813457) (lf 5436465223) (lf 141303419363505) (lf 15100813457))) (node (node (lf 13221601413) (lf 4228243471) (lf 9076798002144061571270) (lf 9445872513900345131228)) (node (lf 7674638256168252833928) (lf 3422871575) (lf 123710025195735) (lf 3260747)) (node (lf 101715094462613) (lf 5839118407) (lf 15638257833) (lf 126458199326806)) (node (lf 12148121765) (lf 1712209) (lf 67076786634802) (lf 12148121765))) (node (node (lf 13355835527) (lf 3288719377) (lf 1117015867454570708) (lf 3195139)) (node (lf 46730922074117) (lf 4228341787) (lf 53332488618016) (lf 3342691)) (node (lf 1532059) (lf 5436399625) (lf 16175177933) (lf 1532059)) (node (lf 95668787273862) (lf 132506252353741) (lf 9224480056518695862450) (lf 95668787273862))) (node (node (lf 79790579942186610048679940) (lf 1080961229026328744) (lf 16846119067) (lf 3211543)) (node (lf 99516071190661) (lf 68723570810925) (lf 1062977070576468132) (lf 117657408552976)) (node (lf 855771900466610318) (lf 5436448837) (lf 132507192058031) (lf 855771900466610318)) (node (lf 8560118005452542083208) (lf 14430134419) (lf 141303956283577) (lf 8560118005452542083208)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 47834326425623) (lf 2072701)) (node (lf 13892706439) (lf 103915996995749) (lf 15101305045) (lf 3195179)) (node (lf 118207768879239) (lf 4026925088) (lf 66528037642343) (lf 1376296)) (node (lf 123705863905425) (lf 7449731143) (lf 141303419117745) (lf 123705863905425))) (node (node (lf 7231862348606289805445) (lf 12819243183) (lf 9076798002144061472918) (lf 9335178535360133824700)) (node (lf 1812127763) (lf 3355754518) (lf 15101321423) (lf 3178845)) (node (lf 119307280490633) (lf 6912794631) (lf 16712081641) (lf 126458870415456)) (node (lf 1368103) (lf 53331750412305) (lf 2007251) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 3288702993) (lf 1117015867454554264) (lf 3293443)) (node (lf 10182981044251920580612) (lf 12685107355) (lf 9445746397715736690848) (lf 3342701)) (node (lf 12684845205) (lf 57179302821896) (lf 16980484301) (lf 12684845205)) (node (lf 22542605918217) (lf 1080987069898670284) (lf 16712114357) (lf 22542605918217))) (node (node (lf 84122371432581) (lf 3959857203) (lf 68725987057755) (lf 3326235)) (node (lf 14295408773) (lf 12685058221) (lf 1892455) (lf 138548129792016)) (node (lf 999903581619536014) (lf 7315497029) (lf 131957436039342) (lf 999903581619536014)) (node (lf 163831125229612) (lf 51132995510293) (lf 136904835801273) (lf 163831125229612)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 47834259308566) (lf 68727664771132)) (node (lf 2951695242168969052168) (lf 6936804533563976614036) (lf 16980353237) (lf 3326251)) (node (lf 18143619768341) (lf 5704818693) (lf 66527500754985) (lf 117661971955796)) (node (lf 29140078338053) (lf 16040730831) (lf 9445818464106941382832) (lf 29140078338053))) (node (node (lf 4764803079) (lf 16040452263) (lf 119311441764505) (lf 141304224686305)) (node (lf 12013756563) (lf 136901614280857) (lf 1843297) (lf 3211615)) (node (lf 7969714099905612644488) (lf 118211393151111) (lf 1117024664621465768) (lf 131956831289446)) (node (lf 56627600613383) (lf 53331750395921) (lf 2023635) (lf 56627600613383))) (node (node (lf 2751537159) (lf 62125695639569) (lf 6376087635) (lf 3178761)) (node (lf 99516071190675) (lf 16845856923) (lf 1892579) (lf 3309935)) (node (lf 12684894357) (lf 745549) (lf 1957999) (lf 12684894357)) (node (lf 468400752277356552) (lf 6107603027) (lf 2007253) (lf 468400752277356552))) (node (node (lf 756688309476966532) (lf 12550840499) (lf 68725987057741) (lf 3293473)) (node (lf 1677910035) (lf 1135011022429913260) (lf 468430992672604198) (lf 117657945423896)) (node (lf 6509830169) (lf 14832771277) (lf 508967238281003056) (lf 6509830169)) (node (lf 1417261) (lf 50583239688212) (lf 9187586568371679461560) (lf 1417261))))) (node (node (node (node (lf 155653) (lf 7315234853) (lf 9003002018649834406084) (lf 8389615675)) (node (lf 918828891648401540) (lf 33538661834789) (lf 123709890978005) (lf 3309861)) (node (lf 5838659603) (lf 4228358193) (lf 9076870068535266394310) (lf 138548666662936)) (node (lf 1843361) (lf 15906611405) (lf 141303419363565) (lf 1843361))) (node (node (lf 11074084997) (lf 4228243495) (lf 119311441649815) (lf 141304224653533)) (node (lf 7674638247921714299016) (lf 9002857885867424645268) (lf 53332690001999) (lf 3162443)) (node (lf 13745371906056) (lf 14295801989) (lf 8121032745) (lf 138552693194836)) (node (lf 99517145063557) (lf 16040845519) (lf 811091) (lf 99517145063557))) (node (node (lf 11208302727) (lf 1450033) (lf 123709622493337) (lf 141303889133792)) (node (lf 46730922074131) (lf 136351858360472) (lf 53332622934096) (lf 3342687)) (node (lf 155037179535378) (lf 5436399685) (lf 1639371844329504812) (lf 2031736)) (node (lf 127005338443943) (lf 132506252353743) (lf 1859795) (lf 127005338443943))) (node (node (lf 1677860873) (lf 132503030833321) (lf 16846151899) (lf 3277077)) (node (lf 10268876933) (lf 4094074925) (lf 15906414757) (lf 3309947)) (node (lf 990895282450497676) (lf 1794255) (lf 1648379043718479918) (lf 990895282450497676)) (node (lf 6789194545579406164104) (lf 14698586323) (lf 16577781975) (lf 6789194545579406164104)))) (node (node (node (lf 1204357) (lf 15906250925) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 13892722831) (lf 29140413874196) (lf 16980353243) (lf 3227943)) (node (lf 118207768879251) (lf 4161241136) (lf 9076870068535266164902) (lf 126455112319016)) (node (lf 10805780625) (lf 6376005711) (lf 141303419347153) (lf 10805780625))) (node (node (lf 11074183301) (lf 7449600047) (lf 8191327264458147414166) (lf 9445872513900345131196)) (node (lf 1204243) (lf 4228177943) (lf 15101321435) (lf 3293515)) (node (lf 101715094462601) (lf 6912860231) (lf 136905372803303) (lf 131955757547606)) (node (lf 11611185285) (lf 6510223439) (lf 2023669) (lf 11611185285))) (node (node (lf 11208417415) (lf 7583703087) (lf 1008925627905638552) (lf 3227907)) (node (lf 46732801155093) (lf 8254906427) (lf 8302034753247350751392) (lf 3178861)) (node (lf 1794203) (lf 5436383241) (lf 16175177901) (lf 1794203)) (node (lf 126455515504774) (lf 123709085556881) (lf 16980582645) (lf 126455515504774))) (node (node (lf 84122371432583) (lf 1080961229026328720) (lf 9224371956933029675162) (lf 3277079)) (node (lf 117108257235077) (lf 12685107381) (lf 1099005867595432100) (lf 123154966773776)) (node (lf 999887088542466190) (lf 6241787981) (lf 132507191861423) (lf 999887088542466190)) (node (lf 8560118009301034123400) (lf 14698569875) (lf 141303956185305) (lf 8560118009301034123400)))) (node (node (node (lf 1409359877) (lf 12684992653) (lf 52232641372183) (lf 68727731888189)) (node (lf 13892968591) (lf 103916265447589) (lf 15101305037) (lf 3244331)) (node (lf 14429642899) (lf 1613893) (lf 7584161895) (lf 123157382692916)) (node (lf 1351717) (lf 7449862223) (lf 9445818464107210014928) (lf 1351717))) (node (node (lf 1105927) (lf 16040468655) (lf 9076798001593970114710) (lf 9445872510601273245884)) (node (lf 3025491222364862709779) (lf 4161060886) (lf 14967070935) (lf 3244381)) (node (lf 119309428072601) (lf 56630687948871) (lf 16175145129) (lf 131956428636256)) (node (lf 3154452519) (lf 6510223437) (lf 2007219) (lf 3154452519))) (node (node (lf 1122313) (lf 7583703085) (lf 1794139) (lf 3318163)) (node (lf 10182981059645284720658) (lf 16845873339) (lf 9445746396616225063072) (lf 3211631)) (node (lf 12684845197) (lf 57179973926920) (lf 16980484269) (lf 12684845197)) (node (lf 468400752277372964) (lf 1080978823360118928) (lf 2072821) (lf 468400752277372964))) (node (node (lf 92918464454789) (lf 3557187603) (lf 68725718605909) (lf 3178785)) (node (lf 14295670933) (lf 139100905971885) (lf 56631493189671) (lf 1179664)) (node (lf 1318945) (lf 7315628109) (lf 131407076245678) (lf 1318945)) (node (lf 1433773) (lf 50583239802948) (lf 9445854497302812360920) (lf 1433773)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 51682885550102) (lf 68726725247036)) (node (lf 2951695242168969035784) (lf 9002857885867424759972) (lf 16980353229) (lf 3350935)) (node (lf 13745439023113) (lf 1459212463857246212) (lf 7047274537) (lf 123159530176596)) (node (lf 1315075283132653572) (lf 14027448463) (lf 9445818463007429755056) (lf 1315075283132653572))) (node (node (lf 2617434119) (lf 12819226767) (lf 136904298930391) (lf 141303956250849)) (node (lf 14161240211) (lf 136901614182553) (lf 53332690051153) (lf 3244383)) (node (lf 7969822190145161576596) (lf 127007486173319) (lf 1941613) (lf 138553901154406)) (node (lf 6912598055) (lf 7584096337) (lf 2023603) (lf 6912598055))) (node (node (lf 1140924421) (lf 7583703057) (lf 8255168603) (lf 3211529)) (node (lf 117108257235091) (lf 1548349) (lf 15638225061) (lf 3342703)) (node (lf 846764701211852940) (lf 745551) (lf 62129856897103) (lf 846764701211852940)) (node (lf 101716705222823) (lf 5704933395) (lf 2007221) (lf 101716705222823))) (node (node (lf 1155085) (lf 12148170899) (lf 68725718556749) (lf 3178789)) (node (lf 47830433718291) (lf 1564735) (lf 495453140528185382) (lf 123155503644696)) (node (lf 6509830161) (lf 15906513101) (lf 4169459615997977296944) (lf 6509830161)) (node (lf 3288703013) (lf 119311307530437) (lf 9445854497302006923448) (lf 3288703013))))) (node (node (node (node (lf 155655) (lf 7315365933) (lf 8117540287063797563540) (lf 8255135803)) (node (lf 9731956871) (lf 33538661720085) (lf 15101305051) (lf 3326245)) (node (lf 5838659591) (lf 4228358177) (lf 9076870068535266394278) (lf 1245208)) (node (lf 10805780625) (lf 15906480269) (lf 132507192107185) (lf 10805780625))) (node (node (lf 13221568645) (lf 3154436111) (lf 135804250415255) (lf 141304224653501)) (node (lf 7674638256168252850316) (lf 4228276263) (lf 1576312652513886286) (lf 3195211)) (node (lf 17593863946248) (lf 116561924366468) (lf 16175145191) (lf 1736788)) (node (lf 12148088997) (lf 16040714383) (lf 811059) (lf 12148088997))) (node (node (lf 13355786375) (lf 3288719401) (lf 136903762026649) (lf 3162371)) (node (lf 46732801122323) (lf 4228358203) (lf 53332622934048) (lf 3228003)) (node (lf 155037179789339) (lf 7047012421) (lf 1639378441399271468) (lf 2064508)) (node (lf 127004935774343) (lf 123709085573265) (lf 1859763) (lf 127004935774343))) (node (node (lf 2751602697) (lf 132503030833297) (lf 14967070875) (lf 3293461)) (node (lf 12147957909) (lf 8389107765) (lf 1099008067021586628) (lf 3342715)) (node (lf 990895282853150860) (lf 14631420108) (lf 1648378493358686254) (lf 990895282853150860)) (node (lf 8560118009301034123428) (lf 14295916691) (lf 136356019618006) (lf 8560118009301034123428)))) (node (node (node (lf 1204359) (lf 12684992677) (lf 9003002018649834291348) (lf 16846119099)) (node (lf 113811198713999) (lf 32988905898004) (lf 123709890928845) (lf 3309863)) (node (lf 10268893319) (lf 4161241120) (lf 9076870067985174806694) (lf 131952670539816)) (node (lf 15100813465) (lf 7449747535) (lf 141303419347121) (lf 15100813465))) (node (node (lf 13221666949) (lf 4058562945784431820814) (lf 9076798002144061571222) (lf 9445872513900345000124)) (node (lf 1543675923) (lf 4161159206) (lf 123710025162959) (lf 3342667)) (node (lf 119307280507017) (lf 6912925767) (lf 132506789404841) (lf 136353804124246)) (node (lf 12148056197) (lf 7583965263) (lf 2056437) (lf 12148056197))) (node (node (lf 13355901063) (lf 3288703017) (lf 1117012018962530456) (lf 3252619)) (node (lf 46732801122309) (lf 4501284810151336230938) (lf 9445746397716005191840) (lf 3244397)) (node (lf 14698111123) (lf 57179973926980) (lf 139104396091597) (lf 14698111123)) (node (lf 1384489) (lf 132505178579089) (lf 2040053) (lf 1384489))) (node (node (lf 92918464454791) (lf 1466419) (lf 1810525) (lf 3293463)) (node (lf 117110136316053) (lf 139100906021045) (lf 1099008066618687652) (lf 131951059927056)) (node (lf 999903581619568790) (lf 7315529805) (lf 131407143362735) (lf 999903581619568790)) (node (lf 8560118009301034107016) (lf 981902380739747986) (lf 141303956185273) (lf 8560118009301034107016)))) (node (node (node (lf 2483101701) (lf 15906349229) (lf 51682885648454) (lf 68727664902236)) (node (lf 927837190414786694) (lf 101716973625493) (lf 16980386013) (lf 3260715)) (node (lf 14429642887) (lf 5704884293) (lf 62129454243881) (lf 138550545711156)) (node (lf 29140078370853) (lf 14027448519) (lf 9445818464107210014896) (lf 29140078370853))) (node (node (lf 1543577607) (lf 12819226791) (lf 123709622509781) (lf 141304224751857)) (node (lf 10134659219) (lf 101716973658265) (lf 14967038159) (lf 3277149)) (node (lf 119309428007049) (lf 56630687883271) (lf 16712016041) (lf 138553498501216)) (node (lf 2751782919) (lf 7583965261) (lf 2056439) (lf 2751782919))) (node (node (lf 22541666164743) (lf 3288670225) (lf 6376104027) (lf 3326211)) (node (lf 10182981059645083369476) (lf 12819325083) (lf 1859683) (lf 3244399)) (node (lf 14832328845) (lf 57179973910536) (lf 139104127393965) (lf 14832328845)) (node (lf 468396903785332744) (lf 1728595) (lf 16980549845) (lf 468396903785332744))) (node (node (lf 92919001325701) (lf 483379) (lf 53332555767885) (lf 3211553)) (node (lf 117110136283269) (lf 16980091061) (lf 495453140528414790) (lf 92369177608216)) (node (lf 2214797329) (lf 7315496973) (lf 1974385) (lf 2214797329)) (node (lf 1532079) (lf 50583239802900) (lf 9445854497302812360888) (lf 1532079)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 119311441748167) (lf 141304224768237)) (node (lf 114908697043081) (lf 9002857885867424759956) (lf 9298167940976811344076) (lf 3178821)) (node (lf 18143619768329) (lf 14295867589) (lf 8121098345) (lf 126458065109076)) (node (lf 1315079681447600132) (lf 14966972615) (lf 1007715) (lf 1315079681447600132))) (node (node (lf 4764917767) (lf 16040583343) (lf 123709622509721) (lf 141304157634800)) (node (lf 7748434236364146507923) (lf 101716906541208) (lf 53332690051105) (lf 3277151)) (node (lf 7969822186296669536392) (lf 127008023044231) (lf 68727060930637) (lf 1884262)) (node (lf 6912532487) (lf 6510223377) (lf 2056419) (lf 6912532487))) (node (node (lf 22541666164741) (lf 97318524493969) (lf 14967087323) (lf 3326217)) (node (lf 12147925139) (lf 4094124085) (lf 15235326117) (lf 3252619)) (node (lf 990879889287708812) (lf 181425459019852) (lf 62129856897071) (lf 990879889287708812)) (node (lf 128105521160359) (lf 6107619411) (lf 16443416757) (lf 128105521160359))) (node (node (lf 9731940485) (lf 12550824083) (lf 12839366271999406669900) (lf 3195173)) (node (lf 1677910023) (lf 516155) (lf 128108608413863) (lf 126454038577176)) (node (lf 1297089471455625232) (lf 14832738501) (lf 508967238280806448) (lf 1297089471455625232)) (node (lf 4094042157) (lf 117112149942421) (lf 9445854496202495295672) (lf 4094042157))))) (node (node (node (node (lf 141838207991812) (lf 11879686309) (lf 9003002018649834406036) (lf 1702428837122097210)) (node (lf 113809185431687) (lf 32988906012708) (lf 139103053766869) (lf 3162407)) (node (lf 10256777027746147745798) (lf 4228259873) (lf 8781695141208057757862) (lf 98967321215016)) (node (lf 15100813465) (lf 1695823) (lf 141303419363537) (lf 15100813465))) (node (node (lf 11074117765) (lf 7449468967) (lf 122609976631495) (lf 141304224522429)) (node (lf 7674638256168252850312) (lf 4228276247) (lf 1576312102422495310) (lf 3244363)) (node (lf 17593863929864) (lf 1630279) (lf 16712016103) (lf 123159664394326)) (node (lf 11342749829) (lf 8781650092566125265038) (lf 679987) (lf 11342749829))) (node (node (lf 11208351879) (lf 62125695688745) (lf 136904298930329) (lf 3187075)) (node (lf 29138736029701) (lf 8254890043) (lf 53332622835744) (lf 3309923)) (node (lf 1269907) (lf 4765294601) (lf 16980517101) (lf 1269907)) (node (lf 127005338427527) (lf 132505178595473) (lf 1728691) (lf 127005338427527))) (node (node (lf 2751668233) (lf 132503030800529) (lf 14698569883) (lf 3326229)) (node (lf 14295441557) (lf 8389107757) (lf 1099008067021586596) (lf 116557896908816)) (node (lf 10403111055) (lf 1679437) (lf 132507192058063) (lf 10403111055)) (node (lf 8560081976655523119240) (lf 14698602707) (lf 2039929) (lf 8560081976655523119240)))) (node (node (node (lf 9798992004) (lf 11611185293) (lf 1761367) (lf 138555311210682)) (node (lf 11745222791) (lf 101716973740197) (lf 139103322218709) (lf 3162411)) (node (lf 14429659287) (lf 4161142816) (lf 1908841) (lf 138549740404776)) (node (lf 15100813457) (lf 6375989319) (lf 141303419314385) (lf 15100813457))) (node (node (lf 13221798021) (lf 11879702695) (lf 9076770979996205891734) (lf 9445872513899808129212)) (node (lf 3422724115) (lf 4161159190) (lf 15101321431) (lf 3178833)) (node (lf 119309428007063) (lf 5839052807) (lf 136904835915945) (lf 1753174)) (node (lf 810742502202318980) (lf 62128917192783) (lf 2007267) (lf 810742502202318980))) (node (node (lf 13356032135) (lf 62125695672361) (lf 1117015867454570648) (lf 3260675)) (node (lf 10182836929063844724740) (lf 12819341499) (lf 9445746397716005126304) (lf 3309933)) (node (lf 14698373275) (lf 43985163288584) (lf 139104396091565) (lf 14698373275)) (node (lf 26940786663461) (lf 132506252353681) (lf 16712114389) (lf 26940786663461))) (node (node (lf 92919001325703) (lf 434227) (lf 53332555817045) (lf 3162395)) (node (lf 12147925125) (lf 16980091067) (lf 1099008067021340836) (lf 136349106503696)) (node (lf 999903581619568782) (lf 6241755205) (lf 131957436235950) (lf 999903581619568782)) (node (lf 483373) (lf 1744981) (lf 141303956054201) (lf 483373)))) (node (node (node (lf 4630585349) (lf 15906218125) (lf 51682885648406) (lf 68727664902204)) (node (lf 1187857) (lf 103915996881045) (lf 14832804045) (lf 3309867)) (node (lf 1253401) (lf 5167947781) (lf 8121032807) (lf 1474612)) (node (lf 29139809902597) (lf 14966989007) (lf 8892402629997261095088) (lf 29139809902597))) (node (node (lf 2617319431) (lf 11745419407) (lf 136903762043093) (lf 141304224751841)) (node (lf 12013723795) (lf 136901614280873) (lf 1008928926708973774) (lf 3342685)) (node (lf 6789122479188201341064) (lf 127008023109831) (lf 136905372803241) (lf 1835104)) (node (lf 6912548903) (lf 62128917192781) (lf 2023651) (lf 6912548903))) (node (node (lf 1677795335) (lf 7583703081) (lf 8255152219) (lf 3350935)) (node (lf 10268876947) (lf 12550824091) (lf 23757373539) (lf 3285391)) (node (lf 14832607387) (lf 647245) (lf 1135039063399170220) (lf 14832607387)) (node (lf 468400752277372936) (lf 5839167571) (lf 16980549813) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 417811) (lf 68725987057749) (lf 3244321)) (node (lf 1237015) (lf 16980091053) (lf 495453140528414758) (lf 98966247473176)) (node (lf 53328528744465) (lf 14027432133) (lf 508967238281003088) (lf 53328528744465)) (node (lf 12483674284) (lf 46734747664404) (lf 9445854497302812229816) (lf 12483674284)))) (node (node (node (lf 2508919334607006007301) (lf 4228259887) (lf 122610110881991) (lf 141304224768221)) (node (lf 6493974569610265067656) (lf 9002839869819446395028) (lf 1826911) (lf 3227973)) (node (lf 18143619751945) (lf 117111747289221) (lf 66528037642281) (lf 131955623329876)) (node (lf 99517413531813) (lf 16040714439) (lf 1007699) (lf 99517413531813))) (node (node (lf 4765048839) (lf 16040452239) (lf 136903762043033) (lf 141304157634784)) (node (lf 1220629) (lf 136351858458792) (lf 53332689952801) (lf 3293535)) (node (lf 7969822190145161576584) (lf 117661570228358) (lf 68727060930605) (lf 138554572243056)) (node (lf 10847144907794660253702) (lf 7583965201) (lf 2056403) (lf 10847144907794660253702))) (node (node (lf 1677795333) (lf 132503030849705) (lf 16846135515) (lf 3178773)) (node (lf 14295408787) (lf 8389107771) (lf 15906709701) (lf 3187075)) (node (lf 990895282853200020) (lf 1695949) (lf 61029808201775) (lf 990895282853200020)) (node (lf 101716168319113) (lf 5839151123) (lf 16712130791) (lf 101716168319113))) (node (node (lf 11611021453) (lf 102266662445202) (lf 12839492374438441861196) (lf 3227941)) (node (lf 47830433718279) (lf 516143) (lf 127008828350631) (lf 131951596797976)) (node (lf 1319065) (lf 15906480325) (lf 508967238012370992) (lf 1319065)) (node (lf 7315267629) (lf 121510599237829) (lf 2056315) (lf 7315267629))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10523a3c32d0829 0x18c23a4c3330946 0x16cc151474b8932 0x3bc0d182998532) (w 0x1d361eb84168547 0x1d3e106820f02b5 0x1d4630a859f07e5 0x18be31985ad0c5d)) (q (w 0x9bc319c0cb0511 0x13e42d282b08ea7 0x1d5e196841a8eab 0x1d661c0837d02c5) (w 0x13a627485af09dd 0x13be2dd85c50a09 0x18a23adc1010241 0x1d762ea86090a8e))) (q (q (w 0x105a3afc5a1055d 0x37c00747618b4e 0x100c203802d0ec7 0x10342d884048ecb) (w 0x18a42df8406880b 0x9bc157440d8baa 0x1da61eb83f48ecf 0x1dae06c80e9001d)) (q (w 0x4243b6c10d001d 0x10ac2dc84308edf 0x10c615b85f88857 0x4fa3b8c5b50c51) (w 0x3b42034773830e 0x17f42d585fa8eeb 0x17f637086a48bf7 0x17ca3bbc3d70829)))) (q (q (q (w 0x173c2f947798b96 0x1df62e585f68ef7 0x1dd23bfc4af0859 0x16ec14e47758bba) (w 0x8a411282ac8f03 0x1e0e0bf816a844b 0x1cba3c2c26f0515 0x172c38a47878bc2)) (q (w 0x151c31747898ba2 0x194e329866c8f17 0x19b62d985c10c55 0x1e3638b80ed0e49) (w 0xd7434b86c10d55 0x9ec14e478f83e2 0x7c432b86988f23 0x1e4e1f084068d33))) (q (q (w 0x1e5617a85d70c59 0x4e23cbc60b03ed 0x1754203479982fe 0x125c1b2479b8932) (w 0x16c4316479d8912 0x126c2a6862e8f3f 0x1e8e1eb83f68f43 0x17d23d2c5c70815)) (q (w 0x12bc21547a7856e 0x1eae24583648f53 0x7c23d6c5a707ed 0xdf41b246978d2e) (w 0x53423547af88ba 0x1e743b243eb87d6 0x3ac06d800e8ecb 0x1ece29d84e68f63))))) (q (q (q (q (w 0x1ec420487af080d 0x7d4231860e8f5f 0xf843d7842c88c7 0xddc1bd84e48f5f) (w 0x9fc30f85c88f6b 0x1ebc094810b080e 0x17342fc412987c2 0x1ebe1bf85568c3f)) (q (w 0xe74232c465096d 0x17223dbc17102d2 0x169c14447b98c1a 0x1ef617286188f77) (w 0x1efe1ae85fd0da5 0x13c19f83e10ec9 0x1f060bd84c68ecb 0x192a3e1c26f0559))) (q (q (w 0x1c34987c58dba 0x191c34e831a8f8f 0x155a3e4c35d0d46 0x1f2e27284eb0422) (w 0x155c105821103d9 0x1f3e30785c88f9b 0x16023e8c2f303ed 0xbb43e847d38a76)) (q (w 0x1f46193834c85db 0xd7400387c50d4d 0x1f5629d86168f8b 0xac23ebc2e50c2d) (w 0x9bc14347d98362 0x1f7636e86a68fb7 0x11aa3efc14b08d5 0x139a3f0c14b0916)))) (q (q (q (w 0x182c2e447e38aa2 0xbdc0fb47e584fa 0x126c3d547e785de 0x5ac16a83008f57) (w 0x195c32a430182e2 0x195e13d80bc8cab 0x13ac105858d0f5d 0xadc0d284e703da)) (q (w 0x1ebe05f83f88b1b 0x18523d9c7b30c29 0x18523f4c5c90bfe 0x13c0e447eb8a76) (w 0x1e4606e87908fdb 0x130a3f7c2a3001e 0x15540fb47f18776 0x18b4304860b06ca))) (q (q (w 0x15563d587e70c5e 0x131a3f9c31309d5 0x95c18847f58776 0x1fe612183108fef) (w 0x13223fdc5cd0be5 0x17342fa47fd8776 0x173c21b85f28fff 0x200e0bc830c9003)) (q (w 0xb94186480585ca 0x8bc0ed81c8900f 0x148412b81d683b7 0xd4a405c0671013) (w 0x203603385210776 0xac2407c1010835 0x204e080881184de 0x75a40ac53f0c2d)))))) (q (q (q (q (q (w 0x8bc0e448178a42 0x19c40487410b32 0x6c4388833f072a 0x206627e8501009e) (w 0x206415b88130e2d 0x1c92409c1b10e5e 0x13f42ef88131002 0x177c3ff48138e0a)) (q (w 0x1e9a409c81309fa 0xb943a947a78ba2 0x177c3d387171033 0x192c003481b89fa) (w 0x17343d9464b8c9a 0xa2414685a10326 0x1392326c47705ca 0x13f432647b38b9a))) (q (q (w 0x204c38280cb09fe 0x183c23480bc8c9b 0xa540d685c9001e 0x49a234c1f5051e) (w 0xc4c3a8481d82f2 0x207e27384eb0a76 0x184438b81c908d2 0x112c20e842308ee)) (q (w 0x13fc25c85df0be6 0x204c40d864d07de 0x173402784fd0e0a 0x107627e85df0ffe) (w 0xbc234c3770649 0x1ee61f387b88c9b 0x1852409c02f035d 0x1b2c2a1481b86e2)))) (q (q (q (w 0x20861ae86a30c8e 0xa8c411c27b001d 0x70c0fb4825853a 0x20a60658784904f) (w 0xd4a3e3c7c703e1 0x6b4411482b80ce 0xc92411c299053a 0x20be012882d86fe)) (q (w 0x6942c684e709d6 0x7d40e448318ba2 0x9ec1b085c90c1e 0xbc007832507d2) (w 0x173402787b309ce 0x20ce2e684e7034a 0x3c1f4827b0fd1 0x14ec2e6804f035a))) (q (q (w 0x20d61de84c88fd3 0x162c05181790de6 0x7cc11b822f0aae 0xc9401280290392) (w 0x20c43f484eb06fe 0x1734308804f1066 0x1fa60c987f28b17 0x32c3f9c5a10511)) (q (w 0xa223dec7bd05ca 0x20de172883384de 0x1c5c41cc4770f79 0x13fc27e85df0b16) (w 0x107423b83ef0e0a 0x162e1dd834c883b 0xd42349c69303e1 0x1a9c1ae483b80ce))))) (q (q (q (q (w 0xbc417581f68d4f 0x20fe2cf8618907b 0x18d43a0484187e6 0x76c2cc48438e8a) (w 0x1e542e082a083b7 0x7dc1f487e4908b 0x1f960d381a1001e 0xa42e482d702c5)) (q (w 0xd9419283e7005a 0x18742a9855103ee 0x139c27586250c46 0x202c38881c30fca) (w 0x13c0d885df1086 0x173419b84ff09fa 0x155230ec3ef0e8a 0x1d022aac5cd0386))) (q (q (w 0x139c2a387e59016 0x1eca423c5cd0362 0x1d040ed85470c9a 0x155438888471016) (w 0x17343a2861d0bea 0x13f402781b10bbe 0xcdc1f784ff0a02 0x1556065812683b7)) (q (w 0x76a30ec25b061d 0xa2a0edc705083a 0x2e413f441d8196 0x19360bc84c68173) (w 0x139a405c5530c61 0x20c40e448478aa6 0x191c32280069093 0x191e15b87ee8c8b)))) (q (q (q (w 0xf5c3f7c1010831 0x213623b84c49097 0x76c39783271095 0x3f409241db8e0a) (w 0x21460bc875a909f 0x31c09348538196 0x76e0ed872490ab 0x1d9242bc1790fe9)) (q (w 0xbb44124765886e 0x20962e581c3056e 0x216620c85a70561 0xc8c275485b8202) (w 0x208e2e8882290bb 0x17440e1883d0c8d 0x217e17287d48c8f 0x1eda430c04f067d))) (q (q (w 0xab415882fb01ee 0x219612d831090c7 0x1862433c07f0149 0x19ba434c2890b42) (w 0x1d94430466f8dbe 0x216c39747658b9e 0x6c41938765066e 0x131a0edc70503b6)) (q (w 0xc8c2024861877a 0x21b60a380bc90d7 0x17e4437c2b90e2d 0x76c27e85df088a) (w 0x2041e848718f12 0x21ce0c5809f014e 0x29a43ac86f03b5 0x21e63798877830a))))))) (q (q (q (q (q (q (w 0x1c44404805300ca 0x20940e4822f1086 0xcfc1d083950362 0x13f42ef85f9087e) (w 0x20960ed804f0ed6 0x14c03288770de1 0x724387822f1012 0x13f402788310362)) (q (w 0x209442181db09fe 0xcfc1ca83a10e2e 0x177c43a85f9087e 0x1e240ed84fd009e) (w 0x21bc2fa482590e2 0x76c27e85df104a 0x2ec1f647898f12 0x20c603880a0904b))) (q (q (w 0x21c622285cf0bf1 0x1f8c43bc81309c9 0xc9427547e38aa2 0x172413f800b035e) (w 0x2e3f183650c12 0x1f8c00583e706c9 0x7cc0fa81290017 0x17e42f982bb0392)) (q (w 0x13c2ef843f066e 0xa040ed84ff09fa 0x126420341298f12 0x5fc13788628fc7) (w 0x1e240ed84b90362 0x4a4027833f0742 0x51c0b441298e8a 0x4a62e681288f13)))) (q (q (q (w 0x1722431c0bf07e9 0xb5405c860f104a 0x5c216ac7b702d6 0x5fc16a482582fe) (w 0x21ee15d887085ab 0x1f3a43ec3e10859 0xb5c2e4427f84fe 0x3dc20c42d785b2)) (q (w 0xc9c39787b705b3 0x109c23185c890ff 0x43c0b481710172 0xd8c19f40b983ea) (w 0x21fc08483d504fe 0x13fc02780b90f6e 0x8dc0fa82810972 0xaec0e4817f046a))) (q (q (w 0x18440ed804f0bbe 0xb5213fc5cd0252 0x1844193841901ee 0x1c9439783d70502) (w 0xe741d084b905ab 0x17e421f833f06c6 0x177c2e6827f10e2 0x76c27f84fd009e)) (q (w 0x17f435c427f8252 0x20c2213c4a706ba 0xb4417c446380fa 0x25611b80948bfb) (w 0x1322418c2550621 0x17442fc487f88ee 0x5fc05c48818572 0x17a40e48237046a))))) (q (q (q (q (w 0x187c308804f0576 0x13f42ef843f1102 0x17a609481db09fe 0x1c5a43ac27f10e9) (w 0x6b414f427f84fe 0x21d443887249107 0x22160ed85df09fa 0x165c443c53b0c35)) (q (w 0x8bc16d86110c82 0xe54411888508ee 0x76c3b585e9067e 0x140425c887504fe) (w 0x2124094804f09fa 0x177c43a887104fe 0x76c27f84fd009e 0x1ffa13fc1290c22))) (q (q (w 0x13c2ef81c90576 0x140613f81db09fa 0x1c5a2f4c4450ef5 0x17342fa82b905aa) (w 0x10fc19f8363073a 0x140411b85e90ff6 0x12e40ed812904fe 0x13fc27e804f0bbe)) (q (w 0x1cdc22387fa8253 0x9fe2ef87fa83b7 0x1104397884b0e49 0xc9c13f82d58876) (w 0x4a40ed87050e6e 0xa320edc5df09fa 0x19c40b427f8326 0xf543f7872e86c7)))) (q (q (q (w 0x12443b28407066e 0xa243a980bf0e4a 0x18dc3a282e5064e 0x9bc0ed81290e6e) (w 0x1cdc19382d50b9a 0x5cc05c42d58252 0xa041af833f0622 0x95c31b874505ca)) (q (w 0x111c2fc82bb0e22 0x139a05cc63b0e82 0x14062ab87cb1026 0x7cc11b82350172) (w 0x13c2fc82bb0392 0x111c140863b0c6e 0x177c16a87050b9a 0x4a439b84ff09fa))) (q (q (w 0x111c44040b983b6 0xb561ca84ca846f 0x1c4227fc06703ad 0x8dc38287e50c8e) (w 0x177c0d880b90e2e 0x1cdc31d84fd009e 0x160205cc1db0252 0xf8420441db877e)) (q (w 0x173c21b85f889fb 0x1d962d184f48c8f 0x81c14d476b8832 0x1f96105862b0b82) (w 0x17da40bc089014d 0x1422411c5cf0882 0x21262ef852709b2 0x17d243ac4ad0851)))))) (q (q (q (q (q (w 0x15c2442c5df0a4e 0x83c0b24889873e 0x22362d184f89117 0x1342447c1b709f5) (w 0x12b42684891895e 0x138420448938786 0x4fc010813a912b 0x177c293861e8043)) (q (w 0x22660728298912f 0xd5244dc447112d 0x106244ec065077e 0x10d443e489f911a) (w 0x228629d84ec90fb 0x1ca2451c5470c55 0x1caa452c71d07ae 0x11428448a7865a))) (q (q (w 0x22ae07684089153 0x22b62d785c50535 0x22be2d785c5053d 0x22ae2ee83e11155) (w 0x142232ac655000d 0x22c626c85250bc6 0x220a459c06506a9 0xcb420c48838bb6)) (q (w 0x22de29885fa916b 0x5c245cc32d09f5 0x9c0b248bb8112 0x22fe1038268917b) (w 0x17d22ffc5ff0b91 0x123c20348c18a62 0x231626c85029187 0x1f761ae87dd0d3d)))) (q (q (q (w 0x18a4463c5bd09d9 0x25602380949193 0x191a400c5e11001 0x10e445546478bc2) (w 0x211e2e988469157 0x2172231c18b08c5 0x174c464485d8bb2 0xbce17987e49193)) (q (w 0x1a2c6c5d10b19 0x192400346518ca2 0x1e32780068c93 0x7c2327c68f03e1) (w 0x1a540f8468f8d22 0x1a46351835c83e3 0xd7234ac6a506b9 0x1aac1ae46a38d52))) (q (q (w 0xd76356835c8d4b 0x135a354c6c509ad 0x1b1c26b46ab8d92 0x1ab6372860689af) (w 0x1a1a303c6e30c0d 0x1b7c32746878dbe 0x1a4636f86908c9f 0x192233ec6e10cf9)) (q (w 0x1b8434746498dc2 0x1a5637086948d1f 0x19fa330c6dd0cc1 0x1b74345467f8dba) (w 0x1a7e36e869e8d17 0x1a02354c6dd0d51 0x1b5c00346818dae 0x7c636b81f0800f))))) (q (q (q (q (w 0x1992351c6d70d45 0x1b0433c46658d82 0x1afe36086be8cf3 0x1a92328c6c10ca1) (w 0x1a6c34246a58d82 0x19c634d86708d0b 0x199a32ec69b0cb9 0x175c17946678d36)) (q (w 0x1a6e290889c85e7 0x186a2c6c5350b19 0x102423685c31142 0x1f1a360c5d9080a) (w 0xa240cb827304e2 0x9ec14f46c5851a 0xcbc32546c7834a 0x105c20d83df0d93))) (q (q (w 0x1b761f2800e8daf 0x14740ed46df8eea 0x1b8624c862e83b7 0x1ff2371c3130815) (w 0x8ec04f46e582f2 0xf643e247e58462 0xeec1aa489d87b6 0x1eb63d682889197)) (q (w 0x18bc316820b0f2d 0x173c21b85f68f2f 0x3e432548cd8bc2 0xebc1db835c919f) (w 0x2c60588142876f 0x4940a1c2ab03ad 0x12cc1f387e091a3 0x44c05e47e18c12)))) (q (q (q (w 0x3740a3827b07d2 0x1a94367854491a7 0x235613b82ae8d9f 0x11bc1f948d781f2) (w 0x236e2d382ae91b3 0x198a46ec08502e1 0x3cc20348df800e 0x238e2eb849911c3)) (q (w 0x2372472c1b50561 0x3f446748dd822a 0x239e0338124919f 0x1862474c2750b51) (w 0x45400748eb8c06 0xb0c14c48ed8226 0x1abe34886ae91df 0xaca478c5a509f1))) (q (q (w 0x186a479c21f043a 0xb7c47548f583fa 0x35646f80d491ef 0x49a46fc03d09f1) (w 0x13d247cc05d0192 0xec46f48fb8726 0x1ad4061848091bf 0x23f635386a30c96)) (q (w 0x102a422c5d71089 0x19c09348ff87c2 0x240e1de83549203 0x752482c055109d) (w 0x7fc47a49078032 0xf84079840a91eb 0xc9c24f842a9213 0x22c1e380a49217)))))))) (q (q (q (q (q (q (q (w 0xda41b68750921b 0x244617387c6921f 0x1a5a489c6010c31 0x22ea48ac245049a) (w 0xf641f948bb8302 0x24663058630922f 0xd9248dc1b703a9 0x1f4052491d8c12)) (q (w 0xf1c0c080a0923f 0x182c31549218116 0x24962b4850a9247 0x2362493c31306a1) (w 0x10dc20348d987b2 0xe541e8492987c2 0xee61dc84c89257 0x24b607b83270865))) (q (q (w 0xc42497c6010c29 0x8e40e4493185ce 0x10220e4c5090a06 0x6dc0e9493381c2) (w 0x24de1f4800e926b 0x29249cc08102c9 0x27a49dc2610112 0xe642b8493d810a)) (q (w 0x25060318902927f 0xeac1a6838f098d 0xd261a481249287 0xab247dc32b11f5) (w 0xac24a2c2ff0376 0x19444678947837a 0x13d24a4c6970d26 0xc424a5c38d0712)))) (q (q (q (w 0x156427b494d84a2 0x140c05c8504929f 0x178421f85f68173 0x254e0bb886092a3) (w 0x1df24aac5470c61 0x173c204477d8c6e 0x256631c862892af 0xd024adc48f0809)) (q (w 0x43c3bf495d808a 0x14ec274477f887a 0x22a602188a892bf 0x5024b0c54909d1) (w 0x1ac007496380e2 0x174c29885f892cb 0x25a619486a692cf 0x22824b5c49f0985))) (q (q (w 0xe741a0496d8626 0x17841f4842f085a 0x614086813e92df 0xcac27a497180d6) (w 0xb6c44349738ab6 0x1c2e28b870a910f 0x25d609d80410281 0x13aa4bbc10f0275)) (q (w 0x16dc2754979915e 0x22343a3497b8b56 0x152c0d484e692fb 0x26062ef85f492ff) (w 0x18c44c1c4e30815 0x261614e85c10b8e 0x4a628181290a09 0x1d1a4c3c4d909cd))))) (q (q (q (q (w 0x1c409b498987ae 0x13643d9498b81c6 0xf84217498d8a4e 0x37606e800e931f) (w 0x4a2460c6351181 0x26462ef852709b2 0x19524c9c0cb07e9 0x1b5c4cac0fb01fe)) (q (w 0x230236bc6a706ba 0x265e2e685470ee2 0x23024ccc3130805 0x10d43c948c18b96) (w 0x2676247862e9337 0x3724cfc209013d 0x128426240dd81de 0x11e43fe49a188e2))) (q (q (w 0xb9c47a83109347 0x115422c83f4934b 0x100c016840688b3 0x5e409049a78b9e) (w 0x26ae0c384cc9353 0x26aa4d6c26f0b51 0x176420349ab888e 0x26c62218774935f)) (q (w 0x26ce31c83cf099d 0xad44dac1a50531 0x26e616388e8936f 0x18a216ac4ad05a9) (w 0x1b1a4ddc5470ba6 0x148c1a846c78bb6 0x26fe10881ae937b 0x66a3a5c5d50e95)))) (q (q (q (w 0x175446149c18cfe 0x271629a85fa9387 0x271e216839d085d 0x27262f084370859) (w 0x4da4e5c2b90539 0x17ca4e6c18500ee 0x110446149cf8bbe 0xdf420449d18b96)) (q (w 0x15a42cb49d3880e 0x275e12a830e93ab 0x17ca4e5c5d11395 0x273a4ecc5df0a56) (w 0x149c2f949db8a4e 0x1236246840493bb 0x277e214804d0859 0x4544f0c3390855))) (q (q (w 0xf8421b89de93c7 0xe8c2b849e58bc2 0x279e2848503038e 0x17ca4f4c1150865) (w 0x27ae2f0843b0c76 0x27724f6c54709cd 0x13324eec5df0b9a 0xa4c27349ef8306)) (q (w 0x16e426f85f293e3 0x2744206895b13e7 0x64c05f86c093a3 0x1e62360c2870512) (w 0xce421949f581ee 0x175407387e293ef 0x27e61f084390fc7 0x277a3cfc5bf0f3d)))))) (q (q (q (q (q (w 0x4da4fdc5b50b7e 0xf9420349fd821a 0x248e2a3892293ff 0x2786256811113c1) (w 0x13aa500c2170aad 0x12442034a0389b2 0x228e2e988a2940b 0x2052503c5bf0c51)) (q (w 0xefc2bf481585ce 0x8542ab4a0984b6 0x2836242846a9417 0x17e2507c3e713bd) (w 0x95c2bf4a118a5e 0xa1a50ac5591427 0x2040544a1785ca 0xbd43c54a19879a))) (q (q (w 0x166c1cc85949437 0x287e24f84c6943b 0xfca510c56b0b29 0x10e43c94a2388ee) (w 0x12cc216479381da 0xf9c2164a2587ce 0x13ac4df84e4944f 0x4ea514c5b10b86)) (q (w 0x5ec1884a2b831a 0x28be31c878a945b 0x28c62e784450bed 0x28ce2e586350be9) (w 0x28d624785d50805 0x28de07685dd053d 0x28ca51cc49f0995 0x11b43184a338a56)))) (q (q (q (w 0x28f62ed829e9477 0x176c0d280d9053d 0x290610781ae947f 0x24da521c40109d5) (w 0x178c215842d067a 0x35c071800e926f 0xbf405687c6948b 0x291e15689450562)) (q (w 0xa6a524c2330ae1 0x1652525c1a504f2 0x18bc3f3856904be 0x293e1eb8418949b) (w 0x29461b9845506b9 0x1d323bdc4410ef5 0x8344094a538202 0x18a42de84e70f66))) (q (q (w 0x204e31a85470f16 0x24624b9c51312e5 0x195252ac1f70fce 0x210252bc0c5019a) (w 0x38432b4a5988ee 0x147439c465787ca 0x1d841574a5b8a2e 0x297616781f68ec3)) (q (w 0x4ea3ccc10d0f31 0xfc441944498892 0x414472819a94bf 0x1a5c34986510cfe) (w 0xa1c101861a94c3 0xfc20c4a6385d2 0x4da532c1050562 0x5fc0a04a678316))))) (q (q (q (q (w 0x29ae2e3829e94d3 0x722536c1ad0649 0x225a4f3c5ed13ce 0x29c615c8a6f887e) (w 0x29ce2e882b912a1 0x75253ac5310c81 0x16ec51b4a7780a6 0x5fc09b4a3790e2)) (q (w 0x29ee23b876894f3 0x249253ec5430c2d 0xd0c26149258386 0x2a0607289b694ff) (w 0xcfa3dfc7bf0ac5 0x2a162828a83873e 0x2a1e2ef852b10e1 0xfcc23685d312a9))) (q (q (w 0x2a26196880e92ab 0x205a406c32d1019 0x2a3603b8a8b84ba 0x134a547c4990f15) (w 0xdac2404a91872e 0x166c1cc85729527 0x126c3144a958b2a 0x2a660178324952f)) (q (w 0x18bc27384e50936 0x2a6e45185bd0ba6 0x2a762a683c90b35 0xf842ea84351185) (w 0x1f3e0a587ce9187 0x26ba54fc37106a9 0xe145004aa18922 0x24a62e78928870b)))) (q (q (q (w 0x1e4a4e4c3e11391 0x177448447938bba 0x4a62ef81289213 0x265a491c5d31245) (w 0x176c52549978c6a 0x28fe15a8a3e9403 0x249251bc2b9146d 0x121c3ae49258a5a)) (q (w 0x36006896e890f 0x29323aec5cd1025 0x16dc28548138a5a 0x9ec51f45078a0e) (w 0x1d76298875c8a17 0xd72487c47b121d 0x286a4b7c46f08ea 0x16fc4c14a3f892a))) (q (q (w 0x1264316862f108a 0x1c2a4c1c0f305ea 0x1540ea470b8a46 0x6dc1584a4b8372) (w 0x18242458794949b 0x18d42a38a9a9547 0x1b1e07086c69537 0x2a9608080670245)) (q (w 0x139c553c37d1531 0x2aa62a3899709ca 0xcb41ef80fb0831 0x6ec162894881f7) (w 0x1332555c2b1055e 0xcb427a4aad889a 0x1b8e1ea86e2955f 0x48a558c415069a))))))) (q (q (q (q (q (q (w 0x42c0074ab38202 0x1ae42524ab58222 0x9dc1584ab78d2a 0x206c1f94ab98206) (w 0x6c4884abb88f6 0x24461fa83f30c32 0x33a55ec2270ac9 0x112255fc6450cbe)) (q (w 0xe2c1a94ac1856a 0x672561c3290eee 0x19ec0ce4ac583f6 0x258e0748962958f) (w 0x2afa548ca910999 0x2b260808103020a 0x133a565c4950c61 0x15fa566c3c90926))) (q (q (w 0x28d2567c21d044e 0x7fc3674ad1886a 0x1862367c5770afe 0x5d44a64ad385ce) (w 0x2b563208a30929b 0x57c11d821314b9 0x84e0b6878302ba 0xabc156803b020d)) (q (w 0x104022842a8477 0x18ce13886328083 0xf2e1e583c506c9 0x16be2d785c30815) (w 0x2976263836b0989 0x1de62f086350ef1 0x1cb24b3c5e112cd 0x1be256bc7010872)))) (q (q (q (w 0x1be656b8437088a 0x2b5e328868d037d 0x2a4c56cc6a30d69 0x66c32886829527) (w 0x2b761dd857e95b7 0x245256fc5df0e79 0x2b86186831105fa 0x2b8e1d583290699)) (q (w 0x22862e285b31141 0x2b960f5802303c9 0x85610b821502c9 0x10aa10bc8270a0d) (w 0x2b6a573c9370682 0x2b6e14382890032 0xcb41978a570d55 0x71419e850895d3))) (q (q (w 0x2b455f4aeb8bc6 0x128c25086a695db 0xe0c1bd84ca95df 0x2bce18a87c495e3) (w 0x2bd61378101055d 0x13e282804f0a05 0x27a257bc6a90d4d 0x6dc15649e9867a)) (q (w 0x32c0914af984de 0x2bf629f878e95f7 0x40457fc1b71021 0x2c0e0db81d69603) (w 0xc92582c32d0699 0x169c3f74b07805a 0x21dc2734b098562 0x2c2e35485a890ef))))) (q (q (q (q (w 0x1fba586c103082d 0x2b4246dc10111b6 0x64c3ed4ad187c2 0x2c4617f878e961f) (w 0x2c4e16e82e30d31 0x25f258ac179061d 0x41444f497d865a 0x6dc4be489f866a)) (q (w 0x2c6633f8692962f 0x2c6e30084730c29 0x23c60db88f10559 0x4e258ec06703b1) (w 0x1b6a4aec42f12ba 0x64c1434b1f8d32 0x2c8e2ae878e9643 0x2522592c2850621))) (q (q (w 0xb943ed4b27928a 0x1d1c2d18aae9653 0x1eb606587ac9657 0x61c0878021126d) (w 0x2cbe0bc8310965b 0xc2a598c0490681 0x3044a44b3384ae 0x13b259bc0c7166b)) (q (w 0xac0d74b398326 0x2cf623884c29677 0x2aaa59fc0f90241 0x1f12555c0c105d2) (w 0x9d41564b418182 0x1954350831a9687 0x12bc21a84ca968b 0x11cc48b4b478922)))) (q (q (q (w 0x2d2632786ca922f 0x48a1e0c6af0781 0xdbc26446af8186 0x192a5a5c3b306aa) (w 0x18525a6c693036a 0xeda5a7c60108aa 0x2d4626284c708e2 0x2d4e30182e10c2d)) (q (w 0x2d562bf81ff0aed 0x11fa5abc3130f45 0x1322351c6a30d6a 0xdc58446b588ea) (w 0x512584c1010072 0x1a3c34441458592 0x2d661b585808593 0x2d6e1c5838f0699))) (q (q (w 0x192a164c2c9037d 0x74c0eb8105002a 0xf5c55d4b5d9572 0xa340ca86c49577) (w 0x21ae078886a8d8b 0x28125afc06b0f31 0x7ec1434b618b72 0x2d962ce84f696c7)) (q (w 0x3425b3c1b71571 0xee25b4c6930cc2 0x41432543b988f2 0x2db617e869296d7) (w 0xa1a5b7c1bd113d 0x9bc18587c3039e 0x8ec003866a839f 0x19ae18c83f8800f)))))) (q (q (q (q (q (w 0x275a5b8c2050b01 0x11b426449d782f6 0x2dd62e984e696e7 0x192a5bbc19b0f09) (w 0x64c3c24b79819a 0x2df601f81d696f7 0x2dfe1c9838b0afd 0x2bb25c0c1750c39)) (q (w 0x1d3420a8b83807a 0x740ec4b8587ae 0x2e2619a8418970f 0xcd40eb8035149d) (w 0x115c2d44b8b8372 0x2e3e2588364971b 0xbd45518aad0f42 0x11fa556c1830c72))) (q (q (w 0x1545be4b9186b6 0x2df64ca86550832 0x25ba489c4731225 0x12f42518121132a) (w 0x7525c9c3d707ea 0x15420c8b95807e 0x1ac423f405581fe 0x28fe31c8a3e81ff)) (q (w 0x29f25cbc7370e82 0x1a443c786cb0c06 0x180c30b4a7d88e6 0x2e6e2da85089733) (w 0x3fe3488a7d01fd 0x132253ec37107e5 0x2e764b783f306d2 0x2df432a8ac500a9)))) (q (q (q (w 0x181c2d440558d0a 0x7640c98a3c96fb 0x16a41368275122a 0xcb419786ab0ca2) (w 0xb0c252845b00ce 0xe3c05f81170bce 0x1543618a530832 0x2a9406480c30202)) (q (w 0x239a02ac3d70502 0x156080805502f2 0x28f60ea8ac503ad 0x2e7e20c83470245) (w 0x2e4c25e8017024d 0x2e4e1eb83f707ea 0xf5c1fb8101173d 0x1c3c10d8910973f))) (q (q (w 0x9d414e82f5107a 0xd7422d85a904da 0xcbc328865509ae 0xf5c2f382c3065a) (w 0x45c18a838f0bb6 0xfc41eb84190e9a 0x2e7c06180c9017e 0x19525d0c0550202)) (q (w 0x10641c7835d065e 0xf141d34ba388aa 0x7dc2ac808f06ca 0x5240418577001e) (w 0x594386814b028e 0x6a40c18aad02be 0x1c3c17a88ef035a 0xd9c23d836b06e6))))) (q (q (q (q (w 0x2e841f9846d1746 0x103c1f785e70e12 0x30c06480bf022e 0xc9c3a6849f173e) (w 0x1541eb81010832 0x19545ce835c80ab 0x5e425081250072 0x2e7c06180c900aa)) (q (w 0x1d341eb8419071e 0x32c38b40558202 0x1565cf80550e1b 0x1322477c31907ed) (w 0xb941444aad82f2 0x2e860658b9e973b 0x115c2d482a91479 0x19441ae86ab0d06))) (q (q (w 0xd1c19681030caa 0xf41b783d70652 0xf5c20a874d0632 0x1e3c16f80fe9747) (w 0xb7c5cc40ff88e6 0xc6419487c49733 0xfd45d183f6974b 0xb1c2d44ba387ae)) (q (w 0x2e1e00b8b86974f 0x762483c013120d 0xd525d4c0130032 0x11ec23983290782) (w 0x95412b8b970e8a 0xfc45c280131752 0x2e8c02a83d7082a 0x105400d8b829757)))) (q (q (q (w 0x1541eb874d07e6 0xb8c1464b839746 0x89c2bd4bad832a 0x1a422bdc24703ae) (w 0xdbc23f86b10652 0xca41968af6975f 0x2ebc30985a915ef 0x1a945be4bb186de)) (q (w 0x1a4a5d9c32915ee 0x1a9a5dac24f048e 0x1c5a5dbc47b08e6 0xd5c5c84bab9756) (w 0x2e3626b8b8c9723 0xfd41fb836f174a 0x2ee619683d704de 0xdac3e181d106a9))) (q (q (w 0x115c356847f05fa 0x9bc1eb8ae90b52 0x1a4a5ddc3f10d6e 0x8b25dec1d30366) (w 0x245417f81b3044a 0xc545d2860514c2 0x2eec57483f30b52 0xca419685611772)) (q (w 0x195436d865107ae 0x291a112c19504de 0xb1c356422d836e 0x65c3c2445788ae) (w 0x19445dc4561819a 0xd1c0a146058ac2 0x2eec12b83f30616 0x19541eb8225050a))))))))) (q (q (q (q (q (q (q (q (w 0x40c08286050ac2 0xb7448a8bbc8287 0x896137828705c6 0x2edc30d8a7d06b9) (w 0x89414281431226 0x1944325865507ae 0x40c08286050ac2 0x7443e141438652)) (q (w 0xb2c17f86928c0b 0x135c12a85a90616 0x654570822d02fa 0x19dc137822505ca) (w 0x2ee61b8861a94fb 0x10540a18b851745 0x2eee3a6805507ae 0xfca5dec5a10c29))) (q (q (w 0x2e8c5dd801b1756 0xf5c3a684150286 0xa0c16e8bb28287 0x764261846f14be) (w 0x10541a38343062a 0x295c4b7428387ae 0xa0c1f98bab87ee 0x1054194874d007a)) (q (w 0xc2452f428387ae 0xf5c5d58343098e 0xfca52fc329007a 0xf5c52f8a7f94fe) (w 0x2ecc5d3828894bf 0xf5c57b8ba504e6 0x25bc52b83f7174f 0xca41eb846f08ea)))) (q (q (q (w 0x105452f82829757 0x29fa141c3d70e9a 0xf5c20a828308ee 0xb1c57042838286) (w 0x2bdc35284c10b52 0xaa419483551766 0x4c00c81d5082a 0x1541eb874d170a)) (q (w 0x50c23b847508de 0x50e1418ba307e2 0x50e0a182831705 0x2322141c32f174d) (w 0x151c3c582db04fe 0xc541978ba484ff 0x25641e1891c858f 0x18e40c68acd099e))) (q (q (w 0xe45ca43c3892a 0xec01a81d48983 0x2d62260c4c10832 0x2902464c6a306e6) (w 0x1154464491d804e 0x40c32248c996fe 0x11fc5d786b10832 0x40c059447f86de)) (q (w 0x256608184188167 0x11fc577864b0506 0xfd41fb845906de 0xf5c1378a650ac2) (w 0xbf430283528507 0x1294356838f0716 0x1aac2d4845b0d86 0x295c1128195045a))))) (q (q (q (q (w 0xa0c062864b0ca2 0x15841eb826f14ca 0x16a416586ac844b 0x9bc3e184fb0d56) (w 0xb2e2e984ea845b 0xfca112c2250285 0x128c4b7847f862a 0x3143258aef14ae)) (q (w 0x9bc53285610506 0x8960a1822507ae 0xa0e1ae8b7f0a85 0x1aac27d81d106a5) (w 0x186c1b882828c0b 0x23dc48a891314c6 0x16a2141c6d105ca 0x1641a846ad88b6))) (q (q (w 0x1aa43664a41865e 0x297e2d486170a86 0xe2c1c986550c09 0x16a420c8ab70206) (w 0x11dc23d86131762 0xfdc3c284590512 0x9bc532856107ea 0x11dc53e460587ae)) (q (w 0x1814062864b0ca2 0x15841eb826f14ca 0x29f414183f294fb 0x18140628a570ca2) (w 0x1584112814300aa 0x8961eb826f14ca 0xd4a141c2571191 0xe2c20c8605806a)))) (q (q (q (w 0xec20c4a7d871e 0x2b361978059147a 0x453e86a50d06 0x29f62de84e48003) (w 0x151c57bc52509c9 0x1cf43a084d916b3 0x95c5bf4b838bae 0xe3c1c9888f1706)) (q (w 0x40c46a4b83956e 0x2e0e1898b8291ab 0x195400e801703a9 0x2e0c38b4b859572) (w 0xfd41fb836f08b2 0x19225c1c74507ae 0x6ba566c67d159a 0x89438b4b958aa6))) (q (q (w 0x2e9612b85809747 0x16040ec853b1671 0x2d643a04b3984ae 0xd1c39e84d91672) (w 0xf5c2098343116a 0x106259cc3130bae 0xf5c59c8b599592 0x2e0c00d82250286)) (q (w 0x2ce65d18143044a 0xf5c1f98283172d 0x1d145d181431672 0x2bde26c8af68507) (w 0xa0e0e686110505 0x33a59cc907157d 0x2afa5c1cab9120e 0xc540004ba38036)))))) (q (q (q (q (q (w 0x15411283d71746 0xa0c0e681430942 0xbf418a8bb2974f 0x40c05788d50832) (w 0x128430883d7174e 0x2e9e0e681430506 0x181c18782a50b51 0x2e0c152c9b9122a)) (q (w 0x1a9433384d715c2 0xfcc25e847512de 0x15411283d7174e 0x184414184a10946) (w 0x2e124dcc1cd0286 0x426b8ae1054a 0x12f423a896f0d4a 0xf5c4dc83f507ee))) (q (q (w 0x12842518611044a 0xa9614181cd0286 0xfdc23a8b8506b9 0x2ae444f8b3907ea) (w 0x128c25082a5036e 0x8940a183d70506 0x672141c1cd00aa 0x672152c6630d02)) (q (w 0x424007419d8406 0x23a630188e8913f 0x199c45a80ad019d 0x2b12333c01b06ba) (w 0x198c2608b8b0d02 0x8941eb80cf157e 0x74a331c1cd00aa 0x2d9c33146818486)))) (q (q (q (w 0xacc0da8ba28cc7 0x67430d49b991aa 0x24541a382e703b2 0x2bbc352878f0cfe) (w 0x2b1647b84a10946 0xdc426483050c35 0x26e417f8ac506d2 0x288c00d8ac90832)) (q (w 0x8940a183d708ee 0x33a4dcc1cd00aa 0xa9600284c1054a 0x288e20c838f156d) (w 0x1af435486ad0949 0x2ae40d981f10d26 0xe3c1528abf015e 0x2ada0f8cac90832))) (q (q (w 0xb9c489861b06e2 0x198c47b89b903e2 0x6c5648419071e 0xf5c02a822507e6) (w 0x288a0f8c1cd0286 0x8941eb82a59592 0x7340a184551372 0x1a4a331c1f108f6)) (q (w 0x1aa616f86131616 0x180c0be86791229 0xaac3548a5f061a 0xe3c20c82a98552) (w 0x95412b81b701fe 0x2ea44838245049a 0xf5c0f8847b0cc6 0x26e40e680550286))))) (q (q (q (q (w 0x7c617f869681ff 0x2454570830f05ce 0x135c03288e902fa 0x2b343288ac30cea) (w 0xe4c44782250002 0x2adc1c784190206 0xfd423d8a7b08b2 0x7340a1805501fe)) (q (w 0x954154400187ae 0x7640ea8245049a 0x284c000801d002e 0xe2c1c98419111e) (w 0x11641fb8ab7071e 0xf5c1fa847b14f6 0x73402a814301fe 0x1bd2000c2830e8a))) (q (q (w 0x1c1207fc00100aa 0x29920a1c7171326 0xa0e52b822584de 0xb6c14f88a10c35) (w 0x14cc2ed89788553 0x298c56d4663834a 0x176c15482988ceb 0x157427d42a9834a)) (q (w 0x19e657484d70376 0x1aa61ab83590949 0x9ec08681a3001d 0x1ab614e8ac10532) (w 0x1af605f82f51369 0xa0a37ac5ab0f01 0x2c24325428387ae 0x1bdc06188cf024a)))) (q (q (q (w 0x41447947818506 0xbfc46a830f0c96 0x22864d28696911f 0x12fc577878106b9) (w 0x6c25084a306d2 0x31413786748f03 0x1bdc33ac2e5044a 0x43c08aad0e06)) (q (w 0x1e061eb83f30ed2 0x13a2450c8f71141 0x186429d85a11642 0x223c45048e98c36) (w 0xbfc33381be91e7 0x33c00288d51572 0x128c57786610d16 0xc2333c01b0942))) (q (q (w 0x298c4e0403180fa 0xdc42d08aef050e 0x1c1c172861b0c32 0x228438a47078e1e) (w 0xfcc00d8283111e 0xd74352876907ae 0x128c1b484bf15de 0x223e1eb83f30942)) (q (w 0x128c1ae82830ccd 0xf5c1f988a18942 0xb9430d4979822e 0x186c182875e9327) (w 0x1c5456489b99576 0xf5c1f983710036 0xc14564875e9383 0xdc455d84c90c36))))))) (q (q (q (q (q (q (w 0x288e387866706d2 0xfcc00d8281056a 0x228252fc11707ae 0xf5c1f98769022e) (w 0x15451148a18002 0xf5c1f9801b0002 0xe420c40558ed2 0x30c4ca81250caa)) (q (w 0xd7433383d702f2 0xfcc00d84a10946 0xaa43814a2387ae 0x288c1898369155a) (w 0xf5c1f980bf0002 0x15614080550ed2 0xf5c1f980010ccd 0x15408b82810ed2))) (q (q (w 0xfcc1b889b880ab 0xc5402a42a987ae 0xa1a02ac3d707e6 0xb1c20c46678b42) (w 0x264c37889cd01ee 0x25e41b889c1018a 0x1e0444784c902f6 0x15438380bf0942)) (q (w 0xf5c1f987690036 0x2b2415440558002 0xda455684c90e06 0x41408a5f1446) (w 0x1da41eb83f30036 0x1c1c45087808e0f 0x1541eb83f3062a 0x1c1e1c78b5880ab)))) (q (q (q (w 0xa041f9801b0549 0xa963b483d700aa 0xf5c20c834707e5 0x186416d89b4868f) (w 0x116c07f8769017e 0x113457842a5854a 0x22bc27682f10aae 0x69433185db0532)) (q (w 0x3fc15287350306 0x127c2f3840f07de 0xc4c3b480bf00aa 0x1c1a152c3d707e6) (w 0xf5c1f9801b0502 0xbfc159444d8ed2 0x2afc32f803f0c9e 0x1a643554663819e))) (q (q (w 0x2ae42d482ff09e6 0x198c39ac0af11aa 0x116c5698ac90832 0x23dc2268781956e) (w 0xfcc00d828100aa 0x113608b876907ae 0x14a439d8ac91169 0x6942ed88af09d6)) (q (w 0x4152844d0e1e 0x6c18980bf0502 0xa963b483d707e6 0xaa435d86bf11e5) (w 0xd5c00d8ac9094a 0xaa61eb83f306b2 0xa9615283d708fd 0xf5c1f9801b0e0d))))) (q (q (q (q (w 0xd0c2bf43578ed2 0x244436682270a86 0xc24159803f0c96 0xd1e1a38125060a) (w 0x2b2420c87350cc6 0x116c5a7891315a6 0xa0402a8357156e 0x1da41eb83f30036)) (q (w 0x2b4c1a3435991ee 0x2adc22d8b4f1226 0x45c1ab8780868f 0x1541548358889b) (w 0x280a1acc7690502 0xcb439d847f8a52 0xfcc18981a50bb6 0x1c3c15a87030fde))) (q (q (w 0xf5c1ac82a50002 0xf5c33a83f4854b 0x1fbc080834686b3 0x6c37b83570186) (w 0x23dc1eb83f507e6 0x1540008359089a 0xf5c1fa83f30036 0xaa21a3c2a511ee)) (q (w 0x1541a383711326 0xaa61eb83f307ea 0xa1c56d81fb0615 0x16a40dd84d6868f) (w 0xb7417186070d26 0x106411682ab068e 0xf5c55b838f0726 0x1aa4328864b0002)))) (q (q (q (w 0x6fa116c6c304de 0xabc15882ff09e6 0x76c2b143578826 0xaac18884fb02fa) (w 0x2b6c1a381fb0406 0x1a5a0edc26f050e 0x76c226c2dd05c6 0xd5c20c84d7128a)) (q (w 0x8b41ad845b0b52 0x192c32886770d1a 0xa0c112826f0db6 0xaa438a80cb018a) (w 0xfcc00d80550002 0x1561eb82a507ea 0x8b637d80cb0e25 0x13a2152c6670c31))) (q (q (w 0x6fa154c5330a8e 0x194417f868d116a 0x9b453282af0562 0x4040d282f50542) (w 0x2fc00d80c30bae 0xf5c38283f507e6 0x3fe07f80550002 0x10641ab82fd16f9)) (q (w 0x2b2400280af11aa 0x438840af819e 0xd6e1978418819f 0x33c279c2f5136d) (w 0x3fc02a8769017e 0x3fe1eb8143019f 0x19843458283015d 0xf5c57786a506ba)))))) (q (q (q (q (q (w 0x1a2057c4a10946 0x45bf8ac304b6 0xd6e082835a8287 0x76c16e82e30d25) (w 0xd5c26b86790832 0x50c55b845b0b52 0x1aa432586db0002 0x196413782830d86)) (q (w 0x194434686450ce6 0x50e06283d7044a 0x1543088315015d 0x408b83f30036) (w 0x2be1eb83f501fe 0x50c3a085470785 0x1c5c05787370ba6 0xfcc00d80ff022e))) (q (q (w 0x15424f83d707ea 0x2c2447e4055819e 0x2b0a057c0c9024a 0xb7c18640cf80a6) (w 0x176c0d2847e81ff 0x2adc1c78a4e8287 0x11dc23d8ab683b7 0x212c1c7805508aa)) (q (w 0x11d40578b9286af 0xe3c0808455097a 0x96c46440af9096 0x11540ed43c3815e) (w 0x76e02a847b08ee 0x3dc09b80cf156d 0x22404f40cf83b6 0x97c13181f683b7)))) (q (q (q (w 0x23540a280b288b7 0xa2c1fb801d0c96 0xf5c112826f0506 0x5240fb40b38ce2) (w 0x5940af807f028b 0x295c1fb44d78fce 0x2adc252836f0d86 0x2cc359460788aa)) (q (w 0x11543038b910d6e 0x66a32cc3d7044a 0xe430346618cf6 0x181e5ad8355069a) (w 0x115415a80e5019d 0x63423d80010e22 0x11dc39b83570e0a 0xfc430340cf80aa))) (q (q (w 0xb9455b88330716 0x11dc23d80cf0e2e 0x33e02a845507ae 0x1ae400780330c91) (w 0x57c03e84a5028e 0xf0c379818f02ca 0x32c38b82f5172e 0x2e7c05f80c90186)) (q (w 0x2bc4258737071e 0x15422a846d0e0a 0x1ab2057c0cf0e8a 0xad42eb82f501ca) (w 0x2bbc0bf80b30e2e 0x12e4251847512de 0x11542f3840f07de 0x1d14000871100aa))))) (q (q (q (q (w 0x2a02059c0af019e 0x1d14057835785ea 0x2be0008711019e 0x2cc05786590e2d) (w 0x112202ac055019e 0x1da405f84c502e6 0x12e42f3840f07de 0x2eaa057c74d01ee)) (q (w 0x29fc20a40b388ee 0x52c3c140cf87ae 0x84e0a382128787 0x1bc03a850b001d) (w 0xfdc13982c68893 0xb1e48983d70512 0x192c1ac8329176d 0xb9416380ad019a))) (q (q (w 0xd665db83f2858f 0xb1e01e8001058d 0x159455e82ff0f85 0x2be23b80ae8c0f) (w 0x1c1232cc55d0afd 0x4da331c05514a6 0x1cdc07b81870892 0xad402a80af0e9a)) (q (w 0x2fc00087110cc6 0x1c441ab8662815f 0x2be05787450002 0xc4c19681430e79) (w 0x1541eb83f7082a 0x2be05780010e22 0x105401e80b3019d 0x2bc38b874d07ae)))) (q (q (q (w 0x15dc3a040b380aa 0x1364272853b0a8e 0xc4c1a185d30a52 0xbfc125830e819f) (w 0xed45c6835c8687 0x9bc504806906aa 0x19c62a388128893 0x125439e87110c72)) (q (w 0x19cc22487408ce7 0xb1c3a280cf07e6 0x1cf430380b30e6e 0x4388832d0652) (w 0x1b6c3288663022e 0x334324865b14ae 0x1d341eb8415007a 0x2bc38b80c500aa))) (q (q (w 0x64c1658744807b 0x14a426c8785058e 0xfdc189832d0e7a 0x1c5c3a68415007a) (w 0xf5c02a8711015e 0x88c0df40018002 0x15655c88d5007b 0x1f52057c31906a1)) (q (w 0x1bc4fe40b385b6 0x6fe0848212819f 0x1952109c31915e5 0xd52163c0c30192) (w 0x69450142cb86d6 0x181e05f8a788893 0x29f2331c203050d 0x26ec29985470ba6)))))))) (q (q (q (q (q (q (q (w 0x19e6100819a8ce7 0x1422346c28b0512 0x4ea354c52f150a 0x232a356c18d088e) (w 0x22d2359c0130036 0x13544a746bb87ae 0x14dc12f8ae48e0f 0x1da631b844a8e6b)) (q (w 0x26023c0c47707e9 0x68442347d58a5e 0x22862b48504911f 0x5e43f783490991) (w 0x5ec41a43498202 0x23261e784d2906b 0x139a479c0010e85 0x2262488c5470a66))) (q (q (w 0x154c0fb489985ea 0x25e61188170929f 0x2804456884703ed 0x7a40f6822f05da) (w 0x26e60818212936b 0x3a4e0c63b0bf5 0x280603a89fd80de 0xa62501c82d09cd)) (q (w 0x8bc511c0e5107a 0x142c50081ed03d2 0x142e4798535034a 0x139a3bec4470ef9) (w 0x280614c88af0c4a 0x28424dac1a51369 0x20bc2734a118bbe 0x136422487d50b1a)))) (q (q (q (w 0x11260d285350ba2 0x13ac273802d1059 0x1cf419687ee805b 0xfbc22483d70e0a) (w 0x16ec016829e8893 0x18dc224458d8b6e 0x16342fc87a70896 0x103c1f78535034a)) (q (w 0x112628588f30ba2 0xd92285c53d15f9 0xfca416c4850926 0x293e23b882f87ae) (w 0x1aea224c4490e2d 0x15c42814a5f8202 0x177c354833f0386 0x271622389c48d53))) (q (q (w 0xf140414a658c6e 0x16041c6857894f3 0x29fe15b88f294fb 0x2a0603181750249) (w 0x1f2a224ca7f0891 0x112438b4a7f864a 0x27be24a89ee8893 0x14d40d2858d0f4d)) (q (w 0x1f461d487d0950b 0x2a12556c4d91221 0x2282542c5d1056e 0x16f430581f7104e) (w 0xb943f987d69577 0x2afe02b81228fe7 0x139c1bf82150aad 0x226a560c02d09d6))))) (q (q (q (q (w 0x1aec382873d0576 0xb9413782890196 0x4fa35dc0f70892 0x63407180d713fa) (w 0x1ab615d84470d5a 0x1ab444dc7530e09 0x23cc22482e50d76 0x1aee10983f68d5b)) (q (w 0x25ba356c6ad0e89 0x2c42561ca5715c6 0x14c3034ac585fa 0x1ab635687368c0f) (w 0x21a20e5c22f0395 0xb9435684770cea 0x19d622481cd07ae 0x1ab6109896f07e5))) (q (q (w 0x59235dc1030d75 0x11cc3c74ac9870a 0x14d430f4acd88f6 0x2b4e5a485428c3f) (w 0x1c12432c17510c9 0xaec4e24ae59032 0x1ffe29a87fe938b 0x107233ac6750e89)) (q (w 0x1f1a20ec26f0326 0x5ec4304ae9837a 0x18760bd861c90c3 0xf5c1098ac307e5) (w 0xd6c06284a10946 0x1ab2561c44907ae 0x1a2c02a46ad94ae 0x2bf608286ba95e7)))) (q (q (q (w 0xc64322867b0d19 0x1d3408281030f46 0x19f633e865a9617 0x1f1e17e82ff0f8d) (w 0x28820f8c2fd03e1 0xbbe17787e708b6 0xbbc491845b1439 0x1cda177c5330a8e)) (q (w 0x248e33a88f30c6e 0x2bcc32a4a1d9586 0xd6c577835d116a 0xfdc0e68319062a) (w 0xf5c49184a30942 0x128c50e8afd143a 0x287649183d70942 0x1f043794a218e9a))) (q (q (w 0xc4c23f47c1939a 0x288407b87c088ff 0x1c141dd82bb143a 0x19d430888f31086) (w 0x9bc58580bf1246 0x294c50e8449039a 0xed435147c1943a 0x1f5615d87d48d47)) (q (w 0x1cdc38282bb0ef9 0x1cdc4e287049247 0x1c143ea873c938b 0x23cc3e085cb0fab) (w 0x2b0c3a349cd8cea 0x1f044e689c507ae 0x1fa414549c591e6 0x16dc4e2853507ee)))))) (q (q (q (q (q (w 0x172c38282bb0ffe 0x19d447987c104de 0x13aa3f4c3d70892 0x18b40c985bd16ae) (w 0x1d4c16d85351052 0x1cdc06585cb092a 0x11243f487ff90a6 0x11263e088f30cea)) (q (w 0x181a33ac1051711 0xc9c20c460781ee 0xe9418047c18a06 0x21223f4c56d0746) (w 0x8e411e823f0f6e 0xef445947b78ae2 0x1ede3f487b69093 0x2bea429ca830391))) (q (q (w 0x182431648f380ce 0x27362e58aa8938b 0x174c2728b9509d5 0x28860258508943b) (w 0x1d024f6c5d313d9 0x2ab2529c7110a3e 0x1d4a541c5db034a 0x1a0233cc8290cf2)) (q (w 0x159c1b246818362 0x153e2a781f69553 0x11aa40bc261102d 0x834273414f829e) (w 0x16d42db88a310ee 0x14c431a85470ba6 0x1824245863088d7 0x2a6e2988a9a9147)))) (q (q (q (w 0x24c2c9839702d5 0x122c3f383650ad6 0x4cc09781570936 0x2a6c46085f3057a) (w 0x151c298875d08d6 0x1d0c1f785cb0c6a 0x55e29289868267 0x11321d8c3b1098d)) (q (w 0x182c4a7446b8ca2 0x253e2a88a968917 0x7224c3c7b71321 0x5e44804a97864e) (w 0x285650a8990955b 0x1cf2561c3bb0a42 0x2bce3a08ac31312 0x26040bf812f0f6d))) (q (q (w 0x276c29389910896 0x172c20783ef0972 0x19d435d8418825f 0x1cf435dc32d07ae) (w 0x1ab257ec4a10946 0x1ab606283d70cea 0x2bf425084a30e7a 0x4be3888af3025e)) (q (w 0x149c22382bd1301 0x4bc39b85cb13b6 0x18b4245862e9303 0x2c0439e448b8fce) (w 0x26ac38249db9302 0x12544c4849f13b6 0x260439e812f0e6e 0xc9450e412f8e22))))) (q (q (q (q (w 0x113436249818012 0x285442146c58ca2 0x26ae31b87370c22 0x262425184a10d75) (w 0xeec29089ab0e7a 0x18dc39b86111086 0x156c25086ac8d77 0x15644c8873d1312)) (q (w 0x148412b86bb15ba 0x18dc30888430e6e 0x1aee2908adc8d5b 0x1132097c6ad025d) (w 0x4bc38846ad8496 0x122a097c1330e2e 0x156c5914133892a 0x276e0ca82869357))) (q (q (w 0xfb605d846707d9 0x115a233c05903ad 0x176c4c144578c26 0x285631c8a9c9307) (w 0x244250ec183168d 0x174c4a749118ba6 0x2a7628c8b02929f 0x4ca245c5d30915)) (q (w 0x12bc59641338ba6 0x16362d5858c95e7 0x1524e6c5311399 0xbd43c84005800a) (w 0x12644c240558bae 0xbd407982990bae 0x100c26f85fa930b 0x123c31484410b72)))) (q (q (q (w 0x18dc2e588230b6a 0x2bce21e8af295fb 0x28ca0dfc0d7037d 0x1db43db4a338bbe) (w 0x15444c817f035a 0x1cdc4c882b91466 0x1db62ef8527046e 0x1c442078aa50e0a)) (q (w 0x16dc4e647b7825e 0xb6409b48c19182 0x1bcc15c80e50316 0x6dc404805300ca) (w 0xae44608741065a 0xfbc1eb8aa50e0a 0x4bc3db873d0e22 0xae41f788c08f6f))) (q (q (w 0x2c2e03087c4939b 0x2c46290851b0e71 0x1cda3ffc7ff0e2d 0x18dc3ff4b2190a2) (w 0x18bc305854e8fff 0x2c822a7c7e70c5a 0xaec38247ff8ffe 0x69c23f83f69643)) (q (w 0x261c0868109001e 0x1cf43be892302fe 0x23043a0851315be 0xfbc2248b210e0a) (w 0x1ffc2e583d7081e 0x18c093447f8f6e 0x4c43b4477d82ea 0x2a142c68a010bf2))))))) (q (q (q (q (q (q (w 0xadc2e589b5034a 0xfbc3db853508fe 0x15e2098c743081e 0x14540e9447f840a) (w 0x1ede58f85648ed3 0x1c423ffc1970515 0x5e4473c10111ce 0xac2491c7370e0a)) (q (w 0x26d617a89cb04da 0x1844e5c1b71011 0x103c3b68aed0e7a 0x1c440828281022e) (w 0x6dc3b6873c9403 0x1d04500840f136a 0x4bc05f8711139a 0x1db63a181311246))) (q (q (w 0x762491c0710271 0x133a4dac2570a42 0xf1426749cd8306 0x59453c84ce878b) (w 0x15441b281830962 0x211431781a9035a 0x18dc24a82f51546 0x4bc3b68131017e)) (q (w 0xc064bc8300825f 0x2762097c12f0e85 0x1c34382476d8c6a 0x144c3a0470d8262) (w 0xfbc3ea84491182 0x1f5615d81170b96 0x69c231826b03d9 0xe94007856d0732)))) (q (q (q (w 0x4b408486a9111e 0x33c26c89911422 0x144c0bf873d130e 0x210c39b84490a6a) (w 0x184420787d50c6a 0xaec2e58131017e 0xaec532812f0e1a 0x4c2135c12f0e1a)) (q (w 0x4bc13582b70d7a 0x1464398412f8e86 0x148c38841318e12 0x1126097800104d7) (w 0x2552231c17f02c9 0x21da354c31305ea 0x1af626c8157041a 0xa1c35584571359))) (q (q (w 0x1e8c137828307e6 0x55c0c984f107ae 0x174c2a384e50626 0x4bc000850f09b2) (w 0x125440942838e2e 0x1cf222bc6390a8e 0x4141870d8a2e 0xf5c1a44283825e)) (q (w 0xaa42de86a88693 0x11241eb81a51222 0xb7456d42838506 0x14743a042a983de) (w 0xa0c354c0010893 0xf94436412f825e 0x1f5631b877a8507 0x14942a386bd145d))))) (q (q (q (q (w 0x37c1f2879a9027 0x24462b4859890db 0x5b24aac02b0809 0x18e439b4979893e) (w 0xc34356830e930f 0x1f407881648d5b 0x59c1e580a0935b 0x65c32841678296)) (q (w 0x12c404581709403 0x5c41cb80a6945f 0x8c40fb4a658116 0x19c624c86708463) (w 0x29e626c81a710b9 0x153c13383cf1221 0x60c0b349118c72 0x9c4144416780fa))) (q (q (w 0x4841828832950b 0x1c5c080826f055e 0xa340fd83109547 0x5140b74b1f85c6) (w 0xf441cc83970482 0x5be22089dc828b 0x20ca590c3bb1749 0xfc20d4b2385c6)) (q (w 0x5ba01fc1050562 0x184325416f8c6e 0x2a8e5518704965b 0x1424282839f06c9) (w 0x18242058827063a 0x17542da85bf0c16 0x26ca59cc52909b2 0x9540ec49b38312)))) (q (q (q (w 0x2d2618e8364968f 0x492371c6e306a1 0xda41a84b4f80ae 0x18241f187de96af) (w 0x65453047df8932 0x2c9659281d894c3 0x2982338c6350ce1 0xcbc3714a6184de)) (q (w 0xa1c5308ad7044a 0x31c05f811f060a 0x9bc08082b10182 0x89657a82ff05fa) (w 0x494033805715ad 0x2bd415882ff044a 0x30406387430a3a 0x175424c826f0202))) (q (q (w 0x19c56b46e389e2 0x2bd4158812505fe 0x1b8c5514a6186b6 0x1b8e09787250e82) (w 0x1c44379852d1221 0x892488c06700c6 0x115c09287110a46 0x24443a184f10202)) (q (w 0x2a8c37185d50932 0x89609787250e6e 0x5e4080826f14c1 0x1e6c1ea80c1018e) (w 0x103c05f84b9089e 0x896551822509e2 0x1f6222bc2571649 0xe2447e46e384de)))))) (q (q (q (q (q (w 0x4bc11287248f37 0x19c0bc8456844b 0xbec0a244578a42 0x70c04f8af50102) (w 0x2240f9825d1516 0x18c379818109ae 0x5e4080812500a6 0x51624c816f0e6e)) (q (w 0x1d040a284570e21 0x2fc112816f0e6e 0x19c415e41459546 0x1c9411281451466) (w 0x16bc2724145825e 0x19c60a28716844b 0x77628681dd0a05 0xddc1bd8a070815))) (q (q (w 0x281e1ee84169223 0x342488c5d51221 0xa1a519c6450cbe 0x2c32530ca330032) (w 0x60426b4aa387be 0x2d662d38286961b 0x2022338c6710e09 0x2b45194b678076)) (q (w 0x2e0e073867096fb 0xcec28683a500a1 0x2e2604280a0970b 0x7140378b851691) (w 0x16e44ad8323001e 0x270c1f183e50b86 0xafc5c186710886 0x2e0c0738a2a9707)))) (q (q (q (w 0xafa515c6710886 0xd940a0839903ba 0x132c1bb800f004a 0x105c20c849f064e) (w 0x256c07b848f030e 0xf942e183d50b72 0x110c07389c307c6 0xe641b241dd8ce2)) (q (w 0x4340ee49c386ee 0x23920eeca2b0ce2 0x77439b48e5820a 0x121c1e4836483bb) (w 0x110c24784d31522 0x298441944878c72 0xaec5084a2b84de 0x7740b7873694c3))) (q (q (w 0x7762e9815682df 0x1af25c1c63713b9 0x105235ec5470a4a 0x11940b84b858b46) (w 0x11960448a6502d2 0x26ec33986091691 0x1422177c2ef0ce7 0x2fc13f4a658fb2)) (q (w 0x102a13fc5d50816 0x121a59dc4ed1676 0x19438286f30322 0x9fc189835100ce) (w 0x1c5c388873d065a 0x16fc2ea88130e16 0x286a243c48f1376 0x123c1774813891e))))) (q (q (q (q (w 0x6dc196885a85df 0x71c19d850c9717 0x16f44f8450d8ada 0x26ec4cb878b0eba) (w 0x28d24cbc5310a8e 0x16d43ea49f18b7e 0x123c2ea89d0971b 0x137c4f849d18882)) (q (w 0x123c2ea899d0c5a 0x123c2ea862d171a 0x40409244df8882 0x27c60328b468c5b) (w 0x2d620b4c2d102d1 0x2d1e4be874703a2 0x6140458243014d 0x1c145a384bf0622))) (q (q (w 0x1bcc1d4805300ce 0xcb4424834d06a2 0x2d2438587110e7a 0xa0435e827f0626) (w 0x26ec30485bf0baa 0x1c5a385c78b05b6 0x1c2e24c870b1436 0x82450dc26103ed)) (q (w 0x1bac0458185014e 0x14c03380650df6 0xcb41a683510752 0x4c413f83131692) (w 0x175414086bd0e62 0x182c2df870b0e12 0x1c4a098c9bb0c12 0x126438581311306)))) (q (q (q (w 0x2ae45194131951e 0x9bc4728b01036e 0x9fe0db8833120e 0x1bb2305caa31465) (w 0x280414346bd877a 0x7c4551826f007e 0x1c2609887408df7 0x1c2416d87f70e21)) (q (w 0x1c4e13789da8e17 0x1c5c12b830b0df6 0x2cec191800e8df7 0x20942de85bf021a) (w 0x122c0df86290112 0x14ec379849905ee 0x1bec24f84bf0b02 0xbec0bd81730baa))) (q (q (w 0xb6c12b851f0616 0x19c413f86fc85ef 0x5e409782f70dee 0x1c444c182db0a3e) (w 0x2c8213fc7090e16 0x1c4424c862f0a76 0x4c4529870904fe 0x9fe076840a8263)) (q (w 0x7c2098c1310e6d 0xbde188830d04a6 0x1202314c07112c9 0x1ac09b46f795b2) (w 0x1c2613089d48df7 0x14e2385ca290805 0x64c27684e909b2 0x16040ec83130a76)))))))))) (q (q (q (w 0x96612c80651166 0xcb41ea899906a1 0x149438448b38e8e 0x1bcc39e80e7161a) (w 0xf743a387098a8e 0x18441de83ab1526 0x4c42f38643025e 0x13142368a5d0972)) (q (w 0x29a4ccc4c70752 0x984044891f12ca 0xea41de86f3161a 0xf1c38449d582fe) (w 0x1941a686f3065a 0xd9c5a5836f06ca 0x6fc4ea84c90dee 0x5fc3ef849901ce))) (w 0x127c25184a10e22 0x4bc30886431332 0x266625c81310bce 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(2,1324114371378741267),(3,25994192743172843956649988),(5,2821379146009333980934182975351703306570662056),(6,9187514495383337353363),(16,7969822190145161576581),(22,9003056067342853505173),(24,7231862348606625349765),(30,10847144917140509089798),(31,51682885386247),(32,999917878961578119),(39,9076870068535266394247),(42,139100570427539),(74,113260906021007),(87,468421095188398085),(88,155037179535383),(89,130304812490874),(92,9187586565073144701154),(103,6789163015433339699335),(106,3099287203109908037636),(110,12147925126),(125,56630687506451),(127,68723637968928),(148,9187550532977523703905),(151,16979255381),(152,77380587516760990008942679),(153,140754468741294),(161,127006747828393),(162,76473081297118850762317849),(167,9224371956933029675195),(171,1099010816069132452),(179,8301732974134400450693),(180,7010614031154278482062),(183,9335092949921024442455),(206,1315111018065862660),(223,999920074293977235),(228,74357498236005667501834374),(229,126455716831366),(231,34088887427113),(237,6494042131851214160008),(238,1139543212715466916),(248,27112497196),(265,3320796782121629925382),(266,1067474069577007252),(267,71939646596761015184359593),(274,73753182904651244690243732),(278,8264952076524132671509),(280,105015844151468),(283,9187586561774139646105),(285,10256777048638680662034),(300,5030641768986533322563523849822225),(309,11275280489),(319,73752592523266994365440153),(321,959364587232329875),(332,846777897163456660),(337,846777897163497605),(338,563000534983155748),(340,2176954518968452923398),(355,1842018978516606982),(356,30829748429675369062522886),(357,468425493705162760),(362,68010194893611054185111712),(363,9076897086833086128283),(364,83018967040070),(374,139100905971886),(375,9445872508951267549353),(377,9445872477612233072813),(379,222108932603936),(384,999896434793955470),(417,7583686688),(419,18740564052033868079972358),(420,436899747228983321),(427,139100369002649),(428,14610384303066133938244),(429,5839142919),(430,224306412503116),(433,508933148923707417),(450,138554573168781),(472,436900846203306001),(475,1837530776884428881),(476,563003284902903825),(480,33853465129440271045066768),(481,999919524068376718),(482,77379554490089513927573649),(485,123709689569425),(501,1126021967399051411),(502,117661972979867),(514,990910679573102740),(518,77380587570808037050065044),(526,90715413979161),(531,427891448395448396),(533,999917878962077846),(536,75264709168100798149075113),(548,16107118697),(550,222105442885678),(555,4169401038962023407637),(556,52232909922324),(557,132503634845865),(561,990895282383388812),(562,4543789646985258791548578461524104),(563,468400752277372935),(564,116562259910788),(565,2250741493062791380996),(575,4169459613796068098093),(579,5192923329040788656929860312047703),(581,140754468700334),(582,8302007727800557535380),(608,3837314625581896466439),(619,9335043388883304874129),(623,9445872513349314060476),(628,129757942939812),(631,1071984270166614182),(633,1139510222869700756),(638,9002984003701568995476),(639,468400752277372953),(640,5111771407403501696462487863787688),(643,1071984270166769830),(645,37783101318059662709833774),(646,9076838540037728886919),(679,9445872510601608790190),(682,382835107532316680),(688,46732801286149),(701,34156139369251540314693640),(709,508963939007643716),(710,9113736524086650511524),(727,1022438075987951764),(756,9445854497302006898841),(765,1153058409375531192),(766,1135011022027194523),(767,9076897086833086054523),(770,468418346409451527),(771,828746445619372041),(773,28412966872728175315566596),(782,62128917037073),(783,1121531561642492073),(788,84122438606985),(790,47830903496712),(791,1153060608667254972),(793,382838957635182617),(802,213856219611140),(803,1121523864994226360),(804,216055242866692),(805,218254266122244),(806,53332622835737),(807,213858904293420),(808,222652312633348),(809,3318039),(810,224851335888900),(811,959366236768223379),(812,4169432591649823129647),(814,3350793),(816,1747420847360221188),(817,490925348289396781),(818,3318037),(819,67623992074276),(821,50583239294981),(822,1153060608666992819),(823,3186971),(824,1139537711398584407),(825,77380587593326034985533609),(826,56630687973383),(828,10773281374154447331332),(830,2400521),(831,3252517),(832,797228950245154852),(834,3350821),(835,3186983),(837,3252519),(838,10773137257317103992836),(839,216057927548972),(840,213861052039244),(841,217707194990636),(842,216060075294796),(843,222105241501740),(844,224854020571180),(845,62126970707985),(847,3252549),(849,37480869804610860333277262),(850,222657145061452),(851,217709342736460),(852,131949516218453),(853,27381252195),(854,1819516376025833504),(855,382819713698390024),(857,508963939007242245),(858,436895898468458528),(861,508967237542346793),(862,1080943082923106385),(863,3318111),(864,65289853454939626171441202),(866,16019964395007198890082308),(867,959367887847760019),(868,1787976885586771972),(871,307043285955930541509908742220),(875,28413077566733106960080900),(878,117112149426308),(879,66498890031610683836121220),(880,1153060608667197628),(881,11207614486),(882,62128917282841),(890,1112492474403037332),(891,4575211414528975290444),(892,977398225181523992),(893,55616491349509745386070151),(899,1076485112491466790),(900,626470505776560974019043311632),(901,4949482413968126031509614492975236),(902,15436030057),(905,32988905971753),(922,75264524430412744175698053),(931,56631157776466),(932,463924093772251215),(933,1139548160517644476),(934,51682885672982),(935,779213455983067284),(936,563009333223923780),(937,46733271146521),(938,468430990793293846),(939,56631157776406),(940,923346238124015764),(941,47830903496724),(942,9335174030110164943016),(943,8254898198),(944,51682885484566),(945,117107988676740),(946,495453140528291910),(947,4161183766),(948,4169428057811008667684),(949,4058752127208035762198),(950,9335174031760842088664),(951,10268893316),(952,9445872512251077689564),(953,8302007711854148894856),(954,8117540287063797440665),(955,51682885673030),(956,9335174030110970544343),(957,9445854497302006997205),(958,1677885457),(959,1108009217821393049),(960,563003285440184340),(961,999883789940473998),(962,3557064724),(963,16712130646),(964,855771900198150286),(965,1153060609002799292),(966,84122639433780),(967,3320765255823988736044),(968,1098981675520925843),(969,990910129817165977),(970,1153060609606779061),(971,77380587606836832189685934),(972,972861642084778119),(973,20604920421613026258798950774044934148),(974,14832804046),(975,1153060607593439420),(976,1153060609002676412),(977,47834460618772),(978,9003002016999425859732),(979,9445854497302006636713),(980,1013428677844189334),(981,16980353230),(982,382843355748802585),(983,81919790981188),(984,117108257235078),(985,1121526065158439108),(986,1099005867595538637),(987,4095636594410358423596),(988,74357940935341591244529842),(989,45633759518740),(990,563000536660877337),(991,4132570621552836050990),(992,609138438975003871652071751702),(993,4161183782),(994,3320765255821304053764),(995,283750966988161028),(996,3320792278522472734724),(997,76171329727821077353693380),(998,623994324093810174514053849224),(999,623996137740766995190654582939),(1000,114912320618564),(1001,1067415241073754160),(1002,9335174032859749687509),(1003,68727664902197),(1004,11207589910),(1005,4026966052),(1006,178676679950412),(1007,139103120875733),(1008,16980336855),(1009,1139529467276443801),(1010,7047444454062500708488),(1011,16980091054),(1012,1076487318427402390),(1013,130300517498972),(1014,109413085282471),(1015,47834259308569),(1016,62128917299292),(1017,68726724927508),(1018,62128917299232),(1019,62126433837088),(1020,11878760480),(1021,1153058410315186392),(1022,62128917282848),(1023,238718270792957957),(1024,1153058409375523029),(1025,53330475188249),(1026,563003283896442905),(1027,68723637919776),(1028,62125158744072),(1029,9335178535359059820717),(1030,4169428084752130580505),(1031,51682885550105),(1032,3557081110),(1033,9445872508951267549365),(1034,68727664943149),(1035,8892267488468502978696),(1036,68725181423641),(1037,563017029805252677),(1038,53327991832584),(1039,73753035303646265017598037),(1040,4132561614353581309996),(1041,9445854497301537136824),(1042,999903581149773966),(1043,1040433780048076967),(1044,46732801245209),(1045,468418346409599001),(1046,15101305038),(1047,50583374045252),(1048,32988100558865),(1049,4026966036),(1050,6510313489),(1051,8389042196),(1052,563003285439946777),(1053,468412848717242393),(1054,12685058222),(1055,68725651431484),(1056,563000536661000252),(1057,141303955292272),(1058,77380587498732848476881044),(1059,1139538264241578148),(1060,468427692124217361),(1061,47834460635161),(1062,563003286044188704),(1063,17593863831559),(1064,53332152623124),(1065,609138741206458775317888958598),(1066,238708374114467845),(1067,62128917299225),(1068,47833453740054),(1069,47833453740057),(1070,1044959372659425413),(1071,130300517498933),(1072,6510329873),(1073,81919790981202),(1074,62126433706001),(1075,7674638263316085088398),(1076,563000534983155732),(1077,120960776315013),(1078,139102718173331),(1079,136901614051380),(1080,9187586561773334364313),(1081,594278926303732227210487120008),(1082,74357239914028594649227462),(1083,73753182904654541010337960),(1084,7674638252319760777232),(1085,9187586561773334241433),(1086,9076811516241478590614),(1087,563003285440167968),(1088,9187586561773535666329),(1089,828761849185075333),(1090,1153058410180960440),(1091,130304812490844),(1092,131957435981998),(1093,8117414164280978440340),(1094,468430991665971238),(1095,1139538264241578153),(1096,9445746394417134698656),(1097,77380144799408473029337248),(1098,73753072152125359902728340),(1099,136904701575352),(1100,1139511872942538905),(1101,83568588455989),(1102,3136320334185749331972),(1103,84122774061188),(1104,74357830281905344559308966),(1105,1139544861982810300),(1106,1035945576267300947),(1107,1080981565830127687),(1108,9076843046387410083975),(1109,968391031027835033),(1110,1022420481855627428),(1111,1022418282630906004),(1112,1085494518219325606),(1113,4949452702198146191360453035876360),(1114,56630687973398),(1115,1153058409979510968),(1116,495453140528324646),(1117,999903582626168977),(1118,8117414159882596286597),(1119,1080961229026295973),(1120,1139547611097366712),(1121,1139534415213011092),(1122,1108016365787996358),(1123,1130537662727880868),(1124,77380144799410672119316625),(1125,508963939007627272),(1126,1153058408234655928),(1127,218254736023556),(1128,31434395815928970195705864),(1129,14429888659),(1130,5838979091),(1131,4160954387),(1132,53332421550148),(1133,47833453936665),(1134,8191322747111268819079),(1135,468430992672219143),(1136,9003002018649834406069),(1137,1139529467276443829),(1138,47832111587335),(1139,92364815466521),(1140,8560172024453847810101),(1141,68725651243067),(1142,14429642884),(1143,46734747271173),(1144,468430990793490473),(1145,382835108136296470),(1146,68725651152941),(1147,8389361723),(1148,382828510462550021),(1149,468430992672809039),(1150,2515249074903823188992562502352900),(1151,9003002018100078477460),(1152,22542136057876),(1153,468427692124020744),(1154,22542136057863),(1155,468396903785209861),(1156,990910129817288885),(1157,972895727079120967),(1158,8892262985418631422092),(1159,68725181653069),(1160,77380587498746594251612308),(1161,68725584339004),(1162,222105241526313),(1163,68725584339012),(1164,9335151509363249086651),(1165,468430988847120392),(1166,98967322140813),(1167,7674638256168252850309),(1168,1085481319381696648),(1169,65287897906426778783719557),(1170,9076883578782177681577),(1171,108308875231240),(1172,1121517267924459668),(1173,1080987069898653895),(1174,9076798001593969074199),(1175,68726725247067),(1176,68722698330144),(1177,73752444949314404689027219),(1178,468430989316923428),(1179,8523395679932774531204),(1180,8117490733720645304465),(1181,8892267488468502978700),(1182,6493974569610130817159),(1183,131957436063918),(1184,468427692124086289),(1185,468427692862636064),(1186,6912622639),(1187,56628204453895),(1188,255033179362054345897000714244),(1189,468430992672694351),(1190,32988368936977),(1191,140754468946125),(1192,9445854496201354182809),(1193,53332622385169),(1194,8117540287062857785477),(1195,9187451443338951557268),(1196,47834259308563),(1197,9335065929974743072916),(1198,40878426359450087458638480498427609236),(1199,127556503502957),(1200,1085495067304034468),(1201,65288783476248604302254213),(1202,689131017068421252),(1203,9335174030109896794296),(1204,1783474936301060167),(1205,122602056810576),(1206,1099002564899086405),(1207,1837521980522930254),(1208,972878684850626695),(1209,62129319985231),(1210,7969822190145161560199),(1211,7969961814928219381908),(1212,855771900466610271),(1213,135805256892580),(1214,468430992404308006),(1215,9003096603038974386349),(1216,626467785914823264191076696199),(1217,140754468642997),(1218,139102516609205),(1219,141304224686176),(1220,56631157776469),(1221,6789122479188201316485),(1222,136905037242564),(1223,9076770979996407218326),(1224,136905171460193),(1225,68726725247029),(1226,1842020078028251140),(1227,77380587629368028023193768),(1228,5131977042961137861749478089482272),(1229,9003024538847128756372),(1230,9445872506202488479932),(1231,57128128270896396512624776),(1232,563003285842878496),(1233,563012082338471968),(1234,68725651120160),(1235,9187469459386929922181),(1236,53327991848980),(1237,34156250045217882449068076),(1238,8117526762517664243845),(1239,990910679573217428),(1240,8302025742199402438809),(1241,9335137992517187502225),(1242,62125158727688),(1243,846776247090618516),(1244,27204041057646835803545606),(1245,1153060609606951132),(1246,544974042382540808),(1247,1067452079008948356),(1248,9187564043776003080376),(1249,131406270963909),(1250,9445872510600199495868),(1251,9076770979996205965462),(1252,1121518367436087446),(1253,62129319518216),(1254,1153045214564942032),(1255,9445854496202495418584),(1256,9445872513349314060436),(1257,9002984002601856114836),(1258,626470505776290725055582445649),(1259,53330475032593),(1260,9445854496203099398360),(1261,270245118056177705),(1262,140754200355032),(1263,9076798002144061571207),(1264,8302007728900203028615),(1265,999917878962151559),(1266,1121518367436087431),(1267,42706500293720775083968035856361922728),(1268,9076838537839242788999),(1269,9187577559523157352663),(1270,1139543212446990500),(1271,1153060607929073880),(1272,57177356402705),(1273,77380440032893590241435845),(1274,972861642084778007),(1275,74357129229057803783684231),(1276,139102651064473),(1277,1130525566757953671),(1278,761192459464155268),(1279,9003002018649833898131),(1281,73753035303672658129092740),(1282,9003024536647971258516),(1283,51683154124822),(1284,62129789796369),(1285,1135039063399170237),(1286,9224385468831423414426),(1287,9076798003793396162695),(1288,9187577554024525136041),(1289,508967238012370985),(1290,9335137996365679403184),(1291,68723033915428),(1292,8892253978219376681096),(1293,1085469776657350801),(1294,123709488275664),(1295,122602056712224),(1296,74357498236005667501695111),(1297,828761848916770969),(1298,1108005919353659542),(1299,9076798003793396162710),(1301,3099323249499515797510),(1302,53330340872209),(1303,8301967182756507205777),(1304,9445854497300731592857),(1305,3099161102320341663748),(1306,9335065929974743187652),(1307,9187523500931043066009),(1308,8302025743848535490655),(1309,9335178535360133562461),(1310,88255421988844984502124548),(1311,139104395993269),(1312,468422194566078471),(1313,73753035303675407981904021),(1314,10268876934),(1315,31131684727663347938410500),(1316,131957436039345),(1317,3837386660635610390535),(1318,56628204609558),(1319,563003285574426692),(1320,1837528577726980174),(1321,131952670613609),(1322,9335151509363248971948),(1323,1842018980395655174),(1324,563003285440069692),(1325,131956831363177),(1326,53332622811168),(1327,56630687997977),(1328,9187577554024525013145),(1329,563000534513369133),(1330,74357498236005667500867606),(1331,6789090952341408063624),(1332,972878684850651272),(1333,9002961468658854166676),(1334,954875284410507429),(1335,1121523315238174873),(1336,1121523315238150297),(1337,1153058408234393753),(1338,1157563659411333344),(1339,617050326306177060),(1340,1044962121438535813),(1341,563003285574426644),(1342,508966138500735024),(1343,623995533130310265681993105540),(1344,1677901841),(1345,1139543212379513001),(1346,32989308690452),(1347,9187564043225441697945),(1348,56631157776409),(1349,7674633757517434462344),(1350,7674633757517434527889),(1352,9445746396616225054880),(1353,37480131907821365780660300),(1354,77380144848956866029813934),(1355,74357498236005665488289863),(1356,116561924366501),(1357,1139547611097366716),(1358,544992182982221832),(1359,490949539357368328),(1360,1013428677710069908),(1361,6308945939),(1362,47831507476500),(1363,121510263562405),(1364,1085498917339742412),(1365,2535556234542625920518670497521668),(1366,53329065615380),(1367,495453140528414807),(1368,4949452701289053749914950640992326),(1369,47830433693704),(1370,118207768879236),(1371,432397797070323788),(1372,5838782483),(1373,626473529050466816413817733289),(1374,1648378493358686247),(1375,13745371906055),(1376,5111771407403501696471286104228000),(1377,1121523308392357929),(1378,405366852517617708),(1379,1747425245675167748),(1380,76171182140351089174904980),(1381,9335178535360133865660),(1382,37782363340203724858834988),(1383,508963937866604583),(1384,1139534415213011140),(1385,4132561606655657492524),(1386,623997044508981740550550388889),(1387,30829305680793252013326340),(1389,18135842874295424141901830),(1390,508967238012510256),(1391,16712130662),(1392,222105375678496),(1393,468427693399597124),(1394,83571273015349),(1395,67103352950438941372235908),(1396,31131979884579026288918532),(1397,8560329705974398263431),(1398,1918569482702643314692),(1399,1783478785128718412),(1400,8744770122914773704864),(1401,1040455223410622617),(1402,47832916992025),(1403,1099010816069132484),(1404,56629010014249),(1405,382835107062530056),(1406,1139547610023633080),(1407,56628405936150),(1409,468430989316923400),(1410,468430991934488644),(1411,116561924366485),(1412,47830433603591),(1413,27203708975700767997501446),(1414,1139531663681945745),(1415,11073454133),(1416,131956831232041),(1417,224854221955118),(1418,53330475089945),(1419,468430992404308009),(1420,161082346160172),(1421,68726725238869),(1422,468400752277356569),(1423,29140078297108),(1425,3557138452),(1426,31434026881047496004640776),(1427,31131979902593423858876420),(1428,8389042212),(1429,495453140528382039),(1430,1787951593262489606),(1431,53330340872217),(1432,126457663250575),(1433,62126568210473),(1434,2089231806240791149269436493635588),(1435,255033179472752825838554259477),(1436,626473528496969908161036492948),(1438,563003286044237904),(1439,17593863929875),(1440,222852783928994738480156295172),(1441,4161232934),(1442,3099395315889243996164),(1444,119861063303365),(1446,17531121683047830522052612),(1447,17593863946247),(1448,15053106176229332729888),(1449,68726724976693),(1450,508967238012370989),(1451,468418896635412488),(1453,57180980633668),(1454,119989724911358835788398615),(1455,972861642084851847),(1456,9113790574431152283796),(1457,270245118056210477),(1458,554003234286264358),(1459,508929299424804871),(1460,207991457721626924666518126596),(1461,1787976882365546500),(1462,217707530534956),(1463,57181517570055),(1464,4169432579004164341805),(1465,121502545084448),(1466,1139540463667921060),(1467,10773137254018569109508),(1468,14647097629632178044934),(1469,11073396756),(1470,3099161103420054618116),(1471,508963938873499696),(1472,62126567923729),(1473,1139547610426384600),(1474,54432134520902),(1475,468412297619251205),(1476,7674566190327542120583),(1477,56630687637529),(1479,123710025187532),(1484,8389492795),(1485,9261310487124506099878),(1486,68723033915412),(1487,47834460266516),(1488,47834460495897),(1490,508966138500743209),(1492,468400752277233669),(1494,29140078370836),(1498,1783487578738401321),(1499,1783494178157273166),(1500,563000536124137532),(1502,68726725247027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596468,get4 s2596468 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596468 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bda500c08b1049 0x131c09786110756 0x40420b4a2994ba 0x131451483dd0e0a) (w 0x249c2024a299332 0x240409280bf0826 0x179c207844f00ce 0x1c4424c87050972)) (q (w 0x1912493c9991452 0xd4c00b83df00b2 0xca457186b1082a 0x141a240c6f70902) (w 0x1cf42c3858f0fb2 0xc9c2d384110e12 0x8d42834411865a 0x161c2c78b0d08ca))) (q (q (w 0x1c24379873d0b22 0x104420b80f701ce 0xd54193832d00a6 0x130c240836f069a) (w 0x5cc097840f0c22 0x4c4388892702f6 0xcb438442358972 0x2cb41a844118752)) (q (w 0xf7c20583131482 0x39c208841507aa 0x8d41d583b30d4e 0x1c44493817b0baa) (w 0x10461e38364846b 0x119638486f3079a 0x8d422983dd0e8e 0x190c24c892702f6)))) (q (q (q (w 0x8d625c81310bce 0x8d4240c1790e09 0x163c2724235924e 0x14c18980a70b5e) (w 0x2241308353069a 0x39c2328b0d065a 0x151c37987df0932 0x2232130c49f0baa)) (q (w 0x163e19688b5036e 0x4c42f382610c85 0x12fc0bd81730972 0x5e43828927046a) (w 0x2aba11ac26b124e 0x6ec2d183dd0f7e 0x135a130c97d0e8e 0x28ca26bc0e7151a))) (q (q (w 0x98423245918d66 0x4bc3088a9308a6 0xef41d587f514ba 0x986262846d098e) (w 0x5fc13084d70dd9 0x1fd41d483bd08da 0x98611a84c7098a 0xcb42c382170e79)) (q (w 0xf1c5588673064e 0x7cc0fa8a8b0752 0x1bcc0738077161a 0x5ec24c85330baa) (w 0x85e1308173046a 0x14ec26bc6430c5d 0x11b416d83090b02 0xeec2c884c31066))))) (q (q (q (q (w 0x4bc137803f0e82 0x2a8c08b84b90bce 0x1c5a10bc261042e 0x4bc10b878d09e6) (w 0x40c5b54217846a 0x6c4554850684c3 0x104c19682b10e7a 0xd9c1b7834d064e)) (q (w 0x128425184c90dee 0x12640df89d489e7 0x39c0bf87df09e6 0x8d409786110a66) (w 0x13ce1378217093e 0xd4c1a680170635 0xcb455e82b08b0f 0x1b4c36785870826))) (q (q (w 0x128c57786950d3e 0x1a3a2c8c3bb0942 0x15943b386d305fa 0x92c1298413065a) (w 0xdbc2bb8581069a 0x9bc251859106e6 0x13cc3a083bb0992 0x13ce10b812f0c22)) (q (w 0x8d427983570e2d 0x161c34f8aee86af 0x164615a898489e7 0x28cc339c3df12b1) (w 0x592347c32d16de 0x19cc324407b80f6 0x2992339c0690cb6 0x1a32209c3270826)))) (q (q (q (w 0x5c34780690cfa 0xcb45b7834d06a6 0x5c339467d84de 0xcb45b7834d06a6) (w 0x24ac1cc85068ce7 0x70c321891107a2 0x2c3423285291516 0x39c3ef873d00ee)) (q (w 0x5ec33e86f30932 0x73425c85e7025e 0x5cc24f8117046a 0x85e10b8357097e) (w 0x8d410b85910e2d 0xd5e00c819a842f 0xe6606380c10ca9 0x131452e83dd0f35))) (q (q (w 0x119620d8417098e 0xc4210bc2170e09 0x2b5c4a4844d16c6 0xac415482ff0ca2) (w 0x5e41378af50182 0xd9c55442a98202 0x14b434485070d2a 0xc9c07d873d000a)) (q (w 0x2ae432187ef0362 0x1c5c06a898307be 0x128c25087df0552 0x2c240098465093e) (w 0x5e408089a9024a 0x179c0978611042e 0x85e11a81cd0972 0x85a154c085001d)))))) (q (q (q (q (q (w 0x2ce43a544658a2e 0xa1c05f82db0932 0x1364447826f0f0a 0x64c11a82170a1e) (w 0x17542a3873d02ae 0x85a2c8c71708ca 0x16462c882178892 0x119411a8a830e79)) (q (w 0x4c210bc2170b22 0x121a11ac217130e 0x20ea232c2350c72 0x204c2324487865a) (w 0x4c211ac2350c72 0x4c62f382350c86 0xea40c88a390e8d 0x2abc50986f30b46))) (q (q (w 0x170c51a44659412 0xd3429d831309ca 0x2c2a2c8c5d5174a 0x168c1ee83df11be) (w 0x127c3a387571166 0xefc37981910996 0x156c2c883a9076a 0x123c2ea844308ca)) (q (w 0x745a24465865a 0xd8c0ec83b50372 0x3ec03384871056 0x11943824591865a) (w 0x4bc3a082570b22 0x8d429c8a530e22 0x4c639e81310bce 0x1cda11ac0db13f9)))) (q (q (q (w 0x1bc3cc4465842e 0x39c436886b001e 0x4c424787050886 0xaac27d459188ca) (w 0x18e4177467d8ed6 0xc5c02f835085df 0x129455b86b90c92 0x1dac20d83dd0726)) (q (w 0xcb40808b6f0fde 0x164410b831781f6 0x4c423282ef14b6 0x85c0b741318e7a) (w 0x138c150416f8262 0xb0c4c242178c62 0x143417642ef8bce 0xc8c5a48217001e))) (q (q (w 0x16fc2e383e507c6 0x3b44d8895b0b72 0x123c26c85d50886 0xc8c3d288828b23) (w 0x4c42c882ee8d1b 0x79a177c46502de 0x7dc45484ef0466 0xbd410b4233904e)) (q (w 0x9e4119800e842f 0x85a119c5bb04f6 0x11942ea848f1672 0x5bc0d281430466) (w 0xbbc2948a79111e 0x5bc079813109b2 0x5be0298a688263 0x20c210bc4610939))))) (q (q (q (q (w 0x14c43bc423382f6 0x11862b388c485df 0x100a214c5b10851 0x11dc3f844659692) (w 0x12763dd83f4891f 0x2d32277c0c70c95 0x2edc51945918366 0xdc42a1468f8c96)) (q (w 0x252c1c58b848d3f 0x164446782b08d63 0x1ace13780c1018e 0x1b3e28287ed0a05) (w 0xd4a37bc9df0681 0x902384c125125a 0xe541b24799873e 0x1e6e25784cc872b))) (q (q (w 0x10a23b8c5ab0ee1 0x12bc4f744298b56 0x1eee2898b048f4b 0x1f6609280130241) (w 0xcd60de833510b5 0xc2a3efc24d1261 0xba44ed47ed83e2 0x20ee2968aba9027)) (q (w 0x220e0d688af10b9 0xa64276846d110d 0x6b4191868d115e 0x11c41ae468d8bba) (w 0xd400b889c910f 0x48409383f907ea 0x1774079899a911b 0x231631d89dc9167)))) (q (q (q (w 0x13aa12cc3bf04b1 0x5d441849118a4e 0x1f3601287cc9063 0x64c2d0885f09d1) (w 0x217e172828d0512 0x1eca493c63b13b1 0x14c42e684eb137e 0x7762a381dc9257)) (q (w 0x24c61ee84550829 0x9bc06280cd000d 0x252e0628b78800f 0x3144acc3db07e9) (w 0xc5429e875092b7 0x24be238892e8ea3 0x13324bec4910809 0x120c266437986f2))) (q (q (w 0x22ce24888b2930f 0x1ea621e810f0f51 0x19423a8c47b0ea1 0x100a4ccc0c30192) (w 0x8e42b8499b8922 0x255a11cc5090a06 0x173c4cd49bf886e 0x11ec2398ab69337)) (q (w 0x222e106888a93ab 0x266a4edc21509da 0x1284261499b8882 0x110c4be49ef8776) (w 0x9fe2ee827e93fb 0x1422514c59f0831 0x28d629284d912f6 0x2b7a51cc0c10c91))))))) (q (q (q (q (q (q (w 0x29763c38a419716 0x255e14c84e112ad 0x4bc532c4770e89 0x10144f9840c94f3) (w 0xa72206c5d5080e 0x17562eb85c10c42 0x175e2e389570bf1 0x6dc3b78a770279)) (q (w 0x6b439e851b12af 0x111415c8193112e 0x1c943c681a50e22 0x69438b478d8e2e) (w 0x29de033862c93e7 0x225c541c4370e5e 0x1c1414987110e86 0x2a3e3fb8740951b))) (q (q (w 0x11042fc84e112f9 0x5e439b897d8b9e 0x1c143a185df151a 0x25f2546c2970526) (w 0x25f622085cf16c2 0x17ec549c5b91129 0x25f439b4abb8bee 0x25f614b829302f2)) (q (w 0x2a3a55dc5cf1575 0x1c442208abb0c76 0x189c53a85f8951f 0x173c20484050b72) (w 0x138452e85f894eb 0x2a3c38885cf14ea 0xa4c14b870512fa 0x2e2c397429785b6)))) (q (q (q (w 0x1c143888297086e 0xa5e3a18a8d0e7a 0x1cbc4becb8b0e79 0x2a3414b88cd14eb) (w 0x1c4438287430526 0x26d64da8740852f 0xecc546c4790991 0x1c145418710951f)) (q (w 0x1c14220873702f2 0x118619b84609507 0x234c25a89e5001d 0x13742e4845f1692) (w 0x24a41f081ad0812 0x239c2e7872f0f0e 0x25f23c3c28f052a 0x2a52473c5cf13b2))) (q (q (w 0x2a560f982070422 0x1e3454187870e09 0xa723c3c7250e2e 0x3cc2e786f50bae) (w 0x2a0c39287430e2e 0x1e344f982970f0e 0x5e439287430e2e 0xa5e3a1878d0e0a)) (q (w 0x23344118a410e5d 0x95c2878b1c8baf 0x1c442eb863b0e82 0x1e1e12b87408baf) (w 0xf8439788e7163a 0x143c2e78193112a 0x64c2eb82950bda 0x18ec4da45d78e22))))) (q (q (q (q (w 0x19c52e877b1047 0x2a0c14b87370bae 0x1e3438289f30e22 0x1c943a181930e2e) (w 0x175e293873c852f 0x143c293891b0e79 0x64c52e88230ef6 0x1e36382871100ce)) (q (w 0x1d14466c2e50549 0x64c473c46d0932 0x290605f881c936b 0x19c541c4571039) (w 0x1c14388878d0e6e 0xbc4aa4abb8e86 0x60441886f292ab 0x1c441fe82e502ca))) (q (q (w 0x290420343fd8e0a 0x14c43a2870b07fa 0x19c55d87410eba 0x25540d7820d041e) (w 0x1c4414085cf136a 0x1d0c3c687370e0a 0x1e34520873687fb 0x1c2e388870500ce)) (q (w 0x115c3a085311529 0x16ba4dac067103a 0x26d42f584e511ce 0x1c142e78193131a) (w 0x146c24345eb8422 0x2aa2520c705090f 0x1cf40948a958296 0x1cdc30886411482)))) (q (q (q (w 0x290454188429483 0x290638280670e6e 0x207422b8a950e81 0x58c52089b50252) (w 0xffc27084dd063a 0x83410785eb0626 0x1e3439b8281035e 0x19c38584370e5e)) (q (w 0x1bca094c7110e0a 0x15241b288311242 0x102c2d783e30f66 0x14c419187050b9e) (w 0xb9422b874111ce 0x1c140338737103a 0x19c541874082c7 0x58c3a284990eba))) (q (q (w 0xa040948023004e 0x64c385878d0e6e 0x27a094c7110e0a 0xff20b1c0a90736) (w 0x1902094c7430252 0xe6e25c85750932 0x28c41cd88cd1085 0x2554204846d0b72)) (q (w 0x173c0c980eb005e 0x64c4ab439b888a 0x1c441cd88970e7a 0x614379439b888a) (w 0x39c28d839a87fb 0x111438888970e7a 0xb9437087448737 0x6bc108820d161e)))))) (q (q (q (q (q (w 0x95c3b4440b8502 0x1264073846288af 0x36c15444638c82 0xaa60c28139013e) (w 0x118c2ba8b291085 0x834107840b0972 0x118e1408193035e 0x106445a84130e79)) (q (w 0xd92209c26f098a 0x126424b86411242 0x16be25c817b0de6 0x17b42d789f50825) (w 0x170c1ea85b908da 0x10241f0872f07c6 0x104e07584450b9e 0x4e407b8a4d0bad))) (q (q (w 0x1c4420985e902fe 0x173c20485b904de 0x9c4aa80eb088a 0xe6c2318023005e) (w 0xaa4379439b888a 0x83c411805300ca 0x6bc205876f040e 0x1c44140819312aa)) (q (w 0x12441cd8737088a 0x1d0c094839b0e6e 0x4fc11a813a8253 0x8c0a042078ede) (w 0x3ae0c3820701d6 0x101a11ac2bb088a 0x36c0b983bd16e6 0x3c10386f307ca)))) (q (q (q (w 0x1114037802300ee 0x1dba06dc5cf0576 0x39c09e8409005e 0x11142e788710b72) (w 0x8d439b80db0576 0x36e09487430a6a 0xd9209eca170e89 0x128c20d42078912)) (q (w 0x194422687da846b 0x9bc4a28101169e 0x1cf4338813c8553 0x14d4400872f0552) (w 0x9bc5bd80c1018e 0x4f638282810326 0x12ac1e581750de5 0x11040b984cd09a6))) (q (q (w 0x1cdc24881790e6e 0x4f6382813d02f2 0x1cdc31b8b290e89 0x26fa154c19302f2) (w 0x2c3c14b439b87c2 0x104e25a8b488817 0x23b44e487e10806 0x12642e7843707c2)) (q (w 0x304063846a88c7 0x9bc5a7828b128a 0x1cbc338873d0202 0x102c172874508c6) (w 0x64c09e82a9034e 0x1c1409482810e86 0x36e392829701b6 0x1c42094c1a7001d))))) (q (q (q (q (w 0x1c3429184d915d6 0x4a4388413d8a1e 0x1c92094c523027a 0x1e1438b413d81e6) (w 0xa5e09e8193017e 0x176414b84391409 0xff2154c72507c2 0x4e40b984c9077a)) (q (w 0xbc55a840708da 0x17641f084390812 0xaa439b8725052e 0xe8c22e836487fb) (w 0xea419385970856 0xd541a882430e82 0x64c38881d91196 0xc4c44a89d3080e))) (q (q (w 0x10240178ab509c6 0xa5c2ec83e10872 0x14c15487370e4a 0x240c379440b87fa) (w 0x1024189840b00ee 0xa5c2ec83e10872 0x14c15487370e4a 0xe745a442a987fa)) (q (w 0xff649b842f08ba 0x2ad4154870d0bc6 0x10e42048407005e 0x1c942ec83e101b6) (w 0xf841fe42a9852e 0x11845a443fd8bc6 0xff405b85c908be 0x1c3422481290bc6)))) (q (q (q (w 0x137401785d907c2 0xff63fa8740816f 0xf84204802f11d9 0x102e39285d9052e) (w 0x10aa217c63f0b25 0x10ba1cfc39f0746 0x130a22fc6f3078e 0x81a231c34d1216)) (q (w 0xeec3a0842f073e 0x12e424c84630752 0x138c18989d30bce 0x36c44a80b708da) (w 0xf8420484070816 0x2de39285d9052e 0x101c05b84910e6d 0xa5c39285d907c2))) (q (q (w 0xe7e033891a816f 0xecc22980ab0f89 0x3c02b805f0756 0xcf41a8834d06ca) (w 0x178c2198327066e 0x2aaa204c02f0626 0x9bc3c287db0236 0x17c38881a50e2e)) (q (w 0x102e39e819300ce 0x1b343538543125d 0x30406382e90c96 0x1c42217c7850fb6) (w 0x10bc38b81a51236 0xd441d583b30662 0x1d1420588cb06aa 0x102439e83130326)))))))) (q (q (q (q (q (q (q (w 0x2dc21a8737063a 0x1c941f082a90e0a 0x6943ed87168813 0x49415581d50e22) (w 0x18c416d81791006 0xd4419384330b6a 0x138c18985d90326 0x2dc21a873707fe)) (q (w 0x1c941f082a90e0a 0x1e64219440b8812 0x16d45a4808d04ba 0xbec0d888a314aa) (w 0xb6c3b382b10e96 0x9bc3c287db0236 0x68438b85d907c2 0x102c0338711034a))) (q (q (w 0xffc27181930812 0x1cdc18989410de6 0xaa438280b7086a 0xa1c38b408d8e4a) (w 0x18842e4826d0522 0x131c12183a90b36 0xb6c0bc831107fa 0x182420942918326)) (q (w 0x17641f082910c62 0x10d439b82a90e0a 0x1c941ff84e309ba 0xa4605b8421093e) (w 0xd921d1c3a308bd 0xe8e1d184098966 0x179c1d1817907f9 0x127c189894109c6)))) (q (q (q (w 0x1c1404682910e6e 0xc7421a80db0552 0x1ee2046c0b70e4a 0x140c4138aa904fa) (w 0x2f213ec5e31162 0xd941f5814d0b82 0x68413e841f066e 0x112409485230e22)) (q (w 0xc741ff808d0e1a 0xa5c2ec83e109ba 0x23639280b701b6 0x152413e8337040d) (w 0x136457b87110422 0x1c3422481290a46 0x129c26141298bb2 0x1a643c786c30766))) (q (q (w 0x75458e821d03fa 0x264c38b414d80ce 0xe1c0a68711034a 0x1804301848906ca) (w 0x151c3a286150c36 0x11b420781930a76 0xa5c2ec88ff0252 0x2dc21a8737011a)) (q (w 0x1c9406d82a90e0a 0x15c01d8124829b 0x1e1406084ee840f 0x89c2b186d5040e) (w 0x10cc19384f909ea 0x5e4262849f11f6 0xf840c981a50e2e 0x1c42103c57508da))))) (q (q (q (q (w 0x135439e8207073e 0x5342728af70b6e 0x176447f81290326 0x10d439b808d052e) (w 0x36c1548705016e 0x176447f84970e4a 0x4a6392808d052e 0x4a40a6c6e50e81)) (q (w 0x176404688ff08da 0x1cdc1548705052e 0x23639280b7086a 0x10d439b82a90901) (w 0x1d02094c725016e 0xe7c38885330ffa 0x64c2f1873d0a1e 0x10d439b82a90e0a))) (q (q (w 0x138447f846d016e 0xa5c39285d9011a 0x2b45a242078252 0x292c1a881250036) (w 0x1c4419380671202 0x1d0424f85330866 0x13243fe84c50766 0xaa438283e10326)) (q (w 0x143c05b84350e6e 0x23427088ff08da 0x4a414b87250bb2 0x19c384421d840e) (w 0xff438883bb093e 0x143c29285290e82 0x9f410e873c84fb 0xf840468129040e)))) (q (q (q (w 0x10d439b82a90e0a 0x1c42046c725016e 0x6b40d3871715fe 0x4a604680f711da) (w 0x14a438b86e30a11 0x108c21280f7034a 0x1cf426c80b7011a 0x28840e442078252)) (q (w 0x8740bc827c843b 0x136439b870507c2 0x108c094873d040e 0x2dc21a808d084a) (w 0x21d2046c7250552 0x24ca05bc5e3066e 0x7fc18841298bba 0x15c4274207840a))) (q (q (w 0xa46170859084fb 0x186430b869914a1 0xabc3af832904ea 0x934183876111b6) (w 0x2c7409282450612 0x1d140c9852300ce 0x40406d87250262 0x27ca14bc08d0e5e)) (q (w 0x64c14b87111652 0x1cbc39281310e8a 0x2c7214bc0db011a 0x110c07542a98a46) (w 0xe241c5841481d7 0xfae59487168747 0x12241fec90d06c9 0x51c0ae440b892e)))))) (q (q (q (q (q (w 0x3c0c580e70816 0x1d04121802300d6 0x64c29181d904ae 0x102e03b871100a6) (w 0x4b43c881530179 0x166a05ec27b026a 0x1244271863f013a 0x2f44d78129112a)) (q (w 0x1d04205891d0bb2 0xf940ec824304ae 0x1ac388800f0a46 0x4c42f3819300ee) (w 0x8c02980e70e5e 0x95429181d8813b 0xfaa05ec0530e22 0x77c037800f0d8e))) (q (q (w 0x8c04e86f3017a 0x1cbc09887450326 0x4a60bf81be813b 0x1324263846d093e) (w 0x1dd41f54135877a 0x4d439b84430922 0xf9439781310e8a 0xad41f541358326)) (q (w 0x4d4007817f019e 0x1cbc09887450326 0x2da414640cf81ce 0x9c413982510492) (w 0x1c5c1728a170622 0x64c06780110346 0x4c414b87050e8a 0x36c392808d0e5e)))) (q (q (q (w 0xad43b78136819f 0x4c43a28b290e2e 0x1bcc0c58135834e 0x39c3978193019e) (w 0x23414b8705013a 0x4e2067c72501b6 0x54e07384430ede 0xcec0e387e90a0d)) (q (w 0x13745a485c90bca 0x205a0dfc5d907f6 0xd940418249878e 0x892128c3850a92) (w 0x14e20dfc5d9037e 0xd7c28680830492 0xbec4eb86f28107 0x12dc1b288250102))) (q (q (w 0x138413f85b90106 0x23c12881bf09b6 0x4e4007860f03ee 0x1dbc0a3814b0292) (w 0x83c39b8711051e 0xa4c0af80e7123a 0x39c3b78137123a 0x83414982f88107)) (q (w 0x20c0ae816505a2 0x20e073876f026e 0x22c49081550f05 0xef41dd86f30e82) (w 0x13142648365093e 0x20c23684970912 0x23e0a987370ede 0x7dc12181db0de5))))) (q (q (q (q (w 0xb6c10683110466 0x6fe0ae816505a2 0x1e3c05083b90de5 0x1c5a049c21b0126) (w 0x56c16d82eb054a 0x24c0d581f70292 0xd9425084a30752 0x13144d288f70992)) (q (w 0x6fc23684970912 0x9c09887450326 0x110c24889548127 0x5fc04780930e6e) (w 0x39c04e80cf0e22 0x4c414b87050bce 0x36c392808d0e5e 0xbe4149868c811f))) (q (q (w 0x5740b282d1041a 0x9c07381730e8a 0x2b3c250850a8127 0xea40e984c3174a) (w 0x1d0452980a104ae 0xe1c37989210116 0x23dc39b836502f6 0x11b424884970912)) (q (w 0x64c01180270126 0x4c43a2871102e6 0x22fc3f281708127 0x2484050809f072e) (w 0x1a04053409d8116 0x3c1ce839700a2 0x24740aa86570f06 0xd940458523013a)))) (q (q (q (w 0x1dbc24b84890de6 0x54c39b808302f6 0x1c440b985e70326 0x14639780930262) (w 0x34c1b88375003d 0xe1c33286a50ca2 0xd9448a86010982 0xa9430d8619107e)) (q (w 0x11b424b848911ee 0x1d140ec8309052e 0x1c94046872f0262 0x7e047819301b6) (w 0x51c3a78657035d 0xf9400f89af025a 0x1ac00785230156 0x14402980bd0de6))) (q (q (w 0x1c140c980e70126 0x1c94046872f052e 0x1c44047817301b6 0x5742fe8164803f) (w 0x5cc0c9813480a3 0x3ac39b408381ce 0x77c03b86f302f6 0x1c94047801f0106)) (q (w 0x1c14046872f01b6 0xda418d401f852e 0x23631d88b68107 0x289a047c3ad0d45) (w 0xc4c42f40938952 0x43d1850f013b 0x173426c89108143 0x33e21f8880817b))))))) (q (q (q (q (q (q (w 0x101a069c4b31691 0x1f8c3a240db8912 0xc8c01840eb85ca 0x4d607389fc825b) (w 0x54e0fe81fb0519 0x2e626c8adf0171 0x1b720aac4af15cd 0x25d40a08407004a)) (q (w 0x5760c68491026a 0x6ae23b890f0991 0x4e20dfc31d0919 0x24342b941d381c6) (w 0x83e21f8a6083bf 0x75a112c8ed126d 0xe84598424984aa 0x13ac1bf87cc84a3))) (q (q (w 0xb5a138c1a709ce 0x9d42c8427387da 0x34e25a80d284ff 0x93e290824f0b01) (w 0x1f3a14bc5cd1109 0x178c23042a585ae 0xbe62a48af685a3 0x15c325431b9692)) (q (w 0x69c112433b80be 0x10fc0878a2686eb 0x257c30d43978bc2 0xe8646f8946873b) (w 0x2e22168c52505a1 0x14a457543eb80d6 0x2d400743ed89b2 0xd4205ac9e51392)))) (q (q (q (w 0x292041c3530106 0xc8c47f43fb810a 0x2d4494440b8bb2 0x2d61f08437134e) (w 0x101a20fc11513ed 0x8f42b844218df2 0x1364294888e8847 0xa41c08324884b)) (q (w 0x1c3c15d87028703 0x117e0638a38885f 0x8c21c4c3890d61 0x1e12118c2cf0412) (w 0xb3e42a80c7002a 0x26f2230c5db12fd 0xdb43c7446380ce 0xc44186861b043e))) (q (q (w 0x2162235c9a511ee 0x772240c039006e 0x12262a38af7154e 0x26dc28281c31079) (w 0x176c0d2802d0b1a 0x123629682b509b2 0x1bea05cc5270171 0x169c1ad410d821a)) (q (w 0xabc01e82b0896f 0xc2c0ff8616807b 0xe342c341ff85ce 0x136e2e5876c8983) (w 0x2e2067c5e1019d 0x12cc1cb40b989e2 0x13760c48a2e872f 0x2742270c4951365))))) (q (q (q (q (w 0x18dc26f44ef8c6e 0x3d607a888289bf 0x20ea281c5cd132d 0x3c409645098b6a) (w 0x8d61948234825b 0x25721cfc51b073d 0x334477450d938e 0x9660e682588a73)) (q (w 0x1c522a4c5170e75 0x23a22b9c7030196 0x164e172831307e2 0x2474028820d02c9) (w 0xe1410a80508b5f 0x172608087c0842b 0x121624284ab1399 0x165c282822f0d9d))) (q (q (w 0xd6632583588a0b 0x280a2ebc2e71299 0x13642ed8143034a 0x4bc05087448bcb) (w 0x10540a489788bd3 0xbec0f3832908b6 0x21041a381930d1e 0x3dc1728b290b26)) (q (w 0x19240378689007a 0x33406287050306 0x9bc3a285e90196 0x428783d7025e) (w 0x73401984f10d52 0xfbc2f28717038a 0x9ac00480010a1e 0xf5c1ad426b8002)))) (q (q (q (w 0x324061835888b7 0x1fbc5cf8329068a 0xd1622d800107ae 0xd1e13782e5068d) (w 0x139c012858503d9 0x50c0d285e5091a 0xd3a0a1c4d90bb6 0xca41d1803d0c0e)) (q (w 0x192c3248bb70d12 0x164c06680c507e6 0x50c38b826f0142 0x1aa428783d707de) (w 0x4291871109e2 0x5c404a8a34869f 0xcfc0bf80510702 0x105407b8097093e))) (q (q (w 0xe1c194803d02fa 0x2edc34482fb0622 0x7e40fd846d0cee 0xfcc3258649068e) (w 0x334062819315b6 0x2ca41728593017e 0xad438b826f0142 0x12e43828711069e)) (q (w 0x9ac278850f07ae 0x4bc354834508b6 0x4291840f07de 0x25e15a8142812b) (w 0x1c3409780950e89 0x115430c40958002 0x18ec46440a18c02 0x49407e82c68287)))))) (q (q (q (q (q (w 0xecc35a417d824e 0x233c47e89a884d7 0xd740be805f00ae 0x11bc23b81790d4e) (w 0xb1c59f434588ea 0x5f402f80570caa 0xd1e5c5873082fb 0x27fa1a7c6391339)) (q (w 0x11a428240df81be 0x13642f181ad034a 0x176c2928af702ae 0xd6629889ea834b) (w 0x48a1d1c2b71421 0x2242064c05d0192 0x5521bcc4af06f2 0x61c010813f008a))) (q (q (w 0x11608787a9087a 0x55609781310e39 0x1a4a22dc4af09c1 0x8f42b744698676) (w 0x45419c8171074e 0xce615c85f6847b 0x10a21d3c4ab130d 0x2454b44298dee)) (q (w 0x404479448d86a2 0xcfe19f823889c3 0x141628c81b70ea9 0x29fa2b7c14b1419) (w 0x8e40e4835f0012 0x684028423989b2 0x8544c684e70702 0x17922c2c4d90b9a)))) (q (q (q (w 0x1202138c4d904e2 0x120c4d84481806a 0x614086448387c6 0x17962d88a6a821b) (w 0xfd41ec83db0425 0x95c54e43db87f2 0x17a624c890887eb 0xf06239847b0781)) (q (w 0x12841ae83b71519 0xd4a1dbcb510946 0x1b5434a833b16ae 0x21fa2f5c5630da6) (w 0x99450d45f782f2 0xd662e683588bfb 0x1a5a214c5b10851 0x2a1c56a46079332))) (q (q (w 0xeac26346098bbe 0xd742a18b1a8c1f 0x17640ab46218da2 0x195e291882a82af) (w 0x248a33bc5d31015 0x16cc318468181c6 0x11ae23584c88b67 0x13e2344c4bb09e5)) (q (w 0xf542d182b1125a 0xbfc327468d8b4e 0x93e29f824e8d47 0xebe1d784a30985) (w 0xfda354c2ff0a15 0x17c1aa46b18232 0x1b1e07e8abe8d6b 0x89415f807503a5))))) (q (q (q (q (w 0x49a0e9caf3021e 0xdbc40d446988d2 0x1b7607c89488dab 0x1b8626c852508c1) (w 0xa6225bc4b711c9 0x1b8e2ee88ad1486 0x4e409d8077057d 0x235417f8b6c8def)) (q (w 0x1a0c33f866501a2 0x182a332c0190336 0xb6c03d403f807e 0x49c05f88650136) (w 0x1ee12d817500c6 0x9fa04dc07d0145 0x3c43b140a384ee 0x12ae255856e84ff))) (q (q (w 0x2ba22b7c2e111d5 0x9bc3b382b10446 0x1cbc04a87248447 0x1ca404a871c8c17) (w 0x5560aa87288df3 0x24fc2b883a510cd 0x45c15e46fb83e6 0x16bc273470b912e)) (q (w 0x63424880e7042a 0x1b3c44482388b5f 0x149c26c85cd0bbe 0x592367c9dd0c76) (w 0xdfc05e82950526 0xa561c285570706 0x109428484891375 0x109624485028707)))) (q (q (q (w 0x2d02026c04d02e1 0x5243ac4503818e 0x10962e684248a13 0x1552319c2dd0c65) (w 0x21022aac06702f2 0x190414b470f8b26 0xd7c004833e8e2b 0x2f43e58211035e)) (q (w 0x13642e685df131a 0xc841b2433f8a4e 0x1d3e0f988888643 0x21dc280837f067d) (w 0xa8c007433f83e6 0x140615b805505ea 0x2dc21585c30439 0x1a6205bc337095a))) (q (q (w 0x8d4353421d85ce 0xcde060811b0676 0x9c23aec8a9001d 0x112c04b812f07de) (w 0x174439783ef0972 0x9c204bc52f056e 0x1e9c04b87370c76 0xfbc2ef85d1056e)) (q (w 0x25e397852f025e 0x9c62238ba10e09 0x21a4172859314b1 0x29e4097874505ca) (w 0x25c38b82710e6e 0x225a04bc52f0e5e 0x298444d42718576 0x4bc3a282e50b9a))))))))) (q (q (q (q (q (q (q (q (w 0x164e04b872f0e2e 0x25c2c985d10861 0x29b204bc5df0a5e 0x1ecc27382730eb2) (w 0x15a42c181f7107a 0x13642e885df08c2 0x60c14a898c84e7 0x22241a881f30626)) (q (w 0x190411c8521064e 0x177c05f82730e82 0x2e4033812f07de 0x1c142e88527139e) (w 0x25c38888970572 0x25c3888aa50e5e 0x225c15c87050e5e 0xa56425872e84e7))) (q (q (w 0xc4c17c8aa90171 0x177c1f982390863 0x1cbc09783d707de 0x129422985d1012e) (w 0x2a9416389d50d86 0xc9c293812f0e8a 0xcbc19480970e22 0xa5422584b90e5e)) (q (w 0x1d3413983ef022e 0x1c5214ac72f0202 0x4bc1eb83f30862 0x1f2a163c73714f2) (w 0x2e414b87b30b06 0xc4c1b084d90a4e 0x1cdc53c83f3058e 0xa5438284470572)))) (q (q (q (w 0x1744397812f07ae 0x1384382427384e6 0x1c4413987170e5e 0x29ec3a24295812e) (w 0x231419f4297825e 0x13642e684470d9e 0x85c0ad42c78a4e 0xb1c3c08736842f)) (q (w 0x4bc3a283d707de 0xa5413980970e5e 0xc944958a7e865f 0x1ddc3008968864b) (w 0x4bc3a283d70b52 0x13c4355836715de 0x9bc1ad894b14ae 0xf5c1398717065e))) (q (q (w 0x24192432f8e5e 0x1734197852710a6 0xfbc2ef84d90172 0x1cbc1398097025e) (w 0xcbc1638736865f 0x4bc04b8273052a 0xc9204bc3ef0e5e 0x139c189837f091a)) (q (w 0x19c4148193017a 0x73414083ef0bbe 0x149c26c85cd0c22 0x8e43a7855684e7) (w 0x2f4273837f0b06 0x277417282870326 0xfbc2ef8705087e 0x18440e6826f012e))))) (q (q (q (q (w 0x2e429384d90b9a 0x49c0b9815a852b 0x152c1f381f705ae 0xe041bf85691552) (w 0x2f4273802d0e82 0x9cc16d81930a42 0x32c03387531052 0x25c1f785df052a)) (q (w 0x2e429384d90b9a 0x7d42b6800a84e7 0x2602005c4d903e6 0x22242b881c906be) (w 0x18d421241c989b2 0x149c05c800b0392 0x172c04b83ef0bbe 0xa040e682730e8a))) (q (q (w 0x25c21d82708017 0x273a0e4c00b0e22 0xdd20fac5cb0c6e 0x63c2c2802d095e) (w 0x11b437985cd09b2 0x1d1417287bd10ca 0x10ec0e4870503ea 0x14bc140809707de)) (q (w 0x7262ba800b0e22 0x9c62ba864113b9 0x9c421f88390e09 0x72439b80970e8a) (w 0xa5620e84e684e7 0x172c10787050a5e 0x2c38884d9012e 0xb5e1dd857c858f)))) (q (q (q (w 0x156416b853b058d 0x9cc0e487370172 0x14bc26c82948393 0x1c4404b820f0e0a) (w 0x22ec2b842738016 0x3dc1c3849f0846 0x5e44d48345098e 0x72412d86f30aea)) (q (w 0x1b9406589910776 0x83c2e58270858f 0x12e41638705087e 0x83e0058711012e) (w 0x9cc2ab84af15e1 0x173405c818f0df6 0x83c39b843b03ea 0x14bc04b825b0de6))) (q (q (w 0x90c2ba800b0e22 0x172c1c141c98392 0xfbc41c87451086 0x2c38881c90e82) (w 0x1c1415d8a6e83eb 0x2c388809703ea 0x7d61ac87368017 0x25c0e487410016)) (q (w 0x7262e883a28017 0x63c4c683810149 0x8fc1d4853b0de6 0x22242bf85791412) (w 0x8e405b85591492 0xfbc2ef85270172 0x724388852104ae 0x174421d89270e82)))))) (q (q (q (q (q (w 0x2e0c04b800b0e2e 0x25a052c0970876 0x2de005871714e2 0x83e39b8ac30e81) (w 0xbe409380bf0a11 0x7dc13c87b906ca 0x11841688569107a 0x17442ef8179041e)) (q (w 0x2e429384d900ce 0x1c5c04b80b70e0a 0x83e05287370016 0x25c32083ed0a01) (w 0x177c00587170f4e 0x29410787110a5e 0x7ac02981268473 0x141c14e8589017e))) (q (q (w 0x714575833d0b8a 0x7ae1518791001e 0x1cd419e88d3001d 0x20f41758827124a) (w 0x174404b81eb05e2 0xadc05b870502f2 0x2c38b87a70472 0x83c388852f0bbe)) (q (w 0xa82005c0a50e6e 0x4f204bc27b01c2 0x73438540a58016 0x4f60738704816f) (w 0x2c39280a5016e 0x72441b8716814b 0x1cbc50f80b4816f 0x1d1442181450776)))) (q (q (q (w 0x1c5c3828179016e 0x14bc0e4887b139e 0x2fc20080a50e22 0x2c39285cf0bbe) (w 0x22a40f340a58e6e 0x2aa418f800f038a 0x19c42e486410b12 0xf542e183e507c6)) (q (w 0x7c20381c9139e 0x294494872f0b9e 0x177c297887b0e0a 0x49205bc00b0e4a) (w 0x1fe40f6814580a6 0xa04338874505ca 0x1c14080873702f2 0x7ae012875c838b))) (q (q (w 0x7a40f68209104d 0xa6413c827b03d6 0x71438b88af053e 0x21ec2e7801f0bde) (w 0x2c39285df0a5e 0x5e417287f8838b 0x6c40a281e6841f 0x9bc3a2820f0562)) (q (w 0x7143d387170ce2 0x1c140bc8101016e 0x177c388852f10f6 0x294494872f003e) (w 0x2de39b800b0e4a 0x1c1403381790c59 0xd9c55487c0828b 0x9343a0878f0a56))))) (q (q (q (q (w 0xbf418885df04ae 0x8d418689a105fe 0x7ac09c41c585ca 0x1bcc3a081850a56) (w 0x71407b82330fee 0x2c39284450bbe 0x1a044b241c585ca 0x22c4cf420f8272)) (q (w 0xc7c014836500a2 0x83c3b7812b135a 0x7140b9817b0de6 0xf5438b87450c12) (w 0x101c1f183e50b86 0x1cbc05b8145088a 0x173c05287371252 0x21e2014c00b0e4a))) (q (q (w 0x15b41d2869b04d2 0x211c5a481eb1386 0x103442185270172 0xf8c014861109b6) (w 0x111420385c307ca 0x173c00f85df028a 0x294494872f0626 0x73439b800b0e4a)) (q (w 0x17942034029816e 0x1462e784450572 0x24a4397801f028a 0x281a095c00b0e4a) (w 0x4ac01441458942 0xa639b80a5016e 0xf2c26989e70995 0xc4419386f302e6)))) (q (q (q (w 0x19c16d835110ca 0xf8c2f287050542 0x101c02885c70b86 0x95c290801f0bbe) (w 0x249c3a081c90e22 0x2c39285cf0882 0x1c94014831301e6 0x16bc15e40518016)) (q (w 0x149c44b87d5014b 0x249c2ef81cd09b2 0x1c942e780290882 0x1d1205bc0510016) (w 0x1c4429787d5173a 0x1c942ef80bf016e 0x1c5c13780290016 0x12c42b840b780a2))) (q (q (w 0xf2c0c484cb1516 0x4ac43286f28257 0x7ac38281010f82 0x1d042ef852f10f6) (w 0x170c1ea89290e5e 0xb9420383e307ca 0x13bc3a280510e2e 0xa42208927016e)) (q (w 0x4ae00587250b9e 0x4ac29380a5112d 0x2dc20384ef0b86 0xa4220892700a2) (w 0xa600587250b9e 0x2c39284910c81 0x136429384e70c46 0x2c39285cf003e))))))) (q (q (q (q (q (q (w 0x160c27340518052 0x173c00f84d90172 0x2764295800b0e4a 0x1c9401483ff0b9e) (w 0xffc4ee80510016 0xa600587250052 0x173c1f084370805 0x7c01480bc80a3)) (q (w 0xbf407f400b8016 0x29644f813a8053 0x21a205bc25b1459 0x2e623b82e50e1e) (w 0xabc156803b000d 0xbfc3db400784de 0xabc05182b2817b 0x3fe2e883388147))) (q (q (w 0xa42095c2e5039d 0xf8c06d41c585d2 0x7260c283ea81b7 0x9bc0e788e50f8d) (w 0x25c44b180a4839f 0x14fc5de40a5830a 0x2a920f5c2af0146 0xac40d986930d66)) (q (w 0x185a11cc26f0202 0x8e211fc2e90cc6 0x1a4a11cc26f1026 0x9bc40988330d66) (w 0x9a615b871684b7 0x10b2138c49101bd 0x115a089c3e90226 0xbf43514273836e)))) (q (q (q (w 0xf9c259814e8523 0xa8e29e8586829f 0x194415bc6830cf1 0xb1e24b80508573) (w 0x13f216bc0d30169 0x6f4303431f8646 0x28425243258376 0xce64598716865f)) (q (w 0x183a079c0f30e2d 0xc74202433f8946 0x39438b4345892e 0xd86172886881cb) (w 0x186a1bac0850601 0x61449143838a7a 0x9ee13d87168747 0xcde09083370249))) (q (q (w 0x231a1d2c4710989 0x176418d43d58b5a 0x1f5c0fd86668637 0x81e17182070622) (w 0xf8e36a83b506a9 0x1c5a178c2f10e2d 0xa6c38b419f833e 0xa7e14f87168537)) (q (w 0x1c5a14ec29d0e2d 0xa8438b40ed81da 0xa6614c87168543 0x1c5a1f5c5db0e2d) (w 0x36438b40ef81de 0x386070871681b3 0x1c5a074c0e90e2d 0xad438b43ed8bba))))) (q (q (q (q (w 0x68e0d18716856b 0x1c5a147c28f0e2d 0xbac38b427984f2 0x6a60d4871685d7) (w 0xaf20d6c1ad0e2d 0xa0416042bd8502 0xafe14082be8583 0x1c5a0d7c281035d)) (q (w 0xbd438b42938526 0xfce3ba871685eb 0x1c5a1ffc7950e2d 0x8dc38b4401907a) (w 0x100e4558716846f 0x1c5a179c2f30e2d 0x22b438b42ed85da 0x108e4578716883b))) (q (q (w 0x1c5a212c8e30e2d 0x1b7c38b443191a6 0x1236484871688af 0x1c5a24bc8450e2d) (w 0x26c438b40dd81ba 0x136e53987168967 0x1c5a270c7930e2d 0x28dc38b4501947e)) (q (w 0x149e4b187168a13 0x8b2295c9830e2d 0x1bd438b422d8502 0x156651187168a5f) (w 0x1c5a2b6c58d0e2d 0x1e4438b45719132 0x15f64c287168af3 0x1c5a02ac0550e2d)))) (q (q (q (w 0xa0433840f581ea 0x33e06787168b0b 0x15ca2c4c5d50e2d 0x118438b45738502) (w 0x856140821488c3 0x1c5a241c4830e2d 0x17a438b41a5834a 0x164e2f287168b1b)) (q (w 0x1bda0e9c28103a5 0x1b8c38b42818502 0x25e04b87168b53 0x1c5a2d6c6e10e2d) (w 0x29438b40ff81fe 0x16be4708716814b 0x1726390800b0e39 0x1ffa2e8c0e30061))) (q (q (w 0x4bc39445d5818e 0xbac15045c98b92 0x176423245db84f2 0x13aa232c43507c2) (w 0x110c0ae45dd8846 0x87616f821c82bb 0x177e2c884670ca1 0x67629f8b190339)) (q (w 0xd3a2f2c4790705 0x4bc3a2434f8a8e 0x2c25781d28bd3 0x18ec26d41d3887a) (w 0x17be0c8852689b7 0x181e2d585bb053d 0x3fa304c3730a85 0x183e549886f0c0e)))))) (q (q (q (q (q (w 0x1982311c4771325 0x1c3ed862d8522 0x8ac3e14661819a 0x91c2bf822b844e) (w 0x9ec14146638a3e 0x199e07281408507 0x18260f7860916a5 0x1052123c2470cb1)) (q (w 0x128c2ad83330eca 0x10562d584288667 0x10a61f084351541 0xa8232ac0390ca9) (w 0xc4c27e46598352 0xc9c2d5805306a2 0xb7454244fd8272 0x1ee1df807a8b57))) (q (q (w 0x1eb2338c6a50fd9 0x27617280cb013a 0x1a0603e80ef02c9 0x26940be838b0c41) (w 0x44409b417d84d6 0x32c003413780d6 0x1a6e23a84268d07 0xee3e1803b0ecd)) (q (w 0xd841378a630cc1 0xdf410b46a385ca 0xbd454d42178702 0xfe41b4888c86fb) (w 0x1ace3d782a08d57 0x1a2047c3bb011d 0x1a9c32d8b5b10c2 0xe4062894b0c92)))) (q (q (q (w 0x23644658475069a 0x148c23340398776 0xf1625883c488cf 0xbf4258c5df0d2d) (w 0x4c430545df85fe 0x1cc036800e8cb7 0x95c04f86cf8e22 0x190c295409f8486)) (q (w 0x1952295c0f31186 0x19561aa834d0026 0x191607c80fd0c89 0x204457d80370079) (w 0x19e433d86870c8a 0x1c94097872e806f 0x19e605c8724807b 0x258210bc21702c9))) (q (q (w 0x17fa190c3650642 0x27cc38845ff87ce 0x7b60f687108d0f 0x1b5606c827b053d) (w 0x131235ec3bb0d79 0x17a236fc26b084e 0x187c38846e1949e 0x504011800e8c3f)) (q (w 0x147c000402392ea 0x144628880008dc7 0x1bd63a1870d0001 0x32037c06f0e21) (w 0x3621f800b0216 0x572085c51b162d 0x14d4388415d81ce 0x7a60f487108a6b))))) (q (q (q (q (w 0x2df2204c4b50811 0x1d9c01d86f78032 0x1c2e1ea86308df7 0x1e003803b07b5) (w 0xf6e42082db0d65 0x25a1a5c34b098d 0x18340a7409787da 0x183625a89e2829f)) (q (w 0x262a2e4c1550b91 0xd7c18d470f8316 0xd7e1f685ae8637 0xf12038c0710ba1) (w 0x174c24443c58312 0x91e28a82468913 0xf022d7c3eb0bb9 0x62c10743c188ee))) (q (q (w 0x246048823c8ba3 0x1c4211ec2bb0e21 0x98c38842bb8a6e 0x67e0cf871084c7) (w 0x1c42299c5330e21 0x14b438845298a52 0x99e13387108a5b 0x1c4212fc25f0e21)) (q (w 0x1dc388425d84ba 0x1d603a871080ef 0x1c42039c0730e21 0x68c388406d80da) (w 0x7060e087108347 0x1c420e1c1c30e21 0x69c38841a18342 0x7860f08710834f)))) (q (q (q (w 0x1c4215ac2b50e21 0x794388426984d2 0x78e0f1871083cb 0x6ba0f3c1e70e21) (w 0x73416141af839a 0x1e60e680788587 0xafa15ec1cd0579 0x15d412c41cd839a)) (q (w 0xfac34384ea84b3 0x13ac10881ae857f 0x17e229bc5cd0f66 0x17342f0843f047a) (w 0x14de06785370bbb 0x8f415d84471381 0x11e42a0861a8e23 0xe2c050846a8a83))) (q (q (w 0xa82235c4c50992 0x1144216471587da 0x165e2998596885b 0x98e131825f03ed) (w 0x41c33d80030335 0xb7417186530c9e 0x6f4144828b089a 0x9bc1568683055e)) (q (w 0x20e35080828007 0x1722013c027035d 0x41e20785850262 0x17720cdc2db0531) (w 0x14f4338428b8a6a 0x100e19184028b0b 0x14a426c81a710b9 0x102418e82c6834f)))))))) (q (q (q (q (q (q (q (w 0x102625a8a00858f 0x5c6215825102e1 0x3fc076860f0bf5 0x68c14c40ff90de) (w 0x189c1f9442b81d2 0x1726343829e87e7 0x1de44b382bd0575 0xad413d85c88bbb)) (q (w 0x72c0f445c987da 0x14d42fa41cb83da 0xdae1b58ab68bf7 0x6dc41b8813148d) (w 0x1e12307c5e904de 0x2a1200dc01d0036 0xe3c20b401d85c2 0x1edc2bb44198832))) (q (q (w 0x1b540074627849e 0x786037807503c2 0x93448a81f11685 0xb7c1738590849b) (w 0x19c61b98ad28ca7 0x7b238bc06d1279 0x70402181f7033e 0x67e00f81dc8087)) (q (w 0x228239ac5bd13d9 0x2a623a6c52d0386 0x98c27289ed142a 0x1e2c4dd82d30b7a) (w 0xb4e29985d30a8e 0x1d3e03282551539 0x6923acc02f035d 0x10c0f241a58a8e)))) (q (q (q (w 0xe9c44983648087 0x1b5a1bcc43506f2 0x1d1c2d383dd0baa 0x1d761d38b8e8daf) (w 0x1d7e0d0854b02ad 0x174c2a981a109cd 0x154e03a800e8343 0x8440f6476180de)) (q (w 0x194435642118416 0xe61f880388d5b 0x2dc2001c2fb0005 0x11dc351476383fa) (w 0xf6404783548d47 0x1e141fc83f7002a 0x1ab2047c0cd0036 0x68c15040cd91ae))) (q (q (w 0xabc06e800f04da 0x45621880f7022a 0x68e172847708d5 0x25141eccb1f0db9) (w 0xb6c05f821688d7 0xc4c1c08a5907f2 0x81c316421788ee 0x154c0f646ad900e)) (q (w 0x15642ed825f0086 0xfac36a853301ca 0x2ca22a9c687056a 0x21c1b246ad8d5a) (w 0xf2c1fd80a70102 0xfee0458364810f 0x232c00a80130f09 0x94c59a40138036))))) (q (q (q (q (w 0x200c597883305fa 0x5e4167834304de 0x81c25e8a628ecb 0x641378665007e) (w 0x1aca103c8371652 0x13a427383130b8a 0xe0c35344e987d6 0x199a1c1cbb71226)) (q (w 0xc4c1ce4667831a 0xdec1e8439d9082 0x1fc05481630432 0x50408487608153) (w 0x282c14c41098276 0x139c275802d06fe 0x1364294868707d6 0x8661f5881e82c7))) (q (q (w 0xa6a1bdc4d90d0e 0x14a41bd43d184f2 0x1bec148865e86f7 0x192a068c01901a2) (w 0x7da002c68b000a 0xdfc50540a98152 0x1a2e0c589388cbf 0x13fc47980f90b21)) (q (w 0xd8c07c81c48d67 0x233c5da41c591e6 0x2c6a0e2c8f3038a 0xa821b1c91712da) (w 0x277a3b4c0ef117a 0x19623b6c00f08a2 0xb2178c3eb05e2 0x26644804659883a)))) (q (q (q (w 0x43c1d14775920a 0x194c12684fe8747 0x23e43ba80c315c2 0x2ea433540c39202) (w 0xd4c1c88a128ca7 0x28f2335c067075a 0x241c322811b0cf6 0x15ee2bd86268c8b)) (q (w 0x29f430d836b082d 0x14fc2cf8601174a 0xdae12b82e7102a 0xcba29fc2ab16b9) (w 0x2ea4559432f96fe 0x19c468405d80ba 0x1644551832f060a 0x7c435f82fd04ae))) (q (q (w 0x1942197c10106d6 0xcbc55c81d70902 0x174080836b03e2 0x174051851f04ae) (w 0x40428f825706d6 0x204c1b88ad280bb 0xb94137862314b2 0xa461488ac683af)) (q (w 0x11dc52c869f0c35 0x9dc05682b0865f 0x185c23d8ad2815b 0x9bc40942778c32) (w 0x13241d586208563 0x1b2c19783090356 0x11dc47b864f0d32 0x266407c89a88357)))))) (q (q (q (q (q (w 0x9140d5436b8ca2 0x96a0d5c47711ea 0x96e17f82fd05ca 0x51435284a30761) (w 0xbfc0f886930a7e 0x8cc4eb83b905be 0xdc60bd87df04aa 0x26a21d8c6fb1651)) (q (w 0x5e4137894507b2 0x250c189848c8773 0x2a3c2368471084e 0xec61d8883687b3) (w 0xb3c41982dd0771 0x7ec0f843b982f2 0x1a1c29981e68903 0x9440268340891b))) (q (q (w 0x201c08c8766809b 0x16461c383648a7f 0x2d4a310c8cf1021 0xc7a0f7c1ef1042) (w 0x96c095431f8bb2 0x19c592890084b7 0x189e161857c8c47 0x62c50c464f8bce)) (q (w 0x10e407689d28cf7 0x1d121f6c3ed07c2 0x68c392469f8fc2 0x1a6c39241a38d3e) (w 0x132422a8387081e 0xd943a083bb0fea 0x1f841b241a38346 0x1b443428b768d37)))) (q (q (q (w 0xfc42bb8b550a8a 0x109c4a183930632 0x11dc2378367081e 0x1c943fa83bb0992) (w 0x23ea0d1c7410346 0xbe4272873d09aa 0xc4c2a685330ba6 0x1f841c3894306ca)) (q (w 0x115423b8745084e 0xd9e135840f0992 0x1b7c045845306c9 0x62c133867b014e) (w 0xeac25d86f300ee 0x103c1b383a9077a 0x29c045869a86cf 0x1dc0c582670cf6))) (q (q (w 0xeac1e086f30e8a 0x131c26283a9077a 0x15d4392870506ce 0xfec05343678346) (w 0xd9443f869e8783 0xd2a1fdc3870756 0x227423783f7084e 0x60450c83fb111a)) (q (w 0x32c20786f304ce 0x18c02f805304d6 0xd2e065812700ae 0xf060c08a190781) (w 0x68c1b3834b0e49 0x1f6c10186608347 0x1c18383050b02 0x12fc25e840f08b2))))) (q (q (q (q (w 0x1b0c32a83f88407 0x80c21384a7062a 0x12f44ad84bf081e 0x94c330849c8407) (w 0x103c1018b7f0612 0xd92101c741097a 0x1d1417d87e11402 0x43c20786a3000e)) (q (w 0x2e43a240078e0a 0xe1c1b287e10a66 0x1dc133867b000e 0x12f424f817b0de6) (w 0xf02003c7050406 0x80e1338a190822 0xb6c18487d30c5d 0xd2c01c88328697))) (q (q (w 0xeec00984c308da 0x1f8410187410c86 0x1bcc03b86a30e8a 0x12e420785e702f6) (w 0x68c003870502e6 0x5b40a38760800f 0xfe400d86488027 0xec11d86830cd2)) (q (w 0x1a00dc95b04de 0x1e39281a302f2 0x151c0d0874d14a9 0x13643a284890ba6) (w 0x1c3422486a30bc6 0x1e003850f081e 0xb3c07e836b056d 0x1c06581791352)))) (q (q (q (w 0x8a43c740078e4a 0xb8c1a98459071e 0x9ac04c828505ba 0x27c403283bd10c2) (w 0x5ec12a823313ae 0x276c013870a8073 0x18c40b285bd0702 0xf340e440278ba6)) (q (w 0x1640dc81d48077 0x3140ca84b08133 0x2ccc41987db05fa 0x198c29d862f05b6) (w 0x1d141dd82570b02 0x11dc23685610e82 0x5b625c85e70c86 0x291458383810075))) (q (q (w 0x64c013863107aa 0x151c419878505b6 0x1e2400740278ba6 0x2c3409b82fb0112) (w 0x1c3c20780bf0d06 0x1bcc013803b821e 0x1d14382803902fe 0x7342aa847708da)) (q (w 0x9e003816d0bce 0x2e942ef82050e25 0x6c3a083bb04ae 0x15544ad8561081e) (w 0x2eb418184b08073 0x4de17e82ff1066 0xec24d840906c9 0x75c3a287e1026e))))))) (q (q (q (w 0xbec17f82fd021e 0x1c14379817f0036 0x15544ad8561081e 0x15d42f381cd106a) (w 0x6e00380270072 0x48412580f908d1 0xb8c39e89ab15ba 0x5e413782890b56)) (q (w 0x2a2013c0cb0016 0x1b3c04f802b0112 0x1c5c0a38149001e 0x204121816502c2) (w 0xe1c1c9836515ba 0x1f840c08857084e 0xa2416d861d0dde 0x32c13784b9081e))) (q (q (w 0x11b42378475004e 0x233c0088ae68057 0x1c5c349812101ee 0xbf417f824304a6) (w 0x1bbc040818115ba 0xe1c1c9877d06ca 0x193424f84270fc2 0x5e401384510056)) (w 0x12e420781170196 0xeec23a846f07de 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,472924228020093157499228979224),(2,14647174209518815985668),(3,7933054781343073214504),(5,2040039),(6,136903627317395),(8,2821370974411804484007130014746994926722285593),(9,67102393472019991912063016),(13,64987584768766307017072693),(14,68723436593172),(15,1351764),(16,7969822190145161576581),(17,65288783404191010264350866),(20,8389091360),(22,9003056067342853505173),(24,7231862348606625349765),(27,30830744585383845304672260),(30,16980295892),(31,28412966872742469168177156),(32,999917878961578119),(33,574460400068223070638363279400),(34,1013428127484280985),(38,8486502186286723874976),(39,9076870068535266394247),(40,1121517267924459716),(42,139100570148916),(46,37783396483982539710865433),(54,79723788034088),(55,84121834545192),(56,882795697186939013),(57,79723788017704),(58,84121834528808),(59,84122371432488),(60,684622468900487209),(61,990879886535237649),(65,15053011584692426702852),(67,68010120926460533521055879),(70,1121528813467664568),(71,4575301494218170998789),(72,594280740282933130139152941191),(73,9076811514592278274198),(74,123703179010133),(75,959370085729984564),(76,468430988847120391),(77,7674638247921714266245),(78,1044903838731378713),(80,68725852823612),(81,279247368904425476),(82,7969822186296535294004),(86,2550308883),(87,468421095188398085),(88,155037179535383),(89,130304812490874),(90,1121518367771648213),(91,62128917020689),(92,1044903839536947253),(94,4095636594410694066220),(97,4612154439520630341657),(100,382828509992763397),(102,34154442039086788284301316),(103,1121523864993734708),(104,25389397764957752061501458),(105,122609976647877),(106,3099287203109908037636),(108,84122639949876),(109,1098998720098902164),(110,10000318516),(111,1098999269854716051),(112,117107988783156),(114,10268876852),(116,84122639835188),(117,7969952822022145286197),(118,117108257234996),(119,10000310324),(121,14295408692),(122,1044952223887433780),(125,56630687506451),(127,77380440032882045167542324),(131,9334737114967692730421),(132,7969822190145161560104),(133,56631157776425),(134,828746454008995975),(137,1108007568621101203),(138,73752407943203821998997544),(148,122060555886739),(149,68723637919785),(150,959356890315292805),(151,16979255381),(152,139102516093015),(153,140754468741294),(154,123709353918617),(158,14295408664),(161,75264524615085071063580817),(162,53332421566486),(166,131947905646617),(167,120960977658043),(169,29140346839060),(170,1139537163924217958),(171,1085497268072259748),(174,1099002018432221337),(177,76171182113325093094850600),(179,8301732974134400450693),(180,7010614031154278482062),(183,972878684850651145),(184,69521425955105634350530710),(190,2535578528345215149581646514356249),(205,828752501322260532),(206,309519165997400627436425879556),(207,139104396042324),(210,76473450493252542641373236),(211,127007888285736),(212,11611185204),(213,4612190474917672001577),(214,11074052148),(215,774709854475821097),(223,1013428677710028948),(224,96218475716648),(225,127005338427432),(226,2535581000597261729761314337923076),(229,70126183868674899044253736),(230,136351857418281),(231,26296350424622001954111492),(233,8523409190178209865781),(237,6494042131851214160008),(238,139104396042404),(239,596759340739570269703627743372),(240,73753072007977181578166312),(241,6789194543930004275240),(242,8560118009300832780328),(243,8560081975006121230376),(244,8560118003803140194344),(245,37783101241483073398423556),(246,8560118009300698333224),(247,37783064338996525166714933),(248,27112497196),(250,136905372655712),(255,68727664525357),(259,37782510923166811989278744),(263,65287897906426778783727761),(264,8744801627218558124072),(265,3320796782121629925382),(266,76171182140351087295758389),(267,623989487468036862131703652437),(268,70126036204628873390497844),(270,224858516987950),(273,31131979916104222539661316),(274,1040453574210543748),(277,7449518127),(278,8264825944947502260245),(280,12819341489),(281,53330340814865),(282,53332153065494),(283,9187586561774139416628),(284,4612077863484363448345),(286,136901614051368),(287,563017027187785773),(291,508963388110790697),(292,468396903785177096),(294,222104637480998),(295,563012081197359145),(296,15436669071),(300,9150684000998402629649),(301,68723033841689),(302,97318524297256),(303,132503030849576),(304,218258896773124),(305,132503634845736),(307,132503030603816),(308,136901613223976),(309,53332018831392),(312,1099002018633785491),(313,62129319518244),(315,309521886191296826383117172780),(316,12550823988),(317,12013690932),(318,2147688455),(319,14295408774),(320,614083547383455043128749334581),(321,959349193935314996),(325,136903627317288),(327,101716839407668),(328,283755366779756548),(329,103916265316404),(330,73753182904654534634020889),(331,53332153114644),(332,846777896022474804),(333,9002857885867223318580),(334,9002857885867223187508),(335,9002839868169239298100),(336,9002857882567748780084),(337,802222928558244485494326558790),(338,76171403532808471092543643),(340,544961945942655001),(344,68723033874473),(346,101715093651496),(348,25691629201840413373153284),(349,136905372803112),(350,101715026550825),(351,1044959371517657128),(352,136351858229301),(353,136351858229289),(355,136904164696277),(356,30829748429675369062522886),(357,468425493705162760),(359,29139205824517),(360,132506655056079),(361,77380587593328784234414120),(362,68010194893611054185111712),(363,1121517267924459717),(364,83018967040070),(373,12685107252),(374,139100905914420),(375,1139547611097399511),(376,97868145918004),(377,9445872477611964604468),(378,16980090932),(379,222108932603936),(380,1099010815733375172),(384,999896434793955470),(395,468430992538525721),(397,1085494518420775117),(399,972895731307413637),(400,8892375598502147031173),(402,31132976062802202133209109),(407,110016861775406172570353708),(409,4169432591650964299855),(410,56630687506439),(411,240187571662380874023208951830),(412,123709488275508),(413,218254735982601),(415,53332153065504),(417,7583686688),(418,118761551667348),(419,8486511133005321674777),(420,436899747228983321),(423,1139543211977121980),(427,1315075283132653589),(428,136905372737751),(429,5839142919),(430,224306412503116),(431,990910679573217332),(432,68725651185684),(433,9003029011654389751893),(437,14942299595599513698308),(440,4612154446120787189777),(442,8191151593832083234951),(444,9445818456958974992544),(445,8522958762590473715752),(446,1139547611097366580),(448,14228693133),(449,14610384318459498053692),(450,138554573168781),(452,468430991934496847),(458,119860794851527),(459,136903896260761),(460,1842001386330562566),(461,1121514519011033236),(462,8560027909265772159036),(463,56627600588825),(464,468430992672440327),(465,7969961797884983779461),(466,563003286044237856),(467,9445746396066469290144),(471,508960090381541455),(472,562996137070862360),(475,15053106176229332672544),(476,463924091490082836),(481,999919524068376718),(482,1153045214430617745),(485,123709689569425),(488,9002857887516893413428),(492,35727322849481637361841407990197288992),(493,604168542421333481862440976436),(497,4612235519711314026504),(501,2007092),(502,968391031631585332),(505,636377652720728908618011975732),(506,544997684231348232),(510,72845824331028636885983372),(511,1153060609606778932),(512,12685000756),(513,968391028141760564),(514,990910679573102740),(517,990910129816895621),(518,77380587629354832205881492),(520,1085487370991141009),(521,1004422578101199045),(522,9039940546092263465166),(524,47834259382294),(526,1022420481855488052),(527,9076798001593970188423),(528,604181237950603191449312477208),(529,1022418281489924148),(530,1139529467276443700),(531,427891448395448396),(532,123709488275604),(533,6936804518167793008680),(534,5030646715912979893412611723821206),(535,9298280511169976664088),(536,14429610036),(550,222105442885678),(555,66498890031595289398247476),(556,52232909922324),(557,1139543211977138321),(559,1769943792292634630),(560,1085495068713132084),(561,544974042382540825),(562,8302025744948517314766),(563,544961945942671367),(565,2089231806240791086208596215758852),(575,4169459613796068098093),(576,222105577070629),(577,1013430326977044532),(578,140752589643984),(579,463918594938707993),(580,1139543212379840724),(581,140754468700334),(582,8892123368331013423144),(583,563012082338611285),(587,77380587498732847335899188),(590,414377898989232148),(597,137454054760658),(601,8302025742199402209332),(603,5838807047),(608,97927087034389872708780102),(619,76473708756679523212951740),(621,9187564039927040778292),(622,1013423728363749521),(623,1139547610023633084),(624,990910129816936500),(628,71335183493280218613456948),(631,1139547610023633044),(633,257520848127757985293758201926),(638,41044295902712265871849414202097827944),(639,468400752277372953),(640,139104395993140),(641,27203708975707365537128454),(642,544992184458616854),(643,1071984270166769830),(644,9187523500929902125108),(645,37783101318059662709833774),(646,4990042280206309504203040901742740),(648,544997684231725141),(659,65288783381669163299807284),(660,15638257704),(661,9335169525960446484532),(662,132506789404712),(663,1112492474402766900),(665,16175145000),(666,16712015912),(667,75264192578192593797718148),(668,46734747541509),(671,562984041838747669),(672,563003284903133229),(676,1135033558257049705),(679,9445872510601608790190),(681,132501419229224),(684,828757999954894900),(688,46732801286149),(694,9113736524086650372148),(695,68725651234869),(696,1139511871801598004),(697,9297843628468399939605),(700,1098981675520647220),(701,20771479613851007473328132984813199368),(702,139102516609076),(706,309519165997544756919092510764),(707,11953958580309893677126),(708,9482766002593492795444),(709,508963939007643716),(710,1139528917520515124),(711,468430991934169110),(712,14631403599),(713,950360687451996212),(715,8892402629995650220072),(724,70125704383946569150660660),(725,3959857172),(726,132506654711860),(727,8560172056894273388596),(729,9335178530961013309619),(740,7859002107516982558760),(744,7969682573058819375249),(746,238718270792998917),(747,68722496839697),(749,1098981124422664244),(750,76473745654660274538610741),(754,563012082338471996),(756,8322211925),(757,2271904729733100517136002940346386),(759,68010047175509187411091508),(763,563003285440167961),(765,9445854497302811967528),(766,132503634845841),(767,74357940935341591244456059),(770,468418346409451527),(771,1112490274037334068),(772,13429792697192867651637),(773,123709421158521),(774,118761685901447),(775,31133049971380634846806020),(783,1121531561642491944),(784,1787958191674564612),(785,3837161484502868164633),(787,9335169511112810332201),(788,84122438606985),(790,283750968464809988),(793,46733204037657),(802,31433989956032501456756757),(803,1121523864994226360),(805,218254266122244),(807,9335011851588667342889),(808,222652312633348),(809,3837337145229770563589),(811,544979540074897433),(812,604184864691069487791777947700),(813,1139534415145148503),(814,3350793),(815,1135039063399112893),(818,26297235827802944074612757),(819,8302007711854148780084),(821,508963937799446553),(822,1153060608666992819),(823,3186971),(824,4132561616001506328620),(825,31435871731116693440888848),(826,56630687973383),(827,1139548159443697837),(828,1044951670171902005),(829,8892253978218906919048),(830,4058752127208035762239),(831,3252517),(832,8117414157132810461236),(833,387356301359226901),(835,11073388584),(836,257520848127785008541058302022),(837,8117490733720175542417),(838,74357129228999522687541286),(839,309513120224451282288920018948),(840,213861052039244),(841,217707194990636),(842,216060075294796),(843,222105241501740),(844,224854020571180),(850,222657145061452),(851,217709342736460),(852,37783101318059662709874746),(853,27808430162463454560198676),(854,562979093164064772),(855,382819713698390024),(856,3136315825085678297111),(857,2109581066117832194218157351837700),(858,468418346275250181),(861,508967237542346793),(862,131951059804241),(864,65289853454939626171441202),(866,16019964395007198890082308),(867,1677885447),(868,1787976885586771972),(871,80274080735272),(874,9002839860471919697972),(875,255044061059634071796221026329),(878,255033179362054345897000755204),(880,53332153114692),(881,544997683157966889),(882,62128917282841),(890,136354877595733),(891,3099219650765100589062),(892,8486515701484524347494),(893,3099332256699643002901),(899,1076485112491466790),(900,4990022472863264538348699038982152),(902,15436030057),(903,828746454143213701),(904,1121528813467148328),(906,7859159749997756579892),(907,6493974569610130808872),(922,1139548710609158308),(931,56631157776466),(932,463924093772251215),(933,1139548160517644476),(934,9076883578784056729640),(935,66527366029329),(936,68727060734029),(937,46733271146521),(938,468430990793293846),(939,56631157776406),(940,887303695665373225),(941,47830903496724),(942,77379554494590914934702240),(943,1085494518084902952),(944,84122438541352),(945,508963937866719277),(946,4169428084750318739481),(947,4161183766),(948,73752592410659409078820916),(949,4058752127208035762198),(950,41211057896759131286836115241543286916),(951,10268893316),(952,1153060609405583580),(953,8302007711854148894856),(956,9335174030110970544343),(957,9445854497302006997205),(958,1677885457),(959,1108009217821393049),(961,999883789940473998),(963,16106528809),(965,1153060609002799292),(967,3320765255823988736044),(971,77380587606836832189685934),(973,9445746396616225120416),(974,14832804046),(975,1153060607593439420),(976,1153060609002676412),(978,1153060607929024727),(980,123709488152729),(981,16980353230),(984,117108257235078),(985,1121526065158439108),(986,1099005867595538637),(987,4095636594410358423596),(989,508963388580823108),(990,563000536660877337),(991,4132570621552836050990),(996,3320792278522472734724),(1000,114912320618564),(1004,17593863946245),(1005,4026966052),(1006,178676679950412),(1008,16980336855),(1011,16980091054),(1013,130300517498972),(1016,62128917299292),(1017,68726724927508),(1018,62128917299232),(1019,62126433837088),(1021,1153058410315186392),(1022,62128917282848),(1025,53330475188249),(1026,563003283896442905),(1028,62125158744072),(1030,4169428084752130580505),(1031,51682885550105),(1032,3557081110),(1035,8892267488468502978696),(1036,68725181423641),(1038,53327991832584),(1046,15101305038),(1047,50583374045252),(1049,4026966036),(1050,6510313489),(1051,8389042196),(1052,563003285439946777),(1057,141303955292272),(1060,468427692124217361),(1062,563003286044188704),(1064,53332152623124),(1069,47833453740057),(1070,1044959372659425413),(1072,6510329873),(1073,81919790981202),(1074,62126433706001),(1076,563000534983155732),(1077,120960776315013),(1078,139102718173331),(1079,136901614051380),(1081,594278926303732227210487120008),(1086,9076811516241478590614),(1091,15053106167432971141196),(1093,990887036851585172),(1104,74357830281905344559308966),(1105,1139544861982810300),(1106,1035945576267300947),(1107,1080981565830127687),(1112,1085494518219325606),(1114,56630687973398),(1116,495453140528324646),(1120,1139547611097366712),(1121,1139534415213011092),(1125,508963939007627272),(1127,218254736023556),(1131,4160954387),(1133,47833453936665),(1134,8191322747111268819079),(1138,47832111587335),(1142,14429642884),(1144,468430990793490473),(1147,8389361723),(1148,382828510462550021),(1149,468430992672809039),(1152,22542136057876),(1154,22542136057863),(1164,9335151509363249086651),(1167,7674638256168252850309),(1172,1121517267924459668),(1176,51133398310982),(1178,468430989316923428),(1181,8892267488468502978700),(1184,468427692124086289),(1186,6912622639),(1188,255033179362054345897000714244),(1189,1787975784867209222),(1191,140754468946125),(1192,9445854496201354182809),(1193,53332622385169),(1196,50583239294995),(1205,122602056810576),(1207,1837521980522930254),(1208,972878684850626695),(1209,62129319985231),(1210,7969822190145161560199),(1211,7969961814928219381908),(1213,135805256892580),(1214,126449676001305),(1220,56631157776469),(1223,9076770979996407218326),(1225,68726725247029),(1226,1842020078028251140),(1229,1121520016569286852),(1232,563003285842878496),(1233,563012082338471968),(1236,53327991848980),(1239,990910679573217428),(1244,27204041057646835803545606),(1245,1153060609606951132),(1250,9445872510600199495868),(1251,9076770979996205965462),(1253,62129319518216),(1259,53330475032593),(1264,8302007728900203028615),(1266,1121518367436087431),(1268,9076838537839242788999),(1270,1139543212446990500),(1271,508960090381574231),(1272,57177356402705),(1276,139102651064473),(1277,1130525566757953671),(1285,1135039063399170237),(1287,9076798003793396162695),(1291,68723033915428),(1294,123709488275664),(1298,1108005919353659542),(1300,67625804152854),(1301,3099323249499515797510),(1305,3099161102320341663748),(1309,9335178535360133562461),(1314,10268876934),(1315,31131684727663347938410500),(1318,56628204609558),(1323,1842018980395655174),(1325,131956831363177),(1326,136905773883417),(1327,56630687997977),(1329,563000534513369133),(1330,138544975421525),(1331,6789090952341408063624),(1332,972878684850651272),(1338,126458198827033),(1339,47831507533849),(1340,53332555784277),(1344,1677901841),(1348,56631157776409),(1351,68725986926624),(1352,9445746396616225054880),(1357,1139547611097366716),(1358,544992182982221832),(1359,490949539357368328),(1362,47831507476500),(1366,53329065615380),(1367,495453140528414807),(1368,4949452701289053749914950640992326),(1371,432397797070323788),(1376,5111771407403501696471286104228000),(1378,405366852517617708),(1380,76171182140351089174904980),(1381,9335178535360133865660),(1382,37782363340203724858834988),(1384,1139534415213011140),(1389,18135842874295424141901830),(1392,222105375678496),(1393,468427693399597124),(1394,83571273015349),(1398,1918569482702643314692),(1399,1783478785128718412),(1400,8744770122914773704864),(1402,47832916992025),(1403,1099010816069132484),(1404,56629010014249),(1406,1139547610023633080),(1407,56628405936150),(1409,468430989316923400),(1412,47830433603591),(1414,1139531663681945745),(1416,131956831232041),(1417,224854221955118),(1418,53330475089945),(1422,468400752277356569),(1425,3557138452),(1427,31131979902593423858876420),(1428,8389042212),(1429,495453140528382039),(1431,53330340872217),(1434,2089231806240791149269436493635588),(1435,255033179472752825838554259477),(1438,563003286044237904),(1441,4161232934),(1444,119861063303365),(1449,68726724976693),(1455,972861642084851847),(1458,554003234286264358),(1459,508929299424804871),(1463,57181517570055),(1466,1139540463667921060),(1472,62126567923729),(1475,468412297619251205),(1477,56630687637529),(1484,8389492795),(1485,9261310487124506099878),(1488,47834460495897),(1490,508966138500743209),(1500,563000536124137532)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596468 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x443a1828b0e09 0x16443c740118e82 0x271416d82e30f42 0x153c10d82db05ba) (w 0x9bc38280cb0512 0x172c3bc8635087e 0x11d400887430576 0x16ca008c46d08de)) (q (w 0x1ed41b240278b82 0x166c2ca85bd0ad6 0x97c2a389bb0fc2 0x143c31a85cb0a9e) (w 0x1d04289873c8057 0x443a1802b0016 0x104a008c72508da 0x4402880b50fc2))) (q (q (w 0x1bf2008c46d0e86 0xaec3bc402b8a26 0x39c2ec84208073 0x14a4273403b8e02) (w 0x14616b8050813f 0x6459a40a988da 0x1f6c41b82fd04a6 0xb944028311128a)) (q (w 0x11dc39240b584de 0x17ea054c7430152 0x2a43a241378b9a 0x96c01d40118022) (w 0xee39083e1081e 0x1c92054c0e70df9 0x11dc01d805180a2 0xa5201dc01108da)))) (q (q (q (w 0x52626c85250a8e 0x586086870f001d 0x5960c5810f041d 0x1d0c0b6c00b0e79) (w 0x27b43ac87b282f7 0x14c42a389bb0b7a 0x68631a854f03e6 0x11b405f89290e49)) (q (w 0x2ab409e41a38e86 0x68c23687251252 0x1bca0d1c7430022 0x2fc006884902ca) (w 0x32c382843f0a2a 0xa220b2c74107e2 0x15742ad896f1626 0x59413782570d76))) (q (q (w 0x1d0c00881a30e82 0x10dc460416582f6 0xbba0dcc5dd057a 0x172c0d041c9887e) (w 0x15cc55641a188da 0x1d140e481a10e06 0xec3a181650346 0x11b402840118022)) (q (w 0x4600887368077 0x14621d86370f49 0x2b943a241658022 0x14da01dc03b02ca) (w 0x11400483770bda 0x170c16a8341072a 0x1ea41cb84cd0996 0x178400584af0efe))))) (q (q (q (q (w 0x11b401d818d0876 0x5641bc40098022 0x46461834f0c72 0x12aa004c0090e85) (w 0xee1f380930b6a 0x76a022c63905a5 0x11dc38f409384ba 0x11dc38e41658e7e)) (q (w 0x299439241a18e76 0xcac19885028347 0x75e2f189e88393 0x76e25484ad08c9) (w 0x16d40b582510865 0x52e1f384ab0296 0x1b92101c3190d69 0x4402242058012))) (q (q (w 0x35c3b04045892a 0x107a09fc13f0276 0xfa42e842298b86 0x10f44f0423b8a1a) (w 0x1c140a687368497 0x5363a1843b0012 0x94639288390e89 0x1d02129c5350171)) (q (w 0x14d43fd4205840a 0x8161028704850b 0x3a078c0f1063d 0x34c08982958c1a) (w 0xb5e1e584d0856f 0xbbe3a287bd0e49 0x44c007827f063d 0x5342f082c713ca)))) (q (q (q (w 0x1443a141138e86 0x2417782050e6e 0x1d0a028c7050226 0x271a089c0510516) (w 0xc020a6c00f0222 0x2140c2887312d6 0x8ec522860d00d6 0x43c41a86f3030a)) (q (w 0xeec005843f0bc2 0x61c0b8406b8e6e 0x2be417d810f095e 0x44c21f800b02da) (w 0x144035874300a2 0x1463a080090e86 0x1d12035c2db0939 0xadc5a4411386c2))) (q (q (w 0x2fc1cd831f01b6 0x10dc2e685e10226 0x1c9201cc4370072 0xb943a241138ea6) (w 0xe408982db1536 0x44e3de87448073 0x191a01cc0390e09 0x5c601c8531057a)) (q (w 0x5c412881b90071 0x1c6c0358a9a8073 0x1c6c116811306b2 0x1c141ac81710072) (w 0x1ae54086f28073 0x1443a180090071 0x1bcc0bf823a8073 0xb944348835017e)))))) (q (q (q (q (q (w 0x2c29887790e8a 0x7d4087843f0bc2 0x243a180510072 0xe61b782ca8013) (w 0x14626c85d9013d 0xd7419d83991039 0x5e44d084a315de 0x1ae422f8836813f)) (q (w 0xcd417280a1094a 0xa8c2ad87dc8227 0x25ea0b8c5810afe 0x84c41741b98626) (w 0xc54577848e83eb 0x28e13080a2840b 0x128c5d2824f0b09 0x148412b83bb0942))) (q (q (w 0x1ec40a0422d85ca 0x16c44d7414192e2 0x110c24880e702ba 0x4e00981388477) (w 0x502128c51b1605 0x61403b823d088a 0x1de39287050de6 0x79a0a0c76114d1)) (q (w 0x98629a848b04ba 0x1034145c0bf0241 0x1e5a151c4990be2 0x79a15bc25d0fce) (w 0x173c15b81e30546 0xa2c58642a38932 0x4040bc849904ba 0x78c2f681e68517)))) (q (q (q (w 0x18c37982a30516 0xd4c0d8801f00a6 0x5e42f4810110b6 0x1cbc0b68513065a) (w 0x1cdc1dd87430012 0x4a40a041e38e8a 0x1c1409e823d088a 0x218403b41298932)) (q (w 0x1cbc2f48129093e 0x240f187370e86 0x4260bf810880ef 0x1c0c21780e7088a) (w 0x1de3a181e300ee 0x24397880d02d9 0xd1a094c0770e86 0x1d0c004872f0016))) (q (q (w 0x1b12094c0770252 0x1aec030855d1466 0x95c08282510206 0x17a40bd814195fe) (w 0x4a439b80770e5e 0xf439140778012 0x24094c72f0bd2 0x42203bc74100ee)) (q (w 0x1b3c13041e3847a 0x253c4cd83d309c6 0x16e43b88a9109a6 0xa140ac81c10b6a) (w 0x18dc24a84df0266 0x13bc13f844110da 0x4cc07382bc8267 0xf43a28afd09de))))) (q (q (q (q (w 0x1d0c00480770e8a 0x1ca40bc80b480ef 0x1d0c00480770016 0x1a9417282f6816b) (w 0x12840bc80771346 0xcda099c0b50946 0xe942f280b50202 0x1dc17281790266)) (q (w 0x2bd42ad867c816b 0x44e289832d0226 0x1c9c03b800b0e62 0x203c3a180b50012) (w 0x1c9c0058731065a 0x2d63a180b50012 0x192c04f85410d25 0x251401480c70182))) (q (q (w 0xb94137875b04fa 0x1ce403b802982f2 0x2439587430016 0x2c39c88a7101e) (w 0x1ccc004872b0e86 0x14f45d2409f816a 0x2a422281e28267 0x13ca0acc00b0dfa)) (q (w 0xeec17285e5065a 0x79e28983ef03c7 0x426382813d0211 0x1cdc3a181e702b1) (w 0x1dc04f80090e5e 0x1a741998690827b 0x2cf419681e78b0e 0x1bf43f884790776)))) (q (q (q (w 0x4f41f7800b0056 0x1dc00487370e5e 0xae04f8743088a 0x1a8400b865d00d1) (w 0xcc2c5858706a6 0xeec1f7886b001e 0x11e405b85cf01be 0x1fc4196851308da)) (q (w 0x1cbc3a182e502b2 0x2404f873700ee 0x42200bc02b027a 0x4cc279402b847a) (w 0x5c2019c32d0776 0x1fc423c832d0776 0x95c1dd8033167a 0x2c22286fd0067))) (q (q (w 0x1dc39783ef0e86 0x5c004809f0e6e 0x2e9417e86a880d3 0xe1c1168b3d0256) (w 0x36c1dd834506ca 0x2a62e7800b0152 0x2c4400480330e5d 0x2a403b87430016)) (q (w 0x2439b80770e5e 0x2c4403483ef013e 0x1d043a1800b002e 0xce004872e802f) (w 0x106c0b684b90225 0xcc0b68101065a 0x1a603b8743002e 0x1c142e7823d02b9))))))) (q (q (q (q (q (q (w 0x27e00b874300d2 0x17b4273888b035d 0x36c4358b491522 0x110424884070b86) (w 0x4d40ae82150b9e 0x184438280e7031a 0x27c03484910b9e 0x1d0400b874300ee)) (q (w 0x2c129871c802f 0x1cdc03b80170e86 0x27e28981e280d3 0x1fc459e847903cd) (w 0xeec1968513013e 0x295c30288b4813f 0x1284251835d052e 0x11dc4178747062a))) (q (q (w 0xcb41dd809f07ae 0x1cbc39b80770a26 0x1b82034c0690012 0xd841ad894b040a) (w 0x18440d0871d114a 0x2c004872f002e 0x50404fc0770e86 0x2d9a054c0090e5e)) (q (w 0x31425081f5006a 0xd843a38749116a 0x1cbc05483d708ee 0xd604f80770012) (w 0x1a204fc2b1039d 0xd605a8737006a 0x295c3688a63065d 0xb941eb826f0cea)))) (q (q (q (w 0x594005873906c2 0x1d0c004872b0e3e 0x5c03b86110e66 0x44c5444035806a) (w 0x2c38e80698972 0x1dc01a80170e86 0x2a603b88190066 0x4fa05ac0170e49)) (q (w 0x111c0c6823d05b2 0x5b419683d70e0a 0xd401980a9016a 0x40c04f40358e86) (w 0xb941eb8aff0a72 0x24397817b0e4a 0x5e03b8017006a 0x1d0201ac06504a1))) (q (q (w 0x1cd44dd4017802e 0xaec3a2801f0932 0x1de3928743002e 0x1cdc1968029101d) (w 0x2c01980298e7a 0x1bca03bc0770e86 0x1d6c0b981750286 0x16e42488407017e)) (q (w 0xaec2e784410ef6 0x1c940198743002e 0x2e84019407780ee 0xa4421407780ee) (w 0x1dc31d85750016 0xa601980170e86 0xa40198b8b02f5 0x1fc0ef85948053))))) (q (q (q (q (w 0xce0f982650a96 0x13e203bc9950105 0x1114015407f844e 0x1c9401487430e0a) (w 0x139c2db85f28057 0x210c3a285310a8e 0x111400f80170aea 0x1c942e780290e0a)) (q (w 0x41451540838e86 0x1cf41378a4d0206 0xa439787430016 0xac04182e50012) (w 0xabc0a28ac48057 0x1d0c29880b88107 0x2439785e9002e 0x1c44382409f8056))) (q (q (w 0x1d0c00b809f0e6e 0xd6c30740178052 0xac00b83d70a72 0x260bd80090e5e) (w 0x5e34982c90c41 0x7ec10f82fd04fa 0xb3c18887db061a 0x9f41a180168053)) (q (w 0xa417182dd0e82 0x1c1439b8179059e 0x11343b287408057 0x31c060827d0ca2) (w 0x9bc1dc894502f2 0x2a60fe847e813f 0x1c14015809f0e6d 0x254c24f87088057)))) (q (q (q (w 0xcc402b8352813f 0x2400d8724816b 0x5e43c38622816f 0x1cdc004802b0a46) (w 0x55439d402b8e0a 0xca41d686568173 0x37e23889ee818b 0x3343b182c5002d)) (q (w 0x9f416783430052 0x287200bc0090a3a 0x5e00b80298752 0xd54182811d0ecd) (w 0x2b4405f83131066 0x336004851d1186 0x287437883a70795 0x242f380cd0c7a))) (q (q (w 0x5d40b9802b086a 0xac00b802b0052 0x9bc0478036802f 0x5c39280090a3a) (w 0xc9c4c740178e5e 0xc4c091846301ee 0x10d44618ad1017e 0x18cc359402980ce)) (q (w 0xaa40cb81950e4a 0xde004851d04ae 0xdc39785e30051 0x2401580170e7a) (w 0x12443cd40178e8a 0x179c31e84350306 0xa639786110012 0x1cf439285290139)))))) (q (q (q (q (q (w 0xa601580170052 0x124443581db0449 0xde015873d086a 0x742b081c50ea5) (w 0x5c01b87250196 0x11aa00bc72f0052 0x20cc02f82dd04de 0x1c9200ec1270242)) (q (w 0xa605f80cb1186 0x235a00ec72f003a 0x20cc36382b9060a 0xf2c50e8725011e) (w 0xa4004851d0fc2 0x743a281750de6 0x5c015872f0e8a 0x32c2148724803b))) (q (q (w 0x743978837017e 0xfd400b401d8056 0x5e00e80670012 0x76207865b0e89) (w 0xde00480170056 0x64c30580510e79 0xb943f9828d0a76 0x17e5528009081e)) (q (w 0x169c4b98ab70e8d 0xa2429e89310b4a 0xcb417287f306c2 0xac25c803700be) (w 0x1b241a8405f802e 0xf8c047c7c90d4e 0x276004851d0002 0x180c1da853d0af5)))) (q (q (q (w 0x1474000809d011e 0x23e00480c500ce 0x4641ee80a1082d 0x85402887f7011e) (w 0xb9443286f3031e 0x182c00f873d0922 0x2fc000840f0056 0xdc30880c1018e)) (q (w 0x2428e801700be 0x5c015803700d2 0xae08d8076802f 0x5c3a04037818e) (w 0x15bc3688608802f 0x2a9425b82390732 0x5e00b870480bf 0x1a60bb83bd013d))) (q (q (w 0x1cba03bc26703c9 0x2439287370036 0x1df422d86f28037 0xa639787450052) (w 0x53c047c31b06c9 0x1d7c3a6879d03ee 0x2762f182d109b2 0x1cba04fc5d30291)) (q (w 0x122416940118022 0x1c39b40a18c72 0x1d140cf83ef007a 0x4405040c58012) (w 0x5c39e80c50e8a 0x28608387448023 0x22c2008c0090022 0x75423181b1064e))))) (q (q (q (q (w 0x77457b81930626 0x19c29185d30a8e 0x1cf40048011002e 0x19dc1938b9a818b) (w 0x126423181b1041a 0x1c6418981d5035e 0x149457b8193005e 0x174c2a381dd013e)) (q (w 0x24033852309b2 0x5c39e8745018a 0x121404740118022 0xbe1e78491078a) (w 0x4600480a10021 0x18b2031c06300d1 0x2cbc0fd8805059e 0x1cdc0bc82e51652))) (q (q (w 0x3dc1e7806a80d3 0x1d4c392887d143a 0x1a439785e3095e 0x5c12d873d05ca) (w 0x1a4008406b8022 0x6c403b86f280d3 0x40440882c11502 0x2403580170bce)) (q (w 0x1cf42968095003e 0x5c004806b00d2 0x160c027800e80d3 0x1494017815710ba) (w 0x17c034407789b2 0x5c2ba801100d6 0x17e1378b368023 0x1a62b7847103dd)))) (q (q (q (w 0x7242a184710c29 0x2d9427d8a8f0d9a 0x6ec1158119119e 0x2428b89490446) (w 0x1ae13780c1018e 0x1a41d580b515b5 0xb845a9856f06e6 0x304004851700d6)) (q (w 0x13041ae406984de 0x7241cc84f50d42 0x167430084790742 0x145c034823f14c6) (w 0x1a613780cb0012 0x1ae13789450db9 0x5c1dc80290e6d 0x200a047c8370022))) (q (q (w 0x11343ed8b2f0902 0x1cdc0bc827d0ca2 0xa61378029128a 0x11f204fc0c1018e) (w 0x18041cc86b70072 0x204411f8a63037a 0xbf408c811f00be 0x9bc4a2853f0d5a)) (q (w 0x31c06580090a2e 0x15d4047809f00d2 0xc5a01cc011002e 0x17e004851710a2) (w 0xf741c9807f0bd5 0x1d5c45a876b0b46 0x2407d832d0a2e 0x17c063802b00d3)))))))) (q (q (q (q (q (q (q (w 0x145c000832d0aea 0x4400b80390012 0x6540a98b1c8057 0x9bc2ea806a8073) (w 0x145c09180390b56 0xac03380090022 0x31c12d80288073 0x4400b80390182)) (q (w 0x7439b40298056 0x12fc55b893106c2 0x121c1b486d71202 0xcb428b86570712) (w 0x403480370012 0x145c0158029065a 0x5c2ba80090022 0xe4c3a340118e0a))) (q (q (w 0x16742cf868f155e 0x40c531823f0332 0x9bc5b78b230fb6 0x5e17480090a2e) (w 0xecc23c8bb90699 0x5c514823e8053 0x20ca00bc32d04de 0x2dd2015c7db06ae)) (q (w 0x3a01bc52909b2 0x102c0698039883e 0x221a02fc3e11692 0x6340e9406988f2) (w 0x1cf439787370022 0x4e4138876080d7 0x4e41f2876080ff 0x11b40c3876f080e)))) (q (q (q (w 0x14ec3f9861b017e 0x7400f82e500a2 0x110c0d385d9012a 0x1ac39b80090022) (w 0x1cdc00480950e4a 0x1dbc03f401d80d6 0x1b0405f8323030e 0xb942ec826f106e)) (q (w 0x7437c84430172 0x1ac39b840f0012 0x614140401d8022 0x4408b820680ff) (w 0x741f78745011f 0x27e004813109e2 0x155c050c09d0e5d 0x144316831d03f2))) (q (q (w 0x64c00c83b109d6 0x45c3088b29106e 0x176404f83ef0022 0x1cba05ac52909b2) (w 0x2d43a2801113f2 0x45c01f409f813e 0xa2414380190022 0x19e400e401984de)) (q (w 0x4a4294809f09e2 0x13c400e8007013e 0x23a01fc009013e 0x7ec015408f87de) (w 0x19fc58987db0622 0x12fc1d98aef06ba 0x1284251826f128a 0x20d41b786888057))))) (q (q (q (q (w 0x45c0158673069a 0x1efa015c32d0022 0x19cc1c483bb0766 0x1d1c595886107ba) (w 0x152405c89450056 0xfc0088117011e 0x24098826f07de 0x45c00b86648057)) (q (w 0x2ca441b83ef0022 0x240988745003a 0x1c9200bc72f0056 0xfc00b85e70dea) (w 0x1bca00bc72f0012 0x4c140849f10c2 0x1bec17d810f02fe 0x1f6c1f781170bce))) (q (q (w 0x10e40758833017e 0x2400b83e10022 0x61c27e877e803b 0x7439b87a9021e) (w 0x10e40758833017e 0x7600b83e10022 0x740048007002d 0xb54001804c800f)) (q (w 0x12540c687a9095e 0x1cdc137843d128a 0x4408b87250e8a 0x1c035801d007e) (w 0x4a001c017081e 0x1a0c08784af05f6 0x20dc21e80bf031a 0x1c00187250e6e)))) (q (q (q (w 0x5c2078011003a 0xe004803f0e1a 0x2fc379810f00fd 0xf8407588330466) (w 0x103c2f380110036 0x2da003c0090006 0x4439b80070872 0x179c0e68976800f)) (q (w 0x63421e80090006 0x18f2009c011000e 0x133426583650792 0x10f400485e705aa) (w 0x2b2c25780110f52 0x5ac2498af102a2 0x1244fd841506ca 0x1ea4257803b067a))) (q (q (w 0x38c007824b0222 0x10f40c6801301ae 0x3a003c011000e 0x4ec010804101ae) (w 0x43c21e84af0ee6 0xc29180068027 0x4c439740078012 0x2400380178e8a)) (q (w 0x18a4096800e8037 0x64c08680d10156 0x20dc11987db0dd2 0x4408b80e705ca) (w 0xc15883ef000e 0x264c1b68a9e803b 0x2044034808303a2 0x6437b86990946)))))) (q (q (q (q (q (w 0x20dc50b82ff05fa 0x4408b812b05ca 0xc13788e50562 0x6c00181cd003a) (w 0x6600485e707de 0x73400c823b0e6d 0x2400185e70022 0x665af800e8023)) (q (w 0x1c92003c0070e5d 0x2400880070002 0x176406d8b48800f 0x6e0ab873c8023) (w 0xc0048523000d 0x1e4fc87448007 0xad42e486070299 0xf8421c80ed0d0e))) (q (q (w 0x5a004c0030806 0xbd43a54007800e 0xfcc14c40178006 0x21bc07f801f0b26) (w 0xfbc1f58743088a 0x1d14003800301da 0x3ec0a285ea800f 0xcb446d82ff0cfa)) (q (w 0x7608082350a2e 0x14cc4f685bd002d 0x5e00186870a8e 0x14aa010c0070e09) (w 0x1d1400b80030bce 0x704036848c802f 0x1cba015c00304be 0x5e3a28131002e)))) (q (q (q (w 0x17a01dc0030c9d 0x3cc2c687150b76 0xc04b87e10932 0x1d14003803a807f) (w 0x9a430f4017802e 0x1a1c01f403b8006 0x1d1417a87450006 0x1c313403f8006)) (q (w 0x1e001803f0e8a 0x109201fc0671395 0x1d141f08007086e 0x5c3a140078006) (w 0x2e2c134857c802f 0x1cbc3a280210006 0x4da003c017000e 0x1cf2010c00304d2))) (q (q (w 0x1e00b800b000e 0xd94007845d141d 0x138420186070daa 0x3b415a80090872) (w 0xfb4001868707d6 0xc2a940098006 0xfac15a815c802f 0x107427340418006)) (q (w 0x13600182828093 0x13a02fc7d10a0d 0x21ac25984570b72 0xc26c84430922) (w 0x13aa027c5670a4a 0xfac29480510cbe 0xc34380070c22 0x1ae00b874080d3))))) (q (q (q (q (w 0xa41a9805b0f91 0xcb419987bb0ce6 0x1ac06f873d0776 0xb6c39783ef14b6) (w 0x1a400480410e6e 0x108c14c8007002e 0xc15a80ed0d0e 0x6437940098e86)) (q (w 0x3b421c84030862 0xa4200cc72f0006 0x9544f882e7170e 0x644eb82331092) (w 0x6600180070a46 0x10600183390e5d 0x6600c805b8e6e 0x540ce82911685))) (q (q (w 0x6dc1398247153a 0xa200ac00304ae 0x1b4c36d8695043a 0x128447882ff0ac6) (w 0x42c19688b90946 0xdc2014c523036e 0x71c02f406b8a46 0x1342b4800f0b32)) (q (w 0x1dbc2fe81f70626 0x1bcc42e85db09d6 0xfbc1f5801f0c7e 0x136407680070c22) (w 0x1ac00185250b5a 0x6425c80290e7a 0xa62ba8523000e 0x1a9403081f10145)))) (q (q (q (w 0x13657188cb0d4e 0xebc194846d1561 0x1345c387c90946 0x37c1278ba50a7a) (w 0xfac3a082570776 0x148c01480ed07de 0xc00380090032 0x3dc26e86f28053)) (q (w 0xcb4478850505f6 0x1cf2026c5230e9e 0x110c0df8365009e 0x134001848301da) (w 0x3b422181bf06ca 0x1bca026c0030906 0x9640c3875d05ae 0x18441f587410c7a))) (q (q (w 0x110c0df8483000e 0x134291800301da 0x2400c80290e6e 0x19412a82508013) (w 0x1c1400487428033 0x18c0dc89408013 0xc8c03980308053 0xcc0fb802b001e)) (q (w 0x3cc21885db0302 0xc299868707d6 0x9ec070829e8057 0x184431f802a8063) (w 0x1bcc3a0809d000e 0x1cdc00483e10052 0xc34387410a66 0x28439e40298e5e))))))) (q (q (q (q (q (q (w 0xa63a080290a2e 0x5e437283d90fe9 0x42015c0030a3a 0x113c2028427070e) (w 0x1fd4547846d08e2 0x3cc0bc86e50056 0x2408b80290e6e 0x1a9a008c003000e)) (q (w 0x4943ec8057000a 0x740bc8a8f067e 0x440038101028a 0xbda002c7370012) (w 0x10641db86a5043a 0x1f6458480d507be 0x26a41a189a3024a 0xc080814502f2))) (q (q (w 0x24008800707de 0x3a002c737000a 0x10400240118e2e 0xa628b8316803b) (w 0x90419382fb11b5 0x7dc0e180890a0e 0x1cf4017854b0b06 0x176c13186f30036)) (q (w 0x14cc34383eb01e6 0xa40808a810006 0x82c008401b8972 0xdfc1c28557012e) (w 0x1440d38069057e 0x62439c84d90a52 0x184454086ed0052 0x1c08084b90d0e)))) (q (q (q (w 0x2400e80030036 0x1a45644011800a 0x1c30884d900a2 0x1cf400180f30d0e) (w 0x15d401484910306 0x1400884b90082 0xc2002c7430012 0x7c0cd40118006)) (q (w 0x2fc32282ab061a 0x148c0338901024a 0x185a00dc00307de 0x168413a86190ce2) (w 0x9141838309055a 0x6dc1cf8a9d03f6 0x5e402d401d80ce 0x45c00282c30036))) (q (q (w 0x181c03b401b8012 0x1cdc379801f0022 0x5d41f783eb12fa 0x2a9405f8a7702f2) (w 0x5e402e87410006 0x1c161801b14ee 0x160028009022e 0x1d0a004c2490ddd)) (q (w 0xa543ce4005800a 0xc1f0835f0862 0x6e002843701e2 0x9a401d80f30c0d) (w 0xa600180050d0e 0x139a00dc01b0e5d 0x16bc211831d1416 0xc003861107d6))))) (q (q (q (q (w 0x97c021400781e6 0x16a4001840105d6 0x1a1c008800f0052 0x9a429a80f507d6) (w 0x16a40038003000a 0x9a429a80290d0e 0x1422003c003000a 0xfbc2988705003e)) (q (w 0x1bb2008c003000a 0x202200fc003014a 0x6dc437801f02de 0x3cc38280030032) (w 0xc00280070022 0x46002800b0e7a 0x1400884450e09 0x2c00d800712fa))) (q (q (w 0x28ec2744005800a 0x16f417a800307d6 0x1c12003c54713da 0x72a008c003056a) (w 0x1c1200dc00f00ea 0xf440fb401f802e 0x7a417981c105da 0xa6001806f03da)) (q (w 0x10ac0f481c305d9 0xa4007801b00ea 0x1d12014c0030daa 0xc00886870ae2) (w 0x7a40e085588057 0xfac36a801b00de 0x1430881630d0e 0x167447d402f8006)))) (q (q (q (w 0x186430d87f10a16 0x1cf43a0836311ee 0x86c16d87250346 0x3942ac84230532) (w 0xc308800507d6 0x18440b1802f0a1e 0x4434380050056 0x463828003003e)) (q (w 0xf0a015c5191269 0xf1c2618365093e 0x3c04280a70752 0x85c2fe867b00e2) (w 0x10c40bf86f30bb6 0x64c41a80e5021e 0xfac54e802b00a6 0x1c940d584770972))) (q (q (w 0xc00285750e8a 0x17fc30a402f8e7a 0x13ac29d8365051e 0x5fc10b8af705f2) (w 0xb4429287250346 0xfac01784d90bc6 0xc00287450972 0x1c92017c0110e86)) (q (w 0x104440b4031800a 0x3940c28b0d0d16 0xff2019c00305ea 0x9c276849b0702) (w 0x176c15085fd0b8a 0x39417a88a30316 0xc2a3800507d6 0xca013c74f0de6)))))) (q (q (q (q (q (w 0x2b44ac846d1146 0x93402980610ca2 0xa4c015809903aa 0x1d3c37980270326) (w 0x148c2a383eb036e 0x24640fb40278006 0x16b42b482930067 0xfac24481a503ba)) (q (w 0x1060018547000a 0x10401880270e79 0x9e008802f0e86 0x1bcc087843102c1) (w 0x140d1883501ca 0xc2b8402f8006 0x44453386f28083 0xc0728055001e))) (q (q (w 0xac0ea825500a6 0xae39e8523036e 0x6942b482ed0065 0x6a40d6802b0912) (w 0xbc2a380410326 0x1d0c001800507d6 0x1c143978011004e 0x7ac2338aec804f)) (q (w 0x11643db80bd0366 0x2e941278427002a 0x123c3a886530726 0x95c35d88f70776) (w 0x1d1439287410346 0x5600180050a46 0x16fc25a81ad0071 0x18ac3d582a10b6a)))) (q (q (q (w 0xbd421884d70cda 0x14ec00183eb01ca 0x1c143a083bb174a 0x5429184b90c86) (w 0x5401e8011004e 0x1d0c01380050022 0x560e081e88023 0x5c39285230001)) (q (w 0x1cf2000c011000a 0x29e43a2851106f6 0x103c01e87250e82 0x1d02013c003000a) (w 0x401387250dc6 0x638280050022 0xc23085c505e1 0x82410880488023))) (q (q (w 0xc34381ed07d6 0x128402c89b8804f 0x9442c7882f0946 0x17a423b83d70e8e) (w 0x43a1402b8a42 0x14cc34380068003 0x5f442640078006 0x1c3a281a30bee)) (q (w 0x15d40bc80050062 0x68c1a440078002 0x2402017c725025e 0x151c3188589017e) (w 0xfac23681a30f16 0xce0018179000a 0x6b42e388ed0859 0x2fc14c852f053a))))) (q (q (q (q (w 0x132424f838b0d56 0x2b8416d8033098a 0x241447c836b0e5e 0x5e425c83eb0062) (w 0x1401780070586 0x1e0018001022e 0x3bc1b284b50ed9 0x1e7c24b85b50aa2)) (q (w 0x1f8417a83ff09ae 0x68c00180050862 0x12e4321800508da 0x1a1c39787410dca) (w 0x1592019c003022e 0x1d8c100838d04e6 0x95c58a81f10152 0x2b843a083430a3e))) (q (q (w 0x241447c836b0db2 0x1c0bc80310066 0x60028001005e 0x1e00187eb09d1) (w 0x862000c0010e85 0x141be402f8006 0x43a287410006 0x22424f87828067)) (q (w 0x15e40a384011312 0xe600180e502c2 0x163c00c80f70de6 0xfac39e80170a36) (w 0x33c397800b0062 0xc000886f0a62 0x19042fa40178e0a 0xfac34385350ada)))) (q (q (q (w 0x21bc01986110972 0x1400b80010dfe 0x3dc01c40198006 0x146c41a86ed0b1e) (w 0x25d4293800e8073 0x10fc00180e50316 0x1bb401c872f001a 0x5944378019106a)) (q (w 0x5c37f871f0e72 0x141f580330c22 0x5e00180010016 0x6600182eb07a1) (w 0x3c07780250b5d 0x64131804303da 0xc34383eb0862 0x9632c82988033))) (q (q (w 0xc002837d0e89 0x6422540338002 0x1a1c134856d0076 0x1429881170972) (w 0x8a41b240198006 0xe04040807909d6 0x22449d8817123e 0xfac2ed81f70bfa)) (q (w 0xc0088181000a 0x440c9839e8023 0x127c2fb83a9022e 0x49c05f8179109a) (w 0xeac379842708a6 0x17dc426883504d6 0x5e44be873d0e5e 0x6452e806708ee))))))))) (q (q (q (q (q (q (w 0xcc298800b0062 0x463a08001002e 0xc00283eb0049 0x3940bf8022802f) (w 0x3421f80030ae2 0x17a4397870510de 0xc01880010e8a 0x11dc3fe8010801b)) (q (w 0x8e015873c8033 0x6601880190019 0x1a1c1348535002d 0x5a40fb40258006) (w 0x8c411780470096 0x1bc0f6802703d2 0x14d401286d50036 0x5cc00583eb0d0e))) (q (q (w 0x9e001800110de 0x15d425c864112a1 0x1cba015c00310de 0x9c12b802b0046) (w 0x44000800b07d6 0xc400686110032 0x1b3c0f6400d8006 0x1004225825d0862)) (q (w 0x14d4012856d0bf2 0x141f5868704d2 0x3438240198006 0x6443286e6801b) (w 0x12e408b802505b6 0x40068011000a 0x6443286f08047 0x9417a82db022e)))) (q (q (q (w 0x17da013c0030972 0x12e401380190d7a 0x3400881170aea 0x3401f80230002) (w 0x4005873d0022 0x3600184308003 0xa7a008c0030535 0xc15040238006)) (q (w 0xae0018298804f 0x3a2019c00301b1 0xc1f540398006 0xfe0018278807b) (w 0xbd2020c0030359 0xc20040438006 0x1260018236808f 0x15b2025c0030a01))) (q (q (w 0xc2d6404d8006 0x146001886e809f 0x37202ac00301c9 0xc07740578006) (w 0x16e001868080b3 0x176a02ec0030bdd 0xc26d405f8006 0x18e001826880c3)) (q (w 0xad2032c0030d0d 0xc1ed40698006 0x1b600186d480d7 0x199a038c00303c1) (w 0xc08a40738006 0x1de001816280eb 0x1da203cc00306f5 0xc322407f8006))))) (q (q (q (q (w 0xe001848c8103 0x6c3f3806f0029 0xf4034806d002e 0x134010401580ca) (w 0x1cda010c63b00c6 0x15410740638002 0x644087800d00df 0x20e21e874f0de6)) (q (w 0x4e403780530011 0x63402a810f001a 0x146c0db8061087a 0x14404640098106) (w 0x111c3a140538e86 0x14305805380a6 0x1c1400f80630012 0x14d402680488013))) (q (q (w 0x7e0348065000a 0x3a004c0090e81 0x104190404992e2 0x43c2578a25044a) (w 0x178c1688525087a 0x1cbc03180090e7a 0x260188063012a 0x57c00780bb0549)) (q (w 0x7dc023803f00fe 0xf445888a1067a 0x178c292804f09b2 0xfe05980268063) (w 0x1c14004805300c5 0xa431280168013 0x19403480370a52 0x1a403b4017807a)))) (q (q (q (w 0x243a04029800a 0x18c02287448013 0x139c016803e806f 0x1401e85b70b76) (w 0x2c433786ca807f 0x1b3c00140418a86 0x5d412186f30007 0xab4186830b0362)) (q (w 0x2ba022c5a10c26 0x1a4c19586510676 0xb32026cacd0d2e 0xb7c5cc82af0082) (w 0x6f4026404184ea 0x84c35840538376 0x13dc110855f061e 0x1a3407e85a5009a))) (q (q (w 0x10402982b3055a 0x11cc02281ff007e 0x1c94299806508f6 0x1446b84f10e1a) (w 0x168418c8b26807f 0xb9c2e2800700d6 0xe7401788f705b6 0x19401e88d7007e)) (q (w 0x1e00287250a66 0x2a0437982670005 0x1efa001c1b10556 0x16745b284f90722) (w 0x9f407c804c807f 0x9dc19583050eaa 0x10617e82ff159a 0x99c27387070b2d)))))) (q (q (q (q (q (w 0x185c379853b079e 0xfc02082e70bae 0x19401e847b08e6 0xbfc00287250a66) (w 0x9c3468862807f 0xbc16d85b70b8a 0x1c001803f073a 0x19401e800d0e1a)) (q (w 0x12bc39284f10a66 0xd640048743000a 0x7da001c03700c6 0x178c3a6802d00be) (w 0xc39e84d9009e 0x1401e80650a66 0xcf402c800e8007 0x1d12003c8b10062))) (q (q (w 0x20409240278096 0x1464033801d024e 0x148c061401d836e 0xb41368022805f) (w 0x7541838193055a 0x19c002803d09fe 0x6c441680068047 0x340c1802f0046)) (q (w 0x136429282d10a46 0x14392801d0e7a 0x184408b83590586 0x240318003004e) (w 0xe03183590e86 0xc03180050c15 0x1940028020800f 0x29d200ec7430a66)))) (q (q (q (w 0x743a180218016 0x18c0048003000e 0x178421d803a8007 0x15c2e381d6800f) (w 0x1d02004c02b0022 0xdd404340038006 0x16c03a86cf001e 0x125402187e1001a)) (q (w 0x1aba008c189095e 0x144009401d81f2 0x25439b40138306 0x1cbc21e87728047) (w 0x1c4087870500d2 0x1cbc01e8017002a 0x6a00ac70500d2 0x634039897500e2))) (q (q (w 0x1b400a802900aa 0xf4382843d00d2 0x1cbc03280030aea 0xbec46e800e802b) (w 0x1ec379801100b6 0x342578043092a 0xc0404d40118306 0x20b4048808b001e)) (q (w 0x12bc0a583cb099e 0x11a00bc183001a 0x23b403a807d0126 0x2e0437986cf002e) (w 0x6e0c1800d0aea 0x80c19282a7148d 0x1df454085d704fa 0xbf428e8175077e))))) (q (q (q (q (w 0x24c023815a804f 0x15c007807d02ce 0x1bcc36788dd002e 0x1cf400d82fb004e) (w 0x60c00684af0aea 0x1401e8ac0801b 0x136403c846d0a52 0x443a2863d001a)) (q (w 0x1942ba803d0306 0x1cdc00180150e5e 0x1d0c00287250002 0x3e0118742801b) (w 0x140008725001a 0x1cdc00f8704801b 0x219437540118002 0xb6c00c80010006))) (q (q (w 0x340088117004a 0x1c9452f873c802b 0x4400a80070e5e 0x1e002800d0016) (w 0x1cf411280390745 0x96437984af0106 0xc290843d007a 0x439b8743000e)) (q (w 0x34305872c801b 0x1438280010e6e 0x34000800e801b 0x192a006c0050e4a) (w 0x1d1415583830192 0x2416d80430616 0x2a740da81930e7a 0x19ac16184ff03b2)))) (q (q (q (w 0x148400e811704ae 0x439b84af00ce 0xc0038725001a 0x263a18005007a) (w 0x1cdc004860b0e85 0x1c12002c0050002 0x2600280630026 0x1cf428a81b709fd)) (q (w 0x1400482570016 0x122004c003000e 0x64402e813b0066 0xd42c786f301ee) (w 0x95c02884470a2a 0x2c00187050e7a 0x2439b80050e5e 0x12000c0070002))) (w 0x1c00080090042 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u36 := (R (R (R Z4113 u63 63) u100 100) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596468 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1081 21),Z2158,(R u57 Z3111 57)⟩,⟨(R u78 Z288 78),Z1288,(R Z2354 u14 14),Z3493⟩,⟨(R u27 Z522 27),(R (R (R Z1601 u91 91) u96 96) u127 127),Z2639,Z3937⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184),(R u79 (R u78 Z805 78) 79)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2202,Z3188⟩,⟨Z401,Z1339,Z2383,Z3641⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u114 Z1757 114),(R u36 Z2666 36),Z4121⟩,⟨(R u114 Z922 114),(R u101 Z1997 101),(R u57 Z2925 57),(R u114 Z922 114)⟩⟩,⟨⟨(R u65 Z116 65),Z1180,Z2261,(R (R Z3314 u96 96) u127 127)⟩,⟨Z462,(R (R Z1443 u91 91) u96 96),Z2450,Z3756⟩,⟨Z617,(R (R Z1814 u97 97) u100 100),Z2773,(R (R Z4164 u63 63) u127 127)⟩,⟨Z968,Z2035,(R u121 Z2941 121),Z968⟩⟩,⟨⟨(R u36 Z157 36),Z1218,(R u101 Z2311 101),Z3415⟩,⟨Z495,Z1507,(R u114 Z2583 114),Z3868⟩,⟨(R u78 Z721 78),(R u101 Z1891 101),(R (R Z2827 u53 53) u63 63),(R u78 Z721 78)⟩,⟨Z1031,(R u121 Z2093 121),(R u121 Z3028 121),Z1031⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1104 85),Z2167,(R u121 Z3137 121)⟩,⟨(R u79 Z334 79),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3500⟩,⟨(R u79 Z539 79),(R u32 Z1620 32),Z2644,Z4025⟩,⟨(R u79 Z812 79),(R u37 Z1959 37),Z2894,(R u79 Z812 79)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1143 21),Z2217,Z3205⟩,⟨Z405,(R u27 Z1355 27),Z2409,Z3666⟩,⟨Z594,(R u36 Z1770 36),(R u114 Z2677 114),Z4126⟩,⟨(R u114 Z927 114),Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1190 32),(R Z2270 u100 100),Z3319⟩,⟨Z474,(R u21 Z1461 21),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u79 (R u78 Z647 78) 79),(R u36 Z1825 36),(R u114 Z2791 114),(R u79 (R u78 Z647 78) 79)⟩,⟨(R (R Z983 u81 81) u91 91),Z2051,(R u121 Z2945 121),(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z162,(R Z1230 u96 96),(R u101 Z2322 101),Z3424⟩,⟨Z499,Z1518,(R u114 Z2590 114),Z3908⟩,⟨(R u79 Z771 79),(R u37 Z1906 37),Z2839,(R u79 Z771 79)⟩,⟨Z1039,(R u121 Z2106 121),Z3091,Z1039⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1109 85),Z2185,Z3158⟩,⟨(R u79 Z344 79),Z1319,(R u78 Z2368 78),Z3519⟩,⟨Z547,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2652,(R (R Z4033 u63 63) u127 127)⟩,⟨Z821,(R u37 Z1970 37),Z2905,Z821⟩⟩,⟨⟨Z87,(R u85 Z1157 85),Z2221,Z3209⟩,⟨(R u1 Z417 1),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3742⟩,⟨Z606,(R u36 Z1775 36),(R u114 Z2684 114),Z4134⟩,⟨Z936,Z2020,(R u121 Z2933 121),Z936⟩⟩,⟨⟨Z139,(R u32 Z1196 32),(R Z2275 u100 100),Z3325⟩,⟨(R Z481 u14 14),(R u85 Z1481 85),Z2486,Z3817⟩,⟨(R u78 Z703 78),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u114 Z2796 114),(R u78 Z703 78)⟩,⟨Z992,(R Z2058 u100 100),(R u121 Z2976 121),Z992⟩⟩,⟨⟨Z178,(R u57 Z1242 57),Z2332,Z3449⟩,⟨(R u78 Z503 78),(R u78 Z1543 78),Z2594,Z3916⟩,⟨(R u79 Z775 79),(R u37 Z1911 37),(R (R Z2856 u117 117) u127 127),(R u79 Z775 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2135,Z3098,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z378 u136 136),Z1335,(R u78 Z2374 78),Z3525⟩,⟨Z566,(R u36 Z1727 36),Z2656,Z4114⟩,⟨Z900,(R u101 Z1987 101),Z2910,Z900⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1168 85),Z2253,Z3304⟩,⟨(R u65 Z449 65),Z1436,Z2435,Z3752⟩,⟨Z613,Z1809,(R Z2698 u100 100),Z4150⟩,⟨Z946,Z2026,(R u121 Z2937 121),Z946⟩⟩,⟨⟨(R u36 Z151 36),Z1201,(R u37 Z2287 37),Z3351⟩,⟨Z488,(R u85 Z1493 85),(R u121 (R u114 Z2516 114) 121),Z3824⟩,⟨(R u78 Z709 78),(R u37 Z1875 37),Z2806,(R u78 Z709 78)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2070 57),(R u121 (R u114 Z2980 114) 121),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R Z191 u100 100),(R u121 Z1268 121),Z2343,Z3473⟩,⟨(R u27 Z515 27),(R Z1548 u96 96),(R (R Z2618 u59 59) u179 179),Z3930⟩,⟨(R u32 Z796 32),(R u101 Z1933 101),(R (R Z2881 u64 64) u184 184),(R u32 Z796 32)⟩,⟨Z1076,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3102,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1083 21),Z2164,(R u57 Z3112 57)⟩,⟨(R Z296 u69 69),Z1293,Z2356,Z3495⟩,⟨(R u27 Z528 27),(R u32 Z1608 32),Z2641,Z3938⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1939 101),Z2887,(R u79 (R u78 Z807 78) 79)⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1140 21),Z2205,Z3198⟩,⟨Z402,Z1340,Z2387,Z3661⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u114 Z1758 114),(R u36 Z2667 36),Z4122⟩,⟨Z923,(R u101 Z1998 101),(R u57 Z2926 57),Z923⟩⟩,⟨⟨(R u65 Z117 65),Z1182,Z2262,(R (R Z3315 u96 96) u127 127)⟩,⟨Z463,(R (R Z1445 u91 91) u96 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1819 36),(R (R Z2776 u50 50) u53 53),(R (R Z4166 u63 63) u127 127)⟩,⟨Z969,Z2045,(R u121 Z2942 121),Z969⟩⟩,⟨⟨(R u36 Z159 36),Z1221,(R u101 Z2316 101),Z3417⟩,⟨(R u78 Z496 78),(R u32 Z1511 32),(R u114 Z2586 114),Z3871⟩,⟨(R u78 Z722 78),(R u101 Z1895 101),(R (R Z2830 u53 53) u63 63),(R u78 Z722 78)⟩,⟨Z1036,(R u121 Z2096 121),(R u121 Z3039 121),Z1036⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1106 85),Z2168,(R u121 Z3138 121)⟩,⟨(R u79 Z335 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3501⟩,⟨Z542,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2645,Z4027⟩,⟨(R u78 Z814 78),(R u37 Z1960 37),Z2899,(R u78 Z814 78)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1144 21),Z2218,Z3206⟩,⟨Z406,(R u27 Z1358 27),(R u79 Z2412 79),Z3668⟩,⟨Z599,(R u36 Z1771 36),Z2678,Z4129⟩,⟨(R u114 Z928 114),(R u36 Z2016 36),(R u121 Z2930 121),(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1191 32),(R Z2271 u100 100),Z3321⟩,⟨Z475,(R u21 Z1462 21),Z2483,Z3810⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1831 36),(R u114 Z2792 114),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z988 u81 81) u91 91),Z2052,(R u121 Z2973 121),(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨Z172,(R Z1232 u96 96),Z2325,Z3427⟩,⟨Z500,(R u78 Z1532 78),(R u114 Z2591 114),Z3909⟩,⟨(R u79 Z772 79),(R u37 Z1907 37),Z2842,(R u79 Z772 79)⟩,⟨Z1040,(R u121 Z2109 121),Z3095,Z1040⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1110 85),Z2188,Z3168⟩,⟨(R u79 Z346 79),Z1325,(R u78 Z2370 78),Z3521⟩,⟨(R u79 Z551 79),Z1712,(R u36 Z2653 36),Z4041⟩,⟨Z883,(R u37 Z1972 37),Z2906,Z883⟩⟩,⟨⟨Z88,(R u85 Z1159 85),Z2222,Z3210⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3745⟩,⟨Z610,Z1782,(R u114 Z2686 114),Z4137⟩,⟨(R u27 Z941 27),(R u36 Z2022 36),(R u121 Z2934 121),(R u27 Z941 27)⟩⟩,⟨⟨Z141,(R u32 Z1197 32),Z2276,Z3326⟩,⟨(R Z482 u14 14),(R u85 Z1482 85),Z2487,Z3820⟩,⟨(R u78 Z705 78),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u114 Z2797 114),(R u78 Z705 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2060 u100 100),(R u121 (R u114 Z2977 114) 121),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z179,(R u57 Z1245 57),Z2335,Z3469⟩,⟨(R u78 Z504 78),Z1544,Z2610,(R (R Z3917 u63 63) u127 127)⟩,⟨Z777,(R u37 Z1913 37),(R (R Z2858 u117 117) u127 127),Z777⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3099,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z379 u136 136),Z1336,(R u78 Z2375 78),Z3613⟩,⟨Z567,(R (R Z1737 u33 33) u50 50),(R u36 Z2657 36),Z4115⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1988 101),Z2911,(R (R Z906 u17 17) u50 50)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1169 85),Z2255,Z3307⟩,⟨(R u65 Z450 65),Z1440,Z2437,Z3753⟩,⟨Z614,Z1810,Z2753,Z4152⟩,⟨(R u27 Z954 27),(R u36 Z2028 36),(R u121 Z2938 121),(R u27 Z954 27)⟩⟩,⟨⟨(R u36 Z154 36),(R u32 Z1202 32),(R u37 Z2290 37),Z3352⟩,⟨Z489,Z1500,(R u114 Z2571 114),Z3825⟩,⟨(R u78 Z718 78),(R u37 Z1879 37),Z2812,(R u78 Z718 78)⟩,⟨Z1020,(R u57 Z2074 57),(R u121 (R u114 Z2981 114) 121),Z1020⟩⟩,⟨⟨Z247,(R u121 Z1271 121),Z2346,Z3488⟩,⟨Z516,Z1553,(R (R Z2619 u59 59) u179 179),Z3931⟩,⟨(R u32 Z797 32),(R u101 Z1934 101),(R Z2882 u184 184),(R u32 Z797 32)⟩,⟨(R u21 Z1077 21),Z2145,Z3103,(R u21 Z1077 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1085 21),Z2165,(R u57 Z3124 57)⟩,⟨(R u79 Z331 79),Z1305,(R u78 Z2359 78),Z3496⟩,⟨(R u27 Z532 27),(R u32 Z1609 32),Z2642,(R (R Z3939 u63 63) u127 127)⟩,⟨(R u79 Z808 79),(R u101 Z1941 101),Z2889,(R u79 Z808 79)⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1141 21),Z2206,Z3199⟩,⟨Z403,(R u27 Z1352 27),(R (R Z2406 u15 15) u63 63),Z3663⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1760 u97 97) u100 100),(R u114 Z2674 114),(R (R Z4123 u63 63) u127 127)⟩,⟨(R u114 Z924 114),(R u101 Z2000 101),(R u57 Z2927 57),(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1187 32),Z2265,Z3317⟩,⟨Z469,(R u21 Z1449 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1821 36),(R (R Z2778 u50 50) u53 53),(R (R Z4167 u63 63) u127 127)⟩,⟨Z972,Z2046,(R u121 Z2943 121),Z972⟩⟩,⟨⟨(R u36 Z160 36),Z1224,(R u101 Z2317 101),Z3418⟩,⟨(R u78 Z497 78),(R u32 Z1513 32),(R u114 Z2588 114),Z3872⟩,⟨(R u78 Z723 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2832 u53 53) u63 63),(R u78 Z723 78)⟩,⟨Z1037,(R u121 Z2100 121),(R (R Z3050 u91 91) u127 127),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1107 85),Z2169,(R u121 Z3150 121)⟩,⟨Z336,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2366,Z3505⟩,⟨(R u79 Z543 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2646,Z4030⟩,⟨(R u78 Z816 78),(R u37 Z1961 37),Z2900,(R u78 Z816 78)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1154 u151 151),Z2219,Z3207⟩,⟨(R u1 Z408 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2413,Z3670⟩,⟨Z600,(R u36 Z1773 36),Z2680,Z4130⟩,⟨(R u114 Z929 114),(R u36 Z2017 36),(R u121 Z2931 121),(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1193 32),(R Z2273 u100 100),Z3322⟩,⟨Z479,(R Z1470 u157 157),Z2484,Z3813⟩,⟨(R u78 Z651 78),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2793,(R u78 Z651 78)⟩,⟨Z989,Z2053,(R u121 (R u114 Z2974 114) 121),Z989⟩⟩,⟨⟨Z173,Z1235,Z2329,Z3428⟩,⟨Z501,Z1533,(R u114 Z2592 114),Z3914⟩,⟨(R u79 Z773 79),(R u37 Z1908 37),Z2851,(R u79 Z773 79)⟩,⟨Z1041,(R Z2112 u97 97),Z3096,Z1041⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z349 u69 69),Z1328,(R u78 Z2371 78),Z3522⟩,⟨(R u79 Z556 79),(R u36 Z1723 36),Z2654,Z4048⟩,⟨Z894,(R u101 Z1985 101),Z2907,Z894⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1166 85),Z2250,Z3301⟩,⟨(R u65 Z434 65),Z1434,(R u79 Z2426 79),Z3746⟩,⟨Z611,Z1785,(R u114 Z2688 114),Z4139⟩,⟨(R u27 Z944 27),(R u36 Z2023 36),(R u121 Z2935 121),(R u27 Z944 27)⟩⟩,⟨⟨Z149,(R u32 Z1199 32),(R u37 Z2278 37),Z3327⟩,⟨(R Z484 u14 14),(R u85 Z1487 85),Z2488,Z3821⟩,⟨(R u78 Z706 78),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2799,(R u78 Z706 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2064,(R u121 Z2978 121),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1248 27) 57),Z2340,Z3470⟩,⟨Z505,(R u78 Z1545 78),(R (R Z2615 u59 59) u179 179),Z3922⟩,⟨(R u32 Z794 32),(R u37 Z1915 37),Z2859,(R u32 Z794 32)⟩,⟨(R u85 Z1066 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3100,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),Z2198,Z3186⟩,⟨Z392,Z1337,Z2376,Z3632⟩,⟨Z570,(R u114 Z1755 114),(R u36 Z2664 36),Z4117⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z1995 101),(R u57 Z2923 57),(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2256,(R (R Z3312 u96 96) u127 127)⟩,⟨Z455,(R (R Z1441 u91 91) u96 96),Z2439,Z3754⟩,⟨Z615,Z1811,Z2767,(R (R Z4153 u63 63) u127 127)⟩,⟨(R u27 Z956 27),(R u36 Z2029 36),(R u121 Z2939 121),(R u27 Z956 27)⟩⟩,⟨⟨Z155,Z1214,(R u101 Z2304 101),Z3359⟩,⟨(R u78 Z491 78),(R u32 Z1501 32),(R u114 Z2577 114),Z3854⟩,⟨(R u78 Z719 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2813,(R u78 Z719 78)⟩,⟨Z1024,(R u57 Z2076 57),(R u121 Z2982 121),Z1024⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1280 121),(R Z2351 u14 14),Z3489⟩,⟨(R u27 Z520 27),(R u32 (R u27 Z1554 27) 32),Z2630,Z3933⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1936 101),(R (R Z2883 u64 64) u184 184),(R (R Z799 u14 14) u15 15)⟩,⟨(R u21 Z1078 21),Z2152,Z3104,(R u21 Z1078 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1103 85),Z2166,(R (R Z3129 u53 53) u63 63)⟩,⟨Z333,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2361,Z3498⟩,⟨(R Z534 u15 15),(R u32 Z1614 32),Z2643,Z4017⟩,⟨(R u79 Z810 79),Z1958,Z2893,(R u79 Z810 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1142 21),Z2207,Z3200⟩,⟨Z404,(R u27 Z1353 27),(R (R Z2408 u15 15) u63 63),Z3665⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1765,(R u114 Z2675 114),Z4124⟩,⟨(R u114 Z925 114),Z2009,(R u57 Z2928 57),(R u114 Z925 114)⟩⟩,⟨⟨(R u65 Z126 65),Z1189,Z2268,Z3318⟩,⟨Z473,(R u21 Z1456 21),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨(R u79 (R u78 Z645 78) 79),(R u36 Z1822 36),(R u114 Z2790 114),(R u79 (R u78 Z645 78) 79)⟩,⟨Z981,Z2047,(R u121 Z2944 121),Z981⟩⟩,⟨⟨(R u36 Z161 36),Z1227,(R u101 Z2320 101),Z3420⟩,⟨(R u78 Z498 78),(R u32 Z1515 32),(R u114 Z2589 114),Z3907⟩,⟨(R u79 Z761 79),Z1905,Z2838,(R u79 Z761 79)⟩,⟨Z1038,(R u121 Z2102 121),Z3052,Z1038⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1108 85),Z2170,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u79 Z343 79),Z1316,Z2367,Z3517⟩,⟨(R u79 Z545 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2647,Z4032⟩,⟨(R u78 Z818 78),(R u37 Z1969 37),Z2902,(R u78 Z818 78)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1156 85),Z2220,Z3208⟩,⟨(R u1 Z414 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u79 Z2415 79),Z3689⟩,⟨Z601,(R u36 Z1774 36),Z2682,(R (R Z4132 u63 63) u127 127)⟩,⟨(R Z930 u81 81),Z2019,(R u121 Z2932 121),(R Z930 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),Z1195,(R Z2274 u100 100),Z3323⟩,⟨(R Z480 u14 14),(R u85 Z1475 85),Z2485,Z3816⟩,⟨(R u78 Z654 78),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2794,(R u78 Z654 78)⟩,⟨Z990,Z2057,(R u121 Z2975 121),Z990⟩⟩,⟨⟨Z175,(R u57 (R u27 Z1239 27) 57),Z2330,Z3441⟩,⟨(R u78 Z502 78),(R u78 Z1536 78),(R u114 Z2593 114),Z3915⟩,⟨(R u79 Z774 79),(R u37 Z1910 37),(R (R Z2854 u117 117) u127 127),(R u79 Z774 79)⟩,⟨(R u21 Z1046 21),Z2117,Z3097,(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1112 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z353,Z1331,(R u78 Z2373 78),Z3524⟩,⟨Z565,(R u36 Z1725 36),(R u36 Z2655 36),(R (R Z4049 u63 63) u127 127)⟩,⟨Z897,(R u101 Z1986 101),Z2908,Z897⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1167 85),Z2252,Z3302⟩,⟨(R u65 Z446 65),Z1435,(R Z2429 u127 127),Z3749⟩,⟨Z612,Z1808,Z2691,(R (R Z4140 u63 63) u127 127)⟩,⟨(R u27 Z945 27),Z2025,(R u121 Z2936 121),(R u27 Z945 27)⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1200 32),(R u37 Z2284 37),Z3328⟩,⟨(R u78 Z486 78),(R u85 Z1490 85),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3823⟩,⟨(R u78 Z707 78),(R u37 Z1873 37),(R Z2803 u117 117),(R u78 Z707 78)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2067 57),(R u121 Z2979 121),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R u57 (R u27 Z1251 27) 57),Z2341,Z3471⟩,⟨Z512,(R u78 Z1546 78),(R (R Z2616 u59 59) u179 179),Z3923⟩,⟨Z795,(R u101 Z1932 101),(R (R Z2880 u64 64) u184 184),Z795⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3101,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u21 Z1131 21),Z2201,Z3187⟩,⟨Z400,Z1338,Z2382,Z3635⟩,⟨Z576,Z1756,Z2665,Z4120⟩,⟨Z920,(R u101 Z1996 101),(R u57 Z2924 57),Z920⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1171 85),Z2259,(R (R Z3313 u96 96) u127 127)⟩,⟨Z459,(R (R Z1442 u91 91) u96 96),Z2444,Z3755⟩,⟨Z616,(R (R Z1813 u97 97) u100 100),Z2768,Z4163⟩,⟨(R Z959 u17 17),(R u36 Z2030 36),(R u121 Z2940 121),(R Z959 u17 17)⟩⟩,⟨⟨(R u36 Z156 36),Z1215,(R u101 Z2310 101),Z3412⟩,⟨(R u78 Z492 78),(R u32 Z1504 32),(R u114 Z2579 114),Z3866⟩,⟨(R u78 Z720 78),(R u101 Z1889 101),Z2825,(R u78 Z720 78)⟩,⟨Z1029,(R u57 Z2080 57),(R u121 Z3027 121),Z1029⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z1282 u81 81) u91 91),(R Z2353 u14 14),Z3491⟩,⟨Z521,(R u32 (R u27 Z1558 27) 32),Z2636,Z3936⟩,⟨(R u79 (R u78 Z804 78) 79),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1080 21),Z2154,Z3105,(R u21 Z1080 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
