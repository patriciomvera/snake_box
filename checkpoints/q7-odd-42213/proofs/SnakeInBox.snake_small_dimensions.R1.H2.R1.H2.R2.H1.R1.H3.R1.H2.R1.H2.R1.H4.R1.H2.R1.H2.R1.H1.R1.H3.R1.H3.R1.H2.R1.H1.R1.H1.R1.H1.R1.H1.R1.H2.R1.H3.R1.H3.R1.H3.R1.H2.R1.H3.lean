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
private def s2516497 : Store4 := (node (node (node (node (node (lf 57349) (lf 7315529805) (lf 10201530392) (lf 57349)) (node (lf 46732801122309) (lf 12839492374438441861196) (lf 876628) (lf 46732801122309)) (node (lf 6912548903) (lf 7584211023) (lf 6912548903) (lf 6912548903)) (node (lf 12819325083) (lf 3309863) (lf 12819325083) (lf 12819325083))) (node (node (lf 4630585349) (lf 53331750412361) (lf 11274977320) (lf 4630585349)) (node (lf 14429659287) (lf 53332622934096) (lf 15435915366) (lf 14429659287)) (node (lf 483375) (lf 1007699) (lf 483375) (lf 483375)) (node (lf 4026925088) (lf 3342661) (lf 4026925088) (lf 4026925088))) (node (node (lf 13356032135) (lf 51132995510293) (lf 1925172) (lf 13356032135)) (node (lf 990895282853200020) (lf 130857454854310) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 3288719401) (lf 68726725247036) (lf 3288719401) (lf 3288719401)) (node (lf 47834058006599) (lf 3342685) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 918828891648401540) (lf 123709622509721) (lf 16107724912) (lf 918828891648401540)) (node (lf 319523) (lf 16175145129) (lf 319523) (lf 319523)) (node (lf 33538661720085) (lf 3178761) (lf 33538661720085) (lf 33538661720085)) (node (lf 40136939708425) (lf 3309935) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 9518817198302440767492) (lf 7315628109) (lf 1335368) (lf 9518817198302440767492)) (node (lf 10268876933) (lf 53332690001999) (lf 1015892) (lf 10268876933)) (node (lf 127004935774343) (lf 110620845065368920025317422) (lf 127004935774343) (lf 127004935774343)) (node (lf 68723570860085) (lf 3244331) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 13221601413) (lf 62128917192781) (lf 11275165736) (lf 13221601413)) (node (lf 13745439023113) (lf 8302034753247350751392) (lf 16107044971) (lf 13745439023113)) (node (lf 7315267629) (lf 679987) (lf 7315267629) (lf 7315267629)) (node (lf 680003) (lf 3293511) (lf 680003) (lf 680003))) (node (node (lf 40133852209159) (lf 50583239688212) (lf 589891) (lf 40133852209159)) (node (lf 999903581619536014) (lf 66528037642343) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 62125695672361) (lf 901214) (lf 62125695672361) (lf 62125695672361)) (node (lf 56629748359175) (lf 3342687) (lf 56629748359175) (lf 56629748359175))) (node (node (lf 7674638256168252850312) (lf 8255152219) (lf 1597564) (lf 7674638256168252850312)) (node (lf 1351717) (lf 876643) (lf 1351717) (lf 1351717)) (node (lf 32988905898004) (lf 3211543) (lf 32988905898004) (lf 32988905898004)) (node (lf 468418346611146760) (lf 3219847) (lf 468418346611146760) (lf 468418346611146760)))) (node (node (node (lf 1335431) (lf 7449747535) (lf 15436374118) (lf 1335431)) (node (lf 1677910023) (lf 6376054863) (lf 15772336214) (lf 1677910023)) (node (lf 26940786663461) (lf 62129856716849) (lf 26940786663461) (lf 26940786663461)) (node (lf 68723570810925) (lf 3178801) (lf 68723570810925) (lf 68723570810925))) (node (node (lf 4764803079) (lf 101553901350691461298487312) (lf 548916) (lf 4764803079)) (node (lf 17593863929864) (lf 57731273252903) (lf 1925244) (lf 17593863929864)) (node (lf 12684992653) (lf 8389615675) (lf 12684992653) (lf 12684992653)) (node (lf 1613893) (lf 3244363) (lf 1613893) (lf 1613893))) (node (node (lf 40134925950981) (lf 51682885648454) (lf 14362894422) (lf 40134925950981)) (node (lf 6509830161) (lf 57731273269289) (lf 6509830161) (lf 6509830161)) (node (lf 91882494582086001678942224) (lf 3195139) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 98531217821735768159698950) (lf 3342691) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 3422740499) (lf 53332555817045) (lf 15435874376) (lf 3422740499)) (node (lf 10773096719422698307588) (lf 68727060930637) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 3355754518) (lf 3244321) (lf 3355754518) (lf 3355754518)) (node (lf 12175328519692063703106) (lf 10939990040) (lf 12175328519692063703106) (lf 12175328519692063703106)))) (node (node (node (lf 873787397950718084) (lf 7449862223) (lf 1335420) (lf 873787397950718084)) (node (lf 5838659591) (lf 1843297) (lf 15772418144) (lf 5838659591)) (node (lf 468396903785332744) (lf 508966138500743216) (lf 468396903785332744) (lf 468396903785332744)) (node (lf 4094042145) (lf 3178821) (lf 4094042145) (lf 4094042145))) (node (node (lf 11208351879) (lf 5839167571) (lf 14362001460) (lf 11208351879)) (node (lf 1269907) (lf 495453140528414758) (lf 1269907) (lf 1269907)) (node (lf 3154436111) (lf 68727731888189) (lf 3154436111) (lf 3154436111)) (node (lf 46734412128261) (lf 3293521) (lf 46734412128261) (lf 46734412128261))) (node (node (lf 79791760605869319544422404) (lf 999917878962077846) (lf 15436636262) (lf 79791760605869319544422404)) (node (lf 15100813465) (lf 66527500509225) (lf 15100813465) (lf 15100813465)) (node (lf 434227) (lf 3293443) (lf 434227) (lf 434227)) (node (lf 963883583311200390) (lf 3342701) (lf 963883583311200390) (lf 963883583311200390))) (node (node (lf 46732801122323) (lf 68725987057749) (lf 1015880) (lf 46732801122323)) (node (lf 3154452519) (lf 16175177933) (lf 3154452519) (lf 3154452519)) (node (lf 4094124083) (lf 3227941) (lf 4094124083) (lf 4094124083)) (node (lf 1053962173398220994) (lf 123155503644696) (lf 1053962173398220994) (lf 1053962173398220994))))) (node (node (node (node (lf 155653) (lf 6241755205) (lf 10201563160) (lf 155653)) (node (lf 10182836929063844724740) (lf 1826911) (lf 1925204) (lf 10182836929063844724740)) (node (lf 6912598055) (lf 7584210991) (lf 6912598055) (lf 6912598055)) (node (lf 1548349) (lf 3326247) (lf 1548349) (lf 1548349))) (node (node (lf 2483200005) (lf 62127843434569) (lf 117659019165736) (lf 2483200005)) (node (lf 118207768879239) (lf 53332622934048) (lf 15772467302) (lf 118207768879239)) (node (lf 10994736881380318609442) (lf 1007667) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 1597507) (lf 3162439) (lf 1597507) (lf 1597507))) (node (node (lf 7305658333200028598407) (lf 50583239802948) (lf 16107044916) (lf 7305658333200028598407)) (node (lf 990895282853150860) (lf 1071984270166769830) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 3288719377) (lf 8188182622) (lf 3288719377) (lf 3288719377)) (node (lf 56630151028807) (lf 3211615) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 9731956871) (lf 14564376728) (lf 983107) (lf 9731956871)) (node (lf 417827) (lf 1925227) (lf 417827) (lf 417827)) (node (lf 32988906012708) (lf 3211529) (lf 32988906012708) (lf 32988906012708)) (node (lf 468418346611163204) (lf 3342703) (lf 468418346611163204) (lf 468418346611163204)))) (node (node (node (lf 1106053) (lf 6241755149) (lf 1335380) (lf 1106053)) (node (lf 1237015) (lf 6510338135) (lf 123159664394326) (lf 1237015)) (node (lf 127005338427527) (lf 1974385) (lf 127005338427527) (lf 127005338427527)) (node (lf 4094074925) (lf 3260715) (lf 4094074925) (lf 4094074925))) (node (node (lf 1105927) (lf 53331750395921) (lf 15771959336) (lf 1105927)) (node (lf 17593863946260) (lf 13060772241828601151522) (lf 983147) (lf 17593863946260)) (node (lf 4094009381) (lf 67076786634802) (lf 4094009381) (lf 4094009381)) (node (lf 811075) (lf 3342663) (lf 811075) (lf 811075))) (node (node (lf 40134925950983) (lf 1761367) (lf 1597512) (lf 40134925950983)) (node (lf 1318945) (lf 62129454243913) (lf 1318945) (lf 1318945)) (node (lf 7583703085) (lf 2105568) (lf 7583703085) (lf 7583703085)) (node (lf 56630687948871) (lf 3162467) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1204243) (lf 6376087635) (lf 688200) (lf 1204243)) (node (lf 29140078370853) (lf 1007723) (lf 29140078370853) (lf 29140078370853)) (node (lf 3422871575) (lf 3277079) (lf 3422871575) (lf 3422871575)) (node (lf 647245) (lf 9664102416) (lf 647245) (lf 647245)))) (node (node (node (lf 1597575) (lf 6375989319) (lf 1335403) (lf 1597575)) (node (lf 47830433718279) (lf 12913153249393756520526) (lf 14362280022) (lf 47830433718279)) (node (lf 22542605918217) (lf 508967238281003088) (lf 22542605918217) (lf 22542605918217)) (node (lf 11658900734477227950124) (lf 3326257) (lf 11658900734477227950124) (lf 11658900734477227950124))) (node (node (lf 2617434119) (lf 132506252353743) (lf 1597492) (lf 2617434119)) (node (lf 6789122479188201341064) (lf 61029808365639) (lf 16107143280) (lf 6789122479188201341064)) (node (lf 1433647) (lf 1007707) (lf 1433647) (lf 1433647)) (node (lf 46734412161093) (lf 3260747) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 40133852274697) (lf 51682885648406) (lf 15033172035) (lf 40133852274697)) (node (lf 1297089471455625232) (lf 66528037642313) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 132503030849705) (lf 3227907) (lf 132503030849705) (lf 132503030849705)) (node (lf 118211393151111) (lf 3178861) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 1220629) (lf 68725987057755) (lf 876616) (lf 1220629)) (node (lf 10773132750418740527108) (lf 68727060930605) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 311318) (lf 3277089) (lf 311318) (lf 311318)) (node (lf 1679555) (lf 10200973336) (lf 1679555) (lf 1679555)))) (node (node (node (lf 1089541) (lf 7449731087) (lf 11274715176) (lf 1089541)) (node (lf 10256777027746147745798) (lf 53332690051153) (lf 131956428636256) (lf 10256777027746147745798)) (node (lf 468400752277372936) (lf 9445818464107210014896) (lf 468400752277372936) (lf 468400752277372936)) (node (lf 491568) (lf 3227973) (lf 491568) (lf 491568))) (node (node (lf 13355835527) (lf 6107603027) (lf 15033172020) (lf 13355835527)) (node (lf 1532059) (lf 468430992672604198) (lf 1532059) (lf 1532059)) (node (lf 7449468967) (lf 68727664902236) (lf 7449468967) (lf 7449468967)) (node (lf 11953832472922519257092) (lf 3178845) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 84122371432583) (lf 122060287959190) (lf 1925187) (lf 84122371432583)) (node (lf 10805780625) (lf 16175145191) (lf 10805780625) (lf 10805780625)) (node (lf 3557187603) (lf 3318163) (lf 3557187603) (lf 3557187603)) (node (lf 1035941177349128326) (lf 3211631) (lf 1035941177349128326) (lf 1035941177349128326))) (node (node (lf 29138736029701) (lf 68725987057741) (lf 14362001492) (lf 29138736029701)) (node (lf 25841275035655) (lf 16175177901) (lf 25841275035655) (lf 25841275035655)) (node (lf 549472143847866394) (lf 3309861) (lf 549472143847866394) (lf 549472143847866394)) (node (lf 1679437) (lf 10201423896) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 155655) (lf 7315497029) (lf 1335348) (lf 155655)) (node (lf 10182981044251920580612) (lf 53332690034775) (lf 16107044948) (lf 10182981044251920580612)) (node (lf 6912532487) (lf 7449927759) (lf 6912532487) (lf 6912532487)) (node (lf 4094124085) (lf 3162411) (lf 4094124085) (lf 4094124085))) (node (node (lf 4630683653) (lf 53331750395977) (lf 123156577386536) (lf 4630683653)) (node (lf 1253401) (lf 53332622835744) (lf 131956831289446) (lf 1253401)) (node (lf 1053944579064430754) (lf 811091) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 565315) (lf 3211591) (lf 565315) (lf 565315))) (node (node (lf 1122313) (lf 50583239802900) (lf 983092) (lf 1122313)) (node (lf 999887088542466190) (lf 130857387475110) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7583703087) (lf 999534) (lf 7583703087) (lf 7583703087)) (node (lf 56630687899719) (lf 3293535) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 26940249612297) (lf 6376104027) (lf 1597560) (lf 26940249612297)) (node (lf 811043) (lf 893035) (lf 811043) (lf 811043)) (node (lf 32988906012692) (lf 3178773) (lf 32988906012692) (lf 32988906012692)) (node (lf 468414498119122952) (lf 3252619) (lf 468414498119122952) (lf 468414498119122952)))) (node (node (node (lf 1335429) (lf 13758931085) (lf 14362632278) (lf 1335429)) (node (lf 1677910035) (lf 6510338127) (lf 126458199326806) (lf 1677910035)) (node (lf 783718705347707014) (lf 62129856946257) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 8389107765) (lf 3309867) (lf 8389107765) (lf 8389107765))) (node (node (lf 1543577607) (lf 62128917192777) (lf 11275272232) (lf 1543577607)) (node (lf 13745371906056) (lf 129757942939812) (lf 1925240) (lf 13745371906056)) (node (lf 7315234853) (lf 1024123) (lf 7315234853) (lf 7315234853)) (node (lf 1614019) (lf 3162443) (lf 1614019) (lf 1614019))) (node (node (lf 22541666164741) (lf 52232641470487) (lf 688195) (lf 22541666164741)) (node (lf 2214797329) (lf 66527500755017) (lf 2214797329) (lf 2214797329)) (node (lf 3288670225) (lf 3162371) (lf 3288670225) (lf 3288670225)) (node (lf 56630687883271) (lf 3228003) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1543675923) (lf 8255168603) (lf 14362001480) (lf 1543675923)) (node (lf 29139809902597) (lf 1958123) (lf 29139809902597) (lf 29139809902597)) (node (lf 409638) (lf 3293463) (lf 409638) (lf 409638)) (node (lf 745549) (lf 9664364560) (lf 745549) (lf 745549)))) (node (node (node (lf 1335443) (lf 7449731143) (lf 16107462768) (lf 1335443)) (node (lf 5838675991) (lf 123710025162959) (lf 14362312790) (lf 5838675991)) (node (lf 57727112241189) (lf 508967238281003056) (lf 57727112241189) (lf 57727112241189)) (node (lf 12685099180) (lf 3277117) (lf 12685099180) (lf 12685099180))) (node (node (lf 4764917767) (lf 132506252353741) (lf 589876) (lf 4764917767)) (node (lf 7969714099905612644488) (lf 61029808136231) (lf 1015928) (lf 7969714099905612644488)) (node (lf 3288719399) (lf 1007675) (lf 3288719399) (lf 3288719399)) (node (lf 42336097181701) (lf 3293515) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 40134926082057) (lf 47834259308566) (lf 15033983072) (lf 40134926082057)) (node (lf 1319065) (lf 66528037642281) (lf 1319065) (lf 1319065)) (node (lf 132503030833321) (lf 3252619) (lf 132503030833321) (lf 132503030833321)) (node (lf 127007486173319) (lf 3244397) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 29138736029715) (lf 68725718605909) (lf 1925192) (lf 29138736029715)) (node (lf 11611218085) (lf 13429734148749316948012) (lf 11611218085) (lf 11611218085)) (node (lf 1515688) (lf 3178789) (lf 1515688) (lf 1515688)) (node (lf 1695939) (lf 13087473688) (lf 1695939) (lf 1695939)))) (node (node (node (lf 1409359877) (lf 4058707078566841466894) (lf 11274838056) (lf 1409359877)) (node (lf 10268893331) (lf 53332690051105) (lf 15033368672) (lf 10268893331)) (node (lf 468400752277356552) (lf 8892402629997261095088) (lf 468400752277356552) (lf 468400752277356552)) (node (lf 491552) (lf 3260741) (lf 491552) (lf 491552))) (node (node (lf 11208417415) (lf 5704933395) (lf 15435874356) (lf 11208417415)) (node (lf 1794203) (lf 495453140528185382) (lf 1794203) (lf 1794203)) (node (lf 495422350444249102) (lf 68727664902204) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 112163408068740) (lf 3244381) (lf 112163408068740) (lf 112163408068740))) (node (node (lf 92919001325703) (lf 118761685827734) (lf 1597547) (lf 92919001325703)) (node (lf 15100813465) (lf 15638257833) (lf 15100813465) (lf 15100813465)) (node (lf 483379) (lf 3326211) (lf 483379) (lf 483379)) (node (lf 44535120453701) (lf 3244399) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 46730922074117) (lf 68725718556749) (lf 15033172052) (lf 46730922074117)) (node (lf 56628003282983) (lf 1957999) (lf 56628003282983) (lf 56628003282983)) (node (lf 12819341499) (lf 3326245) (lf 12819341499) (lf 12819341499)) (node (lf 5436448837) (lf 15771828248) (lf 5436448837) (lf 5436448837))))) (node (node (node (node (lf 548871) (lf 5167947789) (lf 1335363) (lf 548871)) (node (lf 10268876947) (lf 6510338139) (lf 983124) (lf 10268876947)) (node (lf 88859811084653856798556166) (lf 7449927727) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8389107771) (lf 3195179) (lf 8389107771) (lf 8389107771))) (node (node (lf 4630814725) (lf 62127843418185) (lf 126455112319016) (lf 4630814725)) (node (lf 18143619768341) (lf 53332488618016) (lf 15436054630) (lf 18143619768341)) (node (lf 3288703013) (lf 811059) (lf 3288703013) (lf 3288703013)) (node (lf 581699) (lf 3227975) (lf 581699) (lf 581699))) (node (node (lf 22541666164743) (lf 46734747664404) (lf 1015860) (lf 22541666164743)) (node (lf 999903581619568790) (lf 1908841) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 3288703017) (lf 999518) (lf 3288703017) (lf 3288703017)) (node (lf 47833655336967) (lf 3318163) (lf 47833655336967) (lf 47833655336967))) (node (node (lf 2951695233922430500872) (lf 6241869907) (lf 1015875) (lf 2951695233922430500872)) (node (lf 1368227) (lf 909419) (lf 1368227) (lf 1368227)) (node (lf 29140413874196) (lf 3326229) (lf 29140413874196) (lf 29140413874196)) (node (lf 468418346611163144) (lf 3187075) (lf 468418346611163144) (lf 468418346611163144)))) (node (node (node (lf 1597573) (lf 6376005711) (lf 15033720928) (lf 1597573)) (node (lf 47830433718291) (lf 6376087639) (lf 14362173526) (lf 47830433718291)) (node (lf 1384489) (lf 62129856946225) (lf 1384489) (lf 1384489)) (node (lf 8389107757) (lf 3326251) (lf 8389107757) (lf 8389107757))) (node (node (lf 2617319431) (lf 53331750363153) (lf 11275305000) (lf 2617319431)) (node (lf 17593863946248) (lf 1892455) (lf 1015915) (lf 17593863946248)) (node (lf 7315365933) (lf 8389615707) (lf 7315365933) (lf 7315365933)) (node (lf 1630403) (lf 3195211) (lf 1630403) (lf 1630403))) (node (node (lf 40133852209157) (lf 52232641372183) (lf 1597524) (lf 40133852209157)) (node (lf 6509830169) (lf 66527500754985) (lf 6509830169) (lf 6509830169)) (node (lf 7583703081) (lf 3187075) (lf 7583703081) (lf 7583703081)) (node (lf 98531217785703672605851654) (lf 3309923) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 1812127763) (lf 1810525) (lf 15033172040) (lf 1812127763)) (node (lf 29140078338053) (lf 1941613) (lf 29140078338053) (lf 29140078338053)) (node (lf 409622) (lf 3178785) (lf 409622) (lf 409622)) (node (lf 745551) (lf 9664692240) (lf 745551) (lf 745551)))) (node (node (node (lf 1597587) (lf 5302181903) (lf 1335416) (lf 1597587)) (node (lf 5838659603) (lf 15101321431) (lf 15033262176) (lf 5838659603)) (node (lf 468400752277372964) (lf 508967238012370992) (lf 468400752277372964) (lf 468400752277372964)) (node (lf 12819316910) (lf 3350935) (lf 12819316910) (lf 12819316910))) (node (node (lf 4765048839) (lf 132506252353681) (lf 688180) (lf 4765048839)) (node (lf 7969822190145161576596) (lf 495453140528414790) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7449485359) (lf 8255135803) (lf 7449485359) (lf 7449485359)) (node (lf 46734143692805) (lf 3342667) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 79790579942186610048679940) (lf 122060287959238) (lf 15435874371) (lf 79790579942186610048679940)) (node (lf 1843361) (lf 62129453998121) (lf 1843361) (lf 1843361)) (node (lf 132503030800529) (lf 3260675) (lf 132503030800529) (lf 132503030800529)) (node (lf 127008023044231) (lf 3309933) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 46730922074131) (lf 53332555767885) (lf 16107044936) (lf 46730922074131)) (node (lf 1368103) (lf 13429788191944845393964) (lf 1368103) (lf 1368103)) (node (lf 1515672) (lf 3195173) (lf 1515672) (lf 1515672)) (node (lf 1794243) (lf 10201137176) (lf 1794243) (lf 1794243)))) (node (node (node (lf 2483101701) (lf 1712209) (lf 11274879016) (lf 2483101701)) (node (lf 10268893319) (lf 53332555735073) (lf 15033401440) (lf 10268893319)) (node (lf 8560118009301034123428) (lf 1007715) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 393248) (lf 3293509) (lf 393248) (lf 393248))) (node (node (lf 13355901063) (lf 6107619411) (lf 876596) (lf 13355901063)) (node (lf 990879889287708812) (lf 130857454854342) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819226767) (lf 68727664771132) (lf 12819226767) (lf 12819226767)) (node (lf 1630279) (lf 3277149) (lf 1630279) (lf 1630279))) (node (node (lf 84122371432581) (lf 122060220711062) (lf 16107044931) (lf 84122371432581)) (node (lf 303139) (lf 132506789404841) (lf 303139) (lf 303139)) (node (lf 417811) (lf 3350935) (lf 417811) (lf 417811)) (node (lf 57729259987013) (lf 3285391) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 46732801155093) (lf 12839366271999406669900) (lf 15435874388) (lf 46732801155093)) (node (lf 2751782919) (lf 7584211047) (lf 2751782919) (lf 2751782919)) (node (lf 12685107355) (lf 3211559) (lf 12685107355) (lf 12685107355)) (node (lf 6241787981) (lf 131951596797976) (lf 6241787981) (lf 6241787981))))))
set_option maxRecDepth 65536 in
private def p2516497 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a25bc1c504a1 0x8e412944b9865a 0xcec19082428977 0x12fe1908346897b) (w 0x13060ac807f02c9 0xd12261c0950155 0xc8c0b744c585fe 0x13260ac816e898f)) (q (w 0x132e04e809f0031 0x942266c3e9075d 0xa5c12d44cf8472 0x944190834289a3) (w 0x4e609c816c89a7 0x59a26ac0d50189 0xd6c1b644d782b2 0xe341e383b486b7))) (q (q (w 0x134a1b6c12303e2 0xe3a10bc2170436 0x6210dc12306be 0x91a1c7c41708ca) (w 0xa5c12c44658472 0x1366199834689a7 0x48a26dc329048d 0xbfc1a4438d871a)) (q (w 0x137e05e80c489bb 0x28420684510995 0x1386196833e8997 0x13341ed44e3831a) (w 0x139e18484e583e2 0xd1a274c28b04a1 0x13b60b684eb8646 0x462277c15902d9)))) (q (q (q (w 0x63419e44f1804e 0x13d60ac816289e7 0x3240628181032d 0x3261af835c818b) (w 0x10602080e70219 0x4361a783990375 0xcea0c0c1f1075a 0xc8c0b64197865a)) (q (w 0xd7e11682a486bb 0x76227bc0cf0545 0x33c0ce41d9835e 0x13ee0c6819c89f3) (w 0x130227ec18d0341 0xd4c00444ff831a 0x81419d435386aa 0xd3c1e982f486ab))) (q (q (w 0x135a280c1f1075a 0x1540f3450380fe 0x8be11782a68a0b 0x592283c32302c9) (w 0x142e0c6850982b2 0x5b21c4c3890245 0xec40f8450d864e 0x90c190833e8763)) (q (w 0x143e03f80b08643 0x22288c2770485 0x9521a7c34f069a 0x4341a64513812a) (w 0x8e4289410d8012 0x145604880ae869b 0xa9228bc07b0161 0xca412a45198622))))) (q (q (q (q (w 0x594191833e8a37 0x147e14584228a3b 0x13360f884cd0785 0x46a0bfc17f0329) (w 0xc1c1b6419580aa 0xc9415d4521860a 0x148e18f82b6864b 0x952292c32d0685)) (q (w 0x3240044325864a 0x1a603180688193 0x76a293c32d0689 0x6b40de41db835e) (w 0x6f617282f6835b 0x41a17ac2e505e9 0x6940dd410781c2 0x7460d381d08377))) (q (q (w 0xc220e7c1a7039d 0xba415542f785ce 0x3c606f80f08557 0x85a06fc0df01e5) (w 0xb9c29040f38522 0xc261ac8008842f 0x221a8c3510011 0xe14091400986ae)) (q (w 0xd661c3812286af 0x7c2091c38b0245 0xebc0f84385875a 0xe2e1d981f0870f) (w 0x7c21d6c3b503e1 0xf3415541f1876e 0xece1e882aa875f 0xaaa1dac3cf0555)))) (q (q (q (w 0xf9c1d142ab8796 0xd5e1f383568747 0xaaa1c2c3e70709 0xfa41bb42ab87ce) (w 0xd461f4835086ef 0xe1a1acc3e906b1 0xf941bc438787d2 0xe6e1f2839a86f3)) (q (w 0xeba1d3c3e5074d 0xf7c1ce43af87ca 0x261ef8008873b 0xe2a091c3df0245) (w 0xf1c1cf438b87be 0xea61e383a8873f 0xf121dbc3c70771 0xf1c18443b9878e))) (q (q (w 0xeb61e383ac8613 0xe0a1bec39706f9 0xe5c1b34383872e 0xe4e1cb839286cf) (w 0x620fac1f50031 0x68c00c439788ba 0x6be0d780188347 0x620f9c1f30031)) (q (w 0x112c00c41f783ee 0xf1e2278018878b 0x621e5c4690031 0x114400c43cd88c2) (w 0xf4622c8018879f 0x621efc3f50031 0x10cc00c43e588aa 0x5e00b81f88033)))))) (q (q (q (q (q (w 0x7e2007c00f03f1 0x104c1cb40138026 0x68e20381a283f3 0xed21cbc0e50765) (w 0x39415543b381ca 0x39607283ae8557 0xf1a1d7c4090789 0x10641e543b58816)) (q (w 0xf2e20a83cc878f 0xf421e6c40d079d 0xfc41ef43cf8822 0xf7e20783e487a3) (w 0x10f200cc4050031 0x7a21f2c44305fe 0x136c0b243e7845a 0xfd6046835287d3))) (q (q (w 0x6f2204c28709b1 0x5ba0dec3ad07ae 0x1056046840b82be 0x10ce13882870545) (w 0xe52225c32902dd 0xdb20c9c1930246 0xa84180833504ee 0xe562048349068e)) (q (w 0xa9a227c2ff056d 0x2441fa44518452 0xbac19e84ae87eb 0xbac19d445585ca) (w 0xcc6198833e88b3 0xd2222ec1370689 0xb9c1a24461826e 0xd7422e446985d6)))) (q (q (q (w 0xc9c15d435d826a 0x136e09a81728577 0x1162290c1790655 0x61c198445985ca) (w 0x13403e80b08663 0x14ae10c82b68a53 0x14b617582e70685 0xd0a297c335068d)) (q (w 0x14c614682a50422 0x462299c0550161 0xa341a345358046 0x14e619a83448a6f) (w 0x12f60fe82010979 0xcfa29dc3e305ed 0x61c0ce453d865e 0x5040a3838c8a7f))) (q (q (w 0x3c00983cc8a83 0xdb2248c491002e 0x8ec12145438a5e 0x151e275816e8a8b) (w 0xeb22a4c1010231 0xec22a5c28d050e 0xa9a2a6c28d050e 0x70c295422b8456)) (q (w 0x6ec1cf83d68a57 0x914097802505ea 0x153e081816c87af 0xc241fa810502e1) (w 0x13421fac38d0712 0x2da268c2610142 0x8540e740b78142 0xc0c19a836c8aa3))))) (q (q (q (q (w 0x9441a48347042a 0x22402f80b28aa7 0x155603f824480bf 0x912079c0f30439) (w 0xcaa10ec26504d6 0x33c055426b865a 0x15660ac832a8aaf 0x9522adc1ab0352)) (q (w 0x9aa2aec1a9034e 0x6a4218846702b2 0x43c0ba41a98356 0x157e0a6819e84d7) (w 0x96e12b803f04b5 0x13120e9c1d304b1 0xa2c25c4259865a 0xa5405181d28ac3))) (q (q (w 0x74e04a84c88147 0x58a14ac14f062d 0x69c2274563831a 0x1fc261444f8356) (w 0x3c00b83b48987 0x9522b2c4830026 0x9940f845678472 0x25425d45698412)) (q (w 0x1e404080c88ad7 0x4c00b83d08adb 0x12922b7c3fd001e 0x492252c2cd05a6) (w 0x3242b4417d82fa 0xcfc0b2833d0046 0x64419f457182c6 0x15d612085088ae7)))) (q (q (q (w 0x6440b1812d0681 0x5c401b82548aef 0x3840b645798132 0x8140f140e181c6) (w 0x114613b845081c7 0x135a2bdc3330655 0x6ac1d9457d80e6 0x3960d580e48767)) (q (w 0xaaa1cbc1ab072d 0xb942b441ab8356 0x6f617281bc8557 0x7c225ec27d0979) (w 0x4322b4c27104ee 0x5e40b6410d81c2 0x4dc28682b88aff 0x25c0af81708a1b))) (q (q (w 0x9f41aa824282e3 0xd3c1b2808286ab 0x49c06f458181c2 0x25c04c85808b07) (w 0x4ec18b4585812a 0x4a40de4135826a 0xcfa2c3c313062e 0x4c40be4589831e)) (q (w 0x135405f80c1027e 0xcc04d40c7818e 0xd0a098c16f02da 0xd1209fc333051e) (w 0xeac0e7417d898e 0xa3c148836c8687 0x38410b44c781c2 0xe560708394842f))))))) (q (q (q (q (q (q (w 0x221a7c0e1069d 0x3841a8400981c2 0x32607080c886a3 0xc221a9c0e106a5) (w 0x3841c6430981c2 0x86e070821a871b 0xd5a1c4c0e10711 0x3841ac435781c2)) (q (w 0x48e070812286b3 0xdb226ac0e10a85 0x3842a0436d81c2 0x64e07081928a83) (w 0x154a1fac0e107e9 0x3842b8454381c2 0x386070856c8aa7 0x15b61848381020d))) (q (q (w 0xf722b8c3090719 0x8540e382f706a6 0xdea2c5c4b709d2 0xd222c6c0f10612) (w 0x8b418b458f8522 0x3c00983de8b23 0x7c224cc499002e 0xb8418d45938192)) (q (w 0xe141dd827e8637 0x594011858c8b2b 0x4ec277458d82c6 0x9d41b685270b2f) (w 0x16660c8818904fa 0x166e14881c104a1 0xbda2cec06d0b01 0x6cc2c9459f826e)))) (q (q (q (w 0x168e07b82c48b43 0x2ca2d2c0f70581 0x13bc04581130afa 0x2ce022815902de) (w 0x15f61d883a7039d 0x5b22d3c0e50761 0xd122d4c1590202 0xbcc1b645ab842e)) (q (w 0x16be080811a8b5b 0xd0a2d8c1bf0585 0x32c06243438192 0xfc01d80c48b67) (w 0x2542258512807f 0x112e0c684b0818b 0x16d61bf812b06b1 0x86a2dbc24f02e5))) (q (q (w 0x5b22dcc1850316 0xc9215dc1010576 0xcea192c1cd0132 0x67a2ddc32f04ea) (w 0x47201fc03f0196 0x16dc27645bd80aa 0xf8a15dc1010576 0x9e427145b78436)) (q (w 0x170607481628b7f 0xcf22e1c1610341 0x63427a45c5865a 0xf4e1ab83d28b8f) (w 0x11040c684c10905 0xc5a1fec4b107fa 0x7a22e4c20f0602 0x24c06445cb80aa))))) (q (q (q (q (w 0x741a945cd811e 0x17460a5819a8b9f 0x174e18b81290625 0xe2e1c583bf0501) (w 0x9dc15345d58406 0x17661ac837e8baf 0x41a2edc1ff0631 0x148c26245d98bb2)) (q (w 0x7c1a9452385fe 0x5c408b811b0132 0xbdc2cf813b02e6 0xb8c1d8838707b6) (w 0x8e41aa45dd88b6 0x178619a84c48bbf 0xaac01980e10b29 0x5bc1a2821904ca))) (q (q (w 0x56427784b90a12 0x63419e84e10412 0x116c17184b1065a 0x8540f842ab8882) (w 0x178e07b81728963 0xe522f2c12702c5 0x62c24185430452 0xd24204819b0606)) (q (w 0xa2c22d82e3097e 0x10ac220814f0556 0x120e06a83fc8453 0x162c11281b503d1) (w 0x13a410a84750bba 0xd2420480b30452 0x13bc04b80f9097e 0x120c0ba82bb0a8e)))) (q (q (q (w 0xa2c1fe845b0856 0xae2059c4410556 0x3bc0b14175863e 0xdfc1ac83510316) (w 0x13a409d82b5020e 0x25c04c84bf0692 0xb8c0ac854709de 0xaac145852f08b6)) (q (w 0x2ce22080b3021e 0xc92077c27b0455 0x4440b141b5820a 0x8a60ac819b09de) (w 0x26098800906d5 0x58c019806d0046 0x56428484c909de 0xff4052845b0882))) (q (q (w 0x2ce220844b0166 0xd4a115c0d10abd 0xb0425142ab8102 0x13bc07b8475059a) (w 0x2cc16382ed0882 0x24c05640b3895a 0xdc08d42b9808e 0x94401a859c85c7)) (q (w 0xbb60d482390976 0xcaa0e6c1cd04a9 0x854292432584d2 0xa021b5c29104a2) (w 0x11c17143fd83de 0xb8e2e680c904aa 0xa44215c59f0a71 0xf7421583888883)))))) (q (q (q (q (q (w 0x10ae13a853c87bb 0xa2405585cd0ad1 0x112e11c8245053a 0x11c12a80370231) (w 0xc4c25440478126 0x3242c1804688b7 0xd0a023c37d05c6 0xb9c07f81f10366)) (q (w 0xa3c15d817d02e6 0x8e412a82130aba 0xaa6154849685c7 0xdf608c85830235) (w 0x11d601081e10219 0x84c01081e10301 0x2c20f0c255015a 0x914225829d0042))) (q (q (w 0x782225c239048e 0x15ac10e8483812a 0x91c1018429083a 0x782251c239048a) (w 0x91c10184bb043a 0x5ca0f0c239048a 0x10fc24144ad856a 0x56c1954483834a)) (q (w 0x78423a82eb05d2 0x7c2056c255015a 0x87c10780cb0552 0x15428282630162) (w 0x23c12785cd021a 0xae414180a50496 0xae424180ad034a 0x80c0d2826f043a)))) (q (q (q (w 0x15ac11c8245048e 0x3fc2e581ce811f 0xaec121817303fe 0xeac14782e303e2) (w 0x8e42898213012a 0x1fc2188047087e 0x7c2056c23900ee 0xa3c148832d0bbe)) (q (w 0x23c056856a8197 0x91c0db8434811f 0x2b6047823900fa 0x474056819902d1) (w 0x1342948247004e 0x13611c808f00fa 0x90c0fe80cf054d 0x1dc02381f10ad2))) (q (q (w 0x10c421f844b00fa 0x15ac14282890472 0xa742614047809a 0x15ac023807f048a) (w 0x12c2023c239009a 0x1361a3834904d2 0x11c20d807f0945 0x73c159832a811f)) (q (w 0xa040f78269027e 0xe641cd83a3077a 0x6a408681bb00e2 0x2b612880350406) (w 0x7040f880970191 0xcac0b5837c827f 0x9a409f80ac82b7 0xd410181a9068e))))) (q (q (q (q (w 0x2b611c84bb04a2 0xea415d85510691 0x9c08e852f0a82 0xd405681b70042) (w 0x12e425d823904a2 0xdec134815a815b 0x13c4086413f872e 0x56e23a81c50202)) (q (w 0x6660db81c10b25 0x8e412280ad048d 0x324184813e815b 0x11d411c81b70332) (w 0x80c01a809702b6 0x2b629680ac827f 0x163a026c0c90099 0x25c0ad857d042a))) (q (q (w 0x80c138813f006a 0x6a425d823904a2 0x91412380ad087e 0x7429a40ad8472) (w 0x74011811c827f 0x51c2db859e82b7 0x4ec176815b029e 0xaec1a484ed042a)) (q (w 0x14bc296823904a2 0x10a056c0ad011e 0xcaa021c06300b6 0x5a202dc2eb05d2) (w 0x59a031c0eb0316 0x80c026802709d6 0x62c0cd404d848e 0xd4c18483890a82)))) (q (q (q (w 0x87e19981f083df 0x98e1a48347042a 0x25c08684d90331 0x80c25d8251006a) (w 0x6a411c8245048e 0xc026410d8a5a 0xd40d48245021a 0x14b425d823904a2)) (q (w 0x13bc07c81ee809b 0x94401a81a90a5e 0x20429684bb0472 0x2b402680ad00f2) (w 0xe740e081ba809b 0xa041dd83bf070a 0x7142d340ad8406 0x72c0d5410d8382))) (q (q (w 0x4340dd81810732 0x80c05683390656 0x9f413a83b0821b 0x7060f583fc8333) (w 0x7ae08b80f90711 0x7be04080ed09ad 0x62c0c2854103d5 0x66a0f5c15902c6)) (q (w 0x9a60ce80d3029a 0x9a2142c371031a 0x8242ed426982c2 0xa262e482650716) (w 0xeec12a8097069d 0xa2c1018281015a 0x7bc1228247043a 0x8e40ac857900b6)))))))) (q (q (q (q (q (q (q (w 0x16c13481ea815b 0xd3c1b783530612 0x5642bc80ad00f2 0x1340f781a90472) (w 0x2b6026828b011e 0x7ae0f885c905e9 0x39407e82170579 0x79a07ec3b106da)) (q (w 0xe5c0dd82bd0226 0x8140f542698742 0x150421585770682 0x8e402d818d0662) (w 0x32413441eb87b2 0x3f404b820f0432 0xce4086832b04aa 0x9e413e80eb0312))) (q (q (w 0x91c26b821d02ca 0x15e402d81ef048a 0xa12075c23902b2 0x3ac03c835304f2) (w 0x6a411c81590af2 0x7ac12140fd83de 0x1e4070830901fa 0x13404781a901d6)) (q (w 0x5642bc81ef015a 0xe7c1bd40ad8472 0xcc0f3837d0376 0x84c1078255005a) (w 0xcc12a402d8002 0xdec0e3804b06fa 0x401683ad0302 0x3ae04b840a805b)))) (q (q (q (w 0x4740a784410a81 0xf8406480270042 0xa4401683ad03e2 0x3f615d80eb08d2) (w 0x4640e7816b04a9 0x32401381b70042 0x8e41d980eb0656 0x8408c410d8522)) (q (w 0x860b880c9004e 0x91c101821d01f9 0x3f60d48239048a 0x6a40a7815b0b01) (w 0x84e00e81e883d7 0x322134c14f0631 0x3ac171817301fe 0xa060d480250b0a))) (q (q (w 0xf6c0ad814706b1 0xb9c0f582f70b02 0x5f40ae80ff01f2 0xa160d4816f02e6) (w 0x64c1b980d30339 0x39419583350246 0x5340b5805b07ba 0x56c08c8141028e)) (q (w 0x7ac2c2801d0046 0x3ac15d82850132 0x3f40d482390522 0x23e047804d015a) (w 0x3a07ec0b30249 0x2cc009400f8166 0x5e05980168027 0x20a059c0b3018d))))) (q (q (q (q (w 0x1602063c171027e 0x4b406f41198352 0x167a08bc1170247 0x56c26383450292) (w 0x3ac195858102ba 0x39407f80f907c2 0x6641b380c7075a 0x8e4065832d04fa)) (q (w 0x99402381a9015a 0x432023c10f009a 0x8601083a70202 0x82007c00f0031) (w 0x32c0cc83ad005a 0xa3c0d480ad0472 0xcb4087804d0522 0xb9c023402184fa))) (q (q (w 0xa0415d83450486 0x13411c8291065a 0x91a016c10f015a 0xb411c82450042) (w 0xa2c047402188d2 0x86087804d0042 0x384016c1590af1 0x5c009800e808f)) (q (w 0x3d417d82ac801f 0x8e4023401785c2 0xc8c2e082ac808f 0x1361a0833f05de) (w 0xe5a047c32302c5 0x49c0cd40ad8436 0xe32063c1630b1a 0x95207ac1850316)))) (q (q (q (w 0x3f2086c099038e 0x2ca092c15302aa 0x6141c640b98172 0x19c069413f8b1a) (w 0x27604e80b880cf 0xbdc121814b0511 0xd641f180cb0372 0xdfc1c1838706a2)) (q (w 0x4ec0ae8037020e 0x5f40b78173056a 0x79205cc23904aa 0x32e0db8247003a) (w 0x84a069c1b70b41 0x73c17b8247044e 0xd441d483e30372 0xdfc1c08383070e))) (q (q (w 0x85415a813b020e 0x25c1a484ed0666 0x94401a8021068e 0x3220a3c4bb0472) (w 0x2e20a4c07700fa 0xa44147828b0042 0x66a05cc0eb0352 0x5360c7833d0252)) (q (w 0x6940c04153865a 0x56e181834482ab 0x91a04ec0150139 0x8e406980cb0b0a) (w 0x15ea0b5c09901d6 0x5ac21a4171872e 0xa3c14880b9049e 0x66a05cc431028e)))))) (q (q (q (q (q (w 0x63419e8345061e 0x167c0cd416b865a 0x5c07e4181868a 0x64e22e819a81fb) (w 0x694148828f0ba9 0xd4c0cc41b98516 0x91c12180790102 0x7ae09580f0839f)) (q (w 0x5ba109c16702ca 0xa060ac824f849e 0x7c4142c1ff03c5 0x32c04b80c901a6) (w 0x8e4016828104aa 0xa4414780b90352 0x4e4033819e8197 0x62c09f406786ba))) (q (q (w 0x164033c067018e 0x7fc105837106c2 0xe2c1a9834f0612 0x6a412381cf0102) (w 0x16642ba413f82b2 0xa3c0d4813f0372 0x93c12a80970522 0x840ac802d0196)) (q (w 0x5c204bc2390172 0x4fe0db80d30192 0x564127834d012d 0x6a40a382990172) (w 0xa2c065846e812f 0x25e0d48147012e 0x7f40d4815900cd 0x34c0f88059040e)))) (q (q (q (w 0x84145828f0522 0xc2402382430aaa 0xd3c1b0835306e2 0x1e40d4802d0102) (w 0x2e411c8097048a 0x8623481a9028e 0x8ba02cc2590885 0xbc42d6406781a2)) (q (w 0x16602c843c812f 0x12e205cc1350ad9 0x141c27940cb8522 0xbf41614147831a) (w 0x6e6069824682e3 0xafa0e7c3d305e9 0x6fc0b841fd85ba 0x7fe113838a82e3))) (q (q (w 0x41a0dcc1a90371 0x2640e642078b6a 0x34e0d280d2839b 0x82e22182d50835) (w 0x7ae28181eb0981 0xbac1748559087d 0x93e07b8170845f 0x13ba12ac30901e9)) (q (w 0x51407a40f981f2 0xa2616785ae8503 0x15f2154c1a70685 0x6942ea42ad834e) (w 0x25e17280968567 0x1432059c0d50165 0x69c13142b98206 0x4fe0d2813e834f))))) (q (q (q (q (w 0x69a04ec0870139 0x14c05841a78a5a 0x3b40b34053819a 0x5cc01b82a884c7) (w 0x8e403e80950a26 0x93c1a442a981d6 0x93e14584e909da 0x2540f082910551)) (q (w 0xb3423741e18ad6 0x10f416684348553 0x56401680c68577 0x110c164843c818f) (w 0xb26164847085c7 0xba622182d30869 0x11da175c2d307ed 0x67a164c4a50592))) (q (q (w 0x5040cf42818502 0xa06140819c85db 0x5f417e85b10189 0xbc604a85e3012a) (w 0x62c0b481270341 0xa2c25f824e85ef 0xbee1698312849f 0x21208ec5c30239)) (q (w 0x2160d4834f06ca 0xce6042802302c5 0x14ea1a0c06d0109 0xce428443438436) (w 0xd4156433982b2 0x179201ac25104a6 0xb9c22d425382b2 0x714062434d85ca)))) (q (q (q (w 0xd96227845e86c3 0xdbe0a883570721 0x12a41a6822d08e5 0x12a4116834c86e3) (w 0xd4c0cc8084869b 0x81417a40858352 0xb0402082be8333 0x76e12d81da8083)) (q (w 0x81614683010691 0x5c6292817104a1 0x2ae057801d0155 0x15c2128c4db033d) (w 0x2ac057815d005e 0x1054128816f02e6 0xa3c1488594805f 0x8fc14784b68157))) (q (q (w 0xb0417e8526815f 0x39e208841901ce 0x4400a800d0769 0x80e1018284847f) (w 0xb1c2068021047d 0x133414940e781ce 0x96e268840e84a3 0x9e4270818d0809)) (q (w 0x39c11f841904b6 0x96e01083b481cf 0x3400a8011059a 0x5420b80e7075e) (w 0xa161f88011001a 0x220ddc39f0375 0x260ac80790102 0x101c28484ef020a))))))) (q (q (q (q (q (q (w 0x39c1428405047e 0x1e415542bf87e2 0x2400182128557 0x16a427781050262) (w 0xe241bc80f506b6 0x5642a78413080e 0xafc0c2818b01ce 0xfc4142823f080a)) (q (w 0x4140e482bc81cf 0xa1611e8244847f 0x5ac00c42bd80f2 0x10640088015001a) (w 0x3dc16283ce801b 0x5f40b982fd05fe 0x340d7825f0116 0x98405084d2802b))) (q (q (w 0x5614b801482d7 0x97c14184b9078d 0x15bc265800d035e 0x7dc00a8499019e) (w 0x92c00681f303ea 0x5f6265825e802b 0xafe24c835f075d 0xa5c1a485190931)) (q (w 0xbc045825f0506 0x68c0fc819f0296 0x7cc0fa81af03ee 0xafa017c015001a) (w 0xbc2b7801504c2 0x340fb81f503e6 0x6bc050825c802b 0x7d40f9802f0ade)))) (q (q (q (w 0xa0c00a800d03ee 0x92c0d7817c802b 0x7cc017856f002a 0x5600681f703ea) (w 0xbe03b807d0611 0x96a03bc00d0789 0x7d400a849105a6 0xe3c00681f703e6)) (q (w 0x1542a4400d80ee 0x4bc09481a0802b 0x1f6024851480ef 0x272045c2d90b79) (w 0x5fc061409d81aa 0x88c0ff40bf817e 0xf94116829481ab 0x5f621e82d10886))) (q (q (w 0x3e1198235001d 0x126027804906a5 0x91a0bfc02502a9 0x68e06f81b70046) (w 0x7420fcc1b30a21 0x7fe0f181e90062 0x8ce14682210541 0xa6014820d0359)) (q (w 0x145c03d801f09ad 0x6fc2d1811a841b 0xb5c2e581e50622 0xbf42d1423580aa) (w 0x46e0a782950236 0x10e2006c00d0795 0x139a12dc4370042 0x4dc187821904ca))))) (q (q (q (q (w 0x11540cd8347068a 0x138419684f30412 0x8242724137831a 0xcb4270833d0302) (w 0x864196833f04ca 0x5ca0c0c5270972 0x97604a80c50562 0x10f212fc0a70339)) (q (w 0xa540df82b50236 0x53c0ca805503ce 0x8d415a843c8237 0x3ec017423585fa) (w 0x9d419882450712 0xde41c284470476 0x4b4091837506f6 0x66a07dc431087e))) (q (q (w 0xd5c11d83370a42 0x37c1ba81ab070a 0x66a06fc431087e 0xc5409d80df0256) (w 0x53c2de819501f6 0x88c0f281b70366 0xa2402a82d303ce 0x8d206fc14f00aa)) (q (w 0x3ee18a831903ba 0x91a08dc30d0235 0xeac1c381490476 0xa240e84123874a) (w 0x89c11181dd0246 0xdc07d811b062e 0x10fc0a7819501be 0x15416980210862)))) (q (q (q (w 0x89c128403787e6 0xd742db40df8b92 0x80407140fb8b3e 0xd0a071c203032e) (w 0xb4400a411b85ce 0x260d48008802b 0x48e23c82cd094d 0x656201807f088d)) (q (w 0x6340d882410099 0x91422c817e809b 0xf5c2a2417f8486 0x7b413a842b0b76) (w 0xb9c0f041ab8472 0x6c6010834504ba 0x30c06e85630805 0x12ca061c07300fe))) (q (q (w 0x137a0eec47905a6 0x4e0ec80130076 0x5b401dc15905d1 0xcaa0ecc02101ee) (w 0xec02dc05b0b4e 0x6a40ec8171051e 0x177c16482af058e 0x840ee836b065a)) (q (w 0xa3c1d6403b8472 0xcac1d9817106d6 0x8e419685df045e 0x6a41578021058e) (w 0x3ac09f846483b3 0x166c0d48159008e 0x8dc034413f8472 0x17405f806102ae)))))) (q (q (q (q (q (w 0x1cc0ca826f01b2 0x6b42328243002e 0xccc0f881fb0366 0x166c09f83970ab2) (w 0xac005803b0472 0x76423c84af0352 0x2e0ac8109055e 0xb0c17c81d50025)) (q (w 0xbf40078125063a 0x2cc1a280bd0176 0x9bc06b83f3013e 0x119412180730292) (w 0x16c0f8815f01a6 0x5c42cd8283051e 0x10d4218832d0bbe 0x424005843f088e))) (q (q (w 0x8416382390496 0xac00882af0076 0xb0c099803e8017 0xbf4173811b01f6) (w 0xcb41578345029a 0xa0c147805b02ba 0xcb40b8836b0bbe 0xabc01082c70472)) (q (w 0xb64217400f8352 0xc2c007401188f2 0x2c01080110076 0x3ec2d9819e801f) (w 0x5b414182e702ba 0x42c25c8345029a 0x3c07b803d0072 0xcb4157803b0616)))) (q (q (q (w 0x2c008823906d6 0x1c42b3400b8042 0x3e1d882ad06a6 0x4e121826f0139) (w 0xf640cb857305e9 0x20403c80e1010a 0x1c40694017865a 0x77c13a856700b6)) (q (w 0x177c11c8465048a 0xa3c1a3402b8042 0x8e4086403983e2 0xc9c2ac8082807b) (w 0x55402d836708ca 0xcb41b585df0072 0x8e401e84730356 0x1c157803b0616))) (q (q (w 0x6c2000c001000a 0x24c2b381c7065a 0xaa000c0070002 0xdac1968465034a) (w 0xb1c17840058472 0x4c00c40078042 0x12e400d80250506 0x5c1b380eb0106)) (q (w 0x6a411780050072 0xcb42ef823906d6 0xfca002c2af0616 0x6a41578005026e) (w 0xec00380010016 0x6c04e83ae800b 0x16c1378283001e 0xdac2ef817f006a))))) (q (q (q (q (w 0x11cc0d583f7065a 0x400381a9000a 0xabc01d830b0472 0x87c01c40018016) (w 0xa405d80fc800b 0x58409980c30182 0x13bc06381070306 0x9bc039815901b2)) (q (w 0x2041a8837f0486 0x140d9846500f2 0x12bc08682d9027e 0x11e415782390b36) (w 0xec20c8011088e 0x1e00084670042 0xb1c00382f10805 0xaea000c0010042))) (q (q (w 0x115c002810d027e 0xdac250832d0bbe 0xb3400081230472 0x16640b240058042) (w 0x8e41b58159008e 0x6ac0bf81f10576 0xdac00284730892 0x4091832d0bbe)) (q (w 0x8411c803b0616 0x171409684f48003 0x9fc0cb40058322 0x1e1c283bb012e) (w 0x2e1978265067d 0x5ba007c2250bad 0x83c292401182f2 0x76c12b40138422)))) (q (q (q (w 0x6600084b4802f 0x13b425382b1099d 0xa2c01082c7049e 0x34a00cc019093e) (w 0x924122823b047a 0xa610a81e68037 0xe32015c51b02dd 0xbd42dd4039805e)) (q (w 0x110a01dc3d903e2 0xddc08b4037806e 0x74416283a501ee 0x78c028804b037e) (w 0xf611682af07ce 0x92201fc1b30b95 0x7a401880510232 0x8940d980e3047a))) (q (q (w 0x10c416c850103f2 0x4bc21f85370812 0x10dc13c833f0676 0x11e21a8445065a) (w 0xa1c2808225007d 0x10fc16c823309ee 0xcfc19d812f0862 0x10dc13c8445065a)) (q (w 0xc2c023841b086a 0xfe21d84470836 0xa740de833106d9 0x4bc01e83950366) (w 0x164413482fd0606 0x67c21a822d02fa 0x53c0cd82050812 0x10dc0108431087e))))))))) (q (q (q (q (q (q (q (w 0x10ec01f84430416 0xc6a01ec4450836 0x19c1a583eb02ae 0xbbc21a843b007a) (w 0x15fa01fc2fd032e 0xc0c04b82dd0b4a 0xbf401f844307ca 0xcb419f81970a4e)) (q (w 0x10d4119803d0862 0x66a01ec43b0812 0xf4223403f825e 0xf413c8446807b) (w 0x111201ec43b086e 0x421b404785d2 0xf422282610872 0x10e4268803c8097))) (q (q (w 0xf422284370002 0x46c099804080a3 0xbf410c818705b6 0x149c0a684b90302) (w 0xc2c218843f065a 0x68a020c447087a 0xca40ae835706ea 0xa240b681270282)) (q (w 0x1540208101002a 0xfcc20d8437087e 0x5621a844500a2 0x14c29f807d0071) (w 0xe6196814d019a 0xf2414981ed0075 0x5440c3819a8077 0xe401d83930436)))) (q (q (q (w 0x12e40a68307060a 0x10d4223832d0a4e 0xf414c8431087e 0x10f400a810f0616) (w 0x1441f984370496 0x149c25680c4802b 0x5421c8095088e 0x5602883f3087a)) (q (w 0xca4048821d0371 0x67c0b68173014e 0x105408d80fb0276 0x9d427340398432) (w 0xee090833104fa 0x86401d80390869 0x10dc293814d0972 0x10c421f8447065a))) (q (q (w 0xabc02883f30616 0x111401b8015802a 0x106a01bc437014a 0xde17e803703fa) (w 0x10d201cc16b0079 0xde01c83f3006e 0x16201cc015008d 0x96a01dc447002a)) (q (w 0xec01c8527006e 0x57402d4037888e 0x38c0158007049a 0x10e4000828f086a) (w 0xf414c8431087e 0xcb41578037037e 0x5422183010606 0x2d2003c4450972))))) (q (q (q (q (w 0x441c4402b8142 0x4620a80490152 0xfcc02580d90055 0x1cc0f380450022) (w 0x87400582f3061a 0x10c421f82510b76 0xc04181803d0532 0x92c25c80150886)) (q (w 0xdc0df843701c6 0x11141748007086a 0x1e2238527002a 0xadc008c31f0689) (w 0x1c21e83e505c6 0x111400a8037037e 0x5604683f4800f 0xae19a815d02f5))) (q (q (w 0xd6145836b0069 0xde24a80190911 0xc1c08182b90279 0xd7409e40398272) (w 0x124400085648077 0x154067850e807b 0x11602683208083 0x86a023c54b0501)) (q (w 0x11428e404b831e 0x22022c279031a 0x13bc0b380098066 0x5b2026c1590992) (w 0x260ac816f0012 0xfb2028c18d0451 0xccc12840598456 0x1761bd81ea80b7)))) (q (q (q (w 0xc5a030c2730545 0x23a033c30308ba 0x1dc0d084f3024e 0x1ec13140698316) (w 0x12e0c3804a80e3 0xbd2039c137000d 0x63419f84f30412 0x20e298836c80ef)) (q (w 0x23e11682ff0529 0x20a018c0310191 0x9ec13981290a7e 0x13cc06781930342) (w 0x20e196818d09c2 0xd12030c28700c1 0xfc18a40938b2e 0x12e4217403f8296))) (q (q (w 0x27603f8052812b 0x1a04fc22d05f5 0x1cc21740a789de 0x22039c2af083a) (w 0x19402b40a980fe 0x9241f3802f003a 0x9dc00781b306c6 0x4a42c38359071a)) (q (w 0x8fc04f8591012e 0xb2c20e8429085a 0x1084116842705fe 0xd6202bc287051a) (w 0xf0c18b83130252 0x10a41288293044e 0xbfc165824b083a 0x254136834480cb)))))) (q (q (q (q (q (w 0x25e039842705fe 0x109c04a805700ca 0x44295405780e6 0xbfc165809500ae) (w 0x109a008c073084e 0x5142c840578bc2 0x5d2032c2ff0596 0x109a033c067026a)) (q (w 0xbfc033406580ca 0x89c04b825080cf 0x10742148067041e 0x19421382cb0496) (w 0x25403980570022 0xc1c293842e8023 0x173a02bc073084e 0x38c11e81e90392))) (q (q (w 0xbd41248243097a 0x19616681970332 0x19413e82650b55 0x63c025838907b2) (w 0x14e2032c32d030e 0x54c28081cf0432 0x171400584e104fa 0x10b402b842f00ca)) (q (w 0x108420e84290022 0x107c0398427012a 0x428f84248017 0x10840058423012a) (w 0xcc264400b885a 0x158400c401189de 0x19611680d480af 0x4c182829101e5)))) (q (q (q (w 0x78c00e80308027 0x2441a7403183d2 0x7ac1ba816f011a 0x39204ac15900e7) (w 0x10ac1d88085039a 0xcb42ef855909c2 0x1e40408239031a 0x2160c685090196)) (q (w 0x674025845d033d 0x344077806103e2 0x16e40ce404b865a 0x8c1a0406185da) (w 0x25e26480110047 0x6a04fc1ed0525 0x17a004c0090022 0x6ac00c401b81b6))) (q (q (w 0x2ce17384e680bf 0x4a05ac2e50a01 0xb8400540138396 0x2f616f800a8177) (w 0x2a05fc1570015 0x404053400b823e 0x3405d82db079e 0x29e27f83b4801b)) (q (w 0xed41e38045000d 0x29c1e8400d801a 0x341ef816b008b 0x360d783c7000e) (w 0xf32053c0a501cd 0x29c1da800d00ae 0xf7c006803c80af 0x7cc0fb81f500ae))))) (q (q (q (q (w 0xf1c022838f014e 0x11741b7400d800e 0xdd400180f0807b 0x62c1ad83570136) (w 0x5940b380f5030a 0x5b4054816f020a 0x62c2e8400382b2 0x15e0428018808b)) (q (w 0x16540cb85890169 0x11bc0e280af01c6 0x9640098021065a 0xaa424f849708a6) (w 0x3ac2a94013893a 0x564196852f0312 0x24c0168559015a 0x8e41b58007000a))) (q (q (w 0xcb424b845308fa 0x135a002c49f0026 0x122a009c027004a 0x153c0014005800a) (w 0x904018402582b2 0x1940f4402780f2 0x924123801f0476 0x6a4040801309ae)) (q (w 0x3c41bc83d4805b 0x5617b80148063 0x1da032c2670649 0x7426b40318062) (w 0x7600983e7003e 0x6a400e822d0171 0x1de17583fe803f 0x155a03cc4ff094d)))) (q (q (q (w 0x6a4184802f011a 0x20604b85c6805f 0x5642a780150aad 0x2042854015819e) (w 0x14240c280148103 0x14ca00ac0cf041a 0x11a02ac055023a 0x12cc1af848908a2)) (q (w 0x2160d484fb069a 0x6740cf82b90b71 0x25e13c84788127 0x11e23b8473008d) (w 0x114402380970545 0x6a4042846b08ee 0x84c191803c808f 0x3d40db819f0286))) (q (q (w 0xbdc0ce81ff030a 0x10cc0f880270126 0xde41d382a7001e 0xc2c125854d0a96) (w 0x11a4146800f0352 0xa341258008810b 0x11c23480850536 0x1354230819e810b)) (q (w 0x49c27581628127 0x884049818b0342 0x3e0078433054a 0x2160d480850a5a) (w 0x1a429f804b0079 0x84a01ec32d09fa 0x1222025c35300da 0x6a401ec30b007a))))))) (q (q (q (q (q (q (w 0xf2034c28d0902 0x1a415282210902 0xf602381a9010a 0x2c402781a90129) (w 0x1204041404780fe 0x11c2448047089a 0x13ec23c403d807a 0x81c284403d807a)) (q (w 0xd2405480250b2e 0x5bc02684ef0066 0x11a414e852f02b2 0x8cc00440258496) (w 0xf41258469004a 0x962cb83488013 0xd42023c5bf08f1 0x2a41b482490026))) (q (q (w 0x5640d480110262 0x24023404f857a 0x1762004c03d019e 0x1bc00f4047808a) (w 0xcd40c2802b098a 0x5640b784ef0066 0x240408488803f 0xd22004c03d019e)) (q (w 0xd7409d819f053a 0x61409182af0bb2 0x2a402685090256 0x16fc2778011009e) (w 0xae004824b08d2 0x834048802f00b9 0xac03f80cf0aae 0x113409b84888057)))) (q (q (q (w 0x24015846b059a 0x9e01380628013 0xa3414e80610ad1 0x85c01385688057) (w 0xd2413b8271060a 0xac007852f053e 0x69c14f81e6804f 0x44c08885b9033e)) (q (w 0x13bc015804d0452 0x6a4125837101f2 0xa2017c04104ee 0x44c00780b3053e) (w 0xac02680270692 0xc2c07c846909de 0x6a41258041005e 0x3e13b82710012))) (q (q (w 0x3c020824b009d 0x6ec123400f8012 0x8a405484bf01ea 0x9dc07c81ef0056) (w 0x9e23981a90496 0x3e4114801104a9 0x9c0f782bd0053 0x2400781a908e6)) (q (w 0x9e2348028801f 0xae25a8279090d 0x1002017c1b70061 0xc625a848709fe) (w 0xae015849d09a2 0xea019c1c30525 0x12d201dc139026a 0x28a015c02b09c6))))) (q (q (q (q (w 0x4b4017403d84c2 0x6340a383e902d2 0x12ac2318056805f 0x124c2438031014a) (w 0x1fc017402b8056 0x5642cb803a805f 0xd7400885d88063 0x33c2778469033e)) (q (w 0x33c0ce818b030a 0x10612f81648077 0x9409a826d01bd 0x6142ec815b06ba) (w 0x13bc00880450082 0x125c169816f03a6 0x6a40ac803b0936 0x4402340258056))) (q (q (w 0x8b400f84ef0062 0x1dc1ff83fb07f2 0x164200fc02b004a 0xac16685970572) (w 0xc2407a84f8804b 0x33c03d807500fa 0x5641b880150a9e 0xc601582cd0352)) (q (w 0xc424d8259093d 0x12c0b74031803e 0x8fc29c838906f2 0x7417f80250ba6) (w 0xffc1fd83f9045a 0x6a400f82cd0062 0x12ca00ec02b02b2 0x33c02a814f0106)))) (q (q (q (w 0x7416c83710352 0x234013401f8056 0x53c04580ed0992 0x7c24d801d0352) (w 0x6a409b401f8056 0x4dc00f8402804b 0xb641fc808f0352 0x7c1ff802b003a)) (q (w 0x5640168072803b 0x6a4244802b05a6 0x13240468028803f 0x53c04580ed0053) (w 0xac234801f0352 0x16c26e401f804a 0x19c0ad8223044e 0xccc019402d85a6))) (q (q (w 0xee417f83450a46 0xb4c29c8349071a 0xb401f82ff0056 0xb4c1b2801d0532) (w 0x11a400f82ff0056 0xbc242401d83a6 0x7e00e84b3065a 0x7400f80510965)) (q (w 0x7e0128402803b 0x964201402d803a 0x7600e802d07fe 0x2a016c07908fd) (w 0x5b41f780f7017e 0x135c0748489013a 0x1222005c0bd02b2 0xb40bb800b00fe)))))) (q (q (q (q (q (w 0x3c23f400b803a 0x1c4014402d8056 0x2c0d484af02b2 0x27c1a4400b804a) (w 0x7940e182b50462 0xee4024801303d2 0x541c483f5076e 0x1054095818501ea)) (q (w 0x135c28484ef0352 0x11a416681590072 0xc2c005802b00a6 0x9540204013803a) (w 0x56401c816f0022 0x11a4166807500f6 0x4e00580130056 0x156c009401588ce))) (q (q (w 0x2c1b08015065a 0x62c129819a8017 0x56005801e8027 0x8a00ec00b0805) (w 0x142c27a80110152 0x74008c18d0992 0x3ac19c401d8016 0xac1668021036a)) (q (w 0x740058403031a 0x64235400b802a 0x2c23c401588da 0x1fc005846a8033) (w 0xfda00cc0190a16 0x1252005c0190016 0x2a00cc1a9026e 0x127a00cc01909a2)))) (q (q (q (w 0x6400580a50022 0x6a409b80368033 0x59200ec0190496 0x2c05281630046) (w 0x9200fc1590132 0x740048037055e 0x2aa00ec02b055e 0x138425c82e50412)) (q (w 0x8e0c681a90b8a 0x4264818d003d 0xdc0158561000a 0x2c0528002803f) (w 0x5642a7848f08f6 0x7600e801f091a 0x2c00fc0a50021 0x72012c01d0496))) (q (q (w 0x1222004c02b0012 0x92c00580a50006 0x640ac8039003a 0x7412584690012) (w 0xb3423c4003804a 0xc00e824b0032 0xe01280090056 0x2600185a90059)) (q (w 0x91c0e080650565 0x9c11e8285072e 0x11f41e081ef0556 0x8a40c285b90712) (w 0x3e42d4801101fe 0x125c0ac801309de 0x92c00580a50352 0x75c02140118006))))) (q (q (q (w 0xd6c098806b001a 0x6c07b822901ea 0x56427780f90142 0x3c004848100b2) (w 0x2c052826b0022 0x26015824b0006 0x984001826b016d 0x3e005800901ba)) (q (w 0x5ac14b81d7002d 0x21c044800d007a 0x2c0048261001e 0x13408a84ee8013) (w 0x92c00580a508d6 0xac001800905b2 0x7c006c0370013 0x342b0800b8016))) (q (w 0x8a007c009000a 0xa64006800b0042 0xd4002400b801e 0x402f832d06aa) (w 0x11b423584730472 0xb3c16a82d9002a 0x2401580030016 0xe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2516497 : (runProg 5 (evenMask 217) (s2516497,get4 s2516497 0) p2516497).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h63 h64 h78 h79 h91 h96 h100 h114 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2516497 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1908 37),(R Z3937 u124 124),(R u1 Z3 1)⟩,⟨Z479,(R Z2353 u14 14),(R Z4118 u106 106),Z479⟩,⟨(R u27 Z945 27),(R u63 Z2814 63),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u85 Z1487 85),Z3505,(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z39 1),Z2016,(R Z4023 u106 106),(R u1 Z39 1)⟩,⟨(R u79 Z545 79),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4148,(R u79 Z545 79)⟩,⟨(R u21 Z1050 21),(R u57 Z2924 57),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z3641,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z130 65),Z2135,(R Z4045 u90 90),(R u65 Z130 65)⟩,⟨(R u78 Z720 78),(R (R Z2642 u113 113) u123 123),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u32 Z1187 32),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1770,Z3749,Z1770,Z1770⟩⟩,⟨⟨(R Z296 u69 69),Z2256,Z4096,(R Z296 u69 69)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u114 Z2686 114),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1305,Z3351,Z1305,Z1305⟩,⟨Z1822,Z3824,Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1913 37),(R Z3994 u100 100),(R (R u1 Z18 1) u5 5)⟩,⟨(R u78 Z496 78),Z2387,(R (R Z4122 u106 106) u126 126),(R u78 Z496 78)⟩,⟨Z972,Z2829,Z972,Z972⟩,⟨Z1507,Z3521,Z1507,Z1507⟩⟩,⟨⟨(R u65 Z68 65),Z2025,Z4028,(R u65 Z68 65)⟩,⟨Z567,Z2483,Z4154,Z567⟩,⟨(R u21 Z1080 21),(R u57 Z2928 57),(R u21 Z1080 21),(R u21 Z1080 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3649,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z150,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z4079 u100 100),Z150⟩,⟨(R u79 Z775 79),Z2652,(R u79 Z775 79),(R u79 Z775 79)⟩,⟨Z1195,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191),Z1195,Z1195⟩,⟨Z1775,Z3757,Z1775,Z1775⟩⟩,⟨⟨Z404,(R u37 Z2284 37),(R Z4100 u126 126),Z404⟩,⟨Z883,(R u37 (R u21 Z2719 21) 37),Z883,Z883⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z3424,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1844 u44 44) u164 164),Z3868,(R (R Z1844 u44 44) u164 164),(R (R Z1844 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u37 Z1961 37),Z4004,(R u65 Z26 65)⟩,⟨(R u27 Z520 27),(R u63 Z2399 63),Z4128,(R u27 Z520 27)⟩,⟨Z990,Z2869,Z990,Z990⟩,⟨Z1518,Z3545,Z1518,Z1518⟩⟩,⟨⟨(R u1 Z92 1),Z2035,(R Z4036 u90 90),(R u1 Z92 1)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z2604,(R Z4159 u126 126),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1110 85),(R u57 Z3112 57),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1712,Z3665,Z1712,Z1712⟩⟩,⟨⟨Z157,(R (R (R Z2191 u44 44) u59 59) u171 171),Z4084,Z157⟩,⟨(R u32 Z797 32),Z2657,(R u32 Z797 32),(R u32 Z797 32)⟩,⟨Z1205,Z3319,Z1205,Z1205⟩,⟨Z1791,Z3774,Z1791,Z1791⟩⟩,⟨⟨(R u1 Z420 1),Z2330,(R Z4107 u100 100),(R u1 Z420 1)⟩,⟨(R Z906 u50 50),Z2767,(R Z906 u50 50),(R Z906 u50 50)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z3471,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3921,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u37 Z1972 37),(R Z4014 u126 126),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z532 27),Z2435,Z4136,(R u27 Z532 27)⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R Z2885 u64 64) u184 184),(R (R Z1013 u28 28) u148 148),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u32 Z1620 32),Z3632,(R u32 Z1620 32),(R u32 Z1620 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z2067 57),(R Z4040 u90 90),(R u65 Z126 65)⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z2616 u59 59) u179 179),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1141 21),Z3168,(R u21 Z1141 21),(R u21 Z1141 21)⟩,⟨Z1730,Z3694,Z1730,Z1730⟩⟩,⟨⟨Z165,(R Z2218 u105 105),Z4090,Z165⟩,⟨(R u79 Z810 79),Z2667,(R u79 Z810 79),(R u79 Z810 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z3325,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z1813 u100 100),Z3817,(R Z1813 u100 100),(R Z1813 u100 100)⟩⟩,⟨⟨Z469,Z2341,(R (R Z4112 u100 100) u126 126),Z469⟩,⟨(R u27 Z941 27),(R u114 Z2791 114),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u21 Z1452 21),Z3491,(R u21 Z1452 21),(R u21 Z1452 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3931,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 Z1910 37),(R Z3938 u126 126),(R u1 Z5 1)⟩,⟨(R Z480 u14 14),Z2382,(R Z4119 u106 106),(R Z480 u14 14)⟩,⟨(R u27 Z954 27),(R u63 Z2815 63),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1500,Z3506,Z1500,Z1500⟩⟩,⟨⟨(R u1 Z43 1),Z2017,Z4024,(R u1 Z43 1)⟩,⟨Z547,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4149,Z547⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2925 57),(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1659,Z3642,Z1659,Z1659⟩⟩,⟨⟨Z139,(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z4046 u90 90),Z139⟩,⟨(R u78 Z723 78),(R Z2643 u113 113),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u32 Z1190 32),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1771,Z3752,Z1771,Z1771⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z2273 u100 100) u106 106) u124 124),(R Z4097 u124 124),(R u79 Z331 79)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2700,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z3352,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1839 u44 44) u164 164),Z3825,(R (R Z1839 u44 44) u164 164),(R (R Z1839 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u37 Z1914 37),(R Z3996 u106 106),(R u65 Z19 65)⟩,⟨Z512,(R u63 Z2388 63),Z4124,Z512⟩,⟨Z981,Z2859,Z981,Z981⟩,⟨(R u32 Z1511 32),Z3522,(R u32 Z1511 32),(R u32 Z1511 32)⟩⟩,⟨⟨Z88,Z2026,Z4029,Z88⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z2511 u50 50),(R Z4156 u124 124),(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1081 21),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3651,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z151,Z2170,(R Z4080 u100 100),Z151⟩,⟨Z777,Z2653,Z777,Z777⟩,⟨(R u32 Z1197 32),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1782,Z3765,Z1782,Z1782⟩⟩,⟨⟨Z406,(R u37 Z2287 37),(R (R Z4103 u100 100) u106 106),Z406⟩,⟨Z894,(R u37 (R u21 Z2720 21) 37),Z894,Z894⟩,⟨(R u27 Z1355 27),Z3427,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R u37 Z1873 37),(R Z3901 u90 90),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1969 37),Z4007,(R u65 Z27 65)⟩,⟨Z521,(R Z2404 u15 15),(R Z4130 u124 124),Z521⟩,⟨Z992,(R (R Z2880 u64 64) u184 184),Z992,Z992⟩,⟨(R Z1525 u14 14),Z3551,(R Z1525 u14 14),(R Z1525 u14 14)⟩⟩,⟨⟨(R u1 Z102 1),Z2045,(R Z4037 u90 90),(R u1 Z102 1)⟩,⟨Z612,Z2606,(R Z4163 u126 126),Z612⟩,⟨Z1129,(R u63 (R u57 Z3117 57) 63),Z1129,Z1129⟩,⟨Z1723,Z3666,Z1723,Z1723⟩⟩,⟨⟨Z159,(R (R (R Z2193 u44 44) u59 59) u171 171),Z4085,Z159⟩,⟨(R (R Z799 u14 14) u15 15),Z2664,(R (R Z799 u14 14) u15 15),(R (R Z799 u14 14) u15 15)⟩,⟨Z1215,Z3321,Z1215,Z1215⟩,⟨Z1809,Z3810,Z1809,Z1809⟩⟩,⟨⟨Z459,Z2332,(R Z4108 u100 100),Z459⟩,⟨(R Z908 u50 50),Z2768,(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),Z3472,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155)⟩,⟨(R u101 Z1890 101),(R Z3923 u90 90),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩⟩,⟨⟨⟨Z35,(R u37 Z1974 37),(R Z4017 u90 90),Z35⟩,⟨(R Z534 u15 15),Z2437,Z4137,(R Z534 u15 15)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2907,(R (R Z1014 u28 28) u148 148),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z3635,(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z2070 57),(R Z4041 u90 90),(R u65 Z127 65)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z2618 u59 59) u179 179),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1142 21),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R Z1735 u50 50),Z3742,(R Z1735 u50 50),(R Z1735 u50 50)⟩⟩,⟨⟨Z172,(R (R Z2219 u105 105) u123 123),Z4092,Z172⟩,⟨(R u78 Z814 78),(R u114 Z2674 114),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R u57 Z1245 57),Z3326,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z1814 u100 100),Z3820,(R Z1814 u100 100),(R Z1814 u100 100)⟩⟩,⟨⟨Z473,Z2343,(R Z4114 u106 106),Z473⟩,⟨Z942,(R u114 Z2792 114),Z942,Z942⟩,⟨(R (R Z1470 u31 31) u157 157),Z3495,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩,⟨Z1905,Z3934,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1911 37),(R Z3984 u90 90),(R u1 Z9 1)⟩,⟨(R Z481 u14 14),Z2383,(R Z4120 u106 106),(R Z481 u14 14)⟩,⟨(R u27 Z956 27),(R u63 Z2823 63),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u32 Z1501 32),Z3517,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩,⟨⟨(R u1 Z44 1),Z2022,Z4025,(R u1 Z44 1)⟩,⟨Z565,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4150,Z565⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u57 Z2926 57),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3644,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z141,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z4047 u90 90) u124 124),Z141⟩,⟨(R u79 Z772 79),(R (R Z2646 u113 113) u123 123),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R u32 Z1191 32),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1773,Z3755,Z1773,Z1773⟩⟩,⟨⟨Z370,(R u37 Z2278 37),(R Z4098 u124 124),Z370⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u21 Z2710 21) 37),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z3412,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1842 u44 44) u164 164),Z3854,(R (R Z1842 u44 44) u164 164),(R (R Z1842 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u101 Z1938 101),Z3998,(R u65 Z22 65)⟩,⟨(R u27 Z515 27),(R u63 Z2390 63),Z4126,(R u27 Z515 27)⟩,⟨(R Z983 u91 91),Z2862,(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R u32 Z1513 32),Z3524,(R u32 Z1513 32),(R u32 Z1513 32)⟩⟩,⟨⟨(R u1 Z90 1),Z2028,(R Z4031 u124 124),(R u1 Z90 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u114 (R Z2590 u113 113) 114),(R Z4157 u124 124),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1083 21),(R u63 (R u57 Z3106 57) 63),(R u21 Z1083 21),(R u21 Z1083 21)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3661,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z155,Z2183,(R Z4081 u106 106),Z155⟩,⟨(R u32 Z794 32),Z2655,(R u32 Z794 32),(R u32 Z794 32)⟩,⟨(R u32 Z1199 32),Z3317,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z1785,Z3769,Z1785,Z1785⟩⟩,⟨⟨(R u1 Z408 1),(R u37 Z2290 37),(R Z4104 u100 100),(R u1 Z408 1)⟩,⟨Z897,(R u101 (R u85 Z2742 85) 101),Z897,Z897⟩,⟨(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z3428,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155)⟩,⟨(R u37 Z1875 37),(R Z3907 u106 106),(R u37 Z1875 37),(R u37 Z1875 37)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1970 37),Z4010,(R u65 Z31 65)⟩,⟨(R u27 Z522 27),Z2413,(R Z4131 u126 126),(R u27 Z522 27)⟩,⟨Z993,(R (R Z2881 u64 64) u184 184),Z993,Z993⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),Z3602,(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z103 1),Z2051,(R (R Z4038 u90 90) u100 100),(R u1 Z103 1)⟩,⟨Z613,Z2613,(R (R Z4165 u124 124) u126 126),Z613⟩,⟨(R u21 Z1130 21),(R u63 (R u57 Z3118 57) 63),(R u21 Z1130 21),(R u21 Z1130 21)⟩,⟨Z1725,Z3668,Z1725,Z1725⟩⟩,⟨⟨Z161,(R (R (R Z2194 u44 44) u59 59) u171 171),Z4086,Z161⟩,⟨(R u79 (R u78 Z804 78) 79),Z2665,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨Z1221,Z3322,Z1221,Z1221⟩,⟨Z1810,Z3813,Z1810,Z1810⟩⟩,⟨⟨Z462,Z2335,(R Z4109 u100 100),Z462⟩,⟨(R u114 Z922 114),(R Z2776 u50 50),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),Z3488,(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u101 Z1894 101),Z3927,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1983 u167 167),Z4020,(R u1 Z37 1)⟩,⟨(R u79 Z539 79),Z2439,(R Z4138 u124 124),(R u79 Z539 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2908,(R (R Z1015 u28 28) u148 148),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z3637,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z2074 57),(R Z4043 u90 90),(R u65 Z128 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2619 u59 59) u179 179),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R (R Z1154 u31 31) u151 151),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨(R (R Z1760 u100 100) u106 106),Z3745,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩⟩,⟨⟨Z175,(R (R Z2220 u105 105) u123 123),Z4093,Z175⟩,⟨(R u78 Z816 78),(R u114 Z2677 114),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3327,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1819,Z3821,Z1819,Z1819⟩⟩,⟨⟨Z474,Z2346,(R Z4115 u106 106),Z474⟩,⟨Z943,Z2806,Z943,Z943⟩,⟨(R u85 Z1475 85),Z3496,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z1906 37),Z3935,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u37 Z1912 37),Z3991,(R u1 Z11 1)⟩,⟨(R u78 Z486 78),(R u63 Z2385 63),(R (R Z4121 u106 106) u124 124),(R u78 Z486 78)⟩,⟨Z959,(R u63 Z2824 63),Z959,Z959⟩,⟨(R u32 Z1504 32),Z3519,(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z45 1),Z2023,Z4027,(R u1 Z45 1)⟩,⟨Z566,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z4152 u126 126),Z566⟩,⟨(R u21 Z1077 21),(R u57 Z2927 57),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3645,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z149,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z4048 u90 90) u126 126),Z149⟩,⟨(R u79 Z773 79),Z2647,(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u32 Z1193 32),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z1774,Z3756,Z1774,Z1774⟩⟩,⟨⟨(R Z376 u136 136),(R u37 Z2281 37),(R Z4099 u126 126),(R Z376 u136 136)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 (R u21 Z2716 21) 37),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z3420,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z1843 u44 44) u164 164),Z3866,(R (R Z1843 u44 44) u164 164),(R (R Z1843 u44 44) u164 164)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u37 Z1960 37),Z4000,(R u65 Z23 65)⟩,⟨Z516,(R u63 Z2394 63),Z4127,Z516⟩,⟨Z989,Z2863,Z989,Z989⟩,⟨(R u32 Z1515 32),Z3525,(R u32 Z1515 32),(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z91 1),Z2029,(R Z4032 u126 126),(R u1 Z91 1)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z2594,(R Z4158 u126 126),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R u21 Z1085 21),(R u57 Z3111 57),(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3663,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z156,Z2188,(R Z4082 u106 106),Z156⟩,⟨(R u32 Z796 32),Z2656,(R u32 Z796 32),(R u32 Z796 32)⟩,⟨(R u32 Z1200 32),Z3318,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z1788,Z3773,Z1788,Z1788⟩⟩,⟨⟨(R u1 Z417 1),Z2329,(R Z4105 u100 100),(R u1 Z417 1)⟩,⟨Z900,Z2753,Z900,Z900⟩,⟨(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z3469,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155)⟩,⟨(R u37 Z1879 37),(R Z3916 u126 126),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1971 37),(R Z4012 u124 124),(R u65 Z32 65)⟩,⟨(R u27 Z528 27),(R u79 Z2415 79),Z4135,(R u27 Z528 27)⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z2884 u64 64) u184 184),(R (R Z1011 u28 28) u148 148),(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),Z3613,(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩⟩,⟨⟨(R u1 Z104 1),Z2057,(R (R Z4039 u90 90) u106 106),(R u1 Z104 1)⟩,⟨Z614,(R (R Z2615 u59 59) u179 179),Z614,Z614⟩,⟨(R u21 Z1133 21),(R u57 Z3124 57),(R u21 Z1133 21),(R u21 Z1133 21)⟩,⟨Z1727,Z3670,Z1727,Z1727⟩⟩,⟨⟨Z162,(R (R Z2217 u105 105) u123 123),Z4089,Z162⟩,⟨(R u79 (R u78 Z807 78) 79),Z2666,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,⟨Z1227,Z3323,Z1227,Z1227⟩,⟨Z1811,Z3816,Z1811,Z1811⟩⟩,⟨⟨Z463,Z2340,(R Z4110 u100 100),Z463⟩,⟨Z936,(R Z2778 u50 50),Z936,Z936⟩,⟨(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),Z3489,(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124),(R (R (R (R Z1443 u90 90) u91 91) u96 96) u124 124)⟩,⟨(R u101 Z1898 101),(R Z3928 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2011,(R Z4022 u100 100),(R u1 Z38 1)⟩,⟨(R u79 Z543 79),Z2450,(R Z4139 u126 126),(R u79 Z543 79)⟩,⟨Z1037,(R u57 Z2923 57),Z1037,Z1037⟩,⟨(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),Z3639,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z2076 57),(R Z4044 u90 90),(R u65 Z129 65)⟩,⟨(R u78 Z719 78),(R (R Z2641 u113 113) u123 123),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u85 Z1169 85),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1765,Z3746,Z1765,Z1765⟩⟩,⟨⟨Z178,(R (R Z2222 u105 105) u123 123),Z4095,Z178⟩,⟨(R u21 (R u1 Z836 1) 21),Z2680,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z3328,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1821,Z3823,Z1821,Z1821⟩⟩,⟨⟨Z475,(R Z2351 u14 14),(R Z4117 u106 106),Z475⟩,⟨(R u27 Z944 27),(R u63 Z2811 63),(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u85 Z1481 85),Z3500,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z1907 37),Z3936,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2516497 ok2516497)
