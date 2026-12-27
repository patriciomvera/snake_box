import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766697) (lf 68725987057749) (lf 3342667)) (node (lf 2951695233922430500872) (lf 4094124085) (lf 127008828350631) (lf 126458065109076)) (node (lf 6241394709) (lf 1153027620231151776) (lf 2007253) (lf 6241394709)) (node (lf 1384489) (lf 6510223437) (lf 9408965512754617893054) (lf 1384489))) (node (node (lf 13221568645) (lf 12550856883) (lf 69825498701915) (lf 3187075)) (node (lf 12013756563) (lf 106115557138605) (lf 16712016041) (lf 1884262)) (node (lf 1297089473536073744) (lf 56630687948871) (lf 2056315) (lf 1297089473536073744)) (node (lf 1532077) (lf 51132995510293) (lf 3187075) (lf 1532077))) (node (node (lf 11208302727) (lf 34638307680295) (lf 9371954918371161194702) (lf 123156577386536)) (node (lf 954862087049461892) (lf 11732696719620923932718) (lf 131407143362735) (lf 954862087049461892)) (node (lf 95119098552453) (lf 1794253) (lf 68727664771132) (lf 95119098552453)) (node (lf 11611185293) (lf 14967038103) (lf 3293463) (lf 11611185293))) (node (node (lf 92918464454789) (lf 4228358203) (lf 1099008067021586628) (lf 117659958689846)) (node (lf 118209782145171) (lf 17114325175) (lf 2056439) (lf 118209782145171)) (node (lf 56627600613383) (lf 5436465223) (lf 69827176546366) (lf 56627600613383)) (node (lf 12819226791) (lf 8255168603) (lf 3244331) (lf 12819226791)))) (node (node (node (lf 1106053) (lf 797232803100295312) (lf 8389402717) (lf 3318163)) (node (lf 7674638256168252850316) (lf 4362575925) (lf 8781695141208057757862) (lf 139652204838996)) (node (lf 414364153214615564) (lf 5704884293) (lf 16712130791) (lf 414364153214615564)) (node (lf 468400752277356552) (lf 114912791199888) (lf 141304358969569) (lf 468400752277356552))) (node (node (lf 13221666949) (lf 32988906012708) (lf 69825364451415) (lf 116557896908816)) (node (lf 3556941843) (lf 864795044787683500) (lf 16980484301) (lf 2064508)) (node (lf 12953329809) (lf 117661570228358) (lf 8523833435) (lf 12953329809)) (node (lf 4094042157) (lf 50583239688212) (lf 3252619) (lf 4094042157))) (node (node (lf 11208417415) (lf 34088551858214) (lf 53332689952801) (lf 139649252048936)) (node (lf 1252030384766599174) (lf 140200686117051) (lf 1007715) (lf 1252030384766599174)) (node (lf 11342749829) (lf 6241787981) (lf 141304224522429) (lf 11342749829)) (node (lf 8707709976289488437388) (lf 16711868629) (lf 3244321) (lf 8707709976289488437388))) (node (node (lf 9887797121270329483268) (lf 8254873627) (lf 1099008066618687652) (lf 138550679928886)) (node (lf 1319063) (lf 35738356260913) (lf 2056403) (lf 1319063)) (node (lf 10847144907794660253702) (lf 7449731143) (lf 141304358985919) (lf 10847144907794660253702)) (node (lf 16040452239) (lf 14967087323) (lf 3277107) (lf 16040452239)))) (node (node (node (lf 1089541) (lf 3959857203) (lf 8389369933) (lf 3342691)) (node (lf 1543675923) (lf 8389140541) (lf 1908841) (lf 136353804124246)) (node (lf 999903581619568782) (lf 14295867589) (lf 17114783927) (lf 999903581619568782)) (node (lf 792726454291169416) (lf 5704933395) (lf 141304224751809) (lf 792726454291169416))) (node (node (lf 1543577607) (lf 103915996881045) (lf 140202833862875) (lf 136349106503696)) (node (lf 5704425477) (lf 35738356244535) (lf 1957999) (lf 139654889193596)) (node (lf 15101075617) (lf 7047094343) (lf 17114833147) (lf 15101075617)) (node (lf 3020201997) (lf 52232641372183) (lf 3326211) (lf 3020201997))) (node (node (lf 1122313) (lf 105015642841255) (lf 53332488618016) (lf 117659824472116)) (node (lf 14429642899) (lf 12953575599) (lf 811059) (lf 14429642899)) (node (lf 12148056197) (lf 14832771277) (lf 9445872513900345000124) (lf 12148056197)) (node (lf 7449485359) (lf 1843413) (lf 3260709) (lf 7449485359))) (node (node (lf 1216014783430647814) (lf 12819325083) (lf 56631493189671) (lf 123158187999296)) (node (lf 1269787) (lf 35738154827808) (lf 1728691) (lf 1269787)) (node (lf 127005338443943) (lf 14966972615) (lf 141304358756543) (lf 127005338443943)) (node (lf 26941189333009) (lf 1810525) (lf 3350935) (lf 26941189333009)))) (node (node (node (lf 4630683653) (lf 11289668611578937106450) (lf 139103053717709) (lf 3285391)) (node (lf 10134659219) (lf 8389107757) (lf 8121032745) (lf 1835104)) (node (lf 4362346513) (lf 1630279) (lf 2039929) (lf 4362346513)) (node (lf 1044931881915941000) (lf 14698602707) (lf 1157564759124213952) (lf 1044931881915941000))) (node (node (lf 4764917767) (lf 1098977826827436180) (lf 140202699612375) (lf 100066832859176)) (node (lf 14295408787) (lf 69823350956079) (lf 1648378493358686254) (lf 14295408787)) (node (lf 29139809902597) (lf 57179973926920) (lf 1144052860663316666) (lf 29139809902597)) (node (lf 12685025453) (lf 51682885550102) (lf 3293453) (lf 12685025453))) (node (node (lf 9740061023700435124228) (lf 1107989974220161174) (lf 23757373539) (lf 138550545711156)) (node (lf 12282159239) (lf 140200551866551) (lf 2056437) (lf 12282159239)) (node (lf 25841275035655) (lf 15906611405) (lf 2089087) (lf 25841275035655)) (node (lf 11879702695) (lf 1794139) (lf 3227943) (lf 11879702695))) (node (node (lf 11745222791) (lf 1548349) (lf 468430992672604198) (lf 138551351017536)) (node (lf 4093911067) (lf 141300197728433) (lf 16712114357) (lf 4093911067)) (node (lf 127005875298439) (lf 14966972559) (lf 9445881521099734106302) (lf 127005875298439)) (node (lf 11215908654132681342992) (lf 68725718605909) (lf 3195211) (lf 11215908654132681342992))))) (node (node (node (node (lf 155653) (lf 97318390276241) (lf 6510321749) (lf 3178833)) (node (lf 6493974569610265067656) (lf 68723570860085) (lf 131407143297191) (lf 1736788)) (node (lf 6241624097) (lf 1153027620231053472) (lf 2007221) (lf 6241624097)) (node (lf 468400752277372964) (lf 6510223377) (lf 141304359002361) (lf 468400752277372964))) (node (node (lf 10000375941) (lf 12282388627) (lf 53332690001999) (lf 3219847)) (node (lf 14161240211) (lf 139101174472885) (lf 136355080093864) (lf 138553901154406)) (node (lf 1319057) (lf 56630687883271) (lf 8523849851) (lf 1319057)) (node (lf 1532079) (lf 50583239802948) (lf 3195139) (lf 1532079))) (node (node (lf 13355786375) (lf 34638307680279) (lf 1843297) (lf 126455112319016)) (node (lf 1237015) (lf 11732696719070832541742) (lf 140203773255855) (lf 1237015)) (node (lf 11611218085) (lf 1794255) (lf 68726725247036) (lf 11611218085)) (node (lf 15906218149) (lf 14430036119) (lf 3326231) (lf 15906218149))) (node (node (lf 11342520453) (lf 4094124083) (lf 1099008067021586596) (lf 123157516910646)) (node (lf 12282159239) (lf 17114325167) (lf 2023651) (lf 12282159239)) (node (lf 56628540203047) (lf 6376005711) (lf 69827176415294) (lf 56628540203047)) (node (lf 11745419407) (lf 6376087579) (lf 3309867) (lf 11745419407)))) (node (node (node (lf 1204357) (lf 864788446912544912) (lf 68725718556749) (lf 3162467)) (node (lf 7674638256168252850312) (lf 68723839311925) (lf 9076843046387410583718) (lf 123159664394326)) (node (lf 855771900466610318) (lf 5704818693) (lf 16712130743) (lf 855771900466610318)) (node (lf 97318121824393) (lf 1728595) (lf 141304358969537) (lf 97318121824393))) (node (node (lf 13221798021) (lf 32988906012692) (lf 69825364418639) (lf 117657408552976)) (node (lf 5704425491) (lf 1135012671898730668) (lf 16980484269) (lf 2080894)) (node (lf 15100813457) (lf 126457663250566) (lf 8523833403) (lf 15100813457)) (node (lf 3288702989) (lf 9003002017000365523092) (lf 3260675) (lf 3288702989))) (node (node (lf 13355901063) (lf 34088551858198) (lf 53332622934096) (lf 100067638165556)) (node (lf 1252047976952643590) (lf 106115691372719) (lf 1007699) (lf 1252047976952643590)) (node (lf 99517413499013) (lf 7315529805) (lf 139104127525053) (lf 99517413499013)) (node (lf 1433647) (lf 1761493) (lf 3178789) (lf 1433647))) (node (node (lf 95117487743109) (lf 12819341499) (lf 1099008067021340836) (lf 139650191573046)) (node (lf 1319061) (lf 35738289143856) (lf 2056371) (lf 1319061)) (node (lf 10847144912193109417990) (lf 7449862223) (lf 141304358953199) (lf 10847144912193109417990)) (node (lf 8781505959783715618958) (lf 14967070875) (lf 3211583) (lf 8781505959783715618958)))) (node (node (node (lf 1409359877) (lf 3557187603) (lf 139103322218715) (lf 3178861)) (node (lf 3422724115) (lf 4094074925) (lf 8121032807) (lf 138552827412566)) (node (lf 999903581619536014) (lf 13758931077) (lf 16577781975) (lf 999903581619536014)) (node (lf 1044931881915957412) (lf 6107619411) (lf 141304224555201) (lf 1044931881915957412))) (node (node (lf 2617319431) (lf 846776247694688404) (lf 140202833862871) (lf 138548129792016)) (node (lf 5704687637) (lf 69823350956091) (lf 69826438291535) (lf 5704687637)) (node (lf 123708011454609) (lf 5436383241) (lf 16980598971) (lf 123708011454609)) (node (lf 7315234853) (lf 51682885648454) (lf 3350935) (lf 7315234853))) (node (node (lf 1140924423) (lf 100617327796375) (lf 17248821471) (lf 123157382692916)) (node (lf 1237127) (lf 140200686117039) (lf 679987) (lf 1237127)) (node (lf 810742502202318980) (lf 14027432077) (lf 9445872513899808129212) (lf 810742502202318980)) (node (lf 4228243495) (lf 2040021) (lf 3309861) (lf 4228243495))) (node (node (lf 9731956871) (lf 16845889723) (lf 61029808136231) (lf 126456722931776)) (node (lf 1270064576834265106) (lf 106115691421873) (lf 9224480056518695862450) (lf 1270064576834265106)) (node (lf 100616656707719) (lf 16040714439) (lf 140204578824415) (lf 100616656707719)) (node (lf 35737416605737) (lf 53332555817045) (lf 3227973) (lf 35737416605737)))) (node (node (node (lf 4630814725) (lf 12282405043) (lf 1008927827197329612) (lf 3309935)) (node (lf 10403094675) (lf 106115557187765) (lf 16712016103) (lf 136354475212896)) (node (lf 6509830161) (lf 5839118407) (lf 17249018101) (lf 6509830161)) (node (lf 385069) (lf 14430134419) (lf 1157564758855778496) (lf 385069))) (node (node (lf 4765048839) (lf 9002857884217955877012) (lf 17114587355) (lf 105564391079976)) (node (lf 12147925125) (lf 69823216705591) (lf 1648386740299874350) (lf 12147925125)) (node (lf 1315075283132653572) (lf 745549) (lf 2072701) (lf 1315075283132653572)) (node (lf 11879686285) (lf 14967038163) (lf 3244303) (lf 11879686285))) (node (node (lf 9731907719) (lf 1107986125593821334) (lf 1892579) (lf 139650057355316)) (node (lf 14429642887) (lf 17114325179) (lf 2007267) (lf 14429642887)) (node (lf 56628003282983) (lf 14832738445) (lf 69827243532351) (lf 56628003282983)) (node (lf 12819243183) (lf 6376104027) (lf 3309863) (lf 12819243183))) (node (node (lf 13892706439) (lf 35738222026805) (lf 495453140528185382) (lf 139650862661696)) (node (lf 4093861909) (lf 141300197728417) (lf 2072821) (lf 4093861909)) (node (lf 819750800968704134) (lf 16040714383) (lf 9445881521099733975230) (lf 819750800968704134)) (node (lf 106114751783081) (lf 6241869909) (lf 3244363) (lf 106114751783081))))) (node (node (node (node (lf 155655) (lf 106114751766673) (lf 68725987057741) (lf 3211601)) (node (lf 7674566190327676371080) (lf 8389107771) (lf 9076870068535266394310) (lf 136353669906516)) (node (lf 6241624085) (lf 1153027620096835744) (lf 16443416757) (lf 6241624085)) (node (lf 468396903785332744) (lf 12396644407632502292496) (lf 141304359002337) (lf 468396903785332744))) (node (node (lf 13221601413) (lf 837769598330101906) (lf 69825498701911) (lf 3277179)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 1941613) (lf 139653412798566)) (node (lf 1581217) (lf 127008023109831) (lf 8389615707) (lf 1581217)) (node (lf 12483674284) (lf 50583239802900) (lf 3219847) (lf 12483674284))) (node (node (lf 11208351879) (lf 30239992635415) (lf 53332690051153) (lf 1376296)) (node (lf 47832446984211) (lf 106115691405495) (lf 131407076245678) (lf 47832446984211)) (node (lf 99517145063557) (lf 14631420108) (lf 141304224768237) (lf 99517145063557)) (node (lf 15906349229) (lf 122609976533143) (lf 3244315) (lf 15906349229))) (node (node (lf 11342585993) (lf 4228341811) (lf 1062977070576468132) (lf 126456051843126)) (node (lf 14429905047) (lf 9371810785588751548590) (lf 2023635) (lf 14429905047)) (node (lf 56628540137479) (lf 7449747535) (lf 69826371108926) (lf 56628540137479)) (node (lf 16040452263) (lf 8255135771) (lf 3326251) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 1466419) (lf 6241820749) (lf 3228003)) (node (lf 7674638256168252833928) (lf 4362575917) (lf 9076870068535266164902) (lf 126458199326806)) (node (lf 999887088542466190) (lf 46734412128261) (lf 17114783975) (lf 999887088542466190)) (node (lf 97318121808009) (lf 5839167571) (lf 141304358772929) (lf 97318121808009))) (node (node (lf 7231862348606289805445) (lf 29140413874196) (lf 12913288357932669026382) (lf 126453501706256)) (node (lf 46732801122323) (lf 1135011022429913260) (lf 15906480301) (lf 138555109113976)) (node (lf 15101075617) (lf 5436399685) (lf 8255135803) (lf 15101075617)) (node (lf 7315267629) (lf 1761367) (lf 3293443) (lf 7315267629))) (node (node (lf 13356032135) (lf 30239925518358) (lf 53332622934048) (lf 105565196386356)) (node (lf 1237139) (lf 12953575607) (lf 1007667) (lf 1237139)) (node (lf 12148121765) (lf 6241755205) (lf 9445872513900345131228) (lf 12148121765)) (node (lf 3288719399) (lf 1843415) (lf 3195173) (lf 3288719399))) (node (node (lf 112711552868493) (lf 16845873339) (lf 1892455) (lf 116561118134336)) (node (lf 1220745) (lf 35738289143840) (lf 1859795) (lf 1220745)) (node (lf 100617059377319) (lf 14966989007) (lf 141304358887647) (lf 100617059377319)) (node (lf 1450033) (lf 14698569883) (lf 3309887) (lf 1450033)))) (node (node (node (lf 4630585349) (lf 3959873587) (lf 139103053766869) (lf 3342701)) (node (lf 3422740499) (lf 68723570810925) (lf 66527500754985) (lf 139652339056726)) (node (lf 999903581216882830) (lf 14295801989) (lf 16577781943) (lf 999903581216882830)) (node (lf 1044928033423917192) (lf 5839151123) (lf 141303956119745) (lf 1044928033423917192))) (node (node (lf 4764803079) (lf 1098981675319574692) (lf 140202833862863) (lf 139647641436176)) (node (lf 46732801122309) (lf 35738356211759) (lf 69826438291503) (lf 46732801122309)) (node (lf 1351717) (lf 57179973926980) (lf 17114816731) (lf 1351717)) (node (lf 7315365933) (lf 51682885648406) (lf 3178761) (lf 7315365933))) (node (node (lf 2751537159) (lf 855784546461073558) (lf 9445746397716005126304) (lf 126455917625396)) (node (lf 1499287) (lf 17114341567) (lf 67076786634802) (lf 1499287)) (node (lf 1368103) (lf 15906480325) (lf 9335178535360133824700) (lf 1368103)) (node (lf 7449468967) (lf 2040033) (lf 3326245) (lf 7449468967))) (node (node (lf 11745239183) (lf 12550824091) (lf 495453140528414790) (lf 1572928)) (node (lf 12550627475) (lf 141300197744829) (lf 16980582645) (lf 12550627475)) (node (lf 127005875314855) (lf 13893165199) (lf 140204578824383) (lf 127005875314855)) (node (lf 26941055115281) (lf 68725987057755) (lf 3342661) (lf 26941055115281)))) (node (node (node (lf 10000343173) (lf 12550840499) (lf 1826911) (lf 3342703)) (node (lf 14161191059) (lf 139101174472891) (lf 15638257833) (lf 138553498501216)) (node (lf 6510092321) (lf 6912925767) (lf 17249018089) (lf 6510092321)) (node (lf 163831125229612) (lf 981902380739747986) (lf 1157563659344150720) (lf 163831125229612))) (node (node (lf 9597689991) (lf 1098981675319459988) (lf 17114587351) (lf 116559507521576)) (node (lf 14295408773) (lf 69823216672815) (lf 140203773452495) (lf 14295408773)) (node (lf 1315079681447600132) (lf 181425459019852) (lf 68727664902236) (lf 1315079681447600132)) (node (lf 15906250925) (lf 14967038151) (lf 3211543) (lf 15906250925))) (node (node (lf 11342520455) (lf 1107989974220062870) (lf 15906660517) (lf 105565330604086)) (node (lf 14429905047) (lf 12819292335) (lf 2007251) (lf 14429905047)) (node (lf 30239321546759) (lf 15906480269) (lf 69826438225983) (lf 30239321546759)) (node (lf 11879702671) (lf 8255152219) (lf 3326247) (lf 11879702671))) (node (node (lf 13892968591) (lf 4362575931) (lf 131407277777095) (lf 117661971955796)) (node (lf 6241624091) (lf 869299194305052832) (lf 16980549845) (lf 6241624091)) (node (lf 1035923583082487942) (lf 1712209) (lf 9445881521099197104318) (lf 1035923583082487942)) (node (lf 97318524493969) (lf 8389369947) (lf 3260747) (lf 97318524493969))))) (node (node (node (node (lf 141838207991812) (lf 106114751733905) (lf 6510321741) (lf 3211615)) (node (lf 7674638247921714299016) (lf 35738221977645) (lf 9076870068535266394278) (lf 138552693194836)) (node (lf 270233571573268492) (lf 1613893) (lf 17114800375) (lf 270233571573268492)) (node (lf 468400752277372936) (lf 123159329751244) (lf 141304359002305) (lf 468400752277372936))) (node (node (lf 11074183301) (lf 1482805) (lf 69825498701903) (lf 3309947)) (node (lf 1220629) (lf 139100905971885) (lf 200118431744044) (lf 2031736)) (node (lf 1843361) (lf 127008023044231) (lf 8389615675) (lf 1843361)) (node (lf 3288703013) (lf 46734747664404) (lf 3227907) (lf 3288703013))) (node (node (lf 13355835527) (lf 34638307581975) (lf 53332690051105) (lf 138549740404776)) (node (lf 47832446984199) (lf 12953575611) (lf 139654017433774) (lf 47832446984199)) (node (lf 12148088997) (lf 5436448837) (lf 141304224653501) (lf 12148088997)) (node (lf 15906218125) (lf 9076798001593970114710) (lf 3277083) (lf 15906218125))) (node (node (lf 756683911430455428) (lf 8254906427) (lf 1099005867595432100) (lf 1490998)) (node (lf 118209782145159) (lf 1581121) (lf 2023603) (lf 118209782145159)) (node (lf 10846928735012546469894) (lf 6375989319) (lf 141304358985967) (lf 10846928735012546469894)) (node (lf 16040583343) (lf 4501428942933745877018) (lf 3178801) (lf 16040583343)))) (node (node (node (lf 9798992004) (lf 3691421747) (lf 8389369941) (lf 3309923)) (node (lf 1204243) (lf 68723839311917) (lf 9076870067985174806694) (lf 1753174)) (node (lf 999903581619568790) (lf 1459212463857246212) (lf 17114783959) (lf 999903581619568790)) (node (lf 128104984289417) (lf 6107603027) (lf 141304224751841) (lf 128104984289417))) (node (node (lf 1105927) (lf 32988905898004) (lf 12913288357382577635406) (lf 1179664)) (node (lf 3556941829) (lf 1564735) (lf 138554371571884) (lf 139654620758136)) (node (lf 12953329809) (lf 4765294601) (lf 13946306041455445753914) (lf 12953329809)) (node (lf 4094009381) (lf 52232641470535) (lf 3318163) (lf 4094009381))) (node (node (lf 7305658333200028598407) (lf 34088551759894) (lf 53332622835744) (lf 116560312827956)) (node (lf 12282159251) (lf 140200686117047) (lf 811091) (lf 12282159251)) (node (lf 11611185285) (lf 7315497029) (lf 9445872513900345131196) (lf 11611185285)) (node (lf 4228259887) (lf 2040023) (lf 3227941) (lf 4228259887))) (node (node (lf 112161729912964) (lf 12819325107) (lf 61029808365639) (lf 117660629778496)) (node (lf 87970997764232) (lf 35738289045536) (lf 1859763) (lf 87970997764232)) (node (lf 96218610196615) (lf 16040730831) (lf 141304358887615) (lf 96218610196615)) (node (lf 35737416622121) (lf 16846119067) (lf 3326271) (lf 35737416622121)))) (node (node (node (lf 2483200005) (lf 3691405331) (lf 139103322218701) (lf 3211631)) (node (lf 3025491222364862709779) (lf 8389107765) (lf 7047274537) (lf 126458870415456)) (node (lf 1318945) (lf 116561924366468) (lf 16577650871) (lf 1318945)) (node (lf 1044931881915957384) (lf 14295916691) (lf 1157564759124410592) (lf 1044931881915957384))) (node (node (lf 2617434119) (lf 1098981675319574676) (lf 17114603743) (lf 98967321215016)) (node (lf 12147925139) (lf 69823350956087) (lf 1648386740300070990) (lf 12147925139)) (node (lf 29140078370853) (lf 57179302821896) (lf 17114816699) (lf 29140078370853)) (node (lf 11879686309) (lf 47834259308566) (lf 3211529) (lf 11879686309))) (node (node (lf 2751602697) (lf 1107989974220161190) (lf 1859683) (lf 1474612)) (node (lf 1761431) (lf 12819325111) (lf 2023669) (lf 1761431)) (node (lf 30239724216359) (lf 13758931085) (lf 9445872510601273245884) (lf 30239724216359)) (node (lf 7449600047) (lf 136354475983060) (lf 3211559) (lf 7449600047))) (node (node (lf 13892722831) (lf 16845856923) (lf 495453140528414758) (lf 136352327729216)) (node (lf 119859250946194) (lf 141300197744817) (lf 2040053) (lf 119859250946194)) (node (lf 127005875364007) (lf 16040845519) (lf 9445881521099734106334) (lf 127005875364007)) (node (lf 35737416572945) (lf 6510321755) (lf 3162443) (lf 35737416572945)))) (node (node (node (lf 11074084997) (lf 12148170899) (lf 53332690034775) (lf 3252619)) (node (lf 14161207443) (lf 139100906021045) (lf 136904835915945) (lf 139653010145376)) (node (lf 53330676293649) (lf 5839052807) (lf 1153058410315284712) (lf 53330676293649)) (node (lf 1433773) (lf 1744981) (lf 3162371) (lf 1433773))) (node (node (lf 10134560903) (lf 1499191) (lf 17114587343) (lf 117659019165736)) (node (lf 14295670933) (lf 11732417495893935570990) (lf 140203773452463) (lf 14295670933)) (node (lf 99517413531813) (lf 1695949) (lf 68727664902204) (lf 99517413531813)) (node (lf 12684992677) (lf 16577716439) (lf 3277079) (lf 12684992677))) (node (node (lf 9731907717) (lf 1531963) (lf 15906709669) (lf 116560447045686)) (node (lf 12282159251) (lf 140200551833775) (lf 2007219) (lf 12282159251)) (node (lf 56628540153895) (lf 1695823) (lf 69827176546398) (lf 56628540153895)) (node (lf 16040468655) (lf 6376087635) (lf 3162411) (lf 16040468655))) (node (node (lf 927837190414786694) (lf 68723839311931) (lf 128108608413863) (lf 123159530176596)) (node (lf 4093911061) (lf 1153027620231151792) (lf 16980549813) (lf 4093911061)) (node (lf 1035927981531652230) (lf 6510223439) (lf 9445881518900173848766) (lf 1035927981531652230)) (node (lf 106114751783057) (lf 53332555767885) (lf 3293515) (lf 106114751783057))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x972359c31d0765 0x8f212ac25509ce 0x962119c23309be 0x148c2b1425d8436) (w 0x1ade1c683b48d6b 0x1ae629e84cb0745 0xb2616482d30349 0x154a35dc4cb0ac5)) (q (w 0xee22a9c55709b2 0x136c2354557863a 0x55c124446588ca 0x178409d819d057a) (w 0x169c2d085a90b96 0xbf2235c0070b3e 0x7a403f46bd8316 0x139c27784868d7f))) (q (q (w 0x1b0e266824a8d83 0x92a362c4d30769 0x14c42a646c7841e 0xe341d246c989fa) (w 0x2dc05d800e8d97 0x1b3e069800e8d9b 0x4b433c46d1819a 0xb440d246d38d3a)) (q (w 0x161c2a842c7858e 0xe341d946d58a62 0x162c2c186788daf 0x1ac42c8867a8db3) (w 0x188c2fc46d98db2 0x1b7616a810a8db7 0x1b5236fc5310aa1 0x1542370c2a309fe)))) (q (q (q (w 0x1b8e2c28531054e 0x962372c2e104a9 0x3ca373c51105c2 0x962134c3e504d2) (w 0x132c2af43e58a2e 0x1b72375c3b30dd3 0x14c42a746dd824a 0x1bbe15b85628ddb)) (q (w 0x32236fc5850dbd 0x139c11b46f18b7a 0x1bd610081a48de7 0xb0a37bc20f0459) (w 0xb0e26682110abe 0x1be627c84f50cb1 0x1a0a2d7c5af0b81 0x17fa2e0c657017e))) (q (q (w 0x67419e85e30c12 0x13fc15185508df7 0x49416a83028dfb 0x6742d985e48dff) (w 0x1c0628882588bcb 0xb34381c17304a9 0xbfe16482fe8e0b 0x8da383c4df04b5)) (q (w 0x16cc2e147098436 0x1c2e0db81a48b87 0x147a386c2d90349 0x1932387c5070b06) (w 0xe9a388c6530262 0x14a42b14713871a 0x1c5e09280ee8e2b 0x67238cc51104b5))))) (q (q (q (q (w 0x7ec0cb45e38bc6 0x1c7628b825a8e37 0x36438fc0cf001d 0x1c8e14b85408e43) (w 0x164433747258812 0x1c9e14b82890d26 0x922394c5230a81 0xa2c394472b856e)) (q (w 0x1cbe10782288e5b 0x1102398c355095d 0x42c1b883eb87d6 0x13342a047338226) (w 0x1cde269822a8e6b 0x185a39cc4250765 0x12e439dc33d0db6 0x1cfe09a81828e7b))) (q (q (w 0x1bba3a0c3070669 0x1bbe212872b099a 0x9223a1c28905e1 0x14c42bb4745841e) (w 0x178430f85a68e8f 0x70c2574749800e 0x6623a5c46108ce 0x1d3625781bd0386)) (q (w 0x6923a7c53909e5 0x15241d54751854e 0x1d4e11c823309e2 0x8dc14fc29f0ea1) (w 0x1d5603780868ea3 0x1c2d185a50de1 0x13cc2b482588b4b 0xabc12445698446)))) (q (q (q (w 0x1d5e20484508de3 0x1d2a3acc0f70229 0x86c11c475b862a 0x1d7e1c687388ebb) (w 0x118a3b0c3070745 0x47422847638952 0x43413882e48ecb 0x16cc2d842e58226)) (q (w 0x29610f80a48b63 0x66423381bd0e61 0xea22d9c14708c6 0x6fc0d24767814e) (w 0x97411c823705ae 0x88427947698436 0x1db616682588ed7 0x14f23b7c2210349))) (q (q (w 0xadc3a247718a46 0x1dd620e83b28ee7 0x100c3bbc0b30749 0x1dee1c184508ef3) (w 0x15da3bec4f70a3d 0xef628f84d9077a 0x9323bfc5370349 0x1dcc3364781841e)) (q (w 0x1e1627c851e8f07 0x169e2d485a7000d 0xe922d4c4f708c1 0x1ae23c3c22d09a6) (w 0x118c23384a5060e 0x1e262f2861c8d73 0x129a3c5c34f0a79 0xcf42fb85a10c26)))))) (q (q (q (q (q (w 0x1e3e3b782588f1b 0x86c11a479182ee 0x9ce13984f28f27 0x6923cac21f001d) (w 0x1d240ce479782e2 0x8dc0a887948e93 0xd5418b47998466 0x118c23380210f37)) (q (w 0x8627c81470b66 0x6722d9c20f0455 0x134412445e18bc2 0xe94265853c8f3b) (w 0x17ee2fd833c8f3f 0x1e523d0c29b0349 0x1e5611e8237028a 0xe8c3d1c4cb0a81))) (q (q (w 0x13ac0f085808f4b 0x160c35447a782f6 0x12b423147a98d56 0x1eb601382368f57) (w 0x8da3d7c40308a1 0x28411247b1837e 0x1ece25585548143 0x158a3dac4ab08c5)) (q (w 0xffc1d147b7899a 0x16842cf80068f73 0x168620183a48b3f 0x15e23ddc4030899) (w 0x1d842d447bd859e 0x27404c85688f7f 0x1e4c11b8027001e 0x10ec2c0409d8436)))) (q (q (q (w 0x129426587be8ad3 0xafa3dfc5430a82 0xcf42fc86230bd6 0x1b663af86d88f83) (w 0x1dcc33047c38cde 0x1f163af865a8ee7 0x1de23e3c5310af1 0xacc3c447c9871a)) (q (w 0x157c2b181d70972 0x6942a2876a8f13 0x5c414f87948f97 0x86c3a847cd89ea) (w 0xc54233475182f6 0x1e6627c87988f9f 0x16023e8c4250899 0x1cd411547d385c2))) (q (q (w 0x1f56106822a8e6b 0x1cca3ebc2970455 0x148c39247d9859a 0x18fc21286488fb7) (w 0xe5c11184f28fbb 0x1f7e16d8580872f 0x196432885830f89 0xf3c1e983190c9e)) (q (w 0x1bbc3af865e8c9f 0xf3c34787a90f8b 0x1f843e1866c8fc3 0x16443e6875102ee) (w 0x1b341e7831902aa 0x100c2254751809a 0x1b6636c86868f87 0x67c0d182ab0f31))))) (q (q (q (q (w 0x8417386cd02f6 0x11fc02683190db2 0x33c1ce40218902 0x9ac136825d09e6) (w 0x1d7411b81bf034a 0x1a4c010821b02ee 0xd0c32786cd0ea2 0x13428483cf0652)) (q (w 0x147c1e986f90902 0x8637c847f0a12 0x1b2a136c0a30739 0x1d7c3d4464f8806) (w 0x1b661e786930632 0x118c3da839d0f95 0x1be618b802b0016 0x884005839d09e5))) (q (q (w 0x151425581a502a6 0x151637c846108ce 0xcfc0bb82270db2 0x13419484f70686) (w 0x840ba8481079e 0x1a1a36cc47f0a12 0xd0c27b86d90a8a 0x1341e78329067e)) (q (w 0x840ba8177044e 0x1df4284847f0902 0xca22a2c47f0a12 0xf4c2a246d9879e) (w 0xc640aa87c48a8b 0x841e981550ee6 0x1ba2a2c3cf0a8a 0x48c045808900be)))) (q (q (q (w 0x19bc3af866c8113 0x15141e9851f0b22 0xf3c23f83190a12 0xf4c3e486888a8b) (w 0x147c2c186950042 0x11fc28483cf0a8a 0x1f241e986868a8b 0xf3c01085450d26)) (q (w 0x2cc115402189ee 0x14419c4545852e 0x1d4605383a48df3 0x1c8e01084010e45) (w 0x28429c826d09e5 0x9b6399810d04e2 0x1c8a3b9c3710651 0x19b2391c0210a46))) (q (q (w 0x113408b811d0fb2 0xf3c19483750812 0x84221804d07a6 0x9b409287828f33) (w 0xf3c194834306ea 0x1340aa83d30cbe 0x1b62136c2270886 0x1e641368371009a)) (q (w 0x13dc29d84810a12 0x19f2136c7230042 0x109436cc3d3079e 0x1d3a136c72304da) (w 0x9d42794723844a 0x9bc139474f84ee 0xe74391874f0222 0xd0c1ba80d5019a))))))) (q (q (q (q (q (q (w 0xf4c1e780e90652 0x14ec240804d0a12 0x9b427b82270042 0x1341e2877281d3) (w 0x1a52074c26d01d2 0xf4c1e786890f92 0x1b6c30340e981d2 0x1efa136c42f067a)) (q (w 0x9be200866f0516 0x14dc0bd82d90b01 0x14dc3ef42738346 0xf16031800e85b3) (w 0x9ba03fc1e300fd 0x1204074858b0f92 0x19b2074c02108fe 0xf4c341426f87a6))) (q (q (w 0x195c1e780e9085f 0xbd43ca817a81d3 0x1b6e02681e1059a 0x3341ce874f01ed) (w 0x49436d81110226 0xf4c29d84430b32 0xdc41a184f90d9a 0x446026832906ea)) (q (w 0x44236dc2a10f41 0xf3c28480e90902 0x6fc15541118042 0x1d7404e82730e47) (w 0x1204026850902ea 0x2762c584f90906 0xaaa139c1510471 0xf1216cc2d90a76)))) (q (q (q (w 0x5ec11c8199043e 0xb640cf81bf0372 0x1e9c11b41bf8d9a 0x162c04e81bf0f2a) (w 0x8429d84830222 0xca41b884f90d9a 0xf3c284847f01d2 0x68c1554021809a)) (q (w 0x14243be409d833e 0x1a7a010c02108fe 0x1dcc2bb40e987aa 0x3a428f83bd09b2) (w 0x4d41174111809a 0x142408841bf88ce 0x446010848308fe 0x3a216cc35508c5))) (q (q (w 0x8434c40e98042 0x3a608880e90b12 0x1502088c1550f01 0x103c36543bd881e) (w 0x11d2240c0b308ff 0x1b6a3aec3b7099e 0x1dce181830103fe 0x1e0e2a7845f0469)) (q (w 0x153c27581b70469 0x103c1d24795837a 0x1e8603a808a8f33 0x142424d845b0915) (w 0x1ea625f81a48f4f 0x1eb610d87ad0f25 0x1efe18281b70465 0x1f162a085230d5d))))) (q (q (q (q (w 0x126c28f47cb8b1a 0x1f6621b857a8f9b 0x96a3e6c5090f99 0x131a3efc04b009a) (w 0x12d437d47e186e6 0x133c23c47e38966 0x1f9e0af847a8fcb 0x123a3f4c5230abd)) (q (w 0x1fb625887eb8632 0x8e411b826b0e45 0xb1c0ec83028e47 0xb1a3f7c2a10db6) (w 0x1fc61808305040a 0xb1c0ff807503d5 0x1fc415086db0fde 0x1fce3f283b68fdf))) (q (q (w 0x11e23fac40f0e51 0xb140d247f78632 0x144416782568ff3 0x7400f82328ff7) (w 0x7e2528468803b 0x1c2a3fec31d0d1d 0x29c3cc470b83b6 0x2006021848a8fff)) (q (w 0x8dc11e821d0e15 0x13bc11a423d860a 0x13bc11c480389b6 0x16c4003480589b6) (w 0x136426b87bc8b63 0x201e0bc825a8f7b 0xeda139c50304e5 0xb7c3864809863a)))) (q (q (q (w 0x202e0f282568e1b 0x144429882df0af2 0x9740f0825a901b 0x145412e41e18436) (w 0x13c18c83b2901f 0x1ec63d882389023 0x204e0aa82af04a9 0x9ca0fbc1f70c5d)) (q (w 0xc7433948158176 0x9540f18112902f 0x76412a481985ba 0x2076386825c9037) (w 0x20723b4c1e10ed1 0xc7419b481d8a22 0x86c406829e903f 0x4b41638302901b))) (q (q (w 0x20860248256825b 0x208e152829d0349 0xab23ccc0b30f31 0x1f1a156c19f0346) (w 0xc0a412c82303be 0x95240dc2cb1036 0x148c2b04827859a 0x20ae14886689053)) (q (w 0x20b610d80d50dcd 0x1dfc0d282db0af5 0xa8c11e8300905f 0x15f4270857e847b) (w 0x15fe1bd86be8afb 0x97203fc04500fd 0x9d405046bf8a16 0x9d627f86e28143)))))) (q (q (q (q (q (w 0x1d8a371c0e30e09 0x13ec3da470589f6 0x1ed628087ce8ec7 0x1d4a3cac2a70f29) (w 0x14543c8475389fe 0x1f3e09487f08f23 0x1f2a3adc5010eb5 0xbe441245958b2a)) (q (w 0x1fbe09487ee8f97 0x1a161c20f0585 0x168c00345ad8b5a 0x1e2d580068b47) (w 0x8620cec5df0339 0x17dc19e42198bd2 0x177e2fc833c8b57 0xcf22f4c5fd0679))) (q (q (w 0x180419e45f78bfe 0x17e63068458867b 0x11622fec61108b1 0x182c22c45ff8c1e) (w 0x1806312852e88b3 0x672297c6270a5d 0x18842d5419d8c42 0x116631084588b57)) (q (w 0x168a2e6c6230b99 0x188c2ef45a38c46 0x173e30f85ce8bbf 0x17ca2ecc61f0bb1) (w 0x187c2fc45f38c3e 0x174630c85d08bf3 0x17a2003c619000d 0x18242dc45e98c32)))) (q (q (q (w 0x16b630485ac8b73 0x17ba2fbc6090bed 0x17c42ea45ef8be2 0x17762f885dc8bab) (w 0x1e522f8c4f90f59 0x1e4412a460989fe 0xbce17987ca8c17 0x4e410982110e91)) (q (w 0x122a306c22f0456 0x18460ba860f8a2a 0x10c621884350689 0x8e230cc1c50aa1) (w 0x1c0230fc147043e 0x2cc1d346218e1a 0x189618e86548c47 0xee41ca831f0b4d))) (q (q (w 0x51411c4627876a 0x1e5627f821b0f23 0x208c17982d30605 0x7fc10287f885a7) (w 0xc0a179c3050602 0x208c0ff87ad8596 0xc1c1d542f385e6 0xb4e16983008f97)) (q (w 0x15ea013c0270469 0x7fc0d247f18a62 0xabc17e41ff840a 0x1fe62108714840b) (w 0x92a412c4eb0aa9 0x3943b64831842e 0x20d628b821b1067 0x113241bc3f30745))))) (q (q (q (q (w 0x143c3f848398842 0xb3416a866a9077 0x10f416a883a907b 0xfdc41c483b8b0e) (w 0x20fe1ac85509073 0x1fc2420c15d0499 0x149c2a048438b0e 0x1bb2422c2850a4f)) (q (w 0x6742f348478b0e 0x16ac30141f983f2 0x180e17087f08bcf 0x93a424c4d108f1) (w 0x150a425c1cf039a 0x9fc293484d8352 0x214601c8478909f 0x214e27f82a30e11))) (q (q (w 0xb02428c03710a1 0x14ac2b142c184ce 0x19d242bc2b310ab 0x216635486ab0b0e) (w 0x109c22783650abd 0x2176015800e90b7 0x213242fc0170309 0xabc2b1484d835a)) (q (w 0x218e295856090c3 0x150230ec61d0971 0x7cc2f148658a4a 0x3ec1f3486783de) (w 0x21a616b81a481f7 0x61a435c61b0971 0x1024226415982b2 0x1fde3fb83c690db)))) (q (q (q (w 0x108621384210bed 0x113241bc38f106d 0x394373486f87e2 0x21ce2c186ec90e3) (w 0x1b6a43ac3730b01 0x1f3c3f7877303ce 0x13ac11c47738252 0x30c18c83c68fdf)) (q (w 0x21e6200866890ef 0x5ea43dc7730c51 0x5ee245848503ca 0x1312013c027046d) (w 0x20fc439487d83ce 0xad40b18248907f 0xd941b0847490e7 0x1604258847690ff))) (q (q (w 0x22062a085210992 0x156424280e9090d 0xdcc19540e98a0e 0x27c1ce447d88fa) (w 0x220e1c1844e813f 0x952442c11d0f75 0xd6c03748878186 0x21404581bb0046)) (q (w 0xb2415087be8047 0x13fc11e406f8b1a 0x8220ddc593010b 0x208c180423d837a) (w 0x354166881b06b7 0xb3c28882d28f7f 0xc1411e855285a7 0x201e28a8806847b)))))))) (q (q (q (q (q (q (q (w 0x2002444c4a508c9 0x12ac2a748018082 0xb4e2c382d29117 0x1340f2848302f9) (w 0x120e2c387c6809b 0x1602446c1df0411 0x14540be457f8afe 0x13ac2bf488f83c6)) (q (w 0x1f963f286b28aff 0xabc061825502aa 0x124c35a88918aae 0x5341194893863a) (w 0x225e284851e912b 0x121a22fc45f0a9d 0x1d7a44cc4850042 0xe34359475f863a))) (q (q (w 0x126c22d85a89137 0x202e0f3880a8b53 0x1afa44ec1790f4d 0x1afe10d850b1042) (w 0x2262410c3770989 0x227e284849b08b6 0xbf2450c5070fe1 0x15ea094c12903fe)) (q (w 0xb1438548a38b16 0x4cc17948a58f26 0xfd420f844c8267 0xa3c42682f085e7) (w 0xf6c1ef83a4914f 0x13dc22d84f287bf 0x22ae0e282aa9153 0x2172456c15f0499)))) (q (q (q (w 0xeac1198237043e 0x1594258889e90bb 0x22c62128884915f 0x22ce2be81e90225) (w 0x8aa45ac1470465 0x22e605988b78512 0x140c30f48bb841e 0x22fe21b857c917b)) (q (w 0x13ec29882a50a9d 0x173c09d48c18956 0x231609283009187 0x3ba22ec45d0aa9) (w 0x2282463c12300ca 0xadc17648a18b06 0x232e27c82369193 0x1df2466c4ad02a5))) (q (q (w 0xe72467c5090936 0x51c11c48d187a6 0x21f42bd48d389ce 0x1bba2bbc5070aee) (w 0x83c45b46ef82be 0x14cc1f780f690fb 0x235616382fc87df 0x1f5a46bc0d301dd)) (q (w 0x71c25747d7841e 0x236e22d846691b3 0x22a246ec1c5095d 0xabc08748a98a12) (w 0x238608e82ec91bf 0x692471c4010745 0x187a3d9c29f0f66 0xbb230fc503016e))))) (q (q (q (q (w 0x14443e948e58512 0x239e16782548fa7 0x1efa474c17504b5 0x8e23dfc1310b26) (w 0x51c475c21b0a06 0xac4048874891db 0x23be1248873049a 0x8d2478c1df098d)) (q (w 0x1bd2479c147043a 0x145412b46f583f6 0x23de286848491eb 0x1bea3b5c5150ed5) (w 0x54a47cc2bb057a 0x7540b3402b8056 0x18420b3c47508f2 0x2d42d848fb88b6))) (q (q (w 0x10043d248fd815a 0xb7416b87b291ff 0x9c613880f685af 0x6923d9c4930d41) (w 0x15442a681c504d6 0x240e06a82549203 0x1502138c2710219 0x6c2d24905852a)) (q (w 0x8ac117820f0426 0x127447d49078742 0x31c420813a91f7 0x178c2f085ad0b9e) (w 0x242e0d985429213 0x24360f4837b0989 0x242e14a890b0451 0x31c126803b076d)))) (q (q (q (w 0x1ba637483b4921f 0xcd2488c4f10471 0x10742be4913869e 0x10942af49158962) (w 0x162c3c249178a46 0x1d5e1c187569233 0x23ca46ac12511a9 0x112a48dc5030536)) (q (w 0x1cec25d491d865a 0x247e1b983288e77 0x1740774921890e 0x2484308492381b2) (w 0x249e285851e924b 0x13520fec1fd0f41 0x132c39c47a18a52 0x1ba242dc85b06c2))) (q (q (w 0x30c27783b90fda 0x109428a825504ae 0xd761ae88d88fdb 0x2462460c5871181) (w 0x142444c48d98a0e 0x228e28388a29133 0x20fa479c50311e5 0x141442e483f8a62)) (q (w 0x4ce2c9813290bb 0x122624484e30919 0x1aca246c583107d 0x17f426a483f884a) (w 0x31412185b11233 0xed435a831f063a 0xe8c1c6830b0766 0x16143a34929871a)))))) (q (q (q (q (q (w 0x180e28886029257 0x7440e7879d08ed 0x24b618e84748f3b 0xecc19a838b0f95) (w 0x24be26783a48f97 0x1964334882d0d61 0x1740b981949263 0x3400480c09267)) (q (w 0x177c303842c8183 0x31410b824c926b 0x102c3c583a2926f 0x1b5c1b183388f17) (w 0x69c09e49398636 0x24f620487289277 0xb249fc1e50321 0xa8c18a846906ba))) (q (q (w 0x18c0a28233100a 0x1b3a1aec0bf0a0a 0x1c5a367c35d0c3e 0x2fc30f800f00ba) (w 0x13ca1aec6cf06ba 0x16022b5c56b0ace 0x1ea424746cf897e 0x160c3a347a98a1a)) (q (w 0x1f6616a87d89283 0x32a4a1c1750ff5 0x32e1258249006e 0x1582086c12b0219) (w 0x1614301412b8d86 0x2516255854c8d87 0x251e22783490899 0x96a259c4b30d41)))) (q (q (q (w 0x127424349498d82 0x18ca4a5c45b02ea 0x16b42e9494d8706 0x141c335494f8276) (w 0xcf24a8c9270a3e 0xac443349538b62 0x21b24aac2ed05e2 0x134423b4957823a)) (q (w 0x137c00f4959849a 0xfb407b401f89de 0x5c4a7495b8146 0xeca4aec2290456) (w 0x17f24afc42b0636 0x258618e831f11fa 0x258e211841f0bf5 0x1dba0e8c1d10971))) (q (q (w 0x1dbe12a862102da 0x259620780b30e69 0x2ac4b3c30912a5 0xe3423f83a30162) (w 0x23a24b4c31f0636 0x14544a548e98a2a 0x25b6021832892d7 0x17ea4b7c38d0ffd)) (q (w 0xca424749718bf2 0x25d606e825a92e7 0x9224bbc0570311 0x1094494497982be) (w 0x83c4bc497b8a46 0x25f61c6877692f3 0xae231802b08c1 0xed24bfc55b09a9))))) (q (q (q (q (w 0x14342414981818a 0x260e06c83288907 0x3402580470eb1 0x1240228758930b) (w 0x1edc1244987801a 0x262e1d8824e9313 0x9524c6c0d701dd 0xa1c2f2498f81ba)) (q (w 0x1aec359427b84f6 0x57c424872a9323 0x1f9618e87e49327 0x1fce19180c70fe5) (w 0x14f24cac5cf0bc1 0x9224cbc52507f2 0xbba424c15f1092 0x2b42d24999822e))) (q (q (w 0x221e15788869337 0xadc4c9898b1311 0x62c0be498b82be 0xa2c47f418b8082) (w 0x2676291853e91ff 0x24b635984cf1259 0x8aa4cfc0470655 0x109444949a184f2)) (q (w 0x268e0ce86129127 0x218a2f3c5e70709 0x5742d349a58566 0xf6c29e49a78bc2) (w 0xffc22849a98a4a 0x26b620384509357 0xcd24d7c2af05d9 0x178a4d8c36306ce)))) (q (q (q (w 0x1e2a159c2b90566 0xc2c2d849b3871a 0x26de1b4833c936b 0x16ca4dcc1a70451) (w 0x5943f949bb8202 0x74c0eb8476937b 0x32c00385be88ef 0x27062008540937f)) (q (w 0x23824e1c32f0745 0x134c3bc49c58522 0x49417e49c79172 0xbc414682b29393) (w 0x1b0e21b86c29397 0x273617780ff05d5 0x16c24e7c367076d 0xf7426a49d1818e))) (q (q (w 0x27561b487e893a7 0xacc21581d110c5 0x21924ecc5e113af 0xb3412e486587f2) (w 0x7340b549db8a2a 0x6124eec1850312 0x86c38c49df8076 0x278633486b10e33)) (q (w 0x4f40c3819b02d5 0x19a20b5c9dd1276 0xd1c22849e3904e 0x14be29784d493cb) (w 0x16b42eb85d302d5 0xc2419e49e78b46 0xd9c4f5c42913d3 0x61a4f6c38d076e))))))) (q (q (q (q (q (q (w 0xbba4f7c1851276 0x27c643389cb9396 0x196432986c30cb5 0xda437d49f38c96) (w 0x26cc19e49f58fd2 0x27de214842b0a46 0x158c2b283dd136d 0x27d24dbc5ad0566)) (q (w 0x27d63f486b503ae 0x5aa3e0c1d70f81 0x16ac2fd85cb0bb2 0x135412289ee93f3) (w 0x172c2ee816a93f7 0x27e24fec4590bfa 0x2544fe84d507ba 0xf744fd409593ce))) (q (q (w 0x16b419e85fd0ba6 0xc7404a80c50b62 0xd341c6831b065e 0x16bc06440958072) (w 0x1adc185809487bb 0x254a04ac38d0766 0xe9a2d7c30b0636 0x2561c683a5012a)) (q (w 0x27e615185930609 0x1bea4dbc5b1136d 0x199a190c32102b6 0xb3c12c49fb905a) (w 0x28060bc848a93ff 0x1384290886104b1 0xb1416581a490c3 0x254a502c2591407)))) (q (q (q (w 0x254e05883fb081a 0x169242fc01310bd 0x5c0c44a078162 0xda44a94a098026) (w 0xe404882b70aca 0x282e35b838d0766 0x24450483dd10cd 0x254a1eec5a50072)) (q (w 0xecc01c80910636 0x281a506c6b7071a 0xe341d980390122 0x283404a4a078d6e) (w 0x1692508c227141f 0xeca509c3b30072 0x16ba4e1c38d1386 0x17f418484d50a52))) (q (q (w 0x24ec0c2815f048a 0x16b42e985b10746 0x1adc1c683b30072 0x2442d7493b9386) (w 0xecc01c8a110746 0x89c04a86b7071a 0x61c12387150612 0x6450989c31276)) (q (w 0x1adc0488a110746 0x24ee1c68227012a 0x270e35b838d1425 0x237a0f8c1f10bc1) (w 0x87410f824901ee 0x60c09a823b041a 0x16bc123871491bf 0x16b42e9830913de))))) (q (q (q (q (w 0x1adc1c683b30072 0x284e07780511423 0x285609b8287045d 0x8bc0c482e90f6d) (w 0xba600a801b045a 0x26da4cdc0b51335 0xe9c50a834d05d2 0x24401c83dc85d3)) (q (w 0x6450943dd90ae 0xf7450583a3024e 0x194c32680a70122 0xecc061893b012a) (w 0x8ba1eec6b7071a 0xcf24dbc1370352 0x15942b183690a52 0x21a616e88689417))) (q (q (w 0x285e2558a138c16 0xc74339845b08d2 0x22e4183865d09f6 0x270c109822d026a) (w 0xe9c35b83b30186 0xaec38a4a19871a 0x1bdc09b846b0b5e 0xecc01c820f018a)) (q (w 0xe941d3834d0d6e 0x286650c8715871a 0x286400182e90ce9 0xe341d98039074a) (w 0x25843d04a198d6e 0x2b41c683090b5e 0x286405983dc8f43 0x644f34a1987ba)))) (q (q (q (w 0x28764a983a29437 0x14418d831d1436 0xecc01c80c301de 0x1adc04880a7071a) (w 0xecc1978a10943f 0x24400c8a11871a 0xb9c3888a1f0d6e 0x287e49d8a19012a)) (q (w 0x25450f8a0d0745 0x4e438a4a0d871a 0x13ac50247158dee 0x12ac2a8866709c2) (w 0x287e2c9855309f6 0x287a510c2cd0601 0x84c1158a1f84f2 0xfc435b80c31386))) (q (q (w 0x8ba511c38d074a 0x30c5118139143e 0xe341d283f10d6e 0x2d42d24a1f8e2a) (w 0x4dc2354a238072 0x2cc50f446b841e 0x11a250fca0d1432 0x1a5c22d860b0956)) (q (w 0x30c09a82cd063a 0xe9c18383b30d6e 0x289627d8663071a 0xcbc0c288130f6d) (w 0x30c3318a25045a 0xe341d386b70766 0x283450f80b30e2a 0x5c4f347b79432)))))) (q (q (q (q (q (w 0x1440aa8185063a 0x29c32580ef04aa 0x16c42fe48138262 0x90c26a846f10be) (w 0x1fa41578813048e 0x2441ee85230d6a 0x24ec04a86530cb2 0xe341d980390186)) (q (w 0x19e21eec7b70d6e 0xa0c4fa48139172 0x8ac409893b87f2 0x4e409b89c30426) (w 0xe941d3834d0766 0xa544fa4813871a 0x844174867907f2 0x204c116822f0426))) (q (q (w 0xd3435b83b30072 0xba61c683a5074e 0x7b40aa832f030d 0x1b4c16682fd04aa) (w 0x9e449d82e70cd2 0x1adc06182130456 0xe941d3834d0766 0xc82174c2e9071a)) (q (w 0x17842ec89dd07f6 0x62410881cd136e 0x4e400a822d030a 0xd3435b83b30072) (w 0xc861c683a5074e 0x84c116813705d1 0xe44cd83211386 0x8b635b838d0766)))) (q (q (q (w 0xf7411680b30e29 0x28441d1422d8f6e 0x1adc048838d0806 0x186c0e842e9940e) (w 0xffc2b283690bee 0xe8c41b824702be 0x6400b8a09030a 0x25450382e90026)) (q (w 0x8b41c683b30d6e 0x14ac130856283a3 0xe343bc81d084c3 0x14444ff41d1845a) (w 0xd341fd85ae845b 0xe41d282e9874e 0xc8635b838d0766 0x1aac1eec5850d31))) (q (q (w 0xc6c18e897087ff 0x14ba38ac4d50a57 0x14be18d852b0bee 0x8ac3cc83fb0502) (w 0xe9c1a683210426 0x2541c683b3074a 0xfe42fd41d183a2 0x7d40f843218816)) (q (w 0xc741978a1a83e3 0x86c406823683eb 0xecc0488a228f6f 0x24ee04885a49027) (w 0x274a0e8ca0703a1 0xe9c1a685af0bfe 0xc741c6820f074a 0x23be0af88ee936f))))) (q (q (q (q (w 0x270e27d854b08d1 0x274e05a81390ded 0x2cc4e985ad136d 0xe8a4f3c0c5018e) (w 0xd3c2a149e993d2 0x27fe22d89c293eb 0x28260c4832f1439 0x422506c26709a9)) (q (w 0xbac26a812104d2 0x27bc0408247048a 0x254c1d1832f065a 0x6bc0d8819b00e2) (w 0x17142dd8a09027a 0x16b42e985a70b92 0x219c29685ae80e3 0xc244f7824509aa))) (q (q (w 0x174c50783a3065e 0x16b418e85ff00e2 0xecc4f380950636 0x74435b80c5018e) (w 0x4840844081871a 0x17840f881a90356 0x91426a82690a5a 0xc242d789ef02ae)) (q (w 0x2044a983a3065e 0xc6c18e85ff00e2 0xe341d989e7012a 0x174c2d385c90b8a) (w 0x1adc06380c50b5a 0x149407d407183a2 0x25a4207838d10ca 0x6450783a28103)))) (q (q (q (w 0xecc4f3809500e2 0x1c61c681d10d6e 0x1bf433a40958806 0xeca07dc8590cae) (w 0x1c41c683a3123a 0x1c343f84071812a 0x153433384ab0a22 0xf7404ac4fb0a62)) (q (w 0x48635483f1083a 0xe920cdc21110cd 0xe343bc838d0242 0xc7c2d741218d56) (w 0x2cc09041a98612 0xd44ef412180e2 0xdc01881848357 0xbaa0d5c1ab076e))) (q (q (w 0xacc14488b90336 0xe9c50a834d0bee 0x10a421580b3074a 0x4861c6812100e2) (w 0x25635480950d55 0x10741c683a507e2 0x199a0cdc0b310b2 0x1aa434c86750f7e)) (q (w 0x1c4090819b084a 0x144416788428243 0x7462c9869e8337 0x7c62c385850ce1) (w 0x7460f881d10cf5 0x9a609b8293045d 0x25a296c4ab1049 0x11ec2ff4097818a))))))))) (q (q (q (q (q (q (q (q (w 0xcf40ab84d506d6 0x11ac4848601136e 0x25c00385ad0b62 0x243c4e9828101fa) (w 0xd34107822b07be 0x4dc1c683a5074e 0x3141db45af8dee 0x171627d84668b77)) (q (w 0x57c4bc855d08f5 0x17862ad89188b93 0x48403880b30b5d 0x16be18483a28243) (w 0x1bec02a886702b1 0x7bc0ce41598bee 0xdc25381870c26 0x5641b383b70062))) (q (q (w 0xedc018833882b3 0x15ea0cec36706c6 0x562300c511059e 0x213c4328543069e) (w 0x67449a4159871a 0xd9c06483b68dfb 0x23f4003833d0b7e 0x1e05680b5071a)) (q (w 0x1efe18f8055066d 0x4861c687990241 0xedc404832f02d5 0x24c41ff809482d7) (w 0xb5a04ac3f1083a 0x1cc089810d07de 0x4644e5410d89fe 0x3c08681f70c5e)))) (q (q (q (w 0x86c09380d5102a 0xacc431410d8cce 0xedc0f9886708e6 0x3244ee8189030a) (w 0x176c001801b002a 0x195c08683d68007 0x10741d6839f0a32 0x16c404783f10242)) (q (w 0x17dc2ef85bd0006 0x1c4215833d071a 0x48404a86a9069a 0xe941d3807107be) (w 0xdc1db4003871a 0x174c18f805513de 0x6000819d0bee 0x49418088a50609))) (q (q (w 0x25627f86750546 0x25434c85930ce9 0x223a04ac6570cce 0x278c12e8045808a) (w 0x1b4c16680d50226 0x25432c86690cf2 0xd340008003083a 0x4841d383df074a)) (q (w 0xe327838d00e2 0x9cc3d887211039 0x19a435885030436 0x176c0b540958cb2) (w 0x1eda086c0910ba6 0x5ae33383dd09fe 0xe342d281f5076d 0x5ac4f941f58032))))) (q (q (q (q (w 0x5ae35580a7012a 0x42fb810d03e9 0x4361c680190612 0x254a16bc4290856) (w 0x4d40d583ef8156 0x13fc053838d0472 0x199c1c683a30436 0x195c0b5842b05ae)) (q (w 0x43440f86a287ff 0x3bc02887690a2a 0x1a7428180d5024e 0x10ac1ff86590cd2) (w 0x1c4053816b0852 0x4320b5c0030242 0xe8a1ffc41f0846 0xe341ff85d38806))) (q (q (w 0x1ede416867a87ff 0x1c400183ff02d5 0x12c43f340038242 0x15f432a862502d7) (w 0x14c43ec82d50a1a 0x12fc49543ff8b26 0x1a843ecc29f0a1a 0x1a6427f85310aa2)) (q (w 0x207e355881d87ba 0xd9c412c36b0fce 0x223e49a8863883a 0x219a418c0c51061) (w 0x540c481f313ae 0xcf430d85b10036 0x20c421580010bee 0x223e44782b71316)))) (q (q (q (w 0x1b8436f87d90ce5 0x12a41c447d989fe 0xa8c22a85530f9e 0xe263ec867b024e) (w 0xe2434f86e10ce1 0xd7c1b3836b0fce 0xe2620e81d1126a 0x154e10b897f1061)) (q (w 0x1f3e1c685ff136a 0x16c400d80150309 0x57c3e748a5926e 0x42fb833d114a) (w 0x223c1c4842b071a 0xd341f883df0cae 0x1aa41c683a5074e 0x19ec09880848713))) (q (q (w 0xc023e7c1d10d3e 0x210a447c13100de 0xa8c164823709ce 0x210e27f86711182) (w 0x27ba48cc2a3111d 0x31c0ae83b7006a 0x54a01ac5cd0b46 0x48432b491d8956)) (q (w 0x25a6404881c9263 0x4d411d89ff0d41 0x83410a88670312 0x16c42d685fd09aa) (w 0x6418384ff014e 0x202418f89690156 0xec4355832f071a 0x15f24b4c3e1083a)))))) (q (q (q (q (q (w 0x11e425884d10de2 0x128a378c15f0fce 0x152c234846508b6 0x219c0c181350476) (w 0x13541068215048a 0x161437885fd103a 0xc1c27f80a70a32 0x6404885ad0b62)) (q (w 0xf761ee86f0841b 0x12a4433873f08d1 0x106c22d8215048a 0x17f440e869709aa) (w 0x10741cf820d07ba 0x16c418384ff00e2 0xedc06380910b5a 0xa7a106c019071a))) (q (q (w 0x7cc08988df00ea 0x9244778635055e 0x11e44f784d100ae 0x15e27f80a702be) (w 0x60c46f81351385 0x135410a824510ce 0x1a942fe881f08b6 0x83434f812700ae)) (q (w 0x16c42cf85ad0b96 0xedc0618091018e 0xe341ec83e112d2 0x29c0908071083a) (w 0x15e00c830709fe 0x1c402b83091269 0x105c209834480af 0xd7c43183d7041b)))) (q (q (q (w 0xeb41cf851900ae 0x1c409080030712 0x103449a40579262 0xf761ed8367048b) (w 0x10b430380b10069 0xf741db809107b6 0x20941c4838d0746 0x15c1d183f107ba)) (q (w 0x484001841d071a 0x16c202bc93100e2 0x20c44f6824f02ba 0x7cc4ec43dd856e) (w 0x169c2d689cd03de 0xd430b83dd018e 0xadc418838d0032 0x40417643dd9316))) (q (q (w 0xadc1ee83a3020a 0x1aa2082c389071a 0x484001810500ae 0x12f41a2405780e2) (w 0x19ca082c50d1256 0x105c082c1051232 0x195c40f87cf1086 0x181c21683d903a2)) (q (w 0x104e20e838d006a 0x104a251c7cf0cb5 0x202405380190156 0x195a209c38d0762) (w 0x14c407d8417020a 0x181c21683d907ae 0xedc3788091006a 0xe341d6839f0826))))) (q (q (q (q (w 0x128c0e88019083a 0xffc32640fb814e 0x41410687d8820b 0xd7c1b386f107ae) (w 0xe7c0e884a301f6 0x3ee053841d075a 0x154c2ff83090bed 0x10ac214838d0352)) (q (w 0x41628c838901f6 0x3ec1d183db0489 0xc28c80710712 0x48429d8057071a) (w 0x15c07d89b10302 0x146403881210712 0x3ee0c0853b0006 0x10ac122c7bf07dd))) (q (q (w 0xe241c683a301f6 0x1c4090853b0006 0x9141d143ff8302 0x2444b34245871a) (w 0x4141db80c70032 0xc1c4838d07fe 0x10a429d80570242 0x60403880fb0856)) (q (w 0x3ec21589ea820b 0x4140af87f3114a 0x60429d800300e2 0xffc1f783a287ff) (w 0x10ac082815f0fe6 0x1c41c6838901f6 0x60429d80030242 0x107c211896681f7)))) (q (q (q (w 0x41600c807101f6 0x41406381a9076d 0x107c29d8003071a 0x4160c0807101f6) (w 0x14ba160c2c109a9 0xedc184852b141a 0x41406280931062 0x109429d8003071a)) (q (w 0x60403880fb083e 0x13440eb8248820b 0x57c3f384790976 0xe3408285d287ff) (w 0x3ec1c685a101f6 0x4744f2833c81f7 0x20c2082c0190b62 0x16c40ab80930582))) (q (q (w 0x42f78019114a 0x108c19e89630bf2 0xe34184841f084a 0x484086812100e2) (w 0xb06038841f0846 0x174a09ec1b30279 0x862160c38d0582 0x174422c84d504c6)) (q (w 0x26a4432813d0b96 0x64001810d07c2 0x4840ce81ab000a 0x161c6818100e2) (w 0xedc26a832f13f9 0xe340fa80910126 0x4341f080190242 0x24e002812100e2))))))) (q (q (q (q (q (q (w 0x14049893b139d 0x161c6801900e2 0xe8a049c03113dd 0xc002810d881e) (w 0xeda002c181071a 0xe340d5c0c7063e 0x21940da84a68433 0xcf403883e10a7a)) (q (w 0x86610c85b10c2a 0x24e402887170ce9 0x8641b383b70186 0x29c038838d0156) (w 0x86600c83a1000a 0x15f418084bf0db5 0x154a131c58d05aa 0xcf42fd85b10bf2))) (q (q (w 0x1ac4214842b0002 0x1a8c34e86d304c6 0xe3410c86590cf2 0x3ec038841d0242) (w 0xc2400c80050582 0xc0c0ef86da800b 0x8662c68131111e 0xcd2122c0050489)) (q (w 0x9141b38363000a 0xa64253400580e2 0x2144264853d0a82 0x16ac2d888090c26) (w 0x3fc2a14245867a 0x9141a3834f08a2 0x1c420f84230156 0xe3447180190802)))) (q (q (q (w 0x4d40f6818281ff 0x12122c23305fa 0x16c44f440ff81fe 0x1fcc42f826392a6) (w 0x3fc001815f126e 0x1c41c68423083e 0x197207fc0050302 0x9e443242c18f6e)) (q (w 0x916092883d048a 0x24d4122816103e9 0x2ac053812100e2 0x9161c6840f0746) (w 0xc8c0b08093076d 0x912049c5cd0b46 0x181c038842d0676 0x48405580b10126))) (q (q (w 0x24ec1db4093871a 0xb020b0c367033a 0x58407f80050126 0x24e1c680710162) (w 0x15f40b0c90d0225 0x354170858d033b 0x192c32687110cb6 0x107409080930ca6)) (q (w 0x3fc002846d00e2 0xe3420783a305ae 0x15f2049c12100e2 0x30c40442198432) (w 0xdac1ff424581de 0xd430b831d0fce 0x217c03885b113ee 0x57c49b87f30242))))) (q (q (q (q (w 0x24e1c68093000a 0x172c4f780510489 0x24dc42f87f30b3e 0x24c00186d302be) (w 0xe34053800501fe 0x1607d81810242 0x16841c4409388fe 0x1c41c680930006)) (q (w 0xe00281810242 0x95412c80450225 0x1610d80d5059a 0xa4408288a702b1) (w 0x107c21180ab023a 0x238c001840100e2 0x40fa4045871a 0xe8c4328543069e))) (q (q (w 0xe34055840f0522 0x24e001812100e2 0x4f44e682470305 0x16b41db85cb10ce) (w 0x10b448783670b3e 0x15042a18607099a 0x2114148803510ca 0xe3405580b1081e)) (q (w 0x114001812100e2 0xf7408640358126 0x1c41c680350126 0x178a01ac0030242) (w 0xd423f4045856a 0x2ac0008104806b 0x11441d283a3068e 0x4841c6811d0806)))) (q (q (q (w 0x15c038841f0846 0x60018181006a 0x1a62001c3ef074d 0x163410c40358b1a) (w 0x243a02bc64100de 0x1c647e806f841e 0x1904098875100ad 0xb2202bc001071a)) (q (w 0x24e18183050542 0x80436d82c90601 0x150a049c09303f6 0x140c13c8239003e) (w 0xb2200fc8b5028e 0x3ee18083050402 0x15c07fc44307ad 0x107428c83ad073e))) (q (q (w 0x436059863680af 0xe3432483a500ae 0x16341eb40578002 0x139c27582c90af6) (w 0x140c45a82390542 0xe7c20e83ad028e 0x195a090c0a70a32 0x242c4ae413d8166)) (q (w 0x15c090813c82b3 0x4f61cf83d68243 0x7d628c83ad0886 0x7c10cc0b30cb5) (w 0x48435883a3060e 0x1b2c02b838d014e 0x486170876e80af 0x2cc32642c181aa)))))) (q (q (q (q (q (w 0x15ea191c01f05af 0x35417086e709d6 0x15fc089432f8a22 0x35417086e7118e) (w 0xc8a19dc5111246 0x29c1c683a3060e 0x15c000863b0cf2 0xa7437a40578d96)) (q (w 0x49407dc6ff01f6 0x1bd418143238b0e 0x3ee2c380fa8713 0xe9405380850219) (w 0x161c000838d024a 0xbfa086c0570646 0xa8c48d88c10dea 0xeb409e42ff8b0e))) (q (q (w 0x50c0cc413d8a32 0x2cc25143dd91aa 0x246c37a43e1814e 0xb1437a43ff93f2) (w 0x1eb2162c3050602 0xb1414e88230dea 0x7d41f083a48827 0x43602b838d021a)) (q (w 0x1fc220bc2e30349 0xa7c27f82e311a6 0x18ec20e842d916a 0x15ea22cc0a70002) (w 0xb5a251c5110e1a 0x9c408942d788b2 0x1bb203dc0d300f6 0xb5c36542718956)))) (q (q (q (w 0x7d402b81d10cf6 0x135c3794057821a 0x1c61c68070821b 0xbbc2d380c71095) (w 0x178a16bc2b51062 0x83c0ac4459914e 0x566145806f015a 0xb5c22cc84f08b1)) (q (w 0x14ae323863909a3 0x16720b3c85102cd 0x15c17384430a32 0x8a448588c28a5f) (w 0x15041a784cd12c6 0x191c31b828b0a86 0xbc40e782ec8a97 0x15fe145855388b2))) (q (q (w 0x19622d5c64b0cd2 0x16ac03882d708b2 0x1b2c1c683a30032 0x5d4440865480e3) (w 0xb84372829102aa 0xb5e288865901aa 0xcf42fb8071138e 0x10741a3844912c6)) (q (w 0x642a5841f0846 0x41c683a30d96 0x1166145854280e3 0x14aa2d5c64b0cd2) (w 0x108c4b185f7023a 0x1d92295c019083e 0x4197852b068e 0x1b2c1c683a3083a))))) (q (q (q (q (w 0x1aa2295c52f00ae 0xe341d1801909a2 0x17dc333811d0d96 0x15c20f842312c6) (w 0x7e00f866889a3 0xe341d1830909a1 0x29c29588ed09a3 0x1334114452b8d96)) (q (w 0x14ac03887648a5f 0x23b4324407180ae 0x1b2c053800100e2 0x47c31a452b89a2) (w 0x196c06a857f118e 0x134405380710d62 0x1b2c00c852b0a96 0x402b838d0746))) (q (q (w 0x17dc1a7845889a3 0x1c426886b10cb6 0x108c20f83a30a56 0x18e2038c057071a) (w 0x1b2c0538001003e 0x7e1c683a3060e 0x154c08c80591271 0xa442cf85ad0b6a)) (q (w 0xd9c1db8091018e 0xe8c00c800109a3 0x2192295c6cb071a 0x14ac2a5c9350522) (w 0x7e0388057003e 0x8e4234821d1155 0x51c45a8503100a 0xb9c000801f0c8e)))) (q (q (q (w 0xe8c18380a700ae 0x150a00fc6cb071a 0xe341d1834f0522 0x7c1c685ae8a57) (w 0x154e24e88da803f 0x119423a849d0cc9 0x4d449a836706d6 0x219426684c90452)) (q (w 0x16ac14584a50a82 0x1c400086390c96 0x15c00f83a3060e 0x5641d2457f871a) (w 0xe342684159871a 0x1c42bf854b0002 0xe341d283a30032 0x134602b852b00ae))) (q (q (w 0x1962238c47102d1 0x7c1d284d10166 0x1c84310401f871a 0x19244758273029a) (w 0x86c36580a70002 0x1b2c05388ed003e 0x14bc2a04273803e 0x219437e800689a3)) (q (w 0x1e22c828b069e 0xe8c139823f0c6e 0x1c400f86cb071a 0x196a295c00100ae) (w 0x15c139841d05ae 0xe8c003801f0a56 0x1c402b838d0d96 0x1962003c01f047e)))))))) (q (q (q (q (q (q (q (w 0xe3400382730eee 0x2ac0d58104800f 0x107c36583a30cce 0x7e02b838d0846) (w 0xa7c27382e30fe1 0xb6c0ce40578472 0x1c641781a50a1a 0x1c2082c2e31165)) (q (w 0x49c082829f1116 0x6762c2853109fe 0x15f2139c0010c89 0x151c23442d785c6) (w 0x51c45a842d100a 0xdf437c442d89fe 0x49c061845501de 0x151c3528809063a))) (q (q (w 0x119c4e18469093a 0x1a7c0a388b5100a 0x10741c68273085a 0xe8c18380a709fe) (w 0x1c1c6801f074a 0x10b64168648803f 0x10b40b682dd1205 0x1b2c0538237053e)) (q (w 0x7c10d84ff0002 0xb8c3674007800e 0x414038401f8a1a 0x2cc003865680e3) (w 0x1e4a003c38d074a 0x41414f442d828e 0x13fc2c2855108ab 0xedc06186a90a62)))) (q (q (q (w 0x24d41b38699024e 0x10741c6840f081a 0x7d400383db07e2 0x140c0a3855287b7) (w 0x1a297c3070a57 0xf6c32b454b881e 0x154e27d86de87b7 0x24022bfc403000d)) (q (w 0x16142bd82df09f6 0x36438142df8a62 0x19e4371800e8b57 0xd0c3ac45af8c8e) (w 0x88c2dac90d098a 0x16040cf81a102ea 0xb8416086e50dce 0x198c288853101aa))) (q (q (w 0x1a740008641083a 0x19c22e5c54b0afe 0x172c10788b90646 0x152c2bf86410d3a) (w 0x1dfa2a5c3db0002 0x180418182ad0402 0xab62c682cf058a 0xcec37380a70fa9)) (q (w 0x49c2a5433b81aa 0x191c36186388aff 0x197407d86688b97 0x18e40cd863a8b9b) (w 0xab433c419b8c8e 0x66c2e6851105be 0x89c1f8841d0002 0x1c20783db0a96))))) (q (q (q (q (w 0x42e5419b8afe 0xab419d8666855b 0x103c2bf819b0512 0x152c1ed8007083a) (w 0xb7e23884d48337 0x3f41498097129d 0x1bdc11583a70036 0x66c037820f0166)) (q (w 0x1c000838d07b6 0x25e281842c800f 0x104a07ec8fb0d49 0xb7414f419b8262) (w 0x1a7c1ff867a8677 0x1e00386aa87b7 0xd12209c0c30d6d 0x13a216c43b087e))) (q (q (w 0x194a027c16f00f2 0x14bc40b443b91da 0xe341d184718766 0xecc04083a48a97) (w 0x187c0074081871a 0x2022bfc05d00c6 0x12742334081881e 0x191c21b819c8b97)) (q (w 0x20142e586a2833b 0xc1c2818147063a 0x49c22a88b48b97 0x172c22ac585086e) (w 0xe8c1d980a7033a 0x4f435b80c3074a 0x1c0408001071a 0x174631283b2833b)))) (q (q (q (w 0x13ec255846908b6 0xe341d183070286 0x20bc32c80010c6e 0x49c08286250a1a) (w 0x1adc06183b3086e 0x67432986590b0a 0x1c0fa8081071a 0x784480825c820b)) (q (w 0x14c427f85850186 0x18e432386b70a22 0x5cc007419d8002 0x67422a80948ba7) (w 0x4f435b80c307e2 0x2560038081020a 0x174e33485d313c1 0x5bc0c881dd1021))) (q (q (w 0x8c414f800f00ba 0x2ec2e984ff0dbe 0x1adc0618095016e 0x4f41f8838d033a) (w 0x2560038081020a 0x9d421b812700e1 0xfba0cec6470b0a 0xe342e583a70636)) (q (w 0x41f880c3033a 0x9d405382e884eb 0x1740274275871a 0x2ec061800f053e) (w 0x13fc36f8455016e 0xecc18c819d04ea 0x1adc06180c5018e 0x41c6813d012a)))))) (q (q (q (q (q (w 0x4141f880070102 0xc6c0d48002809f 0x27ca001c3fb071a 0x1c0fa8081009e) (w 0x31c00183b2809f 0x41435b804f018a 0x6a2027c007071a 0xe3411583a70426)) (q (w 0xc6c190408190ca 0x2d42d3899b02b2 0x20614580810122 0x1a8a04ac2790aa5) (w 0x149426a410591f6 0xc841d181a912c2 0x88c47441598636 0x9d6059804e833b))) (q (q (w 0x163416782010605 0xc0e13a847e85d3 0x18e4323813105a5 0x13ec4a2431b8c76) (w 0x4841f7c3a507e2 0x19e429881f10826 0xc6c1c681310cba 0x7c41f744138002)) (q (w 0x48417486790a62 0x104c2e686b70186 0x7c6000838d0636 0xe9c00d81af129d) (w 0xba606286f70456 0x7c4107806f0d6e 0x41c682750606 0x4f402781f5000e)))) (q (q (q (w 0xe4000808083e3 0xe341d982ad0103 0x4f40f880070d6e 0x41433442ad809e) (w 0xfc404a8906820b 0xe418c831d020a 0xab41c683a7074a 0x1c35b83b30102)) (q (w 0x7c41c68275027a 0xa1c4a74095809e 0x31437b822b0036 0x9d41d38095041e) (w 0x7c435b83b30072 0x1c000838d009e 0x13c0fa869e809f 0x25bc2bf8716812b))) (q (q (w 0xf6c35886b70186 0x196c04a84430262 0x19ec0008649000e 0x14641eb4095809e) (w 0xc6418e80fc83e3 0xecc000864901fb 0x56213ac38d0cd6 0x1bc10780b50b4e)) (q (w 0xe3413a83b3018a 0x13c00380950d6e 0xe941fc81a882b3 0x3141d98159074e) (w 0x1c35b838d04ea 0x206c4114159809e 0x1bc1744275858a 0xf8413a866b041e))))) (q (q (q (q (w 0x30c0ac86b103a2 0x4f422181310d6e 0x1c1c6867b012a 0x25602780010c92) (w 0x30c093857f01dd 0x1c0fa86b70d3e 0x29c000804f0c92 0xc7429586a482b3)) (q (w 0xe341d383b3060e 0x40278649000e 0x13c10c815982b2 0x4d42e286b083a3) (w 0x127422d86f70102 0xc7407e86a50cd6 0xecc0e883a7060e 0x2540ac865b0d6e))) (q (q (w 0xe34003804f0c92 0x74c0b440078002 0x16c2027c9371062 0x6ac404804f0162) (w 0x4c420e80050c72 0x1c4fb85dd071a 0xc2c19b40818002 0x24407785b100a2)) (q (w 0x27dc04080c30762 0x1431c81ab014e 0x4098841d000e 0xfe438a4081871a) (w 0x18e449482430123 0x30c18e8643101e 0x158c35b83b3055e 0x191c29180811366)))) (q (q (q (w 0x7d432081310376 0x1c000838d014e 0x314404804e8103 0x176c31c81ab0b62) (w 0x4942fb833d000a 0x190a027c41d0852 0xa04ac31d13b6 0xe404a8639018a)) (q (w 0x13c35b83b30186 0xe9c1d2834d0616 0x18ec31b895f0102 0x13e0038001071a) (w 0x20633188530d39 0x86c50280df0b5d 0x4fc0a281bb0cd2 0x16ba04ac233021a))) (q (q (w 0x95c06f84d70f22 0xb2c0b6821b13c6 0x25415186db0cd2 0x1c8412a40818102) (w 0x1c2414f816d05ba 0x43a04ac4ff0f2a 0x16ac00780990136 0x1e4c013813f10d2)) (q (w 0xaf416f40278436 0x266125824d0ab6 0x99426a846f0bfd 0x1f0204dc5230abe) (w 0xe341d9855f06d2 0x37c06281a881bf 0x157c1b485f70136 0x102c1fc83a70766))))))) (q (q (q (q (q (q (w 0x148c35a86cb0d6e 0x66a06fc007071a 0x9e43fa40fd8b26 0x66e00388b502b3) (w 0x2c405581ab04c5 0xe34053819b0102 0x49421584290002 0x20623f8007084a)) (q (w 0x20409283ff0d51 0x235a040c04f027a 0x25bc0cd41bb80ba 0x2c405582628337) (w 0x3c031824483a3 0xe9c297861f0ce6 0x19741c681ab03a2 0x10a40dd809503a7))) (q (q (w 0x109433881270856 0x8660cd8679000e 0x13fc013833b0b55 0x9e05b80bb001e) (w 0x16c433980c51011 0xcf41d3830b0a5e 0x10a41c686cb081a 0x9c32e80070856)) (q (w 0x2dc05d800f005e 0x66c33c8219014e 0x13c0408671024e 0x9e0038425083a) (w 0x3bc0b681750315 0xb3406a890305fa 0x16c410b87148103 0x3341db800f0022)))) (q (q (q (w 0x192c0d581bb0186 0xe9a066c38d0102 0x23c2d3830b0162 0x3340778063001e) (w 0xe34040864b0356 0x26cc2fd81590376 0x10ac214852313ee 0x1094388804f0c9a)) (q (w 0xb1a040c027000e 0x2c646283050402 0xa9414e86f50259 0x202066c5930162) (w 0x1934066865912de 0x109401386530e22 0xbf2013c04f000e 0x564040c233031a))) (q (q (w 0x1adc15780c301de 0x9c09280070d6a 0xb1c0404159809e 0x8cc09f80c301de) (w 0xa8c35440818d6e 0x9c09281590102 0x3140824081809e 0xc641fd81a9063a)) (q (w 0x1adc36583a70766 0x41609e83ff071a 0x5660b7805d0321 0x20405380df0209) (w 0x206013804f024a 0x20409381f50ce1 0xc740eb886a820b 0xecc4af87e90bee))))) (q (q (q (q (w 0x1ad42a589b307f2 0x1c013838d0a46 0x74a0c5c081009e 0xfec0dd809512be) (w 0x19e4003838d0a96 0x9c04081050316 0x11c41d34095809e 0x20404a80a7071a)) (q (w 0x1c42040c027009e 0x63c244409583ea 0xabc25882fd0d7a 0x1962082c6b50fd2) (w 0x416082818b819a 0x26cc0eb83f90e79 0x148c35a87e90e52 0xecc18e800712be))) (q (q (w 0x9e40c58027071a 0xecc18c8625020a 0xe3435b80c301de 0x9c04a813d0c9a) (w 0x4160408007009e 0x33404081f50ca5 0x41405380df0cb2 0x9c040864d012a)) (q (w 0xc1d14027809e 0x175c2ef85a3061a 0x11cc0ea803b02d2 0xe341db812b049e) (w 0xe9c0098336809f 0xc2c4b340138616 0x5a42ee861c8103 0x26241b4847303aa)))) (q (q (q (w 0xe400082b70aca 0x1c35b838d0766 0x10a4000804e812b 0x1c15b88310856) (w 0x9cc4768666809f 0x6440dc886881bf 0x25c02e85ab02e6 0x2dc05d800f028e)) (q (w 0x9cc06f81058cce 0x2040e883a681bf 0x1c15b8831071a 0x37c02780c7004e) (w 0x1c01384290856 0x24206fca07009f 0xf12048c38d0a46 0x198a095c0ef0376))) (q (q (w 0x49c09541698876 0x5a406185a5011e 0xe9c18580ff0072 0x14641d6839f01be) (w 0x13c35b838d0766 0x254139810504e6 0x9e32b8027009e 0x145447d87e11295)) (q (w 0x9c1c68622809f 0x19cc07e86a2811f 0x336066865c812b 0xc408c83850671) (w 0x3cc0d883b7020e 0x84409d80810352 0xa2445c822f0426 0x10940138001071a)))))) (q (q (q (w 0x171c2ef86050742 0xd3419e85d50bd2 0xc2c003842b0852 0x1aa407e86748063) (w 0xc7447d809481bf 0xc406f40958632 0x9a06fc08f081e 0xf5c06f80f392fa)) (q (w 0x37e28c83ad073e 0x2460d482130121 0x3f61c68799004d 0x33207fc031011d) (w 0x3fc07940cd824e 0x198c07e8669019a 0x37e06f8007084a 0x8bc0d9801b0275))) (q (w 0xd6a079c28b0a7e 0x18ec40c82cd0b26 0x3fe31c80d5024e 0x191c07f80310eed) (w 0x23c06f864101fa 0x41c6841d084a 0x18c027000e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544992735355641897),(1,3431486257611566891014),(2,8191223664072585445536),(3,567520080482197589),(9,468421095994212357),(14,103366240837765),(15,1148555359436914863),(16,1121523314164293729),(17,66800826099900788803485832),(19,544992735355641908),(21,73753182904654541010337960),(24,4464580492431599509558),(26,141304358510688),(34,14905261980171605827628),(38,131404995559591),(39,1144041311227461801),(43,5192928284428424274106993717051540),(55,391858251249393671),(56,9445881505701604622486),(61,8191336267255999774855),(63,113260906021007),(64,3320796782121629925382),(66,9445872482560035258516),(68,7674764365755724210318),(72,21104029964570047289289307356024840245),(73,9445881489759290073248),(74,68008829622830381358702656),(75,103366375415977),(76,48851704946348715154568486831868002310),(77,1000293939749469428471892009019),(78,138551351550127),(79,981902380739747991),(80,100067639189659),(82,7748447747163028619411),(88,1153027620096778400),(96,116560313360519),(101,10256777048639016419346),(102,9335065911280091529270),(116,9408961004756541432034),(121,722994766375841375799902273556),(125,1148557006153785504),(134,135802303979668),(136,91812912341014),(144,1148518521837527190),(148,869299194305134737),(150,1153045212618424492),(153,1139534413736370321),(158,123153423196245),(172,792729753027379335),(176,8818579617206003564694),(179,727940178971584252433408524311),(181,8818012098223959105577),(189,609136625549358428175966994566),(206,1040432130579153043),(212,3320805793169309999122),(223,73753035303663852841246740),(240,1107986125795221654),(248,123159665344633),(251,79169199677481),(252,2361444477154332344336),(254,7674633757517434462344),(255,106115355779217),(258,869298093987987519),(262,139103322218702),(278,1148524020133937302),(281,103366241058964),(286,5192923322692747399739050514710672),(298,104465886920854),(302,1107989974220185750),(304,69825297096763),(308,29140078370836),(310,4649007398023202455628),(311,136902083248192),(312,9445881522748866920621),(317,1842007985816510510),(335,139100905971886),(345,1819524072808636460),(352,140200014872745),(353,96113661366432238636785710),(355,12953575596),(356,140200686117036),(361,1148557006153900192),(363,1153061708313116847),(364,9003056067342384013476),(370,628940642424331266672850813070),(377,563003285842878496),(383,1148557006153883817),(400,1783494178157273166),(401,140204712665257),(407,140754602934455),(414,224306412503116),(429,9445872482560639352992),(430,117110941851817),(452,9445602264933461205152),(459,75566940623001156706558099),(478,68727664713788),(482,92918531563654),(494,8560158548295220011144),(495,52232909922324),(498,968378385771675798),(501,9371954918370892693659),(523,140200551858348),(528,1824027674583752780),(534,17114587340),(535,2039892),(536,140202833862860),(556,563009333223759925),(558,76473782561665268489617573),(559,77380587633871627113431205),(562,129757942939812),(565,2576009637333004807194080471728132),(571,468430992672546863),(574,131407277514886),(575,68725315903508),(576,68725315903541),(577,9408979019154983493822),(580,1071984270166769830),(582,9408979025203169960124),(593,9445881521098123042988),(601,126452360929359),(616,563000534983155748),(659,68725651243067),(661,127006747828393),(662,9335151500565008507053),(674,68725181423666),(683,56631157776406),(692,9408965512754617868478),(693,77682892848727232232439986),(699,77380661420850670529659086),(702,1153061708313116862),(703,12148088969),(714,77681785814336549386158140),(719,213856219611140),(720,53332018872340),(721,216055242866692),(723,218254266122244),(724,136905037242564),(725,104465886945415),(726,222652312633348),(728,224851335888900),(729,32989040254996),(730,591804860204249767501827850386),(732,3318029),(733,391858252256043027),(736,9999908916),(737,3350807),(738,1139538264241766564),(740,314468205850253729818286137385),(743,3252517),(744,8486312973522206081076),(746,3350821),(748,3252519),(750,3350823),(751,216060075294796),(752,123315119533106292343693362),(753,222105241501740),(754,224854020571180),(755,3542180230654153293840),(756,220458121805900),(760,1121499673590669445),(761,3252549),(763,222657145061452),(765,217709342736460),(767,27112816739),(768,9445881521098123124919),(769,1153061709319749815),(772,1153060604975915181),(773,1040435979809554582),(774,18135842856281025699545094),(775,8560329705973257527462),(776,8560329705973257527465),(780,77380587633871627382128813),(782,1837529677708247086),(783,12148088979),(784,1148518522240204950),(787,1787980734951243780),(807,53332153114644),(857,56631157776466),(858,69827377741886),(859,51682885672982),(860,73753035303646265017598037),(861,69825297276990),(863,1121500773102297223),(864,1071984270166614182),(866,51682885394454),(867,34088551882774),(868,9445881522748330311893),(869,50583374045204),(870,12147925126),(872,1237124),(874,9408979022452780179644),(875,51682885673030),(876,16710811732),(877,106115557138606),(878,1148524018187550862),(879,9408979022453115945148),(880,1148557007965921461),(882,140200014823574),(883,140200014921878),(884,572017632124526614),(885,572017632124526662),(886,9445881522748867313852),(887,38387195238940657437827113),(890,106115355779241),(891,30240126828564),(893,3320765255823988736044),(895,140754602696880),(896,1148522370866495638),(898,1139538264241840292),(899,1108020210789826710),(901,105015844151461),(902,140200551833772),(903,1148557009912496360),(905,47834460618772),(908,1148518522441482390),(909,8560158541147924643976),(910,968374537145335958),(911,100615448477828),(912,12282159236),(913,76171329511625752231428244),(914,68727664812085),(915,9482747967847440818229),(916,69827377725500),(917,571992890495352870),(918,572025878327337013),(919,32989040255012),(920,138554371514540),(921,628941247698974383220416757902),(922,563000534983155732),(923,45633759518740),(924,572010484829143110),(925,4649079455616703496238),(926,4095636601008770613294),(928,108308875313222),(929,35737685065760),(930,34088551882790),(931,9445881522749001547998),(932,2140029502323630850052),(933,9298258019017209512132),(934,9298226493818341236872),(935,9076897086833086128283),(937,77682818922115706425475220),(938,515044718053547153251739172996),(939,68725986557969),(940,67103426624814250410000526),(941,9298203972522273767557),(942,4058752127208035762198),(943,572013784035156053),(944,108308070047826),(945,1139538264241578148),(947,81919790981188),(948,9076897063191639670932),(949,75566866777478066511241399),(950,1107991623487602838),(952,69827377856604),(953,140750441848977),(954,122601385640006),(956,53332018872373),(957,53332488224785),(958,140754200477928),(959,140204578291884),(960,30240126844950),(961,633901773896676369313228562610),(962,1153058410315186357),(963,414377898519330836),(964,38387896237737305700835372),(965,563017029335531597),(966,490941842641748012),(967,9076653868811292082326),(969,1098981675453816996),(971,1040433780048076967),(973,130306356584580),(974,3837386668333064380454),(975,563009333223923732),(976,2576081446922891215255984782090246),(977,68725651431484),(978,563000536661000252),(979,136904701427878),(980,77077544414117043620905126),(981,9003056067342383816868),(983,53332018855968),(984,1098977826827509908),(985,15436030057),(986,1044959372659425413),(988,436895898602676292),(989,53332622876704),(990,9445881518350417797303),(991,468422194566078471),(993,53332622876752),(994,9372062950879570657340),(995,9445881522749001547966),(996,53332153114677),(997,4949452701289053749914950640992326),(998,140754200461543),(1000,572010485164728352),(1001,1148555359906676919),(1003,68723168157716),(1005,69827377766453),(1006,9371909852130196578344),(1007,1107994922022486151),(1008,139654017376430),(1009,38387490413869084560539692),(1010,468430992404308006),(1011,4058752127206894788649),(1012,69827377872990),(1013,9076870067985174544455),(1014,69822476669742844266422359),(1015,1130537659036631188),(1016,9445881522749001416894),(1019,4990022472863264745527480802885670),(1020,69825498669118),(1021,1148524020133937318),(1022,14362140743),(1023,81922005573714),(1024,9076843046387410083975),(1025,124807187701924),(1026,124806717800596),(1027,1040432131183132807),(1028,56630687973398),(1029,1108016912255041711),(1030,9445881522745175892149),(1033,232759024658543927256024277013),(1034,12148162693),(1036,999899734335553686),(1037,9445602261084432236694),(1040,131407076384942),(1041,139101174472878),(1043,106115154362518),(1044,69827377872958),(1045,1135007166018068534),(1046,17114259637),(1047,9445881518899099713708),(1049,1108003718786638002),(1050,118210453495989),(1051,53332421550148),(1052,69825498669088),(1053,140204712845505),(1054,106115690905654),(1055,572013784035156050),(1056,247725470047715335),(1058,8389361723),(1059,9408979022453853921468),(1060,3837386676580274069545),(1062,68725651152941),(1063,68725651284027),(1066,69825297104955),(1067,69825297129531),(1068,141295700901952),(1069,4685909891720273322016),(1070,66498779337639292866560134),(1072,9261089781600605954142),(1074,68725584339004),(1075,1819489987478298665),(1076,12819292332),(1078,68725987065888),(1079,121502545199136),(1080,140202162446514),(1081,463906499438460975),(1082,77078245480477032680317118),(1083,9076798001593969074199),(1084,9297978721614351212598),(1085,9445687834975312445456),(1086,35737819324436),(1087,468430992672694351),(1089,53332622442513),(1090,53332622876737),(1091,100616454529047),(1092,127556503502957),(1094,1076457629264707728),(1095,77380661308229890700910740),(1096,55312193634059060834254911),(1097,55313042283380487756718167),(1098,103366241132692),(1099,1153058410180968679),(1100,9187550532977523703905),(1101,56631157776469),(1102,1121523314097315975),(1103,136905171460193),(1104,1148557009912316094),(1105,9408965514402811355326),(1107,563000535318634528),(1108,1126036811544150194),(1110,463901001544704022),(1111,9187518950046777983038),(1112,572010484829167681),(1114,103366241099924),(1115,35737685082132),(1117,46733606707253),(1118,99517144924307),(1119,1153061708313141438),(1120,140204712665261),(1124,571992890830938144),(1125,1121499673456427156),(1126,8744680027829260558468),(1127,17181909223),(1128,1121516168345706642),(1130,106115489988780),(1132,1148554809747972277),(1134,138554371571901),(1136,53330676531260),(1138,35738289086496),(1139,1148524020133838998),(1140,1040432131183288470),(1142,100617462030484),(1144,139654017433777),(1145,103366643851433),(1146,1040435979809603750),(1147,9408911461862038323398),(1148,38386715538020300621275180),(1149,127006882062505),(1151,4612122914325050957877),(1152,77380587633871626241040558),(1154,563017029805056045),(1155,28110661563314022130049030),(1156,1764713253186827332293595865694212),(1157,563000534513369133),(1158,16040902799),(1159,391858251249369095),(1160,1098994319703179412),(1161,490949539357368390),(1162,1153061705090981983),(1163,572025879535558743),(1165,106115422920873),(1166,9335119953376042066052),(1167,131406002446470),(1168,609136625549358436973200851078),(1170,4990047236500344315675665480597638),(1171,1153058410180968631),(1173,9408979023553500029150),(1174,495453140528382039),(1175,54432000286740),(1177,1044935730206638215),(1181,243207025671061508),(1182,69827377766460),(1183,8818336396986193051784),(1184,9408979025203304448222),(1185,9408879915220948369577),(1186,9445872513900345000109),(1187,53332622811168),(1188,74357719601440899416244374),(1190,1134986279256858705),(1192,9445854496202494558262),(1194,14905261978522136944672),(1195,68725987065921),(1196,4058752127205888016406),(1197,14161494171),(1198,18135842874295424141901830),(1199,69824827506767),(1201,1783478785128718412),(1202,68725181481013),(1205,130857387352233),(1206,117661570228361),(1208,459421593857802316),(1209,609138438938087858917432672390),(1210,1108003718115508390),(1211,468400752277356561),(1213,38388006895682650913808439),(1216,423386199232012307),(1217,963883583311110295),(1218,8191336262859966857351),(1219,8191336257911895941255),(1220,572008833883758630),(1222,118208238616712),(1223,118210252169382),(1224,572013783833829438),(1225,38387232159441056772317225),(1226,161082346160172),(1227,68726725238869),(1228,88515048620080),(1229,3136189716049103593478),(1230,69827377856572),(1231,126457663250575),(1232,103907406004244),(1233,200664764760108),(1234,69826370871355),(1235,143617668984422448746939432964),(1236,68726725271643),(1237,436895898468458528),(1238,53331683287072),(1239,105007723020320),(1241,563017029469773901),(1244,270245118056210477),(1245,418867754385711137),(1246,468430991934283783),(1247,25994192765705135744663556),(1248,563017030140862524),(1250,68725986828350),(1251,53332018733109),(1252,106115624304816),(1256,15089828495700107870212),(1258,572025878461669447),(1271,88255421988844984502124548),(1272,14905541204448014311456),(1274,563000536124137532),(1277,17114243126),(1280,74357498236005667501957255),(1281,106115691372716),(1285,15053115172981817532478),(1289,127005875339414),(1291,1139541013356273814),(1296,1153027620096893088)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b405a85a70641 0xafa047c3a70746 0x173c2f5809b01e6 0xfe419085df0bee) (w 0x75c29189b30742 0xe43f48369011e 0x1d2204dc38d0766 0x241413080ad016a)) (q (w 0x75c04d8729074a 0x1adc1d987e90072 0x41c685230d6a 0x26e0188027000e) (w 0xe3435b8813074d 0x241a06fc031004e 0xe341d980390512 0x1adc1d9809501e7))) (q (q (w 0x26c0188027071a 0x3cc35b409581be 0x4f2079c0270062 0x3cc0664095812a) (w 0x26c04a866901be 0x26c20186628137 0x204c35b4095812a 0x2541c683a50062)) (q (w 0x266c1d34095804e 0xecc01c802701e6 0x26e01886b7071a 0x26cc04783f90121) (w 0x23e1c6895f0a46 0x164c40d88230479 0x4c404786470266 0x9c003809b0c76)))) (q (q (q (w 0xecc01c80c30c72 0x404a86b7071a 0xe92047c3f10062 0xe4013808f1336) (w 0xc435b838d0766 0xc43bc86408063 0x404a8027071a 0x92c2ee85e08063)) (q (w 0xe341d8831d0132 0xd2419a4039841e 0x16c4040833d011f 0xe41db8013018a) (w 0xc41c6806f0002 0x1c2158429004e 0xe3403780028003 0x9c35b80c50dae))) (q (q (w 0x202000c0010062 0xe8c00384290856 0x41d280ad00de 0xe0138031071a) (w 0xe9400187a10dad 0x1bc10780010746 0xc40138007071a 0xe06a87688003)) (q (w 0x1e24f89210915 0x1f82009c7e1090d 0x10043e8402783ce 0xe62d0869c8063) (w 0x1be11b829f0e45 0x127c36080270c21 0x142c12d84ef04aa 0x24624f8896804f))))) (q (q (q (q (w 0x1dea04ac1430ec5 0x1740074099823e 0x33600086a68137 0x69206fc3f10d95) (w 0xa7c47988030ec6 0x3ce0ca819903b2 0x25ea02bc0570465 0x18c04d40fd8802)) (q (w 0x118c0e2873081ff 0x13e445a880508ce 0x118a082c1470942 0x1ffc08241078f36) (w 0xe2095c0cd071a 0x4ac08280a707aa 0x118a01cc0cd071a 0x41611988050a8e))) (q (q (w 0x3fc079c14701e5 0x33425080ff8c3e 0xa43cd40398072 0x8e4014c46708c6) (w 0x692095c4e309ce 0x8dc119821d027e 0xe601c86568263 0x4ce20e82d51145)) (q (w 0x1d2a09ec4f50e1d 0xf5434c4169862e 0x51c09587848317 0x1434495418d8942) (w 0x8740d2418f897a 0x6ae1f4841a8337 0xb1a0c6c4f90319 0x6c62a783010956)))) (q (q (q (w 0xe20ddc4b10911 0x435681c58902 0x74e25e832883a3 0x756089890d0b01) (w 0x7420fac175000d 0x100439641d187aa 0x9542b786c0842f 0x86624f817511d2)) (q (w 0x8f61aa80630e99 0xe20bfc1d902fd 0x1de434e42438f92 0x7141c6803903a2) (w 0x71613c82048073 0x7d20e8c9a3094d 0x242071c0e30a16 0x12843be41f589ee))) (q (q (w 0x59c2ec8962840b 0x1ef40b68820848b 0x137c26c87fb0c02 0x1e2848006849f) (w 0x249c26f8943049d 0x98e3598664849f 0x1120ddc3190375 0xb1c1c440458562)) (q (w 0x49405882a5053a 0xe42c786988163 0x22ec3314039819a 0xe6121803884cb) (w 0x198a121c3d50d2d 0x2c433d427387aa 0xe43af82050a0e 0x8140588672840b)))))) (q (q (q (q (q (w 0x81627a80390122 0x19c201cc0390161 0xe6102803907aa 0x1902102c13908d5) (w 0x17241d9427587aa 0xe3418e875f04ea 0x1f3434b40398072 0xa7627a83d504eb)) (q (w 0xe9c1f981a90765 0xe3421280c5074a 0xa7405984250d6e 0xdec17240398072) (w 0x1992062c4c106ee 0x6a628f88970a16 0x2cc327849b0485 0x6a601c84f50352))) (q (q (w 0x20641ad429d8ebe 0x107409280d5059a 0xa7418e82730dae 0x19ca0d4c0390352) (w 0x19c428f875f0936 0x6a432e83d50a16 0xb2201cc4f50072 0x9ce2bd81a99182)) (q (w 0xa7616487750fe1 0x106c1a183e90aed 0x14c427a848d0daa 0xafe3e4869e855b) (w 0x1de413a42c587aa 0x9d61ea838d09ea 0xa72156c3d50559 0xab418e82a5071a)))) (q (q (q (w 0xb1413a839f08da 0x4944d081b084eb 0x141c285866b041e 0x13d4059827509c2) (w 0xddc3f840398072 0x19c213ac5310af2 0xe3401c83d50ef2 0x232c275845e8073)) (q (w 0x3ac0d8429d8466 0xa7627a829c8363 0xb2e32a883f0ca5 0x147c1c6849b053a) (w 0x196a16fc3d509ea 0x13d428f82df053a 0x126c41f865485bf 0xb96151865b0ca6))) (q (q (w 0xe3428f83d505be 0x43432b42df89ea 0x195a16fc2df021b 0xb7e16f82e98546) (w 0x694299821d0f05 0xb2c32d43038c12 0xc140ed849b0606 0x13d428f838d0602)) (q (w 0x147c1ea80eb05ca 0x6c2075c4f5071a 0xba407584e109ea 0xab2075c03905be) (w 0x6c61cf813d0936 0x4cc2bc84bf0ba1 0xa9415188230592 0x3ac29885070362))))) (q (q (q (q (w 0x15e201cc039071a 0x3ae18e853102d6 0x5ea01cc0390ce9 0x164433a4133923e) (w 0x9a430640398072 0xa7c138882e82d7 0x147a0d8c7f105c6 0xe424884f50b22)) (q (w 0x142435042718cea 0xab60588644854b 0x9c401c82a5092e 0x288201cc6750b22) (w 0x35440d4271824a 0x33601c80cc854b 0x13ec230891d08cd 0xe601c86a68597))) (q (q (w 0x6fa024c0490915 0x65a0dfc713060e 0x12fc24142df8dea 0x121a172c1a91046) (w 0x1e5c0c94303897e 0x246c0a380950dea 0x1264156430d88b6 0x195a156c039019a)) (q (w 0x191434c830d0f92 0xab42c984990f66 0xe606684910072 0x16ca066c1250549) (w 0x4c24542a58166 0x6943cb83028027 0xe433a42ad8a1a 0xc0e28a89488073)))) (q (q (q (w 0x105a0ddc1550375 0x13143e342db85b6 0xc6e20e8602861b 0xafa190c42d0c05) (w 0x8a215fc58f0b06 0x84437d4337840a 0x126c49382648677 0x1f2401c84f507aa)) (q (w 0xd0c20d890084cb 0x22842bb81e7067e 0xc741d9841d1282 0x13d41c6839f0d2e) (w 0xc321a4c5070a62 0x1acc121430d84ea 0x9ac1544243871a 0x37c29886df128a))) (q (q (w 0xd24121841d1142 0x2cc01c84f505ce 0x37e3e48265058a 0x1a64121c8b10071) (w 0x37e1ea80df04cb 0x37c15f858f04c9 0x5843e940df8cae 0x8a20b0c2e101aa)) (q (w 0xfb41ce42bf826e 0x1540c340a38146 0xb1606f86a680ab 0x1f403c81e912e5) (w 0x7a627a848c80fb 0x93a1a4c21b1029 0x1634447424f8b16 0x1ee006807a86d3))))))) (q (q (q (q (q (q (w 0x4aa062c4bd0189 0x78c03e412b89ae 0x58e0b1879c80fb 0x25920f1c4eb10c1) (w 0xd0c03d4385852e 0x16092800480f7 0xe26355849b0279 0xe861ea864f0d3d)) (q (w 0x1a84359841d0361 0x160c28384f5071a 0xe2606f83890742 0xe8601c86ef0d41) (w 0x9961c483d504c9 0x51c0c680ed0209 0x482082c4f501e6 0x99435341218096))) (q (q (w 0x99608e88c8831b 0x29c27a850b0005 0xe82001c18d01be 0x109433382b7115e) (w 0x1a6435586450072 0x90c35740038006 0x6c2001c0030d36 0x37e2c1850709fe)) (q (w 0x1a820d8c38d04c5 0xb8c2c1850701d6 0x203406f841d0362 0x124414e849b053e) (w 0x13fc0c680a70a3e 0xc2c18507058a 0x37c20e889a81d7 0x3ac28f849b0c86)))) (q (q (q (w 0xb1427f85070b06 0x3a2001c6a70006 0x37e22d849b097a 0xe35383d50005) (w 0x412074c11f1105 0x128400182c5073e 0xa7c09840038006 0xe00186a681d7)) (q (w 0x41632084950d2d 0x191208fc4950c89 0x6ec2b241318932 0x63621287391312) (w 0x12440598289037d 0x13bc12c41b18002 0x4c400041bb89c6 0x3540dd41bf8006))) (q (q (w 0x3ae27f80ea8487 0x23d427782210559 0x13a131c1750e1a 0x13ec0d8404f83ce) (w 0x195c001803908b6 0xe600180010f66 0xc000849101fd 0x9d2001c039037e)) (q (w 0xc6c3554039859e 0x14c430c86c88363 0x239432d41bf89fa 0xa7615782e10cf6) (w 0x16b2156c85b089d 0x1dc08941398272 0x44c1b6808a858b 0x864013431b80ee))))) (q (q (q (q (w 0x76c0d2402782ea 0x5d428a892483b7 0xe862c880908713 0xe8e22d81490f69) (w 0x178a027c04f12d5 0xf9a1d3c27d051a 0xede21483930a52 0xf6e14082930bc5)) (q (w 0xabc24784ef11e9 0x1ba435d83190962 0xf8628a83b50772 0x1aec25887eb0765) (w 0x69c17843e78aca 0x632117c287045e 0xee20c6c4250d76 0xee063824d0076))) (q (q (w 0x25ac18c84b10dd5 0xc441a2428791f6 0xfbe025825487db 0x24221f9c315001d) (w 0x9c4934137826e 0x83c09b4027893e 0xfe600b8228826f 0x1d121fdc3951301)) (q (w 0x1a621ffc2bd02ae 0x33c0ce440d87a2 0x2e405e800e833b 0x2f643e86668173) (w 0x1872063c0c71081 0x280c30544138bca 0x2a405785ac882f 0x10a622981128837)))) (q (q (q (w 0xf6a216c40d0d05 0x10de063841b8836 0x1f9201cc5110071 0x110221dc7e7122a) (w 0xde6087810b06f2 0x10ea22ac4cf0765 0x47c3fe866702be 0x49405882d30c8a)) (q (w 0x10ee16a83ad0d42 0xc6c08583eb0225 0x494038431b80ea 0x47c0af89590186) (w 0x23040d2891b0c8a 0x143425884c30d42 0x10fc13a86670afa 0x105420c83450642))) (q (q (w 0xfae16a86570dc2 0x21609280bf0109 0x117e29882e31201 0x1bda0f5c15503d5) (w 0xffe10783ff086e 0x63a21bc0bf046d 0xcfc18b418f886a 0x91c35d42cb8596)) (q (w 0x10d63f285570d66 0x2552235c3810bbd 0xe044d6446f874e 0xad40f782ee88e3) (w 0x17dc4f8446f88de 0x1acc3c444839072 0xcda244c3930a52 0x83c06383fb0576)))))) (q (q (q (q (q (w 0x31c42a82048577 0x83c1fd82bb0452 0x1aac172843a8577 0x30c4ac42e58cea) (w 0x494089811f02be 0x1434258837b0d42 0x199c0d482750afa 0x10742518675068a)) (q (w 0x22b219bc531089a 0x1c410786a10186 0x9d4333850d087e 0x19d41a281a90072) (w 0x12ac3228337022e 0x10541f886ed0952 0xb9427e85310aa2 0xe41f586748073))) (q (q (w 0x33441140398d56 0x109413c82bb0cce 0x33615186450cae 0x209a0d4c1770fd9) (w 0x33401c42e581aa 0xe0c31740cd8cea 0x98410283fe866f 0xaec107803b07f6)) (q (w 0x9863228205884a 0x199c13080850cad 0x19d4066803904e2 0xec09c82288073) (w 0x21602283fb041e 0xbb404283210ccd 0x1b2425482f103e6 0x17dc4aa89fa810b)))) (q (q (q (w 0x113c4a383f706fe 0xe40428657089a 0x216437864504f2 0x7dc061812300e1) (w 0x47c0af82f112b2 0x15f428684b10d42 0x13f40df845f0af6 0x4da038c5310c8a)) (q (w 0x8a415880a9015e 0xbc40f782ed017a 0xb5a066c667041e 0x33432b829f0986) (w 0x1c420a8419068a 0x21420e81b10cce 0x1aac32282790072 0x17da038c039023a))) (q (q (w 0x251c159885b0912 0xbc40f982ed089e 0x2163228279084a 0x212066c05b001d) (w 0x1c601c8071023a 0x7b40fb80770111 0xad41c086fa810b 0xbc4177828d04fa)) (q (w 0xdf41af811d010a 0x113420f81b10cce 0xfc4255864508a2 0x1bb42548415068a) (w 0x1aac2988551023a 0x215c241408589fa 0x1094227885b128e 0xe403880850c8a))))) (q (q (q (q (w 0xe634c8039023a 0x1c617a81a91045 0x7fc2aa81c311a9 0x2260d08128810b) (w 0x274208fc05b01dd 0x1b1401d413787f6 0x4de1fd85b1026e 0xbc209cc9fb0cad)) (q (w 0x5aa0d4c28d03e6 0xe541ed85a707f2 0x155c0ad803709a6 0x199a0b5c7e50d66) (w 0x57c35d83b9110e 0x1f94359831d02aa 0x12e20d8c859084a 0x132c35d855f03ae))) (q (q (w 0x78c50b8554837f 0x1c40df83b50186 0x8140b586670d42 0x5ae29d88590cea) (w 0x13ac10e80850465 0x195c2e082a3086e 0xc1c1862f02d6 0x17dc30b867509fa)) (q (w 0xab4042c5df0bf6 0xfdc1f8853b10b2 0x21620b5c44f089a 0x5ac29d81e3884a) (w 0x5ae32284430072 0x14ec0b581e3128d 0x5ae09884430072 0x10dc0f9c21d0251)))) (q (q (q (w 0x8ac15786570546 0x8a627e84d30d76 0x1c432b82050ccd 0x1c629d88590546) (w 0x3bc278805b10b9 0x98632b85c1086e 0x81411582130191 0x30c2df807104c2)) (q (w 0xed42f4831f0d42 0x8a44af83b30d66 0xfdc0818101080e 0x216408b84fd0006) (w 0x1c608d862f0a76 0x2161bf83810109 0xabc07880c306f1 0xe4c3fc83b7076a))) (q (q (w 0x1c4225808507b2 0x161c08b8443075a 0x6fa038c53b10b2 0xe4c2fb861b0362) (w 0x87c066408590b2 0x1704008843701de 0x4610281370cae 0x22616680890c15)) (q (w 0x282c21b82af03e5 0x199c10280110cae 0xed435080c30112 0xdfc04283b30d66) (w 0xfc42a4844b0702 0xc08d862f00e2 0x14ec42c811709fa 0x110c01c864502d6)))))))) (q (q (q (q (q (q (q (w 0x110c01c853b03c6 0x12ea008c1310cea 0x1f94267847502b6 0x3a038c6b3063a) (w 0x24ec18a8085805e 0x29c05783ab0c4e 0x99c26a822b0716 0xbb40f788670586)) (q (w 0x199c1448743072e 0x116c286846f0272 0x1c435085ff096e 0x17dc2fd85ed0c36) (w 0x13f42ac85310c8a 0x4422683f708e2 0xee2038c44f06fe 0x1acc18e84cf02ce))) (q (q (w 0x1464038859a8113 0x4417384430072 0xe5c1f983aa80e3 0x116c039895b014e) (w 0x584089810f0456 0x219c091825f0422 0xa7406a851103ee 0x27ec33382890e86)) (q (w 0x19142fb846f0272 0x4417384fd0a62 0x108c212841d08e2 0x14642cd8071083e) (w 0x4417384430072 0xa7406a81128073 0x48c23789fb0cce 0xd1431785f700ee)))) (q (q (q (w 0xe9a038c2e70c8a 0xabc17682ef03de 0x11bc33580d50226 0x18d42fb80770246) (w 0x107c03887dd068a 0xe0c1bf841d084a 0x105420c8451089a 0xeb4238803907e2)) (q (w 0xfdc22640398022 0x7c3504071883e 0x4408e80388193 0xe605880118262) (w 0xe2066c1031375 0xe6173853b10b2 0x19418d882305f9 0x18bc06a82cd040e))) (q (q (w 0x45c22186670236 0x40609181fc81e3 0x3ae32b85c101d5 0x10d41ee849d0d41) (w 0x4bc081c1fd1046 0x18bc01c820700ca 0x113c1c1837d0cea 0x2bc2d940398022)) (q (w 0x4dc0fe80eb0512 0x18bc19e80650246 0xdfc1c183f70072 0x113c226894706fa) (w 0x1aaa01cc0110006 0x81c032837d0206 0x334317844b01f6 0x208a07dc11b022e))))) (q (q (q (q (w 0x40e1ee819702e2 0x441ae80fb0cad 0xe408e86750072 0x25409086aa8073) (w 0x127414388fb0712 0x177404486a108b6 0xdfc1fb8667067a 0xeb4227844d128e)) (q (w 0xb4c07840898302 0x47408b86670cea 0xe400883ad0112 0x19410381028073) (w 0x21640584089893a 0x11417640b18a76 0x26e423882890bee 0x11610787430512))) (q (q (w 0xc3a058c0b10ce9 0x3c619c8335002a 0x11207dc4250161 0xe407d841f0846) (w 0xc743a040fb8022 0x7c02b86a10ea6 0x195c2e080eb028e 0x3ec29884fd0006)) (q (w 0x15e0088039083a 0x3ac317857f0201 0x3ae1be83830cae 0x3ec07580570d55) (w 0xe421280110006 0x3c42f9896280af 0x11a41cb83f281d7 0x50c25585ab0486)))) (q (q (q (w 0x199c16082e10a22 0x4402b853109fa 0x3ee21286aa80af 0x16ea02bc03900ae) (w 0x1642db85a3072a 0x1094058801080b3 0xe602b811d0072 0xcd419c801500b1)) (q (w 0x4ea00ac31d137a 0xcec1154057802e 0x2c6249803880b3 0x18ba080c3230021) (w 0x113c1c180898112 0x3ec05880110d42 0xe2058c6750202 0x4dc19e40fb8f66))) (q (q (w 0xecc05e8393015e 0x251c01c833106fe 0x2f633380b1089e 0x108c20f80450ccd) (w 0x11632b80b1017a 0x124430f809b01e5 0x124400880fb0746 0x222022c0450072)) (q (w 0x4407d86750236 0x116022811d008a 0x13a044c4930ce5 0x25419485ab0e1a) (w 0x25ac47d845b06e6 0xe4248804501f6 0xf4434c83ad0022 0x1d74123847a8023)))))) (q (q (q (q (q (w 0x86438389508073 0x225a022c175093e 0x1b0426f82550ade 0x26e39b83a4812b) (w 0x129a058c157134d 0xd8c22a40bd869e 0xc9447b40f390fe 0xb341f240fb897a)) (q (w 0x40e14a82be8203 0x197a090c11b10d9 0x24209bc6610006 0x126c23341578b06) (w 0x182c0f3830282c3 0xf120b3c19f02ee 0x6740ba81951266 0x141c2c1830c82d7))) (q (q (w 0x23e1a6808e833b 0x26fa0d8c311095d 0x6fe10780ad016a 0x2b605683910749) (w 0xe920f1c11b1105 0x79426341f38f46 0xc120f2c48b090a 0xeca0fec3010e16)) (q (w 0x1342102c3931352 0x4d437b4211852e 0x126024817a8427 0x1d5a10cc45b0c1d) (w 0x116c0b042298236 0x25b438d416189ee 0x7942cc84c70042 0x861bb85090ada)))) (q (q (q (w 0xf0c0b387e10605 0x118c11e84668487 0x142c419423d8292 0x39428b83c6848f) (w 0x986444854284bf 0x9ca133c5f301e1 0xf1a139c5870a1e 0x1ee2143c4f104a6)) (q (w 0xdfc225428d8612 0x38412d4295884e 0x1d1a14ec5170446 0x14c42bd890103ce) (w 0xab60f384c68547 0x960128357062d 0x76a079c36101e5 0x21d20edc26b0372))) (q (q (w 0x2802135c32906e2 0x131a158c515064e 0x201a159c5390686 0x3a15dc21b01b2) (w 0x1da215dc2bb0692 0xaec2818515019e 0x103c14881f2857f 0xafc05b82ba8583)) (q (w 0x9601284688577 0xafe31e80030c7d 0x1a4a161c3ed08c1 0xb4e33e86510a8a) (w 0x1aa416bc4810d1d 0x2543ef43038d06 0x12c0bc85150936 0x4c609886a6812b))))) (q (q (q (q (w 0x1a42161c5010585 0x582188c6850006 0x116c1f682c3119a 0x88438543178936) (w 0x73c1a586fa8637 0x213c17882ed0a86 0xd04220431f914e 0x6b429f4321867e)) (q (w 0x244a175c28f05d6 0x23e04787710696 0x55a191c4f50741 0x142c3b6415789ea) (w 0x4060728100864f 0x112198c4950fcd 0x124c35140458a12 0x195c3b0852a8677))) (q (q (w 0x1ecc28c8131070a 0xc1c686a9081e 0x25c426a41318002 0x14ac0a38106869f) (w 0x26aa083c45b0a06 0x4c433743578702 0x104a1afc6770cda 0x112c3f181d706ca)) (q (w 0x8ca0ebc6b50fd2 0x4434043618176 0xd9c4ea43718006 0xd941b187e886cf) (w 0xe2619481e486f3 0x25b2135c26b0f51 0x184416f83730486 0x93c27782210d82)))) (q (q (q (w 0x12c399424f82ea 0xdcc03e81e70652 0x240b4407d8fc2 0x116c0f2817b067e) (w 0xe56194817a85bf 0xb7e16f812500f9 0x1bda190c3210225 0x23821d0c72f0836)) (q (w 0x22444c843a3855e 0x1fba1d5c31d084a 0x137448843b389b2 0xe3c1c880808773) (w 0x1c72040c3a9074a 0x100c34343c58436 0x23e42e180ca87b3 0x134c1c78391067a))) (q (q (w 0x113407c872887b7 0x3e621283f5076e 0x5ea0adc15b08f1 0x13ca1dbc96d1002) (w 0x23ea050c0a30142 0x156411f80450786 0x28e1bf844e808b 0x185419e84a7132d)) (q (w 0x12740a1816a8787 0x1daa0b5c49d04c6 0x1672131c1a50efe 0x3cc19e43dd8a62) (w 0xa4418f845087cb 0xd2c29e431f8812 0x3aa1f5c4050896 0x17941e140eb888a))))))) (q (q (q (q (q (q (w 0x93443b847887db 0x936269838b099e 0x267a18fc11d063d 0xd9447c437586ea) (w 0x16cc35d855f0526 0xea4265838f068e 0x100c22580b30ef2 0xe1c1b6807a868f)) (q (w 0x16c045808306a6 0x1b6c32b407b80e6 0xd4e48d86568107 0xb4416386db1129) (w 0x143429a857a85a3 0x1374272876886cb 0x23d40b5804e86db 0xaec32b404f82ea))) (q (q (w 0xa0e141852682d7 0xfe020803f04a9 0x75a1f9c8350cad 0xa6414280f907d6) (w 0x3e620485230e52 0x1ca20a5c14b06c1 0x1a320e2c6b5038a 0x162c26341d786e2)) (q (w 0x5840d88462850b 0x54c24d845b09ee 0x41e24d81068363 0x22721b8c4090a85) (w 0x233a0bcc17907de 0x110c44e80950b32 0x15bc2cc409585ce 0x142406788cf04b2)))) (q (q (q (w 0x126c22d88990886 0xb9c04a800f0446 0x9e0718026812b 0x14d406f83170689) (w 0x13dc28483970566 0x6c40d0819f08b6 0x12bc01540e38576 0x79446882628057)) (q (w 0xc4c2d484ad09ee 0xcfc194848b02ee 0x116c24d85090012 0x25400583cf0682) (w 0x6c61b783868017 0xc1c35488ff0d05 0x13dc005874b0eb6 0x126c22d82bb0cae))) (q (q (w 0x114121400b812a 0x13dc0ba88fb004e 0x90a013c49b08b6 0x53c1654045809a) (w 0x284c0b38763098e 0xaec09e802701aa 0x2c24d845b1132 0x2e33a83d30cce)) (q (w 0x22743ad80e3001d 0x116c14287e1067e 0x233c2c585910936 0x1e9c0bc8328804f) (w 0x9c0bb84c103ce 0x93c02740278792 0x27c193404d8936 0x68415984f3048e))))) (q (q (q (q (w 0xa1419f83430056 0x162c15d85091016 0x116c44c804d004e 0x13dc24d88cf0b22) (w 0xcfc0048388809f 0x5843a581c302a6 0x116c27b85090b52 0x9443ac40958936)) (q (w 0xddc1bd848b04a6 0x67c14287e10686 0x13dc28483130056 0x126c22d88990576) (w 0x134467858b0b22 0x131a015c2210446 0x5a4390833f02ce 0x162c15d80950056))) (q (q (w 0x116c44c804d004e 0x13dc24d88cf0b22 0xddc1434027809e 0x9c022848b03ca) (w 0x233c2c5804d009e 0x116c28488990016 0x1a72005c6670936 0x88c380402787aa)) (q (w 0x1a2a015c721001e 0xf541e986830902 0xf3c15d8657004e 0x1a2a013c6670016) (w 0xf541e986830006 0x2e00583cf004e 0x1792013c58b0121 0xa5c1b84045851e)))) (q (q (q (w 0x9e27b8026809b 0x127c22d823d020d 0xb5c32b804f8a36 0x14ec1d6839f03ea) (w 0xf542cc4095885e 0x233c2ac853b05ce 0x43c091807e813f 0x159c36880a1022a)) (q (w 0x8f406f80210ade 0x89c11f845b113e 0x19fc29d83cf0a36 0x27c35581f50b12) (w 0x127c28483d30016 0x11c050811480ff 0x842b785670da2 0x227c11e87a7000e))) (q (q (w 0x19fc005823f08b6 0xf4c1e7851b0b12 0x89c03f849f0a12 0x27c35581f50a76) (w 0x1e1429d804e800f 0x1c32b849f0a12 0xadc457400787a6 0x19fc36c84250016)) (q (w 0x1a1c0ab83d50d56 0x1e12003c00707a6 0x127c1918509009e 0x843ed86568043) (w 0xc8c34380270d56 0x1c33683d50cfe 0xe7c027400787a6 0x83c16940218a76)))))) (q (q (q (q (q (w 0x14ec1cf800b0cae 0x14240108784804f 0x1c04a8027093e 0x2cc393822a8043) (w 0x13e01b81be804f 0x3fc32b820f004d 0x13d4048800b093e 0x1c01086a90006)) (q (w 0x92c0278248800f 0xf3c0034021841e 0x9e1e9867e800f 0x13e4c289870f4d) (w 0x1eaa03fc3850cad 0x1fc10e81a5029a 0xd041ce88cf0ad6 0x12fc006800902d2))) (q (q (w 0x126c44f80df072a 0x3f435584f708b6 0x19bc33680030d52 0x8fc28483cf07a6) (w 0x1fe0c580070016 0x1fc3548591119d 0x227c46c82de8123 0x142427c845b0936)) (q (w 0x14ec221800b047e 0x62c1e983cf000e 0xf3c29d82d2812b 0x25432b820f07a6) (w 0x245c35540958016 0x227c46784b10b16 0x24403f818b012a 0x2460d1898480ff)))) (q (q (q (w 0x13dc29d83d302d1 0x15aa04ac49b08b6 0xe742cc84bf0336 0x1c0a988cf07a6) (w 0x13dc03f82e70886 0xd040c5889f08b6 0x15d42b9804e813f 0xb0c1ce88a90a72)) (q (w 0x684256814d044a 0x116c005823f013e 0x340c5889f0936 0x582006c341067e) (w 0x4cc04a800d05b2 0x1c005823f0a12 0x126c22d84f70a76 0x4ca006c18b113e))) (q (q (w 0x126c44f800d0012 0x2c11f850908b6 0x361e7818b000e 0x3424d813d0d51) (w 0x2564cc80c4809f 0x21c3aa81c10ec5 0x254043c1ed03ee 0x1240bd80410012)) (q (w 0x191422d849b0f4e 0xdec1b9836f0d52 0x1c173823f0a12 0x1aac00582b7001a) (w 0x227c19f807f009e 0x2440f240498316 0x11041ca84c7055a 0x1c221823f0a12))))) (q (q (q (q (w 0x116c024800b009e 0xf3c0c5889f0936 0xbbc08b807c8093 0x7940d88047010e) (w 0x241e986a9057e 0x8fc2848395076e 0xadc00680070886 0x1fc005804f0d56)) (q (w 0x116c02483410686 0xf3c0c5889f0936 0x15441f48344800f 0x14c42c184f503d2) (w 0x3618488f88017 0x11e001847f0d51 0x132c054890f12b9 0xa5c48585410b66))) (q (q (w 0x28a024c409041e 0xa2c39a404f8846 0x1fe10f865680fb 0xbc40e7822f00b1) (w 0x17c432b405985da 0x24609f8656810f 0x195a04ac2350cad 0x97432b409f8472)) (q (w 0x31611b86568143 0x195a06fc29b0cad 0x2fc32b40e38542 0x3fe11d8656817f) (w 0x195a083c2330cad 0x2dc32b410f8a06 0x2ee05d8656816f 0x195a08ac4ff0cad)))) (q (q (q (w 0x51432b41338a0a 0x4fe10d8656827b 0x195a0a2c2270551 0x51c32b4153843a) (w 0x5360a68656828f 0x195a0a8c1510cad 0xa9c32b41578462 0x5de3c9865682c3)) (q (w 0x195a0bcc7690cad 0x20b432b401d803a 0x62e304865682f7 0x195a0cdc7b10cad) (w 0x78432b41a1853e 0x6fe40186568363 0x195a0e0c8bd0cad 0x21ec32b41e18dc2))) (q (q (w 0x79e3b9865683cb 0x195a0f4c6bf0cad 0x29432b41f58d9a 0x7de4768656814b) (w 0x30210dc35d0cad 0xd2432b40c1844e 0x87e1b48656843b 0x195a112c7190cad)) (q (w 0x1bc32b4005800a 0x25e04b865680df 0x195a049c0930cad 0x4ac32b422785fe) (w 0x8be1e286568257 0x195a118c3b30cad 0xd8432b42338772 0x8de1b68656846b))))))))) (q (q (q (q (q (q (q (q (w 0x195a11cc2d10cad 0xd4c37a414b8296 0x1aa211ec2fd0477 0xf742be423f870a) (w 0x13ca121c50d0b02 0x112123c53702a6 0x133c359404584fe 0x93e14b87348497)) (q (w 0x27a128c0030d51 0xf1a129c4d709ce 0x86c1eb425d81ae 0xa1603f80c484ff) (w 0x53c23481c70059 0x53e204824e805b 0x255a07cc42501f1 0x1494228831f06c6))) (q (q (w 0x3ba0e3c4090a82 0x312127c05b01b6 0x8d2147c2e909f6 0xdac4d2423582a2) (w 0x20a214dc78d03a2 0x3841e3429f896a 0x1b1a070c5170736 0x129a01bc745006e)) (q (w 0x116409d85d50c2a 0x270426584d1051a 0x1f603e80b50516 0x1f405ac4cd1215) (w 0x3fa03ec28b1382 0x126402a40ff8ece 0x4ee09e810680ab 0x942145c12300f5)))) (q (q (q (w 0x179c13340fd81fa 0x25ac32242678bf6 0x25e04b8644851b 0x197a139c1ab04e5) (w 0x10241ec42a190f2 0x121c0e9848a854f 0x197c098866083a7 0xab60a386448553)) (q (w 0x67c0d181450015 0x1c0ce82751142 0x1532005c5830a0e 0xb120a2c5310b0a) (w 0xf2c347419d8246 0x6660cc864484eb 0x1a62159c151020d 0xafe34782bb879a))) (q (q (w 0xfb2161c10f0189 0xd6442342c58f16 0xb2e08a82e903c2 0xb4626d84ef0189) (w 0x1ca4169c2290c69 0x17c13c840905af 0x3b408342d9803a 0x4d4266854104f2)) (q (w 0x7340e781850492 0x8a40fc418580a2 0x73642682e7108a 0xf2c1534185830a) (w 0x1a3c322853b030a 0x43c04f4185857e 0x73e09a80b700fe 0xb6421e801f03a9))))) (q (q (q (q (w 0x8c40718083058e 0x49405d801d04a6 0x10f416b401d81ae 0x8cc08383c704f2) (w 0x102407680d704a6 0x7e00e80670086 0x7c02d81cf001d 0x6140c48135003a)) (q (w 0x191402882bf0d1e 0x2dc03f809e803b 0x191424c801c803f 0x741f98666803b) (w 0x38c0a5401d8d1e 0xe3c1bf878c80cf 0x1e7c1a581b5074a 0x29c0f9841d0896))) (q (q (w 0x27e15f84090b82 0x167c29e86130179 0xe9418584cb0722 0xbc0f982990752) (w 0x7d415f8409014e 0x1ec17b8112817b 0x110c0f280ed80e6 0x7d41148629025e)) (q (w 0x2f40fa80db017e 0x27e15f868f013e 0x7404f81251319 0x10743e1401d8d1e) (w 0x36c0778043078e 0x13c403f8151001e 0xba41478107021a 0xa5431a4043866e)))) (q (q (q (w 0x100c22880810236 0x2dc007802f066e 0x27e15f80a70176 0x27c02181170f5d) (w 0xafc00e86a9066e 0x4bc07640438d1e 0x2dc03f828e813f 0x8c1a881aa817b)) (q (w 0x110c06b8073013e 0x3c127805b073e 0x4bc05e82e9046a 0x74354804303ce) (w 0x252011c68f057e 0x54c13b874f08ba 0x7fc08583bb077e 0x1ec039809f05ee))) (q (q (w 0x8d400780db022a 0x8c09780bd05d2 0x1aa415f844303ce 0x8e021868f003a) (w 0x1a3c01183cb0d05 0x7d4159800e8047 0x14c416582728087 0x1aa41e5802303c2)) (q (w 0xafc221868f003a 0xbe449f8580803b 0xb2411883c10106 0x19c09e80630276) (w 0x143c06880db001e 0x70400740238126 0x8c077805d00c6 0x55c17c81588047)))))) (q (q (q (q (q (w 0x3c16a823d0106 0x24c01180bb016e 0x19e19b84508047 0x8c03dc12f022e) (w 0xafc11386a90812 0x2352011c68f003a 0x51c37a80950a5a 0xfc4174811506a6)) (q (w 0x722049c21b054e 0x24425581bf004a 0x8ec174811511aa 0x1ec18240258436) (w 0x1ca40f382d280f7 0x9e428c84430b2e 0x165c049823b00f6 0x9435485190886))) (q (q (w 0x1a9c15f801d0046 0x8e05b8284803b 0x9e4174893d0d51 0x1ee06e81b0804b) (w 0x7634783cf0039 0x1132049c3cf0d4d 0x9fa04fc35704da 0xf5a05ec01d075a)) (q (w 0x8e418085970022 0x1a9c00e83ad024a 0x136427580c481a3 0x7f42c586a681b7) (w 0x4941618153020e 0x1b74069804281db 0x4342b4807f01ee 0x6dc10481dd01b6)))) (q (q (q (w 0x4a428c821f017a 0x3b41618153020e 0x2232021c2d51392 0xb544e48129036e) (w 0x1464083821f017a 0x10c07682c302a6 0x34c03c84288087 0x53411c800f034a)) (q (w 0x54c0fe807f046a 0x1e609281070586 0xf411c832102d1 0x8d400780d301de) (w 0x3442c883d30a3a 0x54c03f81fd00f2 0xeb409282c309be 0x10c08382d1003a))) (q (q (w 0x77c45f87c4807b 0x103c04182c7025a 0x1a0c07182790262 0xf417486a907a2) (w 0x1652021c01d07aa 0xf443418131081e 0xba43548279003a 0x18ba021c043007a)) (q (w 0xba435486990452 0x37c0ff803d0086 0x1a6203cc03d0dfe 0x1aa400e86ab01f2) (w 0x1e4021803d05d2 0x96012803c80f3 0x2f203fc58b0d55 0x2f603c807f0086))))) (q (q (q (q (w 0x1442b681eb030d 0x322068c0ef0226 0x30c1da8809083a 0x148403a81cd01a2) (w 0x1e8c11485410c5e 0xbec17a82f90932 0x191404181cb0812 0x1aa403c8025017a)) (q (w 0x7401e827905d2 0x1e40218596817b 0x1a9c05e803d05d2 0x9603c802500fe) (w 0x1a7c29183bd004d 0xba435482790b16 0x10c01e802500f2 0x11e42ae824a804f))) (q (q (w 0x1a7c18e83311092 0x1a5c082815f006a 0x86c322801d00f2 0x94013869b0cc6) (w 0xde43e5407f8086 0x25dc13340bd8856 0x20a447c81ad0366 0x12641cf80bd0e7a)) (q (w 0xd3c1208182817b 0xebc47c81ad0366 0xd9c39e87e91052 0xfc41fe8411017a) (w 0x148c24c8729133a 0x1fc23680350d3e 0x9e4099821b0c8a 0x198c03c82e90d52)))) (q (q (q (w 0xf404181cb003a 0x10c01280270d36 0xeb4021802707ae 0x7a438f4027803a) (w 0xf624c8000806b 0x12012c0250d31 0x9c01281f708a6 0x4c4341400580f2)) (q (w 0x9e24a8000804b 0x11a021c5c10009 0x1400e8043014e 0x7602e8644800b) (w 0x1a3a021c4810009 0x10e0218047879e 0x10c02ec251008d 0x1912021c3d30d06))) (q (q (w 0x65432240798942 0x18c4098862880ff 0x2fc08c80838c56 0x96c26b850b00de) (w 0x16c01f804105ba 0xb9c1e680d5027e 0x16e098868e8083 0xc44348847f0d59)) (q (w 0x29c05f868300b6 0xf3402080ef07aa 0x3ba020c0d5022e 0x16a037c0d503ea) (w 0x66c15540bd879a 0x29407a810f0046 0xb9c05e800f0622 0x17c1ea83cd07a2))))))) (q (q (q (q (q (q (w 0xf3408c80830d06 0x7d411b83d107aa 0x4fc06a804100de 0x10608e8699022e) (w 0x17e3308011026d 0x1be01080370101 0x942041c4e7050d 0x1c12140318062)) (q (w 0x2fe28681d2814b 0x1912064c13f0c41 0x80c32240d18402 0x36e0a0864481a7) (w 0x1912048c0910c89 0x81c32240df83f6 0x3b624e864481c7 0x1912032c0650c89))) (q (q (w 0x184322406380c6 0x3d609e864480c3 0x191207bc16d0c89 0x5c432240f982de) (w 0x42e0ba8644820b 0x1912086c1430c89 0x5cc32241198292 0x4b60c986448253)) (q (w 0x1912099c1910c89 0x6040be4137832e 0x4f6085848a8277 0x50625a84770ac1) (w 0x11a209ec5150279 0xa7400741438a02 0x145c4ba414780c6 0x34c030808c8293)))) (q (q (q (w 0x4a4007406180d6 0xb8c25f80a480d7 0x13a41ba825c814b 0x52e21e81d50226) (w 0xf9a0a8c10b0ff5 0x95412d82af09de 0x145408583e10186 0x46608c812c82af)) (q (w 0x95206dc0db0265 0x95a0acc12901ce 0x239a0b4c09d0276 0x41a06cc0d90252) (w 0x51a07ac0bb01ea 0x5fc03f41478216 0xc6c09b416d8332 0x69209bc25504b6))) (q (q (w 0x1c34110825501ee 0x42c172416f8c42 0x5ce03280ee82e3 0x36a0bac2230459) (w 0x98c00780d100c6 0x137c27784f10446 0x36e0a880d90216 0x6600d80190ded)) (q (w 0x9aa00dc30f0f7d 0x67c0d184eb09de 0x36c0a880d90216 0x5d206dc2cf0a1a) (w 0x3b410c4151819e 0x4dc03f41758216 0x5f615c829e826f 0x12fc0d2810d0f55))))) (q (q (q (q (w 0x15f426c8537068a 0x5fe22d857b06ca 0x198c32e89c70cbd 0x15c40aa87f68303) (w 0x13b422b81bb0292 0x52606e850f09de 0x13ec255810d08c5 0x74031800e821b)) (q (w 0x6f40e181988307 0x56423e8082830b 0xb8437288710fa6 0x14642ce8531087a) (w 0x1ecc0a4810d01ba 0x3740b785190b3a 0x14641eb81810d42 0x68404881768107))) (q (q (w 0x143c06e81b10192 0x2dc0bc4091822a 0x2ec03540c9819e 0x14440648179044a) (w 0x199c04883d680d7 0x20e28c859d0106 0x24609480e7045d 0x5bc0cf82e10619)) (q (w 0x143c33380dd0193 0x35406440cf8106 0x20c067805f0a22 0x19a4150807c8193) (w 0xcba03ec65d0cbe 0x20c03e80cf887a 0x33c331407d8192 0x14641eb808300fa)))) (q (q (q (w 0x374087806a80fb 0x1982035c07d0cce 0x1ac0bd865f0002 0x1a0a035c7b300fa) (w 0x19c203ec675138e 0x1ac03e867f1176 0x19e201806680d7 0x35c28781d50246)) (q (w 0xa2c033407d887a 0x7b407a8023001e 0xabc16d82ef02c2 0x47408a853100fa) (w 0x29c16040238d52 0x35c032812301de 0x8c20080990c5e 0x1a0c3d980010d1e))) (q (q (w 0x2f434c867500d6 0x35c0a540238d06 0x8c287812505aa 0x8c012868e8047) (w 0x19744e386628047 0xc1c27780fe80cf 0x1294087846508c6 0x1e94183826080d7)) (q (w 0x1c608e807080fb 0x19d2035c27900d5 0x4da033c0671176 0xac408580dd028e) (w 0x1434041c0ed08b6 0x4da064c02300ce 0x86405f88010096 0x42c286845b01da)))))) (q (q (q (q (q (w 0x8c03380c90097 0x22ec1af4067879a 0x2fe03382a90a32 0x2fc033804b0045) (w 0x2fe076802280cf 0xe14033883b0d51 0xb540bf40c983e2 0x1634219845b01f6)) (q (w 0x19c064805b0a1a 0x41a033c0bf0046 0x119c014835511ba 0x3b4156810f08c6) (w 0x43c35c402988b6 0x25205fc45b055a 0x2940d2409582a6 0xd1421c8399048e))) (q (q (w 0xab408680fb0e0a 0x3b408a850d08b6 0x296354802300ce 0x100405fc0ed017d) (w 0x8c20780be8193 0x29605280bf80ce 0x32405282510d1d 0x1434c80670046)) (q (w 0x12a421840a580ce 0x63c10681450546 0x8c2868585022a 0x1aa2011c0a500ce) (w 0x8e3418023017e 0xb3c085898f01b5 0x2964e3869880cf 0xc347883b0ce9)))) (q (q (q (w 0x16c1e6823f014a 0xf601e868e80b7 0x2652052c05b0271 0x15413e89ef03de) (w 0x1a42d6810902ba 0xf8c18583330156 0xd5c04f883707be 0x22141b181a90706)) (q (w 0x11bc2dc840308a2 0x16c2ac8499023a 0x19d40528699075a 0xf3402d80050046) (w 0x8e3418023007a 0x40a01ec0dd0141 0xf2c0114055841e 0x1a60b183a680b7))) (q (q (w 0x27e08e8291038d 0x28633d89c70d11 0x199a052c4030d11 0x11e4195816504be) (w 0x24bc20e832d005e 0x114414a83a90102 0x1a8420180b30f76 0xe641a186830d56)) (q (w 0xb344c7402f80b6 0x84c23340ab8216 0x3b422d84fb0cce 0x1aa41d483070106) (w 0x1a0c20180b3070a 0x382017c02f0a26 0x1440c183390632 0x2fe02d86aa80a3))))) (q (q (q (q (w 0x1dc33a80e30115 0xcdc45b80650246 0x1de422884d306fa 0xd1434184030166) (w 0xb340ac402f805e 0x1d441188d480ef 0x38c046808b00da 0x22dc03281230cea)) (q (w 0x1aa4269837d066e 0x2cc1c2877908a2 0xbe01786830806 0x19ca036c0dd01dd) (w 0x14403640758106 0xea400c85a280a3 0xdc06580210b7a 0x208a00cc0ad041e))) (q (q (w 0x38c4c782fd01ee 0x1ac433d8635107a 0x19ac1c2811d0236 0x1d2010c11700b6) (w 0x67419540378a2e 0xdc05582cd0c5a 0xce4029803308f2 0x2041c5825f0632)) (q (w 0x29c060892f074a 0x107408b80e500a2 0x111c2248667084e 0xce0178021023a) (w 0x71417e88231299 0x3c0d280d100c2 0x263c111822101ee 0x19d4166810100ee)))) (q (q (q (w 0x45c201844b06fa 0x8408e80330cce 0x38c17e4021805e 0x6431a8279055e) (w 0x294050811b054a 0x6608b805b075a 0xce01780cd0041 0xea41c782930019)) (q (w 0x2cc3bc82a500de 0xde18483da801b 0xcc21383ad0019 0xd1c01780210032) (w 0x1a0c01780210032 0x145c04187b2801b 0x171200cc00d0cce 0x1bdc3548307026a))) (q (q (w 0x100c05983850752 0x6424887b308b6 0x199a006c683001a 0x9e410b867504e2) (w 0x1bea00cc4010e52 0xe3c14083090282 0x26c1d4892f0996 0x2cc1348779052a)) (q (w 0x3435586a10806 0x165c00c402180b6 0x6622185190a76 0x39423484ab082d) (w 0x13ec183813508b6 0x1aa41d487870cea 0x6420180b3138e 0x8402d86ab0cce)))))))) (q (q (q (q (q (q (q (w 0x1de401b83a88033 0x1aac14a80b304d2 0x6402d83ad0806 0x3b42314019801a) (w 0xbe434878e8043 0xc9400788f10231 0x4f4158829d090e 0x3b428b845b0216)) (q (w 0xde14482648067 0x129422d85010041 0x37c1ad4021826a 0x161c37f812505aa) (w 0x44c06982da80a3 0x14e09180730516 0x88427585b50fa5 0x144417082590446))) (q (q (w 0x35437280f70216 0x1a4c3ed869480c3 0x109443686a880db 0x1b6355809300da) (w 0x1a3c001842f0d4d 0x19d408e806d0126 0x1b635380430d32 0x19d414489af0015)) (q (w 0x2e353804300da 0xc005811d04dd 0x1a9c049868f0086 0xf4c181400b8d32) (w 0x2e353800b0126 0x2c036c3d50d4d 0x10e02186748017 0x6600580190d05)))) (q (q (q (w 0x19aa037c1d70d45 0x1a4a039c66100b6 0x19ba03ac6b100b6 0x19a202dc67b00b6) (w 0x28c2fb405f80be 0x1de23888390842 0x20e2d981af0ded 0xcd203bc11d00ed)) (q (w 0x22e1c0840513ea 0x744078820507c9 0x17d418e800b0002 0xa5c045408d8bca) (w 0xc740058499011a 0x1cbc02b85b2811b 0x24e05f868e80af 0x241204dc0230d11))) (q (q (w 0x260c0b340a1816a 0xa340ba80130982 0x116c07685150216 0x4c421640138096) (w 0x17a051c00b057e 0x4c00580a3013e 0xe8a009c275075a 0x29606a82550512)) (q (w 0x28c00980490d51 0x2a055c00b0022 0x2ae05580ad8126 0x2ac00980370145) (w 0x1441e586948027 0xde005801300b6 0xa5c026802109a1 0x1d4010c0a30812))))) (q (q (q (q (w 0x66201bc00b006e 0x442028c06501c6 0x38c07781330186 0x44354406580ca) (w 0xdc024800b006e 0x12c32e40378146 0xeb400980370cf6 0x12c0b886668097)) (q (w 0xcc34a404b806e 0x12c039805b00ce 0xce009800b006e 0x28c00880490cf1) (w 0xaf41d040378016 0xec028818d026a 0x3b40518425041e 0x28c21281e30c66))) (q (q (w 0xcc00980370092 0x4e00580110146 0x4c01081570cd1 0xcc0518011084a) (w 0x4e1e5868f0016 0x4c051844303e1 0x28c009800d0016 0x69c02b40138016)) (q (w 0x173c13d872f05e2 0x11241c08963067a 0x107c211820f10e6 0x2641a680ea8043) (w 0xc740108015066a 0x3cc1c0873a8043 0x24b40748393002a 0x19e443980210d66)))) (q (q (q (w 0x4c024833b00de 0x2c008820f073e 0x1243514015881a 0x216418040218026) (w 0x2572019c2e704f2 0x83c019822b0152 0x1ac416a8125137a 0x46c23880f0806f)) (q (w 0x16c44a686330bea 0x4d400b80a900ca 0x20c05380330e5e 0xc7409282d5006e) (w 0x12419d86b1137a 0x441cf80130042 0x1a3c20680150016 0x20242648244802b))) (q (q (w 0x22c3d185410d66 0x19cc18e82970812 0x4c044840d0026 0x28a00bc0150016) (w 0x27c00b4021813e 0x10740304017881a 0x1ac405281550fca 0x19e4206800b0022)) (q (w 0x5c19d806f00be 0x2c00880150026 0x5600a8666802f 0x6ec26f83150059) (w 0x3c06a822d02de 0x54416780b90306 0x5c00a86ab01b2 0x1243334015815a)))))) (q (q (q (q (q (w 0x109421a4017881a 0xcec037805f081a 0x4400a8013002e 0x8433940178016) (w 0x224c00540218026 0x5c00a8021081a 0x2e40b9862c8043 0xb9409281290242)) (q (w 0x224c212801301aa 0x841e886990016 0x1032010c017002a 0x1bc00b80150756) (w 0x4c00880210676 0x2a009c68f0016 0x4e3478013004a 0x3400940158796))) (q (q (w 0x4a006c0150016 0x1a62006c00d0576 0x12641e583cd0032 0x1a3a009c00b001a) (w 0x4c008c6a90022 0x4c34740158016 0x22c1d8844a8027 0x18543c084a70696)) (q (w 0x2bc14185b10162 0x102414b804d0152 0x83c06380550fae 0x542068013001a) (w 0x434140178cce 0x5e00580170026 0x2bc054801b0b61 0xcf42fd80590be6)))) (q (q (q (w 0xa2408e8471009e 0x1a64006800100e2 0x23200cc00b0026 0x19d200dc31d02b6) (w 0x6c00940198032 0x47c015401b801a 0xb3c0a183150e42 0x18bc355845b025e)) (q (w 0x5c00c801b0d42 0xa0c05082290fb6 0x134252814f014e 0x84409a87250992) (w 0xf4400a86990812 0x2c00980010d06 0x2e006800b0932 0x1a9a006c3cb0021))) (q (q (w 0xbba006c00d07a6 0x4603b826500d2 0x19d2009c1bf08c5 0x141e88699013e) (w 0x1142006c00b001a 0xe425d861708d6 0x5618e82f3092e 0x4b403f81db007d)) (q (w 0xd437340178252 0x66005813f05c2 0x6e03e806b0ee1 0x86007806302d9) (w 0x3e40d080950349 0x740cc807f0316 0x4140d040258016 0x8403180f500fe))))) (q (q (q (q (w 0x2c00f8025001e 0x1a8408e8010804b 0x1aac3338011856e 0x1aa4012849101da) (w 0xb9c2cd82ad021e 0x6a012c00b0886 0x102434186ab0016 0x6e00582ad001a)) (q (w 0x14ec39480111055 0x6c24884090d56 0x34012853b0052 0x8c35340118016) (w 0x11ba008c00d0022 0x1aac008811d00ee 0x1a9c333800d0046 0x2dc04280808023))) (q (q (w 0x6e00580a70176 0x2c00880050ce9 0x226c21180148023 0x4a00ac2510802) (w 0x66408781b9030a 0x1a0a009c00b055a 0x1a0a012c00d00ba 0x940084029801a)) (q (w 0x271415a8014804b 0x10744ab4015823a 0x1fc0ec820b00a6 0x166436881990026) (w 0x8428f8009003a 0xab403c801f0256 0xb9c29d8443021e 0x4400380250086)))) (q (q (q (w 0x52009c00b001a 0x1a84009804701fa 0x9402186670d06 0x460088007001a) (w 0x43a009c00b0189 0x2c09f40158016 0x86005814c803b 0x21a012c00b02ed)) (q (w 0x2c0bd402b8016 0xce005819a805b 0x87201ac00b0341 0x2c0b540378016) (w 0xee00582528073 0x12021c00b0559 0x2c02040058016 0x11e005807a8083))) (q (q (w 0x25a00fc00b003d 0x2c04840498016 0x2e005803c8097 0xa41288011057d) (w 0x134c10a82c4807b 0x1cac0be836705d6 0x148c0af8993056e 0x219414d404d892a)) (q (w 0x1161e18045133a 0x6c239803b0499 0x114205808f0f16 0x107425a84b305d6) (w 0x148c15b86b51052 0xf3c35387b30126 0x1433a846d075a 0x1a9c098868f0086))))))) (q (q (q (q (w 0x1a6401e802907aa 0x134355401b8022 0x1433a800d0046 0xf434c801b00da) (w 0x1a6200dc0290022 0x2f435340118022 0x6c00886a1000e 0x1a12003c6670052)) (q (w 0x7c00740118136 0x1c0218015006e 0x6e003804b001f 0x1244007c017001d) (w 0x1c02480430002 0x1e400740018d1e 0xa400d80010d4e 0x600380490086))) (q (q (w 0xd40128021005d 0x5401b8721008e 0x26ba007c0070a2e 0x145c020800b0522) (w 0x3e00786a88017 0x2e007800b000d 0xe435280270d5d 0x340088001000e)) (q (w 0x2e005868e801b 0xfc12a809d0275 0x4c01980ef10d2 0x1a6439081270ffe) (w 0xe400e80150062 0x94402082e70002 0x1c01b838d0006 0x3c016800c801f)))) (q (q (w 0x3600580070052 0x3e005800f0051 0xb8400481690055 0xc00786ab0032) (w 0x2c006850b0052 0x40038039003a 0x2867505ce 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1219,Z2341,Z3670⟩,⟨(R Z376 u136 136),(R u14 Z1506 14),Z2636,Z4117⟩,⟨(R u14 Z684 14),(R Z1655 u92 92),(R u121 (R u114 Z2980 114) 121),(R u14 Z684 14)⟩,⟨Z989,(R u36 Z2022 36),Z3263,Z989⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1274 121),Z2385,Z3866⟩,⟨(R u65 Z449 65),Z1537,(R u114 Z2688 114),(R (R Z4150 u56 56) u120 120)⟩,⟨(R (R Z802 u12 12) u15 15),Z1782,Z3105,(R (R Z802 u12 12) u15 15)⟩,⟨(R u85 Z1062 85),Z2135,Z3318,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1352,Z2429,Z4025⟩,⟨(R Z510 u78 78),(R Z1577 u15 15),Z2851,(R Z510 u78 78)⟩,⟨Z921,(R u101 Z1891 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z921⟩,⟨(R u85 Z1108 85),(R u108 Z2203 108),Z3428,(R u85 Z1108 85)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u114 Z2588 114),Z4055⟩,⟨Z554,(R u79 Z1598 79),(R u121 Z2935 121),Z554⟩,⟨Z946,(R u37 Z1959 37),(R (R (R Z3233 u59 59) u64 64) u191 191),Z946⟩,⟨(R u85 Z1166 85),(R u37 Z2290 37),Z3521,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1231 u120 120),(R u14 Z2345 14),Z3756⟩,⟨Z403,(R u14 Z1512 14),Z2643,Z4123⟩,⟨(R (R u14 Z695 14) u142 142),(R u36 Z1723 36),(R u121 Z3027 121),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R Z1015 u28 28) u148 148),(R (R Z2060 u100 100) u120 120),Z3296,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2394,Z3907⟩,⟨(R u14 Z465 14),(R Z1547 u78 78),(R u114 Z2796 114),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u79 Z811 79),(R (R Z1813 u97 97) u100 100),(R u57 Z3117 57),(R u79 Z811 79)⟩,⟨(R u21 Z1078 21),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2444,Z4033⟩,⟨(R (R Z533 u12 12) u15 15),Z1583,(R u57 Z2923 57),(R (R Z533 u12 12) u15 15)⟩,⟨(R u114 Z925 114),(R u37 Z1907 37),Z3200,(R u114 Z925 114)⟩,⟨Z1128,(R u108 Z2252 108),Z3471,Z1128⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1467 21),(R u114 Z2592 114),Z4063⟩,⟨(R u108 (R u76 Z598 76) 108),Z1608,(R u121 Z2940 121),(R u108 (R u76 Z598 76) 108)⟩,⟨(R Z959 u17 17),(R u37 Z1970 37),Z3241,(R Z959 u17 17)⟩,⟨(R u85 Z1171 85),(R u101 Z2304 101),Z3559,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1242 57),(R u14 Z2349 14),Z3774⟩,⟨(R u1 Z408 1),(R u14 Z1516 14),Z2647,Z4130⟩,⟨(R u79 Z774 79),(R u114 Z1755 114),(R u121 Z3038 121),(R u79 Z774 79)⟩,⟨(R Z1036 u92 92),(R u57 Z2074 57),Z3303,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z90 1),Z1331,Z2411,Z3915⟩,⟨(R u14 Z477 14),Z1554,Z2806,Z4167⟩,⟨(R u76 Z822 76),(R u36 Z1824 36),(R u121 Z3132 121),(R u76 Z822 76)⟩,⟨(R u21 Z1082 21),Z2188,Z3327,(R u21 Z1082 21)⟩⟩,⟨⟨Z141,Z1378,(R (R (R Z2461 u44 44) u64 64) u176 176),Z4040⟩,⟨(R u76 Z542 76),(R u79 Z1587 79),(R u57 Z2927 57),(R u76 Z542 76)⟩,⟨(R u114 Z929 114),(R u101 Z1933 101),Z3207,(R u114 Z929 114)⟩,⟨(R u21 Z1133 21),(R u108 (R u76 Z2262 76) 108),Z3493,(R u21 Z1133 21)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u85 Z1487 85),Z2610,Z4070⟩,⟨Z618,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2944 121),Z618⟩,⟨Z969,(R u101 Z1995 101),Z3247,Z969⟩,⟨Z1188,Z2329,Z3613,Z1188⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1256 u17 17),Z2372,Z3823⟩,⟨(R u65 Z434 65),(R u14 Z1520 14),(R u36 Z2667 36),(R (R Z4137 u56 56) u120 120)⟩,⟨(R u14 Z791 14),Z1765,Z3052,(R u14 Z791 14)⟩,⟨(R Z1041 u92 92),(R u121 Z2102 121),(R Z3314 u120 120),(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1338 u92 92),Z2420,Z4018⟩,⟨(R u76 Z489 76),Z1562,(R (R Z2829 u53 53) u56 56),(R u76 Z489 76)⟩,⟨Z897,(R (R (R u36 Z1843 36) u44 44) u164 164),(R Z3155 u117 117),Z897⟩,⟨(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3378,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z162 u12 12),(R Z1390 u92 92),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4048⟩,⟨(R u76 Z546 76),Z1592,(R u121 Z2931 121),(R u76 Z546 76)⟩,⟨Z942,(R u101 Z1939 101),Z3211,Z942⟩,⟨(R u85 Z1156 85),Z2276,Z3501,(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1500,(R (R Z2618 u59 59) u179 179),Z4077⟩,⟨(R u14 Z674 14),Z1647,(R u121 Z2976 121),(R u14 Z674 14)⟩,⟨Z982,(R u101 Z1999 101),Z3259,Z982⟩,⟨(R Z1206 u56 56),Z2335,Z3663,(R Z1206 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1220,(R u14 Z2342 14),Z3689⟩,⟨Z400,Z1507,Z2639,(R (R Z4120 u56 56) u120 120)⟩,⟨(R u14 Z687 14),(R Z1657 u92 92),(R u121 (R u114 Z2981 114) 121),(R u14 Z687 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z2029 36),Z3291,(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z1277 121),Z2387,Z3868⟩,⟨(R u65 Z450 65),Z1539,(R (R Z2698 u100 100) u120 120),Z4152⟩,⟨(R u79 (R u76 Z808 76) 79),Z1785,(R u57 Z3106 57),(R u79 (R u76 Z808 76) 79)⟩,⟨(R u85 Z1066 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1353,Z2435,Z4027⟩,⟨Z512,(R Z1579 u15 15),Z2852,Z512⟩,⟨(R u114 Z922 114),(R u101 Z1895 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u114 Z922 114)⟩,⟨(R u85 Z1109 85),(R u108 Z2205 108),Z3430,(R u85 Z1109 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u21 Z1452 21),(R u114 Z2589 114),Z4056⟩,⟨(R u79 Z555 79),(R u79 Z1599 79),(R u121 Z2936 121),(R u79 Z555 79)⟩,⟨Z954,(R u37 Z1960 37),(R (R (R Z3234 u59 59) u64 64) u191 191),Z954⟩,⟨(R u85 Z1167 85),(R u37 Z2291 37),Z3524,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1232 u120 120),Z2346,Z3765⟩,⟨Z404,Z1513,Z2644,Z4124⟩,⟨(R u79 Z771 79),(R u36 Z1727 36),(R u121 Z3029 121),(R u79 Z771 79)⟩,⟨Z1021,Z2064,Z3297,Z1021⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2399,Z3908⟩,⟨(R u14 Z466 14),(R Z1550 u78 78),(R u114 Z2797 114),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u79 Z812 79),(R (R Z1814 u97 97) u100 100),(R u57 Z3118 57),(R u79 Z812 79)⟩,⟨(R u21 Z1079 21),Z2168,Z3323,(R u21 Z1079 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4034⟩,⟨(R (R Z534 u12 12) u15 15),Z1584,(R u57 Z2924 57),(R (R Z534 u12 12) u15 15)⟩,⟨Z926,(R u37 Z1908 37),Z3204,Z926⟩,⟨Z1129,(R u108 (R u76 Z2253 76) 108),Z3488,Z1129⟩⟩,⟨⟨Z285,(R u85 Z1475 85),(R u114 Z2593 114),Z4064⟩,⟨(R u108 (R u76 Z604 76) 108),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2941 121),(R u108 (R u76 Z604 76) 108)⟩,⟨(R Z962 u17 17),(R u37 Z1972 37),Z3242,(R Z962 u17 17)⟩,⟨Z1180,(R u101 Z2317 101),Z3608,Z1180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1245 57),Z2358,Z3810⟩,⟨(R u1 Z414 1),(R u14 Z1517 14),(R u36 Z2655 36),Z4131⟩,⟨(R u79 Z775 79),(R u114 Z1757 114),(R u121 Z3039 121),(R u79 Z775 79)⟩,⟨(R Z1037 u92 92),(R u57 Z2076 57),Z3306,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R Z1335 u92 92),Z2414,Z3916⟩,⟨(R u14 Z478 14),Z1557,Z2823,(R u14 Z478 14)⟩,⟨Z823,(R u36 Z1831 36),(R u121 Z3138 121),Z823⟩,⟨(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3328,(R u21 Z1083 21)⟩⟩,⟨⟨(R u36 Z148 36),Z1381,(R u108 Z2467 108),Z4041⟩,⟨(R u79 (R u76 Z543 76) 79),Z1588,(R u57 Z2928 57),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z930 u81 81),(R u101 Z1935 101),Z3208,(R Z930 u81 81)⟩,⟨(R u21 Z1140 21),(R u108 (R u76 Z2265 76) 108),Z3495,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1488 85),Z2613,Z4072⟩,⟨(R (R Z644 u5 5) u15 15),Z1634,(R u121 Z2945 121),(R (R Z644 u5 5) u15 15)⟩,⟨Z970,(R u101 Z1996 101),Z3251,Z970⟩,⟨Z1193,Z2330,Z3635,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1265 121),(R Z2377 u78 78),Z3824⟩,⟨(R u65 Z437 65),Z1527,(R u114 Z2675 114),Z4138⟩,⟨(R u14 Z792 14),(R u36 Z1770 36),(R u108 Z3090 108),(R u14 Z792 14)⟩,⟨(R u21 Z1044 21),(R u121 Z2106 121),(R Z3315 u120 120),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1339,(R u79 Z2424 79),Z4019⟩,⟨(R u76 Z499 76),Z1566,(R (R Z2830 u53 53) u56 56),(R u76 Z499 76)⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1875 37),Z3158,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1105 85),(R u108 Z2197 108),Z3385,(R u85 Z1105 85)⟩⟩,⟨⟨(R u76 Z172 76),(R Z1391 u92 92),(R u121 (R u114 Z2516 114) 121),Z4049⟩,⟨(R u76 Z547 76),(R u79 Z1595 79),(R u121 Z2932 121),(R u76 Z547 76)⟩,⟨Z943,(R u101 Z1940 101),Z3227,Z943⟩,⟨(R u85 Z1157 85),(R u37 Z2278 37),Z3505,(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1501,(R (R Z2619 u59 59) u179 179),Z4078⟩,⟨(R u14 Z677 14),Z1648,(R u121 (R u114 Z2977 114) 121),(R u14 Z677 14)⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),Z3260,(R Z983 u81 81)⟩,⟨Z1213,(R u14 Z2336 14),Z3665,Z1213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1222,Z2343,Z3690⟩,⟨Z401,(R u14 Z1510 14),Z2641,Z4121⟩,⟨(R u14 Z690 14),(R Z1658 u92 92),(R u121 Z2982 121),(R u14 Z690 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2035 u56 56),Z3293,(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1282 u81 81),Z2388,Z3870⟩,⟨Z455,Z1541,Z2753,Z4153⟩,⟨(R u79 (R u76 Z809 76) 79),Z1808,(R u57 Z3111 57),(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3320,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1355,Z2437,(R (R Z4030 u56 56) u120 120)⟩,⟨Z528,Z1580,(R (R Z2855 u117 117) u120 120),Z528⟩,⟨Z923,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3186,Z923⟩,⟨(R u85 Z1111 85),Z2214,Z3445,(R u85 Z1111 85)⟩⟩,⟨⟨(R u76 Z184 76),(R u21 Z1458 21),(R u114 Z2590 114),Z4058⟩,⟨(R u79 Z557 79),Z1601,(R u121 Z2937 121),(R u79 Z557 79)⟩,⟨Z956,(R u37 Z1961 37),(R (R (R Z3236 u59 59) u64 64) u191 191),Z956⟩,⟨(R u85 Z1168 85),(R u37 Z2296 37),Z3525,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1235,(R u14 Z2347 14),Z3769⟩,⟨Z405,(R u14 Z1514 14),Z2645,Z4126⟩,⟨(R u79 Z772 79),Z1730,(R u121 Z3036 121),(R u79 Z772 79)⟩,⟨Z1027,(R u57 Z2067 57),Z3300,Z1027⟩⟩,⟨⟨Z87,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u15 15),Z3911⟩,⟨Z469,(R Z1551 u78 78),(R u114 Z2798 114),Z4165⟩,⟨(R u79 Z813 79),(R u36 Z1819 36),(R u57 Z3124 57),(R u79 Z813 79)⟩,⟨(R u21 Z1080 21),Z2170,Z3325,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4035⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1585 79),(R u57 Z2925 57),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u114 Z927 114),(R u37 Z1910 37),Z3205,(R u114 Z927 114)⟩,⟨(R u21 Z1130 21),(R u108 (R u76 Z2256 76) 108),Z3489,(R u21 Z1130 21)⟩⟩,⟨⟨Z289,(R u85 Z1482 85),Z2594,Z4068⟩,⟨(R u108 (R u76 Z606 76) 108),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2942 121),(R u108 (R u76 Z606 76) 108)⟩,⟨Z967,(R u101 Z1986 101),Z3245,Z967⟩,⟨Z1182,(R u101 Z2320 101),Z3611,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1248 57),Z2361,Z3817⟩,⟨(R u1 Z420 1),Z1518,Z2656,Z4132⟩,⟨(R u79 Z776 79),(R u114 Z1758 114),(R u121 Z3040 121),(R u79 Z776 79)⟩,⟨(R Z1039 u92 92),(R u57 Z2080 57),Z3309,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1336 u92 92),Z2416,Z3917⟩,⟨Z479,Z1558,Z2824,Z479⟩,⟨Z883,(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z3143 121),Z883⟩,⟨(R u21 Z1085 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3351,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z151 36),(R Z1388 u92 92),Z2485,Z4043⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1589 79),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u79 (R u76 Z544 76) 79)⟩,⟨Z936,(R u101 Z1937 101),Z3209,Z936⟩,⟨(R u21 Z1142 21),(R u108 (R u76 Z2268 76) 108),Z3496,(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),(R (R Z2615 u59 59) u179 179),(R (R Z4075 u56 56) u120 120)⟩,⟨(R u79 Z656 79),Z1636,(R u121 Z2973 121),(R u79 Z656 79)⟩,⟨Z971,(R u101 Z1997 101),Z3252,Z971⟩,⟨Z1194,Z2332,Z3641,Z1194⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1268 121),Z2382,Z3825⟩,⟨(R u65 Z441 65),Z1530,(R u114 Z2677 114),Z4139⟩,⟨(R u14 Z793 14),(R u36 Z1773 36),(R u108 Z3095 108),(R u14 Z793 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2112 u97 97),(R Z3316 u120 120),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z115 65),(R Z1340 u92 92),(R u79 Z2427 79),Z4023⟩,⟨(R u76 Z500 76),Z1571,Z2849,(R u76 Z500 76)⟩,⟨(R (R Z908 u17 17) u50 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1106 85),(R u108 Z2201 108),Z3424,(R u85 Z1106 85)⟩⟩,⟨⟨(R u76 Z175 76),(R Z1392 u92 92),(R u114 Z2574 114),Z4050⟩,⟨(R u76 Z548 76),(R u79 Z1596 79),(R u121 Z2933 121),(R u76 Z548 76)⟩,⟨Z944,(R u101 Z1941 101),Z3231,Z944⟩,⟨(R u85 Z1158 85),(R u37 Z2284 37),Z3506,(R u85 Z1158 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u14 Z1503 14),Z2626,Z4114⟩,⟨(R u14 Z681 14),(R Z1653 u92 92),(R u121 Z2978 121),(R u14 Z681 14)⟩,⟨(R Z985 u81 81),Z2011,Z3261,(R Z985 u81 81)⟩,⟨Z1214,(R u14 Z2339 14),Z3666,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1225,(R u14 Z2344 14),Z3752⟩,⟨Z402,Z1511,Z2642,Z4122⟩,⟨(R (R u14 Z692 14) u142 142),Z1712,(R u121 Z3026 121),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R Z2058 u100 100) u120 120),Z3294,(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z69 65),Z1288,Z2390,Z3871⟩,⟨Z459,Z1544,(R (R (R Z2776 u50 50) u53 53) u56 56),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1811,(R u57 Z3112 57),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1077 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,Z2439,Z4032⟩,⟨Z532,(R u79 Z1582 79),(R (R Z2856 u117 117) u120 120),Z532⟩,⟨(R u114 Z924 114),(R u37 Z1906 37),Z3199,(R u114 Z924 114)⟩,⟨(R u85 Z1112 85),Z2222,Z3446,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z190 u100 100),(R u21 Z1462 21),(R u114 Z2591 114),(R (R Z4061 u56 56) u120 120)⟩,⟨Z558,Z1606,(R u121 Z2938 121),Z558⟩,⟨(R Z957 u17 17),(R u37 Z1969 37),Z3239,(R Z957 u17 17)⟩,⟨(R u85 Z1170 85),(R Z2299 u173 173),Z3545,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1239 57),(R u14 Z2348 14),Z3773⟩,⟨Z406,Z1515,Z2646,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u79 Z773 79),(R (R Z1737 u33 33) u50 50),(R u121 Z3037 121),(R u79 Z773 79)⟩,⟨Z1034,(R u57 Z2070 57),Z3302,Z1034⟩⟩,⟨⟨Z88,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u15 15),(R (R Z3914 u56 56) u120 120)⟩,⟨(R u14 Z476 14),Z1553,(R (R Z2803 u117 117) u120 120),Z4166⟩,⟨(R u76 Z820 76),(R u36 Z1822 36),(R Z3129 u53 53),(R u76 Z820 76)⟩,⟨(R u21 Z1081 21),Z2181,Z3326,(R u21 Z1081 21)⟩⟩,⟨⟨Z139,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4039⟩,⟨(R u76 Z541 76),Z1586,(R u57 Z2926 57),(R u76 Z541 76)⟩,⟨(R u114 Z928 114),(R u37 Z1911 37),Z3206,(R u114 Z928 114)⟩,⟨(R u21 Z1131 21),(R u108 (R u76 Z2259 76) 108),Z3491,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1484 85),Z2606,Z4069⟩,⟨(R (R u76 Z612 76) u92 92),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2943 121),(R (R u76 Z612 76) u92 92)⟩,⟨Z968,(R u101 Z1987 101),Z3246,Z968⟩,⟨Z1187,(R u101 Z2322 101),Z3612,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1251 57),Z2369,Z3820⟩,⟨(R Z429 u137 137),(R u14 Z1519 14),(R u36 Z2657 36),Z4134⟩,⟨Z777,(R (R Z1760 u97 97) u100 100),(R u121 Z3041 121),Z777⟩,⟨(R Z1040 u92 92),(R u121 Z2100 121),(R Z3311 u120 120),(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1337 u92 92),(R u79 Z2418 79),Z4017⟩,⟨(R u76 Z488 76),Z1560,(R (R Z2827 u53 53) u56 56),(R u76 Z488 76)⟩,⟨Z894,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z3144 121),Z894⟩,⟨(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3352,(R u85 Z1103 85)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1389 u92 92),Z2488,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1591 79),(R u121 Z2930 121),(R u79 (R u76 Z545 76) 79)⟩,⟨Z941,(R u101 Z1938 101),Z3210,Z941⟩,⟨(R u21 Z1144 21),(R u108 (R Z2270 u100 100) 108),Z3500,(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),(R (R Z2616 u59 59) u179 179),Z4076⟩,⟨(R (R Z669 u69 69) u78 78),Z1641,(R u121 (R u114 Z2974 114) 121),(R (R Z669 u69 69) u78 78)⟩,⟨Z980,(R u101 Z1998 101),Z3258,Z980⟩,⟨Z1199,(R u14 Z2333 14),Z3661,Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1271 121),Z2383,Z3854⟩,⟨(R u65 Z447 65),Z1533,Z2682,Z4140⟩,⟨Z797,(R u36 Z1774 36),(R Z3100 u92 92),Z797⟩,⟨(R u85 Z1060 85),Z2117,Z3317,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R u79 Z2428 79),Z4024⟩,⟨(R u76 Z501 76),(R Z1574 u15 15),Z2850,(R u76 Z501 76)⟩,⟨Z920,(R u101 Z1889 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z920⟩,⟨(R u85 Z1107 85),(R u108 Z2202 108),Z3427,(R u85 Z1107 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1447,(R u114 Z2580 114),Z4054⟩,⟨(R u79 Z550 79),Z1597,(R u121 Z2934 121),(R u79 Z550 79)⟩,⟨Z945,Z1958,(R (R (R Z3232 u59 59) u64 64) u191 191),Z945⟩,⟨(R u85 Z1159 85),(R u37 Z2287 37),Z3517,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1504,Z2630,Z4115⟩,⟨(R u14 Z683 14),(R Z1654 u92 92),(R u121 Z2979 121),(R u14 Z683 14)⟩,⟨(R Z988 u81 81),(R u36 Z2016 36),Z3262,(R Z988 u81 81)⟩,⟨Z1216,Z2340,Z3668,Z1216⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
