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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565196386356) (lf 57349) (lf 57349)) (lf 876591) (lf 57179973926920) (lf 7315529777)) (node (node (lf 94567664820356) (lf 138552827412566) (lf 94567664820356) (lf 94567664820356)) (lf 3288670225) (lf 5839167571) (lf 2072701)) (node (lf 12282159239) (lf 12819341499) (lf 68725718556749) (lf 3178761)) (node (lf 29139809902597) (lf 35738356260913) (lf 131407277777095) (lf 3309935))) (node (node (node (lf 1089541) (lf 117659958689846) (lf 1089541) (lf 1089541)) (lf 3288702989) (lf 1925339) (lf 2007251)) (node (node (lf 97316511015049) (lf 16913358972) (lf 97316511015049) (lf 97316511015049)) (lf 3557187603) (lf 50583239688212) (lf 9335178535360133824700)) (node (lf 12550627475) (lf 4362575925) (lf 69825364418639) (lf 3227941)) (node (lf 30239321546759) (lf 141300197728417) (lf 66527500754985) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 136352327729216) (lf 13221798021) (lf 13221798021)) (lf 1433647) (lf 15906480269) (lf 2072821)) (node (lf 10403094675) (lf 99517816152213) (lf 51682885550102) (lf 140203773386943)) (node (lf 14966546575) (lf 864795044787683500) (lf 17114587343) (lf 3277107)) (node (lf 127005338427527) (lf 1613893) (lf 1941739) (lf 14227767331))) (node (node (node (lf 13355901063) (lf 16913031292) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 14966972615) (lf 17249018101)) (node (lf 12147925125) (lf 30239925518358) (lf 8255152219) (lf 141303956119745)) (node (lf 15101075617) (lf 140200686117051) (lf 15906414757) (lf 3277139)) (node (lf 92919941079177) (lf 6912794631) (lf 7449927727) (lf 17046986878)))) (node (node (node (node (lf 548871) (lf 117659824472116) (lf 548871) (lf 548871)) (lf 1417379) (lf 647235) (lf 60480119504944)) (node (node (lf 9731956871) (lf 1925344) (lf 9731956871) (lf 9731956871)) (lf 97318524493969) (lf 5839151123) (lf 68727664771132)) (node (lf 118209782145171) (lf 16845889723) (lf 139103322218715) (lf 3244303)) (node (lf 95119098552453) (lf 292768064666468384) (lf 131407143297191) (lf 3219847))) (node (node (node (lf 2483200005) (lf 15772074038) (lf 2483200005) (lf 2483200005)) (lf 7315234853) (lf 6241787981) (lf 2023635)) (node (node (lf 7674638247921714299016) (lf 139654620758136) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12282405043) (lf 16443482325) (lf 69827243532351)) (node (lf 4093861909) (lf 8389140541) (lf 15101321435) (lf 3211559)) (node (lf 56628540203047) (lf 9445602264933595480224) (lf 860201) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 4228243495) (lf 6376005711) (lf 2007221)) (node (lf 7748434236364146507923) (lf 1098981675319574692) (lf 9076798001593970114710) (lf 9445881521099197104318)) (node (lf 999903581619568790) (lf 35738356244535) (lf 17248821471) (lf 3309887)) (node (lf 8486285992611741450374) (lf 46734412128261) (lf 1941613) (lf 1835043))) (node (node (node (lf 1140924423) (lf 15034122324) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 16040714383) (lf 8523849851)) (node (lf 954862087049461892) (lf 855784546461073558) (lf 8255135771) (lf 1157563659344150720)) (node (lf 123708011454609) (lf 12953575599) (lf 1099005867595432100) (lf 3318163)) (node (lf 97318121808009) (lf 127008023109831) (lf 69826438291503) (lf 11274838056)))) (node (node (node (node (lf 1335429) (lf 15772057652) (lf 1335429) (lf 1335429)) (lf 1532079) (lf 1695949) (lf 1007667)) (node (node (lf 11745222791) (lf 15435915366) (lf 11745222791) (lf 11745222791)) (lf 106114751766673) (lf 14698602707) (lf 141304224653533)) (node (lf 118209782145159) (lf 1548349) (lf 139103053717709) (lf 3293463)) (node (lf 11342749829) (lf 35738289045536) (lf 9076843046387410583718) (lf 10939924496))) (node (node (node (lf 10000343173) (lf 12885450816) (lf 10000343173) (lf 10000343173)) (lf 11879686285) (lf 7315628109) (lf 2056371)) (node (lf 1204243) (lf 12282388627) (lf 1761367) (lf 69827176415294)) (node (lf 6241394709) (lf 8389107757) (lf 15101321423) (lf 3326247)) (node (lf 88859811120685952352403462) (lf 565315) (lf 136904835915945) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 1835203) (lf 4765048839) (lf 4765048839)) (lf 7449600047) (lf 5302181903) (lf 16712130743)) (node (lf 46732801122323) (lf 1098981675319459988) (lf 2040023) (lf 141304359002337)) (node (lf 1318945) (lf 69823350956079) (lf 17248821409) (lf 3293509)) (node (lf 22542605918217) (lf 14295801989) (lf 13429788191944845393964) (lf 1925155))) (node (node (node (lf 2751602697) (lf 136353669906516) (lf 2751602697) (lf 2751602697)) (lf 3288719401) (lf 663569) (lf 8523833403)) (node (lf 1252030384766599174) (lf 1107989974220062870) (lf 14967070875) (lf 3219847)) (node (lf 417827) (lf 140200551866551) (lf 61029808365639) (lf 3309923)) (node (lf 792726454291169416) (lf 963883583311200390) (lf 131407143362735) (lf 15033761832)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 1053944579064430754) (lf 1695939) (lf 67076786634802)) (node (node (lf 1187857) (lf 139653412798566) (lf 1187857) (lf 1187857)) (lf 864788446912544912) (lf 51132995510293) (lf 9445872513900345131228)) (node (lf 1220745) (lf 4094124085) (lf 1135028616763703500) (lf 3211553)) (node (lf 6641602578041397330052) (lf 106115691323553) (lf 8121032807) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 15033958464) (lf 11074117765) (lf 11074117765)) (lf 15906218149) (lf 15906480325) (lf 9224480056518695862450)) (node (lf 3422740499) (lf 32988906012708) (lf 52232641372183) (lf 141304358953199)) (node (lf 270233571573268492) (lf 106115557138605) (lf 17114587355) (lf 3260715)) (node (lf 100616656707719) (lf 1614019) (lf 893035) (lf 12886237248))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 11879702671) (lf 14027448519) (lf 16577781975)) (node (lf 46732801122309) (lf 30239992635415) (lf 136354475983060) (lf 141304358772929)) (node (lf 1581217) (lf 11732696719620923932718) (lf 1892579) (lf 3195211)) (node (lf 468396903785332744) (lf 6912860231) (lf 1135037413930401964) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 126458199326806) (lf 9731907717) (lf 9731907717)) (lf 3288703017) (lf 114912791199888) (lf 16980599003)) (node (lf 14429642899) (lf 4094124083) (lf 1810525) (lf 3293443)) (node (lf 1466531) (lf 17114325175) (lf 495453140528414790) (lf 3309933)) (node (lf 1044931881915941000) (lf 5436399625) (lf 7449976913) (lf 136350717116456))))) (node (node (node (node (node (lf 155653) (lf 12080144436) (lf 155653) (lf 155653)) (lf 876603) (lf 57179973910536) (lf 60480388137040)) (node (node (lf 112161729937549) (lf 139652339056726) (lf 112161729937549) (lf 112161729937549)) (lf 4362477585) (lf 6107603027) (lf 68726792364093)) (node (lf 14429642887) (lf 12685107379) (lf 6241820749) (lf 3211529)) (node (lf 10773096719422698307588) (lf 35738356260897) (lf 135805324288167) (lf 3342703))) (node (node (node (lf 1409359877) (lf 15033876534) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 1053962173398220994) (lf 2007219)) (node (node (lf 114910844559497) (lf 17046683755) (lf 114910844559497) (lf 114910844559497)) (lf 3959873587) (lf 14832804051) (lf 9445872510601273245884)) (node (lf 14698373275) (lf 68723839311925) (lf 1576312102422495310) (lf 3260709)) (node (lf 56628540153895) (lf 869299194305052832) (lf 7047274537) (lf 15033565200))) (node (node (node (lf 7231862348606289805445) (lf 138551351017536) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719399) (lf 8707854109071898083468) (lf 16980549845)) (node (lf 14161191059) (lf 103915996881045) (lf 14967038151) (lf 9445881521099734106334)) (node (lf 12819030159) (lf 1135012671898730668) (lf 9371954918371161194702) (lf 3309875)) (node (lf 127005875298439) (lf 5704884293) (lf 1958123) (lf 14228414548))) (node (node (node (lf 13356032135) (lf 17046683715) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 16040714439) (lf 17249018089)) (node (lf 14295408773) (lf 34088551759894) (lf 6376087635) (lf 1157564759124410592)) (node (lf 12953329809) (lf 106115691372719) (lf 1099008067021586628) (lf 3211615)) (node (lf 97318121824393) (lf 56630687948871) (lf 8523735119) (lf 98967321215016)))) (node (node (node (node (lf 9518817198302440767492) (lf 15033860148) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532077) (lf 745539) (lf 59380607877168)) (node (node (lf 113809185431687) (lf 16644833400) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 102157552558725185994768402) (lf 563017030879117372)) (node (lf 12282159239) (lf 12550824091) (lf 139103053766869) (lf 3211543)) (node (lf 11611218085) (lf 35738289143856) (lf 9076870068535266394310) (lf 3277179))) (node (node (node (lf 4630683653) (lf 136351656640566) (lf 4630683653) (lf 4630683653)) (lf 7315365933) (lf 7315529805) (lf 2023603)) (node (node (lf 7674638256168252850316) (lf 139654889193596) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 14832803989) (lf 69826438225983)) (node (lf 6241345557) (lf 4094074925) (lf 140202833862871) (lf 3227943)) (node (lf 56628540137479) (lf 1153027620231053472) (lf 8121032745) (lf 11274616867))) (node (node (node (lf 4764852231) (lf 14362001475) (lf 4764852231) (lf 4764852231)) (lf 3154436111) (lf 7449747535) (lf 16443416757)) (node (lf 1220629) (lf 1098981675319574676) (lf 15101255893) (lf 9445881518900173848766)) (node (lf 999903581619568782) (lf 69823350956091) (lf 15101321377) (lf 3350935)) (node (lf 8486322024707295297670) (lf 11953868503918561476612) (lf 8389501005) (lf 1835171))) (node (node (node (lf 2751537159) (lf 126458065109076) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 1712209) (lf 8389615707)) (node (lf 1237015) (lf 1107989974220161190) (lf 4501428942933745877018) (lf 3162371)) (node (lf 1335331) (lf 140200686117039) (lf 1099008066618687652) (lf 3342687)) (node (lf 128104984289445) (lf 127007486173319) (lf 110621361574202983892762670) (lf 13087604776)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 1925295) (lf 1679555) (lf 811091)) (node (node (lf 13892706439) (lf 15772467302) (lf 13892706439) (lf 13892706439)) (lf 106114751733905) (lf 8043744303020015894674) (lf 141304224653501)) (node (lf 1237141) (lf 35738222026805) (lf 1008927827197329612) (lf 3326231)) (node (lf 12148121765) (lf 35738154827808) (lf 9076870068535266164902) (lf 92368640737296))) (node (node (node (lf 11074084997) (lf 13087801408) (lf 11074084997) (lf 11074084997)) (lf 15906250925) (lf 14027432133) (lf 1859795)) (node (lf 1543675923) (lf 6863008549520194945170) (lf 52232641470535) (lf 69826371108926)) (node (lf 6241624097) (lf 106115557187765) (lf 17114603743) (lf 3162411)) (node (lf 100617059377319) (lf 581699) (lf 16712016041) (lf 12214255651))) (node (node (node (lf 9597689991) (lf 15435874371) (lf 9597689991) (lf 9597689991)) (lf 4058562945784431820814) (lf 7449862223) (lf 17114783975)) (node (lf 3556941829) (lf 1499191) (lf 1843413) (lf 141304359002305)) (node (lf 4362346513) (lf 69823216705591) (lf 9445746397716005126304) (lf 3342661)) (node (lf 26940786663433) (lf 954875284410613892) (lf 16980484301) (lf 1335403))) (node (node (node (lf 9740061023700435124228) (lf 138552693194836) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 4362477615) (lf 123709085573265) (lf 8255135803)) (node (lf 1252047976952643590) (lf 9076653868811560468630) (lf 14698569883) (lf 3227907)) (node (lf 811043) (lf 17114325179) (lf 61029808365607) (lf 3342691)) (node (lf 1044931881915957412) (lf 1035941177349128326) (lf 140203773255855) (lf 126455112319016)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1794255) (lf 2023669)) (node (node (lf 44533509398537) (lf 16643981419) (lf 44533509398537) (lf 44533509398537)) (lf 1466419) (lf 50583239802948) (lf 9445872513900345131196)) (node (lf 87970997764232) (lf 68723570860085) (lf 1135030266232471756) (lf 3244321)) (node (lf 1368103) (lf 141300197744817) (lf 860263) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 12684992653) (lf 13758931085) (lf 16980582645)) (node (lf 5570224147) (lf 32988906012692) (lf 51682885648454) (lf 141304358887647)) (node (lf 414364153214615564) (lf 139101174472885) (lf 140202699579599) (lf 3309867)) (node (lf 127005875314855) (lf 1630403) (lf 909419) (lf 1597475))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 14966989007) (lf 16577781943)) (node (lf 12147925139) (lf 34638307581975) (lf 1794139) (lf 141304224751841)) (node (lf 1843361) (lf 11732696719070832541742) (lf 15906709701) (lf 3244363)) (node (lf 468400752277372936) (lf 5302181895) (lf 1957999) (lf 16912449571))) (node (node (node (lf 11342520453) (lf 14362173526) (lf 11342520453) (lf 11342520453)) (lf 4362477613) (lf 123159329751184) (lf 16980598971)) (node (lf 1237127) (lf 4228341811) (lf 68725718605909) (lf 3318163)) (node (lf 1859747) (lf 17114325167) (lf 495453140528414758) (lf 3342701)) (node (lf 385069) (lf 5436383241) (lf 7449976881) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 13087703092) (lf 548869) (lf 548869)) (lf 10994736881380318609442) (lf 647245) (lf 60480388137008)) (node (node (lf 112161729912964) (lf 15436873830) (lf 112161729912964) (lf 112161729912964)) (lf 91880723694654925561987088) (lf 5704933395) (lf 68727664902236)) (node (lf 14429905047) (lf 12685107355) (lf 8389369941) (lf 3293449)) (node (lf 10773132750418740527108) (lf 35738356162593) (lf 128108608413863) (lf 3252619))) (node (node (node (lf 2483101701) (lf 126456051843126) (lf 2483101701) (lf 2483101701)) (lf 4094009381) (lf 1679437) (lf 2056439)) (node (node (lf 6493974569610265067656) (lf 17047576702) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3691405331) (lf 14295916693) (lf 2089087)) (node (lf 119859250946194) (lf 4362575917) (lf 1576329145188302926) (lf 3309861)) (node (lf 56627600613383) (lf 1153027620231151792) (lf 991337) (lf 15771762704))) (node (node (node (lf 1105927) (lf 139650862661696) (lf 1105927) (lf 1105927)) (lf 4228259887) (lf 1695823) (lf 16980549813)) (node (lf 12013756563) (lf 134702322458773) (lf 14967038103) (lf 9445881521099734106302)) (node (lf 855771900466610318) (lf 1135011022429913260) (lf 15101321437) (lf 3211583)) (node (lf 6715398561535624495238) (lf 5167947781) (lf 1925347) (lf 14362001443))) (node (node (node (lf 7305658333200028598407) (lf 17047249022) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 13893165199) (lf 1153058410315284712)) (node (lf 14295670933) (lf 100617327796375) (lf 8255168603) (lf 1157564759124213952)) (node (lf 15100813457) (lf 12953575607) (lf 1099008067021586596) (lf 3244383)) (node (lf 128104984289447) (lf 56630687883271) (lf 8523735087) (lf 100066832859176)))) (node (node (node (node (lf 1106053) (lf 126455917625396) (lf 1106053) (lf 1106053)) (lf 1925293) (lf 876635) (lf 1007715)) (node (node (lf 11745239183) (lf 16913268860) (lf 11745239183) (lf 11745239183)) (lf 106114751766697) (lf 14698586323) (lf 68726725247036)) (node (lf 14429642887) (lf 16845856923) (lf 139103322218709) (lf 3227927)) (node (lf 99517145063557) (lf 35738289143840) (lf 9076870068535266394278) (lf 3309947))) (node (node (node (lf 4630814725) (lf 138550679928886) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 6241755205) (lf 2056419)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 121510330671253) (lf 69827176546398)) (node (lf 6241624091) (lf 68723570810925) (lf 15101321431) (lf 3260711)) (node (lf 88858040197222780681601030) (lf 1153027620096835744) (lf 16712016103) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 7449468967) (lf 6375989319) (lf 17114800375)) (node (lf 3556941843) (lf 1098977826827436180) (lf 1761493) (lf 9408965512754617893054)) (node (lf 999903581619536014) (lf 35738356211759) (lf 17248821469) (lf 3178821)) (node (lf 1384489) (lf 14295867589) (lf 8389500973) (lf 15435874339))) (node (node (node (lf 1140924421) (lf 14227955796) (lf 1140924421) (lf 1140924421)) (lf 35737416622121) (lf 663631) (lf 8389615675)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 14967087323) (lf 3187075)) (node (lf 303139) (lf 17114341567) (lf 1099008067021340836) (lf 3162467)) (node (lf 128104447385737) (lf 127008023044231) (lf 140203773452495) (lf 116559507521576)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 1532067) (lf 1794253) (lf 811059)) (node (node (lf 13892968591) (lf 136354877866086) (lf 13892968591) (lf 13892968591)) (lf 864788446912544936) (lf 1744981) (lf 141304224522429)) (node (lf 1237129) (lf 4362575931) (lf 1135030266232520916) (lf 3244315)) (node (lf 11611185285) (lf 106115691421873) (lf 9076870067985174806694) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 116561118134336) (lf 13221568645) (lf 13221568645)) (lf 12684992677) (lf 15906513101) (lf 1859763)) (node (lf 3422724115) (lf 1482805) (lf 52232641470487) (lf 141304358985967)) (node (lf 4093812749) (lf 139101174472891) (lf 140202699612375) (lf 3195179)) (node (lf 96218610196615) (lf 680003) (lf 136355080093864) (lf 12215148598))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 11879702695) (lf 7449731087) (lf 17114783959)) (node (lf 5704425477) (lf 34638307680295) (lf 2040021) (lf 141304358969569)) (node (lf 158333969637392) (lf 69823216672815) (lf 1859683) (lf 3342663)) (node (lf 26940786647049) (lf 1630279) (lf 16980484269) (lf 1925283))) (node (node (node (lf 9731907719) (lf 139652204838996) (lf 9731907719) (lf 9731907719)) (lf 35737416605737) (lf 123709085556881) (lf 114248139091603012690067514)) (node (lf 1237139) (lf 1531963) (lf 16846119067) (lf 3252619)) (node (lf 1351843) (lf 12819292335) (lf 56631493189671) (lf 3178861)) (node (lf 1044928033423917192) (lf 5436399685) (lf 1076488969238724782) (lf 11275165736)))) (node (node (node (node (lf 1597587) (lf 13087719478) (lf 1597587) (lf 1597587)) (lf 3288703013) (lf 1925327) (lf 2056437)) (node (node (lf 2951623176328392572936) (lf 16644923512) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3691421747) (lf 50583239802900) (lf 9445872513900345000124)) (node (lf 1269787) (lf 8389107771) (lf 1826911) (lf 3178789)) (node (lf 30239724216359) (lf 106115557105825) (lf 7047274537) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 12885778496) (lf 11074183301) (lf 11074183301)) (lf 15906349229) (lf 15906611405) (lf 2040053)) (node (lf 3025491222364862709779) (lf 29140413874196) (lf 51682885648406) (lf 141304358887615)) (node (lf 12819112087) (lf 139101174472877) (lf 14967038159) (lf 3326251)) (node (lf 127004935774343) (lf 1728707) (lf 876643) (lf 1335363))) (node (node (node (lf 13355835527) (lf 16644595832) (lf 13355835527) (lf 13355835527)) (lf 12819226791) (lf 16040730831) (lf 16577650871)) (node (lf 14295408787) (lf 34088551858214) (lf 6376104027) (lf 141304224751809)) (node (lf 12953329809) (lf 106115691405495) (lf 15906709669) (lf 3293515)) (node (lf 468400752277356552) (lf 6912925767) (lf 8523735143) (lf 16912769148))) (node (node (node (lf 11342585993) (lf 15772336214) (lf 11342585993) (lf 11342585993)) (lf 35737416572945) (lf 123159329734800) (lf 17114816731)) (node (lf 1499287) (lf 8254873627) (lf 6241869909) (lf 3326211)) (node (lf 1351717) (lf 9371810785588751548590) (lf 468430992672604198) (lf 3211631)) (node (lf 483373) (lf 57179973926980) (lf 7449747505) (lf 139649252048936))))) (node (node (node (node (node (lf 155655) (lf 116560312827956) (lf 155655) (lf 155655)) (lf 1433773) (lf 745549) (lf 495455339618631728)) (node (node (lf 1216014783430647814) (lf 1835115) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 106114751783081) (lf 6107619411) (lf 68727664902204)) (node (lf 12282159251) (lf 12819325083) (lf 8389369933) (lf 3178765)) (node (lf 99517413531813) (lf 35738221944865) (lf 127008828350631) (lf 3187075))) (node (node (node (lf 4630585349) (lf 12214689846) (lf 4630585349) (lf 4630585349)) (lf 3020201997) (lf 5436448837) (lf 2023651)) (node (node (lf 7674566190327676371080) (lf 138555109113976) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 92484965266054652776169490) (lf 14832804037) (lf 69827243663455)) (node (lf 4093911067) (lf 68723839311917) (lf 140202833862875) (lf 3326245)) (node (lf 30239724199943) (lf 1153027620231151776) (lf 8121032745) (lf 136349106503696))) (node (node (node (lf 1543577607) (lf 14227767363) (lf 1543577607) (lf 1543577607)) (lf 7449485359) (lf 5436465223) (lf 2007253)) (node (lf 14161240211) (lf 846776247694688404) (lf 14430036119) (lf 9445881521099733975230)) (node (lf 999887088542466190) (lf 1564735) (lf 15101321425) (lf 3277119)) (node (lf 8486322024707362447522) (lf 5704818693) (lf 2056427) (lf 14362632278))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 16040845519) (lf 2056315)) (node (lf 117110136283269) (lf 105015642742935) (lf 6376087579) (lf 1157564758855778496)) (node (lf 15101075617) (lf 140200686117047) (lf 1062977070576468132) (lf 3293535)) (node (lf 128104447402121) (lf 98531217821735768159698950) (lf 69826438291535) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 12080472116) (lf 1204357) (lf 1204357)) (lf 1433763) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 13892722831) (lf 17047486590) (lf 13892722831) (lf 13892722831)) (lf 97318390276241) (lf 14295916691) (lf 141304224768221)) (node (lf 14429905047) (lf 9224227824150620029082) (lf 139103322218701) (lf 3277079)) (node (lf 12148088997) (lf 292768064666468384) (lf 8781695141208057757862) (lf 9663963152))) (node (node (node (lf 9463472261) (lf 139650191573046) (lf 9463472261) (lf 9463472261)) (lf 12685025453) (lf 7315497029) (lf 2056403)) (node (lf 7674638256168252833928) (lf 12550856883) (lf 9003002017000365523092) (lf 69827176546366)) (node (lf 4093911061) (lf 8389107765) (lf 140202833862863) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 1597507) (lf 15638257833) (lf 12080021539))) (node (node (node (lf 4764917767) (lf 1835075) (lf 4764917767) (lf 4764917767)) (lf 4228243471) (lf 7449731143) (lf 16712130791)) (node (lf 5704425491) (lf 9002857884217955877012) (lf 1843415) (lf 141304359002361)) (node (lf 999903581216882830) (lf 69823350956087) (lf 17248821457) (lf 3227973)) (node (lf 26940786663461) (lf 13758931077) (lf 7315497005) (lf 15436374118))) (node (node (node (lf 2751537157) (lf 15772319828) (lf 2751537157) (lf 2751537157)) (lf 26941189333009) (lf 663629) (lf 8523833435)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 14832853147) (lf 3195139)) (node (lf 319523) (lf 12819325111) (lf 1892455) (lf 3228003)) (node (lf 128104984289417) (lf 1035945575865442498) (lf 140203773452463) (lf 117659019165736)))) (node (node (node (node (lf 1335431) (lf 139650057355316) (lf 1335431) (lf 1335431)) (lf 1925307) (lf 1925325) (lf 679987)) (node (node (lf 927837190414786694) (lf 138553901154406) (lf 927837190414786694) (lf 927837190414786694)) (lf 797232803100295312) (lf 51132995624981) (lf 139104127525053)) (node (lf 1319061) (lf 68723839311931) (lf 1135030266232520908) (lf 3178785)) (node (lf 12148056197) (lf 141300197744829) (lf 1908841) (lf 100065222246416))) (node (node (node (lf 10000375941) (lf 117660629778496) (lf 10000375941) (lf 10000375941)) (lf 11611185293) (lf 14027432077) (lf 1728691)) (node (lf 1812127763) (lf 33538661720085) (lf 47834326425623) (lf 141304358985951)) (node (lf 6241624085) (lf 139100906021045) (lf 14967070935) (lf 3244331)) (node (lf 127005338443943) (lf 811075) (lf 1925227) (lf 12885426211))) (node (node (node (lf 11208302727) (lf 1925187) (lf 11208302727) (lf 11208302727)) (lf 12819243183) (lf 4058707078566841466894) (lf 17114783927)) (node (lf 5704687637) (lf 34638307680279) (lf 2040033) (lf 141304358969537)) (node (lf 1319057) (lf 11732417495893935570990) (lf 13060772241828601151522) (lf 3162443)) (node (lf 468400752277372964) (lf 5839118407) (lf 15906480301) (lf 16643981347))) (node (node (node (lf 11342520455) (lf 15034138710) (lf 11342520455) (lf 11342520455)) (lf 26941055115281) (lf 123159329751244) (lf 17114833147)) (node (lf 12282159251) (lf 4228358203) (lf 9224371956933029675162) (lf 3260675)) (node (lf 1368227) (lf 140200551833775) (lf 61029808136231) (lf 3244397)) (node (lf 1044931881915957384) (lf 4765294601) (lf 1144045712696787118) (lf 15771959336)))) (node (node (node (node (lf 873787397950718084) (lf 116560447045686) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 1794243) (lf 2007267)) (node (node (lf 2951695233922430500872) (lf 16912449643) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 3959857203) (lf 46734747664404) (lf 9445872513899808129212)) (node (lf 1270064576834265106) (lf 35738221977645) (lf 69825364451415) (lf 3195173)) (node (lf 56628003282983) (lf 141300197728433) (lf 8121032807) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 15772155968) (lf 13221666949) (lf 13221666949)) (lf 15906218125) (lf 14832738445) (lf 16712114357)) (node (lf 10134659219) (lf 32988905898004) (lf 47834259308566) (lf 141304358756543)) (node (lf 10403111055) (lf 139100905971885) (lf 17114587351) (lf 3211569)) (node (lf 127005875364007) (lf 1859779) (lf 1007723) (lf 1597603))) (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 14027448463) (lf 2039929)) (node (lf 117110136283283) (lf 34088551858198) (lf 6241869907) (lf 141304224555201)) (node (lf 15100813457) (lf 12953575611) (lf 15637979301) (lf 3342667)) (node (lf 97318121824421) (lf 5839052807) (lf 7449927759) (lf 17046683683))) (node (node (node (lf 9887797121270329483268) (lf 136353804124246) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362477609) (lf 1728595) (lf 17114816699)) (node (lf 1761431) (lf 4501284810151336230938) (lf 8389369947) (lf 3350935)) (node (lf 29140078370853) (lf 1581121) (lf 495453140528185382) (lf 3285391)) (node (lf 876589) (lf 57179302821896) (lf 7315726385) (lf 100067638165556))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12ea33ac5bf0ce9 0x166441248ad87ba 0xba431582f0915f 0xb1c31182d085d3) (w 0xbc615482ec858f 0x12f2458c6690d61 0x183c24d48b38902 0xdac10c48b58d0a)) (q (w 0x183c358436186c2 0x1a8c30e869e916f 0x15f430a82e08d3f 0x22e61ee84c08d47) (w 0x159e2b3861f0ad9 0x8141aa819d05b9 0x1bd438e87370306 0x2c37586f30dda))) (q (q (w 0x22ee0f183a28adb 0x163245ec267012d 0x1aba45fc62b0c6a 0x184416f48c18bba) (w 0x231630b84bc9187 0x1a62463c29d05bd 0x1272464c6430cee 0x3ec00f48cb8902)) (q (w 0xabc09248cd81ea 0x1dfc39648cf8562 0x1b7436d88388e5b 0x2234370884291a3) (w 0x58442148d391a2 0xda410c48d5911a 0x63c0fa48d786be 0x19dc369869c91b3)))) (q (q (q (w 0x237624084ba91b7 0x51246fc7890eb1 0x134c3f848e186da 0x19dc34e48e38fda) (w 0xcec32288da91cb 0x19dc19f869c91cf 0x166430448e98da2 0x23b61bc82e891d7)) (q (w 0x23be32b837905d9 0x47e27482fd023d 0x206217ec65d05d9 0x1ab2274c84511de) (w 0x23ce25d88f18c1e 0x1a6a470c15911c1 0xd3c35848f58cee 0x23e636888e491ef))) (q (q (w 0x3c247dc67b061d 0x18ac16548fd8e16 0x2406146821891ff 0x92e127824b05b9) (w 0x1a82127c29d0579 0x18ec40a49038b92 0x39443849058c7e 0x1bec38849079026)) (q (w 0x18ec32188708df7 0x242632188068e23 0x242e40b80e510e9 0x1d72484c6451211) (w 0x814207873b0ed2 0x243e0dc82ee921b 0x244606f82ad0595 0x1146228845511e5))))) (q (q (q (q (w 0x191422ac33b0d39 0x5641b683aa91e7 0x81437f873c9227 0x245632b82ec8e7b) (w 0xba248bc8b70975 0x246e1b289198372 0xe9248ec36d0299 0xe9619d818706c2)) (q (w 0x19248fc2b105d9 0x19ec10c49218372 0x24961a383909247 0xb2a386c7850e19) (w 0x1bfc38949278552 0x24a611682188e27 0x21763ec885d003d 0x862495c1b305d1))) (q (q (w 0x1b3c332492d86e2 0x59c400492f8c9a 0x59c41a49319016 0x5dc0fa493390d2) (w 0x120424f493582ea 0x24e6299814c926f 0x13da49dc66f0d61 0x56408d493d8cf2)) (q (w 0x250632b82ee927f 0x8124a1c617093d 0x188c34c473b8e76 0xa340c381f8928b) (w 0x584299891c928f 0x22de45b84bc923b 0x3fc3e3884d1199 0x252632e82ee919b)))) (q (q (q (w 0x252e0bb81790f6a 0x20bc08080f7003d 0xd3c171494d90ca 0x25460a88392929f) (w 0xb724a9c6690d11 0x9541d14955869e 0xa7415c495784ba 0x256e21c85d892b3)) (q (w 0x51423084f10a85 0x184434444f1829a 0x257e30b82ba92bb 0x25864aa861111ed) (w 0xb724b1c3210725 0x19dc3614965853a 0x25a63c286f292cf 0x17624b5c00b0e6e))) (q (q (w 0x25b62b185690472 0x1764119823903f1 0xcdc19f821892df 0x25ce1ea83fc92e3) (w 0x103c00589690eb5 0x1bbc37888fc92d3 0xd1c16e46f18016 0x53e092814e92eb)) (q (w 0xb324bbc19b05c1 0xf0424d49798552 0x25f62e9856492f7 0x15924bfc3110595) (w 0xc1c1be4981831e 0x1bf24c1c14d028e 0xab406446fd8dfe 0x15a4119895a8dff)))))) (q (q (q (q (q (w 0x256e0c7856503f2 0x8624c2c5c90d09 0xb34165836f046a 0x18e24c3c2a905e2) (w 0xd941764989855e 0x263615782189317 0x25924c7c6690d09 0x147425d4991869e)) (q (w 0x265633c86389327 0x15a24cbc0d70939 0x184416e49998782 0x267613f83929337) (w 0x1b0a4cfc63d0cc9 0x2686332861d0986 0xe4a4d1c19b05c5 0x19fc10c49a58646))) (q (q (w 0x26a613f81da934f 0x1a1a4d5c29d05c1 0x17ec34349ad8b9a 0x26c631f8664935f) (w 0x1bce37a86f30015 0x127237ac63d0ac5 0x22d24d9c2bd0c2e 0x15942b485c90782)) (q (w 0x26de2178684936b 0xbb24dcc1df0acd 0x26ee0bb81bf131a 0x8624dec2a90591) (w 0xd1c35749bf836e 0x25ac10249c18746 0x270e0c989bc92d7 0x15a401a843907a5)))) (q (q (q (w 0x18fc0c7895b0aca 0x271630882ba92b7 0xc8c4e3c29d0575 0x1cde39b82049393) (w 0x103a4e5c61505b9 0xccc10c475b8eb6 0x273e3078688939b 0x175c2b249d18936)) (q (w 0x275602083d293a7 0xb2a4ebc03d0595 0x31415949d9846a 0x276e2ea86a0818b) (w 0x127a4eec5d50ac9 0x184435849df8782 0x1bb4375800a93c3 0x1bb64ef85688dd7))) (q (q (w 0x1b324d3c5c7134d 0x278e33e89df8a72 0x1e244f2c74506ad 0x12fa4f3c40f0eb2) (w 0x19dc36249e98902 0x27b611e834093d7 0x15a24f7c0c10249 0x145c25749f187a2)) (q (w 0x27ce14081da8a2f 0xaea4fac3790d99 0xa6c15d495d92ba 0x27e607582e093ef) (w 0xaea4fdc1df0ac9 0xac431c49fd865e 0xdcc36649ff891e 0x280e07e811a9403))))) (q (q (q (q (w 0x212502c0eb0235 0x281e05680ab00f2 0x5324f9c07113e5 0x35c15d4a0988c2) (w 0x1002506c32f1417 0x32c24e4a0f80ce 0x284e23083f09423 0x18e250ac4f90d09)) (q (w 0x1a1a186c30d0616 0x12fa50bc5cd065a 0x19c08d4a1981d6 0x1d8a50ec0eb1437) (w 0x1b3246fc40f11be 0x84433f81c506e2 0x19fc500437182ee 0x287e12f80969403))) (q (q (w 0x2732510c283071d 0x8d41a149cd8672 0x28960cb82cc9447 0x289e10382110685) (w 0x1592514c5e50d59 0x135c44749d593aa 0x187450986c29457 0x28ac1dd86651342)) (q (w 0x5f415f49a180c6 0x193c4d04a138ad2 0x15924d0c5890b0a 0x1812516c5690872) (w 0x11c43054a2f8b92 0x8cc05487a31463 0x86402085650b92 0xdc41e980350076)))) (q (q (q (w 0x118422c846512da 0x13441f885a90822 0x5dc0df84d50c7a 0x161403183bb0c9e) (w 0x1b3c44485890b0e 0x1b5c41c827f039a 0xdc64d08a2b0daa 0x10444b685d913a9)) (q (w 0xeec26884d507e2 0x81c44480630c7a 0x18c0bb8371038a 0x73436785870b0a) (w 0xdc64d08a2b0daa 0x202a4eac29d1419 0x135443489d512b6 0x223444485870b0a))) (q (q (w 0x1fc40dd88230d9e 0x268451586d506e2 0x3f417643718776 0x161e28286888b0b) (w 0x1414465495b865e 0x15e2519c0d71343 0x273251ac4bf0c26 0x28de1d583a70516)) (q (w 0x28e634d855d0591 0xe9c1d6829106c1 0x18c411682c89477 0x100251ec2330d36) (w 0x141424e4a3f88e2 0x290e2ee86ac9483 0x193c2d685590b21 0x291e2f78218948b))))))) (q (q (q (q (q (q (w 0xe9c12d822f052d 0x275c4de4a498756 0x8b416349d78552 0x19a44544a4b875a) (w 0x293e36c8a4d8d12 0x294619d88a11399 0x1b1a529c5ad0cc9 0x193c5294a558a66)) (q (w 0x18403182ee94a7 0x296623185f694af 0x296e2f385e91219 0x163252ec6130af9) (w 0x68c2bf4a5f8ab2 0x15e2531c5dd14c3 0x19a43564a658c1a 0x252e082894a94cf))) (q (q (w 0xb3416583011445 0x29a623884029447 0x9541d54a6b80e2 0xce44e688d714db) (w 0xeb414888d694df 0x2341344a71874e 0x273453788d70516 0xbaa537ca710672)) (q (w 0x297425f4a73837e 0x29de282895294eb 0x86253cc3d50af9 0xd9c1754a7b86ba) (w 0xcc1634a7d8cae 0x17242b540338062 0x2a062ee886a94ff 0x2902494c2571251)))) (q (q (q (w 0x1642c84a838196 0xb441558928950b 0x299a168c3ad0596 0x16542da4a878bba) (w 0x187c31a82c89513 0x187c31a82cc9517 0x2a3e2208084951b 0x100a37ec6fd0015)) (q (w 0x29b41754a9180e2 0x70c1774a6d86c6 0x28963248a249527 0x15fa54ac3dd097d) (w 0x65c1634a9787ba 0x24b61bb892c9533 0x1b1454dc26105d5 0x2a7632b867706ee))) (q (q (w 0xaa4178825d05dd 0x2a862ee8608953f 0x196c5394aa388e2 0x2a9632d82f094e7) (w 0x2a9e03283d50975 0xba24ecc9d90599 0x2aae0cd8aa9868e 0x2892556c5dd0c09)) (q (w 0xf7441d4aaf81c2 0xba412f814c9563 0x9541744ab386ea 0x2ade49682f0956b) (w 0x2ada4c3ca9f130d 0x8e434f4ab78cae 0xd9c32b82f08473 0x2aee1ee83fe9573))))) (q (q (q (q (w 0x25c255ec5dd152d 0x1ea254ec2a9153a 0xa043cf4abf8502 0x15c02d80a49583) (w 0x58446b83aa9587 0x2b1e02f82ea958b 0x252a564c5dd0afd 0x96c4d3494b85a6)) (q (w 0xcf419a82189597 0x2b3e320869a959b 0x2b462e4846b0c15 0xd12569c0d71481) (w 0x27aa1a2c2070422 0xeaa56acacd04b6 0xba255ac363156a 0x19a43574ad786ca))) (q (q (w 0xaa407e88ee95b3 0x2b76316856a95b7 0x269c10c83730d8d 0x18c42e0869a95bf) (w 0xcec1d382cb05a2 0x1b2431286ca85a3 0x1b2e23488bc8d93 0x71a45ec05b143d)) (q (w 0x5e415941c782ee 0x17d62e185f48567 0xfca1f7c3bb07dd 0xeec1f843f38776) (w 0xfc61de84928777 0x7121e9c3b907a5 0x5dc0e541c582ee 0x7260bb81c88397)))) (q (q (q (w 0x1762249c5c30bed 0x5d40cc45d98b82 0x17de31f89bc8333 0x25e250fc65105e1) (w 0xc2c06249798c7e 0xc2e0ba8928818b 0x1742494c5c314b1 0x5bc0d645d18b72)) (q (w 0x6c60b781b0835b 0xa9a0d7c16f035d 0xed424542a782e2 0xf2e1d883ca8917) (w 0x17aa1f3c3b307cd 0x16f42ab45eb8b76 0x60e0b681828aaf 0x23a20c2c16d0309))) (q (q (w 0x42c48d48e98c8a 0x25363f0894c9237 0x27724bec64112f9 0x19442c249dd8c82) (w 0x27c632389f094b3 0x26ea51ec33f1479 0x17044b749bb8cb6 0x29c60ae8a7092df)) (q (w 0x293a228c52108a1 0xe7c56a46e18dc2 0x2af62cd8abc949f 0x29ba52dc5bb14b5) (w 0x5d41d24a6f82ba 0x2a8e2cd8aa2874b 0x15b2531c59d14c5 0x1be4005456d82da)))))) (q (q (q (q (q (w 0x1bbe377800a8df3 0x812005c6f70015 0x1cd410246f78e66 0x81639c82048e67) (w 0xa9a39ac741054d 0x1d5c20742a78e86 0x1d063ac840e8e73 0x103a3a1c75d081d)) (q (w 0x1d84245440f8ebe 0x1d5e3b785568917 0x155a3acc7730aad 0x1db42ab475d8ee2) (w 0x1d7e3c586748aaf 0x1bda33ac78d0ce9 0x1e1c39c46f78f0e 0x155e3c385568e73))) (q (q (w 0x1bba38fc7890e3d 0x1e2439946ef8f12 0x1d063c487408e67 0x1caa390c7850e41) (w 0x1e143a7472b8f0a 0x1d5e3c287568e9f 0x2a391c77f0e45 0x1dfc102400b8efe)) (q (w 0x1c163b48704840b 0x1d9a3a8c7690ea1 0x1da437c47618ed2 0x1d0e3b487428df3) (w 0x1cc2393c74b0e4d 0x216400f47318e96 0x106620c801e8e97 0x7a1dec3bd003d)))) (q (q (q (w 0x1eec00f43b98772 0xebe1d7801e8ecf 0x7a1dfc3bf003d 0x107c00f44138826) (w 0x1da63f5801e883f 0x7a3b6c849003d 0x218400f476f9066 0x1dce432801e8ee3)) (q (w 0x7a3bfc84d003d 0x215400f4785903a 0x1e26428801e8f0f 0x7a3c5c805003d) (w 0x74211401f8f3a 0x1e363df8422803b 0x108a009c0130845 0x1f543c640198032))) (q (q (w 0x1d2e3ea874a8847 0x1d9a062c1790189 0x1ef41d7476782d6 0xefe0bd83be875f) (w 0x1d623c6c63f13ad 0x5cc3ae475982e6 0x155e0b985568ebb 0x1da23abc1730ead)) (q (w 0x1f0c3b647698f5a 0x1dbe3dc876e8edb 0x1dca3b8c7dd0ee1 0x1f1c3bf47738fc2) (w 0x1e163da87848eff 0x1e223c3c7cf0f0d 0x1ec43c547898f96 0x7e3c8801e8f17))))) (q (q (q (q (w 0xba23c8c6451479 0x16a4535479d9376 0x1efe1ca8a4e8f77 0x1fae08080f70edd) (w 0x25aa402ca7f0d19 0xaec0c082a1053e 0x7442e481d857e 0x20ce44e80130032)) (q (w 0x212608080f70771 0x213608080f710b9 0x6ec428c65b0b21 0x149c297801890ab) (w 0x218611e869c90b3 0x19fc4ec83430595 0xab416648658c62 0x24b448a49bb831e))) (q (q (w 0x28f606b849e93af 0x1bca527c3dd1019 0x12f4260848907be 0x2b56141839094d7) (w 0xaa4570c18d0599 0x18744324ae38c8a 0x40407b876890cb 0x28c62d28a3095cb)) (q (w 0x2b2a573c1bb0b19 0xeaa565c6c9045e 0x1efe56687bf06d6 0xe9c145829114f5) (w 0xd8c1d54a7b875a 0x29ec566828b15d3 0x2bae1e084ae94f7 0xe4a3dfc7bf074d)))) (q (q (q (w 0x98c0524aed8622 0xf41644aef84ae 0x1214241896895e3 0x1a74119892292d3) (w 0x6944b549238d3e 0x19dc3634af3833e 0x5f40cd81d695eb 0xa44145821895ef)) (q (w 0xa4631886a08517 0x2be62ed851d0d85 0x2bee2dc85bb0c09 0x2bf60b7816d03ad) (w 0x1f6444e828b0f4d 0x1d0c3bc85d095ff 0x2c0615282de8ef3 0x1974154810f1315))) (q (q (w 0x2c1632a8af49607 0x2c1e1b2836d105d 0x772584c61705bd 0x1a72585c17d00ce) (w 0x2240a64b0d8cf6 0x14fc1b68b04961f 0x10ec0424b058da6 0x2c4e0d1857c9623)) (q (w 0x1dba58ac43d0d39 0x2c5e0098019003a 0x2bd258cc1a105c1 0x17243014b1b8da6) (w 0x2c7e1b283a2963b 0xbdc1ac82050e8d 0x2c8e2df86849643 0x1a22592c2a30c31)))))))) (q (q (q (q (q (q (q (w 0xc7618e8b278cda 0x1aba594c6550d99 0x126a595c245048e 0x1aba596c3b50762) (w 0x2caa597c5bf0b76 0x266e12282431336 0x15f2598c37915e9 0x90c1714b338c2a)) (q (w 0x16e45914b35848a 0x5bc0b681d89647 0x2ce610f868c966f 0x15f2593c317164d) (w 0x114c2bc4b3b809e 0x191419d8926967b 0x2cee0268b3a967f 0x26f25a0c53f1155))) (q (q (w 0x1a725a1c6450676 0x1ab25a2c2cf0c62 0x1ac25a3c5bf0b76 0x2d2e1a58b498ce2) (w 0x227c41e88e71145 0x2d163228b44969b 0x1a625a7c64b10e5 0xa40ec4b518b92)) (q (w 0x2ce61118b3896a7 0x2d3a5aac6e90d8d 0x19741784b4f8c8a 0xcec3ee8a5096af) (w 0x2d661a386b094a3 0x20c258bc83f162d 0x19c43574b5b8722 0x2d7e0cd82f296bb)))) (q (q (q (w 0x2d86213842b1169 0x1cea5b1c66b0d11 0xe425b2c26d04ea 0x643bf4b6786a2) (w 0x2da643e801d0026 0x1b321adc74706b5 0x4a42754b6b8c5a 0x2dbe1b7821896db)) (q (w 0x7625b8c36d0d91 0x5741d44b738346 0x2dde194868896eb 0x23ba53cca790991) (w 0x1b3c47a4b79821e 0x2df62f5860496f7 0x29a5bfc4630d99 0x273209ec143027a))) (q (q (w 0x29c45378a3704ca 0x1b0c452414382ba 0x5d41644a6f8b8e 0x170c5374b8182f2) (w 0x2e0e31882cc94df 0x2e1607583d50991 0x1e7a5c3c2d70c31 0x2e263e1886f0286)) (q (w 0x16442c582610389 0x1ade35b86389717 0x75a578caf10595 0x9942fa4b8d8346) (w 0x2c5658a8b7a971f 0xb3a5bdc0890149 0xf6459e44ad895a 0x2e465968846967b))))) (q (q (q (q (w 0xb725c9c53f0d99 0x2e5e1a68b958352 0x15e25ccc1ab05c1 0xb325cdc44b088e) (w 0xec41fe4b9d82fa 0x6cc1754b9f8766 0x1b342ed857a9743 0x2e8e34486670c1a)) (q (w 0xdc62c583710b19 0x1a1a5d2c64d0d4a 0x118c1f94ba78646 0x105428a45818b02) (w 0x3ac17445158a36 0x1b125d4c19b0a37 0xce45254bab8bea 0xb42525c6d906c2))) (q (q (w 0x2eb636f82d18c8a 0xa5a5d7c65713d5 0x195c3df4bb18466 0x2ec434f47bf86ce) (w 0xf743f94bb1875a 0x2a4e32d8a929767 0x1652542c0571509 0x175434d4bb580ae)) (q (w 0x1efe36987be976f 0x29fa5dcc6d313d5 0x17743594bbb8782 0x2efe12d8296977b) (w 0x1b325e0c59f0fe5 0x196c0e446cb8d96 0x18c43654bc384be 0x2f1652e88ac8d97)))) (q (q (q (w 0x19925e3c193058d 0x15842574bc98c9e 0x18c431b86a10ac3 0x2f362ae869a9797) (w 0x15925e7c37514b1 0x1e408d4bd18ab2 0x2a6e1328a9a97a7 0xaa43288ac7143d)) (q (w 0x2f5602f81c8958f 0x1ab25ebc19b05d1 0x114422b4bd98bc6 0x115e2f183d708a3) (w 0x269a5edc64d15e9 0x24b436486c71536 0x57414583a29537 0x2f7647387fa82bb))) (q (q (w 0x1b225efc6d70d8d 0x16c0a64be184b6 0x19a44ad4be385d2 0x29ee0b48a7a97cb) (w 0x2ce61938b390725 0x2f9e26e84e30939 0x2fa60b7817105b9 0xb825f5c23d0685)) (q (w 0x26bc3574bed8346 0x2fbe14e8618935f 0x5325f8c5051659 0x1a725f9c6c904ce) (w 0x63c1634bf58c82 0xed41d984be97ef 0x18643b0867497f3 0xd3c1a482d70a4a)))))) (q (q (q (q (q (w 0x2fc409b8131071a 0xed420489371722 0x211c20583b70762 0x134c1da83b30976) (w 0x1026267884b17f2 0x1632205c6410d31 0xc8415d493783be 0xa745f8c0d71723)) (q (w 0x2fee32489ba97f3 0x213a5fec4d3109d 0x16941ff4bff899e 0x59c075811b00ce) (w 0xecc42584d9097e 0x2ffc32f83b1076a 0xed4423849f0196 0x213a5ffcbfd0762))) (q (q (w 0x12fc4254c0182ce 0xed41d980eb01fe 0xec41da8a3c9807 0x301e29986c8980b) (w 0x1a6a604c5410d91 0x17543208677067a 0x303639081829817 0xe9a607c5fd0d65)) (q (w 0x174c34f4c1182b2 0x30561bd814c9827 0x305e0ab807d0235 0x2f6a60cc4d7109d) (w 0x18fc1654bdb8d9e 0x30762ed85789837 0x216a60fc66911ed 0x4342644c2189ae)))) (q (q (q (w 0x25f41e98568821b 0x193c2d6899e9847 0x30963168ba4933f 0x309e1da83b30975) (w 0x18ac614c18f0599 0x1b0c5c786c69857 0x2e42616c64d171f 0x13d40924c2f853a)) (q (w 0x54c1c844f58cf6 0x32c6174c318506 0x30d607d811a9867 0x2b624fec29d13f9) (w 0x14cc2a94c378bba 0x2ffc20488309873 0x54c1c944099036 0x20c611f85d89037))) (q (q (w 0x11525ffc5590ad1 0xecc1ff44558dbe 0x30f60338c3b8762 0x13da61fc34f0715) (w 0x1b22620c5270cfa 0x26b2621c45b08ba 0xd3c16f49ad864e 0x1822623c29d188b)) (q (w 0x312e1418c4988e2 0x3082626c23d0bb1 0x9fc30444098812 0x313e19182b89843) (w 0xb7a204c409109d 0x1ec1d74c5181d6 0x276c10c43af80ee 0xabc18549db92e2))))) (q (q (q (q (w 0x7d40fb82ef05d2 0x16ac42987e90376 0x314e20488570b3e 0x315632480db1375) (w 0x6ec1d782b105dd 0x167c2d588530fd2 0xd1c1c543af8812 0x3166235855298af)) (q (w 0x32c08d4c5b8a3a 0x19c24f815b18bb 0x317e1d883b51876 0x211c62f83af18a5) (w 0x196c601884f09a6 0xebe60c885b0812 0x1e6c24f816518b9 0xed461d884f00e2))) (q (q (w 0x2ff44238c3d0762 0xebc2cb85af0fd2 0xd1c5ad43af9806 0x46c17481511802) (w 0x1c14397479b8812 0x74c04d81ad00e6 0x10241698009000a 0x32c0cd824d0f36)) (q (w 0x127c2be8579173e 0xed41d98c3b00ce 0x162cf83b70762 0x160028bfd108d) (w 0x12004c65713e9 0x161d788531806 0x160028c1910b5 0xbba04dc36705d1)))) (q (q (q (w 0x192c16641d38376 0x27dc17643af81ca 0x1e6e32482cc8e0b 0x14ac36148538552) (w 0x2d6e0c7885293eb 0x1db25cfc8c505c1 0x21bc00c8013003a 0x36c070876c97fb)) (q (w 0xd24059896a9803 0x25ae16e8b9705c2 0xb22601c25b0925 0x240260cc18f0556) (w 0x196c1754901850e 0x30f6329858a9877 0x16342c786590775 0x10c426e840e98a7))) (q (q (w 0x262632d898898bb 0x317e1a983551219 0x30a2630c0410331 0x9340d64c298196) (w 0x2152631c5790afa 0x10b41fe4c658ab2 0x319e2e5846f0d0a 0x31a606880d90df9)) (q (w 0x31ae24780df0dfd 0x276e1ba836f13b5 0x2952183c3070249 0x24b45d74c6d8da2) (w 0x8f41808218975f 0x3172637c69d0d32 0xaec34380290dfa 0xba262ec2b90d12))))))) (q (q (q (q (q (q (w 0x31ce45e8c7181fa 0xbe01c802f03e1 0x1a22183c307028d 0xb43784c75865a) (w 0xaec15f829d0542 0x175c2b546f18932 0x31962d78c648baf 0x1c840778b190305)) (q (w 0x31de39d87370df2 0x17d263cc2290d19 0xae263dc26708d2 0x12fa63cc32d18f2) (w 0x31f607782e100a2 0x1f2263fc3dd0af9 0x25543ef4c8189ae 0x1f0424086189907))) (q (q (w 0x5c426884d50f8a 0x1d9a642c66902e6 0x26ee03b807b1376 0x40407b8aaf0ecd) (w 0x64c5b74c878552 0x5ac1ba89710592 0x322631f82a90fa2 0x32266448c87143d)) (q (w 0x2e82645c22f03e1 0x16cc0fc4c8d86c6 0xf042b340318062 0x5cc0b78c7e991f) (w 0x32462ee857a98ff 0x1f7a649c0cb1195 0x32243ed8adb190a 0x322664887cc990b)))) (q (q (q (w 0x1f14648c4cf0f91 0x19a430c8481192b 0x254a64bc17102e6 0x157c18884af09f2) (w 0x1f0407283af0596 0x11fc1548649192e 0x5c40b986690c32 0x243e088890e992f)) (q (w 0x165c64cc27f15f9 0x31fc5bc87c49937 0x165c15485af0f9a 0x327e64b87df193b) (w 0x165c64f8c990f55 0x1edc6438ab8993f 0x325e64b87df193e 0x325c3ed818f1685))) (q (q (w 0x1f7c2d78c88993f 0x165c0b9816f193a 0x1e3c1408afc993b 0x1f440b586df14f6) (w 0x1f6c2cb8c9f0f56 0x1eda64bc7c9192e 0x2b8a64bcc971936 0x32743d54c9b81c2)) (q (w 0x1dc46c4c97992e 0x36c07087670372 0x12f246ccb5b192e 0x297a64bc6cd0a3a) (w 0x13e44c24a5f837e 0x23642d387aa930b 0x1eda642cc850fae 0x321457e836504fe))))) (q (q (q (q (w 0x236617888d90f56 0x195c32d8c890fbd 0x32140b7817311b2 0x23c425e48d9990e) (w 0x32162d38c9891e3 0x2402643c6370599 0xcec0b383ad1832 0x320c3db4c898f6e)) (q (w 0x2952641c6df0da2 0xd1c3ef87cd0ca6 0x2fa44aa866718fe 0x32143db47df8c32) (w 0x2bf41a3826b0756 0x1ecc2d5815b17d2 0x5bc3ef4afd91b2 0x3224240817302e2))) (q (q (w 0x5ac57e87ab0b4a 0x191446c87b30fa2 0x134c3e084d70fae 0x5bc64184cf0f8a) (w 0x5ae46c87b302e2 0x1f5a0b9c5b30cc9 0x1f223e8cc810b4a 0xc44350416b82d6)) (q (w 0x2bf621783fc8fbf 0x2fa62ed851d0d91 0x1322641c43907a5 0x1992644c6cd0c5e) (w 0x26c264cc64d0daa 0x26843e04c9d8dae 0x1f6c64fc0cb01ca 0x1dc3b34ca182d6)))) (q (q (q (w 0x1f5a3b3c11b00f6 0x1d9a642cc81190a 0x56c64287ab18aa 0x5c40b782e101d6) (w 0x32843e488d90f66 0x32162d0857a8ecf 0x1f243b384cf0f89 0x46c0b1878e8ecf)) (q (w 0x2cdc075806700e2 0x1edc0b8816f05c2 0x327c46c87b30ece 0x1f140b587db0fa2) (w 0x10e44b7416f9922 0x32842b285691376 0x5bc3d585af031e 0x1f140b586490ab2))) (q (q (w 0xccc60c416b9922 0x31fc64a416f8c92 0x1f3464087d70b32 0x118c1dd416b82d6) (w 0x1dc08d47678b1a 0x176c301478f8202 0x1ece1ea8a188f57 0x5b40b880d70579)) (q (w 0x5c627c897a82db 0x1eba3dbc3210571 0x5ca0b5c16b02da 0x1944332416d8ca2) (w 0x1f0426987c882e7 0x19bc30c416b82d6 0x1f0632d8a5e8f5f 0xf4a3e2c1630759)))))) (q (q (q (q (q (w 0x10f42ec47c98082 0x1d761db875c887b 0x1d623abc3b70ead 0xedc2ab4759876e) (w 0x11062208830876f 0x30022abc6d31815 0x193464e47cd81ca 0x1f5e3268bde8fa3)) (q (w 0x243a22ac64508a9 0x192460c47db8cba 0x219633b88649063 0xe9246cc6771629) (w 0x16e43bc43a58da6 0x243e36f8a7a8ef3 0x2a6a22bc52108ad 0x194c5aa497b8cae))) (q (q (w 0x11f4208847a9377 0x163c313859288f7 0x163e36788d888fb 0x115a2c9c50116c1) (w 0x18bc2b0445788da 0x158634e869f168a 0x186246cc5ab1781 0xb5c37e8a198eb2)) (q (w 0x22c41ef83dd01da 0xb4c20484bb097a 0x12041e38a5f82d6 0x259a53dc4810936) (w 0x195c5984a9b8da2 0x2cc607087ea962b 0x2cde17b82f905b9 0x9144e5c9cb0af5)))) (q (q (q (w 0xf742bc4247848e 0x12fc026857e968b 0x1bf43ae83df0bba 0x184c22b840f0e86) (w 0x2b6c4554b5582d6 0x3a25b0c815105a 0x1492074c015001a 0x228c5e0c7410ec6)) (q (w 0xa941704bdf90c6 0x26dc24d4c0181da 0x9342f549b78a02 0x237422484009817) (w 0x8740c24c1987ae 0x10c21f808298ff 0x1104021443f894e 0x32061e8856b0883))) (q (q (w 0x6341638a8d0676 0x3246072864b00f6 0x104c20f83b90a2d 0x5e431b80fb0a2f) (w 0x192c62a818f059a 0x325619d8c9101ca 0x18dc28b8077127d 0x31540c782cd02f2)) (q (w 0xcec64880e50c96 0x1ad431c4517992a 0x17bc36646b58d72 0x39428b8bf68d73) (w 0x324607b87888a2f 0x325607d80f50f11 0x194c2ca85c3148d 0x129c21e8562948f))))) (q (q (q (q (w 0x4c00e801e887b 0x259a64ec7a50032 0xf1c4b44c9f8d9e 0x1a0c2e5849d0942) (w 0x934304468382d6 0x183c5ec4ca18486 0x32961b68a549947 0x180c30482230ef1)) (q (w 0x122e271848a994f 0xb7c16e804d01e5 0x19bc28f86ac9953 0x32b60af81469957) (w 0x2432461c8c30d5d 0x32be0b5851f0a42 0x1a62658c6d11629 0x18cc2574cb38baa))) (q (q (w 0x5ac52d4cb58c3e 0x20760b5881c94b7 0x1baa579c16b15e5 0x5ac00546eb82d6) (w 0x1bbe0b586ee8017 0x1bf24b4c16b12d1 0x5ac37946fd82d6 0x1be60b586f88de7)) (q (w 0x1cf239dc16b0e75 0x5ac39b473d82d6 0x1bde0b586f68e6f 0x812399c16b0e65) (w 0x5ac535420582d6 0x24360b5890c94d7 0x2c825b2c16b16c9 0x5ac4b54b2182d6)))) (q (q (q (w 0x317e0b58c5e92d7 0x3172378c16b0de1 0x5ac6344c5d82d6 0x5ae0b58c7698d3) (w 0x31de37c872f035d 0xbba65bc6f90e75 0x16bc2c64cb9917e 0x1c9265dc5590376)) (q (w 0x6b265ec1830df2 0x226265fc7370e56 0x1e22660c64d0c9e 0x222400e80130032) (w 0x331637e840e9987 0x29fe31a862314fd 0x26fa4a2c6311289 0x13cc09249bf82ee))) (q (q (w 0x4141764cc7818e 0x32f2664c6370c52 0x332e15c82bb0052 0x180a666c1950acd) (w 0x333e2f186ad0892 0x1484668c3d70975 0xf7c634875899a7 0x1bbc47e4cd587ba)) (q (w 0x81c108834091fb 0xd6e102835a99af 0xba44eb81b31319 0x141406b895c931b) (w 0x336e1e18cc499b3 0x268424d80d5019e 0x33761ef83d70902 0x21f20e9c65b03a5))))))))) (q (q (q (q (q (q (q (q (w 0x3ac28e852d1166 0x20a266fc1450296 0x135c4444ce186ca 0x33960dd859499c7) (w 0x2b3a673c1c50b29 0x1592567c5c10b8e 0x170420b85630f92 0x107466147c98b8a)) (q (w 0x32ea674c421082e 0x33b64148ceb8cb6 0x32ec0cd89651051 0x16bc3e4861b0b1a) (w 0xd1c2e285c3092a 0x11f41e0897299df 0xb74323819b0ac6 0x17142e085c3053a))) (q (q (w 0x196c573497388e2 0x170c4b9882915cf 0x33bc43785af0b8a 0x338c44e85a5068e) (w 0x108420e8293193a 0xe6c5674973882e 0x237443e4cef872a 0xf54537851d0986)) (q (w 0x17e450a855299e3 0x19a44588ad90a3a 0xf54200846b19e2 0xd1c2e285c30b2a) (w 0xa7450282de942b 0x20a41e98035007e 0x285430d865b0ad6 0x7740ed817d0336)))) (q (q (q (w 0xd1c2e285c1082e 0x32c1274a05892a 0x259407581d10236 0x3384033829d05be) (w 0xd1c1358ce9140a 0x1fdc1cd85a50732 0x2284671889d12e6 0x134c661497399de)) (q (w 0x108420e8417140b 0x25cc677c86f142b 0x196c252863892e7 0x17142e382a9124e) (w 0x287416f44a58c96 0x1fdc0be829b03ba 0x39428b82c70596 0x134c325839904d6))) (q (q (w 0x20442528829068e 0x22742d2839512e6 0x7ac49b44a599c6 0x162a49bc5c50b86) (w 0x17142e1858d00c6 0x70c52b859499e3 0xb2252bc5c50b86 0x1fdc0eb817d0c92)) (q (w 0x2044135819b03ca 0x192431c4cf38b2e 0x33cc2ca83ed07e2 0x170c2e3801519e2) (w 0x33ce40885c50842 0xb2c31c80c30e95 0x30e2e285c715e2 0x20441ca8cf30c92))))) (q (q (q (q (w 0x2a0a679c4a512e6 0x21f44508cf58902 0x186c32c869b0596 0xe6c2e085c719e6) (w 0x21bc4b98811072a 0x1d5c3ad4cf3894a 0x147c30c89b719ef 0x15bc42b85b70902)) (q (w 0x22c433486af08a6 0x2da41f6810c99f3 0x105c458851d19f2 0x4361a38421083a) (w 0x43467cc36d1149 0x18dc14d84a510de 0xe54311869b1142 0x18ac2e0839b0b8e))) (q (q (w 0x131c673410d99e6 0x384163811b126e 0xcc2e282130b86 0x1d2c1ca82a90c56) (w 0x204467982ad021a 0x1652019c39912e6 0x24dc0e283998776 0x1d2c01980e1058e)) (q (w 0x18ac15682a9021a 0x170c4b9881119e6 0xe542e2841d0426 0x4360708a988067) (w 0x772252c10505dd 0x16d42b144c780e2 0x1704324856b031e 0x1a6a4b9c0330b8a)))) (q (q (q (w 0x2a662e085c70c8a 0x134426683d312e5 0x4361ca810d082e 0x25ce0728cf510dd) (w 0x1abc673c57305b9 0xd1c67c86690c32 0x20a4165829b0902 0xcc4498973124e)) (q (w 0x2a64450810d10fa 0xb72679c3950736 0x145c3fb8cf98346 0x20a4679886f09a6) (w 0x25cc16589270536 0x2284086887d068e 0xcc44983951532 0x76a086c6490736))) (q (q (w 0xa7467c43958346 0x33861a38ce119e7 0x33e607b81010e95 0x20443fb8ce11125) (w 0x33ee26b8cc299c3 0x11c41b68aa11149 0x9ac6708293193a 0x224c210841d082e)) (q (w 0x22742cc810d0066 0xce019889319c6 0x20a2086cb8d1051 0x66c0d18aa185d6) (w 0x18241fc857e971b 0x330c36c88a50bba 0x76c210841d082e 0x9ac30d8623171a)))))) (q (q (q (q (q (w 0x33863fb859d0066 0x33f62b7865f0b69 0x159467e86631139 0x17142e081d702fa) (w 0x16d267ec7f70b3a 0x10467c4cff8cc6 0x17142e08cff0aca 0x68c41482e90ade)) (q (w 0x158a020c19b0fee 0x17142e0804119fe 0x9ac6708cfd0ade 0x170c60340418066) (w 0x18545c6857a99c3 0x20a432e82bb0536 0x177446589c716d2 0x13e406b8ce1114a))) (q (q (w 0x190419d86991022 0x108420e84170b8e 0x2e36188859d0b82 0x146621084170a31) (w 0x19a43048c5b0d59 0x146467088a50bba 0x5a41d38b8d1142 0x9ac437859d1112)) (q (w 0x84c10682970066 0x159228cc0410fee 0x191c2e285c10b6a 0x1b1432b810c971b) (w 0x4362ce85c30b8e 0x1a6462dc50d1985 0x108420e84170b8e 0x10f267ec6470b82)))) (q (q (q (w 0x147423585530b6a 0x8340b486ad0c12 0x228433486470b8a 0x22942ee8cfd1986) (w 0x14645c6817d021a 0x108420e841704d6 0x83414b856f0066 0x1043fb859d0426)) (q (w 0x10f62e6890c821b 0x15fa28cc1a31355 0x28d25c6c5dd0b3a 0x2e340cd82e901d6) (w 0x21f41ee8a631052 0x1fdc2ce803309a2 0x265a531c5dd021a 0x19343624b8d8902))) (q (q (w 0x1040868a63114a 0x10601985c30b8e 0x4361758bd505d9 0x21ba531c61b0ac9) (w 0x107420b80d718b6 0x14344374bd58842 0x1b242998cc298b7 0x170c210841d082e)) (q (w 0x33fe36c8cc299fb 0x105c210841d19fa 0x9ac5514cfd8066 0x108420e8293193a) (w 0x10467e88a5082e 0x33f61ee83fc8083 0xf4a680c6530d89 0x1924163856b007e))))) (q (q (q (q (w 0x340e2e285c1082e 0x159c2b1861b126d 0x2a6249bc5c50b82 0x3416450821314a2) (w 0x31862b28c610ac5 0x186c2e285c1041a 0x169444e4d078b1a 0x105c20e842119f6)) (q (w 0x162c0ef8a629a13 0x11c41fe83d508fa 0x17042e189370782 0x327402088930b8a) (w 0x105c210841d0526 0x3ac4f4886e926f 0x24de684893694c7 0x3ac08289e910f9))) (q (q (w 0x21bc1ea81c505da 0x188c323858b19e2 0x75c0be85650c36 0x1fdc2e082130336) (w 0x24dc68385c30b8a 0x17142e1826b1a12 0xad402088930066 0x1be42448618926f)) (q (w 0xc6c39e873b0eb2 0x74403782b9065a 0xb7c1a98cae993b 0x16dc24480b314be) (w 0x22c252fc66910ae 0x297c0b58c5d06a6 0xadc4a986870862 0x19a414e88570b6e)))) (q (q (q (w 0x341e3ab861894bf 0x297a685c4cf1111 0x5fc685887d08ae 0x297e0d0819d0302) (w 0x22843208bd50d31 0x271c2e085c714be 0x297e14e83110572 0x297c0ed8a1d05c1)) (q (w 0xe9c18889c70196 0x24dc2cb803304d6 0x133c6614a1d853a 0x30045eacb6914bf) (w 0x60402383530ada 0x76c17082dd02fe 0x108420e841703ae 0xa742cb88570b6e))) (q (q (w 0x22843348c9c9a17 0x215c2db8ce90dbe 0x6840ce8a1d053a 0x32c08d80ff10fa) (w 0x10468581d1049e 0xa5c0b1806704d6 0x84c10689370fee 0x32760688cee943b)) (q (w 0x12f4674c6a90c31 0x1d5c07f887d0912 0x3ac16f83530e6e 0x4740a44cef8b6e) (w 0x122425e80bd0a3a 0x105c64e8bd501da 0x33bc0198421083a 0x6742cb81dd02fe))))))) (q (q (q (q (q (q (w 0xa7413589371a16 0xf0c1ff4bd58082 0x138c24583e70eb6 0x1ac42f18619096a) (w 0xd4c5ae867105be 0x2c2b6875d0eaa 0x2f5437986f90dfa 0x28740ee817f0302)) (q (w 0x16dc1358d0b0342 0xa742cb804110ae 0x24dc3fb829702c6 0x1b121f3c213041a) (w 0x2294329848b99fe 0x105c2e185c707ce 0x224c0198421083a 0x31c441443e78082))) (q (q (w 0x122a1f3c03307ce 0x107420b85c30b8e 0x256c437448b8842 0x247a271c66909a6) (w 0x330a3aac74b19f2 0x107420b88a109c6 0x280a48fc8a50842 0x247c320856b007e)) (q (w 0xa5c0be806702c6 0x84c10681d703b6 0x1fdc2cb85c50b82 0x1d54135819b0916) (w 0x224c1f385830386 0x122e01989370082 0x2ee415d832f1141 0x342c08d88a50196)))) (q (q (q (w 0xa5c0b1829d0b86 0x20a40e2805f00ae 0xf9c0cd85830916 0x84c106826b0fee) (w 0x24dc02088930066 0x122e07684bc87cf 0xf9a2c1c6531771 0x10444989370b5e)) (q (w 0x1d5608083ba87cf 0x1d2a48fcaaf19f1 0x53a49bc0db01c2 0x256e00a806100ba) (w 0x5402f805b029d 0x46c06d81249407 0x5240a680970142 0x108420e82170426))) (q (q (w 0x3fc26181590066 0x204204bc41d0776 0x229204bc09707ce 0x14744ad40a19a02) (w 0xcc210821711ba 0x25c1f6887d07aa 0x24fa50ec0411126 0x1641f3881101ca)) (q (w 0x2874437809700c2 0xc4453b8a50812f 0x13e435088a0943b 0xb2c065849d1342) (w 0x229443e8481143a 0x186c31586530cb2 0x2ee62e082130b8e 0x165c0eb817d1a05))))) (q (q (q (q (w 0x162c0f287f704d6 0x21bc5dc85950336 0x170c0208893142a 0xf9c40880970b8a) (w 0xe7c50e80a0812f 0xcc10985c7012e 0x224c2e183e71022 0xce50a886f0082)) (q (w 0xa52020c3290715 0x25e0198213041a 0x190c34c40a18b5e 0x26021f3c5c10b8e) (w 0x2b9a4c0c5c50b82 0xb7250ac5c50b86 0xd1c0204a1d93c2 0x194c54d86cd1142))) (q (q (w 0x20fc13585c30b8e 0x522573c8890066 0x54407582c713de 0x30fc1c882e30622) (w 0x2b9c452837d069e 0x85c109819b03be 0xb4c04b826b0842 0x26020efc033107e)) (q (w 0x77c2c689ef8c36 0x77e04b85c50b86 0x20fc13583210715 0x194c3664ae78066) (w 0x171c1a3834f114a 0x2b9c4084bd58b86 0xcc41f8bd503be 0x20420efc0970b5e)))) (q (q (q (w 0x77c6764ae78642 0x245a0efc0970b86 0x20a432988a5069e 0x21f40508a150b1a) (w 0x17142e1806307da 0x147404b8033107e 0x229248bc3d503be 0x130c1dd496192c2)) (q (w 0x130e0ef841d122e 0x17142e1865b19c9 0x170c050847c922f 0x79461e89608143) (w 0x245c41480a10336 0xcc41f85c50b86 0x130c0ef851d012e 0x2e6c5cb890c8143))) (q (q (w 0x1834337842b0456 0x2ab43048b5d0c22 0x16dc2cc85dd1182 0x284449826b10ae) (w 0x30fc019883f069e 0x77e019883f04d6 0x130e460860d1689 0x224c2cc89618bba)) (q (w 0x197450ac87d0142 0x28d264ec1df1052 0x17742cc8ce587ba 0x31c2676c0a11126) (w 0x20a464e8cef868e 0x5f43db4c9d83be 0x204414e85650f6f 0x229432b882913de)))))) (q (q (q (q (q (w 0x17142e0861b193a 0x2a824f7c033107e 0x5f415c829b053a 0x21bc66c88a09543) (w 0x2a842b286470c82 0x1704190838b068e 0x20fc4f7826b0b8a 0x2e4c45249ef8066)) (q (w 0x260632489809543 0x2a825c9c4b905c5 0x170c2e38347069e 0x27bc4c088109543) (w 0x30fc32a88a493df 0xcc41f826b1542 0x20a408282e89543 0xe2c1a38aa1193b))) (q (q (w 0x2a86019883f04d6 0x170c2e3865513e9 0x33e6191838a93eb 0x27bc44e863d0f91) (w 0x27be4f7889d09aa 0xb2267fc0fd05dd 0x85c1068d038686 0x68c59989549a17)) (q (w 0x2f161ee8bc49a1b 0x343e1f280ef14e9 0x84c10689ef0529 0x73414a49ef8066) (w 0x34460198213041a 0x1a12689c7210e6d 0xf4a68ac66b09f6 0x1b3268bc41709a6)))) (q (q (q (w 0x15242a7811b027a 0x18ac68b803f0076 0x170c2e381651a16 0x1704324856b0da2) (w 0x298a09ec0330b8a 0xbaa531c11b09a6 0xaec414829b0cae 0xf7453180cb138e)) (q (w 0x5441a38aa110fa 0x204419183930716 0x22840f781eb027a 0x8343688299052a) (w 0xcc41f826b0426 0x22244f780a11126 0x20a432b86c4827b 0xc8c1c589c7068e))) (q (q (w 0x20fc13585c30b8e 0x345c2b54aa18066 0x17142e0864901c2 0x22841a08ace9a17) (w 0x32c68588111542 0xcc10b820d14c6 0x21f4050889307ba 0x7ac14c816513ea)) (q (w 0xcc109820d03de 0x286444813d13de 0x4f62e18347180d 0x5960d18b3305b9) (w 0x84c10680a10529 0xd3c64e40a18066 0x16cc04b41eb868e 0x77c44e409793de))))) (q (q (q (q (w 0x77e05088a5012e 0x27be30d862b0591 0xcc41f82a915cd 0x9ac0f5838b094a) (w 0x2844528033107e 0x77e0ef88290cba 0x146a0f5c0d111f9 0x77c50a49f5868e)) (q (w 0x2844528097113a 0x34345c98a1c942b 0x20a2550c1a3069e 0xd1c1a78ced0a36) (w 0x20fc04b889d142a 0x21f405088a50066 0x78c0e4409783be 0x7944fd40a180ae))) (q (q (w 0x77e04b85c50b82 0x1e0a0f1c6570d85 0x7944dc451b8e7a 0xe2c1a38584913b) (w 0x264445088290646 0x204430d86230c82 0x66c135898103be 0x25c0f28033107e)) (q (w 0x133c1ee887c8b0b 0x8342c282949373 0x1b322c2c0330426 0xe2c1a3813d0a92) (w 0x9ac2e185c70642 0x16144528033107e 0x34443fb81df0c36 0x1fdc0f289811022)))) (q (q (q (w 0xce44480971a22 0x1a1a04bc5e11219 0x68c55e41df8cd2 0x22b43098b4483cb) (w 0x26062a286988b0b 0xfca4fdc3110715 0x9fc1c5405d80ba 0x285618882ba87e7)) (q (w 0xf2a567c29f0571 0x2d72573c6fd0ea6 0x328c25d4b338696 0xa9430c4b93888e) (w 0x328e12481da993b 0x33b639b81a10de5 0x338636c836d19c1 0x342e33584dd0d09))) (q (q (w 0x3436336831b0d0d 0x1b4409e4d11921a 0xf9e28683e69a2f 0x1cda68cc42b0ba1) (w 0xc4434f4d1b8bca 0x347624e82bb09f2 0xe2a68fc21f1219 0x180a690c32704f6)) (q (w 0x78a691c6090446 0x78e2e185c70da2 0x15aa692c3650755 0x349e2e285c10c82) (w 0xe32694c4290c15 0x10a43014d2b868e 0xff2696c5cb0d0a 0x1cea697c449089a)))))))) (q (q (q (q (q (q (q (w 0x2b22698c3510696 0x66c564c8931372 0x34ce17882e90cb6 0x27ea69ac34701fa) (w 0x295c3fb80c304fe 0x66c56482a90376 0x30e07e82a905de 0x27ee2ee8a651181)) (q (w 0x30c32d88931372 0x295e69a86450187 0x20fa43ec4cf10f9 0x1b7c6824a5794ae) (w 0x232c62d4ac99142 0xc4409781330d42 0x17042e383910716 0x4940448cde98b7))) (q (q (w 0x134c06d893710de 0x56c2108217182e 0x1d2c14d8ae08843 0x3d407d82df126e) (w 0x1fdc3d2842101d6 0x191462d827f0506 0xdf4564883f1142 0xd3c3528213042e)) (q (w 0x20fc4508a571052 0x30a210c87d1592 0x3f469983470c92 0x6e449b8b5a8187) (w 0x30e061883e926f 0x32bc2e58d290d09 0x215c2db838b062e 0x19a435785e5135a)))) (q (q (q (w 0x1404269886e94af 0x1a1c3428317195e 0x26b42f28a570bf6 0x1abc41f88570b6e) (w 0x943794a578cd2 0x30040eb81db01de 0x26de24089b69593 0x20a41a78a57183d)) (q (w 0x21f4210883f0186 0xd9448f8d328187 0x32bc5ec491f8552 0x13fc2e585cd18be) (w 0xe8c18886890d0e 0x16dc1a3835306aa 0x59c334803310ae 0x21bc5dc859494af))) (q (q (w 0x170c0e284d30776 0x84e2e2841d0426 0x2ee408d80591769 0x170c269886f19ea) (w 0x162a02cc1670b8a 0x84c1dd859503ce 0x10742e180591772 0x21bc08d84b10b8a)) (q (w 0x1660b3897309a6 0x3b4109c3c70df9 0x2a541ff80ef176b 0x103c02c889307ba) (w 0x19c4378481136e 0x215c2db811b09a6 0x1664b9882902ce 0xb7c3a5829b1449))))) (q (q (q (q (w 0x16407580f501f6 0x1abc229851f12e6 0x20a43348a571162 0x21f421080c3123e) (w 0xf401f8d2680b3 0x134c1e98d26807b 0x8340e68199082e 0x66c55488c08187)) (q (w 0x26e45a2857f0c1a 0xf450d41998bba 0x1fdc13f80c303b6 0x196c2ca89170336) (w 0x170c1dd81991126 0x12c402c85c5083a 0x16bc678403d907e 0x30c44987f70cb6))) (q (q (w 0xf400680590332 0xf644488a101fa 0x21ba061c4711941 0x204414e84d317e2) (w 0xf4414888900b2 0x21f4444883f02b6 0x13fc207403d9112 0x32bc39e86ad0bc6)) (q (w 0x16dc1c583510696 0x32ba0ccc66910ae 0x17ec35686af0696 0x16dc4d6819904e6) (w 0x1a1c4a9843110ae 0x16440883230cd2 0x21f4444883f007a 0x113c207403d9112)))) (q (q (q (w 0x59c0198d248333 0x120468e44178dbe 0x35c43e829d0b82 0xf9c43784171052) (w 0xf9e02c88110dbe 0x228402c84e31021 0xf6444803d07ce 0x166174819b0afd)) (q (w 0x191436889811535 0xf9e2e085c30b8e 0x1fdc0cd80671351 0x15442a58a6e882f) (w 0x46c49b84168843 0x105e32b82a905de 0xeec44982e7148d 0x3ac0808a95192e))) (q (q (w 0x22844b98421082e 0x171c106865707ce 0x107410b87d50b86 0x120425888a50b8a) (w 0x1fda173c4d310de 0x32c07587a5182e 0x232c54a815304fe 0x13e4449838d0716)) (q (w 0x2a6434c86530622 0x19143688d1707ce 0x120441f85c10b8e 0x1f221f3c4d310de) (w 0x105e67185b50c92 0x9fc20b8bd50081 0x20fc41484d30a92 0xf740b244178fee)))))) (q (q (q (q (q (w 0x14cc36186531126 0x20a42e185c7027a 0xf9c45087f7082e 0x1ec62a874a827b) (w 0x268c523441780ee 0x22cc449851d17aa 0x298c07583d51372 0x56c09e84170236)) (q (w 0x20a41f388a112e6 0x834269886f05ce 0x22942e282170faa 0x4f601e8889107e) (w 0x4f4106c6d91225 0xf445288890066 0x78c2a2840a8067 0x4f636885c10b8e))) (q (q (w 0x21bc09e8bf91051 0x228209ec83f09a6 0xf4452813d15a6 0x21bc24080331022) (w 0x2224670888909a6 0x222443e803d114a 0x18342bd40339a12 0x4f62ee8a43007b)) (q (w 0x2e420f1c131138d 0xd2448642178196 0xf9e25884d885cf 0x332a205c0ef0de5) (w 0xb7c13d80ef01da 0x303439b44178716 0x10860d58d0e883b 0xe2c4b281cf0571)))) (q (q (q (w 0x32a4005870e89c7 0x154601a83d28a97 0x126a2dbc3c70941 0x18dc26445c187ee) (w 0x17160ac83a28b87 0x1bca2e3c6410ac9 0x13f43a046c381b2 0x1e965af81d68e97)) (q (w 0x1f2622984490c11 0xe2a3eac5331961 0x12fa3fbc391025e 0x3bc37e4811889a) (w 0xf9425f482981da 0x76c02389e8907f 0x186242bc1a507ca 0x113c533486f89c2))) (q (q (w 0x2226329896690fb 0x20ba449c4fb16c5 0x2c1c46d8899154a 0x20643ea88449143) (w 0xcec45048a59072 0xbc2450c645114a 0x247e32d891786ca 0x7640ee82430361)) (q (w 0x25ce29088a4926f 0x148425f80eb1141 0x1440ec48a1889a 0x6140fe82a69303) (w 0x22ac15489409347 0x7ec0d849a9905a 0x24dc63f818503b6 0x286e19d8b1e9373))))) (q (q (q (q (w 0x1ce252bcad71059 0x1862531c83d12e6 0x1c944dc4a6f8cea 0x2a6637786f90e52) (w 0x20ba554c3c3081d 0x76a58fc82d11ce 0x1b225afc1d918fe 0xa0c30547ab8f56)) (q (w 0x196c32b889896c7 0x1f5440b4bb985de 0x1ffc40a8bd59016 0x2d1c227890c97b3) (w 0xa9a606c3b314ce 0x26dc20742a78df2 0x316e28f85210cd2 0x1ac435984e10331))) (q (q (w 0x30320ccc6f91a62 0x303653388b104a2 0x27aa4f3c25113cd 0x32c632985ef06f6) (w 0x337e4118adb111d 0x26e2670c2a30e75 0x1ce43ad871d0e56 0x186416c8b5e99c7)) (q (w 0x1c7439889b899e3 0x208a682c3b70eb2 0x13846714d0995b6 0x2a6405c8d050c32) (w 0x1c942708cf099c7 0x1bf437c840f0eb2 0xfdc1ee8ce301da 0x10b4002848107ae)))) (q (q (q (w 0x1bec07844e1809e 0x22cc1e384e099c7 0x75a270c4810976 0xf5c6624cf1830a) (w 0x138424f4d17878e 0x180a270c481093a 0x115268ec2790ba2 0xbbc44788ab0c4a)) (q (w 0x2c7e58f82a91572 0x2c7c40b809b0ffd 0xcec36f83ac963f 0x349410688aa9a4b) (w 0x239c447420d82ce 0x2bea693c20d111a 0x19ec1854afb84fe 0x1b7c69282c9074e))) (q (q (w 0x227c22ac33b08aa 0x2bec41e81671482 0x203c30c86490536 0x13842df85bd110e) (w 0xcc240849d09f2 0x66637e819889c3 0x34a61f1819f1219 0x34ce223844f1639)) (q (w 0x2ef269ac36705d9 0x164269bc13d1556 0x2d641764d398386 0x8625acc6250cce) (w 0xbbc1ae836302ee 0x331269dc03305da 0x34f606a84fd0a06 0x77416d8c0f0805))))))) (q (q (q (q (q (q (w 0x1264011802903b2 0x34743044c0f9166 0x34f43bd8447089e 0x1460786fd0a06) (w 0x120425d804f0166 0x13843408b471166 0x2d4e0118b52981f 0x77268ec0d511f9)) (q (w 0x34f269fc0230052 0x141a786b3089e 0x120425d804f0166 0x20ea6a0cb471166) (w 0x261c69e865b07c6 0x20f406580051032 0x303c01986450f72 0x13c27080b301d6))) (q (q (w 0x303e45984810976 0x303e60785051085 0x2cc69f8ce316c9 0x3504671c8fd009e) (w 0x146078b471696 0x12ec02784e10166 0x34f2607c8b30902 0x1441e8d4387ae)) (q (w 0x120425d804f0166 0x1468e4d459166 0x120425d804f0166 0x16f430c4d1d9166) (w 0xf8c3ac4d478b7e 0x19d46a386191a7a 0x12041c4834905ae 0x141427e81370262)))) (q (q (q (w 0x2cc06a86f90dfa 0x351468e827f009e 0x22cc2708005181e 0x291a1c4c4810976) (w 0x192449346758ab2 0x1a846998d3c981f 0xb2c14d86311a8e 0x32c00286450676)) (q (w 0x34ce24084bb09f2 0x1414699889f1a85 0xe2405984bb009e 0x138400284811166) (w 0x13c47e4389856a 0x35260028d338976 0x352e24085c10975 0xf0c30c866f1a2d))) (q (q (w 0x7640d182d90eb2 0x1c9437e849b18fe 0x120425d804f0df2 0x31fe6a5883d1166) (w 0xe2424d80b31a2d 0x120425d804f000a 0x20f415a84e11166 0x76c16d893b0786)) (q (w 0x146a48d4b18fe 0x2cc1c4849b0056 0x120415a84e11166 0xd3c5b287f698ff) (w 0x352463f8b471696 0x126c01580b30df2 0x12ec02780050712 0xad427088b30902))))) (q (q (q (q (w 0xcc4128873698ff 0x29dc53388b1063a 0x22cc2408d329a93 0x2e041684d33800a) (w 0x191441181670dbe 0x1cda6a5cb3f0676 0x59c692426f84de 0x22126a7c4d91a9b)) (q (w 0x68c2ca811b02ce 0x75c12d825500ce 0x8b4145829703ba 0x18d41558d4f04d6) (w 0xb1c165817d0c56 0x191419d8d4b1702 0x32c25884950cbe 0x22cc07582b509c2))) (q (q (w 0x31fc24084bb07aa 0x35244464d518066 0x345c16d893a9a93 0x1be439283c316be) (w 0x22cc24084bb009e 0x16e44c7889e9aa7 0x46c0338d529aab 0x22cc07581671aaf)) (q (w 0x35246aa84810936 0x31fc6a88d331aaa 0x12ec015804f0de6 0x120445980b30936) (w 0xad427080cb000a 0xc7c15f43898712 0xe044f04c7f82fe 0xb415e82bf03ba)))) (q (q (q (w 0x3640f54381804e 0x6626a4c00503d7 0x127c63f842d0702 0x13c0028ce28333) (w 0x355a1c0cb4b0166 0x350424d815b0056 0x200406580b30702 0x14270880f1016)) (q (w 0x120425d80eb0712 0x87c15f43819166 0x88c0ee4b4b82fe 0x350600288fc99c7) (w 0xdd45b74d51809e 0x15642b585d50f3a 0x206432083dd1076 0x2fc401983c10f72))) (q (q (w 0x34cc15082bd02fa 0x127c45984bb01d6 0xd4c49d4b6f8902 0x93c0bf856d1a2e) (w 0x12ec027829d01da 0x127424f842d1166 0x145b7893b8902 0x290c49b4b6f968e)) (q (w 0x87c12187370e56 0x7740ec8611053e 0x93c6aac2bd057e 0x127c5b78181004e) (w 0x22cc24084bb009e 0x33543d74b6f968e 0x34424083c31a2e 0x2dbc06b83808f5f)))))) (q (q (q (q (q (w 0xac54c4b6f8702 0x355c69e849a9aaf 0x46c03383d707ba 0x12ec02780eb000a) (w 0x2cc065880f0902 0xfdc6a94d599166 0x1401584810976 0x356445980b3101e)) (q (w 0x2dbc270837f1262 0x146a14d538712 0x203c24084bb009e 0x354c24d88b30166) (w 0x350e1c4848109c2 0x93c49dc1811275 0x35661b283a69aa7 0x1ac43ab82f70e6d))) (q (q (w 0x1a7433386191452 0x5fc18883dd0c82 0x34cc15082bd0576 0x127427c86df0976) (w 0x3552514cb470902 0x2d1c5148181004e 0x127c45984bb009e 0x351c49d4a298902)) (q (w 0x1204514829d049e 0x36447e493b800a 0xd4c5a44a29809e 0xa740bf856c9693) (w 0x2dbc06b893a9aab 0x17542b5493b9a86 0xf7444285590f3a 0x22cc075817d06ca)))) (q (q (q (w 0x120424f83c10976 0x356e01986411046 0xfdc0ec8aab13c1 0x3ac4118d5b057a) (w 0x120424f88b30976 0x35c44380051aa6 0x24ee5b78d431276 0x7641ee80291531)) (q (w 0x46c17480670336 0x27860b380cb0ffe 0x15c45a986fd0eb1 0x278416d82d70c32) (w 0x19a44588a67068e 0x202c40a80b30702 0x3ac1c4800509c2 0x22cc24084bb009e))) (q (q (w 0x2fc442143819276 0x13ec18d8c0c8713 0xa8415d838913c3 0x12ec0c0817f1a66) (w 0x120424e849f085a 0x13ec1968c0c8713 0xa8414f81991086 0x2d1c1c482bd057e)) (q (w 0x22cc25d804f000a 0x120424e849f085a 0x66c1fb81da8333 0xd941d182e904d6) (w 0x27841bf882d11aa 0x3ac15082bb0622 0x127c21684bb1166 0x6660cc8481093a))))) (q (q (q (q (w 0xe262dd8a67113d 0x1cac49b84fd1a51 0xa7c1218b4b0e6e 0x9c15e81d903ba) (w 0x22cc25d804f0302 0x120424e849f085a 0xaf40bf81988487 0x141218d330542)) (q (w 0x13c00281eb0712 0x66645984810976 0x354a0f5c08900c9 0xe041c4819901ae) (w 0x1cf20ccc0051276 0xbdc358424384f2 0x60447e43818ce2 0x195c69a4389800a))) (q (q (w 0x278627e8d169277 0x127424f842d000a 0x22cc24084bb009e 0xf5c1ee8cf69533) (w 0x29ba5a3c6191557 0x29be1eb8aab0e86 0x29ba5b7c75d0c31 0xaec56984fd0632)) (q (w 0x10b40028a990542 0x120425d849d093e 0x34d457d883c94df 0x228c6a386570536) (w 0x22cc0758a6f104e 0x29be0cc848109c2 0x1ee254cc65705e5 0x195c4f58baf06ce)))) (q (q (q (w 0x9c439b49eb8066 0x10c42e84c0d84f2 0x140427d875a9a53 0x9be13b826e9a67) (w 0x2b3a13bc64111c9 0xfdc6ab48e58636 0x2a741654acf87ba 0x2cc5144d438552)) (q (w 0x354e25d80051453 0x29ba6abc0b31a81 0x1cc40d84a6f9a3a 0x6c61eb83dd081e) (w 0x10b468b875d10dd 0xa746a3849d093e 0x25aa437c3dd0902 0x1a5c2b5496b8346))) (q (q (w 0x60412746978c82 0x1be44374d5b81b2 0x3b407780d71ab6 0x357e554849a9abb) (w 0x34f26aec0051ab9 0xfdc16c849b1a8e 0x20f26b0c1dd03ae 0x836443880f041a)) (q (w 0x22326b1c6531949 0x3596447880b11ce 0x20e44058d4f1119 0x55408f813a9a9f) (w 0xb6c16c838b0c32 0xfdc1fa8b5f013e 0x7fc0438d3d0936 0x614112822703f6)))))))))) (q (q (w 0x1c6c38a87091ac2 0x1437c87250de6 0xf743ae827f010f 0x13841eb80050df2) (w 0x3b407784bb1aba 0x27e2408a6f1166 0x87c11081550275 0x47c339873704de)) (q (w 0x2d7c0ce82d90c32 0x126c1fb83c31a2e 0x9ac04f820d1a7a 0xf5c1ee875d010e) (w 0x120425d8d5d09c2 0x1bcc38d87150332 0x1407686f90e4a 0x21e53788b301de))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(4,1148555359906676919),(5,1805979735667294212),(9,1053962173398220933),(12,1053962173398220935),(14,1053962173398220947),(15,657604719426961424),(23,792726454290980997),(24,9187271275161513533573),(25,235),(30,554003234286264358),(32,68723839320112),(44,57430728615626287719702598),(46,126457663250575),(67,3407751859117066795027376753680388),(75,2251609940426824538008949281472556),(77,1148524020133838998),(80,1035925232752582793),(97,57177759080465),(98,100067639189659),(116,116560313360519),(134,74357424264358147099312296),(158,572014334193680422),(161,9445786914167115235473),(167,67103426624814250410000526),(174,70729281746455554384216209),(178,3837386676580274069545),(181,144294180267714720978730915843553859092484),(182,1153058410180567209),(183,106115422920873),(184,121509256011858),(185,1153058410180968631),(193,1315075283132653572),(194,1315079681447600132),(204,415986241059241028724246356009),(214,10846928735012546469894),(215,10847144907794660253702),(216,17614096576439003012277370320161398790),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(233,1040432131183288470),(239,69827377856572),(241,418867754385711137),(242,572013783363805225),(245,7305658333200229924999),(258,1806001728584532012),(265,15089819496200320204806),(267,81917978779698),(284,9445872497403912102053),(289,15089914065744040411177),(291,3837386668333064380454),(293,30239925592079),(295,30240126828564),(315,1153061709319733436),(325,8633945523490613641361),(328,9335151509363249086643),(339,163425616602537183589726994436),(345,837769598330101906),(355,103366241058964),(360,77380587377131808972079252),(371,17614096554156082120668585983660638252),(372,104465886920854),(376,1107989974220185750),(382,968378385771675798),(387,67103426629303556386209934),(389,1053947328648847525),(390,9076897086833086128283),(398,8389361723),(418,138551150149807),(429,38085074311363111413989420),(432,9408893426020367302818),(440,75264709141079201391853694),(448,69825297096763),(452,16322454104337234301960198),(458,3837386668332997222408),(460,609138438938087858917432672390),(466,631425893227580086235621040293),(471,117110136520868),(475,26106183779),(476,887298196832829572),(477,117661570228358),(478,950348591616016516),(479,124804368744580),(485,1459212463857246212),(489,116561924366468),(499,136354475966551),(503,126458200178887),(504,981902380739747986),(505,35738289143849),(516,1491011),(517,119989097627488584571437060),(519,15053020595190753755202),(521,923326993851793540),(523,1764733063250213232328779388829736),(524,932334193106534532),(526,32038674249289998237212676),(527,986377388634980484),(528,468430991934283783),(529,119860593524899),(542,2535571103424878000936832075251758),(543,547233879010451193577465774213),(544,76171071275208273185276037),(552,38387453479846891496267846),(554,5132053815193506356019814408274080),(555,8523538511),(573,15034097808),(574,1071984270166769830),(581,423386199232012307),(585,139654017433774),(594,1108003718115508390),(598,604181540181999570305777287332),(609,4685968447862754435134),(611,468400752277356561),(624,31435539689726116253474836),(625,19647332235249081842548777),(628,7084351447509968093238),(632,628941247698974383220416757902),(634,139105066508434),(650,138553499295956),(651,1008923427472842921),(652,463901001746030614),(653,1652879341253935148),(677,212945636320753039272520499204),(680,116561924366473),(683,140204712665261),(688,633901773675207343042540773524),(691,129757942939812),(694,172881056005563541084852520398541734068228),(704,131407277514886),(705,9408979019154983493822),(706,495453140528382039),(707,68727664713788),(711,9408979025203169960124),(713,68725181653069),(731,50583239294981),(736,414377900465774601),(737,9076798001593164652694),(738,106115624304816),(739,1139540463667921060),(744,1639378441399271468),(747,9003029034199143522468),(748,138554371571884),(757,13503584176538181550126),(762,131407076245678),(763,1121499673590669476),(826,77077544288009656045191330),(833,2535571103424693533490597085741062),(843,9335070436322008604836),(847,1153060608667254972),(849,3837386676579804168214),(858,77682892848727232232439986),(859,636378258290582980741996101810),(860,77078245480481981489201327),(865,119989023840511190087385094),(868,1153061708313116862),(869,631423777164660390964994629766),(880,77681785814336549386158140),(885,1751936540138848260),(886,73753035303646262333161492),(887,1769950938648330244),(888,230282539526695494737429979142),(889,1787965337157812228),(890,1121526065158439108),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(898,74355948493288903081893908),(902,3252503),(904,139104663568468),(905,3350807),(911,3219749),(912,3252517),(913,3285285),(915,3350821),(917,3252519),(918,3285287),(920,3350823),(921,1769972931565568044),(922,14757656497436332810258),(923,1783483730447679532),(924,14352044320389790793794),(925,1819512527466643500),(926,1842030525603495980),(928,14499618272979467206722),(929,14942340130748496445506),(933,118780872905762442664575042),(935,3252549),(936,3318085),(938,963883583311110295),(939,26643054691),(940,27381252195),(941,14610298737421724516418),(942,27112816739),(943,14757962780698666025018),(944,3318111),(947,609136625549358436973200851078),(948,756685010740740136),(950,954843394345042004),(951,864771401797632064),(952,1134987379439861884),(953,1143994578694602878),(956,37480722203628425615786028),(959,963850593599782998),(962,819735405523927094),(963,1035908187637710950),(964,123155101302916),(965,810728206269186100),(966,1121499673590669445),(967,824251651279978631),(968,1153060604975915181),(973,99517749035156),(974,8634116662475879710870),(978,4989943235028163332652132758528036),(981,77380661294717437182017616),(983,172881056431560996360063363657586268348422),(985,109411541114962),(987,90714071801906),(989,4563738641),(991,77078356106882334879662240),(992,1071984270166646959),(994,1153027620096835729),(996,57180980633648),(998,99515802632276),(1000,1148554809747972277),(1002,140204712927415),(1003,9408965514402811355326),(1005,968374537145360519),(1007,9335178535360133824573),(1013,864791743903596608),(1019,35738289045525),(1026,73752813807609391681863740),(1032,427889798859579414),(1037,35738154827793),(1038,2150098844208105591415721020260358),(1044,15089828501749569347588),(1048,103366643851433),(1049,1117012568181407864),(1055,463918595878076423),(1060,887309742778802308),(1062,1116993323036344440),(1064,8560329705973257527462),(1065,100617461989524),(1066,8560329705973257527465),(1067,31435871731119442756968455),(1068,9408893443614701092999),(1070,1116972980930379896),(1072,77380587633871627382128813),(1074,1148555906575147156),(1079,67127778567245036823999891203288088582),(1086,572025878461669447),(1092,9445881522748464619742),(1097,68725584339004),(1102,1062957276078612647),(1104,42041297944975893183057231491761700918),(1106,1139516267297243190),(1110,56631157776466),(1111,1035927977974374454),(1112,69827377741886),(1113,51682885672982),(1114,563009333223923780),(1115,572008835561537558),(1116,56631157776406),(1117,58337681405923517195878537),(1118,113260906021007),(1119,1071984270166614182),(1120,69827176489022),(1121,572017629976780822),(1122,51682885394454),(1123,34088551882774),(1124,9445881522748330311893),(1125,50583374045204),(1126,10134519894),(1127,119859049816219),(1128,141304224751680),(1129,141303955292224),(1130,138549270642752),(1131,1053948428495978658),(1132,126455112474729),(1133,9408979022452780179644),(1134,51682885673030),(1135,12950091770787864870978),(1136,1148524018187550862),(1137,11274977320),(1138,68723436593188),(1139,1148557007965921461),(1140,9408979012007419617453),(1141,544996034964226096),(1142,140200014823574),(1143,140200014921878),(1144,572017632124526614),(1145,9445872513898734166197),(1146,9445881522748867313852),(1147,572024229194113079),(1148,9408979022453115945148),(1149,9334908288592877338778),(1150,2435213424755130548228),(1151,1112523260997050516),(1152,8633945523490613698722),(1153,9335178535359059820653),(1154,136905640345652),(1155,1116974629257904180),(1156,139104663273524),(1157,1143996227424780340),(1158,262470492037476332793191841836),(1159,76473192180267822683013265),(1160,1098995419684708499),(1161,140754602696880),(1162,1148522370866495638),(1163,1107991623487627414),(1164,855784545856962695),(1165,106115154387079),(1166,1148541612990840974),(1167,1040437629077069974),(1168,59848580340445931772117127),(1169,5192923329947815094563755007525026),(1170,105007722922016),(1171,1098981675453816980),(1172,139654017376430),(1173,855784546259771542),(1174,9408893424920318804130),(1175,1148557009912496360),(1176,98966851551284),(1177,116559037759552),(1178,127554691555464),(1179,727940178934492589958258294790),(1180,9408852891972372971662),(1181,1148524020133937302),(1182,9335052421375286984858),(1183,106112939622536),(1184,1148518522240155798),(1185,46733808001044),(1186,1153060608667254963),(1187,8560158544446727987336),(1188,968374537145335958),(1189,14429905059),(1190,1143997327339405366),(1191,571992890495254550),(1192,88515048603696),(1193,69827377725500),(1194,571992890495352870),(1195,869298093920936096),(1196,32989040255012),(1197,8191336262859966857351),(1198,563000534983155732),(1199,45633759518740),(1200,572014334193623102),(1201,35737685065760),(1202,34088551882790),(1203,9445881522749001547998),(1204,262468981064678267941168398340),(1205,144296838723723621971026709772673411497988),(1206,76171329700799479589470404),(1207,9298226493818341236872),(1208,9335106447525834768546),(1209,76471642068239398426116150),(1210,105007051849766),(1211,91812912316438),(1212,1121496924677243028),(1213,633902377769191259588846256290),(1214,1139538264241840292),(1215,1098977826827305021),(1216,3837242545447534395399),(1217,628940642424331266672850813070),(1218,130306959974522),(1219,609140252437304072374580330644),(1220,75566866777478066511241399),(1221,1107991623487602838),(1222,631420149206578397316054794390),(1223,69827377856604),(1224,571992890495377446),(1225,122601385640006),(1226,76473634987712128990462130),(1227,50583239802933),(1228,1099005867595169861),(1229,69822679752751),(1230,35738154770464),(1231,17181909223),(1232,68725315903508),(1233,1000343805319901705229530447876),(1234,562985691106377760),(1235,1148555905367113890),(1236,76169005104756330836492342),(1237,30240126844950),(1238,68727664549933),(1239,4686036011750017957937),(1240,1153058410315186357),(1241,414377898519330836),(1242,73753035303646265017598037),(1243,563017029469773901),(1244,48855051566222282389220541967431155716),(1245,5172638446277990141194655717916862),(1246,1098981675453816996),(1247,8634116660276118233255),(1248,58337607564899076342235246),(1249,1098981675453817005),(1250,67623992074260),(1251,32989040254996),(1252,562985691240636436),(1253,4058752127206357917734),(1254,8633945525140149616802),(1255,68725651431484),(1256,563000536661000252),(1257,9003056067342383816868),(1258,68725181440053),(1259,77077654900915705845399702),(1260,1098977826827509908),(1261,5132068673496624371011913529073826),(1262,1139538264241578148),(1263,9408965512754617868478),(1264,17614157423670534234872742060469927942),(1265,1148553160883396798),(1266,14462535618802949210158),(1267,18445188599786478742658568088633950262),(1268,47834460635158),(1269,77380661434355418943291456),(1270,1067458677488173236),(1271,135802303979684),(1272,1044959372659425413),(1273,57177356419089),(1274,100616454529047),(1275,98410317651988),(1276,83016819294246),(1277,572014334193483838),(1278,68723168157716),(1279,75566940623001156706558099),(1280,1148553160883421371),(1281,8191336257911895941255),(1282,119861063303372),(1283,62871669684270893737582734),(1284,7637848367305944383630),(1285,46733271146546),(1286,68725181423666),(1287,75323526479942),(1288,81919790981202),(1289,73753035303663852841246740),(1290,103907406004244),(1291,68727664451629),(1292,1837535725022232626),(1293,9334921796642577711264),(1294,572008833883758630),(1295,1121500773102297238),(1296,292768064666337297),(1297,76171329511625752231428244),(1298,99517748904069),(1299,138551351550127),(1300,25692293401736602496196629),(1301,17047691390),(1302,1099005867595505828),(1303,130299510718512),(1304,66527701630993),(1305,68725315903541),(1306,4058752127208035762198),(1307,633896029395861152452834492561),(1308,633901773896676369313228562610),(1309,633902377769060657947357741201),(1310,46734747664437),(1311,57179302404104),(1312,68725181661204),(1313,69827176489054),(1314,136904701427878),(1315,631419243840446821342454792354),(1316,77380070868302693309612176),(1317,5172593872878760172897590335242388),(1318,9372062950879570657340),(1319,1035926876180766772),(1320,869298644079460476),(1321,140754200461543),(1322,9445881521099733999806),(1323,9298028299147228971062),(1324,136901949841586),(1325,314470321470415540720478142508),(1326,468430991665971238),(1327,119861197521100),(1328,4058752127206894788649),(1329,64638843220068948587172538186042179638),(1330,554003234286264390),(1331,69827377872990),(1332,57179168186376),(1333,14647138180723541983236),(1334,77380329122715877623849120),(1335,415984427043277268429660667945),(1336,9445786914167584997521),(1337,1040435979809603759),(1338,3837386685926659637270),(1339,69827377668156),(1340,4990022472863264745527480802885670),(1341,314474553411778489919564587063),(1342,1148524020133937318),(1343,107764153352301),(1344,1035944471051493460),(1345,81922005573714),(1346,9076843046387410083975),(1347,69827377815646),(1348,614092617205154558101236809894),(1349,124807187701924),(1350,124806717800596),(1351,130303671771268),(1352,468418346275381265),(1353,1040432131183132807),(1354,56630687973398),(1355,495453140528324646),(1356,9408695262138332397718),(1357,9408979023553500029150),(1358,633902378470221580884208165026),(1359,1107986125795221654),(1360,38387232159450402621153321),(1361,69825900970001),(1362,1040435979809628310),(1363,411041433000469680566739591250),(1364,123314344715806503187554370),(1365,32040187080486067940941890),(1366,572016533284118576),(1367,12148162693),(1368,1035933473250533440),(1369,999899734335553686),(1370,9445602261084432236694),(1371,77077654900917355112841366),(1372,1148524020133961878),(1373,468430991934390280),(1374,69825901289510),(1375,1134986279256465449),(1376,954842291477291049),(1377,6494006103054195196039),(1378,77379886544978794094362786),(1379,1121500773102297223),(1380,8052374130474456311964522525278231),(1381,633902378396380561943999946914),(1382,9335106449725394895010),(1383,141571921433786499294840154382651080458246),(1384,130306154496048),(1385,68725181661237),(1386,35738288914449),(1387,106115154362518),(1388,69827377872958),(1389,17114259637),(1390,1130537662727880868),(1391,633902378211967181993612247202),(1392,9002826357370692731013),(1393,9334876759545986842757),(1394,824251100920053800),(1395,25390246427791075900964868),(1396,9445602261084499468448),(1397,9003002017000365129797),(1398,103908211294240),(1399,7047444454062500708488),(1400,1098981675319574661),(1401,2150190453584585897409895756611588),(1402,9445881522749001416894),(1403,752191854459879465),(1404,9445881521099733065823),(1405,58830851940393),(1406,490949539357368390),(1407,9150454357554480742416),(1408,34088551628819),(1409,118210453495989),(1410,140204712845505),(1411,106115690905654),(1412,45633893752854),(1413,743169262042349609),(1414,9445872510600199241915),(1415,8191210140627239051399),(1416,108313439215748),(1417,3837386691973973729321),(1418,1153061709319749815),(1419,981897982156210240),(1420,247725470047715335),(1421,9408979023552426025150),(1422,130299510718544),(1423,544751954081358368506525433908),(1424,38085074315869460290191404),(1425,8389484636),(1426,549493036112371767),(1427,68725651284027),(1428,9408965508355497582782),(1429,69827176046639),(1430,6174711875),(1431,8523702334),(1432,7084373982552213594176),(1433,69826370871355),(1434,30239858483222),(1435,33539064520742),(1436,563000535318634528),(1437,468430992672219143),(1438,468430992672809039),(1439,1139516820879220884),(1440,1135029716073300092),(1441,1139516820879220900),(1442,495453140528414807),(1443,2474716442137873336474780815605810),(1444,69825297080375),(1445,238717721305751572),(1446,8117382613242311696448),(1447,134702322122836),(1448,9445872513900345000045),(1449,468396903785209861),(1450,21103644626024978965613222962850316292),(1451,968378385771700374),(1452,9261089781600605954142),(1453,100617462030484),(1454,69826370846779),(1455,88255421988844984502124548),(1456,1134976383651856436),(1457,486445939729899537),(1458,14905446628855839596585),(1459,571992890025566240),(1460,981902380337037398),(1461,9408947493957323702462),(1462,36875705900513246224818197),(1463,1819521326512750642),(1464,1153061708313116865),(1465,3837386668332527419400),(1466,9445602264933595480209),(1467,68727664771137),(1468,140202162446514),(1469,6493974569610130817159),(1470,906210193905181372407999758382),(1471,77078245480477032680317118),(1472,134153036538019),(1473,1130537659036631188),(1474,9076798001593969074199),(1475,4501446951832817950743),(1476,9445687834975312445456),(1477,609136625549358428175966994566),(1478,50583374045237),(1479,77380661420849021262217422),(1480,35737685082132),(1481,572008835561693263),(1482,463904850171019311),(1483,463906499438460975),(1484,463901001544548359),(1485,468430992672694351),(1486,1098977826827304997),(1487,423386197419933718),(1488,9076653868811560542377),(1489,42374132388109497791028127430919815206),(1490,9408961004756541432034),(1491,563017030878896181),(1492,104465885880343),(1493,633902378359595182179011248302),(1494,76472859994752709356159124),(1495,633902378470239620021729198242),(1496,5192923322692747399739050514710672),(1497,1035920279111000104),(1498,1012661249408274960244520706054),(1499,9445872513900344737965),(1500,6752310062980900307046),(1501,1099002564899086405),(1502,69825901346878),(1503,1076457629264707728),(1504,38085074455495893286748226),(1505,9113515823514512384134),(1506,468430992404308006),(1507,103366241132692),(1508,1153058410180968679),(1509,626471412470925673997553410196),(1510,77380587633871627113431205),(1511,136901480038575),(1512,1099008067021627556),(1513,720658413684662405),(1514,1139511323119304756),(1515,104465886789671),(1516,810717210481180724),(1517,1148557009912316094),(1518,77077138437119287250354216),(1519,9371513495230343659596),(1520,9445881505702812721327),(1521,8191210153272293900423),(1522,69827377668149),(1523,52232909922324),(1524,1153061705090981983),(1525,1135037411111706810),(1526,463901001544704022),(1527,549493036112338997),(1528,46733606690866),(1529,77380661294717441678770326),(1530,1153060609606779068),(1531,103366241099924),(1532,46733606707253),(1533,99517144924307),(1534,981901280825409620),(1535,1099005867930976420),(1536,47832447107091),(1537,139654017433777),(1538,5704802357),(1539,1153061708313141438),(1540,1153061708312993982),(1541,13503584176538181550119),(1542,1783483730447704105),(1543,103366375415956),(1544,140750441922748),(1545,1153060607593390268),(1546,9408839372927153651854),(1547,92918800089233),(1548,468422195707240456),(1549,1121499673456427156),(1550,1076417492459208774),(1551,572025878461554743),(1552,495453138984640553),(1553,76473561146692638153670788),(1554,9408970018003512787175),(1555,6308945987),(1556,1098977826827477013),(1557,1112523260527190164),(1558,77380661420850670529659086),(1559,35737819324436),(1560,4362584081),(1561,81917978796085),(1562,87970863448199),(1563,69827377815614),(1564,9445881507354093682848),(1565,1040435979809603750),(1566,9408911461862038323398),(1567,571992890830938160),(1568,9408852908469007302810),(1569,1153061706366836926),(1570,571992890495352854),(1571,571992890495377430),(1572,60480119242769),(1573,60480119382033),(1574,138554371571901),(1575,562985691106394148),(1576,83017289097266),(1577,71939646596776409689276550),(1578,12148088979),(1579,105007723020336),(1580,9445746397716004733009),(1581,1010197460063806521014512951362),(1582,170161456337575601869779096912309474443270),(1583,2576128490155799620174094440783916),(1584,73753182904654541010337960),(1585,727940178971584252433408524294),(1586,127006882062505),(1587,563017030610559046),(1588,15089819494550180372486),(1589,959366236768223379),(1590,9408979025753060155582),(1591,5192923331761572821935160869372066),(1592,12752183462),(1593,927845989125062799),(1594,563017029805056045),(1595,252559716987521837668862312452),(1596,563000534513369133),(1597,16040902799),(1598,391858251249369095),(1599,292763115857453076),(1600,623995532613715829136049635461),(1601,130306356584580),(1602,4464607518428148080678),(1603,1098994319703179412),(1604,631423777755100336306609701014),(1605,6973648475517619568776),(1606,9076667379610442653865),(1607,129757942677573),(1608,1008906931979468932),(1609,81919790997589),(1610,15033622660),(1611,631424986976139899957829845014),(1612,1148554810553598177),(1613,1139511323186765957),(1614,549493036112338963),(1615,9408979025203304448222),(1616,57179973738535),(1617,3837206520499544596488),(1618,9445881521099733999809),(1619,307042379040141845761037533250),(1620,10256777048639016419346),(1621,69826371084375),(1622,8302034716959037333646),(1623,2576128491667288936085707345477676),(1624,1153061709319823535),(1625,9445872513900345000109),(1626,1022438075987951764),(1627,262463237744553761983627837444),(1628,74357719601440899416244374),(1629,1108016365720494249),(1630,19948899517284195091136516),(1631,262460819745340580137078677510),(1632,136905774579814),(1633,123159933731020),(1634,262470492037476332790507159556),(1635,14161494171),(1636,118211661512887),(1637,163426221028544491710826299398),(1638,1062977068563013765),(1639,572024230133956687),(1640,51682885648463),(1641,69824827506767),(1642,29924124151775902954856469),(1643,105565801316527),(1644,68725181481013),(1645,2150158272886700103058918511525892),(1646,309517049750171137761392255042),(1647,123157450047542),(1648,14905446623357811671084),(1649,4021858607171692167176),(1650,495453140528324630),(1651,4095641109555126394930),(1652,4685914399718014181426),(1653,130857387352233),(1654,17613609726801645310645872814238875652),(1655,12282282047),(1656,722988416932649641539545645060),(1657,463904850171043881),(1658,81922005590101),(1659,32040297801484556246286402),(1660,562985691710398512),(1661,136903829078220),(1662,468430991934488644),(1663,135252212596902),(1664,9445881521099197178046),(1665,623995531359215644281723519140),(1666,2109623168470694459698347409195012),(1667,1787996129121157170),(1668,140202766409782),(1669,68726725271643),(1670,68726724976693),(1671,3837386685925653004295),(1672,20771378196846996932004104412875571244),(1673,1319612968828518444),(1674,68726725238869),(1675,17614096576441723279861470218716069894),(1676,1639378441399312428),(1677,14610393324560650289196),(1678,423386199433330709),(1679,2150158270771006118243477641109550),(1680,68723839320109),(1681,60480119504941),(1682,9335065917328211706016),(1683,8117436686677899722876),(1684,1639378441399410732),(1685,105007723020320),(1686,563017031013433421),(1687,57180980633668),(1688,14905541226988472623148),(1689,119688268305299409180672066),(1690,9408947469215358926998),(1691,6752183940747769995358),(1692,74357498236005667501957255),(1693,9076667379610442629270),(1694,262471398990104467993778077702),(1695,468400752277233669),(1696,243207025469734916),(1697,5192928284428424328146890710597780),(1698,58031907748270657587642389),(1699,7181320242),(1700,3136189716049103593478),(1701,1139516820744732726),(1702,1139534413736353968),(1703,614085967227608359017785065524),(1704,319785261900906500),(1705,232759024658543927256024277013),(1706,172881056005563541084963187352185109266436),(1707,243207025671061508),(1708,1153027620096893088),(1709,382836208453361669),(1710,26297272842896528843808791),(1711,1010191111985696372254583668802),(1713,9445881521098727366849),(1714,8265132243051229446196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x358a04fcb4d101d 0x19ac5b6411f8db2 0x337428284811126 0x21c2828b2303ff) (w 0x120425d8d5d09c2 0x21e53788b3000a 0x34fa106c6110d09 0x3574270808704fe)) (q (w 0x120453788b30976 0x205c36c8c388443 0x35146a781591a4e 0x12c424a865f0442) (w 0x126c27c8d3f04d6 0x357427080870056 0x29bc0cc88b30976 0x19b412141998902))) (q (q (w 0x13ec3ab840f0c32 0x11ac21481991a66 0x34fc00283d70806 0x68c0ce802b0936) (w 0x8c0ec82d91a8e 0x357427080870052 0x120453788b30976 0x66614f8b64810f)) (q (w 0x8861e183df1a2d 0x2602121cb151045 0x11c0ec426f8092 0x9be13784bf009a) (w 0xc845f881990715 0x5320ccc7431a62 0x66429244e198e6 0x31fc21687410ec6)))) (q (q (q (w 0x2bec24e849f17ce 0x223a0ccc27f0f92 0x35c0cc42438486 0x66604380050902) (w 0x19ce32b83671635 0xa8414f8af30af5 0x20940c0817f0c2a 0x194c2ed82bf0576)) (q (w 0x2c6c36483110cae 0x243c270427784ee 0x2f7c0ac80fd088a 0x2c1c13b87e1105e) (w 0x147400288a50486 0x18c469a42438066 0x195c07e8ca504ef 0x210c416888d09c3))) (q (q (w 0x10b427c82431156 0x209c0b387be8487 0x221c451883d113e 0x223a384c0330fa6) (w 0x229436987158dbe 0x210c36c888c8e37 0x2f9c121871b1156 0x1c24240849d093e)) (q (w 0x5e40bb82ea8487 0x1b4c36888388e13 0x1c6c38a88448e37 0x90e06b82428e2b) (w 0x1b32451c17f0ef1 0x90c043427784ee 0x1ac20042438332 0xa8437e8221114b))))) (q (q (q (q (w 0x1a9c2ee87570c32 0x154c23583c7194e 0x103c3ad815b1303 0x142408839107a) (w 0x29be290851f0a3a 0x2ad417481771599 0x5641b280fd074e 0x56462c4af38066)) (q (w 0x16e42dd88870c06 0x208c0ac89809637 0x2c6c207875b15e6 0x1474002848114de) (w 0xaea4c0c5210a3e 0x184433385d50fbe 0xdbc1ba86af0432 0x1f7e0198641068e))) (q (q (w 0x228e30288a303b9 0x1fc65783190271 0x4744518b4b04e2 0x11c40aa87df0292) (w 0x1465383c707f6 0x13e4290851f0a3a 0x120424e849f085a 0x20e40ad883d0f72)) (q (w 0xcac15f411d81fa 0xa7c30c47df82fe 0x1a9c2ee8caf0eae 0x1c1c38b811d0bca) (w 0x206441e8a630eb6 0x127424f842d0fbe 0x1428f85210902 0xbb42ea8290823b)))) (q (q (q (w 0x724566865b0f3a 0xba40a6805b04be 0x564320836501fa 0x47436f88230f96) (w 0x127c27c842d1302 0x66428e8481093a 0x4760198243010e 0x472121c6df1635)) (q (w 0x8cc1d1411d81ae 0xaec1e083110ad6 0x2afc0ed4291893e 0x32c08d806700f2) (w 0xac43b881950522 0x1e74176829b0c46 0x97c0e485590cb6 0xba40a6819b00b6))) (q (q (w 0x20b407e88d506ca 0x12040cc811d1086 0x47601980870a3a 0x1d720ccc0ed0179) (w 0x67430c84530afe 0x5ac3af886f081e 0x2c37c86fd1aaa 0x356c18c812d0332)) (q (w 0xaec5f38c7d1a8e 0x127424f842d053a 0xa46127817f0902 0x15a238bc0ed097d) (w 0x1aac2bf475f8c82 0x2862437c1a319e6 0xb7c0d188a38d52 0x35c148498185c2)))))) (q (q (q (q (q (w 0x476002811d010e 0x3082148c3c30935 0x100250cc44908a6 0x113422484bf008e) (w 0x195c1b386c694c7 0x2afe5318bc094df 0x1c3c22680f1097d 0x1204634800b081e)) (q (w 0x2e06880d9000a 0x2bce1ef806b07fd 0x4762408ad30239 0x12fc54a83f71371) (w 0xf1c37e80b91637 0x1d0c20787250e5e 0x127c2168be7000a 0x24da5a5c481093a))) (q (q (w 0x1c3c01680270e5a 0x15e405c80f111fa 0x2d2c2268453097e 0x120424f8615000a) (w 0x1cb639289a28e1f 0x1d0c22684491149 0x1c000826f0e5a 0x127c5f3842d0e1e)) (q (w 0x1c3e0028481093a 0x208c41c8b431015 0x4043c4472d911a 0x4743878086914b) (w 0x2bec121883c8e1f 0x120424e84f9110e 0x1c3c043889f0a3a 0x28642168bc08487)))) (q (q (q (w 0x13d44ed470f800a 0x1914044814d195a 0x17745b744f58066 0x8a40ee46a78d4e) (w 0x18141fd8779126f 0x1d0c13f86a71842 0x1438785211a8e 0x21c5f382431a8e)) (q (w 0x120424e849f085a 0x2d7c02684be8e1f 0x1d0c39283df00d6 0x4e24d1c00114c6) (w 0xd5c0fe82f700fe 0x67c05b860d0d5e 0x2d7c25f857902aa 0xfec1fa84711372))) (q (q (w 0x1c9437e86a7194e 0x1c643a187490e5e 0x1d8c29287390e0e 0x10b44d1840f0e82) (w 0x2f9c24e80051a8e 0x127c1e38481093e 0x16c5e1407f8902 0x90c387807e816f)) (q (w 0x2c7a03fc087023a 0x22844b9857f0336 0x12fc5ec8b6101d6 0x1fc22684530a42) (w 0x120424e84f90e1e 0xe4a03fc11d010e 0x9fc09cc1370262 0x3dc080877083fb))))) (q (q (q (q (w 0x28944ec8175156e 0x22ac32482a910a6 0x90e0198815105a 0x2cc392872f1635) (w 0x23f456784be8e0f 0x1c3e01580050902 0x2954329882510ae 0x1f5406787f7068e)) (q (w 0x1ce633b8d090da2 0x3f44298b0b0235 0x1ce4417888f02b6 0x7f424d8bd904fe) (w 0x7f606582430902 0x1ffc400867714dd 0x350c4224739902e 0x19146a588190f72))) (q (q (w 0x90c0fe87150e72 0x7f601980cb0a3a 0x268c3a187070e1d 0x14240802b0786) (w 0x1c1c09c849a8e0f 0x5f4137413984fe 0x351c05a82a710a6 0x80e06580050406)) (q (w 0x4e2153c0cf1a79 0x148428f848115f6 0x203c383413983fa 0x352c41e87068e73) (w 0x22f239cc0cb0e72 0x5341d580a308be 0x1b7c08d855305d2 0x2004498836501fa)))) (q (q (q (w 0x9ba051c80b0ffe 0x20f415382a9173a 0x28c3228d4b1032 0x4e439c849b09f2) (w 0x32c28e80050902 0x28e0fe85210a3e 0x196c3838abb112d 0x46c0ba8067130e)) (q (w 0x192407e815b10a6 0x227c40a882d111a 0x7f428f85210146 0x47404380330196) (w 0x2b6c422407f80fe 0x154c56886988147 0x205c33b86d104fe 0xe4209cc6411016))) (q (q (w 0x9fc0fecc3f0266 0x14740ad8139069e 0x120424e880b09f2 0x293c2ed8a608273) (w 0xdb432986c9101a 0x117e36f8677194a 0x12fc16f8aab19d1 0x103c37e80ed054a)) (q (w 0xf1c22f88170a42 0x203c4d181391002 0x2f9c28e80051016 0x120424e849f085a) (w 0x194c2f78a9a8273 0x2f023a4c9710e73 0x2c0242bca1915f6 0x9fc0ee48a181da))))))) (q (q (q (q (q (q (w 0x1bf40168027117b 0x2cbc29089a3081e 0x215e42b834f1142 0x23e43dc87491075) (w 0x1d26019864511ce 0x1a7c53885d308f1 0x21140ad833b0aa6 0x25ce01987490fc2)) (q (w 0x25cc44788e71071 0x1114226845314c2 0x1404f87151782 0x33a445049738a3a) (w 0x1d7410989b9854a 0x9c0ec42138902 0x295660086fd005a 0x103c52a81a30425))) (q (q (w 0x12044d182138e86 0x1152555c521000a 0x221c41e829b02b6 0x215c4b98aab1a8e) (w 0x13e45f381390c8a 0x120424e849f085a 0x294209cc033000a 0xdb448e83a704b2)) (q (w 0x308442186d91a4e 0x112422984bf01d6 0x227c4558bc1089a 0x84a22ac88d02b6) (w 0x20544d184550a42 0x13e42168139113e 0x120424e849f17ce 0x9fc3fb4139800a)))) (q (q (q (w 0x115601184028427 0x223c422816705a1 0xe9a42bc7150fc2 0x247601981671496) (w 0x1245af49738676 0x1bbc07781a1097e 0xd3c1094aab8e3e 0x2aee13f860a956f)) (q (w 0x18645af82d50425 0x1bf437587590e3a 0xf7c067802b000a 0x12e41fb8481152a) (w 0xb5c10942d589ca 0x1b22109c7590c32 0x15f42ed861512ea 0x16d2567c1a314c2))) (q (q (w 0x2b462b585670ab2 0x25ac305822903ad 0x2d7c30a83fb04fe 0x84c01581a30afa) (w 0x1bac38e811d0dfa 0x120425f80ef0166 0x139416a802b000a 0x84e08e8087081a)) (q (w 0x2d46a383c31781 0x84c29287631556 0x47404380050902 0x1fc09c8a190056) (w 0x2f02109c087023a 0x137457d82d58a06 0x354555496b889a 0x2cc26e85250ec6))))) (q (q (q (q (w 0x1424d896b097e 0x84c50c81390902 0x84e043811d00fe 0x25ae09b81310719) (w 0x1fc1098ab70271 0x181a109c087023a 0x302c39b8c0d126e 0x18645af82a3033a)) (q (w 0x1bcc37587590e3a 0xf7c1fa83f70dfa 0x1df4292840d09ca 0x142408aab0ec6) (w 0x215e42b88168c0f 0x2a5401580cf0c0d 0x4ea303c4810972 0x75c0c28227044a))) (q (q (w 0x2d7c0388155181a 0x139c30c82a305b2 0x1c74292840d09ca 0x1bac38c87630eb2) (w 0x3bc55586fd0de6 0x181c25f8acf0166 0x126428e80050902 0x32c42b87150056)) (q (w 0x55622f88008277 0x143c2118973162d 0x13640aa87490a12 0x4ec222844d159e) (w 0x12c424a871510ae 0xd8209dc0cb0a3a 0xcc10c41558066 0x89e01988d68433)))) (q (q (q (w 0x1e721b0c0330749 0xcc4c343a58066 0x181e019896c88bf 0xc2a38cc0331399) (w 0xcc496430b8066 0x1e760198a708e93 0x2b3246bc0331589 0xcc4b8492d8066)) (q (w 0x25b60198ade926f 0x28da4b8c0331539 0xcc4eb49738066 0x4e0198012930f) (w 0x248a4e6c0331475 0xcc14549238066 0x6601980188517 0x216200ec0330039))) (q (q (w 0xcc52548598066 0x50e019814293af 0x25ea3dfc0330f7d 0xcc0ae497b8066) (w 0x243e019890e82bb 0x31ba4edc03313b5 0xcc5d74a198066 0x24060198900946f)) (q (w 0x26324dfc033137d 0x56c5d640338066 0x20f63e98887107a 0x147c40780cf0441) (w 0x1d0c2e78604931b 0x1d743ab8737181a 0x26e40ce86ab06a6 0x20f41108c011142)))))) (q (q (q (q (q (w 0x32c0028481131a 0x4e409d85210a3e 0x1416a498d8cbe 0x126c27c809f09ba) (w 0x197c04381390276 0x1a04109848100fe 0x4ec69781cd023a 0x21c08e81390426)) (q (w 0x734340807f0cbe 0x1457982a6813f 0x126c04f85210277 0x32c109883d0902) (w 0x474340807f0272 0x4ea16ac1cd010e 0x120424d82d5101e 0x1a0408e807f0272))) (q (q (w 0x734043809f0a42 0x1a9c1518c0c85ab 0x2aa251dc6030c16 0x1bf40658a4b907a) (w 0x29c6002802b0166 0x103c213842f1475 0x1be45388427901e 0x2cc07786fd0de6)) (q (w 0xb54015898d097e 0x1fc09c80050902 0x147c3408213023a 0x734043809f0a42) (w 0x32c1098a4a85ab 0x295404f85210a3e 0xb540d180051a1e 0x1fc043811d0272)))) (q (q (q (w 0x1be421381cd0d02 0x12040158a550de6 0x147c08e8139000a 0x3004043809f0a42) (w 0x1fc16a81a31a1e 0x203a213c1cd0d02 0x109c24d82a7107a 0x148416a81a31a1e)) (q (w 0x4e410980cb013e 0x1408e80870902 0x27e0e6868100fe 0x229216ac2290309) (w 0xbe439a442781ee 0x1c7439183b70c32 0x1394685889305aa 0x126403f8b230e0e))) (q (q (w 0x298c13780070056 0x12040e68087023a 0x18641fb8d0484df 0x1c3c05980b5097e) (w 0xac0e6811d0902 0x474043870709ca 0x209a05ac26f039a 0x2042101c80f0406)) (q (w 0x21c13780b51aae 0x73408e802b0406 0x11c5af40b58902 0x17ac138860a84df) (w 0x141424d43b78c06 0x120403f80b50e47 0xf7c25f40b5839a 0x20f6240873581de))))) (q (q (q (q (w 0x30341db82d503ad 0x47416c8b5f07f6 0x338a16cc2a3039a 0x1cec198868b0452) (w 0x12fc1fb8b5f033a 0x139430c82a305b2 0x316c3ac840f0e3a 0x1bf437986eb0df2)) (q (w 0x2aac3be8087107a 0x12040e68005023a 0x1f2418e8c0c85b3 0x33c16c8a630de6) (w 0x73404380050902 0x2c8c0158499016a 0x17bc52842d98932 0x1b641b686c9074e))) (q (q (w 0x1bf43ab89b8876f 0x14844d1840f0eb6 0x23541db88ab0a3e 0x20544218897111a) (w 0x47424082d9113e 0x734043851d000a 0xf0c01580b5013e 0xeac12d8718816b)) (q (w 0xb6636c8167123a 0x1a2c14d864912fd 0x16e42df880f1a8e 0x120409d849a876f) (w 0x2d41fe413b816a 0x21c09d844d0892 0x19b4592413b839a 0x4ec282889e8d17)))) (q (q (q (w 0x27c24080b50936 0x5f413581d6816b 0x357a09dc2c70746 0x206241ecd3d0dfa) (w 0xc4444940a38146 0x4ee0ac8b070276 0x2f0409d81a50e1d 0x734002811d010e)) (q (w 0x141424d80cf0196 0x9bc25f413b8902 0x1c7c37783e5034a 0x1494203813a84df) (w 0x3541378763010e 0x73408e8005019e 0x355c25f413b8902 0x28a137c44d14c6))) (q (q (w 0x35413780b50276 0x28e24081cd010e 0x1b2409dcc7b0299 0x3f41bc86d904df) (w 0x1ffc4008931102e 0x147408e80a31016 0x2d42b781cd010e 0xd9c536810c8147)) (q (w 0x1c1a086c2a90cae 0x126c051851f0a42 0x47404384810a0a 0xb6436440a3839a) (w 0x2a52383c9d707cb 0x25fe08d88a581d6 0xc7416e85e106b1 0x68c530857d0c2a)))))))) (q (q (q (q (q (q (q (w 0x316c555874507ba 0x2d4c28280870dfa 0x343c0e6811d000a 0x28c05a81a31802) (w 0x14141db40a38902 0x73408e84810146 0x19c4bf40a38196 0x343c375871d16be)) (q (w 0x23540d18c0116a6 0x32c05a80a300fe 0x734002811d0902 0x28e4d0809f813e) (w 0x202a05acbd703b1 0x9ac1d143b799be 0x28c09c807e91ab 0x27c0e6811d010e))) (q (q (w 0xbb405b814c80ff 0xaa407e836505d2 0x28e08582e8813f 0x1a3421789a30e1d) (w 0xca4101849b1126 0x120406780d50a0a 0x734002811d010e 0x303c41140b780fe)) (q (w 0x12fc2268bc08273 0x1fdc16d81d68407 0x12fc38e8b6505aa 0x31f422686eb0df2) (w 0x1a343b186110a4a 0xca455588930d12 0x33c06a8505063a 0x1408e80870902)))) (q (q (q (w 0x21e05b807f039a 0x21e04385051645 0x1fc0438ab7016d 0x2de1a6873a810f) (w 0x73410980871341 0x29f43c2407f80fe 0x47662f8bc0810f 0x127a109cd651071)) (q (w 0x44c4a0470f854e 0x25ec0ba8177059a 0xaa432286d111d2 0xe9c199890092f7) (w 0x26361b686d90756 0x1fc44eb86d907c9 0xa7463e43e58f5a 0x59c50883e49347))) (q (q (w 0xf9603f84810fe2 0xeb44dcc33902a9 0x5541d349d78756 0x275c143828d0e32) (w 0xb3453f868c93af 0x2fdc0c786490622 0x292e0d987189477 0xe9c1d6828d02a9)) (q (w 0xf9628e83e494ab 0x1f8a034c0690801 0x12741f28a6381ae 0xf9603f84810ffa) (w 0x1e6e0bc81750f35 0x1c1e36c81670e0d 0xc4424d83c11009 0x63c3248bf7151a))))) (q (q (q (q (w 0x1e6c3838481111a 0x332a3cdc51d0196 0x35c498480598f2 0x29c624a84d894db) (w 0x2f04489826b0f91 0x139440586d9000a 0xc444e886890786 0x1ec440586d914aa)) (q (w 0x1e6c53680d7102a 0x35c40b44e587ca 0x24041b483aa8f37 0x29b60b78bf70e32) (w 0x126c1e08a3b0f35 0x120406584e51156 0x5dc04343e587ca 0x6c0bc8011002e))) (q (q (w 0xf961f288ca810f 0x3f4019c3790065 0x29fe06b880089cb 0x18c43634a9d9476) (w 0x195c07e837911de 0x305c365814c9553 0x1e3c07e837911de 0xf0454e46cb8cae)) (q (w 0x210c06584810936 0xf961f2807f0fce 0x101e20284070a49 0x24021f2c3e51195) (w 0xb1c16583610556 0xd86322833b1702 0x244c52a83351201 0x1b4c3d8815914ab)))) (q (q (q (w 0x2aae48083aa953b 0x24c452ac6d314a9 0xb445314ac58f62 0x1eb40ac849d0196) (w 0x298e369807f0902 0x2a721b0cc9306c1 0xf945318361171a 0x197c2588a7086c3)) (q (w 0x32c06b885694c7 0x29c60b7890090af 0xd744804a9d9a4a 0x2ba2566c3ad074e) (w 0x2b3419a892d1202 0xd8442b849c95bf 0x8621b0c3e50902 0x30ac57a4ae986f6))) (q (q (w 0x2fdc49b864506f6 0x1ee403f87e70a3a 0x53253fca7f0196 0x24e07d8093060e) (w 0x232a183c5d511e9 0xf9438a884514fe 0x186c47f436186c2 0x23fe59c873a87cb)) (q (w 0x268c068829d1009 0x2c9c47f48058646 0x29fe59d8c6291ff 0x23fc1c982450719) (w 0x6ec5d1880c91ff 0xde447683290336 0x2c0632b881501fa 0x20b4583c3230d19)))))) (q (q (q (q (q (w 0x12425f4b0b8ffe 0x28ee51d882c8093 0x1f9258bc6110571 0x232c065807f1476) (w 0x28ee240849b0782 0x56c08d80671831 0x54c0398c189637 0x1bac37c870111fe)) (q (w 0x12fc05980ef0652 0xac03f88ff889a 0x2c7e46584810936 0x2c8e5e083291125) (w 0x10241b08a3b163e 0x12fc0758b1a9477 0x2faa58dc481089a 0x2a34166856b0556))) (q (q (w 0x1fec0c78bf70c92 0xd841bf807f1476 0x120424d83c10196 0xca43464a3b9196) (w 0x2c7e240849b085e 0xa4651d84810521 0x209251dc5af17fd 0x114c2b385790b5e)) (q (w 0xae40be8bc1089a 0x1a2444986110c1a 0x1ffc58583230b92 0xf04204807f0fca) (w 0x12041b082910936 0x1204402849c9617 0x1fc24088fe900b 0xac2048b0b1646)))) (q (q (q (w 0xd84240849d0936 0xe2a47fc361163e 0x2c2e15c8ccb043a 0x1cea2bac575035d) (w 0x205258fc313063e 0xa4424e88ff01ae 0x2b944c342918902 0x1ff44298a250326)) (q (w 0x232c065807f0f5a 0x32c5ad82910552 0x1a2247fc2911196 0x2afc0054ae5962e) (w 0x2c1c191842f1126 0x2cb416987e30017 0x232c240849b11fe 0x10be03f83610522))) (q (q (w 0x23fc28e8b01102d 0x2c148842f06c2 0x1204465849b165a 0x2e14882d306c2) (w 0x2c47f89971029 0xa0c3d1400b8902 0xb32148cc170f92 0x2bd2217c17902ea)) (q (w 0xb3449b862b06f6 0x63c322842f17ee 0x182413d85d091ff 0x194c54d85db0c06) (w 0xf7437987f30eee 0x1dde34083f507be 0x864329837304dd 0xdec5f9426f92da))))) (q (q (q (q (w 0x24dc5db826e957f 0x19dc322815b157e 0x12fc0758b018da2 0x1eb400284810eee) (w 0x1b223bbc3c300fe 0x33c3bb4b2386f6 0x147403f87fd0fe2 0x1a4c2b547778056)) (q (w 0x63c5fb88ff151a 0x11ac5074b258c8a 0x56c07585530236 0x1a4c44c8a9507ba) (w 0x15a434b856b0b5e 0x223c0c78bf7151a 0x14742408777164a 0x126c1e080cb0c8a))) (q (q (w 0x2c1b08481093a 0x194c1bd86b88eef 0x127406b87fe8d73 0x202a507c4810eee) (w 0x1ca592c77702b6 0x1fc3e48c190506 0x172450c87aa964f 0x154c34c8cd708d6)) (q (w 0x1eae368867711f2 0x182c30182730bd5 0x2cb625f8a9507ea 0x3ac597cabf04dd) (w 0x2ce62e485d5165a 0x1744329821b12d9 0x1ec425f8b2d149e 0x203460e8a9a965b)))) (q (q (q (w 0x1a5c2d786270aaa 0x12e413782350ace 0x23d466b8b2d01d6 0x1dd43c08b271672) (w 0x120437586f90e02 0x1fc3f183c10d02 0x19043d887ab0da2 0xf0c137c51d06fe)) (q (w 0x202c0678b250e6a 0x126c01584090016 0x12041b08777093a 0x120424e80d7141e) (w 0x1ddc240849d0f36 0x35c005877717aa 0x63c4de400b9196 0x114c58e869886c3))) (q (q (w 0x19dc32286d10892 0x1414281882d1782 0x2c26e84f91a12 0x305449b46978812) (w 0x1a843c481570112 0x172406d80e10f46 0x1f2430182910506 0x19dc32289e901d6)) (q (w 0x1fc43e5888d0426 0x1124226851d00fe 0x2f743f3429188a6 0x1dc400d87068e03) (w 0x2afc49b47079086 0x1b4434e842f0eef 0x1dc38386770c8a 0x12fc075811b00f6))))))) (q (q (q (q (q (q (w 0x1c1e03f87010902 0x1dc436c801713ad 0x3ec55f47819086 0x1a743dc876f126e) (w 0x19dc32288e70da2 0x1c1c06d80e10f02 0x2c9a380c07f0e02 0xf1c383c6ef0e06)) (q (w 0x113425f80ed01de 0x120458d80cb093e 0x1134148815b0e02 0x1a5c28285031782) (w 0x2c26e84f90a3a 0x63c51d42918812 0x1c061e086978c92 0x66c0dd857f1109))) (q (q (w 0xde4226845305d6 0x140c42786571782 0xa44154800b09ba 0x2a3c0c07f0fe2) (w 0x6e44a048e78a0a 0x25ec3fd4a0f8202 0xb4c1214b1b80fe 0x3845078770964b)) (q (w 0x2c6c4bd8b2501b6 0xa44154878111ce 0xa4600584f90a3a 0x2b1440047819016) (w 0x283e26e8bc092f7 0x3b41374ac58a06 0x113469784bf078e 0x1cd44018503158a)))) (q (q (q (w 0x56c03f87e312f6 0x1e0400588e7102a 0x23e2137c4810522 0x319452747818c82) (w 0x190450c497b87aa 0x1b44363837786ee 0x202c47388150cee 0x1ec413787ff0cae)) (q (w 0x2c27c851d0522 0xa46080891884df 0x1dc2043c0870f7d 0x1efe3fd88431236) (w 0x31ec2fa841b029d 0x81c10581bb0562 0x139447688ef0d9a 0x19dc3e580fd06f2))) (q (q (w 0x1fc428e88230cae 0x53e473888d00fe 0x10b43b58c69093d 0x17d626e8bc10a4a) (w 0x2fc441c815914a9 0x1f2c446814f053a 0x9bc03f88e70fe2 0x246638e8182829f)) (q (w 0xeac1a2828d134d 0x1b641b38acd14de 0x23bc06589f6868b 0x53a365c0fd0d96) (w 0x1f543f249f782b6 0x29544164a6f8ff6 0x1f9a52ac7b51032 0x2b163fd87e50ce6))))) (q (q (q (q (w 0xd163ee83451085 0x19cc57a87b906ed 0x195c1a286770da2 0x147403f8ac514aa) (w 0x9bc0a782b509f2 0xd164fb800b0a0a 0x1eaa1bbc07f14dd 0xdfc3da882d0c82)) (q (w 0xd1419083770d96 0x13e428e850513ee 0x53c13782b50016 0xd162ba8618829f) (w 0x4b419581991979 0x93c15d849f005a 0x268c14e840901ae 0x1204137814f05a6))) (q (q (w 0xd82096c00b00fe 0xdbc10c414f8c92 0x319444c419986ea 0xd860b38ade84df) (w 0x1f84422888f0e2a 0x218c507436f905e 0x15d6096800b0a06 0x31c4365c375126d)) (q (w 0x1f842bf819b029e 0x74c44c844d08a6 0x1ff41548c9b129a 0x22ac2ba882f00fe) (w 0x22623d5c12d11ce 0xa6c30a8b3b03a6 0xc8451e8bf10de2 0x15d422684bf01d6)))) (q (q (q (w 0x20bc1b787ab102e 0x1fc3fe800b0902 0x4b447388ab10c6 0x4b40ad888e86df) (w 0x1f8454e88448f57 0x9c383494d911e 0x3b40778c191a5e 0x25342ba844d097e)) (q (w 0x218c03f87fd0902 0xdbc09688e71156 0x10d423c45758f56 0xc442a9879d0d3e) (w 0x111415d88450e2a 0xa742fa80d717e2 0x1eac2ba88171346 0x239c455836f111e))) (q (q (w 0x13e409688630fc2 0x2e240851d0016 0x192096c0eb1165 0x2eaa1b7c1b50122) (w 0x2d6c40544358a82 0x12ec3808ab08aeb 0x1c1e240849b0beb 0x5e40bb89410f69)) (q (w 0x140ff849c8f3b 0x7a0ffc4810976 0x1dc03e807b18aa 0x7fe28281fe803f) (w 0x14e43d5c5411985 0x25062d7856891cf 0x1fec4fbc5331601 0x250444b4a0f8f5a)))))) (q (q (q (q (q (w 0x19240c783dd151a 0x1ddc5fb49418782 0x10bc368853302b6 0x283c4a087778c8a) (w 0x127424d84bb0196 0x120453188b301d6 0x283e00581ff00fe 0x1564537ca4f0975)) (q (w 0x62c32085d50ad6 0x1f8c240849b0782 0x194c4b6881500fe 0x14cc0ad8abf149e) (w 0x1b4445980eb0976 0x283c3d8880b102a 0x283e00581ff0902 0x3ac54f8a1905e1))) (q (q (w 0x195c33b86450da2 0x1eb43f287fb1166 0x6e43b84ab180fe 0x2ac43bb8242958b) (w 0x298c45980eb09f2 0x90e00581ff141e 0x26a64168ac51351 0x6d40f88259154d)) (q (w 0xb0c49b878500ee 0x191436888f912e2 0x90c06d80e11352 0x2ac445980eb0f3a) (w 0x283c53184f90902 0x2cba121c00b03fe 0x1b44474853302b6 0xa9a4d4c7ad0ff6)))) (q (q (q (w 0x12044a0849f07ae 0x13e407589a9000a 0x10b44f04aa780fe 0x120455380cb093e) (w 0x9ac0f849e1800a 0x46423581770c16 0x14cc0ad8553165e 0x23e42e487770586)) (q (w 0x191436888e90d32 0x12ec4d489e10cee 0x22cc07580ed01de 0x1fc2408a630486) (w 0x283c27c800b03fe 0xf5c110870e8487 0x2f62387c4fd0902 0x7fe00581ff0486))) (q (q (w 0x3b4077870f0975 0x1450788b303fe 0x8820ffc00b0902 0x120415d849f0542) (w 0xf5c69942439126 0x3643798d49100a 0x90e19182430166 0x1e023bbc5d31289)) (q (w 0x319444b48058622 0x3354335861891d3 0xf5c699849b0442 0x26a615881d2928b) (w 0xeaa4f0c0d703fd 0x283e36c8367051a 0x21a553c9e11341 0x1f9c3f287fb02ce))))) (q (q (q (q (w 0x174c2ea80829563 0x190465940838086 0xcc562c49d09f2 0x210c33b871b025a) (w 0x12040b387b91032 0x2b12096c07f1562 0x283c42186770e36 0x22cc075879d0066)) (q (w 0x1204558812d14aa 0x89465e403380fe 0x93c15d849f005a 0x268c459812d81da) (w 0x27845538033053a 0x7fc005807f0902 0x90a019c00514c6 0x90e027800500fe))) (q (q (w 0x22cc24084bb06ee 0x7fc53180330016 0x1e76474882c86ef 0x13e400288050de1) (w 0x13c1ea83dd0f3a 0xddc240849f093a 0x2c45984bb0486 0xcc24089e114c6)) (q (w 0xc7c65e437783fe 0x3b412782bb005a 0x278424f8377053a 0xcc45984bb009e) (w 0x1fc24081ff000a 0xd7410c40338016 0xd76019888e83ff 0x1ec03b8c550ee5)))) (q (q (q (w 0x3ac67a893f06ef 0x59c4a688ab1166 0x1ff4005881706ba 0xd76019884500fe) (w 0x9ba402c65f09b1 0x1ff4137c3d507ba 0x120441784bb00fe 0x364379894491d3)) (q (w 0x3b44d1829d10c6 0x22cc24088e90976 0x2516019800b06ba 0x127c24e84fb0441) (w 0x23a407684bb128a 0x2c45988630902 0x2ad449648e98066 0x268c0964945959a))) (q (q (w 0x215c4a2882f053a 0x3ac47488ab0e2a 0xd7453181671166 0x1ff40058481108a) (w 0xcc3f0886300fe 0xd7615481d2825b 0x3ac0ad83770235 0x1ff400588b3111e)) (q (w 0xdde065807f0066 0xf041ee86971131 0x2c240849f0976 0xddc03f80330ffa) (w 0xd34139839086ef 0xcc1bb879a90af 0x5f43af88aa8f37 0x16bc2ac824f0486))))))))) (q (q (q (q (q (q (q (q (w 0xf741378899105e 0x12ec3cd849f0782 0x4b41bb88171166 0x120400580330ffa) (w 0x9240d7400b80fe 0x4b660088a10067 0x2a5409680d50df9 0x147404f87e50e6a)) (q (w 0x316c398848102ce 0x90e03f87e90016 0x1bf403383c707fd 0x3ac25c80b30236) (w 0x32c3f48c5b0486 0x2c04f87e50e6a 0x120403f81670a3a 0x9be27d8b468487))) (q (q (w 0x2a943f28a7b05ae 0xd1c07583dd0fe6 0x26dc35888b30976 0x2eb43fd86690486) (w 0x1fa406587f102ce 0x2c03f84810f5a 0x3b454a812c8487 0x1cbc3f287350dfa)) (q (w 0x5643a1840f013e 0xdde3f4851d0a3e 0x1d7e1ee891f0fe5 0x1d7c3f280ed0e1d) (w 0x22cc25d80eb009e 0x127421683c706ee 0x1f8c6698243093e 0x1fc24087e90fce)))) (q (q (q (w 0x6ec61d42438016 0x1d7e0b0882286ef 0x1e6e4118b3f1119 0xaa469d81070f7d) (w 0x61c0c68bad105a 0x1ff616383e502ea 0x41c30d8ae10f7d 0x6cc1548a5705d6)) (q (w 0xcec528882d06c6 0x23ea083c79b0ffa 0x6343c489010182 0xd941548a1b0676) (w 0x208c446872d1236 0x2a74416472d8f96 0x2d0c3ee479b8f6a 0x1fac17447fd82ea))) (q (q (w 0x249c49b81b306ea 0x1fae32287b915c6 0x1dbc05f80c10291 0x2bc40c381990522) (w 0x218e15487b9137a 0xb8435483550689 0xd1c0a6434585be 0x18642b8875c8d53)) (q (w 0xbee33486ad05f6 0x1ab422783b113cd 0x8822b8c4810976 0x1d0c17d857101da) (w 0x12ec35683b1089e 0x22cc28084fb093e 0x120433488b11196 0x1b7c1b045718016))))) (q (q (q (q (w 0x1d761888a7686c3 0x20f2474c00b17ee 0x41c06a80cf0e6a 0x1fc24080cb11d2) (w 0x564290851f000a 0x246e4d088fb8016 0xf1c4a087170df9 0x140c207849f0e6a)) (q (w 0x2fdc083833b1196 0x147c002807f0902 0x23ec00581590a42 0x2a743df41079236) (w 0x1cb6396879b0ffa 0x12fc35383f5194d 0xf1c37e80ed054a 0x140c3a1840f093e))) (q (q (w 0x2a743b880451196 0x148428f80050902 0x246c47d800b02b2 0x298c08380e101b6) (w 0x29443228b8087eb 0x1cb41fa820f0fba 0x246c08380db01c2 0x41e03f824302b2)) (q (w 0x23a21fac0771869 0x33c41e472d99ea 0x1ec4bf479b81aa 0x1c0462a883b0ede) (w 0x120439a879b093e 0x1fac3dfc819000a 0x56c290851f07ea 0x1cb4421800b1072)))) (q (q (q (w 0x218c36582908ffb 0x3843b786450f72 0x3b454a46cb81b6 0xf1c38086fd1076) (w 0x232c281840f093e 0x2c290851f0902 0x1dbc02286cb1032 0x1ff406580db01c2)) (q (w 0x20e40ad872d1086 0x14740028243020e 0x6cc0dd80a0820f 0x3f463883a30236) (w 0xa945a340a186ca 0x12fc3c580210dfa 0xfd400280eb01ea 0x120405087ff0e6a))) (q (q (w 0xf1c06a849e8d97 0x1ec3c580b10de6 0x1ffc39a86cb0236 0xfd400284810142) (w 0x316c4db875b0eba 0x148428f80050cd2 0x2c49882431002 0xa3411340a1820e)) (q (w 0x235a365cc11075a 0xcf419a87019202 0x282396c6df0d96 0x2004396881519ea) (w 0x41c3d8880b1262 0xd8c0ff40a18486 0xb1c0f483a2820f 0x3ac08d875d03d3)))))) (q (q (q (q (q (w 0x2c45888b3068e 0x7fe12180a102b2 0x3ac08d822703d1 0x22cc163818702ea) (w 0x1ea44a08a6883d3 0x46c60b84bb00ce 0xcec24088b301d6 0x2840ac81ff03d2)) (q (w 0x3b43ce41e98486 0x1427e822107ba 0x2e0454e41ff87aa 0x7fc25d479d8c8a) (w 0x120445988cb093e 0x7c20ffca630f3a 0x24043d4c1b500ee 0x294416187dd0ee2))) (q (q (w 0x15c40ff833b0666 0x7a406580db01c2 0x7a6050824302b2 0x7fe0f4815b1071) (w 0x1f420184710f31 0x3ac24c811b00ce 0x2842b888b30e0e 0x1e660f481ff0486)) (q (w 0xfd43f58cd30f7d 0x2c240870709fa 0x7a40ff87991086 0x127a0ffc2430142) (w 0x7fc06584810bea 0x7a6050824303d2 0xe8c45d81ef08f9 0x22c453383470bb6)))) (q (q (q (w 0x7fe396881483df 0x29a20f7c7b103de 0x2c2b889530932 0x7bc18881ff0142) (w 0x1f41ea8a4f0f2a 0x3ac08d84bb00ce 0x20043d884811166 0x90c050893114c6)) (q (w 0x202a0f7c1e90016 0x15c440a872d03d2 0x200449881ef0196 0x90c05081e90f62) (w 0x4b401086fc8143 0x3f407a87e50ed2 0x7a639887e901f6 0xf943d6864908bd))) (q (q (w 0x2a5425f83df03d2 0x2c3f48c5b0902 0x9340d741ef80fe 0xd3c46182e303ff) (w 0x2a541ef81ef0fca 0x316c3988481097e 0x7be005807f0fd2 0x1f9463e80ed0de5)) (q (w 0x90e165845f0536 0x19c1ff83c70c92 0x7bc07584b90236 0x56c3d6848107ca) (w 0x19a44db875b0fe2 0x1fa4005851f0a42 0x196c54f41ef80fe 0x15c44a787e48ae3))))) (q (q (q (q (w 0xf7c3f981af03d2 0x90439884bf152a 0x2c3ae81ee83d3 0xaa462287e483df) (w 0x140c46545f58536 0x24dc0f4840f0f36 0x12fc1ef85f50596 0x147c3d687e90902)) (q (w 0x1fec322800b0a42 0x90a0f4c07f03de 0x3ac3d687e907ca 0x2acc41487e48487) (w 0x103c3ad8243126e 0x19c1ff83c3078e 0x7a407584b90236 0x12040f787fb0c8a))) (q (q (w 0x147c28e87ad0fd2 0x2c3f8815b0a42 0x66455241e980fe 0x120454a87f30326) (w 0x7fa0f7c0fb0f5a 0xd3c46182e30aee 0x7bc49b89bc83ff 0x12fc0ff87e51566)) (q (w 0x56c28e87ad0902 0x191407d80450fe2 0x1e4c3538c4a83df 0x1f9407880b909ea) (w 0x1140ad851d0f5a 0x1c2c0f78bb501f6 0x1d0420787fb0e5e 0x140c28280450e86)))) (q (q (q (w 0x232c24f876909f2 0x7a406580db01c2 0x148428f87e90902 0x3c603f800b0fe2) (w 0x1bbc1e4870f0935 0x1440d787290e82 0x230c1718577049a 0xffa0f4c481097e)) (q (w 0x8e1e3849f0046 0x2820f7c3c719b5 0x2a945d940f181e2 0x2eca0ffc8b1068e) (w 0x1fec322845f0cb6 0x7fe3d687e503fe 0xf2424f846f08a9 0x6bc39487410dde))) (q (q (w 0x19bc2278577049a 0x23dc07686b3143a 0x12ec027807f069e 0x90e00588b30902) (w 0xf743f989db1549 0x14143fd86450f5a 0x32c5ac88cb09f2 0x90c3f281ff0552)) (q (w 0x3c445984bb01d6 0x28403f84810fd2 0x1fc0f440f18016 0x228400285210a3e) (w 0x1aba0f4c00b069e 0x11c1ff41ff8bca 0x24aa1e4c3df097e 0xf24153445586ea))))))) (q (q (q (q (q (q (w 0x2c29084810932 0x11c43cb42a7800a 0x11c2008b5b182e 0x1e6c11084bf01d6) (w 0x1407885210a3e 0x120400582a70936 0x229441242a7819e 0x15a403d85af0236)) (q (w 0x63c62a8a8d0f0a 0x208c0ad83f50c92 0x13d61e0848116b6 0x127a2bbc19918e1) (w 0x3c424082a709ea 0x225c49b814e854f 0x8bc0cc44f58f9e 0x1dc14881b903e2))) (q (q (w 0x1f743b8818f029e 0x17741a384c28beb 0x53c49b817718e2 0x17d407e835d09ea) (w 0x3f422a80db01c2 0x24dc12b81f086bb 0x6f42d781f488ab 0x23041a881ac89eb)) (q (w 0x318c2ee860d0afe 0x1dc27a882507ba 0xd743c2818f008a 0xd7607080db00fe) (w 0x10b43a1872f1342 0xa9c06588cb093e 0x148428f80a10902 0xa9e00280f10016)))) (q (q (q (w 0x12040f7879b093d 0x284005834f1142 0xa9c0f4c1e901de 0x28428f8521000a) (w 0x17d668e82a78016 0xecc240866904dd 0x1ec5ad878484df 0x208a359c11b07ea)) (q (w 0x56c35945758aea 0x15d407588fd0162 0x127c1e3804f0766 0x22cc24084bb0bea) (w 0x1ca22fac0f1054e 0x334c4d0835d0e96 0x32c24f88cb085a 0x12ec1d9800b0902))) (q (q (w 0x28415385f50902 0x12ec1d9824301e2 0x3c60508481054e 0x147c40183c90f35) (w 0x2c24f80f10a42 0x88451f42a78902 0x19c03d878b0162 0x305c08d878f0f2a)) (q (w 0x147c40180cb06bb 0x1ffc07e880b02b6 0x3c403f87e30016 0x200c1ae43c9854e) (w 0xd7607e880b02b6 0x196c63289291975 0x2d5459d880d0beb 0x1f8c40186a503de))))) (q (q (q (q (w 0xf0c1e380f100fe 0x1ace240800b097e 0x18142bb85c91139 0x1e54057826b051e) (w 0x1a9c6538c4b08d6 0x2e43c5807b006e 0x25ec25f86b30162 0x232c282835d01d2)) (q (w 0x2acc1e187430792 0x120424a80fd02b6 0x1fc3f188030142 0x147c28e87ff0f62) (w 0x3c4005880b0a42 0x1f8a01bc2a70782 0x12ec07887ff12f6 0xde03f80370902))) (q (q (w 0x90c28f852103d1 0x2840788803006e 0x120451e40378016 0x1f3c1b040a1806e) (w 0x2062074c83b112e 0x56c39640f18e5a 0x90e11482b883d3 0x8741c586ab0c09)) (q (w 0xc8415f81830452 0x1c9c24c803700fe 0x148428f842d081e 0xa9e1e383b10016) (w 0xf541ee8c6501d1 0x6b412486ae86bb 0x2d142bf860d009a 0x12fc2fa80e90bba)))) (q (q (q (w 0x141415386a506ba 0x1d04394807f0902 0x2c290851f085a 0x3f455980a10762) (w 0x162074c51d02b6 0x2cac1c54059868e 0xd865c68036835b 0x12c424a84d901d2)) (q (w 0xa8413740e98cbe 0xda110c3b10442 0x282137c48115a6 0x1ed407843c9854e) (w 0xf241b040f182b6 0x208c137882d01e2 0xb40c140e981d2 0xc8c34382bf0452))) (q (q (w 0xf262f2860486c3 0x1b7c359c92d074d 0x1eb43f38ab306ca 0x1c1e3f280fd02b6) (w 0x1fec38382a7132d 0x28407487f104de 0xdc03f84810a3a 0x3643798d328143)) (q (w 0x3a624f849b01a2 0x1d1417d836106ad 0x34cc3a087430e42 0x19a44db849909f6) (w 0x299c22780e904a2 0x120460284bb009e 0x34406c8cb684df 0x254c24e8c750702)))))) (q (q (q (q (q (w 0x299c027825104de 0x22c460288b30976 0x2c03f84810cd2 0x12ea137c0a1006e) (w 0x3014459849f1452 0xa9e05080370902 0x13c1d883210de1 0xd7417dc4810976)) (q (w 0xdc24088b30976 0xd5e153826f0142 0xdc05082fb1165 0xd7639989e485f7) (w 0x3c21abc35714c5 0xd5c41682a705f6 0x3c61ab882304de 0x12740508d531165))) (q (q (w 0x3c601b80f10902 0xdc17d8d49093d 0x22cc24084bb009e 0x13ec110426f8142) (w 0x334c33489b701d2 0x24b45d840e98902 0x243c36f8ab50443 0x1f9c0b380e90ff6)) (q (w 0x1fa401b800b04de 0x13c07587e50f5a 0x3c445984810976 0x3a627c80a100fe) (w 0xdc0748d490939 0x22cc24084bb009e 0x1fc07887f10142 0xb7c39888a2809f)))) (q (q (q (w 0x120425c83dd068a 0x10a41fe40a1853a 0x1bf40f7840f01d3 0x28425f802301da) (w 0x102424089a300fe 0x147c01b804f05a6 0x1c3a011c00b0a42 0xb4c20484811346)) (q (w 0xdc45980ed11ba 0x7ba011c023009e 0x126c005851f0a42 0x34416984091346) (w 0x13c2408023093a 0x1ebc46e40a1806e 0x8c24d849d0142 0x102424089a3053a))) (q (q (w 0x13c01b800b05a6 0x22441a383768017 0x16ec2df8b450d5e 0x319444840238b7a) (w 0x6ec2bd8890806f 0x13e2de85bb0336 0x16f42dd8b45006d 0xde03f800b0fea)) (q (w 0x16ec5a286971121 0x1fc00587f50b7a 0x30a424f40a18782 0x186414d80a10c92) (w 0x1fc3fa85bd0b7e 0x286005880f0902 0x2d1401b87b31771 0x13c14d85bb0046))))) (q (q (q (q (w 0x16fc30c829d104e 0x1fd405085bd0902 0x204a005c00b00fe 0x1f62011c4d716b6) (w 0xde0ba87b112f2 0x18fc027c0fd08bd 0x8c445880b0ca2 0x1d9c2c84023806e)) (q (w 0xffa050c5b100ff 0x24a42c640f19332 0x2c065802284df 0x241436d816c8047) (w 0x99449442a7902a 0xd1626b880a85f7 0x27ba1abcc8d0e31 0x11521b0c1871916))) (q (q (w 0xd840cc43778586 0x1dc14881b905de 0x3f407080db10ba 0x2d6c00587d90552) (w 0x113e52088a686c3 0x288a22ac11316b5 0x15aa24cc2cb126e 0x6e40bb83bf0772)) (q (w 0x8f406d803105de 0xb0c1808219045e 0x2a7c17781770932 0xdfc31f8a1f0ca2) (w 0xd8422a814f0552 0xb0e59f844e8063 0x2fc08080e110b9 0x120400588410586)))) (q (q (q (w 0x1c64083892a817f 0x186c48b43618672 0xc3c060885c889f 0x24ac17482190372) (w 0x61c69d81070c4a 0xd842278af1137a 0x1f6442082c3017e 0x2fe154800b0902)) (q (w 0x30649b8a411085 0x2e82161cb3116b5 0x306c4ec8719020e 0xd8631f86510552) (w 0xd821abc2a906ad 0xb0e05f82c30226 0x18fc1618113085d 0x12040604113817e))) (q (q (w 0xbbc0bb8a9f029e 0x30615480bf0ca2 0xd5c69d81870bed 0x44c17781770182) (w 0xaa401880bf0ca2 0xbec42a40318046 0x18d417485b1117e 0x202a05fc65105de)) (q (w 0x204c2408a41054e 0x8e01180310016 0x2f22018c63d02d9 0x62c4ee40c18b62) (w 0x3d407d885c8227 0xbc23a808482db 0xa240db80ad014a 0xbe49b833f011a)))))))) (q (q (q (q (q (w 0x127a153c34f071d 0x120414182a7026e 0x384049885c854f 0x14e409242c381b6) (w 0x98412d81f085f7 0xdec42e86cd00f6 0xa240f8435787ea 0xd860c787a7003e)) (q (w 0x7c40fc85af0395 0xd5c1a1807b045e 0xfd431582ab10ba 0x63c32482cd10ca) (w 0x56c2998c9318aa 0xe3e1e089d086af 0xc444a983571151 0x2fda1abc37f0d02))) (q (q (w 0x141424083571506 0x21721abc00b1116 0x113e1fa811b00f6 0xd5a22ac42b07f9) (w 0xc4437043578046 0x2a0c2828bf714da 0x13643ec848102ce 0xd5c42084b1092a)) (q (w 0x2af444a43578016 0x1e9c1b0802f0336 0xbe0ad87d9126e 0xa9c1e080830ad5) (w 0x1ec017809902a6 0x31540ad844f02da 0x63c3248a8d058e 0x2a5444a40838016)))) (q (q (q (w 0x38442e807709ea 0x229c0c784810106 0x2882041c00b18aa 0x5b403d802f02a6) (w 0xd3c62a815b089e 0x28440c782c70622 0x2c45384810106 0x20cc2878776805f)) (q (w 0xb3447f852f0a4e 0x20e368818f0c92 0x21640f8837717c1 0x1a6449b85d3036a) (w 0x19dc0c7864911f2 0x13e446542a78da2 0x217403b82a706c3 0x22a404180cb01c2))) (q (q (w 0x229c3ec882b005e 0x3532017c00b18aa 0xbc420816f1202 0xbe00588a70fb2) (w 0x222a041c5d50431 0xfba017c00b005e 0x2441b783771412 0x532153c937036a)) (q (w 0x6d404881f104ae 0x1a742ea85490432 0xb0c419436f8d42 0xdbc284850f0a8a) (w 0xa9c41882c90c62 0x38442e807709ea 0x19243ec815b089e 0x862153c18f18aa))))) (q (q (q (q (w 0xa9c44542c393ba 0xbc00584b101d6 0x8c0058357114e 0x20c454582c28047) (w 0x7d40fc8255126e 0xa9e07a8784805f 0x1594161c4390bb1 0x8f416143578ad2)) (q (w 0x2fdc54685690aca 0xb0e0c785b30c7e 0xb0a1b7cc830ac9 0xb0e01184811506) (w 0xb0c1bbc4d71119 0x1a4c2b242c38046 0xba2a2c2c7151a 0x308a017c18f126a))) (q (q (w 0xbc03d8077077e 0x12542d9818f18aa 0x8e16180230c7e 0x15a42b2803f1905) (w 0xb0e2ee8b44807f 0x189c315803f0599 0xaac0c38218877f 0x10f22fbc2cb058e)) (q (w 0x176c58e443d8b96 0x14741b687d68de3 0x8c26b88128e0f 0x18ec497470f8016) (w 0x8c387880a8e4f 0x1c3e12686ae8047 0x1cb6305844b0c09 0x181a397c5f30d99)))) (q (q (q (w 0x148425d473187a6 0xefc4d8474187c6 0x2a6a1dfc5b3031e 0xfa3a2c5ed0ca6) (w 0xefa3a5cbf71516 0x175411343bf8c7e 0x307a3b3c69b074e 0xd440d647718a42)) (q (w 0xc8c4e28ba6835b 0xf2613983c88eef 0x2fa3c9c5db08f9 0x28cc01140bf8376) (w 0x1e6600588a70f2b 0x1b323cdc5ed0775 0x2823d7c14d18f6 0x18432885590376))) (q (q (w 0x135c3cc40a198ca 0x1ece0f7849e8f33 0x862153c0fb054d 0x1ec4b747bf9402) (w 0x9540e547d78872 0x1f9e0fc81f50fcb 0x1e563ca87991119 0x13ee28084fb1219)) (q (w 0x2c823cccc651129 0x35c01147e98492 0x1fd62998aa88fd7 0x3023fec37505e5) (w 0xde452c48018c7a 0x19943268a2a9007 0x40ac5b30c7a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(4,1148555359906676919),(5,66527433515093),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,99517144834064),(17,761165517469425716),(23,1139538261221646472),(24,140754199961769),(25,10847144917140509089798),(27,824248351939559476),(30,554003234286264358),(31,9003056067342853505173),(32,68723839320112),(36,391858249034440711),(39,9076897063191639769236),(44,55313890766044538136477759),(46,126457663250575),(52,468418346409402375),(63,74357498236005668575559814),(65,1139541010336301218),(67,9408978994412750372918),(73,8191336267255999774855),(75,2251609940426824538008949281472556),(77,1148524020133838998),(79,8191223664072585445536),(80,9187518997881305768087),(81,104465886920839),(90,57430728615622984956411912),(91,122105418783589787358388268),(95,9372067512757542789270),(96,1153058410180960425),(97,57177759080465),(98,100067639189659),(116,468425493705179204),(120,73753035303646263608131592),(131,869299743725289634),(134,633902377621486702610177392800),(137,1139538264241578153),(142,2150170653798250262905154383044652),(143,1148555359436939457),(150,88859811269309687924940806),(156,1008909682771918902),(157,8818579617206003564694),(158,572014334193680422),(161,1153027619626958993),(167,103366375415977),(170,1148524020670759074),(174,7121298999747663904913),(178,3837386676580274069545),(181,144294180267714720978730915843553859092484),(182,136349576364152),(183,106115422920873),(184,121509256011858),(185,1153058410180968631),(193,1315075283132653572),(194,1315079681447600132),(204,105015642783906),(214,572024227247915055),(215,10847144907794660253702),(216,17614096576439003012277370320161398790),(226,819750800968704134),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(233,1040432131183288470),(239,69827377856572),(241,418867754385711137),(242,572013783363805225),(244,1139534413736255650),(245,7305658333200229924999),(247,262470492295739758674184388614),(254,4685891865225860669488),(255,69827176153135),(257,2555846082063747995674595553722390),(258,1806001728584532012),(262,68726725247027),(265,8265132206217455206452),(267,81917978779698),(268,102266259734690),(272,5192923322692747336685356793987216),(275,106115691282594),(284,9445872497403912102053),(289,490925348289396781),(291,3837386668333064380454),(293,30239925592079),(295,30240126828564),(311,628947897455209185316324098214),(315,631423777755100324211444867222),(325,869296994543485073),(328,104465886945415),(339,100065692647478),(345,837769598330101906),(353,572014334193713239),(355,103366241058964),(360,77380587377131808972079252),(362,1315111018065862660),(364,631421661655170046654875451540),(371,17614096554156082120668585983660638252),(372,104465886920854),(376,1107989974220185750),(381,1148540513009492114),(382,968378385771675798),(387,9445881522748866920621),(389,105015844151461),(390,9076897086833086128283),(398,8389361723),(418,16711581748),(427,9298258019017209249956),(429,38085074311363111413989420),(430,32038895686787773938122796),(432,121501874036756),(439,73753035303672658129092740),(440,75264709141079201391853694),(443,16913473660),(448,69825297096763),(452,16322454104337234301960198),(455,887277852243435580),(458,3837386668332997222408),(460,609138438938087858917432672390),(466,1040435979809554582),(471,117110136520868),(475,123153758470196),(476,887298196832829572),(477,117661570228358),(478,950348591616016516),(479,1153058408033067177),(484,572016533283807279),(485,1459212463857246212),(489,116561924366468),(498,135802303979668),(499,136354475966551),(503,126458200178887),(504,981902380739747986),(505,35738289143849),(506,92919471177863),(515,192422991355981),(516,1491011),(517,119989097627488584571437060),(519,15053020595190753755202),(521,923326993851793540),(523,1764733063250213232328779388829736),(524,932334193106534532),(526,32038674249289998237212676),(527,986377388634980484),(528,468430991934283783),(529,119860593524899),(531,123157584470148),(535,134152566628500),(538,633902378359595182180152098990),(542,309517956961044677848063229998),(543,547233879010451193577465774213),(544,76171071275208273185276037),(551,74959636536262336344899704),(552,38387453479846891496267846),(554,490949539155984452),(555,8523538511),(559,74357940741665912989597844),(573,15034097808),(574,1071984270166769830),(581,423386199232012307),(585,139654017433774),(588,604172774658078561908974436500),(594,1108003718115508390),(598,604181540181999570305777287332),(609,4685968447862754435134),(611,468400752277356561),(624,1153061707440464055),(625,19647332235249081842548777),(626,1148518521837527202),(628,7084351447509968093238),(632,628941247698974383220416757902),(634,1040424433662099591),(637,2535563671855448907461402672087084),(650,138553499295956),(651,1008923427472842921),(652,463901001746030614),(653,1652879341253935148),(674,77682819061747086083260564),(677,212945636320753039272520499204),(680,116561924366473),(683,140204712665261),(688,633901773675207343042540773524),(691,129757942939812),(694,172881056005563541084852520398541734068228),(696,1040432131384664214),(698,1008899235196092468),(699,100616858026146),(704,131407277514886),(705,9408979019154983493822),(706,495453140528382039),(707,68727664713788),(711,9408979025203169960124),(713,68725181653069),(731,50583239294981),(736,414377900465774601),(737,9076798001593164652694),(738,106115624304816),(739,1139540463667921060),(744,1639378441399271468),(747,9003029034199143522468),(748,138554371571884),(757,13503584176538181550126),(762,1144041311227461801),(763,73751411787511295856885908),(771,9298258019017209512132),(825,1148557008100139191),(826,77077544288009656045191330),(833,2535571103424693533490597085741062),(837,563003834994483255),(843,127006747828393),(847,1153060608667254972),(849,3837386676579804168214),(851,14905541229739265114162),(852,999887088273965119),(857,77380587377136757579727008),(858,77682892848727232232439986),(859,636378258290582980741996101810),(860,1148555359436914863),(865,119989023840511190087385094),(868,1153061708313116862),(869,9445602263832808669344),(880,77681785814336549386158140),(885,1751936540138848260),(886,73753035303646262333161492),(887,1769950938648330244),(888,131407545172048),(889,1787965337157812228),(890,1121526065158439108),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748447747163028619411),(896,77379554359466430687420578),(898,74355948493288903081893908),(899,1148555360644636767),(900,135252682399907),(902,3252503),(903,572024227046481959),(904,139104663568468),(905,3350807),(906,141304223744064),(907,391858252256043027),(908,869298644079460514),(909,141304359002176),(911,3219749),(912,3252517),(913,68725181661252),(915,140204713124072),(917,3252519),(918,59380607868976),(919,77078245480477032680243375),(920,76171329691788980860321924),(921,1769972931565568044),(922,47834259185671),(923,1783483730447679532),(924,9408979015306290380975),(925,1819512527466643500),(926,1842030525603495980),(928,572013783364026447),(929,14942340130748496445506),(930,9408979015306290381007),(932,1148522920622260386),(933,73753035240609068132671652),(935,3252549),(936,3318085),(938,963883583311110295),(939,26643054691),(940,27381252195),(941,14610298737421724516418),(942,103912372674645),(943,106115087212598),(944,3318111),(947,633901773896676347322995851424),(948,756685010740740136),(950,954843394345042004),(951,864771401797632064),(952,4686035992509705363511),(953,1143994578694602878),(955,563009331411722260),(956,37480722203628425615786028),(959,963850593599782998),(960,1148557008301686972),(962,819735405523927094),(963,1035908187637710950),(964,123155101302916),(965,810728206269186100),(966,1121499673590669445),(967,824251651279978631),(968,1153060604975915181),(969,1044962120431878255),(970,1135000021809946709),(972,9150476873902813282406),(973,9408915964910768808070),(974,76472859994756558921998496),(978,4989943235028163332652132758528036),(980,792729753027379335),(981,1148541065248850124),(983,631424986976103888759909777558),(985,2150158272886847717543904968589318),(987,90714071801906),(989,4563738641),(991,77078097870495643770126498),(992,1071984270166646959),(994,1153027620096835729),(996,57180980633648),(998,99515802632276),(1000,1148554809747972277),(1002,140204712927415),(1003,9298226493817871474821),(1005,968374537145360519),(1007,29140078370836),(1010,1035927981732978822),(1011,70126183859670450447646854),(1012,38085074315869460290175015),(1013,761165517469425685),(1018,140754602959031),(1019,35738289045525),(1022,9076622340865188479126),(1024,140754200354985),(1025,140204444147890),(1026,123159665344633),(1032,427889798859579414),(1034,140754199847038),(1037,35738154827793),(1038,2150098844208105591415721020260358),(1049,1117012568181407864),(1055,463918595878076423),(1060,887309742778802308),(1062,1116993323036344440),(1064,8560329705973257527462),(1065,100617461989524),(1067,35737819275296),(1070,1116972980930379896),(1072,77380587633871627382128813),(1074,1148555906575147156),(1079,314468205850253729818286137385),(1086,572025878461669447),(1092,9445881522748464619742),(1097,68725584339004),(1104,47832917008403),(1110,56631157776466),(1111,1035927977974374454),(1112,69827377741886),(1113,51682885672982),(1114,563009333223923780),(1115,572008835561537558),(1116,56631157776406),(1118,468410098126192648),(1120,69827176489022),(1122,51682885394454),(1123,34088551882774),(1124,9445881522748330311893),(1125,50583374045204),(1126,10134519894),(1127,119859049816219),(1128,141304224751680),(1129,141303955292224),(1130,869299194304921649),(1131,9445746381770133438626),(1132,126455112474729),(1133,9408979022452780179644),(1134,51682885673030),(1135,12950091770787864870978),(1136,1148524018187550862),(1137,11274977320),(1138,68723436593188),(1139,140202766753996),(1141,544996034964226096),(1142,140200014823574),(1143,140200014921878),(1144,572017632124526614),(1145,9445872513898734166197),(1146,9445881522748867313852),(1147,572024229194113079),(1148,9408979022453115945148),(1152,869296994543542434),(1153,9335178535359059820653),(1155,1116974629257904180),(1156,139104663273524),(1157,1143996227424780340),(1158,262470492037476332793191841836),(1159,9335065917328345809041),(1160,1098995419684708499),(1161,140754602696880),(1162,1148522370866495638),(1164,1747420847360221188),(1166,633902377437019264621860896916),(1168,59848580340445931772117127),(1169,633901773675207329297907171490),(1170,105007722922016),(1172,139654017376430),(1174,1139516821281816738),(1177,116559037759552),(1179,1139514621721690274),(1180,9408852891972372971662),(1181,1148524020133937302),(1182,9335052421375286984858),(1183,106112939622536),(1185,46733808001044),(1187,8560158544446727987336),(1188,968374537145335958),(1189,14429905059),(1192,88515048603696),(1193,69827377725500),(1194,571992890495352870),(1195,869298093920936096),(1196,32989040255012),(1197,8191336262859966857351),(1198,563000534983155732),(1199,45633759518740),(1200,572014334193623102),(1201,35737685065760),(1202,34088551882790),(1203,9445881522749001547998),(1204,262468981064678267941168398340),(1205,51131653275669),(1206,77380661402821424854696098),(1208,77380661434328480908484770),(1209,77378373754332164943773841),(1210,105007051849766),(1211,91812912316438),(1214,1139538264241840292),(1216,1010197458956893768208167018518),(1217,628940642424331266672850813070),(1218,130306959974522),(1219,9408663734191759048854),(1220,75566866777478066511241399),(1221,1107991623487602838),(1222,77077322904560024413290656),(1223,69827377856604),(1224,571992890495377446),(1225,122601385640006),(1226,76473634987712128990462130),(1229,69822679752751),(1230,35738154770464),(1231,17181909223),(1232,68725315903508),(1234,562985691106377760),(1235,1148555905367113890),(1236,1040432130579153043),(1237,30240126844950),(1238,68727664549933),(1239,4686036011750017957937),(1241,414377898519330836),(1242,73753035303646265017598037),(1243,563017029469773901),(1244,9408708777335999340706),(1245,5172638446277990141194655717916862),(1246,1098981675453816996),(1247,1040433780048076967),(1248,58337607564899076342235246),(1249,1098981675453817005),(1251,32989040254996),(1252,562985691240636436),(1253,4058752127206357917734),(1254,77380661164111952100982929),(1255,68725651431484),(1256,563000536661000252),(1257,9003056067342383816868),(1258,68725181440053),(1259,77380661164108104280064160),(1260,1098977826827509908),(1263,9408965512754617868478),(1265,1148553160883396798),(1268,47834460635158),(1269,77380661434355418943291456),(1270,1067458677488173236),(1271,135802303979684),(1272,1044959372659425413),(1273,57177356419089),(1274,100616454529047),(1275,9408979012004802216086),(1276,83016819294246),(1277,572014334193483838),(1278,68723168157716),(1279,75566940623001156706558099),(1280,1148553160883421371),(1281,8191336257911895941255),(1282,119861063303372),(1283,62871669684270893737582734),(1285,46733271146546),(1286,68725181423666),(1289,73753035303663852841246740),(1290,103907406004244),(1291,68727664451629),(1292,633901773896676362166604251298),(1294,572008833883758630),(1295,1121500773102297238),(1298,99517748904069),(1299,138551351550127),(1301,17047691390),(1302,1099005867595505828),(1303,130299510718512),(1304,66527701630993),(1305,68725315903541),(1306,4058752127208035762198),(1307,77380661434355418943291554),(1308,633901773896676369313228562610),(1309,1099005315826131108),(1311,57179302404104),(1312,68725181661204),(1313,69827176489054),(1314,136904701427878),(1315,631419243840446821342454792354),(1316,77380070868302693309612176),(1317,58337644489923968843964578),(1318,9372062950879570657340),(1321,140754200461543),(1324,136901949841586),(1325,314470321470415540720478142508),(1326,468430991665971238),(1327,119861197521100),(1328,4058752127206894788649),(1330,554003234286264390),(1331,69827377872990),(1332,57179168186376),(1333,14647138180723541983236),(1335,8486312973522206081076),(1336,869294245764472994),(1337,1040435979809603759),(1338,3837386685926659637270),(1339,69827377668156),(1340,4990022472863264745527480802885670),(1342,1148524020133937318),(1343,727940178971584252433408524311),(1344,1035944471051493460),(1345,81922005573714),(1346,9076843046387410083975),(1347,69827377815646),(1348,614092617205154558101236809894),(1349,124807187701924),(1350,124806717800596),(1351,130303671771268),(1352,468418346275381265),(1353,1040432131183132807),(1354,56630687973398),(1355,495453140528324646),(1356,9408695262138332397718),(1359,1107986125795221654),(1360,38387232159450402621153321),(1361,69825900970001),(1362,1040435979809628310),(1364,140754602934455),(1365,77378373754334914192621728),(1366,572016533284118576),(1367,12148162693),(1369,999899734335553686),(1370,9445602261084432236694),(1371,571992890495279125),(1372,1148524020133961878),(1373,486445939729899561),(1375,9445881505701805949078),(1376,954842291477291049),(1377,6494006103054195196039),(1379,1121500773102297223),(1380,8052374130474456311964522525278231),(1381,633902378396380561943999946914),(1383,633902377325937933076073472041),(1384,9150684068624542793892),(1385,68725181661237),(1386,35738288914449),(1387,106115154362518),(1388,69827377872958),(1389,17114259637),(1390,1130537662727880868),(1391,77380587377132908953485472),(1394,563000534983155748),(1395,25390246427791075900964868),(1396,1148522920823586978),(1397,9003002017000365129797),(1398,103908211294240),(1399,7047444454062500708488),(1400,1098981675319574661),(1401,468422194566078471),(1402,9445881522749001416894),(1403,752191854459879465),(1404,9445881521099733065823),(1405,58830851940393),(1406,490949539357368390),(1407,9150454357554480742416),(1409,118210453495989),(1410,140204712845505),(1411,563009333223759925),(1412,45633893752854),(1413,1338799984786681399450123550998534),(1414,9445872510600199241915),(1415,8191210140627239051399),(1416,108313439215748),(1417,3837386691973973729321),(1418,1153061709319749815),(1419,67623992074276),(1420,247725470047715335),(1423,14905446628856040955950),(1424,38085074315869460290191404),(1425,1153061708313116847),(1428,9408965508355497582782),(1429,69827176046639),(1431,77380661294707545201705110),(1433,69826370871355),(1434,30239858483222),(1435,33539064520742),(1437,468430992672219143),(1438,468430992672809039),(1440,1135029716073300092),(1441,1139516820879220900),(1442,495453140528414807),(1444,69825297080375),(1447,134702322122836),(1448,9445872513900345000045),(1451,968378385771700374),(1453,100617462030484),(1454,69826370846779),(1457,486445939729899537),(1459,571992890025566240),(1460,981902380337037398),(1461,9408947493957323702462),(1464,1153061708313116865),(1465,3837386668332527419400),(1466,9445602264933595480209),(1467,68727664771137),(1468,140202162446514),(1469,6493974569610130817159),(1470,906210193905181372407999758382),(1471,77078245480477032680317118),(1472,134153036538019),(1473,1130537659036631188),(1474,9076798001593969074199),(1475,4501446951832817950743),(1476,9445687834975312445456),(1477,609136625549358428175966994566),(1479,77380661420849021262217422),(1480,35737685082132),(1481,572008835561693263),(1482,463904850171019311),(1483,463906499438460975),(1484,463901001544548359),(1485,468430992672694351),(1487,423386197419933718),(1489,42374132388109497791028127430919815206),(1490,9408961004756541432034),(1491,563017030878896181),(1492,104465885880343),(1501,1099002564899086405),(1502,69825901346878),(1503,1076457629264707728),(1504,38085074455495893286748226),(1506,468430992404308006),(1507,103366241132692),(1508,1153058410180968679),(1509,626471412470925673997553410196),(1510,77380587633871627113431205),(1511,136901480038575),(1512,1099008067021627556),(1513,720658413684662405),(1515,104465886789671),(1517,1148557009912316094),(1521,8191210153272293900423),(1522,69827377668149),(1523,52232909922324),(1524,1153061705090981983),(1526,463901001544704022),(1527,549493036112338997),(1528,46733606690866),(1530,1153060609606779068),(1531,103366241099924),(1532,46733606707253),(1533,99517144924307),(1534,981901280825409620),(1536,47832447107091),(1537,139654017433777),(1538,5704802357),(1539,1153061708313141438),(1540,1153061708312993982),(1542,1783483730447704105),(1545,1153060607593390268),(1547,92918800089233),(1549,1121499673456427156),(1552,495453138984640553),(1554,9408970018003512787175),(1555,6308945987),(1558,77380661420850670529659086),(1559,35737819324436),(1560,4362584081),(1561,81917978796085),(1563,69827377815614),(1564,9445881507354093682848),(1565,1040435979809603750),(1566,9408911461862038323398),(1567,571992890830938160),(1568,9408852908469007302810),(1569,1153061706366836926),(1571,571992890495377430),(1572,60480119242769),(1573,60480119382033),(1574,138554371571901),(1575,562985691106394148),(1576,83017289097266),(1577,71939646596776409689276550),(1578,12148088979),(1579,105007723020336),(1582,170161456337575601869779096912309474443270),(1583,2576128490155799620174094440783916),(1584,73753182904654541010337960),(1587,563017030610559046),(1588,15089819494550180372486),(1589,959366236768223379),(1590,9408979025753060155582),(1592,12752183462),(1595,252559716987521837668862312452),(1596,563000534513369133),(1597,16040902799),(1599,292763115857453076),(1600,623995532613715829136049635461),(1602,4464607518428148080678),(1603,1098994319703179412),(1604,631423777755100336306609701014),(1607,129757942677573),(1608,1008906931979468932),(1610,15033622660),(1611,631424986976139899957829845014),(1612,1148554810553598177),(1614,549493036112338963),(1615,9408979025203304448222),(1616,57179973738535),(1617,3837206520499544596488),(1618,9445881521099733999809),(1620,10256777048639016419346),(1621,69826371084375),(1623,2576128491667288936085707345477676),(1624,1153061709319823535),(1625,9445872513900345000109),(1626,1022438075987951764),(1628,74357719601440899416244374),(1631,262460819745340580137078677510),(1632,136905774579814),(1633,123159933731020),(1634,262470492037476332790507159556),(1635,14161494171),(1636,118211661512887),(1637,163426221028544491710826299398),(1638,1062977068563013765),(1639,572024230133956687),(1640,51682885648463),(1643,105565801316527),(1644,68725181481013),(1648,14905446623357811671084),(1650,495453140528324630),(1651,4095641109555126394930),(1653,130857387352233),(1654,17613609726801645310645872814238875652),(1655,12282282047),(1656,722988416932649641539545645060),(1657,463904850171043881),(1658,81922005590101),(1659,32040297801484556246286402),(1660,562985691710398512),(1661,136903829078220),(1662,468430991934488644),(1663,135252212596902),(1664,9445881521099197178046),(1665,623995531359215644281723519140),(1667,1787996129121157170),(1669,68726725271643),(1670,68726724976693),(1672,20771378196846996932004104412875571244),(1673,1319612968828518444),(1674,68726725238869),(1676,1639378441399312428),(1677,14610393324560650289196),(1679,2150158270771006118243477641109550),(1680,68723839320109),(1681,60480119504941),(1682,9335065917328211706016),(1684,1639378441399410732),(1685,105007723020320),(1686,563017031013433421),(1688,14905541226988472623148),(1691,6752183940747769995358),(1692,74357498236005667501957255),(1693,9076667379610442629270),(1695,468400752277233669),(1696,243207025469734916),(1699,7181320242),(1702,1139534413736353968),(1704,319785261900906500),(1706,172881056005563541084963187352185109266436),(1707,243207025671061508),(1708,1153027620096893088),(1709,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23023c9c3d50f25 0x15fc306819b19de 0x20662ee83dd168a 0x15dc0c5828f03e1) (w 0x206444a457780fa 0x152455988278bea 0x3f400586d11152 0x994174482982b6)) (q (w 0x22540dd8ceb0bea 0x20a44454831915a 0x19bc52148298016 0x127c0f7883d8a3e) (w 0x1d0454a80ef01da 0x3c22747418902 0x15a44be803f07a6 0x15642d7824f02fa))) (q (q (w 0x125406b8741112a 0x1e540ad864110b6 0xd3c628800b0046 0x2c3ca86df1082) (w 0x125426c8023053a 0x1e54414882b0962 0x1b44445400f8016 0x2c3ca800f1152)) (q (w 0xaf418f8182801f 0xa2410c444f8576 0xf543cc4289851e 0x21023ccc4bf152a) (w 0xd2405b482983d2 0xcd41138aaa816f 0x1b2e0ac86cb067a 0x20ac00584810f31)))) (q (q (q (w 0x1e660118bf90016 0x2acc00588271151 0x20ac3fa815b0a3a 0x113a3fac0eb0016) (w 0x127c1e386f90e4a 0xa7407780ed0fd6 0x73424087990fea 0x222c007885b0046)) (q (w 0x1f54418400f8016 0x22cc075800b0902 0x113e005888b1056 0x15642d7817d0dd9) (w 0x2fe422746ed849e 0x20a43ca8023001e 0x2c3ec87951116 0x113e0918218801f))) (q (q (w 0x3f405f88191109 0x1e5436d86cf111e 0x1fac5c84799801e 0x1e644118023053a) (w 0x1e5436d868111a6 0x2fe44114799801e 0x206626b88848feb 0x143d940c18182)) (q (w 0x209e07780ed0f67 0x1204290851f188e 0x208a011c7eb0046 0x3c01887eb89ae) (w 0x22b406040318f32 0x3c31d84810046 0x205401887990f2a 0xe9a011c00f0f32))))) (q (q (q (q (w 0x1f2c3654031844e 0x1e563cc84d70183 0x1e543ccc4d71071 0x20560c08d548f2b) (w 0x1fc2414c0ef107d 0x21bc25d483189ae 0x215626b87ca907f 0x20c242cc2571245)) (q (w 0x1e5424083dd107e 0x21be529888490c7 0x218c448c63b09ae 0x227613581dc90c7) (w 0x19945e486511049 0x20942d68818904b 0x1aca412c8630c76 0x56407e83651566))) (q (q (w 0x135c3e588dd0a3a 0x218c41283dd0fd6 0x155c0aa48258f32 0x2bd2451c6c710c7) (w 0x30b2452c1551326 0x236c289841b09da 0x135c33b863b0b1e 0x163e28e88ac89db)) (q (w 0x1f2c19e84811149 0x15bc27683dd09ae 0x22465158891092a 0xa740ac8a150ecd) (w 0x193432887e1105e 0x18ec06b88910c4a 0x15044b34825904a 0x1b142338af49123)))) (q (q (q (w 0x20943cc48a58cee 0x306c3188bcc904b 0x1e4411348bb858e 0x230e08b8766917f) (w 0x1994405863b1175 0x202a45dc4d70c76 0x135c45d88d38676 0x20340f287fe9177)) (q (w 0xf943f1c7e3102e 0x1ffe45d86510c9e 0x1ffc3f1c33b0fc5 0x1ffe45d864f0ca2) (w 0x203669288bf074d 0x86433d82ab1471 0x95c4058b810f22 0x18ec33283a7075a))) (q (q (w 0x205e26b811711a6 0x1ec440581670ecd 0x1d9c5c088c28ecf 0x1f8c40b86250c76) (w 0x1ffc40b864f0ca2 0x13b23b3c8250f2a 0x13b624a87270b5a 0x1c1c36285ef14dd)) (q (w 0xcec3d8892d02aa 0x19dc32684ed067a 0x1e6441284810ece 0x1cf44c044ed91a2) (w 0xd9438486b28e0f 0x7be1d881ee8d67 0x270a1d8c7df1039 0x25b2384c199126e)))))) (q (q (q (q (q (w 0x2bd41bd8937060e 0x1d9e26b8886860f 0x58401844ed89da 0x18ec36e86648063) (w 0x1e563cc84ed0b2e 0x1f3c2d486cb0fe5 0x13b42cd86dd0c9e 0x166c27647e38f2a)) (q (w 0x1e543f1864f1076 0x1e560ac8d5889db 0x15aa3f1c1c310b9 0x1754116892302e2) (w 0xeb4018825702e3 0x1ffe32087d9074e 0xa743ff83111415 0x41a3ffc00b0902))) (q (q (w 0xe9c1d6825702e2 0x3f455a41718c82 0x20ac0b8892d102f 0x15643ec84810ffe) (w 0xc20b8c1670016 0x204c19d8d4d0f22 0x22543ec888b02e2 0x222a018c4ed0016)) (q (w 0x1f6411341718dbe 0x2c0b880308fff 0x1b2c3fc403189da 0x22ee0be8a3a904b) (w 0x13b43ec85a91049 0x209601884ed02e2 0x160a45fc3c11425 0x160e431892d0bde)))) (q (q (q (w 0x7ca461c5ef0b19 0x63c0898901137e 0xc2468c55902de 0x205a018c8250b4a) (w 0x35c4e3481782b2 0x234e0b3888a904b 0x1a7c27c8c8f0935 0x16d43ff822d0466)) (q (w 0x120446983a7075a 0x3a469c1cd0ade 0x234c46ec7f90b36 0x234e276889b0062) (w 0xeac57f8071147d 0x5642d183dd0ffe 0x234c19e833511ba 0x5c4276889b0062))) (q (q (w 0x167c005417189da 0xc60188171066b 0x233a0b8c26f0b21 0x1ffe0a681450a52) (w 0x203a469c5d311e9 0x16fe2df85bd17de 0x230a3a5c18f0e95 0x203e3298219137e)) (q (w 0x2104461c5a50015 0x32e2018c4ed0062 0x6645eb44ed8cb6 0x318411a856491bb) (w 0x23ee5fc882a91d3 0x2ba23c9c19b0f25 0x6641d248fd86e6 0x24164738b1491ff))))) (q (q (q (q (w 0x245e36d86cf111d 0x318248dc34f19e5 0x2ab248fc6990c5a 0x10ac3bc49238b3a) (w 0x16b40b987f4924f 0x5ce018863b09ae 0x104420d85131431 0x327c5ed8c2d04ca)) (q (w 0x22141ee84bb0a3a 0x18ec24084950f96 0x2062289c64d0cee 0xd023fac481115a) (w 0x19dc47c8cb30602 0x1fd428e8bdb06c2 0xc431d837f0a26 0x5ce0b98a2b01ae))) (q (q (w 0x21ba1b0c3c70df1 0x249c61045138ade 0x6641818a588feb 0x1a6434e85d50682) (w 0xd1c46043038c76 0xc0c318866714b2 0x1d0441188cb09f2 0x1f2c4438513110a)) (q (w 0x5cc31d837f109e 0x6fc3fe41738062 0x5ce26b81728607 0x5ca289c2350ad5) (w 0x16b445f417381ae 0x120431d849f0ab2 0x29623fec0310642 0x22fe0cc8219055e)))) (q (q (q (w 0x22fc10d87790c09 0x11c43d181571566 0x232c07e85031842 0x1474290851f1046) (w 0x22142ee88ad0e82 0x213c3e588870ffa 0x245c36d86810902 0x35c018827f0b52)) (q (w 0x1b6c3f8474182e6 0x5ce1a2874102e6 0x25a36dc5ef0f81 0x4ec00440978bbe) (w 0x23ea09dc37901fa 0x204c44580310faa 0xae23a0c1731152 0xc8401847c182fe))) (q (q (w 0xc0a3fec1731026 0x13cc1f843038cb6 0x14c40a480c7818e 0x143c14d88330c72) (w 0x12c424a8bf10a12 0x31c18744f38062 0x2fc247dc2af1312 0x23ec10c83030536)) (q (w 0x12c424a86a10baa 0x23ee2ac86410062 0x20cc2e985490d31 0x31c0a485310a52) (w 0x156432084950c72 0x20ce0ad80fd0cb6 0xd041e085d50a25 0x23ec41982af093e))))))) (q (q (q (q (q (q (w 0x1f641bf84b109e6 0x196c24085590c82 0xe2c0ad80fd068e 0xc43fe888b04fe) (w 0x13ce0b988130ff2 0x1d0a289c06b03b5 0x34c446584fd0a06 0x19ec18182190436)) (q (w 0xe2c07e84f30c62 0x115c3ec885b1136 0x1fe43a087fd04fe 0x34c2279c1730062) (w 0xf0c3a183f318fe 0x2254456851f093e 0x1ff44e3882b09e6 0x226c240874108ae))) (q (q (w 0x1fe4018881310b6 0x204c06b84f382e6 0x1d442e474182e6 0x24413383988ffb) (w 0xec5884267812a 0x232e1548aae9067 0x3292153c0fd054d 0x169c57d48fb8db2)) (q (w 0x24ae1da8968922f 0xe52497c5991559 0xb4c04349318b42 0x17de5c085f6810f) (w 0x117a482c7d51209 0x1b6448e445f885e 0x24e00a8092923b 0x234221ec5b90879)))) (q (q (q (w 0x19243a548d18b5e 0x25e2dd80968e97 0x10fa12fc25f04cd 0x6a412342678956) (w 0x10be2178498848f 0x6c2003c0070259 0x11245c9412d87be 0x10fe19d879c8363)) (q (w 0x24a24cc32f19b1 0x56404f40938836 0x4b61d9812c813f 0x28621d9c5b90d05) (w 0x1c9a255caf50e72 0xc1a341ca2b0b5a 0x14cc18347398a3a 0x1f2c39c88ac8f3b))) (q (q (w 0x18ec240881909ae 0x1a0c51586cf0c9a 0x2f3c384468382e6 0x18ec15487cb14b2) (w 0x3312384c4d71046 0x23da39cc46f00de 0x128249ac1ef0cde 0xfec0ee49418266)) (q (w 0x15a42e4817d1576 0x9fc2d483c10dea 0xe2c4a083908deb 0x16b42ac827f0dea) (w 0xc4384834f0c76 0x1bd40f288848deb 0x1a0c41884d70e12 0x28405f468382e6))))) (q (q (q (q (w 0x16cc3938a2a8143 0x28440c40bf8d06 0x208c35284b10b36 0x1d9c01140a189ae) (w 0x2212050c0310142 0x12042cd880b0dda 0x1a0c05f80a10c76 0x1bb42df80228ddb)) (q (w 0x2fc05080310902 0x1512011c4d70d06 0xbc0c783bf0232 0x16cc01180a18c76) (w 0xbca011c4950d06 0x23fa05fc6250c62 0x22522a2c5590226 0x1f6407e85450b36))) (q (q (w 0x226c279800f0b2e 0x30bc01844f38046 0x8c279882b1026 0x1516011888a89e7) (w 0xbbc57880db0fc5 0x15c432d893708be 0x12f445680eb112a 0x16fe15486450fb2)) (q (w 0x16fa341c22b0c09 0x8c279882b0902 0x64c0cc8be28b7f 0xb2c57880db10ba) (w 0x56c55989370592 0x15142df851d01fa 0x19143ec882b0552 0x15422a2c02309e6)))) (q (q (q (w 0x154634b802f12fa 0x22cc07780ed1269 0x115c44d8481093e 0x8c01888a90a8a) (w 0x1bb624088268b7f 0x228417181a10f65 0x12042df851f0dda 0x115c2a2834f1136)) (q (w 0x151601188a90062 0x16a41fe873907fd 0x22542ac85508b7f 0x15460c785970b36) (w 0x12542a287f9001e 0x151601184f31136 0x5b228dc51b0bd5 0x1e744fb862b155e))) (q (q (w 0x1bb636886450fb2 0x151427980231116 0x194407e845e8047 0x8c0b980cb0c76) (w 0x223c55b882282e7 0x8c01881730fe2 0x191418341739116 0x1cba183c6cf0c9a)) (q (w 0x2f12279c54106f6 0x17b45d245458a3a 0xc1a37ac5590b5a 0x12043a0886f0b1e) (w 0x222c367863b0f96 0x9fc0eb417382e6 0x1c2626b8172860f 0x1bb638486ed02e5)))))) (q (q (q (q (q (w 0x24dc44a858f1565 0x3f44ec82cb11fe 0x1fda2c7c7d90552 0x22a42c7882b069e) (w 0xc413f87410dda 0x8c065848102b6 0x190438487f902e6 0x8c06b88128063)) (q (w 0x202c06b802282e7 0x1254050402389ae 0xc42d980310046 0x17da050c1730047) (w 0x15440504173926e 0x226c018800f092a 0x1684442400f8046 0x169c3f840238fe2))) (q (q (w 0x189c31a82ec8063 0x1546461800e8143 0x282091c12309ed 0x19140b944f781fa) (w 0x24dc586821882e7 0x187c34e458f8c8a 0xabc40745f78c5a 0x6ec3a48c3b0c6a)) (q (w 0x1c263a880b68ddb 0x236a393c3671149 0x2184464472f8b06 0xbba39cc6430cee) (w 0x2d9a3a0c17902ee 0xd440ff475184da 0x196c3a088fe8ecf 0x1f8e047814c8f3b)))) (q (q (q (w 0x143c5fe48198a62 0xf342b548278a12 0xeb2430c6430ba6 0x86242cc3a710b2) (w 0x11bc30148b384ae 0x15640c889f091ff 0xe662498398926b 0x250618a83250e75)) (q (w 0x147c243866f09d5 0xc64195873a89d7 0x1b4429984aa928b 0xaea255c6770ca6) (w 0x1e4c478494d853e 0x23c62398bfc8f27 0x182222ec45d0b29 0x9f40ee494f88de))) (q (q (w 0x6400e83b892d3 0x25be1e883cd0846 0x102414e817f02d5 0x944517497985a6) (w 0x12ae32084aa92f7 0x31da4bfc3cb07fd 0x2644077827f04e6 0x1a24c9cc47187e)) (q (w 0x121c25e406988e2 0x73c0d749978a3e 0xc843fb82b91336 0xa7400286ef0e52) (w 0x346a0d7c991069e 0x11bc30586090b9e 0x122a2e7c75b181a 0x6744b2448b8912))))) (q (q (q (q (w 0x1ffa4ccc3551323 0x3f40e949a38112 0x1d9a4d8c2bb0536 0x1fc415d83b10c22) (w 0x1e2419080451362 0x134c0028887111e 0x1d9e06580dd01c6 0x30c24d4c0f71351)) (q (w 0x305c63887a3068e 0x1ac37c49b18376 0x75c0ed8d310302 0x48410c819b0436) (w 0xac4064830305e6 0xd1c32d80b1091e 0x22427881ea8193 0x27b2181c1c300ea))) (q (q (w 0xbcc34e8699055e 0x33437c49c5817e 0x5fc0358d310762 0xd4419081d703b6) (w 0x330c047814493b7 0x27142858511119e 0x844ed819b05e6 0x1e8c06483030f12)) (q (w 0xe2c0a88153068e 0x26c43f8827f12c6 0x1b9c2d280fd0642 0x222c44387cb111e) (w 0x190c00284b109a6 0x3263b3837f0cb6 0xfac2ca846900c9 0x37407187888607)))) (q (q (q (w 0x196c158898a81bb 0x76c14087a281c7 0x1e8a3b3c06700f2 0x1d9c08d816313e6) (w 0x1fc40cd80e30f12 0x2b5c0e180dd0376 0x38e56b81bb0062 0x12f42438a6b0b9d)) (q (w 0x20e407e80e28ecf 0x38e06484d31116 0x38e07184d31015 0x264a4c5c6f91289) (w 0x3b419089c701a6 0x223c002856f188e 0x205427a88e29327 0x221c00288a11363))) (q (q (w 0x317a4e2c17d008a 0x253e28f86ab129e 0x9ac4a7848b1361 0x115c4e283470746) (w 0x221c00281190b4a 0x894188804502b2 0x93c0be89c70632 0x92439e49b18196)) (q (w 0x3004450848b1302 0xa7440a848901da 0x260612789c7044a 0x2c624d8c9b101b9) (w 0xa744c089c581de 0xf0424784ae9303 0x1ec23884030f12 0x305c08d87a300ce)))))))) (q (q (q (q (q (q (q (w 0x278637c86a693bb 0xb7c45081a1096a 0xd4c59b8b5d0702 0xa7412781811302) (w 0x1bcc27585ce8703 0x34c0668129026e 0x141c081298632 0x115c2d28137910e)) (q (w 0x1a9a4c0c29d138a 0x2d7416f86b1096a 0x205437c83530ce2 0x253a353c29d138a) (w 0x228424586b1839e 0xa40bf86a71802 0x26044f2c9c70572 0x190c00289dd0fe2))) (q (q (w 0x16940ac829d110e 0x28ec471498188ae 0x271c127838102fa 0x27762a88887000a) (w 0x1004025824b1315 0x1e8c0338471013a 0x221c0028c170236 0x2714094404b853a)) (q (w 0x4bc09a804b0fe2 0x34c14e8887000a 0x1a9c3f8404b819a 0x33402582b91176) (w 0x260425389dd01a6 0xa744438643000a 0x115c2d289b102b2 0x240c518404b8aa2)))) (q (q (q (w 0xa4c48087a30cf6 0x1a0a04ec26b0f96 0x31da094c94f0d56 0x122c3b384c107be) (w 0xc4446a8128826b 0xe7c04e4129868e 0x2763e586cb03e2 0x99a253c17f0d61)) (q (w 0x7c4146809d0526 0xae40be84a711c6 0x66c01081350252 0xb843c4835506a6) (w 0x3ac07a811505be 0x15442d284570096 0x221c32180050ade 0x12e41c8159053a))) (q (q (w 0x115c2d28045026d 0x142d2845713ca 0xfd43f8829d110e 0x20e40ac89b10096) (w 0x222c44788231326 0x38c2a884d31016 0x27608383a48097 0x271c15c8029035d)) (q (w 0x34c37c40e3853a 0x13540254129819a 0x4d62a4814c8097 0x1e3c08d807b0ed9) (w 0x74c14d82bb0196 0x97c04141379352 0x2fc15787ff0d42 0x1564320865b05e6))))) (q (q (q (q (w 0x75c0c089da8107 0x268c66b8398817f 0x2fc0cd82f30106 0x12c40a9879f1032) (w 0xdfc3e1886d000a 0x9fc40380fd0cb6 0x156443a85a7068e 0x20e2a8804b10d2)) (q (w 0x209c40c81530f3d 0x6be01a856a817f 0x66c0ed80470091 0xec414d861705e6) (w 0x2fc04140498576 0x9fc1c583470726 0x21a419081370fda 0x12c438880701fa))) (q (q (w 0xc8407140838aa2 0xd3c4508c4701de 0x207c2a8856f10ea 0x154402588070106) (w 0xc4436f87948107 0x38e0948944817f 0x1fb41c08999138a 0x2fc40f829d0d96)) (q (w 0x201c3e1886d000a 0x7a205fc5510dbe 0x1eea094c5510f86 0x19042ac8a311776) (w 0x1e7c56084c702fa 0x169c43487c3121e 0x122c1a98706826f 0x1a9c24480ed1142)))) (q (q (q (w 0x271c15c802902fe 0x4dc40f829d1332 0x1fb44368005017e 0x154440388690252) (w 0x21c443a8083106a 0x21a40ad85510096 0x21a426b85510096 0x1c9a041c5510096)) (q (w 0x2fa45e240bf8cae 0x18a431b82ea8253 0x74e30984ba826f 0x15aa133c1870591) (w 0x39416842f3895a 0x123431c438182b2 0xe660bc817b0846 0xec633b837b1431))) (q (q (w 0x330a1fac0e50595 0x16fa211c50b0a22 0x300406585df15d6 0x68c4e289c714c2) (w 0x1612253c3dd053a 0x19cc4f5851d0bb6 0x221c42784a71046 0xc443e5872f110a)) (q (w 0x155c321883911b6 0x330c24684db1072 0x108c10988c90ba6 0x84e3f8888f0d02) (w 0x3ac0ac8541165d 0x68c3e5829d05c2 0x202c19d83f4894f 0x22143158643094e)))))) (q (q (q (q (q (w 0x208c3f888a50ca6 0x218c0188213017e 0x20e444785570f96 0x2fc0608838817f) (w 0x7041f585948183 0x243c23c42138be2 0x129e03887a287d7 0x12b62d4859b0fe5)) (q (w 0x20fa263c52f0e89 0x68c1ee85ab14ba 0x1a642e98bfc8a17 0x16161a9873a8aaf) (w 0x281a358c07112d1 0x512055c0ab0476 0x5641d44707860a 0x8bc14a472786da))) (q (q (w 0x1d160b183aa8e5f 0x2d423b3c0fd15ad 0x183c456478f8cce 0x1ec23ddca430f2b) (w 0x17cc59147f39702 0x190c2b045f3926e 0x1ffe1a689788ac3 0x334069838b0572)) (q (w 0xd0414e89c705ea 0xdfc18888871016 0x29c419856885eb 0x19c0be855508d6) (w 0x24c40eb857d1576 0x22142da83dd0346 0xbd449b808d1962 0x54c3d189051046)))) (q (q (q (w 0x5443e5865f0c86 0x2fc3f8827f15da 0x174c2e487390062 0x310a17ac88f1192) (w 0x335c39780ab18ae 0x1fc413f837f0622 0x1e8c04785410be6 0xbd4288842302a6)) (q (w 0x2fc13f8aed02a2 0x2ae3f887cb111e 0xbd6521878f125d 0x24bc2e485b5123d) (w 0x17ce32f86430ade 0xa043d182270e89 0x22142f9873984d6 0x1f2c19d86a50096))) (q (q (w 0x1e3e3f880ab067a 0x33406981a50df9 0x1de40bf87df03ae 0x32ac304842b081e) (w 0x1ce441fc5dd125e 0x108c222804b110a 0xcf419d880b0f1e 0x1f2c443884f0d02)) (q (w 0x2ac35280310fe2 0xbd4290883e8e73 0x32444242f58d02 0x202c61f882305ea) (w 0x221c427865f0c86 0x20e43f8827f0d4a 0xc418880ab0e72 0x14743dd88848193))))) (q (q (q (q (w 0xbd607e814d0ae2 0x5440a987a3011a 0xe2c1c98823068e 0x1f2c0648937187e) (w 0x20e413f80ab0622 0x2212064c7f10e72 0x202c41f85718096 0xc4443884f0d02)) (q (w 0x1fc441c827f0d4a 0x1ce40648423088a 0x23c17a478f8156 0xd1c0a881530f46) (w 0x30fc1c583931046 0x324211878f126e 0x2ac39c883904fe 0x2ae3f887cb0622))) (q (q (w 0x176c064c3471811 0x9fc19086050716 0x172401887f1017e 0x19dc34e842311ea) (w 0xbd60558643111e 0x612064c0c90715 0x1cdc0eb8721004a 0x6162f081a31262)) (q (w 0x61444286531121 0x208c0648325062a 0x221c30285db146e 0x2fc2ea827f0f96) (w 0x172401887f105ea 0x19dc34e842311ea 0x2fe0558643111e 0xa041a38b750f45)))) (q (q (q (w 0x17742f986af04d6 0x1754333804b110a 0x1fc4321869f0d3a 0x32605f86a50156) (w 0x61605f86a50095 0x9ac14087c50f45 0x11140c28885107e 0x1a0415a80c90846)) (q (w 0xc43f88887109e 0x2212064c0bf0156 0x330c3c48213125e 0x19e406f80e70b1e) (w 0x17242ea85d30c4a 0x1a7c34e85f70ac2 0xe0206fc7cb0c86 0x32441c880b0f96))) (q (q (w 0x39402740c99072 0x17244978570809f 0x32413f80bf0d4a 0x2212073c2b50fe2) (w 0x108c2228185107e 0x1a0415a80e70d3e 0x2ac0188887109e 0x1fc4064827f017e)) (q (w 0x616237890c81cf 0xc9418a812709d6 0x221c427838b0722 0x9fc1e48abb088a) (w 0x4e217ac5c9069e 0xbd617a813981ca 0x2bbc04a80f50299 0x19c28e84190f46))))))) (q (q (q (q (q (q (w 0x23dc109815102a6 0x2a84442839103ba 0x1e9204ac34f0f96 0x2544118199084e) (w 0x64c0cb8219010a 0x199c33d82f302fa 0x1a6c312862d0c62 0x13e4288842305ea)) (q (w 0x190c073880b01be 0x2fc05580310f96 0xc63f880c904fe 0xe4c1c6827b016d) (w 0x2ae4bd86a0812b 0x2fe0998131057d 0x46a064c20b02b9 0x9d41c940df80ea))) (q (q (w 0x3241d240e7864a 0x5f456840c986ca 0x182c0ee83c10b92 0x9d614080711522) (w 0x78a091c48d0245 0x34c4e341e38266 0x16bc01742f58642 0x3b4205438180fa)) (q (w 0x102e3698b708793 0xf2a1d8c3b10d91 0x109e20083fd004e 0x1c0c37784890e2d) (w 0xff4200802700e6 0x9e00283dd0842 0x15fa1fec0290305 0x167c44c456187aa)))) (q (q (q (w 0x2cec1c482b88ae3 0x22e430b86130912 0x2ea42bf4389915a 0x208c2f9c365146a) (w 0xf743f8880b0a16 0xc438a85dd1072 0xcec53081388bef 0x1c5441c85dd0bee)) (q (w 0x4e61ee87f10062 0xd341a4806f12f1 0x33cc4988c0103ae 0x147409d45f78346) (w 0xc841c9838902a2 0x9fc2fb88230cee 0x1fc44058887110a 0x4e4018837f0dce))) (q (q (w 0xe262d2865f110a 0x53426d808f12dd 0x149407583470a3a 0xb74456856902ae) (w 0x5f43d1876505c2 0x1bcc30a86130aaa 0x75c2ef807100de 0x24c42108c010afa)) (q (w 0xf7442781a314c2 0xad432183b704fe 0xdfc37386a50712 0x221401887f10272) (w 0x134c32f85b50b4a 0xe265848a948273 0x1cdc37c83c91731 0x302312c349016e))))) (q (q (q (q (w 0x25fa060c4d30e2a 0x1cc1ee862d88de 0x1d3404a860b02a6 0x1be413d82290e06) (w 0x33431286ef0dd6 0xc8417a89c70572 0xd344438005039a 0x1ce2a88421053a)) (q (w 0x15ac04ac3d10f11 0x13dc0c585d513fe 0x19dc3e5864309ca 0x208c17ac2910cae) (w 0x2c2a039c34700e6 0xa7445084210642 0xde417a44e5839a 0x223c03984e51046))) (q (q (w 0x134c09c80c1000a 0xb6c2bf40738b4a 0x13962ee82f5946a 0x13de1ee85dd0be5) (w 0x13dc41184e512c1 0x134c039883907ba 0x15dc1a7882289cb 0x1e8c306819b1182)) (q (w 0x17746258b450afe 0x1cc09c87cb07ba 0x1ea2039c4d309ca 0xf44366878904b6) (w 0x108c66184af0a72 0x1396321837b09e6 0x223c2ee834f0985 0x18ac318863709ca)))) (q (q (q (w 0x20e42ba82cd02e6 0x145c0728a8d10c2 0x1f2c4058c55031e 0x4e42d280730c86) (w 0x134c442407389a6 0xd441c5407380e6 0x24dc11c858e8273 0x19dc3298c6c82e7)) (q (w 0xae41a487fe8473 0xa7419087f7019a 0x130e61788871a7e 0xc3a272c69311d1) (w 0x28041578a070282 0x86414a846b0bb6 0x174c2ea860b0c0a 0x1b6c27286a10b92))) (q (q (w 0x1b4c32986770ab2 0x12ec6a88c968283 0x52423f851d0d76 0xa5632983051312) (w 0xf441dc807516f5 0xd0411a823b0ad6 0x335c349872f052a 0x194c2ac89ff0da6)) (q (w 0x3f402586770c86 0x1eac004423580e6 0x181425785db091a 0x1a842e485d30ab6) (w 0xd1c3d18141046a 0x1fdc066815102a6 0x19dc3e5864312c6 0x9fc69f84c31046)))))) (q (q (q (q (q (w 0xc4039804b0e36 0x1fc42d587f11016 0x8d405580488283 0xd1c0c087a301fa) (w 0xafc0a881530542 0xc844b182bb0716 0x1f2c443884f0c86 0x1c6c13f86530cee)) (q (w 0x202c01880730096 0x504024c8230fe2 0xc438d827f0986 0x12c3f885ab1016) (w 0x150436640ab80e6 0x17b4190838b068e 0x50632986770846 0x2ac0658c330091))) (q (q (w 0x12c38d827f0282 0x16ac01880731016 0x2f2c16340498fe2 0x2ae19d864307ea) (w 0x65c10c82130f11 0xb1c15682ab0326 0x1f2c2ac83f507ca 0x1cc32180ab0846)) (q (w 0x39402488390676 0x3ec0a240ab8092 0x65c2478cc7077a 0x330c4b78861095e) (w 0x1ae412f81510a72 0x24dc1c9837b09e6 0x190c2588311066e 0x2ac02487cb0ab2)))) (q (q (q (w 0x50603986530cee 0x176c47386b90f7d 0x17242e985d50c0a 0x19dc32981410d42) (w 0x197c32186e704fe 0xdfc01887cb00e6 0x5063f885ab0156 0x15ac04982ad0129)) (q (w 0xe440c9815105e6 0x1b3450083470432 0x194c2f688e709e6 0x1a5434786e704fe) (w 0x50428884230d22 0x1cc2ac865f0c86 0xdfc02480310f96 0x12407287f10156))) (q (q (w 0x12c35280c08063 0x1f2c039883911a2 0x17b40918cc28093 0x239c4b686cd0d22) (w 0x156432188610aca 0x84432986770f96 0x1cc14e87b706e6 0x2543768822812b)) (q (w 0x1f2c405804b101e 0x1cc2ac85af0226 0xbc03b87888097 0x24d4024804b18aa) (w 0x134c03980310b5e 0xc61e8856a805f 0xc2024c27f187d 0x1bc0ee4031832e))))) (q (q (q (q (w 0x21ec26788868097 0x16f42dd8c8480e7 0x2ae4af849c812b 0x33b2060c43d0d0d) (w 0x48e16e8113833a 0x1437984ff0eb5 0x2e6c22481d28283 0x162c03181c483a7)) (q (w 0xbc41b41c58b1a 0x205c3594213906a 0x20c435850b103e 0x1b2c47d88e310ea) (w 0x201c26788670f86 0x106c1f5423589a6 0x102c43a4295882a 0x238c30186a70bb6))) (q (q (w 0xae406980cd0d96 0x1a6418885c9138e 0xa7411a861b0d3a 0x11ac4038295103e) (w 0x24cc41a855311e6 0x16943e1886d000a 0x134c43386790a12 0x22244354235899e)) (q (w 0x9fc61085f70bb6 0x12ac435429590da 0xa5423c8099004e 0x8d43e184150836) (w 0x134c2d284cf10ce 0x14240ad855308d6 0x1a6437883b0852b 0x16943e182951212)))) (q (q (q (w 0x154c235867909a6 0x238a14ac50902b6 0x1a642e48abb0702 0x11e44358083169e) (w 0x1a0420a841b12c2 0x133c43385090cf2 0xd3c269887508d6 0x56c2a9829510ea)) (q (w 0x142426985a5046a 0x8f42278148846b 0x190433c86991432 0x19e45fa80fd0f86) (w 0x207c0ad80fd1566 0x8d628484d3046a 0xa560bc817b0c71 0x3e43f800f0e21))) (q (q (w 0xbce01785510ed9 0x21fa187c5290469 0x134c438433789ae 0x64c08383a68683) (w 0x1aba1b9cb430676 0x176c5444381807a 0x15443e143b187aa 0x169c43f43b98f8e)) (q (w 0x2ff21dec4d70fde 0x8821f5cb690aa2 0x1b7c56f890f102e 0x252c1dc422182ce) (w 0x88626982210773 0x1e84238864104e9 0x135c2a887ef077a 0x14341dc8adf121e))))))))) (q (q (q (q (q (q (q (q (w 0xef60b386df0442 0x88428683b906e5 0x21aa1b9c1670dbe 0x2b043cf80831546) (w 0xfd62a888750fda 0xdcc1fa83bd10cd 0xee436f8adf121e 0x59c04382210a1a)) (q (w 0x166c67e4087899e 0x17b41f48c3c8443 0xee62e68cca86e7 0x1b9a1dec6c10925) (w 0xfd634f86a10cee 0xbf20b4c1690159 0x84414b42fd86ca 0xcb43e0440b8416))) (q (q (w 0x1d5c5c384bc8847 0x94421e873709be 0x22c45218b490bc6 0x113e2e6866914ce) (w 0xa8c34584b505bd 0x7fc61b87570e76 0x137462f875b0e86 0x10c4334844f0a42)) (q (w 0x154440f44318b9a 0x2c41b444f9042 0x1236238827488f3 0x123e39e877b0ba1) (w 0x13b2255c5ad0ad1 0x81c0df83a504ca 0xe9626b8868837f 0x130e336866b0879)))) (q (q (q (w 0x137e2ed85450d99 0x139651a8af90981 0x13b62a8802f10d1 0x1642279ca7103e1) (w 0x340a285c17702f6 0x5d40bc82090c7e 0x1f414c4511842a 0x5c10481f30fce)) (q (w 0x16cc107817702ea 0xd5a294c56f0533 0x824340863d0b5a 0x1d021abc17b02ea) (w 0x6c3c28651054e 0x1f32153c0170022 0x18fc16685110aa2 0x1f1c0ba801702f2))) (q (q (w 0xb4c294451189a2 0x1da2294c7d9054e 0xa9c1a7852919e6 0x5c288878b0ede) (w 0xa9e3ec801b0022 0x1f642888cf30f15 0x144600b80110036 0x4a61ee81290afd)) (q (w 0xd1c09486d50f95 0x1f1c0d1859d0a22 0x1f64153877309a2 0x4a600b80110036) (w 0xb4c09482990f59 0x1e12094c7d90ade 0xa9c3b981291006 0x4400b87d902f2))))) (q (q (q (q (w 0x13543b641298036 0x1f3c1ab87dd0aa2 0x1f6426887c70252 0x4a600b80110036) (w 0x1dfc14cc4cf0f95 0x6c00882f3054f 0x1fa1abc7dd002e 0x1fe0bd8177002e)) (q (w 0x106c23281250295 0x1f2c0ad8c5308fa 0x2b6445885db0a3a 0x5c10a817b02ee) (w 0x1e141be834f0036 0x1fc329865b0fc2 0x85410783570532 0x5c00887cf0ede))) (q (q (w 0x134c3e5407f8036 0xd5e005876d042b 0x5c008801b0b2e 0x121c26e84ba86fb) (w 0x3a621680e888fb 0x1fa288c601084d 0x1fe14c87c706fa 0xe6214cc8df0a45)) (q (w 0x167c1ab437d8cfa 0x1fc008801b002e 0x5e41d7407f8252 0x44153412982ea) (w 0x1fc153c01b002e 0xd5e2e9856a80ff 0xa7406880d90a95 0x11942348c888733)))) (q (q (q (w 0x1b0a234c14d0caa 0xf842bf452981a2 0x121424e45458356 0x1f622adc0d10aa7) (w 0x8543e1833510aa 0x27d451a4215854e 0x273a2bac5dd186e 0x32c3f9849d0622)) (q (w 0x163e4e7849c8aef 0x5d40bc85770599 0x19143f945778f62 0x28b22dec7b10676) (w 0x15942ec817b02ea 0x17ce1bf807e8ba3 0x5ec0ba82090ba1 0x17244b7856a8413))) (q (q (w 0x17de30185ed0ba3 0xdf620d841506f9 0x5ec0ba85db0bed 0x8543c3441b8c8e) (w 0x190e1a98b5c8bef 0x19e61e185cb1169 0x6c00b80110bed 0x10ec21980ae8bef)) (q (w 0x16f43dc443387a6 0x8222f9c2b50be6 0xad42bb42098b2e 0x17cc3ee87c30a0a) (w 0x132c3e545778c92 0x192410445778aee 0x2c094876c8cf7 0x215442e85f30cf6)))))) (q (q (q (q (q (w 0x17ce00b801b0022 0x442f985770efd 0x163a2bbc0170036 0x1dac29145f38a0a) (w 0x26bc61f45238e7a 0x142a33dc669069e 0x8243e7861b04de 0x5ec0bb85970b32)) (q (w 0x4442a885d041e 0x30ea107c0170036 0x1e141b2817702f2 0x1fc00b801b0022) (w 0x1e1c1ee857482f3 0x1a1c218878502f2 0x1f4c3de81770d12 0x83c3ee87e10cd2))) (q (q (w 0x4442a885d05e6 0x1e2c19780170036 0x217417987dd0aee 0x5c00d801110aa) (w 0x191c1be841a82f3 0x1b640b08c38841f 0x826323820884df 0x12a425186670529)) (q (w 0xcbc13784f90d12 0x5c00882f30fba 0x116422e42958036 0x16521bec17b02ee) (w 0x11ac1be83bb041e 0x8543e78653052a 0x1f2c0bd81770412 0xbcc25885770f16)))) (q (q (q (w 0x6c008885510ba 0x5de0bc807f002e 0x21740bb88c30f85 0x6c008801710aa) (w 0x107c52f401b854e 0x5de00d84130832 0x19e20bcc5cb0d09 0x984249417b8a02)) (q (w 0xeb2104c5910b16 0x33ea107c3a70616 0x6c20f84130832 0x2c502876c852b) (w 0x10640bb8b690b4a 0x217400d841f0826 0x56c0494295852a 0x183c25f42a78a62))) (q (q (w 0xdf60dc81f085e7 0x104e3e485e314cd 0x1cf421e83310d0d 0x2ae402f8a7c8833) (w 0x3843bf405f8552 0x4043bf441b81b6 0x1d43bf441f81ee 0x1ec3bf445980f2)) (q (w 0x35c4a1445d80ee 0x167418344a397e2 0xc8c4ac43078346 0x142e13f8cf88953) (w 0x15de69d82af0431 0x88e11582230725 0x44a33cc55910a1 0x1734346468f8636))))) (q (q (q (q (w 0x8dc41943318662 0x1a46194881a846f 0x12ae31e85590955 0x1a5610f821d057d) (w 0xdc62ac8cc106e1 0x15d234fca490d89 0x15a22bac57f0336 0x1ace0c885650fae)) (q (w 0x44a063c0c70619 0x9e4305430d8546 0x44c17046b98b52 0x2e62360c617090a) (w 0x195445146c39676 0xb9426446cb8da6 0x8ec04242e58c6e 0xac408482ee8477))) (q (q (w 0x1d3c1e541098cba 0x18b631684008dab 0x1b1c50c826512cd 0x17741c046db8cee) (w 0x124a376c34f0703 0x10ec1e9449384ca 0x18c4175403b8076 0xee221dc6570d9a)) (q (w 0x1a24346860d0d86 0xa742cc89c7019a 0x111c0e946c3865e 0x40407b876c83a7) (w 0xc0411788b2888f 0x121c24485be8603 0x26b430884228de3 0xeec2308b7e8e07)))) (q (q (q (w 0x217c017884688c3 0x159411e82ce8e23 0x34e238bc6490326 0x265238dc65b07da) (w 0xf3c1ab472f8922 0xd5e32481970026 0x175e32481930bad 0x192408387191385)) (q (w 0xaa40808a928e73 0x1d9446582948ecb 0x196c07b845e8ecb 0x163a3b4c7650c92) (w 0x1d922c7c5050652 0x1a823b2c76901b6 0x2a234dc69b0a9a 0x2672054c08f08e6))) (q (q (w 0x7ac3d147698652 0x202450688808ed7 0x154443f476d90ce 0x17ec357476f90e2) (w 0xc8c3348ba70716 0xc2e157830a8ee7 0x2032027c64b009d 0x1e160b0833b0dbe)) (q (w 0x150e20884150a85 0xdc23c3c61112a9 0x3ec06f43718b5a 0xb2c156829481bf) (w 0x1e2e1638649032e 0xb823c7c6170e69 0x1152019c2df0066 0x3a437c898f078a))))))) (q (q (q (q (q (q (w 0x11562f48a5b0e76 0x12d41518ce70d15 0x22841c4851f08aa 0xb4c20485bb1162) (w 0x11523d2c42107ba 0x1aac24588ad090e 0xf7421087a506a6 0x115616984090b76)) (q (w 0x3a44c7842b15f9 0x22c41288a668f4b 0x1eb61a780408f57 0x209a007c63b001d) (w 0x14cc473463b8a1a 0xef613283bc8f63 0xdc23dbc105083d 0x192c48843718ade))) (q (q (w 0x99e19c82668f73 0x5ca0afc15f1031 0x1924018417382ea 0xbf608782fc8063) (w 0x11a239cc3630e71 0x16e424744698a82 0xb0e2cd82c2891f 0x25823dec01b165d)) (q (w 0x3f406447bf8b36 0x1f062d08a608193 0x14423e2cc2714d5 0x16a42e745118bfe) (w 0xe6600283988b9f 0x12321dac3b50d81 0x16a413a448d839a 0x208461f883684eb)))) (q (q (q (w 0x167c44b46c19106 0x1f4e2d387fa8f9f 0xa523ebc03503f1 0x33dc30c47dd8026) (w 0x63c1b747e19a8e 0xdbe2ac86490d2e 0xcb40ef822912b1 0x103c33484188fcf)) (q (w 0x21ac2d087ec8833 0x19ac26e86888fdb 0x20d4461883689bb 0x40c3c447f39082) (w 0xbdc16f40f981f2 0x38416347fb85f2 0x1544017886a8fff 0x20365f382989007))) (q (q (w 0x5e2407c44d10f9 0x4c44a94179885a 0x1124533412f825e 0x9442bf442d8896) (w 0x230c45344498492 0x21cc46188808897 0x1bb240bc4d3099e 0x18c447746ed8346)) (q (w 0x147c29081ee9033 0x1a8e0d186a2904f 0x63c0b7890103e5 0x11862308a469067) (w 0x112a41fc2b114b1 0x13c2225c88d09ae 0x97c13283bb00c2 0x1cc2231c92908c6))))) (q (q (q (q (w 0x2e2c20884f1801a 0x2e2a104c5590412 0x2e5c31248518776 0x215608989548c4b) (w 0x826104815908c5 0x118e33e85390d8d 0x53229cc1810df9 0x205c44645438a86)) (q (w 0x205c26a88a6902f 0x2564071824e902f 0x21860ab80de90bf 0x321a43ec61d1705) (w 0x12140f748898c42 0x2246250849d0906 0x2202451c2a91291 0x21cc22588b3899e))) (q (q (w 0x205e4468817116b 0x32a245cc5051121 0x12142078c5f0e26 0x1a42389c6170906) (w 0x185458946918506 0x8644d389889177 0x13242c486cc9183 0x232633b86e88b13)) (q (w 0x184c1708b850af9 0x1bda468c61708fe 0x121465448d5869a 0xa8c17f48db8c2e) (w 0x1ae2338c67106a6 0x8fc54746b98b9a 0x201c461880891bf 0xd1440984d3099e)))) (q (q (q (w 0x119402e43459016 0x11dc22d809280bb 0x1d405680a5086e 0x178c45c40938112) (w 0x116e022886710f6 0x116c35687c91171 0x1dfc02280cb10f6 0x9ac33480db01c2)) (q (w 0x2702232c0e510ce 0x59c344845b0622 0x119433488670a0a 0x36c070877f0196) (w 0x6f4419445b81ca 0x169c2cc87ef10f2 0x1dfc22d87c70b2e 0x29a0dec0db01c2))) (q (q (w 0xa5c239808b08b2 0x142412b8b69010a 0x10fc1d387910a1e 0xcec36f8d4d10b2) (w 0x1f1c0de88170c8a 0x59c06d80e10efe 0x10fe38c8344837b 0x2da20b7c16f0689)) (q (w 0x8d222dc5090a1e 0xcec1a242358a4e 0x149c2978b688677 0x89c38c8bc688cb) (w 0x19f4363436986d2 0x1e3c4e244778ca6 0x1884314845e8a5f 0x114c0ff890c8c43)))))) (q (q (q (q (q (w 0xd12314c8b10d5e 0x21941a246ad8eca 0xc36152830c8e33 0x21ca3c7c0f50529) (w 0x2232403c8810896 0x20262a8848115a6 0x91c129480b90d2 0xd5412585e90352)) (q (w 0x6a44cd8252848f 0x92e1aa824b0bd2 0xa52129ca4b1065 0xcbc0ef45e981ee) (w 0x219624c88669027 0x22e644188c310e9 0x15602b805505d1 0x21aa473c311074d))) (q (q (w 0xd12474c8791186 0x13c1a248f39606 0x77c11482be809f 0x94c0a74903865a) (w 0x200e401887884a7 0x762482c4ed10ed 0xd74458417f82fe 0x15940cb8c6086bb)) (q (w 0x104430385d907a6 0x162c10381c10776 0x7162ac81c50b1a 0x21a21ddc5ad06dd) (w 0xf3c009458b8932 0x24263088ba68c0f 0x2452293c52708ed 0x6c42482950562)))) (q (q (q (w 0xe945198876921f 0xd141bb84d709aa 0x1d963f584d10eca 0xe943f5c55110ed) (w 0x13443b284d709aa 0xd8e1b18a728ecb 0x1b322c9c5931219 0x193c2f68541184a)) (q (w 0x156435983ba9223 0xe921ddc6610b62 0x285c68845b189aa 0xeec4ea83448d67) (w 0x20042d884950eca 0x135c43b43bb8d02 0xeec1bb85511003 0x1341cc43bb8b62))) (q (q (w 0xe6614e82df05ba 0x8221ddc4d10775 0x16b44cf81c50dae 0xb4c327863d0ab2) (w 0x125434083bb0eca 0x21a2104c4d709a2 0x8242d8491f89aa 0x16c63f588688413)) (q (w 0xddc26a84d709a2 0xc3417142098412 0xc36169840905be 0x1d94515834f0f31) (w 0x1fae62587a28f33 0xaac4ad8a031489 0x1cc420a83f10d6a 0x214435d8015001a))))) (q (q (q (q (w 0xb4c3278559038a 0x71648886cf0eca 0x12040e28ad30689 0x1354330887710d2) (w 0xddc1a384d10cc6 0x1e6426b899f0d9e 0x13c21f8c3bb0412 0x12ac2b288510872)) (q (w 0x18f42ac85ad0dea 0xb4c32782b902fa 0xa7443488770aa2 0x1af40e244158eca) (w 0x18fc43785ad06e2 0x1a942b78415068a 0x21a42a883770652 0x20e426884d510ee))) (q (q (w 0x21ba0e2c3bb0412 0x15bc19183450c7e 0x71410486e51072 0x1fc41f883f30d02) (w 0x71610488390776 0x247a104c29d09c5 0x134443b43718aa2 0x7160e2837706e2)) (q (w 0x6400e817707d5 0x4e287850d0026 0x1a3a0bbc4d70389 0x7161698409065a) (w 0xdc64e689b912e5 0x71606880d90389 0xdde046837b0295 0x20da1ddc28103b9)))) (q (q (q (w 0x8c404243f18652 0x1f72118c0ad014e 0xa6200cc01d0032 0x154441b401d8cde) (w 0x14ec4b34299906a 0x90c34344158bda 0x10a404b4243865a 0x2352255c6050c16)) (q (w 0x268422544e38692 0x3332286c55109e3 0x2cac30442338466 0x14ee2e584268a1f) (w 0x1f8a2d6caf10689 0x133c3f745ed8a82 0x1fc441887f91186 0xd5420c464f91c6))) (q (q (w 0x2b643218d2d0a42 0x19863348cab14ce 0xd12337c4dd0a49 0xab41a2468f943e) (w 0x1ad63c68344855b 0x118a35ec61d15b9 0x179428746cf86f2 0x227c017886c8a1f)) (q (w 0x24143c280828deb 0x1f0c43147658962 0x18ec60980188f1b 0x1e3445289050a4e) (w 0x12c436985830ca6 0x149e005802f0f86 0xbc29387c30ec9 0x14cc55f45278016)))))))) (q (q (q (q (q (q (q (w 0x24ba3b2c0eb10ea 0x87458b478d8452 0xc7c1118393174e 0x1f7623a88f08f33) (w 0x100a3a5c5af0e95 0x12fa0bcc17908de 0x112437887e10172 0x34b41fc83fb0de6)) (q (w 0x17940ff850f0b9e 0x115c33485ab0402 0x806002806f00d6 0x173e43684d3110d) (w 0x263c2e785070831 0x1422b8201087a 0x1be405c8d068403 0xfe435c873b0e6e))) (q (q (w 0x12ec3dd87ab097a 0x80420684870a3e 0x14037806b0cd2 0x61e0c383448403) (w 0xd12159c2b50565 0xb341a242c98592 0xbc61788344859b 0xd12165c2cb0689)) (q (w 0xce41a243338666 0x39607283448673 0xd12167c2cf0689 0x19241a242c7858e) (w 0x36e06d8344881b 0xd12070c0e10689 0x19141a245cf8c7e 0x191632583448c7f)))) (q (q (q (w 0xd12162c2c50689 0xaa41a2418d831a 0xb0616083448553 0xd12155c2ab0689) (w 0x64c1a2418f831e 0x65e0cb83448327 0xd1219fc33f0689 0x26f41a24649928e)) (q (w 0x117e22f83448c97 0xd12062c2b50189 0x2b6c1a246f19572 0x1e463c883448f57) (w 0xd123ddc9d90689 0x25c41a247f9926e 0x214654f83449063 0xd12431ca250689))) (q (q (w 0x2a2c1a2486f92e6 0x22965468344913f 0xd12168c2d10689 0x2d5c1a248d597f6) (w 0x23c65c4834491c7 0xd120a1c1430689 0x2fdc1a24911958e 0x1f363e683449253)) (q (w 0xd121d7c3af0689 0x31ac1a246ff8dfe 0x24de5ad8344926b 0xd12429c8530689) (w 0x145c1a2494398aa 0x1f463e883448a2f 0xd124a2c9ef0689 0x24741a248cb9196))))) (q (q (q (q (w 0x251e5528344923b 0xd1216cc2d90689 0x4341a2409f813e 0x1a5e34b8344821b) (w 0xd12217c42f0689 0x26341a2414f829e 0x252e4eb83449293 0xd1200fc01f0689)) (q (w 0xefc1a243e587ca 0x99e1338344877f 0xd12041c2b50105 0xc41a2417382e6) (w 0x13ce27983448063 0xd12094c1290689 0x17c1a247b98f72 0x1ce639c834480bf))) (q (q (w 0xd123c2c7850689 0xd5c1a245d78bae 0x1c5e38b834486af 0x1db21b7c36f0689) (w 0x1e2c1a242b5856a 0x1e2e45183448edb 0xd12419c8330689 0x22241a2487d90fa)) (q (w 0x1ffe3ff83449113 0xd120dec1bd0689 0x106c1a2425384a6 0x188631083448837) (w 0xd121b4c3690689 0x1d2c1a2437186e2 0x21c40bb886a868b 0x228e53b88b88e97)))) (q (q (q (w 0xb424a7c5a70775 0x106a4adc0cb01ae 0x256c44882d1008a 0x219c36f87c710f6) (w 0xb4622d844509f2 0x60c2d282710a25 0x1d0c4868725034e 0x212c43d88910786)) (q (w 0x127424184a1005a 0x26cc41282250632 0x116c22282d101ae 0x21c433844f09f2) (w 0x18fc19d8858834f 0x190442c42d18dbe 0x11160d386df0f8e 0xb4422283111049))) (q (q (w 0x113c43387c7034e 0x228a0d3c161010e 0x22e40de89290622 0x69c40387c71292) (w 0x18a2168c86702c2 0xa7415a444597ce 0xb4641081a705a2 0x228e07585330f79)) (q (w 0x201a4a4c16f1201 0x256e43381a70a0a 0x3ec0ee8067127d 0xb1c3b6826b02fa) (w 0x169c18881bd0b8a 0x1a241a382d10fde 0x69c403866912b6 0x14a402382e0837b)))))) (q (q (q (q (q (w 0x2052023c29d038a 0x1274127848500d6 0x11e3348689008e 0x1c4c216880f0801) (w 0x76215bc2b7093a 0x11c15b824f038a 0xd541a98737037a 0x8ac410884b10f6)) (q (w 0x1fbc2d386690d12 0x256c4c785cb05a2 0x11e0d3880710ce 0x259418d81c50889) (w 0x6f6458822b0cd2 0x1864065829b0595 0x18a43ac848317ce 0x19a4425887b0e7a))) (q (q (w 0x1034458822b0622 0x2cc49589e0856f 0x6841d985e31a7e 0xadc3fd82f9166e) (w 0x30dc2fd85e3037a 0x11c35788b103fe 0x1a244c785a70b96 0x212c43d866912b6)) (q (w 0x219c41081a7100e 0x228a023c2d10fde 0x10342ac856b0326 0x22e40b083c10db2) (w 0x201a059c5c9008e 0x44a0dec1a7063a 0x126c250848501aa 0x219c425887b0166)))) (q (q (q (w 0x68c43c822b037a 0x2ce16887ef1042 0x2cc0e288db0939 0x1bec43381a7100e) (w 0xb443f7819d0e76 0x6f4115887b1042 0x185c06a8a408167 0x21ec05982df061a)) (q (w 0x219c41081a7100e 0x2ce11582d10fde 0x185c24e80cb1239 0x1f1c059896505ba) (w 0x11c45c88671042 0x47c43c40b38622 0x83433382dd0346 0x69c40380b30d0a))) (q (q (w 0x22e416887ef1042 0x69c4038505008e 0x32c2f940b390ce 0x219c3e3891d023f) (w 0x11c45c81a7100e 0x96c6808878837b 0x199c16e83ab0346 0xdac28286890c22)) (q (w 0x201c3e381bd087e 0x219c4108161034e 0x22e436c82d10fde 0x1a220dec0b3008e) (w 0x1d64336868b092e 0x108c0d086fd0226 0x33cc4e380d901a2 0x2cc0de829d12ca))))) (q (q (q (q (w 0x69c403884b10f6 0xb443f788671042 0x21e416c8d008167 0xb8424e81a30196) (w 0x1a2430886670c1e 0x69c40387c712b6 0xb443f788671042 0xd1c02388b90db2)) (q (w 0x125c30c41bd8166 0x19b463486890eb2 0xb8408981a10346 0x271c06c80d10846) (w 0x212c43d81bd053a 0x219c41081a7100e 0x58447382d10fde 0xd1c02388b90db2))) (q (q (w 0x5841d341bd8166 0xd1c02388b90db2 0x169c24641c58166 0x21bc3d0869f0c36) (w 0xc4428286890cce 0x201c3e3865f038a 0x1fbc4338161034e 0x11c45c86d905a2)) (q (w 0x1be2023c0b3068e 0x180439d840107b6 0x1a24346866d0986 0xb5c15a8046838b) (w 0x69c41080b3037a 0x2ce24c8806808f 0x159a0dec867034e 0x100430f819b0762)))) (q (q (q (w 0xf040be85c90c12 0x28c4238848d03b6 0xa040388a69129e 0x8360e685a50cbe) (w 0xb243f7826b15ed 0x53c1d182e911b2 0x1f1c39c86ad081a 0x1474559843f0552)) (q (w 0xd944a38879150e 0x201c3e386f11172 0x11c0de8161034e 0x218c188811e82c3) (w 0x58420f840d0b5a 0x201c43381bd0552 0x2052023c047034e 0x134c023411f86a6))) (q (q (w 0x347a0dec87702c3 0x181468582f71656 0x299c56c81df199e 0xcda115c6691a5a) (w 0x1b220dec877037a 0xad632986cd1192 0xade3a5855110f1 0xb4633f82ab0c71)) (q (w 0x1be216bc8cb1099 0xb5216cc1130a26 0x130216ac5cd1a26 0xbde3558b9f0f26) (w 0x16841ee88bb05b9 0x8e443a42f98346 0x20d211cc347069e 0x1d2a11cc2390a4e))))))) (q (q (q (q (w 0x21ac43385270b4a 0x317c56c436b8e96 0x13b40f482128763 0x21c10943b38962) (w 0x12c4276802f089e 0x1116459888c883f 0x125e04384cf0425 0x125c40f84cb1041)) (q (w 0x21dc2668868892f 0x249a222c445092e 0x32ac30286090362 0x1f3a0d8c4450e22) (w 0x20b40d887d30bea 0x6c63528445083e 0x223220fc5510895 0x69a222c495116a))) (q (q (w 0x15da0d3c495099e 0x1c43d1815d0416 0x43c3e585ab03b6 0x208c3f8892d0cba) (w 0x107c0d387cb10ee 0x15dc14685c4834f 0x208c496865d021e 0x3122225c7cb10ee)) (q (w 0xea414987970b4a 0x1b7c3da875f125a 0x107c0d3844b010e 0x20e20d3c1b1088a) (w 0x111414c844b899e 0x9440d881a7092a 0xd441aa82450492 0x69e1a3824103f6)))) (q (q (q (w 0xb320d8c4930b29 0x13220fdc61b0c56 0x197c246429981fe 0x134c43b44458b56) (w 0x1c42d381dc8927 0x138c48c44978502 0x13b619b88768997 0x20822b3c8cb0f6d)) (q (w 0x1fbc14d82a917da 0x17d60be82cc8b5b 0x1a2463c866d0839 0x1abe28b84d88c53) (w 0x816102874706b1 0xd6643e81fb0d3d 0x2332388c2ad0595 0x1ac43d04713832e))) (q (q (w 0x65c156877f10c2 0x103416382cb02fa 0x1ac627685ab0622 0xe4405d81330939) (w 0x20841a7830d0226 0xfbc47c8a931106 0x7ac26c82a708b6 0x1c4037819b0f42)) (q (w 0xb040ee81d700ce 0x197c425887b02fa 0x13b443385ab0622 0xc9418a841b0196) (w 0x2ee1bf83f11102 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,10847144930335655264275),(4,1148555359906676919),(5,66527433515093),(7,139104664338552),(9,1139534415615705294),(12,14631420108),(13,163),(14,314473948358577372546760015938),(15,92917926887440),(17,1035951070872805481),(19,31435871731116694447652880),(23,139102516093015),(24,1062973771168653364),(25,88859811125191751070040070),(27,824248351939559476),(29,14228693133),(30,554003234286264358),(31,9003056067342853505173),(32,68723839320112),(35,8301998720050741059670),(36,571992890830938153),(37,468400752277356549),(39,1108002618603749428),(42,104465886683271),(44,55313890766044538136477759),(46,15436669071),(47,1148524020133584948),(52,57179302404103),(57,876630),(63,1573027),(65,1144053409075879989),(67,139103321989303),(73,1008903084292841607),(74,544994385696464934),(75,33551491928950896100589612),(77,1148524020133838998),(78,8523265057398753345686),(79,999905232430628916),(80,124807321936022),(81,104465886920839),(84,8301967175058919096456),(85,414377898989232148),(89,1135024768069312565),(90,57430728615622984956411912),(91,14905446628856175190060),(93,2720982231154709203904002881025375690121674793),(95,51130847756321),(96,309521885379608565241174507566),(97,57177759080465),(98,100067571884085),(99,74357940935338842264133787),(100,8523265060148270612625),(109,10000425012),(110,123159597719686),(111,87970863521927),(112,10000310324),(113,32038969464754120205443078),(114,14295408692),(115,35737148137504),(116,57180846399558),(120,73753035303646263608131592),(124,123159731953796),(131,869299743725289634),(132,118209782268051),(134,633902377621486702609304911924),(137,2150098843603716459575852614696964),(142,2150170653798250262905154383044652),(143,21103644531930654356122563617545666566),(145,17613609736706072651362042559250710532),(148,14295523380),(150,262470492369517728868474404903),(151,69827377242133),(154,9482639868267211178126),(155,116011228913830),(156,571992890830880815),(157,9408965503957450809504),(158,572014334193680422),(160,309517049787010576661472133124),(161,1153027618351751220),(167,103366375317556),(170,1148524020670759074),(174,7121298999747663904913),(175,1013423728363749521),(176,1013427576855535702),(178,3837386676580274069545),(180,68009752068149049088393352),(181,144294180267714720978730915843553859092484),(182,136349576364152),(183,106115422822452),(184,76775866388575340004229286),(185,9445872497402972512308),(187,2040039),(188,563017030610558984),(189,8389304397),(191,3837161482853600772104),(193,1315075283132653572),(194,262470492148165804434703892524),(195,95119098552372),(198,92919806599220),(199,11342749748),(201,11611185204),(203,11074052148),(204,105015642783906),(211,572025330517663791),(214,572024227247915055),(215,9003074081738141540485),(216,628947897418293168175584895142),(222,14362878038),(223,1044962119425319062),(226,1393940871913568514568154045255093315772153860),(227,1035927981531660455),(228,1035923583082487942),(229,1035927981531652230),(233,468430991934496847),(239,69827377856572),(241,51130982113313),(242,572013783363805225),(244,1139534413736255650),(245,7305658333200229924999),(247,32039855016569794759639046),(253,135800693096500),(254,4685891865225860669488),(255,69827176153135),(256,314474553374853472174760861705),(257,2555846082063747995674595553722390),(258,38085074315869460088864812),(260,2398355985748178935849),(262,135248050724881),(263,9445602263833949544608),(265,9335016377178527531072),(266,1335399),(267,81917978779698),(268,102266259734690),(272,56630687957060),(273,59927746158624),(275,106115691282594),(277,38388006954238243437871170),(280,62871669612198455084646532),(281,1044942877569163397),(282,77380661434348274533212244),(283,13221798029),(284,42041521160453503227892017180629786679),(285,112162870763652),(289,563017027187785773),(291,4685941425712012869679),(293,572013781216280623),(295,30240126828564),(297,8560158545545971122228),(303,9076838540038198648975),(307,9002880400566489784372),(311,1148541614803255489),(314,9150684031233361780753),(315,631423777755100324211444867222),(324,837766848812695697),(325,869296994543485073),(328,104465886945415),(330,9798992004),(332,1108007568553951430),(339,15101190279),(340,12282388532),(341,12550823988),(342,12013690932),(345,837769598262722613),(346,631424382218050680967256342718),(347,9335088446873300566118),(352,98417364869172),(353,69825901379671),(354,134701248585780),(355,103365100077108),(356,1098981675118133300),(357,1098981675118002228),(358,1098976176620339252),(359,9002857882567748780084),(360,77078097897519442973646900),(362,309517956960900548364993863684),(363,1116993323036246068),(364,551275048792398485342395976227019240390660),(370,74357129229051205103542439),(371,17614096554156082120668585983660638252),(372,104465886920854),(376,1107989974219931700),(377,67625804152854),(378,33249297426088228964261943),(379,574473998380472134501881274390),(380,4464575984432247660585),(381,1148540513009492114),(382,118210453495986),(384,105016045478050),(385,609136323133350497794323972231),(387,463906499438387236),(389,860288146155643045),(390,32038821863774984626946052),(391,9445872500154771120212),(398,8389361723),(408,8389361709),(409,106115557187636),(410,66527366406229),(411,123709420404822),(412,106115557072948),(413,139101174472756),(415,139100905906228),(416,136354542321748),(418,1040448074772979764),(427,9335070434673411792948),(428,42540468357468524448313100551071072308),(429,38085074311363111413989420),(430,2576175536713585984845821832970284),(432,14942245543610643791878),(433,1040437629077045423),(436,869299742315806772),(437,9335016388178475794516),(439,8560329698274729558068),(440,77380661164097658315481140),(441,9408884439714182652111),(443,9408839372927153684625),(446,6752301057431852613767),(448,572014334193418278),(452,463918594536169494),(455,887277852243435580),(458,3837386668332997222408),(460,3173222820734921252885),(466,16711843924),(471,117109935079476),(472,21104030006664844438919634463823945772),(473,76470793819771875055272000),(474,2150145892881106406623418683408388),(475,123153758470196),(476,2535571091334512887541831674511366),(477,468396903650959368),(478,131406606483647),(479,1153058408032968756),(484,14647106643980540108804),(485,1459212463857246212),(489,116561924366468),(498,135802303709236),(499,136354475966551),(501,9335034403677772824780),(503,126458200178887),(504,963875881762865213),(505,35738289143849),(506,626472622282292606750177099964),(510,1315075283132653589),(515,192422991355981),(516,1491011),(517,102816216842384),(518,2007092),(519,15053020595190753755202),(521,572025879132758064),(522,77380661434359820211380431),(523,1764733063250213232328779388829736),(524,2576175536713438473953523349798958),(525,963852242866847796),(526,32038674249289998237212676),(527,8322211925),(528,468430991934283783),(529,562979093835259945),(531,11953958580309893677126),(534,69827377635407),(535,73751559406502081165688884),(536,314474552932217187748400349239),(537,64080337249461892902092932),(538,633902378359595182180152098990),(541,9408911456361728368806),(542,37782953658532082238308398),(543,869298643609600052),(544,76171071275208273185276037),(546,134148539097105),(547,954863736451006548),(548,468430990793498671),(549,14429978688),(551,1139528367697477686),(552,38387453479846891496267846),(554,314474553005995162341541863468),(555,8523538511),(556,963850594338021462),(557,9335065932723589333078),(558,963863238788849750),(559,9076897063189559279668),(560,2843685336058022055627456380971875803604467846),(561,1153061708849963198),(562,9408852910117939150934),(564,9408807865323961450646),(571,9445881510652762874046),(572,7896071221203576725568),(573,15034097808),(574,51133398310982),(581,51682885427219),(582,1117026854986129425),(583,4575283464424686731308),(585,14363041878),(587,66523205238801),(588,8389304373),(593,46733808115765),(594,1108003718115508390),(595,123154966323209),(596,562985691240636452),(597,2190757759855823119718147621781548),(598,15436415081),(609,4612240021110173220910),(611,1148557008704381135),(613,262462935697606831461552660484),(622,68725852823612),(623,5172633493306766817248442669785126),(624,1153061707440464055),(625,14352044306644888641580),(626,5192928283521803164900275335512086),(628,7084351447509968093238),(629,572007736318550042),(630,14362280022),(632,138544304267284),(633,58336906543590480477749300),(634,1040424433662099591),(635,7121267441009664254039),(637,2535563671855448907461402672087084),(645,562985691710398505),(646,5839167508),(647,572024229865324591),(648,11953981098307762044977),(649,468400752277372935),(650,138553499295956),(651,1008923427472744500),(652,463901001746030614),(653,311994441502579288907440308268),(657,262472003637517751442032934956),(659,9335092938921948807255),(660,14647097636781151133702),(663,47832447131655),(668,123615100264526885496700934),(669,97927603565752930164932678),(673,628941247699001404818180980878),(674,495453140528062471),(677,212945636320753039272520499204),(680,16979255381),(681,50583239294995),(683,5192923331761572758883667984105556),(685,50583239565331),(688,896276805966422054),(691,100615448084532),(694,172881056005563541084852520398541734068228),(696,1144040757646008425),(698,453124442385403416657292615750),(699,74356059173766546995822742),(704,131407277514886),(705,9408979015304142626978),(706,122106193731488467680346156),(707,68727664713788),(708,42374213577181429352227435052864430230),(709,123159530414133),(711,68725181521940),(713,20771337592412197324946041076980236332),(726,64684136040422416885121046),(728,139103255052500),(731,50583239294981),(734,139101174259764),(735,2150158270770784766324540019195910),(736,414377900465774601),(737,9076798001593164652694),(738,106115624304816),(739,1139540463667921060),(743,16712114228),(744,73752813906715526955303021),(747,1017926228882333748),(748,138554371571884),(756,100615448477828),(757,13503584176538181550126),(758,9408771827179080302737),(761,68725181480980),(762,1098976175545810981),(763,1884323),(771,119860593467525),(784,950360136756658228),(786,144296839149656702550584573363150118862852),(788,20771337597356400662571190830609244164),(790,11953958580309222031364),(797,1139534415615606868),(799,16980549684),(801,69826370822199),(802,16443416628),(804,8560158540048412770356),(805,1098981675453677620),(807,1376296),(816,314474552969110681943133405239),(823,12913288373875587530812),(824,571990141984759834),(825,1148557008100139191),(826,77077544288009656045191330),(828,1044962120432017574),(829,572025876515356727),(833,495453137709432877),(837,563003834994483255),(839,1121500773102043188),(840,8389140497),(842,29140346839060),(843,127006747729972),(845,9335178535360133865660),(847,5192928283521803565768476363849872),(849,3837386676579804192790),(851,21103644583925042700473246135189913604),(852,999887088273965119),(854,15503646772),(855,9150593984537166159924),(856,64682991972973785049890857),(857,20771662155538044358540889757403488302),(858,1121499673590276148),(859,636378258290582980741996101810),(860,68724845813801),(862,138004548583588),(864,76774685616783690067050544),(865,309521583627832057894776774696),(868,1153061708313116862),(869,77078356178955873983930530),(871,1153061708849963191),(874,1787975236655292420),(877,633902378470275654318923940002),(880,77681785814336549386158140),(885,1751936540138848260),(886,4685941425712683999273),(887,1769950938648330244),(888,1148524020133707828),(889,1787965337157812228),(890,558512881428783188),(891,1751958533056086060),(892,1823994134176776196),(893,3318039),(894,1842008532686258180),(895,7748326147773932134452),(896,77379554359466430687420578),(897,562985691106353193),(898,74355948493288903081893908),(899,7010614031154278482062),(900,11990861065210066034732),(902,3252503),(903,572024227046481959),(904,1098981673104728116),(905,90719843434548),(906,141304223744064),(907,8560307161585163599924),(908,1148555906574876724),(909,8560329705974398378119),(911,3219749),(912,3252517),(913,68725181661252),(915,1153061705292939440),(917,3252519),(918,59380607868976),(919,76473634987712128990503090),(920,76171329691788980860321924),(921,1769972931565568044),(922,47834259185671),(923,1783483730447679532),(924,869299743725207604),(925,1819512527466643500),(926,1842030525603495980),(928,135252212474006),(929,14942340130748496445506),(930,1153027620231053457),(932,1148522920622260386),(935,3252549),(936,571992889958408224),(938,963883583311110295),(939,26643054691),(940,27381252195),(941,14610298737421724516418),(942,103912372674645),(944,3318111),(946,633893310013675728796455174167),(947,12953510054),(948,68723839148064),(949,67707151556752433409482768),(950,103364026220596),(951,1139547059529613432),(952,4686035992509705363511),(953,572025876515373109),(955,563009331411722260),(956,37480722203628425615786028),(959,963850593599782998),(960,1148557008301686972),(962,1139534413736198196),(963,572024777003687974),(964,123155101302916),(965,968374536339898420),(966,4686017986905208365093),(967,10134536324),(968,1153060604707446836),(970,67626878091351),(972,562985691106353184),(973,9408915964910768808070),(974,127005875339414),(978,572025879132741702),(980,792729753027379335),(981,17114259508),(982,572025876515315760),(983,631424986976103888759909777558),(984,17114587340),(985,262470492295757778017409187846),(987,100615448461398),(988,117110606028852),(989,1098976177224319028),(990,9445881505701604622486),(991,69825901289534),(992,4464607518426269147177),(994,1787980734951243780),(996,57180980633648),(998,81922609545268),(1000,1148554809747972148),(1002,140204712927415),(1003,8560176556096189923461),(1005,968374537145360519),(1006,8302016734450324480084),(1007,29140078370836),(1008,302088200514816231442559287346),(1009,8191286718314249896081),(1010,1035927981732978822),(1011,572025875844210733),(1012,38085074315869460290175015),(1013,1008885488751018049),(1014,8486457129394494054484),(1017,1117010369560707136),(1018,20605265269624961670043774245438586921),(1019,35738289045525),(1020,1139514621251829812),(1021,33539064520726),(1022,9150242665829321703544),(1023,103365099954228),(1024,16711860310),(1025,1139537163924217958),(1026,123159665344633),(1027,138552828133500),(1028,123151141478453),(1029,123159530102837),(1030,262472003489939295253937274900),(1031,69827377619015),(1032,427889798859579414),(1033,69827377856565),(1035,2064508),(1036,140204578365590),(1037,35738154827793),(1038,2150098844208105591415721020260358),(1042,46733271162933),(1043,314468810017979611403778146310),(1044,463918595878346759),(1048,77380661434328480908329012),(1049,8560158537849188401204),(1054,69825901322327),(1055,136901949841555),(1060,887309742778802308),(1062,1116993323036344440),(1064,1107986125392363572),(1065,100616321007668),(1066,172881056005580873152281374899546896875524),(1067,35737819275296),(1068,633901773675207332047424340128),(1070,1116972980930379896),(1071,32038969437732522441342982),(1072,9933299847),(1073,97866468073524),(1074,963886876879142965),(1086,137999716352052),(1092,116009483796532),(1096,3911124121526621863942),(1097,68725584339004),(1102,797194311400980488),(1103,124807187562548),(1104,47832917008403),(1106,124805576818740),(1110,56631157776466),(1111,1035927977974374454),(1112,69827377741886),(1115,572008835561537558),(1116,1144031967324389497),(1117,3837386676579804274729),(1118,468410098126192648),(1119,1121496924207546530),(1120,5172618633494152180603390147264674),(1121,8120885333),(1122,51682885394454),(1123,34088551882774),(1125,12282011700),(1126,10134519894),(1127,119859049816219),(1128,609133602643964089856338354214),(1129,9445881522748867059900),(1130,92918665863220),(1131,9445746381770133438626),(1132,126455112474729),(1134,824253300681654311),(1135,15905955972),(1136,1148524018187550862),(1137,968378385771446324),(1138,68723436593188),(1140,1035945576267456614),(1141,544996034964226096),(1142,140200014823574),(1143,140200014921878),(1144,9445687834968802623504),(1145,118210453495860),(1146,9445881522748867313852),(1147,572024229194113079),(1148,9408979022453115945148),(1149,1148555360443572417),(1150,140200551743650),(1151,60480388137037),(1152,869296994543542434),(1153,572025875709927444),(1154,139103255052409),(1155,1116974629257904180),(1156,563009331411722291),(1157,1143996227424780340),(1158,262470492037476332793191841836),(1159,9408726791184349970564),(1160,1121500773101920308),(1161,140754602696880),(1162,1148522370866495638),(1163,66527634661417),(1165,4685936901221664596009),(1166,77077322904563872234111028),(1167,16711942228),(1168,59848580340445931772117127),(1169,572016533216559145),(1170,105007722922016),(1172,103365435621428),(1174,1139516821281816738),(1175,572023680378134576),(1176,4464575966839121977352),(1177,116559037759552),(1178,959351393092788276),(1179,100616656551988),(1180,9408852891972372971662),(1181,1148524020133937302),(1182,9335052421375286984858),(1184,1819512527936528430),(1185,11342602292),(1186,135802303840308),(1188,869292046204289076),(1189,77380661164101506740518964),(1190,32989308690452),(1192,88515048603696),(1193,69827377725500),(1194,571992890495352870),(1195,869298093920936096),(1196,32989040255012),(1198,563000534983155732),(1202,34088551882790),(1205,51131653275669),(1207,119861063303365),(1210,105007051849766),(1211,91812912316438),(1212,17614035657403322253988199937570127876),(1214,1139538264241840292),(1217,628940642424331266672850813070),(1218,130306959974522),(1219,9408663734191759048854),(1224,279253417023889449),(1227,69825095983126),(1228,571987392802971689),(1230,35738154770464),(1232,68725315903508),(1234,562985691106377760),(1235,1148555905367113890),(1237,30240126844950),(1238,68727664549933),(1242,73753035303646265017598037),(1243,563017029469773901),(1245,5172638446277990141194655717916862),(1247,1040433780048076967),(1250,391843407506776071),(1251,32989040254996),(1252,562985691240636436),(1253,4058752127206357917734),(1255,68725651431484),(1256,563000536661000252),(1257,9003056067342383816868),(1263,9408965512754617868478),(1265,1148553160883396798),(1268,47834460635158),(1276,83016819294246),(1277,572014334193483838),(1278,68723168157716),(1291,68727664451629),(1294,572008833883758630),(1299,138551351550127),(1305,68725315903541),(1306,4058752127208035762198),(1311,57179302404104),(1312,68725181661204),(1313,69827176489054),(1318,9372062950879570657340),(1325,314470321470415540720478142508),(1328,4058752127206894788649),(1330,554003234286264390),(1331,69827377872990),(1332,57179168186376),(1338,3837386685926659637270),(1340,4990022472863264745527480802885670),(1342,1148524020133937318),(1343,727940178971584252433408524311),(1344,1035944471051493460),(1345,81922005573714),(1346,9076843046387410083975),(1347,69827377815646),(1353,1040432131183132807),(1354,56630687973398),(1355,495453140528324646),(1356,9408695262138332397718),(1364,140754602934455),(1370,9445602261084432236694),(1373,486445939729899561),(1376,954842291477291049),(1377,6494006103054195196039),(1380,8052374130474456311964522525278231),(1381,633902378396380561943999946914),(1383,633902377325937933076073472041),(1384,9150684068624542793892),(1386,35738288914449),(1388,69827377872958),(1394,563000534983155748),(1395,25390246427791075900964868),(1401,468422194566078471),(1402,9445881522749001416894),(1410,140204712845505),(1411,563009333223759925),(1413,1338799984786681399450123550998534),(1415,8191210140627239051399),(1417,3837386691973973729321),(1423,14905446628856040955950),(1424,38085074315869460290191404),(1428,9408965508355497582782),(1433,69826370871355),(1434,30239858483222),(1435,33539064520742),(1437,468430992672219143),(1438,468430992672809039),(1440,1135029716073300092),(1442,495453140528414807),(1444,69825297080375),(1457,486445939729899537),(1461,9408947493957323702462),(1465,3837386668332527419400),(1467,68727664771137),(1468,140202162446514),(1470,906210193905181372407999758382),(1479,77380661420849021262217422),(1480,35737685082132),(1482,463904850171019311),(1483,463906499438460975),(1489,42374132388109497791028127430919815206),(1502,69825901346878),(1503,1076457629264707728),(1504,38085074455495893286748226),(1512,1099008067021627556),(1513,720658413684662405),(1522,69827377668149),(1523,52232909922324),(1526,463901001544704022),(1527,549493036112338997),(1528,46733606690866),(1532,46733606707253),(1536,47832447107091),(1537,139654017433777),(1538,5704802357),(1539,1153061708313141438),(1547,92918800089233),(1552,495453138984640553),(1563,69827377815614),(1567,571992890830938160),(1568,9408852908469007302810),(1573,60480119382033),(1574,138554371571901),(1575,562985691106394148),(1582,170161456337575601869779096912309474443270),(1583,2576128490155799620174094440783916),(1587,563017030610559046),(1595,252559716987521837668862312452),(1596,563000534513369133),(1597,16040902799),(1599,292763115857453076),(1600,623995532613715829136049635461),(1608,1008906931979468932),(1610,15033622660),(1612,1148554810553598177),(1614,549493036112338963),(1616,57179973738535),(1617,3837206520499544596488),(1620,10256777048639016419346),(1623,2576128491667288936085707345477676),(1626,1022438075987951764),(1631,262460819745340580137078677510),(1633,123159933731020),(1634,262470492037476332790507159556),(1635,14161494171),(1636,118211661512887),(1637,163426221028544491710826299398),(1639,572024230133956687),(1640,51682885648463),(1648,14905446623357811671084),(1650,495453140528324630),(1653,130857387352233),(1655,12282282047),(1656,722988416932649641539545645060),(1657,463904850171043881),(1658,81922005590101),(1660,562985691710398512),(1663,135252212596902),(1669,68726725271643),(1670,68726724976693),(1674,68726725238869),(1676,1639378441399312428),(1680,68723839320109),(1681,60480119504941),(1684,1639378441399410732),(1685,105007723020320),(1686,563017031013433421),(1688,14905541226988472623148),(1691,6752183940747769995358),(1695,468400752277233669),(1696,243207025469734916),(1707,243207025671061508),(1709,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a742e9854f0461 0x1364153845b0d36 0x197c0ab84590112 0x11143d0469b89da) (w 0x2ec16486310d36 0x13b42498311081a 0x38446680db0836 0xdfc35883f11102)) (q (w 0x34a444840bb84fe 0x1cf430585df0ef6 0x2e5c2388c4b0506 0xc94440869b0f42) (w 0xfc40228879062a 0xa6c31885970b5e 0xfc065841b1042 0x53c44f82c90ffe))) (q (q (w 0x1fbc0c789291286 0x103443d83110176 0x2ee1bf849310ce 0xa4404489390d81) (w 0x54c1a387a110ee 0xdfc1c9838b02a2 0x260c4a28b8e8523 0x11cc11d88df0d7a)) (q (w 0x10cc2a7854708ea 0x55c05680a50126 0x7c41be87a100b6 0xa4413582830f52) (w 0x38420d88cd09ea 0x63c05d837f0926 0x305a11dc94308ba 0x7c43d0819b13f2)))) (q (q (q (w 0x250c22e826b0506 0xb3414d88531042 0xa460c7840d0476 0xa26144897703e1) (w 0x3ac144881b0f41 0x250c22e80bb0f8e 0xaac14d88531042 0x63c206823b059a)) (q (w 0x254408d42898522 0x2ec11d82910512 0x233211dc94308ba 0x33c5204289801a) (w 0xcfc1da81131102 0xd3c44184610436 0x1f1c43d83470692 0x21e415587ef1096))) (q (q (w 0xa6c170819b0b5a 0x219c3bf802105be 0x7ec43e82c701d6 0x106c166829b114a) (w 0x124c11d88210512 0x106c16682ad081a 0x159c389840d0512 0x76415685f48513)) (q (w 0xa4608d806708b2 0x8ec3f780bb1339 0x5342a380ac86fb 0x1940e3825d04aa) (w 0x15aa0e3c08907de 0x10dc46f80850326 0x103405280ad0866 0x1b041a38938810b))))) (q (q (q (q (w 0x1564042826b0716 0x1d443b82a7038e 0xdfc249800d0112 0x544144823b0176) (w 0xb340be88bc810b 0x19c22c82ad0b56 0x8ec3f7840d0236 0x71e276828902a2)) (q (w 0xb4c0e380850835 0x54c3d0408586fa 0x206a042c37d010a 0x237414841c784fa) (w 0x1f1c03a841b0f76 0x71c3d082a9081a 0x208435688790b42 0x8ec3f78289010a))) (q (q (w 0x8c212ac4ed0176 0xfca118c41108e6 0x15aa12ec5470d52 0x75c1a3817d0142) (w 0x9ac01d88df0716 0x66c12e80ad014e 0x168411883ef00ca 0x22443b84ed10f2)) (q (w 0x103412a811b0836 0x1ab40e387a11196 0x1fbc14480851042 0x55c24980bb0476) (w 0x8ec3f781c70f42 0x6f441b40858176 0x8fc0214085810a 0x223a021c1950ad6)))) (q (q (q (w 0x189c5b540a792a6 0x1a242fc8a648177 0x10f411541bd8d1a 0x17243238bd0838f) (w 0x333c486422b82fa 0xae411486048463 0x32fa114c31f04f6 0xc4c4a6405180a2)) (q (w 0x8fe2828b768477 0x46a12ac46d0c05 0xb2a12ec0750206 0x1ffa13dc33b0c82) (w 0x121464e427d832e 0x143c650803c8513 0x28cc20f403d8bba 0x259402688c68523))) (q (q (w 0xdf62948890809b 0x144a009c5090025 0x154402343b58b56 0xcde2a88337092a) (w 0x1f0c023837f0765 0x22b21d9c4cf066e 0x2b3c30988b90d56 0x193c17c87c11626)) (q (w 0xf742cf85310766 0x133c19b804706d6 0x1dba1f8c4d30dbe 0xfc4267841189ae) (w 0x6c0f443f189a6 0x12b2219c5ab0c9e 0x7a600d817703d2 0x133c0f484d30edd)))))) (q (q (q (q (q (w 0x3c42c41e98866 0x133c0b3801b0dbe 0x2a043c08874801f 0xf741d9864f14c2) (w 0x134c433836b0a4e 0xcdc31d81e9001e 0x1d92007c3f1099e 0x193c15c8bed0d4e)) (q (w 0x271c06680d30766 0xa7436f82d30812 0x6c496831102ce 0x219c007836b10da) (w 0x133c20884cf066e 0x16f43c2400f89a6 0xb6439d400f801e 0x23e20f4c2d30812))) (q (q (w 0x84a16cc4c70c76 0xcde007855104fe 0xc441b5c29b0591 0x200c11c838b05be) (w 0xcdc0ee893102fa 0x3c2a88213005e 0x2fb411c88028767 0x16ac017829d118e)) (q (w 0x16ac32083b30aa2 0x13ac0c284028767 0x1be443a802d08ae 0x49c192831505b2) (w 0xe2c18889410266 0x76c401819d05b6 0xb4c20481dd1262 0x1a0437a802f0c82)))) (q (q (q (w 0x3c2a882130b56 0xcdc1d980ef01da 0x14cc1ee8ace824f 0x8e445c88030da2) (w 0x84c2d5802f069e 0x33c20c2c00f0aa2 0x1c944a08325033a 0x1ac16c86f90106)) (q (w 0x49c188880300de 0x22841c8838b05f2 0x10242d58337030a 0x1a0437a864105a6) (w 0x49e00785510426 0x20c0c787ff06dd 0xe2c18882d9030b 0xbc32085af0472))) (q (q (w 0xb6600785510426 0x14cc47a85d50f79 0x27ec17cc8b90da2 0xe2c1c4831101d6) (w 0xb6440183dd0c82 0x154410981270c9e 0x301a19bc02f001e 0xbd445c85db0da2)) (q (w 0xcdc1d9c347069e 0xbc16c880307ba 0x193c00785510426 0x18ec2ab4337824e) (w 0x190433b8235098e 0xc3c05483ea846b 0xdbc4be803b006a 0x8d4041818f0d2e))))) (q (q (q (q (w 0x15642d782830f3e 0x3c2a88213005e 0xa74585403584d6 0x1f3201dc2d30812) (w 0x305c3ee80ad0112 0xec141879f003e 0x10841c480eb061e 0x9ac01780351006)) (q (w 0xcdc1c288a1070e 0x49c32785a502a2 0x7e00785510426 0xdbc0c787d70d2d) (w 0x1efc40185af0106 0xe1400f86d110ea 0xbc0a8833704d6 0x84c093864f0b4a))) (q (q (w 0x61200fc00f0aa2 0xd41c686d10622 0xbc2d7823905b2 0xd600785510426) (w 0x1544109802f0765 0x1efc17c403b801e 0xe2418880eb02b6 0x200c1ee803b071a)) (q (w 0x193c2d2801f006a 0x3c0178213024e 0x259200fc5510c82 0x83201ac3550e1e) (w 0x73432f82750c36 0x2ccc1a88cae8077 0x177461b8a871a5a 0x1142054c669135a)))) (q (q (q (w 0x2b621685e70a42 0x193a093cceb0c9d 0x19c40b5414f829e 0x271c4ac80d30256) (w 0x19a44a987e7006a 0x20ca0b5c32f053a 0x6162d7816f137e 0x84e1aa87e70b09)) (q (w 0x6162d786490309 0x8d643a85511105 0x8e62c6879b0b21 0xb6640f88c31041) (w 0x1d6c0a088290ead 0x26dc5f789531126 0x36424083230cd2 0xc8c4e3877101a2))) (q (q (w 0x63e0c7864e81b3 0xbe600780871041 0x1a62187c47116c5 0x1f8a19bc6770da2) (w 0x1334042436f82ae 0x7e60fc864e870b 0x1e41c3c20d0f45 0x65c2208ad08713)) (q (w 0x3844e883c1081a 0xe2440b85050622 0x1954268888b0c9e 0xe84262811a8713) (w 0x21f413086c50d9a 0x63403d828703e2 0xce421f81550712 0x4632a80e10022))))))) (q (q (q (q (q (q (w 0x441c4c197058d 0xcec1c4401181c2 0x4607080110713 0x9f21c4c0e10711) (w 0x223c1c488170eba 0xe1404288690022 0x193a008c085099e 0xb2a1c4c5ab11aa)) (q (w 0x36c15683b3881a 0x21400884cf0f12 0x5f40e281dc87d7 0x2354166864f0662) (w 0x14142f980d5081a 0xfac188843f0482 0x1408d80670712 0x2c444387cb01f2))) (q (q (w 0x36c156827b102e 0x4426788690f12 0x460ac8385010a 0x133c00884d11115) (w 0x167c0b24011810a 0x5961a2864e81f3 0x7162cf85ab110a 0xb2a13dc7391045)) (q (w 0x223a1f5c61f0c6a 0x205c28289530cea 0xc4419d83390666 0xe8c0be889c87e3) (w 0x193c2d583f1058e 0x46c033807700ae 0xb22208c88b002e 0x300c20686bb0b86)))) (q (q (q (w 0xfb432c83030b2a 0xa2c253442d913e 0xb240cd82ab03b6 0x193c1358017085a) (w 0x66c038876a885b 0x10b40be81d703ba 0xd1413583ed0c9e 0xe9c1d18119081a)) (q (w 0xfb4208888b038a 0xd16081886909a2 0xd1421f81c107e1 0x706434801707da) (w 0x1be418e83310e75 0x14142f980d5019e 0xcec21f88170482 0x33e44380050622))) (q (q (w 0xa2c155840d0591 0x75c038817d0f46 0x167c13581a31262 0x3544a4864e81ab) (w 0x70444280cf0746 0x11400b88e31046 0x21a4268888b0206 0x1afc09e888e808b)) (q (w 0x66c03184c90a3a 0x99c4a284f30c6e 0x10340b78219030e 0x5c03b8949075a) (w 0xfdc0ec40638206 0xb24065817d093e 0xa6c30b840d0596 0x193c0d180f905ba))))) (q (q (q (q (w 0x1344445834700c6 0x1e8c03383ba80c7 0x33e081825d0236 0x1d4032808b0361) (w 0x7640cd82810f46 0xfb432c810303ba 0x5f40c981550ab2 0x2b0c2c8408b802e)) (q (w 0x5cc46f855d0736 0x290427c88170d42 0x18e43d1847f093a 0x864045830900e2) (w 0xb1416085590326 0x5c0be80cf0196 0x22e1f68659001a 0x4642ca83030779))) (q (q (w 0x18dc16e84c90336 0x40c20682c90536 0x227c1f68659068e 0x18c442808b058e) (w 0x114268888b038a 0x18c442816510d2 0x134444581c5008a 0x4641f5406390d2)) (q (w 0x19641f6859500ca 0x2dcc327408b8206 0x63a067c06700ee 0x33c03283d501f2) (w 0xdac16e406582fa 0x1ea432781a3081a 0x95c045888500ca 0x18c4ab826504c6)))) (q (q (q (w 0x71402283470206 0x5c13d84d11116 0xe140088159008a 0x14140534063810a) (w 0xcec19c881702aa 0x56402280630622 0x5c1c2808510d2 0x4604284cf0022)) (q (w 0x5e06d82ad0599 0x1c42022c39b0299 0x414428406381b6 0x13643dc885c80cb) (w 0x12c4357408b81be 0xbc26c40a78022 0x5641b483a70dc6 0xb1c0ba80110962))) (q (q (w 0xbec0a640cf9116 0x1db4029806311c2 0x22c08d840b081a 0x29c00884b102da) (w 0x564067836d0746 0x18c4165408b84fa 0x1b5c04540d58c3a 0xb1c0ba891d041e)) (q (w 0x22e0ac83b30556 0x238407d827d0529 0xf944ef82ad024a 0x8b414b825901aa) (w 0x57432f891d014e 0xecc15582c702ea 0x3561b685c50116 0x17140ae822d177d)))))) (q (q (q (q (q (w 0x5d448e80a706da 0xecc155865f058e 0x4d2045c0d50116 0xa5410c80fb0122) (w 0x5d413e819306d2 0xecc155820f055a 0x1cc2048c159058e 0x46c02983690a86)) (q (w 0x198c13e829501f6 0x24406786dd09aa 0x188c15582ad041e 0x4425881590766) (w 0x22c163817507d6 0x23c446187d880a7 0x4426980990286 0x301c526408b89ae))) (q (q (w 0x10fc11388d704b6 0xc4446185050fb2 0x11c401d40918672 0x134c048879f10e2) (w 0x14c19d88170116 0xee00884d70c9e 0x22e0ef843112a5 0x246436881f10ea)) (q (w 0x24446185050dc1 0xc44008800509a6 0x1b64029833b102e 0x1c0201dc03b0123) (w 0x230c19983390fb2 0x1f0c38040998022 0xccc19c809909a6 0xec04884d700a6)))) (q (q (q (w 0x4425884d90077 0x150400c4091892a 0x19f42ae80810886 0x11ec36481970abe) (w 0xa2c12d83590d3e 0x125428a8333073a 0x10fc3e8864d0676 0xec489833902aa)) (q (w 0x14c04881770bee 0x20624a8091077e 0x1e8a048c1290f85 0x1354445803b092e) (w 0xd640be864f0076 0xccc480828b073a 0x20404881551226 0x20443480530672))) (q (q (w 0x22c41140818076 0x44002888f110e 0x22e19d88170622 0x22a04cc5a70015) (w 0x206029803b0102 0x5140a68cc70d6d 0x247a045c65304be 0x1b5c44786690b0e)) (q (w 0x20419d88170622 0x2f02053c03b00a6 0x1a2425d84ff0a0e 0x15f42ef860d0c26) (w 0x33e0d183dd0f82 0x4400286e30d4a 0x221c19d88170622 0x145c01188850c9e))))) (q (q (q (q (w 0x208c02980811116 0xeba06ac03b014e 0x3ac01c82e10536 0xe603c811b014a) (w 0x156415680f50115 0x66c01c80930f12 0x8343d1808d04d2 0x35437186530bde)) (q (w 0x12c432285170c9e 0xe5c1cf833b0666 0x4441180810742 0x222c02987cb087e) (w 0x29c26c803b014e 0xe600884b10076 0x2c2cb82530045 0x232c3c440238f96))) (q (q (w 0x222c347891101ee 0x10fc08383630046 0xce400887cb10d2 0x8e01c82a900a6) (w 0x21c201dc9110bd1 0x147404f4081874a 0x17c64886f08117 0x223c2ee857480bf)) (q (w 0x4446583dd00be 0xd8c442851711b2 0xaa40118129087e 0x14c19d88170072) (w 0x1354011405f9116 0x252c086402380be 0xb5c55a405f8db2 0x59c01b8053087e)))) (q (q (q (w 0xde01c802309ae 0x8c49b8549013d 0x290a01bc0370072 0x19a401c89370116) (w 0x22e029833b102e 0x21d2049c4d30045 0x17c049886b0116 0x230c048843f06c6)) (q (w 0xaa40118167006e 0x8e00880530072 0xde2ee83dd0ae9 0x205c43a80398b4a) (w 0x15bc072808700be 0x444618167042a 0xd540e340538046 0x20f461b86430a42))) (q (q (w 0x230c43680051486 0x17742cc866901ca 0x14c40f800f102e 0x8c07280111186) (w 0x2b04038893080bf 0x252c1b8864f0f3e 0x207c02f88b90db2 0x39425888c300a6)) (q (w 0x59c00882150046 0x205c67a890680a7 0x8c07280530ede 0x14e26b80110962) (w 0x21a202fc5a10015 0x14e029802301ca 0x14c045c0cb0a19 0x2a029c0230022)))))))) (q (q (q (q (q (q (q (w 0x27e45480938ae2 0x8a052c0770c9d 0x5a2053c0110116 0x2242a78549008a) (w 0x59c04880fb0286 0xf9c01187cd00ea 0x4401180e5014e 0x11c413a864e808b)) (q (w 0x35403b818481ab 0x244022879f081a 0x29c3e6805310d6 0x21aa022c02301ca) (w 0x14c02281770a1a 0x4401180cb01ca 0x13b2011ca330023 0x197c011804589a2))) (q (q (w 0x197c20f80448047 0x8e26a83a50046 0x193a022c5b30c9d 0x33c3ac405383ea) (w 0x1de19785ab0d16 0x186433484c316f9 0x30043ab8783039e 0xa744bc87370e7a)) (q (w 0x14dc66140918302 0x69c0ff40a78a7a 0x37e215848e81ab 0x1e843d388c30f3d) (w 0x10bc072815301f3 0xdd4177861b0ca2 0xaa403a805500ae 0x1d61bf84cf01fa)))) (q (q (q (w 0x229a081c8c30109 0x40c3b7887f1342 0xf74540857e820f 0x242c483886b0fda) (w 0x24840cd810710ce 0x54c07c808903d6 0x46c26b80cb01ca 0x2a4c26783ef00ea)) (q (w 0x1eac0a882a9054e 0x230c20d407581fa 0x36c3e684cf10ba 0x3f408d84d701c2) (w 0x38406d8294820f 0x40e2678102821b 0x103403187bb0685 0x21743b786ff0242))) (q (q (w 0x133c269837f0206 0x2d208cc07909ae 0x214c3dd817d0332 0x16ac05ac2a9081a) (w 0x305c32781190102 0x135c267815301f2 0x19c086862109a6 0xaa407e8075020e)) (q (w 0x1d61bf807f02a2 0x664177861b0f75 0x206154805500ae 0x46c03c81530f45) (w 0x3f403a815101c2 0x19c1c480b4820f 0xdfc03f80810f12 0x194422f407f8c9e))))) (q (q (q (q (w 0x305c03f888b0b9e 0x41c0a987a30236 0x1fe03a815101fa 0x21a42d884f110ed) (w 0xd1c2d183808103 0x1e2c178864f0336 0x2214040865d0fb6 0x39406d87891526)) (q (w 0xaa4447807f0196 0x41c07e80750f56 0x1fe356888480eb 0xbe410802f089d) (w 0xada05ac52b08c9 0x195c36741079006 0x29e29680a6821b 0x105208cc62b05c9))) (q (q (w 0x19dc36541298ca6 0x50e3a08576826b 0x26ea0a2c5bb0a35 0x1dc420f415582ee) (w 0x5960bb82b482bb 0x8e20b4c5b905a9 0x2a0c483416d8ca6 0x5ce329858882df)) (q (w 0x2b20bac6690359 0x6044bc40ad87c6 0x6b62e58510830b 0x193a0d8c59f08a9) (w 0xa3c32741c1851a 0x6260c4864e838b 0x193a0c3c1870c9d 0xa4c32741c7850e)))) (q (q (q (w 0x7ae2d7864e83bb 0x193a03ec07d0c9d 0x634327407b80f6 0x79e0f3864e831b) (w 0x193a0d9c1b30c9d 0x6dc32741b5836a 0x6ee0dd864e836f 0x193a0c5c18b0c9d)) (q (w 0x7b432741918322 0x7860f0864e83db 0x193a0dcc1b90c9d 0x7c432741f383e6) (w 0x7d60fb864e83e3 0x16d20e4c1cd0391 0x63c2b441cd839a 0x242462741f7881a))) (q (q (w 0x856323856a841f 0x89e258801f1209 0x42603d81090529 0xb3a116c65d0949) (w 0x6e414a42398c8a 0x24ec318817284a7 0x5520b9ccc90136 0x18c41764259899e)) (q (w 0x96632d837904b2 0x9761bd85ef02c9 0x98e0bb80231075 0x95e0d9825705d1) (w 0x3cc38e80030305 0xc4c18f86fb0dee 0x6ac15d82bd163e 0xa7416e839905be)))))) (q (q (q (q (q (w 0x18bc02e82988007 0x17629f87af029a 0x952079c1bb14f9 0x11b421342558bbe) (w 0x6e442682e884cb 0x9a627f843c84cf 0x29d213ac81312a6 0x32d410a427b87ba)) (q (w 0x9d6197827484fb 0xa7c47283fd0575 0xa1e38f87330636 0xba20c4c18903e1) (w 0x1e3a145c1b90222 0x3fc3de428d81f6 0x9fc1c981510a7e 0x289c0e482ea851f))) (q (q (w 0xa4e1a381548393 0x176c30a89751651 0xa5e0d18a611626 0xa6608081b90135) (w 0xb1a153c0e110c5 0x4220c6c0e1031a 0x32c04041098376 0x7e43f280528103)) (q (w 0x3ec64a8191056b 0x5dc08a804501fa 0xbbc18581f481f7 0x6cc10c411585d2) (w 0x261c3a482af05d2 0x23b415882528323 0x10e4398425391de 0xacc022856503ee)))) (q (q (q (w 0x5410586230c6a 0xb2406b89c8802b 0x11431e81f9045e 0x5dc0e580a5002a) (w 0x12c42d880231072 0x81c26a8869083e 0x28fc3d140159046 0x166c1ee806700fa)) (q (w 0x14a0fbc177110a 0x540fb820b808a 0x7de07d8253002b 0x188c37280450cc9) (w 0x30da129c65105de 0x6e43c4883f068e 0x7dc447801504a6 0x16c40bb88850046))) (q (q (w 0x1354434841f0962 0x6d414a401581f6 0xb3415582ad0432 0x107a0fbc7cb0102) (w 0x173c0fb40d981b2 0x94e0d988be83ef 0x221c42780d903ed 0x21a401188390962)) (q (w 0x54129882309aa 0x45c38340d98f96 0x86415582cd0592 0x1e2202dc1b500b6) (w 0x20242e7805b002e 0x1f2c06c888f11fa 0x5407d84d510d2 0xa54052820a802b))))) (q (q (q (q (w 0x5600a85cf002e 0x5600a84d51015 0x63a02dc4291781 0x36626a88691012) (w 0x11c41104015802a 0x71411987a30782 0x5dc442804503f2 0x3ec129805281f7)) (q (w 0x5403d87cb008a 0x11415a40fb81b2 0x3403d80d901f6 0x26b2006c177002a) (w 0x18940d1857d0c1a 0x68c1ee85a305ba 0x565f680ed083e 0x5206cc06f03b5))) (q (q (w 0x68c13f80d91176 0x135443485a307ba 0x8c41c8887109e 0x560bb8885001a) (w 0x117a06cc1010bd1 0x193446580d90116 0x126400a88230c7a 0x5626a8869083e)) (q (w 0x13e32887cb009d 0x13c04080fd08bd 0x13e2e784b10ca2 0x20a407681ef0e45) (w 0x107c240815d152a 0x13c411891f107a 0x22140118839110e 0x13e00a888f02ee)))) (q (q (q (w 0x2060bb891b1109 0x1662ee805913f5 0x204411808b81fa 0xf7400a888f009e) (w 0x221441c800d0b46 0x2a2006c1770046 0x24144468887109e 0x56258800d1116)) (q (w 0xf740d882f515b1 0x241444688230fce 0x44006888b0962 0x3c2011c0151072) (w 0x191c03381e703c2 0xba40dc80dd0236 0x5641b280fd0142 0x222c005886907ba))) (q (q (w 0x8c00a8839001a 0x5427b88388047 0x1be403781d8809f 0x33cc6008213023e) (w 0x13c41181a30842 0x5441c80110046 0x24144468887109e 0x167c258800d1116)) (q (w 0x1dca00ac00d1116 0x8e44281bb19de 0x6ec32d82a919fd 0x1d9a027c015110a) (w 0x8c41c88850376 0x24144468015009e 0x8e006888b0962 0x13e3b983651071))))))) (q (q (q (q (q (q (w 0xba417783470552 0x196c2588905111a 0x5403f4081910a 0x8544c284ae80ff) (w 0x2c43480dd07a2 0xac43c481950b56 0x223433486230c6e 0x1e742ac84b1120a)) (q (w 0x8c07e80810386 0x54442800d1116 0xbb41a3804e8047 0x221432d80fd0046) (w 0x12c4482888d002a 0x8e03f800d1116 0x3172027c3d10429 0x2d241a9831b1142))) (q (q (w 0x115c13a829d0cd2 0xd4443884f0a5e 0x223433480231046 0x12c4006888b120a) (w 0x1ca4003816a80ff 0x1f9c01a807f050e 0x208c3348887109e 0x12c4482888d0046)) (q (w 0x5600a800d1116 0x20e403fc3290cf5 0x8c41180150022 0x222c2588905111a) (w 0xaa41d94015801a 0x3ac03e811a8047 0x54c59a826d0f46 0x2061c6838b02a2)))) (q (q (q (w 0x8c411834d0652 0x344458905111a 0x143443440238962 0xeda06cc0cb01ca) (w 0x202072c01505a6 0xc440728823069a 0x105a011c0d90046 0x2061a6829d0412)) (q (w 0x85c14a807b0235 0x23bc0dc829b0562 0x5441a380fd05d2 0xc8c13989a50716) (w 0x3c62d381da81cb 0x278c0a6815518f5 0xf344b787b10cfa 0x221207dc6470ad2))) (q (q (w 0x3ec2aa85590af6 0x21a403887a30bda 0x12c448285a70016 0x54447800d1116) (w 0x5f405f8ae481f7 0x3c44d2815101f6 0x20e4191838b068e 0x222c2588905111a)) (q (w 0x4342e840bf801a 0x22142ac86e90c0a 0x1c43d185ed152e 0x75c434817d0c8e) (w 0x3c405f85970016 0xd1c124825101fa 0x9b44d2838b02a2 0x204411865701ca))))) (q (q (q (q (w 0x213c41c80230646 0x222c2588905111a 0x8e00a888f001a 0x212417481c3121d) (w 0x17b426d896e817f 0x30044d585bf01d6 0x15ac1e880bf1046 0xfe43d1817d02c6)) (q (w 0x1c423681d707f6 0x7ac2ac81db076a 0x181430485c90c8e 0x223c44387cb109e) (w 0xd1c0118011002a 0x21a41288249048a 0x3444585970016 0x2fc54b8884817f))) (q (q (w 0x2fe12882490b2e 0x34445859f152d 0x3961288249110a 0x241444684990021) (w 0x8c006888b0962 0x159411b856281e3 0x58c0ee807d015e 0x11c43d185590c8e)) (q (w 0x181430485c908d6 0x8ac30240af8b4a 0x21a405785a703ae 0x94405f80e501e2) (w 0x3444582450492 0x65414a40bf8046 0x4dc08080f71182 0x66c0ce88230136)))) (q (q (q (w 0x9043e5817d03ae 0xa52072c55904e2 0x40407b85c9009e 0x66c126809b0c0a) (w 0x3c607e809a809f 0x46c07b8c810529 0x19c07881c301ba 0x1564138804f03b6)) (q (w 0x194c10687a302c6 0x13e2d3864701ca 0xdb402789911045 0x12c4482809910d2) (w 0x222c05f8015111e 0x13e0118011001a 0x67c2d085e1152d 0x34445804f110a))) (q (q (w 0x26c0758ce4809f 0x223c2f08a970336 0x222c2cc8023002a 0x2e52072c885001a) (w 0x3c64428011053a 0x8c07880e51045 0x1ec0c440e5817e 0xac446082950382)) (q (w 0x6ec31186350c6e 0x27f2078c0f30532 0x223407bc11b0196 0x30a07dc88b120a) (w 0x3ec03e87a30b4a 0x2594463815901d6 0x13c07280f11046 0x9040118011017e)))))) (q (q (q (q (q (w 0x12c4006888b0f96 0x93a011c015111e 0xee2015c02d0056 0x17ac69186031642) (w 0x1bbc63b877d12ca 0x10041eb83df0056 0x16942388a690162 0x1ec03e87890f46)) (q (w 0x221c4278067014a 0xa742b7837f0046 0x542588905111a 0xb6006888b0022) (w 0x44075815901f5 0x13e016800d0962 0xf5405789e910d1 0x16342c8826b0bb6))) (q (q (w 0x194c0f5855903ea 0x344458015111e 0x3da027c02d009e 0x66c4d580eb02b2) (w 0x2414446802d009e 0x3444580110962 0x50425b8264805b 0xc7403b874d0b96)) (q (w 0x61437586fd1a1a 0x213c59089590302 0x169c1bf8023110e 0x24144468423138a) (w 0x264008829d0962 0x344458015005a 0x4ac18e404f81da 0x217c0c2866d05fe)))) (q (q (q (w 0x612057c29d065e 0x2c612789c70636 0x213c076804f015e 0x22344e28023110e) (w 0x4414e84b1120a 0x13e006888b005a 0x8c443884f10bd 0x18b2057c29d138a)) (q (w 0x1d342e5814107ae 0x7443758d0d063a 0x213c0578181030a 0x12c4482888d110e) (w 0xa744e285a70046 0x3444589ab0132 0x1f2404840af819a 0x73c18d848b0912))) (q (q (w 0x2bc12789c70162 0x169c211804f1356 0x221c427829d005a 0x22342b780110046) (w 0x3444584b1120a 0x10f447f840e805b 0x1134273873d028a 0xaec25f84bd0636)) (q (w 0xa8424480bd0846 0x8c00a8887109e 0x12c4482888d0b4e 0x42027c00d1116) (w 0x18440604091865e 0x213c04882bb09ba 0xc6c4a640af8022 0x8c05784bc8163))))) (q (q (q (q (w 0x241444680110162 0x2be258800d1116 0x243405ec1451a59 0x185c30784870846) (w 0x8c443884f015e 0x5405885a70ade 0x222c482888d0022 0x2bca057c4b1001a)) (q (w 0x6043a986f90796 0x108c15e873d0e76 0x2c40118887109e 0x344458905111a) (w 0x204446240bf8962 0x2bc20280bf0c2e 0x169c04c856f009e 0x13e006888b0022))) (q (q (w 0x2be25f844d0979 0x1e8c02b80790529 0xa0404d811b0562 0x1f240ac80fd11de) (w 0x223c2d3802d1046 0x15e006888b002a 0x32c02b83d70981 0x14e4207404f809e)) (q (w 0x15e21e85cb11ca 0x15c68680bd0d65 0x1224243842307be 0x12f446284c10c1e) (w 0x1ae40a28602817b 0x2434096817e817f 0x342c05f846f07f2 0x24426e40bf9a1a)))) (q (q (q (w 0x1f82048c84f087a 0x24418d829f09ba 0x12cc05f84c30b96 0x15bc0118887109e) (w 0x4400a85a7005a 0x222c2588905111a 0x1b545794091801a 0x172c02b875b0002)) (q (w 0x1a1407486b280af 0xbcc244848700ae 0x13c05e8091097e 0x221c42780990b4e) (w 0x22342b780110046 0x3444584b1120a 0x18d4230404f802a 0x6ec10382110c62))) (q (q (w 0x194c07880f30532 0x3745e9405786ce 0xac40e181630f12 0x83449d809b0f46) (w 0x264027886901d6 0x194c016882300ae 0x12c4006888b0f96 0x2a5a016c015111e)) (q (w 0x26c318819b09be 0x223c32b83671276 0xb444285a1002a 0x1da027c00d1116) (w 0xf7437e8b130c26 0x2c844ac8181030a 0x33cc4e280ed0846 0x3ac0278823053a))))))))) (q (q (q (q (q (q (q (q (w 0x8c00a8887109e 0x221400885a106fe 0x12c4482888d005a 0x9ea027c00d1116) (w 0x222c01688850b42 0x10ea02bc04f001a 0x130451a851d0bb6 0x15c0cd807787ba)) (q (w 0x13c28c882306ce 0x223c006888b0b42 0xb44428011002a 0x26c0758076809f) (w 0x221400a888f06ce 0x319c08e4057805a 0xbcc24384530486 0xb7c54a82f50982))) (q (q (w 0x24144468887109e 0x34445829d0962 0xb444283dd0022 0x1d8c63c828680ef) (w 0x19ac5e0852501d2 0x221c42784b50c32 0x222c2588905111a 0x440118015001a)) (q (w 0xb444283dd009e 0x25c18d83b88123 0x121c1218c670d66 0x177c04888ad0c1e) (w 0x24144468887109e 0x8c258800d1116 0x22141ee804f0022 0x6ac14e8573005a)))) (q (q (q (w 0x1dc0768011110a 0x66c02b8823005a 0x90c1978cca8123 0x3b404885790c1a) (w 0xa740d583dd00ee 0x223442780571046 0x3444584b1120a 0x13c01688850022)) (q (w 0x3444585990336 0x332a02bc02d110a 0x259460087351642 0x8c00a8887109e) (w 0x285c30a804f06fe 0x15f430980110c1a 0x223402b859f07ba 0x3444584b1120a))) (q (q (w 0x9da027c02d110a 0x13c411865706ce 0x22b454a851d01d6 0x2a5c2be85db0c26) (w 0x167c02b8015111e 0x22141ee800d1116 0x9ec442402d805a 0xa52027c19b0376)) (q (w 0x29403d81ed002e 0x2bcc098881c80af 0x213c39e87530796 0x26743818023110e) (w 0x20e42d380990646 0x241444685cb005a 0x1de258800d1116 0x3f42f6896f04f9))))) (q (q (q (q (w 0xa7c4118217021a 0x223c2e480770692 0x26740a886e9002a 0x1e8c28583470646) (w 0x2644348647091a 0x169c2588905111a 0xb441c800d1116 0x24627c818102fa)) (q (w 0x267404881310eed 0x223401688390646 0x12c4006888b120a 0x130c3e48cd08123) (w 0xc8c4e78b070d12 0xafc69f8076812f 0x25c048820f11ca 0x8c427827f0b4e))) (q (q (w 0x12c4482888d0646 0x34445802d1072 0x12a41ad8cf880ef 0x24610785cd11ca) (w 0x25e0dd81eb0cf1 0x6b45a283d5110a 0x222c482888d0016 0x17fc2fd84b1001a)) (q (w 0x173439e87530122 0x83c47288230c2a 0x5444384a9189e 0x12c4482888d0046) (w 0x34445802d1072 0x17ec30686868123 0x13c1ee8a9714fe 0x165c0f5819b110a)))) (q (q (q (w 0x223441181f903e2 0x12c4006888b120a 0xa0c3d1807d04d6 0x105a027c02d1072) (w 0xa40c1871d09c6 0x1ca4027829d1392 0x221c427821d050e 0x241444683230046)) (q (w 0x222c01688390962 0x1dc048817d001a 0xa40988628809f 0x8c443829d1392) (w 0x269403b80910646 0x222c482888d009e 0xb441c84b1001a 0x6ec21a86c68047))) (q (q (w 0x245417482070c62 0x208c32b80fd0322 0x13c67c83470046 0x5444787cb00ee) (w 0x2414374888d1072 0x3401684b11116 0x7c443081ca8047 0x1a440f580570f46)) (q (w 0x81c117823d0aca 0xb1c4528853081a 0x15c0f9404f831e 0x1b1412d826103e2) (w 0xb4402788fd0432 0x22240fd887d114a 0x5444787cb031e 0x222c48286e9111a)))))) (q (q (q (q (q (w 0x20e406c800d0962 0x1de011840d005a 0x1e8c43083430ed9 0x325449a82948123) (w 0xaac3b682a7060a 0x1e8c06c809110c2 0x103404c8869091a 0x169c25889050046)) (q (w 0x34445802d00ee 0x26e03a87688123 0x119c3d8896f0bad 0xd1c36386c508c6) (w 0x18c431a83290716 0x21a4048827f0c56 0x1ba401180770132 0x54447802d1072))) (q (q (w 0x222c2588905111a 0x32542f640bd801a 0x118c2b5803112de 0x33c44286530ab2) (w 0xc4411e838b068e 0x1da40a880bd0472 0x26c41180910326 0x169c434848d0f46)) (q (w 0x103403b827f0132 0x221c427802301b2 0x223441c8015111e 0x12c444589050dd2) (w 0x14a006c00d005a 0x14d46614015822a 0x4a4320813511a6 0x8e48287cb0b06)))) (q (q (q (w 0x272a016cb051209 0x21c40f40318346 0x86203bc835001e 0xea433f85ef0382) (w 0x274a048c6c70d92 0x642f782190316 0x11dc364861d0cfe 0x2f62ac801b0d8e)) (q (w 0x29e205fc0eb09c9 0x28411686bf0336 0x195431a86330aaa 0x62c2b240c1820a) (w 0x462061c6410baa 0x2de4004828b0b02 0x19dc29f837911da 0x30c082865f0dd2))) (q (q (w 0x197c37485a50182 0x221400d81050322 0x2632f84d91046 0x3060dc81110f15) (w 0x208c067c53f1551 0x11e441a40098012 0x376006887681b3 0x2632f800909b1)) (q (w 0x2082072c831029d 0x392078c81f0016 0x66c53a40e58036 0x3de5fc883881e7) (w 0x7c207dc00910d2 0x32c2c74101831e 0xa6c0c782c8821b 0x9ac080819b05ba))))) (q (q (q (q (w 0x4461c683910622 0x2b54088807d0f45 0x55c2ed87ea8223 0x3fc32a87af1652) (w 0x45600688770a7e 0x66c3d181c503e1 0xa6c05282dd02a6 0x63403182c9052a)) (q (w 0x23f4088833f030e 0x19dc31f8115068e 0x8fa031c5a50036 0x14fc32a86c70cce) (w 0x13a088c00d10ee 0x205c08888fd021a 0x21a441c80630dd2 0x2400d865f01f6))) (q (q (w 0x13e3cc84ca8013 0x133c16c87d5100d 0x1fca031cbf90012 0x2432f8063099e) (w 0x4ec07e881880c7 0x126403140fb8a66 0x18c081800880c7 0x9442ef82e680c7)) (q (w 0xc3c625838b0b9a 0x345425541038506 0x4462678008821b 0x219c00f87d5103d) (w 0x3ee0ad80fa822f 0x74c5e0848b0281 0x11f40748103004e 0x256404080290c52)))) (q (q (q (w 0x207c14e8421138e 0x1a9408b887301f6 0x219c1ee884710da 0x3a619085a510d6) (w 0x1b4400f80e5103d 0x3ac07940e590ce 0xe341a382f105d6 0x20d432b80750552)) (q (w 0x173438440f387ba 0x3ee238830f0a76 0x11f43438bc10f29 0x9c23781bd0bf2) (w 0x21b417a85df01f6 0x2a5a07dc3dd108e 0x1f42fe81010336 0x9ac141879f004e))) (q (q (w 0x3cc40f80fb0716 0x394439886b0d4a 0x219c004883501d2 0xca42d280630222) (w 0x44407480e510e6 0x260048063106a 0x172013c0130db5 0x19540ac836d01fe)) (q (w 0x1b4534405d8012 0x1b602e880480c7 0x71c0a189a7017d 0x195c1b383ab0382) (w 0x5041dc8254817f 0x1b0c06980cd0a0e 0x108414e89fd065e 0x6c0b380bf103e))))))) (q (q (q (q (q (q (w 0xf74423886d0db2 0xdfc03b88730b3e 0x1b447480471186 0x24008805d0012) (w 0x17637480ce8013 0x19ac25e80af0a49 0x1cb42c9860a80db 0x166440140af9a2a)) (q (w 0x39645780f0817f 0x3a6442833510ed 0x11a079c4991119 0xcb420e40fb9186) (w 0x4064e3824f0162 0x5207bc0f71045 0x1c6c0dd81050212 0x194c081c1eb0ab2))) (q (q (w 0x52084c00901ee 0x19e40b68a8500c2 0x6ec329855903d6 0x2407b8109002b) (w 0x2fe43f94061899e 0x3de03082d90cbe 0x3dc03080150011 0x3de369802280c3)) (q (w 0x3ca084c1eb0011 0x3de030800901ee 0x15641b9836d0179 0x3ec32986d90a56) (w 0x424004806101ee 0x10e462682c680c3 0x10342b28569007e 0x2f62ac81eb031e)))) (q (q (q (w 0x15640c7840d1369 0x42615582c881ef 0x1244168825d0431 0xdcc4be80190a6a) (w 0x6c2ac818f0186 0x1840f5863f0ca6 0x3da061c8170012 0x184004850503d6)) (q (w 0x4406e80c301ef 0x131c01340c380c2 0x14ac32986d10c7e 0x2403080c3017a) (w 0x174c05a40278036 0x131c22d83370db6 0x194c00d86d10c7e 0x30c46180610012))) (q (q (w 0x18407b880680c3 0x1864348027804e 0x52034c3df00d1 0x30e0048061099e) (w 0x207c267801f10cd 0x7e01380610186 0x13a07bc4cf00c1 0xa4314896b03c6)) (q (w 0x21b419180811392 0x21cc627884710ce 0x2b2c048404f853a 0x14cc1b688fb1226) (w 0x20d449986d90ca6 0x2400d80f7009e 0x7c061881f00c2 0x2f40044027804e))))) (q (q (q (q (w 0x45200fc01f004e 0x16ac33b882306f2 0x33c0744027803e 0x197c01386e91046) (w 0x20e2013cbf906fe 0x9e01380f3005a 0xc841f9402d899e 0x13e3688af5068e)) (q (w 0xb401387d50165 0x20dc5fc802d01ca 0x9c461802d01f6 0x2ac27e8778804f) (w 0x10ac23680d70fbe 0x5942ed8c210c0a 0x9fc60283f3068e 0x19cc2d380270642))) (q (q (w 0x19cc41c801f1046 0x3464302402d9046 0x1862ed87751842 0x962016c53f0059) (w 0xd9c0b9409186fe 0x41404888430187 0x9c352802d1682 0x414061402d9046)) (q (w 0x176340865f00ba 0x11b403583db0801 0xb429f805c80d7 0xb65fc80271046) (w 0x20e435287150045 0x133c016802701e6 0x7c04c88770047 0x19042e98336805b)))) (q (q (q (w 0x4c04c804f016a 0x7c04c80fb106e 0x9c0598653098e 0x2452009c023005a) (w 0xaa403a8105124a 0x5441a387ae8047 0x1702013c99d07e6 0x24c40d1829711a2)) (q (w 0x17241fa402d8caa 0xfe40168abb09f2 0x3fc14b80270622 0x208c44289310a7e) (w 0x19dc00886550cbe 0x9fc01188170c7e 0x9e009801f0b4e 0x7c13f80231045))) (q (q (w 0x184594402d8026 0xe44073834709c6 0x48414a404f84fe 0x86c277821906ae) (w 0x10ac2e4848f0d42 0x176c0448c210c0a 0xd34594814d0292 0x18fc33b83470692)) (q (w 0x1763fc853f04fe 0x154c30b83c70245 0xc94099849d0942 0x9fc1f987f7062a) (w 0xd1c234805c80c3 0x1e8c0ab804f00c2 0x19dc0028559091a 0xb42d389170c7e)))))) (q (q (q (q (q (w 0x14fc07f801104ba 0x7c0098817004e 0x4441c865f0036 0x5a405740278026) (w 0x24c42f08025005b 0x348413f8031060e 0xc5c01640318b4e 0x169c4ce8857064e)) (q (w 0xc5c018402d84fe 0x4345d1403187e6 0xd3414781690436 0xc41a383830692) (w 0xc1c4988025005a 0x9fc01188230346 0x197c00888390dd2 0x221c42786810caa))) (q (q (w 0x7c00988850b4e 0x4c3564023804e 0x1da441c402d8046 0xc600f80130022) (w 0x8fc03086670525 0x4c00888390062 0x221c42780270d02 0x7c01688230046)) (q (w 0xfa011c4cf0a7e 0x2640424027913e 0x4e00f80230026 0x21a2011cd3f0b6d) (w 0xc6267802d8026 0x34fc3f488a10225 0x93c4ac88e503ae 0x331201fc29d0846)))) (q (q (q (w 0xc408b404f8cd6 0x4c4398013005a 0x18605c8b9080bb 0xf2c5798d570de6) (w 0x1d6c5e0874f0f8a 0x3084302842b08da 0x1a9426d89e30bb6 0x1846a040918b4e)) (q (w 0x13fc10140619aae 0x2e444ae8617118a 0x1d8c03640af8646 0x4c437789cf0d12) (w 0xed403080af019a 0x6454c84250336 0x195c3528091119e 0x142c1a38323134a))) (q (q (w 0x1840c0804a80c3 0x3f40a4815f0b4e 0xd1c348879f0a66 0x21b44d2850b02a2) (w 0x219c016805d108e 0x4c40f801f0062 0x20d436c84e08097 0x4c016881f0096)) (q (w 0x13743e4811c8097 0x6143b0848b080e 0x12a40408349016e 0x1862d383230a16) (w 0x27f4066804f0d11 0x9bc27c846d065e 0x1824302846b0856 0xdb460381810bb6))))) (q (q (q (q (w 0x18441a86d9007e 0x12c14e89c50846 0x169c423886d0d4a 0xc4433802d00ba) (w 0x1d1201fc01f0026 0xf2c201404b86ce 0x34343a685cb0c02 0x259460082050dd6)) (q (w 0x256401481cf03aa 0x27143938311138e 0x1a94025881f053a 0x1742d3884710da) (w 0x9c4135803110ce 0x20d436c8ac104f2 0x4c00f803f04fe 0x26c02e4029805a))) (q (q (w 0x4c0148011106a 0x16c25e402d803e 0x19ac55d872d0d1a 0xc9c4d685cd0c1e) (w 0xb6c564403f84fe 0x13e3e4866e8097 0x121c34383d70879 0x13c25e84c10c1e)) (q (w 0x1cdc3b0804b0652 0x9fc2d3886d016e 0x211c018886700ba 0xd341a486a5003e) (w 0x207c0148011106a 0x1d6a027c013005a 0x1cb4346804b0852 0x173401f866b1576)))) (q (q (q (w 0x21b40278327135a 0xb440f827f0b4e 0x1740148011106a 0x4c423803110ce) (w 0x9fc02086a5003e 0x4c02e8011106a 0xbc2009c029003e 0xa74211401f820a)) (q (w 0xb626680128053 0x1c2c250802b0ddd 0x140268ca90732 0x1c12018c55b053a) (w 0x6c10d831f0332 0xc61a38030807f 0x66410c82af05d9 0xcb439b40418036))) (q (q (w 0x6c10c404b8636 0x16e00d87f8809f 0x32202ec01b0139 0x6c18040618036) (w 0xcac18c841c8037 0x35c41282bd006a 0x278c092406d853a 0x246267888a8103)) (q (w 0xa7406680d30a95 0x2760d2857e8137 0x1ff2048c4d10121 0xa441a040af80f2) (w 0x2ce445809110fe 0xaf205ac5a30729 0x37205bc2b901c6 0x135c05940918122)))))))) (q (q (q (q (q (w 0x1fd449140918122 0x2ce13f85dd107a 0x290a05cc6070085 0x30e3348501195e) (w 0x462064c21f0d05 0xba428e819b0ac2 0xd9417e810f1a6e 0x328c0ff40cd8bba)) (q (w 0x200c44b40cf84e2 0x38e17c883681a7 0x11b4237801d1779 0x169401e81a701aa) (w 0x1a543c682be803b 0x1dc439403d8122 0x15e4028857a80ef 0x38e071888080a3))) (q (q (w 0x20ba01ec0c90079 0x272007c00f010e 0x177401e408787c2 0x2760e180a2807b) (w 0x296c486844915b1 0x2b441e87a51206 0x24405883dd0b3e 0xcc25b83fe8147)) (q (w 0x401580250c32 0x93c14e81010eae 0x64e3804b0e56 0x184430a80d500a1) (w 0x1ac62f40258bba 0x18642b68ca90906 0x12c38687570512 0x144e3824f0162)))) (q (q (q (w 0x266414e8669142e 0x1f82019cd5b02f6 0x1a9c24480ed132e 0x77c4ac85cb0302) (w 0x115c1978669053a 0x32bc1ae404b800a 0x285c1008179019e 0x223a028c0910cd2)) (q (w 0x20ba067c0910026 0x220206ac821005a 0x20da072c8ab005a 0x223a073c845005a) (w 0x20b2074c877005a 0x6c41d8402f805e 0x20f41ee87a5015a 0x25aa079c0910b3e))) (q (q (w 0x254c05187431a62 0xf7405687a5107a 0x2b619180910b3e 0x21da051c12f0145) (w 0x1dc43440e381c6 0xb4007888e81ef 0x171a007c0e501c6 0x8d2072c1eb0ab2)) (q (w 0x3c07340fb8026 0x4060098874801f 0xc2023c047106d 0x26c5c8403189f2) (w 0xd3c026829d000a 0x17c43aa81be809b 0x6ec093809702e2 0x25e2ac81eb0cb6))))) (q (q (q (w 0x1a9404b804d1041 0x58441b409b90f2 0x134c009410d8122 0x244086809b1106) (w 0x183c036409b899e 0xf041e9849f0042 0x93c0be897d0ad2 0x2f94446864101ae)) (q (w 0x40c41184cd10d2 0x22140f586590ab2 0x26c06e80e9110e 0x5404b406d8122) (w 0x1b4269800c802b 0x24400a82d8812f 0x20c3b98806802b 0x540098875069e))) (q (w 0x12c404888c3012e 0xac573409b80da 0x5e407c8a6900d2 0x1432f806700fa) (w 0x4c43a86690962 0x19e04885a51186 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,170161456337597892044815892178130102976532),(1,17614360245290690267137311267474489384),(2,67),(3,10847144930335655264275),(4,1148544363044741160),(5,66527433515093),(6,1835095),(7,567521730890481728),(8,1581108),(9,17114497145),(10,8523359648925926989864),(11,134151425646644),(12,14631420108),(13,12819341489),(14,314474251143484147357626941487),(15,1108003718585311284),(17,3837337145229770563589),(18,172884047884205442401476531998679951048744),(19,73753035240609066991657012),(20,562980193548214313),(21,37936842579973),(22,17114521721),(23,963870384137904182),(24,8154321115393154277429),(25,172884213733463819095938469586173237207060),(26,572024226576769071),(27,6752080356856828846167),(28,6752080356857969696855),(29,9187334333252005560372),(30,4685941425711878610964),(31,74355690090206353730936852),(32,1107986125325435030),(33,73752813807614341028053125),(34,16712015912),(35,8301998720045908934720),(36,571992890830938153),(37,314474552821518705606951084073),(38,572004436038574133),(39,12483674284),(40,1416267478904535568895121600442975942974283817),(41,1044926384022028328),(42,104465886683271),(43,1099006411377377320),(44,6752183940747769995334),(45,139100905914420),(46,1040437629076996246),(47,544992185599828009),(48,1040437629412630673),(49,57179168186373),(50,1108003718115483700),(51,524927986978400899441558355986),(53,57179906580487),(54,56080864813096),(57,876630),(58,100609676443681),(59,1013426472713093184),(61,9195003944),(62,9731907624),(63,69827377504311),(64,77078097870478052389249170),(65,1144053409075879989),(66,14362001460),(67,495453140527947783),(69,824228557777330246),(72,983093),(73,9371981886636100870229),(74,544994385696464934),(75,117104833896488),(76,66526292647977),(77,1040387593378111528),(78,127006345191559),(79,9372063008604333727829),(80,124807321936022),(81,314474552821523209207316652065),(82,9195020328),(83,14967038156),(84,314474552821527721604446437441),(85,414377898989232148),(86,2576175536713918129826338819186732),(87,1116972981668618360),(88,68723436593172),(89,21104009709399053510779466306019491881),(90,463901001410486280),(91,32038969428723673919160326),(92,604183051523782053477435375749),(93,1148548762098712766),(94,1135034113917878312),(95,1139537163924217961),(96,968374534258720808),(97,172884213733461340495813698186902864511020),(98,100067571884085),(99,74357940935338842264133787),(100,60480119349293),(102,7932969247037027319911),(103,123159530422325),(105,1035945570361876582),(106,819724409534857270),(108,7896161332229927927872),(109,10000425012),(110,1835222),(111,4575283467173465800748),(112,10000310324),(113,117656066375744),(114,1139540463600304168),(115,864760405808562240),(116,123153759019094),(120,7896161326732369788982),(121,2576175536713918129826338148098092),(123,116556554731584),(124,1117010369560313872),(125,1139528367697019001),(128,116556689252436),(131,1139537163924963430),(132,1098981675722113076),(142,2150170653798250262905154383044652),(156,571992890830880815),(158,572014334193680422),(167,103366374359080),(174,4685864854624353656887),(183,9150256165631946276916),(186,572025876515356719),(187,2040039),(188,563017030610558984),(189,8389304397),(193,1315075283132653572),(198,103363018915880),(199,11073388584),(201,11611185204),(203,11074052148),(215,9003074081738141540485),(217,100617059360808),(218,96218475716648),(219,127005338427432),(220,100616522227752),(228,41875671909497801828624671033093308457),(230,136355080093737),(239,69827377856572),(242,572013783363805225),(244,17614380458366584147917967953282351108),(245,15638257704),(248,792724804889280552),(249,1044931881714614312),(252,1044931881580167208),(254,4685891865225860669488),(255,69827176153135),(256,314474553374853472174760861705),(260,2398355985748178935849),(262,135248050724881),(265,122106193817080500637327413),(273,59927746158624),(275,139096341798967),(276,4058752106315032969261),(280,172883715313535171324557056261074998116396),(285,35738087759892),(291,4685941425712012869679),(293,572013781216280623),(295,30240126828564),(299,824256050333138984),(303,9076838540038198648975),(305,16710942784),(307,74960411403087976164425768),(308,37782953672042881120419886),(323,118781573940566444449562664),(326,1237124),(330,9798992004),(340,12282388532),(341,12550823988),(342,12013690932),(346,70126183859667699789512744),(353,69825901379671),(355,103365100077108),(358,1098976176620339252),(364,963886880704634934),(379,574473998380472134501881274390),(390,32038821863774984626946052),(432,14942245543610643791878),(439,999912929481638033),(443,9408839372927153684625),(446,982956431121395484359301439494),(448,572014334193418278),(451,1108008663300120617),(455,887277852243435580),(460,3173222820734921252885),(484,14647106643980540108804),(505,35738289143849),(516,1491011),(518,2007092),(521,572025879132758064),(524,2576175536713438473953523349798958),(527,8322211925),(547,954863736451006548),(549,14429978688),(555,8523538511),(559,9076897063189559279668),(583,4575283464424686731308),(588,8389304373),(593,46733808115765),(628,7084351447509968093238),(637,2535563671855448907461402672087084),(645,562985691710398505),(657,262472003637517751442032934956),(674,495453140528062471),(680,16979255381),(681,50583239294995),(709,123159530414133),(748,138554371571884),(761,68725181480980),(801,69826370822199),(805,1098981675453677620),(816,314474552969110681943133405239),(840,8389140497),(849,3837386676579804192790),(854,15503646772),(858,1121499673590276148),(886,4685941425712683999273),(892,1823994134176776196),(907,8560307161585163599924),(908,1148555906574876724),(912,3252517),(919,76473634987712128990503090),(921,1769972931565568044),(923,1783483730447679532),(926,1842030525603495980),(929,14942340130748496445506),(936,571992889958408224),(939,26643054691),(951,1139547059529613432),(963,572024777003687974),(968,1153060604707446836),(981,17114259508),(982,572025876515315760),(985,262470492295757778017409187846),(987,100615448461398),(991,69825901289534),(1008,302088200514816231442559287346),(1011,572025875844210733),(1017,1117010369560707136),(1019,35738289045525),(1021,33539064520726),(1024,16711860310),(1027,138552828133500),(1030,262472003489939295253937274900),(1031,69827377619015),(1033,69827377856565),(1035,2064508),(1042,46733271162933),(1043,314468810017979611403778146310),(1064,1107986125392363572),(1066,172881056005580873152281374899546896875524),(1074,963886876879142965),(1092,116009483796532),(1096,3911124121526621863942),(1112,69827377741886),(1115,572008835561537558),(1116,1144031967324389497),(1121,8120885333),(1123,34088551882774),(1125,12282011700),(1138,68723436593188),(1140,1035945576267456614),(1141,544996034964226096),(1143,140200014921878),(1145,118210453495860),(1147,572024229194113079),(1169,572016533216559145),(1175,572023680378134576),(1177,116559037759552),(1182,9335052421375286984858),(1184,1819512527936528430),(1193,69827377725500),(1194,571992890495352870),(1205,51131653275669),(1227,69825095983126),(1228,571987392802971689),(1230,35738154770464),(1238,68727664549933),(1294,572008833883758630),(1328,4058752127206894788649),(1331,69827377872990),(1344,1035944471051493460),(1388,69827377872958),(1415,8191210140627239051399),(1433,69826370871355),(1435,33539064520742),(1437,468430992672219143),(1438,468430992672809039),(1523,52232909922324),(1527,549493036112338997),(1528,46733606690866),(1532,46733606707253),(1552,495453138984640553),(1567,571992890830938160),(1568,9408852908469007302810),(1583,2576128490155799620174094440783916),(1587,563017030610559046),(1597,16040902799),(1599,292763115857453076),(1612,1148554810553598177),(1623,2576128491667288936085707345477676),(1635,14161494171),(1648,14905446623357811671084),(1657,463904850171043881),(1670,68726724976693),(1684,1639378441399410732),(1685,105007723020320),(1691,6752183940747769995358),(1709,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x46c07582f7118d 0x433080cb00ce 0xa1c39480070b4a 0x24cc33487e7006a) (w 0x21b400a809b01ee 0x7ac04b801310ea 0x1b446184b1000a 0x134c47440018122)) (q (w 0x1b4258800d0002 0x1e2b780018122 0x88a00ac4d301b9 0xd60ef80ad0146) (w 0xba033c09f10e9 0x1a60488807044e 0x230c3f3886d01e5 0x19c034800105b2))) (q (q (w 0x5400480050cbe 0x21d2033c091000e 0x1c00a80090126 0x1401a40698122) (w 0x230c3f9832310da 0x54048865f0002 0x167c045403580d2 0x19c00380d307ba)) (q (w 0xd601a809100d2 0x4034803900cd 0x107c07b40018122 0x5401a837f0002) (w 0xd600a88648003 0xc43340398002 0x21e414e824b10f6 0x240008883069e)))) (q (q (q (w 0xe0488007002a 0x11345f3803d0a45 0x3f402c8d3701ae 0x21ec4338005003a) (w 0xbc04885dd1666 0x220c43c80390006 0x1c00a80090002 0x201c00380bf0122)) (q (w 0xe0488039002a 0x4001803901c5 0x208a001c4cd0003 0x12c40264009899e) (w 0x112c00080090002 0x2fe4073401d8002 0xb400e887501aa 0x425880030122))) (q (q (w 0x34a4142892e8007 0x60c01584a100c6 0x1ccc390877b0e7e 0x35c11287370e7a) (w 0x151432180b7104a 0x133444388690bba 0x91c1bf8005099e 0x4258806d053a)) (q (w 0x13342c5401d8122 0x400e802b899e 0x12c4048806d0b3e 0x133c074401d8002) (w 0x4258801d005f 0x400480030122 0x8ec01282ba8007 0xc8406b8499007e))))) (q (q (q (q (w 0x133c266883910d2 0x41432e809100da 0x12c400182d300e6 0x244258802f0002) (w 0x167c442401d8002 0x1c04884cf004b 0x33a00ec01d0002 0xc0038885019a)) (q (w 0x426784cd003a 0x1c01280908007 0x600084cf0006 0xe1a783210411) (w 0x1e000826d0271 0xf0c27e848f0461 0x2ac308829f18fe 0x1264003c4a3000e))) (q (q (w 0x141908bf101ae 0x33c41c88690002 0x133c2588073099a 0x7604880010b56) (w 0x2982012c4cf1119 0xbe000880f0bce 0xe626784cd019d 0x35c24e85031019)) (q (w 0x29842bd83d90c26 0x25407b813d0bba 0xdfc25880050346 0x7426680910002) (w 0xfe2678884807b 0x13ec2ee808706f9 0xa4017873710d2 0x33cc01e809506a6)))) (q (q (q (w 0x133c266803f0346 0x24400080051332 0x24f2017c0090072 0x1cbc06281490062) (w 0x3fc25884910a6e 0x8c2018c01d02b2 0xf0424f860f0906 0x10942e9848f0ad6)) (q (w 0x51a01cc641000a 0x23c264835f198e 0x29c00c83e906de 0x5f43d180310072) (w 0x93c2ac8641041a 0x209406b832b0632 0x3fc0ac8025099e 0x3c07b899900e6))) (q (q (w 0x400e837f0962 0x133401786590122 0x2fbc2418c5e801f 0x1cdc37c875700d6) (w 0x6606883530426 0x2b641cc84531019 0x21a2018c0051162 0x640184039899e)) (q (w 0x19a46ad817b0066 0x1444788871332 0xa401c856f0962 0x401784cd001e) (w 0x242678091005a 0xcf40308386801f 0x33c066888500ba 0x426784cd004a)))))) (q (q (q (q (q (w 0x41432e801d0122 0x42d5802b001e 0x6600a800f8122 0x11a00ec00f01b9) (w 0x4c00e88b9009a 0x244007801901e2 0x400180f6804b 0x24400780131172)) (q (w 0x19842ee804a8007 0x9404c886d0006 0x6400980f11172 0x3c0488001000a) (w 0x3c00c88668007 0x35c1908006804b 0x3ec00e804717e2 0x144408025092a))) (q (q (w 0x3c43d80910002 0x9a2003c00f006a 0x254c0ba84130696 0x142c19780051026) (w 0x8a200ec00104fe 0x2a0416180b30c2a 0x14041845711d2 0x4c43a8001001e)) (q (w 0x1c005801910e6 0x4c43a801d0122 0x244003800b0032 0x2c00c80f7003b) (w 0x6ba012c091000e 0x172414a811b0142 0x188c158817d0196 0xbb447280b11a1a)))) (q (q (q (w 0xd9404e865b00a2 0x24cc01b886b01fa 0x21b400e80d9004a 0x2c00c801310ea) (w 0x1400182d3000e 0x16ac00780910002 0x52000c0010122 0x40424003899a)) (q (w 0x1e2ee8660800b 0x3e2d382d30812 0xa8c16f84b50fc1 0x19a416984090832) (w 0x1fec10040158a3e 0x319c0bc81df0972 0x19a445880150b96 0x19842f28457001e))) (q (q (w 0x3e16984090b4e 0xb8c16f819d19c1 0x10242cc8006802b 0x47400a400785a6) (w 0xf1416984090e86 0x564cb88b7061a 0x7cc029801b00a9 0xf7435140198372)) (q (w 0xde401d88ee803b 0xad2012c0010552 0x13a014c29500f6 0x1e440da805b0212) (w 0x405281f900a6 0x14c0db805a8057 0xa54014807b031a 0xa600080170056))))) (q (q (q (q (w 0xc2068027058d 0x416640278002 0xb600080da8057 0xab2017c00101c1) (w 0x420640318002 0xd600082a88067 0x64a01cc0010555 0x40cb403b8002)) (q (w 0xfe000864a807b 0x1ad2025c00108bd 0x43d5404d8002 0x14e000805a80a3) (w 0x1c6202ac00102dd 0x442840598002 0x17600088ca80b7 0x1ab2030c0010e2d))) (q (q (w 0x444440638002 0x1a600088f280cf 0x42035c001031d 0x403a40118002) (w 0x196000806480db 0x15a00bc001002d 0x40a740578002 0x1d600080c080e7)) (q (w 0x7a03dc0010179 0xd3c0fe40018002 0x2cf459d87b2803f 0x287430a8617054a) (w 0x7c40cd82e305ba 0x13f44b5801f04d6 0xd842504083869e 0x30fc3fb89410aa6)))) (q (q (q (w 0x6a40d581f104d6 0x9a042c34f0336 0x3940f580290d26 0x1ea013c03300d6) (w 0x5dc3f9407b8006 0x2141c040879076 0x169444280570106 0x222c37380270052)) (q (w 0x1024019806b09a2 0x221c00188690d4a 0x9e0088839069e 0x2152014c5a90dd9) (w 0x8c24e85530c2e 0x7c3fb8325062a 0x9c13f85a907e6 0xc4348409102e))) (q (q (w 0x4441c834f110e 0x374008883900fe 0x3082013c4cf0047 0x15e2d4846d0bc6) (w 0xd3c0ce878703fd 0xc008883480ff 0x21600887f28107 0x21b4003807b11d1)) (q (w 0xc11388c3100e 0x1efa045c027000a 0x1ec4208895069e 0x14045876f0022) (w 0x8c26b80270006 0x1fdc00f88908117 0x15c1a7827f0342 0xa9411281e8803f))))))) (q (q (q (q (q (q (w 0x25540eb8b3700de 0xd3c1f9801f03b6 0x22c2d4827f00fe 0x219c43d8023008e) (w 0x9c43f8003004e 0x21c35588f6803f 0x443348661001e 0x89c4368807000e)) (q (w 0x9c20480030016 0x126a003c08b0b52 0x1fc47b84fb104e 0x3bc0ae86690902) (w 0x1024193831701da 0x1dbc403808b1136 0x21c40088841004e 0x3e00f8003000e))) (q (q (w 0x1fc00a84fb0935 0x12418b8327001e 0x44420834f02ba 0x21c444d88070902) (w 0xc00f80070ede 0x1e04580270812 0x107c03b8029020d 0x1c4008177100e)) (q (w 0xc01180270116 0x22c13f87ac801f 0x794131400f801e 0x22c0038801001e) (w 0x4044384007804e 0x56074888a801f 0xc00984cf1105 0x4e0038015000e)))) (q (q (q (w 0x4c43f84cf0029 0x15408d4013800e 0x3e403e84bf01d6 0x22541ee815b0d22) (w 0x12c4008807b0fe6 0x222c2a8841f0902 0xc00780131186 0x135c06e401f800e)) (q (w 0x7e00f84d10047 0x2d2006c00d0029 0xca41f9401580e2 0x1840274027883e) (w 0x1762014c0310242 0x159439b83cf0436 0x8401e83c90ad2 0xa2010c4090066))) (q (q (w 0x2ec0108295005a 0x53463d8089011a 0x73407580f90292 0x15442b7801d002a) (w 0x22a429985a904fe 0xd241a6834702b6 0x3c461889b004e 0x4c25887f3003e)) (q (w 0xc003800d0022 0x761c78042802b 0xec00b80af052a 0x31c12f8089009e) (w 0x14140198149029a 0x3e42ac83470652 0x2254329841f0d22 0x14cc0ad8027002a))))) (q (q (q (q (w 0x230c25887f31152 0x3c00680130022 0x8600f8003000e 0x52c063801d009d) (w 0xdda00ec0030066 0x194c10885ef0102 0x13c62080b88053 0x19c36380390a9a)) (q (w 0x4fc04780590056 0xf403c8029003a 0xcc010828d01ea 0x15641a383290a0a) (w 0x194c20f869101f2 0x56c0138015112a 0x12c43f988a90a66 0x3400980111186))) (q (q (w 0x7c0018007001e 0xa345878294802b 0x3e400a802f005a 0x56c01383470d22) (w 0x107c3f988a90a66 0x4400984b11186 0x1c007801f001a 0x3626880078006)) (q (w 0x3406e84d7000d 0x20aa004c009000f 0xc00482d909ae 0x299a003c0071046) (w 0x2634285cb195e 0xcc02e80170529 0x1d4006c00700d6 0x640064013800e)))) (q (q (q (w 0x1ac0058597002b 0x2e002800700e6 0x7c200ac0450029 0x3422380a504ae) (w 0x6cc035800300ba 0x1c0398053000e 0x660018868802f 0x21c400785990151)) (q (w 0x4c433884710da 0x21cc003806310d6 0xda00ec003002e 0x326443a801f8b36) (w 0x21cc00c801d008a 0xcc4358867002e 0x4c00380630006 0x5c009800a802f))) (q (q (w 0x99c00d81f08017 0x17400680a50372 0x2c003807300d6 0x1cc03580148017) (w 0x212005c0070016 0x54009800b0006 0x2e003806b00e6 0x14c01f803b0081)) (q (w 0xcc02e87b700ca 0x36003865d0962 0x23ac49180c901bd 0x1b44ce87511666) (w 0x2c003859d04fe 0xca469540138bba 0x632e806d0002 0x1a006c00d102d)))))) (q (q (q (q (w 0x22a2000c00d0002 0x1c031889900be 0x36001800f0016 0x3200ac0010009) (w 0x724026400d80a2 0x16740548012802f 0x21ac438800f0016 0x18c001886d108e)) (q (w 0x22007c015000e 0xd441a589ad0186 0x1b42ee86690722 0x226c42d841f04fe) (w 0x540078099112a 0x34005800700c6 0x5a004c007002a 0x3601283790216))) (q (q (w 0x600480010045 0x168406c40098106 0x12c4008883b1082 0x2c00380630006) (w 0x17cc421400f8002 0x32c01f831100a6 0x16c020804b0076 0x1432e8069021e)) (q (w 0x1c0198009001e 0x20dc26880058002 0x7c20f40098002 0x20ec0048003106a) (w 0x3e00380630002 0x3c422800d09d1 0xc41a80090aa2 0x2c031803505a6)))) (w 0x1c00286510002 0x22 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h36 h44 h48 h56 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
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
  have u173 := (R Z3733 u205 205)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4035,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1052 21),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u56 Z2875 56)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4131,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u56 Z1201 56),(R u57 Z2067 57),Z3158⟩,⟨(R u76 Z546 76),(R u85 Z1475 85),Z2346,Z3351⟩,⟨Z897,Z1608,Z2626,Z3824⟩⟩,⟨⟨⟨Z35,Z4055,Z35,Z35⟩,(R u21 Z1079 21),(R u101 Z1901 101),(R u121 Z2933 121)⟩,⟨⟨Z385,Z4159,Z385,Z385⟩,(R u57 Z1245 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3209⟩,⟨(R u79 Z656 79),(R u14 Z1512 14),Z2399,Z3491⟩,⟨Z944,Z1648,Z2656,Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1129,(R u101 Z1941 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨(R u65 Z437 65),Z1322,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3257⟩,⟨(R u79 Z765 79),(R Z1547 u78 78),(R u79 Z2428 79),Z3559⟩,⟨Z981,Z1712,(R u101 (R u85 Z2736 85) 101),Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4100,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u108 Z3090 108)⟩,⟨(R u76 Z499 76),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3309⟩,⟨(R u79 Z813 79),Z1583,(R u114 Z2586 114),Z3703⟩,⟨Z1018,(R u36 Z1775 36),(R u56 Z2813 56),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4040,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1061 85),(R u37 Z1878 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z331 79),(R Z4136 u48 48),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1214,(R u57 Z2080 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z554,(R u85 Z1488 85),Z2358,Z3385⟩,⟨Z921,(R (R Z1627 u28 28) u160 160),Z2639,Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4060,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨Z402,Z4166,Z402,Z402⟩,(R u121 Z1265 121),(R u108 Z2155 108),Z3227⟩,⟨(R u14 Z677 14),(R u14 Z1516 14),(R u79 Z2412 79),Z3500⟩,⟨Z954,Z1656,(R u56 (R u36 Z2666 36) 56),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z455,(R Z1336 u92 92),Z2222,Z3261⟩,⟨(R u79 Z773 79),Z1554,(R u108 Z2467 108),Z3611⟩,⟨Z985,Z1730,Z2753,(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u36 Z148 36),(R Z4115 u48 48),(R u36 Z148 36),(R u36 Z148 36)⟩,Z1180,(R u101 Z2000 101),(R u57 Z3106 57)⟩,⟨(R Z510 u78 78),(R Z1388 u92 92),(R u37 Z2296 37),(R Z3316 u120 120)⟩,⟨Z823,(R u79 Z1587 79),(R u114 Z2591 114),Z3756⟩,⟨Z1027,Z1808,Z2824,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4045,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1066 85),(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1222,(R u121 Z2102 121),Z3198⟩,⟨Z558,Z1500,Z2372,Z3428⟩,⟨(R u114 Z925 114),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2644,Z3899⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4065,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1105 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨Z406,(R u121 Z1277 121),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z684 14),(R u14 Z1520 14),(R u79 Z2417 79),Z3506⟩,⟨Z962,(R u37 (R u1 Z1666 1) 37),Z2682,Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4086 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1144 21),(R u37 Z1971 37),(R u121 Z3029 121)⟩,⟨Z469,(R Z1340 u92 92),(R u108 (R u76 Z2259 76) 108),Z3293⟩,⟨Z777,Z1562,(R u108 Z2480 108),Z3639⟩,⟨Z992,(R u114 Z1758 114),(R Z2778 u50 50),Z4006⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4121,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u56 Z1189 56),(R u56 (R u36 Z2030 36) 56),(R u57 Z3118 57)⟩,⟨(R (R Z533 u12 12) u15 15),(R Z1392 u92 92),(R u101 Z2317 101),Z3320⟩,⟨(R u21 (R u1 Z847 1) 21),Z1592,Z2606,Z3773⟩,⟨(R Z1036 u92 92),(R Z1813 u100 100),Z2851,(R Z4025 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4050,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z353,Z4153,Z353,Z353⟩,(R Z1232 u120 120),Z2135,Z3205⟩,⟨(R u108 (R u76 Z606 76) 108),(R u14 Z1506 14),(R Z2380 u78 78),Z3470⟩,⟨Z930,Z1640,(R u56 Z2652 56),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4070 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1109 85),(R u101 Z1937 101),(R u121 Z2945 121)⟩,⟨(R u1 Z420 1),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2188,Z3242⟩,⟨(R (R u14 Z692 14) u142 142),Z1537,(R u79 Z2424 79),Z3522⟩,⟨Z970,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),Z3988⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1158 85),(R u101 Z1985 101),(R u121 Z3039 121)⟩,⟨Z479,Z1355,(R u108 (R Z2270 u100 100) 108),Z3300⟩,⟨(R u79 (R u76 Z809 76) 79),(R Z1577 u15 15),(R u121 (R u114 Z2516 114) 121),Z3663⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z1771 36),(R Z2803 u120 120),Z4012⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4126,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u56 Z1195 56),(R (R Z2060 u100 100) u120 120),(R u121 Z3137 121)⟩,⟨(R u76 Z542 76),(R u21 Z1452 21),Z2329,Z3325⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1598 79),(R (R Z2615 u59 59) u179 179),Z3816⟩,⟨(R Z1041 u92 92),(R u36 Z1825 36),(R u56 Z2862 56),Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4036,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1057 21),(R (R (R u36 Z1844 36) u44 44) u164 164),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4132,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u56 Z1202 56),(R u57 Z2070 57),Z3178⟩,⟨(R u76 Z547 76),(R u85 Z1478 85),(R u14 Z2347 14),Z3352⟩,⟨(R Z906 u50 50),Z1609,Z2629,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4056 u48 48),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2934 121)⟩,⟨⟨Z398,Z4160,Z398,Z398⟩,(R u57 Z1248 57),(R u108 Z2144 108),Z3210⟩,⟨(R u79 Z660 79),Z1513,(R (R Z2404 u15 15) u48 48),Z3493⟩,⟨Z945,(R Z1653 u92 92),(R u36 Z2657 36),(R Z3909 u48 48)⟩⟩,⟨⟨⟨Z87,Z4077,Z87,Z87⟩,(R u21 Z1130 21),Z1957,(R u121 Z2978 121)⟩,⟨(R u65 Z441 65),Z1331,(R u108 Z2201 108),Z3258⟩,⟨(R u79 Z767 79),(R Z1550 u78 78),Z2429,Z3560⟩,⟨Z982,(R u36 Z1723 36),(R u101 (R u85 Z2742 85) 101),Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u108 Z3095 108)⟩,⟨(R u76 Z500 76),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2287 37),(R Z3311 u120 120)⟩,⟨(R u76 Z820 76),Z1584,(R u114 Z2588 114),Z3752⟩,⟨Z1021,Z1782,(R u56 Z2814 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4041 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1062 85),(R u37 Z1882 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨Z333,(R Z4138 u48 48),Z333,Z333⟩,Z1216,Z2086,(R (R Z3183 u58 58) u190 190)⟩,⟨(R u79 Z555 79),(R u85 Z1490 85),Z2361,Z3424⟩,⟨(R u114 Z922 114),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2641,Z3870⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4062,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨Z403,Z4167,Z403,Z403⟩,(R u121 Z1268 121),(R u108 Z2156 108),Z3231⟩,⟨(R u14 Z678 14),(R u14 Z1517 14),Z2414,Z3501⟩,⟨Z956,(R Z1657 u92 92),(R u36 Z2667 36),Z3981⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4083,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R u121 Z2982 121)⟩,⟨Z459,(R Z1337 u92 92),(R u108 Z2250 108),Z3262⟩,⟨(R u79 Z774 79),Z1557,(R u108 Z2468 108),Z3613⟩,⟨Z988,(R Z1737 u50 50),(R u56 Z2767 56),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4117,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1182,Z2011,(R u57 Z3111 57)⟩,⟨Z512,(R Z1389 u92 92),(R Z2299 u173 173),Z3317⟩,⟨Z830,Z1588,(R u114 Z2592 114),Z3757⟩,⟨Z1028,Z1810,Z2832,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1068 85),(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨(R u79 Z344 79),Z4149,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1225,Z2112,Z3199⟩,⟨(R u108 (R u76 Z595 76) 108),Z1501,(R Z2377 u78 78),Z3430⟩,⟨(R u114 Z927 114),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2645,Z3900⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4066,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1106 85),(R u101 Z1932 101),(R u121 Z2942 121)⟩,⟨(R u1 Z408 1),Z1282,Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z687 14),Z1527,(R u79 Z2418 79),Z3517⟩,⟨Z967,(R u37 (R u1 Z1672 1) 37),(R u114 Z2688 114),Z3985⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4089,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1154 u151 151),(R u37 Z1972 37),(R u121 Z3036 121)⟩,⟨(R u14 Z476 14),Z1341,(R u108 (R u76 Z2262 76) 108),Z3294⟩,⟨(R u14 Z791 14),Z1566,Z2485,Z3641⟩,⟨Z995,(R Z1760 u100 100),(R u114 Z2796 114),Z4007⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4122,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u56 Z1191 56),Z2046,(R u57 Z3124 57)⟩,⟨(R (R Z534 u12 12) u15 15),Z1393,(R u101 Z2320 101),Z3321⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1595 79),Z2607,Z3774⟩,⟨(R Z1037 u92 92),(R Z1814 u100 100),Z2852,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u101 Z1895 101),(R u121 Z2930 121)⟩,⟨⟨Z372,Z4156,Z372,Z372⟩,Z1235,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3206⟩,⟨(R (R u76 Z612 76) u92 92),Z1507,(R Z2381 u78 78),Z3471⟩,⟨Z936,Z1641,(R u56 (R u36 Z2653 36) 56),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1110 85),(R u101 Z1938 101),(R u121 Z2973 121)⟩,⟨(R u1 Z421 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3245⟩,⟨(R (R u14 Z695 14) u142 142),Z1539,Z2425,Z3524⟩,⟨Z971,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),Z3990⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u121 Z3040 121)⟩,⟨(R u76 Z488 76),Z1358,Z2276,Z3302⟩,⟨(R u79 (R u76 Z810 76) 79),(R Z1579 u15 15),(R u114 Z2579 114),Z3665⟩,⟨(R (R Z1014 u28 28) u148 148),(R u36 Z1772 36),Z2806,Z4013⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4127,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u56 Z1197 56),(R (R Z2062 u100 100) u120 120),(R u121 Z3138 121)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u21 Z1458 21),Z2335,Z3326⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1599 79),(R (R Z2616 u59 59) u179 179),Z3817⟩,⟨(R u21 Z1044 21),(R u36 Z1831 36),(R u56 Z2863 56),Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4037,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4134 u48 48),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1203,(R u57 Z2074 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u76 Z548 76),(R u85 Z1481 85),(R u14 Z2348 14),Z3357⟩,⟨(R Z908 u50 50),Z1614,Z2630,Z3854⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4058,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1081 21),Z1905,(R u121 Z2935 121)⟩,⟨⟨Z400,Z4161,Z400,Z400⟩,(R u57 Z1251 57),(R u108 Z2147 108),Z3211⟩,⟨(R (R Z669 u69 69) u78 78),(R u14 Z1514 14),(R (R Z2406 u15 15) u48 48),Z3495⟩,⟨Z946,(R Z1654 u92 92),(R u56 (R u36 Z2664 36) 56),Z3913⟩⟩,⟨⟨⟨Z88,Z4078,Z88,Z88⟩,(R u21 Z1131 21),Z1958,(R u121 Z2979 121)⟩,⟨(R u65 Z449 65),Z1334,(R u108 Z2203 108),Z3259⟩,⟨(R u79 Z771 79),(R Z1551 u78 78),(R u108 Z2462 108),Z3608⟩,⟨Z983,(R u36 Z1725 36),(R u101 (R u85 Z2745 85) 101),Z3997⟩⟩,⟨⟨⟨Z139,Z4102,Z139,Z139⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R Z3100 u92 92)⟩,⟨(R u76 Z501 76),Z1381,(R u37 Z2290 37),(R Z3314 u120 120)⟩,⟨(R u76 Z821 76),(R u79 Z1585 79),(R u114 Z2589 114),Z3753⟩,⟨Z1022,Z1785,(R u56 Z2815 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4043,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1064 85),(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨(R u79 Z334 79),(R Z4139 u48 48),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1219,(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z556 79),(R u85 Z1493 85),Z2367,Z3425⟩,⟨Z923,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2642,Z3871⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4063,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨Z404,(R u121 Z1271 121),Z2161,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z681 14),Z1518,(R u79 Z2415 79),Z3503⟩,⟨Z957,(R Z1658 u92 92),(R u114 Z2675 114),Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R u121 Z3026 121)⟩,⟨(R u14 Z465 14),(R Z1338 u92 92),(R u108 (R u76 Z2253 76) 108),Z3263⟩,⟨(R u79 Z775 79),Z1558,(R u108 Z2473 108),Z3632⟩,⟨Z989,(R u114 Z1755 114),(R u56 Z2768 56),Z4003⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4118,(R u36 Z154 36),(R u36 Z154 36)⟩,Z1187,(R u56 (R u36 Z2017 36) 56),(R u57 Z3112 57)⟩,⟨Z528,(R Z1390 u92 92),(R u101 Z2304 101),Z3318⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1589 79),(R u114 Z2593 114),Z3765⟩,⟨Z1031,Z1811,Z2849,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1069 85),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨(R u79 Z346 79),Z4151,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1230 u120 120),Z2117,Z3200⟩,⟨(R u108 (R u76 Z600 76) 108),(R u14 Z1503 14),(R Z2378 u78 78),Z3445⟩,⟨(R u114 Z928 114),Z1634,Z2646,Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1107 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨(R u1 Z414 1),Z1288,Z2183,Z3239⟩,⟨(R u14 Z688 14),Z1530,Z2420,Z3519⟩,⟨Z968,(R u37 (R u1 Z1677 1) 37),(R (R Z2698 u100 100) u120 120),Z3986⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1156 85),(R u37 Z1974 37),(R u121 Z3037 121)⟩,⟨(R u14 Z477 14),Z1352,(R u108 (R u76 Z2265 76) 108),Z3296⟩,⟨(R (R (R Z802 u12 12) u15 15) u48 48),Z1571,Z2488,Z3651⟩,⟨Z1001,Z1765,(R u114 Z2797 114),Z4008⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4123,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1193,Z2052,Z3129⟩,⟨(R u79 (R u76 Z539 76) 79),Z1447,(R u101 Z2322 101),Z3322⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1596 79),Z2610,Z3810⟩,⟨(R Z1039 u92 92),(R u36 Z1819 36),(R Z2855 u120 120),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1077 21),(R u101 Z1896 101),(R u121 Z2931 121)⟩,⟨⟨(R Z375 u136 136),Z4157,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1239 57),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3207⟩,⟨Z618,(R u14 Z1510 14),Z2382,Z3488⟩,⟨Z941,Z1646,(R u56 Z2654 56),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1111 85),(R u101 Z1939 101),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨(R u79 Z756 79),Z1541,(R u79 Z2426 79),Z3525⟩,⟨Z972,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),Z3991⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4098,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u121 Z3041 121)⟩,⟨(R u76 Z489 76),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3303⟩,⟨(R u79 Z811 79),Z1580,(R u114 Z2580 114),Z3668⟩,⟨(R (R Z1015 u28 28) u148 148),(R u36 Z1773 36),(R u56 Z2811 56),Z4014⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4128,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1199,(R (R Z2063 u100 100) u120 120),(R u121 Z3143 121)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u21 Z1467 21),(R u14 Z2336 14),Z3327⟩,⟨Z883,Z1601,(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨(R u21 Z1046 21),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u56 Z2869 56),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4039,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u37 Z1875 37),(R (R u56 Z2882 56) u184 184)⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z4135 u48 48),(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1213,(R u57 Z2076 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R u14 Z2349 14),Z3372⟩,⟨Z920,Z1620,Z2636,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4059,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1082 21),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨Z401,Z4165,Z401,Z401⟩,Z1256,(R u108 Z2154 108),Z3225⟩,⟨(R u14 Z674 14),Z1515,Z2411,Z3496⟩,⟨Z953,(R Z1655 u92 92),(R u56 Z2665 56),Z3915⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4081,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u65 Z450 65),(R Z1335 u92 92),(R u108 Z2205 108),Z3260⟩,⟨(R u79 Z772 79),Z1553,(R u108 Z2466 108),Z3610⟩,⟨Z984,(R u36 Z1727 36),(R u101 (R u85 Z2746 85) 101),Z3998⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z3105⟩,⟨Z505,Z1384,(R u37 Z2291 37),(R Z3315 u120 120)⟩,⟨(R u76 Z822 76),Z1586,(R u114 Z2590 114),Z3755⟩,⟨Z1025,Z1791,Z2823,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1065 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨(R u79 Z335 79),(R Z4140 u48 48),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1220,(R u121 Z2100 121),Z3187⟩,⟨(R u79 Z557 79),Z1496,Z2369,Z3427⟩,⟨(R u114 Z924 114),(R (R Z1630 u64 64) u160 160),Z2643,Z3898⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4064,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1104 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨Z405,(R u121 Z1274 121),Z2168,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z683 14),(R u14 Z1519 14),Z2416,Z3505⟩,⟨Z959,Z1659,(R u114 Z2677 114),Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4085 u48 48),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1143 21),(R u37 Z1970 37),(R u121 Z3027 121)⟩,⟨(R u14 Z466 14),Z1339,(R u108 (R u76 Z2256 76) 108),Z3291⟩,⟨(R u79 Z776 79),Z1560,(R u108 Z2478 108),Z3635⟩,⟨Z990,(R u114 Z1757 114),(R u56 Z2769 56),Z4004⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4119,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1188,(R u56 (R u36 Z2023 36) 56),(R u57 Z3117 57)⟩,⟨Z532,(R Z1391 u92 92),(R u101 Z2311 101),Z3319⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1591 79),Z2594,Z3769⟩,⟨Z1034,(R Z1812 u100 100),Z2850,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4049,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1073 85),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨(R Z349 u69 69),Z4152,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1231 u120 120),Z2124,Z3204⟩,⟨(R u108 (R u76 Z604 76) 108),Z1504,(R Z2379 u78 78),Z3469⟩,⟨(R u114 Z929 114),Z1636,Z2647,Z3902⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4069,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1108 85),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨(R u1 Z417 1),Z1305,Z2185,Z3240⟩,⟨(R u14 Z690 14),Z1533,(R u79 Z2421 79),Z3521⟩,⟨Z969,(R u37 (R u1 Z1678 1) 37),Z2700,Z3987⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4092,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1157 85),(R Z1983 u167 167),(R u121 Z3038 121)⟩,⟨(R u14 Z478 14),Z1353,(R u108 (R u76 Z2268 76) 108),Z3297⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1574 u15 15),(R Z2511 u50 50),Z3661⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z1770 36),(R u114 Z2798 114),Z4011⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4124 u48 48),(R u76 Z175 76),(R u76 Z175 76)⟩,Z1194,(R (R Z2058 u100 100) u120 120),(R u121 Z3132 121)⟩,⟨(R u76 Z541 76),(R u21 Z1449 21),Z2325,Z3323⟩,⟨(R u85 (R u65 Z868 65) 85),Z1597,Z2613,Z3813⟩,⟨(R Z1040 u92 92),(R u36 Z1822 36),(R Z2856 u120 120),Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4054,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1078 21),(R u101 Z1898 101),(R u121 Z2932 121)⟩,⟨⟨(R Z376 u136 136),Z4158,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u57 Z1242 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3208⟩,⟨(R (R Z644 u5 5) u15 15),Z1511,Z2394,Z3489⟩,⟨Z943,Z1647,(R u36 Z2655 36),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1112 85),(R u101 Z1940 101),(R u121 Z2976 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u79 Z761 79),Z1544,(R u79 Z2427 79),Z3546⟩,⟨Z980,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3992⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4099,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R u101 Z1988 101),Z3052⟩,⟨Z495,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3306⟩,⟨(R u79 Z812 79),(R u79 Z1582 79),(R u114 Z2583 114),Z3670⟩,⟨Z1016,(R u36 Z1774 36),(R u56 Z2812 56),Z4015⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4130,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1200 56),Z2064,(R u121 Z3144 121)⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1470 u157 157),(R u14 Z2339 14),Z3328⟩,⟨Z894,Z1606,(R (R Z2619 u59 59) u179 179),Z3823⟩,⟨(R u21 Z1048 21),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u56 Z2872 56),Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
