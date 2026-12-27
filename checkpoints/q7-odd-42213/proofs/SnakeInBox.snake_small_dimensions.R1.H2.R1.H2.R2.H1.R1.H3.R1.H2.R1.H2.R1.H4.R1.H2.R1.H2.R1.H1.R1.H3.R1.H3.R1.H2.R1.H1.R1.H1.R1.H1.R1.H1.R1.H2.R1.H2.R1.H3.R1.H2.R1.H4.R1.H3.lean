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
private def s2613628 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 1417261) (lf 5167947789) (lf 16712130743)) (node (lf 95117487743109) (lf 3691421747) (lf 51682885550102) (lf 9445881518900173848766)) (node (lf 14429905047) (lf 4094124085) (lf 6376103969) (lf 3228003)) (node (lf 12148088997) (lf 141300197744817) (lf 8389501005) (lf 11275165736))) (node (node (lf 1409359877) (lf 15906349229) (lf 5302181903) (lf 8523833435)) (node (lf 97316511015049) (lf 29140413874196) (lf 1794139) (lf 3293443)) (node (lf 12550627475) (lf 139100906021045) (lf 1099008066618687652) (lf 92368640737296)) (node (lf 88859811084653856798556166) (lf 1614019) (lf 110621361574202983892762670) (lf 139650057355316))) (node (node (lf 7231862348606289805445) (lf 16040468655) (lf 1728595) (lf 141304224768237)) (node (lf 14161240211) (lf 30239925518358) (lf 8389369947) (lf 3211559)) (node (lf 999887088542466190) (lf 11732696719620923932726) (lf 9076870068535266394310) (lf 12214255651)) (node (lf 22542605918217) (lf 6912860231) (lf 811091) (lf 126456722931776))) (node (node (lf 13356032135) (lf 35737416572945) (lf 50583239802900) (lf 69827176546398)) (node (lf 14295670933) (lf 4228341787) (lf 6376087639) (lf 3227973)) (node (lf 417827) (lf 12819292335) (lf 8121032745) (lf 1335403)) (node (lf 1044931881915957384) (lf 6979895304) (lf 1859795) (lf 16644595832)))) (node (node (node (node (lf 9518817198302440767492) (lf 136354877866086) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 14832771277) (lf 16577781975)) (node (lf 1171471) (lf 3691405331) (lf 16577716439) (lf 141304358969537)) (node (lf 14429642887) (lf 4362575925) (lf 753696) (lf 3342701)) (node (lf 11611185285) (lf 141300197630113) (lf 16980484301) (lf 139649252048936))) (node (node (lf 4630683653) (lf 3288719399) (lf 495447641359433742) (lf 16980599003)) (node (lf 7674638256168252850316) (lf 103915996881045) (lf 8255168603) (lf 3211529)) (node (lf 2214813717) (lf 139100905971885) (lf 56631493189671) (lf 13087408144)) (node (lf 127005338443943) (lf 1613893) (lf 140203773255855) (lf 116560447045686))) (node (node (lf 4764803079) (lf 12819226767) (lf 6107619411) (lf 139104127525053)) (node (lf 5704425491) (lf 100617327796375) (lf 8389369933) (lf 3162411)) (node (lf 999903581216882830) (lf 106115691405495) (lf 9076870068535266164902) (lf 548899)) (node (lf 468396903785332744) (lf 6912794631) (lf 2023669) (lf 138551351017536))) (node (node (lf 2751537159) (lf 91880723694654925561987088) (lf 14295916693) (lf 141304358985967)) (node (lf 47832446984211) (lf 12685107355) (lf 8523604047) (lf 3227975)) (node (lf 1466531) (lf 9371810785588751548590) (lf 16712016041) (lf 16912449571)) (node (lf 483375) (lf 1679555) (lf 16980582645) (lf 17047249022)))) (node (node (node (node (lf 1597573) (lf 16644923512) (lf 1597573) (lf 1597573)) (lf 7315234829) (lf 15906480325) (lf 17249018103)) (node (lf 113811198713999) (lf 12550856883) (lf 118211661586583) (lf 141304291852480)) (node (lf 1319063) (lf 8389140541) (lf 15906660517) (lf 3309935)) (node (lf 30239724216359) (lf 9445602264933595480224) (lf 1957999) (lf 13087703092))) (node (node (lf 11074084997) (lf 3154436111) (lf 14027448463) (lf 9372081034554964132026)) (node (lf 1543675923) (lf 1098977826827436180) (lf 14967070875) (lf 3277079)) (node (lf 6241394709) (lf 1564735) (lf 468430992672604198) (lf 15771762704)) (node (lf 127005875364007) (lf 11953868503918561476612) (lf 7382859880) (lf 15772074038))) (node (node (lf 9597689991) (lf 1450033) (lf 14698586323) (lf 9445872513899808129212)) (node (lf 5704687637) (lf 1107986125593821334) (lf 8389369941) (lf 3309867)) (node (lf 4362346513) (lf 12953575607) (lf 860263) (lf 14227767331)) (node (lf 92919941079177) (lf 127008023109831) (lf 2007219) (lf 14362001475))) (node (node (lf 9740061023700435124228) (lf 106114751766697) (lf 9003002017000365523092) (lf 141304358887615)) (node (lf 1237139) (lf 16845889723) (lf 140202699612375) (lf 3244363)) (node (lf 29139809902597) (lf 35738289143856) (lf 909419) (lf 98967321215016)) (node (lf 1532077) (lf 1794255) (lf 16980549845) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 17047576702) (lf 1335443) (lf 1335443)) (lf 15906250925) (lf 15906480269) (lf 2056315)) (node (lf 927837190414786694) (lf 1482805) (lf 1761493) (lf 3195139)) (node (lf 87970997764232) (lf 8389107757) (lf 1099008067021586628) (lf 3219847)) (node (lf 56627600613383) (lf 565315) (lf 8523735119) (lf 12080472116))) (node (node (lf 13221601413) (lf 4058562945784431820814) (lf 16040845519) (lf 68727664902236)) (node (lf 10134659219) (lf 34638307680279) (lf 6241869909) (lf 3178789)) (node (lf 414364152811913228) (lf 69823350956087) (lf 135805324288167) (lf 11274616867)) (node (lf 8486285992611741450374) (lf 14295801989) (lf 7248609328) (lf 12885450816))) (node (node (lf 11208351879) (lf 35737416605737) (lf 8043744303020015894674) (lf 69827243663455)) (node (lf 14295408787) (lf 4228358203) (lf 138553297944788) (lf 3277117)) (node (lf 12953329809) (lf 17114341567) (lf 7047274537) (lf 15435874339)) (node (lf 128104447385737) (lf 1035941177349128326) (lf 2023603) (lf 1925187))) (node (node (lf 92918464454789) (lf 864788446912544936) (lf 52232641372183) (lf 9445881521099734106334)) (node (lf 1499287) (lf 1548349) (lf 14967038159) (lf 3277139)) (node (lf 99517413531813) (lf 106115691421873) (lf 1958123) (lf 13087604776)) (node (lf 1925295) (lf 1053962173398220994) (lf 16443416757) (lf 126458199326806))))) (node (node (node (node (node (lf 155653) (lf 139652339056726) (lf 155653) (lf 155653)) (lf 3288703013) (lf 7315628109) (lf 17114783975)) (node (lf 112709673787525) (lf 3959857203) (lf 14967038163) (lf 9408965512754617893054)) (node (lf 14429642899) (lf 68723570860085) (lf 770140) (lf 3309923)) (node (lf 11342749829) (lf 141300197744801) (lf 8389500973) (lf 15771959336))) (node (node (lf 2483101701) (lf 15906218125) (lf 7449862223) (lf 8523833403)) (node (lf 6493974569610265067656) (lf 270245118056103956) (lf 6376104027) (lf 3318163)) (node (lf 14698111123) (lf 106115557138605) (lf 1099008067021340836) (lf 98965710602256)) (node (lf 88859811120685952352403462) (lf 1630403) (lf 140203773452495) (lf 105565330604086))) (node (node (lf 1105927) (lf 12819226791) (lf 5839167571) (lf 141304224719037)) (node (lf 7748434236364146507923) (lf 34088551759894) (lf 6241820749) (lf 3227943)) (node (lf 999903581619568790) (lf 11732696719620923932718) (lf 9076870068535266394278) (lf 12215148598)) (node (lf 26940786663433) (lf 5302181895) (lf 811059) (lf 12885778496))) (node (node (lf 7305658333200028598407) (lf 4362477609) (lf 46734747664404) (lf 69827176546366)) (node (lf 117110136283269) (lf 8254906427) (lf 8523604059) (lf 3293509)) (node (lf 811043) (lf 140200551833775) (lf 16712016103) (lf 1925283)) (node (lf 1044931881915941000) (lf 6979878920) (lf 1859763) (lf 16912449603)))) (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 4094009381) (lf 15906513101) (lf 16577781943)) (node (lf 9731956871) (lf 12282405043) (lf 14967038103) (lf 141304224751809)) (node (lf 14429905047) (lf 68723839311925) (lf 1859683) (lf 3211631)) (node (lf 12148056197) (lf 869299194305052832) (lf 16980484269) (lf 100067638165556))) (node (node (lf 4630814725) (lf 4228259887) (lf 14027448519) (lf 16980598971)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 4501428942933745877018) (lf 3178773)) (node (lf 4093911067) (lf 864795044787683500) (lf 61029808136231) (lf 116557896908816)) (node (lf 100616656707719) (lf 5704884293) (lf 1076488969238724782) (lf 117659958689846))) (node (node (lf 2617434119) (lf 16040583343) (lf 5839151123) (lf 9445872513900345131228)) (node (lf 46732801122323) (lf 855784546461073558) (lf 761933) (lf 3195179)) (node (lf 1318945) (lf 12953575611) (lf 9076870067985174806694) (lf 1597475)) (node (lf 468400752277372936) (lf 56630687948871) (lf 2056437) (lf 139650862661696))) (node (node (lf 1140924421) (lf 106114751783081) (lf 14832804037) (lf 141304358985919)) (node (lf 47832446984199) (lf 16845873339) (lf 69825364451415) (lf 3342663)) (node (lf 1859747) (lf 1581121) (lf 136355080093864) (lf 16912769148)) (node (lf 10994736881380318609442) (lf 1794253) (lf 2040053) (lf 117661971955796)))) (node (node (node (node (lf 1204359) (lf 16912449643) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 13758931085) (lf 17249018101)) (node (lf 11745222791) (lf 12282388627) (lf 122609976533143) (lf 141304157634752)) (node (lf 1237129) (lf 4094074925) (lf 15906709669) (lf 3342703)) (node (lf 56628003282983) (lf 1153027620231053472) (lf 8523735143) (lf 116560312827956))) (node (node (lf 13221568645) (lf 7449468967) (lf 14966972615) (lf 2072701)) (node (lf 3422740499) (lf 9002857884217955877012) (lf 14698569883) (lf 3293463)) (node (lf 4093911053) (lf 35738356244535) (lf 495453140528185382) (lf 136349106503696)) (node (lf 127005875298439) (lf 14295867589) (lf 60480388137008) (lf 136351656640566))) (node (node (lf 10134560903) (lf 35737416622121) (lf 14295916691) (lf 9335178535360133824700)) (node (lf 46732801122309) (lf 1107989974220062870) (lf 139103053766869) (lf 3326251)) (node (lf 1319057) (lf 140200686117047) (lf 7047274537) (lf 14228414548)) (node (lf 97318121824393) (lf 127008023044231) (lf 2056439) (lf 14362894422))) (node (node (lf 9731907719) (lf 97318390276241) (lf 1761367) (lf 141304358756543)) (node (lf 12282159251) (lf 12550824091) (lf 14967070935) (lf 3260747)) (node (lf 29140078338053) (lf 35738289143840) (lf 876643) (lf 100066832859176)) (node (lf 1925293) (lf 1925327) (lf 16980549813) (lf 136353669906516)))) (node (node (node (node (lf 1597587) (lf 138555109113976) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 1695823) (lf 8523849851)) (node (lf 1187857) (lf 33538661720085) (lf 2040023) (lf 3227907)) (node (lf 1269787) (lf 95509714830349899919687724) (lf 1099008067021586596) (lf 3342715)) (node (lf 56628540203047) (lf 581699) (lf 8523735087) (lf 15772057652))) (node (node (lf 11074183301) (lf 11879702695) (lf 14966972559) (lf 68727664902204)) (node (lf 14161191059) (lf 34638307581975) (lf 8389369947) (lf 3227941)) (node (lf 10403111055) (lf 69823350956079) (lf 128108608413863) (lf 11275624488)) (node (lf 8486322024707295297670) (lf 954875284410613892) (lf 1007715) (lf 13087801408))) (node (node (lf 13355835527) (lf 3288703017) (lf 1744981) (lf 69827243663423)) (node (lf 117110136283283) (lf 4094124083) (lf 138553297944780) (lf 3277119)) (node (lf 1335331) (lf 12819325111) (lf 991337) (lf 15436374118)) (node (lf 792726454291169416) (lf 4765294601) (lf 2056419) (lf 1597547))) (node (node (lf 11342520453) (lf 797232803100295312) (lf 51682885648454) (lf 9445881521099734106302)) (node (lf 1761431) (lf 35738222026805) (lf 17114587351) (lf 3211615)) (node (lf 95119098552453) (lf 106115691421857) (lf 1925347) (lf 116559507521576)) (node (lf 1532067) (lf 1679437) (lf 17114800375) (lf 14362173526))))) (node (node (node (node (node (lf 155655) (lf 15435915366) (lf 155655) (lf 155655)) (lf 4094042157) (lf 486439342458830860) (lf 17114783959)) (node (lf 112161729937549) (lf 3557187603) (lf 14430134471) (lf 141304359002361)) (node (lf 118209782145171) (lf 8389107771) (lf 6308986912) (lf 3342691)) (node (lf 99517413499013) (lf 141300197728433) (lf 7315497005) (lf 136350717116456))) (node (node (lf 4630585349) (lf 8707709976289488437388) (lf 6375989263) (lf 114248139091603012690067514)) (node (lf 7674566190327676371080) (lf 32988905898004) (lf 6241869907) (lf 3326211)) (node (lf 14698373275) (lf 139101174472885) (lf 1892455) (lf 100065222246416)) (node (lf 100617059377319) (lf 1728707) (lf 140203773452463) (lf 12214362166))) (node (node (lf 1543577607) (lf 11745419407) (lf 6107603027) (lf 141304224653501)) (node (lf 1220629) (lf 279253416822489110) (lf 8389369941) (lf 3309863)) (node (lf 999903581619568782) (lf 11732696719620923899950) (lf 8781695141208057757862) (lf 12885426211)) (node (lf 26940786647049) (lf 6912925767) (lf 679987) (lf 15772155968))) (node (node (lf 1122313) (lf 3288670225) (lf 50583239688212) (lf 69827176415294)) (node (lf 954862087049461892) (lf 4501284810151336230938) (lf 6376054863) (lf 3342661)) (node (lf 1351843) (lf 17114325175) (lf 15638257833) (lf 16643981347)) (node (lf 385069) (lf 12175328519692063703106) (lf 1728691) (lf 16913031292)))) (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 7315234853) (lf 14027432077) (lf 16577650871)) (node (lf 11745239183) (lf 12550840499) (lf 16577650887) (lf 141304291885304)) (node (lf 118209782145159) (lf 4362575917) (lf 13060772241828601151522) (lf 3244399)) (node (lf 6641602578041397330052) (lf 1153027620231151792) (lf 15906480301) (lf 105565196386356))) (node (node (lf 9463472261) (lf 7449485359) (lf 14966989007) (lf 17114816731)) (node (lf 7674638256168252833928) (lf 1098981675319574692) (lf 14967087323) (lf 3211543)) (node (lf 6241394715) (lf 1135012671898730668) (lf 495453140528414790) (lf 117657408552976)) (node (lf 127005875314855) (lf 5167947781) (lf 1144045712696787118) (lf 126456051843126))) (node (node (lf 4764917767) (lf 16040452239) (lf 102157552558725185994768402) (lf 9445872513900345131196)) (node (lf 3556941829) (lf 1107989974220161190) (lf 1024093) (lf 3244331)) (node (lf 270353) (lf 140200686117051) (lf 1908841) (lf 1335363)) (node (lf 468400752277356552) (lf 56630687883271) (lf 2007267) (lf 14227767363))) (node (node (lf 2751537157) (lf 97318524493969) (lf 14295802005) (lf 141304358953199)) (node (lf 1252030384766599174) (lf 12819325107) (lf 69825364418639) (lf 3162443)) (node (lf 1351717) (lf 35738356260897) (lf 1925227) (lf 17046683683)) (node (lf 1433773) (lf 1925325) (lf 16712114357) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 16913358972) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 15906611405) (lf 17249018089)) (node (lf 13892706439) (lf 12550824083) (lf 9076798001593970114710) (lf 3162371)) (node (lf 1319061) (lf 68723570810925) (lf 15637979301) (lf 3252619)) (node (lf 30239321546759) (lf 1153027620096835744) (lf 7449927759) (lf 117659824472116))) (node (node (lf 10000375941) (lf 4228243471) (lf 16040714439) (lf 68727731888189)) (node (lf 5570224147) (lf 1098981675319459988) (lf 9224371956933029675162) (lf 3326231)) (node (lf 6241624097) (lf 69823350956091) (lf 131407277777095) (lf 138548129792016)) (node (lf 6715398561535624495238) (lf 117111747289221) (lf 60480388137008) (lf 138550679928886))) (node (node (lf 11208302727) (lf 3288719401) (lf 14698602707) (lf 9445872510601273245884)) (node (lf 10182981059645083369476) (lf 9076653868811560468630) (lf 139103053717709) (lf 3178801)) (node (lf 1581217) (lf 12953575599) (lf 8121032807) (lf 14362001443)) (node (lf 128104984289447) (lf 1035945575865442498) (lf 2023651) (lf 15435874371))) (node (node (lf 11342520455) (lf 106114751766673) (lf 52232641470535) (lf 140204578824415)) (node (lf 14429642899) (lf 16845856923) (lf 17114587355) (lf 3293515)) (node (lf 10773096719422698307588) (lf 35738289045536) (lf 1007723) (lf 105564391079976)) (node (lf 1433763) (lf 1794243) (lf 2007253) (lf 138552693194836)))) (node (node (node (node (lf 873787397950718084) (lf 139654620758136) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218149) (lf 6375989319) (lf 8389615707)) (node (lf 26940249612297) (lf 32988906012708) (lf 2040021) (lf 3252619)) (node (lf 3959644179) (lf 106115557187765) (lf 1062977070576468132) (lf 9663963152)) (node (lf 56628540137479) (lf 680003) (lf 69826438291535) (lf 136351522422836))) (node (node (lf 13221666949) (lf 12819243183) (lf 16040714383) (lf 68727664771132)) (node (lf 14161207443) (lf 34088551858214) (lf 761947) (lf 3309861)) (node (lf 14966513807) (lf 69823216705591) (lf 127008828350631) (lf 12080021539)) (node (lf 1384489) (lf 1630279) (lf 1007699) (lf 116561118134336))) (node (node (lf 11208417415) (lf 35737416605713) (lf 51132995510293) (lf 69827243532351)) (node (lf 12147925125) (lf 8254890043) (lf 138553297895628) (lf 3350935)) (node (lf 303139) (lf 140200551866551) (lf 8121032745) (lf 876579)) (node (lf 1044931881915957412) (lf 6979895364) (lf 2056403) (lf 1925315))) (node (node (lf 11342585993) (lf 864788446912544912) (lf 51682885648406) (lf 9445881521099733975230)) (node (lf 12282159239) (lf 4362575931) (lf 17114587343) (lf 3318163)) (node (lf 11611218085) (lf 141300197744829) (lf 2056427) (lf 117659019165736)) (node (lf 1925307) (lf 6241755205) (lf 16712130791) (lf 15772336214))))) (node (node (node (node (node (lf 286739) (lf 15772467302) (lf 286739) (lf 286739)) (lf 3288702989) (lf 14027432133) (lf 17114783927)) (node (lf 112161729912964) (lf 3959873587) (lf 14967038151) (lf 141304359002305)) (node (lf 12282159239) (lf 35738221977645) (lf 770080) (lf 3309933)) (node (lf 12148121765) (lf 141300197728417) (lf 13429788191944845393964) (lf 138549740404776))) (node (node (lf 2483200005) (lf 1433647) (lf 7449731087) (lf 17114833147)) (node (lf 7674638247921714299016) (lf 103915996995749) (lf 6376087635) (lf 3350935)) (node (lf 119859250946194) (lf 139101174472877) (lf 61029808365639) (lf 105562780467216)) (node (lf 96218610196615) (lf 1859779) (lf 131407143362735) (lf 13087719478))) (node (node (lf 2617319431) (lf 16040452263) (lf 5704933395) (lf 141304224522429)) (node (lf 3556941843) (lf 105015642841255) (lf 761941) (lf 3326247)) (node (lf 999903581619536014) (lf 11732696719070832541742) (lf 9076843046387410583718) (lf 12886237248)) (node (lf 468400752277372964) (lf 5839052807) (lf 67076786634802) (lf 136352327729216))) (node (node (lf 1140924423) (lf 4362477585) (lf 14295916741) (lf 69826371108926)) (node (lf 1237015) (lf 12819341499) (lf 8523604055) (lf 3211591)) (node (lf 1368227) (lf 17114325167) (lf 136904835915945) (lf 16644333688)) (node (lf 483373) (lf 1695949) (lf 9224480056518695862450) (lf 17046683715)))) (node (node (node (node (lf 1335429) (lf 16643981419) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 14832738501) (lf 2039929)) (node (lf 13892722831) (lf 12148170899) (lf 14430036119) (lf 141304291885248)) (node (lf 1237141) (lf 68723839311917) (lf 1892579) (lf 3285391)) (node (lf 1368103) (lf 1153027620231151776) (lf 1135037413930401964) (lf 12080144436))) (node (node (lf 10000343173) (lf 4228243495) (lf 16040730831) (lf 17114816699)) (node (lf 1204243) (lf 1098981675319574676) (lf 14832853147) (lf 3227927)) (node (lf 4093911061) (lf 1135011022429913260) (lf 495453140528414758) (lf 126453501706256)) (node (lf 127004935774343) (lf 5704818693) (lf 7449976881) (lf 12214689846))) (node (node (lf 4765048839) (lf 8781505959783715618958) (lf 14430150867) (lf 9445872513900345000124)) (node (lf 5704425477) (lf 1107989974220161174) (lf 68725718556749) (lf 3260715)) (node (lf 532513) (lf 106115691372719) (lf 8121032807) (lf 1597603)) (node (lf 97318121824421) (lf 98531217821735768159698950) (lf 2007251) (lf 14228676692))) (node (node (lf 2751602697) (lf 106114751783057) (lf 16443416725) (lf 141304358887647)) (node (lf 1252047976952643590) (lf 12819325083) (lf 12913288357382577635406) (lf 3195211)) (node (lf 29140078370853) (lf 35738221944865) (lf 893035) (lf 17046986878)) (node (lf 1417379) (lf 1695939) (lf 2072821) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 17046683755) (lf 1597575) (lf 1597575)) (lf 11879686285) (lf 14832738445) (lf 1153058410315284712)) (node (lf 13892968591) (lf 6863008549520194945170) (lf 16711868629) (lf 3187075)) (node (lf 1220745) (lf 8389107765) (lf 15906414757) (lf 3187075)) (node (lf 56628540153895) (lf 1597507) (lf 7449927727) (lf 126455917625396))) (node (node (lf 11074117765) (lf 7449600047) (lf 13893165199) (lf 68726792364093)) (node (lf 3025491222364862709779) (lf 1499191) (lf 1810525) (lf 3277083)) (node (lf 6241624085) (lf 35738356211759) (lf 131407277777063) (lf 139647641436176)) (node (lf 8486322024707362447522) (lf 13758931077) (lf 7382827056) (lf 139650191573046))) (node (node (lf 13355786375) (lf 4362477615) (lf 14430134419) (lf 2089087)) (node (lf 12147925139) (lf 1531963) (lf 121510666338508) (lf 3211569)) (node (lf 12953329809) (lf 140200686117039) (lf 66527500754985) (lf 14362632278)) (node (lf 128104984289445) (lf 963883583311200390) (lf 2023635) (lf 15436636262))) (node (node (lf 9731907717) (lf 106114751733905) (lf 52232641470487) (lf 140204578824383)) (node (lf 1237127) (lf 9224227824150620029082) (lf 140202699579599) (lf 3342667)) (node (lf 10773132750418740527108) (lf 35738154827808) (lf 1941739) (lf 11274838056)) (node (lf 1532079) (lf 1925339) (lf 2007221) (lf 139652204838996)))) (node (node (node (node (lf 1089541) (lf 139654889193596) (lf 1089541) (lf 1089541)) (lf 12684992653) (lf 7449731143) (lf 8389615675)) (node (lf 216190375440793608) (lf 32988906012692) (lf 16644751572) (lf 3260675)) (node (lf 1270064576834265106) (lf 139101174472891) (lf 1099005867595432100) (lf 10939924496)) (node (lf 88858040197222780681601030) (lf 811075) (lf 69826438291503) (lf 138550545711156))) (node (node (lf 13221798021) (lf 11879702671) (lf 14027440332) (lf 68726725247036)) (node (lf 12013756563) (lf 34088551858198) (lf 68725718605909) (lf 3326245)) (node (lf 855771900466610318) (lf 69823216672815) (lf 131407143297191) (lf 12080930868)) (node (lf 26940786663461) (lf 5839118407) (lf 1007667) (lf 117660629778496))) (node (node (lf 13355901063) (lf 4362477613) (lf 50583239802948) (lf 69826438225983)) (node (lf 14295408773) (lf 4228341811) (lf 1826911) (lf 3178821)) (node (lf 319523) (lf 17114325179) (lf 860201) (lf 1925155)) (node (lf 1044928033423917192) (lf 57179302821896) (lf 2056371) (lf 16643981379))) (node (node (lf 756683911430455428) (lf 1466419) (lf 47834259308566) (lf 9445881521099197104318)) (node (lf 14429642887) (lf 68723839311931) (lf 1144036915530088654) (lf 3195235)) (node (lf 99517145063557) (lf 106115691323553) (lf 1941613) (lf 126455112319016)) (node (lf 1053944579064430754) (lf 7315497029) (lf 16712130775) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ea312c5750c49 0x139423d4821878a 0x153c3d648238796 0xb2c2ec82d2904b) (w 0xaac2e882b48597 0xb4e14582ce8557 0x11f2413c61b0cc9 0x16f422f48298886)) (q (w 0xd5c0ff482b8c72 0x16f4332434d869a 0x19542e58650905b 0x19561e284808ca3) (w 0x147628e85cd0a45 0x7ac19f81910579 0x1a7435c86cd02ea 0x2434a869b0d2e))) (q (q (w 0x20be12680988a47 0x20c62ec85e30a85 0x19e2419c5930cc5 0xafa41ac5d70bba) (w 0x171423e48378b7e 0x20ee14082be9073 0x17c441ec6270c95 0x21062218460907f)) (q (w 0x210e06b80dd0039 0x211607880f70039 0x211e1498291024d 0x20f62f486851079) (w 0x21262f685f31035 0x212e1a5835503fd 0x193a426c18103bd 0x11ea427c6270d0e)))) (q (q (q (w 0x1a143e448518886 0x1a2c3e548538d12 0x1bba42ac853103e 0xd6409f48578e32) (w 0xc942f9884e90b3 0x21762a785b690b7 0x206c40e86870f8d 0xd94165485f90aa)) (q (w 0x181c1b282ce90c3 0x219630682ce90c7 0x219e3e588630f45 0x11ec434c5bd0cc1) (w 0x21660aa885890d7 0x1992436c6270c99 0x1ab4076486f8672 0x21ce2ec82ae90e3))) (q (q (w 0x7fa43ac6ad01dd 0x8c415e487784e2 0xa041504231846a 0x12dc2bf8652846b) (w 0x17ec2ff880290f3 0x1dec070877090f7 0x17b42f4879e90fb 0x1e7407087f290ff)) (q (w 0x1a8e35186b29103 0x1ace2f485f10fe5 0x220e3d080e10fed 0xf9436886fd0de9) (w 0xa3c157488583d6 0x21aa444c0db110f 0xe4a210c421084e 0x1b4a213c15506b2))))) (q (q (q (q (w 0xb3a369c1eb0d4e 0x20b423d486b8c0e 0x22360d582ca9117 0xa4c167488f86a2) (w 0x224e31581fe9123 0x1aba44ac33106e9 0x174416846af8e2a 0x226614582ae912f)) (q (w 0x7fa35ac6a70d69 0x1f8400e489b8426 0x139c28347e18ece 0x227e0d282ca913b) (w 0x185a450c35d03fd 0x77a451c5fb0d0a 0x1992452c16502ce 0x179416848a78c42))) (q (q (w 0x18a425a48a98bae 0x22b60aa81189157 0x7aa457c60705a1 0x9ac0f046d18da2) (w 0x1d5c3e988449163 0x1d4c42248b381f6 0x183416848458f9e 0x59c0b48743116b)) (q (w 0x3f4079801c916f 0x18f245cc7e90f6e 0x22f626688bb862e 0xc24400868b0f7d) (w 0x98c1ba48bf862e 0x1a1440188c18672 0x23160a583769187 0x1462463c61b0c79)))) (q (q (q (w 0x101e21f84070816 0xaf2205c6190c79 0x1a243fb48c98672 0xa0414e48cb8f7a) (w 0x233e208858e919b 0x10cc468c4b109fd 0xdda469c147027e 0xc5c14e48d582a2)) (q (w 0x23662df863c91af 0x11ea46dc5c5053d 0x53c44e48dd89ce 0x23860a5814691bf) (w 0xf72471c16d038d 0x16fc43748e58752 0x139c474c8c911cf 0x23b6184837691d7))) (q (q (w 0x19e2477c2810579 0x52c28348f18c4e 0x23d638a869a91e7 0x146247bc0090d9a) (w 0x23ee2bf88f98752 0x1bb434b86df0761 0x8742c748fd87ca 0x78a47fc5190a3e)) (q (w 0x24062c78219043a 0x7fa481c6310bcd 0x191c23849058652 0x191e15882ab0bca) (w 0x2412483c4b708e1 0x242615789058642 0x1bc2485c3bd07b9 0x23d61f2800911ea)))))) (q (q (q (q (q (w 0x1a0a486c8470291 0x19ac167490f8bbe 0xaf2335c2930bce 0x133428449118662) (w 0x245609381489227 0x23fa48bc18f0581 0xa2c15849198772 0x247622188dc9237)) (q (w 0x146a48fc3a908bd 0x162428d49218432 0x7fc0c382ac9247 0x249e0c0851a924b) (w 0x131c494c14f0a11 0x50417783689257 0x1a9c3524369828e 0x30e14780c28d4b))) (q (q (w 0x78c28f8219119d 0x179a353c1810a36 0x31423248cf8c5a 0xd6c10d81fe925b) (w 0xa2c16982b1055e 0x24c614885e6925f 0x7fa499c351059d 0x186c31c49358522)) (q (w 0x24e619c88ee926f 0x147a49dc4df0a05 0x24fe14e893d82da 0x11824a0c6290bcd) (w 0x2516263894381a2 0xdda4a3c5bf0579 0x131431c494984c6 0x253612883769297)))) (q (q (q (w 0x7fa4a7c5eb0c2d 0x98c0e549518c5e 0xf824aac55f12a7 0xa0416049578abe) (w 0x256e2c1863a92b3 0x185a4aec9390f79 0x1a6c004495f8bda 0x17ac28c469b8d3a)) (q (w 0x25862e284608d3b 0xea423249638542 0x15fc1d4882a92cb 0x18e24b3c51b0a3e) (w 0x8b41ba496987fe 0x24d4167496b8cc6 0xab24b6c1670362 0xbc42f3496f8516))) (q (q (w 0x25c6147801c85e3 0x7aa4b9c1a903fd 0x62c4b848f791ee 0xeea4bac2ab055e) (w 0x146c28f80330822 0x25de2f681810d4e 0xc2c4bcc281053d 0x25f6262850892f7)) (q (w 0xaf2366c6cd03d5 0x16f431c497f8b86 0x1bc41f2498188c2 0x260e18e81fe8de3) (w 0xad4157817f12e1 0x26162de863c92e3 0x90c341498788be 0x146a4c4c1b50bbe))))) (q (q (q (q (w 0xec157498b8b1a 0x263e2638508931b 0xa5a4c8c21b055d 0x162c32940bf817e) (w 0x26562c5851a9327 0x117a4cbc5bf0cc9 0x1a5400449998986 0x131c23046958d2e)) (q (w 0x266e26385048d2f 0x12024cec3530cf5 0x247c34e499f81ce 0x2ec05c866a923f) (w 0x25bc157803b003a 0x15f44a840b98516 0x254627a86828cd7 0x18f42bf85bd123d))) (q (q (w 0x55c1c5491f8c7e 0x268e48e88549343 0x24e43d549a58f7e 0x26a648e87a0934f) (w 0x19ea4d5c44308fd 0x110c4a249ad8c4e 0x7fc3208930935f 0x6a448289709363)) (q (w 0x24224d9c5e902ce 0x24260b381b50516 0x26d623f85c50581 0x25d24dbc3b90a3d) (w 0x136c23849758bda 0x26ee27385049373 0xa7a4dec3650d05 0x39c16049bf91b2)))) (q (q (q (w 0x270e0e7851a9383 0x267a4e2c317053d 0xd44469499f877a 0x22f630d88bc938f) (w 0x1e224e4c3b908e1 0x179a4e5c77d09ce 0x1a0a4e6c4530526 0x23743d049cf86be)) (q (w 0x1e5434289a893a3 0x12741de87930f3e 0x24743d449a98936 0x54c05549d391d6) (w 0x2554032806f0e6e 0x230a4eac9d30f12 0x1bc39680ab0296 0x1df43d5895500ca))) (q (q (w 0x230e342849b13aa 0x6c446189a50f79 0x1a2c4d989090476 0x10ac1f983bd031e) (w 0x210c24d83d7086e 0x10ae1d1806102ce 0x1fd2461c4c70a05 0xcb44ba49099346)) (q (w 0x210c0da81ed03ee 0x24244bb836b02ce 0x14ec03083a3077a 0x3cc22c49098a7a) (w 0xb9c17582d30bce 0x246c157821b03fe 0x2004484828b0362 0xfc44d488430856))))))) (q (q (q (q (q (q (w 0x59c24d83d707e6 0x14f403083a30bfa 0x17f430b849d10fe 0x1162175c87f0a76) (w 0x131c420442b8182 0x25d607c81189213 0x23fa4bbc55f07b9 0x14f41de89770752)) (q (w 0x268e0d687870a76 0x268a4d2c0770149 0xe8c1eb85eb07ce 0x26c24d1c49b00c2) (w 0x3428d899508b2 0x179a4d4c3bb007e 0x634148800d08b2 0x147c320858b03fe))) (q (q (w 0x59c4d189a90a32 0xfc41f381b10532 0x1841d183d70bd6 0xbac0d6853d0936) (w 0x17f44a7853b0bfa 0x126c1eb46418a76 0x127432083f31347 0x10fa320c0610746)) (q (w 0x26a605580a3081a 0x269c1de818f13a5 0x1904175849d031e 0x1dc04346418936) (w 0x1ef24d3c0ab0152 0x185c34587bf123a 0xef42fe8641093a 0x1fda320c49b0a76)))) (q (q (q (w 0x200c175849d135e 0x126c32086170d0a 0x1fd2320c53b0bfa 0x190440089af093a) (w 0xbae2f5849b05d6 0xc5c320c0d1053d 0x26ce03283e09363 0x22ee17584c51175)) (q (w 0x2fc318842b0bcd 0xe8c469814105de 0x274e21983d68857 0x22ee175861b1175) (w 0x52c0a789c70f79 0xf5c21b84cd0a0a 0x1841d1849d0936 0x5544ae49c785d6))) (q (q (w 0xf5c1f884370856 0x12743f887a90936 0x1841d18167031e 0xe8c4d1442b8532) (w 0x271c215843300c2 0x17ac319853d0bfa 0x1faa215c8bb05d6 0x268e24e895d8936)) (q (w 0x10ae45d842b09ce 0x179a45dc2971205 0xbc2481c2f505e6 0x22ec481814505da) (w 0x10dc07c80f108b2 0x126c08883d707e2 0xe8c2fe8167093a 0xbac319853d00c2))))) (q (q (q (q (w 0x44621585eb0532 0xbb61d1849313a5 0x3ec1eb42f180c2 0x10ac178811107e6) (w 0x18ea088c0610746 0xdda178c583062a 0x26bc401442b84c2 0x46245dc7f70927)) (q (w 0x275607389c780ca 0x44424e849b1175 0xf9442b86fa8223 0xc2c48f485789de) (w 0x1a0a45dc4c50f7e 0x7dc31781b506ba 0x18bc4e7435d82ce 0x273e03d801c923f))) (q (q (w 0x22ea4ebc2450131 0x14f40888689135e 0x1ef245dc2eb0a76 0x44434489d9893a) (w 0x10dc1eb49db9176 0xdda4eec0610746 0x54c39589df84ce 0x514078812693c3)) (q (w 0xcc44f089e3828e 0xf5c1f8814f11de 0x1841d1818f093a 0x17f44ee891f0616) (w 0x276c45d81110a7e 0x243c43149db85d6 0x12743d480f906ca 0x4444ed853f0bfa)))) (q (q (q (w 0x1841d189d31176 0x54428441118936 0x274e26289289177 0x44424e879305d6) (w 0x1e3434489d093b7 0x1e543c9844313b6 0x127424d8111077a 0xdf44b881b48223)) (q (w 0xe8c0b3824306a2 0x240c09349d180c2 0x5140a380f108b2 0x18cc347815513a2) (w 0x17b40b38843093a 0xf5c21b843307e2 0x260a4e8c0610746 0x14f44e849838646))) (q (q (w 0xbac24d85fd0222 0xd7410d832c93a3 0x59c0d6891b0172 0x14f403083a30bfa) (w 0x2e634485ed0a7e 0xcb229ec18b0561 0x273a4edc91f0c66 0x6d415881e3051e)) (q (w 0x276c0f6821b042a 0xaba4e7c1671086 0x2e44e789711312 0x18cc29f89d10d12) (w 0x17b40b3884305d6 0x14ec08883d70866 0x18424d83a30bfa 0x7b40fb832c8173)))))) (q (q (q (q (q (w 0xbae2bf863e8223 0x2e429d85fd129d 0x210e208851a8173 0x63c4ac49718a3e) (w 0x273e14089b09313 0x21024e8c0f9059d 0x277606889db89a2 0x11fc4f0c5c10a59)) (q (w 0xe3c137898293cb 0x144c15649e78726 0x162c1a649e98c9a 0x189c192864d071e) (w 0xe5413a834c93d7 0x84c15649ed871e 0x27be10c864d0bbe 0x19824f8c4d108c1))) (q (q (w 0x143c2a349f38b26 0x7fa4fac5fd0ac6 0x26344b749f78b4a 0x17dc157498d8516) (w 0xc9440a898293f3 0x27f62b1861693f7 0x27f24ffc3a90a41 0x18416849fd8bfa)) (q (w 0x10d42d64a0180be 0x28162e085309407 0x14ca503c50f0a85 0x282e2c98a09832e) (w 0x1982506c5bb0a59 0x40445b4a0f8c36 0x28461de854a916f 0xcc44134a138b22)))) (q (q (q (w 0x285e03783e2942b 0x212c50cc23b0725 0x212a50dc3231306 0x28761c7839504ea) (w 0x212c137808d049d 0x287419189831436 0x286e0d882cc849f 0x231a50fca0508fd)) (q (w 0xef42984a2189a2 0x28961a481fe9447 0x289e30383530599 0xc601780310555) (w 0x1fb2514c57f0a41 0x8f444d4a2b8b26 0x28b606289f09137 0x226a517c0570a8d))) (q (q (w 0xe5415782b5051a 0x28c62c98a0e856b 0xab2519c54b0ad5 0xf8a51ac5cd0bc6) (w 0x178c1584a378752 0x18242a54a398b9a 0x1a9635280089477 0x267251ec2190a41)) (q (w 0xb424cec5cb0b92 0x99439b4a3f8366 0x14f62fb853c9483 0x14ca521c3c508fd) (w 0x62c1554a45878a 0x29260468146948f 0xb32450c3631141 0xd8c33d8a4b848e))))) (q (q (q (q (w 0xb42526c6070c4e 0x293e14582d30486 0xac2528c5930b6d 0xcc416549919322) (w 0x164c2d94a53831e 0x295e2c8868294ab 0x51a52cc0dd0a79 0x296e1b082cb048a)) (q (w 0xb4a52ec23b0595 0x84c13c4a5f9142 0x24be527892e94c3 0x249252fc60714bd) (w 0xb4c52783491306 0xd4c30382d2924b 0x29162c98a4494c7 0x29361458a4d1209))) (q (q (w 0x1caa532c2650e69 0x1640514a6784ca 0x1741664a6980aa 0x22de15b88b694d7) (w 0x7fa536c2410cd5 0x1932537c327063e 0x152c4044a718bde 0x29d606889f094e7)) (q (w 0x29de53782411359 0x29761a78a5d0725 0xb2a53cc5910a95 0x186c3314a7b86a2) (w 0x29fe07c886294fb 0x176c2904a818516 0x7fc1af867c9507 0x15dc3264a858cd6)))) (q (q (q (w 0xe3c15782b50bbe 0x174c34042b5864a 0x10f4417467f8cfe 0x20be02c89d68d03) (w 0xa5a0dbc167036d 0x15f4318429782d2 0x16ae2bc85aa8c63 0xf621eac3a307a9)) (q (w 0xe8c1eb43d98746 0x11661d2845887af 0x6d21ddc3a10775 0x59c0dd41b582ce) (w 0x6e60b381b88377 0x163a2d6c5790b59 0x5940c6458f8aee 0x275e30082d2831b))) (q (q (w 0x2fa48dc5ed1235 0x59444d40bf85e6 0x226e2bc8a0285e7 0x67a2c3c56f0b0d) (w 0x57c0d1419f82be 0x6860af81a08347 0xec2226c39d0899 0xe6c1e743b18732)) (q (w 0x16862b885a0879f 0x5d2286c5730a19 0x5740bb417582ba 0x223e083888e82ef) (w 0x248a45cc76f1171 0x17bc4ca49238bde 0x280e30089d0932b 0x27ba4dbc5f5136d)))))))) (q (q (q (q (q (q (q (w 0x17cc32349ef8652 0x25b6305896c8c8f 0x2872480c5771201 0x13b42104a1d82ae) (w 0x24662fa89188843 0x291253bc38514ed 0x55c1274a878aa2 0x1a9e2f686a6849f)) (q (w 0x29424f5c5ef13d5 0x154c5054a898aa2 0x148e0ae85229417 0x22350c6a10011) (w 0x1a7c00446998d32 0x1a7e36481ea8013 0x7aa364c6cb03d5 0x1bb41f241eb8d9e))) (q (q (w 0x1b3e37783e48d97 0xf92376c6f307c9 0x1bdc1f246ef8dea 0x113637c844c87cb) (w 0x1432379c7010a19 0x1bfc28646f58e0a 0x1436381850c8def 0x1a7a312c71b0c49)) (q (w 0x1c5c365469f8e2e 0x1a6638c86988d97 0x1b3a364c7190d91 0x1c6437b46cf8e32) (w 0x1aee38a86ba8def 0x1b82361c7150d85 0x1c5437446e18e2a 0x1bce38a86f28dd3)))) (q (q (q (w 0x7aa004c70f0011 0x1c3c37641eb8e1e 0x1b8e37e86e28ddb 0x1bba350c6fd0d41) (w 0x1b7435f46ef8dfa 0x1b1e36e86c68d7f 0x7236ec7dd0039 0xe9400e43ef87de)) (q (w 0xe861d0801c874b 0x7237cc74b0039 0xe5c00e46fd8fb6 0xe8e1d1801c872f) (w 0x721d3c3a70039 0xfd400e43e987d2 0x1bfe3bc801c87eb 0x72380c7cf0039))) (q (q (w 0x1f9400e47038f76 0x1c3e3f4801c8e0b 0x7238ac7d30039 0x1f5c00e47178f4e) (w 0x1c6e3c8801c8e33 0xfe200ec7290039 0x1d3c1fc401b8036 0x4600883f88e53)) (q (w 0x1ca200bc01707f1 0x1d8c36e43f98ec6 0x2fe0b480be8dbb 0x1bf237cc15b0df1) (w 0x1d341cb46fd8ec2 0xe9e0b583a6872f 0x1bd2394c5ed1319 0x58c28646f582c6))))) (q (q (q (q (w 0x1bde0b186f68a1b 0x1bfa379c1630de5 0x1d4c38046ff8e76 0x1c0e3a387028e03) (w 0x1c3a382c76b0e09 0x1d5c38a470f8ede 0x1c5e3a187168e2b 0x1c6a38cc75b0e31)) (q (w 0x1c7c00e471b8e7e 0x1c7e2f989ee803b 0x285a3a5c96d0595 0xde453b474f8abe) (w 0x1a9e2b486a68ef3 0x1c0a3c8c68713d5 0x23da3d3c0fd01e6 0xa7c0b882850506))) (q (q (w 0x6c3f047bb854a 0x1f3e4088011002e 0x1f4e07e80f30741 0x1f5e07e80f30fc1) (w 0x6b43edc60b0a8d 0x1f96110864e8fbb 0x1fa60c0828f0561 0x118a4b6c8a110d5)) (q (w 0xf143cb446381a2 0x112c1e3869a931b 0x1e5a4f5c47d0902 0x99c1ba49ef8b26) (w 0x2a2e0bf82b094ef 0xe92546c5f30516 0x1bfa547c8a90356 0x1c6a548c0fd01e6)))) (q (q (q (w 0x16e2549c0fd01e6 0x6b42a14a958ab6 0x29b610a8a6c952f 0x29bc3bc83570725) (w 0x9bc13a8a248ef3 0x11c2512c395071e 0x1de41c74a998752 0x43453482d08ef3)) (q (w 0x9240514a9b8c1a 0xec1564249847a 0x111c22288f48077 0x2a7626f849491eb) (w 0x194432782191125 0x64c0cc88f69127 0x23de313867c8327 0x2a7e13a826f03fd))) (q (q (w 0x229a550c3310715 0x177c32948a789c6 0x142443c85b89547 0x15bc2b885b290f3) (w 0x57c0ae81c6954b 0x204454f8732954f 0x1c1c2c34aa98ece 0xa2415f47078dde)) (q (w 0x2ab608589329557 0x117a557c60d0516 0x138c2824ab18972 0x23da55ac4b91567) (w 0x23da55bc60509f6 0x7a41a24ab98c0a 0xd643db43418682 0x13c43e7434586a2)))))) (q (q (q (q (q (w 0x18144d68ab90872 0x1f8404581469577 0x13ec1ac8ab8957b 0x12f45594ab98d0e) (w 0x2afe20980869567 0x193a560c1970a61 0x21b455d8ac3882a 0x134c3e74abb8c4e)) (q (w 0x189c436864f082a 0x13e427987ce958b 0x5c00d8702958f 0x130c4424ac98022) (w 0x199428185990c46 0xb02565c8a70cce 0x5c3874acd832a 0x23da567c8190022))) (q (q (w 0x15fc2d84ad18d0e 0x2b561ac839095a7 0x2b5e2b785710b61 0x2b66343835911ed) (w 0x204a56dc5930b61 0x2b762b785750c76 0xb641a181eb0db5 0x2b86198839095bf)) (q (w 0x171a571c5750c71 0x187c31e4ae5850e 0x1a0a574c30515cf 0x4243f04aeb8c0a) (w 0x8b433141038206 0xe6422f4aed8456 0x1a1c4364aef873a 0x8a44a38aec95e3)))) (q (q (q (w 0xd9447b49478456 0x15e4123890495e7 0x8a41614af582ce 0x8ac15e4af78456) (w 0x2b8e2b78ae295f3 0x2bee0af815d0391 0x2b9a57ec2050c7d 0x13ec3e542ff85fe)) (q (w 0x2bfe026853095cf 0x2262580c4230a59 0x2bfa581c5f3064a 0x13ec40f4aff8096) (w 0x17cc48282b2960b 0x2c261e783e0960f 0x2c2e15985df0c9d 0x2c362ba85710cc1))) (q (q (w 0xcd4587c6230cc9 0x2c2e2f98b0a9623 0x1eda589c5f90fe9 0xfc1d04b1589f6) (w 0x2c6601381c8962f 0x19f257ec20915f9 0x17cc5894b1b8d26 0x2c7630682d29627)) (q (w 0x27ee192876b13f5 0x2c5a58fc3310cc9 0x1f145644b1782ca 0x2c8630c86829593) (w 0xb52591c6230cc5 0x187431e4b25831e 0x94c12c86d0964f 0x2cae19d83749653))))) (q (q (q (q (w 0x6c00880170e29 0x1b6c1a34b2d8ffa 0x2cbe2ed8682868f 0x7fa598c44508bd) (w 0x239c15f4b3386b6 0x2cd61ac867e91cf 0x136a59bc5910cc1 0x115c24a44db87e2)) (q (w 0x2cee26685049673 0x2cf626683110c79 0x1bba511ca230929 0x1bc259fc4e909c6) (w 0x2ac25a0c4e909c6 0x6c5674ab1888a 0x13ec3fb4acf9032 0x2d1608588629687))) (q (q (w 0x1a0a5a3c68510d9 0x92c4c14b49886a 0x55c50e824f13ce 0x15f433c8818849f) (w 0x5a40b282ac9697 0x2d2e2bc8b4a969b 0xf3a5a7c5df0561 0xef424a4b518dce)) (q (w 0x13143da4b5381ce 0x1fc4127872a96ab 0xc3c1bb4b578ea6 0x5a44a083f896b3) (w 0x239a5adc3a70746 0x91c0da48e78672 0x141a5aec5470a82 0xec1574b5f89be)))) (q (q (q (w 0x2d860cb81c68077 0x2d1a5b1c24b0b55 0xd8450d4ac39586 0x2c061e08b009437) (w 0xaf25a3c4fb0d05 0xb025b2c3370336 0xe641ee4b67833a 0xb40544b698736)) (q (w 0x694166402d8156 0x150405c854296d7 0x18ea5b7c5fb16db 0x10d41ec4b718616) (w 0x17c1764b738a6a 0x2f605e845885db 0x136626e83eb09b1 0xb2a26ec14f1335))) (q (q (w 0x16ac33d4b7581ce 0xd420b808696ef 0xd605280ab042e 0x1de210bc5f30569) (w 0x28fa15ac3530c0e 0xba409347798c16 0x2de62bf851c947f 0xad2517c055145d)) (q (w 0x14fc0dc4b7b8d0e 0x26b25bec061048e 0xea45144b7f8d0e 0x16541e0852c9703) (w 0x2e162c986669707 0xbaa5c3c24104f5 0x178c155851b05f2 0x3742fb853d0316))))))) (q (q (q (q (q (q (w 0x2e2651c851e85d7 0x2e2e122860b0371 0x107c2cd86231109 0x2e3623d86670cca) (w 0x208213ac2750715 0xb2c0c78a05940a 0x2e3e32a833101ce 0x2e461e28555104e)) (q (w 0x247a5c9c1870555 0x17f430b4b958b22 0x145e28b8470972f 0x24725ccc5130c99) (w 0x143c34e4b9b878a 0x92c5254b9d8ac6 0x2e7e071853c9497 0x275a5d0c1b313e9))) (q (q (w 0x29ae145860114d6 0x2db25d1c4390b55 0x2e962fe85630a1e 0xe325d3c5990cc1) (w 0x10842144ba98432 0x1bc2210c599077e 0x17ec47b44298d76 0x55c54f838a9757)) (q (w 0x2ebe344867c975b 0x2ec625184a708c1 0x2ece0af81610579 0x2ed62f5850f0bcd) (w 0x2bba5dbc1970581 0x1a143f14bb9898a 0x171a5dccbb90fce 0x16445d24bbb8502)))) (q (q (q (w 0x231a5dfc667177b 0x139c26e4bc18622 0x2f1624e87cc9787 0x2f1e33f824d028d) (w 0xe641cd855b07b9 0x2f2e0c082aa9793 0x2f361ce839b11b9 0x150a16ec2dd15c9)) (q (w 0xc2414f4bcf839e 0xa045e9c0d117a3 0x2f5e2fb87e897ab 0x118a5ecc47f0fa1) (w 0x2b02231c399073a 0x19fa5edc39f0736 0xc9c3264bdd89fa 0x2f7e2c585ef0c4e))) (q (q (w 0xe3a5f0c6bb02e9 0x14443294be382aa 0x2bbe2638aee8a23 0x2f960a9807d0231) (w 0x2bbe24e8aef0f99 0x1f425d5c6851755 0xce41b94be78936 0x2fae2f682ae97d3)) (q (w 0x21ba5f6c5910a59 0x2f6c3bb4bef8c36 0x1f543d2854d0ad2 0x154429647a58ac6) (w 0x426084849497b7 0x2fc649183bb0a3d 0x6325f9c013024d 0x158c4a74bf58b1a))))) (q (q (q (q (w 0x127422c4bf78bfa 0xe741cd847a97f3 0x19e45b1867c97f7 0x2fba5fec5fb16c7) (w 0x31414f4bef89ce 0x30061408bd097ff 0x3002601c84b0715 0xa044e24c01818a)) (q (w 0x30162c98a7c938b 0x147a603c2230b1d 0xce41b84c098a1e 0x10b4217867e9817) (w 0xc3e187895a981b 0x256e1408339057d 0x163a607c2670b6d 0x17f45da4c118442))) (q (q (w 0xe7c1cd8bda976b 0x1f542fd87e70b26 0x1e963d286170bfa 0x1e925edc2630b6d) (w 0xc2c14e47a58bd6 0x1e945e68bb89827 0x14223d2cbe7178a 0xbe41b94bb9896e)) (q (w 0x2f9e0628978978b 0xdca60ac14f11d9 0x2f243ef4c17829e 0x1ec1cb47a58f4a) (w 0x54453b4bc980ea 0x30660a5899a94ef 0xb44165829105e5 0x1ddc0d681df03c2)))) (q (q (q (w 0x1f642aa85610faa 0x35c3f44c1b8f4a 0xa4c1684c1d8bee 0x1f543bb81ad1792) (w 0x2f263d285550ac2 0x1f5260fc30906e5 0x6b40ef47d58c16 0x308e0c785309843)) (q (w 0xe6c073810117b1 0x2254341439b873a 0x2f265e48c1a97b3 0x26f260dc60d05a9) (w 0xd4c16549bd8c0e 0x309e2f282ce984b 0xac2614c1ad05a1 0x2f22615c0e10bf2))) (q (q (w 0x1e942a685550faa 0x2f260708b028fab 0x2da25d4cba910d9 0xe6c57787df0faa) (w 0x17dc158439b8f4a 0xbda577c28b0fab 0x60457742f78242 0x30b641c82c096d3)) (q (w 0x30be06b80dd0e01 0xab2618c2410b59 0x21da619c181051a 0x182c166487784d6) (w 0x30de3018540986b 0x30e620184a307c9 0x2212498c60b1261 0x63261dc33d067e)))))) (q (q (q (q (q (w 0x8cc0cf4c3d807e 0x1f7261fc52d0a62 0xff41ee4c418a1e 0x31162c086391887) (w 0x261a5c1c5511705 0x36c0614c47898a 0xbbc09340c388a6 0x88417381fe81b7)) (q (w 0x30e2177c64f0c96 0xa7c31d80270d4a 0xb2a624c29d0c7a 0x31364178c4b81f2) (w 0x85a06dc0db0281 0x10ec24a42178d16 0x1482627c09907a2 0x314e1db8c518b1a))) (q (q (w 0x5d2620c5651881 0x1a8435d80eb159a 0x189262ac6d10d9a 0x83431f46258952) (w 0x93421e85aa98af 0xc5462b829c98b3 0xb04027847e98af 0xf142984c5b81d6)) (q (w 0x15342b1875918bb 0x1db262fc16302be 0x23ae0af85fb11d6 0x253a630c1530231) (w 0x126c3aa88eb18be 0x1d4422185c691d7 0x58424d849d0eaa 0x1ce2631c61b02c6)))) (q (q (q (w 0x99c131871d00fa 0x1ec3f486f898cb 0xef424047e980ea 0x3cc52c86f898cf) (w 0x2cca634c28b01fa 0xd8448282ad030e 0x17b4145875f02b6 0x2ccc63489d69667)) (q (w 0x2cce1a78b6a93af 0x31725b5c3a90a39 0x14ba635c16302be 0x58c0af8c6d8b26) (w 0x2a04631876c98df 0x24924ebc9d70ed2 0xa2c3af815b18d2 0x24945e08744924b))) (q (q (w 0x2f0627389f2924b 0x2492631cc6d0eb1 0x110c3aa860d098a 0x5840b1861b0b8e) (w 0x12dc46349258bee 0xabc28a82f908e2 0x24943a880e11856 0x171c220828b0bee)) (q (w 0x24960b081630c36 0x2a2e2fc80e31515 0x1534636c263154d 0x31ac5a2875498e3) (w 0x153414585650eb2 0x31ce492876d18d7 0x15346398c6d0e71 0x1d146348a6298e7))))) (q (q (q (q (w 0x2496492876d18e6 0x31ac3b6856518c5 0x31ae2a6816302be 0x31ae6358c710e71) (w 0x131c4208aaf0ea9 0x31ac3a28b03018a 0x24ba635c9250ed2 0x12dc23880f90bae)) (q (w 0x12643aa84e70a0a 0x30ac3a2814f0a2a 0x31ac3a88bc901c2 0x17cc145875f02b6) (w 0x297a28ac9250ed2 0x35c37c80fd030e 0x56c01d82af055a 0x1da42f9828b0ebe))) (q (q (w 0x31a452f4c6b924a 0x14543b68c6b0652 0x24943b4875f02b6 0x24961328aa68a2b) (w 0x2132546c0dd1519 0x37437c81ab00ea 0x14565b4851501ae 0x213606b80dd0df1)) (q (w 0x31ae34184df08f9 0x1d12503c1b1140d 0x157439c4c7198da 0x275c3b2851518e7) (w 0xd44131874493af 0x145439c89d7154e 0x318c3b6451585a6 0x58c28a86070c16)))) (q (q (q (w 0x145663489d702be 0x2322434c86908f9 0x1d04464c16102be 0x157463649d78a2a) (w 0x31a62f282b098c7 0x31b60b0815f0581 0x185a63acc3310ed 0x61c4ca4c778ad2)) (q (w 0x1d141928be298f3 0x1d045d9833111d6 0x1c7c42548eb8a2a 0x56c0aa8395071e) (w 0x2eca63dc3250ebe 0x156c3b24c7d8662 0xe32640c8eb18ff 0x318c1288745064a))) (q (q (w 0x1d945d98331154e 0x320428a874111d6 0x232463d874491d7 0x2f9263dc5150e82) (w 0x76c38e81a7109a 0xddc1288c6504ce 0x56c17c8905029e 0x57c16080e70ebe)) (q (w 0x23ac39c818102c2 0x1d42632c5150e82 0x31407084b71082 0x1d546328bcb0c9e) (w 0x1ce419885f3156e 0x31ec3b6862711d6 0x210628a87411766 0x1d141928c750719))))))))) (q (q (q (q (q (q (q (q (w 0xcc447587391082 0x17cc3af815b1766 0x1d42420c5150e82 0x1a1c3a280e11256) (w 0xbe432948eb9082 0x16e41bb84b70afe 0x2ade13381510a12 0x31b407388eb17c9)) (q (w 0x2adc38e8c630e72 0x1a143b285150e82 0x210431386870e8a 0xffc1ee48eb8be6) (w 0x194c25b850298cb 0x31d60a6850698db 0x5541c582770e3a 0x1bb42264c7b864a))) (q (q (w 0x1c7412889a09903 0x31ec39c8925154e 0xc945d983310cbe 0x23ac3b688c90e8a) (w 0x16da492c5150e82 0x31f43a04aa784a2 0x32042e34c7b8a2a 0x142432e84c70806)) (q (w 0x139c2748bb30b62 0xe2c0a588f309c6 0xc944928aa718f6 0x23ac3b688c90e8a) (w 0x1d240b1800702c2 0x1e28a87410eba 0x31fa3a4c9d70ed9 0x20c23aec8410d16)))) (q (q (q (w 0xab40ff85a50352 0x6043af815b1866 0x60428d89950c8a 0x153c39c87590a1e) (w 0x1d2434287650aba 0x1c2a6875d0e8a 0x19fa003c8410be6 0xeea3a4c59109be)) (q (w 0x177424a475d8822 0x317c3aa48418d06 0x186c5e048eb8936 0x17f43b68759124b) (w 0xea45c449d78bf6 0x110c230845f018a 0x126c3aa85ed098a 0x604003876911d6))) (q (q (w 0x2e2424e87509713 0x198627386609713 0x1a244af4bc18c36 0x31c63b68c7118bf) (w 0x2e2439c88eb1782 0x1da424d875513ae 0x164c6384c7b800e 0x275c5c4873911d6)) (q (w 0x1c3b4849b0eaa 0x2e943ac48eb98f6 0x23ae63d859111d6 0x1a9c4ebc1170fd1) (w 0x154439c87590a1e 0x17b4003875f0abe 0x60439c46a791d6 0x3844ed875091d7))))) (q (q (q (q (w 0x1c3b48b89818a 0x1c740a8891298e3 0x1da416080e717ca 0x57c28a8741000e) (w 0x318c39c4c7b82c2 0x1a9c3b28c7118f6 0x1a9c2a7876498c7 0x13ec4204c7b8eb2)) (q (w 0xcc42c883bd0c0a 0x14bc298876d01ce 0x31ec46482c11766 0x58c0b0815f0eb2) (w 0x318c3aa85150e82 0x18f41b6850898f7 0x1d442628b1b0c32 0x1db4198849909f6))) (q (q (w 0x1da41b588c91766 0x14543a086a7000e 0x318c3aa8c7b0c12 0x77c0d489829193) (w 0x15945e581810fd2 0x1d143af815b0bee 0x318e1e9884d1192 0x1bc08c81590e39)) (q (w 0xb0457d80e700ca 0x23243a2816102be 0x31cc38ec5150e82 0xf4c4268c630e72) (w 0x24ea631c6a70eca 0x39c3a8849509a2 0x158438e82c101c2 0x1c3b4816102be)))) (q (q (q (w 0x14543a086a70eca 0x31ee262850298e7 0x126400387690ea2 0x15941754c7d89be) (w 0x126437c8751098a 0x31f424a80ff01ea 0x31cc39c80070ed2 0x23aa175c60918c6)) (q (w 0x27c406282b10e3a 0x1d442ad80070ed2 0x173c2f28441089e 0xbae353876505d6) (w 0x1c7237cc6a718fd 0x1c3b486f91712 0x240237cc2eb0eaa 0x146c28f87e90822))) (q (q (w 0x1ce42b2818118e2 0x1c2fb850f0df2 0x300a175c2eb0eaa 0xc7461946f982aa) (w 0x1334281431d8bee 0x1a0c475c4df0fd3 0x1c3b48c6f0eda 0x1d6435387650a9e)) (q (w 0xac42ec85df05d6 0x17dc0d38247109a 0x17dc4eb484d8302 0x76c121884c93af) (w 0xc7443b818113ae 0x1d7c0ad88c90e8a 0x1d5449d8494909b 0x17943a889db09a2)))))) (q (q (q (q (q (w 0x18406280e10bb2 0x6ec5e582ad00ba 0x275c0ed884d1306 0x21dc0c085f70a2a) (w 0x56c4648745063a 0xbac00387690ebe 0x1d642ab871c8a2b 0x1c76353876505d6)) (q (w 0x1d4426883db08c9 0x14c438e80c501c2 0x1da40b1815f15f6 0x145439c8557000e) (w 0x1a9c3b282eb0eb2 0x57e22285c6800f 0x150c0b1c43507ad 0x1cf40ae88d685d7))) (q (q (w 0x16c21edc161000e 0x17d423845158b22 0x1c760d783d68d4f 0x1ce62b48689129d) (w 0x5740b080d10541 0x1d96184829c8eb3 0x130c284484d8e8a 0x235e3008c769193)) (q (w 0x1d124ebc6010c2d 0xa7417c8be30612 0xcc4003873d02ba 0x1cf257dc1611766) (w 0x140a5c4c0070612 0x139c14e8507026a 0x5740b086870eda 0x1c39e83db0ed2)))) (q (q (q (w 0x58457d884d909a 0x2bee003873d02ba 0x139c3b681550569 0x1d1409b812f0a0a) (w 0x1da43af815b1712 0x58414e82a107b6 0x1d04003873d02ba 0x5740b0884d15f6)) (q (w 0x281a09bc0070e7a 0xd4c5bf415b8c16 0x284c434415d8c0e 0xb3407385e30902) (w 0x586273860b0596 0x1d4215ac03f0775 0x4dc3aa84990eb2 0x1432003c0070e7a))) (q (q (w 0xe7c3794137873e 0x14361cf86f487b7 0x301a379c39f0ded 0x1a1c5ef46f58832) (w 0x1cf60708c2e8def 0x2db23a0c5fb18bd 0x182c50d47458bfa 0x1d562fd8bae8ea3)) (q (w 0x30ca3acc56f1871 0x189c561475f8bee 0x1db62f88ac48ed3 0x313a383c56f0e0d) (w 0xf9c26d484d8c12 0x281e12f8b5889b7 0x2c6a210c4ed0841 0x17542a44a138c06))))) (q (q (q (q (w 0x1a143b445458a8a 0x1da627388208a93 0x286e25c84c307c9 0x194458585dd0a2d) (w 0x42c3d145178c9e 0x2b1628685c69587 0xf1407482b90d4a 0x11ec23e8827078e)) (q (w 0xae600382b70f4a 0x110c22f8443075e 0x2bce3038af295f7 0x2c2e16c82db0579) (w 0x8b4115897f0a5d 0x2c6e1e2852c92ff 0x11ec1ee84411531 0x2d662e084609533))) (q (q (w 0x2e2603a81ab03bd 0x2ebe009800b01c9 0x2ece30284550929 0x2f7e07482890581) (w 0x25a6267896908bd 0x5da601c2330b41 0x13344634c078406 0x30ce12381da985f)) (q (w 0xee429086f50081 0x5fc1558a39064a 0x30e607085f900f6 0xfa41fa83a11371) (w 0x5a42f280f7189f 0x17e460e81810562 0x317e1928c3901c2 0x179462780751159)))) (q (q (q (w 0x30740c082b102d2 0xc9461c80e10bf2 0x19a42f34c3998be 0x1694341466d8cda) (w 0x38461c8bca989f 0x317e0c081da9873 0x180c2a5857913ed 0x4400d801c93ef)) (q (w 0x23c2631c731002e 0x129c2814c6f8d0a 0x8cc2db44a5894a 0x6b45134c718452) (w 0x16dc104870698e7 0x129c2264c778b62 0xaf402580ee889b 0x20dc3314c7d857e))) (q (q (w 0x13ac2768884906f 0x17842384c7f800e 0x1c5654c818b9a 0x1eee00387ba9597) (w 0x1a520c9c0070325 0x1c0044695800e 0x1a6600386988013 0x1a9247ac00711e9)) (q (w 0x1c34d46a5800e 0x1a8600386a08d37 0x1b4a368c0070da1 0x1c36646d3800e) (w 0x1a7e003869e8d9b 0x7aa364c0070d91 0x1c4f541eb800e 0x2216003888493d7))))))) (q (q (q (q (q (q (w 0x2b7a594c0071651 0x1c5c64adf800e 0x30ee0038c3a971b 0x3152624c0071891) (w 0x12643ff4007800e 0x1b140d04c55893a 0x1a843684c838d42 0x321e41882d0990b)) (q (w 0x143c0d685650a85 0x1af635086bc9913 0x17ec3db4c8b82ea 0x67a646c9d70c2e) (w 0x31ba0cfc6cd0d86 0x17f44064c6f8bf6 0x1a941f24c8f8bf6 0xddc1998b289923))) (q (q (w 0x53c59d4c9386e6 0xb042e1852e992b 0x192a64cc197192f 0x326e31389ad0b92) (w 0x49a4b9c16712e5 0xb3a64ec0c10966 0x327e2f285d70202 0xa7414f80271915)) (q (w 0x186c14f87a09917 0x21c2650c63d0b7e 0x7dc19548718d32 0x7ac1a34ca383da) (w 0x6bc1e98546868f 0x13843784ca58c12 0x69449a4ca789ca 0x26fa49ac2cb12da)))) (q (q (q (w 0x1a0a654c4d101a2 0x88c0424cab9142 0x32b63028b4a810b 0x30a2648c3ab1921) (w 0x38c2384c298c16 0x15e45d240e38bf2 0x32c60d6854a995f 0x29c2659c1b50a95)) (q (w 0x146a538c5770afa 0xfb415ac519056a 0x221265ac57b0aee 0x166c46384e30606) (w 0x32de21187d90ada 0x32dc40c86031695 0x16042c1850309be 0x63c2a14b4b898a))) (q (q (w 0x2d2c5388814996f 0xe0412885b70b72 0xd4c40c4b4b86f2 0x20442ad8b4a9973) (w 0x182c6444b4b995e 0x32f627388269977 0x32fe19883591032 0x242a660c05707ad)) (q (w 0x182c54b490b8752 0xde41c08a70952f 0x126465f87fc9987 0x330c40a8b4b0fe2) (w 0x182c23485e69697 0x15ec2be828b1132 0x159428d4cc38bf2 0x7344ea82be998b))))) (q (q (q (q (w 0xabc3c1816d04fe 0x9440708c390556 0x1ec419885f906fe 0xde45a5879b1986) (w 0x32be65788110ab6 0x15ec2bc81d7179d 0x150c0308540979f 0x331e2bd85791987)) (q (w 0x71c0b685f70559 0x9440c781d50f06 0x179a664c54d0f36 0x152c1e984590bee) (w 0x15f40098cc71992 0x1e6c2bd83f70af2 0x179c05d86dc9993 0x15ec2be803b055e))) (q (q (w 0x1e6c1bc8cc90bee 0x28b205dccaf1696 0x1ff440a8a2d8886 0x1724304864d055e) (w 0xe042bb857d0176 0x1fc45a5879b06f2 0xf6c37840bb995e 0x13ac2e389691993)) (q (w 0x14943ec856d0886 0x209c30d86630846 0x2cb41e9810892d3 0xfb441384df12d2) (w 0x42619883f707e6 0x4244b4c3591031 0x179413f8caf0fe2 0xde42e8864d102a)))) (q (q (q (w 0x17642bb83810afa 0x123c65941098176 0x3741558119179e 0xc42bd81f90af2) (w 0x1b741bc828b0bb2 0x1e6c05d828f0212 0x152a1bfc37f1696 0x2f3c0da8caf87ae)) (q (w 0x1b741bf80dd0556 0x1764147828b0212 0x15e45a5879b0176 0xde42bd83f303f2) (w 0x17242ec803a8177 0xde608082d08213 0x15dc2be85f30c99 0x38451687f086ff))) (q (q (w 0x2d2e0cb82bc945b 0x2bee30d84e715f5 0x332e1e2891d12d1 0x2d2a666c1970395) (w 0x20ec3d84b4b8502 0x3cc07e86dc999f 0x1fc466587fc99a3 0x2062665c49d0936)) (q (w 0x201c128835914a2 0x332c4034cd38176 0x153c6694ccb8176 0x2ec4038ccb1022) (w 0xf8c0b689fe8177 0x27fe2bd8577039a 0x1ec2665c14d0a11 0xb343d84b6196c2)))))) (q (q (q (q (q (w 0x131449d868299a7 0x15e42be8cd58d1a 0x17ac2f787f1102a 0x335e05d85c90bea) (w 0x3366292860f0ad5 0x146c66c86151021 0x15ec2bb81c702da 0x15aa66cc7830aa6)) (q (w 0xfc6684cdb8c2a 0x15ec2bb8cdb0a36 0x65c3d882cb0a4a 0x146266ec18f0f06) (w 0x15ec2bb8cdd19b6 0x94466b8cd90a4a 0x55c1c74cd78176 0x127a66cc8c705f2))) (q (q (w 0x336440c867b0c0a 0x1fc42bc857d098a 0x17bc26b864a99b3 0xfb42be8cd9102a) (w 0x9ec05d857707ee 0x336666b81f903e6 0x15ec2bb856b0a35 0x181c5b04cdb8bea)) (q (w 0x154c2bc857d0cf6 0x164c2a985b696c3 0x5b45b0881919bb 0x2ec1288cd919b6) (w 0x2d8666b87830a4a 0x256266cc5831109 0x154c2994cdf832e 0x39c4f24ce18b26)))) (q (q (q (w 0x1ec4670818f0596 0x126c3fe83c51416 0x2d843c185530176 0x110c4a14a0b8b26) (w 0x33862fd867a9287 0x335c5b08a0b1032 0x282e05d85790afa 0x146a5b0c68919c1)) (q (w 0x137c63a4cd78b92 0x9dc63186870cfe 0x282c1f683f707e6 0xdfa631c5790176) (w 0x7e440a89fb0d0e 0xf407083ba86ff 0xfb40c082b10a42 0x16e2670c57b0aee))) (q (q (w 0x2f8c17c8c8b0b06 0xa0432a80e901d6 0x1ff43d88ce10f36 0x1764302860709be) (w 0x1f6433d867f0b92 0x33862be8579037a 0x30e41438c8b0f35 0x12ec31b87f1110a)) (q (w 0x140c07480eb098a 0x6f43ec856d0caa 0x51c5f9809899c7 0xfcc0fe81f90286) (w 0xc0c14e4bf387ee 0x7c08481750f36 0x2fcc07880f70dba 0x1a0c44286bb050e))))) (q (q (q (q (w 0x338c26f84e1194e 0x16042c185970b2a 0x1f642b685b910ba 0x15e45b08811037a) (w 0x18145a341098afa 0x338e2bc857d17e7 0x2164672c847059d 0x1ec43038c4d01f2)) (q (w 0xfcc67187fd0212 0x33841c2838907ee 0x153c505827704a2 0x15e405d8b611022) (w 0x318c40a41098afa 0x94454441098212 0xf72084c1091032 0x18342f34389878a))) (q (q (w 0xa2c2bd857d089e 0x158c4034a0b8bf2 0x180c33d4a898212 0x152c4cf82d498c7) (w 0xf41dd499f8c16 0xfb42fb82ab0a42 0x2f3a670c57b0aee 0x15dc28e85190b92)) (q (w 0x30f428c4bcf8af6 0x15dc0f98c3d8a36 0x338e2a185c90af6 0x201c3a2855b1021) (w 0x339e2bc857b0212 0x15142a081cf19ad 0x2f3c1d483dd077a 0x201c2bd85770af2)))) (q (q (q (w 0x1ff25e7cce70212 0xb3c07381011356 0x331c3f883bd036a 0x17242e885f50a82) (w 0x63c0e3816d0a36 0x15ec3c1857703f2 0x339c5e78ce30af2 0x2ec2bd857904a2)) (q (w 0x26ae14c8109100e 0xae415f833d18fd 0x1f642b6844b0162 0xcf441342b98c36) (w 0x100c15c80071892 0x15b414d88c70c76 0xae630d82810fb2 0x1b3405a83db0b8d))) (q (q (w 0x1a419f833d0a46 0xb0415e816f02e2 0x2d614081c70396 0x2f3e3048a1112ad) (w 0xae2663c57b0af2 0x5bc66387fd0842 0x7040ca819102e2 0x20542f789fe8573)) (q (w 0x25e412881c10572 0xa0417c829d0a9a 0xae64d58109100e 0xae40e589d50581) (w 0xe3c17c8979018a 0x26ac2a680bb04a2 0x196c2db42b98502 0x1f642b682bd016a)))))))) (q (q (q (q (q (q (q (w 0x31b205ac2810a9a 0x15f434689d589ce 0x27fe1c286570aee 0x15e41eb854b0b92) (w 0xae4403857b07e6 0x46407d87fd01ee 0x2d40e08235018a 0x56403282510212)) (q (w 0x7cc4d5878304f6 0x27fc3fe4c6d83f2 0x32c3f884990bea 0x11f432e85c693ff) (w 0xf6c07d87fd0896 0x39c15f833d0d9a 0x46c0a14cc78ada 0x112c23e80b709be))) (q (q (w 0x2f3c596411b81d2 0xfb42bc89ff0236 0x2ec2bd83f707e6 0x5bc66388070572) (w 0x2d40c8854d039a 0x42414082511356 0x1bc41d583de8573 0x11dc253844d079e)) (q (w 0xafc33285990b8e 0x1bac19e8b230c46 0x1a940048523026e 0x5c415c869b0d42) (w 0x65463681cd02de 0x1f642b68251016a 0x564140854d0212 0x7cc4d5878304f6)))) (q (q (q (w 0x2f9c08c42b983f2 0x16e428180650c6e 0xef440a82ed12ae 0x1a0c4fb8b7f09be) (w 0x2a2415c88190c06 0x7cc128827b02b2 0x7e43b185790afa 0x201c05d857b03fa)) (q (w 0x1e0c4d5854d0212 0xae462587b08573 0xee436e42b98176 0x1fc42fa89cd0a42) (w 0x20540e3816d19aa 0x15f45b0867b16fe 0x15342bd85770af2 0x3344448444d8f06))) (q (q (w 0xee402044a78dba 0x206445e88148c6f 0x148401e89749123 0x1940ac88910bde) (w 0x71c0e5827b02da 0x15ec2bb81f903e6 0x63c22687830a9a 0x14e40d984a704a2)) (q (w 0x26ac08488070572 0xc5c40a444d8176 0x20640628b7f053e 0xa042bc80b50232) (w 0x17402a827b02b2 0x14e422687b1036a 0x9443c182b9031e 0x201c05d81f903e6))))) (q (q (q (q (w 0x11f205ac9ab0212 0x180c5bf42b981d2 0x26ac2b280b4889b 0xf5a05ac109100e) (w 0x2964668453981fa 0x1e6c145860b05a6 0x42440380bb016a 0x35c06e86dc9123)) (q (w 0x17c02d89149357 0x16448a49ff8026 0x49a544c01300ba 0x264050811901ae) (w 0x7f40fc8143028e 0x55405d83f707e6 0xfcc1eb80fb090e 0x26405a879a8133))) (q (q (w 0x2dfe63188188133 0x7f442884df13fd 0x1ff41de80bb07ee 0x424403809907a6) (w 0x1e6c07088ac90a3 0x26402f8057016a 0x1cc204cc8510fe2 0x4640e5815900de)) (q (w 0x15343c1805d00aa 0x15040c781d5036a 0x15ec0fc85790a96 0x264084880704a2) (w 0x2d43cd80e11122 0xbe461789fa90a3 0x176430182af1032 0x1e6c2fc80e110a2)))) (q (q (q (w 0x42440381f9016a 0xbe451089fa90a3 0x12dc32988149123 0xabc062846113b6) (w 0x20643fe84431122 0x17242ec86030c12 0x276e2bb81f90afa 0x28862f984d70ca5)) (q (w 0xfdc1f6857d102a 0x5b46704be78aee 0x1e0c128854d038e 0x152c0c7854103aa) (w 0x201c42887f113b6 0x2642bd85790212 0x2dfa04cc0b50f36 0x15f404c83851122))) (q (q (w 0x2d43cd80bb03f2 0x1fc408488070af2 0xc441b8409990a2 0x2ee2bb8b6a816b) (w 0x2640fc81f304f1 0x249a428c5650213 0x2a5a493c57b0aee 0xdd24edc57b0af2)) (q (w 0x1ec419c8a97829e 0x944428881913b6 0x2dae08480990f8a 0x2a5a5bfc9970579) (w 0x180c3418c6d8662 0x9442bc857d16d6 0x2d25b5c0990f8a 0x172449340b58662)))))) (q (q (q (q (q (w 0x33561848370998f 0x180c40c83391115 0x21444ed85430f62 0x15e403083d30ffa) (w 0x42404c87c50af6 0x222e1de8b6b09be 0x2052474c8e91031 0x121c1eb49db904e)) (q (w 0x222e5b583f31116 0x15ec2bc860b1961 0x15e442885449963 0x75461b88e890a3) (w 0x32c43d88851031e 0x2643e2857b0af2 0x222c5b584df0212 0x9442a78a5090a3))) (q (q (w 0x1d92428c851100e 0x1e6c140851b02da 0x206430387b1198e 0x15ec2bb85c910a2) (w 0x334a3b2c0990f8a 0x5b414e827f0502 0x1fc4654881490a3 0x214428d85f50bde)) (q (w 0x15dc18483710662 0x1f143b282510af6 0x2d1c40c47658132 0x222e0bf86dc90a3) (w 0x2142474c5f7124d 0x15e42be83310672 0x2d1e07d8118924f 0x1d963b288e90f35)))) (q (q (q (w 0x249c19c86051031 0x249e08082ca91d3 0x32d25b5c3651895 0x331e3b288110bd6) (w 0x331a669c82d1041 0x1d963b28811093a 0x7cc663c32d0559 0x1a943754cd783fa)) (q (w 0x21d634c887499c7 0x287a502c3c51409 0x9e21e6c3cd01d6 0x2640fc81f30eca) (w 0x287e0cb8a048ecb 0x1f12673c1bd04f1 0x3841554ce9829e 0xddc3cd82f919c2))) (q (q (w 0x75c3e2825111da 0x7cc0fc827919d2 0x18e20ebc0990eca 0xab23b2c61d097e) (w 0x2dd2674c5c90bb2 0x74c0dc4b758662 0x7544e141d380aa 0x17d40eb857b0aee)) (q (w 0x33ae36987129387 0xf62084c9c30211 0x75413c49c380c2 0x75c04c81f903e6) (w 0x33b60b6829c83af 0x18f462385bf0176 0x1e6c40a84c50616 0x75c65a85f70bde))))) (q (q (q (q (w 0x2643e281090fe2 0x2ee1858c468133 0x18ea084c5971109 0xce433341d78c36) (w 0x17ac24e8cb499df 0x33c6221845e996b 0xfdc1f6849d09ad 0x17a42be85770c96)) (q (w 0x65c522464b8d16 0x33ce24c87f0948b 0x15f440c896916c1 0x158c40389250af2) (w 0x192e3258815196a 0x192e325849b0ff9 0x140a492c197150d 0x15a43c14a8789ce))) (q (q (w 0x137c5ec4cf5996a 0x98c2bc857d0a0e 0x17ec32587c519ea 0x2f6632587c5029e) (w 0x32d42a68a51100d 0x192c3e28cf504c6 0x32d42b18bd91032 0x294602d83d88c97)) (q (w 0x1ff25ecc26306e1 0xbe414f4cb5955e 0x33de25d850299eb 0x30ba5c8c4e71721) (w 0x12fc5984cf985f2 0xf8c1fe85089663 0x33f619a8b2299f7 0x1a6a67fc2890b8d)))) (q (q (q (w 0x194a680c6cd032a 0x128c31c4d038bde 0x5b466d4d058c3a 0x187c181863a99b7) (w 0x342626488849a0f 0x342e40383bd1961 0x1942686c59b0d99 0xf5a687c4b705f2)) (q (w 0x6b465882cb00be 0x19544034cb187e6 0x344e10485b09a23 0x130c4424d158b6e) (w 0x15f41b2867a9a2f 0x346640c86070af2 0x22125f9cbf31031 0x15f45104d1b84ae))) (q (q (w 0x28862bb83f707da 0x15ec2bb85ef0a41 0x347e26585089a3b 0x1b02690c0c516d1) (w 0xcc41b94d238d92 0x349e20e83dc9a4b 0x1b42691cd230341 0x20ca694c33b066a)) (q (w 0x14f2506c593141a 0x34b636e8d2b84fe 0x72c0b8816f0325 0x34be3ec856d039a) (w 0x201c698c60b05a9 0xcd40e58d2f031e 0x1b72697c3710662 0x34ce03a807b183a))))))) (q (q (q (q (q (q (w 0x2f9a69ac14f0a0d 0x2f2631983251792 0x20543468cf90729 0x34de40c864b0132) (w 0x275269cc4b7150d 0x55469b85f3064a 0x15dc2be8d350f8a 0xdda4eac81909ce)) (q (w 0x53c2bb85051a1e 0xbc42cc8d089a1f 0xc2c5e088c70976 0xcec68788150c36) (w 0x15b4131869119aa 0xdac4ea879b0fb2 0x2064273864b1622 0x16ec2974cd58f06))) (q (q (w 0x343e2c989f31a13 0x312c658818f100e 0x2372658c4e708e6 0xcc44168b851a16) (w 0xa72658c4e71962 0x1b2434c830702e6 0x8cc29581a10d82 0x3ac416866711ba)) (q (w 0x239c49c833901d2 0x2c443ec856d0502 0x32c43d8417389ce 0x206466a81bd02e6) (w 0x33920b9c9d50f36 0xb2c02c81b90c16 0xd4407c81470286 0x14ae0aa83f703f2)))) (q (q (q (w 0x8d408d8171000d 0xa043ec856d025e 0x141c19f833d0662 0x27543cd84e70626) (w 0x7c642411b9032 0x1b7418981950896 0x3c407b82c108fa 0x1f642b6811b01ce)) (q (w 0x5cc3e2815509ce 0xcf44ea879b0502 0x27aa08dc819067e 0x5bc00386cd01d2) (w 0x15b44bc829d004e 0xcf414084e70fb2 0x1e6c40c811b067e 0x4c44bc411b93aa))) (q (q (w 0x12dc32982f911cf 0x15dc2be8a870a0e 0x152c2e4893989ce 0x63c46e8807077a) (w 0x20b45a58cd5902a 0x1ec408d882711de 0x13fc2bd85790a56 0x139c23983f707e6)) (q (w 0x1f144ea879b1032 0x24e208dc78302e6 0xe2c1c9868d0c86 0x32c43d881550132) (w 0x1e6c0b987c50236 0x24e6325881913aa 0x23bc4168b8519a9 0x15e449c8331197e))))) (q (q (q (q (w 0x46c65887b10af6 0x27543cd81730f8a 0x305208dc81909ce 0x24e63c1817384c6) (w 0x46c540879b0f8a 0x2f940628bd093ab 0x2a3a60acab70e62 0x17cc66885e7183a)) (q (w 0x15ec3b1857d151a 0x1a4c145811b0c0e 0x46c32b8d190c96 0x174460a4a8f93aa) (w 0x15f407c886304fe 0x1f14547879b13aa 0x346432586930236 0x129a4eac11b0cae))) (q (q (w 0x148408c80550066 0xa7c14e80c502da 0xbe4165857b0aee 0x1e6c13f85d10716) (w 0x3e4540886302aa 0x26430389d506a6 0xbe443c49d58236 0x305626f8a1e951f)) (q (w 0x15f4631867f100e 0x27543d8811b0af2 0x20543498263016a 0x27da05ac64b0f8a) (w 0x7cc0c782bb18ce 0x1d8e2bd81fd0ec6 0x141c27284e11109 0xdcc115825f0666)))) (q (q (q (w 0x347c3ec856d06ee 0x194a633c9d50f62 0x53c63382f91772 0x1e6c2bb857d0be6) (w 0x3dc4458cd698cf 0x2f942e485d901e2 0x99c19887310cf6 0x15e42be837706e6)) (q (w 0x1f1440a8a2d0236 0x222c17c8bca9117 0x1a4c5168783029e 0x1e6c6338815016a) (w 0xdfa05ac64b0f8a 0x1e6c08d80b50fd2 0x28b611b85b69117 0x22146388255057a))) (q (q (w 0x1f642b6888b09ca 0x160c2c08ae90f62 0x18f430e85bf0c7e 0xe2c17c89d5099a) (w 0xdfc0aa809906b2 0x222e3cd811b016a 0x30e4633c473093d 0x2d444587830c96)) (q (w 0x1f1449c80b58f36 0xa7466d84d69117 0x11341c88c9b05f2 0xfdc1f685790d0e) (w 0x24e632580990aee 0x30b464dc0eb0d35 0x2b7c6244c2d97be 0x14cc2dd82371893)))))) (q (q (q (q (q (w 0x2f7c16084790a62 0x201c5a58197079a 0x14043418c570c06 0x15f43f484df09ca) (w 0x195c3ec856d0af2 0x27543d880b50502 0xbc46244cb18236 0x14c429985bb046e)) (q (w 0xf345ef82c108f2 0x180c4038b4b032e 0x141c26f84e50d06 0x55449c88151962) (w 0x15f4445836b06b2 0x195c3ec856d0af2 0x1ec405a87830502 0x3442445c11b13aa))) (q (q (w 0x1ec408d82bb0ec6 0x8342dc476393aa 0x30b4366893984be 0x15b419983370ec6) (w 0xa7c14e80270fb2 0x2d44ea87b10502 0x3ac0748c8a8ec7 0xdc415f825f185b)) (q (w 0x222c0de87d90ec6 0x2d44ea87b10502 0x109a3b1c0b50612 0x2643f488150d0e) (w 0x1d8e3b187c50236 0x15b45f0cbe10d99 0xf360ce83cc9893 0x6f419983371891)))) (q (q (q (w 0x24e414f80271116 0x2d43e28281053a 0xafa658c9d50f62 0x1f6449c8cb1185a) (w 0xa743e2888b037a 0x2d44ea87b10502 0x24e605a87c50612 0x18f40ba86bf0eb1)) (q (w 0x14ba35fc7d90c76 0x31243acc22f046e 0x6f435f85bb0c3e 0x19fc343881509ca) (w 0x137c3418603100e 0xa7401385790afa 0x5541c582f9053e 0x46c1ac80990ec6))) (q (q (w 0x1ec4140888b1272 0x16e2616c0b513aa 0x3122658c20d0406 0x30b430f82bd0336) (w 0xa740138cb10d7e 0xbe440a8807053e 0x1a0c1c586870c06 0x24e41ac81550cfe)) (q (w 0x6f43b184df09ca 0x1ec405a82811116 0x15e42be811b13aa 0xcc460b40b58132) (w 0x183408082d30237 0xf9235fc0b50ffa 0x100c28685c7094a 0x16e42c985990cb6))))) (q (q (q (q (w 0x1f642b685b70a06 0x5c4034869a8a1b 0xb54697818f038e 0x1b34286827f050a) (w 0x4043ec856d0da6 0xcc405a87fd0c1a 0x1afc3cd8b1104c6 0x9fc592450d8676)) (q (w 0x21422b6c29d038e 0x98c2b6816f0a1a 0x183408085790afa 0x1e6c19880b50ffa) (w 0x23cc08c450d8d7e 0xa7c36e80c500f6 0xb2c13f82930356 0x4042868783059e))) (q (q (w 0x1e6c05a87fd0c1a 0x305c3e283310d7e 0x23a460b450d8f8a 0x14343d880b50ffa) (w 0x24358450d8f8a 0x2c4013856d98fa 0x20ec477829d0096 0xeea32dc28112f2)) (q (w 0xfb408c84990066 0x5b429088f30d7f 0x15dc14f829d018a 0x174405a87fd0af6) (w 0x2c74167879b04fe 0x2d43fe81010c1a 0x27ec67c8bf28ec7 0x31d439881590716)))) (q (q (q (w 0x2640fc85790afa 0x33ca428c0b50ffa 0x2d43fe888b81a2 0x25e419888510f36) (w 0x1d8c3d888510f36 0x143249cc50d0662 0x276c40c49d590a2 0x24e428683531792)) (q (w 0x2f3c40349d593aa 0x15ec2bc818f032e 0x18f24edc0b50ffa 0x20641bf8b11898a) (w 0xdfe15e8b7f0b7e 0xf4c0ac89ab0231 0x1bc304854b0e62 0x65c4ed880700ca))) (q (q (w 0x15ec2bc837f031e 0x14344ea87b11272 0x12643f880b50ffa 0x34b21bfc0b50ffa) (w 0x3fc07a82bf1356 0x2d43fe837f01ce 0x1e0c4ea87b11272 0x26408b8c5e86ff)) (q (w 0x29a40a6873093ab 0x26ac4ea80871336 0x7cc699811901ba 0x1fc460c809907da) (w 0xdfc07d8a699872 0xdfe28680b50ffa 0x18242a583bd07c1 0xa740c788070382)))))))))) (w 0x15e414088ef1696 0x201e05a87fd0af6 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,144294180267714720978730915843553859092484),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(22,7674638256168252850309),(24,103366240837765),(26,66800826099900788803485832),(29,1098981675319574661),(66,130305819279501),(76,1925297),(90,15771435095),(92,136904701436071),(93,562996687229427765),(94,981902380739747991),(95,100067639189659),(97,959366236768223379),(109,67103426629303556386209934),(113,8117526774614708363397),(129,1117010915222388856),(132,2251609940426824538008949281472556),(136,138551351550127),(141,12818325564),(155,27112816739),(173,1071984270166646959),(174,1148557009173881015),(175,549493036716564530),(176,8523251546599468294231),(177,131406002446470),(185,4362510377),(186,1315075283132653572),(187,1315079681447600132),(198,810742502202318980),(201,2150190453584585897409895756611588),(207,262460819745340580137078677510),(208,10847144907794660253702),(209,10847144912193109417990),(218,819750800968704134),(219,1035927981531660455),(220,1035923583082487942),(221,1035927981531652230),(233,1035925232752582793),(235,69827377856572),(245,1806001728584532012),(267,76473745438468247414636692),(280,30239925592079),(282,30240126828564),(292,7047444454062500708488),(295,9445786914167115235473),(314,7121298999746791473297),(331,837769598330101906),(341,103366241058964),(346,9003074085040837787852),(348,423386199232012307),(357,104465886920854),(361,1107989974220185750),(366,441397847553171511),(373,609136625549358436973200851078),(374,14966907031),(375,5192923331761572821935160869372066),(376,68727664451629),(377,1053947328648847525),(379,9224227824150620029075),(383,68725651284027),(391,68727664549933),(398,106115422920873),(416,1432213955031851062),(418,106115690905654),(419,38085074311363111413989420),(422,9408893426020367302818),(430,631423777755100320911433457798),(436,628940642424331266672850813070),(444,1108003718115508390),(447,1058445425214472252),(452,57181517570116),(459,80273342496835),(461,67),(464,887298196832829572),(465,896305396087570564),(466,950348591616016516),(467,124804368744580),(472,1459212463857246212),(477,116561924366468),(486,468430991934283783),(487,12027736550504854511622),(490,126458200178887),(491,117661570228358),(492,126457663250566),(493,26643054691),(498,15053020595190753755202),(500,923326993851793540),(503,932334193106534532),(506,986377388634980484),(508,119860593524899),(515,1099005867595538638),(517,137997098647612),(528,8523538511),(531,140754602696880),(532,10810269458237556883522),(533,292766963879641105),(550,9408979019154983493822),(556,981902380739747986),(561,5704802357),(585,1144031961552691253),(594,745555),(595,9076856534643418120324),(620,16913244372),(621,16913244367),(622,6308929601),(646,1058451472528425020),(648,76473782561665268489617573),(650,16039903336),(651,633901773675207343042540773524),(654,129757942939812),(657,172881056005563541084852520398541734068228),(661,1058467971176259752),(668,963883583311110295),(670,99517748904069),(674,1071984270166769830),(676,9408979025203169960124),(694,212945636320753039272520499204),(707,1639378441399271468),(711,138554371571884),(720,13503584176538181550126),(725,131407076245678),(726,139654017433774),(786,15053110685878018891834),(792,1144052860663316666),(795,7859051647112414560389),(800,46733271146546),(803,77682818922115706425475220),(805,2040043),(808,1153060608667254972),(810,56631157776406),(813,3173137252342336774197),(816,69827176546391),(821,1148555905367113890),(822,77682892848727232232439986),(831,1153061708313116862),(832,131401304367238),(842,1751936540138848260),(843,5704925204),(844,1769950938648330244),(845,1787965337157812228),(846,1121526065158439108),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(851,990909030104334484),(855,3252503),(857,139104663568468),(858,3350807),(861,3252517),(862,1319590975911280644),(863,8670938096876007899284),(865,3252519),(867,3350823),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(878,129202415255684),(880,3252549),(881,3318085),(884,3252551),(886,14794766178158820032578),(887,14942340130748496445506),(888,14610298737421724516418),(889,26374619235),(890,16913375373),(891,140204712665261),(892,8633945524590058242210),(894,80273342496875),(895,756685010740740136),(896,954843394345042004),(897,864771401797632064),(898,1134987379439861884),(899,37480722203628425615786028),(903,1143994578694602878),(906,963850593599782998),(907,819735405523927094),(908,1035908187637710950),(909,810728206269186100),(910,8523359645637123842215),(911,1153060604975915181),(916,1121499673590669445),(924,1148554810687496361),(926,99515802632276),(928,1148554809747972277),(930,1121527164670107874),(932,1153061705090981983),(933,8634116662475879710870),(935,4563738641),(936,127005875388591),(938,9408965514402811355326),(940,468430992672546863),(942,130306356584580),(943,103366643851433),(945,8670825499184983687228),(946,68726725238869),(948,69825901289554),(950,633902378470284644474674446456),(956,1040432131183132807),(968,77078356106882334745444512),(978,1491011),(979,864791743903596608),(989,2150098844208105591415721020260358),(999,1117012568181407864),(1001,887309742778802308),(1002,99517749035156),(1003,1116993323036344440),(1005,8560329705973257527462),(1006,8560329705973257527465),(1008,1116972980930379896),(1010,77380587633871627382128813),(1012,1024094),(1027,71028229104382961537949737),(1040,56631157776466),(1041,56630687973455),(1042,1035927977974374454),(1043,69827377741886),(1044,51682885672982),(1045,563009333223923780),(1046,69825297276990),(1047,113260906021007),(1048,1071984270166614182),(1049,69827176489022),(1050,1153061708313116883),(1051,572017629976780822),(1052,51682885394454),(1053,34088551882774),(1054,1148557009912430812),(1055,9445881522748330311893),(1056,631423777755100336306609701014),(1057,9003056067342384013476),(1058,116558367064148),(1059,119859049816219),(1060,134702322122872),(1061,1053948428495978658),(1062,571993285661066193087746924678),(1063,9408979022452780179644),(1064,8670839013837323960414),(1065,1157565308677881920),(1066,1157562001888608320),(1067,311992929939422362203222278210),(1068,1148524018187550862),(1069,1148557007965921461),(1070,66527836299312),(1071,1157494381789249600),(1072,140200014823574),(1073,140200014921878),(1074,968378385771675798),(1075,7084351447509968093238),(1076,572017632124526614),(1077,1148522370866495638),(1078,9445881522748867313852),(1079,572024229194113079),(1080,2435213424755130548228),(1081,1112523260997050516),(1082,3173137230899041058820),(1083,8633945523490613698722),(1084,76473782561643820227100704),(1085,136905774579798),(1086,756686656652083240),(1087,136905640345652),(1088,1116974629257904180),(1089,1143996227424780340),(1090,262470492037476332793191841836),(1091,1098981675319328915),(1092,1098995419684708499),(1093,129207045103637),(1094,855784545856962695),(1095,106115154387079),(1096,7121294492298940244053),(1097,5192923329947815094563755007525026),(1098,105007722922016),(1099,1108020210789826710),(1100,1098981675453816980),(1101,139654017376430),(1102,8523538464),(1103,855784546259771542),(1104,9408893424920318804130),(1105,1148557009912496360),(1106,127554691555464),(1107,8523571262),(1108,116010759012502),(1109,9335052421375286984858),(1110,106112939622536),(1111,1148518522240155798),(1112,8560158541147924643976),(1113,10134519894),(1114,968374537145335958),(1115,14429905059),(1116,1143997327339405366),(1117,6174547985),(1118,8523849781),(1119,9482747967847440818229),(1120,571992890495279136),(1121,770133),(1122,88515048603696),(1123,69827377725500),(1124,5704884256),(1125,9482747966750613733440),(1126,32989040255012),(1127,77078097897519443577815218),(1128,1144036915261587611),(1129,76774685648313290471948430),(1130,35738154827793),(1131,1153058410180567209),(1132,68725651243059),(1133,45633759518740),(1134,69824827506758),(1135,8523538497),(1136,999903580948381729),(1137,743151116342337574),(1138,13221298246),(1139,418867754385711137),(1140,1058464114294644791),(1141,1826941),(1142,35737685065760),(1143,34088551882790),(1144,9445881522749001547998),(1145,1319006),(1146,262468981064678267941168398340),(1147,9445881522749001416894),(1148,1099008067021586501),(1149,1099005867594719301),(1150,262470492258846274375257702404),(1151,76171329700799479589470404),(1152,9298226493818341236872),(1153,9076897086833086128283),(1154,9335106447525834768546),(1155,9002970490152766570589),(1156,5839167508),(1157,13356277864),(1158,67103426624812603088748686),(1159,9408947493956987895987),(1160,105007051849766),(1161,1024032),(1162,67103426624814250410000526),(1163,91812912316438),(1164,76170960756907506736398469),(1165,1121496924677243028),(1166,69824827531334),(1167,1148553160883421371),(1168,9003056067340504768676),(1169,1139538264241840292),(1170,572013783363805225),(1171,118210252169382),(1172,753729),(1173,696385),(1174,81919790981188),(1175,609140252437304072374580330644),(1176,75566866777478066511241399),(1177,1107991623487602838),(1178,631420149206578397316054794390),(1179,69827377856604),(1180,1058403093345460284),(1181,1826908),(1182,1099005867595431973),(1183,73753035303663852841246770),(1184,76473634987712128990462130),(1185,50583374045237),(1186,5704925237),(1187,69822679752751),(1188,35738154770464),(1189,68727664902229),(1190,97311141625888),(1191,140754200477928),(1192,9408965512754617868478),(1193,468410098126209032),(1194,35736879677448),(1195,4697956360),(1196,30240126844950),(1197,571992890495377430),(1198,136903425441876),(1199,1153058410315186357),(1200,50583239548948),(1201,414377898519330836),(1202,108308070047764),(1203,73753035303646265017598037),(1204,129205569839230),(1205,4686022469615054348320),(1206,77077654900915705845399702),(1207,1098981675453816996),(1208,1099005867595505828),(1209,8634116660276118233255),(1210,100616052572296),(1211,4698177577),(1212,32989040254996),(1213,562985691240636436),(1214,8389304352),(1215,3837386668333064380454),(1216,563009333223923732),(1217,8633945525140149616802),(1218,68725651431484),(1219,563000536661000252),(1220,91812912341014),(1221,9003056067342383816868),(1222,1035926876180766772),(1223,696352),(1224,1098977826827509908),(1225,9335178535359059820717),(1226,1139538264241578148),(1227,69825297104947),(1228,46734747738180),(1229,6308929568),(1230,9445881518350417797303),(1231,4827785482278566801817606686490711),(1232,869299194305052817),(1233,16710811732),(1234,7674566190327676371077),(1235,62871669684270893737582734),(1236,7600851279873414643848),(1237,129204764188806),(1238,9445881522749001547966),(1239,5839167541),(1240,68725181423666),(1241,9194766406),(1242,391851654179504150),(1243,1044959372659425413),(1244,623995532318567949249222836372),(1245,69825163092000),(1246,1148555359906676919),(1247,563000534983155732),(1248,83016819294246),(1249,126457663250599),(1250,68723168157716),(1251,87970997764105),(1252,9003002017000365129861),(1253,1144031964371345448),(1254,75566940623001156706558099),(1255,68725181440053),(1256,135252682399922),(1257,8389304385),(1258,1058445429577138325),(1259,1153058410180968631),(1260,136902083248192),(1261,8670438119244057337864),(1262,68725315903541),(1263,35738154696721),(1264,495453140528291910),(1265,8191336257911895883918),(1266,4058752127208035762198),(1267,633896029395861152452834492561),(1268,633901773896676369313228562610),(1269,14647138180723541983236),(1270,633902377769060657947357741201),(1271,1035926878865449012),(1272,68725181661204),(1273,69827176489054),(1274,136904701427878),(1275,631419243840446821342454792354),(1276,103366241173652),(1277,869298644079460476),(1278,140754200461543),(1279,8191336262859966857351),(1280,1107994922022486151),(1281,136901949841586),(1282,468430992404308006),(1283,68723839180832),(1284,4058752127206894788649),(1285,1058464124227739829),(1286,572014334193483838),(1287,69827377872990),(1288,9076870067985174544455),(1289,631425591586668718407416283326),(1290,105011884302430),(1291,57179168382993),(1292,9445602264932722991264),(1293,15053020596840490975298),(1294,9445786914167584997521),(1295,3837386689776091324457),(1296,1139539912569618613),(1297,4990022472863264745527480802885670),(1298,633896029395852146353091379345),(1299,1148524020133937318),(1300,1099002567047020653),(1301,1035944471051493460),(1302,57178832896047),(1303,9076843046387410083975),(1304,69827377815646),(1305,614092617205154558101236809894),(1306,124807187701924),(1307,13221298184),(1308,124806717800596),(1309,8781690634858913120422),(1310,9003029029250066129060),(1311,119859452272786),(1312,1143993478645424169),(1313,56630687973398),(1314,4685941425714160394281),(1315,103366240927877),(1316,8191210148874247389329),(1317,1108016912255041711),(1318,633902378470221580884208165026),(1319,1107986125795221654),(1320,126457663250575),(1321,100615380787239),(1322,572016533284118576),(1323,9408965512753543889007),(1324,12148162693),(1325,999899734335553686),(1326,9445602261084432236694),(1327,77077654900917355112841366),(1328,864788446912512165),(1329,1148524020133961878),(1330,1134986279256465449),(1331,954842291477291049),(1332,8670839008888716705886),(1333,1121500773102297223),(1334,9408970012502665863330),(1335,9335106449725394895010),(1336,140754468823228),(1337,614092617205123017508534550630),(1338,68725181661237),(1339,4362584081),(1340,9076838540037124833391),(1341,106115154362518),(1342,69827377872958),(1343,17114259634),(1344,17114259637),(1345,1130537662727880868),(1346,633902378211967181993612247202),(1347,8523579479),(1348,8191336257911895941255),(1349,959366238378991749),(1350,1139511323186765957),(1351,76473782561597637853052960),(1352,824251100920053800),(1353,824257697989820468),(1354,8121057328),(1355,4362584112),(1356,604181237950323944081414873158),(1357,532369531816794499237045960839),(1358,9076766473646993752159),(1359,8633945523490613641361),(1360,869298093987987519),(1361,9335151509363249086643),(1362,7181500464),(1363,11879170152),(1364,9150454357554480742416),(1365,34088551628819),(1366,1108003718786638002),(1367,118210453495989),(1368,6107603012),(1369,8523571232),(1370,69825095966752),(1371,9335178535351274184721),(1372,140204712845505),(1373,5192928284428571947153069450952824),(1374,5030587284512937039399664571416696),(1375,108313439215748),(1376,3837386691973973729321),(1377,968379483134885942),(1378,1837535725022232626),(1379,1117015317564457080),(1380,981897982156210240),(1381,314468809981077105611274305580),(1382,247725470047715335),(1383,1144034165945630846),(1384,9408979023552426025150),(1385,15905701992),(1386,9445881489759759892640),(1387,876648),(1388,1148557009710989505),(1389,69826236973159),(1390,16912310332),(1391,38085074315869460290191404),(1392,9445602263833278414911),(1393,8389484636),(1394,549493036112371767),(1395,1004420927289540672),(1396,8389361723),(1397,9408965508355497582782),(1398,69827176046639),(1399,100617461989524),(1400,9408979022453853921468),(1401,1153061709319749815),(1402,1139542110049312935),(1403,30239858483222),(1404,247725470584791078),(1405,4686035995259021467703),(1406,68725651152941),(1407,468430992672219143),(1408,468430992672809039),(1409,1139516820879220884),(1410,1135029716073300092),(1411,626468388717372965990725599380),(1412,98531291680774055551631366),(1413,33539064520742),(1414,8523702366),(1415,69825297104955),(1416,68727664713788),(1417,134702322122836),(1418,1004420926618452022),(1419,108312969494662),(1420,3837107435808439205893),(1421,495453140528414807),(1423,105011884277854),(1424,9408947493956987895931),(1425,69826370846779),(1427,68725651497020),(1428,14905446628855839596585),(1429,571992890025566240),(1430,981902380337037398),(1431,9408947493957323702462),(1432,68725584339012),(1433,9076667379610442653865),(1434,1153061708313116865),(1435,131400163344478),(1436,9076798001593164415123),(1437,8389378080),(1438,8389607489),(1439,14942434715137905098818),(1440,14610393321811133169730),(1441,1004420928631717972),(1442,140202162446514),(1443,118208238616712),(1444,77078245480477032680317118),(1445,463904850171043881),(1446,134153036538019),(1447,1130537659036631188),(1448,14462706768234515324934),(1449,9076798001593969074199),(1450,1135007167897313334),(1451,9445687834975312445456),(1452,54432000286740),(1453,42041825443638678169279933591151755396),(1454,609136625549358428175966994566),(1455,1826848),(1456,9408965514403885097150),(1457,77380661420849021262217422),(1458,463906499438460975),(1459,463901001544548359),(1460,100617462030484),(1461,17114259622),(1462,9187586565073144701154),(1463,9408961004756541432034),(1464,563017030878896181),(1465,131407277514886),(1466,100616454529047),(1467,633902378359595182179011248302),(1468,127556503502957),(1469,77078356106882334879662240),(1470,131404995559591),(1471,572008833883758630),(1472,1099002564899086405),(1473,6913015887),(1474,69825901346878),(1475,1076457629264707728),(1476,1044935730206638215),(1477,9113515823514512384134),(1478,21103644601263457986108502108830941228),(1479,55312193634059060834254911),(1480,6752080356857969696855),(1481,103366241132692),(1482,1148553159809392751),(1483,1153058410180968679),(1484,77380587633871627113431205),(1485,69825901289557),(1486,136905037242564),(1487,117110136520837),(1488,1121523314097315975),(1489,131407076384942),(1490,16712057063),(1491,69827176415311),(1492,633902378470266619079974944941),(1493,1148557009912316094),(1494,70729281746455554384216209),(1495,116560313360519),(1496,52232909922324),(1497,9408839397120100843670),(1498,1126036811544150194),(1499,463901001544704022),(1500,1810464),(1501,549493036112338997),(1502,16711999599),(1503,1121523309331857470),(1504,69827377872983),(1505,69824827531329),(1506,103908211408928),(1507,77380661294717441678770326),(1509,103366241099924),(1510,8523538499),(1512,35737685082132),(1513,46733606690866),(1514,46733606707253),(1515,99517144924307),(1516,35738289143849),(1517,60480119382057),(1518,1153061708312993982),(1519,47832447107091),(1520,32038674249289998237212676),(1521,140750441922748),(1522,92918800089233),(1523,1058462473282560124),(1524,571992890830938144),(1525,1121499673456427156),(1526,1076417492459208774),(1527,572025877991792695),(1528,76473561146692638153670788),(1530,8744680027829260558468),(1531,17181909223),(1532,1121516168345706642),(1533,6308945987),(1534,77380661420850670529659086),(1535,81917643235378),(1536,81917978796085),(1537,13503584176538181550119),(1538,69827377815614),(1539,1315079681783144452),(1540,1099005867930976420),(1541,571992890830938160),(1542,1153061706366836926),(1543,60480119382033),(1544,138554371571901),(1545,562985691106394148),(1546,8227716287866394304553),(1547,4362584124),(1548,10805297237),(1549,7932955736241568268438),(1550,12148088979),(1551,35738289086496),(1552,8560329682331811217544),(1553,752158319288533062),(1554,1148524020133838998),(1555,1108001519562055830),(1556,1040432131183288470),(1557,117110136520868),(1559,8523849788),(1560,139654017433777),(1561,8818336396986193051784),(1562,1040435979809603750),(1563,9408911461862038323398),(1564,117110941851817),(1565,2576128490155799620174094440783916),(1566,73753182904654541010337960),(1567,727940178971584252433408524294),(1568,127006882062505),(1569,57180846399558),(1570,563017030610559046),(1571,68725181546556),(1573,12752183462),(1574,927845989125062799),(1575,77078245480481981489201327),(1576,9003029034199143522468),(1577,9003029034197599944837),(1578,14295171158),(1579,563000534513369133),(1580,16040902799),(1581,391858251249369095),(1582,468430992672743462),(1584,82473305383048),(1585,9445881521099197178046),(1586,59930363666502),(1587,16644735063),(1588,1098994319703179412),(1589,631424986976139899957829845014),(1590,12818325552),(1591,1148557009912447198),(1592,6979706919),(1593,9408879915220948369577),(1594,770065),(1595,37480759160173565022142530),(1596,1139538264241643693),(1597,8389378133),(1598,10256777048639016419346),(1599,2576128491667288936085707345477676),(1600,1022438075987951764),(1601,252559716987521837668862312452),(1602,262463237744553761983627837444),(1603,74357719601440899416244374),(1604,1108016365720494249),(1605,163426221028544491710826299398),(1606,9445854496202494558262),(1607,136905774579814),(1608,2150158272886700103058918511525892),(1609,122105418783588137889505312),(1610,8389378113),(1611,4058752127205888016406),(1612,4058752127205888040982),(1613,119989097627488584571437060),(1614,14161494171),(1615,118211661512887),(1616,9371756706103030153236),(1617,105565801316527),(1618,8560329705974398263431),(1619,14610298740171107565634),(1620,68725181481013),(1621,5172633493308538258687149508755618),(1622,9445881512851786096766),(1623,609138438938087858917432672390),(1624,6979690533),(1625,4990062091780815668180820811907206),(1626,1058452027586551894),(1627,9076870068535266394151),(1628,1058452028123439230),(1629,130857387352233),(1630,69827377684542),(1632,117661570228361),(1633,9076870068535266394247),(1634,9003074084491081621668),(1635,623995531359215644281723519140),(1636,32040297801484556246286402),(1637,753681),(1638,3837386668332997222408),(1639,1058445972151377942),(1641,572013783833829438),(1644,2535571103424878000936832075251758),(1646,69825900970025),(1647,463901001746030614),(1648,1058462473282560164),(1649,1472713363241877508),(1651,864788446912544809),(1652,135802303979684),(1653,1652879341253935148),(1654,90713736257586),(1655,572017632124346423),(1656,50583374045252),(1657,15772344404),(1658,103907406004244),(1659,8389378139),(1661,57179772289032),(1662,69826370871355),(1663,549493036112338963),(1664,17613609726801645310645872814238875652),(1665,1139548160517701820),(1666,68726725271643),(1667,68726724976693),(1668,554003234286264358),(1670,14610393324560650289196),(1671,572014334193680422),(1673,60480119250989),(1674,7382827053),(1675,2150165702038351384808285639393324),(1677,2150158270771006118245676664365100),(1678,139103993102500),(1679,630816),(1680,100617462030357),(1681,262474118076930293647676858374),(1682,105007723020320),(1683,57180980633668),(1684,14905541226988472623148),(1685,99515735515187),(1688,8523251546600273920150),(1689,129204764352649),(1690,770113),(1692,14832099415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1afc1bd838314e1 0xa74062816d1a3a 0x209c40a8997053e 0x1ec43b183531032) (w 0x143405a87fd100e 0xdfc3cd87831272 0x40440387b086f7 0x2d43fe878306f6)) (q (w 0xdee1bf879b1272 0x9fc4cb8cb9059d 0x129c01e85208707 0xb2c16781ab0ba2) (w 0x15ee306857b0aee 0x15ea35fcc190fe1 0x126435f457b86a2 0x6ac253807b0232))) (q (q (w 0x15ec1a8860d0596 0xe0c44582a302da 0x196c3d843838c1a 0x2d43fe87d90706) (w 0xdec1bf879b1272 0x404667437b8a1a 0x2d43fe837b01ce 0xdee1bf879b1272)) (q (w 0x282c1bfc4dd0fe1 0xdfe070837e8707 0x1e0c4ed81c3152d 0x1ff41c187b111d2) (w 0x1b443a44a7816a 0x266c1b781cb00d2 0x129c16182bd0512 0x23a43c1837b0fb2)))) (q (q (q (w 0x1ff43cd83830f62 0x2d43fe8cf3016a 0xbe41bf8bca8707 0xdfe3cd838306f6) (w 0x1f141bf830906f5 0x2f9c413896886ff 0xcc41bd82f901c2 0x1ec21c1c37f10a2)) (q (w 0x7244ed85f71132 0x1e0c60c811900ca 0xdec17c82ab02da 0x2d43fe8cf30706) (w 0xe0c534837e8707 0x26ac52386dc86ff 0x1ff41bf80ff01ea 0xdfe1bd82f9016a))) (q (q (w 0x135c18b8d031029 0x15dc1fb83ed0afa 0x1e6c22d838385f2 0x16e21bdc37b06fe) (w 0xdec679437f841e 0x2a6a1bdc0b50ffa 0x3744d58087022a 0x1ff404c83ed03e6)) (q (w 0x1cc44fc828b016a 0xdcc1ba82f904c2 0xa2c1698331029e 0x1e0c05a87fd0c1a) (w 0x1e6c22d8a20810f 0xfb64ed81c883e7 0x7cc40a8311182d 0x1e6c04387b111d2))))) (q (q (q (q (w 0x7ce3e280b50ffa 0x1ff447482f9182d 0x21c3d881f3016a 0x2512043c7c50f36) (w 0x21c0f9cbd30b8a 0x2d465a40878f8a 0x14360a58508894f 0x1ff42bc857d15d5)) (q (w 0x15de1bd84df016a 0x22442bcc1550715 0x2640fc85771032 0x26ac44386dc8133) (w 0x15ee1d7856c8aef 0x118423285c5088e 0x15f626380b50fb2 0x31408c806507d9))) (q (q (w 0x62c2bb80430afa 0x116c2fb8ce102da 0x1ec404c83310a1a 0x20621f6c4c7094e) (w 0xfb4448837d195a 0x2d43fe81f90132 0x21c3c1837b09be 0x7e626f852a8133)) (q (w 0x3441c1c383053d 0x1e6c0fc87b10502 0xdec22d80870132 0x21e05a87fd19e6) (w 0x1f1204cc1750469 0x4620fcc4c71252 0x63c47743ed9a66 0x275402c8140894f)))) (q (q (q (w 0x26ac043837b09be 0xfdc0fe80d7024e 0xfb20fec1f902aa 0x131c04381fd0a1a) (w 0x12540d683d883fb 0x251422083511896 0x2d43fe83f30c1a 0x21c0fc837b09be)) (q (w 0xe0a1bdc1fd0f36 0x1e6c068845b0502 0x223c1bd41fd83fa 0x21c0fc81fd0f62) (w 0x3ec05a87fd19e6 0x20442ad80b50ffa 0x108c2db40878c96 0x7e607586a4816b))) (q (q (w 0x7240e682290345 0x7f614588ae8347 0xe421bdc61f0c75 0xce4331438384a2) (w 0xfce10285b887db 0xfde0e48c070395 0x16e228ac5150cfd 0x2dc43e1452b84ce)) (q (w 0x26b22bbc56f0aea 0x15f630185a506ce 0x171a325c2870da1 0x96c5c645278a4e) (w 0x1afe1318aa48cb7 0x2e1236ec353059d 0x151a398cd0f14a6 0x2c7c16747638366)))))) (q (q (q (q (q (w 0x7fa3c1c5d30c32 0xb441a4834f02ce 0x2c623cdc087059e 0x15cc2e347b18042) (w 0xe6c43847c58aea 0x13406988708fb3 0x1ff619e8b0e8fe3 0x148e140816f0a45)) (q (w 0x18a403c58b0a41 0xb6433248118116 0x8cc2da48158c46 0x1b722dac2550396) (w 0xf1466448198c0e 0x4dc2e34851877e 0x221e30382d490e3 0x21c1a987471141))) (q (q (w 0x96c12a86cc9117 0xe6c05887f09123 0x23a617e83728fe3 0x13449cc0b10fb1) (w 0x1924290496988f6 0x5c411a49978bde 0xffc31f499b81a6 0x27562df86389357)) (q (w 0x276e3d08b030f6d 0x1e343a38b070f91 0x276c40f4a0b810e 0x51c21e868293b7) (w 0xf941ff85b89443 0x181c1a98ad0948f 0x5a40b382cc94a7 0x1a1c4de87a294d3)))) (q (q (q (w 0x2bcc3d14a718c4e 0x2c0e03281ca9537 0x2c1e0b783130549 0x2da551c58b1545) (w 0x3a423f40b781d2 0x65c32e8ac49633 0x19f2562c2c1057e 0xf7a58ec60706a6)) (q (w 0x21c2592c3c700d2 0x2e2a438c6590b26 0x3f43824b7180b2 0x26440b28a5f01e6) (w 0x17dc1458aef0a7a 0x21c3cf87b5103e 0x2e2e2c88bda8a7b 0x28225c6ca810f95))) (q (q (w 0x3a45554bc98b22 0x2f3e13181cc9557 0x1a9401580250391 0x162c0c64be797be) (w 0x301e13185b897e7 0x16442e189110cfd 0x30660cb8a090a62 0x148428e850f0ad5)) (q (w 0xd36043834c985b 0x212a0ffc08703fd 0x21c48c484b810e 0x1d2e043874a9233) (w 0x23fa497c087125d 0x21c4c148ff810e 0x1e4604387909307 0x2282179c08705e5))))) (q (q (q (q (w 0x21c50e48a1810e 0x29be0438a6e943b 0x2a12482c0871209 0x21c5264a85810e) (w 0x297e0438a5e949b 0x25b24f3c08713cd 0x21c008496d810e 0x28960438a248023)) (q (w 0x224a4f6c08713d9 0x21c54f4893810e 0x5e0438016953f 0x93a00dc0870035) (w 0x21c5bd424f810e 0x2eb60438bac96f7 0x21da177c08705dd 0x21c37c4877810e))) (q (q (w 0x31260438caa8df3 0x24d24b9c08712e5 0x2b8c4094087810e 0x317e4c182aa926b) (w 0x16c42d082550b71 0x3ac1e3847e9957 0x32d60788704995b 0x255a572c61f15c9)) (q (w 0x2e343d14cb980d2 0x32fe62c8146971b 0x9441c54ccf8cfe 0x3356008871a99a3) (w 0xb2c1678b71028d 0x2dc614580f906a2 0x1c5a66bc3370da1 0x35c3814cdb944e)))) (q (q (q (w 0x4400d871699c3 0x33ce00d870499cb 0xd3262fc17f18bd 0xe4c1ca8cf98646) (w 0x260c1a6838e9a07 0x340e681826b04e2 0x335600d801719a9 0xe3c1ca82710699)) (q (w 0x11cc22d849e9a17 0xf8268cc60f1a23 0x5943ea4d1d80ce 0xd541c947d582d2) (w 0x540b38cda9a5b 0x336e00c8169001e 0x3e4043c365010d 0x218c2ef867c9a5f))) (q (q (w 0x34ce30380f906ca 0x109c685831f10ed 0x1a1c39f81551a17 0x4400d86fe9a6f) (w 0x34f643b83929a77 0xe32685c6871a15 0x2d3437b8877069a 0x1a1c2f98325063a)) (q (w 0x35060be81e29a7f 0xc7443b4d438df2 0x351e1b381fe9a8b 0x222e303888b0cf9) (w 0x3dc04a80db028d 0x36e2c5886c812b 0x1472439c5c910e5 0x18f42bf85bf19da))))))) (q (q (q (q (q (q (w 0x30fe57f8c3e9a93 0xa726a5c30b0c7d 0x15946044d4d8b7e 0x4400b8cf29813) (w 0xbec18386d099e7 0x35366a6863c85f7 0x353e0b481650561 0x24142ec836711ed)) (q (w 0xd7c6674d518562 0x333e54281ff0c06 0x19fa5e3c367178d 0xd9c6274d5386ce) (w 0x2f1c6674c4f8c06 0x333e0c0896e978f 0x35562fb81811811 0x26326abc0e710c5))) (q (q (w 0x22326acc3bd1882 0x336c5bd488d81fa 0x16ac1f8891496f7 0x342a6aecc591ab7) (w 0x1ae40ba4d5f82aa 0x1e8c68587b49ac3 0x294c3ba4d638e86 0x333a6b2c7870ee6)) (q (w 0xd6c0ff4ccf8bee 0x3104406435b86c2 0x359e5b487b486c3 0x35a627a84fd1591) (w 0x18e0d3809300c5 0x177c0d684fd16ed 0xd9443188611a66 0x6844774b778c0e)))) (q (q (q (w 0x17cc482864e9ad7 0x59c45787429adb 0x263423d48af82d2 0x18e03a80629adf) (w 0x34ea6b8c2931851 0x5c6724d3b802e 0xd261a481fe99cb 0x73e0ea81cf0a3d)) (q (w 0x16da0eac60f093d 0x95c1ba4d738b2e 0x8bc0d04d75866e 0x74a6bbcbdf1556) (w 0xe2c08c81a5035a 0x74e1a880f91896 0x2f8c1ca82711095 0xd261a7834897c7))) (q (q (w 0x1d403d8c1d0e09 0x69c03a81da9af3 0x46403283e29af7 0x32461d78c909afb) (w 0x198a6bfc6c70341 0x1141ef4d818b36 0x32221efc3c708fe 0x32263058c411136)) (q (w 0xe3a6c1c59b0b65 0x246c3b34d8594de 0x24ba6c3c1650e7e 0xbac2a34d8981f2) (w 0x150a6c5c56705d7 0x1a046ad4d8d9136 0x6b42ef82930d06 0x21ac44f81f117ca))))) (q (q (q (q (w 0x34bc44680f91896 0x1e743d0860106ca 0x361c26f84e71a42 0x226a340cd19018a) (w 0x356446e4d5b8496 0x1372690c4431a42 0x69462f46818d02 0x1f1c5318a270fae)) (q (w 0x298e14580c5103a 0x297e3e587a714bd 0x5fc52f8b331305 0x17b448d82af1322) (w 0x3141458a630c02 0x1b7607c86dc9237 0x1a2436e85d111ad 0x1e743d0878d0c02))) (q (q (w 0x361c3408d211236 0x295a340cd19018a 0x356c3ee46dd89be 0x178c16585671062) (w 0x242246bc60105a2 0x159c5cb46818d02 0x295e5de87969237 0x297e07880f70fc1)) (q (w 0x1f3a531c0750fc1 0x13d40934b3389ea 0x317e6bf8a1a977b 0x7fa690ca431011) (w 0x24143af8a35132a 0x1d7e0ef81e30476 0x1c5a6a8cd510555 0x131457d4d5981e2)))) (q (q (q (w 0x159c2d28b6e95f7 0xf941e686a49ab7 0x1d438248239046 0x10442c74d7f80f6) (w 0x363e28f851b1b0f 0x146c6c3c2211b0d 0x17b45e58a390a3e 0x146a6c8c1810ad2)) (q (w 0x31434b4d938eba 0x34442218d911b2b 0x365e34d8ca69b23 0x2a1a6a8cd4f1aa1) (w 0x191428d4d99898e 0x1d7a6cdc2ab1472 0x2fc23afc181114a 0x1d7c03d8075074e))) (q (q (w 0x116c2b48181183a 0x2fc66c88d110bda 0x1d72688c2030b65 0xf628f851b007a) (w 0x241457a824103b9 0x1d7651c82ab0e8a 0xaac146817903fd 0x66c2974d91855e)) (q (w 0x160466c4d9d8b2e 0x367e2628cf099b3 0x140a6d0c4431485 0x3a4075869b194e) (w 0x368626287971b42 0x2e945ce859115a5 0xeac1d78da11b47 0x1e2c3d28d9f0752)))))) (q (q (q (q (q (w 0x2fc43ce879f0d02 0xd643aa4d9f9a32 0x33bc3c64da189be 0x2e9448d85910d16) (w 0x17a43c5891d131a 0x1e842738d190f3a 0x228e2f488a299df 0x34643ce856919de)) (q (w 0x1a065f88d9f0d02 0x1a0a5f8cc711905 0xeec47f4c838b52 0x1c7638e854299df) (w 0x2cca6cfc28d03fd 0x12b426b4b3389fa 0x2f2c51a803c9b4b 0x33a60c08ce89b4f))) (q (q (w 0x19341c7858b1095 0x32d607b8cb48c9b 0x235a6d4c5910a89 0xea45bc4dab835a) (w 0x243e62c890e96f3 0x1a0a6d6c5a307ad 0xb2a6d7c14718b2 0x36c60d68cbb0ce2)) (q (w 0x362a487c90f028d 0x3dc6ac4db3835a 0xb2c33888309ab3 0x30a62b381ad1852) (w 0x2406208807b1201 0x77c6dac23b0375 0x26bc3404db783c6 0x36ee2c88cba9b73)))) (q (q (q (w 0x12fe26784bf1109 0x2b7a550c2f91541 0x2dda6dec2c1045e 0x36ca043c08703da) (w 0x246a5bbc1070c02 0xd945014db38bd6 0x253e2b4894e9b7f 0x370661f86c3194d)) (q (w 0x2c744ce81a51745 0x26762e885cb144e 0x267258ec5fd1b15 0x26764eb85d118e6) (w 0xb2a5d1c3bd1b51 0x31ce65d8c890496 0x18844f94d8b835a 0x9b40ff4da989d6))) (q (q (w 0xcdc642426d84e6 0xccc66b4dc38666 0x37162d188f099af 0xc9c18f884b1a79) (w 0x11ea69ec15517c6 0x3dc3814dc7809a 0x226c5d24dc981e2 0x21e07c80869b97)) (q (w 0xf5a291c1710a45 0x10f41b44dcd80b6 0x27d21b4c5a70872 0x91c125824d11a6) (w 0x39c3984dcf8b5a 0x158c3e04dd188fa 0xd325cdc6171736 0x375633e8dd38dee))))) (q (q (q (q (w 0x2ff26ebc06f12ad 0x376626b83f1095a 0x189c2f48549109e 0x19ec21c88f69bb7) (w 0x177c5cc4ddd8c4e 0x212a5ccc2ab17d6 0x377e1c783950e3e 0x2e62326c1150c99)) (q (w 0x1da43cb4b998bd2 0x110c2b18b991bc3 0x1e826f1c5e90c2e 0x17a430b8de31732) (w 0x1e842b18de09733 0x185c5cc8de3864a 0x1e2a5ccc5e90886 0x1dc43d08797124a))) (q (q (w 0x18042fe88731bcb 0xc946f24de79732 0x17f43008de71bcb 0xa344f44b999732) (w 0x2d3438f81ff0c56 0x37866f087a093d3 0xe5411e856313d2 0x17a430b8443071e)) (q (w 0x110c30b81151bc6 0x2d3432649e98bd2 0x174c2f484431bc2 0x3794326c9e90bfa) (w 0x2e644f485fd0c02 0x376a4f4c9af1b72 0x2e6622d88a30ac6 0x368433d85a51add)))) (q (q (q (w 0xc9439f8a6f069a 0x189c2fd8b99064e 0x27a64d7844313d2 0x193a5cdc5e91735) (w 0x189c2f485491bb2 0x2f2433d45498ac6 0x1e8c1b383c50c4e 0x1f042a48905149a)) (q (w 0x185c5cd87cb0ac6 0x1d1c3ba85e908b6 0x1f0452287a28a93 0x17ec2fe86010f96) (w 0x27a43ba878d0a92 0x373a2a4cdb9135e 0x58c5ae467b86d2 0x27a64d7878c82c7))) (q (q (w 0x366a522c5490d16 0x19ec0878dc90316 0x214c34585e908e6 0x19ee5d285630c66) (w 0x226c4978ba119c1 0xa2c52c8a4b0f4e 0x23cc33d4a4d8e8e 0x214c2f48ba5149a)) (q (w 0x18cc42a84e70d16 0x19ec3b487c08cf7 0x21543458443148a 0x152430886330a92) (w 0x19ee193874a8a93 0x28941c9831f153d 0x36120abc35102ae 0xe64648485594d2)))))))) (q (q (q (q (q (q (q (w 0x289612382ca91e7 0x2a12522cb070f75 0x23dc1b3890501b6 0x1e641928b9881b7) (w 0x250e40b84c71286 0x185c2b187691009 0x1f0c34585e90886 0x91c2d548058a92)) (q (w 0x1a2c4028942949b 0x2faa402c5490f86 0xc942fd85d90c9a 0x18043d78bbb0f32) (w 0x1a2c22185750ae6 0x15262a487c3100a 0x15342f4868b0c2d 0xf43ae464d8a92))) (q (q (w 0x1dd43e081810a1e 0x15342f4855f0aa2 0x152422d89e90e8e 0x34f43bf464d8c9a) (w 0x1a2c2fe875b0abe 0x1d7632685490aa2 0x17f43e085510a91 0x377a2a4c64d0eba)) (q (w 0x1e740aa83250ece 0x193668c8549135e 0x217a3aec0f914b9 0x18cc68c864d1b32) (w 0x14645f9851e8c9b 0x1742a348058bde 0x229443b81e09287 0x27a62ae8788914b)))) (q (q (q (w 0x374c53785a50899 0x29762d28542889b 0x1d72534c55d0ee1 0x3444bc475d82aa) (w 0x2e666c68546950b 0x369a5cdc58910d9 0x25cc52e4bbb8302 0x1f1a4b9c60303fe)) (q (w 0x15262a4864d1a32 0x146a326c60b190d 0x2e8a52ecc3d0436 0xd7c6a34ba3831e) (w 0x2fce0a783769793 0x1d2a643c5ab1359 0x13d469d4c9186b6 0x29562a98a5499c3))) (q (q (w 0x1eb26a3c5230539 0x35be2c88593174a 0x157c6c2cb8b1749 0x36661988b4a9b1b) (w 0x321a6cdc2831109 0x15fc6034c879bba 0x36e62af85b69b4f 0x95c17d4dcf84c6)) (q (w 0x376e2c885b69bb3 0x4226efc5a502b5 0x32fc4de41098b2a 0xa7265fc36501f2) (w 0x12cc22c4de182de 0x1a40e540c18182 0x24c1268cae8967 0xe455f4097812e))))) (q (q (q (q (w 0x21620c8084957f 0x296220cc4f11765 0x3e46ac4a598516 0x1afe2ae86be9767) (w 0x333247ac39d11e9 0x181c6244caf8aae 0x2de14480b69893 0x26725bdc2b716f5)) (q (w 0x2d346c8499d8d12 0x24be6a7892e999b 0x214246cc4d111b1 0x4c04a439f873e) (w 0x21460aa8be2812b 0x33621b4c5a306d1 0x17dc5dd4be38ade 0x4262b881089777))) (q (q (w 0x25fa04bc245012d 0x177c3c1497f8336 0x160028d768f07 0x2da1ccc399148d) (w 0xc5c65440b78896 0xe7e2b9839e948f 0x2dc204ac3f10129 0x5540e9457382aa)) (q (w 0xe66552839883a7 0x280a2a4c92b0a91 0x177c16a4aa58516 0x180c6e245d38ba6) (w 0x336667585a096e3 0x2fa2675c8f312ed 0x17cc06d4be9829e 0x320a06dc6850bf6)))) (q (q (q (w 0x2812641c4fd06ce 0x168c5b74d5989be 0x33525b7c50f0ac6 0x5442834d7789fa) (w 0x97c12b86d29b23 0x378e4828ccc9b8b 0x155e3c485571019 0x23745bf8ba30ccd)) (q (w 0x178c16748dd89ce 0x49425a4ba38baa 0x379e07c8ba29bcb 0x22e615b8a8d1171) (w 0x25ca546c5f31bc5 0x228461a85e30522 0x92c6444973835a 0x378e2a787969913))) (q (q (w 0x37a626984d51a75 0x2e5a6edc55f1bb5 0x37726f5c7bd0d16 0x11344274ded86a6) (w 0xe4413788929bdf 0x189c3f2883e9127 0x59c16847e58be2 0x6c40ff4df182d2)) (q (w 0x2cae1298b2a9be7 0x37661b98dd906e9 0x37c46484df59a52 0x23c0a34c918c16) (w 0x51c21680aa9bef 0xecc2904df9811e 0x235a6fdc5f10b12 0x1f3a46bc1ad1852)))))) (q (q (q (q (q (w 0x7fa6fec4d309aa 0x143c6624dff847a 0x3806345891a998b 0x20fa701c25f1a51) (w 0x60c4db4e058b12 0xe8c3ee4e078a1e 0x5ec6104e09874e 0x32266448cba9843)) (q (w 0x382e17e830d0da1 0x380e1b98e0306ed 0x13ac22486210955 0xc0418986d08957) (w 0x380c0f282fa9c1b 0xa0c14f42fb9bea 0x152c2f18c349beb 0x20b41de85910662))) (q (q (w 0x182c23e848110d2 0x1644508847a9c07 0x3772508c667105a 0x80c1bb4e0f86b2) (w 0x8e2708c307054a 0x20b446e4e1398e2 0x13c24048dd89ce 0x16c2027c0eb0582)) (q (w 0x2cdc4cf4e158ab6 0x2c7c2ed85df0c32 0x6c1d045db8c32 0xee41d983f9002e) (w 0x2c7e02f82ca933f 0x1a2edc1b10bb5 0x235c4eb400782de 0xcc45e248d78ace)))) (q (q (q (w 0x1e94140800693af 0xcc0524007856e 0x161468640a58072 0x1bc444885b90b6e) (w 0xae622582b88b0b 0x2cde19f819111dd 0x1c82686c4cb1109 0x35c270bc26304ce)) (q (w 0x1ec5314d7181e6 0x33d667a838e94c7 0xae4562822f0da5 0x112c0748bdf1556) (w 0x25e410582810a46 0x3ac5664ac5846a 0x2b161408ac5159b 0x65423b86a110e1))) (q (q (w 0x2c8c40a82bf1556 0x5c4562833d1616 0x1d2a23bc281046a 0x33435043498692) (w 0x2b3440ace0d018e 0x2b163038dec90e3 0x13f45998dfd1c09 0x38163a48a049bdb)) (q (w 0x51a70cc31315bd 0x2346fc813f11a2 0x386e22885e691a3 0x38760b4816b07f2) (w 0x387e313836705dd 0x8d248bc9170a8d 0x21c61408b3710e2 0x2f72710c0e1055d))))) (q (q (q (q (w 0xc947104e238b22 0x33a61928ce89c4b 0xe92581c2511605 0x15443bf4e2787f2) (w 0xf9c1dd4e298abe 0x16c0a34805900a 0x208415d882c9c57 0x140a716ca050caa)) (q (w 0x38c62838e2f8262 0xe6c4384e3392f2 0x324e7058c9290e3 0x324c19b825306e9) (w 0x23a619a88e884a7 0x2b3415c833d1a8d 0x2c3c2914c938502 0xae4649829d159a))) (q (q (w 0x269a587cb0d0502 0x354a054c0a9043e 0x16a45ee4c9389be 0x2444d3435786ae) (w 0x272c2814091953e 0x1dd46f48a6f06ae 0x2f7625b84730e76 0x29bc1a685a90cfd)) (q (w 0x2445374d47864e 0x354a048c327063e 0x2b522d4c5a91ad2 0x5644494ad58296) (w 0xd640aa83909127 0x31c6888c8a8723 0x25e41e68591053a 0x137c6b2867f0502)))) (q (q (q (w 0x2f7441f857f0a0e 0x11343b8877f0a9e 0x1dd43c483251ba6 0xbe431987770e76) (w 0x354e12884269a23 0x1f0c19582d71109 0x1e8c6b4888a8657 0x96c59a832a9acb)) (q (w 0x16e42658591045a 0x1e942ae85090b62 0x138427286271116 0x11e464b432b89be) (w 0x1f042c881971412 0x2a6c0ff857d1926 0xcac19283210e8e 0x15743f2883f0afe))) (q (q (w 0x347c1f2432189be 0x2b3406680c70d4a 0x1f9c40b828112f2 0xcac3ae87b68657) (w 0x1dbc1928a6f0f42 0x139417c83210f96 0x276a190c50709c2 0x3442195c7cb1106)) (q (w 0x351c67243218642 0x15f654d8a530e86 0xc9439f8d4719a9 0x2b242d489049117) (w 0xc824edc7470f1a 0x10fc05443219772 0x2f7441f858906ae 0x5343908a9f011a))))))) (q (q (q (q (q (q (w 0x1dd43c4831f14de 0xd5e190814b0e76 0x19fa54dce2f12f1 0x164411685a11b32) (w 0x139438885b10b72 0x31c54d86a109be 0x5c456689790736 0xbe42ae8281053a)) (q (w 0x1eea54dc83f0afe 0x8b42e288391b8e 0x16e414f8b070ae2 0x1eee5fd81310b62) (w 0xbe441f857f0a06 0x137c1a2851497bb 0x359441f857f17ba 0x1f94313855d1536))) (q (q (w 0x10fa54dc83f0b12 0x2a7c04689a7181a 0x1cfc3918dd314de 0x16243f2831f064a) (w 0x387c28a47e5907e 0x5343f287471ad2 0x20fc2bf85891536 0x14562ae814b0be2)) (q (w 0x1cdc54f884b0725 0x1dbc18f8327029a 0x14560a585150f96 0x267c00d83a7132d) (w 0x135426980170022 0xd6404781448fcb 0x3c00a8127003a 0x140c26f8d470032)))) (q (q (q (w 0xa740a6816d0fca 0x12dc0a582f90502 0x15f200ec31f09a6 0x135426984b71276) (w 0x85413c401d803a 0x2d2c30187c08fcb 0x3034217833111e2 0x23c2be87e50152)) (q (w 0x2b240a687271ad2 0x52c14c801d1946 0x222a00ec4d509a6 0x744ed83251aee) (w 0x278a00ec4d509a6 0x2340488355085a 0xc7c537814d0e6e 0x743e5876f159e))) (q (q (w 0x52c28a84d309aa 0x16ca00ec3570642 0x142456a82511c46 0x3774301877f0a9e) (w 0x213c2bf84b71bd2 0x1dd43c48dd310da 0xe42048c5f10e76 0x19fc2c885b304a2)) (q (w 0x12dc49d40a986b2 0x21b42bf80a90643 0x2a62f886270c9e 0x23c4d3835f1819) (w 0x16a4393827903fe 0x2a43a38ac9029a 0x244284814b0aba 0x12dc43685890b16))))) (q (q (q (q (w 0x17c4313864f09a6 0x29042dc40a9803a 0x15fc2c5884b1126 0x17c45dc876f0ca2) (w 0x2463e5809113d2 0x1dbc0a68a1d0e6d 0x7405487cb0122 0x2461378d2c803b)) (q (w 0x22740a5814d0e42 0x2a639d877514de 0x58213cc1590725 0x16fc5d343578362) (w 0x12f4583829f0e0e 0x139c26581310f76 0x18cc543835f979a 0x3e453d439185f2))) (q (q (w 0x15f62ae83908a2b 0x53453780910e45 0xc94054857d0e7e 0x24600e889d0296) (w 0x15f64f985bd1ba1 0x2a42ae83911139 0x175c2a54391803a 0xea45f38471031e)) (q (w 0x1a6c287806d07c6 0xf141e385910f82 0x31dc37883e5077a 0x132c25e84211532) (w 0x1f0c3dc8503096e 0x16a627382b901c2 0xa2c1e287510f81 0x16a425b87a31532)))) (q (q (q (w 0x1e3448280e1150e 0x139c2f886330722 0x2a4048855d0e8e 0x16f44104091803a) (w 0x21c21c8c9f30153 0x2f3458784770536 0x7214dc4e7161a 0x212c1c14477913a)) (q (w 0x19442bf858b0b72 0x1cec2ad8a87096e 0x94457047518296 0x15fc30c85b90cca) (w 0x2a1c25b86510c9e 0x17c43a8855d09ce 0x11dc048801d0296 0x1d465a6873e88ef))) (q (q (w 0x1e8c14d85a90f19 0x27cc0ff87c10bb6 0x193c2c586190c56 0x139c2f886330ca2) (w 0x1dd469c855d0e8e 0x7600e809108ee 0x12dc2a78ad3107d 0x180c2c885090efe)) (q (w 0x141c26f867d0cfe 0x1e2431383730662 0x252444e82f9003a 0x740a782f9003a) (w 0xa6e25b89288123 0x17c43c486270c9e 0x16cc3a4850488ef 0x21b4327857f096e)))))) (q (q (q (q (q (w 0x17c428b45a98c4e 0x5cc3d088831772 0x98c19885a90a92 0x53c13183750be2) (w 0x156c048801d08ee 0x11c200ec01d11be 0x164c64c409181c2 0x145e0708d8888ef)) (q (w 0xd5e1be835714dd 0xddc1b9825f19ad 0x382c12b88788b53 0x176e37785a905f2) (w 0x141c68f84e509c2 0x17c40a787810eee 0xb3c1488bac8c9f 0xd5e305835106ae))) (q (q (w 0x1d2639187970f16 0x4623dcc1f11759 0xae40fc47bb80e6 0x20e402741f997f6) (w 0xae45fd86a503f2 0x1f96265850283f3 0xdda436cb0d102d 0x141a12cc30d04b2)) (q (w 0x1dd423986871396 0x1b41d84871803a 0x1c1a445c95707ba 0xf1465585a103ca) (w 0x1b3c36f870b1116 0x79663b85710d96 0x1384319854909ce 0x224e28384e50736)))) (q (q (q (w 0x265e3e18687102d 0x21c20f2c39b03c9 0x21c62ad8d1f1126 0xc94710828d1759) (w 0xa7c449c3310ee2 0x1cec2f885c5105a 0x224c5bf49a78eea 0x1e2439d85f11c66)) (q (w 0x743ba86871396 0x21c40a6872108e6 0x224c1ab87729127 0x11f41e380e70342) (w 0x166c36289a708f6 0x4c463b86ef0e42 0x1f9425e814d026a 0x1cec1cd88710c66))) (q (q (w 0x1dfc54384210f02 0x1a1c4e587890722 0xd5e239801d0eea 0x1ee61a887b90e95) (w 0x2a642e2829f1105 0x4c40f283bf08f6 0x12dc3f284bd026a 0x17c42a486330a06)) (q (w 0x68c12d8c3a9127 0x1b41f1802b039a 0xe44225882d0d4a 0x68e37786c507ca) (w 0x2f9c0e682bb0cb5 0x7e403683e30056 0x10840d1847d07ca 0xaee09a835e83f3))))) (q (q (q (q (w 0x3841afc73f0e91 0xf8c03282bb0232 0x7e407680030762 0xf1c0d1847d01ce) (w 0x1bb436f86b11116 0x1f940a684bd0d96 0xe6c0a585490c66 0x1084281868710da)) (q (w 0x5b461640038722 0x16e40e683a90afe 0x68e132806f142e 0xd5c43880031125) (w 0x32aa001c01d0d0e 0x16e438581c30a62 0x1b403483ff0d32 0x112c23a895707ba))) (q (q (w 0x7e627284e70b82 0x152c3d085d91c49 0x47405b818f018e 0x1c4c364869917ce) (w 0x16d412d85910e16 0xeb42dc85b11956 0xe6c2f883e307fe 0x386414e40b7901a)) (q (w 0xafc16081910382 0xcc45d6411d8502 0x388413f828d057e 0x2dc08e87a1064a) (w 0x1ee205bc76f0be2 0x1edc1a280f90cf6 0xef41e3850f016e 0x1dbc521847f101a)))) (q (q (q (w 0xa7406a8138816f 0xa1c58582bd05c2 0x1a5434d86ab1122 0x3562dc839b01d2) (w 0x24e43ec80b30541 0x7140e180d50656 0x1a420083ff0b72 0x11e44ab83dd00da)) (q (w 0x13840f281f9016e 0x18cc2a484e709ca 0x265c0d187370736 0x1a1c00184e70a02) (w 0x21c400e860f0be2 0x1a5436f400386ae 0x112c03680690167 0xefc23d89571116))) (q (q (w 0x140c3f284bd03ca 0x152431986910cae 0xd5c1cd801d0c1e 0x71406a40b78006) (w 0x10041ff81970b72 0xf743d1806d00d2 0xf145218cbf12ae 0xaee3e587c30a4a)) (q (w 0x152c538818f17cd 0x16c465585910e26 0x7fa170c60307fe 0x15fc2c585b1172a) (w 0xcae3138c4f0c06 0x2b2404a85a31965 0x1e34482865309a6 0x1d1c2f882b7023a))))))))) (q (q (q (q (q (q (q (q (w 0x189c62786030f86 0x87c0ff411d8f96 0x134c09280ad0ca6 0x16dc564843f04a2) (w 0xd942c885a30286 0x4743d18a7101f2 0xf1c17083e300ca 0x1c9c1fd83bd08f2)) (q (w 0x143c2f8860f0346 0xaec3e0832b189e 0x794313839b03f2 0xd5c272850109c2) (w 0x139c3e585490296 0x137c438801d0c66 0x4760018747016e 0x5b40e180d514e1))) (q (q (w 0x146429085b90a6a 0xea420083ff05c2 0xf7423f806d00d2 0x143c195811d12ae) (w 0x52c2f882bb0f82 0x140426f87c30e8e 0x7e400187cb0c4e 0x152427284e103ca)) (q (w 0x21c400e863309ce 0x156c1cd8357016e 0x26f432787728007 0xc3198c770b22) (w 0x18cc0f286270736 0x139c26f8d1f0a92 0x1a4428384e109ca 0xc1b5801d0c1e)))) (q (q (q (w 0x138425e8504803b 0xc0a7801c816f 0x4d447340038ab6 0x3562838503003b) (w 0x3b208ec0df0e35 0x20e4358847b009a 0xa7c37685c5050a 0x1f9409a8131097a)) (q (w 0x3845f240ed8736 0x70e3c687271b92 0x1e8444188b917c9 0x382a0f2c7b70e6e) (w 0x87e37785a91aea 0x350c0f081a914dd 0xe443cb8565050b 0x34dc13b807d0f42))) (q (q (w 0x30e406a873f0e46 0xaee283814d0006 0xee454585e501c5 0x140c3c681c3096e) (w 0x53c0a682bb01aa 0x3b20e1c0030a0e 0x11ec1df8c770ae2 0x1f941cd829f0b8a)) (q (w 0x140c25e81350262 0x3e41c8835e81db 0x1cfc3c581e51a7a 0xc2a48c391a6e) (w 0x1e340708b6883cb 0x53407681e50f46 0xc3198507029e 0xd843db40ed8386))))) (q (q (q (q (w 0x1f413b82848387 0x3a464d41e58aca 0x30e469b87a0850b 0xb8668f85da8577) (w 0xf841ee80250761 0xf1460182c086af 0x1c2c63b835708f2 0x139c65386cf0dc2)) (q (w 0x15c41afc4e109ca 0x18cc28484cb18ee 0x1384272839b0a92 0x18a1b0c0ed0502) (w 0xee41d083d51b92 0x17643238c4f1906 0x189c1588d51151a 0x1f2c0c080e1183a))) (q (q (w 0x18e2f8878d0e8e 0x2b5c313839b05c1 0xd8415d80630be2 0x138423984df09ce) (w 0xf5600180ed09ca 0x60415885df05c1 0xf5440b87a11106 0x11cc1b082bb00c6)) (q (w 0xe6c00185f10a92 0x138427284e709be 0x1b8465342e181da 0xf561fe836186ae) (w 0x132c63b440187ba 0x150429ac5910a12 0x1eb428785650c06 0x26f22d4c39b0c66)))) (q (q (q (w 0xef41e285a90a6a 0x18cc2848ad70802 0x1384272839b0a92 0xb8407684df0c4e) (w 0x100428445358006 0xef41e281c28803 0xe6c2a484008387 0x14d427381c3102e)) (q (w 0xb86076800305c2 0x14d63e0875b1abd 0x1aa434c844b1631 0x16e404e85a980e2) (w 0x9456b835f07fe 0xf141e683dd07c2 0xc0de85490c66 0xa0407682e10736))) (q (q (w 0xef423c89168b6b 0x14640b2832a8bb7 0x176c1ee83a91812 0x14d428785650c06) (w 0x137c00185f10b6a 0xb840a7828101da 0xf8401285a88657 0xe6c1e283cd07ba)) (q (w 0xaec0a780628a6b 0x137c00184730656 0x18e07682e109ce 0x2a52195c0c712f1) (w 0xf741f0809d07fe 0x1cda2d4c3c50a6a 0x16a440681e5029a 0x152431987cb06be)))))) (q (q (q (q (q (w 0xb841cd8003037a 0x139c031876f102e 0xb840a7828101da 0xaec0a787ca83cb) (w 0x139c001806303ca 0x36c2031c2e101da 0x358c65f8af301f2 0x3b426f80030c66)) (q (w 0x189c03182e10296 0x73a0f2c2e1029e 0xf746f3838b0752 0x70c1a28a7b14de) (w 0x296c3b785f10f96 0x7943db84df01f2 0xc03180ed09ce 0xb840a782e10296))) (q (q (w 0x18e68f821e8007 0x14ca076cd9b053d 0x156c00141c3877a 0x73e2aa87c08007) (w 0x312a0f2c5551019 0x268215dc533031e 0x191452e42e184ee 0x62c1dc852086bf)) (q (w 0x16d634f86d48b53 0x176e3c483390ee5 0x14fc323c4350b55 0x17742e98495048e) (w 0x193e303867d0cfe 0x323232dc55b15ad 0x6b42b38c29112e 0xb2c3388b968cf7)))) (q (q (q (w 0x1fea34ac8310ba2 0x196c40746ab8936 0x10dc48a465b8d56 0x236c23046ab87e2) (w 0x1b561318bf28d8b 0x23bc385c1911a01 0x1bc23a4c61f0e27 0x1f661cd869b0982)) (q (w 0x150c2a080610369 0x6d61218a1880c3 0x1f963de80030f7d 0x20b60b4816b0bcd) (w 0x20e63c985490f29 0x21b63ff85490d65 0x21c600185490e01 0x222e1de85911465))) (q (q (w 0x143c2a581671be5 0x224e45b87569123 0x225e188831915bd 0x22de27485990ccd) (w 0x30da1c4c5510711 0x322a45cc5a307a2 0x189c34848db8b06 0x2192328c6510ca6)) (q (w 0xc7c17b486586a2 0x7dc13d42f78c56 0xc546f0431f83e2 0x239e0a68b3a8c57) (w 0x3c406181210659 0x31fc09682e48187 0x15243d44121904e 0x34643df412d8f56))))) (q (q (q (q (w 0x1b4c3848586922f 0x1c26342891a8b0f 0xe4249cc28b1b7d 0xcc4669439189ce) (w 0x139c14587ed1406 0x24e649c89a30fee 0xb4449781b30e79 0x17b449c828b01f2)) (q (w 0x1a2c0ab49398c02 0x5340a7872b0f7a 0x158c28f41578ea6 0x44c6108700932f) (w 0x235c6b8897301fa 0x1fdc3a985670bd6 0x185c6c288ca934f 0x269c3bd855f0c02))) (q (q (w 0x37aa4d3c5630bd6 0x92c32649cb8bd2 0x276e0f681b10e96 0x269c49c88bd0f25) (w 0xc240ab8948942f 0x1fd44e589390f26 0x195c6d5877b142e 0x55e2b180f9134e)) (q (w 0x24e63a285911781 0x1fda4d3c1530159 0x18745f149cb917a 0x1334574863d142f) (w 0x285e30f8a169433 0x1a0a50ec1530e55 0x98c6dc85911ab2 0x28ce2a883910fee)))) (q (q (q (w 0x1ec0bd892103c5 0x34bc0d586150e02 0xa4c519877b010e 0xd942ef85d10bc6) (w 0x18043a9818f1b7e 0x1fb44d183910fee 0xe443fb886102ae 0x21e0ab87ed1346)) (q (w 0x1d545b084391499 0xd4c40c82cb0bbe 0xe443fb80870f7a 0x3e40ab87ed1346) (w 0x2e2403d8e08810f 0x55e6b881ad03be 0x3352490cd4503b5 0x20e227bc4f709e2))) (q (q (w 0x28ea519c7950006 0x331a51dc16b02ce 0x5940b481ef0bda 0x1f413e4a4183f6) (w 0x540f781dd1b6e 0x15a40fa816702ca 0x363a52ec52504fb 0x7bc31985eb0ac6)) (q (w 0x27d2538c16b02ca 0x2a2e0fa81671b96 0x1c5c3008bb31be1 0x2a3600a800f0032) (w 0xac452085490e79 0x59400a81690bda 0x2972520c49b0eae 0x29763b38a8d056e))))))) (q (q (q (q (q (q (w 0xce452e8b4b0dfd 0x290438d8703151a 0x1d9c00c800f002a 0x29045a5871a94bb) (w 0x5400780190ece 0x17ec3428c869483 0xf147028532951b 0x208c26486389533)) (q (w 0x2554270806d17c6 0x16542dd85c11042 0xf145ef85330a62 0xcdc1998a8d0ed6) (w 0x65c2a98a410662 0x14943b0874d03ea 0x2974387849b0eae 0x3c00c87030ece))) (q (q (w 0x9f439d4823802a 0x1d9c29282b71046 0x9f46df871684fb 0x1d9c0b48a5d0e1e) (w 0x9f600c800f002a 0x1524411c49d0e01 0x9f43ad8a710ed6 0x643b3849b0eae)) (q (w 0x20b213ec015001e 0xf72520c44f0be2 0x29760b285b116f2 0x150c2c88547077a) (w 0x156c0b3816b0c12 0x541754a718eb6 0x2372175c16b02ce 0x182c3b787170672)))) (q (q (q (w 0x29c43ab82eb0c06 0x54007875b0e06 0x32f43b542eb8032 0x54007801910e2) (w 0xaf41148be294e3 0xcc41b889bd0e2e 0x16fc30c861d0d06 0x1d3417f863d0c7e)) (q (w 0x1c3c30188710ed6 0x1d6c00780150032 0x1124251847a85ff 0x11262b2873a86e3) (w 0x1d843a686ef1652 0x1b8468c83569537 0xdc43a68c430de2 0x1c3c301854b077a))) (q (q (w 0x15340b3816b0eb6 0x1d840078019002a 0x180c2a5843305fe 0x1d6c0b581670e1e) (w 0x54438876b0622 0xbfe20d800f0032 0xce438b8bb31a61 0x5a417f8a710662)) (q (w 0x1c0c175875b02ce 0xbfe00a800f0032 0x100c54d82870241 0x13ac1b989470412) (w 0xce4605863b09da 0x1c5c30d88c710de 0x152c301860b0ede 0x1dac18882ff07ae))))) (q (q (q (q (w 0x5ac0b3875710e2 0x1d6c38187610e9a 0xbac00c8015001e 0xbfe24c87008243) (w 0xdc600a8019001e 0x1d42275c6271481 0x186431e82f90616 0x1a4c33c44ed8b96)) (q (w 0x1c3c30784c509da 0x1d6c30483710e06 0x6400a800f0242 0x48438784fb0c66) (w 0x13b600c8015001e 0x17bc2908da70dfd 0x19e61ee83a90aca 0x5ac0b284ed0ed6))) (q (q (w 0x1d6c51d83bd0e06 0x6400a82eb0a9a 0x19e2276c121001e 0x59400a800f0032) (w 0xef43b5854d02d6 0x21be30d8b3c8cf3 0x28ec38184ed0cf2 0x3c17581210eb6)) (q (w 0x1122090c019002a 0x1d6c2c8854d17b6 0x64381812105d6 0x3872090c015001e) (w 0x267c1d982eb8c5a 0x163a224c57f0a42 0x1b7c1ab44ed8766 0x2c6c23d84230d96)))) (q (q (q (w 0x16ec2de861d1886 0x1d843a6863b0c7e 0x1dac2aa8d19078a 0x3c00c801510e2) (w 0x1b7e47285208cf3 0x5942fa86790afe 0x1c0418883c502d6 0x21c43b585551a32)) (q (w 0x64381827d0242 0x30aa090c015001e 0x13aa13ec16502d2 0xdc438a44eb8c0a) (w 0xdc600a800f0032 0x5400786d50e05 0x1cfa33cc2f90032 0x19e43a848e59a9e))) (q (q (w 0x76c0a7894c8cf3 0x1c0c0b38165022e 0xbe400a800f0032 0x17dc33c873b0ea2) (w 0x17dc47246798e7e 0xfe233cc73f0cf2 0x34c2b648e588aa 0xdc24a6c2810196)) (q (w 0x224c38b828117a6 0x6438181210cf2 0x2102090c015001e 0xdc63028437087a) (w 0x541fc83d90831 0xdc61b881468cf3 0x32c420c44708c1 0x13e409381428197)))))) (q (q (q (q (q (w 0x5540fd801907e2 0x221227cc3310242 0x25e423283130756 0xcf419f80d1098e) (w 0xfe433c84a10ede 0x14943b0874d09f2 0x11143ac888487f3 0x25143b0874d0b82)) (q (w 0x25e415082d90416 0xfec2aa80d10502 0x3c38a88b307f2 0x1d9a1fcc0150032) (w 0x6438a83f90936 0xf821fcc00f002a 0x116c07244f98aaa 0x19e614c800f0032))) (q (q (w 0x23d435c82dd0d3d 0x82c1d783ab02ea 0x14a44bc82a11afa 0x1943f0855509f2) (w 0x1d8433c81190936 0x1c540cd819d0502 0x3c459812102aa 0x6744a68019002a)) (q (w 0x1d341fc8b4b11de 0x3c00c871505fe 0x1d643a442dd802a 0x18f464586d10b76) (w 0x1d842668c5715d2 0x31c06686a10502 0x15543a6831712f2 0xc2aa83cd0ed6)))) (q (q (q (w 0xfe424e876687f3 0x1a2430b43f985ba 0x2bec38785eb0bf6 0x48400a800f0032) (w 0x2a62294c5490ed6 0x6457d870f06b2 0x1dac0908015001e 0x1c3a33cc1970a92)) (q (w 0x1dac57d86790d12 0x1bfc294854d0a92 0x1d4c00c8015001e 0x14a609082dd07f2) (w 0xe4438785fb0e71 0x6400a800f0242 0x34643b382dd0a52 0xb7616e83f90ea6))) (q (q (w 0x164c6028b7513c9 0xd445d982ca87f3 0x3c00c82dd0e2e 0xb760908167002a) (w 0x1d4423082f91309 0x13143ea85f7018a 0x59439f8c2b0ea6 0x1182294c76b02d2)) (q (w 0xb742944679930a 0xc942f987508a53 0xb7429487398e7e 0x137c56c42dd8242) (w 0x16546a98db88a53 0x1d26090868905ba 0x1a243a4894f0e75 0x21723a4c1210bf6))))) (q (q (q (q (w 0x5940ed82510b2a 0x1654504475182ce 0x13e403287510dfe 0x643a487e10aaa) (w 0xb741e08015001e 0x27ca27cc12119b6 0x13a42a8852d0b76 0xf0427c876f0b3a)) (q (w 0x5944b842dd85ba 0x146c2c783c182d6 0x1d261b5812089f3 0x152c1e888e516b5) (w 0x1d6c38a86090ea3 0x31bc3b7859309ce 0x5400780190b22 0x137c2f4816b02ce))) (q (q (w 0x3c00c87508eb3 0x1d460b58167002a 0x59c0b4810b1835 0x1c641c8876e8fab) (w 0x5a400c8c35144e 0x1d1c0b38015001e 0xd443ea87570e92 0x5400780190e2e)) (q (w 0xf5a0b4c7490e8e 0x5454589f516de 0x7bc27c47d582ce 0x1d9a27cc16b02ca) (w 0x3c00c88710faa 0x1daa449c473002a 0xb743ad88930fd2 0x239417f871491cb)))) (q (q (q (w 0x239600a8019001e 0x162436fc3bd0dbd 0x239646188e491eb 0xeea2dac5b504d1) (w 0x15341e0851f092e 0x17ac0b58165001e 0x25c624c87148783 0x290600a8019001e)) (q (w 0xf5c21b88e10801 0x1d843a68015077a 0x1482200c47309be 0x16c42d1857f133e) (w 0x164422485b091c3 0x10040a3854b087a 0x137c0b5816702ca 0xbaa200c5f508b6))) (q (q (w 0x2382175c3f107d6 0x17d40b581650b22 0x112c0fc8d968893 0xf8423f806d00d2) (w 0xbac224854b077a 0x159437f840101ce 0x640aa82dd0eb6 0x5ac0b38015001e)) (q (w 0x13e42a687610e9a 0x1d1c47283590bea 0x1c620fcca410e92 0x7e430182eb85ba) (w 0x7e600a800f0032 0xcf419f8be31c29 0x164c24b87e114fa 0x5400780190e32)))))))) (q (q (q (q (q (q (q (w 0x10063b7876b0e9a 0x16b42c786df0a95 0x20b431883f107d6 0x1c5422784010c12) (w 0x1dbc27184e709d2 0x17d427c854d03f2 0x54007801903de 0x7d40b5816702ca)) (q (w 0x7e6472816903f6 0x23943b784e712e1 0x7ee00a8019001e 0x224c3b383591519) (w 0x7d427587570006 0x112619e8b228803 0x1d1c0fc840103f5 0x23d43a841f98e92))) (q (q (w 0x131c3a941fb8a96 0x5940fd440183f2 0x7ee2f7816b02ce 0x7ec38c859309dd) (w 0x31dc36785910df6 0x1c5447287610e9a 0x1dac00a8019001e 0x1a6416e8b5083f7)) (q (w 0x119402484470042 0x7ec1d583dd08be 0x156c2008d190e9a 0x1dba0fdc1f90ea6) (w 0x1dba225c4e90a52 0x7ea227c4e31572 0x1c543b5844f0896 0x3c0fc87531a32)))) (q (q (q (w 0x1d1c47280150032 0x182417541fb8e92 0x3c68c871503f6 0x7e43a980150032) (w 0xcf419f8be283f7 0x301427184e9126e 0x182430287190ede 0x1d3400a800f0032)) (q (w 0x1a447983dc8897 0x2b9437f83bd088e 0x2f8c2a185650a96 0x36043ad83db0b22) (w 0x1bc461d8c050cc6 0x24dc30d85830b02 0x59c00a800f0032 0x156c3b0874d02d6))) (q (q (w 0xeac2c0882a82cf 0x1d340b3885687b7 0x59e1ed8d190ec2 0x2dcc22fc8b30929) (w 0x13ae2e585cf0d06 0xea42bf83590a42 0x349c2d88a5d0ede 0x594211841d09d2)) (q (w 0x137c3a4874702d6 0x156c68c871511ca 0x3c3f081f90ea6 0x1472277c0150032) (w 0xea41ac852109d6 0x3414558876f0afe 0x112c277816709c6 0x1f8468c871503f6))))) (q (q (q (q (w 0x59400a800f0032 0x5a43a4874702d6 0x7e43a988e509be 0x1f5417541678802) (w 0x640b3849b03f7 0x7ea0b3c015001e 0x11cc00a800f0032 0x7ec68c87e083f7)) (q (w 0x1d4c00a800f0032 0x341442b41fb83f2 0x10063b0874d126e 0x15fc29085cf08bd) (w 0x594262844b0802 0x7ec38a84df02d6 0xef41f183ab0752 0x7e43a983e1083a))) (q (q (w 0x1f842ad816702d2 0x239400a8019001e 0x164451d82ea82d3 0x5a43b5844f18ee) (w 0xf841d583bd083a 0x1d343f0855b07c6 0x1d4c47287490e8e 0x7ec38a816703f2)) (q (w 0x5a600a8019001e 0x5a41e08167146d 0x6400781fb0e2a 0xf042d841f9802a) (w 0x1d642bf81fb0e2a 0x7e447285210b12 0x5a40b585eb02ca 0x7e600a800f0032)))) (q (q (q (w 0x1dbc2d586891669 0x15fc2c78adb07ce 0x6438c81f503de 0x14820f7c015001e) (w 0x13e42b181ef146e 0x5a42f583c103f2 0x137c0b381fb0e2a 0x643a4874711ca)) (q (w 0x5ac0b28015001e 0x5a620a852082cf 0x1ce20b5ca290c71 0x3c17541ef8532) (w 0x19e200ac019002a 0x152c38c401989a2 0xb0c2c88593031e 0x39c0858717106e))) (q (q (w 0xe941d183a7092a 0x182438c41f582ce 0x1c5c19c870e83f3 0x12520fdc60d0c0a) (w 0xf0645982eb89f6 0xf02200c5810c71 0x181423983a50746 0x133c1ed43c182ce)) (q (w 0x112e26f8d3487b7 0x97c44288c90e01 0x14b41ba841d0932 0x16fc2dd84a916ca) (w 0x153c2c988331646 0x34d40a783970dfa 0x117a227c3c10e1e 0x117e23983a50746)))))) (q (q (q (q (q (w 0x1c6422785ff0f9d 0x117c30686090e2e 0xfd41f783e90896 0x112c24a444f82ce) (w 0xe8c22781fb1166 0x7ee2398167074a 0x137c24c88c30e01 0x16ec5c18a1a889f)) (q (w 0x271a254c9f30a06 0x11941f184d1818a 0x13a459f8a1b0756 0x82436886d30952) (w 0x164c0aa85b70b62 0x1c5c38c833d067e 0x18243f087010ab6 0x125424d84990c1a))) (q (q (w 0xe5c37e80fb089e 0x7ec56483a50746 0x59c1f483f507de 0x150412385ac889f) (w 0xbcc1ca42478a8e 0x137c22f44a9871e 0x1c6430481f488bf 0x209c26f8c0509d7)) (q (w 0x13aa277c44f0e0a 0x199433184df0b26 0x33a437f44eb889e 0x182415e8719032e) (w 0x137c55781f50e2e 0x113c27781fb1592 0xfbc1f484eb0b7e 0x1c5a0fac16707ea)))) (q (q (q (w 0x179c0c7828b16fe 0x1c642c886090a96 0x18640fa8b850cce 0xe941d183a709d6) (w 0x59c27785f3089e 0x13ae6aa86fe83eb 0x15342a782470e31 0x59c1f783a3074e)) (q (w 0x1f8432b854f03f2 0x82c68b41f98936 0x253411a897908c2 0x2c8c23983970dfa) (w 0x6746ce86210b7a 0x10740fa871b11de 0x1c5c33185bb0a5a 0x7e42c98b850c1a))) (q (q (w 0x1c0422786090e32 0x80456541f98932 0xd4438c859b0e96 0x125426f8b850cce) (w 0xe8c1cb86fd0202 0x113c0fd8ac9074a 0x59c1fa83e907de 0x199c53c871883f7)) (q (w 0x39c24a84df170a 0xa0447782bf031e 0x7d438d81fb0e2e 0x59c1d283a3074e) (w 0x7d617f81f9089e 0x7d60fa83c10e1d 0x19fc1c98a6d071d 0x7ee2b18b5c83f3))))) (q (q (q (q (w 0x1c6217fc35905c1 0xe842a8855f09d6 0x1a0441143c182ce 0x2cb41e082990dfa) (w 0xfd41f483ef03ea 0xe9c0fd444f82ce 0x17f40b3844f0746 0x1da4540870e83f7)) (q (w 0xfbc0fa8b2d0886 0x1c640b383f507d2 0xe846d1849d0e02 0x7ec1d1c1670782) (w 0x3ac0748cea83f7 0x208427284e11486 0x1c5c1e284430dfa 0x1c6422786ff0746))) (q (q (w 0x2cb424e870103f6 0xfd41f783e903ea 0x277438d41fb82ce 0x2cb42a4870503f6) (w 0xfd41f483ef03ea 0x84c51e41fb82ce 0x7ee0fd88228747 0xf0626084e10a05)) (q (w 0x7d459688710e0a 0x59c1fa83e907de 0x71a227c1fb0fc2 0x1bfc5f1825518e2) (w 0x1c642e3856505b6 0xd5c1e28475073e 0x23fc29086e102da 0x16042728ca70bea)))) (q (q (q (w 0x18f431c85030afe 0xe841cb86fd074e 0x1c142ad8d190e02 0xfbc0fa8b2d10e2) (w 0x1f840b383f507d2 0x1c14266844f03f6 0xfbc0fa8b2d10e2 0x1f840b383f507d2)) (q (w 0x33b4290439783f6 0xc5c31f857f0bea 0x346438083a1074e 0x7d459688710e0a) (w 0x59c1fa83e907de 0xe5c2df81fb0fc2 0x17e407089b8874f 0xe941d083a70e36))) (q (q (w 0x1f844388d190e02 0xfbc0fa8b2d03f6 0xe9e0b383f507d2 0x1a9a048c5f90121) (w 0x346438083a7096e 0x7d459681fb0fc2 0xe941fa83e907de 0x1c6c5ff81670742)) (q (w 0xe9c25b86350122 0x346438083970b7e 0x7ec3f088710e0a 0xfa41d281f5165a) (w 0x59c1fa83a107de 0x7ee2de847e83eb 0xe5e06b80dd0e29 0xe8607980fd0e29))))))) (q (q (q (w 0xe9e03b80730e29 0xfa603a807b0e29 0x10aa1fac9610545 0x29d440f442b82a2) (w 0x290a227c5490886 0x1f9c64581e515fe 0x365a0f2c80d037a 0xea42c0850307be)) (q (w 0x205c287852113d2 0x11fe2fa857f0fce 0x20342ab819318b9 0x1f9c40b878908fe) (w 0x5b431e85bd0b76 0x7920c9c63f041a 0x18f42de85bb0b7e 0x31c0c9863f041a))) (w 0x353414c8ca1019a 0xc5c5748a470fee 0x1e5899a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139102516093015),(2,10847144930335655264275),(3,17614035657403322253988199937570127876),(4,1805979735667294212),(8,119860593524869),(10,1884323),(11,119860593524871),(12,68725181480980),(13,119860593524883),(14,51130982113313),(22,7674638256168252850309),(24,103366240837765),(26,66800826099900788803485832),(29,1098981675319574661),(30,9003056067342853505173),(39,423386197420032007),(48,609138438975003871658447847592),(49,32039854985038000030146592),(66,15905980557),(67,136903426236500),(72,990909030104334517),(74,122059683528839),(75,9076838540038198648975),(76,88253614212431009995194372),(82,7674732831760427630725),(84,67626878091351),(89,1463706163987136516),(90,57180980633648),(91,6107619360),(92,136904701436071),(93,562996687229427765),(94,981902380739747991),(95,100067639189659),(96,117661972979867),(97,76170185813492082727551123),(101,50583239565331),(106,6308683829),(109,9408979025201693368482),(113,8117526774614708363397),(118,17614096554156082120646062487361650708),(129,1117010915222388856),(132,33551491928950896100589612),(136,138551351550127),(141,12818325564),(142,7859123705256610938932),(144,1573027),(150,1139528367697477686),(155,27112816739),(171,8560329682331811217570),(173,1071984270166646959),(174,1148557009173881015),(175,549493036716564530),(176,8523251546599468294231),(177,4990064567963310287404147288637574),(179,163),(180,9003029042995840712868),(181,73752813807609391682109532),(185,4362510377),(186,1315075283132653572),(187,1315079681447600132),(198,810742502202318980),(201,23203713750682415785253139900222721015980411207684),(207,262460819745340580137078677510),(208,10847144907794660253702),(209,9150684031234972393489),(218,1153027619224346784),(219,1035927981531660455),(220,1035923583082487942),(221,1035927981531652230),(225,896276805966422054),(231,1035933475532513344),(233,869298094457823380),(234,14363033721),(235,69827377856572),(242,76775275615325139633889333),(245,1806001728584532012),(247,139101174407331),(249,5704785973),(250,9798992004),(252,633902378396380563593334374560),(253,67625804152854),(254,1148518522441482390),(255,102266259734690),(267,76473745438468247414636692),(271,262470492037476332793661677600),(280,30239925592079),(282,30240126828564),(291,76775866388575340004491462),(292,7047444454062500708488),(295,1153027619626958993),(297,14905446628855638204448),(300,35737148137504),(310,837766848812695697),(314,7121298999746791473297),(316,1153027620231053457),(318,14295670947),(322,14647106643980540108804),(331,837769598330101906),(333,1810497),(341,103366241058964),(346,9003074085040837787852),(348,51682885427219),(349,7010586967221558108230),(357,104465886920854),(361,1107989974220185750),(366,1335399),(368,869299194304995473),(373,9408947481311798935702),(374,14966907031),(375,633901773896676362166604251298),(376,68727664451629),(377,105015844151461),(379,9334921800491271078035),(381,14905541226988472541216),(383,1148524020469407889),(391,68727664549933),(398,106115422920873),(399,102816216842384),(400,1827037),(405,32989040254995),(416,1432213955031851062),(418,106115690905654),(419,38085074311363111413989420),(420,8523265057398753345686),(422,1148524020670759074),(427,1459223459510452294),(429,105015642783906),(430,631423777755100320911433457798),(431,636377653753832153934760149160),(432,262474723905083831994141950018),(436,72241841050086835198623894),(440,77077212323189069018562710),(444,1108003718115508390),(445,68726724984891),(447,57178698678317),(449,9445602264933595349041),(452,6912925764),(456,8523669591),(459,963869836059918422),(460,15053011587991498956848),(461,67),(463,445905846972022855),(464,963870935705747542),(465,1099002567047127213),(466,950348591616016516),(467,963850594338021462),(472,1459212463857246212),(477,116561924366468),(480,8389353559),(486,468430991934283783),(487,12027736550504854511622),(490,2150192938230668126140092297814082),(491,117661570228358),(492,126457663250566),(493,8389304397),(495,468422195505823751),(498,15053020595190753755202),(500,963863238788849750),(502,572024230267854903),(503,932334193106534532),(505,59380607721517),(506,3394583748519789887508),(507,88255421988844984502124548),(508,453136229485999189580994764870),(512,68727664771149),(515,1099005867595538638),(517,137997098647612),(524,1148538315932745878),(528,8523538511),(531,140754602696880),(532,10810269458237556883522),(533,35738154770449),(548,69826370822199),(549,1826881),(550,9408979015304142626978),(551,1143983580423823413),(556,981902380739747986),(559,74356870735914802328141919),(561,5704802357),(571,4685941425712012795926),(585,1144031961552691253),(594,745555),(595,91813382119477),(596,9445602263833949544608),(597,572007736318550042),(601,468400752277372935),(607,2535563671855448907461402672087084),(616,87970996723721),(620,16913244372),(621,16913244367),(622,6308929601),(630,1135037412521058476),(635,9408843898519966613556),(646,1319004),(648,76473782561665268489617573),(650,12953510054),(651,9076897079684448559266),(654,129757942939812),(657,21103644531929143198848045331077283846),(659,4501505510174121058354),(661,59380607754257),(666,3837386685925653020688),(668,963883583311110295),(670,9297825615172019339316),(674,1071984270166769830),(676,16979255381),(694,212945636320753039272520499204),(697,999905232430735528),(699,105561505751093),(700,106115624304816),(701,1744497696577127808929696208535558),(702,6752080345311889571927),(706,8032148671856411522394792449753129),(707,37480722275684918933962796),(711,138554371571884),(720,13503584176538181550126),(724,9003074081741430235269),(726,139654017433774),(730,262462633281657466569179332624),(745,1130507972356915350),(749,9371765736939972976680),(786,15053110685878018891834),(789,562979093835259945),(792,1144052860663316666),(795,7859051647112414560389),(800,46733271146546),(803,131407076188334),(805,14905446623357811671084),(806,8781695141205171814550),(807,77380661294731186580938902),(808,76473708774693921453768892),(810,56631157776406),(813,876630),(816,69827176546391),(821,1148555905367113890),(822,77682892848727232232439986),(828,563000536660934676),(829,5172631017428201203796847507783734),(831,1153061708313116862),(832,6235476935654773530676),(842,631424684228144633197161136278),(843,5704925204),(844,1769950938648330244),(845,1787965337157812228),(846,1121526065158439108),(847,1751958533056086060),(848,1823994134176776196),(849,3318039),(850,1842008532686258180),(853,67103020836979226885406866),(855,3252503),(857,139104663568468),(858,3350807),(861,3252517),(862,1319590975911280644),(863,66527634661417),(865,3252519),(866,414377898989232148),(867,3350823),(868,1769972931565568044),(869,14352044320389790793794),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(874,4362567721),(878,9408965512751395758175),(880,3252549),(881,3318085),(884,3252551),(886,14794766178158820032578),(887,14942340130748496445506),(888,14610298737421724516418),(889,26374619235),(890,16913375373),(891,140204712665261),(892,869298093988085922),(895,756685010740740136),(896,954843394345042004),(897,864771401797632064),(898,1134987379439861884),(899,37480722203628425615786028),(900,9408979025203170173097),(901,2150098843603716459575852614696964),(903,1143994578694602878),(905,17613609736706072651375553358132822020),(906,963850593599782998),(907,819735405523927094),(909,810728206269186100),(910,4990062092083231716643599101255849),(911,1153060604975915181),(916,1121499673590669445),(920,6752183940747769995358),(924,139101174259764),(926,99515802632276),(928,1148554809747972277),(930,1121527164670107874),(933,1040435979809554582),(935,4563738641),(938,9408965514402811355326),(942,140750441865391),(943,1139538261221646472),(945,74357498236005667501957255),(946,68726725238869),(950,633902378470284644474674446456),(956,1040432131183132807),(961,1130504121851306078),(968,9408978994412616171680),(973,9076667379610442629270),(978,1491011),(979,864791743903596608),(984,468396903785209861),(988,69822587372734632858665105),(989,720658413684662407),(994,7181320242),(999,1117012568181407864),(1001,887309742778802308),(1003,1116993323036344440),(1004,309517049787010576661472133124),(1005,8560329705973257527462),(1006,8560329705973257527465),(1008,1116972980930379896),(1010,9335016377178527531072),(1012,1024094),(1016,3136266277794537988117),(1022,69825297080375),(1026,626467785914823265840344137860),(1027,9335151503864080212132),(1032,7305658333200229924999),(1034,32038969464754120205443078),(1036,1148524020133937302),(1040,56631157776466),(1042,1035927977974374454),(1043,69827377741886),(1044,51682885672982),(1047,113260906021007),(1048,1071984270166614182),(1050,1153061708313116883),(1052,1139528367697461300),(1053,34088551882774),(1054,1148557009912430812),(1055,9445881522748330311893),(1056,50583239294995),(1057,9003056067342384013476),(1058,116558367064148),(1059,119859049816219),(1060,134702322122872),(1061,106115691282594),(1062,571993285661066193087746924678),(1063,9408979022452780179644),(1064,1153027620096778402),(1065,1157565308677881920),(1066,633901773748872709502720655520),(1067,311992929939422362203222278210),(1068,1148524018187550862),(1069,1148557007965921461),(1070,66527836299312),(1071,1157494381789249600),(1072,140200014823574),(1073,140200014921878),(1074,968380035039117462),(1075,7084351447509968093238),(1076,572017632124526614),(1077,1148522370866495638),(1078,1139547061610004600),(1079,8523849793),(1081,135802303979668),(1082,3173137230899041058820),(1083,869296994543542434),(1084,76473782561643820227100704),(1085,136905774579798),(1086,756686656652083240),(1087,136905640345652),(1088,1116974629257904180),(1089,1143996227424780340),(1090,262470492037476332793191841836),(1091,9408695262138332397718),(1092,1098995419684708499),(1093,614092617020655560278764544071),(1094,104465886945415),(1095,106115154387079),(1096,74357719596919158048481452),(1098,105007722922016),(1099,4649142514806572949550),(1100,1098981675453816980),(1101,139654017376430),(1102,8523538464),(1103,855784546259771542),(1104,1148522920622260386),(1105,140204713124072),(1106,8560158547195238596744),(1107,8523571262),(1108,116010759012502),(1109,9335052421375286984858),(1110,106112939622536),(1111,140198672515126),(1112,8560158541147924643976),(1113,10134519894),(1114,968374537145335958),(1115,8523472958),(1116,9408884439714182652111),(1117,6174547985),(1118,8523849781),(1119,9482747967847440818229),(1120,571992890495279136),(1121,770133),(1122,88515048603696),(1123,69827377725500),(1124,5704884256),(1125,9482747966750613733440),(1126,32989040255012),(1127,77078097897519443577815218),(1128,5152261935094808904266996000104584),(1129,76774685648313290471948430),(1130,35738154827793),(1131,9187577554022310420630),(1132,68725181481011),(1133,2535571091334512887541831674511366),(1134,8560329651539981877303),(1135,8523538497),(1137,743151116342337574),(1139,8389378065),(1140,69823350923296),(1141,1826941),(1142,35737685065760),(1143,34088551882790),(1144,9445881522749001547998),(1145,32039855016569794759639046),(1147,9445881522749001416894),(1148,1099008067021586501),(1149,1099005867594719301),(1150,262470492258846274375257702404),(1151,9298258019017209512132),(1152,9298226493817871474821),(1153,9076897086833086128283),(1154,1139514621721690274),(1155,9002970490152766570589),(1156,5839167508),(1157,13356277864),(1158,67103426624812603088748686),(1159,631423777459952417382086213782),(1160,105007051849766),(1161,1024032),(1162,67103426624814250410000526),(1163,963875881494421568),(1164,9298203972522273767557),(1165,1153058410180960425),(1166,69824827531334),(1167,1148553160883421371),(1168,58337349278960148035158152),(1169,1139538264241840292),(1170,572013783363805225),(1171,118210252169382),(1172,753729),(1173,696385),(1174,81919790981188),(1175,9076897063191639670932),(1176,75566866777478066511241399),(1177,1107991623487602838),(1178,16912310364),(1179,69827377856604),(1180,75264192600716634617782359),(1181,1826908),(1182,1099005867595431973),(1183,73753035303663852841246770),(1184,76473634987712128990462130),(1185,74357498236005667501695111),(1186,5704925237),(1187,69822679752751),(1188,35738154770464),(1189,68727664902229),(1190,212951378866001689299296362502),(1191,140754200477865),(1192,9408965512754617868478),(1193,468410098126209032),(1194,35736879677448),(1195,4697956360),(1196,30240126844950),(1197,571992890495377430),(1198,136903425441876),(1199,1153058410315186357),(1201,414377898519330836),(1202,108308070047764),(1203,73753035303646265017598037),(1204,28412966863737468869582852),(1205,4686022469615054348320),(1206,9408663734191759048854),(1207,1098981675453816996),(1209,77077581330114941900103842),(1210,100616052572296),(1211,4698177577),(1212,32989040254996),(1213,562985691240636436),(1214,8389304352),(1215,468430989786751023),(1216,563009333223923732),(1217,869298644079460514),(1218,68725651431484),(1219,563000536661000252),(1220,91812912341014),(1221,9003056067342383816868),(1222,1035926876180766772),(1223,696352),(1224,1098977826827509908),(1225,9335178535359059820717),(1226,1139538264241578148),(1227,9187577554025196322980),(1228,46734747738180),(1229,382836208453361669),(1230,9408961001455388909737),(1231,119861063303365),(1232,869299194305052817),(1233,16710811732),(1234,7674566190327676371077),(1235,936845489248239752),(1236,7600851279873414643848),(1237,563000536124137532),(1238,9445881522749001547966),(1239,5839167541),(1240,68725181423666),(1241,9194766406),(1242,391851654179504150),(1243,1044959372659425413),(1245,69825163092000),(1246,1148555359906676919),(1247,563000534983155732),(1248,83016819294246),(1249,126457663250599),(1250,68723168157716),(1251,87970997764105),(1252,9003002017000365129861),(1253,1144030861973946421),(1254,75566940623001156706558099),(1255,68725181440053),(1256,135252682399922),(1257,8389304385),(1258,68726725247027),(1259,105016044560416),(1260,136902083248192),(1261,1044962119425319062),(1262,68725315903541),(1263,35738154696721),(1264,495453140528291910),(1265,8191336257911895883918),(1266,4058752127208035762198),(1267,77378373754332164943773841),(1269,14647138180723541983236),(1270,77380661164111952100982929),(1271,1035926878865449012),(1272,68725181661204),(1273,69827176489054),(1274,136904701427878),(1275,631419243840446821342454792354),(1276,103366241173652),(1277,869298644079460476),(1278,140754200461543),(1279,8191336262859966857351),(1280,1107994922022486151),(1281,136901949841586),(1282,468430992404308006),(1283,68723839180832),(1284,4058752127206894788649),(1285,475422778704764485921533329460),(1286,572014334193483838),(1287,69827377872990),(1288,609136323133165828765366542398),(1289,631425591586668718407416283326),(1290,105011884302430),(1291,4612240021110173220910),(1292,4612176953672154447918),(1294,116559037759504),(1295,3837386689776091324457),(1296,631424986976067851716553605270),(1297,4990022472863264745527480802885670),(1298,1076464776828543126),(1299,1148524020133937318),(1301,1035944471051493460),(1302,57178832896047),(1303,9076843046387410083975),(1304,69827377815646),(1305,1139528365549494324),(1306,124807187701924),(1308,124806717800596),(1311,119859452272786),(1313,56630687973398),(1314,262463237818372264576912883718),(1315,8389304373),(1316,8191210148874247389329),(1317,1108016912255041711),(1318,131407076245671),(1319,1107986125795221654),(1320,126457663250575),(1321,1148557008100139191),(1322,572016533216559145),(1323,1121495270711672884),(1324,12282404997),(1325,999899734335553686),(1327,136349576364152),(1328,864788446912512165),(1329,1116985626119446648),(1330,1134986279256465449),(1331,954842291477291049),(1332,810740300024455220),(1333,1121500773102297223),(1335,1139516821281816738),(1337,614092617205123017508534550630),(1339,4362584081),(1341,106115154362518),(1342,69827377872958),(1343,17114259634),(1344,17114259637),(1345,1130537662727880868),(1346,46733271162933),(1347,8523579479),(1348,8191336257911895941255),(1351,76473782561597637853052960),(1352,824251100920053800),(1353,824257697989820468),(1354,8121057328),(1355,4362584112),(1358,9076766473646993752159),(1359,869296994543485073),(1360,869291495843684413),(1361,9335151500565008507053),(1362,136901949841589),(1363,11879170152),(1364,9150454357554480742416),(1365,47832917008403),(1366,1108003718786638002),(1367,118210453495989),(1368,6107603012),(1369,8523571232),(1370,69825095966752),(1371,9335178535351274184721),(1372,140204712845505),(1373,5192928284428571947153069450952824),(1374,5030587284512937039399664571416696),(1375,13221855373),(1376,3837386691973973729321),(1377,968379483134885942),(1378,9445881522746383933623),(1379,1117015317564457080),(1382,391843407506776071),(1384,9408979023552426025150),(1385,15905701992),(1387,876648),(1389,69826236973159),(1390,16912310332),(1391,38085074315869460290191404),(1393,8389484636),(1394,563003834994483255),(1395,1004420927289540672),(1396,8389361723),(1397,9408965508355497582782),(1398,69827176046639),(1399,100617461989524),(1400,9408979022453853921468),(1402,1139542110049312935),(1403,30239858483222),(1404,247725470584791078),(1405,572025877991956535),(1406,68725651152941),(1407,468430992672219143),(1408,468430992672809039),(1409,797212457570738214),(1410,1135029716073300092),(1411,29140078370836),(1412,98531291680774055551631366),(1413,33539064520742),(1414,8523702366),(1416,68727664713788),(1417,134702322122836),(1418,1004420926618452022),(1419,108312969494662),(1422,75264155684703894810968198),(1423,896320791733649543),(1424,9408947493956987895931),(1425,69826370846779),(1426,468422194566078471),(1427,68725651497020),(1429,571992889958408224),(1431,9408947493957323702462),(1432,68725584339012),(1433,1148554259388268664),(1435,571987392802971689),(1436,9076798001593164415123),(1437,8389378080),(1439,14942434715137905098818),(1440,14610393321811133169730),(1441,1004420928631717972),(1442,140202162446514),(1443,118208238616712),(1444,77078245480477032680317118),(1445,463904850171043881),(1447,1130537659036631188),(1449,9076798001593969074199),(1450,1135007167897313334),(1451,9445687834975312445456),(1452,54432000286740),(1454,609136625549358428175966994566),(1455,1826848),(1456,9408965514403885097150),(1457,77380661420849021262217422),(1458,463906499438460975),(1459,463901001544548359),(1461,17114259622),(1462,9187586565073144701154),(1463,140204444541135),(1464,9445881522747994783951),(1465,131407277514886),(1467,75264155684703895750516887),(1469,1148557006153900192),(1470,131404995559591),(1472,1099002564899086405),(1473,6913015887),(1475,1076457629264707728),(1477,131398619373609),(1478,864790642713690166),(1479,55312193634059060834254911),(1480,6752080356857969696855),(1481,103366241132692),(1484,76775866388575340004229286),(1485,9445881522748867059900),(1486,136905037242564),(1487,117110136520837),(1488,1121523314097315975),(1489,124807321936022),(1490,16712057063),(1492,633902378470266619079974944941),(1493,1148557009912316094),(1494,7121298999747663904913),(1495,116560313360519),(1496,52232909922324),(1498,1126036811544150194),(1499,463901001544704022),(1500,1810464),(1501,1044951674400448681),(1502,1148540513009492114),(1503,1121523309331857470),(1504,69827377872983),(1505,69824827531329),(1506,103908211408928),(1507,77380661294707545201705110),(1508,140200551743650),(1509,103366241099924),(1511,468410098126192648),(1512,35737685082132),(1514,46733606707253),(1515,99517144924307),(1516,35738289143849),(1517,60480119382057),(1520,32038674249289998237212676),(1521,37782953658532082238308398),(1522,92918800089233),(1524,69823350931511),(1525,1121499673456427156),(1526,1076417492459208774),(1527,572025877991792695),(1528,257522358214909653379413229572),(1529,4362567728),(1530,8744680027829260558468),(1531,17181909223),(1532,1121516168345706642),(1533,6308945987),(1534,77380661420850670529659086),(1536,81917978796085),(1538,69827377815614),(1539,59380607754281),(1543,60480119382033),(1544,138554371571901),(1545,562985691106394148),(1546,8227716287866394304553),(1547,4362584124),(1548,633902377325937933076073472041),(1549,7932955736241568268438),(1550,12148088979),(1551,35738289086496),(1553,752158319288533062),(1554,1148524020133838998),(1555,1108001519562055830),(1557,117110136520868),(1558,9150684068624542793892),(1559,8523849788),(1560,139654017433777),(1561,8818336396986193051784),(1562,1040435979809603750),(1563,9408911461862038323398),(1564,117110941851817),(1565,2576128490155799620174094440783916),(1566,73753182904654541010337960),(1567,727940178971584252433408524311),(1568,127006882062505),(1569,57180846399558),(1570,563017030610559046),(1571,68725181546556),(1572,77078245444448234050519202),(1574,927845989125062799),(1575,1148555359436914863),(1576,9003029034199143522468),(1577,9003029034197599944837),(1578,14295171158),(1579,563000534513369133),(1580,16040902799),(1581,391858251249369095),(1583,17614339980212247645095566535093968902),(1584,82473305383048),(1585,9445881521099197178046),(1586,59930363666502),(1587,16644735063),(1588,1098994319703179412),(1589,631424986976139899957829845014),(1590,12818325552),(1592,6979706919),(1593,9371986421575031505046),(1594,770065),(1595,37480759160173565022142530),(1596,1139538264241643693),(1597,8389378133),(1598,10256777048639016419346),(1599,2576128491667288936085707345477676),(1600,1022438075987951764),(1602,262463237744553761983627837444),(1603,77380661434359820144066734),(1604,1144041311764406441),(1605,163426221028544491710826299398),(1607,136905774579814),(1608,127005875339414),(1610,8389378113),(1612,4058752127205888040982),(1614,14161494171),(1615,118211661512887),(1616,9371756706103030153236),(1618,8560329705974398263431),(1619,14610298740171107565634),(1620,68725181481013),(1621,110621361560691085499023401),(1622,47834259185671),(1623,4464575966839121977352),(1624,6979690533),(1626,138548599619708),(1627,9076870068535266394151),(1628,4697956359),(1629,130857387352233),(1631,9408965503957450809504),(1632,117661570228361),(1633,9076870068535266394247),(1634,1099008066954010788),(1636,32040297801484556246286402),(1637,753681),(1638,9002857884217687482516),(1639,103366375415977),(1640,869299194304921649),(1641,572013783833829438),(1642,981897982156111924),(1644,311994441502579288907440308268),(1646,69825900970025),(1647,463901001746030614),(1648,9408843893572164190248),(1649,1472713363241877508),(1650,981897982156128310),(1651,864788446912544809),(1655,76171329691788980860321924),(1656,50583374045252),(1657,1135026966690889852),(1658,77378373754320612755914772),(1659,8389378139),(1660,9408708777335999340706),(1661,57179772289032),(1662,69826370871355),(1663,549493036112338963),(1665,77380661164108104280064160),(1667,68726724976693),(1668,554003234286264358),(1669,9408978994411810865312),(1670,262471399174571908733356851244),(1671,572014334193680422),(1673,60480119250989),(1674,7382827053),(1676,8120885333),(1677,2150158270771006118245676664365100),(1678,57179302404103),(1679,630816),(1680,9150620954450769625110),(1681,262474118076930293647676858374),(1682,105007723020320),(1683,57180980633668),(1684,14905541226988472623148),(1685,99515735515187),(1689,140754602934455),(1690,770113),(1692,14832099415),(1693,981897982156013608),(1694,1153060605781156002),(1695,1148557006153883817),(1696,1044931882184417416),(1700,70124929224335269256724533),(1701,563009333223759925),(1702,563000534983155748),(1704,633902378470266635022289371284),(1706,127006747828393),(1707,140200014921751),(1709,9408961000907847622825),(1710,591804860204249767501827850386),(1712,1747420847360221188),(1715,9297974257600833749046),(1717,727939572995847766944275300358),(1718,77380587633858429484122274),(1719,1121496371297116214),(1721,57181517250607),(1722,35737819275296),(1724,1135006623242199164),(1725,792729753027379335),(1727,1135000024628928636),(1728,69827176153135),(1729,572016533283668015),(1731,138554371514557),(1733,1144041311227420822),(1734,136904700338217),(1736,6308765713),(1737,73753035303672658129092740),(1738,9999917138),(1740,860244157368016937),(1742,468430992672481327),(1743,815249950523097250),(1744,1148555360644636767),(1746,122610379292876),(1748,69825901322327),(1750,9408915964910768808070),(1751,631424986976103888759909777558),(1753,140754200354985),(1754,1035927981732978822),(1756,7382368297),(1757,127005875314799),(1758,2555846072693576652372803670343702),(1760,1182081070102560494009047964644375387787558935),(1761,2150098845719631841347876782391300),(1762,1842030526073356337),(1764,105563250786368),(1766,117661570228367),(1767,7382507561),(1769,1148557006153965730),(1770,633902378470293669816944828578),(1771,4697956369),(1772,14905446628856108064800),(1773,16039411753),(1775,1148545463831945391),(1777,1035926878462746676),(1778,9224371956933029675195),(1782,77380661434360919186120824),(1783,77078356151939224357576866),(1786,32989308690452),(1787,8191286718314249896081),(1788,62568921720526574835605640),(1789,1139534964834541732),(1790,9335169515514951745656),(1791,860289795288826018),(1792,9335174031760170688681),(1793,69822218338743175975985174),(1795,1044962121438535813),(1797,1819512527936528430),(1798,1819512527668027438),(1799,9445881522749001294017),(1800,292763115857379348),(1801,4058752104665429958670),(1802,8121073772),(1803,92368640942129),(1804,38085074315869460290248750),(1805,75566940623001157109457074),(1811,65894242622850078675615876),(1812,15436415081),(1813,8191250689517230932103),(1814,4685941425714630418487),(1816,770069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64c0f285f51989 0x5b42bf80cd018e 0x1fdc6a6863f1942 0x1334523831715d2) (w 0x131440f41938532 0x12743fb41e58a92 0x13060c087a088ff 0x1422275c4e50ddd)) (q (w 0x11fc40e44ef8992 0x2b421880a289f3 0x14a618588cc8863 0x12022abc3090855) (w 0xa440ff45ab89ca 0x12643fb45ff8f36 0x18d64a18b5c8c43 0x1996107820906ed))) (q (q (w 0x18fa353c50f0fb5 0x130236fc3190b06 0x30c38744c18a52 0x220c0bc817f1132) (w 0x188440180030f42 0x18ea061c4f90fee 0xa0c2df83470cca 0x5b440b80c31826)) (q (w 0x22341bb822b06d6 0x207c1b983310f6e 0x1fdc31088030006 0xc40f831109f2) (w 0x13e431088030fee 0x207c0b684c08187 0x1fdc31088030006 0x17444e8434789f2)))) (q (q (q (w 0xd1c3db80c30b92 0x207c18883730662 0x1fdc31088030006 0x25243c440c389f2) (w 0xc40f83110186 0x13e43fb86211006 0x36f415f40c3829e 0xc0c9881e868f)) (q (w 0x13060a689128327 0x130439b868d049d 0x183c3b781930f42 0x30c3e58003103e) (w 0x188440184f90fee 0x1bc43ec8b268187 0x17ac28789968327 0x234411d881089f3))) (q (q (w 0x3042310c08b11a6 0x323c5b6463b864a 0x330445846658a1e 0x91c34785ad0172) (w 0x1bee21c85fd0cde 0x1bf607f80f50e35 0x1e7c24e849b1071 0x1d26345894e8e33)) (q (w 0x123c4ed889b0c99 0x141c4648b408c9b 0xfdc35d8b408e9b 0x434082871a8ea3) (w 0x14cc0c783f88ea7 0x146c480851e87f3 0x31ec38c47598306 0x1d8624d879c8eb7))))) (q (q (q (q (w 0x36841ac815503f1 0x1e5c410876989be 0x1a2439f85eb13fa 0x1e543c984430f3a) (w 0x1d863ce849d0ec2 0x1e4a3cdc6011559 0x295c331475b8eb6 0x1f5638c861b180a)) (q (w 0x96e2af825b0b71 0x1e543ecc4cd150d 0x1e7438c84970fb7 0x1e4a3f3c7610f42) (w 0x2f8c30d87e71296 0x1e7438c833f0f1e 0x1f9e3b087a1067a 0x1c6425d84e30a05))) (q (q (w 0x13a450748238f3a 0x20ae3ce87190b32 0x1e8441588230fcd 0x1d843d087d50ec2) (w 0x10dc48647d58f3a 0x125405c89c307e2 0xd4408585e50596 0x125c3ad84df0f36)) (q (w 0x1e743ea878b0c02 0x1c643b087a10fb6 0xef420c40b98f3a 0x12d605f84b48833) (w 0x1d6e085860d0929 0x10fa3b0c14f0f19 0x1c2c16047d587e2 0x11923edc5c5088e)))) (q (q (q (w 0x53c48947e78756 0x20ae57f8b669047 0x11041f6875b0f15 0x18146ea43ed8b7a) (w 0xb2424a482d8d0e 0x275c32948338bca 0x142426f84b70d06 0x1d2a41bc6270a0e)) (q (w 0xeac4cc427584ea 0xf8c02483ce8e97 0x13a4281483987ba 0x1e7c260853490e3) (w 0x12643ca8a331bc6 0x2c00981bd01ca 0x6ac3c581af0f2e 0x17403a81190172))) (q (q (w 0x1594652405d82aa 0x156c05c48838a1e 0x28cc260879e9127 0x9dc44187231133) (w 0x17403a80b903c2 0x22343c548838aca 0x2a1c3d08535069a 0x1c8c13b81db02fa)) (q (w 0x1d40de873f1132 0x1e5c44984cd00ba 0x1e54519879f1106 0x1264072405d8172) (w 0x2c00980ff0232 0x1760aa807500ba 0x1834149810505a1 0xa4c35583d881cb)))))) (q (q (q (q (q (w 0x223c43281ad0522 0x141a355ca7b06a2 0x22dc63b48839682 0x1e5c3c789ef180a) (w 0x18b45b1488f914e 0xbbc12588f09127 0x1a32177c6270cfa 0x1a0a17fc85105fe)) (q (w 0x16b2243c487091a 0x104c1dd448d8496 0x177c16644138072 0x236a44cc6070d06) (w 0x18f431f85bb1056 0xa042a78979018e 0x3cc38048b1862e 0x8546ff470181fa))) (q (q (w 0x170461f42e785ce 0x2d22468c48108f6 0x1ef246dc3d70866 0xf4c3b148e18622) (w 0x11544a047638c16 0x61c19482b291cb 0xfc42d648f18bee 0x254c3be48f58c62)) (q (w 0x17dc0c38c509203 0xa2c07e8778921b 0x1de452c81f48ef3 0x182c079892e8ef3) (w 0x1de24a0c7790bee 0x14823bcc94101ae 0x15243be44138826 0x61c40349418ef6)))) (q (q (q (w 0xc444a448078bee 0x252e4cf85189287 0x1fac3ca89b11001 0x158c34a8a0092a7) (w 0x1a5602f81b30c16 0x25862ad855f0f09 0x1fcc3ce89b11035 0x1e7468c879492e3)) (q (w 0x17d44a549978f26 0x1fcc2a487fe9297 0x252c5fa84f89333 0x26c62b1850f133e) (w 0x26e606c80df07dd 0x145a179c29105e5 0x11c4da45178bf2 0x8fc4f149b58092))) (q (q (w 0x13fa4e1c31f04f6 0x22124e8c3e707d6 0x1992474c8e91a3e 0x3dc3dd46658ac6) (w 0xabc14781f48f77 0x275e15585f70316 0x1a8415f85c51959 0x1a0a4f1caab050a)) (q (w 0x27a630c85bb17da 0x27f66218c65126d 0x3802436c5e910d9 0x1a1c5624a018bd2) (w 0x28a62b28e069437 0x19921d0c1010741 0x17e444446658a4a 0xd3e1a7889e8bf3))))) (q (q (q (q (w 0x16a20f7c1ef042d 0x17a438442178bee 0x1c2630089328b53 0xbda432c10b10c9) (w 0x13f41b842f78696 0xdc62b785868697 0x2f1a2c3c60b1121 0xc2470c488982ce)) (q (w 0x1ee607c87b89123 0x19ea1afc64306bd 0xefc2d546438bfa 0x19ee5fd89ea8b57) (w 0x11da44fc5f31aa1 0x157c2c244778aa6 0x25361cd894c8b0b 0x18a1cec39d0fb5))) (q (q (w 0x6f40d14063829e 0x68e2af81a28fb7 0x362a4f5c5551015 0x5f40c189730f4e) (w 0x1e1a3a3c74702ae 0x35246a547a78aba 0x117618583a908ba 0x228251bca470f69)) (q (w 0x7d251dc3590242 0x33242e34a3d8022 0x6046c947c58f8a 0x290628785f71aaa) (w 0x15843b987790ee1 0x1874251863c94af 0x245e48b87bc94bb 0x2be40e34a6d8f8e)))) (q (q (q (w 0xb6c16c82be94e3 0x29d606e82aa85b7 0x29e62a480030fd9 0x1dea200c3fd0801) (w 0x14ca53dc7870006 0x206a117c22f046e 0xf5c1234a8b9a32 0x2a661f58458951b)) (q (w 0x27da312c2e30c49 0x193466048db91b6 0x20c43ee88a5086a 0x6b44ce85e30522) (w 0x37406b87048fbb 0x26762af8786914b 0x92c1eb805f11a5 0x2a6e44d8435012e))) (q (q (w 0x2d741f3800b19dd 0x1e7a556c50f048e 0xf5c5ae4ac5935e 0x2a2c5fb880a9593) (w 0x26745ed87869597 0x2a2c4058ba50b22 0x2ab40aa8a9a959f 0x2b3c3e4885315ab)) (q (w 0x212415b845b08e6 0x2b2c2fe860f158a 0x2a2c5d2850f0ac6 0x267450248499016) (w 0x214e3c38849032e 0x43c65a8d2b176d 0x365408c499d81ce 0x1bc39a8153133a))))))) (q (q (q (q (q (q (w 0x65c221895500ca 0x21263c38ac51092 0xe3c31682151385 0xd643aa824f084e) (w 0x21243e4885f02aa 0x214c26f84e7103e 0x2a2c307876b158a 0xa2c1a88a02842b)) (q (w 0x1ed44d78a8b0e32 0x2f0c424c7c9042a 0x110c6ab8a4290a7 0x1c624aac2150f6a) (w 0xe44405499d8ef2 0x25541458ac49387 0x8543da8853103e 0x202c4d7899c90a7))) (q (q (w 0x8543da8a8b10a6 0x143c3ac8a40842b 0x15342a8880b10a7 0x2a2c38c845b10fe) (w 0x204c10a89af0d02 0x1384265821e842b 0x53c283850909ca 0x30e43e48d670d03)) (q (w 0x8543fa87e31026 0x104042852090ff 0x2161dc818b0a1e 0x51c5328089013d) (w 0x137c273881f06b2 0x1cd40a687350a0e 0x51a044c0650f0e 0x12dc048409f93a2)))) (q (q (q (w 0x2461f185030752 0x24426f884b1491 0xa3c2fc899113f6 0x1dc039870508a6) (w 0x55408c80650112 0x2c4c3fa876b0f4e 0x206a044c87f042a 0x1fd40448091893a)) (q (w 0x16943464089842a 0xcc42a58bad13f6 0x93c16082bf031e 0x1dac26d83d7010a) (w 0x85458987f508e6 0x178c2ec800b0c1e 0x9fc5db880b051a 0x272414587b50f0e))) (q (q (w 0x85458987f50bca 0x8543fa8b9f01ce 0x32d4044811310fe 0x8543fa80910112) (w 0x22602289b4810b 0x24646688150469 0x2ac27a840d19e5 0x13d66fc80a3028e)) (q (w 0x255603b80730e09 0x264607f80f50e09 0x141c25184cb09d5 0x53c3c382530a12) (w 0x3843f1881310fe 0x1f22275c4991002 0x200407084eb010a 0x1dac28b40858932))))) (q (q (q (q (w 0x334a275c0850f6a 0x145e1e284e7171e 0x13ac305880b13d6 0x1ed424c8801103e) (w 0x13ae24e881b010a 0xa6427586570a79 0x1fd2042c0e1010a 0x1eea275c0851256)) (q (w 0x13ac3e4453d82a6 0x21fe2e58b4e89d7 0x2d1a4cec5cf18d1 0x1fd410a88011af2) (w 0x52c4c749b5810a 0x26d404287f51407 0x13d2532c115136b 0x1cd413b808b06b2))) (q (q (w 0x1c142758509029a 0x3744c88a65098e 0x20044da80d71afe 0x13ae04287f5042a) (w 0x13d6222844711e5 0x207c6ca846510e2 0x1c1402184c709d6 0x26d406280dd01ae)) (q (w 0x13ae04287f51026 0x13d623284f508c1 0x2554382cccb0e69 0x21c427a80c50232) (w 0x10c009881f1026 0x1fd410a880101fe 0x131c3fa4991810a 0x22d2532c085136b)))) (q (q (q (w 0x29944c848b58516 0x2cac12c88e89323 0x23a626e814f09d2 0x1e1c3f18813114e) (w 0xce404287f509d6 0xdf45244a8b903e 0x93c14789f913f6 0x3ec08c870512aa)) (q (w 0x854400876b098e 0x2143fa8991114a 0x1c1654587c909be 0x1c144fcca650a05) (w 0x18342fb892e8e0b 0x229438287b50202 0x1fd410a88011322 0x2a043da4705810a))) (q (q (w 0x255422b82ea9323 0xef42fb81a30e6a 0x13ac3c3806512ae 0x1fd410a88010c0a) (w 0x10c2bd41a3810a 0x229423285c5088e 0x46453280c51b2a 0x183c10a87e30346)) (q (w 0x2143fa87051322 0x1fd410a880101f6 0x10641ee41a3810a 0x20041fd83ab19e6) (w 0x229408c4419842a 0x19403787350116 0x1e9c3c3841d07c2 0x200407d814709d6)))))) (q (q (q (q (q (w 0xcc404287f5042a 0x271a2bdc4df0346 0x1fd410a880101f6 0xba415748a5810a) (w 0x1a0c486824d03fe 0x12542ee85e50bc2 0x1dac45283e1077a 0x13ac3d387050c0a)) (q (w 0x200407d8143028e 0xcc404287f5042a 0x36541d485f70346 0x12842228ab119e6) (w 0xd2c20c857b10ae 0x1f8c40984df01f6 0x1c1410a88010cae 0x2143fa84eb0f4e))) (q (q (w 0x68e4fc81a30662 0x20040d1849b1035 0x68e04287f5042a 0x68a174c3ab06e1) (w 0x21604287f51406 0x31f20d1c3271751 0x111c1f28c3b0d6a 0x121a1a5c5c5088a)) (q (w 0x4ac463441996fa 0x139c25d84ab0a0a 0x140c36e85b68257 0x12ae1df83e0890f) (w 0x183c05c88230f19 0x376c34140b98e32 0x30405f85e68977 0x190c2478c408183)))) (q (q (q (w 0x1c6a247c657056e 0x53c55944eb8366 0x1e4c3c7879911d2 0x17bc4c9457b8f42) (w 0x624110851a8c87 0x213422f853b0f72 0x1744149875b0366 0x219464f82cb028e)) (q (w 0x182c26f815506a2 0x4041a481ed0a1e 0x1e344cb88c30e7e 0x117e05c87930af6) (w 0x37c1dc8d3908e1 0xb2c2f281b30e36 0x1e0c19889cd059e 0x1e54273860b104e))) (q (q (w 0x1264519879f0f42 0x17d428780b90f3a 0x58222fc0f908be 0x198a0b0c4e7142a) (w 0x40416583311b76 0x6b430d81610f2a 0x5863d0845f0ee2 0x1e7c519810118e5)) (q (w 0x6b405c879d02c2 0x55a0b0c45f0ee2 0x15944b9856502fa 0x117e0b0873f02af) (w 0x17d44cf8c5119a9 0x7fc33589308af7 0x23fc1d489768d6b 0xef40d983d707ce))))) (q (q (q (q (w 0x5843058c370a86 0x265c2fa850f0ee2 0x2e43ce8a3308be 0x14ec21988988dbb) (w 0x318a219c1610dba 0x3f461285d30d26 0x28cc29d843307ae 0x58405c879d0dba)) (q (w 0x15ec13188e28867 0x206435a862d0f1a 0x1c6c1498453139a 0x265c2fa87711526) (w 0x58422f82b714ae 0x63c05c879d0e7e 0x10cc2a581b30362 0x15ea36ec50f0c16))) (q (q (w 0x18b4335857b8312 0x206434947058e7e 0xa442208c6b01ce 0x28cc2bd85870d6a) (w 0x318c39f85f50f2a 0x152c0d886dd0e0a 0x1e744cb860b0866 0x15ee0b0850f0172)) (q (w 0x15ec22884ad08e1 0x37c1dc87050d06 0x265c2fa81610dba 0x10cc2a581b10172) (w 0x5aa2bdc50f0c16 0x19ac2388189096e 0x13f434185dd0c32 0x5ae2fa873f0772)))) (q (q (q (w 0x1b403486bd02ed 0x80413181c70396 0x114c40c86b50f1a 0x2a4c38d80af0526) (w 0x6cc2bd89b902d6 0x10cc2a5818f0362 0x584305878f0e7e 0x143c519879f0ee2)) (q (w 0x1e7452b89970bea 0x5ae05c845f056e 0x33540bbc58d1295 0x14dc38d89cd0c5a) (w 0x17d4287860b0366 0x1e32219c1610b46 0x1ad42198c251b9e 0x17d428787710e7e))) (q (q (w 0x16942c8845f132e 0x2a4c05c816102d6 0x114c27582d48867 0x182c54984330bca) (w 0x146216ac0b9132e 0x10ce1dc85f515a6 0x179421985371869 0x295c4cb85910a1e)) (q (w 0x2e422f82b70f3a 0x1482219c16b05aa 0x10cc35a818915a6 0x16442d282d50772) (w 0x295c4cb85f502d6 0x2e43ce873f0a1e 0x5ae22f8161056e 0xb5624a853f0d05)))))))) (q (q (q (q (q (q (q (w 0x62416a8c5309ed 0x30941a485df0ba2 0x182c39f8819193e 0x5ac080850f02c2) (w 0x13de31386928867 0x164427d864f0d06 0x5842b0860b17b6 0x10cc3c6816b0202)) (q (w 0x2e43ce845f0ee2 0x1a4c31384ba8867 0x193c05c878d04c6 0x10cc3a981610c16) (w 0x13ec22f877102d6 0x13aa22fc16b02c2 0x58440c8c250526 0x117c0b584330ea6))) (q (q (w 0xaea0b0c16106ca 0x1e5c05c879d0a9e 0x1d6a0b5c16113de 0x183407c82bb984e) (w 0x117e26f84dc8867 0x8042db874b1a35 0xcc41ad88a7116e 0x1e6439f843307da)) (q (w 0x116c2a789970f1e 0x5843cb89ef19fa 0x80622f80b90f3a 0xef4506833102d5) (w 0x1e5c3ce854f0402 0x1c8a0b5c0b902c2 0x26f40a98591181e 0x193c3498627197e)))) (q (q (q (w 0x5ac3d0836509f6 0x2e43ce854f132e 0x116c1b581610f2e 0x1744329416b81f2) (w 0x28cc411879e8403 0x5ac3c9849907db 0x14ca0b5c0b90f3a 0x140a219c229045a)) (q (w 0x177c20c445f8992 0x327c40c8c25092a 0x10661a9860d0202 0x12ee0b581550f19) (w 0x1e7c275c4991465 0x1e7426384cd0f26 0x14fe28485338172 0x125402c86ab0371))) (q (q (w 0x183464f82cb14b6 0x5840858351028e 0x12ec49d816b0f1a 0x27a420083608977) (w 0x139c1ee87a10c0e 0x26343cf850309be 0x12ec3ca8a331a32 0x1e341a8878f0f32)) (q (w 0x2e43ce855502d6 0x58629981610f2e 0x146429081830ad5 0x1006097846482d7) (w 0x17041608b530a61 0x1a7a25dc5c50882 0x53c41b4337866e 0x16dc60385910afe))))) (q (q (q (q (w 0x14ce30282630bde 0x1e8429989d30f3d 0x229c03145338f1a 0x1e342998339116e) (w 0x265c3c5878f0f32 0x5843b88a690f26 0x31f2299c0b90f3a 0x1d422bdc5c5088e)) (q (w 0xeac1d7819500d2 0x1e3c3cc846509ea 0xfda2c3c1610f16 0x1aec34d819500d2) (w 0xfde0b0878b0f1e 0x188c19e828705c9 0x33c09483f70b0a 0x138c2c3812f0192))) (q (q (w 0x1e6426388710a06 0x1e4c0b0878b0f1e 0x2e43ce877114d2 0xebc1e789768253) (w 0x1f1414483f70002 0x164c32f86590af6 0x131435786e918ee 0x2324284874d09d2)) (q (w 0x1e640948507156a 0x1e4c68c878b0f1e 0x1e740b0877114d2 0x4bc5d840018172) (w 0x1314281850914ba 0x1e3c3cc88568253 0x324230412f8a06 0x2ba436886a1088e)))) (q (q (q (w 0xebc12a83e100d2 0x4bc69380b5083a 0x34643c787990252 0x2e43ce84c50a06) (w 0x4be2c1825a8253 0x2ae43cf83db0252 0x265c29980010f42 0x1dc43ce879314d2)) (q (w 0xf142d040018172 0x1bbc370871106ae 0x1fa427284e1194e 0x1e642dc85b1045a) (w 0x2ca094c45b0f1e 0xd5c044806d0572 0x1b61df84ab09ca 0x6442db82370585))) (q (q (w 0x11e45728be304aa 0x1b841ab8475073e 0x1b43f484e1194e 0x116c3c787990252) (w 0x1b60b087710f16 0x225c20283ad13c5 0x95436681330da2 0x18e431f85b90c3e)) (q (w 0x1b426485810a12 0x1e2c3c78799025e 0x12643ca81610ee2 0x4bc61d406d8002) (w 0x4ac413845f0b32 0x12643ca84e71782 0x1e2c3c7879900da 0x1b600081610ee2)))))) (q (q (q (q (q (w 0x22605c84eb0f39 0x2243cf8a6900d9 0x605c879d0002 0x30ec4be83ff0801) (w 0x24dc107878f0f32 0x1e2c30d8b11098a 0x31ec27484e302c2 0x159465b8b0a80db)) (q (w 0x166c5f186090a1e 0x24dc53e859113de 0x43c7861b0c7a 0x5843c588a710e2) (w 0x150448585188113 0x16444f786090a1e 0x198c2de874a8167 0x17bc0598c770253))) (q (q (w 0x229c24c87930f1e 0x4a444740b38f3e 0x156c059856513de 0x126443887930002) (w 0x15fc04480b90f3a 0x4ce57f88f28253 0x335415e827f11c9 0x150c2c483d1031e)) (q (w 0x15942f780b30a82 0x16444f786090a1e 0x1e7c094855b1c2a 0x40b0878b0112) (w 0x22605c879d10e2 0x1b5c1f1809d04d1 0x8241b886c90756 0x140c32f85b71c2a)))) (q (q (q (w 0x40de87990a12 0xcfc19e80b90f3a 0x1b40b0878b0672 0x12643c980890ab6) (w 0x1e4c26380b90f3a 0xfcc0eb406d8932 0x108422f8be31876 0x209c095833d067e)) (q (w 0x139c3c787990ab6 0x2e43ce81610f16 0x2e43ce8a330f3e 0x140a036c06d0f2a) (w 0x1e7c266808989ca 0x2e43ce84731466 0x28cc266879e8167 0x4a605c879d08e6))) (q (q (w 0x2e43ce847307d9 0x46406c811c8257 0x140c23c83e100ca 0x1e74239855b132e) (w 0x4a40aa80e70172 0x4095878d00ba 0x8b60948cca823b 0x121c638822b0589)) (q (w 0x18fc2df8619142e 0x1e5c17c86030c7a 0x8b4391853505fe 0x1cfc2ad811d06b2) (w 0x1e840b0878b0f1e 0x11cc519879f00da 0x4a405980b90f3a 0x40de812b0f1a))))) (q (q (q (q (w 0x126426e87928167 0x1e7a08ec0b30f2a 0x4743c68ab918f6 0x12643c9806d0f42) (w 0x1e7208ec0b30f2a 0x14fa094c0b90ab6 0xbfc391412b8ec2 0x31433c82f9029a)) (q (w 0x1e4c05c80fb0232 0x140405987950932 0x4ac685879f023a 0x1b43d0853f0296) (w 0x2ce205cc73f0002 0xf8437e871b077a 0x17405c806500f6 0x181400081290256))) (q (q (w 0x1e5426f806d0f42 0x224a000c11d0166 0x8242da405d87e2 0x2942036c5b10b6e) (w 0x116c0ea40b3886e 0x10fc21680948173 0x1cc05580a3081a 0x35c5f540958116)) (q (w 0x25438a411d851e 0x5541c0837d023a 0x6da094c757049e 0x260c40882e1155a) (w 0x188430a861111a6 0x1a242f688b30116 0x5643ab89e70d16 0x127453580730016)))) (q (q (q (w 0x2eb41468bea8257 0x28fc20687d482c3 0x44c078802d0146 0x137c0a281471166) (w 0x260c1c28c7b011a 0x21424e87eb02c2 0x5643ab89e70d16 0x4a2016c12b072e)) (q (w 0xe3a016c02d01ba 0x29c2094c3250d16 0x260c000412b8322 0x6de18e800082c3) (w 0x2e4a116c3250001 0x96e1aa884b1306 0x19f2134ccfb1105 0x1892162c6030c5a))) (q (q (w 0xb86171865d0da6 0x6b461a81571911 0xb8e3bc800082af 0x7d2172c28b1855) (w 0x8543fa42ff81e2 0x13c402e431d9002 0x6ee12181ba80bb 0x66c192c9470471)) (q (w 0xe5e19f82310b3e 0xe7e0a1843b027d 0x1faa1d6c0f303e9 0x14c16543bf948e) (w 0x2abc000405380aa 0x6160c28a74879f 0xfb64138aa1118d 0x19821f9ca790ff1))))))) (q (q (q (q (q (q (w 0x1ed43db861b1ade 0x2fdc3d5868b0d12 0x13e4236803c87ef 0x101628785eb0ace) (w 0x3143d484c507e9 0x1ed4185849d0002 0x40b683f70f46 0x4b21fac4050302)) (q (w 0x16b21fac3f5093a 0x13b428d43f78d12 0x158c28785eb09f2 0x1ea221dc18d080b) (w 0x5dc672445f948e 0x12ae5e087b682ef 0x13ae24e849b0259 0x1eac52089af0001))) (q (q (w 0x17ac27587590936 0x13b63d485630a1e 0x12aa299c5631481 0x1ed42fe894f0d12) (w 0x143c3a2859109d6 0x13b424b87ab0ac6 0x13ac25587b48a7f 0x158c28787450b22)) (q (w 0x15ee27684970f56 0x19b22c3c4cd0c7d 0x252c2358467096a 0xc2c2c3857f0d3a) (w 0x13ac3da85eb0002 0x19bc5b7853f0f46 0x158c28787450cd2 0x1012233c4ed0af6)))) (q (q (q (w 0x604666851b0442 0xfd42bd8d5b08ce 0x13ac2b1850f0bd6 0xfd65fb84ed092e) (w 0x1d0c335862d02ed 0x5dc14b8e1a880b 0x4c005843b03e2 0x17ac2fe84051592)) (q (w 0x16945b783f509d6 0x117c2b1850f0e8a 0x5de27587b50002 0x40bb849708bd) (w 0x24e20bbc4eb0f6a 0x5dc3db85630a1e 0x1eaa0bbc4eb0f6a 0x1dca0bbc1770936))) (q (q (w 0xfd63d183f51b1a 0x1eac1fa87410955 0x1d142c881770936 0x13ac3da85630a1e) (w 0x127424d831c82ef 0x6cc58f8ba087eb 0x117622e8986880b 0x2e8434a868f17ed)) (q (w 0x19c4347445f86d6 0x17f40798bf7059e 0xa4c2b1850f0e8a 0xdac22f81f508cf) (w 0x11ae5bb88d688bf 0x18b45b789b10035 0x17ac2fe89cd11ea 0x10ec0f881ed0a1e))))) (q (q (q (q (w 0x163c61e443b8ef2 0x91c5fc86b48957 0xedc5ce858d0bd6 0xf9c1eb85470362) (w 0x143c2b185fd0016 0x3424d83eb02ce 0x101c4d3400d88be 0x143c3a285eb087a)) (q (w 0x10bc21f44078ac6 0x12d420380a6896b 0x29e2b1850f0e8a 0xea41fa80bb010d) (w 0x17ac00688ff1232 0x158c28787790002 0x123c326400d88be 0x17ac0d68c4108d6))) (q (q (w 0x193205dc5630a1e 0x62440243f596fa 0x32444ed89950b5a 0x1de445180bb01f2) (w 0x342b1850f0e8a 0x1c9a006c49d02ee 0xedc10c874f014e 0x146c1d480330072)) (q (w 0x1dd42f5818909f2 0x101423387030e8e 0x15245fb868f0ce2 0x143c3a2849d010e) (w 0x2a6435a40398ac6 0x119c6ef80390956 0x2fdc3a385490d1e 0x17ac239849d010e)))) (q (q (q (w 0x59c3bc85630a1e 0xe424d87be8073 0xfba006c00d02ee 0xf9c5d089190876) (w 0x158c28783f71136 0x2fdc344868b02ce 0x27d420283d68073 0xe40d885a70496)) (q (w 0x1f740ab4039892e 0x1c22053c1670ac6 0x23d42f3879b017a 0xf9c1f884ab03e2) (w 0x1de42fe8a4b07ee 0x1d1405380390d12 0x158c5fb868b0a1e 0x2c54640bb8bd6))) (q (q (w 0x23fc10e818d07ce 0x17ac2fe8b9d09f2 0x245205ec5630a1e 0x10f42a382c9058e) (w 0xfdc44d83f10872 0x17f41db84ab03da 0x143c3a287790bd6 0x2fdc344868b0ac6)) (q (w 0x55e1488293014e 0x1f4c1f389db0b59 0x1de405e815719de 0x29c01c868902ce) (w 0x2fdc345850f0e8a 0xe605d85eb0ac6 0x151c12384391065 0x29c05d803907ea)))))) (q (q (q (q (q (w 0x1d140068bf70d12 0x5dc2b1850f0bfa 0xe6344891a801b 0x12d2053cb3f05f5) (w 0xd4c0d140bb881a 0x152422d8852817b 0x55e2b385ed1006 0x200c0ab844f0001)) (q (w 0x199454d8aac82af 0x14240a5850f0ac6 0x116c00682b70bfa 0x7942f681570a92) (w 0x124c00041579006 0x55e23f849b02ae 0xe20bbc3170b0d 0x1d6429940398bd6))) (q (q (w 0x68e30985670a1e 0x1a3a0f2c5810c7d 0x2fdc32b863306d6 0x50c0a9882e8433) (w 0x19a442280c10292 0x1d645b786fb0ce2 0xa6415b850f174a 0x36cc319849b0c26)) (q (w 0x1274006821902ae 0x52210ec5670bfa 0x19a4422805b0182 0x27d458e86fb0ce2) (w 0xadc2878ba50eb2 0x127424d8613001a 0xa6410e85670bfa 0x8640ab8db30c66)))) (q (q (q (w 0x257c31981a280b7 0x16c00085670bfa 0xce45df405b893a 0x55c4d184e7001a) (w 0x16c24e87f50b52 0x17f40d1895e80b7 0x20a4c5671402 0xe40ab8149117a)) (q (w 0x16c3de8a010fea 0x2a6c38e405b893a 0x33bc0aa83e7048e 0x17f42f5850f0eb2) (w 0x159c02d845b1402 0x11744df40398072 0x159c0a4c4c50616 0x116c0d1421980b6))) (q (q (w 0x257c02d821d8c66 0x159c2fe82190002 0x50c0a5897c8433 0x19a40d180c11b92) (w 0x2fdc3ac86710cde 0x55c2f5850f174a 0xadc2fe821915f6 0xe422d8567001a)) (q (w 0x254a01cc05b0c66 0x116c00680010502 0x8744af40c18c66 0xe406085670bfa) (w 0x30741f4403980b6 0xa7a060c5490ebe 0x25320d1c0d1117e 0xa040d142198096))))) (q (q (q (q (w 0x342b380c10002 0xc742a485e91236 0xe602d845b0072 0xa0415f82190579) (w 0xe624d803880b7 0x3064ff8a8913e9 0x262a0d1ca470001 0x68c14681ff030e)) (q (w 0xfac22c8bf70cda 0x1694009800b19de 0x158c5d28b6f1592 0x2bec0ab85eb0a1e) (w 0x1efc3de85491092 0xadc2fe849b093a 0x68e0908039001a 0x1fd410cc68b17ed))) (q (q (w 0xc7210ec1a3093a 0x126c10e845b0432 0x1d0456a42198346 0x17b42878563174a) (w 0x18cc00682b70bfa 0x87624e849b0072 0x127424d863312a5 0x3410e80010502)) (q (w 0x27b467c89e6843b 0x1a245e081568497 0x8745d28bf70b22 0x27fa0d1c2190346) (w 0x1274677421983ee 0x158c28785eb0c66 0x16946cf866c843b 0x2fdc24e84590d1e)))) (q (q (q (w 0xdac0908039031a 0x2e9428785eb0346 0x19d4060412187d6 0x11645da86310cee) (w 0x16340c382971296 0x3415b812103e2 0x4c5d285630a1e 0x13e2009c3eb07ce)) (q (w 0x58c10e80131086 0xe400682b70bfa 0x158c28785eb0c66 0x2c0b14013974a) (w 0x143c2b18ba50026 0xe400682b70bfa 0x228c18e400b8936 0x126c0058563093a))) (q (q (w 0x54c70b83748027 0xce41b583690296 0x18d40d1801302ae 0x17f400682b70a1e) (w 0x2e9401c8563086a 0x123410c82468183 0x17f427f8ac90b5a 0x340098039056e)) (q (w 0x2e942b1850f0182 0x52c54d40c18936 0x2504123826306ea 0xe42fe849d063a) (w 0x4c0ab83390016 0x3041f881a3001a 0x126c5d285630a1e 0x3634282ee8017))))))))) (q (q (q (q (q (q (q (q (w 0x4e04683670289 0x1e1a01cc0111c4d 0x9940e640c18622 0x30606087748243) (w 0x28f20abc3110f7d 0x1efa00dc01b002e 0xe20b1c7bd0a92 0x135400d4017802e)) (q (w 0xeac61d403989a6 0x68e3ac8cee831b 0x379210cc333066d 0x16da10ec45509e6) (w 0x126c3be424795da 0x2c3bf8391052f 0xb262c08356858f 0x1da217dc49d0ef5))) (q (q (w 0x1cec16387890d12 0x2c3bf84431042 0x13d214bc29705f6 0x316c64542c79706) (w 0x18f44bc85bd018e 0xbee140831718ae 0x131c49d4337899a 0x116c14b849e86d3)) (q (w 0x9443178486876f 0x2344c18579175a 0x156c0a384c10e42 0x291c000815501f6) (w 0x1cec1ac8ab90f0e 0xda426382970f0a 0x313a1dbc3b70c0a 0xbe44c1863d0c32)))) (q (q (q (w 0x14d43dd877f13ae 0x5542ad84c10e42 0x137c17d800110fa 0x1df453d84cd0fd2) (w 0xa5c3c2873b0eee 0xedc3bd8499076e 0x2bdc51642fb8f12 0xf5e2668786876f)) (q (w 0x2ae43be80031281 0xf5c1f7c2970f0a 0x1dcc27d841887eb 0x101627e8ce087ef) (w 0x86c37f89b70ef5 0x6cc29b8a470526 0x30945d185ff0f72 0x296c6d780011032))) (q (q (w 0x534390857301f2 0x294c3c3873b0296 0x142430383530d06 0xc5c01d80008437) (w 0x206431e8a9105f2 0x86c2e585df0c32 0x11f201dca530f0e 0xa7c2de80cd12d2)) (q (w 0x206418b827f0c7a 0x2a0407c87870002 0x1dcc01d84df07de 0xee1fb877d07ea) (w 0x37da10dc4fd1441 0xbec01d43ef89fa 0x34643be403b8f12 0xa5c0a7877485f7))))) (q (q (q (q (w 0xfde272850687eb 0x2203c30b137d 0x3844076428f851e 0x3b61b983770456) (w 0x1dd41988aa50bb5 0xa5c3ba8c17052e 0x1dfc054863c881b 0xa5c060877d0016)) (q (w 0x2a63c3849b07ae 0x16040ba86bb194d 0x26fc6a68d4b019a 0x1e043bb8a070152) (w 0xa5c060877d0eea 0x1e1c24d83d707ea 0x1384272821e8153 0x2a043b981e50a0a))) (q (q (w 0x1dd43c08777081a 0x2a4000877d052e 0x126c1eb83f50182 0x2054c2970f0e) (w 0x172c54140c18e52 0x91e2cd824683cb 0xf5e40980030fdd 0x20bcc1790001)) (q (w 0xac400042ad855a 0xb4e16980008563 0x2157c2af0001 0x38400043238646) (w 0xace159800081c3 0x2155c2ab0001 0x35c00043f58bee 0x37606e800081af)))) (q (q (q (w 0x2206c5ed0001 0x5fc00044198be6 0xa2e145800082ff 0x2197c299065d) (w 0xa3400042a7854e 0x6060c08000851b 0x20c3c1870001 0xaa4000418b8316)) (q (w 0xca619480008553 0x221ac96f0001 0xa6405f443b925e 0x113e3c88000817f) (w 0x2018c0310001 0x1c7c00044599502 0x117e482800088bb 0x2233ca4f0001))) (q (q (w 0x28d4000446b93ce 0x11fe51c800088fb 0x2243cbd70001 0x216c000448d9626) (w 0x124e57a8000891f 0x2255cb570001 0x29ac000424f849e 0x13ae5e58000896b)) (q (w 0x2276cbeb0001 0x1cf400041ef83de 0x13e6577800089e7 0x227fcc1d0001) (w 0xa645d745059872 0x38e07180008a67 0x229bca590001 0x2e3400041fd83fa)))))) (q (q (q (q (q (w 0x158e66780008a7f 0x22b3cd030001 0x34fc000457390e6 0x161e44f80008af7) (w 0x206dc0db0001 0x2eec000458d98f2 0xd7e14c835e8b3f 0x210bc2170001)) (q (w 0x35b400045a99242 0x9f613e80008b5b 0x22dac63b0001 0xa644b845db8bf2) (w 0x17ce47880008bdb 0x214cc29912a5 0x201c00045f793ae 0x17f645a80008bf3))) (q (q (w 0x2042c0850001 0x2674000461190fe 0x188653a80008c27 0x2172c2e50001) (w 0x96c000402d805a 0x4a6094800084b7 0x20c2c1850001 0x92c000411d823a)) (q (w 0x1fcc00587ec8003 0x4862ae81208497 0x21da311c2f91509 0x18b61c58625836e) (w 0x18c61c98b030231 0x1b441f083c30d41 0x18f431f861f142e 0x18ee523831c8c6b)))) (q (q (q (w 0x17340c7888b0a39 0x5b42bf85b707c2 0x2a543ed81cb0752 0x99403783e30242) (w 0x4860de855b0c1e 0x148a0e5c8c71005 0x13dc33f4523867a 0xcda27bc6030d06)) (q (w 0x1fe219bc2b70f4a 0x179a326c24b0a92 0x11c22f3c62f051a 0xecc2f282a702d2) (w 0xa9e2d184f682d3 0x1bbc60b82591a51 0xc5c4df43b3829e 0x8562a482148c9f))) (q (q (w 0x19762e485d90561 0x125205ec6870179 0xffc1a5466181f6 0x1f6a331c46108ca) (w 0x1fe2332c5610c1e 0x140c5c184df189e 0x18642dd863f142e 0x89c40084cd0c7a)) (q (w 0x1d5c17c8161045a 0x9bc4d046198fa2 0x52c489880084df 0xe361c6838b0d0e) (w 0x9045b081210ffd 0x7fc137872d071a 0x61c2ef828d069a 0x186415582af0ae6))))) (q (q (q (q (w 0x1df407085f50eae 0x15740e641218a0a 0xaac0b6826500de 0x14f4396426f81c2) (w 0x62c38a8c5504de 0x9be07082ab0bb6 0xe363df85050efa 0xbe409084cd0395)) (q (w 0x1efc1c6822d1002 0x1ffc24e87ea8243 0x86610c8d608397 0x1ffc4d1892b0f7d) (w 0xfa20e9c1d3071b 0xdf408c82cf0526 0x1ffc1c6894f070e 0x35020e9c0f903a6))) (q (q (w 0x18541a785ff04e2 0x74c4a78117021e 0x74e1c687ff0eae 0x138c2748c3b1809) (w 0x28c42c18581069f 0x1a24401855115b6 0x1fe43e887fb129e 0x1eac1c687ff0016)) (q (w 0x1d2440041d383a6 0x74e3ff838d03a6 0x1d5c1c6868b1a79 0x160c1a7437d8ffe) (w 0x68c1fd85b11462 0x1fec2a88569093a 0x1eac2ea85c90fa2 0x164c1be88010c02)))) (q (q (q (w 0x74c43d800b0ff2 0x98446241a38ffe 0x68c3be81530e5a 0x55e0aa87bf02ae) (w 0x1df40aa85570f7d 0x74e0a9872d0346 0x5b40cb84350f55 0xbe43be81cd1202)) (q (w 0x98400587f906ee 0x156403781d30efa 0x1df43ff800b0ff2 0x5543df814b0346) (w 0x200443681530e5a 0x13144d1415782ae 0x24ac4d141d38ffe 0xc7c0ff42618ffe))) (q (q (w 0xb41ca845d047a 0x7bc3458129045a 0x1efc0ab81a30eae 0x1422094c7ff04c2) (w 0x534094880103a6 0x1efc3ff802d0e5a 0x24c48a402d84c2 0x22cc1f589d104b6)) (q (w 0x61c0ff861519de 0x1d5c22d85f70316 0x178c20682ab023a 0x1a2401684ed051a) (w 0x4a413087bf0ffe 0xaac14681cb0952 0x1efc0ab802d09da 0x212a016c7ff04c2))))))) (q (q (q (q (q (q (w 0x332c39640938eae 0x74c0ab809308d6 0xc8c3ab81291002 0x24e13087bf005a) (w 0x200430d81d30c79 0x1faa08ec8030252 0x1a2408e41298242 0x1ffc01682f90126)) (q (w 0x36e2016c2610f7e 0xa64345839304a2 0x2c3fc859308b6 0xa0413087bf02ae) (w 0x72c0d1877d005a 0x1a2467a40938ffe 0x1efc0ab80931006 0xb4068828104c2))) (q (q (w 0xb46cc87ff0396 0x2c3fc81a30efa 0x1d7442a40938ffe 0x9843df81570d16) (w 0xa6208ec7ff0c02 0x474400831711b2 0x24c3d5835108b6 0x9843df802d0396)) (q (w 0x2f9451488b2805b 0x1304458872d0ff2 0x31406887eb099a 0x1d5c17c816112f2) (w 0x24e01681bd0fa2 0x476119823711dd 0x336450b84a50a4d 0x1b442c0841f0dde)))) (q (q (q (w 0x130439641578b06 0xd64049838b04ee 0x200c3ab8d0b1002 0x315c30f8be08127) (w 0x141424f41a38c7a 0x9ac1c5832f0397 0x183c04981ed03ee 0xd643ab8d0b005a)) (q (w 0x1b6c1a140939006 0x7144ab41d383d6 0x16da0f7c0b5083a 0x8ce2ae8255023a) (w 0x8de17c87d11431 0x157411b81ef01a9 0x8cc14082f9053a 0xf8a0f7c02d0efa))) (q (q (w 0x71426486e30762 0xdec2dc863f0da2 0xa740b8823303de 0xd643fd838b05f2) (w 0x1df4140862b0aba 0x1b8c16441ef805a 0x2a7c16b86d102ae 0x1d5c3fd86650e5a)) (q (w 0x16dc3f585f50fa2 0x8cc2ae82510b72 0x273c0f782810c56 0xb4049877d1006) (w 0x2564073863082af 0x1fe44bc8197018a 0x1a1c1c782f9089a 0x1d5c2ae81571002))))) (q (q (q (q (w 0x24c3be880306b2 0xd0c63e4157805a 0x1b6c09087eb0192 0x16fc36881eb0d46) (w 0x133431e86df15d2 0x58411682271002 0x55c1b587fb05f2 0xa344fb41eb8eae)) (q (w 0xfd4287805f055e 0x65c08c87f90bee 0x7340e38065031e 0xaac128816d0426) (w 0x3140f581c78716 0x1d5c0ab855d06b2 0xb4049877d1006 0x15741ac81c683d7))) (q (q (w 0x71e016877d0eae 0x18f42de86970251 0xbe41168801099a 0x1faa094c36b038e) (w 0x7ac09480e10172 0x24c016880302ae 0x4640328bce8127 0x1584215872d02a6)) (q (w 0x3840b6818b1166 0x9bc17c802d0242 0x14f4215872c8253 0x192419641578e2a) (w 0xee410b80e30442 0xac4146828f02ae 0xbe4094847f0c26 0xdac07083f504de)))) (q (q (q (w 0x19242c741298242 0xee410b80e30442 0x11fc15881690c26 0x117a071c3f50302) (w 0x235440082511af6 0x1c545f2872d0982 0x13fc17c80e31166 0x4a43be818109d6)) (q (w 0x38e09080e10eae 0xb2090c28f055d 0x252071c0e303aa 0x1ec443a412982a6) (w 0x88c020415792f2 0x1ed20b4c1890a42 0x13343274189862e 0x7ae12a8d72838f))) (q (q (w 0x20020f7c4bd1a19 0x22f440e4217838e 0x114c22880168443 0x88e2ea8b2e802f) (w 0x11ea11bc89d1039 0x13942ca83cb13c2 0x9be273886884c3 0xa660a789130f0d)) (q (w 0xcc41b9830901b5 0x1dd40a7873b1756 0x36e0018785052e 0x53c06d889d0f11) (w 0xc3c282970eea 0xb2610a8a7a81b7 0xb22196c0490d49 0x1dd401d84e70fd2)))))) (q (q (q (q (q (w 0x1df214cc0030532 0x1e1214cc2990932 0x2a2164c299092e 0x1df414c878501b6) (w 0x17ec00640db8592 0x36c26a8404801b 0x1df41c88788865f 0x1e14005877f0592)) (q (w 0x162420242c98532 0x1e14164832f107a 0x1e1405480db0532 0x8342d940db8532) (w 0x836183825f053a 0x97e44284bf164d 0x97a14cc3830b71 0xb8a0ebc1d70b06))) (q (q (w 0xb2606d877b148e 0xcbe06d88c30ef5 0xdbc2bf88f9188d 0x25842db85090b62) (w 0x2c287814907ea 0x36c3bd8787098a 0x52417143438b22 0x1dd406d877b0f0e)) (q (w 0x18e45908788869f 0x25841ee436f926e 0x15fc1bdc5190752 0x90c0a483f506de) (w 0x150c1de834f00c2 0x137c3ba83430a82 0x2c304850f065e 0x36c3bd8787098a)))) (q (q (q (w 0x17144e081468687 0x22144be874b0296 0xd5412287731616 0x1ddc3c0822702b6) (w 0x24dc30d8b11041e 0x36c3bd803b098a 0x143c2a18061031e 0xeac200434f8592)) (q (w 0x164453e8c3b12fa 0x83c1648773069e 0x138c27489371622 0x13141a1803b0c36) (w 0x137c3bb87810f0e 0x36c3bd8609065e 0x15fc1fd82b48593 0x13a44b08e1518ee))) (q (q (w 0xcbc3bb803b09c6 0x17bc31980db0f0a 0x8242ad85b6856b 0xfc1dd83fb0e0e) (w 0x38542bf85190a36 0xcbc3bb84e309d2 0x17bc31980db0f0a 0x2c28782c90b22)) (q (w 0x19441af845e807f 0xbbc4b085b10afe 0xad401f87890b4a 0xcbc26f873b0b22) (w 0x17bc00586090a1e 0xd7c328403f8592 0x1840ff82e30b16 0xbbc1ae84f70486))))) (q (q (q (q (w 0x137c39d87890076 0x330c2f7800b065e 0xdea030c50f0a86 0x143c2a083bd0bde) (w 0x2c30482c9007e 0x56c15e87728487 0x385413f81ff0cbe 0x34ec4728629043a)) (q (w 0x90c2bf858b0b12 0x150c1e8818f00c2 0xb242f7803f0a82 0x1824287832f0e76) (w 0x1dea01fc00b0f0a 0x1dd40a780db131e 0x4620adc03b00c3 0x1dd210ec07301fe))) (q (q (w 0xb8c06d877b03e6 0xb2c29d82ba8487 0x42c30484df06a2 0x90e01f832f0486) (w 0x1e0427184e900c5 0x56c3ba832f0eee 0xaba031c2430ee6 0x75c17c89f1018a)) (q (w 0x1e0413f85c5050e 0xf6c12187730eee 0x29f4211861b1b02 0xcbc06d877b02b6) (w 0x57c36741d787ea 0x12c0d086c10de6 0x75a0afc2bd057e 0x3604211815f0502)))) (q (q (q (w 0x1e041ed861b14fa 0x1dec292832f0eee 0x90c3b9815b01b6 0x8b42f782ae8343) (w 0x9fc2e28d9503af 0x1e1c03180db0ef6 0x317c27a42b58342 0x31415dc4e918e2)) (q (w 0xcbc3bb878103ae 0x6843c380630a4a 0xad415e82bf0096 0x1534121877302b6) (w 0xad606d877b007e 0x144c1e986210dfd 0x17941478653092a 0x137c11682b50bbe))) (q (q (w 0x3ec01f8609065e 0x6843c385ef00c6 0x23bc02d82ba80c7 0x18c41d88ef0096) (w 0x11cc19787770f02 0x1dec01f854d0a4a 0x90c3b9815b01b6 0x6860c5862080c7)) (q (w 0x20e215ac44719fd 0x31dc36483ab0dce 0x38542db8be30412 0xcfc19e84e309d2) (w 0x90c3b980630cbe 0x1e1401f854d02b6 0x1ddc3c0800b0a4a 0x11cc19780db0ef6)))))))) (q (q (q (q (q (q (w 0x2741e48070807f 0x11941f183dd0042 0x130c1d588c90d52 0x2f8c1048c770d92) (w 0x126c3c28e150b6e 0x1ddc3c084e309d2 0x164c2a880db0ef6 0x18e01f832f0efe)) (q (w 0xb6416f8641079d 0x112459187750ee6 0x164c06d877b19fa 0x31c468440718efe) (w 0x164c2a88209848e 0x164c10442438efe 0x1c412180628413 0xeac1ee4063807e))) (q (q (w 0x90e66885b680e3 0x146a15dcd130169 0x215a164c519162e 0x1dd216fc4b90986) (w 0xb7c031803b1252 0x11cc19787770f02 0xee06d877b00c6 0x349c2d8850b11f5)) (q (w 0x34714856b1706 0x1dfc26f873b0bde 0x108c0318789007e 0x2d62031c03b065e) (w 0x14b41f080fb09a2 0x1e142aa85090296 0x18c3c380a9098a 0x1dec01d8423083a)))) (q (q (q (w 0xfc3bf832f01b6 0x36c3bd82fb0077 0xfc0548784807f 0xee06d803b1282) (w 0x125201fc18b0749 0x18e3068457020a 0x5d422283ab0851 0x12c41d40a98056)) (q (w 0x95c05a404b91de 0x1ae434f86cb0a06 0x35343a5854d02ea 0x16f430e861f0292) (w 0x101c069830b1622 0x2d42df8c56816b 0x136205ac30b1622 0x41606d803b0c66))) (q (q (w 0x338a0a4c65702b5 0x20e4223804901a6 0x1d2c038846507c6 0x21c405440718756) (w 0x1b14105894508ca 0x1ddc3c080d112c6 0x36c3bd803b096e 0x57a054c1490f12)) (q (w 0x7a416c8b0b033a 0xdac1e7831b0ee6 0x8543be87770f02 0x382a069c0db0ef6) (w 0x1dd40a78d2912d6 0x16e2069c78101a6 0x814107815b92c2 0x13d4054810501a6))))) (q (q (q (q (w 0x1b6437785bd0b8a 0x111423283ab0dda 0x12dc43887810d2e 0x1e2406d877b0076) (w 0x56a069c7770292 0x47c09c8211040e 0x34a460b411f83ce 0x1dcc1e787750273)) (q (w 0x1adc069811f0696 0x11141d586ed0dde 0x1e0434b8465088e 0x41410a877d0eee) (w 0xec25b88710152 0x36c3bd81490f12 0x1dcc306843a81a7 0x1dd412d8142823f))) (q (q (w 0x135c0a5814f095e 0x1cec1fd88c91b4a 0x1df401d80fb0152 0x36c3bd8105042a) (w 0x5345d687208077 0x96c157898f051a 0x17bc054873b045a 0x36c3bd81050f0e)) (q (w 0x251c705415b8eea 0xce45f48b3f06ea 0xec0ad814f09ba 0x34c06280fb023e) (w 0x8543be87770f02 0x2a408287870bde 0x36c3bd81490f12 0xec14b80608077)))) (q (q (q (w 0x18649682b28077 0x167a054c5610965 0x34e2b0803b0a9a 0x220206dc17f0555) (w 0xea082c5491802 0xddc198888d04c6 0xc2406c87e106e6 0x4143d985491102)) (q (w 0x53c239899901be 0xfac21f80a4820b 0x3274093847107e2 0x184c23840a583ee) (w 0x9244ad8abf006e 0x39c0098145103a 0x1dc0a980f90f66 0x4e04681ed14be))) (q (q (w 0x26ec265867b0de1 0x29ca08fc0b70b56 0x19542eb82410476 0x20c64084710146) (w 0x47c40e8b33076a 0x29400984df05da 0x203c4cc886d0fbe 0x3c4073814f020a)) (q (w 0x297c03b801f08e6 0x4e14d808d02a6 0x20c55f801708e1 0xa9c690401f8102) (w 0x307c40e833109fa 0x11c4220861312b6 0x20455f8037003e 0x1ecc52f80e706d6)))))) (q (q (q (q (w 0x256c40e401f81f2 0x2984136817f123e 0x175c31b836b0ece 0x10bc4e484731332) (w 0x23c4d280a3085a 0x54c239899910da 0x4f4455403780ee 0x4421f89a50276)) (q (w 0x460a98471076a 0x203c3ef83fb043d 0x4400b85ab016e 0x4c14d801f006e) (w 0x53c082899910da 0x1ecc2398a5f01ce 0x2bec10a401181f2 0x3ec00887fe8027))) (q (q (w 0x7e65d803a8023 0xcb201bc5630075 0x23e1f183dd0042 0x20b2052c491110d) (w 0x2d543d440f19b4a 0x47e26689b4820b 0x200a09dc4c70f51 0x151a09ec7f70a92)) (q (w 0x1eaa0a4c5431b5a 0xea0adc7a91a32 0xfc426b415f8302 0x2a7c13c417587ce) (w 0x79e307802c833b 0x30620f4c6870eb9 0x55c026803909fa 0x65c16080c70fd6)))) (q (q (q (w 0x1eac1408979150a 0x157434387d103d2 0x11341f98a6f05f2 0x137c71840398eae) (w 0x55e2d885910cfe 0x664297859102b9 0x25e452285c30f56 0xbe43e887fb053e)) (q (w 0x11341f98a6f044e 0x55a0ccc55d0eae 0x3443f5883f0afe 0xc9c1a680390332) (w 0xe62ae86870eae 0x1d5c6e9850d0531 0x12dc578857f0d0e 0x157401c85f1109e))) (w 0x2af 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,77380661164097658315481140),(1,139102516093015),(2,10847144930335655264275),(3,17614035657403322253988199937570127876),(4,1805979735667294212),(5,2040039),(6,77078356174464369454448802),(8,9335169477027480666177),(9,69824827531319),(10,1884323),(11,117112150016204),(12,68725181480980),(13,14631420108),(14,51130982113313),(15,130857387352104),(22,14362280022),(24,103363288014900),(26,66800826099900788803485832),(27,103366374359080),(28,5172640911275707004367616566796329),(29,1376296),(30,9003056067342853505173),(31,7785269182114187755572),(37,34088551882759),(39,423386197420032007),(41,104465886683271),(45,3173222820734921252885),(46,9445881518899636953303),(48,604171565252566992884712636468),(49,999917328065290387),(54,272378849014214477747600031760),(56,2109623166356255015632597064106037),(66,16912449588),(67,136903426236500),(68,6174728271),(71,15089905064043484454930),(72,32038969437732522441342982),(73,7896075746245157240887),(74,96767761850503),(75,9076838540038198648975),(76,88253614212431009995194372),(79,76774685675334888236171406),(82,631414407583770546413858341030),(83,314468810017930061362248458272),(84,544961945942671367),(89,15436669071),(90,309517049750148608217040986152),(91,6107619360),(92,14362288213),(93,16040730765),(94,9408979022450968158381),(95,100067571884085),(96,1121499673590276148),(97,139649050722388),(101,50583239565331),(105,954866483216588852),(106,6308683829),(107,10000425012),(109,846769648611401780),(110,10000310324),(112,14295408692),(113,14362001460),(114,118209782268051),(118,17614096554156082120668584334258864148),(120,5172640922157072515711032884732066),(129,1117010915222388856),(130,1135023666544484406),(132,33551491928950896100589612),(136,138551351550127),(141,12818325564),(142,61026586763311),(143,16913170525),(144,1098981673104728116),(148,11812348039),(149,3837170492802037260324),(150,1139528367697477686),(151,8388976681),(153,17614380569794185185865211228478169106),(155,27112816739),(156,14905541226988472598572),(157,116560447119414),(158,1144053407936053374),(164,631423777533779945867128914054),(171,5172640911276444892144963458342953),(173,963886880704634934),(174,1148557009173881015),(175,11073388584),(176,869298643609600052),(177,1139528367697559616),(179,163),(180,73752813807614341028053125),(181,74962403890190950157811845),(185,4362510377),(186,14832795855),(187,8389492789),(188,95119098552372),(191,92919806599220),(192,11342749748),(194,103365703934004),(195,11611185204),(196,1135007165749575733),(197,11074052148),(198,21103644591358426182450996003482296364),(201,65799321355020657353726916203624054788),(206,9445602264933461147793),(207,262460819745340580137078677510),(208,12617556020),(209,20771337597356400662571190830609244164),(218,1153027619224346784),(219,106115422822452),(220,1035923583082487942),(221,1035932929870848134),(225,896276805966422054),(227,8389042196),(229,1117010368285450292),(231,1035933475532513344),(233,38085074315869460088864812),(234,14363033721),(235,1139516820543406132),(242,138004548583588),(243,16711860310),(245,57181517242409),(247,32039965665502441817620524),(249,5704785973),(250,9798992004),(252,633902378396380563593334374560),(253,67625804152854),(254,1148518521434718260),(255,102266259734690),(256,9335178530961013309619),(260,69825968529455),(262,4058752106315032969261),(266,8322211925),(267,1135024759613333524),(268,262462935697606831461552660484),(269,77078245480468785201938582),(270,968361890748178567),(271,262470492037476332793661677600),(272,1144050653183541301),(273,1148548762098712766),(278,139101174472756),(279,468430990793498671),(280,30239925592079),(281,544965795038748713),(282,30240126828564),(283,1144050652847726624),(289,7121298999745918648424),(291,69827176497199),(293,116556286443604),(295,1153027618351751220),(297,14905446628855638204448),(300,35737148137504),(301,869299742315806772),(303,20771337580030681127386425495774412844),(304,57181517570127),(308,119688342092281750057385992),(311,69826371051542),(314,571986635831251618216702820497),(318,14295523380),(322,14647106643980540108804),(325,12282388532),(326,12550823988),(327,12013690932),(340,103914923008052),(341,103365100077108),(342,1098981675118133300),(343,1098981675118002228),(344,1098976176620339252),(346,549493036313665555),(348,51682885427219),(349,495453139991388205),(354,9445881510652762874046),(355,32040334690470204018950150),(356,9003074085040837247110),(357,104465886920854),(361,1107989974219931700),(362,42374213577181429352227435052864430230),(365,33539064520726),(366,1335399),(368,37481238784529428497416236),(369,15503646772),(370,117110270623796),(371,105016045478050),(372,37480722181105478468485164),(373,9408947481311798935702),(376,68727664451629),(377,860288146155643045),(379,1139516821147631763),(383,10134536324),(391,68727664549933),(398,138552828133500),(399,102816216842384),(400,1827037),(401,106115557072948),(402,38387453335714109019439118),(404,139100905906228),(405,32989040254995),(411,562997785868541992),(416,1432213955031851062),(418,106115690905654),(419,311992928795593608199726792726),(420,8523265057398753345686),(421,21103644581454906052675932435790618668),(422,1148524020670759074),(427,1459223459510452294),(429,105015642783906),(432,262474723905083831994141950018),(436,1826901),(440,4575283464424686731308),(444,1108003718115508390),(447,57178698678317),(452,6912925764),(456,8523669591),(459,572013781216280623),(460,15053011587991498956848),(461,67),(462,2150145892881106406623418683408388),(463,932349587209011350),(464,100615448461398),(465,1099002567047127213),(467,963850594338021462),(470,100615448477828),(472,1459212463857246212),(473,2576128490155799620174094575042601),(475,468408999554179094),(477,116561924366468),(479,963886876879142965),(480,8389353559),(486,468430991934283783),(487,118210453495860),(490,2150192938230668126140092297814082),(491,558512881428783188),(492,126457663250566),(493,8389304397),(495,468422195505823751),(498,15053020595190753755202),(502,58337164770965571198763100),(503,9408771827179080302737),(505,1139537163924217958),(506,2007092),(507,5839118368),(508,453124442385403416657292615750),(517,137997098647612),(521,9003074081741362987149),(524,16980549684),(528,8523538511),(531,140754602696880),(536,7637744768020833730696),(537,468430990793383983),(538,1098981675453677620),(541,9076897063189559279668),(548,69826370822199),(549,1826881),(550,9408979015304142626978),(551,9408978994411341086772),(556,17114259508),(558,1153060604707446836),(559,1139514621251829812),(561,5704802357),(563,1107986125392363572),(571,572013781216206870),(574,124807187562548),(575,124805576818740),(579,92918665863220),(582,134698496589876),(583,1148557007965921332),(585,1139542110049198132),(595,91813382119477),(596,9445602263833949544608),(597,9445687834968802623504),(602,1121500773101920308),(605,609133602643964089856338354214),(608,1024017),(621,16913244367),(631,8389238816),(633,81922609545268),(634,3911124121526621863942),(635,77078171657476889632047294),(636,100616321007668),(639,11342602292),(642,117110941753396),(646,1319004),(648,76473782561665268489617573),(650,12953510054),(651,824228557777330263),(654,129757942939812),(657,21103644531930654356122563617545666566),(660,562985691240636452),(661,59380607754257),(665,116558232870965),(666,3837386685925653020688),(667,12282011700),(668,963883583311110295),(671,864760401983094836),(674,1071984270166769830),(676,16979255381),(691,77380661164101506740518964),(694,212945636320753039272520499204),(697,135802303709236),(699,105561505751093),(700,106115624304816),(701,1148557006153785396),(702,6752080345311889571927),(706,980486898419909052674674737193),(707,77380661434346621575004212),(710,1139538264241578036),(711,138554371571884),(720,13503584176538181550126),(724,58336906543590480477749300),(726,77380587633858429014261812),(730,1067465274826399796),(745,1130507972356915350),(749,117110606028852),(755,77078097897519442973646900),(758,9298276022413487939634),(761,1139508573870653492),(763,103364026220596),(764,1139534963693428788),(766,968374536339898420),(776,137999716352052),(777,116009483796532),(785,103909553528885),(786,869292046204289076),(789,562979093835259945),(790,58337681405923516860334132),(794,170158797841011781563495353340528244621316),(795,7859051647112414560389),(797,1135024768069312565),(801,1139548159443697837),(803,131407076188334),(805,14905446623357811671084),(806,9335088446873300566118),(808,76473708774693921453768892),(810,56631157776406),(813,876630),(814,135800693096500),(816,1108007568553951430),(817,172881555277442533867509609379641036210196),(818,134148539097105),(821,1148555905367113890),(822,77682892848727232232439986),(828,563000536660934676),(831,1153061708313116862),(832,477429393686798391),(843,5704925204),(844,1769950938648330244),(845,1787965337157812228),(848,1823994134176776196),(850,1842008532686258180),(851,1044962120432017574),(855,3252503),(857,139104663568468),(858,5172618633494152180603390147264674),(861,3252517),(863,66527634661417),(865,3252519),(866,414377898989232148),(867,3350823),(870,1783483730447679532),(871,14499618272979467206722),(872,1819512527466643500),(873,1842030525603495980),(874,4362567721),(879,8389361709),(880,3252549),(884,3252551),(887,14942340130748496445506),(888,14610298737421724516418),(890,16913375373),(891,140204712665261),(892,869298093988085922),(896,954863736451006548),(899,37480722203628425615786028),(901,2150098843603716459575852614696964),(903,1143994578694602878),(905,17613609736706072651375553358132822020),(906,963850593599782998),(907,819735405523927094),(920,6752183940747769995358),(924,139101174259764),(938,9408965514402811355326),(941,999917328870719671),(945,8560329705974398378119),(946,68726725238869),(950,633902378470284644474674446456),(978,1491011),(984,468396903785209861),(988,8523265060148270612625),(989,87970863521927),(999,1117012568181407864),(1003,1116993323036344440),(1004,8523849815),(1005,1117026854986129425),(1008,1116972980930379896),(1010,9335016377178527531072),(1011,50583239761940),(1012,1024094),(1016,3136266277794537988117),(1022,69825297080375),(1034,32038969464754120205443078),(1036,1148524020133937302),(1040,56631157776466),(1041,1024065),(1042,1035927977974374454),(1043,69827377741886),(1044,51682885672982),(1045,3837386691972967055367),(1046,77078356178955873983930530),(1047,113260906021007),(1048,1071984270166614182),(1049,74357129229051205103542439),(1050,1153061708313116883),(1052,12027745566500739203140),(1053,34088551882774),(1056,50583239294995),(1059,119859049816219),(1061,106115691282594),(1062,571993285661066193087746924678),(1063,9408979022452780179644),(1064,1153027620096778402),(1067,311992929939422362203222278210),(1068,1148524018187550862),(1070,66527836299312),(1071,1157494381789249600),(1072,140200014823574),(1073,140200014921878),(1074,118210453495986),(1075,7084351447509968093238),(1077,1148522370866495638),(1079,8523849793),(1080,8523579471),(1082,3173137230899041058820),(1083,869296994543542434),(1084,76473782561643820227100704),(1088,1116974629257904180),(1090,262470492037476332793191841836),(1092,9445881505701604622486),(1096,4649056922774018629678),(1098,105007722922016),(1100,9408911456361728368806),(1104,1148522920622260386),(1107,8523571262),(1108,116010759012502),(1110,106112939622536),(1111,140198672515126),(1113,10134519894),(1115,8523472958),(1116,9408884439714182652111),(1117,6174547985),(1118,8523849781),(1120,571992890495279136),(1121,770133),(1123,69827377725500),(1124,5704884256),(1125,9482747966750613733440),(1126,32989040255012),(1127,77078097897519443577815218),(1128,727940178971566247381821734952),(1129,76774685648313290471948430),(1133,2843685336058022055627456380971875803604467846),(1134,8560329651539981877303),(1135,8523538497),(1136,954868682508107837),(1139,8389378065),(1141,1826941),(1142,35737685065760),(1143,34088551882790),(1145,32039855016569794759639046),(1147,9445881522749001416894),(1150,262470492258846274375257702404),(1153,9076897086833086128283),(1155,9002970490152766570589),(1156,5839167508),(1159,631423777459952417382086213782),(1160,105007051849766),(1161,1024032),(1163,963886881375723584),(1166,69824827531334),(1169,1139538264241840292),(1170,572013783363805225),(1171,118210252169382),(1172,753729),(1173,696385),(1177,1107991623487602838),(1178,16912310364),(1179,69827377856604),(1181,1826908),(1182,1099005867595431973),(1183,73753035303663852841246770),(1185,68723839148064),(1186,5704925237),(1187,69822679752751),(1188,35738154770464),(1189,8707908162163903733966),(1191,140754200477865),(1192,9408965512754617868478),(1194,1134987380178100348),(1195,4697956360),(1196,30240126844950),(1198,136903425441876),(1201,414377898519330836),(1202,108308070047764),(1203,73753035303646265017598037),(1206,9408663734191759048854),(1210,100616052572296),(1212,32989040254996),(1213,562985691240636436),(1214,8389304352),(1215,468430989786751023),(1216,563009333223923732),(1218,68725651431484),(1220,91812912341014),(1221,9003056067342383816868),(1223,696352),(1226,1139538264241578148),(1228,1139547059529613432),(1229,382836208453361669),(1231,119861063303365),(1236,7600851279873414643848),(1237,563000536124137532),(1238,9445881522749001547966),(1239,5839167541),(1241,9194766406),(1243,1044959372659425413),(1245,69825163092000),(1246,1148555359906676919),(1249,1135033558458400855),(1250,68723168157716),(1253,1144030861973946421),(1255,68725181440053),(1257,8389304385),(1258,68726725247027),(1260,136902083248192),(1261,1044962119425319062),(1262,68725315903541),(1263,35738154696721),(1266,4058752127208035762198),(1269,1135033558257049705),(1272,68725181661204),(1273,69827176489054),(1278,572025879132741702),(1281,1318997),(1282,468430992404308006),(1284,4058752127206894788649),(1285,475422778704764485921533329460),(1287,69827377872990),(1288,609136323133165828765366542398),(1289,631425591586668718407416283326),(1292,4612176953672154447918),(1293,1148557007093506231),(1294,116559037759504),(1295,3837386689776091324457),(1297,4990022472863264745527480802885670),(1298,1076464776828543126),(1299,1148524020133937318),(1301,1035944471051493460),(1303,9076843046387410083975),(1307,1135007167360188469),(1309,140200551833772),(1313,56630687973398),(1315,8389304373),(1316,8191210148874247389329),(1318,131407076245671),(1321,1148557008100139191),(1322,572016533216559145),(1325,999899734335553686),(1327,136349576364152),(1329,1116985626119446648),(1331,954842291477291049),(1334,1117010369560707136),(1335,1139516821281816738),(1339,4362584081),(1343,17114259634),(1346,46733271162933),(1347,8523579479),(1351,76473782561597637853052960),(1355,4362584112),(1358,9076766473646993752159),(1359,869296994543485073),(1361,9335151500565008507053),(1363,11879170152),(1364,9150454357554480742416),(1365,47832917008403),(1368,6107603012),(1369,8523571232),(1371,9335178535351274184721),(1372,140204712845505),(1373,5192928284428571947153069450952824),(1374,5030587284512937039399664571416696),(1376,3837386691973973729321),(1377,968379483134885942),(1379,1117015317564457080),(1382,391843407506776071),(1384,9408979023552426025150),(1385,15905701992),(1387,876648),(1390,16912310332),(1391,38085074315869460290191404),(1393,8389484636),(1395,1004420927289540672),(1396,8389361723),(1397,9408965508355497582782),(1400,9408979022453853921468),(1406,68725651152941),(1407,468430992672219143),(1408,468430992672809039),(1410,1135029716073300092),(1411,29140078370836),(1412,98531291680774055551631366),(1414,8523702366),(1418,1004420926618452022),(1426,468422194566078471),(1429,571992889958408224),(1432,68725584339012),(1433,1148554259388268664),(1435,571987392802971689),(1437,8389378080),(1439,14942434715137905098818),(1440,14610393321811133169730),(1441,1004420928631717972),(1442,140202162446514),(1443,118208238616712),(1445,463904850171043881),(1452,54432000286740),(1455,1826848),(1458,463906499438460975),(1461,17114259622),(1464,9445881522747994783951),(1465,131407277514886),(1469,1148557006153900192),(1472,1099002564899086405),(1475,1076457629264707728),(1477,131398619373609),(1480,6752080356857969696855),(1484,76775866388575340004229286),(1485,9445881522748867059900),(1489,124807321936022),(1494,7121298999747663904913),(1496,52232909922324),(1499,463901001544704022),(1500,1810464),(1502,1148540513009492114),(1506,103908211408928),(1508,140200551743650),(1512,35737685082132),(1514,46733606707253),(1516,35738289143849),(1520,32038674249289998237212676),(1521,37782953658532082238308398),(1527,572025877991792695),(1528,257522358214909653379413229572),(1529,4362567728),(1534,77380661420850670529659086),(1543,60480119382033),(1544,138554371571901),(1546,8227716287866394304553),(1547,4362584124),(1548,633902377325937933076073472041),(1549,7932955736241568268438),(1553,752158319288533062),(1554,1148524020133838998),(1558,9150684068624542793892),(1559,8523849788),(1560,139654017433777),(1561,8818336396986193051784),(1562,1040435979809603750),(1565,2576128490155799620174094440783916),(1569,57180846399558),(1570,563017030610559046),(1572,77078245444448234050519202),(1574,927845989125062799),(1575,1148555359436914863),(1578,14295171158),(1580,16040902799),(1584,82473305383048),(1587,16644735063),(1590,12818325552),(1592,6979706919),(1594,770065),(1595,37480759160173565022142530),(1597,8389378133),(1598,10256777048639016419346),(1599,2576128491667288936085707345477676),(1600,1022438075987951764),(1602,262463237744553761983627837444),(1603,77380661434359820144066734),(1605,163426221028544491710826299398),(1610,8389378113),(1612,4058752127205888040982),(1615,118211661512887),(1619,14610298740171107565634),(1620,68725181481013),(1621,110621361560691085499023401),(1623,4464575966839121977352),(1624,6979690533),(1628,4697956359),(1631,9408965503957450809504),(1637,753681),(1644,311994441502579288907440308268),(1646,69825900970025),(1647,463901001746030614),(1651,864788446912544809),(1655,76171329691788980860321924),(1656,50583374045252),(1659,8389378139),(1661,57179772289032),(1667,68726724976693),(1671,572014334193680422),(1674,7382827053),(1676,8120885333),(1678,57179302404103),(1679,630816),(1681,262474118076930293647676858374),(1682,105007723020320),(1683,57180980633668),(1689,140754602934455),(1690,770113),(1702,563000534983155748),(1710,591804860204249767501827850386),(1717,727939572995847766944275300358),(1722,35737819275296),(1725,792729753027379335),(1729,572016533283668015),(1731,138554371514557),(1736,6308765713),(1742,468430992672481327),(1746,122610379292876),(1748,69825901322327),(1751,631424986976103888759909777558),(1754,1035927981732978822),(1756,7382368297),(1760,1182081070102560494009047964644375387787558935),(1761,2150098845719631841347876782391300),(1762,1842030526073356337),(1766,117661570228367),(1769,1148557006153965730),(1771,4697956369),(1772,14905446628856108064800),(1775,1148545463831945391),(1782,77380661434360919186120824),(1783,77078356151939224357576866),(1786,32989308690452),(1787,8191286718314249896081),(1788,62568921720526574835605640),(1789,1139534964834541732),(1790,9335169515514951745656),(1793,69822218338743175975985174),(1797,1819512527936528430),(1798,1819512527668027438),(1799,9445881522749001294017),(1800,292763115857379348),(1801,4058752104665429958670),(1802,8121073772),(1813,8191250689517230932103),(1814,4685941425714630418487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613628 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eac1f9870b0a5d 0x19fc52982c50b22 0x213c20a8da509ae 0xc042f78dd315e2) (w 0x1b142e0844702e2 0x131c34b8b0712c6 0x1a1c3ab87d10ff6 0x15740ab87eb0072)) (q (w 0xe60ab87eb01a2 0xea0abc1531bed 0x62c155419983c6 0x7a61fa82ae83c7) (w 0x8b4247841515e1 0x178c15742078832 0x1b7c36842118b9a 0x8ee06486a115d2))) (q (q (w 0x231c124c4c10e6d 0x1dc17c84cd04db 0x33c31a42798062 0xbe40b08019044e) (w 0x131457e83f5055e 0x205c3b780af051e 0x33e1cd870f0fee 0x231c17c868d0729)) (q (w 0x133412886330c1e 0x9e408b8065019e 0x179415740cf8932 0x137c2b984950b9e) (w 0x47c46383ed05f2 0x1cc02b82490c66 0x126408b8113019e 0x2a72067c15504a2)))) (q (q (q (w 0x140c1de80f508ae 0xaaa089c95703ea 0x16fc31e82f9022e 0x8ac0e482bd02da) (w 0x44a0e4c0650452 0x1814032807300ee 0xe2c17c825e8453 0x2ba4395835907b6)) (q (w 0x994281841d0932 0x2bf40e4822912ae 0x194319839b126a 0x47a0e4c15504a2) (w 0x33c31981c90932 0xac2067c0e30076 0x5b406b828f07ea 0x13ec6278dae8393))) (q (q (w 0xc8c0b0884b04f2 0x374018865d0c22 0x3e07d8155001e 0x125417c84fb04d9) (w 0x3ec32e86130556 0x1fc02b84cd022e 0x7240fa4031801e 0x5b4007803100e6)) (q (w 0x19407180cf039a 0xa3c158400f8076 0x1584007403181ae 0x1304392400f8076) (w 0x44a067c07700ff 0xbe446387b70c0a 0x1c5c08280d70bee 0x19431980cf0932))))) (q (q (q (q (w 0x1fa067c3cf0076 0x3fc03980550bfa 0x3e071800f019e 0x384a02ac3230309) (w 0x1094211834104aa 0x1a8428186db0da2 0xebc22388710012 0xc14232846109ea)) (q (w 0xe6c02186790632 0x1334062865b06d6 0x3741e7871680ff 0x38c2b0807f01ae) (w 0x3bc16d839c80ff 0x10c1d780090d62 0x111c232856f0736 0x18f40fa820f08c2))) (q (q (w 0x1fc4c084610b7a 0x133406b80dd018a 0x2541c081468013 0x564255807f8116) (w 0x38427984c10e56 0x23ac00484f301fe 0x1ea2004c03b01c6 0x5545a340cf879e)) (q (w 0x38c007800901df 0x15c1b484948013 0x62c0fa80ff0232 0xaac2b985e5051e) (w 0x1cda007c22d03ae 0x142427a814d10e2 0x7d40218ad7098e 0x15e06280dd01ae)))) (q (q (q (w 0x21402b8a03001d 0x93a007c0e30012 0x56403f40578e72 0x35c14781d680ff) (w 0xd42048da48227 0x116c07d808b00fe 0x6840fa821d00e6 0x15c0ac8113045a)) (q (w 0x38c0048085001e 0x240c28882ac806b 0x120c244828d05ea 0x1fc1c08a9f027e) (w 0x3fc20c80950116 0x44c11681a103ea 0xd404ac73902b2 0x38c004808500ae))) (q (q (w 0x32bc584400f801e 0x9a428386e909d2 0x299c0a6806f019e 0xd63f780430e56) (w 0x12ac03f83210129 0xd404d849901fe 0xec1cd84990fee 0x38c0048085001e)) (q (w 0x13cc0f181f4806b 0x214089822d006a 0x1264069800f0012 0x38c0048085045a) (w 0x189c10380f0801f 0x1ce424c800f091e 0x260718009010a 0x5841c28c330d05)))))) (q (q (q (q (q (w 0x36c1a686110916 0x7d402a817f00f6 0x159c30280f501fe 0x121c0fa400f82ce) (w 0x3c08c807500f6 0xd60b3862c801f 0x58415483851af5 0x35c0fa8359006a)) (q (w 0x59c2b3800f01ba 0x15ec04284cd0a1a 0x1be2007c0e30012 0x60443b82ad1546) (w 0x59c1168419036e 0xd6282811f096e 0x162c23e84130449 0x10640b386f902f2))) (q (q (w 0x59c2828625045a 0x1560b386248087 0x92202bc50d0729 0x1a340b388c7049e) (w 0x15402b82f90c1e 0x214307868d006a 0x26004800f0086 0x55442881b502c1)) (q (w 0x126c3468a630b52 0x59c31984ff0302 0x212007c0e30012 0x93a007c00f0086) (w 0x332c399403580fe 0x131c49d80350087 0x2407180ff0ece 0x1fcc0d081130fc2)))) (q (q (q (w 0x15600480e30932 0x61c23283a91859 0x15fc12d884b018a 0xfd43b3838f0c72) (w 0x186c24c87f3098a 0x21440e868d02aa 0x1be06b812080af 0x3c071805500ad)) (q (w 0x30bc042400f8012 0x15640e82f9045a 0x133407780770085 0x154007405781ba) (w 0x404233400f8012 0x38c24d800e80ff 0x15e24d8056801f 0x52c0a68a490e65))) (q (q (w 0x58402b81030a12 0x13343b38323069a 0x13ec11680850936 0x15e00480e3001e) (w 0x137c0a680350e65 0x1f843b38c7b0a12 0x1fcc0d083f500de 0x126c24c81a10206)) (q (w 0xd602b800901c6 0x21442f8dd31575 0x195c1b583f5006a 0x3c02b849b0ece) (w 0x21201ac0e30012 0xd425b84c5091e 0x3c24d84990fe6 0x1f82004c0e30012))))) (q (q (q (q (w 0x3e3dd849f0bb6 0x152444087bb0bed 0x5543b3824f0d1a 0x31d201ac0550012) (w 0x1ccc004881d09ce 0x11cc0e54035806a 0xc24f40558012 0x55412d838f0d1a)) (q (w 0xaac0b2800908e6 0x2ef40a34035806a 0x17dc028806f10b2 0x3c08c831f07ea) (w 0x154004847314be 0x55401a83590716 0x177c157400f8342 0x1a2400740578b96))) (q (q (w 0x7a414682ab0952 0x6840fa400f82aa 0xa3c093885901ee 0x8fc02b857312a2) (w 0x183c02a821304f6 0xa341558165175a 0xd642bc800f03d2 0x2eb41098b8680af)) (q (w 0x59402a83590af2 0x7a4146860f0556 0x33ba007c057001e 0x464028825b013e) (w 0x18540d081f501ee 0x12a401a868b093a 0x7a42e8828d051e 0x844004847302aa)))) (q (q (q (w 0x3e00782ab02ca 0x286201acc670011 0x146266863f0112 0x9f402ac161044e) (w 0xbe41168085006a 0x15e1cd8009001e 0x15c005801500a9 0x21417c80090736)) (q (w 0xeb2007c00f045a 0xf141fc4055896a 0x38401a40578b26 0xe440044035801e) (w 0x113c08f850880df 0x454000872b029a 0xd403787f71196 0xb7400780e106d6))) (q (q (w 0x406289088003 0x2072000c00f0012 0x1d401d406f9a32 0x2c48487ec80eb) (w 0x3140708001006a 0x1d52000c009001e 0x2004c68903f2 0x126c016400f93ba)) (q (w 0x3e307800f006b 0xd630782150069 0x127418e400f801e 0x26e2ac8a1e812b) (w 0x253c2fd83910fed 0x183c24d802d0496 0xe44465409f801e 0xdac24d802d013e))))))) (q (q (q (q (q (q (w 0x27e307800f0496 0x22067c9250075 0x1fdc0aa8359182a 0x154c0058015019e) (w 0x1ea4125809f0076 0x126c016800f010e 0xea004c49d0c1e 0x77c01d400f8ad2)) (q (w 0x15442ad8808802b 0x1eac001812c813f 0x16c02584f4819f 0x181407d82ea81a7) (w 0x3c610a83d681b7 0x193207ac29505ed 0x176441940ff87e6 0x176302805c8207))) (q (q (w 0x32089c57505c1 0x2c5fe400d8bd2 0x45e313882c822b 0x7aa090c57119b1) (w 0x2c509412d8aa6 0x59600584f682c3 0xb520a4c6030291 0x5c400341818c06)) (q (w 0x6161cd8874800f 0x62e15b88af12d9 0x9c401d41a18516 0x6de139803a836b) (w 0xea0bdc17b0075 0x9ac01d417982f2 0x72e13b803a8393 0xea0e6c5650075)))) (q (q (q (w 0x1ec01d407d80fa 0x1e603c803a80f7 0xea0bfc17f0075 0x69c01d41a5834a) (w 0x6a60d4803a834f 0xea0d7c1af0075 0x5f401d41ad835a 0x60e0c1803a82fb)) (q (w 0xea0ebc1d90075 0x6ac01d41d183a2 0x7660ee803a8357 0xea0edc1db0075) (w 0x6f40dc403b83c2 0x6f60de856a8373 0x77630581ad0a8d 0x14820efc1ad0595))) (q (q (w 0xe641f141e18bea 0x1ec07281f483c7 0x7ae306837883d3 0x2040db80790159) (w 0x2b60d581f480f3 0x309440c85df0301 0x177c1674181993e 0x586305836502c2)) (q (w 0x7e61b385a502c9 0x1f02108c2471109 0xb2a109c00b0012 0x198210ec1a5047a) (w 0x36bc0a385dd0166 0x1346e1422589f6 0x289a113c2c111de 0x1f5c1654229835a))))) (q (q (q (q (w 0x178c508422b8356 0x39c16582d10662 0x8b630581ad1c06 0x76a11ec18303b1) (w 0x434165423f82f6 0x3dc17f42498356 0x4440dc82cc81ef 0x93e27d8cbe8223)) (q (w 0x16442e1891115d5 0x96e0cb8a091582 0x3f607e81ab1849 0x7342878183136d) (w 0x3740bf82aa84bf 0x7a60d681e882ff 0x9a60cc8db50029 0xb2c16882f30075))) (q (q (w 0xb2c0d281fe8077 0x9ae4b688a10522 0x1452136c00f0c2d 0x1f408c4271835a) (w 0x9de149881884e7 0x7d40da807b047d 0x178c2f282930d6a 0x8a407e81ad0ba2)) (q (w 0xac0148234847f 0xae1818df48053 0x16c213cc3b11649 0x236a090c12f0242) (w 0x7b40fb85df0bc6 0x8fc11480fd035a 0x9da0fbc3530c06 0xc40fa422981e6)))) (q (q (q (w 0x75e03a807b03ae 0x8fe0d681cd0d4d 0x5213bc14f1285 0x137c04d403b8076) (w 0x262a04dc3c51832 0x6c2d281ff02fa 0xb1433f85cb0c5e 0x9ee28781670cfa)) (q (w 0x94405580bb0145 0x28e2c88c5910ba 0x21045d88b010265 0x131c2818b5908ca) (w 0x7cc3d440ab8f7a 0x4ec49440bb8f46 0x63c51141338f46 0x142c5d181eb0ce6))) (q (q (w 0x40430285e30bc2 0x162c0be851a84fb 0x1ec0fa428f8bde 0x189c127429580ea) (w 0x93e05d860f0d26 0x26f41248b730205 0x13ec1b28861168a 0x40430786930c4e)) (q (w 0x1a4c2ad827d051e 0x59c080826b0c1e 0x9244c787ec8493 0x127c05d824f0296) (w 0x5e421a40bb8c1e 0x119c0d0845f0493 0x68620c86050202 0x3ce07980d70875)))))) (q (q (q (q (q (w 0x10ec0fe80dd0159 0x127a056c60701e6 0x59c05d81330342 0x36ba05dc60f0d26) (w 0x3ce30384fb06ca 0x4360d5810d0bf9 0x68620c83290491 0x321a0fec3311bb1)) (q (w 0x40413581ed06ca 0x2ec30281670266 0x21840d28c868493 0x33c30380f906ca) (w 0x2d2124c0bb0492 0x1e8c3d487b5020a 0x41627d8d32816b 0x9241cd80bb016a))) (q (q (w 0x183c24f84730cb6 0x4041fa80ac816b 0x56a056c0b50266 0x2b605a80ad08b2) (w 0x36ba05acdc507c9 0xddc1988267143a 0x189c302830906e6 0x53c07d86571686)) (q (w 0x8141bf40bb83e6 0x20ec02d80aa8267 0x263c0a58daf0662 0x1ef43e08ae701f6) (w 0x11cc32b86270176 0x156c0568ad70c0a 0x9c08f81a28157 0x14a4185897b16ca)))) (q (q (q (w 0xa040f987f50fda 0x1ef205dc55b15ae 0x2ac05d87c9139e 0x2ae307849f015a) (w 0xdc432883331789 0x108c15d85b10afe 0x142425184b710ae 0x183c46485071aea)) (q (w 0x2ee68c82b70f4a 0x4a20d1c657029e 0x36bc2798bc9036e 0x1cac03e81530232) (w 0x1fd42468627156e 0x3ec411855b02ce 0x24ac32b86051686 0xccc08442058156))) (q (q (w 0xffc1bb84e1041e 0x36442958c0f14ee 0x14d41c4815104ce 0x24ac3f682050fd6) (w 0x2b415b87a50ab6 0x3144b285f8815b 0xca40bc82ab08fa 0x131c0a58daf1792)) (q (w 0x18140b38627131e 0x42607d865715ce 0x3164059883501b5 0xc40f881270282) (w 0x52c1fa815f1112 0x21402e84c50a12 0x2b9c07d81090d26 0x183c05687bd122e))))) (q (q (q (q (w 0x204a02ec0ab0cae 0x3ec11240ab8aee 0x174302815506b2 0x19ac2c88aea80bb) (w 0x9440da81c90b6e 0x8411a40ad8716 0x8601483e30046 0x1e8a011c05d03a9)) (q (w 0x20ac642405d83e6 0xc4c18080291b3a 0x2a1442084650b82 0x1f0406884c7128a) (w 0x412084c2810f86 0x208c3de41058d26 0x6a0a0c7f5024f 0x2b4c328415189e2))) (q (q (w 0x12dc25c88570846 0xea42f1806082f3 0x1861fa851d0a36 0x2da102c54f07e5) (w 0xc545f040b7829e 0xae4bc82350056 0x1bc4180832b0d35 0x5e4284420f910a)) (q (w 0x5e630788c90a0e 0x349c55880710e0d 0x131c28c85030752 0x164468a85b10afe) (w 0x17bc1478bc902ca 0x89628785250c66 0x16c4778c710055 0x1a4c3e4827b0662)))) (q (q (q (w 0x180c3078021044a 0x1e9427d8bd515ae 0x143c45c805d08e6 0x156c0118167039a) (w 0xac5ea815a8057 0xea015c02b122e 0x1d8c0d6810103d2 0x180c0f4c1cd0a1e)) (q (w 0x292112c0230056 0xa3c51d86b50bca 0x1a9c6ef850f0bde 0xea052c1ad039a) (w 0x1a9c0a48a2f00be 0x6b4301850f039a 0x8c01582250077 0xac55c87b48057))) (q (q (w 0xd4c0d6892680bf 0x291c015802300be 0x1e940108bf080bf 0xd640564149856e) (w 0x156c0aa84fb0c46 0xae0b3802b00be 0x37bc5cd84f109ad 0x59c22685ef022e)) (q (w 0xac0ea405f8d0e 0xf432282aa8057 0x1064287815f0a36 0x104460882aa815b) (w 0xfd428d851f007a 0x45e28781cd02be 0x143c0af83f512cd 0x248c0a88586844b)))))))) (q (q (q (q (q (q (q (w 0x57c05688b9007a 0x2b620c850f039a 0x7fa0a8c28d0559 0x13c422a85e703f2) (w 0xa3c45c89230036 0x180c0b3850f02be 0x8c01581cd0832 0x892124c02b010a)) (q (w 0x8c112c4c5039a 0x30d2124c2490056 0xa2c0d681a11476 0xac10a80e28343) (w 0xac01182250492 0x10442da82aa844b 0xfd428d851f007a 0xf628781cd02be))) (q (q (w 0xae01580010449 0x14641fd81830775 0x95c2bf83710a36 0x164410685b70b62) (w 0x2f240ff816505ae 0xa042ad8b4303f2 0x2942f7828f0f52 0x59c32b850f039a)) (q (w 0xac3fa87bd0046 0x2daa052c02b024e 0x1ea2106c023035a 0x1f343f7820d0d02) (w 0xac3de80a50fd6 0x5345af8ad0814b 0x109c0e5872b06b2 0xac01186030d0e)))) (q (q (q (w 0x249c0fb420d814a 0x3ba112c353035a 0x71c39580c500fa 0x8343fa811f1996) (w 0x3472124c02b014a 0x1434d424f878e 0xcdc3f540058d86 0x1fd411287a90492)) (q (w 0xac0118167041a 0x8c05680a5814a 0x2b6015836b0282 0x2b43de803d0045) (w 0x1a02056c02b014a 0x1ea43f587cd0fde 0x2b401180a50342 0x369447b40ad8056))) (q (q (w 0x1a1c103848f06b2 0x8c30180ad0f7a 0x49a056c02b014a 0xac05687f506d6) (w 0x2b401e87bc815b 0xae052802b0046 0x7b41b18a251891 0x2bac3238102807b)) (q (w 0xf601e82cb10d6 0x2960ae8a4d1849 0x3ca056c3c91971 0x2ae456187a31406) (w 0x1efa079c62703e6 0x118c08440398072 0x152401c80f30aba 0xe455c802b03e6))))) (q (q (q (q (w 0x3ce01581f30a92 0x183c3df81050f45 0x42668c80f303e6 0x49e26f8c7b1609) (w 0x40440c85df0079 0x49c32b8345146e 0x42407981670cae 0x202a084c0f30c76)) (q (w 0x12ec4a24141948e 0x65c3028657024e 0x42401580f30aba 0x612093c0f30282) (w 0x157466f80ad0042 0x1fe426280cb1a32 0x34640848127063a 0x6e2079c0f30056))) (q (q (w 0x17c02e4109848a 0x1b1202eca3701e6 0x119202fc4c701a2 0x344263830105d2) (w 0x16c468a825500be 0x15744de85910b6e 0x13ec02e86270056 0x49e1b5816080bf)) (q (w 0x1f240a0c3530301 0x17c5828101024e 0x17e02e80f30cae 0x414093c1010281) (w 0xf82082c6330c1e 0x4120a0c0690786 0x3cc02e805f09f6 0x8cc44888ee80bb)))) (q (q (q (w 0xc042ae8ad70e16 0x8d4065817100bf 0x3442638b07150a 0x17401584630cae) (w 0x1740f9803880bb 0x17431d802b1a32 0x54c6368dae80bb 0x2adc3928b1501f6)) (q (w 0x106431386050cae 0x1574131805d010a 0x225443540f38056 0x416145814f0202) (w 0x2f640a583311b5d 0xdb405d415d9292 0x12dc03040bb8cae 0x2f240c3858b0c86))) (q (q (w 0x2ec1ba814b1b5e 0x13ec07d815d05f2 0x18140b3860f037a 0x98c08280f30002) (w 0x1064015855d0d7e 0x18602e80850c4e 0x7e422f814f10f1 0x40b38657162a)) (q (w 0x98c08284190c4e 0x2ee02e802b0aba 0x157435f84190345 0xac03080bb0002) (w 0x2baa030c05d010a 0x98c1ba83311716 0x36bc2c68bc88177 0x36c0de814b0bc2)))))) (q (q (q (q (q (w 0x3ec12d83bd131e 0x183c3e0853f15ce 0x189c30281670cae 0x184015855d010a) (w 0x36a079c05d0002 0x1a5c0fa844107a6 0x35e06280dd01ae 0x17e424285e703fd)) (q (w 0x18141de83dd0752 0x4a401f40dd8832 0x115c50585f319ce 0x143c06e80db0bca) (w 0x1c9c06b8001010a 0x7e422f8179029a 0xe6c23981670cae 0x3cc3e1802b0aba))) (q (q (w 0x403080850832 0x40308ae700ba 0x274c01fc05d0cae 0x432b853e80c3) (w 0x36e1cd823a81af 0xb0465785af13a9 0x36c02680491932 0x306425d89f10f62)) (q (w 0x1f0c09680d7032e 0x183c00087c10d26 0xac2ae860500ba 0x18401f84c50c66) (w 0x25f401f406189f6 0x2cc45c0876481af 0x349c5c085b081b7 0x61c06d88570846)))) (q (q (q (w 0x22241ed850f07ea 0x11cc32b850301f6 0x1574571839b0296 0x183c0008693098a) (w 0xfc319802b00ba 0xfe27d80d700c2 0xfc02e8d1901c5 0xc2436a802a807f)) (q (w 0x98c3d4810500bb 0xf2030c03f0056 0x20642ef8353024e 0x59c32b8b430202) (w 0x1ea403087bd007e 0x2a3c4a4403d807e 0xac131855d0c4e 0x17424687f5029e))) (q (q (w 0x238436a405d807e 0xfc015805d06d6 0xa04095809080bb 0x17455c87bc80c3) (w 0x27143fa40d7807e 0x35c02e87bd0002 0x1c4a06dc03f007a 0x133457480c703a6)) (q (w 0x18ac3e687ef01b6 0x8cc01087f50502 0x1743de80010cae 0xfc2ae803d01ae) (w 0xf60ea802b8056 0x174c01fc0590211 0x16607c8147197e 0xb4a02ec0010f45))))) (q (q (q (q (w 0x1140c240d78202 0xa2405882c0808b 0x1ed41a987c881b7 0x3ce03488f281bb) (w 0x1a82082c4990079 0x286406386d10282 0x13340e3817715d2 0x37c0fa4109862e)) (q (w 0x1f2c0f987f6824f 0x4b626387f68257 0x385468a84cb0e0d 0x4b427484c71456) (w 0x244c0a0c5070a12 0x14220aec4a1020a 0x249a0b0c105025a 0xd5a0bcc1ad06a2))) (q (q (w 0x310c5a086e1098e 0x2b5c07d8495077a 0x584283850909be 0xe6c0ae860908aa) (w 0xf841de806282bb 0x152a031c065052a 0x22a42f184950872 0x182408081ad03d6)) (q (w 0x7342a0418187a2 0x125463b85e10b22 0x182426284c301f6 0x35aa0d0c4a309be) (w 0x1bac2cd865f0d8e 0x100c41c80491c2a 0x68e1fe8c4319f6 0xbe4706894710f1)))) (q (q (q (w 0xa5407780c512f2 0x17742e784570f7a 0x68c24a821f0dde 0x60409d81a101f6) (w 0x128c26f841b08e6 0x1494284811f0a0e 0x13340a083d10c12 0x41428385090946)) (q (w 0x6c0b08ad70736 0x841d8401b82ba 0x263c3de81790276 0x1ba40a085251072) (w 0x2d0427184cd0dc2 0x141c28484e9014e 0x2b5c1cd810508e6 0x6e00d83fb02c2))) (q (q (w 0x1f02053c1010231 0x18c053411f83d2 0xcc432f824280c7 0x11940148698814f) (w 0x12c63e805b0d5a 0xa606582810736 0x249c1c581a514dd 0x1cdc1a281cb00b7)) (q (w 0x53c0a6881f0f96 0x52c08287b7148e 0x73449e413b82ce 0x38343d682a30a1e) (w 0x17bc63b82470b26 0x16f41d483ab167e 0x251423287b50b8a 0x13a423180d1148e))))))) (q (q (q (q (q (q (w 0x183408f414189c6 0x1cbc0ab83d8823f 0x14c408f817906a2 0xef41f08067008e) (w 0x118427a84410eb6 0x18c062853316b2 0x13a426f814b0216 0x4ec0a785010282)) (q (w 0x230c239865b0036 0xcc40e5838a808f 0x2a14014873705f2 0x11cc096812b029a) (w 0x11a031c14b020a 0x632033c01b003a 0x34c23284450626 0x34e0688945150a))) (q (q (w 0x34a08fc3ab0695 0x13a415b87a508e6 0x11c031806715ae 0x16a023c8c30036) (w 0x76a02dc16706a2 0xbe40b680a7094e 0x744bc82350a06 0x3143fa805b0f52)) (q (w 0x72c03e80ef117a 0x53c0a687bd0e56 0x6c0a580470fee 0xb1a00dc55b020a) (w 0x3444068b59015a 0xeac108401d825a 0x21c42de84450602 0x2c1c4a286c508ca)))) (q (q (q (w 0x741cd80d1098e 0x41400d84730cb6 0x1cdc17c87b8803b 0x1edc0958ccb0d8a) (w 0x11e0b3812d01a2 0x111403883010421 0x251443886c50b7a 0x149426380d1160e)) (q (w 0x11cc32d801d008e 0x76082801b0736 0x11e1ee80f307c1 0x344583805f1509) (w 0x47c232405f9336 0x21c40688b07128a 0x131c065805f15ae 0x6c00e839b08e6))) (q (q (w 0x166c12a8db8803b 0x18e2ef820080bf 0x19e3f9847318a9 0x146a038c49b098e) (w 0x17ac13640a7839a 0x7fc14882ce8197 0x1f22069c16706b6 0x131c3de40ef898a)) (q (w 0x3be07787bc81e7 0x8f208fce2b0eb5 0x150c1e881f51862 0x6b40ee876301ca) (w 0x3960e6860d0a1e 0xcfc1188c710649 0x4ee55c881c8257 0x5060da81c901a5))))) (q (q (q (q (w 0x1d6c2f2803f1835 0x47c426403f8166 0x59c0ff40b3828e 0x5760b3884a823f) (w 0x117a0b0c16714dd 0x59c37c417982ce 0x6360b38c488303 0x37ba0d0c1670899)) (q (w 0x59c1a441a382ce 0x7760b387b883a7 0x2f220f5c1670b59 0x59c17341ed82ce) (w 0x360b3800c83ff 0x7da0cec1670339 0x59c13541f782ce 0x59e0b382248403))) (q (q (w 0x6ea103ca470fe5 0x5f40ed8199039a 0x26a20c0c38b0302 0x5841aa808d1bf2) (w 0x72c07d81290302 0x52c0a6873300fa 0x16a0c0c0710a12 0x183408081550282)) (q (w 0x221202dc7c70302 0xc0418980d10fce 0x2a1428184e309d2 0x1f7c4078071166e) (w 0xe8c2078ac68283 0x190c13a838b0166 0x17bc0e981b1064e 0x21942ef83511746)))) (q (q (q (w 0x24ec01f81468303 0xd4464f89270302 0x5043d9810102aa 0x16c09d806700e2) (w 0x1264103403f8f8e 0x142201fc03f1036 0xfe01f814f00e2 0xa0406380cd0ad9)) (q (w 0x19e1328cdc80b7 0xfa038c0870f51 0x17d4053403f8936 0x5b42bf80a78a1e) (w 0xfc11b87fe8277 0x7240b0838e8283 0x1a1c213815506b2 0x206c3e381410303))) (q (q (w 0x2edc30188088377 0x1ecc1ac828115a2 0x37f2103c4df14a6 0x20240d186031c1e) (w 0x50434382070caa 0x1acc4cc87c70376 0xfc3ff82151036 0x47c07a81f48283)) (q (w 0x15144ca81a9035e 0x3d60e6825f0a1e 0x151452f81d10231 0x5540e6825f01ea) (w 0x3640d781f481eb 0x97c0e680f50a8a 0x3d42c8826e81eb 0xe44404881b1332)))))) (q (q (q (q (q (w 0x37320d1c03f0ffe 0x68c0d7c8d3086e 0x143c52f828f02ba 0x20240a581cd04be) (w 0x26640c0881d0722 0x50401f87ff1036 0x148c46641a38f8e 0xa041e382bf0572)) (q (w 0x203c01f87ff09ce 0x1ffc27384810fbe 0x6841c741bb807e 0x6ec40e885f06b2) (w 0x1f1c1408bb71012 0x68c0a0814b1036 0xe2c0a68aa88343 0x20240e981f1064e))) (q (q (w 0x3e41a8881d0722 0x1ffc0d087b316f6 0x52c01f881b0f8e 0x337c3d941418282) (w 0x1f3c25781448343 0x88c26d841718b2 0x10437a816b1902 0x18cc06f81830772)) (q (w 0x7d40458042828b 0x297c08c814701b2 0x137c0a2c4cd028a 0x1ffc1e289b282d7) (w 0x17d40b541a3807e 0x27e404809f0346 0x25c28f817d023d 0x51c234846d1206)))) (q (q (q (w 0x143c52f81190286 0x55426f81cd04be 0x180c3e3803f06b2 0x13043994097903a) (w 0x17d404b416b80fa 0xd640aa809f02d6 0x1f1c0a088bd103a 0x27c01f849e813f)) (q (w 0x30ea04fc1410fd2 0x33dc26482f10842 0x139c30d88270a06 0x180c205868282fb) (w 0x202402c81a08347 0x37c0878abc8343 0x5b46a6410f81b2 0x20e04180410377))) (q (q (w 0x20c2c781bb03c1 0x46452f83b902d2 0x17d46658733021e 0x18cc14085ed0a1e) (w 0x5541ac84df0342 0x13343e3809f0442 0x86c62640838282 0x51c24f85df021e)) (q (w 0x1ecc07c88190232 0x137c0d086030106 0x88401f815506b2 0x20e3e38141013e) (w 0x28405f866d084d 0x1f840a3814308a6 0x1ccc039807714be 0x143c2fa81a31996))))) (q (q (q (q (w 0x18cc15b82810bda 0x1ce266835902aa 0x127c42384af08e1 0xbc01985d10bca) (w 0x14c0fa88190286 0x1cc3d9822901f2 0xd6426f81a10106 0x1f1c0a0822102aa)) (q (w 0x5043f4809f007e 0x1ce0c0881a805f 0xe3c1c981c902c1 0x4fc258894a8107) (w 0x191412685a7028e 0x51a04fc50f02c2 0xe2c618843d0872 0x6bc07a8083013e))) (q (q (w 0x143c0e6828f02ba 0xe4440481551332 0x206c3ff8073103a 0xbc3e3803f01ce) (w 0x27e4798cf08107 0x512021c07d0085 0x1fcc021811908de 0x55440784cd013e)) (q (w 0x138426f822106b2 0x140c01f87ff09ca 0x11bc04b4043899a 0x39c0b58119093e) (w 0x88432b8155005e 0x140c3e3803f0106 0x39c04184cd0086 0xbc07580e90f8e)))) (q (q (q (w 0x243a021c03f0ffe 0x140c303881909be 0x77c26681550442 0x1f1c02187b306a2) (w 0x10e041802f01ce 0x1a1c37b8ded1111 0x25e23c8dd68107 0x7d404fc123133d)) (q (w 0x23340b689b70a3e 0x17d40de8c590446 0x5c406682a48143 0x132c25e86f1050a) (w 0xbc40787df0842 0x140c021803f0ffe 0x3d601f87ff09ce 0x55407a80831039))) (q (q (w 0x266401780e70f8e 0x24ca07ac03f1036 0xc9c305858b00c6 0xe44404806383a6) (w 0x39c01f87ff103a 0xb3c423839e821f 0x37f4269815506a2 0xe44404860b021e)) (q (w 0x26643ff80e7103a 0x74c052410f807e 0x1ecc08780bd1436 0x206c10a86b301ea) (w 0x39c3e3803f0ffe 0xfbc05040a5805e 0x50c0a387330116 0x39c28184df012e))))))))) (q (q (q (q (q (q (q (q (w 0xd8204bc03f0ffe 0x233c3e740a188f2 0x2fc05083fb002e 0x137c399814307de) (w 0x203c3ef87e91996 0x116c15b855f01ce 0x1ffc28786030bea 0xd640aa8097007e)) (q (w 0x5f440e849f099a 0xbc3e3880f0fbe 0x29401f87ff0086 0x25e49d8cbe8087) (w 0x21640a384ad108d 0x1dc019882f08e2 0x6cc0fa80df0232 0x8a40aa821b012e))) (q (q (w 0x177c1a98607184a 0x133440c85e50ba2 0x10c3d98221093e 0x39c3e3803f014a) (w 0x4d4283402f805e 0x1ffc40e802f09ce 0x1ffc40e8a87007e 0x3e40314033807e)) (q (w 0x20c07381a08087 0x5541ac8b3316e2 0x2e6c039803f1332 0x1db43ff82150d66) (w 0xbc17c865710be 0x1f1c40d803f1332 0xbe01783170066 0xfc3ff881d11be)))) (q (q (q (w 0x18e06c81268067 0x277a039c09f08e1 0x1de0178309029e 0x4a40a381b703d9) (w 0x2022041c1530116 0x1ffc4d787f304be 0x1e408f4097807e 0xed43e7843f024a)) (q (w 0x50c2eb808d08e2 0x54c0ab8daf028e 0x1041da843e811b 0x1e4040817b0862) (w 0x37f40464041836e 0x149402081ed02ae 0x1acc03e8153012e 0x4404180630c4e))) (q (q (w 0xcc26f80770e66 0x1ffc01789af0fe6 0x37f40394041807e 0x114c0a981570286) (w 0x18c02087e11a4a 0xc240a780330106 0x1ccc00886b309be 0xbc4d787f300ee)) (q (w 0x206a008c03f0ffe 0xbc00880339046 0xbc0b9802f1a6a 0x177c6ae89bc8023) (w 0xd9416782930522 0x21840d281ad0c0e 0x20431b402f81f2 0x10603e80df02f6))))) (q (q (q (q (w 0x1ce14e88150541 0x1f0203bc8bd1005 0x1dc40040798722 0x139c59d89c280ef) (w 0xfc03b80110016 0x1dc489881e80ef 0x12741c887ec80ef 0xb42a480110016)) (q (w 0x127409e4081807e 0x20601f80110102 0x1da03cc0790f95 0xb403c814f0102) (w 0x44005803f0012 0x242a489d88017 0x1de008803f03ce 0x3408a849d02e9))) (q (q (w 0x1dc22586270d0a 0xb2005c0110016 0x244c04a400d807e 0x276201fc011007e) (w 0xfc0a78009135e 0x2e008800b001a 0x360a006c0090f85 0x1ef2008c70704aa)) (q (w 0x31fc4f940098012 0x24fa01fc61b099e 0x256203bc5c30a16 0xf740248149008a) (w 0x4aa022c0c707c6 0x262024c281023a 0x1e636686bb0042 0x40a040c3ff1071)))) (q (q (q (w 0xb2c26f818f0386 0xd44432810b0e62 0x743fb40838b26 0x23c375408d8016) (w 0xfcc405408f9072 0x841198108812b 0x25e005812f0736 0xf84012c02511f9)) (q (w 0x27e29a819e8133 0x2860998cb10549 0x1fe2008c0111109 0x200a052c80d020a) (w 0x2c01e87f7003a 0x1eac08287b6817b 0x207c0828800817f 0x2c00e87ec81b3))) (q (q (w 0x2c00e87f481bf 0x40e00e87a881eb 0x42656f8d230579 0x43e3e581050f7d) (w 0x1f22067c0cf0f69 0x2cfc28341158fca 0x82c11a41239a3e 0x53c091412592f2)) (q (w 0x4ae1848139024f 0xf7209cc47507b9 0xa7a09fc4c91356 0x1fea0a0c2830602) (w 0xf409e414381e2 0x51601e87f6827b 0xa041cd805b17a1 0x276a0a4c3390096)))))) (q (q (q (q (q (w 0x8fc5cc85a70a72 0x73430581ad003e 0x7f200fc03b0a1e 0x3e41658127029e) (w 0x196c1cd87ab035a 0x182c0f4801e82af 0x55a0aec00b017e 0x33a0abc15d0932)) (q (w 0x11cc00f800b1046 0xc2408d401f82ae 0x1a0208dc0f90596 0x7c1b580ab0736) (w 0x1120abc00b0006 0x9c28f83a90ab6 0xa0414e829f02da 0x734287800b0a4a))) (q (q (w 0x55c2fa801f0612 0x60424c8802803f 0x116005801f021e 0xc5c0bb813b1a99) (w 0x11406c813b899a 0x72c0cc40458016 0x39c4c440d980fa 0x1f40e5811903b6)) (q (w 0x142ad824e82af 0x53463a8d1f194e 0x3140aa81570e6a 0xa7414f816d004e) (w 0x3c429282810736 0x47455340058016 0x5541ac81090716 0xa042ad834701d6)))) (q (q (q (w 0x1f2440f800b01e2 0x14189830105f2 0xc00f87c90a4a 0x11419b800b008a) (w 0x1f2c01d87a2800b 0xee239801f000a 0x18c12f80f70231 0x52c03e81cb0252)) (q (w 0x133426085090e4a 0xee002803b04e2 0x207c3da81f70f91 0x2c23980030076) (w 0x200a01dc005003e 0x2fc087816701ca 0x7c00580050076 0xc19b87c8800b))) (q (q (w 0xcfc048403b8016 0xe6c06c88dd02da 0x139c5868281009e 0x139c63a8735039a) (w 0x1400f803b066e 0x1ed201dc00b0006 0x139c01d813b045a 0xee00580050006)) (q (w 0x7c022c4990f7d 0x241c665404f8076 0xf8c229872d0752 0x156c032829500fa) (w 0x97c45940658016 0x20042f880650232 0x13c01d81550276 0x2840a08078809f))))) (q (q (q (q (w 0x156c024804f018a 0x2c01d80050ff6 0x9c43d540058932 0x7c01d8005008a) (w 0x4c3de40058932 0x140ea401397de 0x1fc4414401f8016 0xee48e84e71212)) (q (w 0x2c002801b003d 0xf741ea88ba800b 0x7e1e2839b0a6a 0x1f2400f8d910a69) (w 0x2ac19b89eb012a 0x2c001845b000a 0x4741178238803f 0xa040cd823112fe))) (q (q (w 0x1419b880a8093 0x8416b8c84809f 0x3a40e481b5023e 0xe6c17c83470716) (w 0x322a050c36b0502 0xe6c050829f018e 0x55402483cd0502 0x12640f83c506b2)) (q (w 0x1b940a68d1f06ad 0x31c0ab86a50e6a 0x4cc466816d004e 0x5540248125018a) (w 0x27ac0a183cd078a 0x141cd804f066e 0x7c005800308b6 0x9c10c8c16803f)))) (q (q (q (w 0xa04184829f119a 0x2fca013c01f0ff6 0x9c18388cd0406 0x24a013c01f0f7e) (w 0x7e00f802702aa 0x208452185bb1b81 0x133409f89850c7a 0xf143e1839b062e)) (q (w 0x140e780050f82 0x9e411801f0016 0x63c50284df005d 0x2c001881f0236) (w 0x27ac04a80cf0f92 0xc00f8005004e 0x2bfc04f40278016 0x7ec04e84330a62))) (q (q (w 0x341c2dc8afd0b76 0xffc26484ef188a 0x9841ee809907c2 0xf143d7839b0782) (w 0x1441280050f5a 0xbe005801f08b6 0x17042c88c231131 0x195452189e509be)) (q (w 0xee40b44049878a 0x20641008ba30ba2 0x18c14a81f501f2 0x13e07e822906a6) (w 0xf7404c858102ed 0x20341e283c104c2 0x141cd8ad7009e 0x156c013802f08b6))))))) (q (q (q (q (q (q (w 0x39c456402f8016 0x8a40248063052a 0x33c40f80fd01ba 0x1401789eb012a) (w 0xdac0058003003e 0x54c0514027804e 0x141c19884df0d06 0x1f40a78309182e)) (q (w 0x1eac3038ab70e5a 0x140528555003e 0x200431385f10016 0x9c40187bf1046) (w 0x79426f818c805f 0x10405181830772 0x1cb42bf850d0a06 0x1c542608177099a))) (q (q (w 0x200c114829501fa 0x294017801f0f56 0x1060058005004e 0x2dec529814b16bd) (w 0x1eac40180411002 0x7e013802f003e 0x36a43674027917a 0x16744fe88d10d82)) (q (w 0x1ebc4128a0f078a 0x2c27383370f5a 0x7c017c0050736 0x1262738e2c8083) (w 0x1044f58095019e 0x2c001801f000a 0x13e41187c08083 0x2e440054093800a)))) (q (q (q (w 0x24e020801f0126 0x239c03182730e5d 0x3e428a81550356 0x2c5c884e7000a) (w 0x24e020801f0126 0x2540208517003d 0x14001809313d6 0x5243df40418016)) (q (w 0x48a049c041003e 0x3454368806d029a 0xe6c2c9806d8892 0x2c2aa8281072e) (w 0x1fec00f809306d6 0x24e02080050ff2 0x314396807d18c1 0x4ac4768e1104ba))) (q (q (w 0x7c1cd80f9029e 0x9c04980cf0ff6 0x46200fc00b0082 0x5540d5806300ca) (w 0x20042f880f90a2a 0x7c3df8093019e 0x7e0058041004e 0x122013c06f0fed)) (q (w 0x2c04a80cf0aaa 0x8c3078027005e 0xbe0058005003e 0x8c020cd190fed) (w 0x1260058005003e 0x145a01dc03b0fd9 0x1be04a80658aaa 0xadc00f80050075))))) (q (q (q (q (w 0xba01dc049005e 0x2c01d80491722 0x14017804900de 0x7c1df402f8016) (w 0x7cc3f5403b805e 0x1e2024c01f005e 0x164c06884491a2a 0xa041cb87fb0fd6)) (q (w 0x143fc80231006 0x81400f800b005e 0x7c01d831d000a 0x164c121406f8016) (w 0xd440aa81a502c2 0x1fe401188030a2a 0x1bc067831d02c6 0xbc02480050076))) (q (q (w 0x1fe42aa800b003e 0x16002800b005e 0x6c002401f8932 0x4aa002c01f0016) (w 0x141cd814f04b2 0x2f432d801d0f7a 0x158400584730932 0x3d200dc00b000a)) (q (w 0x126405e401f8932 0x6fc36981e28047 0x24409281410382 0x23bc02588a700b6) (w 0x1459b839b116e 0x22c05782c8805f 0x17bc0a3857f0a16 0x3854297872b030a)))) (q (q (q (w 0x19c056802109be 0x11cc00e8d0f0b26 0x337c00d815501f6 0x2c5a58331032e) (w 0x8600f8499000a 0x8201dc49901bd 0x140de803b117a 0x11cc011800b0c1e)) (q (w 0x1264081800a8043 0xdc2010c0210047 0x385468a86e90102 0x13a4271865f0b0a) (w 0xe6c01780d5067a 0x2cdc010852508e6 0x23400e87ef000a 0x22f400581050932))) (q (q (w 0x12640058105011a 0x137c059401d8046 0xc9c25b81dd0a06 0x37c0e981b10086) (w 0x2f400f85150106 0x5542398c9f0932 0x7400d83510202 0x126445e80bc8037)) (q (w 0x142b0801b08e6 0x454005401b8016 0x89c1f0401d8036 0x31c06681c5037e) (w 0x2f444768259119a 0x50c1cd814f0612 0x33c22d801d0502 0x7600580050036)))))) (q (q (q (q (q (w 0x7e15c800700e5 0x7a010c0391005 0xe6c56684e70ffa 0xa04005801b0286) (w 0x24200fc005166e 0xffc1f18069038a 0x36e470a8d150022 0xcf427484e30cbe)) (q (w 0x2cdc00f802f01aa 0x6c0a180050736 0x2aac00340118016 0x1e00288910602) (w 0x23bc2d081bf1b71 0x2c00282331696 0x2b041d480768047 0x14941e28389037a))) (q (q (w 0xbe00580050c1e 0x32ac2e383ff0271 0x8c089802f026e 0x31c34d86a10e1a) (w 0x1384107800712f2 0x17d406a823309ca 0x2b34030816f02e2 0x50c002839b1002)) (q (w 0x2c06780110502 0xc01040078036 0x33c0028011000e 0x741b5800b0036) (w 0xe6c18b8050800f 0x2b5c04b80048023 0xe6c34d8192803b 0x7600e80068043)))) (q (q (q (w 0x160401088fd07bd 0x5dc06380cd130a 0xe6c0c481c7099a 0x1fa427283c10c66) (w 0x1eac22d80070f5e 0x16c2003c01b003a 0xc4c01486630cbe 0x2a1406884c709d2)) (q (w 0x1fec0ad839b1186 0x1c01e88030fd6 0x7a00ec01b0016 0x7468c87f7117a) (w 0x6c003815b007a 0x7740dc40078016 0x296c0a381610116 0x3e41a88153000a))) (q (q (w 0x10c04a401d8a2a 0x137c2818731096e 0x1f6c39680f9003a 0x1efc40085f10c1e) (w 0x6c005800502e6 0x5cc01c401d800e 0x2c002801d1006 0x7600d87eb1002)) (q (w 0x74c2bf8a550129 0x2e8c12883a30a42 0xd4407c81550716 0x17bc17c83a902da) (w 0x58c362846512c6 0x1c0f980d1098e 0x7422d8801027a 0x7600580050036))))) (q (q (q (q (w 0x7200fc3a712e9 0x31400f40239046 0x85c39682290296 0x231c33288030a12) (w 0x8c3df84cd0bea 0x1c00d800b000a 0x7e00e83170c66 0xc5c00f8ca90fd5)) (q (w 0x1cd200ec01b003a 0xc002860f0fb6 0x7e2fa800b003a 0x33406382790d49) (w 0xf9437880ed0dc2 0x53c0558d1f07ee 0xe6c1b580b70612 0x7400180051a32))) (q (q (w 0x2a401040238016 0x2242c08c7104aa 0x4606680c70022 0xc5c26681c702ee) (w 0xc00287c90156 0x86011800b003a 0x2540ce81f103a5 0xe44346835101f2)) (q (w 0x74005860f0cae 0x29fa014c0070036 0x4c409a829f04fe 0x207c00385030a0e) (w 0xc010801f0052 0x18a017c00b003a 0x145402c81190366 0x255401784df01f2)))) (q (q (q (w 0xa440f80dd0452 0xadc002801f02b2 0x8c005801d0006 0x4200fc0070042) (w 0x13340e3817715ba 0xc002801f062e 0x1fda008c00b003a 0x3464008803d11be)) (q (w 0x10a00fc00b003a 0x15f407f8a87096e 0xf43fb84e7122e 0x443fa8007003e) (w 0x6c005801d1a32 0x346401e89ca800f 0x1c0058011003a 0x16002800b0ac2))) (q (q (w 0x1eca003ce0b0765 0x38a005c14f1182 0x1424c80850006 0x7340d488308007) (w 0xce433388090b22 0x76a008c4e70722 0x124c120851b03ae 0x2ccc47b86830c8a)) (q (w 0xca40af83f503da 0x4440e800502f2 0x12743d9800502f2 0x197423f86111bf6) (w 0x57c27c82b10556 0x4600280e107ea 0x142418682fd03dd 0x16542cb814f06ee)))))))) (q (q (q (q (q (w 0x98c407839b1b72 0x168c00b40118022 0x7b408f81650bce 0x5e432886430b12) (w 0xfd428384df03f2 0x14301850f0c4e 0x44404814f1772 0xb446f8001103a)) (q (w 0x1f1a008c49d000a 0x12640018011093a 0xe0028001010a 0x462c9820900d9) (w 0x126400bc00501c5 0x11443780028037 0x743ec8002803b 0x147a00ec0050002))) (q (q (w 0xfd40e680a71b0e 0x140af80030c66 0xf8403588fc803f 0x9841c48535027e) (w 0x13c15b87a5078a 0x116c2ad8add0782 0x7c24c82f901c6 0xaac00186330002)) (q (w 0x14070815f08fe 0x8441187c68043 0x8600280010006 0xc0008823021d) (w 0x208c0014023800a 0x16e412a81208053 0x11e41db82c2805f 0x16045f183610322)))) (q (q (q (w 0x2ba40448503005e 0x1f2c04d83c1099a 0x15843498ad70052 0xadc3d2863308b6) (w 0x8401180030002 0x1f1a00ec005003a 0x8600280010052 0x644325401d803a)) (q (w 0x92011c2c3057e 0xf141f08389027e 0x156c3d682610782 0x11fc17c87af003e) (w 0x116c07082e50556 0xe6c002815f0006 0x17200fc499002e 0x14001801d1046))) (q (q (w 0x19413b87c0804b 0x62a014c0050002 0x61c01480c301f2 0xb8c001845b05ca) (w 0x9400f80050516 0x14a001c01b003a 0x6ac0ec801503fe 0x127400180208037)) (q (w 0xd9402a88628007 0x9a200ec0050516 0x47a00fc1f500f6 0x11740d3817902a2) (w 0x1403a8199002a 0x540d481788043 0x7d400f807b02fe 0x5600280310042))))) (q (q (q (q (w 0x138c26582fd0169 0x22dc28485b706e6 0x28ac19c814f0cce 0x7e3d287ef0f52) (w 0x24a2010c0031256 0xc0108025825a 0x21400a854d039a 0xdac348815f07ea)) (q (w 0x1fca010c823000a 0x8401580031256 0x94a010c0170006 0x1a014c14f024e) (w 0x49c68f8ab31656 0x1afc0144007829e 0xf401280210f4a 0x166400340258006))) (q (q (w 0x1ebc05f82631b72 0x1e01087a5004a 0x1ffc27d814f0175 0x207401986270abe) (w 0x1e01080070016 0x2e0028001021d 0x14000800301e5 0x4600887c08043)) (q (w 0xc2ad87c3022e 0x7340084025800a 0x57c2ad8025002a 0x1f0c02e87a507ea) (w 0x31f2008c0050002 0x8c35780b1050e 0x138c33188851876 0x4bc4388b3f1682)))) (q (q (q (w 0x3bc1ed8c7b126e 0x1ef402f87c3010a 0x612011c0050016 0x11dc27a87b101b6) (w 0x21c42ae80ad032e 0x1194064808e804b 0x65402682c28053 0x197c15a869b008e)) (q (w 0x31dc5a081370cb2 0xa41d783ab0dde 0x21c428184e3004a 0x157401186330042) (w 0x1ef43e186910022 0x2c02e87a50002 0x140038003007a 0x4600087c68017))) (q (w 0x1e00280070016 0x7a005c4e71929 0x85400a854d039a 0x11cc00183f5063a) (w 0x104005800502be 0x5c003007a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581108),(1,213),(2,53),(3,16644489302),(4,136903425425472),(5,9445552687397764341800),(6,16710983744),(7,16712015912),(8,136347495432244),(9,7822284248208682704951),(11,1753174),(12,68725181480980),(13,8560140531147125874728),(14,140204444147844),(19,1144050659022061655),(22,14362280022),(24,134151425646644),(26,16711123029),(27,103366374359080),(30,17114497145),(31,172884213733461340495813698186902864511020),(32,1144030862041358423),(43,6752080356856828846167),(46,100059853537332),(56,136903425425462),(58,9195020328),(63,1108003718115483700),(66,16912449588),(67,136903426236500),(92,14362288213),(96,1121499673590276148),(101,140754200477736),(105,1107986125325435030),(107,1108003718585311284),(119,1135023667215573056),(134,968374534258720808),(136,41875671909497801828624671033093308457),(162,116556689252436),(175,11073388584),(177,1139528367697559616),(188,139100905914420),(195,11611185204),(210,100617059360808),(213,100616522227752),(237,792724804889280552),(245,9445872513898734010420),(250,9798992004),(255,12819341489),(265,16710942784),(266,8322211925),(270,824256050333138984),(277,74960411403087976164425768),(293,116556286443604),(322,14647106643980540108804),(325,12282388532),(369,15503646772),(391,68727664549933),(456,8523669591),(464,100615448461398),(487,118210453495860),(506,2007092),(538,1098981675453677620),(541,9076897063189559279668),(556,17114259508),(563,1107986125392363572),(667,12282011700),(676,16979255381),(896,954863736451006548),(978,1491011),(1040,56631157776466),(1041,1024065),(1070,66527836299312),(1075,7084351447509968093238),(1198,136903425441876),(1214,8389304352),(1238,9445881522749001547966),(1245,69825163092000),(1287,69827377872990),(1313,56630687973398),(1334,1117010369560707136),(1355,4362584112),(1599,2576128491667288936085707345477676),(1619,14610298740171107565634),(1656,50583374045252),(1676,8120885333),(1682,105007723020320),(1756,7382368297)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613628 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x5619c8263152d 0x10200fcd190f51 0x1a44005801f002a 0xc01e836b000e) (w 0x5641182148017 0x1c001800b0fe6 0x1f2c00982148017 0xc01e80010f7a)) (q (w 0x2c02e8007000a 0x140058011000a 0x92c1c8895c800f 0x7aa005c60f0006) (w 0x164425b89ad06ce 0x32c1318db90a12 0x1fdc2fd86850c4e 0x53c00280030016))) (q (q (w 0x140018009010a 0xc41180088017 0xd4004c0070016 0x53c004897d000e) (w 0x329c1428a428017 0x208467883af0756 0xb40b1844301de 0x1e9400180010936)) (q (w 0x84c00680090c1e 0x1e00280070016 0x14003800b00b9 0x2600283f4800f) (w 0x61a005c0050515 0x1421a400d800a 0x4e002843a8023 0x116200fc0050181)))) (q (q (q (w 0x140bc4021800a 0x9600284668047 0xb8a014c0050a6d 0x14042402b800a) (w 0xbe00283ce805b 0x2019c00502bd 0x1403f4001800a 0xc60028030806b)) (q (w 0x43201bc005006d 0x1406b4039800a 0xc00087bc800b 0xf60008a6c8077) (w 0x283a020c1450fe5 0x10e31c858118fe 0x24014803103e9 0xe4018c0070066))) (q (q (w 0x6c0184039800e 0x8740ed400f801e 0xa4018870100ea 0x1c0d280330006) (w 0x6e00380370046 0x1c43f589bb0081 0xe40a782b7099a 0xc00d87f5000e)) (q (w 0x1162a880568037 0x6e00d80390171 0x6ac11581ff03b5 0xcc014803100ea) (w 0x6e00d8007006e 0x6c01b8033001d 0xc01e401b800e 0xdc00780390036))))) (q (q (q (q (w 0x34a007c0070066 0xd40118011001a 0x11cc00480290742 0x217200dc0070c1a) (w 0xa62c9800f04c6 0x53c00283111a49 0x6c01640058c1a 0x6c00280068037)) (q (w 0x6e0018026800b 0x6a002c005002d 0x44400f401b8042 0x1fcc0148040803f) (w 0x1c01580030fda 0xc3c01f80428043 0x186c1ba833b066a 0x854131814f0b26))) (q (q (w 0x3464404880f0fbe 0x1c01580050042 0x1c002801b001e 0x6c00180868037) (w 0x160028015000e 0x741b28107003d 0x6e002803a802b 0x1400184730079)) (q (w 0x8c00c87c8803b 0x34062801105f2 0x42c01280d30026 0x7400b860d005e) (w 0x1400380090036 0x143df849b0013 0x1ef40228214801b 0x143e0800d0006)))) (q (w 0x219a008c0070056 0x152400887cb002a 0xadc00187bd001a 0x14007802b0016) (w 0x400380090c02 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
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
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u112 := (R u48 Z2435 48)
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
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1076,(R u37 Z1912 37),(R u121 Z3029 121)⟩,⟨Z285,(R u57 Z1239 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3262⟩,⟨(R u76 Z548 76),(R u14 Z1506 14),(R u48 Z2439 48),Z3769⟩,⟨(R u114 Z924 114),Z1641,(R u56 Z2767 56),Z4028⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1111 85),(R u37 Z1971 37),(R u57 Z3117 57)⟩,⟨Z385,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,Z3325⟩,⟨(R u79 Z656 79),Z1533,(R u114 Z2592 114),Z3900⟩,⟨Z959,(R u101 (R u65 Z1692 65) 101),Z2832,Z4049⟩⟩,⟨⟨Z87,(R u85 Z1159 85),Z2064,Z3186⟩,⟨(R u65 Z450 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u14 Z2339 14),Z3500⟩,⟨(R u79 Z772 79),(R Z1576 u15 15),Z2641,Z3985⟩,⟨Z992,(R u36 Z1771 36),(R u57 Z2926 57),Z4072⟩⟩,⟨⟨(R u65 Z130 65),Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z501 76),(R u21 Z1461 21),(R u48 Z2383 48),Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1596 79),(R u36 Z2667 36),Z4007⟩,⟨(R Z1040 u92 92),(R (R (R (R u36 Z1843 36) u40 40) u44 44) u164 164),(R u121 Z2942 121),Z4098⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4151,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1080 21),(R u101 Z1933 101),(R u121 Z3039 121)⟩,⟨Z300,(R u57 Z1251 57),(R u108 Z2202 108),Z3297⟩,⟨(R u79 Z556 79),(R u14 Z1512 14),(R (R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64) u176 176),Z3817⟩,⟨(R u114 Z928 114),Z1652,(R u114 Z2796 114),Z4033⟩⟩,⟨⟨(R u1 Z44 1),(R u21 Z1130 21),(R (R Z1983 u40 40) u167 167),(R u121 Z3137 121)⟩,⟨Z403,Z1331,(R u37 Z2290 37),Z3352⟩,⟨(R u14 Z672 14),Z1544,Z2610,Z3905⟩,⟨Z969,Z1712,Z2852,Z4054⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1169 85),(R u57 Z2076 57),Z3204⟩,⟨(R u14 Z466 14),Z1381,(R u48 Z2343 48),Z3517⟩,⟨(R u79 Z776 79),Z1580,Z2645,Z3989⟩,⟨(R (R Z1013 u28 28) u148 148),(R u36 Z1775 36),(R u121 Z2930 121),Z4077⟩⟩,⟨⟨(R u36 Z151 36),Z1203,(R u108 Z2147 108),Z3239⟩,⟨Z528,(R u85 Z1481 85),(R u48 Z2390 48),Z3645⟩,⟨(R u85 (R u65 Z873 65) 85),Z1601,(R u114 Z2688 114),Z4013⟩,⟨(R u21 Z1050 21),(R u101 Z1890 101),(R u121 Z2973 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4157,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1086 21),(R u101 Z1937 101),(R u108 Z3084 108)⟩,⟨Z336,(R u121 Z1274 121),Z2211,(R (R Z3315 u112 112) u120 120)⟩,⟨(R u108 (R u76 Z598 76) 108),(R u14 Z1516 14),(R u114 Z2574 114),Z3824⟩,⟨Z941,Z1656,Z2806,Z4037⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1141 21),(R u101 Z1988 101),Z3155⟩,⟨(R u1 Z408 1),(R Z1338 u92 92),(R u101 Z2317 101),Z3427⟩,⟨(R u14 Z684 14),Z1553,(R (R Z2618 u59 59) u179 179),Z3913⟩,⟨Z980,(R Z1737 u50 50),(R (R (R u56 (R Z2880 u40 40) 56) u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u65 Z115 65),Z1182,(R u121 Z2096 121),Z3208⟩,⟨(R u14 Z478 14),(R Z1391 u92 92),(R u14 Z2348 14),Z3524⟩,⟨(R u48 Z797 48),(R u79 Z1585 79),(R u56 (R u36 Z2653 36) 56),Z3995⟩,⟨Z1018,Z1808,(R u121 Z2934 121),Z4083⟩⟩,⟨⟨(R Z162 u12 12),Z1219,Z2168,Z3246⟩,⟨(R u79 (R u76 Z539 76) 79),(R u85 Z1488 85),Z2420,Z3665⟩,⟨Z897,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z4017⟩,⟨(R u85 Z1062 85),(R u101 Z1895 101),(R u121 Z2978 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1106 85),(R u101 Z1941 101),Z3105⟩,⟨(R Z349 u69 69),Z1288,(R u108 (R u76 Z2253 76) 108),Z3319⟩,⟨(R (R u76 Z612 76) u92 92),(R u14 Z1520 14),(R u114 Z2588 114),Z3868⟩,⟨Z946,(R u37 (R u1 Z1666 1) 37),(R u56 Z2814 56),Z4044⟩⟩,⟨⟨(R u65 Z68 65),(R Z1154 u151 151),(R u101 Z1998 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1353,(R u48 Z2330 48),Z3488⟩,⟨(R (R u14 Z696 14) u142 142),Z1560,Z2629,Z3981⟩,⟨Z985,(R u114 Z1758 114),(R (R (R u56 (R Z2885 u40 40) 56) u64 64) u184 184),Z4065⟩⟩,⟨⟨(R u65 Z126 65),Z1193,Z2112,Z3225⟩,⟨(R u76 Z489 76),(R u21 Z1449 21),(R (R Z2378 u78 78) u112 112),Z3602⟩,⟨(R u76 Z820 76),(R u79 Z1589 79),(R u36 Z2657 36),Z4003⟩,⟨Z1031,(R Z1814 u100 100),(R u121 Z2938 121),Z4092⟩⟩,⟨⟨Z179,(R Z1230 u120 120),Z2188,Z3258⟩,⟨(R u79 (R u76 Z544 76) 79),Z1500,(R u79 Z2426 79),Z3703⟩,⟨Z920,Z1634,(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨(R u85 Z1068 85),(R u101 (R Z1904 u69 69) 101),(R u121 Z2982 121),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4132,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1077 21),(R u37 Z1913 37),(R u121 Z3036 121)⟩,⟨Z286,(R u57 Z1242 57),(R u108 Z2197 108),Z3263⟩,⟨(R u79 Z551 79),Z1507,(R (R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64) u176 176),Z3773⟩,⟨(R u114 Z925 114),Z1642,(R u56 Z2768 56),Z4029⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1112 85),(R u37 Z1972 37),(R u57 Z3118 57)⟩,⟨Z400,(R (R Z1313 u58 58) u154 154),(R u37 Z2278 37),Z3326⟩,⟨(R u79 Z657 79),Z1537,(R u114 Z2593 114),Z3901⟩,⟨Z962,(R u101 (R u65 Z1698 65) 101),Z2849,Z4050⟩⟩,⟨⟨Z88,(R u85 Z1166 85),(R u57 Z2067 57),Z3197⟩,⟨Z455,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u48 Z2340 48),Z3501⟩,⟨(R u79 Z773 79),(R Z1577 u15 15),Z2642,Z3986⟩,⟨Z995,(R u36 Z1772 36),(R u57 Z2927 57),Z4073⟩⟩,⟨⟨Z139,(R u56 Z1200 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z505,(R u21 Z1462 21),(R u48 Z2385 48),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,(R u114 Z2675 114),Z4008⟩,⟨(R Z1041 u92 92),(R (R (R (R u36 Z1844 36) u40 40) u44 44) u164 164),(R u121 Z2943 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1081 21),(R u101 Z1934 101),(R u121 Z3040 121)⟩,⟨(R u79 Z331 79),(R u121 Z1265 121),(R u108 Z2203 108),Z3303⟩,⟨(R u79 Z557 79),Z1513,Z2488,Z3820⟩,⟨(R u114 Z929 114),(R Z1653 u92 92),(R u114 Z2797 114),Z4034⟩⟩,⟨⟨(R u1 Z45 1),(R u21 Z1131 21),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨Z404,(R Z1335 u92 92),(R Z2299 u173 173),Z3412⟩,⟨(R u14 Z674 14),(R Z1547 u78 78),Z2613,Z3907⟩,⟨Z970,(R u36 Z1723 36),(R Z2855 u120 120),Z4055⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1170 85),(R u57 Z2080 57),Z3205⟩,⟨Z469,(R Z1388 u92 92),(R u48 (R u14 Z2344 14) 48),Z3519⟩,⟨Z777,(R u79 Z1582 79),Z2646,Z3990⟩,⟨(R (R Z1014 u28 28) u148 148),Z1782,(R u121 Z2931 121),Z4078⟩⟩,⟨⟨(R u36 Z154 36),Z1213,(R u108 Z2154 108),Z3241⟩,⟨Z532,(R u85 Z1482 85),Z2394,Z3651⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,(R (R Z2698 u100 100) u120 120),Z4014⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1891 101),(R u121 (R u114 Z2974 114) 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),(R u101 Z1938 101),(R u108 Z3090 108)⟩,⟨(R u79 Z343 79),(R u121 Z1277 121),Z2214,(R (R Z3316 u112 112) u120 120)⟩,⟨(R u108 (R u76 Z600 76) 108),(R u14 Z1517 14),(R u114 Z2580 114),Z3825⟩,⟨Z943,(R Z1657 u92 92),(R u56 Z2811 56),Z4039⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1142 21),(R u101 Z1995 101),Z3158⟩,⟨(R u1 Z420 1),Z1339,(R u101 Z2320 101),Z3428⟩,⟨(R u14 Z685 14),Z1554,(R (R Z2619 u59 59) u179 179),Z3915⟩,⟨Z982,(R u114 Z1755 114),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4062⟩⟩,⟨⟨(R u65 Z116 65),Z1187,(R u121 Z2100 121),Z3209⟩,⟨Z479,(R Z1392 u92 92),Z2361,Z3525⟩,⟨(R u79 (R u76 Z808 76) 79),Z1586,(R u56 Z2654 56),Z3996⟩,⟨Z1021,Z1811,(R u121 Z2935 121),Z4084⟩⟩,⟨⟨(R u76 Z172 76),Z1220,Z2170,Z3247⟩,⟨(R u76 Z541 76),(R u85 Z1490 85),(R u79 Z2421 79),Z3666⟩,⟨Z900,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z4018⟩,⟨(R u85 Z1064 85),(R u101 Z1896 101),(R u121 Z2979 121),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1107 85),Z1958,(R u57 Z3106 57)⟩,⟨Z353,Z1305,(R u108 (R u76 Z2259 76) 108),Z3321⟩,⟨Z618,Z1522,(R u114 Z2589 114),Z3872⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),(R u56 Z2815 56),Z4045⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),(R u101 Z1999 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z441 65),Z1358,(R u48 Z2332 48),Z3491⟩,⟨(R u79 Z761 79),Z1562,Z2630,Z3982⟩,⟨Z988,(R Z1760 u100 100),(R u57 Z2923 57),Z4066⟩⟩,⟨⟨(R u65 Z127 65),(R u56 Z1195 56),Z2117,Z3226⟩,⟨Z495,(R u21 Z1452 21),(R (R Z2379 u78 78) u112 112),Z3610⟩,⟨Z830,(R u79 Z1591 79),(R u56 (R u36 Z2664 36) 56),Z4004⟩,⟨(R Z1036 u92 92),(R u36 Z1822 36),(R u121 Z2939 121),Z4093⟩⟩,⟨⟨(R u76 Z181 76),(R Z1231 u120 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3259⟩,⟨(R u79 (R u76 Z545 76) 79),Z1501,(R u79 Z2427 79),Z3752⟩,⟨Z921,Z1635,(R u101 (R u85 Z2745 85) 101),Z4023⟩,⟨(R u85 Z1069 85),Z1905,(R u121 Z3026 121),Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1078 21),(R (R Z1931 u40 40) u166 166),(R u121 Z3037 121)⟩,⟨(R (R Z297 u69 69) u78 78),(R u57 Z1245 57),(R u108 Z2198 108),Z3291⟩,⟨Z554,(R u14 Z1510 14),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3774⟩,⟨Z926,Z1647,(R u56 Z2769 56),Z4031⟩⟩,⟨⟨(R u1 Z39 1),Z1128,(R u37 Z1973 37),Z3129⟩,⟨Z401,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3327⟩,⟨(R u79 Z660 79),Z1539,Z2594,Z3902⟩,⟨Z967,(R u101 (R u65 Z1703 65) 101),Z2850,Z4051⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1167 85),(R u57 Z2070 57),Z3199⟩,⟨Z459,(R (R Z1367 u59 59) u155 155),(R u48 Z2341 48),Z3505⟩,⟨(R u79 Z774 79),(R Z1578 u15 15),Z2643,Z3987⟩,⟨Z1001,(R u36 Z1773 36),(R u57 Z2928 57),Z4074⟩⟩,⟨⟨Z141,(R u56 Z1201 56),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z510 u78 78),(R Z1470 u157 157),(R u48 Z2387 48),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1598 79),(R u114 Z2677 114),Z4011⟩,⟨(R u21 Z1044 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2944 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1083 21),(R u101 Z1935 101),(R u121 Z3041 121)⟩,⟨(R u79 Z334 79),(R u121 Z1268 121),(R u108 Z2204 108),(R (R Z3311 u112 112) u120 120)⟩,⟨Z558,(R u14 Z1514 14),(R Z2511 u50 50),Z3821⟩,⟨Z930,(R Z1654 u92 92),(R u114 Z2798 114),Z4035⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1133 21),(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨Z405,(R Z1336 u92 92),(R u101 Z2304 101),Z3424⟩,⟨(R u14 Z675 14),(R Z1550 u78 78),(R (R Z2615 u59 59) u179 179),Z3908⟩,⟨Z971,(R u36 Z1725 36),(R Z2856 u120 120),Z4058⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1171 85),Z2086,Z3206⟩,⟨(R u14 Z476 14),(R Z1389 u92 92),(R u48 (R u14 Z2345 14) 48),Z3521⟩,⟨(R u48 (R u14 Z792 14) 48),Z1583,Z2647,Z3991⟩,⟨(R (R Z1015 u28 28) u148 148),Z1785,(R u121 Z2932 121),Z4081⟩⟩,⟨⟨(R u36 Z157 36),Z1214,(R u108 Z2158 108),Z3242⟩,⟨(R (R Z533 u12 12) u15 15),(R u85 Z1484 85),Z2399,Z3661⟩,⟨Z883,Z1609,Z2700,Z4015⟩,⟨(R u85 Z1060 85),(R u101 Z1892 101),(R u121 Z2976 121),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1104 85),(R u101 Z1939 101),(R u108 Z3095 108)⟩,⟨(R u79 Z344 79),(R u121 Z1280 121),Z2222,Z3317⟩,⟨(R u108 (R u76 Z604 76) 108),Z1518,(R u114 Z2583 114),Z3854⟩,⟨Z944,(R Z1658 u92 92),(R u56 Z2812 56),Z4040⟩⟩,⟨⟨(R u65 Z66 65),(R u21 Z1143 21),(R u101 Z1996 101),Z3168⟩,⟨(R u1 Z421 1),(R Z1340 u92 92),Z2325,Z3430⟩,⟨(R u14 Z687 14),Z1557,Z2626,Z3916⟩,⟨Z983,Z1756,(R (R u56 (R Z2882 u40 40) 56) u184 184),Z4063⟩⟩,⟨⟨(R u65 Z117 65),(R u56 Z1189 56),(R u121 Z2102 121),Z3210⟩,⟨(R Z483 u12 12),Z1393,Z2372,Z3545⟩,⟨(R u79 (R u76 Z809 76) 79),(R u79 Z1587 79),(R u36 Z2655 36),Z3997⟩,⟨Z1022,(R Z1812 u100 100),(R u121 Z2936 121),Z4089⟩⟩,⟨⟨(R u76 Z175 76),Z1222,Z2181,Z3251⟩,⟨(R u76 Z542 76),(R u85 Z1493 85),(R u79 Z2424 79),Z3668⟩,⟨(R Z906 u50 50),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z4019⟩,⟨(R u85 Z1065 85),(R u101 Z1898 101),(R u121 (R u114 Z2980 114) 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4166,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u57 Z3111 57)⟩,⟨Z370,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 (R u76 Z2265 76) 108),Z3322⟩,⟨(R u14 Z624 14),Z1527,(R u114 Z2590 114),Z3898⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),Z2823,Z4047⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),(R u101 Z2000 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z447 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u48 (R u14 Z2333 14) 48),Z3495⟩,⟨(R u79 Z768 79),Z1566,Z2636,Z3983⟩,⟨Z989,Z1765,(R u57 Z2924 57),Z4068⟩⟩,⟨⟨(R u65 Z128 65),Z1196,Z2135,Z3227⟩,⟨(R u76 Z499 76),(R u21 Z1456 21),(R (R Z2381 u78 78) u112 112),Z3613⟩,⟨(R u21 (R u1 Z836 1) 21),Z1592,(R u56 Z2665 56),Z4005⟩,⟨(R Z1037 u92 92),(R (R (R (R u36 Z1839 36) u40 40) u44 44) u164 164),(R u121 Z2940 121),Z4094⟩⟩,⟨⟨(R u76 Z184 76),(R Z1232 u120 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3260⟩,⟨(R u76 Z546 76),(R u14 Z1503 14),(R u79 Z2428 79),Z3756⟩,⟨(R u114 Z922 114),Z1636,(R u101 (R u85 Z2746 85) 101),Z4024⟩,⟨(R u85 Z1073 85),(R u37 Z1910 37),(R u121 Z3027 121),Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4149,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u21 Z1079 21),(R u101 Z1932 101),(R u121 Z3038 121)⟩,⟨(R (R Z298 u69 69) u78 78),(R u57 Z1248 57),(R u108 Z2201 108),Z3294⟩,⟨(R u79 Z555 79),Z1511,(R (R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64) u176 176),Z3816⟩,⟨(R u114 Z927 114),Z1648,(R Z2778 u50 50),Z4032⟩⟩,⟨⟨(R u1 Z43 1),Z1129,(R u37 Z1974 37),(R u121 Z3132 121)⟩,⟨Z402,Z1319,(R u37 Z2287 37),Z3328⟩,⟨(R (R Z669 u69 69) u78 78),Z1541,Z2606,Z3903⟩,⟨Z968,(R u101 (R u65 Z1704 65) 101),Z2851,Z4052⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1168 85),(R u57 Z2074 57),Z3200⟩,⟨(R u14 Z465 14),Z1378,(R u48 (R u14 Z2342 14) 48),Z3506⟩,⟨(R u79 Z775 79),(R Z1579 u15 15),Z2644,Z3988⟩,⟨(R (R Z1011 u28 28) u148 148),(R u36 Z1774 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4076⟩⟩,⟨⟨(R u36 Z148 36),(R u56 Z1202 56),(R u108 Z2145 108),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z512,(R u85 Z1475 85),(R u48 Z2388 48),Z3644⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1599 79),Z2682,Z4012⟩,⟨(R u21 Z1046 21),(R u101 Z1889 101),(R u121 Z2945 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4156,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1085 21),(R u101 Z1936 101),Z3052⟩,⟨(R u79 Z335 79),(R u121 Z1271 121),(R u108 Z2205 108),(R (R Z3314 u112 112) u120 120)⟩,⟨(R u108 (R u76 Z595 76) 108),Z1515,(R u121 (R u114 Z2516 114) 121),Z3823⟩,⟨Z936,(R Z1655 u92 92),(R Z2803 u120 120),Z4036⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1140 21),(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨Z406,(R Z1337 u92 92),(R u101 Z2311 101),Z3425⟩,⟨(R u14 Z683 14),(R Z1551 u78 78),(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨Z972,(R u36 Z1727 36),(R u56 Z2863 56),Z4059⟩⟩,⟨⟨(R u1 Z104 1),Z1180,(R u121 Z2093 121),Z3207⟩,⟨(R u14 Z477 14),(R Z1390 u92 92),Z2346,Z3522⟩,⟨(R u48 (R u14 Z793 14) 48),Z1584,(R u56 Z2652 56),Z3992⟩,⟨Z1016,Z1791,(R u121 Z2933 121),Z4082⟩⟩,⟨⟨(R u36 Z160 36),Z1216,(R u108 Z2159 108),Z3245⟩,⟨(R (R Z534 u12 12) u15 15),(R u85 Z1487 85),(R Z2408 u15 15),Z3663⟩,⟨Z894,Z1620,(R u37 (R u21 Z2710 21) 37),Z4016⟩,⟨(R u85 Z1061 85),(R u101 Z1894 101),(R u121 (R u114 Z2977 114) 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1105 85),(R u101 Z1940 101),(R Z3100 u92 92)⟩,⟨(R u79 Z346 79),Z1282,(R u108 Z2252 108),Z3318⟩,⟨(R u108 (R u76 Z606 76) 108),(R u14 Z1519 14),(R u114 Z2586 114),Z3866⟩,⟨Z945,Z1659,(R u56 Z2813 56),Z4043⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1144 21),(R u101 Z1997 101),Z3178⟩,⟨(R Z429 u137 137),Z1341,Z2329,Z3446⟩,⟨(R u14 Z690 14),Z1558,Z2627,Z3917⟩,⟨Z984,(R u114 Z1757 114),(R (R (R u56 (R Z2884 u40 40) 56) u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u65 Z118 65),(R u56 Z1191 56),(R u121 Z2106 121),Z3211⟩,⟨(R u76 Z488 76),Z1447,(R (R Z2377 u78 78) u112 112),Z3546⟩,⟨(R u79 Z811 79),Z1588,Z2656,Z3998⟩,⟨Z1028,(R Z1813 u100 100),(R u121 Z2937 121),Z4090⟩⟩,⟨⟨(R u76 Z178 76),Z1225,Z2183,Z3252⟩,⟨(R u79 (R u76 Z543 76) 79),Z1496,Z2425,Z3670⟩,⟨(R Z908 u50 50),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨(R u85 Z1066 85),(R u101 Z1901 101),(R u121 (R u114 Z2981 114) 121),Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4167,Z35,Z35⟩,(R u85 Z1110 85),(R u37 Z1970 37),(R u57 Z3112 57)⟩,⟨(R (R Z378 u40 40) u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R u108 (R Z2270 u100 100) 108) u112 112),Z3323⟩,⟨(R (R Z644 u5 5) u15 15),Z1530,(R u114 Z2591 114),Z3899⟩,⟨Z957,(R u37 (R u1 Z1678 1) 37),Z2824,Z4048⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1158 85),(R (R (R Z2058 u100 100) u112 112) u120 120),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2335,Z3496⟩,⟨(R u79 Z771 79),Z1571,Z2639,Z3984⟩,⟨Z990,(R u36 Z1770 36),(R u57 Z2925 57),Z4069⟩⟩,⟨⟨(R u65 Z129 65),(R u56 Z1197 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R u76 Z500 76),(R u21 Z1458 21),Z2382,Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1595 79),(R u56 (R u36 Z2666 36) 56),Z4006⟩,⟨(R Z1039 u92 92),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2941 121),Z4097⟩⟩,⟨⟨(R Z190 u100 100),Z1235,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3261⟩,⟨(R u76 Z547 76),Z1504,(R Z2429 u112 112),Z3767⟩,⟨Z923,Z1640,Z2753,Z4027⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),(R u121 Z3028 121),Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
