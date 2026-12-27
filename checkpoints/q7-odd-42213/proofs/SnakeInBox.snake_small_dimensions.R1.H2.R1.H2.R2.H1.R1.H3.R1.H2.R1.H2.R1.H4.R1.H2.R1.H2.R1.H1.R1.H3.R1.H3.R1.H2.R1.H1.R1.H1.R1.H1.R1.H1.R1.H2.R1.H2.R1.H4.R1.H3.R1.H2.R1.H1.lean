import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2601304 : Store4 := (node (node (node (node (node (lf 57349) (lf 1531963) (lf 15101321423) (lf 117659019165736)) (node (lf 1543675923) (lf 954875284611965060) (lf 16980484301) (lf 1543675923)) (node (lf 999903581216882830) (lf 6375989319) (lf 8523833435) (lf 999903581216882830)) (node (lf 12684992677) (lf 1108007568553951430) (lf 3277083) (lf 12684992677))) (node (node (lf 10000375941) (lf 499757) (lf 53332622835744) (lf 126456051843126)) (node (lf 14295408787) (lf 127008023044231) (lf 139654017433774) (lf 14295408787)) (node (lf 12148088997) (lf 1712209) (lf 139104127525053) (lf 12148088997)) (node (lf 11745419407) (lf 14967070931) (lf 3162431) (lf 11745419407))) (node (node (lf 11208417415) (lf 69823216672815) (lf 1099008066618687652) (lf 139652204838996)) (node (lf 12282159239) (lf 1044945627757707400) (lf 2056403) (lf 12282159239)) (node (lf 127005875314855) (lf 1728595) (lf 9445881521099734106334) (lf 127005875314855)) (node (lf 3691405331) (lf 8389402717) (lf 3342667) (lf 3691405331))) (node (node (lf 11342585993) (lf 4026925088) (lf 9076870068535266164902) (lf 2064508)) (node (lf 14698373275) (lf 7315497029) (lf 16712130775) (lf 14698373275)) (node (lf 163831125229612) (lf 46734747664404) (lf 3219847) (lf 163831125229612)) (node (lf 34638307680279) (lf 69825498701915) (lf 3252619) (lf 34638307680279)))) (node (node (node (lf 1106053) (lf 12819325083) (lf 17114587355) (lf 138549740404776)) (node (lf 12013707411) (lf 47833655336967) (lf 1957999) (lf 12013707411)) (node (lf 6509830161) (lf 7449731087) (lf 17114833147) (lf 6509830161)) (node (lf 15906218125) (lf 1108007568553853078) (lf 3309861) (lf 15906218125))) (node (node (lf 7231862348606289805445) (lf 68723570810925) (lf 1153045214564941984) (lf 139650191573046)) (node (lf 14295670933) (lf 1646665) (lf 811091) (lf 14295670933)) (node (lf 12148056197) (lf 53331750363153) (lf 9335178535360133824700) (lf 12148056197)) (node (lf 16040452239) (lf 16846119067) (lf 3227973) (lf 16040452239))) (node (node (lf 1122313) (lf 17114325179) (lf 61029808136231) (lf 136353804124246)) (node (lf 118209782145171) (lf 745549) (lf 9224480056518695862450) (lf 118209782145171)) (node (lf 127005875298439) (lf 5839151123) (lf 9445881518900173848766) (lf 127005875298439)) (node (lf 12550856883) (lf 8389369933) (lf 3277151) (lf 12550856883))) (node (node (lf 112161729912964) (lf 46734143692805) (lf 66527500754985) (lf 139654889193596)) (node (lf 4093911061) (lf 14832771277) (lf 17114783927) (lf 4093911061)) (node (lf 12483674284) (lf 1098999269653364884) (lf 3293443) (lf 12483674284)) (node (lf 34088551858198) (lf 69825364451415) (lf 3277179) (lf 34088551858198)))) (node (node (node (lf 1089541) (lf 499771) (lf 17114587343) (lf 126455917625396)) (node (lf 1220629) (lf 118211393167559) (lf 1648378493358686254) (lf 1220629)) (node (lf 15100813457) (lf 16040730831) (lf 1144052860663316666) (lf 15100813457)) (node (lf 7449485359) (lf 8255152219) (lf 3227943) (lf 7449485359))) (node (node (lf 2617434119) (lf 103916332548268) (lf 23757373539) (lf 138551887888456)) (node (lf 47832446984199) (lf 468418346611163204) (lf 2023669) (lf 47832446984199)) (node (lf 25841275035655) (lf 114912858284177) (lf 69827176415294) (lf 25841275035655)) (node (lf 3288702993) (lf 6510321755) (lf 3260743) (lf 3288702993))) (node (node (lf 9740061023700435124228) (lf 17114325167) (lf 495453140528185382) (lf 1835104)) (node (lf 118209782145159) (lf 1794253) (lf 2072821) (lf 118209782145159)) (node (lf 26940786663461) (lf 14698602707) (lf 141304358969569) (lf 26940786663461)) (node (lf 32988906012708) (lf 123709890928845) (lf 3342691) (lf 32988906012708))) (node (node (lf 13892706439) (lf 13758963909) (lf 15638257833) (lf 13892706439)) (node (lf 414364153214615564) (lf 15906611405) (lf 2039929) (lf 414364153214615564)) (node (lf 7315267629) (lf 1761367) (lf 3178761) (lf 7315267629)) (node (lf 9076653868811560468630) (lf 12913288357382577635406) (lf 126453501706256) (lf 9076653868811560468630)))) (node (node (node (lf 4630683653) (lf 8389107771) (lf 53332690051105) (lf 109963377180726)) (node (lf 3556941829) (lf 118210990497927) (lf 131407143362735) (lf 3556941829)) (node (lf 29140078338053) (lf 13893165199) (lf 68727664771132) (lf 29140078338053)) (node (lf 7449600047) (lf 4501428942933745877018) (lf 3244331) (lf 7449600047))) (node (node (lf 11208302727) (lf 4228309039) (lf 1099008067021586628) (lf 126458065109076)) (node (lf 14429642899) (lf 114912455614661) (lf 2056439) (lf 14429642899)) (node (lf 56628540203047) (lf 123709085524113) (lf 141304358887647) (lf 56628540203047)) (node (lf 3691421747) (lf 53332555767885) (lf 3195211) (lf 3691421747))) (node (node (lf 13490004103) (lf 34088887386144) (lf 9076870068535266394310) (lf 1884262)) (node (lf 1319061) (lf 5436448837) (lf 2007221) (lf 1319061)) (node (lf 468400752277356552) (lf 1744981) (lf 141304291852512) (lf 468400752277356552)) (node (lf 12148170901) (lf 1008927827197329612) (lf 3211631) (lf 12148170901))) (node (node (lf 7674638256168252850316) (lf 13490495621) (lf 15638012073) (lf 7674638256168252850316)) (node (lf 999887088542466190) (lf 1695823) (lf 2056315) (lf 999887088542466190)) (node (lf 7315365933) (lf 47834259308566) (lf 3211543) (lf 7315365933)) (node (lf 1482921) (lf 123710025162959) (lf 139647641436176) (lf 1482921))))) (node (node (node (node (lf 155653) (lf 8254906427) (lf 17114603743) (lf 123156577386536)) (node (lf 3422740499) (lf 1630279) (lf 16980484269) (lf 3422740499)) (node (lf 1318945) (lf 7449731143) (lf 8523833403) (lf 1318945)) (node (lf 11611185293) (lf 999917328870719638) (lf 3178789) (lf 11611185293))) (node (node (lf 11074117765) (lf 8389107757) (lf 53332488618016) (lf 1490998)) (node (lf 117110136283283) (lf 963883583378350214) (lf 1007715) (lf 117110136283283)) (node (lf 11342749829) (lf 53331750412361) (lf 9445872513900345131228) (lf 11342749829)) (node (lf 16040452263) (lf 16846151899) (lf 3309887) (lf 16040452263))) (node (node (lf 13355901063) (lf 11732696719070832541742) (lf 1099008067021340836) (lf 123159664394326)) (node (lf 14429642887) (lf 1044949476249747592) (lf 2056371) (lf 14429642887)) (node (lf 127004935774343) (lf 5839167571) (lf 9445881521099734106302) (lf 127004935774343)) (node (lf 11289668611578937106450) (lf 68725718556749) (lf 3211601) (lf 11289668611578937106450))) (node (node (lf 13490069641) (lf 1613893) (lf 9076870067985174806694) (lf 2080894)) (node (lf 119859250946194) (lf 5167947789) (lf 16712130743) (lf 119859250946194)) (node (lf 1433773) (lf 121510330785941) (lf 3227907) (lf 1433773)) (node (lf 30239992635415) (lf 53332690001999) (lf 3162491) (lf 30239992635415)))) (node (node (node (lf 1204357) (lf 12550824091) (lf 140202699579599) (lf 139649252048936)) (node (lf 12013723795) (lf 56630687948871) (lf 69826438291535) (lf 12013723795)) (node (lf 1319057) (lf 4058707078566841466894) (lf 16980599003) (lf 1319057)) (node (lf 1433647) (lf 9076798001593970114710) (lf 3326245) (lf 1433647))) (node (node (lf 1105927) (lf 8389107765) (lf 1153045214564843680) (lf 123158724870216)) (node (lf 954862087049461892) (lf 44535120453701) (lf 811059) (lf 954862087049461892)) (node (lf 810742502202318980) (lf 12396576851988690042896) (lf 2089087) (lf 810742502202318980)) (node (lf 1450033) (lf 9224371956933029675162) (lf 3293509) (lf 1450033))) (node (node (lf 40134925950983) (lf 12819292335) (lf 495453140528414790) (lf 138552827412566)) (node (lf 12282159239) (lf 745551) (lf 16980582645) (lf 12282159239)) (node (lf 819750800968704134) (lf 14430150867) (lf 9408965512754617893054) (lf 819750800968704134)) (node (lf 12282388627) (lf 123709890978005) (lf 3318163) (lf 12282388627))) (node (node (lf 9731956871) (lf 1459208065542299652) (lf 66527500509225) (lf 9731956871)) (node (lf 6241394709) (lf 15906513101) (lf 16577781975) (lf 6241394709)) (node (lf 1417261) (lf 1098995421161226388) (lf 3318163) (lf 1417261)) (node (lf 30239925518358) (lf 69825364418639) (lf 3309947) (lf 30239925518358)))) (node (node (node (lf 1409359877) (lf 8389107771) (lf 9371954918371161194702) (lf 1474612)) (node (lf 3556941843) (lf 127007486189767) (lf 1648386740299874350) (lf 3556941843)) (node (lf 1351717) (lf 14027448463) (lf 2072701) (lf 1351717)) (node (lf 4228243495) (lf 6376087635) (lf 3326247) (lf 4228243495))) (node (node (lf 4764917767) (lf 1564735) (lf 1892579) (lf 139651399532616)) (node (lf 1252030384766599174) (lf 468414498119122952) (lf 2007267) (lf 1252030384766599174)) (node (lf 56628003282983) (lf 123709085573265) (lf 69826371108926) (lf 56628003282983)) (node (lf 3288670225) (lf 68725718605909) (lf 3293511) (lf 3288670225))) (node (node (lf 9740205138888510980100) (lf 1144019321196298414) (lf 128108608413863) (lf 136354475212896)) (node (lf 1237141) (lf 1794255) (lf 16980549845) (lf 1237141)) (node (lf 468400752277372964) (lf 14430134419) (lf 141304224751841) (lf 468400752277372964)) (node (lf 32988906012692) (lf 139103322218709) (lf 3178861) (lf 32988906012692))) (node (node (lf 927837190414786694) (lf 112713432342661) (lf 136904835915977) (lf 927837190414786694)) (node (lf 10805797015) (lf 14832738445) (lf 17249018101) (lf 10805797015)) (node (lf 4094009381) (lf 52232641372183) (lf 3211529) (lf 4094009381)) (node (lf 1499317) (lf 123710025195735) (lf 1179664) (lf 1499317)))) (node (node (node (lf 4630814725) (lf 4094074925) (lf 53332689952801) (lf 116560447045686)) (node (lf 5704425477) (lf 127007083520135) (lf 140203773255855) (lf 5704425477)) (node (lf 1315075283132653572) (lf 16040845519) (lf 68726725247036) (lf 1315075283132653572)) (node (lf 4058562945784431820814) (lf 14967087323) (lf 3309867) (lf 4058562945784431820814))) (node (node (lf 13355786375) (lf 8523341879) (lf 1099008067021586596) (lf 1736788)) (node (lf 1237127) (lf 128107132035271) (lf 2023651) (lf 1237127)) (node (lf 56628540137479) (lf 1008921229322191048) (lf 141304358887615) (lf 56628540137479)) (node (lf 3959857203) (lf 68725987057749) (lf 3244363) (lf 3959857203))) (node (node (lf 9731907717) (lf 4161241136) (lf 9076870068535266394278) (lf 138553901154406)) (node (lf 87970997764232) (lf 6241787981) (lf 16443416757) (lf 87970997764232)) (node (lf 385069) (lf 51132995510293) (lf 3162371) (lf 385069)) (node (lf 9002857884217955877012) (lf 1135030266232520908) (lf 3285391) (lf 9002857884217955877012))) (node (node (lf 7674638256168252850312) (lf 14295867589) (lf 1117020816129196200) (lf 7674638256168252850312)) (node (lf 999903581619568790) (lf 5436465223) (lf 8523849851) (lf 999903581619568790)) (node (lf 11879686309) (lf 51682885550102) (lf 3277079) (lf 11879686309)) (node (lf 2039989) (lf 140202833862871) (lf 98967321215016) (lf 2039989))))) (node (node (node (node (lf 155655) (lf 12819341499) (lf 140202699612375) (lf 1376296)) (node (lf 3025491222364862709779) (lf 47834058006599) (lf 15906480301) (lf 3025491222364862709779)) (node (lf 270353) (lf 5302181903) (lf 8255135803) (lf 270353)) (node (lf 15906218149) (lf 1108007568553951382) (lf 3195173) (lf 15906218149))) (node (node (lf 11074183301) (lf 1024061) (lf 1153045214564942032) (lf 136351656640566)) (node (lf 12147925125) (lf 1035941177416278150) (lf 1007699) (lf 12147925125)) (node (lf 12148121765) (lf 53331750395977) (lf 9445872513900345131196) (lf 12148121765)) (node (lf 12819226767) (lf 14967070875) (lf 3350935) (lf 12819226767))) (node (node (lf 13356032135) (lf 12819325111) (lf 1892455) (lf 126458199326806)) (node (lf 14429905047) (lf 1044949476249731208) (lf 1859795) (lf 14429905047)) (node (lf 127005875364007) (lf 6107603027) (lf 9445881521099733975230) (lf 127005875364007)) (node (lf 12550840499) (lf 6241820749) (lf 3293521) (lf 12550840499))) (node (node (lf 13490266249) (lf 46734412161093) (lf 1908841) (lf 138555109113976)) (node (lf 4093861909) (lf 7315628109) (lf 17114783975) (lf 4093861909)) (node (lf 1532077) (lf 1098999269653364932) (lf 3252619) (lf 1532077)) (node (lf 34638307581975) (lf 69825498701911) (lf 3187075) (lf 34638307581975)))) (node (node (node (lf 1204359) (lf 1548349) (lf 14967038159) (lf 109963242962996)) (node (lf 12013756563) (lf 56630687883271) (lf 69826438291503) (lf 12013756563)) (node (lf 1843361) (lf 14027448519) (lf 17114816731) (lf 1843361)) (node (lf 3288719399) (lf 1794139) (lf 3162407) (lf 3288719399))) (node (node (lf 1543577607) (lf 139100906021045) (lf 1153045214430625952) (lf 126457259802696)) (node (lf 1237015) (lf 40136939708425) (lf 679987) (lf 1237015)) (node (lf 1368103) (lf 12396644407632502292496) (lf 69827176546398) (lf 1368103)) (node (lf 3288719401) (lf 1810525) (lf 3342661) (lf 3288719401))) (node (node (lf 40134925950981) (lf 140200551833775) (lf 495453140528414758) (lf 139652339056726)) (node (lf 14429642887) (lf 181425459019852) (lf 2040053) (lf 14429642887)) (node (lf 1035923583082487942) (lf 14698586323) (lf 141304359002361) (lf 1035923583082487942)) (node (lf 837769598330101906) (lf 139103322218715) (lf 3162467) (lf 837769598330101906))) (node (node (lf 11745239183) (lf 1459212463857246212) (lf 16712016103) (lf 11745239183)) (node (lf 6241624085) (lf 14832738501) (lf 16577781943) (lf 6241624085)) (node (lf 3288703013) (lf 9003002017000365523092) (lf 3326211) (lf 3288703013)) (node (lf 34088551759894) (lf 12913153249393756520526) (lf 100065222246416) (lf 34088551759894)))) (node (node (node (lf 4630585349) (lf 4094124085) (lf 1843297) (lf 138550545711156)) (node (lf 5704425491) (lf 113812943986823) (lf 140203773452495) (lf 5704425491)) (node (lf 29140078370853) (lf 14966972615) (lf 68727664902236) (lf 29140078370853)) (node (lf 3154436111) (lf 8255168603) (lf 3162411) (lf 3154436111))) (node (node (lf 4765048839) (lf 4228341815) (lf 15906709701) (lf 117661971955796)) (node (lf 1252047976952643590) (lf 468418346611163144) (lf 2007251) (lf 1252047976952643590)) (node (lf 30239321546759) (lf 123709085556937) (lf 141304358985967) (lf 30239321546759)) (node (lf 97318457409704) (lf 6241869909) (lf 3342663) (lf 97318457409704))) (node (node (lf 9731907719) (lf 4228358193) (lf 127008828350631) (lf 138553498501216)) (node (lf 1319063) (lf 14631420108) (lf 16980549813) (lf 1319063)) (node (lf 468396903785332744) (lf 14698569875) (lf 141304291885304) (lf 468396903785332744)) (node (lf 29140413874196) (lf 139103322218701) (lf 3309933) (lf 29140413874196))) (node (node (lf 7674566190327676371080) (lf 14295834821) (lf 128108608430249) (lf 7674566190327676371080)) (node (lf 14966841505) (lf 15906480269) (lf 17249018089) (lf 14966841505)) (node (lf 3020201997) (lf 51682885648454) (lf 3326217) (lf 3020201997)) (node (lf 1499305) (lf 140202833862875) (lf 136349106503696) (lf 1499305)))) (node (node (node (lf 10000343173) (lf 499765) (lf 53332622934096) (lf 117659958689846)) (node (lf 5704687637) (lf 127008023109831) (lf 139654017630414) (lf 5704687637)) (node (lf 1315079681447600132) (lf 16040714383) (lf 141304224768221) (lf 1315079681447600132)) (node (lf 11879702671) (lf 16846135515) (lf 3326251) (lf 11879702671))) (node (node (lf 11208351879) (lf 8523341871) (lf 1062977070576468132) (lf 136353669906516)) (node (lf 1499287) (lf 1044949476249747652) (lf 2023635) (lf 1499287)) (node (lf 10847144907794660253702) (lf 941365585509941392) (lf 140204578824415) (lf 10847144907794660253702)) (node (lf 3557187603) (lf 6510321749) (lf 3260747) (lf 3557187603))) (node (node (lf 11342520453) (lf 4161241120) (lf 8781695141208057757862) (lf 139653412798566)) (node (lf 1270064576834265106) (lf 7315529805) (lf 17114800375) (lf 1270064576834265106)) (node (lf 483373) (lf 50583239802948) (lf 3187075) (lf 483373)) (node (lf 1499191) (lf 1826911) (lf 3309935) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 13758931077) (lf 1941613) (lf 7674638256168252833928)) (node (lf 999903581619568782) (lf 6376005711) (lf 8389615707) (lf 999903581619568782)) (node (lf 11879686285) (lf 122609976631495) (lf 3293463) (lf 11879686285)) (node (lf 2039977) (lf 15101321431) (lf 100066832859176) (lf 2039977))))) (node (node (node (node (lf 141838207991812) (lf 12685107355) (lf 14967070935) (lf 136350717116456)) (node (lf 10134659219) (lf 56630687899719) (lf 138554371571884) (lf 10134659219)) (node (lf 794657) (lf 7449862223) (lf 13946306041455445753914) (lf 794657)) (node (lf 15906349229) (lf 1108003719927611542) (lf 3227941) (lf 15906349229))) (node (node (lf 13221798021) (lf 4094074925) (lf 1013431976714698912) (lf 138550679928886)) (node (lf 14295408773) (lf 1035945575865442438) (lf 1007667) (lf 14295408773)) (node (lf 11611185285) (lf 53331750395921) (lf 9445872513900345000124) (lf 11611185285)) (node (lf 16040583343) (lf 14698569883) (lf 3178821) (lf 16040583343))) (node (node (lf 7305658333200028598407) (lf 140200551866551) (lf 61029808365639) (lf 1753174)) (node (lf 14429642899) (lf 647245) (lf 1728691) (lf 14429642899)) (node (lf 127005338427527) (lf 6107619411) (lf 9445881521099197104318) (lf 127005338427527)) (node (lf 12148170899) (lf 8389369941) (lf 3211615) (lf 12148170899))) (node (node (lf 9887797121270329483268) (lf 42336097181701) (lf 66527500755017) (lf 139654620758136)) (node (lf 6241624091) (lf 14027432133) (lf 17114783959) (lf 6241624091)) (node (lf 1532079) (lf 990909030104334484) (lf 3260675) (lf 1532079)) (node (lf 34088551858214) (lf 69825498701903) (lf 3219847) (lf 34088551858214)))) (node (node (node (lf 9798992004) (lf 4094124085) (lf 17114587351) (lf 123157382692916)) (node (lf 14161240211) (lf 12027736546106405347334) (lf 1648386740300070990) (lf 14161240211)) (node (lf 15100813457) (lf 14966989007) (lf 17114816699) (lf 15100813457)) (node (lf 4228259887) (lf 6376104027) (lf 3211559) (lf 4228259887))) (node (node (lf 4764803079) (lf 139100905971885) (lf 1859683) (lf 1638472)) (node (lf 47832446984211) (lf 44535120437257) (lf 67076786634802) (lf 47832446984211)) (node (lf 30239724216359) (lf 123709085573321) (lf 69827176546366) (lf 30239724216359)) (node (lf 3288703017) (lf 53332555817045) (lf 3162439) (lf 3288703017))) (node (node (lf 40134926016521) (lf 17114325175) (lf 468430992672604198) (lf 126458870415456)) (node (lf 14429905047) (lf 1695949) (lf 16712114389) (lf 14429905047)) (node (lf 1384489) (lf 14295916691) (lf 141304359002337) (lf 1384489)) (node (lf 1482805) (lf 139103053766869) (lf 3309923) (lf 1482805))) (node (node (lf 13892722831) (lf 117111747322053) (lf 15638257865) (lf 13892722831)) (node (lf 270233571573268492) (lf 15906480325) (lf 16577650871) (lf 270233571573268492)) (node (lf 4094042157) (lf 1098999269653250196) (lf 3350935) (lf 4094042157)) (node (lf 105015642742935) (lf 12913288357932669026382) (lf 123154966773776) (lf 105015642742935)))) (node (node (node (lf 2483200005) (lf 68723570860085) (lf 53332690051153) (lf 139650057355316)) (node (lf 46732801122323) (lf 127008023060679) (lf 140203773452463) (lf 46732801122323)) (node (lf 29139809902597) (lf 16040714439) (lf 68727664902204) (lf 29139809902597)) (node (lf 4228243471) (lf 6376087579) (lf 3195179) (lf 4228243471))) (node (node (lf 10134560903) (lf 8523341883) (lf 15906414757) (lf 123159530176596)) (node (lf 1237139) (lf 468418346611146760) (lf 2007219) (lf 1237139)) (node (lf 56628540153895) (lf 123709085556881) (lf 141304358985951) (lf 56628540153895)) (node (lf 1466419) (lf 8389369947) (lf 3162443) (lf 1466419))) (node (node (lf 11342520455) (lf 4228259873) (lf 131407143297191) (lf 139653010145376)) (node (lf 1237129) (lf 1679437) (lf 2007253) (lf 1237129)) (node (lf 468400752277372936) (lf 981902380739747986) (lf 141304291885280) (lf 468400752277372936)) (node (lf 32988905898004) (lf 139103053717709) (lf 3342701) (lf 32988905898004))) (node (node (lf 7674638247921714299016) (lf 117111478853765) (lf 16712016073) (lf 7674638247921714299016)) (node (lf 855771900466610318) (lf 8707854109071898083468) (lf 1153058410315284712) (lf 855771900466610318)) (node (lf 7315234853) (lf 51682885648406) (lf 3293453) (lf 7315234853)) (node (lf 2039991) (lf 15101321435) (lf 138548129792016) (lf 2039991)))) (node (node (node (lf 13221568645) (lf 8389107765) (lf 53332622934048) (lf 123157516910646)) (node (lf 46732801122309) (lf 127007486173319) (lf 131407076245678) (lf 46732801122309)) (node (lf 11611218085) (lf 8781650092566125265038) (lf 141304224653533) (lf 11611218085)) (node (lf 12819226791) (lf 14832853147) (lf 3227955) (lf 12819226791))) (node (node (lf 13355835527) (lf 69823216705591) (lf 1099005867595432100) (lf 138552693194836)) (node (lf 1761431) (lf 936859236700815496) (lf 2056419) (lf 1761431)) (node (lf 10847144912193109417990) (lf 1008921229322190992) (lf 140204578824383) (lf 10847144912193109417990)) (node (lf 3959873587) (lf 6510321741) (lf 3293515) (lf 3959873587))) (node (node (lf 13490004101) (lf 4161142816) (lf 9076843046387410583718) (lf 2031736)) (node (lf 14698111123) (lf 6241755205) (lf 16712130791) (lf 14698111123)) (node (lf 483375) (lf 50583239802900) (lf 3195139) (lf 483375)) (node (lf 34638307680295) (lf 53332690034775) (lf 3342703) (lf 34638307680295))) (node (node (lf 1204243) (lf 14295801989) (lf 200118431744044) (lf 1204243)) (node (lf 999903581619536014) (lf 7449747535) (lf 8389615675) (lf 999903581619536014)) (node (lf 15906250925) (lf 122609976533143) (lf 3244315) (lf 15906250925)) (node (lf 136351657132200) (lf 140202833862863) (lf 116559507521576) (lf 136351657132200))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14c2335c28706e9 0xd0c1bb466d89f6 0x19c625285308cdf 0x19ce02c805f001d) (w 0x19d6273840b0701 0x19de22784ab03d5 0x110a33cc28706f5 0x79a21ec43d0966)) (q (w 0x46c0b08241025e 0x15742b285830b32 0x110e003855b0ac6 0x1502259c1a900e5) (w 0xb5233dc4bd0982 0xd9a33ec40107ee 0xda21b3c36f096a 0xdbe26985230982))) (q (q (w 0x148a33fc1b903d1 0xd7a340c4d30a12 0x139c1c246838686 0x2ec0074685817e) (w 0x12f41c44687816e 0xfe414883838706 0x72c0e480e28713 0x1a2605483688393)) (q (w 0x16e2345c34306e9 0x1424293468d8bce 0x1a4626784f68d1f 0x153c284822f0a4d) (w 0x1a5623c84388d27 0xe1234bc297070d 0x1294296469987fa 0x9bc1b2469b86ea)))) (q (q (q (w 0x1a7e28485248d3b 0xe0a344c4db0d11 0x8ec29846a18532 0x1a3e2a7868e8d47) (w 0x79a2bcc5790165 0xd9a0cac197032a 0x6e40ea419784de 0x6ec29682428d4b)) (q (w 0x15ac2be46a7894e 0x184c054863a8ad7 0x166c2e585be8afb 0x1a6a354c161059a) (w 0x149a182c3050612 0x1672184c3ad041a 0xda22cec1610ade 0x103c342469b8696))) (q (q (w 0xb0417382c28d0b 0x91e12381688d57 0xd82356c2ef05a9 0xff41c146af8686) (w 0x1ace28583aa8d63 0x58235ac4ad06c1 0x100c215459b8b36 0xbb416a46b7821a)) (q (w 0x8ac28c46b98736 0xba41b346bb8782 0xb54339826f058a 0xdaa137c34d069e) (w 0x9be13786bd84ea 0x1afe05380a1001d 0x18c06d426f84de 0xdac35c83688d83))))) (q (q (q (q (w 0x14dc28846b98d7e 0xe12361c1670746 0x152a362c34b0d72 0x1b1e20786850982) (w 0x10e2364c4fb0a31 0xcec17386cb85d6 0x73428e84c88677 0x1b1406980b906d2)) (q (w 0x8ec0f340d38696 0x1b3610f86c88a3b 0x104a367c1b903a1 0x3fc07b8315074a) (w 0x114149826e874b 0x9d421f426f88a6 0x1b4e25385188da3 0xdd236ac4ad03a5))) (q (q (w 0x1a342ec46d787ca 0x1b6e24886d9859a 0xac236ec11302a5 0x129c35146df84c6) (w 0x982370c3e50a3a 0x6e40f346e3843a 0x1b9e28485408dcb 0x1c2cc85e10ac5)) (q (w 0x1bae13184388dd3 0x10e421f8185090d 0x8b411781688ddb 0x8be23e8516845b) (w 0x15e2377c06900ed 0x1586003855f0ac2 0x4022bcc23303cd 0xd0c36b46f181c6)))) (q (q (q (w 0x1bd6131835c8de7 0x10ea37bc4810871 0x82412946f98902 0x15b2129c0ff01f2) (w 0x1bac1ae456d8ade 0x15742d3826a8adf 0x1bee16685b70dd7 0x145237ec3a70991)) (q (w 0x8ec37246ff89f6 0x1c0e28584c88e03 0xef4382c09d06bd 0x1c2625381e68e0f) (w 0x1c2e0dc812d0a39 0x13da386c3290845 0x143c0b4470f899a 0x1c460dc81ea8a1f))) (q (q (w 0x158e2b28563000d 0x4aa2b2c4cd0871 0x16742ef4027804e 0x1c5617085148e27) (w 0x74a374c6e902c1 0x6e40e94717894e 0x58238dc21f0e33 0x16ec16645998b32)) (q (w 0x1c7625285188b77 0x1534330471f86ba 0x732391c6630e43 0x120c21d408d811a) (w 0x1c9e25385308e4b 0x15762ae855b000d 0x156e00386eb0ab5 0x1592375c3bd083d)))))) (q (q (q (q (q (w 0x147432647298dea 0x11f425287288e57 0xde2394c51b0a32 0x14242a1472d8686) (w 0x1cc61a187068e5f 0x66424882370e25 0xda2389c52d0a62 0x7aa399c091075a)) (q (w 0xda239ac379095a 0x9fc21f473787b6 0x1cee127854a8e73 0xe92117c21f045d) (w 0x79c0f58233015a 0x1b4e36981d2874b 0x104a35dc4fb0d75 0x14de18a85370746))) (q (q (w 0x132239ec27506c9 0x97a0e5c34f0396 0x7ec309473f820e 0x1b84379861a8e83) (w 0x1d161de86828e87 0x1be4013c0270871 0xa0421f46f98902 0x13240e6800b0256)) (q (w 0x1d1e37c82d50a16 0x1d1c3a4c35105a9 0x58c0b380d30df2 0xa7427b81fd0296) (w 0x1154229804509be 0x34e0fb8741039e 0x4b432386e10c45 0x1a2069c0d303ee)))) (q (q (q (w 0x42c03d807900b6 0xe960dc83a480f3 0x13da37cc7310c81 0x114c26f80d30e46) (w 0xe9620a83a481a7 0x191a37cc6f90c99 0x1be41418743052e 0x137c27b854d04de)) (q (w 0x7dc069829708a6 0x189a069c12d0e82 0x7dc06987230e16 0x23c26440d38e82) (w 0x34c27b46f981c6 0x34e266845309be 0x1c2e115809d03a5 0x1c8e30e81b90e55))) (q (q (w 0xe141a8835301c5 0x6840cf81010e46 0x4b40fe814b02ce 0xf940fb8723808a) (w 0x1c2a395c4df07ba 0xdf436184c9036e 0x1140fe814b0e46 0x1a8c30e470b8a26)) (q (w 0x1bcc0fb84fb0e16 0x115414184df0e56 0x1be2379c0d3099a 0xea437e46f98a22) (w 0x40404683a98df2 0x52c0b381a1033e 0x73c02286f983fa 0x1b14351861a8dfb))))) (q (q (q (q (w 0x186c37086348d8b 0x1b1420983a10d72 0xc5420a8045025a 0x115426f81f70dfa) (w 0x34c27d84cd0a26 0xd2c1c246b98de6 0x137c0fb86f88d8b 0x34c2898455008a)) (q (w 0x13340e786b907ba 0x3f40e683a88d73 0x59c0d0819f016e 0x7dc0fe80d50296) (w 0x11426f81cf0a26 0x1ae426680d308aa 0x7f40b3814a81fb 0x2f405b84c9039a))) (q (q (w 0xc5429b84130742 0x1ae407e804506fe 0x73c20a845509be 0x6cc13040fd899a) (w 0x87c08585f906ff 0xea605683788743 0x2341be86c30991 0x59c05f80f701fe)) (q (w 0x73c22a812d074a 0xdf60cf81a10c52 0x182c1be81030741 0x137c0fb81fd0296) (w 0x13340698513008a 0x1a342e340fd81fa 0xe861f8837d859a 0xe961dd821f0e51)))) (q (q (q (w 0xe921f8c1a100e5 0xe96069845308aa 0x1cda209c0ad0e69 0xa8c16780ff01b2) (w 0x143431d826f0826 0x6840cf854b0982 0x4b40fe84f30296 0x115c022828309be)) (q (w 0xe9407e8513082a 0x188a209c1dd01a6 0x191c209853783ee 0x10ec356843e8827) (w 0x186c36781130812 0x114c0fb84f304de 0x34c10f83a508aa 0x104c18a82a301fa))) (q (q (w 0x67c36340d3808a 0x1140fb81fd0296 0x115c26f80fd01a6 0x137c229870f0e82) (w 0x10fc08981d681a7 0x9be1fe842681fb 0xdaa177c2ef0875 0xf1c34143a58696)) (q (w 0x112a229c09d0827 0xd7a22ac3790952 0x10cc22f4457878e 0x1512346c4df08da) (w 0xc5c25046ad8806 0x122c24686a88d73 0x1b1e254844e8d87 0x10b2370c13708a1))))))) (q (q (q (q (q (q (w 0x14b2379c3d5066a 0x29c1b446f989f6 0x1c2e36383788dfb 0x1c3e23584690c59) (w 0x52a391c47d0881 0x67e0cf81ef0082 0xdaa0f7c03b08bd 0x136c1a587298152)) (q (w 0x15b62b680068e57 0x91a39ac28706f1 0xa6c1614247849a 0x1cde0d985f2849b) (w 0x115a3a1c3d306d1 0x13ec2974747813a 0x1d3611286268e97 0x15123a7c46b0c5d))) (q (q (w 0x143e28781690492 0x151e2a384b90a91 0xfc2259c31d0965 0x82c04643f1807a) (w 0x82e26a8692811b 0x1c922a4c4d70da1 0x135c39c469389a2 0x1c9626d87288da3)) (q (w 0x1a9a182c3eb0609 0x15a400346a78372 0x157e2af80068ad3 0x582003c567000d) (w 0x165c0b045678b2a 0x70e2cf81c282c3 0xb322cac5b70599 0x16f416645978b72)))) (q (q (q (w 0x16de2df82cc8b3f 0x10c2166c5c10599 0x173c21845b98ba2 0x10c62e684308b7b) (w 0x141a2dfc5e90a0d 0x178c28345c18bd6 0x16862f285a08a0f 0x16ba2c6c5e50b19)) (q (w 0x17942b345af8bca 0x16562f285948acf 0x141a218c5e50861 0x179c2c245078bca) (w 0x157e2f3855e8b0b 0x165a0b0c5e702c1 0x17842c345978bce 0x16462f085908b0f))) (q (q (w 0x70a2d4c5e10b51 0x176c2d841c38bc2 0x1e2ed80068b63 0x15da2cfc5db0b3d) (w 0x172c2d545778b96 0x16ce2e585b28b57 0x15a22e2c5cb0b89 0x172c2db45698b96)) (q (w 0x162e2d2858a8b6f 0x15d22c9c5a50b25 0x1c8c28d45758b4a 0xd9c1b583ad098a) (w 0x6ec37445a589ae 0x75c0e98117037a 0x504276845e8b97 0x17360c385268283))))) (q (q (q (q (w 0x173e30682870c21 0xdec1a482890ac5 0xd3c00745d186ee 0x1ad40e945db8d12) (w 0x178e28485448bc3 0xd722f2c1c103d1 0xf8420f43af875e 0x17a609f81528bcf)) (q (w 0x179a2f5c4e70bc5 0x4dc22745e78762 0x184614a82be8c1b 0x1a72178c2f10a4d) (w 0x4d40f5469d87ae 0x1ca61d6835e8e47 0xe0a350c0cd0d41 0x13fc28c4739881a))) (q (q (w 0x139c2a542198432 0x31c066800e8ea3 0x63c0c8852e819b 0x63c0c687090ea7) (w 0x1d5612785e28e13 0x146a3abc4ab089d 0x140c298416f82de 0xa5c22c4759846e)) (q (w 0x108417f852c8eb7 0x8dc12e475d87ce 0x5be0b8816e8ebf 0x14ba3b0c4c70709) (w 0x177c24845038a06 0x1d8e27e85188bbf 0x166a3afc2130ebd 0x97a3b2c1ad035e)))) (q (q (q (w 0x3941cc4767847a 0xe661a2835c81cb 0x1da605682830705 0xaca3b5c2d307b5) (w 0x4c40ab476d84c6 0x1dbe1e0841e8263 0xf861f383e10b6d 0x107a1a2c345075d)) (q (w 0x153434f43af875a 0x1dc614882d487cf 0x117c22c81a30295 0xb0c00f82bc8ee7) (w 0x28e051836a8eeb 0x1b9c3bbc1a7093d 0xbc41f345eb8bd6 0xf9e1a9800e85e3))) (q (q (w 0x17523bcc3110941 0x175623f826b0b56 0x1dee1af81790032 0x1df611c813903cd) (w 0x112a3bfc13b03d5 0xe023c0c2ff05f6 0x87c28b4405880a 0x1e1619484208f07)) (q (w 0x10aa3c3c1070dd5 0x1ca3c4c401065e 0x69607d80f9034a 0x5f401082f300d1) (w 0xd9a010c07500f6 0xec152406987a6 0x5f605f869880f7 0xe120f7c03903dd)))))) (q (q (q (q (q (w 0x120c29242f3818a 0x1a6602c800e8a4b 0x1e2e1c283150549 0x10fa3c6c303051d) (w 0x3fa3c7c4b10976 0x1b1c335407380e6 0x1164069845a8d8f 0x1e461a1866a81a7)) (q (w 0x1e4e23684330ac9 0xd9a3cac34b070d 0x10cc069479784ea 0xc2a069c4df08da) (w 0xd2c1b24305860a 0x1e6626e85e28617 0x982068c0d10f29 0xd7a0b7c22302de))) (q (q (w 0x13221c9c38f0726 0x1e76266879b8866 0x7aa37ec4cf0df9 0x11dc27b479f826e) (w 0x1e8e08684288f43 0x1e1a3d2c2250d91 0x6a407f47a787ca 0x27435747a98a8e)) (q (w 0x1eb610e81d28f57 0xa4c22c47af8372 0x36a3d8c4e5092a 0x41c12e47b380b6) (w 0x1a161a586848f6b 0x6e43dbc09d0f59 0x10ac18980fe8f73 0x1eee27583868627)))) (q (q (q (w 0x1a5a3dec1850255 0x100c2a3469789d6 0x1f062c3811a8f7f 0x1a23e1c4d30e85) (w 0x94435647c584fe 0x1f1e2a984dd0a12 0x1f261c28315070d 0x1b023e5c4e10709)) (q (w 0x15343cc46c18216 0x1f3626f84f68f33 0x8ec12e47cf88e6 0x1d0e26587428fa3) (w 0xbb61b482ed06d5 0x1e8a3e9c4fb0d45 0x11b43e647d5875a 0x1f5e23684f68f9b))) (q (q (w 0xe123ecc3d106cd 0xd2c3edc3810086 0xc3c3a447dd89c2 0xb0c35583870706) (w 0x1aae01c804109c2 0x1d2626f84cd0fad 0x13da161c7790585 0xdbc03484bd086a)) (q (w 0x1ddc2a2436f8e86 0x1d0e26e84358a82 0x16923bbc3e50fa5 0x7440e981130122) (w 0x1af626b86bc8ef3 0xda234ec4d30d39 0x97a3ebc3a7073e 0x13043ed47df820a))))) (q (q (q (q (w 0x2443d747db8972 0x1a861fe86a08fc3 0x9823f1c0a90f2d 0x62424347e5820a) (w 0x1fa61a786bc8fcf 0x1aca3f5c433087d 0x8ec12d46b387e6 0xfd428683aa8fdb)) (q (w 0xc3c18885468757 0xd9426085228fdf 0xb9e26982e705d6 0x7a23f8c05f057d) (w 0x1e723f9c1b90476 0x8cc07d479d89be 0x1a3435587728feb 0x1a5e1a986968d57))) (q (q (w 0x11cc14b84e10d55 0xc3c15f46ab8866 0x1fde061838300b2 0xd723fcc05901b5) (w 0x2a434d47fb8776 0x1ffe13a830a8ffb 0x20061a884070709 0xe12401c23303e1)) (q (w 0x1ef421c480586a2 0x12d625a84c5087e 0x9723dec21d0a35 0x2843f44807843a) (w 0x202627781f08fd3 0xd9239dc4e90e75 0x1a02405c3d309a6 0x1b12406c3d30a9e)))) (q (q (q (w 0x60c09546c589de 0xe1415083e6901f 0x1ba21f3c4eb0706 0x1df40f582350102) (w 0x10cc0a046e983ce 0xf341a886b28283 0x82610480e28d67 0x2046197833505a9)) (q (w 0x5a2409c4670cb1 0x149c2918187040a 0x2240ec81cc902b 0x1ffe26b87fe83b3) (w 0x101627383510809 0x158240bc20901f1 0x75c0dc81bd0036 0xe0a40cc35b03a6))) (q (q (w 0x11c40a0481b818a 0x2c4391811a8283 0x166c2cc85690b0e 0x20760bb851a8e47) (w 0x6a60d4831d093d 0x2076114881d03a1 0x2c40f5803506f1 0x20861d686c8903f)) (q (w 0x208e26a83d30ff9 0x1d6a412c34b0d79 0xb84158475b8866 0x20a636c8492904f) (w 0xea2415c3170545 0x7421d4c3410506 0x19406d482d843a 0xc3e187842c905f)))))))) (q (q (q (q (q (q (q (w 0x1d7417d84a50dad 0x20c614182c08ebb 0x1f9a34bc0b90d2d 0x133c34d42f585ea) (w 0x1f2e1a587ca8d37 0x1cf23f3c4db0ff9 0xba417347fd89ae 0x34627780d085cf)) (q (w 0x17aa178c50905e1 0xb3c3b545eb89ce 0x117425d84608ed7 0xbc62a682f088bb) (w 0x1d52230c54f0dcd 0xa1c225475589d2 0x3400480aa9067 0x165c2e383ee906b))) (q (q (w 0x2bc0e081ea906f 0xf0c38a835c9073 0x1a2c17e82b48787 0x5b408e468b850a) (w 0x20ee194862e8e2b 0x1b9a187c30f0851 0xc405a483d8a9a 0xe0a41fc1e903ce)) (q (w 0xf9a01bc0370076 0x31e00583fd018e 0x14b628083e90a59 0x1aa22dac5b5051d) (w 0xb52420c3e907d6 0x1d5219bc3370666 0x120c29148438a9e 0x108416d841e908b)))) (q (q (q (w 0x21260fa8626908f 0x15c23adc46f0eb5 0x15a42c445718aba 0xf94299484b8236) (w 0x213e2b682cc909b 0x97413082350ec9 0x1dbe083876e90a3 0x11360f584ab0899)) (q (w 0xd4c27780c90709 0x23c1d380e28193 0x30c01b80da90a7 0x1b1606286c490ab) (w 0x7440e980171095 0xf8c1ef85ba90af 0x12460c8849090b3 0x216e1e3809d0da5))) (q (q (w 0x25442ec265109d 0xd0c209835d0136 0xd9a42fc289050a 0x79a430c277014e) (w 0x4dc0ab4863826e 0x218e0dc886290cb 0x16d2388c1370e21 0x9c21d45b58ada)) (q (w 0x219e0578376804f 0x34021803f0de1 0x10401e86f090d3 0xd2c0be46f1801a) (w 0x21b639381e690d7 0x1672437c37303d9 0x19aa438c20f0436 0x1d5c28e48738ce2))))) (q (q (q (q (w 0x13bc0be4757826e 0x45c0ac48758696 0x1b1e14386c690ef 0x1c2a2b8c57100a5) (w 0x1662146c28d0162 0xecc28a470b8b0e 0x40c12f451589fa 0x21ee1ee886c90f3)) (q (w 0x1ee1c3807b01b5 0x21b243ec0970ac1 0x4dc11d875710de 0x21fe02282a490df) (w 0x145a440c11303a1 0x12a4419488389f6 0xfc15248858cd6 0x22262b385d2910f))) (q (q (w 0x158a445c339084d 0x1d6a446c599026a 0xee4211475b89d6 0xefe1df84228773) (w 0x972447c1610b1d 0x223c09e48918466 0x8f411b859a911f 0x224e075825c846f)) (q (w 0x1b8a44ac3030599 0x2c42b148978366 0x1f063e085989133 0x742146c13b0519) (w 0x54612d86e502a2 0x15ee41f80070af5 0x1c1a3b6c0490ed9 0x8da41fc7b7095a)))) (q (q (q (w 0x210a44dc2610442 0x3a412d48438806 0x2c42b6489d84be 0x22862a785e2913f) (w 0xb34135838f0731 0xe4425748a38b5a 0xc0e18186f8914b 0x8dc1f584910a05)) (q (w 0x1d8a454c599114f 0x63409f47638766 0x4fa455c15502b2 0x1c5408e815702b6) (w 0x90c12c48ab9156 0x4740ae815b02e6 0xb64211415b8e2a 0x163c2c488aa8487))) (q (q (w 0x16d2456c55f0ad2 0x7b409a82cd04ca 0xc041f4823b10de 0x552457c34306f2) (w 0x162409b88650e2a 0x55a2dac5690b6a 0x97a38ac1550e2a 0x1d64432c7651136)) (q (w 0x22c614586a89137 0x14c429983911129 0x12ba44ac569046e 0xe44296828f088e) (w 0x41402944478596 0x1bec145889b1156 0x16bc2c58575088e 0x169c2d685ab0b1a)))))) (q (q (q (q (q (w 0xb7c2ad826b0106 0x22aa296c3750066 0x16542dd85830b22 0x15b405788aa8b23) (w 0xa1c166858b0b26 0x1c5244dc285055a 0x22aa459c4af03c6 0x10c42dc85830b26)) (q (w 0xab414384af0863 0x1a8c2b0852d0106 0x14b22c9c3750066 0xcc16f855b015e) (w 0x164c1c8889b06ea 0x19bc1ba803305be 0x111c458452d8686 0x163c2cc81c3027e))) (q (q (w 0x1e34299413f82c2 0x16cc09f823b10de 0x6343ac81af0eca 0x5400d815902aa) (w 0xb7c296800304d2 0x19bc1a183750066 0xa2c1da86fa827f 0x57c2f4418d85be)) (q (w 0x6cc082850702b6 0x16f41658053095e 0xd0c0c6828f1156 0x156c05785ab0106) (w 0x16bc2c685a10066 0x16b42ba858b0b4e 0x1642029c2df04d6 0x20c21884af0722)))) (q (q (q (w 0xe444594083915a 0x15a416685b90b12 0xa1c04180af0ada 0xd0c0298285055a) (w 0x2ca029c03305be 0xce435b40838ad6 0x19842a7862f0e6e 0x6c0ac86510cc6)) (q (w 0x19bc0298269002a 0x14e09f834306ea 0x2ce1348285109d 0xd7c1b0841300a5) (w 0x15b444a40538686 0x56e0f98622827f 0xd0c1af83bd00a5 0xed41e2884e80a7))) (q (q (w 0x26c2b0415f8136 0x5c0ac418d8102 0xcc0c640138026 0x636337834306ea) (w 0x4c041c0830ec9 0x4e2b080330102 0x15a407680eb10a1 0xa2c2dc41c38136)) (q (w 0x7842e084af02be 0x3ac1a18259046a 0x15b41e383b501da 0xcc040809b0ad2) (w 0xcc04081c283c3 0x634337834306ea 0x9660e781c380a6 0xdd4165c0330ac1))))) (q (q (q (q (w 0x8ec3b2889c8673 0x2042b483390eb2 0xcc12c835d0032 0x14c337834306ea) (w 0x38c3fa4259839e 0x6dc0e281c703ce 0x38e0a9811303b6 0x71608a821b03ad)) (q (w 0x75c0ac82550e4d 0x95600a801b03aa 0x4fa19cc09f10f9 0xd840e282df04aa) (w 0x1d9410d87ec827f 0x9562b185690b32 0x1d6404080330025 0x4c0ee81fe8027))) (q (q (w 0xdd412c84f100a6 0x1eda009c66f0686 0xcc09f8259837a 0xd0c1af866f06ea) (w 0x1c040978254827f 0xd0c1ba80330eb2 0x4c04b809f0cde 0xcc009813f0672)) (q (w 0x4e337834306ea 0x158209fc0191159 0x110a12ac033013e 0x158219cc1b9022a) (w 0x5621c8c033022e 0x6ec16580150106 0xd84019839103aa 0x20e337834306ea)))) (q (q (q (w 0x20a165c54f0ca1 0x4fa041c05304b2 0x95209fc287055a 0x158212ac3750102) (w 0x63404142598102 0x2cc2de88a48107 0x6e41af836105be 0x156a0c6c2870686)) (q (w 0xe461af836105be 0x1102218c1370dd1 0x1a92221c4d10a42 0xe42223c09f022e) (w 0x111c2b48343031a 0x141e05880af013a 0xd72296c4330885 0x15d60ac82ad02be))) (q (q (w 0x3742b8810501e1 0x156c16382c90b6a 0x15fc1a181e106ba 0x15fe05880af0ac6) (w 0xab438a81e504b5 0x4740b9815f06ba 0x57e2b485890aea 0x12bc3b285050165)) (q (w 0xab4132871503c6 0x57c2c481c306ba 0xa142b482870b7a 0x2c41ba850700a6) (w 0xd0c041866f015e 0xb8c0b9857e82bf 0x8d42ad81530b32 0x22741ae81e50472))))))) (q (q (q (q (q (q (w 0x2bc2b1834303c2 0x19bc1a183750162 0xd74163855a82e7 0x6cc2b881c30b6a) (w 0x57c0b980b1015e 0xd0c1ba850700a6 0x4e00980830cde 0xd0c3b184fd01c9)) (q (w 0x26c00940e5878e 0x19bc1ba850700a6 0x178a009c3430106 0x188c24184e9048e) (w 0xb2c26885090a46 0x14e33083ad07ba 0xd7a041c1bb0ec9 0xd0c383834300a6))) (q (q (w 0xa2405940538cc6 0x27402940b384ca 0x20c12d40538026 0x16dc11b821d0f6e) (w 0xd7c1b081c505be 0x4c1f483eb013a 0x203a029c34300a6 0x212011c4410046)) (q (w 0x11442de4083815e 0xb3409784af060e 0xce439185bf031a 0x1c2b483910ada) (w 0x111c10a80e70106 0x6e40e98393103e 0xd0c1af836105be 0xde2003c6a5022a)))) (q (q (q (w 0x2740034085815e 0x57e268843e800f 0x1e02980070025 0x1aa402587650261) (w 0x159a029c6fb0b6e 0x11fc0ab85d3035a 0xc041bc802d0062 0x1d8c28d82e100a6)) (q (w 0xaca029c3430432 0x1a098c2890096 0x184a003c3430e8e 0x636003817382b6) (w 0x1c5413585ab0b11 0xde40168031056a 0x70e000830105fa 0x12c38a803106f1))) (q (q (w 0x16dc37d85890512 0xde2000c0010386 0x641a18561027e 0x125c230413f8ab6) (w 0x149c32c822d09ca 0xb2c32884d50a12 0x1b8410ac66303c3 0xf741808247860e)) (q (w 0x1792171c837050b 0x229c3b24339815e 0x6c00a8159035e 0x16dc16685dd0ada) (w 0x21bc19c83eb0002 0x552171c2e30476 0x20e42b6801b002a 0xe4c171861282ab))))) (q (q (q (q (w 0xd7c1b082df075a 0x1c52171c6610686 0x111e09a802f805e 0x2c409a802f06f1) (w 0x4aa017c5850abe 0x13c40ff44978906 0x782282c18d03ba 0x4dc14745078e6a)) (q (w 0x169c22381550b5e 0xb24451826b0b16 0x76c296865882ab 0x6fc3b281590226) (w 0x15a42dc84af036e 0x98c26a80910ada 0xa2428380950032 0x198c15683430e6a))) (q (q (w 0x641ee837302aa 0x15e42a34155872a 0x1b8422784890956 0x10cc23d4159826e) (w 0x76c2908441087a 0x78c3b281530226 0x78425781b7037e 0x13c42a781590b72)) (q (w 0x15b413184d50122 0xa2600c80810ad2 0x11020acc2cb02b1 0x78c24087650dba) (w 0x12bc1ec8433037e 0x5642dc81e10c9e 0x4c1ee83590512 0x15a42b6826309aa)))) (q (q (q (w 0xd0c1bc80b10102 0x8b20acc2a90032 0x6bc07f80e300da 0x79c21885f90466) (w 0x113c38a84ab009e 0x1b626a8091026e 0x54c07181130885 0x12bc0df81e30eca)) (q (w 0x19742dc82150866 0x56432b810d00da 0x15742b4855b0b06 0x2b404080b10ada) (w 0xe341ca815506f2 0x4c1ee83430592 0x98c26a8091000e 0x994147406d8032))) (q (q (w 0x20e41bc8137106e 0xbc2d88005015e 0x1b41f785c70b92 0x6400380130686) (w 0xf541e682d480db 0x17bc08580da81c7 0x1a2c024804f01c6 0xde405680810ab6)) (q (w 0xb1c18081c3050a 0xd0c00c806d05f2 0x1c0c682e30122 0x20da027c5050026) (w 0x1b61c78301078a 0xfbc2e3809b005d 0x1b41bc8081071e 0x91c171834306ba)))))) (q (q (q (q (q (w 0x13c1ae83ad00da 0x1c0c683dd0686 0x15b2027c5050026 0xce445781ed026a) (w 0x6bc454406d8476 0x158c2b4889d035a 0xbc2ec806d0162 0x8ec19c83430032)) (q (w 0x3b4449406d90de 0x8ec036835d01db 0x19820aac2e30686 0x1c0c68155009e) (w 0x90c166404f8026 0x55600c856d020e 0x14a08ec1770239 0x41c112815502de))) (q (q (w 0x4c1ef83e3012a 0x1fec00c814f0776 0x409f40538686 0xd743b1851b05c2) (w 0x25404d83c7044a 0x53c00380130686 0x22740f28152827f 0xde42c18765023a)) (q (w 0x207c180855d0ad2 0x146c2e384a707de 0x89401787630a32 0x25404d83c70432) (w 0x53c00380130686 0xd72017c13f00a6 0x4fc0368053878e 0x1c0098343005e)))) (q (q (q (w 0x8e42cd402f829e 0xbe017841280db 0xb6404a800102a9 0xef4211835f06ba) (w 0xf8c0038343020e 0xbc027801307be 0x6e440f4001829e 0x4e04e8616800f)) (q (w 0x2ec038881701fd 0x13e241869e805f 0x1faa038c4a703a1 0x5b412d411d88e2) (w 0x166a09fc1d110ae 0x14620aac20f0436 0x6a407f407180e2 0x1394124854702b3))) (q (q (w 0x1ea20c6c50f02d2 0x14940c641a984a2 0x135408681a9045a 0x18120e1c54f0a12) (w 0x9442a341e18002 0x7860fc81e083c7 0x856056883106f1 0x90e0f0883f0c25)) (q (w 0x184a0c6c1a90319 0xd7c04e81e183c2 0x7e430142478686 0x82c0c642498002) (w 0x2b40fc86090a9e 0xc04124810d06f2 0xd0c1e383c5106e 0xe3c1d683dd0002))))) (q (q (q (q (w 0x472105c243048e 0x91a08ec4d90242 0xef43074121878e 0x1e8a132c20b048e) (w 0xf7409086150a9e 0x82c1328247075a 0x180c0fa861e8243 0x4843dc82430002)) (q (w 0x90e2c1811a8417 0x430488430bf9 0xa160fa862284cb 0x82c12383c704ca) (w 0x89c041884a8417 0x74c1b0801b01ce 0x1c0dc809d0d4a 0x41a181210416))) (q (q (w 0x9140b44007848e 0x50432e40838496 0x4860fa862881cf 0x1c0a0c0010c16) (w 0x40fc860a82d3 0x185a113c0070417 0x1c0b482270f72 0x5a600d8390800f)) (q (w 0x6416c82ab0ab5 0x1a0c20e835d0102 0x19bc1a183750066 0x156a113c007077a) (w 0x146c42f824585c2 0x20404d822501ca 0xdd4019835f06ba 0x3961e3866f0686)))) (q (q (q (w 0x91e204841105a9 0x70e30484030385 0x70a132c54f0cc1 0x92433780ad03f2) (w 0x1c11380e50002 0x10cc2e783748387 0x47c26884830882 0x17ec1a1835d04c6)) (q (w 0x139428786150002 0x2440d4882f0b9e 0xd7c1ba8403021a 0x18542a7866f015a) (w 0xd0c0e185fb0c1e 0x1c11380e50002 0x153c20187a2823f 0xeb40e1860f0c2a))) (q (q (w 0x89c00380e5023e 0x6c059839081cb 0xd840b481d4823f 0x6a604e80e482d3) (w 0xed40de811f03ad 0xd7c01987b7043a 0x19bc1ba834306c2 0x3941a181a9000e)) (q (w 0xa0c14380e681cb 0x47e072820a81cf 0x502009c0e50026 0x2bc0b4414181ca) (w 0xcc0a081b902d3 0x185c337834306ea 0x4c00380e5023e 0x44c0af86688283))))))))) (q (q (q (q (q (q (q (q (w 0x11c421986a508a6 0xa1c073865d0c52 0x4c1b082630282 0x182c08f861706ea) (w 0x41a1800701ca 0x4e0c9813c800f 0x782072c26910b9 0x5dc0e840e78f56)) (q (w 0x14bc248825a823f 0x41419682b4827b 0x5d41bc80ef005a 0x46c07280b301ba) (w 0x1edc0eb81bd0376 0x7840008343043a 0x165c2e1835b07ca 0xb342c5859f0b02))) (q (q (w 0x1c1f583e905be 0x1d4c12d400184d2 0x75c00d826a805b 0xd6c0f08001043a) (w 0xfac16f85950b4e 0x39c382800707d2 0x2062000c1e10686 0xd0c1ba8033043a)) (q (w 0x39c0f080010cde 0x412a866e800f 0x784003834306be 0x1e16d82b08003) (w 0x600087b903c1 0x1c3200dc6b908b5 0x100416a40338212 0x3761d686828167)))) (q (q (q (w 0x39626e855109ed 0x39e24a84e508c1 0x1e0a016c23d0059 0x50610f80ef8e2e) (w 0xb04162830d054d 0x5d6244845c82bf 0x11fa0d4c3bb0d99 0x92c0f841bd9112)) (q (w 0x7861fa82d48387 0x5a20bac28302e9 0x8d403641698162 0x82e0fb862080db) (w 0x1ab20b4c1690fe5 0x74a113c7c7102a 0x94a124c6830612 0x92e24c831b063a))) (q (q (w 0x178a129c7310cad 0x95628485430636 0x1dca144c7290a4d 0x6e4124428f9056) (w 0xaae0e285ca8493 0x944116804f0a1d 0x604095404f8bc6 0x10e424b843e8303)) (q (w 0x4a421f42ad89a2 0x10422f42c784f2 0xb2e38c86228083 0x1abc07ec26301f9) (w 0x6e00d845e85b7 0x3fc07b83f70391 0xeb428f856e81ef 0xb8e20083128393))))) (q (q (q (q (w 0x10ea138c2710ded 0x5d20bdc02702f6 0x41c1304175825a 0xc4e24f872e8613) (w 0x10921adc3dd0ea9 0x6d2197c32f0802 0x67603e8075033a 0x1e820dac2470ea9)) (q (w 0x1374124862909c6 0x132c23b84f70972 0x1a0c1d68226848f 0x18ac319850909ba) (w 0x89e2658745048e 0x91e2a9854d04a5 0x218a113c09d044e 0x94e32c82498476))) (q (q (w 0x132c1a1820d0511 0xd8611e85ca8513 0x138c16584b90511 0xa26265847709ee) (w 0x18640b4c1b902d1 0x89c1a1828903ee 0x5a430f4289813a 0x154c1a187a703ee)) (q (w 0x5a61138289013a 0x38c21486f30cf9 0x184a113c10d0f12 0x6ec354416982d2) (w 0xb2e26587cc8513 0x1e441ee87d50d05 0xb2c32e87310cae 0xf6440a4373813a)))) (q (q (q (w 0x1d0c0d382cf05a6 0xdd41ee883d0f32 0xd0c1ac864f050e 0xe3626e85090996) (w 0x82a189c2550625 0xd0c335820b8f72 0x81610282308723 0x374284868f108a)) (q (w 0xe341c883dd0f32 0xb2c1b9809d0996 0x1e9c32840dd8e62 0x70a06ec0dd06e7) (w 0xa041564145828a 0x1e8a1c6c00b0387 0xeb4105866b07ba 0xd0c06e82cb0d06))) (q (q (w 0x154c1b940dd813a 0xb2a06ec0dd048e 0x374309420b8aa6 0x56439d40dd82d2) (w 0x7420acc24f017a 0x13b40a24169822a 0x23c1d38356828b 0x55e0258156811f)) (q (w 0x222a123c4cb05e1 0x13343d042cb8222 0xb1e26c82c685e3 0x92a017c00d005d) (w 0x35c10a424b892a 0x856115885a81af 0x372017c2d3005d 0x100c02740dd83f6)))))) (q (q (q (q (q (w 0xe46186845886e7 0xe5625c84c303e1 0x1f4206ec0dd0cbd 0x4243c243a7820e) (w 0xf162348604876b 0x14ca1eac74f0c09 0xf9436b886d02ea 0x27410e82da82eb)) (q (w 0x7cc309800108ca 0xf1432c843309a2 0x1bea16dc0dd0002 0x6417e82d907be) (w 0xd741af84230dd6 0xaa41a183bd020e 0xf6606e800107aa 0xf64328854f06e5))) (q (q (w 0xf1432c866309ca 0xb6c27881ff09a2 0x10a21b9c0dd0002 0xf521ecc3cd07ee) (w 0x13440e44227844e 0x17cc39b87de8393 0xfbc33e82ca87df 0x194411381c90c0a)) (q (w 0x188c1b9823b02ea 0x1964219827105b6 0xd0c1e283d509a2 0x5d606e800108ca) (w 0x7e40ba41c983ea 0x20e04181f082eb 0x5760ae820f10ad 0x184c113c7b90c45)))) (q (q (q (w 0xb520bac1750392 0xf64216830f05ce 0x147c01287968393 0x152427b8565055a) (w 0xccc213402584ea 0xf3c1eb82d48597 0xcce1ad866285b7 0x134c28485cd0d01)) (q (w 0x93c403861686b7 0x6b43b343738466 0x45e08b856887df 0x1522204c06f01fd) (w 0x7c220ec43308de 0x8842cd44319122 0x6ec0e944438422 0x75c0b68260888f))) (q (q (w 0xd41bd444f8436 0xb5201ac0b103d6 0x454391437b84f6 0x131413841158372) (w 0x81e103823088bb 0x96a230c34910cd 0x3da0e2c1c506c2 0x129c01640f780d6)) (q (w 0x3c01581d30556 0x8740fa86630c0a 0xaae05380a10122 0xc841bd831b084d) (w 0x12401d82b708c6 0x13b4060814901b6 0x181201dc36704c6 0x40c08886e30e6e))))) (q (q (q (q (w 0xade13f800e8183 0xd9c1ea80c10076 0x13141a781f5069a 0xf4c1b4865f0552) (w 0xee155865109a6 0x7e00f80c101b5 0x3c317810d0ff1 0x1a405e81f5003e)) (q (w 0x11a00fc7c3069e 0xaac00f4047863a 0x118a00fc6510076 0x184a01dc29f008e) (w 0x29c3e2401f803e 0x1d60358074808f 0x244155c7af0c45 0x15c01d837a86c3))) (q (q (w 0x1a413f800f0286 0xd341a784c5097a 0x7c0ff83610f86 0x11c007401f8c26) (w 0x194400f80b70176 0xee2ce85de803f 0x7e00f820b0ca1 0xd92023c1750c76)) (q (w 0x50e26983cf069a 0x13221b0c4a906e9 0x94440a4491869a 0x1a2410342518a12) (w 0xf4c347834d0756 0x1a24102420789a6 0x109418887ef0cf6 0xa7c231420587fe)))) (q (q (q (w 0x18ba0a3c499028e 0x134c1b7429f9026 0xffc073436f87a6 0xeae221885081cf) (w 0x97a1dfc325077d 0xeae1d58239035a 0x125e2f385b710c9 0xd1c280866b0e25)) (q (w 0xd408b81d08933 0xd603684610372 0x97401a81b50c45 0x1a042408261035e) (w 0x16dc428815a806b 0x108442383b10646 0x184c3f1862f083e 0xebc302820d006a))) (q (q (w 0x2b4085818c806b 0x4dc130844d0e6e 0x13942448659078a 0xd6c12885450a8e) (w 0x45e284860509a6 0x8d404980990229 0x6b412e82ab03a2 0x63631181b904c2)) (q (w 0x184c116849b03c5 0xf3c1eb82d5031a 0xf741998623022e 0x198c302820d006a) (w 0x12641954035820e 0x8dc3ae85c50b6e 0x6cc12e8421108e 0x8341f28261035e))))))) (q (q (q (q (q (q (w 0xd601a81070c0a 0x6ac39b806f00f1 0x12f435e862e80f3 0x8e4354804f064a) (w 0x88410886130afa 0x1e413086e304be 0xbe408384d302ea 0xf7c19986230642)) (q (w 0x1814211841f07ba 0xf3c16a83ad0906 0x149c083869f0902 0x13e26986630a12) (w 0x1d744238759092d 0x13c30283e50842 0xd63288107006a 0x982027c461113d))) (q (q (w 0xab203cc221035e 0x147c13a87e310c2 0xb1208bc4330872 0x9d408b418d88de) (w 0x119426983d50cb2 0x4cc2494117878a 0xa1c36384a90896 0xac00741338cd6)) (q (w 0xdb42e8825904fe 0x74c1a080910132 0x1d943538203095e 0x1b8c0e5825d035a) (w 0xeac0b98623043a 0x16f4247843309ca 0x168c2ee81330cb2 0x142430285b70b76)))) (q (q (q (w 0xec41df84d30a56 0x15642108323083e 0x4ce20a803509e2 0x2440e582b706d9) (w 0x74c219806b10a6 0x6ec0ac80ff01f6 0x1cdc3b2810b0402 0x1b8c1b980bd09d2)) (q (w 0x5cc0ad8623043a 0x142430285b70756 0xf941ee83bf09a6 0x156409983df07c6) (w 0x4ce20a803509e2 0x188c1b980bd01fd 0x1bc08583ab02b6 0x181416a85f30b6e))) (q (q (w 0xf741f283df02b7 0x108c20f83290646 0x4cc1d683cf07ae 0xec420f4133877e) (w 0x4cc31741af87be 0x6d634c82be8267 0x1cf41a083750506 0x10841d6832110c2)) (q (w 0x6ee3f48275083e 0x1b8c22781ad0b95 0x244015821d0397 0x1f8c1b3800f0c26) (w 0x78e3f4827510c2 0x6cc1d586e302e5 0x56e302815b0b6e 0xafc36083a906d5))))) (q (q (q (q (w 0x18c085806f0042 0xc840ad83270be6 0xeb41eb842305aa 0x50c0d7860503c6) (w 0xf8c1f283dd04ea 0x41c26981330376 0x105408b80348267 0x7e430940358266)) (q (w 0x87404c8718822f 0x19423c82c48267 0x2bc44c415b84ea 0xac400a826c8377) (w 0x8d40b04201856a 0x8042d4885882c3 0x157c1a480848403 0xad400a80510ae6))) (q (q (w 0x56143828d0562 0x8e411a816d0e45 0x1c6412e81d10126 0x6e43718133043a) (w 0x45c01a4051820e 0x5c08d405180a2 0xd40288284810b 0x14614481d2806b)) (q (w 0xc3416a845d0d39 0x1940ad81430582 0xa7c099c27509a6 0x119c319420388ca) (w 0xd242b042218cba 0x21da128c66b0cf2 0x16a4196826d0366 0xb642cb85bb0b86)))) (q (q (q (w 0xfa412cc2b3056a 0x1e0412c425f87d6 0x97c33584a9068e 0x97e01a865084b3) (w 0x7261e9810d0391 0x188c42182590cc5 0x96614381750c26 0x12d20e4c1c904bd)) (q (w 0x98c06d880b014e 0xa2615a82b10092 0x13402583dd04a1 0xa241908259084e) (w 0x2f414383d3006a 0x188c0f9810d0c46 0x153c302866310de 0x11ec0e4862f07aa))) (q (q (w 0x12e32c825f09e2 0x148c240832f05a9 0x130413a814309a6 0x12c12f83d30ffa) (w 0x71412b8726809b 0x109c1ee81e303a6 0xac408821d0182 0x15f43318861001e)) (q (w 0x1e5c04887fd069e 0xf4c13a814302ea 0x50e06581f08183 0x97c026854f0181) (w 0x1dfa025c04b0c0a 0x1b42cc85690376 0x11e4099404d846a 0xdec1ee802e80db)))))) (q (q (q (q (q (w 0xd3413f866b001e 0x1f0c0348341069e 0xbe10e87190122 0x153c102820705a9) (w 0x12041e984d30d1e 0xba060c80d0906 0x1b43198121021a 0xbe025825f0182)) (q (w 0x48622a81e508a1 0x210415882670ad1 0xf74213832102aa 0x6e43be828710e6) (w 0x86c11d8339051a 0x43409f815d0c5e 0x8ec0dc828d0672 0x1b41e9814f050a))) (q (q (w 0x45c025825f005e 0x782017c04b0406 0xbc32c404b87fe 0x1b60a48142805f) (w 0x4ce294843703b5 0x11020a1c1131059 0x30400f414984fe 0x8b200fc02f006a)) (q (w 0xdec099800f028e 0x131c1a7834d04fe 0x1a2403484bd0982 0xf4c21984d30152) (w 0x1a60948148806b 0x97c0178035003d 0x182c11d85fc803f 0xd636a835e805f)))) (q (q (q (w 0x16ea060c12f1119 0x1b22099c563076e 0x154433181d301da 0x87433086510372) (w 0x39430141478e82 0x4540e8402f805e 0x24c04c81158372 0x190a0a4c239046a)) (q (w 0x26431b8685022a 0x8d411c809d0126 0x6e410e80e503a6 0x7dc0a3802f0e82) (w 0x3960fe84f309ea 0x193405f83fd0f95 0x1edc0e986410292 0xb2a08ac23b0372))) (q (q (w 0x45432b41498802 0x51c11d802f01ca 0x7dc27a84f303fa 0x7dc3118741043a) (w 0x1e0417e8360805f 0x1164022814a81cb 0x153c2f5411588b6 0xaec163800e828f)) (q (w 0xb4c19e414b8d42 0xf343fe815d85a2 0x21140a58230838b 0xe0c25884bb0a4e) (w 0x3cc06f80e1100a 0x1094214850b0d66 0xd340e2414b879a 0x52c19e41c98c7a))))) (q (q (q (q (w 0xb4c0e481750c92 0x10a4087842505a2 0x1384323414b879a 0x18ea0e4c15d05e2) (w 0x57417884bd038a 0x10940a581c901ba 0x3761e68429021e 0x52e0ba801f0c75)) (q (w 0x20143c78129001d 0x1a841c182b90576 0x109406e814b0c8e 0x38411880f301be) (w 0x149c29181870852 0xb4c19e850b079a 0x1094214810f05a2 0x1acc32340df879a))) (q (q (w 0x134406e814b01be 0x37e082889681bb 0x9a070c04503e1 0x118a079c43b0306) (w 0x5762758381098a 0x3720c3c30d05a9 0xfec45041c587e6 0xf441b241c989ce)) (q (w 0x5a6114816883a3 0x78625b84c705d9 0x78e30e81750c35 0x19020f8c46d087d) (w 0xfa433542038d76 0x8bc21e4205868e 0x75c0e98113094e 0x7c31b4207843e)))) (q (q (q (w 0x1534189422d82ea 0xeb43d2422f89ba 0x1e16f800684a3 0x121a12bc37d07d9) (w 0x1204220425984f6 0x25c04f857a84bf 0xc6407c40978372 0x20220d2c383034a)) (q (w 0x8fc2814267819e 0xa161e58428847f 0x1dca144c0bf0d61 0xde2155c4df08e6) (w 0x143424842ad894a 0x3762a780dc856b 0xade15e86cb0dd9 0x3a15dc0a706d5))) (q (q (w 0x1ad215ec05b00aa 0xdfa163c7b7013a 0x9d425a41098212 0x87c36742cb8d7a) (w 0xdec0e882d485b3 0x135c1a583f907e6 0xe6c18a837a83a3 0x13ac1a583e7070e)) (q (w 0x116418d838085e3 0xc6c1c1431389d6 0x1043b94315862e 0x28e26d80a28083) (w 0x5e60bc817104c1 0x1f92051c34f0145 0xfcc402431b844a 0x81e1318206864f)))))))) (q (q (q (q (q (q (q (w 0x7c6266843303e1 0xaea194c40706f5 0x634153427784ee 0x1f4202fc00900be) (w 0x2e41c3418d844a 0xaee04388248173 0x1efa195c27b0fb1 0xc341c1432d8912)) (q (w 0xfe4187842501aa 0x33606683e681ab 0x302068c2a101a1 0x103419440c1837e) (w 0xe141d184c88653 0x1322044c0870112 0xdac1ce82f10116 0x135c1a5808906d2))) (q (q (w 0x2e005843309d6 0x22606784ef0715 0xf6a178c4ef05e5 0x2fc40242f385d2) (w 0x1ae03580f8865f 0xc44186867b0ce9 0xd063a487428667 0x117a197c4e1065d)) (q (w 0xa5c219846f0346 0xd6e24e84a109d6 0x1d20a3c3fb028d 0xa843dd407580aa) (w 0x1f2c043800e8543 0x143421a40878fba 0x20540d386e686bf 0x1a6a0d3c5090a8a)))) (q (q (q (w 0x21e1a586fd010e 0x3921b0c1fd0c11 0x8c17b40e585f6 0xbde1a887028047) (w 0x4a416a827d04bd 0xf5c294425f89b2 0x1b6276806c85f7 0xad624a82b505a9)) (q (w 0xd462ff81750c01 0x191a1b5c37b0871 0xdb631d866108a6 0xdaa1b9c3d50cbd) (w 0xe3c36d436b89ae 0x14c42978191060e 0x13ec3c182e504b6 0xc6a0c8c21f0d92))) (q (q (w 0x17c09541b38366 0x63c16e86a88637 0x864130825d0a36 0xb9436c421982de) (w 0x13ec3648517027a 0xc1c27d8519071e 0x1e6a09ec74b0cda 0x4c0f5437b89ae)) (q (w 0xc9c19b401383d2 0x96c0b8851683d7 0xb7441341718446 0xb7600386ff04b7) (w 0x3721bec3c50cb1 0x101c19740dd87ea 0x9c62688270865f 0x1a21b7c55306dd))))) (q (q (q (q (w 0xd4c05c406989b2 0xcce20583328173 0xc4a17dc4d305f5 0x32c07b4313853a) (w 0x1ee3e4807a8197 0x196a012c4cd0049 0x14a07bc63108ce 0x1cb414182b704c6)) (q (w 0x4232834302ea 0xd74122851a80a7 0x2c4112809b078e 0xaa41a18053015e) (w 0x10cc26c81750cc2 0xdf430981f30c46 0x19841a184570002 0xd0c330874702ea))) (q (q (w 0x98c06b405382ea 0xf1c048835d105e 0x423283430826 0x7e430a409b80a6) (w 0x26e02981750136 0x87404e87191091 0x14c0ba809b042a 0x1dec1cc4053821a)) (q (w 0xb241d987630a2a 0x2124304409b8686 0x184c37a811c8163 0xa7c2788373042a) (w 0x5d41a18661078e 0x1462029c00100a6 0xee206bc4fd071e 0x9e421f411d864a)))) (q (q (q (w 0x7c31c41f988de 0xcd4152424582ea 0xb3c21287db0702 0xc0a14fc4c10972) (w 0x3ac36442a58602 0xbf437c40e981d2 0x66422842c985fe 0x1c4431341938326)) (q (w 0xb520ccc0ad017a 0x1ab4214850d05d2 0x19a426e84030d6e 0x434119823b05c6) (w 0x218c231865a85c7 0xb541b08311061a 0xbfe26e84bf0a1a 0xbfc2a083110681))) (q (q (w 0x100c35b842905d2 0x1b94096810d09ba 0xfdc14242e385c6 0xbfe1fe8086850b) (w 0x196a181c3330855 0x1054017874910c6 0x7ec30a823b06c2 0xd840cc82e2866b)) (q (w 0x1d2432d85510e82 0x189c19a86690aa2 0x4dc33b419983ee 0xf2c3fe42e388d2) (w 0xa8c3b94335869a 0x1363be804c8547 0xd4e1a683cb0d11 0xadc0c282eb0635)))))) (q (q (q (q (q (w 0x6160f887930dda 0x236047808d0991 0x1452047c3230841 0xade2eb82cd08fe) (w 0xc6e14e83f91035 0x108a065c1110195 0x8661e082250432 0xada100c4170401)) (q (w 0x8e42b342b78b3a 0xd8608382188647 0x11a43ab876903d9 0xdea1b9c23b026e) (w 0xb4c1af437b89ca 0xdf618c888686bf 0x18606d806103fd 0xa820f9c1f30c25))) (q (q (w 0x70406042a18186 0x4e4384819a8183 0x4e61208195091a 0x6d20cac2e10ba9) (w 0x65a0cdc697052e 0xafa0cbc0a907a2 0x220a022c0450072 0x85431a41b58456)) (q (w 0x193402986408383 0x191402986388483 0x5de0bb81d685c3 0x3a0ebc2291106) (w 0x914322437f803a 0x8b61168642848b 0x13340f882590875 0x966095846d0866)))) (q (q (q (w 0x9e2508163004d 0xb520e2c5530389 0x66432a427d84fa 0x33c0f584268333) (w 0xe416140cf87fa 0x77434682ab0346 0x8620d1c4330a6e 0xbc3a441eb81ae)) (q (w 0xb0e267830a8433 0x4021c3c40f0199 0xc404b438b811a 0x25e0dc81e903ce) (w 0x137c08a86b90345 0x11b4219853703ba 0x7a406081ec822b 0x21a4378868c8183))) (q (q (w 0x5460dc815083db 0x82e328820b0431 0x1bf405082a1001d 0x1d22050c34b0d36) (w 0x7ec0c242198aae 0x61621984cd08e6 0x1ce21ccc1650399 0x42c03a439d817e)) (q (w 0x6740bf817a80eb 0xa3c03181fb00fa 0x1334219846d01a6 0x7f429b81dd09be) (w 0x18e03a810b0416 0x13340fd82f501e5 0x18c0fe846d0866 0xe6415a40638a26))))) (q (q (q (q (w 0x7ec348855704b2 0x77426f81f10502 0x133420a81fd0a6e 0x82c069846d0866) (w 0xb643094075801a 0x1f60898537024a 0x1f4079c1fb0255 0x1d628981fd00ea)) (q (w 0x7b203ec1fd01e5 0x1e74288853f0a7a 0x4940e6836b06ae 0x77403e8165090a) (w 0x34c23684330a6e 0xb44167800d0416 0x1f417781f080fb 0x77426f828f00ea))) (q (q (w 0x133428981fd0a6e 0x82c069846d0866 0x1f60f7824c80eb 0x23400780b70201) (w 0x155c29c85350a76 0x105429b81dd083a 0x1f3c10580d30866 0x220426f81fb099a)) (q (w 0x6e410f807d0966 0x137c03a81fb0c26 0x11b421985130a6e 0x17a03ac20b01a6) (w 0x1dcc147829304f2 0x11b406980750012 0x14dc0ee84df0866 0x17e031820b03fa)))) (q (q (q (w 0x14d429d803d0715 0x1a3415580410a72 0x7ec13a82b90aae 0xc4419d81850f9e) (w 0x1334219846d01a6 0x14dc0ee84df00be 0x144c105841503fa 0x10541c3821880bf)) (q (w 0x18e02f85130416 0xa7413e888103e1 0x2fc197840f0706 0x87c29b81b900be) (w 0x7ec03182190c26 0x17e1058513082a 0x18e02f87210e91 0x1a4a03ac8790495))) (q (q (w 0x1cdc03b86ef0306 0xe400480750356 0x11b434680410ee6 0xc4433086050866) (w 0x77426f831d062e 0x14dc11d805f03fa 0x34c16780630cc6 0x7ec01340398416)) (q (w 0x9e2368433099a 0x10540fe85570902 0x1d2410580d300c6 0x1bb201cc03905aa) (w 0x13341688275004a 0x1b0439b873e804b 0x1e740e6808b03b2 0x142c1a886630476))))))) (q (q (q (q (q (q (w 0x4540b3853703ba 0x11b40fd80250cc2 0x17c26f80390866 0x9610581fd00c6) (w 0xd54007814303f1 0xa6c30981b9004a 0x14dc0fe81a303f6 0x10cc266803900c6)) (q (w 0x9610580d308da 0xd340b381cd0f39 0x77428581c30942 0x10cc16882d30a6e) (w 0x2134325404188da 0x8ec02f81fb0082 0x34c24480630cc6 0xa8c004800d0416))) (q (q (w 0xb4c219846d004a 0x14dc0ee81fd0072 0xe340e6400d89be 0x128428f81670142) (w 0x18c26f802705ee 0x133401c82d105a6 0x1aac10580d30866 0x7ec0fe853703ba)) (q (w 0x155c006874908da 0x82c20a80630e92 0x961128608801b 0x91c293839b05a9) (w 0x9e284854d0996 0x4b4447818b0035 0x47c28b401b888a 0x3ac0e940398452)))) (q (q (q (w 0x8940dc818d0d92 0x17e10385e08083 0xb2a031c2350645 0x19cc0fd815f0012) (w 0x1fa413a8477001a 0x13741fa835e8013 0xca40434075801a 0x24c40f885680ef)) (q (w 0x207428c8719094a 0x21e1e081b90456 0x1fda045c4110811 0xf8c047408d8522) (w 0x87c1e086d28143 0x34e10f86d2816f 0x184a079c10b0f65 0x113c0284101838e))) (q (q (w 0x14612e8261031e 0x213433884490dad 0x2a60548612822b 0x184a08fc1db0c25) (w 0x73c055412589b2 0x29605286128157 0x8c2095c4d50c25 0x4a43094143839e)) (q (w 0x57e0e781fe8253 0x184a0b2c6890c25 0x1cac309417b8e4a 0x60e2ed861282ff) (w 0x184a0c2c7e30c25 0x1f9c309418b9046 0x63e0e78834831b 0x184a023c1cf008d))))) (q (q (q (q (w 0x73c0c0406980d2 0x28e05186128303 0x8a0cec25f0c25 0xd4c3094023839e) (w 0x1860e780608347 0x95a0cbc1970c25 0x13ec297866d060e 0x70e10a86608357)) (q (w 0x66e14b87f10335 0x11d40ae819f0a95 0x13041c187b1092a 0xa5c2758381098a) (w 0x29c0c0844082bb 0x29e1b28367098a 0x16dc3da8079046d 0xaec1c44181820e))) (q (q (w 0x1ffc1e883cb05aa 0xafc01b837e833f 0xfe41a582750d7a 0xf2c16a88110ee2) (w 0xde0cf87ff07a2 0xc0a0cfc1750cc1 0xeec3de41c787f6 0x18e0318242839b)) (q (w 0x146440e84ff0f81 0x7662908486839f 0x49c22081890051 0x44c03886608053) (w 0x135c00f84870882 0x197c1d6821d0c8e 0x13140148797059e 0xa5435f800f09ae)))) (q (q (q (w 0x9d415f82c508ee 0x1c61a587e90ce6 0x4a403481d9023d 0x3c3cb802900e2) (w 0x135c16782950d7e 0x19cc15f84c5098e 0x7aa014c2750fd2 0x180c012841f07c6)) (q (w 0x35c2db40258c02 0x107c1d5822507c6 0x9432386230ca2 0xf5c06d86610206) (w 0x6140548197075a 0xb5416b815b03e6 0xa41538043069a 0xafc162846f0696))) (q (q (w 0x963f4867304ea 0x40c10e843102bd 0x131c25e836301b6 0xa9c021804508ee) (w 0xafc162846f0696 0xa4012867304ea 0x57a034c15b0fd2 0x121426384bd0106)) (q (w 0x10c01280690046 0xa416a82a7008a 0xb1415f847708de 0x131413a84d702b6) (w 0x1fa4339834b069a 0x8c40882f28047 0x2dc3284025869a 0x1e5c04880298cc2)))))) (q (q (q (q (q (w 0xd340118811004a 0xb041758186804b 0x9d426b84790d2a 0x1fa4339834d098a) (w 0x9c40c340458046 0xbea034c4c50582 0xb5416d82eb014e 0x1c61a684c109ae)) (q (w 0x422041c01f0c8d 0x181c32985f5043a 0x1c4198834b0106 0x9d4012806908ee) (w 0xd3401188110ce6 0xbca012c0450fd2 0x2432f8647003e 0x11401281850152))) (q (q (w 0xd341a580231022 0xcfc041876a8013 0xb6c014402385d2 0x8e01182bf052a) (w 0xf44408861105a9 0x1643fe8275066a 0x2413b87e9001e 0xcc4308402589ae)) (q (w 0xafc01f80208053 0xe7c05d806a808b 0x42c02282f30736 0x244011802905b6) (w 0xe6c179402380b2 0x2341c182bf05b6 0x8c02c80c30532 0xe7c06c80f88047)))) (q (q (q (w 0x8c0bd40298736 0x1fa400780250d7a 0x243fe84d704ee 0xa416a402384ea) (w 0x1af41868043007e 0x135c13b87e9001e 0xa600487fd05d2 0xa416084770cbd)) (q (w 0x1fa4007802300b2 0x9d400484d704ee 0x199404880b68053 0x11dc14a865305b6) (w 0x8c01482c5057e 0x1fa40078059004a 0x135c13b827502f6 0x2600487fd0d7a))) (q (q (w 0xbb2011c04301c1 0x98c1d2402589ae 0xa0c25880490566 0xbf43b7402981b6) (w 0x146427e842306c2 0x10e19c813e807f 0x1b3a022c4c102f9 0x27401a405982da)) (q (w 0x109414f818680d3 0x1d2a035c4c10702 0xc433f4071891a 0x8dc3da40318dca) (w 0x29e2358156811b 0x58205bc3110721 0x4c33f858f0472 0x160dc80050102))))) (q (q (q (q (w 0x1340f283490e69 0x122c1f583048027 0x1ccc28c404d8592 0x2ee11d81908103) (w 0x187c30d80530c39 0x59c0a180268187 0x8bc12a879902c6 0x9e2a684dd001a)) (q (w 0xada06bc1f30c39 0xe8420f40e18786 0x88400040f9823a 0x15c30241098cce) (w 0x49e004863080af 0x1862040c0810e31 0xc1c01d413f8012 0x50e13f85a48077))) (q (q (w 0x55e30e801f03c5 0x1d20adc4ef1005 0x43c0a440758aa2 0x526205815c821f) (w 0xb204dc09b033d 0x13bc067402d89f6 0x136145804c819f 0x1812035c4b900d5)) (q (w 0x11c4302415d83fa 0x196032860482c3 0x181202ec05d0c09 0x48c302416383ea) (w 0x45e08b86048247 0x11ea0a6c14f0299 0x53c0af4167829e 0x160c001811a829f)))) (w 0x86c2b58567016a 0x74c0ea8155041e 0x79c04b81e90276 0x38372)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,255041643134135797104123428904),(2,30829637780736124196659219),(3,468425493705203782),(4,1745097),(5,1040451924875976851),(6,2040039),(9,2089303612808178455280139421147140),(10,257522661221307970811783872528),(13,42207978913407579308308911862795526150),(15,139102516093015),(16,66800826099900788803485832),(17,9076694405056833142919),(18,117112082899092),(19,1148557009912053813),(20,5010287550701497727511931330035785),(22,69827377463343),(23,141304157642848),(24,34088551882759),(25,53332488560657),(26,414377898989232148),(27,123709488275657),(28,563017027187785773),(29,4095636603756207259692),(31,563003285909766176),(32,69827377422389),(33,215420307399717210549721038854),(34,138005219909847),(35,9372085527150213128245),(37,140202833862860),(38,572025879065714767),(39,15089860038491833032708),(40,27203708975711215706963988),(41,123703179010133),(43,9195020328),(44,270246217769164845),(46,9195003944),(47,8559852246887924408340),(48,74960116151608252793233461),(49,2324537475458849349636),(50,13490004008),(52,50583239622709),(53,633901168695811224612172939479),(54,1040435979809603719),(56,572025879065509935),(57,549707644132965457773498335366),(58,140204444491995),(59,1121517267924459717),(60,3020234784),(61,609136020496080754006671147156),(62,74357498236005668173193351),(64,604179122219355581139994992693),(65,139102583955577),(66,1315075283132653589),(67,4612122915423690072104),(68,999917328870719671),(69,9408771827179080302737),(70,1819524074956095532),(71,436900846203641888),(77,50033618231368),(80,436896997912944672),(81,117111142899764),(82,10000310324),(83,4464440855001540378631),(84,14295408692),(85,954845044417790005),(88,138546787041320),(89,123710025187532),(91,9076843046387410673871),(92,135254360244371),(93,572025878998343733),(96,2287643987311497232388),(97,7896161326732369723446),(99,127008694263955),(100,122060220588179),(101,8301890617715826237575),(102,127008492937348),(103,8302025743297101955217),(104,1040449725718257799),(105,68725651185684),(106,1153045214430683343),(107,117653515976756),(110,140204712927451),(111,3557105681),(112,309521885195159145499523924012),(113,139103322218702),(114,468430991934496847),(115,1148557008704381135),(116,69827377242133),(118,6241632277),(119,563009331076177940),(121,82473305383045),(123,9298194951023394496617),(124,2555823798236346489616725262802976),(126,73753035303594033852882964),(128,12013690932),(132,76775940166527386445865045),(135,123709823770769),(138,38387195238944507204976679),(139,426024),(142,436895898267099168),(143,9002857882567748780084),(144,33249297426088228964261943),(145,11074052136),(146,2007092),(147,138552760303688),(148,11074052148),(149,16980549684),(152,3837314620635906121735),(153,37782363308677425270931460),(156,572013781216280623),(158,572025878998401084),(159,117110202761270),(160,68726724927508),(161,7859051647111944708156),(162,1040432131183337622),(163,9408979014756534509774),(164,1148544913002586313),(165,16979533911),(166,1035923583015108649),(167,136351656091689),(168,279256165937225769),(171,1139528365683712054),(172,9408965503957450809504),(173,7932924208294592167999),(174,2039848),(176,15638257704),(177,1499176),(178,120960574963764),(179,1117020816129196073),(180,562979093835259945),(183,68725651120160),(184,68727664525357),(185,442420),(186,16979255381),(187,490925348289355796),(188,7315234848),(190,135255031472338),(191,118211795779636),(192,38386973846481628467527721),(193,990909025003536436),(197,1139534415213010996),(198,120960709206068),(199,116558232870965),(200,572025878998401077),(201,468430990793498671),(202,490931946432856068),(204,138555176222816),(205,1040449725382860996),(206,9335070434673411792948),(207,8322211925),(209,123709756710964),(210,67103315809224227145515142),(211,77380661434359821083853020),(212,572025878663045173),(213,38388006891177951707627582),(215,53332421566496),(217,8388943889),(218,69827377856565),(221,1787976884513071108),(222,490934144717930540),(224,963886876879142965),(225,16912130101),(226,1139547610023682263),(227,9445881507353758130336),(228,1148557008301646014),(229,2213848002167532847110),(230,563009333559468085),(231,2535528999559530187260511503294468),(232,123710025162965),(235,572025875709927444),(240,117111747141780),(249,1499188),(256,2109610787862814789968349610188870),(257,9371900821291441750069),(258,572013783632502857),(260,119859586490514),(266,8389304373),(272,9371981927318366920809),(275,12214509621),(278,1139533865389334624),(283,222109872152620),(287,69826370822199),(288,9371959417022582866041),(290,1139537163924217958),(292,572013781216305193),(296,14832099453),(297,1035897736974999593),(301,490949539156009030),(306,141304358772860),(307,968378385771675814),(311,1013430876867526816),(322,1153045214363558048),(324,15101255878),(326,468430991934283783),(336,127008023134343),(338,69827377619015),(342,67625804152854),(350,9799082121),(353,1121517267924459716),(355,5704810549),(358,224306412503116),(364,68723168157732),(365,139103053717710),(366,4686036001855420047430),(368,8486515701484524347494),(369,4464575975085928947734),(371,1153060607123661005),(374,1098995421161300116),(376,122060220809399),(383,1121520017039089877),(388,6510051376),(389,1098999269787607236),(391,1153045214430617760),(393,8560329705974398599375),(394,131406069620886),(397,1040455223410811063),(403,1108009218089869462),(405,123709353992340),(406,1153061707440439407),(409,1153061706769506511),(411,123709689569425),(416,9445881521099935301838),(418,53332421550148),(429,1144045711421718729),(437,8707908162163903733966),(438,138552828133429),(439,1139547610023633044),(441,67103315660587294345584681),(445,9408965504506602864818),(446,126457260597391),(449,122060220711062),(457,52232909922324),(458,1130507972356915350),(462,14430101702),(467,69825498415159),(469,222105040134176),(474,53332622778385),(479,53331481927712),(492,1153060607929049248),(496,1824027674583752780),(503,69822142816288),(504,113260906021007),(514,140202431144134),(545,27112480814),(547,32989308690452),(551,29140078297108),(654,69822679760934),(667,2039862),(692,222652312633348),(694,224851335888900),(699,3318029),(700,105007051849766),(701,25994192765705135744663556),(707,3252517),(716,217707194990636),(724,3252549),(731,222657145061452),(733,217709342736460),(755,69825498669088),(774,3837386691973973729321),(821,463922444504809545),(822,69827377741886),(825,13490077833),(834,17114521813),(835,1237124),(843,127008023060627),(852,3320765255823988736044),(861,69827377766453),(863,14295408774),(865,38387490413869084560539692),(866,122060220833975),(868,69827377725500),(871,32989040255012),(872,1044959372659425413),(879,887266306565939270),(880,4058752127206894788649),(882,34088551882790),(884,255032272667680624427061526532),(886,9298258019017209512132),(893,3320765255824928448516),(896,69822679785510),(898,50583239802933),(901,161082346160172),(903,1035937873579024425),(906,88255421988844984502124548),(908,32989040254996),(909,68723168157716),(910,68725651431484),(911,563000536661000252),(913,1764713253186827332293595865694212),(915,69825297104947),(928,2039860),(930,53332153114644),(933,69827377872958),(934,138550679412790),(935,109959283810345),(936,9408965508355497582782),(939,4685941425713019543593),(941,130857387614409),(943,69827377455136),(944,1108007568553697430),(950,887284450118410310),(954,1044949476249747589),(955,572025878663061559),(956,7859195749650737307698),(958,56628540227631),(963,6510329941),(965,609136020496080754009288392838),(970,1108003720128938134),(975,463901001544704022),(978,8523849820),(982,3557179412),(986,6510067772),(988,5704704053),(996,1108003719927685270),(1001,69827377741879),(1003,1098998719897100436),(1008,9999671349),(1014,69823015346224),(1017,69822679785494),(1024,135254628819094),(1027,4161183776),(1028,7932955736241568268438),(1030,1148557009039925461),(1035,67103426629303556386209934),(1037,122060220711095),(1038,563000534513369133),(1040,121504558719036),(1042,118211795820692),(1044,4649079455616703496238),(1049,4058752127208774099017),(1051,4649011904371877331020),(1053,109957673000977),(1055,6510256181),(1057,140204712927415),(1066,999917325514866823),(1067,18135842874295424141901830),(1068,1783478785128718412),(1077,135255031472341),(1078,572008833883758630),(1080,224854221955118),(1081,4685936917166730846270),(1082,123709488275639),(1085,1004372540053184550),(1087,1035941177416278183),(1089,69827377856572),(1090,4058752127208505663561),(1096,12818284576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2601304,get4 s2601304 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2601304 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x19606d814f00c9 0xc4403e8775001d 0x1d6c237843306b6 0x150203ec29709d6) (w 0x103c05f8341062a 0x15e43a8409789ba 0x1b8430684890956 0x9fc0bf40b5826e)) (q (w 0x4ee3c587948237 0x58421981230da1 0x55634b807c8247 0xdca0afc0910f59) (w 0xd2c09d417b90f6 0x54401880428277 0x111a021c2390372 0xc041bb4151842e))) (q (q (w 0x77c009417f86f2 0x1c611e80708027 0x2ca0c2c21d00d1 0x17400740b3850a) (w 0x58c311405780ae 0x61e41f863a80bb 0xfa0c4c1170ca2 0xfe08383c1044a)) (q (w 0x71c1198103100d 0x2c42a781470392 0x30c42186608163 0x1ee40c484150162) (w 0x2c631d8117042a 0x482081c0e3034d 0x502090c233065a 0x6ba0a0c151037a)))) (q (q (q (w 0xc442b4147820e 0x58c113418980c6 0x69e41f8650832f 0x40a0cbc197022d) (w 0x13942a7812b01ce 0x65c31d410387f6 0x130414180b48257 0x2d627383850706)) (q (w 0x70a0a6c1a10299 0x1ee431181a71086 0x2d605f80b4832f 0x5ca0d0c19703e5) (w 0xf7405a4173832e 0x194432c84690f0e 0x1c540d6870a834f 0x3c409a80a70422))) (q (q (w 0xabc04a80670ad2 0xd141c9839704d2 0x18bc41d811d01f2 0x108c3c382fd00f2) (w 0x41c1d58577077a 0x101413982d480cf 0xa5c0a4819b019a 0x2543a78066812b)) (q (w 0x1e1c21183dd0642 0x14ac0d383bd020e 0x5cc3288371032e 0xfec05a40678256) (w 0x3ca04ac65908d2 0x2940d985f3017e 0x40c33083fb019a 0x6843118197012a))))) (q (q (q (q (w 0x16b2033c12b00ce 0x9ac1f1817f009e 0x1bb400c82d70df6 0x26c1ae82630e8a) (w 0x49421981f30c46 0x11a423583bb0cb2 0xd0c0ba865108ca 0x191c0298001033e)) (q (w 0x66095819700ce 0x532027c4f1029d 0x5641ca803d807a 0x18ea033c0bd01fe) (w 0x6540e640198032 0x6e40b44095903a 0x29e34280188137 0x1902012c02505a9))) (q (q (w 0x29c33140b5877a 0x6dc0ad872681e3 0x3e60ae865e81e7 0xb0a081c1610875) (w 0x18ec1d6807780ee 0xd0208ec3bd0cbe 0xfec212833300d6 0xb52035c55100ea)) (q (w 0x3403540758902 0x1de03b863680d7 0x9240fb886b0c35 0xbfc31c412b89c2) (w 0x4ae03b800d0256 0x1ac09582ff0c81 0x148a035c15d00ee 0x35416a8481008a)))) (q (q (q (w 0x6642658553038a 0xeb432884e1078e 0x197c08e83ad00d6 0x131c01e8808808b) (w 0xf607f837d0112 0xf2035c21d074d 0x314193810d102e 0x206c1be80c909de)) (q (w 0x24c04c857a807b 0x3412940778372 0x3e432f86630a6e 0x14242a680968113) (w 0x1a14034863a812f 0x22404b8661043e 0x18ea022c65f008a 0x135c0814089844e))) (q (q (w 0x6ec2cc40978866 0x87c04a871e81ab 0x2561dd80d3013e 0x14da036c0cb00d9) (w 0x1944331865f00d6 0x8744488026813f 0x1944083865f013e 0x27e0228646804f)) (q (w 0x8e411a809901a9 0x1e7c37287190136 0x1984115815d026e 0x9c04f81b90cb2) (w 0x7dc311865f001a 0xf4405940278cbe 0xcdc19e409b885a 0xf64216830f05ce)))))) (q (q (q (q (q (w 0x27e1e9836f01b2 0xa1419b809b0855 0x27c31d409b821a 0x10540cc819f0aa6) (w 0x6cc2f9409f8cbe 0xdb4017815d0136 0x27c289865f082a 0x2401380450c8e)) (q (w 0xbe3dc8640804f 0x197c0fb80270111 0x11610f805e804f 0x1d2a02fc2450cb5) (w 0x75c36186a90326 0x119c026820505ba 0x2260138151050e 0x26e32e80a70c89))) (q (q (w 0x27e30e80a70c51 0x2ce33480a70c95 0x32e32180a70cad 0x3ba069c1570c4d) (w 0x16da06ac22902ee 0xefc2f383e1011e 0x874046808f820e 0x86c02c87ec811b)) (q (w 0x20cc183866a80b3 0x1c25184a50266 0x2bc40e80390232 0xa1c0dc828d0d9e) (w 0x1e114802708ce 0x2242db823701d9 0x13416e82050d92 0x87c0138467050e)))) (q (q (q (w 0x2260748088809b 0x6e400382ad0071 0x21438c4007850e 0x209431c40398d9e) (w 0x191a042c62d00be 0xdc32040af81e2 0x36605386330cae 0x186a03ec0c700f9)) (q (w 0x50201bc61d006e 0x15c06d40d581aa 0x31e05f810d018e 0x3a609181d10199) (w 0x6c22d8489047d 0x1643808031025a 0x1dc3d6401b8476 0xc611d80310372))) (q (q (w 0x9c04d81630c42 0x1de04880c680b3 0x1872063c1630c39 0x622077c1630062) (w 0x25c243816b000a 0xcac3678113002e 0x144c10f87190122 0x37403a40058372)) (q (w 0x14325880d01ce 0x193400c81630c3a 0x16013864501de 0x1160b080770089) (w 0x87404e80fd058d 0x186c022862709a2 0x3a4219816302c2 0x58401380a70036))))) (q (q (q (q (w 0x164002843309d6 0x1163dc809e8037 0x3a4320802702c6 0x14053801b0136) (w 0xc40654005804e 0x9c00281630c3e 0xa14187836a800b 0x220c1d6847d021a)) (q (w 0xdc4069821f0d92 0x9c278801f0aaa 0x2ec330401b8a56 0x10cc0b081630036) (w 0x143288027003e 0x18405b833c8037 0x43434383ad084e 0x9ec048851b0096))) (q (q (w 0x25c21f871b08fa 0x139410f82d90226 0x58427886630cc2 0x48c26b801f0866) (w 0x1740048163004e 0x6e00d80050ca2 0x12e01381630185 0x8ec02381910cc1)) (q (w 0x6c02580190c82 0xdc4328802700a6 0x5bc391401b800a 0x2041d684ff020a) (w 0x17c403f834f06d2 0x1a1c06d806100ae 0x5c048827f021a 0xb64021871b0ef2)))) (q (q (q (w 0x135c0b186210372 0xb8402f84f1043e 0x19441b880270036 0x42c0304005800a) (w 0xbb416a401b8bda 0xa8400786bf0016 0x584063834b0626 0x2e26b81230866)) (q (w 0x1114002803f01a5 0x2c1b88163004e 0x2c04386608017 0x9c00f8445000a) (w 0x11e05780268087 0x1ac00240438086 0x2e021800b088a 0x6e400c80950c81))) (q (q (w 0x61c0024043804e 0x186a005c00b088a 0x58c069404b8352 0x9840b6803880af) (w 0xb342c388710d9e 0x1df420d832510b2 0xe61ef83e30372 0xac401982df0401)) (q (w 0xce1438039002a 0x5407283251051 0x19ac44283b5068e 0x17c318877d0066) (w 0xd64005808701ee 0x56013801f0372 0x1ba40e7801301d9 0x1df42338007051a))))))) (q (q (q (q (q (q (w 0x1c6c00b821f0372 0x14317802705b2 0x41403085f6800f 0x13c40f4825d015a) (w 0x4e01381b903ba 0x87400982650241 0x18c43f08287021a 0x2c00380f70cd2)) (q (w 0x19440028027003e 0x18c3da4007802a 0x8740e986cf002e 0x5b418440158372) (w 0x5600a821b0d9e 0x1740048007008d 0x5e200bc6bb000f 0x1864441804d0112))) (q (q (w 0x5c002821f0082 0x8740094005800e 0x21cc1f28651021a 0x34c31887e10476) (w 0x1c005800500be 0x58c0048027003e 0xe3c20c81aa800b 0x220c364866d05ca)) (q (w 0x31c11d821f04ba 0x1a009c005000e 0x4c02b80050062 0x4243204005804e) (w 0x4e3bb804a800f 0x4c00bc0410185 0x1427880b1000e 0x1982003c0270016)))) (q (q (q (w 0xce01380138296 0x10c3284007800e 0x19041208629033e 0x9c00580050162) (w 0x1aec01cc0070552 0x9c01c8005002e 0xf9408a886c802f 0x57c03240438476)) (q (w 0x6e427887f3015a 0x9c021822d021a 0x5c330805f01a6 0xe400380270016) (w 0x140e0400782c6 0xc31a4017800e 0x8ec32281b90272 0x1405880070c9a))) (q (q (w 0x5c02b80270016 0x5404f4003804e 0x16013800306e2 0x2fc086802902f9) (w 0x1406580d90512 0x87438c809106b2 0xc1b8809f0696 0xdc40188005804e)) (q (w 0x24400d40078006 0x9c278844f0362 0x54046813e802b 0x2fc10e810704c2) (w 0x1e0028003000e 0x12c419086df0615 0x4340be826f0506 0x5630c834b0512))))) (q (q (q (q (w 0x187c3648037075a 0xdc41ac8041043e 0xdc401840178006 0xdc00a401b8006) (w 0x6c313861f07a6 0xc1b88007002e 0x1902002c00506b2 0x6c3114007808a)) (q (w 0x9c0538007002b 0x160018371000a 0x27c1108009005d 0xdc40058005002a) (w 0xe0138003014e 0xa002c2150165 0x13c013400382c6 0x3d401140078006))) (q (q (w 0x1e54362807b03c2 0x1f2440082d50276 0x57c27780c50696 0x1f243ca887f01e6) (w 0xf7427780c50696 0x92005c0090d8a 0x2c06886bf1002 0x13bc062834b0f92)) (q (w 0x2e3288187000e 0x5632080b500d1 0x5e32080b50069 0x13bc1a587c90049) (w 0x195c10e8015018a 0x2c0138801014e 0x5600384ef018a 0xc35f802b0395)))) (q (q (q (w 0x87400b821d0122 0x195c00a8091020e 0x2e01380a70016 0x29c27885550851) (w 0xa00ac3fd004e 0x61431f401781be 0x21d400a83ad0d92 0x2c086821d000e)) (q (w 0xc6c0a28072802b 0x19cc0d2803d0412 0xc06d8855057a 0x13bc19380c9021a) (w 0xff417884c7017e 0x99c18c83f08037 0x3240d2820901fe 0x8403780e28047))) (q (q (w 0x7401180cf066e 0x131c00d818f0156 0x21d406482f1064e 0xa2400a800709de) (w 0x2c1fe810d017e 0x1bc0718004802b 0x7406783370042 0x131c0c780ab0046)) (q (w 0xbc400d83270c82 0x1c27788750192 0x2fc08683fd002a 0x9c05383710512) (w 0xa741ce40058016 0x1600286468017 0x1400f803f024d 0x4c200ac651004e)))))) (q (q (q (q (q (w 0x264049856d04da 0xb342dd80510b52 0x87408383bf0142 0x19440018001028e) (w 0x5600a8027000a 0x3ac03c875f0379 0x1b2401683c901aa 0x6e1158003036a)) (q (w 0x14013801f0cc1 0xcac3eb82d4803b 0x19c07d806d0d7e 0x2f4127808b0806) (w 0x6c2f986630222 0x5426b8007002e 0x431d8003003a 0x1d3a000c027000a))) (q (q (w 0xc01380010012 0xe01980048003 0x9c00080190406 0xd0c1dd8704800f) (w 0xe0018005000e 0x194400280530c75 0x601380010006 0x4dc0bd4003822e)) (q (w 0xa0c1ce40058476 0xd6409f80850eae 0x19840c682db0152 0x110c0c040078002) (w 0xc941f785e7011e 0xeb408380070846 0x19840c682db05f2 0x3a003c0010e1e)))) (q (q (q (w 0x13ac150829d0172 0x29c0038662802b 0xc0c580090ca2 0x19840c682db002a) (w 0x7cc000834b0236 0x43a040078002 0x1c00bc65f002b 0x1c0418660800f)) (q (w 0x6e00081f2800f 0x5a00ec1f30c49 0x9440c64007800e 0x7e3238001000e) (w 0x1a010c777000d 0x43418783ad0f4a 0x1c29585130aaa 0x2a419581a305aa))) (q (q (w 0x7c00080210ca2 0x8601f8006803f 0x36a011c0090c5d 0x10bc05686ed0eda) (w 0x59c086860d05c6 0x11ac0928445050e 0x96c41b40258002 0x146c14184fd06ea)) (q (w 0xeb418f871d0a32 0x17cc19b810f00de 0xbe400382250366 0xb5424a83ff08d6) (w 0x19440d180a90656 0x9432c86630002 0x2a419580090a26 0x843288023000e))))) (q (q (q (q (w 0x400f8003015e 0x1d3441040098cbe 0x4289809f02ca 0x8600080d6803f) (w 0x841a5801f000d 0x194200fc0090036 0x1882010c007007e 0x13e4159828706f6)) (q (w 0x1b2428c82630c52 0xeb41a781010146 0x15402d8183001e 0x3e00080070092) (w 0x36c34381290285 0x6cc2f68111001e 0x2a423580210e9a 0xc0038513027e))) (q (q (w 0x6c000801f0012 0x1c004801c800f 0xeaa003c0150002 0x1962004c107011e) (w 0x1c00c8155000a 0xc00380190cc6 0x24317400f8c8e 0x643318003001e)) (q (w 0x2632f8623000e 0x188c33187770025 0x197c00380190012 0x18ea004c0010e82) (w 0x408f400f800e 0x5600080a48027 0x67200ec0010249 0x1400b40018002)))) (q (q (q (w 0x3c0cf80030c8e 0x140578016800b 0x382002c00f033e 0xa940b884ad037e) (w 0x1d5c11d851d00e2 0x198c23484fb026e 0xc00b80070032 0x1942002c00f000a)) (q (w 0x88c01d40098012 0x4f4336874b0426 0x54c0898012802f 0x4f40d6812f041a) (w 0x332009c23b002e 0x2fc1fe83270002 0x191c00584eb0866 0x197c007800900a6))) (q (q (w 0x60028659001a 0x30400980ad0ec1 0x4400a80030e9e 0x1f4c0b883dd019a) (w 0x1f4000866109f6 0x2bc11d864709d6 0x3432f801900a6 0x3c00280090cb2)) (q (w 0x6c3118007003a 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h14 h15 h28 h32 h44 h56 h58 h59 h64 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2601304 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1447,(R u79 Z2417 79),Z4024⟩,⟨(R u1 Z408 1),(R Z1760 u97 97),(R u114 Z2796 114),(R u1 Z408 1)⟩,⟨(R u79 Z776 79),(R u37 Z1969 37),(R u57 Z3117 57),(R u79 Z776 79)⟩,⟨(R u85 Z1107 85),(R Z2217 u108 108),Z3446,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z66 65),(R u32 (R u14 Z1514 14) 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4058⟩,⟨(R u76 Z489 76),Z1811,(R (R Z2856 u117 117) u120 120),(R u76 Z489 76)⟩,⟨(R u114 Z924 114),Z2011,Z3204,(R u114 Z924 114)⟩,⟨(R u85 Z1167 85),(R u101 Z2313 101),Z3606,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1571,(R u114 Z2592 114),Z4123⟩,⟨(R u76 Z546 76),(R Z1868 u108 108),(R u121 Z2940 121),(R u76 Z546 76)⟩,⟨Z971,Z2064,Z3258,Z971⟩,⟨(R u57 Z1251 57),(R u14 Z2345 14),Z3670,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z184 76),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2645,(R (R Z4163 u56 56) u120 120)⟩,⟨(R u79 Z660 79),(R u37 Z1911 37),(R u121 Z3028 121),(R u79 Z660 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3320,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1353,Z2385,Z3854,Z1353⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),(R u79 Z2424 79),Z4032⟩,⟨(R u65 Z440 65),Z1774,Z2806,(R u65 Z440 65)⟩,⟨(R u32 Z797 32),(R u37 Z1974 37),(R u121 Z3132 121),(R u32 Z797 32)⟩,⟨(R u85 Z1112 85),(R Z2221 u108 108),Z3495,(R u85 Z1112 85)⟩⟩,⟨⟨Z87,Z1518,(R Z2484 u108 108),Z4064⟩,⟨(R u76 Z501 76),Z1818,(R u57 Z2926 57),(R u76 Z501 76)⟩,⟨(R u114 Z929 114),Z2029,Z3209,(R u114 Z929 114)⟩,⟨(R u85 Z1171 85),(R u101 Z2322 101),Z3635,(R u85 Z1171 85)⟩⟩,⟨⟨Z141,(R u79 Z1595 79),Z2613,Z4130⟩,⟨Z554,(R u37 Z1875 37),(R u121 Z2945 121),Z554⟩,⟨Z982,(R u57 Z2080 57),Z3262,Z982⟩,⟨(R u121 Z1274 121),(R u14 Z2349 14),Z3754,(R u121 Z1274 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1727,Z2656,Z4167⟩,⟨(R u14 Z683 14),(R u101 Z1933 101),(R u121 Z3038 121),(R u14 Z683 14)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2166 u108 108),Z3325,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3870,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨Z35,(R u32 (R u14 Z1503 14) 32),(R u79 Z2428 79),Z4043⟩,⟨Z459,Z1796,(R (R Z2829 u53 53) u56 56),Z459⟩,⟨(R u76 Z821 76),(R u101 Z1987 101),(R Z3155 u117 117),(R u76 Z821 76)⟩,⟨(R u21 Z1133 21),(R u37 Z2284 37),Z3501,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1547 u78 78) u96 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4112⟩,⟨Z532,(R (R Z1839 u44 44) u164 164),(R u121 Z2930 121),Z532⟩,⟨Z942,Z2044,(R (R (R Z3234 u59 59) u64 64) u191 191),Z942⟩,⟨(R u32 Z1196 32),(R u14 Z2333 14),Z3647,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z162 u12 12),(R u79 Z1599 79),(R (R Z2619 u59 59) u179 179),(R (R Z4137 u56 56) u120 120)⟩,⟨Z558,(R u101 Z1891 101),(R u121 (R u114 Z2977 114) 121),Z558⟩,⟨Z990,(R u121 Z2102 121),Z3296,Z990⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2366,Z3774,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z344 79),(R u114 Z1750 114),(R u114 Z2677 114),(R u79 Z344 79)⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1939 101),Z3052,(R (R u14 Z695 14) u142 142)⟩,⟨(R u21 Z1080 21),Z2170,Z3351,(R u21 Z1080 21)⟩,⟨Z1393,(R Z2408 u15 15),Z3911,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u14 Z1510 14),Z2439,Z4053⟩,⟨(R u14 Z476 14),Z1800,Z2851,(R u14 Z476 14)⟩,⟨Z900,(R u101 Z1997 101),(R (R (R Z3181 u58 58) u64 64) u190 190),Z900⟩,⟨(R u21 Z1144 21),(R Z2299 u173 173),Z3521,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1558 32),(R u114 Z2588 114),Z4117⟩,⟨(R u76 Z542 76),Z1845,(R u121 Z2935 121),(R u76 Z542 76)⟩,⟨Z954,Z2055,Z3245,Z954⟩,⟨(R u57 Z1239 57),Z2340,Z3663,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z176 76),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2641,(R (R Z4150 u56 56) u120 120)⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 Z1906 37),(R u121 (R u114 Z2981 114) 121),(R u92 (R u76 Z603 76) 92)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2117,(R (R Z3315 u96 96) u120 120),(R (R Z1015 u28 28) u148 148)⟩,⟨(R u92 Z1317 92),(R Z2377 u78 78),Z3820,(R u92 Z1317 92)⟩⟩,⟨⟨Z403,(R u114 Z1754 114),(R u114 Z2689 114),Z403⟩,⟨(R u79 Z772 79),Z1958,Z3105,(R u79 Z772 79)⟩,⟨(R u21 Z1085 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3424,(R u21 Z1085 21)⟩,⟨(R u92 (R u76 Z1434 76) 92),Z2413,Z3917,(R u92 (R u76 Z1434 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1462 21),(R u79 Z2418 79),Z4025⟩,⟨(R u1 Z420 1),Z1765,(R u114 Z2797 114),(R u1 Z420 1)⟩,⟨Z777,(R u37 Z1970 37),(R u57 Z3118 57),Z777⟩,⟨(R u85 Z1108 85),(R Z2218 u108 108),Z3488,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u32 Z1515 32),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4061 u56 56) u120 120)⟩,⟨Z495,(R Z1813 u97 97),(R u57 Z2923 57),Z495⟩,⟨(R u114 Z925 114),Z2016,Z3205,(R u114 Z925 114)⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3611,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1579 u15 15),(R u114 Z2593 114),Z4124⟩,⟨(R u76 Z547 76),(R Z1869 u108 108),(R u121 Z2941 121),(R u76 Z547 76)⟩,⟨Z972,(R u57 Z2067 57),Z3259,Z972⟩,⟨(R Z1256 u17 17),Z2346,Z3690,(R Z1256 u17 17)⟩⟩,⟨⟨(R u76 Z185 76),Z1712,Z2646,(R (R Z4164 u56 56) u120 120)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1912 37),(R u121 Z3029 121),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1060 85),Z2150,Z3321,(R u85 Z1060 85)⟩,⟨Z1355,Z2387,Z3865,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1490 85),Z2425,Z4033⟩,⟨(R u65 Z446 65),Z1782,Z2823,(R u65 Z446 65)⟩,⟨(R u79 (R u76 Z808 76) 79),(R Z1983 u167 167),(R u121 Z3137 121),(R u79 (R u76 Z808 76) 79)⟩,⟨Z1129,Z2222,Z3496,Z1129⟩⟩,⟨⟨Z88,(R u14 Z1519 14),(R Z2486 u108 108),Z4105⟩,⟨(R Z510 u78 78),Z1819,(R u57 Z2927 57),(R Z510 u78 78)⟩,⟨(R Z930 u81 81),(R Z2034 u56 56),Z3211,(R Z930 u81 81)⟩,⟨Z1182,Z2325,Z3639,Z1182⟩⟩,⟨⟨Z151,(R u79 Z1596 79),(R (R Z2615 u59 59) u179 179),Z4131⟩,⟨(R u79 Z555 79),(R u37 Z1879 37),(R u121 Z2973 121),(R u79 Z555 79)⟩,⟨(R Z983 u81 81),(R u121 Z2093 121),Z3263,(R Z983 u81 81)⟩,⟨(R u121 Z1277 121),Z2356,Z3756,(R u121 Z1277 121)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1735 u33 33) u50 50),Z2667,(R u79 Z331 79)⟩,⟨(R u14 Z684 14),(R u101 Z1934 101),(R u121 Z3039 121),(R u14 Z684 14)⟩,⟨Z1076,(R Z2167 u108 108),Z3326,Z1076⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z3871,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1504 32),Z2429,(R (R Z4046 u56 56) u120 120)⟩,⟨(R u14 Z465 14),Z1797,(R (R Z2830 u53 53) u56 56),(R u14 Z465 14)⟩,⟨Z883,(R u101 Z1988 101),Z3158,Z883⟩,⟨(R u21 Z1140 21),(R u37 Z2287 37),Z3506,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1553,(R u121 (R u114 Z2516 114) 121),Z4113⟩,⟨(R (R Z533 u12 12) u15 15),(R (R Z1842 u44 44) u164 164),(R u121 Z2932 121),(R (R Z533 u12 12) u15 15)⟩,⟨Z943,Z2046,(R (R (R Z3236 u59 59) u64 64) u191 191),Z943⟩,⟨(R u32 Z1199 32),Z2335,Z3649,(R u32 Z1199 32)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1601 u96 96),Z2630,Z4138⟩,⟨(R u92 (R u76 Z594 76) 92),(R u101 Z1895 101),(R u121 Z2978 121),(R u92 (R u76 Z594 76) 92)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u121 Z2106 121),Z3302,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2367,Z3810,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z349 u69 69),Z1751,Z2681,(R Z349 u69 69)⟩,⟨(R u79 Z751 79),(R u101 Z1940 101),(R u92 Z3091 92),(R u79 Z751 79)⟩,⟨(R u21 Z1081 21),Z2188,Z3352,(R u21 Z1081 21)⟩,⟨(R u92 (R u76 Z1423 76) 92),Z2409,(R (R Z3914 u56 56) u120 120),(R u92 (R u76 Z1423 76) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u32 Z1511 32),Z2444,Z4054⟩,⟨(R u14 Z477 14),Z1801,Z2852,(R u14 Z477 14)⟩,⟨(R (R Z906 u17 17) u50 50),(R u101 Z1998 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1154 u151 151),(R u101 Z2304 101),Z3524,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1560 32),(R u114 Z2589 114),(R (R Z4120 u56 56) u120 120)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1850,(R u121 Z2936 121),(R u79 (R u76 Z543 76) 79)⟩,⟨Z956,(R Z2058 u120 120),Z3246,Z956⟩,⟨(R u57 Z1242 57),Z2341,Z3665,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z178 76),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2642,Z4152⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1907 37),(R u121 Z2982 121),(R (R u76 Z613 76) u108 108)⟩,⟨(R u21 Z1044 21),Z2135,Z3317,(R u21 Z1044 21)⟩,⟨Z1339,(R Z2379 u78 78),Z3823,Z1339⟩⟩,⟨⟨Z404,(R u114 Z1755 114),(R Z2698 u120 120),Z404⟩,⟨(R u79 Z773 79),(R u37 Z1959 37),(R u57 Z3106 57),(R u79 Z773 79)⟩,⟨(R u85 Z1103 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427,(R u85 Z1103 85)⟩,⟨(R u92 (R u76 Z1436 76) 92),Z2414,Z4017,(R u92 (R u76 Z1436 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1475 85),Z2420,(R (R Z4030 u56 56) u120 120)⟩,⟨(R Z429 u137 137),Z1770,(R u114 Z2798 114),(R Z429 u137 137)⟩,⟨(R u32 (R u14 Z791 14) 32),(R u37 Z1971 37),(R u57 Z3124 57),(R u32 (R u14 Z791 14) 32)⟩,⟨(R u85 Z1109 85),(R Z2219 u108 108),Z3489,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u32 (R u14 Z1516 14) 32),(R Z2482 u108 108),Z4062⟩,⟨(R u76 Z499 76),(R Z1814 u97 97),(R u57 Z2924 57),(R u76 Z499 76)⟩,⟨(R u114 Z927 114),Z2022,Z3206,(R u114 Z927 114)⟩,⟨(R u85 Z1169 85),(R u101 Z2317 101),Z3613,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u79 Z1591 79),Z2594,Z4126⟩,⟨(R u76 Z548 76),(R Z1870 u108 108),(R u121 Z2942 121),(R u76 Z548 76)⟩,⟨Z980,(R u57 Z2070 57),Z3260,Z980⟩,⟨(R u121 Z1268 121),(R u14 Z2347 14),Z3694,(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z187 76),Z1723,Z2647,Z4165⟩,⟨(R u14 Z677 14),(R u37 Z1913 37),(R u121 Z3036 121),(R u14 Z677 14)⟩,⟨(R u85 Z1062 85),(R Z2164 u108 108),Z3322,(R u85 Z1062 85)⟩,⟨Z1358,Z2388,Z3866,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,(R u79 Z2426 79),Z4038⟩,⟨(R u65 Z449 65),Z1785,Z2824,(R u65 Z449 65)⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 Z1985 101),(R u121 Z3143 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1130 21),Z2276,Z3498,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z90 1),Z1533,(R Z2487 u108 108),Z4107⟩,⟨Z512,Z1822,(R u57 Z2928 57),Z512⟩,⟨Z936,(R Z2035 u56 56),(R (R (R Z3232 u59 59) u64 64) u191 191),Z936⟩,⟨(R u32 Z1187 32),Z2329,Z3641,(R u32 Z1187 32)⟩⟩,⟨⟨Z157,Z1597,(R (R Z2616 u59 59) u179 179),Z4132⟩,⟨(R u79 Z556 79),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 (R u114 Z2974 114) 121),(R u79 Z556 79)⟩,⟨(R Z985 u81 81),(R u121 Z2096 121),Z3291,(R Z985 u81 81)⟩,⟨(R Z1282 u81 81),Z2358,Z3765,(R Z1282 u81 81)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1737 u33 33) u50 50),(R u114 Z2675 114),(R u79 Z334 79)⟩,⟨(R u14 Z690 14),(R u101 Z1936 101),(R u121 Z3040 121),(R u14 Z690 14)⟩,⟨(R u21 Z1077 21),Z2168,Z3327,(R u21 Z1077 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2404 u15 15),Z3902,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u14 Z1506 14),Z2435,Z4048⟩,⟨(R u14 Z466 14),Z1798,Z2849,(R u14 Z466 14)⟩,⟨Z894,(R u101 Z1995 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z894⟩,⟨(R u21 Z1141 21),(R u37 Z2290 37),Z3517,(R u21 Z1141 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1554 32),(R u114 Z2579 114),Z4114⟩,⟨(R (R Z534 u12 12) u15 15),(R (R Z1843 u44 44) u164 164),(R u121 Z2933 121),(R (R Z534 u12 12) u15 15)⟩,⟨Z944,Z2048,Z3239,Z944⟩,⟨(R (R Z1230 u96 96) u120 120),(R u14 Z2336 14),Z3651,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u76 Z172 76),(R u32 Z1608 32),Z2636,Z4139⟩,⟨(R u92 (R u76 Z597 76) 92),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2979 121),(R u92 (R u76 Z597 76) 92)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2109 121),(R (R Z3312 u96 96) u120 120),(R (R Z1013 u28 28) u148 148)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2369,Z3816,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z401,(R u114 Z1752 114),Z2683,Z401⟩,⟨(R u79 Z760 79),(R u101 Z1941 101),(R u92 Z3096 92),(R u79 Z760 79)⟩,⟨(R u21 Z1082 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359,(R u21 Z1082 21)⟩,⟨(R u92 (R u76 Z1428 76) 92),Z2411,Z3915,(R u92 (R u76 Z1428 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 (R u14 Z1512 14) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4055⟩,⟨(R u14 Z478 14),Z1808,(R (R Z2853 u117 117) u120 120),(R u14 Z478 14)⟩,⟨(R (R Z908 u17 17) u50 50),(R u101 Z2000 101),Z3187,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1158 85),(R u101 Z2310 101),Z3525,(R u85 Z1158 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1562 32),(R u114 Z2590 114),Z4121⟩,⟨(R u79 (R u76 Z544 76) 79),(R Z1865 u108 108),(R u121 Z2937 121),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z959 u17 17),(R Z2060 u120 120),Z3251,(R Z959 u17 17)⟩,⟨(R u57 Z1245 57),(R u14 Z2342 14),Z3666,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z181 76),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2643,Z4153⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1908 37),(R u121 Z3026 121),(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1046 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318,(R u21 Z1046 21)⟩,⟨Z1341,Z2382,Z3824,Z1341⟩⟩,⟨⟨Z405,(R u114 Z1757 114),Z2753,Z405⟩,⟨(R u79 Z774 79),(R u37 Z1960 37),(R u57 Z3111 57),(R u79 Z774 79)⟩,⟨(R u85 Z1105 85),Z2207,Z3428,(R u85 Z1105 85)⟩,⟨(R u92 (R u76 Z1440 76) 92),(R u79 Z2415 79),Z4018,(R u92 (R u76 Z1440 76) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1481 85),(R u79 Z2421 79),Z4031⟩,⟨(R u65 Z434 65),Z1773,(R (R Z2803 u117 117) u120 120),(R u65 Z434 65)⟩,⟨(R u32 (R u14 Z793 14) 32),(R u37 Z1972 37),(R Z3129 u53 53),(R u32 (R u14 Z793 14) 32)⟩,⟨(R u85 Z1111 85),(R Z2220 u108 108),Z3491,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z71 65),(R u14 Z1517 14),(R Z2483 u108 108),Z4063⟩,⟨(R u76 Z500 76),(R Z1817 u97 97),(R u57 Z2925 57),(R u76 Z500 76)⟩,⟨(R u114 Z928 114),Z2026,Z3207,(R u114 Z928 114)⟩,⟨(R u85 Z1170 85),(R u101 Z2320 101),Z3632,(R u85 Z1170 85)⟩⟩,⟨⟨Z139,Z1592,Z2606,(R (R Z4129 u56 56) u120 120)⟩,⟨(R u79 Z551 79),(R u37 Z1873 37),(R u121 Z2944 121),(R u79 Z551 79)⟩,⟨Z981,(R u57 Z2076 57),Z3261,Z981⟩,⟨(R u121 Z1271 121),(R u14 Z2348 14),Z3752,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z270 u5 5),Z1725,Z2655,Z4166⟩,⟨(R u14 Z681 14),(R u101 Z1932 101),(R u121 Z3037 121),(R u14 Z681 14)⟩,⟨(R u85 Z1066 85),(R Z2165 u108 108),Z3323,(R u85 Z1066 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2390,Z3868,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1501 32),(R u79 Z2427 79),Z4041⟩,⟨(R u65 Z450 65),(R Z1788 u33 33),(R (R Z2827 u53 53) u56 56),(R u65 Z450 65)⟩,⟨(R u79 Z812 79),(R u101 Z1986 101),(R u121 Z3144 121),(R u79 Z812 79)⟩,⟨(R u21 Z1131 21),(R u37 Z2278 37),Z3500,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),Z1544,Z2488,(R (R Z4110 u56 56) u120 120)⟩,⟨Z528,Z1831,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z528⟩,⟨Z941,Z2042,(R (R (R Z3233 u59 59) u64 64) u191 191),Z941⟩,⟨(R u32 Z1193 32),Z2330,Z3642,(R u32 Z1193 32)⟩⟩,⟨⟨Z160,(R u79 Z1598 79),(R (R Z2618 u59 59) u179 179),Z4134⟩,⟨(R u79 Z557 79),(R u101 Z1889 101),(R u121 Z2975 121),(R u79 Z557 79)⟩,⟨Z989,(R u121 Z2100 121),Z3293,Z989⟩,⟨Z1288,Z2361,Z3773,Z1288⟩⟩,⟨⟨(R u79 Z335 79),Z1749,(R u114 Z2676 114),(R u79 Z335 79)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1937 101),(R u121 Z3041 121),(R (R u14 Z692 14) u142 142)⟩,⟨(R u21 Z1078 21),(R Z2169 u108 108),Z3328,(R u21 Z1078 21)⟩,⟨Z1384,(R Z2406 u15 15),Z3909,Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1507,Z2437,Z4049⟩,⟨Z469,Z1799,Z2850,Z469⟩,⟨Z897,(R u101 Z1996 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z897⟩,⟨(R u21 Z1143 21),(R u37 Z2291 37),Z3519,(R u21 Z1143 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1557 32),(R u114 Z2586 114),Z4115⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1844 u44 44) u164 164),(R u121 Z2934 121),(R u79 (R u76 Z539 76) 79)⟩,⟨Z945,Z2052,Z3240,Z945⟩,⟨Z1235,(R u14 Z2339 14),Z3661,Z1235⟩⟩,⟨⟨(R u76 Z175 76),(R u32 Z1614 32),Z2639,Z4140⟩,⟨(R u92 (R u76 Z599 76) 92),Z1905,(R u121 (R u114 Z2980 114) 121),(R u92 (R u76 Z599 76) 92)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2112 u97 97),(R (R Z3314 u96 96) u120 120),(R (R Z1014 u28 28) u148 148)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2372,Z3817,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z402,Z1753,(R u114 Z2687 114),Z402⟩,⟨(R u79 Z771 79),Z1957,(R Z3099 u108 108),(R u79 Z771 79)⟩,⟨(R u21 Z1083 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3378,(R u21 Z1083 21)⟩,⟨(R u92 (R u76 Z1430 76) 92),(R u79 Z2412 79),Z3916,(R u92 (R u76 Z1430 76) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u32 Z1513 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4056⟩,⟨Z479,Z1810,(R (R Z2855 u117 117) u120 120),Z479⟩,⟨(R u114 Z922 114),Z2009,Z3198,(R u114 Z922 114)⟩,⟨(R u85 Z1166 85),(R u101 Z2311 101),Z3557,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1566,(R u114 Z2591 114),Z4122⟩,⟨(R u79 (R u76 Z545 76) 79),(R Z1866 u108 108),(R u121 Z2939 121),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z962 u17 17),(R Z2061 u120 120),Z3252,(R Z962 u17 17)⟩,⟨(R u57 Z1248 57),(R u14 Z2344 14),Z3668,(R u57 Z1248 57)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2644,(R (R Z4162 u56 56) u120 120)⟩,⟨(R u79 Z657 79),(R u37 Z1910 37),(R u121 Z3027 121),(R u79 Z657 79)⟩,⟨(R u21 Z1050 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319,(R u21 Z1050 21)⟩,⟨Z1352,Z2383,Z3825,Z1352⟩⟩,⟨⟨Z406,(R u114 Z1758 114),(R (R (R Z2776 u50 50) u53 53) u56 56),Z406⟩,⟨(R u79 Z775 79),(R u37 Z1961 37),(R u57 Z3112 57),(R u79 Z775 79)⟩,⟨(R u85 Z1106 85),Z2214,Z3445,(R u85 Z1106 85)⟩,⟨(R (R u92 Z1442 92) u96 96),Z2416,Z4023,(R (R u92 Z1442 92) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
